/-
Port of `ex_cmdsub.c` (reference: `oracle/resolved/ex_cmdsub.c`).

Command mode subroutines implementing append, args, copy, delete, join, move,
put, shift, tag, yank, z and undo, plus the map/abbreviate commands and the
execution of macros from command mode.

Representation notes
* `line *` values are `Nat` indices into the line table `fendcore`; the
  pointer shuffling (`append`, `delete`, `squish`, `move1`, `undo`) is done in
  place on that table, slot for slot as in the reference, so that also the
  stale entries behind `truedol` are the reference's.
* `addr1`/`addr2` are `Option Nat` cells; where the reference uses them as
  plain pointers a null pointer reads as index 0 (`addr1v`/`addr2v`).  No such
  place is reached with a null pointer in the reference.
* Pointer arithmetic that can leave the table at its low end (`zop2` with
  absurd window sizes) is computed in `Int` and stored saturated at 0,
  because the cells of `Vi.G.Ex` are `Nat`; see the notes at the individual
  functions.  `unddel` is an `Int` cell (`zero - 1` is a real value of it).
* Poll points (PORTING.md §5): one `pollsig` per iteration of the loops that
  fetch or store buffer lines (`append`, `join`, `shift`, `plines`, `cmdmac`).
  The loops that only shuffle the in-core line table (`delete`, `squish`,
  `move1`, `undo`, `somechange`) have none: they are short, do no i/o, and the
  reference blocks SIGINT in the most delicate one (`delete`).
-/
import CODE.Vi.Basic
import CODE.Vi.Sys
import CODE.Vi.CStr
import CODE.Vi.Core.EditSteps
import CODE.Vi.G
import CODE.Vi.H.Printf
import CODE.Vi.H.ExSubr
import CODE.Vi.H.ExAddr
import CODE.Vi.H.ExCmds
import CODE.Vi.H.ExCmds2
import CODE.Vi.H.ExCmdsub
import CODE.Vi.H.ExGet
import CODE.Vi.H.ExIo
import CODE.Vi.H.ExPut
import CODE.Vi.H.ExRe
import CODE.Vi.H.ExTagio
import CODE.Vi.H.ExTemp
import CODE.Vi.H.ExTty
import CODE.Vi.H.ExVops2
import CODE.Vi.H.ExVops3
import CODE.Vi.H.ExVput
-- (the list model is SPEC.ViSpec.Definitions.LineListModel; this module does not use it)

namespace Vi

/-! ### Helpers of the port (no C counterpart) -/

/-- Character constant as a C `int`. -/
@[inline] private def ch (c : Char) : Int := c.toNat

/-- A byte read through a C `char *` (signed `char` on the frozen platform)
converted to `int`. -/
@[inline] private def schar (b : UInt8) : Int :=
  if b ≥ 128 then (b.toNat : Int) - 256 else (b.toNat : Int)

/-- The byte a C `int` leaves when stored into a `char`. -/
@[inline] private def tochar (c : Int) : UInt8 := (c % 256).toNat.toUInt8

/-- Wrap to a C `int` (32 bit two's complement), for the one place where user
input can overflow one (`zop`). -/
@[inline] private def cint (v : Int) : Int :=
  let m := v % 4294967296
  if m ≥ 2147483648 then m - 4294967296 else m

/-- `*a` for a line-table index (0 outside the table). -/
private def lineAt (i : Nat) : ViM Nat := do
  return (← fendcore.get).getD i 0

/-- `*a` for a signed line pointer (FIX10): a slot below `zero` lies in front
of the line table, unmapped in the frozen build (brk randomisation leaves a
gap of 0 .. 1 GiB below the initial break): SIGSEGV, D-008 class 1. -/
private def lineAtI (i : Int) : ViM Nat := do
  if i < 0 then
    Sys.crash
  lineAt i.toNat

/-- `addr1` used as a plain pointer (null reads as index 0). -/
private def addr1v : ViM Nat := do
  return (← addr1.get).getD 0

/-- `addr2` used as a plain pointer (null reads as index 0). -/
private def addr2v : ViM Nat := do
  return (← addr2.get).getD 0

/-- `p - n` on line-table indices with a signed count, saturating at 0. -/
@[inline] private def nsub (p : Nat) (n : Int) : Nat := ((p : Int) - n).toNat

/-- `p + n` on line-table indices with a signed count, saturating at 0. -/
@[inline] private def nadd (p : Nat) (n : Int) : Nat := ((p : Int) + n).toNat

/-- `strcpy(b + off, s)`: the buffer content after storing the C string `s`
at offset `off`. -/
private def cputs (b : ByteArray) (off : Nat) (s : ByteArray) : ByteArray := Id.run do
  let mut r := if off < b.size then b.extract 0 off else b
  while r.size < off do
    r := r.push 0
  return r ++ s

/-- `memcpy(b + off, s, s.size)` on a memory image of a C buffer (bytes
behind the end of the `ByteArray` are NUL). -/
private def imgPut (b : ByteArray) (off : Nat) (s : ByteArray) : ByteArray := Id.run do
  let mut r := b
  while r.size < off do
    r := r.push 0
  return s.copySlice 0 r off s.size

/-- ex_subr.c:195 `lcat(dst, src, dstsize)` exactly as the frozen reference
executes it, on a memory image `img` of the destination buffer.  The
reference's `lcat` advances `dst` by `dstlen` and then stores the terminator
at `dst[dstlen + copylen]`, i.e. `dstlen` bytes behind the end of the
appended text: the bytes in between keep whatever the buffer held before, and
the resulting C string runs on through them up to the next NUL.  (The pure
`lcat` of `Vi.H.ExSubr` is the intended `strlcat`; it describes the result
only when the buffer holds a NUL directly behind the appended text.)  A
terminator that would land behind the buffer (`2*dstlen + copylen >=
dstsize`, a write out of bounds in C) is not stored. -/
private def lcatImage (img src : ByteArray) (dstsize : Nat) : ByteArray :=
  let dstlen := min (cstrlenFrom img 0) dstsize
  let room := dstsize - dstlen
  let srclen := min (cstrlenFrom src 0) room
  let copylen := if srclen < room then srclen else room - 1
  let img := imgPut img dstlen (src.extract 0 copylen)
  let z := dstlen + dstlen + copylen
  if dstsize != 0 && z < dstsize && z < img.size then img.set! z 0 else img

/-- A nullable `char *` as a `%s` argument. -/
private def fmtOpt : Option ByteArray → FmtArg
  | some s => .str s
  | none => .null

/-! ### File-level variables -/

/-- ex_cmdsub.c:95 `tad1` — source position of `getcopy`/`getput` (index into
the line table). -/
initialize tad1 : Cell Int ← Cell.new 0


/-- ex_cmdsub.c:274 `jcount` (static) — countdown of `jnoop`. -/
initialize jcount : Cell Int ← Cell.new 0

/-- ex_cmdsub.c:828 `zhadpr` — a prompt was printed for the `z` command. -/
initialize zhadpr : Cell Bool ← Cell.new false

/-- ex_cmdsub.c:829 `znoclear` — do not clear the screen before `z` output.
C type `bool` (`short`), but incremented (`znoclear++`), hence `Int`. -/
initialize znoclear : Cell Int ← Cell.new 0

/-- ex_cmdsub.c:830 `zweight` — repetition count of the `z` operator
character.  C type `short`. -/
initialize zweight : Cell Int ← Cell.new 0

/-- ex_cmdsub.c:320 `jnoop` (static) — line source of `join`: `--jcount`,
i.e. 0 once (the joined line is already in `linebuf`), then −1. -/
private def jnoop : ViM Int := do
  jcount.modify (· - 1)
  jcount.get

/-- `(*f)()` for the line-source argument of `append` (the dispatcher of
`AppendFn`). -/
private def appendf : AppendFn → ViM Int
  | .gettty => gettty
  | .jnoop => jnoop
  | .getcopy => getcopy
  | .getput => getput
  | .getsub => getsub
  | .getREG => getREG
  | .getfile => getfile
  | .vgetsplit => vgetsplit

/-- ex_cmdsub.c:104 `append` — append after line `a` lines returned by
function `f`.  Be careful about intermediate states to avoid scramble if an
interrupt comes in.

The interrupt poll point is at the top of the loop, i.e. between two complete
line insertions. -/
forward_impl append := fun f a => do
  let mut nline : Int := 0
  dot.set a
  if (← FIXUNDO) && (← inopen.get) == 0 && f != .getsub then
    setUndap1 (a + 1)
    setUndap2 ((a : Int) + 1)
    undkind.set UNDCHANGE
  repeat
    pollsig
    if (← appendf f) != 0 then
      break
    if (← preinit.get) then
      -- REF-UB-A3-002: `truedol` is NULL (never >= endcore), the line
      -- shuffle stores through it.
      Sys.crash
    if (← truedol.get) ≥ (← endcore.get) then
      if (← morelines) < 0 then
        if (← FIXUNDO) && f == .getsub then
          setUndap1 (← addr1v)
          setUndap2 (((← addr2v : Nat) : Int) + 1)
        error (b!"Out of memory@- too many lines in file")
    nline := nline + 1
    -- a1 = truedol + 1; a2 = a1 + 1
    let a1 := (← truedol.get) + 1
    dot.modify (· + 1)
    setUndap2 ((← getUndap2) + 1)
    dol.modify (· + 1)
    unddol.modify (· + 1)
    truedol.modify (· + 1)
    let rdot ← dot.get
    -- for (rdot = dot; a1 > rdot;) *--a2 = *--a1;  *rdot = 0;
    -- (FIX10: `truedol` may lie below `zero`; then `a1 <= rdot` and nothing
    -- moves, as with `a1.toNat`)
    fendcore.modify (LineTab.openSlot · rdot a1.toNat)
    putmark rdot
    if f == .gettty then
      dirtcnt.modify (· + 1)
      TSYNC
  return nline

/-- ex_cmdsub.c:147 `appendnone` — undo state for "nothing appended". -/
forward_impl appendnone := do
  if (← FIXUNDO) then
    undkind.set UNDCHANGE
    let a ← addr1v
    setUndap1 a
    setUndap2 (a : Int)

/-- ex_cmdsub.c:160 `pargs` — print out the argument list, with `[]`'s around
the current name.

The first name printed is `args0`, the following ones come from the vector
(`as = av ? *++av : strend(as) + 1`; `argv0` is always set in the port, see
`Vi.G.Argv`, so only the vector walk exists).  An element behind the end of
the vector is the reference's terminating null pointer and prints as a NULL
`%s`. -/
forward_impl pargs := do
  let av ← argv0.get
  let mut as_ ← args0.get
  let mut ac : Int := 0
  while ac < (← argc0.get) do
    if ac != 0 then
      discard <| putchar (ch ' ' ||| (← QUOTE.get))
    if ac + (← argc.get) == (← argc0.get) - 1 then
      discard <| ex_printf (b!"[") #[]
    lprintf (b!"%s") #[fmtOpt as_]
    if ac + (← argc.get) == (← argc0.get) - 1 then
      discard <| ex_printf (b!"]") #[]
    as_ := av[ac.toNat + 1]?
    ac := ac + 1
  noonl

/-- ex_cmdsub.c:258 `squish` — crush out the undo save area, moving the
open/visual save area down in its place. -/
forward_impl squish := do
  let a1 := (← dol.get) + 1
  let a2 := (← unddol.get) + 1
  let a3 := (← truedol.get) + 1
  if (← FIXUNDO) then
    if (← inopen.get) == -1 then
      return
    if a1 < a2 && a2 < a3 then
      -- do *a1++ = *a2++; while (a2 < a3);   (FIX10: `a1` below `zero`
      -- is a store in front of the line table)
      if a1 < 0 then
        Sys.crash
      fendcore.modify (LineTab.copyDown · a1.toNat a2.toNat a3.toNat)
    let d ← dol.get
    let u ← unddol.get
    truedol.modify fun v => v - (u - d)
    unddol.set d

/-- FIX10: does ex_subr.c:734 `reverse(a1, a2)` touch a slot below `zero`?  It
reads `*--a2` before its test and then swaps `*a2`/`*a1` while `a2 > a1`, so
it faults iff `a2 - 1 < zero`, or `a1 < zero` and `a2 - 1 > a1` (D-008
class 1: in front of the line table lies unmapped memory).  When it does not
fault, `a1 >= zero` and `a2 > zero`. -/
def reverseFaults (a1 a2 : Int) : Bool :=
  a2 - 1 < 0 || (a1 < 0 && a2 - 1 > a1)

/-- ex_cmdsub.c:183 `delete` — delete lines; two cases are if we are really
deleting, more commonly we are just moving lines to the undo save area.

`!FIXUNDO` branch: `undap2 -= i` is pointer arithmetic that the reference
lets run below the start of the table when a macro deletes more lines than
the stale `undap2` covers; see `undap2low`. -/
forward_impl delete := fun hush => do
  nonzero
  if (← FIXUNDO) then
    change
    let dsavint ← setsig Sys.SIGINT .ign
    undkind.set UNDCHANGE
    -- FIX10: signed pointers - after `u!` of a stale range `dol` lies below
    -- `zero`, and `addr2` (clipped by `setcount`) or both addresses (`%`)
    -- with it.
    let a1 : Int := (← addr1I).getD 0
    squish
    let a2 : Int := (← addr2I).getD 0
    let a2' := a2 + 1
    if a2 != (← dol.get) then
      -- reverse(a1, a2); reverse(a2, dol + 1); reverse(a1, dol + 1);
      let d ← dol.get
      let d1 := d + 1
      if reverseFaults a1 a2' || reverseFaults a2' d1 || reverseFaults a1 d1 then
        Sys.crash
      fendcore.modify (EditSteps.deleteTable · a1 a2 d)
    dol.modify (EditSteps.deleteDol · a1 a2)
    unddel.set (EditSteps.deleteUnddel a1)
    let d ← dol.get
    -- `dot = a1 > dol ? dol : a1`; a `dol` below `zero` is stored as `zero`
    -- (the next command's `dot <= zero` test sets `dot = zero` anyway,
    -- ex_cmds.c:118, and nothing in between reads it)
    dot.set (EditSteps.deleteDot a1 d)
    pkill.set #[none, none]
    discard <| setsig Sys.SIGINT dsavint
  else
    change
    let a1 ← addr1v
    let a2 := (← addr2v) + 1
    let a3 ← truedolN   -- !FIXUNDO: global/macro, `setall` refused `dol < zero`
    let i : Int := (a2 : Int) - (a1 : Int)
    unddol.modify fun v => v - i
    setUndap2 ((← getUndap2) - i)
    dol.modify fun v => v - i
    truedol.modify fun v => v - i
    -- do *a1++ = *a2++; while (a2 <= a3);
    fendcore.modify (LineTab.copyDown · a1 a2 (a3 + 1))
    let a1 ← addr1v
    let d ← dol.get
    dot.set (if (a1 : Int) > d then d.toNat else a1)
  if !hush then
    killed

/-- ex_cmdsub.c:243 `deletenone` — undo state for "nothing deleted". -/
forward_impl deletenone := do
  if (← FIXUNDO) then
    undkind.set UNDCHANGE
    squish
    unddel.set ((← addr1v : Nat) : Int)

/-- ex_cmdsub.c:281 `join` — join lines.  Special hacks put in spaces, two
spaces if preceding line ends with '.', or no spaces if next line starts
with ).

The joined text is collected in a local and stored into `genbuf` when the
loop is done (the reference writes it there byte by byte; nothing reads
`genbuf` in between).  `grow` is called at exactly the reference's points:
after each stored non-NUL byte that leaves the write position behind
`&genbuf[LBSIZE-2]`. -/
forward_impl join := fun c => do
  let mut g : ByteArray := ByteArray.empty
  let first ← addr1v
  -- FIX10: `addr1`/`addr2` may lie below `zero` (`j 2` clips `addr2` to a
  -- `dol` below `zero`: no line is read; after `%` both are that `dol`:
  -- `getline(*a1)` reads in front of the line table)
  let a1i := (← addr1I).getD 0
  if a1i < 0 && a1i ≤ (← addr2I).getD 0 then
    Sys.crash
  let mut a1 := first
  let mut lbsz ← LBSIZE.get
  while (a1 : Int) ≤ (← addr2I).getD 0 do
    pollsig
    getline (← lineAt a1)
    let lb ← linebuf.get
    let mut cp1 : Nat := 0
    if a1 != first && !c then
      while cget lb cp1 == 0x20 || cget lb cp1 == 0x09 do
        cp1 := cp1 + 1
      if cget lb cp1 != 0 && g.size > 0 && cget g (g.size - 1) != 0x20
          && cget g (g.size - 1) != 0x09 then
        if cget lb cp1 != 0x29 then
          g := g.push 0x20
          if cget g (g.size - 2) == 0x2e then
            g := g.push 0x20
    -- while ((*cp++ = *cp1++)) if (cp > &genbuf[LBSIZE-2]) grow(...);  cp--;
    while cget lb cp1 != 0 do
      g := g.push (cget lb cp1)
      cp1 := cp1 + 1
      if g.size > lbsz - 2 then
        grow (b!"Line overflow|Result line of join would be too long")
        lbsz ← LBSIZE.get
    a1 := a1 + 1
  genbuf.set g
  strcLIN g
  delete false
  jcount.set 1
  if (← FIXUNDO) then
    let a ← addr1v
    setUndap1 a
    setUndap2 (a : Int)
  -- append(jnoop, --addr1)
  let na := (← addr1v) - 1
  addr1.set (some na)
  discard <| append .jnoop na
  if (← FIXUNDO) then
    vundkind.set VMANY

/-- ex_cmdsub.c:332 `move1` — move and copy lines.  Hard work is done by
`move1` which is also called by `undo`. -/
forward_impl move1 := fun cflag addrt => do
  let mut adt := addrt
  let lines : Int := (((← addr2v) : Nat) : Int) - (((← addr1v) : Nat) : Int) + 1
  let mut ad1 : Nat := 0
  let mut ad2 : Nat := 0
  if cflag then
    tad1.set ((← addr1v : Nat) : Int)
    ad1 ← dolN   -- move1: the destination address was checked against dol
    discard <| append .getcopy ad1
    ad1 := ad1 + 1
    ad2 ← dolN
  else
    ad2 ← addr2v
    -- for (ad1 = addr1; ad1 <= ad2;) *ad1++ &= ~01;
    let lo ← addr1v
    let hi := ad2
    fendcore.modify (LineTab.clearMarks · lo hi)
    ad1 ← addr1v
  ad2 := ad2 + 1
  if adt < ad1 then
    if adt + 1 == ad1 && !cflag && (← inglobal.get) == 0 then
      error (b!"That move would do nothing!")
    dot.set (adt + (ad2 - ad1))
    adt := adt + 1
    if adt != ad1 then
      -- reverse(adt, ad1); reverse(ad1, ad2); reverse(adt, ad2);
      fendcore.modify (LineTab.rotate · adt ad1 ad2)
  else if adt ≥ ad2 then
    dot.set adt
    adt := adt + 1
    -- reverse(ad1, ad2); reverse(ad2, adt); reverse(ad1, adt);
    fendcore.modify (LineTab.rotate · ad1 ad2 adt)
  else
    error (b!"Move to a moved line")
  change
  if (← inglobal.get) == 0 then
    if (← FIXUNDO) then
      if cflag then
        setUndap1 (addrt + 1)
        setUndap2 ((addrt : Int) + 1 + lines)
        deletenone
      else
        undkind.set UNDMOVE
        setUndap1 (← addr1v)
        setUndap2 ((← addr2v : Nat) : Int)
        unddel.set (addrt : Int)
        squish

/-- ex_cmdsub.c:386 `move` handles the `move` and `copy`/`t` commands.

For a move from line 0 through the current line (`0,.m$`), the original
can read `fendcore[-1]` in `markpr` and die from SIGSEGV (UB-CMDSUB-1,
`MISC.FAULT.MOVE0.*`, REF-UB-A1-2). Lean-vi used to raise the same signal.
Since 1.0.3 it skips that mark and lets `nonzero` reject the range. -/
forward_impl move := do
  let mut iscopy := false
  if cget (← Command.get) 0 == 0x6d then
    setdot1
    let a1 ← addr1v
    let a2 ← addr2v
    if !(a2 == (← dot.get) && a1 == (← zero.get)) then
      markpr (if a2 == (← dot.get) then a1 - 1 else a2 + 1)
  else
    iscopy := true
    setdot
  nonzero
  match (← address none) with
  | none =>
    serror (b!"%s where?|%s requires a trailing address") #[.str (← Command.get)]
  | some adt =>
    newline
    move1 iscopy adt
    killed

/-- ex_cmdsub.c:409 `getcopy` — line source of copy. -/
forward_impl getcopy := do
  let t ← tad1.get
  if t > ((← addr2v : Nat) : Int) then
    return EOF
  tad1.set (t + 1)
  getline (← lineAtI t)
  return 0

/-- ex_cmdsub.c:422 `getput` — put lines in the buffer from the undo save
area.  (`tad1` advances by two: `append` has meanwhile moved the save area up
by the line it inserted.) -/
forward_impl getput := do
  let t ← tad1.get
  if t > (← unddol.get) then
    return EOF
  tad1.set (t + 1)
  -- FIX10: `put` sets `tad1 = dol + 1`, below `zero` for a `dol` below
  -- `zero - 1` (u! of a stale range): `getline(*tad1)` faults (`lineAtI`)
  getline (← lineAtI t)
  tad1.modify (· + 1)
  return 0

/-- ex_cmdsub.c:434 `put` — put the undo save area back into the buffer. -/
forward_impl put := fun _unused => do
  if !(← FIXUNDO) then
    error (b!"Cannot put inside global/macro")
  let cnt : Int := (← unddol.get) - (← dol.get)
  let pk ← pkill.get
  if cnt != 0 && (← inopen.get) != 0 && (pk.getD 0 none).isSome && (pk.getD 1 none).isSome then
    pragged true
    return
  tad1.set ((← dol.get) + 1)
  discard <| append .getput (← addr2v)
  undkind.set UNDPUT
  notecnt.set cnt
  netchange cnt

/-- Replace the raw memory of `linebuf` by `img` (stores made through C
pointers that do not respect the terminator: `*p = 0` behind it, the
misplaced NUL of the reference's `lcat`).  The C string value is the image
up to its first NUL. -/
private def linebufSetMem (img : ByteArray) : ViM Unit := do
  linebufMemCell.set img
  linebufCell.set (cstr img)

/-- ex_cmdsub.c:460 `pragged` — a tricky put, of a group of lines in the
middle of an existing line.  Only from open/visual.  Argument says pkills
have meaning, e.g. called from put; it is 0 on calls from putreg.

`gp = &genbuf[cursor - linebuf]` is the offset of the cursor, applied to
`genbuf` after the current line was copied there.  The reference assumes the
cursor lies within the line (and `pkill[1]`/`pkill[0]` within the saved
lines); positions behind the terminating NUL read as the end of the
string.

REF-BUG `lcat(linebuf, gp, LBSIZE)`: the reference's `lcat` misplaces the
terminator (see `lcatImage`), so the last line of the text put ends with
stale bytes of `linebuf` (probed in the frozen binary: `hello`/`world`/`xy`,
`lld/ld<CR>j0p` gives `xllo`/`woryd`, not `wory`).  The port reproduces this
on the raw memory image of `linebuf` (`linebuf.mem`), which keeps what older,
longer lines left behind the terminator: `*pkill[1] = 0`, the `lcat` and its
misplaced NUL are stores into that image, and `strcLIN(pkill[0])` reads it
(so a `pkill[0]` behind the terminator of the fetched line continues into the
stale bytes, as in C). -/
forward_impl pragged := fun kill => do
  let gp : Nat := match (← cursor.get) with
    | some c => c.toNat
    | none => 0
  if !kill then
    getDOT
  -- strcpy(genbuf, linebuf)
  genbuf.set (cstr (← linebuf.get))
  getline (← lineAt (← unddolN))   -- pragged: open/visual only
  -- The memory image of `linebuf` now: the line just fetched and its NUL,
  -- followed by whatever the buffer held behind that before.
  let mut img ← linebuf.mem
  if kill then
    match (← pkill.get).getD 1 none with
    | some p1 =>
      -- *pkill[1] = 0  (a store in front of the buffer would not change the string)
      if p1 ≥ 0 then
        img := cset img p1.toNat 0
    | none => pure ()
  -- lcat(linebuf, gp, LBSIZE)
  let tailStr := cstrFrom (← genbuf.get) gp
  img := lcatImage img tailStr (← LBSIZE.get)
  linebufSetMem img
  putmark (← unddolN)
  getline (← lineAt ((← dolN) + 1))
  if kill then
    match (← pkill.get).getD 0 none with
    | some p0 => strcLIN (cstrFrom (← linebuf.mem) p0.toNat)
    | none => pure ()
  -- safecp(gp, linebuf, MAXBSIZE - (gp - genbuf), "Line too long")
  let maxb ← MAXBSIZE
  safecp (fun s => genbuf.modify fun g => cputs g gp s) (cstr (← linebuf.get)) (maxb - gp)
    (b!"Line too long") #[]
  strcLIN (cstr (← genbuf.get))
  putmark ((← dolN) + 1)
  undkind.set UNDCHANGE
  let d ← dot.get
  setUndap1 d
  setUndap2 ((d : Int) + 1)
  unddel.set ((d : Int) - 1)
  undo true

/-- ex_cmdsub.c:497 `shift` — shift lines, based on `c`.  If `c` is neither
`<` nor `>`, then this is a lisp aligning `=`. -/
forward_impl shift := fun c cnt => do
  if (← FIXUNDO) then
    save12
    undkind.set UNDCHANGE
  let cnt := cnt * (← value SHIFTWIDTH)
  let lo ← addr1v
  let hi ← addr2v
  for addr in [lo:hi + 1] do
    pollsig
    dot.set addr
    if c == ch '=' && addr == (← addr1v) && addr != (← addr2v) then
      continue
    getDOT
    let mut i ← whitecnt (← linebuf.get)
    let mut cp : Nat := 0
    if c == ch '>' then
      if cget (← linebuf.get) 0 == 0 then
        continue
      cp ← genindent (i + cnt)
    else if c == ch '<' then
      if i == 0 then
        continue
      i := i - cnt
      if i > 0 then
        cp ← genindent i
      else
        cp := 0
    else
      i ← lindent addr
      getDOT
      cp ← genindent i
    let lb ← linebuf.get
    let dp ← vpastwh lb 0
    let rest := cstrFrom lb dp
    if cp + rest.size ≥ (← LBSIZE.get) - 2 then
      grow (b!"Line too long|Result line after shift would be too long")
    -- CP(cp, dp)
    let cp' := cp
    genbuf.modify fun g => cputs g cp' rest
    strcLIN (cstr (← genbuf.get))
    putmark addr
  killed

/-- `tgets(linebuf, LBSIZE, fd)`: read the rest of the current tags line into
`linebuf`; false at end of file/read error (then only the bytes the reference
had already stored overlay the old content, see `Vi.H.ExTagio`). -/
private def tgetsLinebuf (fd : Int) : ViM Bool := do
  let (r, s) ← tgets (← LBSIZE.get) fd
  if r then
    linebuf.set s
    return true
  else
    linebuf.modify fun lb => if s.size < lb.size then s ++ lb.extract s.size lb.size else s
    return false

/-- ex_cmdsub.c:554 `tagfind` — find a tag in the tags file.  Most work here
is in parsing the tags file itself.

* `ft_iofbuf` (`smalloc(MAXBSIZE)`/`free`) is the i/o buffer owned by
  `Vi.ExTagio` in the port.
* The tag comparison uses C `char`s, which are signed on the frozen platform
  (`*lp > *cp`).
* UB-CMDSUB-2: `while (!is_white(*cp)) cp++;` ("rest of tag if abbreviated")
  runs past the terminating NUL of the tags line when `taglength` cut the
  comparison short and the line has no white space behind the tag; the
  reference then scans stale bytes of `linebuf` (and beyond).  The port scans
  the raw memory image `linebuf.mem` the same way up to `LBSIZE`; beyond the
  allocation (heap bytes) is the excluded domain of REF-UB-RV14T-1.
* A failing `fstat` (cannot happen after a successful `topen`) leaves `sbuf`
  uninitialised in C; the port takes the size as 0.
* UB-CMDSUB-7: `lcat(cmdbuf2, filebuf, sizeof cmdbuf2)` — the reference's
  `lcat` stores the terminator 3 bytes (`strlen("e! ")`) behind the end of
  the file name, and `cmdbuf2` is an uninitialised stack buffer: the `e!`
  command executed for a tag in another file names the file followed by up
  to three stack bytes (probed: `ta delta` → `openat("g\375t")`, different
  bytes on every run, " [New file]").  The port executes `e! file`. -/
forward_impl tagfind := fun quick => do
  let mut samef := true
  let mut tfcount : Int := 0
  let mut savefirstpat : Option ByteArray := none
  let omagic ← value MAGIC
  let owrapscan ← value WRAPSCAN
  let ofailed ← failed.get
  failed.set 1
  if !(← skipend) then
    let mut lp : Nat := 0
    repeat
      let pc ← peekchar
      if (← is_white pc) then
        break
      if (← endcmd pc) then
        break
      if lp < TAGSIZE - 2 then
        let c ← getchar
        let p := lp
        lasttag.modify fun t => cset t p (tochar c)
        lp := lp + 1
      else
        ignchar
    let p := lp
    lasttag.modify fun t => ctrunc t p
    if !(← endcmd (← peekchar)) then
      error (b!"Bad tag|Give one tag per line")
  else
    if cget (← lasttag.get) 0 == 0 then
      error (b!"No previous tag")
  let c ← getchar
  if !(← endcmd c) then
    error (b!"Bad tag|Give one tag per line")
  if c == EOF then
    ungetchar c
  clrstats
  -- Loop once for each file in tags "path".
  let tagfref ← IO.mkRef ByteArray.empty
  safecp (fun s => tagfref.set s) (← svalue TAGS) 128 (b!"Tag too long") #[]
  let tagfbuf := cstr (← tagfref.get)
  let tag := cstr (← lasttag.get)
  let mut fnstart : Nat := 0
  let mut more := true
  while more do
    let fn0 := fnstart
    let mut fne := fn0
    while cget tagfbuf fne != 0 && cget tagfbuf fne != 0x20 do
      fne := fne + 1
    if cget tagfbuf fne == 0 then
      more := false  -- done, quit after this time
    else
      fnstart := fne + 1
    let ft_iof ← topen (tagfbuf.extract fn0 fne)
    if ft_iof == -1 then
      continue
    tfcount := tfcount + 1
    let mut top : Int := 0
    match (← Sys.fstat ft_iof.toNat.toUInt32) with
    | .ok st => top := st.size
    | .error _ => top := 0
    if top == 0 then
      top := -1
    let mut bot : Int := 0
    while top ≥ bot do
      -- loop for each tags file entry
      let mid := (top + bot) / 2
      discard <| tseek ft_iof mid
      let mut goleft := false
      if mid > 0 then  -- to get first tag in file to work
        -- scan to next \n
        if !(← tgetsLinebuf ft_iof) then
          goleft := true
      if !goleft then
        -- get the line itself
        if !(← tgetsLinebuf ft_iof) then
          goleft := true
      if goleft then
        top := mid - 1
        continue
      let lb ← linebuf.get
      let mut cp : Nat := 0
      let mut lp : Nat := 0
      while cget lb cp != 0 && cget tag lp == cget lb cp do
        cp := cp + 1
        lp := lp + 1
      let tl ← value TAGLENGTH
      let white ← is_white (schar (cget lb cp))
      if (cget tag lp != 0 || !white) && (tl == 0 || (lp : Int) < tl) then
        if schar (cget tag lp) > schar (cget lb cp) then
          bot := mid + 1
        else
          top := mid - 1
        -- Not this tag.  Try the next
        continue

      -- We found the tag.  Decode the line in the file.
      tclose ft_iof

      -- Rest of tag if abbreviated.  UB-CMDSUB-2: this loop does not stop at
      -- the NUL; when taglength cut the comparison short on a line without
      -- white space it scans the stale bytes of linebuf behind the line (D-008
      -- class 2, RV14.T.TL.STALE_LINEBUF), so the decoding below reads the raw
      -- memory image.  Running off the end of the LBSIZE allocation reads the
      -- heap (REF-UB-RV14T-1, excluded domain); the port stops there.
      let lb ← linebuf.mem
      let lbsz ← LBSIZE.get
      while cp < lbsz && !(← is_white (schar (cget lb cp))) do
        cp := cp + 1

      -- name of file
      while cget lb cp != 0 && (← is_white (schar (cget lb cp))) do
        cp := cp + 1
      if cget lb cp == 0 then
        serror (b!"%s: Bad tags file entry") #[.str tag]
      let mut filebuf : ByteArray := ByteArray.empty
      while cget lb cp != 0 && cget lb cp != 0x20 && cget lb cp != 0x09 do
        if filebuf.size < FNSIZE - 2 then
          filebuf := filebuf.push (cget lb cp)
        cp := cp + 1

      if cget lb cp == 0 then
        serror (b!"%s: Bad tags file entry") #[.str tag]
      if (← dol.get) != (← zero.get) then
        -- Save current position in 't for ^^ in visual.
        let v ← lineAt (← dot.get)
        names.modify fun nm => nm.set! 19 (v - v % 2)
        if (← inopen.get) != 0 then
          let cur ← cursor.get
          ncols.modify fun nc => nc.set! 19 cur
      let cmdref ← IO.mkRef ByteArray.empty
      safecp (fun s => cmdref.set s) (cstrFrom lb cp) BUFSIZ (b!"command too long") #[]
      let cmdbuf := cstr (← cmdref.get)
      if !(eq (some filebuf) (some (← savedfile.get))) || !(← edited.get) then
        savefirstpat ← firstpat.get
        firstpat.set none
        -- Different file.  Do autowrite & get it.
        if !quick then
          ckaw
          if (← chng.get) != 0 && (← dol.get) > (← zero.get) then
            error (b!"No write@since last change (:tag! overrides)")
        let oglobp ← globp.get
        let cmdbuf2 := lcat (lcpy (b!"e! ") (FNSIZE + 10)) filebuf (FNSIZE + 10)
        globp.set (some (CPtr.ofStr cmdbuf2))
        let d ← peekc.get
        ungetchar 0
        commands true true
        peekc.set d
        globp.set oglobp
        setvalue MAGIC omagic
        if (← tflag.get) > 0 then
          setvalue WRAPSCAN owrapscan
        samef := false
        firstpat.set savefirstpat

      -- Look for pattern in the current file.
      let oglobp ← globp.get
      globp.set (some (CPtr.ofStr cmdbuf))
      let d ← peekc.get
      ungetchar 0
      if samef then
        markpr (← dot.get)
      -- BUG: if it isn't found (user edited header line) we get left in
      -- nomagic mode.
      setvalue MAGIC 0
      if (← tflag.get) > 0 then
        setvalue WRAPSCAN 1
      commands true true
      failed.set ofailed
      peekc.set d
      globp.set oglobp
      setvalue MAGIC omagic
      if (← tflag.get) > 0 then
        setvalue WRAPSCAN owrapscan
        match savefirstpat with
        | some p =>
          globp.set (some (CPtr.ofStr p))
          tflag.set (-1)
        | none =>
          tflag.set 0
      return
    -- end of "for each tag in file"

    -- No such tag in this file.  Close it and try the next.
    tclose ft_iof
  -- end of "for each file in path"
  if tfcount ≤ 0 then
    error (b!"No tags file")
  else
    serror (b!"%s: No such tag@in tags file") #[.str tag]

/-- ex_cmdsub.c:808 `yank` — save lines from `addr1` thru `addr2` as though
they had been deleted. -/
forward_impl yank := fun _unused => do
  if !(← FIXUNDO) then
    error (b!"Can't yank inside global/macro")
  save12
  undkind.set UNDNONE
  killcnt ((((← addr2v) : Nat) : Int) - (((← addr1v) : Nat) : Int) + 1)

/-- ex_cmdsub.c:833 `zop` — z command; print windows of text in the file.

If this seems unreasonably arcane, the reasons are historical.  This is one
of the first commands added to the first ex (then called en) and the number
of facilities here were the major advantage of en over ed since they allowed
more use to be made of fast terminals w/o typing .,.22p all the time.

`lines` is accumulated as a C `int`: an overflowing count wraps like the
frozen (unoptimised) build (`cint`). -/
forward_impl zop := fun hadpr => do
  zhadpr.set hadpr
  notempty
  znoclear.set 0
  zweight.set 0
  let excl ← exclam
  let mut op ← getchar
  let mut c := op
  if op == ch '^' || op == ch '-' || op == ch '+' then
    if op == ch '^' then
      zweight.set 1
    while (← peekchar) == op do
      ignchar
      zweight.modify (· + 1)
    c ← getchar
  else if op == ch '=' || op == ch '.' then
    c ← getchar
  else if op == EOF then
    znoclear.modify (· + 1)
  else
    op := 0
  let mut lines : Int := 0
  if isdigit c then
    lines := c - ch '0'
    repeat
      c ← getchar
      if !isdigit c then
        break
      lines := cint (lines * 10)
      lines := cint (lines + (c - ch '0'))
    if lines < (← TLINES.get) then
      znoclear.modify (· + 1)
    setvalue WINDOW lines
    if op == ch '=' then
      lines := cint (lines + 2)
  else
    if op == EOF then
      lines ← value SCROLL
    else if excl then
      lines := (← TLINES.get) - 1
    else
      lines := 2 * (← value SCROLL)
  if (← inopen.get) != 0 || c != EOF then
    ungetchar c
    newline
  setAddr1I (← addr2I)   -- FIX10: `%z` - `addr2` may be a `dol` below `zero`
  if (← addr2.get).isNone && (← dot.get) < (← dol.get) && op == 0 then
    let d := (← dot.get) + 1
    addr2.set (some d)
    addr1.set (some d)
  setdot
  zop2 lines op

/-- ex_cmdsub.c:894 `splitit` (static) — the dashed separator line of `z=`. -/
private def splitit : ViM Unit := do
  let tc ← TCOLUMNS.get
  let mut l : Int := if tc > 80 then 40 else tc / 2
  while l > 0 do
    discard <| putchar (ch '-')
    l := l - 1
  putnl

/-- The body of `plines` with signed bounds (`zop2` computes with addresses
that may lie in front of the table; a negative upper bound prints nothing
but still runs `pofix`). -/
private def plinesI (adr1 adr2 : Int) (movedot : Bool) : ViM Unit := do
  pofix
  let mut addr := adr1
  while addr ≤ adr2 do
    pollsig
    getline (← lineAtI addr)   -- FIX10: below `zero` after `%p 2` in the u! state
    discard <| pline (lineno addr) (-1)
    if (← inopen.get) != 0 then
      discard <| putchar (ch '\n' ||| (← QUOTE.get))
    if movedot then
      dot.set addr.toNat
    addr := addr + 1

/-- ex_cmdsub.c:904 `zop2` — print a window positioned by the `z` operator.

The address arithmetic is done on signed values because the reference lets
`addr1`, `addr2` and `dot` leave the table transiently (`0z.0`, a negative
`scroll`); each assignment to the globals is mirrored at the same place, with
a value below `zero` stored as index 0 (UB-CMDSUB-3: the reference leaves
`dot`/`addr2` pointing in front of the line table in those cases; the next
command of the main loop resets `dot <= zero` to `zero`/`one` anyway). -/
forward_impl zop2 := fun lines op => do
  let mut lines : Int := lines
  let mut split : Option Int := none
  -- FIX10: `addr2` may be a `dol` below `zero` (`%z`), see `addr2I`
  let mut a1 : Int := (← addr1I).getD 0
  let mut a2 : Int := (← addr2I).getD 0
  let mut d : Int := ((← dot.get : Nat) : Int)
  let dl : Int := (← dol.get)
  let zw ← zweight.get
  if op == ch '=' || op == ch '.' then
    znoclear.set 0
    lines := lines - 1
    lines := Int.fdiv lines 2
    if op == ch '=' then
      lines := lines - 1
    a1 := a2 - lines
    addr1.set (some a1.toNat)
    if op == ch '=' then
      split := some a2
      d := a2
      dot.set d.toNat
    a2 := a2 + lines
    addr2.set (some a2.toNat)
    if op == ch '.' then
      markDOT
      d := a2
      dot.set d.toNat
  else if op == ch '^' || op == ch '-' then
    a2 := a2 - lines * zw
    addr2.set (some a2.toNat)
    if a2 < ((← one.get : Nat) : Int) then
      error (b!"Hit TOP")
    lines := lines - 1
    a1 := a2 - lines
    addr1.set (some a1.toNat)
    d := a2
    dot.set d.toNat
  else
    if op == EOF || op == ch '+' then
      if op == EOF then
        if a2 == dl then
          error (b!"\nAt EOF")
      if a2 == dl then
        error (b!"At EOF")
      a2 := a2 + lines * zw
      addr2.set (some a2.toNat)
      if a2 > dl then
        error (b!"Hit BOTTOM")
      a2 := a2 + 1
      addr2.set (some a2.toNat)
    a1 := a2
    addr1.set (some a1.toNat)
    a2 := a2 + (lines - 1)
    addr2.set (some a2.toNat)
    d := a2
    dot.set d.toNat
  if a1 ≤ ((← zero.get : Nat) : Int) then
    a1 := ((← one.get : Nat) : Int)
    addr1.set (some a1.toNat)
  if a2 > dl then
    a2 := dl
    addr2.set (some a2.toNat)
  if d > dl then
    d := dl
    dot.set d.toNat
  if a1 > a2 then
    return
  if op == EOF && (← zhadpr.get) then
    getline (← lineAt a1.toNat)
    discard <| putchar (ch '\r' ||| (← QUOTE.get))
    shudclob.set true
  else
    if (← znoclear.get) == 0 && (← CL.get).isSome && (← inopen.get) == 0 then
      flush1
      vclear
  if a2 - a1 > 1 then
    pstart
  match split with
  | some sp =>
    plinesI a1 (sp - 1) false
    splitit
    plinesI sp sp false
    splitit
    a1 := sp + 1
    addr1.set (some a1.toNat)
  | none => pure ()
  plinesI a1 a2 false

/-- ex_cmdsub.c:983 `plines` — print lines `adr1..adr2` with the current
`Pline`. -/
forward_impl plines := fun adr1 adr2 movedot =>
  plinesI adr1 adr2 movedot

/-- ex_cmdsub.c:1000 `pofix` — in open/visual get below the screen image
before printing. -/
forward_impl pofix := do
  if (← inopen.get) != 0 && (← Outchar.get) != .termchar then
    vnfl
    setoutt

/-- The `UNDALL` test of `somechange`: are the saved lines the buffer lines
(`for (ip = one, jp = dol + 1; ip <= dol; ip++, jp++) if ((*ip &~ 01) !=
(*jp &~ 01)) return;`). -/
private def undallSame : ViM Bool := do
  let t ← fendcore.get
  let d ← dol.get
  -- FIX10: `ip <= dol` fails at once for a `dol` below `one`
  if d < ((← one.get) : Int) then
    return true
  let d := d.toNat
  let mut ip ← one.get
  let mut jp := d + 1
  while ip ≤ d do
    if t.getD ip 0 / 2 != t.getD jp 0 / 2 then
      return false
    ip := ip + 1
    jp := jp + 1
  return true

/-- ex_cmdsub.c:1014 `somechange` — be (almost completely) sure there really
was a change, before claiming to undo. -/
forward_impl somechange := do
  let k ← undkind.get
  if k == UNDMOVE then
    return
  else if k == UNDCHANGE then
    if (← getUndap1) == (← getUndap2) && (← dol.get) == (← unddol.get) then
      pure ()
    else
      return
  else if k == UNDPUT then
    if (← getUndap1) != (← getUndap2) then
      return
  else if k == UNDALL then
    if (← unddol.get) - (← dol.get) != (← lineDOL) then
      return
    if !(← undallSame) then
      return
  else if k == UNDNONE then
    error (b!"Nothing to undo")
  error (b!"Nothing changed|Last undoable command didn't change anything")

/-- The mark fix-up of `undo` (ex_cmdsub.c:1122): a mark pointing to a line
between `undap1` and `undap2 - 1` would be lost after the undo; such marks are
changed to point to the line after `dolp1` that is restored later.
`dolp1[i]` may lie behind the save area; the table keeps the same stale
entries as the reference's (0 beyond the core obtained so far). -/
private def undoMarks (u1 u2 dolp1 : Nat) : ViM Unit := do
  let t ← fendcore.get
  names.modify fun nm => Id.run do
    let mut nm := nm
    let mut i : Nat := 0
    while u1 + i < u2 do
      let old := t.getD (u1 + i) 0
      let new := t.getD (dolp1 + i) 0
      for j in [0:26] do
        if nm.getD j 0 == old - old % 2 then
          nm := nm.set! j (new - new % 2)
      i := i + 1
    return nm

/-- ex_cmdsub.c:1066 `undo` — Dudley doright to the rescue.  Undo saves the
day again.  A tip of the hatlo hat to Warren Teitleman who made undo as
useful as do.

Command level undo works easily because the editor has a unique temporary
file index for every line which ever existed.  We don't have to save large
blocks of text, only the indices which are small.  We do this by moving them
to after the last line in the line buffer array, and marking down info about
whence they came.

Undo is its own inverse.

`unddel` can be `zero - 1` (after `save()` of a range starting at line 0, and
after `unddel = undap1 - 1` with `undap1 == zero`); the saved lines then go
back at `zero` itself.  `dot = jp - 1` with `jp == zero` is `zero - 1` in the
reference as well; the `Nat` cell `dot` cannot hold it, so `dotBelow` records
it for the final range check (`dot <= zero` and `dot != dol` both hold). -/
forward_impl undo := fun c => do
  if (← inglobal.get) != 0 && (← inopen.get) ≤ 0 then
    error (b!"Can't undo in global@commands")
  if !c then
    somechange
  pkill.set #[none, none]
  change
  if (← undkind.get) == UNDMOVE then
    -- Command to be undone is a move command.  This is handled as a special
    -- case by noting that a move "a,b m c" can be inverted by another move.
    let ud ← unddel.get
    let u1 ← undap1.get
    let u2 ← getUndap2
    let i : Int := ud - u2
    if i > 0 then
      -- when c > b inverse is a+(c-b),c m a-1
      addr2.set (some ud.toNat)
      addr1.set (some (nadd u1 i))
      unddel.set ((u1 : Int) - 1)
    else
      -- when b > c inverse is  c+1,c+1+(b-a) m b
      let jp := (ud + 1).toNat
      addr1.set (some jp)
      unddel.set u2
      addr2.set (some (nadd jp (u2 - (u1 : Int))))
    let kp ← undap1.get
    move1 false (← unddel.get).toNat
    dot.set kp
    Command.set (b!"move")
    killed
    -- Defensive programming - after a munged undadot.
    -- Also handle empty buffer case.
    let d ← dot.get
    let dl ← dol.get
    if (d ≤ (← zero.get) || d > dl) && d != dl then
      dot.set (← one.get)
  else
    -- FIX10: signed pointers throughout (`dol`, `unddol`, `undap2`, `unddel`,
    -- `dot`): `u!` right after `init()` for a file that was not read replays
    -- the stale range of the previous buffer and leaves `dol = zero - k`
    -- (see `dol`); later undos start from that state.  A slot below `zero`
    -- is never touched except by a `reverse` (`reverseFaults`) or the mark
    -- loop, which then die as the reference does.
    let newadot ← dot.get
    let cnt ← lineDOL
    let newdol ← dol.get
    let tableDol ← dol.get
    let dolp1 := tableDol + 1
    let dotI : Int := ((← dot.get : Nat) : Int)
    -- If a mark is pointing to a line between undap1 and undap2-1, it would
    -- be lost (i.e. pointing into the block between dolp and undol) after
    -- the undo.  Thus these marks have to be changed to point to the line
    -- after dolp1 that is restored later during this undo operation.
    if (← anymarks.get) then
      if (← undap1Null.get) && (← getUndap2) > ((← undap1.get : Nat) : Int) then
        Sys.crash
      let u1I ← getUndap1
      let u2 ← getUndap2
      if u1I < 0 && u1I < u2 then
        Sys.crash   -- `undap1[0]` in front of the line table
      let u1 := u1I.toNat
      if dolp1 ≥ 0 then
        undoMarks u1 u2.toNat dolp1.toNat
      else
        -- `names[j] = dolp1[i] & ~01` reads below `zero` for the first
        -- matching `i` with `dolp1 + i < zero`
        let t ← fendcore.get
        let mut k : Nat := 0
        while ((u1 + k : Nat) : Int) < u2 do
          let old := t.getD (u1 + k) 0
          if (← names.get).toList.take 26 |>.any (· == old - old % 2) then
            if dolp1 + k < 0 then
              Sys.crash
            let new := t.getD (dolp1 + k).toNat 0
            names.modify fun nm => Id.run do
              let mut nm := nm
              for j in [0:26] do
                if nm.getD j 0 == old - old % 2 then
                  nm := nm.set! j (new - new % 2)
              return nm
          k := k + 1
    -- Command to be undone is a non-move.  All such commands are treated as
    -- a combination of a delete command and a append command.  We first move
    -- the lines appended by the last command from undap1 to undap2-1 so that
    -- they are just before the saved deleted lines.
    let jp ← getUndap1
    let kpI ← getUndap2
    let i : Int := kpI - jp
    if i > 0 && (← undap1Null.get) then
      -- REF-UB-A1-3 (D-008 class 1): `undap1` is still NULL, `undap2` NULL
      -- plus the lines read: `reverse(undap1, undap2)` faults.
      Sys.crash
    if i > 0 then
      if kpI != dolp1 then
        -- reverse(jp, kp); reverse(kp, dolp1); reverse(jp, dolp1);
        if reverseFaults jp kpI || reverseFaults kpI dolp1 || reverseFaults jp dolp1 then
          Sys.crash
        fendcore.modify (EditSteps.undoAddedTable · tableDol jp kpI)
      -- Account for possible backward motion of target for restoration of
      -- saved deleted lines.
      if (← unddel.get) ≥ jp then
        unddel.modify (EditSteps.undoAddedUnddel · jp kpI)
    -- For the case where no lines are restored, dot is the line before
    -- the first line deleted.
    let added := EditSteps.undoAddedPos newdol dotI jp kpI
    -- Now put the deleted lines, if any, back where they were.
    -- Basic operation is: dol+1,unddol m unddel
    if (← undkind.get) == UNDPUT then
      unddel.set ((← getUndap1) - 1)
      squish
    let ud ← unddel.get
    let jp := ud + 1
    let kp ← unddol.get
    let d ← dol.get
    let i := kp - d
    if i > 0 then
      if jp != dolp1 then
        -- reverse(jp, dolp1); reverse(dolp1, kp + 1); reverse(jp, kp + 1);
        if reverseFaults jp dolp1 || reverseFaults dolp1 (kp + 1) || reverseFaults jp (kp + 1) then
          Sys.crash
        fendcore.modify (EditSteps.undoSavedTable · tableDol kp ud)
      -- Account for possible forward motion of the target for restoration
      -- of the deleted lines.
      if (← getUndap1) ≥ jp then
        setUndap1I (EditSteps.undoSavedUndap1 (← getUndap1) d kp ud)
    -- Dot is the first resurrected line.
    -- Clean up so we are invertible
    let saved := EditSteps.undoSavedPos added d kp ud (← getUndap1)
    let mut dotI := saved.dot
    unddel.set saved.unddel
    -- `undap1 = jp`: below `zero` after a `delete` of a range starting below
    -- `zero` (`%d 2` in the state above)
    setUndap1I saved.undap1
    setUndap2 saved.undap2
    dol.set saved.newdol
    netchHAD cnt
    if (← undkind.get) == UNDALL then
      dotI := ((← undadot.get : Nat) : Int)
      undadot.set newadot
    else
      undkind.set UNDCHANGE
    -- Defensive programming - after a munged undadot.  Also handle empty
    -- buffer case.  (`dot` below `zero` that survives the test equals `dol`;
    -- it is stored as `zero`, which the next command's `dot <= zero` test
    -- turns into `zero` as well, ex_cmds.c:118.)
    let dl ← dol.get
    if (dotI ≤ 0 || dotI > dl) && dotI != dl then
      dotI := ((← one.get : Nat) : Int)
    dot.set dotI.toNat

/-! ### Macro tables

`struct maps *mp` is a `MapSel`.  The reference's scans
`for (slot = 0; mp[slot].mapto; slot++)` are not bounded by `MAXNOMACS`: with
a completely full table they run on into the objects that follow it in
memory (the next tables, then `ldisc` behind `abbrevs`).  That static layout
is modelled in one place, `mapsGet`/`mapsModify` of `Vi.G.Tty` (UB-CMDSUB-5,
BUF-abbrevs); `mpGet`/`mpModify` only select the start table. -/

/-- Start index of `mp` for `mapsGet`/`mapsModify`. -/
private def mapStart : MapSel → Nat
  | .arrows => 0
  | .immacs => 1
  | .abbrevs => 2

/-- `mp[i]` (read). -/
private def mpGet (mp : MapSel) (i : Nat) : ViM MapEnt :=
  mapsGet (mapStart mp) i

/-- `mp[i]` (update). -/
private def mpModify (mp : MapSel) (i : Nat) (f : MapEnt → MapEnt) : ViM Unit :=
  mapsModify (mapStart mp) i f

/-- LIM-EX-011: the frozen frame of `mapcmd` after the stores of the `lhs`
loop (and of the `rhs` loop when given): `lhs` at offset 0, `rhs` at 112, the
canary at 216..223.  Returns the frame and whether the canary changed (its
byte 216 is NUL, the others are random, so any store there changes it). -/
private def mapFrame (lhsb : ByteArray) (rhsb : Option ByteArray) : ByteArray × Bool := Id.run do
  -- the stores themselves are kept even beyond the frame (the C strings are
  -- read back from there before mapcmd returns)
  let size := max 224 (max (lhsb.size + 1) (112 + (rhsb.map (·.size)).getD 0 + 1))
  let mut f := ByteArray.mk (Array.replicate size (0 : UInt8))
  let mut hit := false
  let mut stores : Array (Nat × UInt8) := #[]
  for i in [0:lhsb.size] do
    stores := stores.push (i, lhsb.get! i)
  stores := stores.push (lhsb.size, 0)
  if let some r := rhsb then
    for i in [0:r.size] do
      stores := stores.push (112 + i, r.get! i)
    stores := stores.push (112 + r.size, 0)
  for (p, v) in stores do
    f := f.set! p v
    if p > 216 then
      hit := true
  return (f, hit || f.get! 216 != 0)

/-- `__stack_chk_fail` as `cmdmac` returns with a changed canary: glibc writes its message to standard error and the process dies from SIGABRT
(D-008 class 1). -/
private def stackSmash : ViM Unit := do
  let msg := b!"*** stack smashing detected ***: terminated\n"
  discard <| Sys.write 2 msg 0 msg.size.toUSize
  Sys.crash Sys.SIGABRT

/-- `addmac` as `mapcmd` calls it.  `tooLong`: the texts went past the buffers of
the original so far that it aborts as `mapcmd` returns (LIM-EX-011).  The errors of
`addmac` come first, as in the original; then, instead of the abort, the mappings
are put back and the command fails. -/
private def addmacChecked (src dest dname : Option ByteArray) (mp : MapSel)
    (tooLong : Bool) : ViM Unit := do
  if !tooLong then
    addmac src dest dname mp
    return
  let arrows0 ← arrows.get
  let immacs0 ← immacs.get
  let abbrevs0 ← abbrevs.get
  let msnext0 ← msnext.get
  let imsnext0 ← imsnext.get
  addmac src dest dname mp
  arrows.set arrows0
  immacs.set immacs0
  abbrevs.set abbrevs0
  msnext.set msnext0
  imsnext.set imsnext0
  error (b!"Too much macro text")

/-- ex_cmdsub.c:1212 `mapcmd` — map command: `map src dest`.

UB-CMDSUB-4 / LIM-EX-011: `char lhs[100], rhs[100]` are filled without a
bounds check.  The port models the frozen binary's frame (`mapFrame`): `rhs`
lies 112 bytes after `lhs` and the stack-protector canary 104 bytes after
`rhs` (its first byte is NUL).  So an `lhs` of up to 111 and an `rhs` of up
to 104 characters work, an `lhs` of 112.. characters is continued by the
`rhs` text, and when the stores changed the canary the original aborts as
`mapcmd` returns normally (an `error()` before the return unwinds without the
check, RV12.L.LX011.*).  Since 1.0.4 a deliberate difference: where the original
aborts, the port gives "Too much macro text", and the tables of mappings stay as
they were before the command.  Stores beyond the frame on an error path are
outside the recorded domain (REF-UB-RV12-2).

A character is stored as a C `char` (`*p++ = c`), so an `EOF` read after
`^V` becomes the byte 0377. -/
forward_impl mapcmd := fun un ab => do
  let mut mp : MapSel := .arrows
  if ab then
    mp := .abbrevs
  else
    if (← exclam) then
      mp := .immacs
  if (← skipend) then
    -- print current mapping values
    if (← peekchar) != EOF then
      ignchar
    if un then
      error (b!"Missing lhs")
    if (← inopen.get) != 0 then
      pofix
    let mut i : Nat := 0
    repeat
      let e ← mpGet mp i
      if e.mapto.isNone then
        break
      if e.cap.isSome then
        lprintf (b!"%s") #[fmtOpt e.descr]
        discard <| putchar (ch '\t')
        lprintf (b!"%s") #[fmtOpt e.cap]
        discard <| putchar (ch '\t')
        lprintf (b!"%s") #[fmtOpt e.mapto]
        putNFL
      i := i + 1
    return

  discard skipwh
  let mut lhsb : ByteArray := ByteArray.empty
  repeat
    let mut c ← getchar
    if c == CTRL (ch 'v') then
      c ← getchar
    else if !un && any c (b!" \t") then
      -- End of lhs
      break
    else
      let e ← endcmd c
      if e && c != ch '"' then
        ungetchar c
        if un then
          newline
          let (f, smashed) := mapFrame lhsb none
          addmacChecked (some (cstrFrom f 0)) none none mp smashed
          return
        else
          error (b!"Missing rhs")
    lhsb := lhsb.push (tochar c)
  let mut lhs := cstr lhsb

  if (← skipend) then
    error (b!"Missing rhs")
  let mut rhsb : ByteArray := ByteArray.empty
  repeat
    let mut c ← getchar
    if c == CTRL (ch 'v') then
      c ← getchar
    else
      let e ← endcmd c
      if e && c != ch '"' then
        ungetchar c
        break
    rhsb := rhsb.push (tochar c)
  let (frame, smashed) := mapFrame lhsb (some rhsb)
  lhs := cstrFrom frame 0
  let rhs := cstrFrom frame 112
  newline
  -- Special hack for function keys: #1 means key f1, etc.
  -- If the terminal doesn't have function keys, we just use #1.
  let mut dname := lhs
  if cget lhs 0 == 0x23 then
    let k := cget lhs 1
    let fnkey ← fkey (schar k - ch '0')
    let funkey := cstr ((ByteArray.empty.push 0x66).push k)
    match fnkey with
    | some s => lhs := lcpy s 100
    | none => pure ()
    dname := funkey
  else
    dname := lhs
  -- UB-CMDSUB-6 inside this frame: for map!/ab the tail-recursion test of
  -- addmac1 compares `lhs` with the bytes at rhs + strlen(rhs) - strlen(lhs),
  -- i.e. with the frame in front of `rhs` (RV12.L.LX011.LHS-120-TAIL).
  if mp != .arrows && lhs.size > rhs.size && 112 + rhs.size ≥ lhs.size then
    if cstrFrom frame (112 + rhs.size - lhs.size) == lhs then
      error (b!"No tail recursion")
  addmacChecked (some lhs) (some rhs) (some dname) mp smashed

/-- ex_cmdsub.c:1306 `intmac` (static) — create the integer version of a
macro string, for processing in visual mode.  `imapspace` cannot overflow
because an earlier overflow for `mapspace` would have been detected already.
Result: the characters of `cp` (without the terminating 0, which is counted
in `imsnext` like the others). -/
private def intmac (cp : ByteArray) : ViM (Array Int) := do
  let mut out : Array Int := #[]
  let mut off : Nat := 0
  repeat
    let (c, n) ← nextc cp off
    imsnext.modify (· + 1)
    if c == 0 then
      break
    out := out.push c
    off := off + n
  return out

/-- ex_cmdsub.c:1330 `addmac1` — add a macro definition to those that already
exist.  The sequence of chars "src" is mapped into "dest".  If src is already
mapped into something this overrides the mapping.  There is no recursion.
Unmap is done by using NOSTR for dest.  Dname is what to show in listings.
mp is the structure to affect (arrows, etc).

* `src[0] == dest[strlen(dest)-1]` with an empty `dest` (no call site) reads
  the byte in front of the string in C; the port skips the test.
* UB-CMDSUB-6: `eq(src, dest+strlen(dest)-strlen(src))` with `src` longer
  than `dest` compares against bytes in front of `dest` (stack or read-only
  data, depending on the caller).  The strings can only be equal if `dest`
  is a proper suffix of `src` *and* those foreign bytes happen to equal the
  rest of `src`; the port answers "not equal".
* `strlen(dname)` in the size check with a null `dname` and a non-null
  `dest` (no call site) would crash in C; the port counts 0.
* The first block dereferences `src`; every caller that can reach it passes
  a non-null `src`. -/
forward_impl addmac1 := fun src dest dname mp force => do
  let src := src.map cstr
  let dest := dest.map cstr
  let dname := dname.map cstr
  match dest with
  | some d =>
    if mp == .arrows && !force then
      -- Make sure user doesn't screw himself
      let s := src.getD ByteArray.empty
      -- Prevent tail recursion.  We really should be checking to see if src
      -- is a suffix of dest but this makes mapping involving escapes that is
      -- reasonable mess up.
      if cget s 1 == 0 && d.size > 0 && cget s 0 == cget d (d.size - 1) then
        error (b!"No tail recursion")
      -- We don't let the user rob himself of ":", and making multi char
      -- words is a bad idea so we don't allow it.  Note that if user sets
      -- mapinput and maps all of return, linefeed, and escape, he can screw
      -- himself.  This is so weird I don't bother to check for it.
      let alpha ← isalpha (cgetI s 0)
      if (alpha && cget s 1 != 0) || any (schar (cget s 0)) (b!":") then
        error (b!"Too dangerous to map that")
    else
      -- check for tail recursion in input mode: fussier
      match src with
      | some s =>
        if s.size ≤ d.size && beq s (d.extract (d.size - s.size) d.size) then
          error (b!"No tail recursion")
      | none => pure ()
  | none => pure ()
  -- If the src were null it would cause the dest to be mapped always
  -- forever.  This is not good.
  if !force && (match src with | none => true | some s => s.size == 0) then
    error (b!"Missing lhs")

  -- see if we already have a def for src
  let mut zer : Int := -1
  let mut slot : Nat := 0
  repeat
    let e ← mpGet mp slot
    if e.mapto.isNone then
      break
    if e.cap.isSome then
      if eq src e.cap || eq src e.mapto then
        break  -- if so, reuse slot
    else
      zer := slot  -- remember an empty slot
    slot := slot + 1

  let e ← mpGet mp slot
  match dest with
  | none =>
    -- unmap
    if e.cap.isSome then
      mpModify mp slot fun e => { e with cap := none, descr := none }
    else
      error (b!"Not mapped|That macro wasn't mapped")
    return
  | some d =>
    -- reuse empty slot, if we found one and src isn't already defined
    if zer ≥ 0 && e.mapto.isNone then
      slot := zer.toNat

    -- if not, append to end
    if slot ≥ MAXNOMACS then
      error (b!"Too many macros")
    -- `if (msnext == 0) msnext = mapspace;` — first time: the counter is
    -- already 0.
    -- Check is a bit conservative, we charge for dname even if reusing src
    let srclen := match src with | some s => s.size | none => 0
    let dnlen := match dname with | some n => n.size | none => 0
    if (← msnext.get) + d.size + srclen + dnlen + 3 > MAXCHARMACS then
      error (b!"Too much macro text")
    let sl := slot
    match src with
    | some s =>
      mpModify mp sl fun e => { e with cap := some s }
      msnext.modify (· + s.size + 1)  -- plus 1 for null on the end
      let ic ← intmac s
      mpModify mp sl fun e => { e with icap := some ic }
    | none =>
      mpModify mp sl fun e => { e with cap := none }
    mpModify mp sl fun e => { e with mapto := some d }
    msnext.modify (· + d.size + 1)
    match dname with
    | some n =>
      mpModify mp sl fun e => { e with descr := some n }
      msnext.modify (· + n.size + 1)
    | none =>
      -- default descr to string user enters
      mpModify mp sl fun e => { e with descr := src }

/-- REF-UB-V39-1 / TMP-049: the frozen frame of `cmdmac` (`oracle/build/ex_cmdsub.o`):
`char macbuf[BUFSIZ]` at `rbp-0x810`, the stack-protector canary at `rbp-0x8`
= `macbuf[2056..2063]` (`macbuf[2048..2055]` unused padding).  `regbuf` stores
the newline behind every line and the final NUL without its bounds check, so
the trailing empty lines of a register run past `macbuf`.  The canary's low
byte (2056) is NUL and the others are random, so the canary is changed exactly
when the image's final NUL lies at index 2057 or later (the newline then at
2056 or later), i.e. when the register image without its NUL is 2057 bytes or
longer. -/
private def cmdmacCanaryHit (macbuf : ByteArray) : Bool :=
  macbuf.size ≥ 2057

/-- ex_cmdsub.c:1432 `cmdmac` — implements macros from command mode.  `c` is
the buffer to get the macro from.

`pk` is a C `short` (`cshort`); `oinglobal` a `bool` (`short`) holding 0..2.

REF-UB-V39-1 (D-008 class 1): when `regbuf`'s unchecked stores changed the
canary (`cmdmacCanaryHit`) and `cmdmac` returns normally, after the macro's
commands ran, the process dies in `__stack_chk_fail` (`stackSmash`).  An
`error()` out of the macro (or out of `regbuf`) unwinds without the check. -/
forward_impl cmdmac := fun c => do
  lastmac.set (tochar c)
  let oglobp ← globp.get
  let oinglobal ← inglobal.get
  let pk := cshort (← peekc.get)
  peekc.set 0
  if (← inglobal.get) < 2 then
    inglobal.set 1
  let macbuf ← regbuf c BUFSIZ
  let a1 ← addr1v
  let a2 ← addr2v
  for ad in [a1:a2 + 1] do
    pollsig
    globp.set (some (CPtr.ofStr macbuf))
    dot.set ad
    commands true true
  globp.set oglobp
  inglobal.set oinglobal
  peekc.set pk
  if cmdmacCanaryHit macbuf then
    stackSmash

end Vi
