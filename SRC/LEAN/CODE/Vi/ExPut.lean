/-
Port of `ex_put.c` (reference: `oracle/resolved/ex_put.c`) — terminal driving
and line formatting routines.  Basic motion optimizations are done here as
well as formatting of lines (printing of control characters, line numbering
and the like).

Representation notes
* `Outchar`, `Putchar`, `Pline` (ex_put.c:102-104) are tag cells of
  `Vi.G.Ex`; the dispatchers `outchar`, `putchar` (→ `(*Putchar)(c)`) and
  `pline` are implemented here.
* `linb`/`linp` (ex_put.c:346-347): the cell `linb` holds exactly the bytes
  `linb[0 .. linp - linb)`, i.e. the fill pointer `linp` *is* the size of the
  cell (`linp = linb` ↔ empty, `linp >= &linb[63]` ↔ `size ≥ 63`).
* `obuf`/`obp` (ex.h:409, ex_put.c:960): likewise the cell `obuf` of
  `Vi.G.Ex` holds exactly the pending bytes `obuf[0 .. obp - obuf)`; `obp` is
  its size (`obp = obuf` ↔ empty, `obp >= &obuf[sizeof obuf]` ↔
  `size ≥ BUFSIZ`).  No other file refers to either variable.
* C integer division/remainder truncate towards zero: `Int.tdiv`/`Int.tmod`
  (columns can be negative: `UKCOL`).
* The termcap library's `tputs` is the dispatcher `tputs` below
  (`Sys.tputs` yields the bytes, which are fed to the selected callback).

Signals (PORTING.md §5): `flusho` is the output-flush poll point; `sTTY`
restarts an interrupted `tcsetattr` after polling.
-/
import CODE.Vi.Basic
import CODE.Vi.Sys
import CODE.Vi.CStr
import CODE.Vi.G
import CODE.Vi.H.Printf
import CODE.Vi.H.ExSubr
import CODE.Vi.H.ExCmds2
import CODE.Vi.H.ExPut
import CODE.Vi.H.ExTty
import CODE.Vi.H.ExVput

namespace Vi

/-! ### private helpers (C conversions) -/

/-- C conversion `int` → `char` → byte: the low 8 bits. -/
private def lowByte (c : Int) : UInt8 := (c % 256).toNat.toUInt8

/-- C conversion of a (signed) `char` to `int`: bytes ≥ 0200 are negative. -/
private def scharI (b : UInt8) : Int :=
  if b ≥ 128 then (b.toNat : Int) - 256 else (b.toNat : Int)

/-- C conversion `int` → 32-bit argument of the OS adapter. -/
private def u32 (v : Int) : UInt32 :=
  -- `Int.toInt32` wraps modulo 2^32 like `% 4294967296` but stays in machine
  -- integers (2^32 is a big `Int`: the `%` went through GMP on every call)
  v.toInt32.toUInt32

/-- The termcap library's `tgoto(cap, col, line)`; `tgoto(NULL, …)` is NULL
(verified against libtinfo). -/
private def tgotoS (cap : Option ByteArray) (col line : Int) : ViM (Option ByteArray) := do
  match cap with
  | none => return none
  | some s => return some (← Sys.tgoto s (u32 col) (u32 line))

/-! ### the output indirection (ex_put.c:93-126) -/

/-- `tputs(cp, affcnt, outc)` of the termcap library (no C file of the editor
defines it).  `Sys.tputs` returns the bytes the library passes to its output
function for the reference's `ospeed`/`PC`; the library passes each one as a
plain (signed) `char` converted to `int` (verified with a probe against
libtinfo 6.4: bytes ≥ 0200 arrive negative), which the callbacks observe
(`putch` drops such a byte in a multibyte locale). -/
forward_impl tputs := fun cp affcnt outc => do
  match cp with
  | none => return ()
  | some s =>
    let bytes ← Sys.tputs s (u32 affcnt) (u32 (← ospeed.get)) (← PC.get).toUInt32
    for b in bytes do
      let c := scharI b
      match outc with
      | .putch => discard <| putch c
      | .plodput => discard <| plodput c
      | .countnum => discard <| countnum c
      | .vputch => discard <| vputch c

/-- ex.h:456 `outchar(c)` — `(*Outchar)(c)`. -/
forward_impl outchar := fun c => do
  match ← Outchar.get with
  | .termchar => termchar c
  | .vputchar => vputchar c
  | .vinschar => vinschar c
  | .qcount => qcount c

/-- ex.h:458 `pline(no, max)` — `(*Pline)(no, max)`. -/
forward_impl pline := fun no max => do
  match ← Pline.get with
  | .normline => normline no max
  | .numbline => numbline no max

/-- ex_put.c:107 `setlist(t)`. -/
forward_impl setlist := fun t => do
  listf.set t
  let P ← Putchar.get
  Putchar.set (if t then .listchar else .normchar)
  return P

/-- ex_put.c:118 `setnumb(t)`. -/
forward_impl setnumb := fun t => do
  numberf.set t
  let P ← Pline.get
  Pline.set (if t then .numbline else .normline)
  return P

/-- ex_put.c:133 `listchar(c)` — format c for list mode; leave things in
common with normal print mode to be done by normchar. -/
forward_impl listchar := fun c => do
  let mut c := c
  if c &&& MULTICOL != 0 then
    c := c &&& ~~~MULTICOL
    if c == 0 then
      return MULTICOL
  let quote ← QUOTE.get
  c := c &&& ((← TRIM.get) ||| quote)
  if c == 9 || c == 8 then
    -- case '\t': case '\b':
    c := ctlof c
    discard <| outchar 94
  else if c == 10 then
    -- case '\n':
    pure ()
  else
    -- default:
    if c == ((10 : Int) ||| quote) then
      discard <| outchar 36
    if c &&& quote == 0 then
      if (!(← printable c) && c != 10) || c == DELETE then
        c ← printof c
  normchar c

/-- ex_put.c:174 `normchar(c)` — format c for printing.  Handle funnies of
upper case terminals and crocky hazeltines which don't have ~.
`tolower(c)` (ex_put.c:219) is the single-byte C function applied to a
character that `xisupper` accepted: in a multibyte locale `c` may exceed 255,
which is outside the domain of `tolower` (glibc returns it unchanged). -/
forward_impl normchar := fun c => do
  let mut c := c
  if c == 126 && (← xHZ.get) then
    discard <| normchar 92
    c := 94
  if c &&& MULTICOL != 0 then
    c := c &&& ~~~MULTICOL
    if c == 0 then
      return MULTICOL
  let trim ← TRIM.get
  let quote ← QUOTE.get
  c := c &&& (trim ||| quote)
  let u := c &&& trim
  if c &&& quote != 0 then
    if c == ((32 : Int) ||| quote) || c == ((8 : Int) ||| quote) then
      pure ()
    else if c == quote then
      return c
    else
      c := c &&& trim
  else
    if !(← printable c) && (u != 8 || !(← OS.get)) && u != 10 && u != 9 then
      c ← printof u
    else
      c := u
      if ← UPPERCASE.get then
        if ← xisupper c then
          discard <| outchar 92
          c ← tolower c
        else
          let colp := b!"({)}!|^~'`"
          let mut i := 0
          -- while (*colp++) if (c == *colp++) { …; c = colp[-2]; break; }
          while cget colp i != 0 do
            i := i + 1
            let second := cgetI colp i
            i := i + 1
            if c == second then
              discard <| outchar 92
              c := cgetI colp (i - 2)
              break
  discard <| outchar c
  return c

/-- ex_put.c:245 `slobber(c)` — given c at the beginning of a line, determine
whether the printing of the line will erase or otherwise obliterate the
prompt which was printed before.  If it won't, do it now. -/
forward_impl slobber := fun c => do
  shudclob.set false
  if c == 9 then
    if (← Putchar.get) == .listchar then
      return
  else if c == 32 || c == 0 then
    pure ()
  else
    return
  if ← OS.get then
    return
  flush
  discard <| putch 32
  let bc ← BC.get
  if bc.isSome then
    tputs bc 0 .putch
  else
    discard <| putch 8

/-- ex_put.c:277 `numbline(i, max)` — print a line with a number. -/
forward_impl numbline := fun i max => do
  if ← shudclob.get then
    slobber 32
  let max := max - (← ex_printf (b!"%6d  ") #[.int i])
  if max > 0 then
    vcntcol.set ((← value NUMBER) <<< (3 : Nat))
  normline 0 max

/-! ### `normline` fast path (no C counterpart)

A run of plain characters is handled by one pure loop instead of the
per-character `putchar → normchar → outchar → qcount/vputchar` chain.  A
character is plain when every branch of that chain is decided the same way
for it: a byte `1 ≤ c < 0200` other than a tab that `printable` accepts
(`isprint`/`iswprint`, the same native calls), not `~` on a Hazeltine,
`Putchar == normchar`, no `UPPERCASE`, `TRIM|QUOTE` keeps the low 7 bits and
`QUOTE` has none of them (both locale settings of `Vi.Ex`).  Then:

* `qcount(c)` sets `lastsc = 1` and `vcntcol = cshort(vcntcol + 1)` (`colsc`
  is 1 for such a byte; the filler loop cannot run).  The run stops before a
  character for which `vcntcol + 1 ≥ max` (the `@` exit of `normline`) or
  `vcntcol` would leave the `short` range.
* With `Outchar == vputchar` (visual redraw), `vputchar(c)` reduces to its
  "same character already on the screen" exits when `splitw == 0` (no
  `pofix`), `destcol < WCOLS` (no wrap; the multicolumn tilde test of a
  1-column character is false), `destline ≤ WBOT` (no `vrollup`), the row
  exists and the cell lies inside the image: a space on a never-displayed
  cell (`cell & QUOTE`, not `insmode`, not `IN`, no hardcopy without
  overstrike) stores 32; otherwise, if `cell & TRIM == c` (not `insmode`, no
  hardcopy without overstrike), the cell is rewritten with `c` unless
  `hold & HOLDPUPD`; `destcol` advances by one.  Otherwise, with the same
  conditions, a cell without `MULTICOL`, the cursor already at the position
  (`outline == destline`, `outcol == destcol`: no `vgoto`, and the
  "backwards looking optimization" cannot apply) and no overstrike erase
  (`EO && (OS || UL && '_')`), `vputchar_def` sets `rubble` if the cell
  held something other than 0 or a space, stores `c` (unless
  `hold & HOLDPUPD`), appends `c` to `obuf` (`vputc` = `putch`, which
  flushes only when the buffer reaches `BUFSIZ`: the run stops before
  that) and advances `outcol` and `destcol`; the run stops before a
  character after which `XN` would emit CR LF.  Any other case ends the run
  and the character goes through the general code.

Nothing inside a run flushes, polls signals or reads the variables the run
updates, so `vcntcol`, `lastsc`, `destcol`, `outcol`, `rubble`, `vcolbp`,
the image and the output buffer are stored once at the end of the run with
the values (and the buffered bytes, in order) the per-character code leaves
behind.  The run constants are read again at the start of every run (the
general code between runs may change them). -/

/-- Constants of one fast run. -/
private structure NormFast where
  max : Int
  wcols : Int
  mb : Bool
  xHZ : Bool
  trim : UInt32
  quote : UInt32
  holdPupd : Bool
  /-- `!insmode && (state != HARDOPEN || OS)` (vputchar_def's same-character test). -/
  sameOk : Bool
  /-- `sameOk && !IN` (vputchar's space test). -/
  spaceOk : Bool
  /-- `vtube[destline]`. -/
  row : Nat
  /-- `EO`, `OS`, `UL`, `XN` (the output path of `vputchar_def`). -/
  eo : Bool := false
  os : Bool := false
  ul : Bool := false
  xn : Bool := false

/-- `MULTICOL` as a mask. -/
private def MULTICOL32 : UInt32 := 0x40000000

/-- `a & m` for a cell value and a mask `< 2^31`. -/
@[inline] private def landCell (a : Int) (m : UInt32) : Int :=
  if 0 ≤ a && a < 2147483648 then ((a.toNat.toUInt32) &&& m).toNat else a &&& (m.toNat : Int)

/-- The byte is plain (see the section comment). -/
@[inline] private def nfPlain (k : NormFast) (b : UInt8) : Bool :=
  b != 0 && b < 128 && b != 9 && !(b == 126 && k.xHZ) &&
    (if k.mb then Sys.iswclassRaw 0 b.toUInt32 else Sys.isclassRaw 0 b.toUInt32)

/-- `vcntcol + 1` stays a `short` and below `max`. -/
@[inline] private def nfRoom (k : NormFast) (v : Int) : Bool :=
  -32768 ≤ v && v < 32766 && v + 1 < k.max

/-- Fast run with `Outchar == qcount`: `(cp, vcntcol)` behind the run. -/
private partial def nfQ (k : NormFast) (lb : ByteArray) (cp : Nat) (v : Int) : Nat × Int :=
  if nfPlain k (cget lb cp) && nfRoom k v then nfQ k lb (cp + 1) (v + 1) else (cp, v)

/-- The state a `vputchar` run updates. -/
private structure NfState where
  vt : Array Int
  ob : ByteArray
  cp : Nat
  v : Int
  dc : Int
  oc : Int
  rubble : Bool
  deriving Inhabited

/-- Fast run with `Outchar == vputchar`: the state behind the run. -/
private partial def nfV (k : NormFast) (lb : ByteArray) (vt : Array Int) (ob : ByteArray) (cp : Nat)
    (v dc oc : Int) (rub : Bool) : NfState :=
  let b := cget lb cp
  if nfPlain k b && nfRoom k v && 0 ≤ dc && dc < k.wcols then
    let tp := k.row + dc.toNat
    if h : tp < vt.size then
      let cell := vt[tp]
      let c : Int := b.toNat
      let d := landCell cell k.trim
      if b == 32 && k.spaceOk && landCell cell k.quote != 0 then
        nfV k lb (vt.set tp 32) ob (cp + 1) (v + 1) (dc + 1) oc rub
      else if k.sameOk && d == c then
        let vt := if k.holdPupd then vt else vt.set tp c
        nfV k lb vt ob (cp + 1) (v + 1) (dc + 1) oc rub
      else if k.sameOk && oc == dc && landCell d MULTICOL32 == 0 && ob.size + 1 < BUFSIZ &&
          !(k.xn && (oc + 1).tmod k.wcols == 0) then
        -- vputchar_def's output path with the cursor already in place
        let over := d != 0 && d != 32
        if over && k.eo && (k.os || (k.ul && (b == 95 || d == 95))) then
          { vt, ob, cp, v, dc, oc, rubble := rub }
        else
          let vt := if k.holdPupd then vt else vt.set tp c
          nfV k lb vt (ob.push b) (cp + 1) (v + 1) (dc + 1) (oc + 1) (rub || over)
      else { vt, ob, cp, v, dc, oc, rubble := rub }
    else { vt, ob, cp, v, dc, oc, rubble := rub }
  else { vt, ob, cp, v, dc, oc, rubble := rub }

/-- Try a fast run of `normline` (`max > 0`) from `cp`; `some (cp', vcntcol)`
if at least one character was handled (state already stored). -/
private def normlineFast (lb : ByteArray) (cp : Nat) (max : Int) : ViM (Option (Nat × Int)) := do
  if (← Putchar.get) != .normchar || (← UPPERCASE.get) then
    return none
  let oc ← Outchar.get
  if oc != .qcount && oc != .vputchar then
    return none
  let trim ← TRIM.get
  let quote ← QUOTE.get
  unless 0 ≤ trim && trim < 2147483648 && 0 ≤ quote && quote < 2147483648 do
    return none
  let trim32 := trim.toNat.toUInt32
  let quote32 := quote.toNat.toUInt32
  unless (trim32 ||| quote32) &&& 127 == 127 && quote32 &&& 127 == 0 do
    return none
  let v0 ← vcntcol.get
  let k0 : NormFast :=
    { max, wcols := 0, mb := (← mb_cur_max.get) > 1, xHZ := ← xHZ.get, trim := trim32,
      quote := quote32, holdPupd := false, sameOk := false, spaceOk := false, row := 0 }
  if oc == .qcount then
    let (cp', v) := nfQ k0 lb cp v0
    if cp' == cp then
      return none
    vcntcol.set v
    lastsc.set 1
    vcolbp.set (some ((cp' - 1 : Nat) : Int))
    return some (cp', v)
  if (← splitw.get) != 0 then
    return none
  let dl ← destline.get
  if dl > (← WBOT.get) then
    return none
  let some row ← vtube_row dl | return none
  let os ← OS.get
  let sameOk := !(← insmode.get) && ((← state.get) != HARDOPEN || os)
  let k : NormFast :=
    { k0 with wcols := ← WCOLS.get, holdPupd := ((← hold.get) &&& HOLDPUPD) != 0, sameOk,
              spaceOk := sameOk && !(← IN.get), row, eo := ← EO.get, os, ul := ← UL.get,
              xn := ← XN.get }
  let dc0 ← destcol.get
  let oc0 ← outcol.get
  let oc0 := if (← outline.get) == dl then oc0 else -1  -- no output unless on the line
  let vt ← vtube0.swap #[]
  let ob ← obuf.swap ByteArray.empty
  let r := nfV k lb vt ob cp v0 dc0 oc0 false
  vtube0.set r.vt
  obuf.set r.ob
  if r.cp == cp then
    return none
  vcntcol.set r.v
  lastsc.set 1
  destcol.set r.dc
  if r.oc != oc0 then
    outcol.set r.oc
  if r.rubble then
    rubble.set true
  vcolbp.set (some ((r.cp - 1 : Nat) : Int))
  return some (r.cp, r.v)

/-- ex_put.c:293 `normline(unused, max)` — normal line output, no numbering.
`linebuf` is re-read for every character like the C loop does (`qcolumn`
cuts the line in place before calling `pline`).  Runs of plain characters
take `normlineFast` (same state and buffered output). -/
forward_impl normline := fun _unused max => do
  let mut ovc : Int := -1
  let mut ret : Int := 0
  if ← shudclob.get then
    slobber (cgetI (← linebuf.get) 0)
  let mut cp : Nat := 0
  vcolbp.set (some 0)
  repeat
    let lb ← linebuf.get
    if cget lb cp == 0 || max == 0 then
      break
    if max > 0 then
      if let some (cp', v) ← normlineFast lb cp max then
        cp := cp'
        ovc := v
        continue
    vcolbp.set (some (cp : Int))
    let (c, n) ← nextc lb cp
    cp := cp + n
    if max > 0 then
      if (← Outchar.get) != .qcount then
        let OO ← Outchar.get
        Outchar.set .qcount
        discard <| putchar c
        Outchar.set OO
      else
        discard <| putchar c
      if ((← vcntcol.get) - 1).tmod (← WCOLS.get) == 0 && (← lastsc.get) > 1 then
        vcntcol.modify (· + 1)
      if (← vcntcol.get) ≥ max then
        discard <| putchar 64
        vcntcol.set (ovc + 1)
        lastsc.set 1
        ret := 1
        break
      ovc ← vcntcol.get
      if (← Outchar.get) != .qcount then
        discard <| putchar c
    else
      discard <| putchar c
  if (← inopen.get) == 0 then
    discard <| putchar ((10 : Int) ||| (← QUOTE.get))
  return ret

/-- ex_put.c:346 `linb` — the small line buffer (`char linb[66+MB_LEN_MAX]`)
together with its fill pointer `linp` (ex_put.c:347): the cell holds the bytes
stored so far, `linp - linb` is its size. -/
initialize linb : Cell ByteArray ← Cell.new ByteArray.empty

/-- ex_put.c:355 `phadnl` — records when we have already had a complete line
ending with \n.  If another line starts without a flush, and the terminal
suggests it, we switch into -nl mode so that we can send linefeeds to avoid
a lot of spacing. -/
initialize phadnl : Cell Bool ← Cell.new false

/-- ex_put.c:361 `putchar(c)` — indirect to current definition of putchar. -/
forward_impl putchar := fun c => do
  let mut c := c
  if c &&& MULTICOL != 0 then
    c := c &&& ~~~MULTICOL
    if c == 0 then
      return MULTICOL
  match ← Putchar.get with
  | .normchar => discard <| normchar c
  | .listchar => discard <| listchar c
  return c

/-- ex_put.c:379 `termchar(c)` — termchar routine for command mode.  Watch for
possible switching to -nl mode.  Otherwise flush into next level of buffering
when small buffer fills or at a newline. -/
forward_impl termchar := fun c => do
  if (← pfast.get) == 0 && (← phadnl.get) then
    pstart
  if c == 10 then
    phadnl.set true
  else if (← linb.get).size ≥ 63 then
    flush1
  if (← mb_cur_max.get) > 1 && c &&& ~~~(0o177 : Int) != 0 then
    let (n, mb) ← wctomb (c &&& (← TRIM.get))
    let mut i : Nat := 0
    while (i : Int) < n do
      let b := cget mb i
      linb.modify (·.push b)
      i := i + 1
  else
    linb.modify (·.push (lowByte c))
  if (← linb.get).size ≥ 63 then
    fgoto
    flush1
  return c

/-- ex_put.c:406 `flush2()`. -/
forward_impl flush2 := do
  fgoto
  flusho
  pstop

/-- ex_put.c:415 `flush()`. -/
forward_impl flush := do
  flush1
  flush2

/-- ex_put.c:428 `flush1()` — flush from small line buffer into output buffer.
Work here is destroying motion into positions, and then letting fgoto do the
optimized motion.  (`*linp = 0` is the end of the cell; the scan also stops
at a NUL byte stored by `termchar(0)`, as in C.) -/
forward_impl flush1 := do
  let lb ← linb.get
  let mut lp : Nat := 0
  while cget lb lp != 0 do
    let (c0, n0) ← nextc lb lp
    lp := lp + n0
    if c0 == 13 then
      -- case '\r':
      destline.set ((← destline.get) + (← destcol.get).tdiv (← TCOLUMNS.get))
      destcol.set 0
    else if c0 == 8 then
      -- case '\b':
      if (← destcol.get) != 0 then
        destcol.modify (· - 1)
    else if c0 == 32 then
      -- case ' ':
      destcol.modify (· + 1)
    else if c0 == 9 then
      -- case '\t':
      let dc ← destcol.get
      destcol.set (dc + (← value TABSTOP) - dc.tmod (← value TABSTOP))
    else if c0 == 10 then
      -- case '\n':
      let dc ← destcol.get
      let tc ← TCOLUMNS.get
      destline.set ((← destline.get) + dc.tdiv tc + 1)
      if dc != 0 && dc.tmod tc == 0 then
        destline.modify (· - 1)
      destcol.set 0
    else
      -- default:
      fgoto
      let mut c := c0
      repeat
        if !(← AM.get) && (← outcol.get) == (← TCOLUMNS.get) then
          fgoto
        c := c &&& (← TRIM.get)
        discard <| putch c
        if c == 8 then
          outcol.modify (· - 1)
          destcol.modify (· - 1)
        else if ← printable c then
          let n ← colsc c
          outcol.modify (· + n)
          destcol.modify (· + n)
          if (← XN.get) && (← outcol.get).tmod (← TCOLUMNS.get) == 0 then
            discard <| putch 13
            discard <| putch 10
        let (c1, n1) ← nextc lb lp
        c := c1
        lp := lp + n1
        if c == 32 || !(← printable c) then
          break
      -- --lp: one byte back, whatever the length of the last character
      lp := lp - 1
  linb.set ByteArray.empty

/-- ex_put.c:507 `plodcnt` — remaining character budget of `plod`. -/
initialize plodcnt : Cell Int ← Cell.new 0

/-- ex_put.c:507 `plodflg` — nonzero while `plod` only computes a cost. -/
initialize plodflg : Cell Int ← Cell.new 0

/-- ex_put.c:517 `plodput(c)`. -/
forward_impl plodput := fun c => do
  if (← plodflg.get) != 0 then
    plodcnt.modify (· - 1)
  else
    discard <| putch c
  return c

/-- ex_put.c:653-801 — the part of `plod` between the labels `dontcr:` and
`out:` (the vertical and horizontal motions); `goto out` is `return`. -/
private def plodMove : ViM Unit := do
  /- Move down, if necessary, until we are at the desired line -/
  while (← outline.get) < (← destline.get) do
    let j := (← destline.get) - (← outline.get)
    let dp ← DOWN_PARM.get
    if j > (← costDP.get) && dp.isSome then
      /- Win big on Tek 4025 -/
      tputs (← tgotoS dp 0 j) j .plodput
      outline.modify (· + j)
    else
      outline.modify (· + 1)
      let nl ← xNL.get
      if nl.isSome && (← pfast.get) != 0 then
        tputs nl 0 .plodput
      else
        discard <| plodput 10
    if (← plodcnt.get) < 0 then
      return
    if (← NONL.get) || (← pfast.get) == 0 then
      outcol.set 0
  let bt ← BT.get
  let mut k : Int := 0
  if let some s := bt then
    k := cstrlenFrom s 0  /- should probably be cost(BT) and moved out -/
  /- Move left, if necessary, to desired column -/
  while (← outcol.get) > (← destcol.get) do
    if (← plodcnt.get) < 0 then
      return
    if bt.isSome && !(← insmode.get) && (← outcol.get) - (← destcol.get) > 4 + k then
      tputs bt 0 .plodput
      outcol.modify (· - 1)
      let oc ← outcol.get
      outcol.set (oc - oc.tmod (← value HARDTABS))  /- outcol &= ~7; -/
      continue
    let j := (← outcol.get) - (← destcol.get)
    let lp ← LEFT_PARM.get
    if j > (← costLP.get) && lp.isSome then
      tputs (← tgotoS lp 0 j) j .plodput
      outcol.modify (· - j)
    else
      outcol.modify (· - 1)
      let bc ← BC.get
      if bc.isSome then
        tputs bc 0 .plodput
      else
        discard <| plodput 8
  /- Move up, if necessary, to desired row -/
  while (← outline.get) > (← destline.get) do
    let j := (← outline.get) - (← destline.get)
    let upp ← UP_PARM.get
    if upp.isSome && j > 1 then
      /- Win big on Tek 4025 -/
      tputs (← tgotoS upp 0 j) j .plodput
      outline.modify (· - j)
    else
      outline.modify (· - 1)
      tputs (← UP.get) 0 .plodput
    if (← plodcnt.get) < 0 then
      return
  /- Now move to the right, if necessary.  We first tab to as close as we
  can get. -/
  if (← GT.get) && !(← insmode.get) && (← destcol.get) - (← outcol.get) > 1 then
    /- tab to right as far as possible without passing col -/
    let mut i : Int := 0
    repeat
      i ← tabcol (← outcol.get) (← value HARDTABS)
      if i > (← destcol.get) then
        break
      let ta ← TA.get
      if ta.isSome then
        tputs ta 0 .plodput
      else
        discard <| plodput 9
      outcol.set i
    /- consider another tab and then some backspaces -/
    if (← destcol.get) - (← outcol.get) > 4 && i < (← TCOLUMNS.get) &&
        ((← BC.get).isSome || (← BS.get)) then
      let ta ← TA.get
      if ta.isSome then
        tputs ta 0 .plodput
      else
        discard <| plodput 9
      outcol.set i
      /- Back up.  Don't worry about LEFT_PARM because it's never more than
      4 spaces anyway. -/
      while (← outcol.get) > (← destcol.get) do
        outcol.modify (· - 1)
        let bc ← BC.get
        if bc.isSome then
          tputs bc 0 .plodput
        else
          discard <| plodput 8
  /- We've tabbed as much as possible.  If we still need to go further (not
  exact or can't tab) space over.  This is a very common case when moving to
  the right with space. -/
  while (← outcol.get) < (← destcol.get) do
    let j := (← destcol.get) - (← outcol.get)
    let rp ← RIGHT_PARM.get
    if j > (← costRP.get) && rp.isSome then
      tputs (← tgotoS rp 0 j) j .plodput
      outcol.modify (· + j)
    else
      /- move one char to the right.  We don't use ND space because it's
      better to just print the char we are moving over.  There are various
      exceptions, however.  If !inopen, vtube contains garbage.  If the char
      is a null or a tab we want to print a space.  Other random chars we use
      space for instead, too. -/
      let ol ← outline.get
      let oc ← outcol.get
      let mut i : Int := 32
      if (← inopen.get) != 0 && (← vtube_row ol).isSome then
        i ← vtube_get ol oc
        if i == 0 then
          i := 32
        else if i != MULTICOL && !(← printable (i &&& ~~~INVBIT &&& ~~~MULTICOL)) then
          i := 32
      let quote ← QUOTE.get
      if i &&& (quote ||| INVBIT) == quote then  /- mjm: no sign extension on 3B -/
        i := 32
      let nd ← ND.get
      if ((← insmode.get) || i == MULTICOL) && nd.isSome then
        tputs nd 0 .plodput
      else if i == MULTICOL then
        let bc ← BC.get
        if (← BS.get) && bc.isSome then
          tputs bc 0 .plodput
        else
          discard <| plodput 8
        discard <| plodput (← vtube_get ol (oc - 1))
      else
        discard <| plodput i
      if i == MULTICOL then
        outcol.modify (· + 1)
      else
        let w ← colsc (i &&& ~~~MULTICOL)
        outcol.modify (· + w)
    if (← plodcnt.get) < 0 then
      return

/-- ex_put.c:528 `plod(cnt)` — move (slowly) to destination.  Hard thing here
is using home cursor on really deficient terminals.  Otherwise just use
cursor motions, hacking use of tabs and overtabbing and backspace. -/
forward_impl plod := fun cnt => do
  plodcnt.set cnt
  plodflg.set cnt
  let soutcol ← outcol.get
  let soutline ← outline.get
  /- Consider homing and moving down/right from there, vs moving directly
  with local motions to the right spot. -/
  let ho ← HO.get
  if ho.isSome then
    let dc ← destcol.get
    let oc ← outcol.get
    let ht ← value HARDTABS
    let gt ← GT.get
    /- i is the cost to home and tab/space to the right to get to the proper
    column.  This assumes ND space costs 1 char.  So i+destcol is cost of
    motion with home. -/
    let mut i : Int := if gt then dc.tdiv ht + dc.tmod ht else dc
    /- j is cost to move locally without homing -/
    let mut j : Int := 0
    if dc ≥ oc then  /- if motion is to the right -/
      j := dc.tdiv ht - oc.tdiv ht
      if gt && j != 0 then
        j := j + dc.tmod ht
      else
        j := dc - oc
    else
      /- leftward motion only works if we can backspace. -/
      if oc - dc ≤ i && ((← BS.get) || (← BC.get).isSome) then
        i := oc - dc  /- cheaper to backspace -/
        j := oc - dc
      else
        j := i + 1  /- impossibly expensive -/
    /- k is the absolute value of vertical distance -/
    let ol ← outline.get
    let dl ← destline.get
    let mut k := ol - dl
    if k < 0 then
      k := -k
    j := j + k
    /- Decision.  We may not have a choice if no UP. -/
    let up ← UP.get
    if i + dl < j || (up.isNone && dl < ol) then
      /- Cheaper to home.  Do it now and pretend it's a regular local
      motion. -/
      tputs ho 0 .plodput
      outcol.set 0
      outline.set 0
    else
      let ll ← LL.get
      if ll.isSome then
        /- Quickly consider homing down and moving from there.  Assume cost
        of LL is 2. -/
        k := ((← TLINES.get) - 1) - dl
        if i + k + 2 < j && (k ≤ 0 || up.isSome) then
          tputs ll 0 .plodput
          outcol.set 0
          outline.set ((← TLINES.get) - 1)
  else
    /- No home and no up means it's impossible, so we return an incredibly
    big number to make cursor motion win out. -/
    if (← UP.get).isNone && (← destline.get) < (← outline.get) then
      return 500
  let dc ← destcol.get
  let ht ← value HARDTABS
  let i : Int := if (← GT.get) then dc.tmod ht + dc.tdiv ht else dc
  let j : Int := (← outcol.get) - dc
  let ol ← outline.get
  let dl ← destline.get
  /- If we will later need a \n which will turn into a \r\n by the system or
  the terminal, then don't bother to try to \r. -/
  let dontcr1 := ((← NONL.get) || (← pfast.get) == 0) && ol < dl
  /- If the terminal will do a \r\n and there isn't room for it, then we
  can't afford a \r. -/
  let dontcr2 := (← NC.get) && ol ≥ dl
  if !(dontcr1 || dontcr2) then
    /- If it will be cheaper, or if we can't back up, then send a return
    preliminarily. -/
    if j > i + 1 || ((← outcol.get) > dc && !(← BS.get) && (← BC.get).isNone) then
      /- BUG: this doesn't take the (possibly long) length of xCR into
      account. -/
      if (← ospeed.get) != B0 then
        let cr ← xCR.get
        if cr.isSome then
          tputs cr 0 .plodput
        else
          discard <| plodput 13
      if ← NC.get then
        let nl ← xNL.get
        if nl.isSome then
          tputs nl 0 .plodput
        else
          discard <| plodput 10
        outline.modify (· + 1)
      outcol.set 0
  -- dontcr:
  plodMove
  -- out:
  if (← plodflg.get) != 0 then
    outcol.set soutcol
    outline.set soutline
  plodcnt.get

/-- ex_put.c:817 `fgoto()` — sync the position of the output cursor.  Most
work here is rounding for terminal boundaries getting the column position
implied by wraparound or the lack thereof and rolling up the screen to get
destline on the screen. -/
forward_impl fgoto := do
  if (← destcol.get) > (← TCOLUMNS.get) - 1 then
    let dc ← destcol.get
    let tc ← TCOLUMNS.get
    destline.modify (· + dc.tdiv tc)
    destcol.set (dc.tmod tc)
  if (← outcol.get) > (← TCOLUMNS.get) - 1 then
    let oc ← outcol.get
    let tc ← TCOLUMNS.get
    let mut l := (oc + 1).tdiv tc
    outline.modify (· + l)
    outcol.set (oc.tmod tc)
    if !(← AM.get) then
      while l > 0 do
        if (← pfast.get) != 0 && (← ospeed.get) != B0 then
          let cr ← xCR.get
          if cr.isSome then
            tputs cr 0 .putch
          else
            discard <| putch 13
        let nl ← xNL.get
        if nl.isSome then
          tputs nl 0 .putch
        else
          discard <| putch 10
        l := l - 1
      outcol.set 0
    if (← outline.get) > (← TLINES.get) - 1 then
      let ol ← outline.get
      let tl ← TLINES.get
      destline.modify (· - (ol - (tl - 1)))
      outline.set (tl - 1)
  if (← destline.get) > (← TLINES.get) - 1 then
    let mut l ← destline.get
    destline.set ((← TLINES.get) - 1)
    if (← outline.get) < (← TLINES.get) - 1 then
      let c ← destcol.get
      if (← pfast.get) == 0 && (!(← CA.get) || (← holdcm.get)) then
        destcol.set 0
      fgoto
      destcol.set c
    while l > (← TLINES.get) - 1 do
      /- The following linefeed (or simulation thereof) is supposed to
      scroll up the screen, since we are on the bottom line.  We make the
      assumption that linefeed will scroll.  If ns is in the capability list
      this won't work.  We should probably have an sc capability but sf will
      generally take the place if it works. -/
      let nl ← xNL.get
      if nl.isSome /- && !XB -/ && (← pfast.get) != 0 then
        tputs nl 0 .putch
      else
        discard <| putch 10
      l := l - 1
      if (← pfast.get) == 0 then
        outcol.set 0
  let cah := (← CA.get) && !(← holdcm.get)
  if (← destline.get) < (← outline.get) && !(cah || (← UP.get).isSome) then
    destline.set (← outline.get)
  if cah then
    if (← plod (← costCM.get)) > 0 then
      discard <| plod 0
    else
      tputs (← tgotoS (← CM.get) (← destcol.get) (← destline.get)) 0 .putch
  else
    discard <| plod 0
  outline.set (← destline.get)
  outcol.set (← destcol.get)

/-- ex_put.c:906 `tab(col)` — tab to column col by flushing and then setting
destcol.  Used by "set all". -/
forward_impl tab := fun col => do
  flush1
  destcol.set col

/-- ex_put.c:920 `noteinp()` — an input line arrived.  Calculate new
(approximate) screen line position.  Approximate because kill character
echoes newline with no feedback and also because of long input lines. -/
forward_impl noteinp := do
  outline.modify (· + 1)
  if (← outline.get) > (← TLINES.get) - 1 then
    outline.set ((← TLINES.get) - 1)
  destline.set (← outline.get)
  outcol.set 0
  destcol.set 0

/-- ex_put.c:939 `termreset()` — something weird just happened and we lost
track of whats happening out there.  Since we cant, in general, read where
we are we just reset to some known state.  On cursor addressible terminals
setting to unknown will force a cursor address soon. -/
forward_impl termreset := do
  endim
  let ti ← TI.get
  if ti.isSome then  /- otherwise it flushes anyway, and 'set tty=dumb' vomits -/
    putpad ti  /- adb change -- emit terminal initial sequence -/
  destcol.set 0
  destline.set ((← TLINES.get) - 1)
  if ← CA.get then
    outcol.set UKCOL
    outline.set UKCOL
  else
    outcol.set (← destcol.get)
    outline.set (← destline.get)

/-- ex_put.c:963 `draino()` — low level buffering, with the ability to drain
buffered output without printing it (`obp = obuf`). -/
forward_impl draino := do
  obuf.set (ByteArray.emptyWithCapacity BUFSIZ)

/-- ex_put.c:970 `flusho()`.  The reference ignores the result of `write`:
after a short write (or an error) the rest of the buffer is dropped.  The
only result examined here is `EINTR` with nothing written, where the
reference's `SA_RESTART` handlers make the kernel restart the call: the
pending handlers run (`pollsig`; `onintr` drains the buffer and unwinds) and
the write is issued again for whatever is pending then.  Poll point of
PORTING.md §5 after every completed write. -/
forward_impl flusho := do
  repeat
    let b ← obuf.get
    if b.size == 0 then
      break
    let rc ← Sys.write 1 b 0 b.size.toUSize
    if rc == -Sys.EINTR then
      pollsig
      continue
    -- a failing write(1) stores its errno (ex_put.c:974; EIO; fix29c)
    if rc < 0 then
      errno.set (-rc).toInt
    obuf.set (ByteArray.emptyWithCapacity BUFSIZ)
    pollsig
    break

/-- ex_put.c:980 `putnl()`. -/
forward_impl putnl := do
  discard <| putchar 10

/-- ex_put.c:987 `putS(cp)` (`putch(*cp++)` passes a plain `char`). -/
forward_impl putS := fun cp => do
  match cp with
  | none => return ()
  | some s =>
    let mut i := 0
    while cget s i != 0 do
      discard <| putch (scharI (cget s i))
      i := i + 1

/-- ex_put.c:998 `putch(c)` (the `OLD3BTTY` code is not compiled). -/
forward_impl putch := fun c => do
  let mut c := c
  if c &&& MULTICOL != 0 then
    c := c &&& ~~~MULTICOL
    if c == 0 then
      return MULTICOL
  c := c &&& ~~~INVBIT  /- strip '~' | INVBIT multicolumn filler -/
  if (← mb_cur_max.get) > 1 && c &&& ~~~(0o177 : Int) != 0 then
    let (n, mb) ← wctomb (c &&& (← TRIM.get))
    let mut i : Nat := 0
    while (i : Int) < n do
      let b := cget mb i
      obuf.modify (·.push b)
      if (← obuf.get).size ≥ BUFSIZ then
        flusho
      i := i + 1
  else
    let b := lowByte (c &&& (← TRIM.get))
    obuf.modify (·.push b)
  if (← obuf.get).size ≥ BUFSIZ then
    flusho
  return c

/-! ### Miscellaneous routines related to output (ex_put.c:1029-1087) -/

/-- ex_put.c:1037 `putpad(cp)` — put with padding. -/
forward_impl putpad := fun cp => do
  flush
  tputs cp 0 .putch

/-- ex_put.c:1048 `setoutt()` — set output through normal command mode
routine. -/
forward_impl setoutt := do
  Outchar.set .termchar

/-- ex_put.c:1059 `vlprintf(cp, ap)` — printf (temporarily) in list mode. -/
forward_impl vlprintf := fun cp args => do
  let P ← setlist true
  discard <| vprintf cp args
  Putchar.set P

/-- ex_put.c:1069 `lprintf(cp, ...)`. -/
forward_impl lprintf := fun cp args => do
  vlprintf cp args

/-- ex_put.c:1082 `putNFL()` — newline + flush. -/
forward_impl putNFL := do
  putnl
  flush

/-! ### tty modes (ex_put.c:1089-1343) -/

/-- ex_put.c:1094 `sTTY(i)` — set the tty modes on file descriptor i to be
what's currently in global "tty".  The result of `tcsetattr` is ignored by
the reference; an `EINTR` (the `TCSADRAIN` wait interrupted by a signal) is
restarted after the poll point, like the `SA_RESTART` handlers of the
reference make the kernel do. -/
forward_impl sTTY := fun i => do
  repeat
    let rc ← Sys.tcsetattr (u32 i) TCSADRAIN (← tty.get)
    if rc == -Sys.EINTR then
      pollsig
      continue
    if rc < 0 then
      errno.set (-rc).toInt
    break

/-- ex_put.c:1104 `pstart()` — try to start -nl mode. -/
forward_impl pstart := do
  if ← NONL.get then
    return
  if (← value OPTIMIZE) == 0 then
    return
  if !(← ruptible.get) || (← pfast.get) != 0 then
    return
  fgoto
  flusho
  pfast.set 1
  normtty.modify (· + 1)
  let t ← normf.get
  let t := Termios.set_c_oflag t (Termios.c_oflag t &&& ~~~(ONLCR ||| TAB3))
  let t := Termios.set_c_lflag t (Termios.c_lflag t &&& ~~~ECHO)
  tty.set t
  sTTY 1

/-- ex_put.c:1133 `pstop()` — stop -nl mode. -/
forward_impl pstop := do
  if (← inopen.get) != 0 then
    return
  phadnl.set false
  linb.set ByteArray.empty
  draino
  normal (← normf.get)
  pfast.set ((← pfast.get) &&& ~~~(1 : Int))

/-- ex_put.c:1152 `ttcharoff()` — turn off start/stop chars if they aren't the
default ^S/^Q.  This is so idiots who make esc their start/stop don't lose.
We always turn off quit since datamedias send ^\ for their right arrow key.
`vdis` is the `fpathconf(1, _PC_VDISABLE)` result, or `'\377'` (−1) when that
call set `errno` (the call then returned −1 as well): either way the byte
stored into `c_cc` is the low byte of the result.  Of the `#ifdef`ed
characters Linux has `VSUSP`, `VREPRINT`, `VWERASE`, `VLNEXT`, `VSTART`,
`VSTOP`; `VDSUSP`, `VDISCRD`, `VSTATUS` do not exist.
`errno`: ex_put.c:1157 `errno = 0;` before the call - visible later as the
stale value a short write reports (`strerror(errno)`, FILE-052; MUT-S917).
glibc 2.39's `fpathconf(fd, _PC_VDISABLE)` returns `_POSIX_VDISABLE` (0)
without touching `errno` for every `fd >= 0`, open or closed (it fails with
EBADF only for `fd < 0`; measured, `work/fix29` report), so with `fd` = 1 the
`if (errno)` branch is never taken and the cell stays 0. -/
forward_impl ttcharoff := do
  errno.set 0                                     -- ex_put.c:1157 errno = 0;
  let vdis : UInt8 := lowByte (← Sys.vdisable 1).toInt
  let mut t ← tty.get
  t := Termios.set_c_cc t VQUIT vdis
  t := Termios.set_c_cc t VSUSP vdis
  t := Termios.set_c_cc t VREPRINT vdis
  t := Termios.set_c_cc t VWERASE vdis
  t := Termios.set_c_cc t VLNEXT vdis
  /- The following is sample code if USG ever lets people change their
  start/stop chars.  As long as they can't we can't get into trouble so we
  just leave them alone. -/
  if (Termios.c_cc t VSTART).toNat != (CTRL 113).toNat then
    t := Termios.set_c_cc t VSTART vdis
  if (Termios.c_cc t VSTOP).toNat != (CTRL 115).toNat then
    t := Termios.set_c_cc t VSTOP vdis
  tty.set t

/-- ex_put.c:1211 `ostart()` — prep tty for open mode. -/
forward_impl ostart := do
  if !(← intty.get) then
    error (some (b!"Open and visual must be used interactively"))
  gTTY 1
  normtty.modify (· + 1)
  let f ← tty.get
  let t ← normf.get
  let t := Termios.set_c_iflag t (Termios.c_iflag t &&& ~~~ICRNL)
  let t := Termios.set_c_lflag t (Termios.c_lflag t &&& ~~~(ECHO ||| ICANON))
  let t := Termios.set_c_oflag t (Termios.c_oflag t &&& ~~~(ONLCR ||| TAB3))
  let t := Termios.set_c_cc t VMIN 1
  let t := Termios.set_c_cc t VTIME 1
  tty.set t
  ttcharoff
  sTTY 1
  tostart
  pfast.set ((← pfast.get) ||| (2 : Int))
  return f

/-- ex_put.c:1242 `tostart()` — actions associated with putting the terminal
in open mode.  `stat(ttynbuf, &sbuf)` is unchecked in the reference: if it
fails `ttymesg` is taken from an uninitialised `struct stat`; the port stores
0 then. -/
forward_impl tostart := do
  putpad (← VS.get)
  putpad (← KS.get)
  if (← value MESG) == 0 then
    if cget (← ttynbuf.get) 0 == 0 then
      let mut tn : Option ByteArray := none
      for fd in ([2, 1, 0] : List UInt32) do
        if tn.isNone then
          let (rc, name) ← Sys.ttyname fd
          if rc ≥ 0 then
            tn := some name
          else
            -- a failing ttyname stores its errno (ex_put.c:1249; ENOTTY,
            -- EBADF; fix29c)
            errno.set (-rc).toInt
      match tn with
      | none => ttynbuf.set (ByteArray.empty.push 1)
      | some name =>
        safecp ttynbuf.set name 255 (b!"%s too long") #[.str name]
    let nb ← ttynbuf.get
    if cget nb 0 != 1 then
      let nm := cstr nb
      match ← Sys.stat nm with
      | .ok sbuf => ttymesg.set ((sbuf.mode &&& 0o777 : Nat) : Int)
      | .error _ => ttymesg.set 0
      discard <| Sys.chmod nm 0o600

/-- ex_put.c:1280 `ostop(f)` — stop open, restoring tty modes. -/
forward_impl ostop := fun f => do
  pfast.set (if Termios.c_oflag f &&& ONLCR == 0 then 1 else 0)
  termreset
  fgoto
  flusho
  normal f
  tostop

/-- ex_put.c:1291 `tostop()` — actions associated with putting the terminal in
the right mode (`ttynbuf[0] > 1` compares a plain `char`). -/
forward_impl tostop := do
  putpad (← VE.get)
  putpad (← KE.get)
  let nb ← ttynbuf.get
  if (← value MESG) == 0 && scharI (cget nb 0) > 1 then
    discard <| Sys.chmod (cstr nb) (u32 (← ttymesg.get))

/-- ex_put.c:1303 `normal(f)` — restore flags to normal state f. -/
forward_impl normal := fun f => do
  if (← normtty.get) > 0 then
    discard <| setty f
    normtty.modify (· - 1)

/-- ex_put.c:1316 `setty(f)` — straight set of flags to state f. -/
forward_impl setty := fun f => do
  let ot ← tty.get
  if Termios.c_lflag ot &&& ICANON != 0 then
    ttcharoff
  tty.set f
  sTTY 1
  return ot

/-- ex_put.c:1329 `gTTY(i)` (`tcgetattr` leaves `tty` alone when it fails). -/
forward_impl gTTY := fun i => do
  let (rc, t) ← Sys.tcgetattr (u32 i)
  if rc ≥ 0 then
    tty.set t
  else
    errno.set (-rc).toInt

/-- ex_put.c:1339 `noonl()` — print newline, or blank if in open/visual. -/
forward_impl noonl := do
  discard <| putchar (if (← Outchar.get) != .termchar then 32 else 10)

end Vi
