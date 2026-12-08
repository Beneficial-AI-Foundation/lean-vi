/-
Port of `ex_voper.c` (reference: `oracle/resolved/ex_voper.c`).

Decoding of operator/operand sequences of open/visual (`operate`), and the
implementation of the word motions (`find`, `word`, `eend`, `wordof`,
`wordch`, `edge`, `margin`).

Representation notes
* `cursor`/`wcursor` are `Option Int` offsets into `linebuf` (`none` = the C
  null pointer, −1 = `linebuf - 1`).  Where the C code does arithmetic on or
  dereferences the pointer, the port uses the offset (`wcur`); a null pointer
  there (a crash in C, not reachable from the callers) is taken as offset 0.
  Pointer comparisons are reproduced literally with the null pointer below
  every address (`wcursor < linebuf` is true for NULL).
* Reads of the byte before `linebuf` (UB-VOPER-1: `wordch(wcursor)`,
  `blank()`, `skipleft(linebuf, wcursor)` with `wcursor == linebuf - 1`,
  ex_voper.c:884/886/497) yield 0: `linebuf` is a `mapmalloc` block and the
  byte before it is the most significant byte of the allocator's block header
  (a user-space pointer on x86-64), which is 0 in the frozen build.
* `wdot` is an `Option Nat` line-table index.  The motions compute it with
  pointer arithmetic that can leave the table at the low end (`dot - cnt`,
  UB-VOPER-3); such a value is clamped to `zero` (index 0), which every
  consumer (`vmove`, `xdw`, `markit`, the `G` range check) treats exactly
  like any other address below `one`.
* The `switch` of `operate` is split into `operate_struct`, `operate_inline`,
  `operate_lines` and `operate_search`; the labels are results of these
  functions (`OpRes`): `break` → `.apply`, `goto nocount` → `.again`,
  `goto errlab` → `.errlab`, `return` → `.ret`.
-/
import CODE.Vi.Basic
import CODE.Vi.Sys
import CODE.Vi.CStr
import CODE.Vi.G
import CODE.Vi.H.ExAddr
import CODE.Vi.H.ExGet
import CODE.Vi.H.ExPut
import CODE.Vi.H.ExRe
import CODE.Vi.H.ExSubr
import CODE.Vi.H.ExTemp
import CODE.Vi.H.ExV
import CODE.Vi.H.ExVadj
import CODE.Vi.H.ExVget
import CODE.Vi.H.ExVmain
import CODE.Vi.H.ExVoper
import CODE.Vi.H.ExVops
import CODE.Vi.H.ExVops3
import CODE.Vi.H.ExVput
import CODE.Vi.H.ExVwind

namespace Vi

/-- Character constant as a C `int`. -/
@[inline] private def ch (c : Char) : Int := c.toNat

/-- C `int` arithmetic result reduced to 32 bits two's complement.  Signed
overflow is undefined behaviour in C; the frozen build wraps (UB-VOPER-2). -/
private def wrap32 (v : Int) : Int :=
  let m := v % 4294967296
  if m ≥ 2147483648 then m - 4294967296 else m

/-- `*p & 0377` for a pointer `p` into the buffer `buf` given as an `Int`
offset; a position before the buffer reads as 0 (UB-VOPER-1, see the module
comment), a position at or behind the end is the NUL terminator. -/
@[inline] private def lbAt (buf : ByteArray) (p : Int) : Int :=
  if p < 0 then 0 else cgetI buf p.toNat

/-- ex.h:556 `skipright(linebuf, p)` for an `Int` offset: the macro yields 1
when `p < linebuf`. -/
@[inline] private def skiprightI (lb : ByteArray) (p : Int) : ViM Int :=
  if p < 0 then pure 1 else skipright lb 0 p.toNat

/-- ex.h:554 `skipleft(linebuf, p)` for an `Int` offset: for `p < linebuf`
the macro looks at `p[0]`, which reads as 0 (UB-VOPER-1), and yields −1. -/
@[inline] private def skipleftI (lb : ByteArray) (p : Int) : ViM Int :=
  if p < 0 then pure (-1) else skipleft lb 0 p.toNat

/-- ex.h:558 `samechar(p, c)` for an `Int` offset into `linebuf`. -/
@[inline] private def samecharI (lb : ByteArray) (p : Int) (c : Int) : ViM Bool :=
  if p < 0 then pure (c == 0) else samechar lb p.toNat c

/-- `p < linebuf` for a nullable pointer into `linebuf` (NULL is below every
address). -/
@[inline] private def ptrLt0 (p : Option Int) : Bool :=
  match p with
  | none => true
  | some w => w < 0

/-- `wcursor` as an offset where the C code does arithmetic on it or
dereferences it (NULL → 0, see the module comment). -/
@[inline] private def wcur : ViM Int := do
  return (← wcursor.get).getD 0

/-- `wcursor = linebuf + w`. -/
@[inline] private def setwc (w : Int) : ViM Unit :=
  wcursor.set (some w)

/-- Line-table address computed by pointer arithmetic, as a `Nat` index
(UB-VOPER-3: an address below `zero` is clamped to `zero`). -/
@[inline] private def lineOf (a : Int) : Nat := a.toNat

/-- ex_voper.c:89 `cblank(cp)` — is the character at `*cp` white space
(`isspace`, or `iswspace` for a multibyte character)?  `buf`/`cp`: buffer
contents and `Int` offset as for `wordch`. -/
private def cblank (buf : ByteArray) (cp : Int) : ViM Bool := do
  let b := lbAt buf cp
  let mb ← mb_cur_max.get
  if mb > 1 && b &&& (0o200 : Int) != 0 then
    let (n, c) ← mbtowi buf cp.toNat mb.toNat
    if n > 0 then
      iswspace c
    else
      return false
  else
    isspace b

/-- ex_voper.c:104 `vscandir` — `cell vscandir[2] = { '/', 0 }`: direction of
the last `/`/`?` search, used by `n`/`N`. -/
initialize vscandir : Cell (Array Int) ← Cell.new #[47, 0]

/-- ex_voper.c:126 `lastFKND` (function static of `operate`) — kind of the
last `f`/`F`/`t`/`T` command. -/
initialize lastFKND : Cell Int ← Cell.new 0

/-- ex_voper.c:126 `lastFCHR` (function static of `operate`) — character of
the last `f`/`F`/`t`/`T` command. -/
initialize lastFCHR : Cell Int ← Cell.new 0

/-- ex_voper.c:936 `wordch(wc)` — is the character at `*wc` a word character,
i.e. an alfa, digit, or underscore?  Note the reference's `mb_cur_max > 0`
(not `> 1`): a byte with the 0200 bit is decoded with `mbtowi` in every
locale and counts as a word character when it is invalid.
UB-VOPER-4: in a single-byte locale the decoded wide character is handed to
`isalnum` (`xisalnum`), which C defines only for 0..255; the port passes the
value on unchanged. -/
private def wordchI (buf : ByteArray) (wc : Int) : ViM Bool := do
  let b := lbAt buf wc
  let mb ← mb_cur_max.get
  let mut c : Int := 0
  if mb > 0 && b &&& (0o200 : Int) != 0 then
    let (_, w) ← mbtowi buf wc.toNat mb.toNat
    c := w
    if c &&& INVBIT != 0 then
      return true
  else
    c := b
  if (← xisalnum c) then
    return true
  return c == ch '_'

/-- ex_voper.c:923 `wordof(which, wc)` — tells whether the character at `*wc`
is in a word of kind `which` (blank/nonblank words are 0, conservative
words 1). -/
private def wordofI (which : Bool) (buf : ByteArray) (wc : Int) : ViM Bool := do
  if (← cblank buf wc) then
    return false
  if (← wdkind.get) == 0 then
    return true
  return (← wordchI buf wc) == which

/-- ex_voper.c:980 `margin()` — tells us when we have fallen off the end of
the line: `wcursor < linebuf || wcursor[0] == 0`. -/
private def marginI : ViM Bool := do
  match (← wcursor.get) with
  | none => return true
  | some w => return w < 0 || lbAt (← linebuf.get) w == 0

/-- ex_voper.c:965 `edge()` — tells when we hit the last character in the
current line. -/
private def edgeI : ViM Bool := do
  let lb ← linebuf.get
  if cget lb 0 == 0 then
    return true
  if (← dir.get) == 1 then
    let w ← wcur
    return lbAt lb (w + (← skiprightI lb w)) == 0
  else
    return (← wcursor.get) == some 0

/-- ex_voper.c:97 `blank()` — `cblank(wcursor)`. -/
@[inline] private def blank : ViM Bool := do
  cblank (← linebuf.get) (← wcur)

/-- `wcursor += skipright(linebuf, wcursor)`. -/
private def wright : ViM Unit := do
  let lb ← linebuf.get
  let w ← wcur
  setwc (w + (← skiprightI lb w))

/-- `wcursor += dir>0 ? skipright(linebuf, wcursor) : skipleft(linebuf,
wcursor)` (ex_voper.c:497, 528). -/
private def wstep : ViM Unit := do
  let lb ← linebuf.get
  let w ← wcur
  if (← dir.get) > 0 then
    setwc (w + (← skiprightI lb w))
  else
    setwc (w + (← skipleftI lb w))

/-- ex_voper.c:821 `find(c)` — find single character `c`, in direction `dir`
from cursor. -/
private def findI (c : Int) : ViM Bool := do
  repeat
    if (← edgeI) then
      return false
    let lb ← linebuf.get
    let w ← wcur
    -- REF-UB-GEN-4: in a multibyte locale `skipleft(linebuf, wcursor-1)` can
    -- step over `linebuf` (`edge()` tests `wcursor == linebuf` only); the
    -- reference then scans the heap memory in front of `linebuf` until it
    -- meets the byte or faults.  The port stops there as at the edge.
    if (← dir.get) < 0 && w < 0 then
      return false
    if (← dir.get) > 0 then
      setwc (w + (← skiprightI lb w))
    else
      setwc (w + (← skipleftI lb (w - 1)))
    if (← samecharI lb (← wcur) c) then
      return true
  return false

/-- ex_voper.c:839 `word(op, cnt)` — do a word motion with operator `op`, and
`cnt` more words to go after this. -/
private def wordI (op : VOp) (cnt : Int) : ViM Bool := do
  let iwdot ← wdot.get
  if (← dir.get) == 1 then
    let iwc ← wcursor.get
    let which ← wordchI (← linebuf.get) (← wcur)
    repeat
      let lb ← linebuf.get
      let w ← wcur
      if !(← wordofI which lb w) then
        break
      if cnt == 1 && op != .vmove then
        let i ← skiprightI lb w
        -- `wcursor[i]`: on an empty line (`wcursor` on the terminator) this
        -- is the byte behind the NUL, i.e. what an older line left there.
        if lbAt (← linebuf.mem) (w + i) == 0 then
          setwc (w + i)
          break
      if !(← lnext) then
        return false
      if (← wcursor.get) == some 0 then
        break
    -- Unless last segment of a change skip blanks
    if op != .vchange || cnt > 1 then
      repeat
        if (← marginI) then
          break
        if !(← blank) then
          break
        wright
    else
      if (← wcursor.get) == iwc && iwdot == (← wdot.get) then
        if lbAt (← linebuf.get) (iwc.getD 0) != 0 then
          wright
    if op == .vmove then
      if (← marginI) then
        if (← wcursor.get) == some 0 then
          setwc (-1)
        else if !(← lnext) then
          return false
    return true
  else
    if !(← lnext) then
      return false
    repeat
      if !(← blank) then
        break
      if !(← lnext) then
        return false
    if !(← marginI) then
      let which ← wordchI (← linebuf.get) (← wcur)
      repeat
        if (← marginI) then
          break
        if !(← wordofI which (← linebuf.get) (← wcur)) then
          break
        setwc ((← wcur) - 1)
    let lb ← linebuf.get
    let w ← wcur
    let which ← wordchI lb w
    -- wcursor < linebuf || !wordof(which, wcursor)
    let mut adv := ptrLt0 (← wcursor.get)
    if !adv then
      adv := !(← wordofI which lb w)
    if adv then
      wright
    return true

/-- ex_voper.c:896 `eend(op)` — to end of word, with operator `op` and cnt
more motions remaining after this. -/
private def eendI (op : VOp) : ViM Unit := do
  if !(← lnext) then
    return
  repeat
    if !(← blank) then
      break
    if !(← lnext) then
      return
  let which ← wordchI (← linebuf.get) (← wcur)
  repeat
    let lb ← linebuf.get
    let w ← wcur
    if !(← wordofI which lb w) then
      break
    -- `wcursor[1]`: behind the terminator when `wcursor` stands on the NUL
    -- of an empty line (VI-017.03: the stale byte decides).
    if lbAt (← linebuf.mem) (w + 1) == 0 then
      setwc (w + 1)
      break
    if !(← lnext) then
      return
  if op != .vchange && op != .vdelete then
    match (← wcursor.get) with
    | some w =>
      if w > 0 then
        setwc (w - 1)
    | none => pure ()

/-! ### `operate` -/

/-- The local variables of `operate` (ex_voper.c:117) that live across its
labels.  `subop` is a C `bool` that is incremented (`subop++`) and only tested
for zero. -/
private structure OpSt where
  /-- the command character -/
  c : Int
  /-- the count -/
  cnt : Int
  /-- `i`: the `f`/`t` character, the window size after a search, … -/
  i : Int := 0
  moveop : VOp := .vmove
  deleteop : VOp := .vdelete
  opf : VOp := .vmove
  subop : Int := 0

/-- How a `case` of the motion `switch` of `operate` ends. -/
private inductive OpRes where
  /-- `break`: go on to "Apply" (ex_voper.c:811). -/
  | apply (s : OpSt)
  /-- `goto nocount` (ex_voper.c:236). -/
  | again (s : OpSt)
  /-- `goto errlab` (ex_voper.c:542): `beep(); vmacp = 0; return;`. -/
  | errlab
  /-- `return`. -/
  | ret

/-- `*lastcp++ = c` (ex_voper.c:235, 413). -/
private def pushLast (c : Int) : ViM Unit := do
  let lc ← lastcp.get
  workcmd.modify (·.setIfInBounds lc c)
  lastcp.set (lc + 1)

/-- ex_voper.c:429 label `fixup` —
`if (moveop != vmove) wcursor += skipright(linebuf, wcursor);`. -/
private def operate_fixup (s : OpSt) : ViM Unit := do
  if s.moveop != .vmove then
    wright

/-- ex_voper.c:244-360 — the cases `b B w W E e ( ) { } % [ ]` of
`operate`. -/
private def operate_struct (s0 : OpSt) : ViM OpRes := do
  let mut s := s0
  let c := s.c
  if c == ch 'b' || c == ch 'B' || c == ch 'W' || c == ch 'w' then
    -- b/B: back up a word; w/W: forward a word (liberal definition).
    if c == ch 'b' || c == ch 'B' then
      dir.set (-1)
    wdkind.set (c &&& (0o40 : Int))
    if (← llfind 2 s.cnt s.opf none) < 0 then
      return .errlab
    vmoving.set false
    return .apply s
  else if c == ch 'E' || c == ch 'e' then
    -- E: to end of following blank/nonblank word; e: to end of following word.
    wdkind.set (if c == ch 'E' then 0 else 1)
    if (← llfind 3 (s.cnt - 1) s.opf none) < 0 then
      return .errlab
    vmoving.set false
    return .apply s
  else if c == ch '(' || c == ch ')' then
    -- (: back an s-expression; ): forward an s-expression.
    if c == ch '(' then
      dir.set (-1)
    if (← llfind 0 s.cnt s.opf none) < 0 then
      return .errlab
    markDOT
    return .apply s
  else if c == ch '{' || c == ch '}' then
    -- {/}: s-expression without stopping on atoms; paragraph; balanced {}.
    if c == ch '{' then
      dir.set (-1)
    if (← llfind 1 s.cnt s.opf none) < 0 then
      return .errlab
    markDOT
    return .apply s
  else if c == ch '%' then
    -- %: to matching () or {}.
    vsave
    let i ← lmatchp none
    s := { s with i := if i then 1 else 0 }
    getDOT
    if !i then
      return .errlab
    if s.opf != .vmove then
      if (← dir.get) > 0 then
        wright
      else
        let lb ← linebuf.get
        let cu := (← cursor.get).getD 0
        cursor.set (some (cu + (← skiprightI lb cu)))
    else
      markDOT
    vmoving.set false
    return .apply s
  else
    -- [: back to beginning of defun; ]: forward to next defun.
    if c == ch '[' then
      dir.set (-1)
    if (← vglobp.get).isNone then
      if (← getkey) != c then
        return .errlab
    if (← Xhadcnt.get) then
      return .errlab
    vsave
    let i ← lbrack c s.opf
    s := { s with i := if i then 1 else 0 }
    getDOT
    if !i then
      return .errlab
    markDOT
    if (← ospeed.get) > B300 then
      hold.modify (· ||| HOLDWIG)
    return .apply s

/-- ex_voper.c:366-534 — the cases `, 0 ; F T f t | ^ $ h ^H l space D X x`
of `operate`. -/
private def operate_inline (s0 : OpSt) : ViM OpRes := do
  let mut s := s0
  let c := s.c
  if c == ch ',' then
    -- ,: invert last find with f F t or T, like inverse of ;.
    let k ← lastFKND.get
    if k == 0 then
      return .errlab
    let t := k &&& (← TRIM.get)
    let nc ← if (← xisupper t) then xtolower t else xtoupper t
    s := { s with c := nc, i := (← lastFCHR.get) }
    if (← vglobp.get).isNone then
      -- vglobp = nullcell
      vglobp.set (some (CellPtr.ofCells #[0]))
    s := { s with subop := s.subop + 1 }
    return .again s
  else if c == ch '0' then
    -- 0: to beginning of real line.
    setwc 0
    vmoving.set false
    return .apply s
  else if c == ch ';' then
    -- ;: repeat last find with f F t or T.
    let k ← lastFKND.get
    if k == 0 then
      return .errlab
    s := { s with c := k, i := (← lastFCHR.get), subop := s.subop + 1 }
    return .again s
  else if c == ch 'F' || c == ch 'T' || c == ch 'f' || c == ch 't' then
    -- F/T: inverted find; f/t: find single character in current line.
    if c == ch 'F' || c == ch 'T' then
      dir.set (-1)
    if s.subop == 0 then
      let i ← getesc
      s := { s with i := i }
      if i == 0 then
        return .ret
      pushLast i
    if (← vglobp.get).isNone then
      lastFKND.set c
      lastFCHR.set s.i
    let mut cnt := s.cnt
    while cnt > 0 do
      if !(← findI s.i) then
        return .errlab
      cnt := cnt - 1
    s := { s with cnt := cnt }
    vmoving.set false
    if c == ch 'T' then
      wright
    else if c == ch 't' then
      let lb ← linebuf.get
      let w ← wcur
      setwc (w + (← skipleftI lb w))
      -- falls into case 'f'
      operate_fixup s
    else if c == ch 'f' then
      operate_fixup s
    return .apply s
  else if c == ch '|' then
    -- |: find specified print column in current line.
    -- `cnt += 8` is `int` arithmetic (wraps); `vmovcol` is a `short`
    -- (ex_vis.h:312): the stored column is the count's low 16 bits, signed,
    -- while `vfindcol` gets the full `int`.
    let mut cnt := s.cnt
    if (← Pline.get) == .numbline then
      cnt := wrap32 (cnt + 8)
    s := { s with cnt := cnt }
    vmovcol.set (cshort cnt)
    vmoving.set true
    setwc ((← vfindcol cnt) : Nat)
    return .apply s
  else if c == ch '^' then
    -- ^: to beginning of non-white space on line.
    setwc ((← vskipwh (← linebuf.get) 0) : Nat)
    vmoving.set false
    return .apply s
  else if c == ch '$' then
    -- $: to end of line.
    if s.opf == .vmove then
      vmoving.set true
      vmovcol.set 20000
    else
      vmoving.set false
    if s.cnt > 1 then
      if s.opf == .vmove then
        wcursor.set none
        s := { s with cnt := s.cnt - 1 }
      else
        setwc 0
      -- This is wrong at EOF
      wdot.set (some (lineOf (((← dot.get) : Int) + s.cnt)))
      return .apply s
    let lb ← linebuf.get
    if cget lb 0 != 0 then
      setwc ((strend lb : Int) - 1)
      operate_fixup s
      return .apply s
    setwc 0
    return .apply s
  else if c == ch 'h' || c == CTRL (ch 'h') || c == ch 'l' || c == ch ' ' then
    -- h, ^H: back a character; l, space: forward a character.
    if c == ch 'h' || c == CTRL (ch 'h') then
      dir.set (-1)
    if (← marginI) then
      return .errlab
    if s.opf == .vmove then
      if (← edgeI) then
        return .errlab
    let mut cnt := s.cnt
    repeat
      if !(cnt > 0) then
        break
      if (← marginI) then
        break
      wstep
      cnt := cnt - 1
    s := { s with cnt := cnt }
    let m ← marginI
    if (m && s.opf == .vmove) || ptrLt0 (← wcursor.get) then
      setwc ((← wcur) - (← dir.get))
    vmoving.set false
    return .apply s
  else
    -- D: delete to end of line, short for d$; X: delete character before
    -- cursor; x: delete character at cursor (label `deleteit`).
    if c == ch 'D' then
      s := { s with cnt := INF }
    else if c == ch 'X' then
      dir.set (-1)
    if (← marginI) then
      return .errlab
    vmacchng true
    let mut cnt := s.cnt
    repeat
      if !(cnt > 0) then
        break
      if (← marginI) then
        break
      wstep
      cnt := cnt - 1
    s := { s with cnt := cnt, opf := s.deleteop }
    vmoving.set false
    return .apply s

/-- ex_voper.c:536-703 — the `default` case and the cases `_ H - k ^P L M +
CR ^N j NL n N ' `` ` `` G` of `operate`. -/
private def operate_lines (s0 : OpSt) : ViM OpRes := do
  let mut s := s0
  let c := s.c
  if c == ch 'H' then
    -- H: to first, home line on screen (count'th line rather than first).
    let wd := lineOf (((← dot.get) : Int) - (← vcline.get) + s.cnt - 1)
    wdot.set (some wd)
    if s.opf == .vmove then
      markit wd
    vmoving.set false
    wcursor.set none
    return .apply s
  else if c == ch '-' then
    -- -: backwards lines, to first non-white character.
    wdot.set (some (lineOf (((← dot.get) : Int) - s.cnt)))
    vmoving.set false
    wcursor.set none
    return .apply s
  else if c == ch 'k' || c == CTRL (ch 'p') then
    -- k, ^P: to previous line same column.
    wdot.set (some (lineOf (((← dot.get) : Int) - s.cnt)))
    if !(← vmoving.get) then
      vmoving.set true
      vmovcol.set (cshort (← lcolumn (← cursor.get)))
    wcursor.set none
    return .apply s
  else if c == ch 'L' then
    -- L: to last line on screen, or count'th line from the bottom.
    let wd := lineOf (((← dot.get) : Int) + (← vcnt.get) - (← vcline.get) - s.cnt)
    wdot.set (some wd)
    if s.opf == .vmove then
      markit wd
    vmoving.set false
    wcursor.set none
    return .apply s
  else if c == ch 'M' then
    -- M: to the middle of the screen.
    let wd := lineOf (((← dot.get) : Int) + ((← vcnt.get) + 1).tdiv 2 - (← vcline.get) - 1)
    wdot.set (some wd)
    if s.opf == .vmove then
      markit wd
    vmoving.set false
    wcursor.set none
    return .apply s
  else if c == ch '+' || c == CR then
    -- +, CR: forward line, to first non-white.
    wdot.set (some (lineOf (((← dot.get) : Int) + s.cnt)))
    vmoving.set false
    wcursor.set none
    return .apply s
  else if c == CTRL (ch 'n') || c == ch 'j' || c == NL then
    -- ^N, j, LF: to next line, same column if possible.
    wdot.set (some (lineOf (((← dot.get) : Int) + s.cnt)))
    if !(← vmoving.get) then
      vmoving.set true
      vmovcol.set (cshort (← lcolumn (← cursor.get)))
    wcursor.set none
    return .apply s
  else if c == ch 'n' then
    -- n: search to next match of current pattern.
    -- vglobp = vscandir; c = *vglobp++;
    let sd ← vscandir.get
    vglobp.set (some { buf := sd, pos := 1 })
    return .again { s with c := sd.getD 0 0 }
  else if c == ch 'N' then
    -- N: like n but in reverse direction.
    let sd ← vscandir.get
    let cells : Array Int := if sd.getD 0 0 == ch '/' then #[ch '?', 0] else #[ch '/', 0]
    vglobp.set (some { buf := cells, pos := 1 })
    return .again { s with c := cells.getD 0 0 }
  else if c == ch '\'' || c == ch '`' then
    -- ': return to line specified by following mark, first white position;
    -- `: return to marked line at remembered column.
    let d := c
    let mut c2 ← getesc
    if c2 == 0 then
      return .ret
    c2 := markreg c2
    if c2 == 0 then
      return .errlab
    let wd ← getmark c2
    wdot.set wd
    if wd.isNone then
      return .errlab
    if (← Xhadcnt.get) then
      return .errlab
    vmoving.set false
    let nct ← ncols.get
    let nc : Option Int := if d == ch '`' then nct.getD (c2 - 97).toNat none else none
    wcursor.set nc
    if s.opf == .vmove && (wd != some (← dot.get) || (d == ch '`' && nc != (← cursor.get))) then
      markDOT
    match nc with
    | some w =>
      vsave
      getline ((← fendcore.get).getD (wd.getD 0) 0)
      if w > (strend (← linebuf.get) : Int) then
        wcursor.set none
      getDOT
    | none => pure ()
    if (← ospeed.get) > B300 then
      hold.modify (· ||| HOLDWIG)
    return .apply { s with c := c2 }
  else if c == ch 'G' then
    -- G: goto count'th line, or last line if no count given.
    let mut cnt := s.cnt
    if !(← Xhadcnt.get) then
      cnt ← lineDOL
    s := { s with cnt := cnt }
    let wdI : Int := ((← zero.get) : Int) + cnt
    let wd := lineOf wdI
    wdot.set (some wd)
    if wdI < ((← one.get) : Int) || wdI > ((← dol.get) : Int) then
      return .errlab
    if s.opf == .vmove then
      markit wd
    vmoving.set false
    wcursor.set none
    return .apply s
  else
    if c != ch '_' then
      -- default: stuttered operators are equivalent to the operator on a
      -- line, thus turn dd into d_.
      if s.opf == .vmove || c != (← workcmd.get).getD 0 0 then
        return .errlab
    -- _: target for a line or group of lines.
    wdot.set (some (lineOf (((← dot.get) : Int) + s.cnt - 1)))
    vmoving.set false
    wcursor.set none
    return .apply s

/-- `*globp` as the C `char` it is (sign extended); 0 for a null `globp`
(not reached: ex_voper.c:741 makes it non-null first). -/
private def gpeekI : ViM Int := do
  match (← globp.get) with
  | some p =>
    let b := p.peek
    return if b ≥ 128 then (b.toNat : Int) - 256 else (b.toNat : Int)
  | none => return 0

/-- `globp++`. -/
private def gadv : ViM Unit :=
  globp.modify (·.map CPtr.next)

/-- ex_voper.c:731 label `slerr` — the search failed or was followed by
junk: restore the state saved before it and redisplay. -/
private def operate_slerr (oglobp : Option CPtr) (odot : Nat) (ocurs : Option Int) (d : Int) :
    ViM Unit := do
  globp.set oglobp
  dot.set odot
  cursor.set ocurs
  ungetchar d
  splitw.set 0
  vclean
  vjumpto (← dot.get) ocurs 0

/-- ex_voper.c:718 label `lloop` — the part of the `/`/`?` case of `operate`
that runs the search read into `genbuf` (re-entered when the match is the
current position on a line that does not fit on the screen).  `ocurs`/`odot`
are the locals saved by the caller.  `d` is a C `short`.
Deviation in representation only: `globp = vutmp` is a snapshot of the
buffer (`CPtr`).  If `address` returns NULL (not possible: the text always
starts with `/` or `?`) the C code would use a null `line *`; the port takes
index 0 for `dot = addr`/`vjumpto` and stores `none` in `wdot`. -/
private partial def operate_lloop (s : OpSt) (ocurs : Option Int) (odot : Nat) : ViM OpRes := do
  if (← vglobp.get).isNone then
    let g0 := cgetI (← genbuf.get) 0
    vscandir.modify (·.setIfInBounds 0 g0)
  let oglobp ← globp.get
  -- CP(vutmp, genbuf); globp = vutmp;
  vutmp.set (cstr (← genbuf.get))
  globp.set (some (CPtr.ofStr (← vutmp.get)))
  let d := cshort (← peekc.get)
  let mut addr : Option Nat := none
  -- fromsemi:
  repeat
    ungetchar 0
    fixech
    vcatch.set true
    let r ← try
        let a ← address (← cursor.get)
        pure (some a)
      catch
        | .vreset => pure none
        | e => throw e
    match r with
    | none =>
      vcatch.set false
      operate_slerr oglobp odot ocurs d
      return .ret
    | some a => addr := a
    vcatch.set false
    match (← globp.get) with
    | none => globp.set (some (CPtr.ofStr ByteArray.empty))
    | some p =>
      if (← peekc.get) != 0 then
        globp.set (some p.prev)
    if (← gpeekI) == ch ';' then
      -- /foo/;/bar/
      gadv
      dot.set (addr.getD 0)
      cursor.set ((← loc1.get).map Int.ofNat)
      continue
    break
  dot.set odot
  ungetchar d
  let mut c : Int := 0
  if (← gpeekI) == ch 'z' then
    gadv
    c := ch '\n'
  if any (← gpeekI) (b!"^+-.") then
    c ← gpeekI
    gadv
  let mut i : Int := 0
  repeat
    let g ← gpeekI
    if !(← xisdigit (g &&& (← TRIM.get))) then
      break
    i := wrap32 (i * 10 + g - 48)
    gadv
  if any (← gpeekI) (b!"^+-.") then
    c ← gpeekI
    gadv
  if (← gpeekI) != 0 then
    -- random junk after the pattern
    beep
    operate_slerr oglobp odot ocurs d
    return .ret
  globp.set oglobp
  splitw.set 0
  vmoving.set false
  wcursor.set ((← loc1.get).map Int.ofNat)
  if i != 0 then
    vsetsiz i
  let addrN := addr.getD 0
  if s.opf == .vmove then
    let st ← state.get
    if st == ONEOPEN || st == HARDOPEN then
      let wb ← WBOT.get
      destline.set wb
      outline.set wb
    if addrN != (← dot.get) || (← loc1.get).map Int.ofNat != (← cursor.get) then
      markDOT
    -- if (loc1 > linebuf && *loc1 == 0) loc1--;
    match (← loc1.get) with
    | some l =>
      if l > 0 && cget (← linebuf.get) l == 0 then
        loc1.set (some (l - 1))
    | none => pure ()
    let l1 : Option Int := (← loc1.get).map Int.ofNat
    if c != 0 then
      vjumpto addrN l1 c
    else
      vmoving.set false
      if l1.isSome then
        vmoving.set true
        vmovcol.set (cshort (← column l1))
      getDOT
      if (← state.get) == CRTOPEN && addrN != (← dot.get) then
        vup1
      vupdown ((addrN : Int) - ((← dot.get) : Int)) none
      if (← FLAGS (← vcline.get)) &&& VLONG != 0 && addrN == odot && (← cursor.get) == ocurs then
        cursor.set none
        return (← operate_lloop s ocurs odot)
    return .ret
  -- lastcp[-1] = 'n';
  let lc ← lastcp.get
  if lc > 0 then
    workcmd.modify (·.setIfInBounds (lc - 1) (ch 'n'))
  getDOT
  wdot.set addr
  return .apply { s with c := c, i := i }

/-- ex_voper.c:709 — the cases `/` (scan forward for following re) and `?`
(scan backward for following re) of `operate`. -/
private def operate_search (s : OpSt) : ViM OpRes := do
  if (← Xhadcnt.get) then
    return .errlab
  vsave
  let ocurs ← cursor.get
  let odot ← dot.get
  wcursor.set none
  if (← readecho s.c) then
    return .ret
  operate_lloop s ocurs odot

/-- ex_voper.c:238 — the motion `switch (c)` of `operate`. -/
private def operate_switch (s : OpSt) : ViM OpRes := do
  let c := s.c
  if c == ch 'b' || c == ch 'B' || c == ch 'W' || c == ch 'w' || c == ch 'E' || c == ch 'e'
      || c == ch '(' || c == ch ')' || c == ch '{' || c == ch '}' || c == ch '%'
      || c == ch '[' || c == ch ']' then
    operate_struct s
  else if c == ch ',' || c == ch '0' || c == ch ';' || c == ch 'F' || c == ch 'T'
      || c == ch 'f' || c == ch 't' || c == ch '|' || c == ch '^' || c == ch '$'
      || c == ch 'h' || c == CTRL (ch 'h') || c == ch 'l' || c == ch ' '
      || c == ch 'D' || c == ch 'X' || c == ch 'x' then
    operate_inline s
  else if c == ch '/' || c == ch '?' then
    operate_search s
  else
    operate_lines s

/-- ex_voper.c:542 label `errlab` — `beep(); vmacp = 0; return;`. -/
private def operate_errlab : ViM Unit := do
  beep
  vmacp.set none

/-! ex_voper.c:117 `operate(c, cnt)` — decode an operator/operand type
command.  Eventually we switch to an operator subroutine in ex_vops.c.  The
work here is setting up a function variable to point to the routine we want,
and manipulation of the variables `wcursor` and `wdot`, which mark the other
end of the affected area.  If `wdot` is zero, then the current line is the
other end, and if `wcursor` is zero, then the first non-blank location of the
other line is implied.

UB-VOPER-2: `cnt *= vgetcnt()` (ex_voper.c:222) and the window-size number
after a search (ex_voper.c:761) can overflow the C `int`; the frozen build
wraps modulo 2^32 (`wrap32`). -/
forward_impl operate := fun c0 cnt0 => do
  let mut s : OpSt := { c := c0, cnt := cnt0 }
  wcursor.set (← cursor.get)
  wdot.set none
  notecnt.set 0
  dir.set 1
  let c := c0
  let mut hadop := true
  if c == ch 'd' then
    -- d: delete operator.
    s := { s with moveop := .vdelete, deleteop := .beep }
  else if c == ch 's' || c == ch 'c' then
    if c == ch 's' then
      -- s: substitute characters, like c\040, i.e. change space.
      ungetkey (ch ' ')
      s := { s with subop := s.subop + 1 }
    -- c: change operator.
    let w0 := (← workcmd.get).getD 0 0
    if (c == ch 'c' && w0 == ch 'C') || w0 == ch 'S' then
      s := { s with subop := s.subop + 1 }
    s := { s with moveop := .vchange, deleteop := .beep }
  else if c == ch '!' then
    -- !: filter through a UNIX command.
    s := { s with moveop := .vfilter, deleteop := .beep }
  else if c == ch 'y' then
    -- y: yank operator.
    s := { s with moveop := .vyankit, deleteop := .beep }
  else if c == ch '=' || c == ch '<' || c == ch '>' then
    if c == ch '=' then
      -- =: reformat operator (for LISP).
      if (← value LISP) == 0 then
        operate_errlab
        return
    -- >: right shift operator; <: left shift operator.
    s := { s with moveop := .vshftop, deleteop := .beep }
  else if c == ch 'r' then
    -- r: replace character under cursor with single following character.
    vmacchng true
    vrep cnt0
    return
  else
    hadop := false
  if hadop then
    vmacchng true
    -- Had an operator, so accept another count.  Multiply counts together.
    if (← xisdigit (← peekkey)) then
      if (← peekkey) != ch '0' then
        let n := wrap32 (s.cnt * (← vgetcnt))
        s := { s with cnt := n }
        Xcnt.set n
        if n ≤ 0 then
          operate_errlab
          return
    -- Get next character, mapping it and saving as part of command for
    -- repeat.
    let c1 ← map (← getesc) .arrows
    s := { s with c := c1 }
    if c1 == 0 then
      return
    if s.subop == 0 then
      pushLast c1
  -- nocount:
  repeat
    s := { s with opf := s.moveop }
    match (← operate_switch s) with
    | .again s' => s := s'
    | .errlab =>
      operate_errlab
      return
    | .ret => return
    | .apply s' =>
      s := s'
      break
  -- Apply.
  if (← vreg.get) != 0 && (← wdot.get).isNone then
    wdot.set (some (← dot.get))
  s.opf.call s.c
  wdot.set none

/-! ex_voper.c:821 `find(c)` — find single character `c`, in direction `dir`
from cursor (see `findI`). -/
forward_impl find := findI

/-! ex_voper.c:839 `word(op, cnt)` — do a word motion with operator `op`, and
`cnt` more words to go after this (see `wordI`). -/
forward_impl word := wordI

/-! ex_voper.c:896 `eend(op)` — to end of word, with operator `op` (see
`eendI`). -/
forward_impl eend := eendI

/-! ex_voper.c:923 `wordof(which, wc)` — tells whether the character at `*wc`
is in a word of kind `which` (see `wordofI`). -/
forward_impl wordof := wordofI

/-! ex_voper.c:936 `wordch(wc)` — tells whether character at `*wc` is a word
character (see `wordchI`). -/
forward_impl wordch := wordchI

/-! ex_voper.c:965 `edge()` — tells when we hit the last character in the
current line (see `edgeI`). -/
forward_impl edge := edgeI

/-! ex_voper.c:980 `margin()` — tells us when we have fallen off the end of
the line (see `marginI`). -/
forward_impl margin := marginI

end Vi
