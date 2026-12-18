/-
Port of `ex_subr.c` (reference: `oracle/resolved/ex_subr.c`) — "random
routines, in alphabetical order" — plus the pieces `Vi.H.ExSubr` assigns to
this module although they have no C file of their own:

* the signal layer of PORTING.md §5 (`setsig` of ex.c:219 and `pollsig`);
* the C library character functions the reference calls directly
  (`isalpha` … `mbtowc`) on top of the `Sys` locale primitives;
* the multibyte macros of ex.h (`nextc`, `colsc`, `skipleft`, `skipright`,
  `samechar`, `xis…`, `xto…`, `printable`).

(`mbtowi`/`widthok` are implemented by `Vi.ExIo`, `wskipleft`/`wskipright`/
`wsamechar` by `Vi.ExVops3`, as their header says.)

Representation notes
* `line *` values are `Nat` indices into `fendcore`; pointer differences are
  computed in `Int`.  `addr1`/`addr2` are `Option Nat`; where the reference
  dereferences or subtracts them without a null check the port reads `none`
  as index 0 (`optI`).
* `p[n] = 0` on a C string buffer (`linebuf`, `genbuf`) is a truncation of the
  `ByteArray` (CStr convention).  `qcolumn` therefore cuts `linebuf` by
  replacing the cell content with the prefix and puts the complete line back
  afterwards.
* `vcntcol` and `lastsc` are C `short`s: stores made by this file go through
  `cshort`.
* C `%` and `/` truncate towards zero: `Int.tmod`/`Int.tdiv`.  Division by
  zero (a C trap) yields Lean's total result; see the UB notes at `backtab`
  and `tabcol`.
-/
import CODE.Vi.Basic
import CODE.Vi.Sys
import CODE.Vi.CStr
import CODE.Vi.Config
import CODE.Vi.G
import CODE.Vi.H.ExCmds2
import CODE.Vi.H.ExGet
import CODE.Vi.H.ExPut
import CODE.Vi.H.ExSubr
import CODE.Vi.H.ExTemp
import CODE.Vi.H.ExUnix
import CODE.Vi.H.ExV
import CODE.Vi.H.ExVadj
import CODE.Vi.H.ExVget
import CODE.Vi.H.ExVput
import CODE.Vi.H.Printf
-- (the list model is SPEC.ViSpec.Definitions.LineListModel; this module does not use it)

namespace Vi

/-- An `int`/`wint_t` argument as the 32-bit pattern handed to the `Sys`
primitives. -/
@[inline] private def u32 (c : Int) : UInt32 :=
  -- `Int.toInt32` wraps modulo 2^32 like `% 4294967296` but stays in machine
  -- integers (2^32 is a big `Int`: the `%` went through GMP on every call)
  c.toInt32.toUInt32

/-- A 32-bit result read back as a C `int`. -/
@[inline] private def s32 (v : UInt32) : Int :=
  -- the same value as `if v ≥ 0x80000000 then v.toNat - 2^32 else v.toNat`,
  -- without a big-`Int` intermediate
  v.toInt32.toInt

/-- A possibly null `line *` used as an operand of pointer arithmetic or
dereferenced without a check by the reference (null would be undefined
behaviour there): `none` reads as index 0. -/
@[inline] private def optI (o : Option Nat) : Int :=
  match o with
  | some x => (x : Int)
  | none => 0

/-- `v & ~01` on a `line` value. -/
@[inline] private def clr1 (v : Nat) : Nat := v - v % 2

/-! ### Signals (PORTING.md §5) -/

/-- The handler most recently installed with `setsig`, per signal number;
`none` = `setsig` was never called for it (the disposition is still the one
inherited at process start).  No C counterpart (the kernel keeps this). -/
initialize sigtab : Cell (Array (Option SigHandler)) ← Cell.new (Array.replicate 65 none)

/-- Caught signals taken from the native layer whose handler has not run yet
(a handler may leave by throwing; the signals behind it stay queued for the
next poll point).  No C counterpart. -/
initialize sigqueue : Cell (Array UInt32) ← Cell.new #[]

/-! ex.c:219 `setsig(signum, handler)` — install `handler`, return the
previous one.  For the first call per signal the previous disposition is the
real one if it is `SIG_DFL`/`SIG_IGN`, else (a handler of the Lean runtime)
the one inherited at process start. -/
forward_impl setsig := fun signum handler => do
  let i := signum.toNat
  let old ← Sys.signal signum handler.toSigMode
  let prev ← match (← sigtab.get).getD i none with
    | some h => pure h
    | none =>
      match old with
      | .dfl => pure SigHandler.dfl
      | .ign => pure SigHandler.ign
      | .catch => do
        let m ← Sys.initialSigmode signum
        pure (if m == 1 then SigHandler.ign else SigHandler.dfl)
  sigtab.modify (·.setIfInBounds i (some handler))
  return prev

/-- Run the queued handlers in arrival-scan order.  A handler that throws
leaves the rest of the queue for the next poll point. -/
private partial def runsigq : ViM Unit := do
  let q ← sigqueue.get
  if q.isEmpty then
    return
  let s := q[0]!
  sigqueue.modify (·.eraseIdx! 0)
  let signum : Int := s.toNat
  match (← sigtab.get).getD s.toNat none with
  | some .onhup => onhup_ signum
  | some .onintr => onintr_ signum
  | some .onsusp => onsusp signum
  | some .onwinch => onwinch_ signum
  | some .vintr => vintr signum
  | some .trapalarm => trapalarm signum
  /- The disposition was changed to SIG_IGN/SIG_DFL after the arrival was
     recorded: nothing to run. -/
  | _ => pure ()
  runsigq

/-! Poll point (PORTING.md §5): collect the caught signals that arrived since
the last poll and run the handlers currently installed for them. -/
forward_impl pollsig := do
  if (← Sys.sigAny) then
    for i in [1:65] do
      if (← Sys.sigTake i.toUInt32) then
        sigqueue.modify (·.push i.toUInt32)
  if !(← sigqueue.get).isEmpty then
    runsigq

/-! ### C library character classification

glibc's `<ctype.h>` tables cover −128 … 255: the entries for −128 … −2 mirror
those of 128 … 255 (so that plain `char` arguments work) and `EOF` (−1) is in
no class and maps to itself.  Arguments outside that range are undefined
behaviour in C; the port answers "false" / "unchanged" (UB note in the final
report).  The wrappers are `@[noinline]` so that the pure `Sys` primitives
are never evaluated at initialisation time, before `setlocale`. -/

@[noinline] private def ctypeIs (cls : UInt8) (c : Int) : ViM Bool := do
  if (cls == 1 || cls == 3) && 255 < c && c < 0x110000 then
    -- MB-014 (D-008 class 2): a wide character reaches a byte ctype
    -- function (isalpha on the RE delimiter or a register name); glibc
    -- reads its locale data past the table: make the same call.
    return Sys.isclassWide cls (u32 c)
  if c == -1 || c < -128 || c > 255 then
    return false
  return Sys.isclassRaw cls (u32 (c % 256))

@[noinline] private def wctypeIs (cls : UInt8) (c : Int) : ViM Bool := do
  return Sys.iswclassRaw cls (u32 c)

/-! C library `isalpha(c)`. -/
forward_impl isalpha := fun c => ctypeIs 1 c
/-! C library `isalnum(c)`. -/
forward_impl isalnum := fun c => ctypeIs 2 c
/-! C library `isspace(c)`. -/
forward_impl isspace := fun c => ctypeIs 4 c
/-! C library `isupper(c)`. -/
forward_impl isupper := fun c => ctypeIs 5 c
/-! C library `islower(c)`. -/
forward_impl islower := fun c => ctypeIs 6 c
/-! C library `isprint(c)`. -/
forward_impl isprint := fun c => ctypeIs 0 c

/-! C library `toupper(c)`. -/
forward_impl toupper := fun c => do
  if c == -1 || c < -128 || c > 255 then
    return c
  return s32 (Sys.toupperRaw (u32 (c % 256)))

/-! C library `tolower(c)`. -/
forward_impl tolower := fun c => do
  if c == -1 || c < -128 || c > 255 then
    return c
  return s32 (Sys.tolowerRaw (u32 (c % 256)))

/-! C library `iswprint(c)`. -/
forward_impl iswprint := fun c => wctypeIs 0 c
/-! C library `iswspace(c)`. -/
forward_impl iswspace := fun c => wctypeIs 4 c
/-! C library `iswupper(c)`. -/
forward_impl iswupper := fun c => wctypeIs 5 c
/-! C library `iswlower(c)`. -/
forward_impl iswlower := fun c => wctypeIs 6 c

/-! C library `towupper(c)` (the `wint_t` result read as a C `int`, so that
`WEOF` stays −1). -/
forward_impl towupper := fun c => do
  return s32 (Sys.towupperRaw (u32 c))

/-! C library `towlower(c)`. -/
forward_impl towlower := fun c => do
  return s32 (Sys.towlowerRaw (u32 c))

/-! C library `wcwidth(c)`. -/
forward_impl wcwidth := fun c => do
  return s32 (Sys.wcwidthRaw (u32 c))

/-! C library `wctomb(mb, wc)`: `(n, bytes)`; the native primitive returns no
bytes exactly when `wctomb` fails. -/
forward_impl wctomb := fun wc => do
  let b := Sys.wctombRaw (u32 wc)
  if b.size == 0 then
    return (-1, ByteArray.empty)
  return ((b.size : Int), b)

/-! C library `mbtowc(&wc, s + off, n)`: `(i, wc)`. -/
forward_impl mbtowc := fun s off n => do
  let r := Sys.mbtowcE s off.toUSize n.toUSize
  -- glibc's mbtowc stores EILSEQ for an invalid sequence: the stale value a
  -- later short write prints in UTF-8 sessions (ex_io.c:989 mbtowi, 1018 GETWC;
  -- fix29)
  let e := (r >>> 48).toUInt16
  if e != 0xffff then
    errno.set e.toNat
  return (((r >>> 32).toUInt16.toInt16.toInt : Int), s32 r.toUInt32)

/-! ### Multibyte macros of ex.h -/

/-! ex.h:549 macro `nextc(c, s, n)`. -/
forward_impl nextc := fun s off => do
  let b := cgetI s off
  let mcm ← mb_cur_max.get
  if mcm > 1 && b &&& (0o200 : Int) != 0 then
    let (n, c) ← mbtowi s off mcm.toNat
    if n > 0 then
      return (c, n.toNat)
    else if n < 0 then
      /- `(c = WEOF, 1)` -/
      return (-1, 1)
    else
      return (c, 1)
  else
    return (b, 1)

/-! ex.h:553 macro `colsc(c)`. -/
forward_impl colsc := fun c => do
  if (← mb_cur_max.get) > 1 && c &&& (0o177 : Int) != c then
    wcwidth c
  else
    return 1

/-! ex.h:554 macro `skipleft(l, p)`. -/
forward_impl skipleft := fun buf l p => do
  if (← mb_cur_max.get) > 1 &&
      (cgetI buf p &&& (0o200 : Int) != 0 ||
        (p > l && cgetI buf (p - 1) &&& (0o200 : Int) != 0)) then
    wskipleft buf l p
  else
    return -1

/-! ex.h:556 macro `skipright(l, p)`. -/
forward_impl skipright := fun buf l p => do
  if (← mb_cur_max.get) > 1 && p ≥ l && cgetI buf p &&& (0o200 : Int) != 0 then
    wskipright buf l p
  else
    return 1

/-! ex.h:558 macro `samechar(cp, c)`. -/
forward_impl samechar := fun buf cp c => do
  if (← mb_cur_max.get) > 1 && cgetI buf cp &&& (0o200 : Int) != 0 then
    wsamechar buf cp c
  else
    return cgetI buf cp == c

/-! ex.h:560 macro `xisdigit(c)`. -/
forward_impl xisdigit := fun c => do
  if (← mb_cur_max.get) > 1 then wctypeIs 3 c else return isdigit c

/-! ex.h:561 macro `xisalpha(c)`. -/
forward_impl xisalpha := fun c => do
  if (← mb_cur_max.get) > 1 then wctypeIs 1 c else isalpha c

/-! ex.h:562 macro `xisalnum(c)`. -/
forward_impl xisalnum := fun c => do
  if (← mb_cur_max.get) > 1 then wctypeIs 2 c else isalnum c

/-! ex.h:563 macro `xisspace(c)`. -/
forward_impl xisspace := fun c => do
  if (← mb_cur_max.get) > 1 then iswspace c else isspace c

/-! ex.h:564 macro `xisupper(c)`. -/
forward_impl xisupper := fun c => do
  if (← mb_cur_max.get) > 1 then iswupper c else isupper c

/-! ex.h:565 macro `xislower(c)`. -/
forward_impl xislower := fun c => do
  if (← mb_cur_max.get) > 1 then iswlower c else islower c

/-! ex.h:566 macro `xtolower(c)`. -/
forward_impl xtolower := fun c => do
  if (← mb_cur_max.get) > 1 then towlower c else tolower c

/-! ex.h:567 macro `xtoupper(c)`. -/
forward_impl xtoupper := fun c => do
  if (← mb_cur_max.get) > 1 then towupper c else toupper c

/-! ex.h:344 macro `printable(c)`. -/
forward_impl printable := fun c => do
  if c &&& INVBIT != 0 then
    return false
  let t := c &&& (← TRIM.get)
  if (← mb_cur_max.get) > 1 then iswprint t else isprint t

/-! ### ex_subr.c -/

/-- A C integer division by zero.  The frozen binary is killed by SIGFPE at
that point (wait status "signal 8", nothing is cleaned up).  The port ends the
same way: default disposition, the signal unblocked, raised on the own process.
Since 1.0.4 only `tabcol` uses it (`backtab` does not divide by 0 any more). -/
private def divideByZero {α : Type} : ViM α := do
  -- D-008 class 1 (`Sys.crash`: the signal is unblocked in the calling
  -- thread before it is raised, so it cannot stay pending while another
  -- runtime thread blocks it)
  discard <| (Sys.crash Sys.SIGFPE : IO Unit)
  throw (Unwind.exit 136)

/-! ex_subr.c:106 `backtab(i)`.  `value(SHIFTWIDTH) == 0` (`:set sw=0`) makes
`i % value(SHIFTWIDTH)` a division by zero: the original is killed by SIGFPE
(probed: `:set ai sw=0`, open a line below an indented one, `^D` in insert
mode).  Since 1.0.4 a deliberate difference: with a width of 0 the column
stays as it is. -/
forward_impl backtab := fun i => do
  let sw ← value SHIFTWIDTH
  if sw == 0 then
    return if i < 0 then 0 else i
  let mut j := Int.tmod i sw
  if j == 0 then
    j := sw
  let i := i - j
  return if i < 0 then 0 else i

/-! ex_subr.c:120 `change()`. -/
forward_impl change := do
  tchng.modify (· + 1)
  chng.set (← tchng.get)
  fixedzero.set false

/-! ex_subr.c:135 `column(cp)` — columns occupied by printing `linebuf`
through position `cp`; `none` (NOSTR) is `&linebuf[LBSIZE - 2]`. -/
forward_impl column := fun cp => do
  let cp ← match cp with
    | some c => pure c
    | none => pure (((← LBSIZE.get) : Int) - 2)
  qcolumn (some cp) none

/-! ex_subr.c:144 `lcolumn(cp)`. -/
forward_impl lcolumn := fun cp => do
  return (← column cp) - ((← lastsc.get) - 1)

/-! ex_subr.c:154 `comment()` — ignore a comment to the end of the line;
eats the trailing newline. -/
forward_impl comment := do
  let mut c ← getchar
  while c != 10 && c != EOF do
    c ← getchar
  if c == EOF then
    ungetchar c

/-! ex_subr.c:222 `copyw(to, from, size)` — ascending element-wise copy
inside the line table (overlap semantics of the C loop). -/
forward_impl copyw := fun to from_ size => do
  if size > 0 then
    fendcore.modify (LineTab.copyAsc · to from_ size.toNat)

/-- `copyw`/`copywR` (`desc`) on signed line pointers (FIX10): nothing is
touched unless `size > 0`; then a source or destination slot below `zero`
is in front of the line table and the reference dies from SIGSEGV (D-008
class 1; the copies made before the fault are not observable). -/
def copyLines (desc : Bool) (to from_ size : Int) : ViM Unit := do
  if size ≤ 0 then
    return
  if to < 0 || from_ < 0 then
    Sys.crash
  if desc then copywR to.toNat from_.toNat size else copyw to.toNat from_.toNat size

/-! ex_subr.c:232 `copywR(to, from, size)` — descending element-wise copy. -/
forward_impl copywR := fun to from_ size => do
  if size > 0 then
    fendcore.modify (LineTab.copyDesc · to from_ size.toNat)

/-! ex_subr.c:247 `dingdong()`.  `'\207'` is a (signed) `char` constant:
−121. -/
forward_impl dingdong := do
  let vb ← VB.get
  if vb.isSome then
    putpad vb
  else if (← value ERRORBELLS) != 0 then
    discard <| putch (-121)

/-! ex_subr.c:257 `fixindent(indent)`. -/
forward_impl fixindent := fun indent => do
  let gb ← genbuf.get
  let i ← whitecnt gb
  let cp ← vpastwh gb 0
  if cget gb cp == 0 && i == indent && cget (← linebuf.get) 0 == 0 then
    /- genbuf[0] = 0 -/
    genbuf.set ByteArray.empty
    return i
  /- CP(genindent(i), cp) -/
  let rest := cstrFrom gb cp
  let e ← genindent i
  genbuf.modify fun g => g.extract 0 e ++ rest
  return i

/-! ex_subr.c:273 `filioerr(cp)`. -/
forward_impl filioerr_ := fun cp => do
  let oerrno ← errno.get
  lprintf (b!"\"%s\"") #[.str cp]
  errno.set oerrno
  syserror

/-! ex_subr.c:283 `genindent(indent)` — writes the white space over the start
of `genbuf` (no NUL is stored: what was behind it stays). -/
forward_impl genindent := fun indent => do
  let ts ← value TABSTOP
  let mut ws := ByteArray.empty
  let mut indent := indent
  while indent ≥ ts do
    ws := ws.push 9
    indent := indent - ts
  while indent > 0 do
    ws := ws.push 32
    indent := indent - 1
  let n := ws.size
  genbuf.modify fun g => if g.size ≤ n then ws else ws.copySlice 0 g 0 n
  return n

/-! ex_subr.c:295 `getDOT()`. -/
forward_impl getDOT := do
  getline ((← fendcore.get).getD (← dot.get) 0)

/-! ex_subr.c:302 `getmark(c)`.  (`c` comes from `markreg`; a `c` below `'a'`
would index before `names` in C.) -/
forward_impl getmark := fun c => do
  if (← preinit.get) then
    -- REF-UB-A3-002: `for (addr = one; addr <= dol; addr++)` with
    -- one == dol == NULL reads `*NULL`.
    -- lean-vi 1.0.6 (D-082): refused.
    error (b!"Can't use the buffer during start-up")
  let nm := (← names.get).getD (c - 97).toNat 0
  let d ← dol.get
  -- FIX10: with `dol` below `zero` the loop runs zero times
  if d < ((← one.get) : Int) then
    return none
  let d := d.toNat
  let ft ← fendcore.get
  /- for (addr = one; addr <= dol; addr++)
       if (names[c - 'a'] == (*addr &~ 01)) return (addr);
     (`LineTable.findLine`, laws in `PROOF.ViProofs.Lemmas.LineTable`) -/
  return LineTab.findLine ft nm (← one.get) d

/-! ex_subr.c:326 `ignnEOF()`. -/
forward_impl ignnEOF := do
  let c ← getchar
  if c == EOF then
    ungetchar c
  else if c == 34 then
    comment

/-! ex_subr.c:337 `is_white(c)`. -/
forward_impl is_white := fun c => do
  return (← isspace (c &&& (0o377 : Int))) && c != 10 && c != 13 && c != 12 && c != 11

/-! ex_subr.c:349 `junk(c)`. -/
forward_impl junk := fun c => do
  if c != 0 && (← value BEAUTIFY) == 0 then
    return false
  if (← printable c) then
    return false
  if c == 9 || c == 10 || c == 12 then
    return false
  return true

/-! ex_subr.c:373 `killed()`. -/
forward_impl killed := do
  killcnt (optI (← addr2.get) - optI (← addr1.get) + 1)

/-! ex_subr.c:380 `killcnt(cnt)`.  (`Command` is never empty when this is
reached; `Command + 1` and `Command[strlen(Command) - 1]` of an empty string
would read outside it.) -/
forward_impl killcnt := fun cnt => do
  if (← inopen.get) != 0 then
    notecnt.set cnt
    setNotenam ByteArray.empty
    notesgn.set ByteArray.empty
    return
  if !(← notable cnt) then
    return
  discard <| ex_printf (b!"%d lines") #[.int cnt]
  if (← value TERSE) == 0 then
    let cmd := cstr (← Command.get)
    discard <| ex_printf (b!" %c%s") #[.chr (cgetI cmd 0 ||| (32 : Int)), .str (cmd.extract 1 cmd.size)]
    if cmd.size == 0 || cget cmd (cmd.size - 1) != 101 then
      discard <| putchar 101
    discard <| putchar 100
  putNFL

/-! ex_subr.c:409 `lineDOL()`. -/
forward_impl lineDOL := do
  return lineno (← dol.get)

/-! ex_subr.c:416 `lineDOT()`. -/
forward_impl lineDOT := do
  return lineno (← dot.get)

/-! ex_subr.c:423 `markDOT()`. -/
forward_impl markDOT := do
  markpr (← dot.get)

/-! ex_subr.c:430 `markpr(which)`. -/
forward_impl markpr := fun which => do
  let io_ ← inopen.get
  if ((← inglobal.get) == 0 || io_ != 0) && (← preinit.get) then
    -- REF-UB-A3-002: `which` is NULL-based (always <= endcore): `*which` faults.
    -- lean-vi 1.0.6 (D-082): refused.
    error (b!"Can't use the buffer during start-up")
  if ((← inglobal.get) == 0 || io_ != 0) && (which : Int) ≤ (← endcore.get) then
    let v := (← fendcore.get).getD which 0
    names.modify (·.setIfInBounds 26 (clr1 v))
    if io_ != 0 then
      let cur ← cursor.get
      ncols.modify (·.setIfInBounds 26 cur)

/-! ex_subr.c:458 `mesg(str)` — decode the terse/verbose strings:
`xxx@yyy` → `xxx` if terse, else `xxx yyy`; `xxx|yyy` → `xxx` if terse, else
`yyy`.  The scan goes on behind a separator that was replaced by NUL (the C
loop steps over it), so every later `@`/`|` is treated too.  `genbuf` is
left holding the edited copy (cut at the first NUL stored). -/
forward_impl mesg := fun str => do
  let terse := (← value TERSE) != 0
  let s := cstr str
  let mut g := s
  let mut cut : Option Nat := none
  for i in [0:s.size] do
    let c := s[i]!
    if c == 64 then
      if terse then
        if cut.isNone then
          cut := some i
      else
        g := g.set! i 32
    else if c == 124 then
      if !terse then
        genbuf.set g
        return g.extract (i + 1) g.size
      if cut.isNone then
        cut := some i
  let r := match cut with
    | some k => g.extract 0 k
    | none => g
  genbuf.set r
  return r

/-! ex_subr.c:483 `merror1(seekpt)`. -/
forward_impl merror1 := fun seekpt => do
  linebuf.set (lcpy seekpt (← LBSIZE.get))

/-! ex_subr.c:497 `vmerror(seekpt, ap)`. -/
forward_impl vmerror := fun seekpt args => do
  match seekpt with
  | none => return
  | some sp =>
    let mut cp : Nat := 0
    merror1 sp
    if cget (← linebuf.get) 0 == 10 then
      putnl
      cp := cp + 1
    if (← inopen.get) > 0 && (← CE.get).isSome then
      vclreol
    let so ← SO.get
    let se ← SE.get
    if so.isSome && se.isSome then
      putpad so
    let m ← mesg (cstrFrom (← linebuf.get) cp)
    discard <| vprintf m args
    let so ← SO.get
    let se ← SE.get
    if so.isSome && se.isSome then
      putpad se

/-! ex_subr.c:517 `merror(cp, ...)`. -/
forward_impl merror := fun cp args => do
  if cp.isNone then
    return
  vmerror cp args

/-- ex_subr.c:532 `static long pg` of `morelines` — lines obtained per call
(page size / `sizeof (line)`), 0 until the first call. -/
initialize morelines_pg : Cell Int ← Cell.new 0

/-- Model of the kernel refusing `sbrk` in `morelines` (see the allocator
note in `Vi.H.ExSubr`): if set, the largest number of line-table slots
(`fendcore.size`) the "break" may reach.  Default: unlimited.  No C
counterpart; nothing in the port sets it (it exists so that the error paths
can be exercised from a test). -/
initialize morelines_limit : Cell (Option Nat) ← Cell.new none

/-! ex_subr.c:529 `morelines()` — `sbrk(pg * sizeof (line))`, `endcore += pg`.
`sysconf(_SC_PAGESIZE)` of the frozen build's platform is 4096, `sizeof
(line)` is 4.  The `sbrk` failure is modelled by `morelines_limit` and by
asking the kernel for the same amount of memory (`Sys.vmProbe`). -/
forward_impl morelines := do
  if (← morelines_pg.get) == 0 then
    let mut p : Int := 4096
    if p ≤ 0 || p ≥ 65536 then
      p := 4096
    morelines_pg.set (Int.tdiv p 4)
  let pg ← morelines_pg.get
  let n := pg.toNat
  match (← morelines_limit.get) with
  | some lim =>
    if (← fendcore.get).size + n > lim then
      return -1
  | none => pure ()
  if (← Sys.vmProbe (n * 4).toUInt64) < 0 then
    return -1
  fendcore.modify fun a => Id.run do
    let mut a := a
    for _ in [0:n] do
      a := a.push 0
    return a
  endcore.modify (· + pg)
  return 0

/-! ex_subr.c:553 `nonzero()`. -/
forward_impl nonzero := do
  if (← addr1I) == some ((← zero.get) : Int) then   -- signed (FIX10)
    notempty
    error (b!"Nonzero address required@on this command")

/-! ex_subr.c:564 `notable(i)`. -/
forward_impl notable := fun i => do
  return !(← hush.get) && (← inglobal.get) == 0 && i > (← value REPORT)

/-! ex_subr.c:572 `notempty()`. -/
forward_impl notempty := do
  if (← dol.get) == (← zero.get) then
    error (b!"No lines@in the buffer")

/-! ex_subr.c:581 `netchHAD(cnt)`. -/
forward_impl netchHAD := fun cnt => do
  netchange ((← lineDOL) - cnt)

/-! ex_subr.c:588 `netchange(i)`. -/
forward_impl netchange := fun i => do
  let mut i := i
  let cp : ByteArray ←
    if i > 0 then
      pure (b!"more ")
    else
      i := -i
      pure (b!"fewer ")
  notesgn.set cp
  if (← inopen.get) != 0 then
    notecnt.set i
    setNotenam ByteArray.empty
    return
  if !(← notable i) then
    return
  let m ← mesg (b!"%d %slines@in file after %s")
  discard <| ex_printf m #[.int i, .str cp, .str (← Command.get)]
  putNFL

/-! ex_subr.c:613 `printof(c)` — print an escape sequence corresponding to
`c` (all but its last character, which is returned). -/
forward_impl printof := fun c => do
  let nums := b!"01234567"
  if (← mb_cur_max.get) > 1 && c &&& INVBIT == 0 && c &&& ~~~(0o177 : Int) != 0 then
    let (n0, mb0) ← wctomb (c &&& (← TRIM.get))
    /- if ((n = wctomb(mb, c & TRIM)) <= 0) { n = 1; *mb = 0; } -/
    let (n, mb) := if n0 ≤ 0 then ((1 : Int), ByteArray.mk #[0]) else (n0, mb0)
    let mut x : Int := EOF
    for i in [0:n.toNat] do
      /- `mb[i]` is a (signed) `char` -/
      let b := cget mb i
      let sb : Int := if b ≥ 128 then (b.toNat : Int) - 256 else (b.toNat : Int)
      x ← printof (sb ||| INVBIT)
      if i + 1 < n.toNat then
        discard <| normchar x
    return x
  let c := c &&& (0o377 : Int)
  if c < 0o40 || c == DELETE then
    discard <| normchar 94
    return if c == DELETE then 63 else c ||| (64 : Int)
  discard <| normchar 92
  discard <| normchar (cgetI nums ((c &&& ~~~(0o77 : Int)) >>> 6).toNat)
  let c := c &&& (0o77 : Int)
  let d := c &&& (0o7 : Int)
  if c > d then
    discard <| normchar (cgetI nums ((c - d) >>> 3).toNat)
  else
    discard <| normchar (cgetI nums 0)
  return cgetI nums d.toNat

/-! ex_subr.c:652 `putmark(addr)`. -/
forward_impl putmark := fun addr => do
  putmk1 addr (← putline)

/-! ex_subr.c:659 `putmk1(addr, n)`. -/
forward_impl putmk1 := fun addr n => do
  let v := (← fendcore.get).getD addr 0
  let oldglobmk := v % 2
  /- *addr &= ~1 -/
  let a := v - oldglobmk
  let first := if (← anymarks.get) then 0 else 26
  names.modify fun nm => Id.run do
    let mut nm := nm
    for i in [first:27] do
      if nm.getD i 0 == a then
        nm := nm.setIfInBounds i n
    return nm
  fendcore.modify (·.setIfInBounds addr (n ||| oldglobmk))

/-! ex_subr.c:684 `qcolumn(lim, gp)`.  The temporary `lim[n] = 0` is a
truncation of `linebuf`; `lim[n] = x` puts the line back.  A cut position at
or behind the end of the string changes nothing (C: it hits the NUL, or —
for `column(NOSTR)` — bytes of the buffer behind it). -/
forward_impl qcolumn := fun lim gp => do
  let OO ← Outchar.get
  Outchar.set .qcount
  vcntcol.set 0
  let mut saved : Option ByteArray := none
  match lim with
  | some l =>
    let lb ← linebuf.get
    let mut k : Nat := 0
    if l < 0 then
      /- lim = linebuf; n = 0 -/
      k := 0
    else
      let n ← skipright lb 0 l.toNat
      k := ((l : Int) + n).toNat
    /- x = lim[n], lim[n] = 0 -/
    if k < lb.size then
      saved := some lb
      linebuf.set (lb.extract 0 k)
  | none => pure ()
  let max : Int ←
    if (← inopen.get) != 0 then
      pure ((← WLINES.get) * (← WCOLS.get))
    else
      pure (-1)
  discard <| pline 0 max
  /- if (lim != NULL) lim[n] = x -/
  match saved with
  | some lb => linebuf.set lb
  | none => pure ()
  match gp with
  | some g =>
    let mut p : Nat := 0
    while cget g p != 0 do
      let (c, i) ← nextc g p
      discard <| putchar c
      p := p + i
  | none => pure ()
  Outchar.set OO
  return (← vcntcol.get)

/-! ex_subr.c:715 `qcount(c)`. -/
forward_impl qcount := fun c => do
  if c == 9 then
    let ts ← value TABSTOP
    vcntcol.modify fun v => cshort (v + (ts - Int.tmod v ts))
    lastsc.set 1
    return c
  /-
   - Take account of filler characters inserted at the end of
   - the visual line if a multi-column character does not fit.
   -/
  let ls := cshort (← colsc (c &&& (← TRIM.get) &&& ~~~MULTICOL))
  lastsc.set ls
  let wc ← WCOLS.get
  let mut v ← vcntcol.get
  while v < wc && v + ls - 1 ≥ wc do
    v := cshort (v + 1)
  v := cshort (v + (if c &&& MULTICOL != 0 then 1 else ls))
  vcntcol.set v
  return c

/-! ex_subr.c:734 `reverse(a1, a2)` — `LineTable.reverseRange` (laws in
`PROOF.ViProofs.Lemmas.LineTable`). -/
forward_impl reverse := fun a1 a2 => do
  fendcore.modify (LineTab.reverseRange · a1 a2)

/-! ex_subr.c:748 `save(a1, a2)`. -/
forward_impl save := fun a1 a2 => do
  if !(← FIXUNDO) then
    return
  if (← preinit.get) then
    -- REF-UB-A3-002: `endcore - truedol` is huge with truedol == NULL, no
    -- core is obtained and `copywR`/`copyw` store through NULL-based
    -- addresses.
    -- lean-vi 1.0.6 (D-082): refused.
    error (b!"Can't use the buffer during start-up")
  undkind.set UNDNONE
  undadot.set (← dot.get)
  -- FIX10: all pointers signed (`a2`, `dol`, `unddol`, `truedol` may lie
  -- below `zero` after `u!` of a stale range, see `dol`); `copyLines`
  -- dies where C would touch a slot below `zero`.
  let more : Int := (a2 - a1 + 1) - ((← unddol.get) - (← dol.get))
  while more > (← endcore.get) - (← truedol.get) do
    if (← morelines) < 0 then
      error (b!"Out of memory@saving lines for undo - try using ed")
  let ud ← unddol.get
  let td ← truedol.get
  if more != 0 then
    copyLines (more > 0) (ud + more + 1) (ud + 1) (td - ud)
  unddol.set (ud + more)
  truedol.set (td + more)
  copyLines false ((← dol.get) + 1) a1 (a2 - a1 + 1)
  undkind.set UNDALL
  unddel.set (a1 - 1)
  setUndap1 a1.toNat   -- a1 >= zero: every caller passes addr1 or one
  setUndap2 (a2 + 1)

/-! ex_subr.c:782 `save12()`. -/
forward_impl save12 := do
  save ((← addr1I).getD 0) ((← addr2I).getD 0)

/-! ex_subr.c:789 `saveall()`. -/
forward_impl saveall := do
  save (← one.get) (← dol.get)   -- dol may lie below zero (FIX10)

/-! ex_subr.c:796 `span()`. -/
forward_impl span := do
  return (← addr2I).getD 0 - (← addr1I).getD 0 + 1   -- signed (FIX10)

/-! ex_subr.c:803 `synced()`. -/
forward_impl synced := do
  chng.set 0
  tchng.set 0
  xchng.set 0

/-! ex_subr.c:813 `skipwh()`. -/
forward_impl skipwh := do
  let mut wh : Int := 0
  while (← is_white (← peekchar)) do
    wh := wh + 1
    ignchar
  return wh

/-! ex_subr.c:826 `vsmerror(seekpt, ap)`. -/
forward_impl vsmerror := fun seekpt args => do
  match seekpt with
  | none => return
  | some sp =>
    merror1 sp
    if (← inopen.get) != 0 && (← CE.get).isSome then
      vclreol
    let so ← SO.get
    let se ← SE.get
    if so.isSome && se.isSome then
      putpad so
    let m ← mesg (← linebuf.get)
    vlprintf m args
    let so ← SO.get
    let se ← SE.get
    if so.isSome && se.isSome then
      putpad se

/-! ex_subr.c:842 `smerror(seekpt, ...)`. -/
forward_impl smerror := fun seekpt args => do
  if seekpt.isNone then
    return
  vsmerror seekpt args

/-! ex_subr.c:863 `strcLIN(dp)`. -/
forward_impl strcLIN := fun dp => do
  linebuf.set (lcpy dp (← LBSIZE.get))

/-! ex_subr.c:870 `syserror()` — the text is the C library's
`strerror(errno)` (the reference never sets `LC_MESSAGES`, so the messages
are the untranslated ones). -/
forward_impl syserror_ := do
  dirtcnt.set 0
  discard <| putchar 32
  let text ← Sys.strerror (u32 (← errno.get))
  error (b!"%s") #[.str text]

/-! ex_subr.c:884 `tabcol(col, ts)` — the column number that results from
being in column `col` and hitting a tab, where tabs are set every `ts`
columns.  Works right for `col > TCOLUMNS`, even if `ts` does not divide
`TCOLUMNS`. -/
forward_impl tabcol := fun col ts => do
  let tc ← TCOLUMNS.get
  let mut col := col
  let mut offset : Int := 0
  if col ≥ tc then
    if tc == 0 then
      divideByZero
    offset := tc * Int.tdiv col tc
    col := col - offset
  if ts == 0 then
    divideByZero
  return col + ts - Int.tmod col ts + offset

/-! ex_subr.c:898 `vfindcol(i)`. -/
forward_impl vfindcol := fun i => do
  let OO ← Outchar.get
  let mut n : Nat := 0
  Outchar.set .qcount
  discard <| qcolumn (some (-1)) none
  let lb ← linebuf.get
  let mut cp : Nat := 0
  while cget lb cp != 0 && (← vcntcol.get) < i do
    let (c, k) ← nextc lb cp
    n := k
    discard <| putchar c
    cp := cp + n
  if cp != 0 then
    cp := cp - n
  Outchar.set OO
  return cp

/-! ex_subr.c:917 `vskipwh(cp)`. -/
forward_impl vskipwh := fun buf cp => do
  let mut cp := cp
  while (← is_white (cgetI buf cp)) && cget buf (cp + 1) != 0 do
    cp := cp + 1
  return cp

/-! ex_subr.c:927 `vpastwh(cp)`. -/
forward_impl vpastwh := fun buf cp => do
  let mut cp := cp
  while (← is_white (cgetI buf cp)) do
    cp := cp + 1
  return cp

/-! ex_subr.c:936 `whitecnt(cp)`. -/
forward_impl whitecnt := fun cp => do
  let ts ← value TABSTOP
  let mut i : Int := 0
  let mut k : Nat := 0
  while true do
    let c := cget cp k
    k := k + 1
    if c == 9 then
      i := i + (ts - Int.tmod i ts)
    else if c == 32 then
      i := i + 1
    else
      break
  return i

/-! ex_subr.c:958 `markit(addr)`. -/
forward_impl markit := fun addr => do
  if addr != (← dot.get) && addr ≥ (← one.get) && addr ≤ (← dol.get) then
    markDOT

/-- D-076 (lean-vi only): the part of the line after the cursor that `R`
leaves once the typed text `typed` has replaced its first characters, one for
each character typed, as `vmaxrep` drops them at Esc; it stops at the end of
the line (where `vmaxrep` in a multibyte locale reads on). -/
private def hupAfterReplace (tail typed : ByteArray) : ViM ByteArray := do
  if (← mb_cur_max.get) > 1 then
    let mut gp : Nat := 0
    let mut gn : Nat := 0
    while gp < typed.size do
      gp := gp + max 1 (← wskipright typed 0 gp).toNat
      gn := gn + 1
    let mut cp : Nat := 0
    let mut c : Nat := 0
    while c < gn && cp < tail.size do
      cp := cp + max 1 (← wskipright tail 0 cp).toNat
      c := c + 1
    return tail.extract (min cp tail.size) tail.size
  else
    return tail.extract (min typed.size tail.size) tail.size

/-- D-076 (lean-vi only; the original loses this line): when a hangup or
termination signal comes, or the terminal read fails, while visual or open
mode waits for a command or for a key of typed text (`hupvis`), store the line under the cursor as Esc would
leave it (the typed text once, whatever the count; without it if the line would
then be too long, as Esc too stores it then), so that the recovery copy has it
and a change only to that line still makes a copy.  The text is stored as typed:
what Esc does to it besides (abbreviations, autoindent, wrapmargin) is not done.
It is what `vsave` (the original's step before a `:` command) would store then.
Nothing is done for the key after `r`, in a macro or a repeat, or in the echo
area; and only once.  If storing
fails, the count of changes is put back and the steps of the original follow
with what is stored. -/
forward_impl hupSaveLine := do
  let some v ← hupvis.get | return
  hupvis.set none
  if (← inopen.get) != 1 || (← inglobal.get) != 0 || (← vglobp.get).isSome ||
      (← vmacp.get).isSome then
    return
  let d ← dot.get
  if d < (← one.get) || d > (← dol.get) then
    return
  if (← hupdone.get) then
    return
  hupdone.set true
  let lb := cstr (← linebuf.get)
  let mut line := lb
  match v with
  | .cmd => pure ()
  | .ins gc commch =>
    if commch == ('r'.toNat : Int) || (← splitw.get) != 0 then
      return
    let cu := ((← cursor.get).getD 0).toNat
    if cu > lb.size then
      return
    let typed := cstr (ctrunc (← genbuf.get) gc)
    let mut tail := lb.extract cu lb.size
    if commch == ('R'.toNat : Int) then
      tail ← hupAfterReplace tail typed
    line := lb.extract 0 cu ++ typed ++ tail
    -- too long: without the typed text, as Esc then stores it (`vmaxrep`)
    if line.size + 2 > (← LBSIZE.get) then
      line := lb.extract 0 cu ++ tail
  if line.size + 2 > (← LBSIZE.get) then
    return
  -- `putline` counts the change before it stores, so a failed store puts these back
  let (chng0, tchng0, fixedzero0) := (← chng.get, ← tchng.get, ← fixedzero.get)
  try
    getDOT
    if cstrcmp (cstr (← linebuf.get)) line != 0 then
      strcLIN line
      putmark d
  catch
    | .exit c => throw (.exit c)
    | _ =>
      chng.set chng0
      tchng.set tchng0
      fixedzero.set fixedzero0

/-! ex_subr.c:1000 `onhup(signum)` — when a hangup occurs our actions are
similar to a preserve command.  If the buffer has not been [Modified], then
we do nothing but remove the temporary files and exit.  Otherwise, we sync
the temp file and then attempt a preserve.  If the preserve succeeds, we
unlink our temp files.  If the preserve fails, we leave the temp files as
they are as they are a backup even without preservation if they are not
removed. -/
forward_impl onhup_ := fun _signum => do
  /-
   - USG tty driver can send multiple HUP's!!
   -/
  discard <| setsig Sys.SIGINT .ign
  discard <| setsig Sys.SIGHUP .ign
  hupSaveLine    -- D-076
  if (← chng.get) == 0 then
    cleanup true
    exitex 0
  -- setexit() re-arms `resetlab` (see `resetlabFileinit`)
  resetlabFileinit.set false
  try
    if (← preserve) then
      cleanup true
      exitex 0
  catch
    | .reset => pure ()
    | e => throw e
  exitex 1

/-! ex_subr.c:1030 `onintr(signum)` — an interrupt occurred.  Drain any
output which is still in the output buffering pipeline.  Catch interrupts
again.  Unless we are in visual reset the output state (out of -nl mode,
e.g).  Then like a normal error (with the \n before Interrupt suppressed in
visual mode).

UB note: the message is `"\nInterrupt" + inopen`; with `inopen == -1`
(interrupt inside a global or macro run from visual) that is the address of
the byte before the literal, which in the frozen binary is the terminating
NUL of the preceding literal `"%s"` — an empty message. -/
forward_impl onintr_ := fun _signum => do
  discard <| Sys.alarm 0    /- in case we were called from map -/
  draino
  let io_ ← inopen.get
  if io_ == 0 then
    pstop
    setlastchar 10
  let msg : ByteArray :=
    if io_ < 0 then ByteArray.empty
    else (b!"\nInterrupt").extract io_.toNat 10
  error msg

/-! ex_subr.c:1048 `setrupt()` — if we are interruptible, enable interrupts
again.  In some critical sections we turn interrupts off, but not very
often. -/
forward_impl setrupt := do
  if (← ruptible.get) then
    discard <| setsig Sys.SIGINT (if (← inopen.get) != 0 then .vintr else .onintr)
    if (← dosusp.get) then
      discard <| setsig Sys.SIGTSTP .onsusp

/-! ex_subr.c:1061 `preserve()`.  The child leaves through `exec` or
`_exit(1)` (`exitex(1)` in a forked child, PORTING.md §5). -/
forward_impl preserve := do
  tflush
  synctmp
  let path := Config.EXPRESERVE
  let argv : Array ByteArray := #[b!"expreserve"]
  let tf ← tfile.get
  let p ← Sys.fork
  pid.set (if p < 0 then -1 else p.toInt)
  if p < 0 then
    -- the failed fork stores its errno (ex_subr.c:1068; EAGAIN; fix29c)
    errno.set (-p).toInt
    return false
  if p == 0 then
    discard <| Sys.close 0
    discard <| Sys.dup tf.toInt32.toUInt32
    discard <| Sys.execv path argv
    discard <| Sys.exitNow 1
    exitex 1
  waitfor
  if (← rpid.get) == (← pid.get) && (← status.get) == 0 then
    return true
  return false

/-! ex_subr.c:1084 `exitex(i)` — `_exit(i)` (or `failed`).  The main editor
process (`getpid() == ppid`, the test `error1` uses for "only children die")
terminates by unwinding to `main` with `Unwind.exit`; any other process — a
forked child, or the editor after `ppid = 0` (ex.c:547) — calls `_exit`
right here. -/
forward_impl exitex_ := fun i => do
  let f ← failed.get
  let i := if f != 0 && i == 0 then f else i
  let code := (i % 256).toNat
  if (← Sys.getpid).toInt != (← ppid.get) then
    discard <| Sys.exitNow code.toUInt32
  throw (Unwind.exit code.toUInt8)

/-! ex_subr.c:1103 `onsusp(signum)` — we have just gotten a susp.  Suspend
and prepare to resume.  `sigemptyset(&set); sigprocmask(SIG_SETMASK, &set,
NULL)` empties the signal mask of the editor thread: every signal is
unblocked in turn. -/
forward_impl onsusp := fun _signum => do
  let f ← setty (← normf.get)
  vnfl
  putpad (← TE.get)
  flush

  for s in [1:65] do
    discard <| Sys.sigmask 1 s.toUInt32
  discard <| setsig Sys.SIGTSTP .dfl
  discard <| Sys.kill 0 Sys.SIGTSTP

  /- the pc stops here -/

  discard <| setsig Sys.SIGTSTP .onsusp
  vcontin false
  discard <| setty f
  if (← inopen.get) == 0 then
    error none
  else
    let (rc, packed) ← Sys.winsizeRaw 0
    -- a failing ioctl(0, TIOCGWINSZ) stores its errno (ex_subr.c:1132; fix29c)
    if rc < 0 then
      errno.set (-rc).toInt
    if rc ≥ 0 then
      let rows : Int := (packed >>> 16).toNat
      let cols : Int := (packed &&& 0xffff).toNat
      let w ← winsz.get
      if rows != w.ws_row || cols != w.ws_col then
        onwinch (Sys.SIGWINCH.toNat : Int)
    if (← vcnt.get) < 0 then
      vcnt.modify (fun v => -v)
      if (← state.get) == VISUAL then
        vclear
      else if (← state.get) == CRTOPEN then
        vcnt.set 0
    vdirty 0 (← TLINES.get)
    vrepaint (← cursor.get)

/-! ex_subr.c:1154 `safecp(s1, s2, max, msg, ...)` — `strcpy()` checking the
maximum size of `s1`, printing `msg` in case of overflow. -/
forward_impl safecp := fun store s2 max msg args => do
  let s := cstr s2
  if s.size < max then
    store s
    return
  store (s.extract 0 max)
  verror_ (some msg) args
  exitex 0o175

/-! ex_subr.c:1174 `safecat(s1, s2, max, msg, ...)` — `strcat()` checking the
maximum size of `s1`, printing `msg` in case of overflow. -/
forward_impl safecat := fun s1 store s2 max msg args => do
  let d := cstr s1
  let s := cstr s2
  /- while (max && *s1) max--, s1++; -/
  let room := max - min d.size max
  if s.size < room then
    store (d ++ s)
    return
  store (d ++ s.extract 0 room)
  verror_ (some msg) args
  exitex 0o175

/-! ex_subr.c:1196 `grow(msg, tolb0, tolb1, togb0, togb1)` — grow the line
and generic buffers.  `realloc` cannot fail in the port (see the allocator
note in `Vi.H.ExSubr`), so the `synced(); error(msg)` branch is not
reachable and `msg` is unused. -/
forward_impl grow := fun _msg => do
  LBSIZE.modify (· + 4096)

end Vi
