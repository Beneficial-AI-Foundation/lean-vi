/-
Port of `ex_re.c` (reference: `oracle/resolved/ex_re.c`, built with `UXRE`).

Global, substitute and regular expressions.  Very similar to ed, with some re
extensions and confirmed substitute.

The regular expression library of the reference (`regcomp`/`regexec`/
`regerror`/`regfree` of the bundled libuxre) is the pure Lean engine
`Vi.Regex` (`CODE.Vi.Core.Regex`).

Representation notes

* **`re.Expbuf`** (a pointer to a heap allocated `regex_t`).  The field
  `ReState.Expr` holds the pattern text that was handed to `regcomp`, followed
  by a NUL byte and a serial number that is unique per `regcomp` call — i.e.
  as a C string it is the pattern text, as a byte string it is the *identity
  of the allocation*.  The compiled expression itself (`Vi.Regex.Regex`,
  which carries the state the C object mutates during `regexec`) lives in the
  module cell `re_cache`, one cell per `regcomp` call, keyed by that byte
  string.  Copying a `ReState` (`savere`/`resre`) therefore copies the
  pointer exactly like the C structure copy: the copies share one compiled
  expression (and its engine state), a recompilation (`compile1`) gives `re`
  a new one and leaves the copies with the stale one, and `refree` drops the
  compiled expression when the reference would `regfree` it.  (When two
  different expressions carry the same `Re_ident` — possible because
  `Re_ident` is copied around and incremented in place — the reference does
  not free and leaks the object; the port drops every expression that no
  record refers to any more, which is not observable.)

* **`re.Patbuf`** (`free(re.Patbuf); re.Patbuf = smalloc(2*LBSIZE + 1)` at the
  top of every `compile()`).  The frozen allocator (`mapmalloc.c`) hands the
  block that was just freed out again for a request of the same size, with
  its contents intact (`free` only clears the busy bit of the block header and
  resets the search pointer to the block).  So `re.Patbuf`, `scanre.Patbuf`
  and `subre.Patbuf` address *one* buffer, and that buffer is never cleared:
  it is modelled as one raw memory cell (`re_patblock`) into which `compile`
  stores bytes at their offsets.  A NUL is only present where the reference
  stores one; the C string in the buffer is `cstr` of the cell.  This matters
  when `compile` is left through `error()` with a partially stored pattern
  (the `~` errors, an illegal multibyte sequence): the buffer then holds the
  new prefix followed by the rest of the older text, and that is what a
  later recompilation (`execute` after an `ignorecase` change) compiles.
  When `LBSIZE` has grown (`grow()`), the request no longer fits the old block
  and the reference gets some other block while `scanre`/`subre` keep pointing
  into freed memory (undefined behaviour, see UB-RE-4): the port hands out a
  fresh empty cell and the old cell keeps its contents.

* **`rhsbuf`/`rhsquo`** are raw memory in the same sense: `comprhs` stores
  bytes at their offsets (so that an error in the middle of a replacement
  leaves "new prefix + old tail" exactly as in C) and the string ends at the
  first NUL (`cget … == 0`), never at `ByteArray.size`.

* **`linebuf`** as *memory*.  ex_re.c looks at bytes of `linebuf` that lie
  behind the terminating NUL of the current line (see D-RE-5 below).  Every
  such access goes through `linemem` and uses `cget` (never the size of the
  buffer), and `execute` hands the whole buffer to the engine with the start
  offset `loc2`.  `linemem` is `linebuf.mem`, the raw memory image that
  `Vi.G.Ex` keeps: it holds what older, longer lines left behind the
  terminator; bytes that were never written read as NUL.

Undefined behaviour of the reference (ids for `docs/DECISIONS.md`)

* UB-RE-1 `ex_re.c:1043,1049` — `\/`, `\?`, `\&` before the first search /
  substitute dereference the null `scanre.Patbuf` / `subre.Patbuf` (the
  reference dies with SIGSEGV).  Since 1.0.4 a deliberate difference: the
  port gives the message of an empty pattern there (cases
  `MISC.FAULT.NULLRE.*`).
* UB-RE-2 `ex_re.c:1274` — `regexec(re.Expbuf, …)` with a null `Expbuf`
  (reachable through `:~`, `:&r` after a failed `regcomp` or recompilation
  followed by a `~` error inside `compile`; SIGSEGV in the reference).
  lean-vi 1.0.5 and earlier: `Sys.crash` (D-008 class 1, cases `RV13.A.RE110.*`,
  row RE-110); since 1.0.6 (D-082) the message "No previous regular expression".
* UB-RE-3 `ex_re.c:552-563,571` — the capacity check of `comprhs` is made per
  character, a multibyte character stored at `rhsbuf[RHSSIZE - 2]` (and the
  terminating NUL behind it) is written past the end of `rhsbuf`/`rhsquo`.
  Port (D-008 third note, D-020 item 3): the frozen static layout is
  modelled — see "Static layout of `rhsbuf`/`rhsquo`" before `comprhs`
  (cases `FIX2.*`, `Y29.LIM004.*`).  Likewise `compile` stores the
  `\` of an escape and the final NUL without a bounds check
  (`ex_re.c:1098,1105,1112,1241`).
* UB-RE-4 `ex_re.c:1031-1032` after `grow()` — see `re.Patbuf` above.  Also
  the first block ever allocated is read before it is written
  (`re.Patbuf[0]` at ex_re.c:419 after `s//x/` as the first pattern): the
  port's cell starts out empty (reads as NUL; the reference shows the same
  message, "No previous regular expression").
* D-RE-5 `ex_re.c:361,777,1260` (defined behaviour of the reference, which the
  port reproduces with the memory image of `linebuf`) — after
  substituting an empty match at the end of the line `dosub` leaves `loc2`
  one byte *behind* the terminator of `linebuf`; `substitute`'s
  `while (*loc2)` and the following `execute(1, …)` then look at whatever
  older, longer lines left there and may find "phantom" matches, which change
  nothing in the line but are counted (and confirmed with the `c` flag).
  Probe: lines `abc`, `xab`, `abab`, `Hello World`, `foo bar baz`;
  `%s/$/X/g` reports "8 substitutions on 5 lines".  The port reads the same
  bytes from the memory image (`linemem`) and reports the same count.
* UB-RE-6 `ex_re.c:1035` — `isalpha(eof)` with a wide character above 255 as
  delimiter (`g é…é` in a multibyte locale) indexes the C library's table
  out of bounds; the port's `isalpha` answers "false" there.
* UB-RE-7 `ex_re.c:1267` — `execute(0, NULL)`: never called by the reference;
  the port answers "no match".

Not compiled in the frozen build (nothing to port): the `#ifndef UXRE`
matcher — `same`, `ecmp`, `advance`, the built-in `compile`/`execute`
(ex_re.c:93-174, 955-1015, 1294-1318).
-/
import CODE.Vi.Basic
import CODE.Vi.Sys
import CODE.Vi.CStr
import CODE.Vi.G
import CODE.Vi.Core.Regex
-- (the list model is SPEC.ViSpec.Definitions.LineListModel; this module does not use it)
import CODE.Vi.H.ExAddr
import CODE.Vi.H.ExCmds
import CODE.Vi.H.ExCmds2
import CODE.Vi.H.ExCmdsub
import CODE.Vi.H.ExGet
import CODE.Vi.H.ExIo
import CODE.Vi.H.ExPut
import CODE.Vi.H.ExRe
import CODE.Vi.H.ExSubr
import CODE.Vi.H.ExTemp
import CODE.Vi.H.ExVget
import CODE.Vi.H.Printf

namespace Vi

/-! ### Helpers of the port (no C counterpart) -/

/-- Character constant as a C `int`. -/
@[inline] private def ch (c : Char) : Int := c.toNat

/-- The byte a C `int` leaves when stored into a `char`. -/
@[inline] private def tochar (c : Int) : UInt8 := (c % 256).toNat.toUInt8

/-- A byte read through a C `char *` (signed `char` on the frozen platform)
converted to `int`. -/
@[inline] private def schar (b : UInt8) : Int :=
  if b ≥ 128 then (b.toNat : Int) - 256 else (b.toNat : Int)

/-- The cell of one of the three `struct regexp` variables. -/
@[inline] private def reSel : ReSel → Cell ReState
  | .re => re
  | .scanre => scanre
  | .subre => subre

/-- `rp->Patbuf != NULL && rp->Patbuf[0] != 0` for a `Patbuf` pointer. -/
private def patNonEmpty (pb : Option (IO.Ref ByteArray)) : ViM Bool := do
  match pb with
  | none => return false
  | some r => return cget (← r.get) 0 != 0

/-- The memory of `linebuf` as ex_re.c sees it, including the bytes behind
the terminating NUL of the current line (module comment, D-RE-5): the raw
memory image that `Vi.G.Ex` keeps (`linebuf.mem`).  It holds what older,
longer lines left behind the terminator; bytes that were never written read
as NUL (`cget`). -/
@[inline] private def linemem : ViM ByteArray := linebuf.mem

/-! ### The regular expression library (bridge to `Vi.Regex`) -/

/-- The locale environment of the regular expression engine, built once (on
first use, i.e. after `main` has called `setlocale` and set `mb_cur_max`). -/
initialize re_env : Cell (Option Regex.Env) ← Cell.new none

/-- The compiled expressions (`regex_t` objects) that are alive: the key is
the `ReState.Expr` value of the records that point to the object (see the
module comment), the cell holds the object including the engine state that
`regexec` updates. -/
initialize re_cache : Cell (Array (ByteArray × IO.Ref Regex.Regex)) ← Cell.new #[]

/-- Number of `regcomp` calls so far (makes the keys of `re_cache` unique). -/
initialize re_serial : Cell Nat ← Cell.new 0

/-- The block that the last `smalloc(2*LBSIZE + 1)` of `compile` returned:
its size and its memory (see the module comment on `re.Patbuf`). -/
initialize re_patblock : Cell (Option (Nat × IO.Ref ByteArray)) ← Cell.new none

/-- The engine's locale environment (`Regex.Env.ofLocale`), cached. -/
private def re_getenv : ViM Regex.Env := do
  match (← re_env.get) with
  | some e => return e
  | none =>
    let mcm ← mb_cur_max.get
    let e := Regex.Env.ofLocale { mbCurMax := if mcm > 1 then mcm.toNat else 1 }
    re_env.set (some e)
    return e

/-- `free(re.Patbuf); re.Patbuf = smalloc(size);` (ex_re.c:1031-1032): the
same block again while the size is unchanged, else a fresh one. -/
private def re_patalloc (size : Nat) : ViM (IO.Ref ByteArray) := do
  let first ← match (← re_patblock.get) with
    | some (sz, r) =>
      if sz == size then
        return r
      pure false
    | none => pure true
  -- The first block is the visual layer's LBSIZE scratch block with its
  -- stale line copies (`scratchLb`); later LBSIZE temporaries get another
  -- (fresh) block.
  let init ← if first then scratchLb.get else pure ByteArray.empty
  if first then
    scratchLb.set ByteArray.empty
  let r ← IO.mkRef init
  re_patblock.set (some (size, r))
  return r

/-- `regfree(p); free(p);` — forget the compiled expression with key `key`. -/
private def re_regfree (key : ByteArray) : ViM Unit :=
  re_cache.modify fun a => a.filter fun e => e.1 != key

/-! ### ex_re.c -/

/-- First line-table index in `[a, hi]` whose global-mark bit is set (the scan
`for (…; a1 <= dol; a1++) if (*a1 & 01)` of ex_re.c:284-285; `LineTab.findMarked`,
a Lean loop over the table's bytes, no native code: the inner loop of `:g`). -/
private def global_scan (t : LineTab) (a hi : Nat) : Option Nat :=
  LineTab.findMarked t a hi

/-- ex_re.c:181 `global(k)` — the global command.

States of `inglobal`: 0 ordinary — not in a global command; 1 text coming
from some buffer, not tty; 2 like 1, but the source of the buffer is a global
command.  Hence you're only in a global command if `inglobal == 2`.

`globuf` is a local `ByteArray` (`gp` = its size); `globp` gets a snapshot of
it for every marked line (it is not modified while the commands run).
Signals are polled once per line of the marking pass and once per marked line
of the execution pass (the scan for the next marked line has no observable
effect). -/
forward_impl global := fun k => do
  let lines ← lineDOL
  let oinglobal ← inglobal.get
  let oglobp ← globp.get
  let Cwas ← Command.get
  if oinglobal == 2 then
    error (b!"Global within global@not allowed")
  markDOT
  setall
  nonzero
  if (← skipend) then
    error (b!"Global needs re|Missing regular expression for global")
  let (c0, _) ← GETWC
  discard <| compile c0 true
  savere .scanre
  let mut globuf : ByteArray := ByteArray.empty
  let mut c : Int := c0
  repeat
    let (c1, mb1) ← GETWC
    c := c1
    let mut mb := mb1
    if c == ch '\n' then
      break
    if c == EOF then
      c := ch '\n'
      break
    if c == ch '\\' then
      let (c2, mb2) ← GETWC
      c := c2
      mb := mb2
      if c == ch '\\' then
        ungetchar c
      else if c == ch '\n' then
        pure ()
      else
        globuf := globuf.push 92
    for b in mb do
      if b == 0 then
        break
      globuf := globuf.push b
      if globuf.size ≥ GBSIZE - 2 then
        error (b!"Global command too long")
  -- brkwh:
  ungetchar c
  newline
  -- `*gp++ = c; *gp++ = 0;`
  globuf := globuf.push (tochar c)
  saveall
  inglobal.set 2
  let mut a1 ← one.get
  while a1 ≤ (← dol.get) do
    pollsig
    let a := a1
    fendcore.modify fun t => t.modify a fun v => v - v % 2
    let ge := match (← addr1.get) with
      | some x => a1 ≥ x
      | none => true
    let le := match (← addr2.get) with
      | some x => a1 ≤ x
      | none => false
    if ge && le then
      if (← execute false (some a1)) == k then
        fendcore.modify fun t => t.modify a fun v => v ||| 1
    a1 := a1 + 1
  if (← inopen.get) != 0 then
    inopen.set (-1)
  /-
   * Now for each marked line, set dot there and do the commands.
   * Note the n^2 behavior here for lots of lines matching.
   * This is really needed: in some cases you could delete lines,
   * causing a marked line to be moved before a1 and missed if
   * we didn't restart at zero each time.
   -/
  a1 ← one.get
  repeat
    let d ← dolN   -- global: `setall` refused a `dol` below `zero`
    let found := global_scan (← fendcore.get) a1 d
    match found with
    | none => break
    | some a =>
      pollsig
      fendcore.modify fun t => t.modify a fun v => v - v % 2
      dot.set a
      globp.set (some (CPtr.ofStr globuf))
      commands true true
      -- `a1 = zero;` and the `a1++` of the loop
      a1 := (← zero.get) + 1
  globp.set oglobp
  inglobal.set oinglobal
  endline.set true
  Command.set Cwas
  netchHAD lines
  setlastchar EOF
  if (← inopen.get) != 0 then
    ungetchar EOF
    inopen.set 1

/-- ex_re.c:314 `gdelete()` — delete inside a global command.  Handles the
special case `g/r.e./d`.  All lines to be deleted have already been marked.
Squeeze the remaining lines together.  Note that other cases such as
`g/r.e./p`, `g/r.e./s/r.e.2/rhs/`, and `g/r.e./.,/r.e.2/d` are not treated
specially.

The whole compaction runs inside one `fendcore.modifyGet`; `dot` (assigned in
the loop by the reference) and `dol` are stored afterwards — nothing can
observe the difference. -/
forward_impl gdelete := do
  let a3 ← dol.get
  let z ← zero.get
  let r ← fendcore.modifyGet fun t => Id.run do
    let mut t := t
    -- find first marked line. can skip all before it
    let mut a1 := z
    while t.getD a1 0 % 2 == 0 do
      if a1 ≥ a3 then
        return (none, t)
      a1 := a1 + 1
    -- copy down unmarked lines, compacting as we go.
    let mut a2 := a1 + 1
    let mut ndot : Option Nat := none
    while a2 ≤ a3 do
      let v := t.getD a2 0
      if v % 2 == 1 then
        a2 := a2 + 1      -- line is marked, skip it
        ndot := some a1   -- dot left after line deletion
      else
        t := t.setIfInBounds a1 v   -- unmarked, copy it
        a1 := a1 + 1
        a2 := a2 + 1
    return (some (a1, ndot), t)
  match r with
  | none => return
  | some (a1, ndot) =>
    match ndot with
    | some d => dot.set d
    | none => pure ()
    dol.set ((a1 : Int) - 1)
    if (← dot.get) > (← dol.get) then
      dot.set (← dolN)
    change

/-- ex_re.c:337 `cflag` — the `c` (confirm) flag of substitute. -/
initialize cflag : Cell Bool ← Cell.new false

/-- ex_re.c:338 `scount` — substitutions made on the current line. -/
initialize scount : Cell Int ← Cell.new 0

/-- ex_re.c:338 `slines` — lines on which a substitution was made. -/
initialize slines : Cell Int ← Cell.new 0

/-- ex_re.c:338 `stotal` — substitutions made by the command. -/
initialize stotal : Cell Int ← Cell.new 0

/-- ex_re.c:341 `substitute(c)` — the substitute command.  The line loop
polls for signals once per line.  `*loc2` is read through `linemem` (D-RE-5). -/
forward_impl substitute := fun c => do
  let gsubf ← compsub c
  if (← FIXUNDO) then
    save12
    undkind.set UNDCHANGE
  stotal.set 0
  slines.set 0
  -- FIX10: `addr1`/`addr2` may lie below `zero` (`s … count` clips `addr2` to
  -- a `dol` below `zero`; after `%` both are that `dol`): the loop then runs
  -- zero times, or `getline(*addr)` reads in front of the line table.
  let a1i := (← addr1I).getD 0
  if a1i < 0 then
    if let some a2 ← addr2I then
      if a1i ≤ a2 then
        Sys.crash
  let mut addr : Nat := a1i.toNat
  repeat
    -- `addr <= addr2` (a null `addr2` is below every address)
    match (← addr2I) with
    | some a2 =>
      if !((addr : Int) ≤ a2) then
        break
    | none => break
    pollsig
    scount.set 0
    let mut hopcount : Nat := 0
    if (← dosubcon false addr) then
      if gsubf then
        /-
         * The loop can happen from s/\</&/g
         * but we don't want to break other, reasonable cases.
         -/
        repeat
          if cget (← linemem) (← loc2.get) == 0 then
            break
          hopcount := hopcount + 1
          if hopcount > (← LBSIZE.get) then
            error (b!"substitution loop")
          if !(← dosubcon true addr) then
            break
      let sc ← scount.get
      if sc != 0 then
        stotal.modify (· + sc)
        slines.modify (· + 1)
        putmark addr
        let n ← append .getsub addr
        addr := addr + n.toNat
        addr2.modify fun a => a.map (· + n.toNat)
    addr := addr + 1
  if (← stotal.get) == 0 && (← inglobal.get) == 0 && !(← cflag.get) then
    error (b!"Fail|Substitute pattern match failed")
  snote (← stotal.get) (← slines.get)
  return (← stotal.get)

/-- ex_re.c:390 `gsubf` (function-local `static` of `compsub`) — the `g` flag;
kept between commands for `edcompatible`. -/
initialize compsub_gsubf : Cell Bool ← Cell.new false

/-- ex_re.c:418 label `redo:` of `compsub` — a previous regular expression
and a previous substitute are required.  Both tests read the shared pattern
text (see the module comment). -/
private def compsub_redo : ViM Unit := do
  if !(← patNonEmpty (← re.get).Patbuf) then
    error (b!"No previous re|No previous regular expression")
  if !(← patNonEmpty (← subre.get).Patbuf) then
    error (b!"No previous substitute re|No previous substitute to repeat")

/-- ex_re.c:386 `compsub(ch)` — parse a substitute command; result: the `g`
flag. -/
forward_impl compsub := fun ch_ => do
  let mut uselastre := false
  if (← value EDCOMPATIBLE) == 0 then
    compsub_gsubf.set false
    cflag.set false
  if ch_ == ch 's' then
    discard skipwh
    let (seof0, _) ← GETWC
    if (← endcmd seof0) || any seof0 (b!"gcr") then
      ungetchar seof0
      compsub_redo
    else
      if (← xisalnum seof0) then
        error (b!"Substitute needs re|Missing regular expression for substitute")
      let seof ← compile seof0 true
      uselastre := true
      comprhs seof
      compsub_gsubf.set false
      cflag.set false
  else if ch_ == ch '~' then
    uselastre := true
    -- fall into ...
    compsub_redo
  else if ch_ == ch '&' then
    compsub_redo
  repeat
    let c ← getchar
    if c == ch 'g' then
      compsub_gsubf.modify (!·)
    else if c == ch 'c' then
      cflag.modify (!·)
    else if c == ch 'r' then
      uselastre := true
    else
      ungetchar c
      setcount
      newline
      if uselastre then
        savere .subre
      else
        resre .subre
      break
  return (← compsub_gsubf.get)

/-! #### Static layout of `rhsbuf`/`rhsquo` (UB-RE-3; D-008 third note, D-020 item 3)

`comprhs` checks `rp >= &rhsbuf[RHSSIZE - 1]` once per *character* and then
stores the character's k bytes (and k quote flags at the parallel `qp`)
unchecked, so a k-byte character starting at s ≤ 510 ends at e = s + k ≤ 514;
the terminator (`endrhs`), a `toobig` NUL or a `~` expansion then store at
`rp = qp = e`.  In the frozen binary (`nm -n oracle/build/ex`) the statics are
adjacent: `rhsbuf` 0x45080 (512), `rhsquo` 0x45280 (512), `hitin2` 0x45480
(`short`), `ichang2` 0x45482 (`short`).  Hence (measured, cases `FIX2.*`):
* `rhsbuf[512 + j]` is `rhsquo[j]` — e = 512 clears the quote flag of the
  first replacement byte, e = 513/514 put the character's last byte(s) there
  (a nonzero flag) and the terminator one further;
* `rhsquo[512]` and `[513]` are the low/high byte of `hitin2`, `rhsquo[514]` the
  low byte of `ichang2` (only a `~` right after a 4-byte character at 510
  stores there: `*qp++ = *oqp++` precedes the check).  The cells hold the
  stored bytes of both `short`s (D-020 item 8): a stored byte need not be
  0/1 (a `~` copies `orhsquo[0]`, which an earlier overrun may have set to a
  continuation byte such as 0x98), and a nonzero high byte of `hitin2` left
  by one store survives a later store of 0 into the low byte — observable in
  `getblock`'s `hitin2 == 0` (which buffer the next read miss replaces) and
  as data when an interrupted `comprhs` leaves `rhsbuf` unterminated and `&`
  reads on through `rhsquo`, `hitin2` and `ichang2` (cases `MUT.S968.*`,
  `MUT.S970.*`, `MUT.S973.*`, `FIX8.*`).
* `comprhs`'s `copy(orhsquo, qp, strlen(rp))` copies e ≤ 514 bytes into the
  512-byte local `orhsquo` (rbp-0x220); bytes 512/513 land in frame padding
  (rbp-0x20 and rbp-0x1f, below the canary at rbp-0x18) that nothing reads.
Readers see the same image through `rhsbufMem`/`rhsquoMem`.  The case where a
nonzero `ichang2` meets `iblock2 == -1` is outside the specified domain
(REF-UB-FIX2-1). -/

/-- Store byte `v` at offset `o` of `rhsquo` (offsets 512/513 are the
low/high byte of `hitin2`, 514 the low byte of `ichang2`). -/
private def rhsquoStore (o : Nat) (v : UInt8) : ViM Unit := do
  if o < RHSSIZE then
    rhsquo.modify fun b => cset b o v
  else if o == RHSSIZE then
    hitin2.modify fun h => h / 256 * 256 + v.toNat
  else if o == RHSSIZE + 1 then
    hitin2.modify fun h => h % 256 + v.toNat * 256
  else if o == RHSSIZE + 2 then
    ichang2.modify fun i => i / 256 * 256 + v.toNat
  -- o ≥ 515 (the high byte of `ichang2` and on) is unreachable: the per-
  -- character check leaves the last character's last byte and flag at
  -- e - 1 ≤ 513 and the terminator/toobig NUL at rhsbuf[e ≤ 514]
  -- (= rhsquo[≤ 2]); `hash:`'s `*qp++` before its check stores at qp = e ≤
  -- 514; the lone-`%` restart (qp = rp + 1) copies `orhsbuf` from `lcpy`
  -- (≤ 511 bytes), last flag at 511.

/-- Store byte `v` at offset `o` of `rhsbuf` (offsets ≥ 512 are `rhsquo`). -/
private def rhsbufStore (o : Nat) (v : UInt8) : ViM Unit := do
  if o < RHSSIZE then
    rhsbuf.modify fun b => cset b o v
  else
    rhsquoStore (o - RHSSIZE) v

private def pad (b : ByteArray) (n : Nat) : ByteArray :=
  (b.extract 0 n) ++ ⟨Array.replicate (n - min b.size n) 0⟩

/-- The memory from `rhsquo` on: `rhsquo`, `hitin2`, `ichang2`. -/
private def rhsquoMem : ViM ByteArray := do
  let h := (← hitin2.get).toNat
  let i := (← ichang2.get).toNat
  return pad (← rhsquo.get) RHSSIZE ++
    ⟨#[(h % 256).toUInt8, (h / 256 % 256).toUInt8,
       (i % 256).toUInt8, (i / 256 % 256).toUInt8]⟩

/-- The memory from `rhsbuf` on: `rhsbuf` followed by `rhsquoMem`. -/
private def rhsbufMem : ViM ByteArray := do
  return pad (← rhsbuf.get) RHSSIZE ++ (← rhsquoMem)

/-- ex_re.c:553 label `toobig:` of `comprhs`. -/
private def comprhs_toobig {α : Type} (rp : Nat) : ViM α := do
  rhsbufStore rp 0
  error (b!"Replacement pattern too long@- limit 256 characters")

/-- ex_re.c:517 label `hash:` of `comprhs` — insert the previous replacement
(`orhsbuf` with its quote flags `orhsquo`) at `rp`/`qp`:

```c
for (orp = orhsbuf, oqp = orhsquo; *orp; *rp++ = *orp++) {
    *qp++ = *oqp++;
    if (rp >= &rhsbuf[RHSSIZE - 1]) goto toobig;
}
```
Result: the new `(rp, qp)`. -/
private def comprhs_hash (orhsbuf orhsquo : ByteArray) (rp0 qp0 : Nat) : ViM (Nat × Nat) := do
  let mut rp := rp0
  let mut qp := qp0
  let mut orp : Nat := 0
  while cget orhsbuf orp != 0 do
    let q := cget orhsquo orp
    rhsquoStore qp q
    qp := qp + 1
    if rp ≥ RHSSIZE - 1 then
      comprhs_toobig rp
    rhsbufStore rp (cget orhsbuf orp)
    rp := rp + 1
    orp := orp + 1
  return (rp, qp)

/-- ex_re.c:457 `comprhs(seof)` — read the replacement up to `seof`.

`rp`/`qp` are offsets into `rhsbuf`/`rhsquo`, which are written in place byte
by byte (raw memory, see the module comment).  Note that `qp` is *not* reset
when a lone `%` restarts at `hash:` — the quote flags of the previous
replacement end up shifted by one. -/
forward_impl comprhs := fun seof => do
  let mut rp : Nat := 0
  let mut qp : Nat := 0
  let old ← rhsbufMem
  -- lcpy(orhsbuf, rp, sizeof orhsbuf); copy(orhsquo, qp, strlen(rp));
  -- (strlen(rp) ≤ 514: the bytes of orhsquo beyond 511 are never read)
  let orhsbuf := lcpy old RHSSIZE
  let orhsquo := (← rhsquoMem).extract 0 (cstrlenFrom old 0)
  let mut hashflag : Nat := 0
  repeat
    let (c0, mb0) ← GETWC
    let mut c := c0
    let mut mb := mb0
    let mut q : UInt8 := 0
    if c == seof then
      break
    let mut gomagic := false
    if c == ch '%' then
      if rp == 0 then
        hashflag := 1
    else if c == ch '\\' then
      let (c1, mb1) ← GETWC
      c := c1
      mb := mb1
      if c == EOF then
        ungetchar c
      else if (← value MAGIC) != 0 then
        /-
         * When "magic", \& turns into a plain &,
         * and all other chars work fine quoted.
         -/
        if c != ch '&' then
          q := 1
      else
        gomagic := true
    else
      let mut fall := c == ch '~' || c == ch '&'
      if c == ch '\n' || c == EOF then
        let more := match (← globp.get) with
          | some g => g.peek != 0
          | none => false
        if !more then
          ungetchar c
          -- goto endrhs
          break
        fall := true
      if fall then
        if (← value MAGIC) != 0 then
          gomagic := true
    if gomagic then
      -- magic:
      if c == ch '~' then
        let r ← comprhs_hash orhsbuf orhsquo rp qp
        rp := r.1
        qp := r.2
        -- `hashflag & 2` is never set inside the loop
        continue
      q := 1
    if rp ≥ RHSSIZE - 1 then
      comprhs_toobig rp
    for b in mb do
      if b == 0 then
        break
      rhsbufStore rp b
      rp := rp + 1
      rhsquoStore qp q
      qp := qp + 1
  -- endrhs:
  if hashflag == 1 && cget (← rhsbuf.get) 0 == 37 && rp == 1 then
    rp := 0
    -- hashflag |= 2; goto hash;  (and from there `goto endrhs`, where the
    -- test above is false now)
    let r ← comprhs_hash orhsbuf orhsquo rp qp
    rp := r.1
  rhsbufStore rp 0

/-- ex_re.c:575 `getsub()` — the rest of a line split by a substituted
newline becomes the next line. -/
forward_impl getsub := do
  match (← linebp.get) with
  | none => return EOF
  | some p =>
    strcLIN (cstrFrom (← linebuf.get) p)
    linebp.set none
    return 0

/-- ex_re.c:587 `dosubcon(f, a)`. -/
forward_impl dosubcon := fun f a => do
  if !(← execute f (some a)) then
    return false
  if (← confirmed a) then
    dosub
    scount.modify (· + 1)
  return true

/-- ex_re.c:600 `confirmed(a)` — ask about one substitution (`c` flag).
`yesstr` is the string "y": only the first character typed decides. -/
forward_impl confirmed := fun a => do
  let yesstr := b!"y"
  let mut yes : Nat := 0
  let mut okay : Int := -1
  if !(← cflag.get) then
    return true
  pofix
  discard <| pline (lineno a) (-1)
  if (← inopen.get) != 0 then
    discard <| putchar (ch '\n' ||| (← QUOTE.get))
  let l1 : Int := match (← loc1.get) with
    | some v => (v : Int)
    | none => 0
  let col ← column (some (l1 - 1))
  ugo (col - 1 + (if (← inopen.get) != 0 then 1 else 0)) (ch ' ')
  ugo ((← column (some (((← loc2.get) : Int) - 1))) - col) (ch '^')
  flush
  let mut c ← getkey
  -- again:
  repeat
    if c == ch '\r' then
      c := ch '\n'
    if (← inopen.get) != 0 then
      discard <| putchar c
      flush
    if c != ch '\n' && c != EOF then
      if okay != 0 && cget yesstr yes != 0 then
        if c == cgetI yesstr yes then
          okay := 1
        else
          okay := 0
        yes := yes + 1
      c ← getkey
    else
      break
  noteinp
  return okay > 0

/-- ex_re.c:653 `ugo(cnt, with)`. -/
forward_impl ugo := fun cnt with_ => do
  if cnt > 0 then
    let mut cnt := cnt
    repeat
      discard <| putchar with_
      cnt := cnt - 1
      if !(cnt > 0) then
        break

/-- ex_re.c:662 `casecnt` — number of characters still to be case-converted
(`\u`, `\l`: 1; `\U`, `\L`: `LBSIZE`). -/
initialize casecnt : Cell Int ← Cell.new 0

/-- ex_re.c:663 `destuc` — the pending conversion is to upper case. -/
initialize destuc : Cell Bool ← Cell.new false

/-- ex_re.c:818 `place` on a local copy `g` of `genbuf` (the callers move
`genbuf` out of its cell while a line is being built): copy `lb[l1 .. l2)`
(`lb` is `linebuf`) to `g` at `sp` through `fixcase`.  Result: the buffer and
the new `sp`, or `none` (C: 0) when `sp` reaches `&genbuf[LBSIZE]`.

In the single-byte branch `*l1` is a (signed) `char`: a byte ≥ 0200 reaches
`fixcase` as a negative `int`, which has the `INVBIT` bit set and is
therefore never converted. -/
private def place_core (lb : ByteArray) (g0 : ByteArray) (sp0 l10 l2 : Nat) :
    ViM (ByteArray × Option Nat) := do
  let lbsize ← LBSIZE.get
  let mcm ← mb_cur_max.get
  let mut g := g0
  let mut sp := sp0
  let mut l1 := l10
  if mcm ≤ 1 && l10 < l2 && (← casecnt.get) == 0 then
    -- Single-byte locale, no case conversion pending: `fixcase` returns its
    -- argument and `tochar (schar b) = b`, so the loop below copies the bytes
    -- `lb[l1 ..< l2)` one by one and stops after the byte that brings `sp`
    -- to `LBSIZE` (the first `j` with `sp + j + 1 ≥ LBSIZE`).
    let n := l2 - l10
    let j0 := (lbsize - (sp0 : Int) - 1).toNat
    if j0 < n then
      return (ccopyN g0 sp0 lb l10 (j0 + 1), none)
    else
      return (ccopyN g0 sp0 lb l10 n, some (sp0 + n))
  while l1 < l2 do
    if mcm > 1 then
      let (c, m) ← nextc lb l1
      let mut mb : ByteArray := ByteArray.empty
      if c &&& INVBIT != 0 then
        -- m = n = 1; *mb = *l1;
        mb := mb.push (cget lb l1)
        l1 := l1 + 1
      else
        let c ← fixcase c
        let (n, bytes) ← wctomb c
        if n ≤ 0 then
          mb := mb.push (cget lb l1)
        else
          mb := bytes
        l1 := l1 + m
      for b in mb do
        g := cset g sp b
        sp := sp + 1
        if sp ≥ lbsize then
          return (g, none)
    else
      let c ← fixcase (schar (cget lb l1))
      l1 := l1 + 1
      g := cset g sp (tochar c)
      sp := sp + 1
      if sp ≥ lbsize then
        return (g, none)
  return (g, some sp)

/-- ex_re.c:666 `dosub()` — perform one substitution.

`lp`, `loc1`, `loc2` are offsets into `linebuf` (which stays untouched until
the final `strcLIN`), `sp` into `genbuf`, `rp`/`qp` into `rhsbuf`/`rhsquo`
(`qp` always equals `rp`: both advance by `n`).  `genbuf` is moved out of its
cell while the line is built and put back before `error`/`strcLIN`; on
success it holds the new line (CStr convention: cut at the terminator).

After an empty match `loc2` is advanced by the length of the character found
at the *new* offset in the *old* line (`nextc(c, loc2, n)` before
`strcLIN`), as in the reference. -/
forward_impl dosub := do
  let lb ← linemem
  let rb ← rhsbufMem
  let rq ← rhsquoMem
  let lbsize ← LBSIZE.get
  let mcm ← mb_cur_max.get
  let trim ← TRIM.get
  let l1 : Nat := (← loc1.get).getD 0
  let mut g ← genbuf.swap ByteArray.empty
  let mut rp : Nat := 0
  -- while (lp < loc1) *sp++ = *lp++;   (lp, sp start at the beginnings of linebuf, genbuf)
  g := ccopyN g 0 lb 0 l1
  let mut sp : Nat := l1
  casecnt.set 0
  let mut ovflo := false
  while !ovflo && cget rb rp != 0 do
    let (c0, n) ← nextc rb rp
    let at_ := rp
    rp := rp + n
    let mut c := c0 &&& trim
    let q := cget rq at_
    -- ^V <return> from vi to split lines
    if c == ch '\r' then
      c := ch '\n'
    if q != 0 then
      if c == ch '&' then
        let r ← place_core lb g sp l1 (← loc2.get)
        g := r.1
        match r.2 with
        | some s => sp := s
        | none => ovflo := true
        continue
      else if c == ch 'l' then
        casecnt.set 1
        destuc.set false
        continue
      else if c == ch 'L' then
        casecnt.set lbsize
        destuc.set false
        continue
      else if c == ch 'u' then
        casecnt.set 1
        destuc.set true
        continue
      else if c == ch 'U' then
        casecnt.set lbsize
        destuc.set true
        continue
      else if c == ch 'E' || c == ch 'e' then
        casecnt.set 0
        continue
    if q != 0 && c ≥ ch '1' && c < (← re.get).Nbra + ch '1' then
      let i := (c - ch '1').toNat
      -- a group that did not take part: both pointers NULL, nothing copied
      match (← braslist.get).getD i none, (← braelist.get).getD i none with
      | some bs, some be =>
        let r ← place_core lb g sp bs be
        g := r.1
        match r.2 with
        | some s => sp := s
        | none => ovflo := true
      | _, _ => pure ()
      continue
    if mcm > 1 then
      if (← casecnt.get) != 0 then
        c ← fixcase (c &&& trim)
      let mut mb : ByteArray := ByteArray.empty
      if c &&& INVBIT != 0 then
        -- mb[0] = rp[-n]; m = 1;
        mb := mb.push (cget rb at_)
      else
        let (m, bytes) ← wctomb c
        if m ≤ 0 then
          mb := mb.push (cget rb at_)
        else
          mb := bytes
      for b in mb do
        g := cset g sp b
        sp := sp + 1
        if sp ≥ lbsize then
          ovflo := true
          break
    else
      if (← casecnt.get) != 0 then
        g := cset g sp (tochar (← fixcase (c &&& trim)))
      else
        g := cset g sp (tochar (c &&& trim))
      sp := sp + 1
    if sp ≥ lbsize then
      ovflo := true
  if ovflo then
    genbuf.set g
    error (b!"Line overflow@in substitute")
  let lp ← loc2.get
  loc2.set sp
  if (← loc1.get) == some lp then
    let (_, n) ← nextc lb sp
    loc2.set (sp + n)
  -- while ((*sp++ = *lp++)) if (sp >= &genbuf[LBSIZE]) goto ovflo;
  -- The bytes up to and including the terminator are copied; the overflow
  -- test after byte `j` (not the terminator) fails first for
  -- j0 = max 0 (LBSIZE - sp - 1): if j0 < len, `j0 + 1` bytes are copied and
  -- the line overflows.
  let len := cstrlenFrom lb lp
  let j0 := (lbsize - (sp : Int) - 1).toNat
  if j0 < len then
    g := ccopyN g sp lb lp (j0 + 1)
    ovflo := true
  else
    g := ccopyN g sp lb lp (len + 1)
  if ovflo then
    genbuf.set g
    error (b!"Line overflow@in substitute")
  -- strcLIN(genbuf);
  let line := cstr g
  genbuf.set line
  strcLIN line

/-- ex_re.c:788 `fixcase(c)` — apply the pending `\u \l \U \L` conversion. -/
forward_impl fixcase := fun c => do
  if (← casecnt.get) == 0 then
    return c
  casecnt.modify (· - 1)
  if c &&& INVBIT != 0 then
    return c
  if (← mb_cur_max.get) > 1 then
    if (← destuc.get) then
      if (← iswlower c) then
        return (← towupper c)
      else
        return c
    else
      if (← iswupper c) then
        return (← towlower c)
      else
        return c
  else
    if (← destuc.get) then
      if (← islower c) then
        return (← toupper c)
      else
        return c
    else
      if (← isupper c) then
        return (← tolower c)
      else
        return c

/-- ex_re.c:818 `place(sp, l1, l2)` — see `place_core`; this entry works on
the `genbuf` cell. -/
forward_impl place := fun sp l1 l2 => do
  let lb ← linemem
  let g ← genbuf.swap ByteArray.empty
  let r ← place_core lb g sp l1 l2
  genbuf.set r.1
  return r.2

/-- ex_re.c:855 `snote(total, lines)`. -/
forward_impl snote := fun total lines => do
  if !(← notable total) then
    return
  discard <| ex_printf (← mesg (b!"%d subs|%d substitutions")) #[.int total]
  if lines != 1 && lines != total then
    discard <| ex_printf (b!" on %d lines") #[.int lines]
  noonl
  flush

/-- ex_re.c:868 `cerror(s)` — `re.Patbuf[0] = '\0'` (through the pointer:
the shared pattern text is forgotten), then `error(s)`. -/
forward_impl cerror_ := fun s => do
  match (← re.get).Patbuf with
  | some pb => pb.modify fun b => cset b 0 0
  | none => pure ()
  error s

/-- ex_re.c:876 `refree(rp)` — release the compiled expression of `rp`
unless one of the other two records shares it (same `Re_ident`), and clear
the pointer.  Where the reference keeps (leaks) an object that no record
points to any more the port drops it too. -/
forward_impl refree := fun rp => do
  let r ← (reSel rp).get
  match r.Expr with
  | none => return
  | some key =>
    let (r1, r2) ← match rp with
      | .re => pure ((← scanre.get), (← subre.get))
      | .scanre => pure ((← re.get), (← subre.get))
      | .subre => pure ((← re.get), (← scanre.get))
    if (r1.Expr.isNone || r.Re_ident != r1.Re_ident) &&
        (r2.Expr.isNone || r.Re_ident != r2.Re_ident) then
      re_regfree key
    else if r1.Expr != some key && r2.Expr != some key then
      -- leaked by the reference (equal idents of different expressions)
      re_regfree key
    (reSel rp).modify fun r => { r with Expr := none }

/-- ex_re.c:903 `savere(store)`. -/
forward_impl savere := fun store => do
  refree store
  (reSel store).set (← re.get)

/-- ex_re.c:911 `resre(store)`. -/
forward_impl resre := fun store => do
  refree .re
  re.set (← (reSel store).get)

/-- ex_re.c:919 `compile1()` (static) — `regcomp` the pattern text in
`re.Patbuf` with the flags for the current `ignorecase` setting.

On failure `re.Expbuf` is null; `REG_EBRACK` is reported as "Missing ]",
every other code with the text of `regerror`, which the reference stores at
`&re.Patbuf[1]` with the buffer size `sizeof re.Patbuf - 1` — the size of a
*pointer* minus one, so the message is cut to six characters. -/
private def compile1 : ViM Unit := do
  refree .re
  let ic := (← value IGNORECASE) != 0
  let flags : Nat := (if ic then Regex.REG_ICASE else 0) ||| Regex.REG_ANGLES |||
    Regex.REG_BKTESCAPE ||| Regex.REG_BADRANGE
  re.modify fun r => { r with Flags := (flags : Int) }
  -- `re.Expbuf = calloc(1, sizeof (regex_t))`: the object exists only if
  -- `regcomp` succeeds (it is freed again right away otherwise).
  let pbo := (← re.get).Patbuf
  let pat ← match pbo with
    | some pb => pure (cstr (← pb.get))
    | none => pure ByteArray.empty
  discard <| Sys.mbEilseqReset
  let env ← re_getenv
  let cres := Regex.compile env pat flags
  -- libuxre's mbtowc (stubs.c:48) stores EILSEQ for an invalid sequence in
  -- the pattern (fix29)
  if (← Sys.mbEilseqTake cres) == 1 then
    errno.set 84                                    -- EILSEQ
  match cres with
  | .error n =>
    if n == Regex.REG_EBRACK then
      re.modify fun r => { r with Expr := none }
      cerror (b!"Missing ]")
    else
      -- regerror(n, re.Expbuf, &re.Patbuf[1], sizeof re.Patbuf - 1);
      let msg := (Regex.regerror (n : Int)).extract 0 6
      match pbo with
      | some pb =>
        pb.modify fun b => Id.run do
          let mut b := b
          for i in [0:msg.size] do
            b := cset b (1 + i) msg[i]!
          return cset b (1 + msg.size) 0
      | none => pure ()
      re.modify fun r => { r with Expr := none }
      cerror msg
  | .ok rx =>
    let serial ← re_serial.modifyGet fun s => (s, s + 1)
    let key := (pat.push 0) ++ decBytes serial
    let cell ← IO.mkRef rx
    re_cache.modify fun a => a.push (key, cell)
    let nsub : Nat := if rx.nsub > NBRA then NBRA else rx.nsub
    re.modify fun r => { r with Expr := some key, Nbra := (nsub : Int), Re_ident := r.Re_ident + 1 }

/-- ex_re.c:1236 label `complex:` of `compile`. -/
private def compile_complex {α : Type} : ViM α :=
  cerror (b!"Re too complex|Regular expression too complicated")

/-- `for (i = 0; mb[i]; i++) { *p++ = mb[i]; if (p >= end) goto complex; }`
of `compile`: append the bytes of the character just read to the pattern
text `pb` at offset `p`; result: the new `p`. -/
private def compile_putmb (pb : IO.Ref ByteArray) (p0 end_ : Nat) (mb : ByteArray) : ViM Nat := do
  let mut p := p0
  for b in mb do
    if b == 0 then
      break
    let at_ := p
    pb.modify fun x => cset x at_ b
    p := p + 1
    if p ≥ end_ then
      compile_complex
  return p

/-- `*p++ = b;` of `compile` (no bounds check in the reference). -/
@[inline] private def compile_put (pb : IO.Ref ByteArray) (p : Nat) (b : UInt8) : ViM Unit :=
  pb.modify fun x => cset x p b

/-- ex_re.c:1020 `compile(eof, oknl)` — read a regular expression from the
command input and compile it into `re`.

`p` is the offset into the pattern text `re.Patbuf` (`end` = `2*LBSIZE + 1`),
which is written in place (see the module comment: the buffer is shared by
the three remembered expressions and survives errors as it is).

The first character goes straight to the label `havec:` (flag `first`). -/
forward_impl compile := fun eof oknl => do
  let nomagic := (← value MAGIC) == 0
  let mut rcnt : Int := 0
  let end_ : Nat := 2 * (← LBSIZE.get) + 1
  -- free(re.Patbuf); re.Patbuf = smalloc(2*LBSIZE + 1);
  let pb ← re_patalloc end_
  re.modify fun r => { r with Patbuf := some pb }
  let mut p : Nat := 0
  -- `isdigit(eof)` of the C library: a wide delimiter (MB-014) reads glibc's
  -- table past its end, see `Sys.isclassWide`.
  if (← isalpha eof) || isdigit eof || (255 < eof && eof < 0x110000 && Sys.isclassWide 3 eof.toNat.toUInt32) then
    error (b!"Regular expressions cannot be delimited by letters or digits")
  let (c0, mb0) ← GETWC
  let mut c := c0
  let mut mb := mb0
  if eof == ch '\\' then
    if c == ch '/' || c == ch '?' then
      -- UB-RE-1: `scanre.Patbuf[0]` with a null `Patbuf` (no scanning pattern
      -- stored yet) - the reference dies from SIGSEGV.  Since 1.0.4 a
      -- deliberate difference: the message of an empty pattern, as here for
      -- `none` (`patNonEmpty`); the same for `\&` below.
      if !(← patNonEmpty (← scanre.get).Patbuf) then
        error (b!"No previous scan re|No previous scanning regular expression")
      resre .scanre
      return c
    else if c == ch '&' then
      if !(← patNonEmpty (← subre.get).Patbuf) then
        error (b!"No previous substitute re|No previous substitute regular expression")
      resre .subre
      return c
    else
      error (b!"Badly formed re|Regular expression \\ must be followed by / or ?")
  if c == eof || c == ch '\n' || c == EOF then
    if c == ch '\n' && !oknl then
      error (b!"Missing closing delimiter@for regular expression")
    if c != eof then
      ungetchar c
    if (← re.get).Expr.isNone then
      error (b!"No previous re|No previous regular expression")
    return eof
  re.modify fun r => { r with Nbra := 0, Circfl := false }
  if c == ch '^' then
    re.modify fun r => { r with Circfl := true }
  /-
   * Fetch the search pattern. This is quite a mess since we have
   * to handle nomagic and ~.
   -/
  let mut first := true
  repeat
    let mut esc := false
    if first then
      first := false
    else
      let r ← GETWC
      c := r.1
      mb := r.2
    -- havec:
    if c == eof || c == EOF then
      if c == EOF then
        ungetchar c
      break
    else if c == ch '\n' then
      if !oknl then
        cerror (b!"Badly formed re|Missing closing delimiter for regular expression")
      ungetchar c
      break
    else if nomagic then
      if c == ch '.' || c == ch '*' || c == ch '[' || c == ch '~' then
        compile_put pb p 92
        p := p + 1
        esc := true
      else if c == ch '\\' then
        let r ← GETWC
        c := r.1
        mb := r.2
        if c != ch '.' && c != ch '*' && c != ch '[' && c != ch '~' then
          compile_put pb p 92
          p := p + 1
          esc := true
    else if c == ch '\\' then
      let r ← GETWC
      c := r.1
      mb := r.2
      if c != ch '~' then
        compile_put pb p 92
        p := p + 1
      esc := true
    if c == EOF then
      ungetchar c
      break
    if !esc && c == ch '~' then
      -- the previous replacement, quoted (offsets into `rhsbuf`/`rhsquo`)
      let rb ← rhsbufMem
      let rq ← rhsquoMem
      let mut rhsp : Nat := 0
      while cget rb rhsp != 0 do
        if cget rq rhsp != 0 then
          let (c1, _) ← nextc rb rhsp
          if c1 == ch '&' then
            error (b!"Replacement pattern contains &@- cannot use in re")
          if c1 ≥ ch '1' && c1 ≤ ch '9' then
            error (b!"Replacement pattern contains \\d@- cannot use in re")
        if p + 3 ≥ end_ then
          compile_complex
        let b := cget rb rhsp
        if b == 92 || b == 91 || b == 46 || b == 94 || b == 42 || b == 36 then
          compile_put pb p 92
          p := p + 1
        let (_, n) ← nextc rb rhsp
        for _ in [0:n] do
          compile_put pb p (cget rb rhsp)
          p := p + 1
          rhsp := rhsp + 1
    else if !esc && c == ch '[' then
      rcnt := rcnt + 1
      /-
       * Search for the end of the bracket expression
       * since '~' may not be recognized inside.
       -/
      compile_put pb p (tochar c)
      p := p + 1
      if p ≥ end_ then
        compile_complex
      let mut d : Int := EOF
      repeat
        let r ← GETWC
        c := r.1
        mb := r.2
        if c == ch '\n' || c == EOF then
          cerror (b!"Missing ]")
        p ← compile_putmb pb p end_ mb
        if d == ch '[' && (c == ch ':' || c == ch '.' || c == ch '=') then
          d := c
          repeat
            let r ← GETWC
            c := r.1
            mb := r.2
            if c == ch '\n' || c == EOF then
              cerror (b!"Missing ]")
            p ← compile_putmb pb p end_ mb
            -- while (c != d || peekchar() != ']')
            if c == d then
              if (← peekchar) == ch ']' then
                break
          let r ← GETWC
          c := r.1
          mb := r.2
          p ← compile_putmb pb p end_ mb
          c := EOF  -- -> reset d and continue
        d := c
        if c == ch ']' then
          break
    else if esc && c == ch '{' then
      /-
       * Search for the end of the interval expression
       * since '~' may not be recognized inside.
       -/
      p ← compile_putmb pb p end_ mb
      repeat
        let r ← GETWC
        c := r.1
        mb := r.2
        if c == ch '\n' || c == EOF then
          cerror (b!"Bad number|Bad number in regular expression")
        p ← compile_putmb pb p end_ mb
        if c == ch '\\' then
          break
      let r ← GETWC
      c := r.1
      mb := r.2
      if c != ch '}' then
        cerror (b!"} expected after \\")
      compile_put pb p (tochar c)
      p := p + 1
    else
      p ← compile_putmb pb p end_ mb
    if p ≥ end_ then
      compile_complex
  if p == 0 then
    -- approximate historical behavior
    compile_put pb p 46
    p := p + 1
  compile_put pb p 0
  let len : Int := rcnt * 32 + 2 * (p : Int) + 5
  re.modify fun r => { r with Length := len }
  compile1
  return eof

/-- `regexec(re.Expbuf, p, nmatch, bralist, eflags)` (ex_re.c:1274) with
`p` an offset into `linebuf`.

The engine gets the whole of `linebuf` and the start offset.  `p` may lie
behind the end of the buffer (`loc2` after an empty match at the end of the
line, ex_addr.c:288 and ex_re.c:777): the bytes there read as NUL, i.e. the
subject is the empty string (D-RE-5).  A null `re.Expbuf` is UB-RE-2. -/
private partial def execute_regexec (p nmatch eflags : Nat) : ViM Regex.ExecResult := do
  let cell? ← match (← re.get).Expr with
    | none => pure none
    | some key => pure ((← re_cache.get).find? fun e => e.1 == key)
  match cell? with
  | none =>
    -- UB-RE-2 (D-008 class 1): `regexec` dereferences the null `re.Expbuf`
    -- (`ep->re_flags`, regexec.c:39) - the reference dies from SIGSEGV.
    -- lean-vi 1.0.6 (D-082): the last pattern did not compile.
    error (b!"No previous re|No previous regular expression")
  | some (_, cell) =>
    let lb ← linemem
    let subject := if p > lb.size then lb ++ ByteArray.mk (Array.replicate (p - lb.size) 0) else lb
    -- the object is updated in place by `regexec` (engine state)
    discard <| Sys.mbEilseqReset
    let rx ← cell.swap default
    let (res, rx) := Regex.regexec rx subject p nmatch eflags Sys.sigPeek
    -- libuxre's mbtowc (stubs.c:48) stores EILSEQ for an invalid sequence of
    -- the line it decodes while matching (fix29)
    if (← Sys.mbEilseqTake res) == 1 then
      errno.set 84                                  -- EILSEQ
    cell.set rx
    match res with
    | .interrupted =>
      -- A caught signal arrived during the match.  The reference runs the
      -- handler inside `regexec` (`onintr`, `onhup`, `onsusp` and `onwinch`
      -- longjmp out of it); poll point: run the handlers, and if none
      -- unwinds, match again (the engine is deterministic).
      pollsig
      execute_regexec p nmatch eflags
    | _ => return res

/-- ex_re.c:1249 `execute(gf, addr)` — match `re` against the line `addr`
(`gf = false`) or against the rest of `linebuf` from `loc2` (`gf = true`).

Need subexpression matches only for the substitute command, so don't fetch
them otherwise (enables use of the DFA): `nsub` is `NBRA` exactly when `re`
carries the ident of `subre`.  After the `compile1()` of an `ignorecase`
change the ident differs, so the group pointers stay as the previous command
left them. -/
forward_impl execute := fun gf addr => do
  let mut eflags : Nat := 0
  let mut p : Nat := 0
  if gf then
    if (← re.get).Circfl then
      return false
    eflags := eflags ||| Regex.REG_NOTBOL
    p ← loc2.get
  else
    match addr with
    | none =>
      -- UB-RE-7
      return false
    | some a =>
      if a == (← zero.get) then
        return false
      let ic := (← value IGNORECASE) != 0
      let reic := ((← re.get).Flags &&& ((Regex.REG_ICASE : Nat) : Int)) != 0
      if ic != reic then
        compile1
      p := 0
      getline ((← fendcore.get).getD a 0)
  let nsub : Nat := if (← re.get).Re_ident == (← subre.get).Re_ident then NBRA else 0
  match (← execute_regexec p (nsub + 1) eflags) with
  | .noMatch => return false
  | .error _ => cerror (b!"Re too complex|Regular expression too complicated")
  | .interrupted => return false  -- not reachable: `execute_regexec` retries
  | .matched m =>
    match m.getD 0 none with
    | some (so, eo) =>
      loc1.set (some so)
      loc2.set eo
    | none =>
      -- not reachable: `regexec` always reports the whole match
      cerror (b!"Re too complex|Regular expression too complicated")
    if nsub != 0 then
      braslist.modify fun bs => Id.run do
        let mut bs := bs
        for i in [0:nsub] do
          bs := bs.setIfInBounds i ((m.getD (i + 1) none).map (·.1))
        return bs
      braelist.modify fun be => Id.run do
        let mut be := be
        for i in [0:nsub] do
          be := be.setIfInBounds i ((m.getD (i + 1) none).map (·.2))
        return be
    return true

end Vi
