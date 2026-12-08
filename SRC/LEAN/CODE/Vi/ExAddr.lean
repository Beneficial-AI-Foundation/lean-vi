/-
Port of `ex_addr.c` (reference: `oracle/resolved/ex_addr.c`).

Routines for address parsing and assignment and checking of address bounds
in command mode.  The routine `address` is called from ex_cmds.c to parse
each component of a command (terminated by `,` `;` or the beginning of the
command itself).  It is also called by the scanning routine in ex_voper.c
from within open/visual.

Other routines here manipulate the externals `addr1` and `addr2`.  These are
the first and last lines for the current command.

Representation notes
* `addr1`/`addr2` are `Option Nat` (`none` = the C null pointer).  The C code
  compares them as pointers; a null pointer is below every line-table address
  (`ptrGt`).
* Inside `address` the working address is an `Option Int`: the reference lets
  the pointer run below `zero` (`addr -= offset`) before it checks
  `addr < zero`.
-/
import CODE.Vi.Basic
import CODE.Vi.Sys
import CODE.Vi.CStr
import CODE.Vi.G
import CODE.Vi.H.ExAddr
import CODE.Vi.H.ExCmds
import CODE.Vi.H.ExCmds2
import CODE.Vi.H.ExGet
import CODE.Vi.H.ExRe
import CODE.Vi.H.ExSubr

namespace Vi

/-- Character constant as a C `int`. -/
@[inline] private def ch (c : Char) : Int := c.toNat

/-- C `int` arithmetic result reduced to 32 bits two's complement.  Signed
overflow is undefined behaviour in C; the frozen build wraps (see the UB note
at `getnum`). -/
private def wrap32 (v : Int) : Int :=
  let m := v % 4294967296
  if m ≥ 2147483648 then m - 4294967296 else m

/-- Pointer comparison `a > b` of two possibly null `line *` values: the null
pointer (`none`) is below every address of the line table. -/
private def ptrGt (a b : Option Nat) : Bool :=
  match a, b with
  | some x, some y => x > y
  | some _, none => true
  | none, _ => false

/-- `ptrGt` for signed pointers (FIX10: `addr2`/`dol` may lie below `zero`). -/
private def ptrGtI (a b : Option Int) : Bool :=
  match a, b with
  | some x, some y => x > y
  | some _, none => true
  | none, _ => false

/-- ex_addr.c:100 `bigmove` — remembers whether a non-local glitch of `.` was
involved in an address expression, so we can set the previous context mark
`''` when such a motion occurs.  C type `bool` (`short`), incremented with
`bigmove++` (ex_addr.c:250): `Int` used as a truth value. -/
initialize bigmove : Cell Int ← Cell.new 0

/-! ex_addr.c:106 `setdot` — set up `addr1` and `addr2` for commands whose
default address is dot. -/
forward_impl setdot := do
  setdot1
  if (← bigmove.get) != 0 then
    markDOT

/-! ex_addr.c:119 `setdot1` — set up default addresses without ever setting
the previous context mark. -/
forward_impl setdot1 := do
  if (← addr2.get).isNone then
    let d ← dot.get
    addr2.set (some d)
    addr2Neg.set none
    addr1.set (some d)
    addr1Neg.set none
  -- signed: `addr2` may be `dol < zero` (FIX10, `addr2I`)
  if ptrGtI (← addr1I) (← addr2I) then
    notempty
    failed.set 1
    error (b!"Addr1 > addr2|First address exceeds second")

/-! ex_addr.c:139 `setcount` — ex allows you to say `delete 5` to delete 5
lines, etc.  Such nonsense is implemented by setcount. -/
forward_impl setcount := do
  pastwh
  if !isdigit (← peekchar) then
    setdot
    return
  setAddr1I (← addr2I)   -- FIX10: after `%`, `addr2` may be a `dol` below `zero`
  setdot
  let cnt ← getnum
  if cnt ≤ 0 then
    error (b!"Bad count|Nonzero count required")
  -- `addr2 += cnt - 1` (`addr2` is non-null after `setdot`)
  setAddr2I ((← addr2I).getD 0 + (cnt - 1))
  -- `if (addr2 > dol) addr2 = dol;` - FIX10: `dol` may lie below `zero`, and
  -- then so does `addr2` (`setAddr2I`); the callers read it with `addr2I`.
  if ptrGtI (← addr2I) (some (← dol.get)) then
    setAddr2I (← dol.get)
  nonzero

/-! ex_addr.c:163 `getnum` — parse a number out of the command input stream.

UB note (UB-ADDR-1): `cnt = cnt * 10 + getchar() - '0'` overflows the C `int`
for numbers ≥ 2^31; the frozen build wraps modulo 2^32 (x86-64 code generated
by the compiler), which the port reproduces with `wrap32`. -/
forward_impl getnum := do
  let mut cnt : Int := 0
  while isdigit (← peekcd) do
    cnt := wrap32 (cnt * 10 + (← getchar) - 48)
  return cnt

/-! ex_addr.c:177 `setall` — set the default addresses for commands which use
the whole buffer as default, notably write. -/
forward_impl setall := do
  if (← addr2.get).isNone then
    addr1.set (some (← one.get))
    setAddr2I (← dol.get)
    if (← dol.get) == ((← zero.get) : Int) then
      dot.set (← zero.get)
      return
  -- Don't want to set previous context mark so use setdot1().
  setdot1

/-! ex_addr.c:198 `setnoaddr` — no address allowed on, e.g. the file
command. -/
forward_impl setnoaddr := do
  if (← addr2.get).isSome then
    failed.set 1
    error (b!"No address allowed@on this command")

/-- `loc1` as a comparable pointer value: an offset into `linebuf`; the null
pointer compares below every buffer address. -/
private def loc1Val (l : Option Nat) : Int :=
  match l with
  | some v => v
  | none => -1000000000000

/-- ex_addr.c:295 label `doques:` of `address` — the backward in-line search:
advance through the matches of the current line while they start before
`in_line` (offset into `linebuf`), leaving `loc1` at the last one.

```c
do {
    last = loc1;
    if (loc1 == loc2) loc2++;
    if (!execute(1, NULL)) break;
} while (loc1 < in_line);
loc1 = last;
``` -/
private def address_doques (in_line : Int) : ViM Unit := do
  let mut last ← loc1.get
  let mut go := true
  while go do
    last ← loc1.get
    if (← loc1.get) == some (← loc2.get) then
      loc2.modify (· + 1)
    if !(← execute true none) then
      go := false
    else if !(loc1Val (← loc1.get) < in_line) then
      go := false
  loc1.set last

/-! ex_addr.c:217 `address` — parse an address.  Just about any sequence of
address characters is legal.

If you are tricky you can use this routine and the `=` command to do simple
addition and subtraction of cardinals less than the number of lines in the
file.

`in_line` (NULL in command mode) is an offset into `linebuf`; the local
working address `addr` is an `Option Int` (see the module comment). -/
forward_impl address := fun in_line0 => do
  let mut in_line : Option Int := in_line0
  let mut addr : Option Int := none
  let mut offset : Int := 0
  let mut lastsign : Int := 0
  bigmove.set 0
  repeat
    if isdigit (← peekcd) then
      if addr.isNone then
        addr := some ((← zero.get) : Int)
        bigmove.set 1
      loc1.set none
      addr := addr.map (· + offset)
      offset ← getnum
      if lastsign ≥ 0 then
        addr := addr.map (· + offset)
      else
        addr := addr.map (· - offset)
      lastsign := 0
      offset := 0
    let mut c ← getcd
    -- first switch: `? / $ ' \` fall through into `.`
    let isBig := c == ch '?' || c == ch '/' || c == ch '$' || c == ch '\'' || c == ch '\\'
    if isBig then
      bigmove.modify (· + 1)
    if isBig || c == ch '.' then
      if addr.isSome || offset != 0 then
        error (b!"Badly formed address")
    offset := offset + lastsign
    lastsign := 0
    if c == ch ' ' || c == ch '\t' then
      continue
    else if c == ch '+' then
      lastsign := 1
      if addr.isNone then
        addr := some ((← dot.get) : Int)
      continue
    else if c == ch '^' || c == ch '-' then
      lastsign := -1
      if addr.isNone then
        addr := some ((← dot.get) : Int)
      continue
    else if c == ch '\\' || c == ch '?' || c == ch '/' then
      c ← compile c true
      notempty
      savere .scanre
      let d ← dot.get
      addr := some (d : Int)
      -- `done`: the C code left the `switch` with `break` out of the
      -- in-line part; otherwise control reaches the label `nope:`.
      let mut done := false
      if in_line.isSome then
        if (← execute false (some d)) then
          let il := in_line.getD 0
          if c == ch '/' then
            let mut nope := false
            repeat
              if !(loc1Val (← loc1.get) ≤ il) then
                break
              if (← loc1.get) == some (← loc2.get) then
                loc2.modify (· + 1)
              if !(← execute true none) then
                nope := true
                break
            done := !nope
          else if loc1Val (← loc1.get) < il then
            address_doques il
            done := true
      if !done then
        -- nope:
        let mut a : Int := d
        repeat
          -- signals arrive asynchronously in C; this loop can run for ever
          -- (FIX10: with `dol` below `zero` a forward search wraps from `dol`
          -- to `zero`, whose slot `execute` never matches), so poll here
          pollsig
          if c == ch '/' then
            a := a + 1
            if a > ((← dol.get) : Int) then
              if (← value WRAPSCAN) == 0 then
                error (b!"No match to BOTTOM|Address search hit BOTTOM without matching pattern")
              a := ((← zero.get) : Int)
          else
            a := a - 1
            if a < ((← zero.get) : Int) then
              if (← value WRAPSCAN) == 0 then
                error (b!"No match to TOP|Address search hit TOP without matching pattern")
              a := ((← dol.get) : Int)
          -- FIX10: after `?` wrapped to a `dol` below `zero`, `execute`
          -- reads the line of a slot in front of the line table: SIGSEGV
          if a < 0 then
            Sys.crash
          if (← execute false (some a.toNat)) then
            if in_line.isSome && c == ch '?' then
              -- in_line = &linebuf[LBSIZE]; goto doques;
              let lb : Int := (← LBSIZE.get)
              in_line := some lb
              address_doques lb
            break
          if a == ((← dot.get) : Int) then
            error (b!"Fail|Pattern not found")
        addr := some a
      continue
    else if c == ch '$' then
      addr := some ((← dol.get) : Int)
      continue
    else if c == ch '.' then
      addr := some ((← dot.get) : Int)
      continue
    else if c == ch '\'' then
      c := markreg (← getchar)
      if c == 0 then
        error (b!"Marks are ' and a-z")
      match (← getmark c) with
      | none => error (b!"Undefined mark@referenced")
      | some m => addr := some (m : Int)
    else
      ungetchar c
      if offset != 0 then
        if addr.isNone then
          addr := some ((← dot.get) : Int)
        addr := addr.map (· + offset)
        loc1.set none
      -- Before init() `zero` (and `dot`, `dol`) is the C null pointer, so an
      -- address that evaluates to `zero` there is `addr == 0`: no address
      -- (REF-UB-A3-002 model, `preinit`).
      if (← preinit.get) && addr == some ((← zero.get) : Int) then
        addr := none
      match addr with
      | none =>
        bigmove.set 0
        return none
      | some a0 =>
        if a0 != ((← zero.get) : Int) then
          notempty
        let a := a0 + lastsign
        if a < ((← zero.get) : Int) then
          failed.set 1
          error (b!"Negative address@- first buffer line is 1")
        if a > ((← dol.get) : Int) then
          failed.set 1
          error (b!"Not that many lines@in buffer")
        return some a.toNat
  return none

/-! ex_addr.c:393 `setCNL` — abbreviation to make code smaller: `setcount();
newline();`. -/
forward_impl setCNL := do
  setcount
  newline

/-! ex_addr.c:401 `setNAEOL` — `setnoaddr(); eol();`. -/
forward_impl setNAEOL := do
  setnoaddr
  eol

end Vi
