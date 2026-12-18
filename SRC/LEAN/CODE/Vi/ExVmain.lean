/-
Port of `ex_vmain.c` (reference: `oracle/resolved/ex_vmain.c`).

This is the main routine for visual.  We here decode the count and possible
named buffer specification preceding a command and interpret a few of the
commands.  Commands which involve a target (i.e. an operator) are decoded in
the routine `operate` in ex_voper.c.

Structure of the port of `vmain` (one C function with a `for (;;)`, a
`switch` and the labels `looptop`, `reread`, `appnd`, `insrt`, `case_ATTN`,
`gogo`, `doinit`, `fixup`, `pfixup`, `fonfon`):

* `vmTop`       — the code at the top of the `for (;;)` (ex_vmain.c:153-182);
* `vmCounts`    — the inner `for (;;)` at `looptop` (counts and `"x`);
* `vmMapLoop`   — `reread:` and the `do … while (c != op)` mapping loop;
* `vmDispatch`  — the `switch`; every `case` (group) is a `vm…` function
  returning a `VmRes` that says how the C code leaves the `switch`
  (`continue`, `goto reread`, `return`, `break` → `operate`, `goto fonfon`);
* `vmDoinit` / `vmFixup` — the labels `doinit` and `fixup` (reached from the
  `initev` start-up, from `gogo` and from `:`).

Locals of `vmain` that live across these pieces are passed explicitly:
`cnt`; `i` (see `vmTop`: at `fixup` the `gogo` commands still see the value
assigned by `if ((i = holdupd))`); `addr`, `oglobp`, `esave`; `shouldpo`,
which survives loop iterations, is a reference cell created per `vmain`
call.  `op` is the global of ex_vis.h.

Errors: `vmain` has no `setexit`; an error outside the three `CATCH` regions
(`@`, `p`/`P`, `doinit`) leaves open/visual through `error0`/`reset()`
(`Unwind.reset` propagates out of `vmain`).  Inside a `CATCH` region the
error arrives as `Unwind.vreset` and the `ONERR` code runs; `vcatch` is
set/cleared exactly where the macros do it.

`esave`: `cell esave[TUBECOLS]` is only ever read as "cells up to the first
0, at most `TUBECOLS - 1`", so `esave[0] = 0` is the empty array.
`copy(esave, vtube[WECHO], TUBECOLS * sizeof *esave)` copies `TUBECOLS` cells
starting at the echo row although that row is only `WCOLS` cells wide; the
excess comes from the spare cells behind the last row (in C: the bytes of
`vutmp`), which are zero in the port (see the port report, UB-VMAIN-1).
-/
import CODE.Vi.Basic
import CODE.Vi.Sys
import CODE.Vi.CStr
import CODE.Vi.G
import CODE.Vi.H.ExV
import CODE.Vi.H.ExVmain
import CODE.Vi.H.ExVadj
import CODE.Vi.H.ExVget
import CODE.Vi.H.ExVoper
import CODE.Vi.H.ExVops
import CODE.Vi.H.ExVops2
import CODE.Vi.H.ExVops3
import CODE.Vi.H.ExVput
import CODE.Vi.H.ExVwind
import CODE.Vi.H.ExCmds
import CODE.Vi.H.ExCmds2
import CODE.Vi.H.ExCmdsub
import CODE.Vi.H.ExIo
import CODE.Vi.H.ExPut
import CODE.Vi.H.ExSubr
import CODE.Vi.H.ExTemp
import CODE.Vi.H.ExUnix
import CODE.Vi.H.Printf

namespace Vi

/-- Character constant as a C `int`. -/
@[inline] private def ch (c : Char) : Int := c.toNat

/-- C conversion of an `int` to (signed) `char`. -/
private def cchar (c : Int) : Int :=
  let m := c % 256
  if m ≥ 128 then m - 256 else m

/-- `*p` for a pointer `p` into `linebuf` (0 = the NUL terminator; also for
`linebuf - 1`, which the reference never dereferences here). -/
private def lbAt (off : Int) : ViM Int := do
  if off < 0 then
    return 0
  return cgetI (← linebuf.get) off.toNat

/-- `cursor` as a `linebuf` offset.  The reference dereferences `cursor`
only where it is non-null (after `vnline`/`vsetcurs`); a null pointer maps to
offset 0. -/
private def curOff : ViM Int := do
  return (← cursor.get).getD 0

/-- How a `case` of the `switch` in `vmain` is left. -/
private inductive VmRes where
  /-- `continue;` — next command. -/
  | cont
  /-- `goto reread;` with the current value of `cnt`. -/
  | reread (cnt : Int)
  /-- `return;` — leave `vmain`. -/
  | ret
  /-- `break;` — `operate(c, cnt)` (ex_vmain.c:1209). -/
  | oper (c : Int) (cnt : Int)
  /-- `forbid(...)` failed: `goto fonfon;`. -/
  | fonfon

/-- ex_vmain.c:1198 label `fonfon` of `vmain`. -/
private def vmFonfon : ViM Unit := do
  beep
  vmacp.set none
  inopen.set 1    -- might have been -1

/-- ex_vmain.c:153-182 — top of the `for (;;)` of `vmain`: sync the temp
file if there has been a reasonable amount of change, clear state for
decoding of next command, and do a held-off screen update.  Result: the
local `i` as left by `if ((i = holdupd))` (the old value of `holdupd`).
`cnt = 1` is done by the caller.

The `pollsig` is the poll point of PORTING.md §5 for the command/macro
loop (a macro is executed without terminal reads). -/
private def vmTop : ViM Int := do
  -- D-076: a signal taken here (after a command) stores `linebuf`, as in the wait below
  withHupVis .cmd pollsig
  TSYNC
  vglobp.set none
  vreg.set 0
  hold.set 0
  seenprompt.set true
  wcursor.set none
  hadcnt.set false
  Xhadcnt.set false
  Xcnt.set 1
  splitw.set 0
  let i ← holdupd.get
  if i != 0 then
    if (← state.get) == VISUAL then
      -- D-076: a hangup or termination signal in this wait stores `linebuf`
      discard <| withHupVis .cmd peekkey
    holdupd.set 0
    if (← state.get) != VISUAL then
      vcnt.set 0
      vsave
      vrepaint (← cursor.get)
    else if i == 3 then
      vredraw (← WTOP.get)
    else
      vsync (← WTOP.get)
    vfixcurs
  return i

/-- ex_vmain.c:187-209 — the loop at `looptop` of `vmain`: gobble up counts
and named buffer specifications.  Result: `none` = a `forbid` failed (`goto
fonfon`), `some cnt` = the loop was left with `break`. -/
private partial def vmCounts (cnt0 : Int) : ViM (Option Int) := do
  let mut cnt := cnt0
  if (← xisdigit (← peekkey)) then
    if (← peekkey) != ch '0' then
      hadcnt.set true
      cnt ← vgetcnt
      if cnt <= 0 then
        return none
  if (← peekkey) != ch '"' then
    return some cnt
  discard getkey
  let c ← getkey
  /-
   - Buffer names be letters or digits.
   - But not '0' as that is the source of
   - an 'empty' named buffer spec in the routine
   - kshift (see ex_temp.c).
   -/
  if c == ch '0' then
    return none
  if !(← xisalpha c) && !(← xisdigit c) then
    return none
  vreg.set c
  vmCounts cnt

/-- ex_vmain.c:222-250 — the `do … while (c != op)` loop of `vmain` after
`reread:` — keep mapping the char as long as it changes.  This allows for
double mappings, e.g., q to #, #1 to something else.  Result: `none` = the
mapped-to char is a count or a buffer name (`ungetkey(c); goto looptop;`),
`some c` = the command character. -/
private partial def vmMapLoop : ViM (Option Int) := do
  pollsig
  let c ← op.get
  op.set (← map c .arrows)
  /-
   - Maybe the mapped to char is a count. If so, we have
   - to go back to the "for" to interpret it. Likewise
   - for a buffer name.
   -/
  if ((← xisdigit c) && c != ch '0') || c == ch '"' then
    ungetkey c
    return none
  if (← value REMAP) == 0 then
    return some (← op.get)
  maphopcnt.modify (· + 1)
  if (← maphopcnt.get) > 256 then
    error b!"Infinite macro loop"
  if c != (← op.get) then
    vmMapLoop
  else
    return some c

/-- ex_vmain.c:187-250 — decode the prefix of a command, entering at
`looptop` (`atReread = false`) or at `reread` (`atReread = true`).  Result:
`none` = `goto fonfon`, `some (c, cnt)` = command character and count. -/
private partial def vmDecode (atReread : Bool) (cnt0 : Int) : ViM (Option (Int × Int)) := do
  let mut cnt := cnt0
  if !atReread then
    match ← vmCounts cnt with
    | none => return none
    | some n => cnt := n
  -- reread:
  -- Come to reread from below after some macro expansions.
  -- The call to map allows use of function key pads
  -- by performing a terminal dependent mapping of inputs.
  op.set (← getkey)
  maphopcnt.set 0
  match ← vmMapLoop with
  | none => vmDecode false cnt
  | some c => return some (c, cnt)

/-- ex_vmain.c:283-312 `case CTRL('l'): case CTRL('r'):` of `vmain` — ^L
clear screen e.g. after transmission error; ^R retype screen, getting rid of
@ lines (if in open, equivalent to ^L; also where the right arrow key sends
^L). -/
private def vmRedraw (c : Int) : ViM VmRes := do
  let krL := match (← KR.get) with
    | some kr => cgetI kr 0 == CTRL (ch 'l')
    | none => false
  if c == CTRL (ch 'l') || krL then
    vclear
    vdirty 0 (← vcnt.get)
  if (← state.get) != VISUAL then
    /-
     - Get a clean line, throw away the
     - memory of what is displayed now,
     - and move back onto the current line.
     -/
    vclean
    vcnt.set 0
    vmoveto (← dot.get) (← cursor.get) 0
    return .cont
  vredraw (← WTOP.get)
  /-
   - Weird glitch -- when we enter visual
   - in a very small window we may end up with
   - no lines on the screen because the line
   - at the top is too long.  This forces the screen
   - to be expanded to make room for it (after
   - we have printed @'s ick showing we goofed).
   -/
  if (← vcnt.get) == 0 then
    vrepaint (← cursor.get)
  vfixcurs
  return .cont

/-- Model state (no C variable), REF-UB-FIX3-1: the stores of a visual `@`
changed the stack-protector canary of the running `vmain` activation.  The
frozen frame (objdump of ex_vmain.o): `tmpbuf` at rbp-0x820, bytes 2048-2055
unused, the canary at rbp-0x18 = `tmpbuf[2056..2063]` (its low byte is always
0), then unused 2064-2071, saved rbx 2072, saved rbp 2080, return address
2088-2095; no local of `vmain` lies above `tmpbuf`.  Set when `regbuf` stored
2057 bytes or more (`regbufEnd`: the NUL, or with "Register too long" the last
newline, at index 2056 or later and not a 0 on the 0 low byte); cleared when
`vmain` starts (its prologue stores the canary again — also after `onwinch`'s
`LONGJMP(venv)` re-enters it).  Stores at index 2096 or later (the caller's
frame) are outside the specified domain. -/
private initialize vmainCanaryHit : Cell Bool ← Cell.new false

/-- REF-UB-FIX3-1: `__stack_chk_fail` as `vmain` returns with a changed
canary: glibc writes its message to standard error and the process dies from
SIGABRT (D-008 fourth note). -/
private def vmainSmash : ViM Unit := do
  let msg := b!"*** stack smashing detected ***: terminated\n"
  discard <| Sys.write 2 msg 0 msg.size.toUSize
  Sys.crash Sys.SIGABRT

/-- The stores of the last `regbuf` into `tmpbuf` (`regbufEnd`) changed the
canary of this `vmain` activation (see `vmainCanaryHit`). -/
private def vmNoteCanary : ViM Unit := do
  if (← regbufEnd.get) ≥ 2057 then
    vmainCanaryHit.set true

/-- ex_vmain.c:326-350 `case '@':` of `vmain` — macros.  Bring in the macro
and put it in vmacbuf, point vglobp there and punt.

`lastmac` is a `char`: `c = lastmac` sign-extends, `lastmac = c` truncates,
and `regbuf` gets the `char` conversion of `c` as well. -/
private def vmMacro (cnt : Int) : ViM VmRes := do
  let mut c ← getesc
  if c == 0 then
    return .cont
  if c == ch '@' then
    c := cchar (((← lastmac.get).toNat : Nat) : Int)
  if (← xisupper c) then
    c ← xtolower c
  if !(← xislower c) then
    return .fonfon
  lastmac.set (c % 256).toNat.toUInt8
  vsave
  -- CATCH
  vcatch.set true
  let cc := cchar c
  regbufEnd.set 0
  let ok ← tryCatch (do
      let tmpbuf ← regbuf cc VBSIZE
      vmNoteCanary
      macpush tmpbuf true
      pure true) fun
    | .vreset => pure false
    | e => throw e
  -- REF-UB-FIX3-1: also the stores before a `regbuf` error stay in the frame
  vmNoteCanary
  if !ok then
    -- ONERR
    vcatch.set false
    lastmac.set 0
    splitw.set 0
    getDOT
    vrepaint (← cursor.get)
    return .cont
  -- ENDCATCH
  vcatch.set false
  vmacp.set (some 0)
  return .reread cnt

/-- ex_vmain.c:355-377 `case '.':` of `vmain` — repeat the last (modifying)
open/visual command. -/
private def vmRepeat (cnt : Int) : ViM VmRes := do
  /-
   - Check that there was a last command, and
   - take its count and named buffer unless they
   - were given anew.  Special case if last command
   - referenced a numeric named buffer -- increment
   - the number and go to a named buffer again.
   - This allows a sequence like "1pu.u.u...
   - to successively look for stuff in the kill chain
   - much as one does in EMACS with C-Y and M-Y.
   -/
  if (← lastcmd.get).getD 0 0 == 0 then
    return .fonfon
  if (← hadcnt.get) then
    lastcnt.set cnt
  let vr ← vreg.get
  if vr != 0 then
    lastreg.set vr
  else
    let lr ← lastreg.get
    if (← xisdigit lr) && lr < ch '9' then
      lastreg.set (lr + 1)
  vreg.set (← lastreg.get)
  hadcnt.set (← lasthad.get)
  vglobp.set (some (CellPtr.ofCells (← lastcmd.get)))
  return .reread (← lastcnt.get)

/-- `cnt + lines` for a scroll, at most the largest C `int` (the original's sum wraps). -/
private def addCount (cnt lines : Int) : Int :=
  min (cnt + lines) 2147483647

/-- ex_vmain.c:391-460 `case CTRL('u'):`, `CTRL('d')`, `CTRL('e')`,
`CTRL('y')` of `vmain` — the scrolls.

* ^U  Scroll up.  A count sticks around for future scrolls as the scroll
  amount.  Attempt to hold the indentation from the top of the screen (in
  logical lines).
* ^D  Scroll down.  Like scroll up.
* ^E  Glitch the screen down (one) line.  Cursor left on same line in file.
* ^Y  Like ^E but up.

Since 1.0.4 a deliberate difference: the count plus the lines on the screen stops at
the largest `int` (`addCount`).  In the original a count near 2147483647 wraps to a
negative number, the scroll runs off the line table and the editor dies from SIGSEGV
(GENREG.CNT.V.CTRLD.MAX, .CTRLU.MAX). -/
private def vmScroll (c : Int) (cnt0 : Int) : ViM VmRes := do
  let mut cnt := cnt0
  let mut ind : Int := 0
  if c == CTRL (ch 'u') then
    if (← hadcnt.get) then
      vSCROLL.set cnt
    cnt ← vSCROLL.get
    if (← state.get) == VISUAL then
      ind ← vcline.get
      cnt := addCount cnt ind
    else
      ind := 0
    vmoving.set false
    vup cnt ind true
    vnline none
    return .cont
  if c == CTRL (ch 'd') then
    if (← hadcnt.get) then
      vSCROLL.set cnt
    cnt ← vSCROLL.get
    if (← state.get) == VISUAL then
      ind := (← vcnt.get) - (← vcline.get) - 1
      cnt := addCount cnt ind
    else
      ind := 0
    vmoving.set false
    vdown cnt ind true
    vnline none
    return .cont
  if c == CTRL (ch 'e') then
    if (← state.get) != VISUAL then
      return .cont
    if !(← hadcnt.get) then
      cnt := 1
    -- Bottom line of file already on screen
    if (← lineDOL) - (← lineDOT) <= (← vcnt.get) - 1 - (← vcline.get) then
      return .fonfon
    ind := addCount cnt ((← vcnt.get) - (← vcline.get) - 1)
    vdown ind ind true
    vnline (← cursor.get)
    return .cont
  -- case CTRL('y'):
  if (← state.get) != VISUAL then
    return .cont
  if !(← hadcnt.get) then
    cnt := 1
  if (← lineDOT) - 1 <= (← vcline.get) then    -- line 1 already there
    return .fonfon
  ind := addCount cnt (← vcline.get)
  vup ind ind true
  vnline (← cursor.get)
  return .cont

/-- ex_vmain.c:470-494 `case 'm':` of `vmain` — mark position in mark
register given by following letter.  Return is accomplished via ' or `;
former to beginning of line where mark was set, latter to column where
marked. -/
private def vmMark : ViM VmRes := do
  /-
   - Getesc is generally used when a character
   - is read as a latter part of a command
   - to allow one to hit rubout/escape to cancel
   - what you have typed so far.  These characters
   - are mapped to 0 by the subroutine.
   -/
  let c ← getesc
  if c == 0 then
    return .cont

  /-
   - Markreg checks that argument is a letter
   - and also maps ' and ` to the end of the range
   - to allow '' or `` to reference the previous
   - context mark.
   -/
  let c := markreg c
  if c == 0 then
    return .fonfon
  vsave
  let ln := (← fendcore.get).getD (← dot.get) 0    -- *dot
  let idx := (c - ch 'a').toNat
  names.modify (·.set! idx (ln / 2 * 2))           -- *dot &~ 01
  let cur ← cursor.get
  ncols.modify (·.set! idx cur)
  anymarks.set true
  return .cont

/-- ex_vmain.c:500-509 `case CTRL('f'):` of `vmain` — window forwards, with
2 lines of continuity.  Count repeats. -/
private def vmPageFwd (cnt : Int) : ViM VmRes := do
  vsave
  if (← vcnt.get) > 2 then
    -- `(cnt-1)*basWLINES` is `int` arithmetic (wraps); the sum is pointer
    -- arithmetic.
    let addr : Int := ((← dot.get : Nat) : Int) + ((← vcnt.get) - (← vcline.get)) - 2
      + cint32 ((cnt - 1) * (← basWLINES.get))
    -- Since 1.0.3 a deliberate difference (the original tests `addr > dol`): in
    -- visual mode `vzop` beeps and returns when `dot` is the last line, so moving
    -- `dot` there first would leave the old line in `linebuf` as that line's text.
    if addr > (← dol.get) || (addr == (← dol.get) && (← state.get) == VISUAL) then
      return .fonfon
    -- A wrapped negative product puts `dot` below the line table; in the
    -- original `vzop` reaches `vcontext`'s `getline(*addr)` and dies from
    -- SIGSEGV (GENREG.CNT.V.CTRLF.W1).  Since 1.0.4 a deliberate difference:
    -- beep, as for every count that goes past the last line.
    if addr < 0 then
      return .fonfon
    dot.set addr.toNat
    vcline.set 0
    vcnt.set 0
  vzop false 0 (ch '+')
  return .cont

/-- ex_vmain.c:522-530 — the `do … while (dot == odot && --addr > zero)`
loop of `case CTRL('b')`.  When a single line fills the entire screen, ^B
can become a no-op without the loop.

Since 1.0.3 a deliberate difference: in visual mode `vzop` beeps and returns
when no line is left above the window (`addr <= one + vcline`; a redraw in
an earlier round can have changed `vcline`).  The original has moved `dot` by
then, and the old line stays in `linebuf` as the new line's text; here the
test comes before the move. -/
private partial def vmPageBackLoop (addr : Int) (odot : Nat) : ViM VmRes := do
  if (← state.get) == VISUAL && addr <= ((← one.get : Nat) : Int) + (← vcline.get) then
    return .fonfon
  dot.set addr.toNat
  vzop false 0 (ch '^')
  if (← dot.get) == odot then
    let addr := addr - 1
    if addr > ((← zero.get : Nat) : Int) then
      return ← vmPageBackLoop addr odot
  return .cont

/-- ex_vmain.c:515-533 `case CTRL('b'):` of `vmain` — window backwards, with
2 lines of continuity.  Inverse of ^F. -/
private def vmPageBack (cnt : Int) : ViM VmRes := do
  vsave
  let odot ← dot.get
  if ((← one.get : Nat) : Int) + (← vcline.get) != (odot : Int) && (← vcnt.get) > 2 then
    let addr : Int := (odot : Int) - (← vcline.get) + 2 - cint32 ((cnt - 1) * (← basWLINES.get))
    -- Since 1.0.3 a deliberate difference (the original tests `addr <= zero`): in
    -- visual mode `vzop` beeps and returns when `dot` is line 1, as in `vmPageFwd`.
    let lowN : Nat ← if (← state.get) == VISUAL then one.get else zero.get
    let low : Int := lowN
    -- Since 1.0.4 a deliberate difference: a wrapped product puts `addr` behind
    -- the last line, where the original reads outside its line table and can die
    -- from SIGSEGV.  Beep, as for every count that goes past the first line.
    if addr <= low || addr > (← dol.get) then
      return .fonfon
    vcline.set 0
    vcnt.set 0
    vmPageBackLoop addr odot
  else
    vzop false 0 (ch '^')
    return .cont

/-- ex_vmain.c:547-558 `case 'z':` of `vmain` — screen adjustment, taking a
following character: `z<CR>` current line to top, `z<NL>` like `z<CR>`, `z-`
current line to bottom, also `z+`, `z^` like ^F and ^B.  A preceding count is
line to use rather than current line.  A count between z and specifier
character changes the screen size for the redraw. -/
private def vmZ (c0 : Int) (cnt : Int) : ViM VmRes := do
  let mut c := c0
  if (← state.get) == VISUAL then
    let i ← vgetcnt
    if i > 0 then
      vsetsiz i
    c ← getesc
    if c == 0 then
      return .cont
  vsave
  vzop (← hadcnt.get) cnt c
  return .cont

/-- ex_vmain.c:575-595 `case 'J':` of `vmain` — join lines, 2 by default.
Count is number of lines to join (no join operator sorry.) -/
private def vmJoin (cnt0 : Int) : ViM VmRes := do
  let mut cnt := cnt0
  if (← dot.get) == (← dol.get) then
    return .fonfon
  if cnt == 1 then
    cnt := 2
  let i : Int := (← dol.get) - ((← dot.get : Nat) : Int) + 1
  if cnt > i then
    cnt := i
  vsave
  vmacchng true
  setLAST
  cursor.set (some ((strend (← linebuf.get) : Nat) : Int))
  vremote cnt .join 0
  setNotenam b!"join"
  vmoving.set false
  killU
  vreplace (← vcline.get) cnt 1
  let cur ← curOff
  if (← lbAt cur) == 0 && cur > 0 then
    cursor.set (some (cur + (← skipleft (← linebuf.get) 0 cur.toNat)))
  if (← notecnt.get) == 2 then
    notecnt.set 0
  vrepaint (← cursor.get)
  return .cont

/-- ex_vmain.c:692-719 label `insrt` of `vmain` (`case 'R':`, `case 'i':`
and the tail of `A`, `a`, `C`, `I`) — common code for all the insertion
commands.  Save for redo, position cursor, prepare for append at command and
in visual undo.  Note that nothing is doomed, unless R when all is, and save
the current line in a the undo temporary buffer. -/
private def vmInsrt (c : Int) (cnt : Int) : ViM VmRes := do
  vmacchng true
  setLAST
  vcursat (← curOff)
  prepapp
  vnoapp
  doomed.set (if c == ch 'R' then 10000 else 0)
  if (← FIXUNDO) then
    vundkind.set VCHNG
  vmoving.set false
  vutmp.set (cstr (← linebuf.get))    -- CP(vutmp, linebuf)

  /-
   - If this is a repeated command, then suppress
   - fake insert mode on dumb terminals which looks
   - ridiculous and wastes lots of time even at 9600B.
   -/
  if (← vglobp.get).isSome then
    hold.set HOLDQIK
  vappend c cnt 0
  return .cont

/-- ex_vmain.c:644-662 label `appnd` and `case 'a':` of `vmain` (`c = 'a'`)
— appends text after cursor.  Text can continue through arbitrary number of
lines. -/
private def vmAppend (cnt : Int) : ViM VmRes := do
  let cur ← curOff
  if (← lbAt cur) != 0 then
    if (← state.get) == HARDOPEN then
      let (c, n) ← nextc (← linebuf.get) cur.toNat
      discard <| putchar c
      cursor.set (some (cur + (n : Int)))
    else
      cursor.set (some (cur + (← skipright (← linebuf.get) 0 cur.toNat)))
  vmInsrt (ch 'a') cnt

/-- ex_vmain.c:770-783 `case 'Q':` of `vmain` — Q is like q, but always gets
to command mode even if command line invocation was as vi. -/
private def vmQ : ViM VmRes := do
  vsave
  /-
   - If we are in the middle of a macro, throw away
   - the rest and fix up undo.
   - This code copied from getbr().
   -/
  if (← vmacp.get).isSome then
    vmacp.set none
    if (← inopen.get) == -1 then    -- don't screw up undo for esc esc
      vundkind.set VMANY
    inopen.set 1    -- restore old setting now that macro done
  return .ret

/-- ex_vmain.c:735-744 `case QUIT:` of `vmain` — ^\ a quit always gets
command mode. -/
private def vmQuit : ViM VmRes := do
  /-
   - Have to be careful if we were called
   -	g/xxx/vi
   - since a return will just start up again.
   - So we simulate an interrupt.
   -/
  if (← inglobal.get) != 0 then
    onintr ((Sys.SIGINT.toNat : Nat) : Int)
  -- fall into...
  vmQ

/-- ex_vmain.c:726-730 label `case_ATTN` of `vmain` — ^? an attention,
normally a ^?, just beeps.  If you are a vi command within ex, then two
ATTN's will drop you back to command mode. -/
private def vmAttn : ViM VmRes := do
  beep
  if (← initev.get).isSome then
    return .cont
  if (← peekkey) != (← ATTN.get) then
    return .cont
  -- fall into...
  vmQuit

/-- `copy(esave, vtube[WECHO], TUBECOLS * sizeof *esave)` (ex_vmain.c:1038,
1109): `TUBECOLS` cells of the screen store starting at the echo row (see the
module comment for the cells behind the row). -/
private def vmEchoSave : ViM (Array Int) := do
  let tc := (← TUBECOLS.get).toNat
  match ← vtube_row (← WECHO.get) with
  | some base => return (← vtube0.get).extract base (base + tc)
  | none => return #[]

/-- ex_vmain.c:1069-1182 label `fixup` of `vmain` — after a command mode
escape: undo state, redraw, restore the echo area.  `i` is the local `i` at
the label (`tchng` before the command for `:` and the `initev` start-up;
for the `gogo` commands the value left by `vmTop`), `addr0` the local `addr`
(`dot` before the command), `esave0` the saved echo line. -/
private def vmFixup (shouldpo : IO.Ref Bool) (esave0 : Array Int) (i : Int) (addr0 : Nat) :
    ViM Unit := do
  let mut esave := esave0
  let mut addr := addr0
  /-
   - If a change occurred, other than
   - a write which clears changes, then
   - we should allow an undo even if .
   - didn't move.
   -
   - BUG: You can make this wrong by
   - tricking around with multiple commands
   - on one line of : escape, and including
   - a write command there, but its not
   - worth worrying about.
   -/
  if (← FIXUNDO) && (← tchng.get) != 0 && (← tchng.get) != i then
    vundkind.set VMANY
    cursor.set none

  /-
   - If we are about to do another :, hold off
   - updating of screen.
   -/
  if (← vcnt.get) < 0 && (← Peekkey.get) == ch ':' then
    getDOT
    shouldpo.set true
    return
  shouldpo.set false

  /-
   - In the case where the file being edited is
   - new; e.g. if the initial state hasn't been
   - saved yet, then do so now.
   -/
  if (← unddol.get) == (← truedol.get) then
    vundkind.set VNONE
    Vlines.set (← lineDOL)
    if (← inglobal.get) == 0 then
      savevis
    addr ← zero.get
    vcnt.set 0
    if esave.getD 0 0 == 0 then
      esave ← vmEchoSave

  /-
   - If the current line moved reset the cursor position.
   -/
  if (← dot.get) != addr then
    vmoving.set false
    cursor.set none

  /-
   - If current line is not on screen or if we are
   - in open mode and . moved, then redraw.
   -/
  let i : Int := (← vcline.get) + (((← dot.get : Nat) : Int) - (addr : Int))
  let vc ← vcnt.get
  -- lean-vi 1.0.6 (D-082): after a `:` that held off the redraw, `vcline` is stale and
  -- `dot - i` can lie in front of the line table, where the reference's repaint faults
  -- (FIX12.HR.*); redraw from `dot` instead.
  if i < 0
      || i > ((← dot.get : Nat) : Int) - ((← zero.get : Nat) : Int)
      || (vc >= 0 && i >= vc)
      || (vc < 0 && i >= -vc)
      || ((← state.get) != VISUAL && (← dot.get) != addr) then
    if (← state.get) == CRTOPEN then
      vup1
    if (← vcnt.get) > 0 then
      vcnt.set 0
    vjumpto (← dot.get) none (ch '.')
  else
    /-
     - Current line IS on screen.
     - If we did a [Hit return...] then
     - restore vcnt and clear screen if in visual
     -/
    vcline.set i
    if (← vcnt.get) < 0 then
      vcnt.modify (- ·)
      if (← state.get) == VISUAL then
        vclear
      else if (← state.get) == CRTOPEN then
        vcnt.set 0

    /-
     - Limit max value of vcnt based on $
     -/
    let i := (← vcline.get) + (← lineDOL) - (← lineDOT) + 1
    if i < (← vcnt.get) then
      vcnt.set i

    /-
     - Dirty and repaint.
     -/
    vdirty 0 (← TLINES.get)
    vrepaint (← cursor.get)

  /-
   - If in visual, put back the echo area
   - if it was clobberred.
   -/
  if (← state.get) == VISUAL then
    let sdc ← destcol.get
    let sdl ← destline.get

    splitw.modify (· + 1)
    vigoto (← WECHO.get) 0
    let lim := ((← TUBECOLS.get) - 1).toNat
    for k in [0:lim] do
      let e := esave.getD k 0
      if e == 0 then
        break
      discard <| vputchar e
    splitw.set 0
    vgoto sdl sdc

/-- ex_vmain.c:1006-1067 label `doinit` of `vmain` — run the command mode
commands in `globp` (`commands(1, 1)`) inside a `CATCH`, then continue at
`fixup`.  `oglobp` is the saved `globp`, `i`/`addr` the locals for `fixup`.
The `goto doinit` for a pending `-t` tag (`tflag < 0`) is the recursion. -/
private partial def vmDoinit (shouldpo : IO.Ref Bool) (oglobp : Option CPtr) (i : Int)
    (addr : Nat) : ViM Unit := do
  let mut esave : Array Int := #[]    -- esave[0] = 0
  fixech

  /-
   - Have to finagle around not to lose last
   - character after this command (when run from ex
   - command mode).  This is clumsy.
   -/
  let d := cshort (← peekc.get)
  ungetchar 0
  if (← shouldpo.get) then
    /-
     - So after a "Hit return..." ":", we do
     - another "Hit return..." the next time
     -/
    pofix
    shouldpo.set false
  -- CATCH
  vcatch.set true
  /-
   - Save old values of options so we can
   - notice when they change; switch into
   - cooked mode so we are interruptible.
   -/
  let onumber ← value NUMBER
  let olist ← value LIST
  let OPline ← Pline.get
  let OPutchar ← Putchar.get
  let ok ← tryCatch (do
      commands true true
      if (← dot.get) == (← zero.get) && (← dol.get) > (← zero.get) then
        dot.set (← one.get)
      pure true) fun
    | .vreset => pure false
    | e => throw e
  if !ok then
    -- ONERR
    vcatch.set false
    esave ← vmEchoSave
  -- ENDCATCH
  vcatch.set false
  fixol
  Pline.set OPline
  Putchar.set OPutchar
  ungetchar d
  if (← globp.get).isSome && (← tflag.get) < 0 then
    tflag.set 0
    vmDoinit shouldpo oglobp i addr
    return
  globp.set oglobp

  /-
   - If we ended up with no lines in the buffer, make
   - a line, and don't consider the buffer changed.
   -/
  if (← dot.get) == (← zero.get) then
    fixzero
    -- synced();
  splitw.set 0

  /-
   - Special case: did list/number options change?
   -/
  if onumber != (← value NUMBER) then
    discard <| setnumb ((← value NUMBER) != 0)
  if olist != (← value LIST) then
    discard <| setlist ((← value LIST) != 0)

  vmFixup shouldpo esave i addr

/-- ex_vmain.c:966-969 label `gogo` of `vmain`: `addr = dot; vsave(); goto
doinit;`.  `globp` has been set by the caller, `oglobp` is its old value. -/
private def vmGogo (shouldpo : IO.Ref Bool) (oglobp : Option CPtr) (i : Int) : ViM VmRes := do
  let addr ← dot.get
  vsave
  vmDoinit shouldpo oglobp i addr
  return .cont

/-- ex_vmain.c:789-794, 928-982 — the commands of `vmain` that execute one
fixed command mode command through `gogo`:

* ZZ  Like :x
* ^^  Return to previous file.  Like a :e #, and thus can be used after a
  "No Write" diagnostic.
* ^]  Takes word after cursor as tag, and then does tag command.  Read ``go
  right to''.
* &   Like :&
* ^G  Bring up a status line at the bottom of the screen, like a :file
  command.
* ^Z  suspend editor session and temporarily return to shell. -/
private def vmExEsc (shouldpo : IO.Ref Bool) (c : Int) (i : Int) : ViM VmRes := do
  if c == ch 'Z' then
    if (← getkey) != ch 'Z' then
      return .fonfon
    let oglobp ← globp.get
    globp.set (some (CPtr.ofStr b!"x"))
    vclrech false
    vmGogo shouldpo oglobp i
  else if c == CTRL (ch '^') then
    if (← hadcnt.get) then
      return .fonfon
    vsave
    ckaw
    let oglobp ← globp.get
    if (← value AUTOWRITE) != 0 then
      globp.set (some (CPtr.ofStr b!"e! #"))
    else
      globp.set (some (CPtr.ofStr b!"e #"))
    vmGogo shouldpo oglobp i
  else if c == CTRL (ch ']') then
    grabtag
    let oglobp ← globp.get
    globp.set (some (CPtr.ofStr b!"tag"))
    vmGogo shouldpo oglobp i
  else if c == ch '&' then
    let oglobp ← globp.get
    globp.set (some (CPtr.ofStr b!"&"))
    vmGogo shouldpo oglobp i
  else if c == CTRL (ch 'g') then
    let oglobp ← globp.get
    globp.set (some (CPtr.ofStr b!"file"))
    vmGogo shouldpo oglobp i
  else
    -- case CTRL('z'):
    if !(← dosusp.get) || (← ldisc.get) == 0 then
      return .fonfon
    vsave
    let oglobp ← globp.get
    globp.set (some (CPtr.ofStr b!"stop"))
    vmGogo shouldpo oglobp i

/-- ex_vmain.c:989-1005 `case ':':` of `vmain` — read a command from the echo
area and execute it in command mode. -/
private def vmColon (shouldpo : IO.Ref Bool) (c : Int) : ViM VmRes := do
  if (← hadcnt.get) then
    return .fonfon
  vsave
  let i ← tchng.get
  let addr ← dot.get
  if (← readecho c) then
    -- esave[0] = 0; goto fixup;
    vmFixup shouldpo #[] i addr
    return .cont
  getDOT
  /-
   - Use the visual undo buffer to store the global
   - string for command mode, since it is idle right now.
   -/
  let oglobp ← globp.get
  vutmp.set (cstrFrom (← genbuf.get) 1)    -- CP(vutmp, genbuf+1)
  globp.set (some (CPtr.ofStr (← vutmp.get)))
  vmDoinit shouldpo oglobp i addr
  return .cont

/-- ex_vmain.c:807-921 `case 'P': case 'p':` of `vmain` — P puts back text
before cursor or before current line.  If text was whole lines goes back as
whole lines.  If part of a single line or parts of whole lines splits up
current line to form many new lines.  May specify a named buffer, or the
delete saving buffers 1-9.  p is like P but after rather than before.

The assignment `c = 'p'` of the whole-line `P` case is dead in the reference
(the `ONERR` code tests the global `op`) and is not reproduced. -/
private def vmPut (c : Int) (cnt : Int) : ViM VmRes := do
  vmoving.set false

  /-
   - If previous delete was partial line, use an
   - append or insert to put it back so as to
   - use insert mode on intelligent terminals.
   -/
  let del0 := (← DEL.get).getD 0 0
  if (← vreg.get) == 0 && del0 != 0 then
    if (del0 &&& ((← QUOTE.get) ||| (← TRIM.get))) == (← OVERBUF) then
      return .fonfon
    vglobp.set (some (CellPtr.ofCells (← DEL.get)))
    ungetkey (if c == ch 'p' then ch 'a' else ch 'i')
    return .reread cnt

  /-
   - If a register wasn't specified, then make
   - sure there is something to put back.
   -/
  if (← vreg.get) == 0 && (← unddol.get) == (← dol.get) then
    return .fonfon
  /-
   - If we just did a macro the whole buffer is in
   - the undo save area.  We don't want to put THAT.
   -/
  if (← vundkind.get) == VMANY && (← undkind.get) == UNDALL then
    return .fonfon
  vsave
  vmacchng true
  setLAST
  let mut i : Int := 0
  -- FIX13: whole-line `P` with `dot == zero` puts after `zero - 1`
  -- (see `appendedBelowZero`)
  let mut below := false
  let vr ← vreg.get
  let part ← if vr != 0 then partreg vr else pure ((← pkill.get).getD 0 none).isSome
  if part then
    /-
     - Restoring multiple lines which were partial
     - lines; will leave cursor in middle
     - of line after shoving restored text in to
     - split the current line.
     -/
    i := i + 1
    if c == ch 'p' then
      let cur ← curOff
      if (← lbAt cur) != 0 then
        cursor.set (some (cur + (← skipright (← linebuf.get) 0 cur.toNat)))
  else
    /-
     - In whole line case, have to back up dot
     - for P; also want to clear cursor so
     - cursor will eventually be positioned
     - at the beginning of the first put line.
     -/
    cursor.set none
    if c == ch 'P' then
      below := (← dot.get) == (← zero.get)
      dot.modify (· - 1)
      vcline.modify (· - 1)
  killU

  /-
   - The call to putreg can potentially
   - bomb since there may be nothing in a named buffer.
   - We thus put a catch in here.  If we didn't and
   - there was an error we would end up in command mode.
   -/
  let addr ← dol.get    -- old dol
  -- CATCH
  vcatch.set true
  let ok ← tryCatch (do
      let vr ← vreg.get
      vremote 1 (if vr != 0 then .putreg else .put) vr
      pure true) fun
    | .vreset => pure false
    | e => throw e
  let mut pfixup := false
  if below then
    -- vremote/putreg stored undap1 = undap2 (= addr1 for putreg's deletenone:
    -- unddel) = zero - 1; append counted undap2 up from there
    let z : Int := ((← zero.get) : Int)
    if (← FIXUNDO) && vr != 0 then
      unddel.set (z - 1)
    if ok then
      appendedBelowZero ((← dol.get) - (addr : Int)).toNat
    else if (← FIXUNDO) then
      setUndap1I (z - 1)
      setUndap2 (z - 1)
  if !ok then
    -- ONERR
    vcatch.set false
    if (← vreg.get) == -1 then
      splitw.set 0
      if (← op.get) == ch 'P' then
        if !below then
          dot.modify (· + 1)
        vcline.modify (· + 1)
      pfixup := true
  if !pfixup then
    -- ENDCATCH
    vcatch.set false
    splitw.set 0
    let mut nlput : Int := (← dol.get) - (addr : Int) + 1
    if i == 0 then
      /-
       - Increment undap1, undap2 to make up
       - for their incorrect initialization in the
       - routine vremote before calling put/putreg.
       -/
      if (← FIXUNDO) && !below then
        undap1.modify (· + 1)
        undap2.modify (· + 1)
      vcline.modify (· + 1)
      nlput := nlput - 1

      /-
       - After a put want current line first line,
       - and dot was made the last line put in code
       - run so far.  This is why we increment vcline
       - above and decrease dot here.
       -/
      dot.set (((← dot.get : Nat) : Int) - (nlput - 1)).toNat
    vreplace (← vcline.get) i nlput
    if (← state.get) != VISUAL then
      /-
       - Special case in open mode.
       - Force action on the screen when a single
       - line is put even if it is identical to
       - the current line, e.g. on YP; otherwise
       - you can't tell anything happened.
       -/
      vjumpto (← dot.get) (← cursor.get) (ch '.')
      return .cont
  -- pfixup:
  vrepaint (← cursor.get)
  vfixcurs
  return .cont

/-- ex_vmain.c:566-719 — the text-changing `case`s of the `switch` in
`vmain` that are not handled by a function of their own: `Y`, `S`, `O`/`o`,
`C`, `~`, `A`, `a`, `I`, `R`, `i`. -/
private def vmEdit (c : Int) (cnt : Int) : ViM VmRes := do
  if c == ch 'Y' then
    -- Y  Yank lines, abbreviation for y_ or yy.
    ungetkey (ch '_')
    return .oper (ch 'y') cnt
  if c == ch 'S' then
    -- S  Substitute text for whole lines, abbrev for c_.
    ungetkey (ch '_')
    return .oper (ch 'c') cnt
  if c == ch 'O' || c == ch 'o' then
    -- O  Create a new line above current and accept new input text;
    -- o  Like O, but opens lines below.
    vmacchng true
    voOpen c cnt
    return .cont
  if c == ch 'C' then
    -- C  Change text to end of line, short for c$.
    if (← lbAt (← curOff)) != 0 then
      ungetkey (ch '$')
      return .oper (ch 'c') cnt
    return ← vmAppend cnt    -- goto appnd;
  if c == ch '~' then
    -- ~  Switch case of letter under cursor
    vswitch cnt
    return .cont
  if c == ch 'A' then
    -- A  Append at end of line, short for $a.
    operate (ch '$') 1
    return ← vmAppend cnt
  if c == ch 'a' then
    return ← vmAppend cnt
  if c == ch 'I' then
    -- I  Insert at beginning of whitespace of line, short for ^i.
    operate (ch '^') 1
    return ← vmInsrt (ch 'i') cnt
  -- case 'R': case 'i':
  vmInsrt c cnt

/-- ex_vmain.c:265-1209 — the first level command decode of `vmain`: `if (c
== ATTN) goto case_ATTN; switch (c) { … }`.  `i` is the local `i` of `vmain`
at this point (see `vmTop`). -/
private def vmDispatch (shouldpo : IO.Ref Bool) (c : Int) (cnt : Int) (i : Int) : ViM VmRes := do
  if c == (← ATTN.get) then
    vmAttn
  else if c == CTRL (ch 'l') || c == CTRL (ch 'r') then
    vmRedraw c
  else if c == ESCAPE then
    -- $  Escape just cancels the current command with a little feedback.
    beep
    return .cont
  else if c == ch '@' then
    vmMacro cnt
  else if c == ch '.' then
    vmRepeat cnt
  else if c == CTRL (ch 'u') || c == CTRL (ch 'd') || c == CTRL (ch 'e') || c == CTRL (ch 'y') then
    vmScroll c cnt
  else if c == ch 'm' then
    vmMark
  else if c == CTRL (ch 'f') then
    vmPageFwd cnt
  else if c == CTRL (ch 'b') then
    vmPageBack cnt
  else if c == ch 'z' then
    vmZ c cnt
  else if c == ch 'J' then
    vmJoin cnt
  else if c == ch 'Y' || c == ch 'S' || c == ch 'O' || c == ch 'o' || c == ch 'C'
      || c == ch '~' || c == ch 'A' || c == ch 'a' || c == ch 'I' || c == ch 'R'
      || c == ch 'i' then
    vmEdit c cnt
  else if c == QUIT then
    vmQuit
  else if c == ch 'Q' then
    vmQ
  else if c == ch 'Z' || c == CTRL (ch '^') || c == CTRL (ch ']') || c == ch '&'
      || c == CTRL (ch 'g') || c == CTRL (ch 'z') then
    vmExEsc shouldpo c i
  else if c == ch 'P' || c == ch 'p' then
    vmPut c cnt
  else if c == ch ':' then
    vmColon shouldpo c
  else if c == ch 'u' then
    -- u  undo the last changing command.
    vundo true
    return .cont
  else if c == ch 'U' then
    -- U  restore current line to initial state.
    vUndo
    return .cont
  else
    -- Rest of commands are decoded by the operate routine.
    return .oper c cnt

/-- ex_vmain.c:187-1209 — decode and execute one command of `vmain`, entering
the decoding at `looptop` or (after a `goto reread`) at `reread`.  Result:
`true` = `return` from `vmain`. -/
private partial def vmCommand (shouldpo : IO.Ref Bool) (atReread : Bool) (cnt0 : Int) (i : Int) :
    ViM Bool := do
  -- D-076: a hangup or termination signal while the command is read stores `linebuf`
  match ← withHupVis .cmd (vmDecode atReread cnt0) with
  | none =>
    vmFonfon
    return false
  | some (c, cnt) =>
    /-
     - Begin to build an image of this command for possible
     - later repeat in the buffer workcmd.  It will be copied
     - to lastcmd by the routine setLAST
     - if/when completely specified.
     -/
    lastcp.set 0
    if (← vglobp.get).isNone then
      workcmd.modify (·.set! 0 c)
      lastcp.set 1

    /-
     - First level command decode.
     -/
    match ← vmDispatch shouldpo c cnt i with
    | .cont => return false
    | .reread cnt' => vmCommand shouldpo true cnt' i
    | .ret => return true
    | .fonfon =>
      vmFonfon
      return false
    | .oper c' cnt' =>
      operate c' cnt'
      return false

/-- ex_vmain.c:146-1210 — the `for (;;)` of `vmain`. -/
private partial def vmLoop (shouldpo : IO.Ref Bool) : ViM Unit := do
  /-
   - Decode a visual command.
   - First sync the temp file if there has been a reasonable
   - amount of change.  Clear state for decoding of next
   - command.
   -/
  let i ← vmTop
  if (← vmCommand shouldpo false 1 i) then
    return
  vmLoop shouldpo

/-! ex_vmain.c:97 `vmain` — the main routine for visual.

NB: The current line is always in the line buffer linebuf, and the cursor at
the position cursor.  You should do a vsave() before moving off the line to
make sure the disk copy is updated if it has changed, and a getDOT() to get
the line back if you mung linebuf.  The motion routines in ex_vwind.c handle
most of this.

REF-UB-FIX3-1 (D-008 class 1): when a visual `@` changed this activation's
canary (`vmainCanaryHit`), the `return` of `vmain` (Q, ^\, ATTN ATTN) dies in
`__stack_chk_fail` (`vmainSmash`); exits from inside visual (ZZ, `:q`, …)
and `onwinch`'s longjmp never reach the check. -/
forward_impl vmain := do
  -- the prologue stores a fresh canary
  vmainCanaryHit.set false
  let shouldpo ← IO.mkRef false

  vch_mac.set VC_NOTINMAC

  /-
   - If we started as a vi command (on the command line)
   - then go process initial commands (recover, next or tag).
   -/
  match ← initev.get with
  | some ie =>
    let oglobp ← globp.get
    globp.set (some ie)
    hadcnt.set false    -- hadcnt = cnt = 0;
    let i ← tchng.get
    let addr ← dot.get
    vmDoinit shouldpo oglobp i addr
  | none => pure ()
  vmLoop shouldpo
  -- the epilogue's canary check
  if (← vmainCanaryHit.get) then
    vmainSmash

/-! ex_vmain.c:1217 `grabtag` — grab the word after the cursor so we can look
for it as a tag.  `lasttag` has `TAGSIZE` bytes; at most `TAGSIZE - 2`
characters are stored. -/
forward_impl grabtag := do
  let lb ← linebuf.get
  let mut cp ← vpastwh lb (← curOff).toNat
  if cget lb cp != 0 then
    let lisp := (← value LISP) != 0
    let mut tag := ByteArray.empty
    repeat
      if tag.size < TAGSIZE - 2 then
        tag := tag.push (cget lb cp)
      cp := cp + 1
      let b := cgetI lb cp
      if !((← isalpha b) || isdigit b || b == ch '_' || (lisp && b == ch '-')) then
        break
    lasttag.set tag

/-! ex_vmain.c:1243 `prepapp` — before appending lines, set up addr1 and the
command mode undo information. -/
forward_impl prepapp := do
  addr1.set (some (← dot.get))
  deletenone
  addr1.modify (·.map (· + 1))
  appendnone

/-- The call `(*f)(arg)` of `vremote` (ex_vmain.c:1266). -/
private def vremoteCall (f : VRemoteFn) (arg : Int) : ViM Unit :=
  match f with
  | .join => join (arg != 0)
  | .putreg => putreg arg
  | .put => put arg
  | .yank => yank arg
  | .delete => delete (arg != 0)
  | .vshift => vshift arg
  | .filter => filter arg
  | .YANKreg => YANKreg arg

/-! ex_vmain.c:1257 `vremote` — execute function f with the address bounds
addr1 and addr2 surrounding cnt lines starting at dot. -/
forward_impl vremote := fun cnt f arg => do
  let oing ← inglobal.get

  let d ← dot.get
  addr1.set (some d)
  addr2.set (some ((d : Int) + cnt - 1).toNat)
  inglobal.set 0
  if (← FIXUNDO) then
    undap2.set d
    setUndap1 d
  vremoteCall f arg
  inglobal.set oing
  if (← FIXUNDO) then
    vundkind.set VMANY
  vmcurs.set none

/-! ex_vmain.c:1277 `vsave` — save the current contents of linebuf, if it has
changed. -/
forward_impl vsave := do
  -- `smalloc(LBSIZE)` on a smashed free list (see `mallocSmashed`).
  if (← mallocSmashed.get) then
    Sys.crash
  let lbsize ← LBSIZE.get
  let temp := lcpy (← linebuf.get) lbsize
  scratchCopy temp

  let vk ← vundkind.get
  if ((← FIXUNDO) && vk == VCHNG) || vk == VCAPU then
    /-
     - If the undo state is saved in the temporary buffer
     - vutmp, then we sync this into the temp file so that
     - we will be able to undo even after we have moved off
     - the line.  It would be possible to associate a line
     - with vutmp but we assume that vutmp is only associated
     - with line dot (e.g. in case ':') above, so beware.
     -/
    prepapp
    linebuf.set (lcpy (← vutmp.get) lbsize)
    putmark (← dot.get)
    vremote 1 .yank 0
    vundkind.set VMCHNG
    notecnt.set 0
    undkind.set UNDCHANGE
  /-
   - Get the line out of the temp file and do nothing if it hasn't
   - changed.  This may seem like a loss, but the line will
   - almost always be in a read buffer so this may well avoid disk i/o.
   -/
  getDOT
  if cstrcmp (cstr (← linebuf.get)) temp == 0 then
    return
  strcLIN temp
  putmark (← dot.get)

/-! ex_vmain.c:1322 `vzop` — do a z operation.  Code here is rather long, and
very uninteresting.  (`forbid(a)` is `if (a) { beep(); return; }` here.) -/
forward_impl vzop := fun hadcnt_ cnt c0 => do
  if (← state.get) != VISUAL then
    /-
     - Z from open; always like a z=.
     - This code is a mess and should be cleaned up.
     -/
    vmoveitup 1 true
    vgoto (← outline.get) 0
    ostop (← normf.get)
    setoutt
    addr2.set (some (← dot.get))
    vclear
    destline.set (← WECHO.get)
    let lines ← if (← Xhadcnt.get) then Xcnt.get else pure ((← value WINDOW) - 1)
    zop2 lines (ch '=')
    if (← state.get) == CRTOPEN then
      putnl
    putNFL
    termreset
    Outchar.set .vputchar
    discard ostart
    vcnt.set 0
    destline.set 0
    outline.set 0
    vjumpto (← dot.get) (← cursor.get) 0
    return
  let mut c := c0
  let mut addr : Int := 0
  if hadcnt_ then
    addr := ((← zero.get : Nat) : Int) + cnt
    if addr < ((← one.get : Nat) : Int) then
      addr := ((← one.get : Nat) : Int)
    if addr > (← dol.get) then
      addr := (← dol.get)
    markit addr.toNat
  else if c == ch '+' then
    addr := ((← dot.get : Nat) : Int) + (← vcnt.get) - (← vcline.get)
  else if c == ch '^' then
    addr := ((← dot.get : Nat) : Int) - (← vcline.get) - 1
    if addr < ((← one.get : Nat) : Int) then
      beep
      return
    c := ch '-'
  else
    addr := ((← dot.get : Nat) : Int)
  if c == ch '.' || c == ch '-' then
    pure ()
  else if c == ch '^' then
    if addr <= ((← one.get : Nat) : Int) then
      beep
      return
  else if c == ch '+' || c == CR || c == NL then
    if c == ch '+' then
      let wl ← WLINES.get
      let dl : Int := (← dol.get)
      if ((← vtube_get (wl - 1) 0) == ch '~' && (← vtube_get (wl - 1) 1) == 0)
          || (← dot.get) == (← dol.get) then
        if addr >= dl then
          beep
          return
      else
        if addr > dl then
          addr := dl
      -- fall into ...
    c := CR
  else
    beep
    return
  vmoving.set false
  vjumpto addr.toNat none c

/-! ex_vmain.c:1408 `str2cell` — convert a C string to a cell string (see the
header for the result convention). -/
forward_impl str2cell := fun src => do
  let mut out : Array Int := #[]
  if (← mb_cur_max.get) > 1 then
    let mut off := 0
    while cget src off != 0 do
      let (c, n) ← nextc src off
      if c == 0 then
        break
      out := out.push c
      off := off + n
  else
    for b in src do
      if b == 0 then
        break
      out := out.push ((b.toNat : Nat) : Int)
  return out

end Vi
