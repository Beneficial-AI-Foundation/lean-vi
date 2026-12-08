/-
Port of `ex_v.c` (reference: `oracle/resolved/ex_v.c`).

Entry points to open and visual from command mode processor.
The open/visual code breaks down roughly as follows:

* ex_v.c      entry points, checking of terminal characteristics
* ex_vadj.c   logical screen control, use of intelligent operations
              insert/delete line and coordination with screen image;
              updating of screen after changes.
* ex_vget.c   input of single keys and reading of input lines from the echo
              area, handling of memory for repeated commands and small saved
              texts from inserts and partline deletes, notification of multi
              line changes in the echo area.
* ex_vmain.c  main command decoding, some command processing.
* ex_voper.c  decoding of operator/operand sequences and contextual scans,
              implementation of word motions.
* ex_vops.c   major operator interfaces, undos, motions, deletes, changes,
              opening new lines, shifts, replacements and yanks coordinating
              logical and physical changes.
* ex_vops2.c  subroutines for operator interfaces in ex_vops.c, insert mode,
              read input line processing at lowest level.
* ex_vops3.c  structured motion definitions of ( ) { } and [ ] operators,
              indent for lisp routines, () and {} balancing.
* ex_vput.c   output routines, clearing, physical mapping of logical cursor
              positioning, cursor motions, handling of insert character and
              delete character functions of intelligent and unintelligent
              terminals, visual mode tracing routines (for debugging),
              control of screen image and its updating.
* ex_vwind.c  window level control of display, forward and backward rolls,
              absolute motions, contextual displays, line depth determination

Representation notes
* `JMP_BUF venv` (ex_v.c:128) has no cell: `SETJMP(venv)` in `oop`/`vop` is a
  `tryCatch` for `Unwind.winch` around everything that follows the `SETJMP`
  in the C function; the `resize != 0` return path re-runs that part with
  `resize = true` (`oopFrom`, `vopFrom`).
* `static cell *atube` (ex_v.c:129) is the storage behind `vtube0`
  (`Vi.G.Vis`); `tubesizes` allocates it there and `vok` takes no parameter.
-/
import CODE.Vi.Basic
import CODE.Vi.Sys
import CODE.Vi.CStr
import CODE.Vi.G
import CODE.Vi.H.ExV
import CODE.Vi.H.ExVmain
import CODE.Vi.H.ExVadj
import CODE.Vi.H.ExVget
import CODE.Vi.H.ExVput
import CODE.Vi.H.ExVwind
import CODE.Vi.H.ExVops2
import CODE.Vi.H.ExAddr
import CODE.Vi.H.ExCmds2
import CODE.Vi.H.ExCmdsub
import CODE.Vi.H.ExGet
import CODE.Vi.H.ExPut
import CODE.Vi.H.ExRe
import CODE.Vi.H.ExSubr
import CODE.Vi.H.ExTty
import CODE.Vi.H.Printf

namespace Vi

/-- Character constant as a C `int`. -/
@[inline] private def ch (c : Char) : Int := c.toNat

/-- ex_v.c:135 `tubesizes()` — determine and set the size for visual mode
buffers: `TUBELINES`, `TUBECOLS`, `TUBESIZE`, and (re)allocate `vlinfo`
(`TUBELINES + 2` entries), `vtube` (`TUBELINES` row pointers) and the screen
store `atube` = `vtube0` (`TUBESIZE + LBSIZE` cells).

The C blocks are `malloc`ed (uninitialised); the port allocates them zero
filled (see `Vi.G.Vis`).  `malloc` cannot fail in the port, but a negative
element count — which C converts to a huge `size_t`, so that `malloc`
returns NULL — still gives the reference's "Screen too large". -/
private def tubesizes : ViM Unit := do
  let tl ← TLINES.get
  let tc ← TCOLUMNS.get
  TUBELINES.set tl
  /-
   - TUBECOLS should stay at 160 at least since this defines the
   - maximum length of opening on hardcopies and allows two lines
   - of open on terminals like adm3's (glass tty's) where it
   - switches to pseudo hardcopy mode when a line gets longer
   - than 80 characters.
   -/
  TUBECOLS.set (if tc < 160 then 160 else tc)
  TUBESIZE.set (tl * tc)
  -- free(vlinfo); free(vtube); free(atube);
  vlinfo.set #[]
  vtube.set #[]
  vtube0.set #[]
  let ncells : Int := tl * tc + ((← LBSIZE.get : Nat) : Int)
  if tl + 2 < 0 || tl < 0 || ncells < 0 then
    error b!"Screen too large"
  vlinfo.set (Array.replicate (tl + 2).toNat {})
  vtube.set (Array.replicate tl.toNat none)
  vtube0.set (Array.replicate ncells.toNat 0)

/-- The part of `oop` after `resize = SETJMP(venv)` (ex_v.c:168-236);
`resize` is the value `SETJMP` returned (true after `onwinch`'s
`LONGJMP(venv, 1)`). -/
private def oopBody (resize : Bool) : ViM Unit := do
  if resize then
    setsize
    initev.set none
    inopen.set 0
    let d ← dot.get
    addr2.set (some d)
    addr1.set (some d)
  tubesizes

  discard <| setsig Sys.SIGWINCH .onwinch

  ovbeg
  -- `ic`: offset into `linebuf`
  let mut ic : Int := 0
  if (← peekchar) == ch '/' then
    discard <| compile (← getchar) true
    savere .scanre
    if !(← execute false (some (← dot.get))) then
      error b!"Fail|Pattern not found on addressed line"
    ic := (((← loc1.get).getD 0 : Nat) : Int)
    if ic > 0 && cgetI (← linebuf.get) ic.toNat == 0 then
      ic := ic - 1
  else
    getDOT
    ic := ((← vskipwh (← linebuf.get) 0 : Nat) : Int)
  newline

  /-
   - If overstrike then have to HARDOPEN
   - else if can move cursor up off current line can use CRTOPEN (~~vi1)
   - otherwise (ugh) have to use ONEOPEN (like adm3)
   -/
  if (← OS.get) && !(← EO.get) then
    bastate.set HARDOPEN
  else if (← CA.get) || (← UP.get).isSome then
    bastate.set CRTOPEN
  else
    bastate.set ONEOPEN
  setwind

  /-
   - To avoid bombing on glass-crt's when the line is too long
   - pretend that such terminals are 160 columns wide.
   - If a line is too wide for display, we will dynamically
   - switch to hardcopy open mode.
   -/
  if (← state.get) != CRTOPEN then
    WCOLS.set (← TUBECOLS.get)
  if (← inglobal.get) == 0 then
    savevis
  vok
  if (← state.get) != CRTOPEN then
    TCOLUMNS.set (← WCOLS.get)
  Outchar.set .vputchar
  let f ← ostart
  if (← state.get) == CRTOPEN then
    if (← outcol.get) == UKCOL then
      outcol.set 0
    vmoveitup 1 true
  else
    let wb ← WBOT.get
    destline.set wb
    outline.set wb
  vshow (← dot.get) none
  vnline (some ic)
  vmain
  if (← state.get) != CRTOPEN then
    vclean
  Command.set b!"open"
  ovend f

  discard <| setsig Sys.SIGWINCH .dfl

/-- `oop` from its `SETJMP(venv)` on: run `oopBody`; a `LONGJMP(venv, 1)`
(`Unwind.winch`, thrown by `onwinch`) restarts it with `resize = true`,
exactly like the second return of `SETJMP`. -/
private partial def oopFrom (resize : Bool) : ViM Unit := do
  let again ← tryCatch (do oopBody resize; pure false) fun
    | .winch => pure true
    | e => throw e
  if again then
    oopFrom true

/-! ex_v.c:161 `oop` — enter open mode. -/
forward_impl oop := oopFrom false

/-! ex_v.c:241 `ovbeg` — common checks and set-up before open/visual.
`dot = addr2`: `addr2` has been set by `fixzero`/`setdot` and is never null
here. -/
forward_impl ovbeg := do
  if (← value OPEN) == 0 then
    error b!"Can't use open/visual unless open option is set"
  if (← inopen.get) != 0 then
    error b!"Recursive open/visual not allowed"
  Vlines.set (← lineDOL)
  fixzero
  setdot
  pastwh
  dot.set ((← addr2.get).getD 0)

/-! ex_v.c:258 `ovend` — leave open/visual. -/
forward_impl ovend := fun f => do
  splitw.modify (· + 1)
  vgoto (← WECHO.get) 0
  vclreol
  vgoto (← WECHO.get) 0
  holdcm.set false
  splitw.set 0
  ostop f
  setoutt
  undvis
  TCOLUMNS.set (← OCOLUMNS.get)
  inopen.set 0
  flusho
  netchHAD (← Vlines.get)

/-- The part of `vop` after `resize = SETJMP(venv)` (ex_v.c:315-348). -/
private def vopBody (resize : Bool) : ViM Unit := do
  if resize then
    setsize
    initev.set none
    inopen.set 0
    let d ← dot.get
    addr2.set (some d)
    addr1.set (some d)
  tubesizes

  discard <| setsig Sys.SIGWINCH .onwinch

  ovbeg
  bastate.set VISUAL
  let mut c : Int := 0
  if any (← peekchar) b!"+-^." then
    c ← getchar
  pastwh
  let size ← if isdigit (← peekchar) then getnum else value WINDOW
  vsetsiz size
  setwind
  newline
  vok
  if (← inglobal.get) == 0 then
    savevis
  Outchar.set .vputchar
  vmoving.set false
  let f ← ostart
  if (← initev.get).isNone then
    vcontext (← dot.get) c
    vnline none
  vmain
  Command.set b!"visual"
  ovend f

  discard <| setsig Sys.SIGWINCH .dfl

/-- `vop` from its `SETJMP(venv)` on (see `oopFrom`). -/
private partial def vopFrom (resize : Bool) : ViM Unit := do
  let again ← tryCatch (do vopBody resize; pure false) fun
    | .winch => pure true
    | e => throw e
  if again then
    vopFrom true

/-- ex_v.c:288 label `toopen` of `vop`: fall back to open mode. -/
private def vopToopen : ViM Unit := do
  merror (some b!"[Using open mode]") #[]
  putNFL
  oop

/-! ex_v.c:280 `vop` — enter visual mode.  The terminal checks precede the
`SETJMP(venv)` and are not repeated after a window-size change. -/
forward_impl vop := do
  if !(← CA.get) && (← UP.get).isNone then
    if (← initev.get).isSome then
      vopToopen
      return
    error b!"Visual needs addressible cursor or upline capability"
  if (← OS.get) && !(← EO.get) then
    if (← initev.get).isSome then
      vopToopen
      return
    error b!"Can't use visual on a terminal which overstrikes"
  if (← CL.get).isNone then
    if (← initev.get).isSome then
      vopToopen
      return
    error b!"Visual requires clear screen capability"
  if (← NS.get) && (← SF.get).isNone then
    if (← initev.get).isSome then
      vopToopen
      return
    error b!"Visual requires scrolling"
  vopFrom false

/-! ex_v.c:358 `fixzero` — hack to allow entry to visual with empty buffer
since routines internally demand at least one line.

`register bool ochng = chng;` converts the `int` change counter to a `short`
(`cshort`). -/
forward_impl fixzero := do
  if (← dol.get) == (← zero.get) then
    let ochng := cshort (← chng.get)

    vdoappend ByteArray.empty
    if ochng == 0 then
      synced
    fixedzero.set true
    let o ← one.get
    addr2.set (some o)
    addr1.set (some o)
  else if (← addr2.get) == some (← zero.get) then
    addr2.set (some (← one.get))

/-! ex_v.c:387 `savevis` — save lines before visual between unddol and
truedol.  Accomplish this by throwing away current [unddol,truedol] and then
saving all the lines in the buffer and moving unddol back to dol.  Don't do
this if in a global.

If you do `g/xxx/vi.` and then do a `:e xxxx` at some point, and then quit
from the visual and undo you get the old file back.  Somewhat weird. -/
forward_impl savevis := do
  if (← inglobal.get) != 0 then
    return
  truedol.set (← unddol.get)
  saveall
  unddol.set (← dol.get)
  undkind.set UNDNONE

/-! ex_v.c:403 `undvis` — restore a sensible state after a visual/open,
moving the saved stuff back to [unddol,dol], and killing the partial line
kill indicators. -/
forward_impl undvis := do
  if (← ruptible.get) then
    discard <| setsig Sys.SIGINT .onintr
  squish
  pkill.set #[none, none]
  unddol.set (← truedol.get)
  unddel.set ((← zero.get : Nat) : Int)
  setUndap1 (← one.get)
  setUndap2 ((← dol.get) + 1)   -- FIX10: `dol` may lie below `zero` (`o`/`vi` from that state)
  undkind.set UNDALL
  if (← undadot.get) <= (← zero.get) || (← undadot.get) > (← dol.get) then
    undadot.set ((← zero.get) + 1)

/-! ex_v.c:424 `setwind` — set the window parameters based on the base state
bastate and the available buffer space.

`holdcm++` on a `bool` only ever makes it true.  `TUBESIZE / WCOLS` is a C
division (truncating; with `WCOLS == 0` the reference dies with SIGFPE — the
port's `Int.tdiv` yields 0, see the UB note of the port report). -/
forward_impl setwind := do
  WCOLS.set (← TCOLUMNS.get)
  let bs ← bastate.get
  if bs == ONEOPEN || bs == HARDOPEN then
    if bs == ONEOPEN then
      if (← AM.get) then
        WCOLS.modify (· - 1)
    -- fall into ... case HARDOPEN:
    basWTOP.set 0
    WTOP.set 0
    WBOT.set 0
    WECHO.set 0
    ZERO.set 0
    holdcm.set true
  else if bs == CRTOPEN || bs == VISUAL then
    if bs == CRTOPEN then
      basWTOP.set ((← TLINES.get) - 2)
    -- fall into case VISUAL:
    ZERO.set ((← TLINES.get) - Int.tdiv (← TUBESIZE.get) (← WCOLS.get))
    if (← ZERO.get) < 0 then
      ZERO.set 0
    if (← ZERO.get) > (← basWTOP.get) then
      error b!"Screen too large for internal buffer"
    WTOP.set (← basWTOP.get)
    WBOT.set ((← TLINES.get) - 2)
    WECHO.set ((← TLINES.get) - 1)
  state.set bs
  let wl := (← WBOT.get) - (← WTOP.get) + 1
  WLINES.set wl
  basWLINES.set wl

/-! ex_v.c:465 `vok` — can we hack an open/visual on this terminal?  If so,
then divide the screen buffer up into lines, and initialize a bunch of state
variables before we start.

`vtube0 = atube` is implicit (the store is `vtube0`); row `i` of
`ZERO … WECHO` gets the flat offset `(i - ZERO) * WCOLS`.  `vutmp =
(char *)atube` points the undo image at the (freshly `malloc`ed,
uninitialised) cells behind the rows: the port starts with an empty `vutmp`. -/
forward_impl vok := do
  let wcols ← WCOLS.get
  if wcols == 1000 then
    serror b!"Don't know enough about your terminal to use %s" #[.str (← Command.get)]
  if wcols > (← TUBECOLS.get) then
    error b!"Terminal too wide"
  let zero_ ← ZERO.get
  let wecho ← WECHO.get
  let tubelines ← TUBELINES.get
  if (← WLINES.get) >= tubelines || wcols * (wecho - zero_ + 1) > (← TUBESIZE.get) then
    error b!"Screen too large"

  vclrcell 0 (wcols * (wecho - zero_ + 1))
  vtube.modify fun vt => Id.run do
    let mut vt := vt
    let mut i : Int := 0
    while i < zero_ do
      vt := vt.setIfInBounds i.toNat none
      i := i + 1
    let mut at_ : Int := 0
    while i <= wecho do
      vt := vt.setIfInBounds i.toNat (some at_.toNat)
      at_ := at_ + wcols
      i := i + 1
    while i < tubelines do
      vt := vt.setIfInBounds i.toNat none
      i := i + 1
    return vt
  vutmp.set ByteArray.empty
  vundkind.set VNONE
  vUNDdot.set none
  OCOLUMNS.set (← TCOLUMNS.get)
  inopen.set 1
  discard <| setsig Sys.SIGINT .vintr
  vmoving.set false
  splitw.set 0
  doomed.set 0
  holdupd.set 0
  Peekkey.set 0
  vcline.set 0
  vcnt.set 0
  vSCROLL.set (← value SCROLL)

/-! ex_v.c:501 `vintr` — SIGINT handler while in open/visual.  The
`LONGJMP(readbuf, 1)` is modelled by returning with `doingread` cleared (see
the header). -/
forward_impl vintr := fun _signum => do
  discard <| setsig Sys.SIGINT .vintr
  if (← vcatch.get) then
    onintr ((Sys.SIGINT.toNat : Nat) : Int)
  ungetkey (← ATTN.get)
  draino
  if (← doingread.get) then
    doingread.set false
    -- LONGJMP(readbuf, 1): `getbr` notices the cleared flag

/-! ex_v.c:523 `vsetsiz` — set the size of the screen to size lines, to take
effect the next time the screen is redrawn. -/
forward_impl vsetsiz := fun size => do
  if (← bastate.get) != VISUAL then
    return
  let tlines ← TLINES.get
  let mut b := tlines - 1 - size
  if b >= tlines - 1 then
    b := tlines - 2
  if b < 0 then
    b := 0
  basWTOP.set b
  basWLINES.set ((← WBOT.get) - b + 1)

/-! ex_v.c:540 `onwinch` — SIGWINCH handler: save the current line, restore
the normal tty modes and `LONGJMP(venv, 1)` (`throw Unwind.winch`). -/
forward_impl onwinch_ := fun _signum => do
  vsave
  discard <| setty (← normf.get)
  throw Unwind.winch

end Vi
