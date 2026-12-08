/-
Port of `ex_vadj.c` (reference: `oracle/resolved/ex_vadj.c`).

Routines to deal with management of logical versus physical display, opening
and redisplaying lines on the screen, and use of intelligent terminal
operations.  Routines to deal with screen cleanup after a change.

Representation notes
* `struct vlinfo *` pointers (`vp`, `vpc`, `vc`, `ve`) are indices into the
  global table `vlinfo`; all accesses go through the `LINE`/`DEPTH`/`FLAGS`
  accessors of `Vi.G.Vis` (in-place updates; indices outside the table read
  as 0 and are not written, where C would touch foreign memory — see the UB
  notes at `vscrap` and `vdellin`).
* `line *tp` loop variables are `Int` here (`dot - vcline` is formed before
  it is known to be a valid address); they are converted when dereferenced.
* `cell **tlines = smalloc(...); copy(tlines, vtube, ...)`: the snapshot of
  the row-pointer table is simply the value read from the cell `vtube`
  (the first in-place update afterwards makes the one copy C makes).
* `char *temp = smalloc(LBSIZE); lcpy(temp, linebuf, LBSIZE)` is the value
  `lcpy linebuf LBSIZE`.
* The redisplay loops that the reference lets an interrupt cut short
  (`Peekkey != ATTN`, set asynchronously by `vintr`) call `pollsig` once per
  iteration (PORTING.md §5).
-/
import CODE.Vi.Basic
import CODE.Vi.Sys
import CODE.Vi.CStr
import CODE.Vi.G
import CODE.Vi.H.ExCmds2
import CODE.Vi.H.ExPut
import CODE.Vi.H.ExSubr
import CODE.Vi.H.ExTemp
import CODE.Vi.H.ExV
import CODE.Vi.H.ExVadj
import CODE.Vi.H.ExVget
import CODE.Vi.H.ExVput
import CODE.Vi.H.ExVwind
import CODE.Vi.H.Printf

namespace Vi

/-- Character constant as a C `int`. -/
@[inline] private def ch (c : Char) : Int := c.toNat

/-- A C `int` argument as the `UInt32` the OS adapter takes (two's
complement). -/
private def u32 (i : Int) : UInt32 :=
  -- `Int.toInt32` wraps modulo 2^32 like `% 4294967296` but stays in machine
  -- integers (2^32 is a big `Int`: the `%` went through GMP on every call)
  i.toInt32.toUInt32

/-- The termcap library's `tgoto(cap, col, line)`; a NULL capability yields
NULL (nothing is output by `vputp` then). -/
private def tgoto (cap : Option ByteArray) (col line : Int) : ViM (Option ByteArray) := do
  match cap with
  | some s => return some (← Sys.tgoto s (u32 col) (u32 line))
  | none => return none

/-- `*cap == 0` for a non-NULL capability string. -/
@[inline] private def capEmpty (cap : Option ByteArray) : Bool :=
  match cap with
  | some s => cget s 0 == 0
  | none => false

/-- `*tp` for a `line *` held as an `Int` index: `lineDeref` (a slot outside
the mapped table faults, D-008 class 1).  Reached below `zero` by a stale
`vcline`: a `:` command typed at "[Hit return to continue]" is run with
`addr = dot` of the previous one, which skipped the redraw
(ex_vmain.c:1089-1092), so `dot - vcline` of `vredraw`/`vsync1` can lie in
front of the line table (FIX12.HR.*). -/
private def lineAt (tp : Int) : ViM Nat :=
  lineDeref tp

/-- `tlines[i]` of a snapshot of `vtube`. -/
@[inline] private def tlrow (tlines : Array (Option Nat)) (i : Int) : Option Nat :=
  if i < 0 then none else tlines.getD i.toNat none

/-- `vtube[l] = row`. -/
@[inline] private def vtube_setrow (l : Int) (row : Option Nat) : ViM Unit := do
  if l ≥ 0 then
    vtube.modify fun a => a.setIfInBounds l.toNat row

/-- `vclrcell(vtube[l], WCOLS)` (nothing for a null row). -/
private def vclrrow (l : Int) : ViM Unit := do
  match ← vtube_row l with
  | some base => vclrcell base (← WCOLS.get)
  | none => pure ()

/-! ex_vadj.c:103 `vopen` — display a new line at physical line p, returning
the depth of the newly displayed line.  We may decide to expand the window on
an intelligent terminal if it is less than a full screen by deleting a line
above the top of the window before doing an insert line to keep all the good
text on the screen in which case the line may actually end up somewhere other
than line p. -/
forward_impl vopen := fun tp p0 => do
  let mut p := p0
  if (← state.get) != VISUAL then
    if (← vcnt.get) != 0 then
      if ((← hold.get) &&& HOLDROL) != 0 then
        vup1
      else
        vclean
    -- Forget all that we once knew.
    vcnt.set 0
    vcline.set 0
    p ← WBOT.get
    setLASTLINE ((← WBOT.get) + 1)
    state.set (← bastate.get)
    WTOP.set (← basWTOP.get)
    WLINES.set (← basWLINES.get)
  let vpc ← vcline.get
  -- for (vp = &vlinfo[vcnt]; vp >= vpc; vp--) vlcopy(vp[1], vp[0]);
  let n ← vcnt.get
  vlinfo.modify fun a => Id.run do
    let mut a := a
    let mut i := n
    while i ≥ vpc && i ≥ 0 do
      a := a.setIfInBounds (i + 1).toNat (a.getD i.toNat {})
      i := i - 1
    return a
  vcnt.modify (· + 1)
  if (← Pline.get) == .numbline then
    -- Dirtying all the lines is rather inefficient internally, but number
    -- mode is used rarely and so its not worth optimizing.
    vdirty ((← vcline.get) + 1) (← WECHO.get)
  getline (← lineDeref tp)

  -- If we are opening at the top of the window, can try a window expansion
  -- at the top.
  if (← state.get) == VISUAL && (← vcline.get) == 0 && (← vcnt.get) > 1 && p > (← ZERO.get) then
    let cnt := p + (← vdepth) - (← LINE 1)
    if cnt > 0 then
      p := p - cnt
      if p < (← ZERO.get) then
        p ← ZERO.get
      WTOP.set p
      WLINES.set ((← WBOT.get) - (← WTOP.get) + 1)
  setLINE vpc p
  setDEPTH vpc 0
  setFLAGS vpc 0
  let cnt ← vreopen p (lineno tp) (← vcline.get)
  if (← vcline.get) + 1 == (← vcnt.get) then
    setLINE (← vcnt.get) ((← LINE (← vcline.get)) + cnt)

/-! ex_vadj.c:166 `vreopen` — redisplay logical line l at physical line p
with line number lineno. -/
forward_impl vreopen := fun p0 lineno l => do
  let vp := l
  if p0 < 0 then
    error (b!"Line too long to fit on screen")
  let mut d ← DEPTH vp
  if d == 0 || ((← FLAGS vp) &&& VDIRT) != 0 then
    d ← vdepth
    setDEPTH vp d
  setLINE vp p0
  setFLAGS vp ((← FLAGS vp) &&& ~~~VDIRT)

  -- Try to win by making the screen larger rather than inserting a line and
  -- driving text off the bottom.
  let p ← vglitchup l 0

  -- BUG: Should consider using CE here to clear to end of line.  As it
  -- stands we always strike over the current text.  (See the reference.)
  vigoto p 0
  if (← pline lineno ((← WCOLS.get) * (← WLINES.get))) == 1 then
    setFLAGS vp ((← FLAGS vp) ||| VLONG)

  -- When we are typing part of a line for hardcopy open, don't want to type
  -- the '$' marking an end of line if in list mode.
  if ((← hold.get) &&& HOLDDOL) != 0 then
    return d
  if (← Putchar.get) == .listchar then
    discard <| putchar (ch '$')

  -- Optimization of cursor motion may prevent screen rollup if the line has
  -- blanks/tabs at the end unless we force the cursor to appear on the last
  -- line segment.
  if (← LINE vp) + d - 1 > (← WBOT.get) then
    vcsync

  -- Switch into hardcopy open mode if we are in one line (adm3) open mode
  -- and this line is now too long.  If in hardcopy open mode, then call
  -- sethard to move onto the next line with appropriate positioning.
  if (← state.get) == ONEOPEN then
    WCOLS.set (← OCOLUMNS.get)
    if (← vdepth) > 1 then
      WCOLS.set (← TUBECOLS.get)
      sethard
    else
      WCOLS.set (← TUBECOLS.get)
  else if (← state.get) == HARDOPEN then
    sethard

  -- Unless we filled (completely) the last line we typed on, we have to
  -- clear to the end of the line in case stuff is left from before.
  if (← LINE vp) + d > (← destline.get) then
    if (← IN.get) && (← destcol.get) == (← WCOLS.get) then
      vigoto ((← LINE vp) + d - 1) 0
    vclreol
  return d

/-! ex_vadj.c:256 `vglitchup` — real work for winning growing of window at
top when inserting in the middle of a partially full screen on an intelligent
terminal.  We have as argument the logical line number to be inserted after,
and the offset from that line where the insert will go.  We look at the
picture of depths and positions, and if we can delete some (blank) lines from
the top of the screen so that later inserts will not push stuff off the
bottom. -/
forward_impl vglitchup := fun l o => do
  let vp := l
  let mut p ← LINE vp
  let mut oldhold : Int := 0
  let mut oldheldech := false
  let mut glitched := false
  if l < (← vcnt.get) - 1 then
    let need := p + (← DEPTH vp) - (← LINE (vp + 1))
    if need > 0 then
      if (← state.get) == VISUAL && (← WTOP.get) - (← ZERO.get) ≥ need &&
          (← AL.get).isSome && (← DL.get).isSome then
        glitched := true
        WTOP.modify (· - need)
        WLINES.set ((← WBOT.get) - (← WTOP.get) + 1)
        p := p - need
        if p + o == (← WTOP.get) then
          setLINE vp (← WTOP.get)
          return (← WTOP.get) + o
        vdellin (← WTOP.get) need (-1)
        oldheldech ← heldech.get
        oldhold ← hold.get
        hold.modify (· ||| HOLDECH)
      vinslin (← LINE (vp + 1)) need l
      if glitched then
        hold.set oldhold
        heldech.set oldheldech
  else
    setLINE (vp + 1) ((← LINE vp) + (← DEPTH vp))
  return p + o

/-! ex_vadj.c:297 `vinslin` — insert cnt blank lines before line p, logically
and (if supported) physically. -/
forward_impl vinslin := fun p cnt0 l => do
  let mut cnt := cnt0
  let mut could := true
  if cint32 (p + cnt) > (← WBOT.get) && (← CD.get).isSome then    -- `int`: wraps
    -- Really quick -- clear to end of screen.
    cnt := (← WECHO.get) + 1 - p
    vgoto p 0
    vputp (← CD.get) cnt
    vclrech true
    vadjAL p cnt
  else if (← SR.get).isSome && p == (← WTOP.get) && (← costSR.get) < (← costAL.get) then
    -- Use reverse scroll mode of the terminal, at the top of the window.
    -- Reverse linefeed works too, since we only use it from line WTOP.
    let mut i := cnt
    while i > 0 do
      vgoto p 0
      vputp (← SR.get) 0
      if i > 1 && ((← hold.get) &&& HOLDAT) == 0 then
        discard <| putchar (ch '@')
      -- If we are at the top of the screen, and the terminal retains
      -- display above, then we should try to clear to end of line.  Have to
      -- use CE since we don't remember what is actually on the line.
      if (← CE.get).isSome && ((← DA.get) || p != 0) then
        vputp (← CE.get) 1
      i := i - 1
    vadjAL p cnt
  else if (← AL.get).isSome then
    -- Use insert line.
    vgoto p 0
    if (← AL_PARM.get).isSome && (cnt > 1 || capEmpty (← AL.get)) then
      -- insert cnt lines.  Should do @'s too.
      vputp (← tgoto (← AL_PARM.get) p cnt) ((← WECHO.get) + 1 - p)
    else if (← xCS.get).isSome && capEmpty (← AL.get) then
      -- vt100 change scrolling region to fake AL
      vputp (← SC.get) 1
      vputp (← tgoto (← xCS.get) ((← TLINES.get) - 1) p) 1
      vputp (← RC.get) 1                   -- xCS homes stupid cursor
      let mut i := cnt
      while i > 0 do
        vputp (← SR.get) 1                 -- should do @'s
        i := i - 1
      vputp (← tgoto (← xCS.get) ((← TLINES.get) - 1) 0) 1
      vputp (← RC.get) 1                   -- Once again put it back
    else
      vputp (← AL.get) ((← WECHO.get) + 1 - p)
      let mut i := cnt - 1
      while i > 0 do
        vgoto ((← outline.get) + 1) 0
        vputp (← AL.get) ((← WECHO.get) + 1 - (← outline.get))
        if ((← hold.get) &&& HOLDAT) == 0 then
          discard <| putchar (ch '@')
        i := i - 1
    vadjAL p cnt
  else
    could := false
  vopenup cnt could l

/-! ex_vadj.c:377 `vopenup` — logically open up after line l, cnt of them.
We need to know if it was done ``physically'' since in this case we accept
what the hardware gives us.  If we have to do it ourselves (brute force) we
will squish out @ lines in the process if this will save us work. -/
forward_impl vopenup := fun cnt could l => do
  let mut vc := l + 1
  let ve ← vcnt.get
  if could then
    -- This will push @ lines down the screen, just as the hardware did.
    -- Since the default for intelligent terminals is to never have @ lines
    -- on the screen, this should never happen, and the code makes no special
    -- effort to be nice in this case, e.g. squishing out the @ lines by
    -- delete lines before doing append lines.
    while vc ≤ ve do
      setLINE vc ((← LINE vc) + cnt)
      vc := vc + 1
  else
    -- Will have to clean up brute force eventually, so push the line data
    -- around as little as possible.
    setLINE vc ((← LINE vc) + cnt)
    setFLAGS vc ((← FLAGS vc) ||| VDIRT)
    while vc < ve do
      let i := (← LINE vc) + (← DEPTH vc)
      vc := vc + 1
      if i ≤ (← LINE vc) then
        break
      setLINE vc i
      setFLAGS vc ((← FLAGS vc) ||| VDIRT)
  vscrap

/-! ex_vadj.c:421 `vadjAL` — adjust data structure internally to account for
insertion of blank lines on the screen. -/
forward_impl vadjAL := fun p cnt => do
  let tlines ← vtube.get
  let wecho ← WECHO.get
  let mut from_ := p
  let mut to := cint32 (p + cnt)    -- `int`: wraps
  while to ≤ wecho do
    vtube_setrow to (tlrow tlines from_)
    from_ := from_ + 1
    to := to + 1
  to := p
  while from_ ≤ wecho do
    vtube_setrow to (tlrow tlines from_)
    vclrrow to
    from_ := from_ + 1
    to := to + 1
  -- Have to clear the echo area since its contents aren't necessarily
  -- consistent with the rest of the display.
  vclrech false

/-! ex_vadj.c:450 `vrollup` — roll the screen up logically and physically so
that line dl is the bottom line on the screen. -/
forward_impl vrollup := fun dl => do
  let dc ← destcol.get
  let wecho ← WECHO.get
  let wbot ← WBOT.get
  let cnt := dl - (if (← splitw.get) != 0 then wecho else wbot)
  if (← splitw.get) != 0 && ((← state.get) == VISUAL || (← state.get) == CRTOPEN) then
    holdupd.set 1
  vmoveitup cnt true
  vscroll cnt
  destline.set (dl - cnt)
  destcol.set dc

/-! ex_vadj.c:468 `vup1` -/
forward_impl vup1 := do
  vrollup ((← WBOT.get) + 1)

/-! ex_vadj.c:480 `vmoveitup` — scroll the screen up cnt lines physically.
If doclr is true, do a clear eol if the terminal has standout (to prevent it
from scrolling up).

`outcol % WCOLS` is C's truncating remainder (`Int.tmod`). -/
forward_impl vmoveitup := fun cnt0 doclr => do
  let mut cnt := cnt0
  if cnt == 0 then
    return
  if doclr && ((← SO.get).isSome || (← SE.get).isSome) then
    vclrech false
  if (← SF.get).isSome then
    destline.set (← WECHO.get)
    let col := Int.tmod (← outcol.get) (← WCOLS.get)
    destcol.set (if (← NONL.get) then 0 else col)
    fgoto
    while cnt > 0 do
      vputp (← SF.get) 0
      cnt := cnt - 1
    return
  destline.set ((← WECHO.get) + cnt)
  let col := Int.tmod (← outcol.get) (← WCOLS.get)
  destcol.set (if (← NONL.get) then 0 else col)
  fgoto
  if (← state.get) == ONEOPEN || (← state.get) == HARDOPEN then
    destline.set 0
    outline.set 0
    vclrrow 0

/-! ex_vadj.c:512 `vscroll` — scroll the screen up cnt lines logically. -/
forward_impl vscroll := fun cnt => do
  if cnt < 0 || cnt > (← TUBELINES.get) then
    error (b!"Internal error: vscroll")
  if cnt == 0 then
    return
  let tlines ← vtube.get
  let wecho ← WECHO.get
  let zero_ ← ZERO.get
  let mut to := zero_
  let mut from_ := zero_ + cnt
  while to ≤ wecho - cnt do
    vtube_setrow to (tlrow tlines from_)
    to := to + 1
    from_ := from_ + 1
  from_ := zero_
  while to ≤ wecho do
    vtube_setrow to (tlrow tlines from_)
    vclrrow to
    to := to + 1
    from_ := from_ + 1
  -- for (from = 0; from <= vcnt; from++) LINE(from) -= cnt;
  let n ← vcnt.get
  vlinfo.modify fun a => Id.run do
    let mut a := a
    let mut i : Int := 0
    while i ≤ n do
      a := a.modify i.toNat fun e => { e with vliny := cshort (e.vliny - cnt) }
      i := i + 1
    return a

/-- The bottom scan of `vscrap`: the first `j ≤ n` with `LINE(j) > WBOT ||
LINE(j) + DEPTH(j) - 1 > WBOT` (`LINE`/`DEPTH` of `Vi.G.Vis`, 0 outside the
table). -/
private partial def vscrapBottom (a : Array Vlinfo) (wbot n : Int) (j : Nat) : Option Nat :=
  if (j : Int) ≤ n then
    let e := a.getD j {}
    if e.vliny > wbot || e.vliny + e.vdepth - 1 > wbot then some j
    else vscrapBottom a wbot n (j + 1)
  else none

/-! ex_vadj.c:542 `vscrap` — discard logical lines due to physical wandering
off the screen.

UB-VADJ-1 (ex_vadj.c:577): when the scan for lines off the bottom stops at
`j == 0` (the first displayed line itself does not fit), `vcnt` becomes 0 and
`LASTLINE = LINE(vcnt-1) + DEPTH(vcnt-1)` reads `vlinfo[-1]`, i.e. the bytes
in front of the `malloc`ed table.  The port reads 0 for both fields
(`LINE(0)` becomes 0); every later user of the screen state with `vcnt == 0`
(`vredraw`, `vsync1`, `vopen`, `vrepaint`) overwrites `LINE(0)` before
reading it. -/
forward_impl vscrap := do
  if (← splitw.get) != 0 then
    return
  if (← vcnt.get) != 0 && (← WBOT.get) != (← WECHO.get) && (← LINE 0) < (← WTOP.get) &&
      (← LINE 0) ≥ (← ZERO.get) then
    WTOP.set (← LINE 0)
    WLINES.set ((← WBOT.get) - (← WTOP.get) + 1)
  let mut j : Int := 0
  while j < (← vcnt.get) do
    if (← LINE j) ≥ (← WTOP.get) then
      if j == 0 then
        break
      -- Discard the first j physical lines off the top.
      vcnt.modify (· - j)
      vcline.modify (· - j)
      let n ← vcnt.get
      let mut i : Int := 0
      while i ≤ n do
        vlcopy i (i + j)
        i := i + 1
      break
    j := j + 1
  -- Discard lines off the bottom.
  if (← vcnt.get) != 0 then
    -- (one scan of the table: nothing in this loop changes it, `vcnt` or
    -- `WBOT`)
    if let some jb := vscrapBottom (← vlinfo.get) (← WBOT.get) (← vcnt.get) 0 then
      vcnt.set (jb : Int)
    let k := (← vcnt.get) - 1
    setLASTLINE ((← LINE k) + (← DEPTH k))
  -- May have no lines!

/-! ex_vadj.c:593 `vrepaint` — repaint the screen, with cursor at curs, aftern
an arbitrary change.  Handle notification on large changes. -/
forward_impl vrepaint := fun curs => do
  wdot.set none
  -- In open want to notify first.
  discard <| noteit false
  vscrap

  -- Deal with a totally useless display.
  if (← vcnt.get) == 0 || (← vcline.get) < 0 || (← vcline.get) > (← vcnt.get) ||
      ((← holdupd.get) != 0 && (← state.get) != VISUAL) then
    let odol ← dol.get
    vcnt.set 0
    if (← holdupd.get) != 0 then
      if (← state.get) == VISUAL then
        discard <| peekkey
      else
        vup1
    holdupd.set 0
    if odol == (← zero.get) then
      fixzero
    vcontext (← dot.get) (ch '.')
    discard <| noteit true
    if !(← noteit true) && odol == (← zero.get) then
      -- CATCH error("No lines in buffer"); ENDCATCH
      vcatch.set true
      try
        (error (b!"No lines in buffer") : ViM Unit)
      catch
        | .vreset => pure ()
        | e => throw e
      vcatch.set false
      linebuf.set ByteArray.empty
      splitw.set 0
    vnline curs
    return

  -- Have some useful displayed text; refresh it.
  getDOT

  -- This is for boundary conditions in open mode.
  if ((← FLAGS 0) &&& VDIRT) != 0 then
    vsync (← WTOP.get)

  -- If the current line is after the last displayed line or the bottom of
  -- the screen, then special effort is needed to get it on the screen.  We
  -- first try a redraw at the last line on the screen, hoping it will fill
  -- in where @ lines are now.  If this doesn't work, then roll it onto the
  -- screen.
  if (← vcline.get) ≥ (← vcnt.get) || (← LINE (← vcline.get)) > (← WBOT.get) then
    let oldhold ← hold.get
    hold.modify (· ||| HOLDAT)
    vredraw (← LASTLINE)
    hold.set oldhold
    if (← vcline.get) ≥ (← vcnt.get) then
      let i := (← vcline.get) - (← vcnt.get) + 1
      dot.modify fun d => ((d : Int) - i).toNat
      vcline.modify (· - i)
      vroll i
    else
      vsyncCL
  else
    if (← vcline.get) > 0 then
      vsync (← LINE ((← vcline.get) - 1))
    else
      vsync (← WTOP.get)

  -- Notification on large change for visual has to be done last or we may
  -- lose the echo area with redisplay.
  discard <| noteit true

  -- Finally.  Move the cursor onto the current line.
  vnline curs

/-- The first loop of `vredraw` (ex_vadj.c:726-762, the lines that were
already partially displayed), as a recursive function instead of a `repeat`
over four mutable variables: same statements in the same order; the result
is `(l, tp, p)` when the loop ends (`anydl` is not used after it). -/
private partial def vredrawShown (temp : ByteArray) (oldhold : Int) (l tp p : Int) (anydl : Bool) :
    ViM (Int × Int × Int) := do
  pollsig
  unless l < (← vcnt.get) && (← Peekkey.get) != (← ATTN.get) do
    return (l, tp, p)
  if l == (← vcline.get) then
    strcLIN temp
  else
    getline (← lineAt tp)

  -- Delete junk between displayed lines.
  let mut anydl := anydl
  if (← LINE l) != (← LINE (l + 1)) && (← LINE l) != p then
    if !anydl && (← DB.get) && (← CD.get).isSome then
      hold.set oldhold
      vclrech false
      anydl := true
      hold.modify (· ||| HOLDECH)
      heldech.set false
    vdellin p ((← LINE l) - p) l

  -- If line image is not know to be up to date, then redisplay it; else
  -- just skip onward.
  setLINE l p
  if ((← FLAGS l) &&& VDIRT) != 0 then
    setDEPTH l (← vdepth)
    if l != (← vcline.get) && p + (← DEPTH l) - 1 > (← WBOT.get) then
      vscrap
      return (l, tp, p)
    setFLAGS l ((← FLAGS l) &&& ~~~VDIRT)
    discard <| vreopen p (lineno tp.toNat) l
    vredrawShown temp oldhold (l + 1) (tp + 1) ((← LINE l) + (← DEPTH l)) anydl
  else
    vredrawShown temp oldhold (l + 1) (tp + 1) (p + (← DEPTH l)) anydl

/-! ex_vadj.c:685 `vredraw` — fully cleanup the screen, leaving no @ lines
except at end when line after last won't completely fit.  The routine vsync
is more conservative and much less work on dumb terminals. -/
forward_impl vredraw := fun p0 => do
  let mut p := p0
  let oldhold ← hold.get
  if (← holdupd.get) != 0 then
    holdupd.set 3
    return
  if (← state.get) == HARDOPEN || (← splitw.get) != 0 then
    return
  if p < 0 then
    error (b!"Internal error: vredraw")

  -- Trim the ragged edges (lines which are off the screen but not yet
  -- logically discarded), save the current line, and search for first
  -- logical line affected by the redraw.
  vscrap
  let temp := lcpy (← linebuf.get) (← LBSIZE.get)
  scratchCopy temp   -- the LBSIZE scratch block (`scratchLb`)
  let mut l : Int := 0
  let mut tp : Int := ((← dot.get) : Int) - (← vcline.get)
  if (← vcnt.get) == 0 then
    setLINE 0 (← WTOP.get)
  while l < (← vcnt.get) && (← LINE l) < p do
    l := l + 1
    tp := tp + 1

  -- We hold off echo area clearing during the redraw in deference to a
  -- final clear of the echo area at the end if appropriate.
  heldech.set false
  hold.modify (· ||| HOLDECH)
  let (l', tp', p') ← vredrawShown temp oldhold l tp p false
  l := l'
  tp := tp'
  p := p'

  -- That takes care of lines which were already partially displayed.  Now
  -- try to fill the rest of the screen with text.
  if (← state.get) == VISUAL && p ≤ (← WBOT.get) then
    let ovcline ← vcline.get
    vcline.set l
    repeat
      pollsig
      unless tp ≤ ((← dol.get) : Int) && (← Peekkey.get) != (← ATTN.get) do
        break
      getline (← lineAt tp)
      if p + (← vdepth) - 1 > (← WBOT.get) then
        break
      vopen tp.toNat p
      p := p + (← DEPTH (← vcline.get))
      vcline.modify (· + 1)
      tp := tp + 1
    vcline.set ovcline

  -- Thats all the text we can get on.  Now rest of lines (if any) get
  -- either a ~ if they are past end of file, or an @ if the next line won't
  -- fit.
  repeat
    pollsig
    unless p ≤ (← WBOT.get) && (← Peekkey.get) != (← ATTN.get) do
      break
    vclrlin p tp.toNat
    p := p + 1
  strcLIN temp
  hold.set oldhold
  if (← heldech.get) then
    vclrech false

/-! ex_vadj.c:808 `vdellin` — do the real work in deleting cnt lines starting
at line p from the display.  First affected line is line l.

`FLAGS(l) |= VDIRT` with `l == -1` would write in front of the table in C;
the one caller that passes −1 (`vglitchup`) only does so with `DL` set and
`cnt > 0`, so that statement is not reached with it. -/
forward_impl vdellin := fun p cnt l => do
  if cnt == 0 then
    return
  if (← DL.get).isNone || cnt < 0 then
    -- Can't do it; just remember that line l is munged.
    setFLAGS l ((← FLAGS l) ||| VDIRT)
    return

  -- Send the deletes to the screen and then adjust logical and physical
  -- internal data structures.
  vgoto p 0
  if (← DL_PARM.get).isSome && (cnt > 1 || capEmpty (← DL.get)) then
    vputp (← tgoto (← DL_PARM.get) p cnt) ((← WECHO.get) - p)
  else if (← xCS.get).isSome && capEmpty (← DL.get) then
    -- vt100: fake DL by changing scrolling region
    vputp (← SC.get) 1                     -- Save since xCS homes stupid cursor
    vputp (← tgoto (← xCS.get) ((← TLINES.get) - 1) p) 1
    vputp (← tgoto (← CM.get) 0 ((← TLINES.get) - 1)) 1   -- Go to lower left corner
    let mut i : Int := 0
    while i < cnt do                       -- .. and scroll cnt times
      discard <| putch (ch '\n')           -- should check NL too
      i := i + 1
    vputp (← tgoto (← xCS.get) ((← TLINES.get) - 1) 0) 1   -- restore scrolling region
    vputp (← RC.get) 1                     -- put cursor back
  else
    let mut i : Int := 0
    while i < cnt do
      vputp (← DL.get) ((← WECHO.get) - p)
      i := i + 1
  vadjDL p cnt
  vcloseup l cnt

/-! ex_vadj.c:854 `vadjDL` — adjust internal physical screen image to account
for deleted lines. -/
forward_impl vadjDL := fun p cnt => do
  let tlines ← vtube.get
  let wecho ← WECHO.get
  let mut from_ := p + cnt
  let mut to := p
  while from_ ≤ wecho do
    vtube_setrow to (tlrow tlines from_)
    from_ := from_ + 1
    to := to + 1
  from_ := p
  while to ≤ wecho do
    vtube_setrow to (tlrow tlines from_)
    vclrrow to
    from_ := from_ + 1
    to := to + 1

/-! ex_vadj.c:884 `vsyncCL` — sync the screen, like redraw but more lazy and
willing to leave @ lines on the screen.  VsyncCL syncs starting at the
current line.  In any case, if the redraw option is set then all syncs map
to redraws as if vsync didn't exist. -/
forward_impl vsyncCL := do
  vsync (← LINE (← vcline.get))

/-! ex_vadj.c:891 `vsync` -/
forward_impl vsync := fun p => do
  if (← value REDRAW) != 0 then
    vredraw p
  else
    vsync1 p

/-! ex_vadj.c:905 `vsync1` — the guts of a sync.  Similar to redraw but just
less ambitous.  (`vp` always is `&vlinfo[l]`.) -/
forward_impl vsync1 := fun p0 => do
  let mut p := p0
  let oldhold ← hold.get
  if (← holdupd.get) != 0 then
    if (← holdupd.get) < 3 then
      holdupd.set 2
    return
  if (← state.get) == HARDOPEN || (← splitw.get) != 0 then
    return
  vscrap
  let temp := lcpy (← linebuf.get) (← LBSIZE.get)
  scratchCopy temp   -- the LBSIZE scratch block (`scratchLb`)
  if (← vcnt.get) == 0 then
    setLINE 0 (← WTOP.get)
  let mut l : Int := 0
  while l < (← vcnt.get) && (← LINE l) < p do
    l := l + 1
  heldech.set false
  hold.modify (· ||| HOLDECH)
  repeat
    pollsig
    unless p ≤ (← WBOT.get) && (← Peekkey.get) != (← ATTN.get) do
      break
    -- Want to put a line here if not in visual and first line or if there
    -- are lies left and this line starts before the current line, or if
    -- this line is piled under the next line (vreplace does this and we
    -- undo it).
    if (l == 0 && (← state.get) != VISUAL) ||
        (l < (← vcnt.get) && ((← LINE l) ≤ p || (← LINE l) == (← LINE (l + 1)))) then
      if l == 0 || (← LINE l) < p || ((← FLAGS l) &&& VDIRT) != 0 then
        if l == (← vcline.get) then
          strcLIN temp
        else
          getline (← lineAt (((← dot.get) : Int) + (l - (← vcline.get))))
        -- Be careful that a long line doesn't cause the screen to shoot up.
        if l != (← vcline.get) && ((← FLAGS l) &&& VDIRT) != 0 then
          setDEPTH l (← vdepth)
          setFLAGS l ((← FLAGS l) &&& ~~~VDIRT)
          if p + (← DEPTH l) - 1 > (← WBOT.get) then
            break
        discard <| vreopen p ((← lineDOT) + (l - (← vcline.get))) l
      p := (← LINE l) + (← DEPTH l)
      l := l + 1
    else
      -- A physical line between logical lines, so we settle for an @ at
      -- the beginning.
      vclrlin p (((← dot.get) : Int) + (l - (← vcline.get))).toNat
      p := p + 1
  strcLIN temp
  hold.set oldhold
  if (← heldech.get) then
    vclrech false

/-! ex_vadj.c:981 `vcloseup` — subtract (logically) cnt physical lines from
the displayed position of lines starting with line l. -/
forward_impl vcloseup := fun l cnt => do
  let n ← vcnt.get
  vlinfo.modify fun a => Id.run do
    let mut a := a
    let mut i := l + 1
    while i ≤ n do
      if i ≥ 0 then
        a := a.modify i.toNat fun e => { e with vliny := cshort (e.vliny - cnt) }
      i := i + 1
    return a

/-! ex_vadj.c:1004 `vreplace` — workhorse for rearranging line descriptors on
changes.  The idea here is that, starting with line l, cnt lines have been
replaced with newcnt lines.  All of these may be ridiculous, i.e. l may be
-1000, cnt 50 and newcnt 0, since we may be called from an undo after the
screen has moved a lot.  Thus we have to be careful.

Many boundary conditions here.  (`savenote` is only tested for zero: `Bool`;
the `goto skip` is the flag `skip`.) -/
forward_impl vreplace := fun l0 cnt0 newcnt0 => do
  let mut l := l0
  let mut cnt := cnt0
  let mut newcnt := newcnt0
  let mut savenote := false
  if l ≥ (← vcnt.get) then
    return
  if l < 0 then
    if l + cnt < 0 then
      -- Nothing on the screen is relevant.  Settle for redrawing from
      -- scratch (later).
      vcnt.set 0
      return
    -- Normalize l to top of screen; the add is really a subtract from cnt
    -- since l is negative.
    cnt := cnt + l
    l := 0
    -- Unseen lines were affect so notify (later).
    savenote := true

  -- These shouldn't happen but would cause great havoc.
  if cnt < 0 then
    cnt := 0
  if newcnt < 0 then
    newcnt := 0

  -- Surely worthy of note if more than report lines were changed.
  if cnt > (← value REPORT) || newcnt > (← value REPORT) then
    savenote := true

  -- Same number of lines affeted as on screen, and we can insert and delete
  -- lines.  Thus we just type over them, since otherwise we will push them
  -- slowly off the screen, a clear lose.
  if cnt == newcnt || ((← vcnt.get) - l == newcnt && (← AL.get).isSome && (← DL.get).isSome) then
    if cnt > 1 && l + cnt > (← vcnt.get) then
      savenote := true
    vdirty l newcnt
  else
    let mut skip := false
    -- Lines are going away, squish them out.
    if cnt > 0 then
      -- If non-displayed lines went away, always notify.
      if cnt > 1 && l + cnt > (← vcnt.get) then
        savenote := true
      if l + cnt ≥ (← vcnt.get) then
        cnt := (← vcnt.get) - l
      else
        let n ← vcnt.get
        let mut from_ := l + cnt
        let mut to := l
        while from_ ≤ n do
          vlcopy to from_
          to := to + 1
          from_ := from_ + 1
      vcnt.modify (· - cnt)
    -- Open up space for new lines appearing.  All new lines are piled in
    -- the same place, and will be unpiled by vredraw/vsync, which inserts
    -- lines in front as it unpiles.
    if newcnt > 0 then
      -- Newlines are appearing which may not show, so notify (this is only
      -- approximately correct when long lines are present).
      if newcnt > 1 && l + newcnt > (← vcnt.get) + 1 then
        savenote := true

      -- If there will be more lines than fit, then just throw way the rest
      -- of the stuff on the screen.
      if l + newcnt > (← WBOT.get) && (← AL.get).isSome && (← DL.get).isSome then
        vcnt.set l
        skip := true
      if !skip then
        let mut from_ ← vcnt.get
        let mut to := (← vcnt.get) + newcnt
        let i := (← TUBELINES.get) - to
        if i < 0 then
          from_ := from_ + i
          to := to + i
        vcnt.set to
        while from_ ≥ l do
          vlcopy to from_
          from_ := from_ - 1
          to := to - 1
        from_ := to + 1
        to := l
        while to < l + newcnt && to ≤ (← WBOT.get) + 1 do
          setLINE to (← LINE from_)
          setDEPTH to 0
          setFLAGS to VDIRT
          to := to + 1
  -- skip:
  if (← Pline.get) == .numbline && cnt != newcnt then
    -- When lines positions are shifted, the numbers will be wrong.
    vdirty l (← WECHO.get)
  if !savenote then
    notecnt.set 0

/-! ex_vadj.c:1143 `sethard` — start harcopy open.  Print an image of the
line to the left of the cursor under the full print of the line and position
the cursor.  If we are in a scroll ^D within hardcopy open then all this is
suppressed. -/
forward_impl sethard := do
  if (← state.get) == VISUAL then
    return
  rubble.set false
  state.set HARDOPEN
  if ((← hold.get) &&& HOLDROL) != 0 then
    return
  vup1
  setLINE 0 (← WBOT.get)
  if (← Pline.get) == .numbline then
    vgoto (← WBOT.get) 0
    discard <| ex_printf (b!"%6d  ") #[.int (← lineDOT)]

/-! ex_vadj.c:1164 `vdirty` — mark the lines starting at base for i lines as
dirty so that they will be checked for correct display at next sync/redraw. -/
forward_impl vdirty := fun base i0 => do
  let n ← vcnt.get
  vlinfo.modify fun a => Id.run do
    let mut a := a
    let mut i := i0
    let mut l := base
    while l < n do
      i := i - 1
      if i < 0 then
        break
      if l ≥ 0 then
        a := a.modify l.toNat fun e => { e with vflags := e.vflags ||| VDIRT }
      l := l + 1
    return a

end Vi
