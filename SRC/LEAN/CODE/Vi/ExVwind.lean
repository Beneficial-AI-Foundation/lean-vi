/-
Port of `ex_vwind.c` (reference: `oracle/resolved/ex_vwind.c`).

Routines to adjust the window, showing specified lines in certain positions
on the screen, and scrolling in both directions.  Code here is very dependent
on mode (open versus visual).

Representation notes
* `line *` values are `Nat` indices into the line table; the reference's
  pointer arithmetic with (possibly negative) `int` counts is done in `Int`
  and converted back (`ladd`).
* The loops over buffer lines (`vback`, `vfit`, `vroll`, `vrollR`) contain the
  `pollsig` poll point of PORTING.md §5 (once per iteration); `vroll` and
  `vrollR` test `Peekkey != ATTN`, which the interrupt handler sets.
-/
import CODE.Vi.Basic
import CODE.Vi.Sys
import CODE.Vi.CStr
import CODE.Vi.G
import CODE.Vi.H.ExPut
import CODE.Vi.H.ExSubr
import CODE.Vi.H.ExTemp
import CODE.Vi.H.ExVadj
import CODE.Vi.H.ExVget
import CODE.Vi.H.ExVmain
import CODE.Vi.H.ExVops
import CODE.Vi.H.ExVops2
import CODE.Vi.H.ExVput
import CODE.Vi.H.ExVwind

namespace Vi

/-- `addr + k` on a `line *` (line-table index) with a C `int` offset. -/
@[inline] private def ladd (addr : Nat) (k : Int) : Nat :=
  (Int.ofNat addr + k).toNat

/-- `*addr` — the `line` stored at line-table index `addr`. -/
@[inline] private def lineAt (addr : Nat) : ViM Nat :=
  lineDeref addr

/-! ex_vwind.c:99 `vmoveto` — move in a nonlocal way to line `addr`.  If it
isn't on screen put it in specified context.  New position for cursor is
`curs`.  Like most routines here, we `vsave()`. -/
forward_impl vmoveto := fun addr curs context => do
  markit addr
  vsave
  vjumpto addr curs context

/-! ex_vwind.c:112 `vjumpto` — like `vmoveto`, but doesn't mark previous
context or save `linebuf` as current line. -/
forward_impl vjumpto := fun addr curs context => do
  discard <| noteit false
  if context != 0 then
    vcontext addr context
  else
    vshow addr none
  discard <| noteit true
  vnline curs

/-! ex_vwind.c:128 `vupdown` — go up or down `cnt` (negative is up) to new
position `curs`. -/
forward_impl vupdown := fun cnt curs => do
  if cnt > 0 then
    vdown cnt 0 false
  else
    if cnt < 0 then
      vup (-cnt) 0 false
  if (← vcnt.get) == 0 then
    vrepaint curs
  else
    vnline curs

/-! ex_vwind.c:148 `vup` — go up `cnt` lines, afterwards preferring to be
`ind` logical lines from the top of the screen.  If `scroll`, then we MUST
use a scroll.  Otherwise clear and redraw if motion is far. -/
forward_impl vup := fun cnt0 ind0 scroll => do
  let mut cnt := cnt0
  let mut ind := ind0

  if (← dot.get) == (← one.get) then
    beep
    return
  vsave
  let i := (← lineDOT) - 1
  if cnt > i then
    ind := ind - (cnt - i)
    if ind < 0 then
      ind := 0
    cnt := i
  if !scroll && cnt ≤ (← vcline.get) then
    vshow (ladd (← dot.get) (-cnt)) none
    return
  /- `cnt -= vcline, dot -= vcline, vcline = 0;` — `d` is the C value of
     `dot` (kept in `Int`: the expressions below add to it again). -/
  let vcl ← vcline.get
  cnt := cint32 (cnt - vcl)
  let d : Int := Int.ofNat (← dot.get) - vcl
  dot.set d.toNat
  vcline.set 0
  /- `goto contxt` / `goto okr` -/
  let mut contxt := false
  let mut okr := false
  if ((← hold.get) &&& HOLDWIG) != 0 then
    contxt := true
  else
    let noALSR := (← AL.get).isNone && (← SR.get).isNone
    if (← state.get) == VISUAL && noALSR && cnt ≤ (← WTOP.get) - (← ZERO.get) then
      if (← vfit (d - cnt).toNat cnt) ≤ (← WTOP.get) - (← ZERO.get) then
        okr := true
    if !okr then
      let tot := (← WECHO.get) - (← ZERO.get)
      let mut far := (← state.get) != VISUAL || noALSR
      if !far && !scroll then
        if cnt > tot then
          far := true
        else
          if (← vfit (d - cnt).toNat cnt) > tot.tdiv 3 + 1 then
            far := true
      if far then
        if ind > (← basWLINES.get).tdiv 2 then
          ind := (← basWLINES.get).tdiv 3
        contxt := true
  if contxt then
    -- `vcontext` starts with `getline(*addr)`: an address below the line
    -- table faults there (D-008 class 1, see `lineDeref`).
    if d + ind - cnt < 0 then
      Sys.crash
    vcontext (d + ind - cnt).toNat 46
    return
  vrollR cnt
  if scroll then
    /- `vcline += ind, dot += ind; if (vcline >= vcnt) dot -= vcline - vcnt + 1,
       vcline = vcnt - 1;` — in `Int`, the intermediate `dot` may lie outside
       the line table. -/
    let mut vcl := (← vcline.get) + ind
    let mut d : Int := Int.ofNat (← dot.get) + ind
    let vc ← vcnt.get
    if vcl ≥ vc then
      d := d - (vcl - vc + 1)
      vcl := vc - 1
    vcline.set vcl
    dot.set d.toNat
    getDOT

/-! ex_vwind.c:196 `vdown` — like `vup`, but scrolling down. -/
forward_impl vdown := fun cnt0 ind0 scroll => do
  let mut cnt := cnt0
  let mut ind := ind0

  if (← dot.get) == (← dol.get) then
    beep
    return
  vsave
  let mut i : Int := (← dol.get) - Int.ofNat (← dot.get)
  if cnt > i then
    ind := ind - (cnt - i)
    if ind < 0 then
      ind := 0
    cnt := i
  i := (← vcnt.get) - (← vcline.get) - 1
  if !scroll && cnt ≤ i then
    vshow (ladd (← dot.get) cnt) none
    return
  /- `cnt -= i, dot += i, vcline += i;` — `d` is the C value of `dot`. -/
  cnt := cint32 (cnt - i)
  let d : Int := Int.ofNat (← dot.get) + i
  dot.set d.toNat
  vcline.modify (· + i)
  /- `goto dcontxt` -/
  let mut dcontxt := false
  if ((← hold.get) &&& HOLDWIG) != 0 then
    dcontxt := true
  else
    if !scroll then
      let tot := (← WECHO.get) - (← ZERO.get)
      if (← state.get) != VISUAL || cint32 (cnt - tot) > 0 then
        dcontxt := true
      else
        if (← vfit d.toNat cnt) > tot.tdiv 3 + 1 then
          dcontxt := true
  if dcontxt then
    vcontext (d + cnt).toNat 46
    return
  if cnt > 0 then
    vroll cnt
  if (← state.get) == VISUAL && scroll then
    /- `vcline -= ind, dot -= ind; if (vcline < 0) dot -= vcline, vcline = 0;`
       — in `Int`: `dot - ind` may lie below `zero` before it is corrected. -/
    let mut vcl := (← vcline.get) - ind
    let mut d : Int := Int.ofNat (← dot.get) - ind
    if vcl < 0 then
      d := d - vcl
      vcl := 0
    vcline.set vcl
    dot.set d.toNat
    getDOT

/-! ex_vwind.c:244 `vcontext` — show line `addr` in context `where` on the
screen.  Work here is in determining new top line implied by this placement
of line `addr`, since we always draw from the top. -/
forward_impl vcontext := fun addr0 where_ => do
  let mut addr := addr0
  let mut top := addr0

  getline (← lineAt addr)
  if (← state.get) != VISUAL then
    top := addr
  else
    if where_ == 94 || where_ == 45 then
      if where_ == 94 then
        let d ← vdepth
        addr ← vback addr ((← basWLINES.get) - d)
        getline (← lineAt addr)
        /- fall into ... -/
      let d ← vdepth
      top ← vback addr ((← basWLINES.get) - d)
      getline (← lineAt addr)
    else
      if where_ == 46 then
        let d ← vdepth
        top ← vback addr ((← basWLINES.get).tdiv 2 - d)
        getline (← lineAt addr)
      else
        top := addr
  if (← state.get) == ONEOPEN && (← LINE 0) == (← WBOT.get) then
    vup1
  vcnt.set 0
  vcline.set 0
  vclean
  if (← state.get) == CRTOPEN then
    vup1
  vshow addr (some top)

/-! ex_vwind.c:287 `vclean` — get a clean line.  If we are in a hard open we
may be able to reuse the line we are on if it is blank.  This is a real
win. -/
forward_impl vclean := do
  if (← state.get) != VISUAL && (← state.get) != CRTOPEN then
    destcol.set 0
    if !(← ateopr) then
      vup1
    vcnt.set 0

/-! ex_vwind.c:305 `vshow` — show line `addr` with the specified top line on
the screen.  Top may be 0; in this case have `vcontext` compute the top (and
call us recursively).  Eventually, we clear the screen (or its open mode
equivalent) and redraw. -/
forward_impl vshow := fun addr top => do
  let cnt : Int := Int.ofNat addr - Int.ofNat (← dot.get)
  let i := (← vcline.get) + cnt

  if (← state.get) != HARDOPEN && (← state.get) != ONEOPEN && i ≥ 0 && i < (← vcnt.get) then
    dot.set addr
    getDOT
    vcline.set i
    return
  if (← state.get) != VISUAL then
    dot.set addr
    vopen (← dot.get) (← WBOT.get)
    return
  match top with
  | none =>
    vcontext addr 46
    return
  | some top =>
    dot.set top
    let oldhold ← hold.get
    hold.modify (· ||| HOLDAT)
    vclear
    vreset false
    vredraw (← WTOP.get)
    /- error if vcline >= vcnt ! -/
    vcline.set (Int.ofNat addr - Int.ofNat top)
    dot.set addr
    getDOT
    hold.set oldhold
    vsync (← LASTLINE)

/-! ex_vwind.c:347 `vreset` — reset the state.  If `inecho` then leave us at
the beginning of the echo area; we are called this way in the middle of a
`:e` escape from visual, e.g. -/
forward_impl vreset := fun inecho => do
  vcnt.set 0
  vcline.set 0
  WTOP.set (← basWTOP.get)
  WLINES.set (← basWLINES.get)
  if inecho then
    splitw.set 1
    vgoto (← WECHO.get) 0

/-! ex_vwind.c:362 `vback` — starting from which line preceding `tp` uses
almost (but not more than) `cnt` physical lines? -/
forward_impl vback := fun tp0 cnt0 => do
  let mut tp := tp0
  let mut cnt := cnt0

  if cnt > 0 then
    repeat
      if !(tp > (← one.get)) then
        break
      getline (← lineAt (tp - 1))
      let d ← vdepth
      if d > cnt then
        break
      cnt := cnt - d
      pollsig
      tp := tp - 1
  return tp

/-! ex_vwind.c:381 `vfit` — how much scrolling will it take to roll `cnt`
lines starting at `tp`? -/
forward_impl vfit := fun tp cnt0 => do
  let mut cnt := cnt0
  let mut j : Int := 0

  while cnt > 0 do
    cnt := cnt - 1
    getline (← lineAt (ladd tp cnt))
    j := j + (← vdepth)
    pollsig
  if tp > (← dot.get) then
    j := j - ((← WBOT.get) - (← LASTLINE))
  return j

/-! ex_vwind.c:400 `vroll` — roll `cnt` lines onto the screen. -/
forward_impl vroll := fun cnt0 => do
  let mut cnt := cnt0
  let oldhold ← hold.get

  if (← state.get) != VISUAL then
    hold.modify (· ||| (HOLDAT ||| HOLDROL))
  if (← WBOT.get) == (← WECHO.get) then
    vcnt.set 0
    if (← state.get) == ONEOPEN then
      vup1
  repeat
    if !(cnt > 0 && (← Peekkey.get) != (← ATTN.get)) then
      break
    dot.modify (· + 1)
    vcline.modify (· + 1)
    vopen (← dot.get) (← LASTLINE)
    vscrap
    pollsig
    cnt := cnt - 1
  hold.set oldhold
  if (← state.get) == HARDOPEN then
    sethard
  vsyncCL

/-! ex_vwind.c:430 `vrollR` — roll backwards (scroll up). -/
forward_impl vrollR := fun cnt0 => do
  let mut cnt := cnt0
  let oldhold ← hold.get

  if (← WBOT.get) == (← WECHO.get) then
    vcnt.set 0
  heldech.set false
  hold.modify (· ||| (HOLDAT ||| HOLDECH))
  repeat
    if !(cnt > 0 && (← Peekkey.get) != (← ATTN.get)) then
      break
    -- `dot--` below `zero` (a wrapped count, GENREG.CNT.V.CTRLU.MAX): the
    -- pointer leaves the line table and `vopen`'s `getline(*dot)` faults;
    -- `vrollR` runs only in visual mode, where `vopen` has no output before
    -- that read (D-008 class 1).
    if (← dot.get) == 0 then
      Sys.crash
    dot.modify (· - 1)
    vopen (← dot.get) (← WTOP.get)
    vscrap
    pollsig
    cnt := cnt - 1
  hold.set oldhold
  if (← heldech.get) then
    vclrech false
  vsync (← LINE ((← vcnt.get) - 1))

/-! ex_vwind.c:463 `vcookit` — go into cooked mode (allow interrupts) during
a scroll if we are at less than 1200 baud and not a 'vi' command, or if we
are in a 'vi' command and the scroll is more than 2 full screens.

BUG: An interrupt during a scroll in this way dumps to command mode. -/
forward_impl vcookit := fun cnt => do
  return cnt > 1 && (((← ospeed.get) < B1200 && (← initev.get).isNone) ||
    cnt > (← TLINES.get) * 2)

/-! ex_vwind.c:473 `vdepth` — determine displayed depth of current line. -/
forward_impl vdepth := do
  let col ← column none
  let lst : Int := if (← Putchar.get) == PutcharTag.listchar then 1 else 0
  let inN : Int := if (← IN.get) then 1 else 0
  let d := (col + (← WCOLS.get) - 1 + lst + inN).tdiv (← WCOLS.get)
  return if d == 0 then 1 else d

/-! ex_vwind.c:489 `vnline` — move onto a new line, with cursor at position
`curs`. -/
forward_impl vnline := fun curs => do
  match curs with
  | some c => wcursor.set (some c)
  | none =>
    if (← vmoving.get) then
      wcursor.set (some (Int.ofNat (← vfindcol (← vmovcol.get))))
    else
      wcursor.set (some (Int.ofNat (← vskipwh (← linebuf.get) 0)))
  cursor.set (some 0)
  vmove 0

end Vi
