/-
Port of `ex_vput.c` (reference: `oracle/resolved/ex_vput.c`).

Deal with the screen, clearing, cursor positioning, putting characters into
the screen image, and deleting characters.  Really hard stuff here is
utilizing insert character operations on intelligent terminals which differs
widely from terminal to terminal.

Representation notes
* A `cell *` into the screen image is a flat index into `vtube0`.  Inside this
  module such pointers are `Int`s (the reference forms `tp[-1]`, `*--tp`, and
  `vtube0 + inscol` with a column that is computed from cursor arithmetic);
  reads outside the store yield 0 and writes outside the store are ignored
  (`cellGet`/`cellSet`).  Because rows are shuffled by permuting `vtube`, a
  flat index stays valid across scrolls exactly like the C pointer does.
* A null row pointer (`vtube[l] == 0`, lines outside `ZERO … WECHO`) is
  represented by the index `NULLROW`, far behind the store, so that the cells
  "behind" it read as 0 and swallow writes (the reference would fault).
* Cells are only ever updated in place (`vtube0.modify`); the image is never
  held in a local across an update.
* The tracing helpers `tfixnl`, `tvliny`, `tracec` (ex_vput.c:1570-1617) are
  not compiled in the frozen build (`TRACE` is undefined).
-/
import CODE.Vi.Basic
import CODE.Vi.Sys
import CODE.Vi.CStr
import CODE.Vi.G
import CODE.Vi.H.ExCmds2
import CODE.Vi.H.ExCmdsub
import CODE.Vi.H.ExPut
import CODE.Vi.H.ExSubr
import CODE.Vi.H.ExVadj
import CODE.Vi.H.ExVops2
import CODE.Vi.H.ExVput
import CODE.Vi.H.ExVwind

namespace Vi

/-! ### Cell pointer helpers (no C counterpart) -/

/-- Stand-in for the null row pointer: an index far behind the store. -/
private def NULLROW : Int := 0x1000000000000000

/-- `*(vtube0 + i)` (read); 0 outside the store. -/
@[inline] private def cellGet (i : Int) : ViM Int := do
  if i < 0 then
    return 0
  vtube0_get i.toNat

/-- `*(vtube0 + i) = c`, in place; ignored outside the store. -/
@[inline] private def cellSet (i : Int) (c : Int) : ViM Unit := do
  if i ≥ 0 then
    vtube0_set i.toNat c

/-- `vtube[l]` as a flat index (`NULLROW` for a null row). -/
@[inline] private def rowptr (l : Int) : ViM Int := do
  match ← vtube_row l with
  | some b => return Int.ofNat b
  | none => return NULLROW

/-- Pure read of a cell of a snapshot of the image; 0 outside the store. -/
@[inline] private def aget (a : Array Int) (i : Int) : Int :=
  if i < 0 then 0 else a.getD i.toNat 0

/-- Pure in-place write of a cell; ignored outside the store. -/
@[inline] private def aset (a : Array Int) (i : Int) (v : Int) : Array Int :=
  if i < 0 then a else a.setIfInBounds i.toNat v

/-- `~MULTICOL`. -/
@[inline] private def NOMULTICOL : Int := ~~~MULTICOL

/-! ex_vput.c:93 `vclear` — clear the physical screen and, in open/visual,
the screen image. -/
forward_impl vclear := do
  tputs (← CL.get) (← TLINES.get) .putch
  destcol.set 0
  outcol.set 0
  destline.set 0
  outline.set 0
  if (← inopen.get) != 0 then
    vclrcell 0 ((← WCOLS.get) * ((← WECHO.get) - (← ZERO.get) + 1))

/-! ex_vput.c:113 `vclrcell` — clear memory: zero `i` cells from flat index
`cp` (one in-place pass). -/
forward_impl vclrcell := fun cp i => do
  if i > 0 then
    let n := i.toNat
    vtube0.modify fun a => Id.run do
      let mut a := a
      let e := min (cp + n) a.size
      for k in [cp:e] do
        a := a.setIfInBounds k 0
      return a

/-! ex_vput.c:125 `vclrlin` — clear a physical display line, high level. -/
forward_impl vclrlin := fun l tp => do
  vigoto l 0
  if ((← hold.get) &&& HOLDAT) == 0 then
    let past := tp > (← dol.get)
    let upper := (← UPPERCASE.get) || (← xHZ.get)
    let c : Int := if past then (if upper then 94 else 126) else 64
    discard <| putchar c
  if (← state.get) == HARDOPEN then
    sethard
  vclreol

/-! ex_vput.c:144 `vclreol` — clear to the end of the current physical
line. -/
forward_impl vclreol := do
  if (← destcol.get) == (← WCOLS.get) then
    return
  let dc ← destcol.get
  let wc ← WCOLS.get
  destline.modify (· + dc.tdiv wc)
  destcol.set (dc.tmod wc)
  if (← destline.get) < 0 || (← destline.get) > (← WECHO.get) then
    error (b!"Internal error: vclreol")
  let mut i := (← WCOLS.get) - (← destcol.get)
  let mut tp := (← rowptr (← destline.get)) + (← destcol.get)
  let ce ← CE.get
  if ce.isSome then
    let mut need := false
    if (← IN.get) && (← cellGet tp) != 0 then
      need := true
    else
      need := !(← ateopr)
    if need then
      vcsync
      vputp ce 1
    vclrcell tp.toNat i
    return
  if (← cellGet tp) == 0 then
    return
  let quote ← QUOTE.get
  let mask := quote ||| (← TRIM.get) ||| MULTICOL
  repeat
    if !(i > 0) then
      break
    let j := (← cellGet tp) &&& mask
    if j == 0 then
      break
    if j != 32 && (j &&& quote) == 0 then
      destcol.set ((← WCOLS.get) - i)
      discard <| vputchar 32
    i := i - 1
    cellSet tp 0
    tp := tp + 1

/-! ex_vput.c:185 `vclrech` — clear the echo line.  If `didphys` then it has
been cleared physically (as a side effect of a clear to end of display, e.g.)
so just do it logically.  If work here is being held off, just remember, in
`heldech`, if work needs to be done, don't do anything. -/
forward_impl vclrech := fun didphys0 => do
  let mut didphys := didphys0
  if (← Peekkey.get) == (← ATTN.get) then
    return
  if ((← hold.get) &&& HOLDECH) != 0 then
    heldech.set (!didphys)
    return
  let cd ← CD.get
  let ce ← CE.get
  if !didphys && (cd.isSome || ce.isSome) then
    splitw.modify (· + 1)
    /-
     - If display is retained below, then MUST use CD or CE
     - since we don't really know whats out there.
     - Vigoto might decide (incorrectly) to do nothing.
     -/
    if (← DB.get) then
      vgoto (← WECHO.get) 0
      vputp (if cd.isSome then cd else ce) 1
    else
      if (← XT.get) then
        /-
         - This code basically handles the t1061 where positioning at (0, 0)
         - won't work because the terminal won't let you put the cursor on
         - it's magic cookie.
         -/
        vgoto (← WECHO.get) 0
        vputp (← DL.get) 1
      else
        vigoto (← WECHO.get) 0
        vclreol
    splitw.set 0
    didphys := true
  if didphys && !(← vtube.get).isEmpty then
    -- D-008 class 1 (REF-UB-RV09-1, compat/discrepancies): after an open/visual entry that failed
    -- between setwind and vok, vtube[WECHO] is still the uninitialised
    -- pointer of the fresh table; the shell escape's vclrech(1) then writes
    -- WCOLS cells through it and the reference dies from SIGSEGV.
    -- lean-vi 1.0.6 (D-082): a row that is not laid out yet is null and not cleared.
    if (← vtube_row (← WECHO.get)).isSome then
      vclrcell (← rowptr (← WECHO.get)).toNat (← WCOLS.get)
  heldech.set false

/-! ex_vput.c:237 `fixech` — fix the echo area for use, setting the state
variable `splitw` so we wont rollup when we move the cursor there. -/
forward_impl fixech := do
  splitw.modify (· + 1)
  if (← state.get) != VISUAL && (← state.get) != CRTOPEN then
    vclean
    vcnt.set 0
  vgoto (← WECHO.get) 0
  flusho

/-! ex_vput.c:252 `vcursbef` — put the cursor "before" `cp`. -/
forward_impl vcursbef := fun cp => do
  if cp ≤ 0 then
    vgotoCL ((← value NUMBER) * 8)
  else
    vgotoCL ((← column (some (cp - 1))) - 1)

/-! ex_vput.c:265 `vcursat` — put the cursor "at" `cp`.

`skipleft(linebuf, cp)` reads `cp[0]` (and `cp[-1]` only if `cp > linebuf`);
for `cp < linebuf` in a multibyte locale the reference reads the byte in
front of the buffer (undefined) — the port takes that byte as not having the
0200 bit, i.e. the macro yields −1. -/
forward_impl vcursat := fun cp => do
  if cp ≤ 0 && cget (← linebuf.get) 0 == 0 then
    vgotoCL ((← value NUMBER) * 8)
  else
    let mut sl : Int := -1
    if cp ≥ 0 then
      sl ← skipleft (← linebuf.get) 0 cp.toNat
    vgotoCL (← column (some (cp + sl)))

/-! ex_vput.c:278 `vcursaft` — put the cursor "after" `cp`. -/
forward_impl vcursaft := fun cp => do
  vgotoCL (← column (some cp))

/-- ex_vput.c:300 `vsetcurs` on a nullable pointer (`vfixcurs` passes the
global `cursor`, which may be the null pointer: `column(NOSTR)`). -/
private def vsetcurs1 (nc : Option Int) : ViM Unit := do
  let mut col ← column nc
  if cget (← linebuf.get) 0 != 0 then
    col := col - 1
  vgotoCL col
  cursor.set (← vcolbp.get)

/-! ex_vput.c:289 `vfixcurs` — fix the cursor to be positioned in the correct
place to accept a command. -/
forward_impl vfixcurs := do
  vsetcurs1 (← cursor.get)

/-! ex_vput.c:300 `vsetcurs` — compute the column position implied by the
cursor at `nc`, and move the cursor there. -/
forward_impl vsetcurs := fun nc => do
  vsetcurs1 (some nc)

/-! ex_vput.c:315 `vigoto` — move the cursor invisibly, i.e. only remember to
do it. -/
forward_impl vigoto := fun y x => do
  destline.set y
  destcol.set x

/-! ex_vput.c:327 `vcsync` — move the cursor to the position implied by any
previous `vigoto` (or low level hacking with `destcol`/`destline` as in
`readecho`). -/
forward_impl vcsync := do
  vgoto (← destline.get) (← destcol.get)

/-! ex_vput.c:337 `vgotoCL` — goto column `x` of the current line. -/
forward_impl vgotoCL := fun x => do
  if (← splitw.get) != 0 then
    vgoto (← WECHO.get) x
  else
    vgoto (← LINE (← vcline.get)) x

/-! ex_vput.c:350 `vigotoCL` — invisible goto column `x` of current line. -/
forward_impl vigotoCL := fun x => do
  if (← splitw.get) != 0 then
    vigoto (← WECHO.get) x
  else
    vigoto (← LINE (← vcline.get)) x

/-! ex_vput.c:363 `vgoto` — move cursor to line `y`, column `x`, handling
wraparound and scrolling. -/
forward_impl vgoto := fun y0 x0 => do
  let mut y := y0
  let mut x := x0
  /- Fold the possibly too large value of x. -/
  if x ≥ (← WCOLS.get) then
    let wc ← WCOLS.get
    y := y + x.tdiv wc
    x := x.tmod wc

  if y ≥ 0 && y ≤ (← WLINES.get) && (← mb_cur_max.get) > 1 && !(← insmode.get) then
    let m := MULTICOL ||| (← TRIM.get)
    let base ← rowptr y
    repeat
      if !(x > 0) then
        break
      if ((← cellGet (base + x)) &&& m) != MULTICOL then
        break
      let b ← cellGet (base + x - 1)
      if (b &&& MULTICOL) == 0 then
        break
      if (b &&& m) == MULTICOL then
        break
      x := x - 1

  if y < 0 then
    error (b!"Internal error: vgoto")
  if (← outcol.get) ≥ (← WCOLS.get) then
    if (← AM.get) then
      let oc ← outcol.get
      let wc ← WCOLS.get
      outline.modify (· + oc.tdiv wc)
      outcol.set (oc.tmod wc)
    else
      outcol.set ((← WCOLS.get) - 1)

  /-
   - In a hardcopy or glass crt open, print the stuff
   - implied by a motion, or backspace.
   -/
  if (← state.get) == HARDOPEN || (← state.get) == ONEOPEN then
    if y != (← outline.get) then
      error (b!"Line too long for open")
    let oc ← outcol.get
    if x + 1 < oc - x || (oc > x && !(← BS.get)) then
      destcol.set 0
      fgoto
    let trim ← TRIM.get
    let mut tp := (← rowptr (← WBOT.get)) + (← outcol.get)
    repeat
      let oc ← outcol.get
      if oc == x then
        break
      if oc < x then
        if (← cellGet tp) == 0 then
          cellSet tp 32
        let c := (← cellGet tp) &&& trim
        tp := tp + 1
        let plain := !(← OS.get) || (← EO.get)
        discard <| vputc (if c != 0 && plain then c else 32)
        outcol.modify (· + 1)
      else
        match ← BC.get with
        | some bc => vputp (some bc) 0
        | none => discard <| vputc 8
        outcol.modify (· - 1)
    destcol.set x
    outcol.set x
    destline.set (← outline.get)
    return

  /- If the destination position implies a scroll, do it. -/
  destline.set y
  if (← destline.get) > (← WBOT.get) &&
      ((← splitw.get) == 0 || (← destline.get) > (← WECHO.get)) then
    endim
    vrollup (← destline.get)

  /-
   - If there really is a motion involved, do it.
   - The check here is an optimization based on profiling.
   -/
  destcol.set x
  if ((← destline.get) - (← outline.get)) * (← WCOLS.get) != (← destcol.get) - (← outcol.get) then
    if !(← MI.get) then
      endim
    fgoto

/-
This is the hardest code in the editor, and deals with insert modes on
different kinds of intelligent terminals.  The complexity is due to the cross
product of three factors:

  1. Lines may display as more than one segment on the screen.
  2. There are 2 kinds of intelligent terminal insert modes.
  3. Tabs squash when you insert characters in front of them, in a way in
     which current intelligent terminals don't handle.

The two kinds of terminals are typified by the DM2500 or HP2645 for one and
the CONCEPT-100 or the FOX for the other.

The first (HP2645) kind has an insert mode where the characters fall off the
end of the line and the screen is shifted rigidly no matter how the display
came about.

The second (CONCEPT-100) kind comes from terminals which are designed for
forms editing and which distinguish between blanks and "spaces" on the
screen, spaces being like blank, but never having had and data typed into
that screen position (since, e.g. a clear operation like clear screen).  On
these terminals, when you insert a character, the characters from where you
are to the end of the screen shift over till a "space" is found, and the null
character there gets eaten up.

The code here considers the line as consisting of several parts the first
part is the "doomed" part, i.e. a part of the line which is being typed over.
Next comes some text up to the first following tab.  The tab is the next
segment of the line, and finally text after the tab.

We have to consider each of these segments and the effect of the insertion of
a character on them.  On terminals like HP2645's we must simulate a
multi-line insert mode using the primitive one line insert mode.  If we are
inserting in front of a tab, we have to either delete characters from the tab
or insert white space (when the tab reaches a new spot where it gets larger)
before we insert the new character.

On a terminal like a CONCEPT our strategy is to make all blanks be displayed,
while trying to keep the screen having "spaces" for portions of tabs.  In
this way the terminal hardward does some of the hacking for compression of
tabs, although this tends to disappear as you work on the line and spaces
change into blanks.

There are a number of boundary conditions (like typing just before the first
following tab) where we can avoid a lot of work.  Most of them have to be
dealt with explicitly because performance is much, much worse if we don't.

A final thing which is hacked here is two flavors of insert mode.  Datamedia's
do this by an insert mode which you enter and leave and by having normal
motion character operate differently in this mode, notably by having a
newline insert a line on the screen in this mode.  This generally means it is
unsafe to move around the screen ignoring the fact that we are in this mode.
This is possible on some terminals, and wins big (e.g. HP), so we encode this
as a "can move in insert capability" mi, and terminals which have it can do
insert mode with much less work when tabs are present following the cursor on
the current line.
-/

/-! ex_vput.c:514 `vgotab` — routine to expand a tab, calling the normal
`Outchar` routine to put out each implied character.  Note that we call
outchar with a `QUOTE`.  We use `QUOTE` internally to represent a position
which is part of the expansion of a tab.

(`do … while (--i)`: the reference relies on `tabcol` returning a column
right of `destcol`.) -/
forward_impl vgotab := do
  let dc ← destcol.get
  let mut i := (← tabcol dc (← value TABSTOP)) - dc
  repeat
    discard <| outchar (← QUOTE.get)
    i := i - 1
    if i == 0 then
      break

/-! ### Variables for insert mode (ex_vput.c:526-536) -/

/-- ex_vput.c:526 `linend` — the column position of end of line. -/
initialize linend : Cell Int ← Cell.new 0
/-- ex_vput.c:527 `tabstart` — column of start of first following tab. -/
initialize tabstart : Cell Int ← Cell.new 0
/-- ex_vput.c:528 `tabend` — column of end of following tabs. -/
initialize tabend : Cell Int ← Cell.new 0
/-- ex_vput.c:529 `tabsize` — size of the following tabs. -/
initialize tabsize : Cell Int ← Cell.new 0
/-- ex_vput.c:530 `tabslack` — number of "spaces" in following tabs. -/
initialize tabslack : Cell Int ← Cell.new 0
/-- ex_vput.c:531 `inssiz` — number of characters to be inserted. -/
initialize inssiz : Cell Int ← Cell.new 0
/-- ex_vput.c:532 `inscol` — column where insertion is taking place. -/
initialize inscol : Cell Int ← Cell.new 0
/-- ex_vput.c:533 `insmc0` — multi-column character before insertion. -/
initialize insmc0 : Cell Int ← Cell.new 0
/-- ex_vput.c:534 `insmc1` — multi-column character at insertion. -/
initialize insmc1 : Cell Int ← Cell.new 0
/-- ex_vput.c:535 `shft` — amount tab expansion shifted rest of line. -/
initialize shft : Cell Int ← Cell.new 0
/-- ex_vput.c:536 `slakused` — this much of tabslack will be used up. -/
initialize slakused : Cell Int ← Cell.new 0

/-! ex_vput.c:545 `vprepins` — this routine MUST be called before insert mode
is run, and brings all segments of the current line to the top of the screen
image buffer so it is easier for us to maniuplate them. -/
forward_impl vprepins := do
  let mut i : Int := 0
  let mut cp : Int := 0
  repeat
    if !(i < (← DEPTH (← vcline.get))) then
      break
    vmaktop ((← LINE (← vcline.get)) + i) cp.toNat
    cp := cp + (← WCOLS.get)
    i := i + 1

/-! ex_vput.c:557 `vmaktop` — make physical line `p` use the storage at flat
index `cp`: exchange the contents (`WCOLS` cells, in place) and the row
pointers with the line stored there. -/
forward_impl vmaktop := fun p cp => do
  if p < 0 then
    return
  let rp ← vtube_row p
  if rp == some cp then
    return
  let mut i ← ZERO.get
  let wecho ← WECHO.get
  while i ≤ wecho do
    if (← vtube_row i) == some cp then
      let w := (← WCOLS.get).toNat
      let pb : Nat := match rp with
        | some b => b
        | none => NULLROW.toNat
      vtube0.modify fun a => Id.run do
        let mut a := a
        for k in [0:w] do
          let x := a.getD (cp + k) 0
          let y := a.getD (pb + k) 0
          a := a.setIfInBounds (cp + k) y
          a := a.setIfInBounds (pb + k) x
        return a
      vtube.modify fun t => (t.setIfInBounds i.toNat rp).setIfInBounds p.toNat (some cp)
      return
    i := i + 1
  error (b!"Line too long")

/-- ex_vput.c:648-655: search backwards for a non-null character from the end
of the displayed line (`tp = vtube0 + i; while (*--tp == 0) if (--i == 0)
break;`); result: `i`. -/
private def scanLinend (a : Array Int) (i0 : Int) : Int := Id.run do
  let mut i := i0
  let mut tp := i0
  repeat
    tp := tp - 1
    if aget a tp == 0 then
      i := i - 1
      if i == 0 then
        break
    else
      break
  return i

/-- ex_vput.c:755-759: `for (i = inscol; vtube0[i]; i++) if (i + 1 >= WCOLS &&
vtube0[i] & MULTICOL) { noim = 1; break; }`; result: whether `noim` was
set. -/
private def scanNoim (a : Array Int) (inscol wcols : Int) : Bool := Id.run do
  let mut i := inscol
  repeat
    let v := aget a i
    if v == 0 then
      break
    if i + 1 ≥ wcols && (v &&& MULTICOL) != 0 then
      return true
    i := i + 1
  return false

/-- `IM != OIM` (ex_vput.c:806) — the pointers differ exactly when the
strings do (`IM` is only ever `OIM` or null here). -/
private def capDiffers (a b : Option ByteArray) : Bool :=
  match a, b with
  | none, none => false
  | some x, some y => !(beq x y)
  | _, _ => true

/-! ex_vput.c:584 `vinschar` — insert character `c` at current cursor
position.  Multi-character inserts occur only as a result of expansion of
tabs (i.e. `inssiz == 1` except for tabs) and code assumes this in several
place to make life simpler. -/
forward_impl vinschar := fun c0 => do
  let mut c := c0
  let quote ← QUOTE.get
  let trim ← TRIM.get
  let mut noim := false
  let mut filler : Int := 0

  insmc1.set ((← colsc c) - 1)
  let noImEi := (← IM.get).isNone || (← EI.get).isNone
  if noImEi && (((← hold.get) &&& HOLDQIK) != 0 || (← value REDRAW) == 0 ||
      (← value SLOWOPEN) != 0) then
    /-
     - Don't want to try to use terminal
     - insert mode, or to try to fake it.
     - Just put the character out; the screen
     - will probably be wrong but we will fix it later.
     -/
    if c == 9 then
      vgotab
      return c
    discard <| vputchar c

    if (← insmc1.get) == 0 &&
        ((← cellGet (← destcol.get)) &&& (trim ||| MULTICOL)) == MULTICOL then
      cellSet (← destcol.get) INVBIT

    let noredraw : Int := if (← value REDRAW) == 0 then 1 else 0
    if (← DEPTH (← vcline.get)) * (← WCOLS.get) + noredraw >
        ((← destline.get) - (← LINE (← vcline.get))) * (← WCOLS.get) + (← destcol.get) then
      return c
    /-
     - The next line is about to be clobbered
     - make space for another segment of this line
     - (on an intelligent terminal) or just remember
     - that next line was clobbered (on a dumb one
     - if we don't care to redraw the tail.
     -/
    if (← AL.get).isSome then
      vnpins false
    else
      c := (← LINE (← vcline.get)) + (← DEPTH (← vcline.get))
      if c < (← LINE ((← vcline.get) + 1)) || c > (← WBOT.get) then
        return c
      let i ← destcol.get
      vinslin c 1 (← vcline.get)
      let vcl ← vcline.get
      setDEPTH vcl ((← DEPTH vcl) + 1)
      vigoto c i
      vprepins
    return c
  /-
   - Compute the number of positions in the line image of the
   - current line.  This is done from the physical image
   - since that is faster.  Note that we have no memory
   - from insertion to insertion so that routines which use
   - us don't have to worry about moving the cursor around.
   -/
  if (← cellGet 0) == 0 then
    linend.set 0
  else
    /-
     - Search backwards for a non-null character
     - from the end of the displayed line.
     -/
    let mut i := (← WCOLS.get) * (← DEPTH (← vcline.get))
    if i == 0 then
      i := (← WCOLS.get)
    let e := scanLinend (← vtube0.get) i
    linend.set (e + (← insmc1.get))

  /-
   - We insert at a position based on the physical location
   - of the output cursor.
   -/
  let ic := (← destcol.get) + ((← destline.get) - (← LINE (← vcline.get))) * (← WCOLS.get)
  inscol.set ic
  insmc0.set 0
  let lbs : Int := Int.ofNat (← LBSIZE.get)
  let mcmask := MULTICOL ||| trim
  let mut mc0 : Int := 0

  let mut i : Int := 0
  repeat
    if !(ic + i < lbs) then
      break
    if ((← cellGet (ic + i)) &&& MULTICOL) == 0 then
      break
    if ((← cellGet (ic + mc0 + i)) &&& mcmask) == MULTICOL then
      break
    i := i + 1
  repeat
    if !(ic + mc0 + i < lbs) then
      break
    if ((← cellGet (ic + mc0 + i)) &&& mcmask) != MULTICOL then
      break
    mc0 := mc0 + 1
  insmc0.set mc0

  if c == 9 then
    /-
     - Characters inserted from a tab must be
     - remembered as being part of a tab, but we can't
     - use QUOTE here since we really need to print blanks.
     - QUOTE|' ' is the representation of this.
     -/
    inssiz.set ((← tabcol (ic + mc0) (← value TABSTOP)) - ic - mc0)
    c := 32 ||| quote
  else
    inssiz.set 1

  /-
   - If the text to be inserted is less than the number
   - of doomed positions, then we don't need insert mode,
   - rather we can just typeover.
   -/
  if (← inssiz.get) + (← insmc1.get) ≤ (← doomed.get) then
    endim
    if ic + mc0 != (← linend.get) then
      doomed.set ((← doomed.get) - ((← inssiz.get) + (← insmc1.get)))

    if (← insmc1.get) == 0 && c != 9 && ((← cellGet (ic + mc0)) &&& MULTICOL) != 0 then
      cellSet (ic + mc0) INVBIT

    repeat
      discard <| vputchar c
      inssiz.modify (· - 1)
      if (← inssiz.get) == 0 then
        break
    return c

  /-
   - Have to really do some insertion, thus
   - stake out the bounds of the first following
   - group of tabs, computing starting position,
   - ending position, and the number of ``spaces'' therein
   - so we can tell how much it will squish.
   -/
  let le ← linend.get
  let mut tp := ic + mc0
  i := ic + mc0
  repeat
    if !(i < le) then
      break
    let v ← cellGet tp
    tp := tp + 1
    if (v &&& quote) != 0 then
      tp := tp - 1
      break
    i := i + 1
  tabstart.set i
  tabend.set i
  tabslack.set 0
  repeat
    if !((← tabend.get) < le) then
      break
    let v ← cellGet tp
    tp := tp + 1
    if (v &&& quote) == 0 then
      break
    if (v &&& (trim ||| MULTICOL)) == 0 then
      tabslack.modify (· + 1)
    tabsize.modify (· + 1)
    tabend.modify (· + 1)
  tabsize.set ((← tabend.get) - (← tabstart.get))

  /- For HP's and DM's, e.g. tabslack has no meaning. -/
  if !(← IN.get) then
    tabslack.set 0

  let OIM ← IM.get
  let OXN ← XN.get
  noim := false

  if (← mb_cur_max.get) > 1 then
    if (← destcol.get) + 1 + (← insmc1.get) == (← WCOLS.get) + 1 then
      noim := true
      if (← insmc1.get) == 1 && (← insmc0.get) == 0 then
        filler := 1
    if scanNoim (← vtube0.get) ic (← WCOLS.get) then
      noim := true

  if noim then
    endim
    IM.set none
    XN.set false

  /- The real work begins. -/
  slakused.set 0
  shft.set 0
  if (← tabsize.get) != 0 then
    /-
     - There are tabs on this line.
     - If they need to expand, then the rest of the line
     - will have to be shifted over.  In this case,
     - we will need to make sure there are no ``spaces''
     - in the rest of the line (on e.g. CONCEPT-100)
     - and then grab another segment on the screen if this
     - line is now deeper.  We then do the shift
     - implied by the insertion.
     -/
    let ts ← tabstart.get
    if (← inssiz.get) ≥ (← doomed.get) + (← tabcol ts (← value TABSTOP)) - ts then
      if (← IN.get) then
        vrigid
      vneedpos (← value TABSTOP)
      vishft
  else
    if (← inssiz.get) + (← insmc1.get) > (← doomed.get) then
      /- No tabs, but line may still get deeper. -/
      vneedpos ((← inssiz.get) + (← insmc1.get) - (← doomed.get))
  /- Now put in the inserted characters. -/
  viin c

  /- Now put the cursor in its final resting place. -/
  destline.set (← LINE (← vcline.get))
  destcol.set ((← inscol.get) + (← inssiz.get) + (← insmc1.get) + filler)
  vcsync
  if capDiffers (← IM.get) OIM then
    IM.set OIM
    XN.set OXN
  return c

/-! ex_vput.c:818 `vrigid` — rigidify the rest of the line after the first
group of following tabs, typing blanks over "spaces". -/
forward_impl vrigid := do
  let trim ← TRIM.get
  let quote ← QUOTE.get
  let mut col ← tabend.get
  let mut tp := col
  repeat
    if !(col < (← linend.get)) then
      break
    let v ← cellGet tp
    tp := tp + 1
    if (v &&& trim) == 0 then
      endim
      vgotoCL col
      discard <| vputchar (32 ||| quote)
    col := col + 1

/-! ex_vput.c:841 `vneedpos` — we need `npcnt` more positions on this line.
Open up new space on the screen (this may in fact be a screen rollup).

On a dumb terminal we may infact redisplay the rest of the screen here brute
force to keep it pretty. -/
forward_impl vneedpos := fun npcnt => do
  let d ← DEPTH (← vcline.get)
  let rmdr := d * (← WCOLS.get) - (← linend.get)
  let inN : Int := if (← IN.get) then 1 else 0

  /-
   - Delete the showmode string on wraparound to last line. Cannot use
   - vclrech() since the mode string is printed on the echo area, but
   - not actually a part of it.
   -/
  let imei := (← IM.get).isSome && (← EI.get).isSome
  if (← value SHOWMODE) != 0 && ((← value REDRAW) != 0 || imei) &&
      npcnt == rmdr - inN && (← LINE (← vcline.get)) + d == (← WECHO.get) then
    endim
    let sdc ← destcol.get
    let sdl ← destline.get
    let ocurs ← cursor.get
    splitw.modify (· + 1)
    vgoto (← WECHO.get) 0
    if (← CD.get).isSome then
      vputp (← CD.get) 1
    else
      if (← CE.get).isSome then
        vputp (← CE.get) 1
      else
        let mut i : Int := 1
        repeat
          if !(i < (← WCOLS.get)) then
            break
          discard <| vputchar 32
          i := i + 1
    destcol.set sdc
    destline.set sdl
    cursor.set ocurs
    splitw.set 0
  if npcnt ≤ rmdr - inN then
    return
  endim
  vnpins true

/-! ex_vput.c:880 `vnpins` — open up one more physical line for the current
logical line. -/
forward_impl vnpins := fun dosync => do
  let d ← DEPTH (← vcline.get)
  let mut e := (← LINE (← vcline.get)) + (← DEPTH (← vcline.get))
  if e < (← LINE ((← vcline.get) + 1)) then
    vigoto e 0
    vclreol
    return
  let vcl ← vcline.get
  setDEPTH vcl ((← DEPTH vcl) + 1)
  if e < (← WECHO.get) then
    e ← vglitchup (← vcline.get) d
    vigoto e 0
    vclreol
    if dosync then
      let Ooutchar ← Outchar.get
      Outchar.set .vputchar
      vsync (e + 1)
      Outchar.set Ooutchar
  else
    vup1
    vigoto (← WBOT.get) 0
    vclreol
  vprepins

/-! ex_vput.c:914 `vishft` — do the shift of the next tabstop implied by
insertion so it expands. -/
forward_impl vishft := do
  let quote ← QUOTE.get
  let mut tshft : Int := 0
  let oldhold ← hold.get

  shft.set (← value TABSTOP)
  hold.modify (· ||| HOLDPUPD)
  if (← IM.get).isNone && (← EI.get).isNone then
    /-
     - Dumb terminals are easy, we just have
     - to retype the text.
     -/
    vigotoCL ((← tabend.get) + (← shft.get))
    let mut up ← tabend.get
    let mut i ← tabend.get
    repeat
      if !(i < (← linend.get)) then
        break
      let v ← cellGet up
      up := up + 1
      discard <| vputchar v
      i := i + 1
  else
    if (← IN.get) then
      /-
       - CONCEPT-like terminals do most of the work for us,
       - we don't have to muck with simulation of multi-line
       - insert mode.  Some of the shifting may come for free
       - also if the tabs don't have enough slack to take up
       - all the inserted characters.
       -/
      let mut i ← shft.get
      slakused.set ((← inssiz.get) - (← doomed.get))
      if (← slakused.get) > (← tabslack.get) then
        i := i - ((← slakused.get) - (← tabslack.get))
        slakused.set ((← slakused.get) - (← tabslack.get))
      if i > 0 && (← tabend.get) != (← linend.get) then
        tshft := i
        vgotoCL (← tabend.get)
        goim
        repeat
          discard <| vputchar (32 ||| quote)
          i := i - 1
          if i == 0 then
            break
    else
      /-
       - HP and Datamedia type terminals have to have multi-line
       - insert faked.  Hack each segment after where we are
       - (going backwards to where we are.)  We then can
       - hack the segment where the end of the first following
       - tab group is.
       -/
      let mut j := (← DEPTH (← vcline.get)) - 1
      repeat
        if !(j > ((← tabend.get) + (← shft.get)).tdiv (← WCOLS.get)) then
          break
        vgotoCL (j * (← WCOLS.get))
        goim
        let mut up := j * (← WCOLS.get) - (← shft.get)
        let mut i ← shft.get
        repeat
          let v ← cellGet up
          if v != 0 then
            up := up + 1
            discard <| vputchar v
          else
            break
          i := i - 1
          if i == 0 then
            break
        j := j - 1
      vigotoCL (← tabstart.get)
      let mut i := (← shft.get) - ((← inssiz.get) - (← doomed.get))
      if i > 0 then
        tabslack.set ((← inssiz.get) - (← doomed.get))
        vcsync
        goim
        repeat
          discard <| vputchar 32
          i := i - 1
          if i == 0 then
            break
  /-
   - Now do the data moving in the internal screen
   - image which is common to all three cases.
   -/
  let le ← linend.get
  let sh ← shft.get
  let n := le - (← tabend.get)
  let fill := (← IN.get) && tshft != 0
  let tabc := 32 ||| quote
  vtube0.modify fun a => Id.run do
    let mut a := a
    let mut tp := le
    let mut up := le + sh
    let mut i := n
    while i > 0 do
      up := up - 1
      tp := tp - 1
      a := aset a up (aget a tp)
      i := i - 1
    if fill then
      i := tshft
      repeat
        up := up - 1
        a := aset a up tabc
        i := i - 1
        if i == 0 then
          break
    return a
  hold.set oldhold

/-! ex_vput.c:1011 `viin` — now do the insert of the characters (finally). -/
forward_impl viin := fun c => do
  let quote ← QUOTE.get
  let trim ← TRIM.get
  let mut noim := false
  let oldhold ← hold.get

  hold.modify (· ||| HOLDPUPD)
  let imei := (← IM.get).isSome && (← EI.get).isSome
  if (← tabsize.get) != 0 && imei && (← inssiz.get) - (← doomed.get) > (← tabslack.get) then
    /-
     - There is a tab out there which will be affected
     - by the insertion since there aren't enough doomed
     - characters to take up all the insertion and we do
     - have insert mode capability.
     -/
    if (← inscol.get) + (← insmc0.get) + (← doomed.get) == (← tabstart.get) then
      /-
       - The end of the doomed characters sits right at the
       - start of the tabs, then we don't need to use insert
       - mode; unless the tab has already been expanded
       - in which case we MUST use insert mode.
       -/
      slakused.set 0
      noim := (← shft.get) == 0
    else
      /-
       - The last really special case to handle is case
       - where the tab is just sitting there and doesn't
       - have enough slack to let the insertion take
       - place without shifting the rest of the line
       - over.  In this case we have to go out and
       - delete some characters of the tab before we start
       - or the answer will be wrong, as the rest of the
       - line will have been shifted.  This code means
       - that terminals with only insert chracter (no
       - delete character) won't work correctly.
       -/
      let mut i := (← inssiz.get) - (← doomed.get) - (← tabslack.get) - (← slakused.get)
      i := i.tmod (← value TABSTOP)
      if i > 0 then
        vgotoCL (← tabstart.get)
        godm
        i := (← inssiz.get) - (← doomed.get) - (← tabslack.get)
        while i > 0 do
          vputp (← DC.get) (← DEPTH (← vcline.get))
          i := i - 1
        enddm

  /- Now put out the characters of the actual insertion. -/
  vigotoCL (← inscol.get)
  let mut remdoom ← doomed.get
  let mut i ← inssiz.get
  while i > 0 do
    let mc1 ← insmc1.get
    if remdoom > mc1 then
      remdoom := remdoom - 1
      endim
    else
      if noim || (mc1 != 0 && remdoom == mc1) then
        endim
      else
        if (← IM.get).isSome && (← EI.get).isSome then
          vcsync
          goim
    discard <| vputchar c
    i := i - 1

  if !imei || (remdoom != 0 && remdoom == (← insmc1.get)) then
    /-
     - We are a dumb terminal; brute force update
     - the rest of the line; this is very much an n^^2 process,
     - and totally unreasonable at low speed.
     -
     - You asked for it, you get it.
     -/
    let mut tp := (← inscol.get) + (← doomed.get)
    i := (← inscol.get) + (← doomed.get)
    repeat
      if !(i < (← tabstart.get)) then
        break
      let v ← cellGet tp
      tp := tp + 1
      discard <| vputchar v
      i := i + 1
    hold.set oldhold
    vigotoCL ((← tabstart.get) + (← inssiz.get) + (← insmc0.get) - (← doomed.get))
    i := (← tabsize.get) - ((← inssiz.get) - (← insmc0.get) - (← doomed.get)) + (← shft.get)
    while i > 0 do
      discard <| vputchar (32 ||| quote)
      i := i - 1
  else
    if !(← IN.get) then
      /-
       - On terminals without multi-line
       - insert in the hardware, we must go fix the segments
       - between the inserted text and the following
       - tabs, if they are on different lines.
       -
       - Aaargh.
       -/
      let mut j := ((← inscol.get) + (← insmc0.get) + (← inssiz.get) - 1).tdiv (← WCOLS.get) + 1
      repeat
        if !(j ≤ ((← tabstart.get) + (← inssiz.get) - (← doomed.get) - 1).tdiv (← WCOLS.get)) then
          break
        vgotoCL (j * (← WCOLS.get))
        i := (← inssiz.get) - (← doomed.get) + (← insmc1.get)
        let mut up := j * (← WCOLS.get) - i
        goim
        repeat
          let v ← cellGet up
          up := up + 1
          discard <| vputchar v
          i := i - 1
          if i == 0 then
            break
          if (← cellGet up) == 0 then
            break
        j := j + 1
    else
      /-
       - On terminals with multi line inserts,
       - life is simpler, just reflect eating of
       - the slack.
       -/
      let mut tp ← tabend.get
      i := (← tabsize.get) - ((← inssiz.get) + (← insmc1.get) - (← doomed.get))
      while i ≥ 0 do
        tp := tp - 1
        let mut keep := false
        if ((← cellGet tp) &&& (quote ||| trim)) == quote then
          tabslack.modify (· - 1)
          if (← tabslack.get) ≥ (← slakused.get) then
            keep := true
        if !keep then
          cellSet tp (32 ||| quote)
        i := i - 1
    /- Blank out the shifted positions to be tab positions. -/
    if (← shft.get) != 0 then
      let mut tp := (← tabend.get) + (← shft.get)
      i := (← tabsize.get) - ((← inssiz.get) - (← doomed.get)) + (← shft.get)
      while i > 0 do
        tp := tp - 1
        if ((← cellGet tp) &&& quote) == 0 then
          cellSet tp (32 ||| quote)
        i := i - 1

  /-
   - Finally, complete the screen image update
   - to reflect the insertion.
   -/
  hold.set oldhold
  let ts ← tabstart.get
  let mc1 ← insmc1.get
  let isz ← inssiz.get
  let lim := (← inscol.get) + (← doomed.get)
  let up0 := ts + mc1 + isz - (← doomed.get)
  let cc := c ||| (if mc1 != 0 then MULTICOL else 0)
  vtube0.modify fun a => Id.run do
    let mut a := a
    let mut tp := ts
    let mut up := up0
    let mut k := ts
    while k > lim do
      up := up - 1
      tp := tp - 1
      a := aset a up (aget a tp)
      k := k - 1
    k := mc1
    while k > 0 do
      up := up - 1
      a := aset a up MULTICOL
      k := k - 1
    k := isz
    while k > 0 do
      up := up - 1
      a := aset a up cc
      k := k - 1
    return a
  doomed.set 0

/-! ex_vput.c:1169 `godm` — go into "delete mode".  If the sequence which
goes into delete mode is the same as that which goes into insert mode, then
we are in delete mode already. -/
forward_impl godm := do
  if (← insmode.get) then
    if eq (← DM.get) (← IM.get) then
      return
    endim
  vputp (← DM.get) 0

/-! ex_vput.c:1189 `enddm` — if we are coming out of delete mode, but delete
and insert mode end with the same sequence, it wins to pretend we are now in
insert mode, since we will likely want to be there again soon if we just
moved over to delete space from part of a tab (above). -/
forward_impl enddm := do
  if eq (← DM.get) (← IM.get) then
    insmode.set true
    return
  vputp (← ED.get) 0

/-! ex_vput.c:1207 `goim` — in and out of insert mode.  Note that the code
here demands that there be a string for insert mode (the null string) even if
the terminal does all insertions a single character at a time, since it
branches based on whether `IM` is null. -/
forward_impl goim := do
  if !(← insmode.get) then
    vputp (← IM.get) 0
  insmode.set true

/-! ex_vput.c:1216 `endim` — leave insert mode. -/
forward_impl endim := do
  if (← insmode.get) then
    vputp (← EI.get) 0
    insmode.set false

/-- ex_vput.c:1339-1474: the `def:`/`default:` tail of `vputchar` — really
put the character `c` at the cell `tp` (flat index of
`vtube[destline] + destcol`) and on the terminal, including the multicolumn
epilogue (ex_vput.c:1458-1472) that only this path reaches. -/
private def vputchar_def (c : Int) (tp : Int) : ViM Int := do
  let trim ← TRIM.get
  let d := (← cellGet tp) &&& trim
  /-
   - Now get away with doing nothing if the characters
   - are the same, provided we are not in insert mode
   - and if we are in hardopen, that the terminal has overstrike.
   -/
  if (d &&& NOMULTICOL) == (c &&& trim &&& NOMULTICOL) && !(← insmode.get) &&
      ((← state.get) != HARDOPEN || (← OS.get)) && c != MULTICOL then
    let n ← colsc d
    let mut m : Int := 1
    repeat
      if !(m < n) then
        break
      if ((← cellGet (tp + m)) &&& (MULTICOL ||| trim)) != MULTICOL then
        break
      m := m + 1
    if m == n then
      if ((← hold.get) &&& HOLDPUPD) == 0 then
        cellSet tp (c ||| (if n > 1 then MULTICOL else 0))
      destcol.modify (· + n)
      return c
  /-
   - Backwards looking optimization.
   - The low level cursor motion routines will use
   - a cursor motion right sequence to step 1 character
   - right.  On, e.g., a DM3025A this is 2 characters
   - and printing is noticeably slower at 300 baud.
   - Since the low level routines are not allowed to use
   - spaces for positioning, we discover the common
   - case of a single space here and force a space
   - to be printed.
   -/
  if (← destcol.get) == (← outcol.get) + 1 && (← cellGet (tp - 1)) == 32 &&
      (← outline.get) == (← destline.get) then
    discard <| vputc 32
    outcol.modify (· + 1)

  /-
   - This is an inline expansion a call to vcsync() dictated
   - by high frequency in a profile.
   -/
  if (← outcol.get) != (← destcol.get) || (← outline.get) != (← destline.get) then
    vgoto (← destline.get) (← destcol.get)

  /-
   - Deal with terminals which have overstrike.
   - We handle erasing general overstrikes, erasing
   - underlines on terminals (such as CONCEPTS) which
   - do underlining correctly automatically (e.g. on nroff
   - output), and remembering, in hardcopy mode,
   - that we have overstruct something.
   -/
  if !(← insmode.get) && d != 0 && d != 32 && d != (c &&& trim) then
    if (← EO.get) && ((← OS.get) || ((← UL.get) && (c == 95 || d == 95))) then
      discard <| vputc 32
      outcol.modify (· + 1)
      destcol.modify (· + 1)
      back1
    else
      rubble.set true

  /-
   - Unless we are just bashing characters around for
   - inner working of insert mode, update the display.
   -/
  if ((← hold.get) &&& HOLDPUPD) == 0 then
    cellSet tp c

  /-
   - In insert mode, put out the IC sequence, padded
   - based on the depth of the current line.
   - A terminal which had no real insert mode, rather
   - opening a character position at a time could do this.
   - Actually should use depth to end of current line
   - but this rarely matters.
   -
   - It seems today's termcap writers consider this
   - an either-or situation; if both im and ic
   - are used vi puts out additional spaces.
   -
   - SVR4 ex does not include this change. If it hits
   - your terminal, change back to the old way and
   - mail me a description.
   -
   - GR July 2000
   -/
  if (← insmode.get) then
    let noim := match ← IM.get with
      | none => true
      | some s => cget s 0 == 0
    if noim then
      let n ← colsc (c &&& trim)
      let mut m : Int := 0
      while m < n do
        vputp (← IC.get) (← DEPTH (← vcline.get))
        m := m + 1
  discard <| vputc (c &&& trim)

  /- In insert mode, IP is a post insert pad. -/
  if (← insmode.get) then
    vputp (← IP.get) (← DEPTH (← vcline.get))
  destcol.modify (· + 1)
  outcol.modify (· + 1)

  /-
   - CONCEPT braindamage in early models:  after a wraparound
   - the next newline is eaten.  It's hungry so we just
   - feed it now rather than worrying about it.
   - Fixed to use	return linefeed to work right
   - on vt100/tab132 as well as concept.
   -/
  if (← XN.get) && (← outcol.get).tmod (← WCOLS.get) == 0 then
    discard <| vputc 13
    discard <| vputc 10

  if (← mb_cur_max.get) > 1 then
    let mut d ← colsc (c &&& trim &&& NOMULTICOL)
    if d > 1 then
      let upd := ((← hold.get) &&& HOLDPUPD) == 0
      if upd then
        cellSet tp ((← cellGet tp) ||| MULTICOL)
      let mut tp := tp
      d := d - 1
      while d != 0 do
        if upd then
          tp := tp + 1
          cellSet tp MULTICOL
        destcol.modify (· + 1)
        outcol.modify (· + 1)
        d := d - 1
    else
      if d == 0 then
        destcol.modify (· - 1)
        outcol.modify (· - 1)

  return c

/-! ex_vput.c:1236 `vputchar` — put the character `c` on the screen at the
current cursor position.  This routine handles wraparound and scrolling and
understands not to roll when `splitw` is set, i.e. we are working in the echo
area.  There is a bunch of hacking here dealing with the difference between
`QUOTE`, `QUOTE|' '`, and `' '` for CONCEPT-100 like terminals, and also code
to deal with terminals which overstrike, including CRT's where you can erase
overstrikes with some work.  CRT's which do underlining implicitly which has
to be erased (like CONCEPTS) are also handled. -/
forward_impl vputchar := fun c0 => do
  let mut c := c0
  let quote ← QUOTE.get

  /- Fix problem of >79 chars on echo line. -/
  if (← destcol.get) ≥ (← WCOLS.get) - 1 && (← splitw.get) != 0 &&
      (← destline.get) == (← WECHO.get) then
    pofix

  if (← mb_cur_max.get) > 1 then
    if c == MULTICOL then
      return c
    /-
     - If a multicolumn character extends beyond the screen
     - width, it must be put on the next line. A tilde is
     - printed as an indicator but must disappear when the
     - text is moved at a later time.
     -/
    let tilde : Int := 126 ||| INVBIT
    if c == (tilde ||| quote) then
      c := tilde
    else
      if c == tilde then
        return c
      else
        if (← destcol.get) < (← WCOLS.get) then
          let trim ← TRIM.get
          let w ← colsc (if c == quote then 32 else c &&& trim &&& NOMULTICOL)
          if (← destcol.get) + w - 1 ≥ (← WCOLS.get) then
            discard <| vputchar (tilde ||| quote)

  if (← destcol.get) ≥ (← WCOLS.get) then
    let dc ← destcol.get
    let wc ← WCOLS.get
    destline.modify (· + dc.tdiv wc)
    destcol.set (dc.tmod wc)
  if (← destline.get) > (← WBOT.get) &&
      ((← splitw.get) == 0 || (← destline.get) > (← WECHO.get)) then
    vrollup (← destline.get)
  let tp := (← rowptr (← destline.get)) + (← destcol.get)
  if c == quote then
    if (← insmode.get) then
      /-
       - When in insert mode, tabs have to expand
       - to real, printed blanks.
       -/
      c := 32 ||| quote
      return ← vputchar_def c tp
    let t ← cellGet tp
    if t == 0 then
      /- A ``space''. -/
      if ((← hold.get) &&& HOLDPUPD) == 0 then
        cellSet tp quote
      destcol.modify (· + 1)
      return c
    /- A ``space'' ontop of a part of a tab. -/
    if (t &&& quote) != 0 then
      destcol.modify (· + 1)
      return c
    c := 32 ||| quote
    return ← vputchar_def c tp

  if c == 9 then
    vgotab
    return c

  if c == 32 then
    /-
     - We can get away without printing a space in a number
     - of cases, but not always.  We get away with doing nothing
     - if we are not in insert mode, and not on a CONCEPT-100
     - like terminal, and either not in hardcopy open or in hardcopy
     - open on a terminal with no overstriking, provided,
     - in all cases, that nothing has ever been displayed
     - at this position.  Ugh.
     -/
    if !(← insmode.get) && !(← IN.get) && ((← state.get) != HARDOPEN || (← OS.get)) &&
        ((← cellGet tp) &&& quote) != 0 then
      cellSet tp 32
      destcol.modify (· + 1)
      return c

  vputchar_def c tp

/-- `copy(dst, src, n * sizeof (cell))` (`memmove`) inside the image. -/
private def cellMove (dst src n : Int) : ViM Unit :=
  vtube0.modify fun a => Id.run do
    let mut a := a
    if dst ≤ src then
      let mut k : Int := 0
      while k < n do
        a := aset a (dst + k) (aget a (src + k))
        k := k + 1
    else
      let mut k := n
      while k > 0 do
        k := k - 1
        a := aset a (dst + k) (aget a (src + k))
    return a

/-! ex_vput.c:1482 `physdc` — delete display positions `stcol` through
`endcol`.  Amount of use of special terminal features here is limited. -/
forward_impl physdc := fun stcol0 endcol0 => do
  let quote ← QUOTE.get
  let trim ← TRIM.get
  let mut stcol := stcol0
  let mut endcol := endcol0
  let mut up : Int := 0
  let mut tpe : Int := 0
  let mut i : Int := 0
  let mut nc := endcol - stcol

  if (← DC.get).isNone || nc ≤ 0 then
    return
  if (← IN.get) then
    /-
     - CONCEPT-100 like terminal.
     - If there are any ``spaces'' in the material to be
     - deleted, then this is too hard, just retype.
     -/
    vprepins
    up := stcol
    i := nc
    repeat
      let v ← cellGet up
      up := up + 1
      if (v &&& (quote ||| trim)) == quote then
        return
      i := i - 1
      if i == 0 then
        break
    i := 2 * nc
    repeat
      let v ← cellGet up
      if v == 0 then
        return
      up := up + 1
      if (v &&& quote) == quote then
        return
      i := i - 1
      if i == 0 then
        break
    vgotoCL stcol
  else
    /-
     - HP like delete mode.
     - Compute how much text we are moving over by deleting.
     - If it appears to be faster to just retype
     - the line, do nothing and that will be done later.
     - We are assuming 2 output characters per deleted
     - characters and that clear to end of line is available.
     -/
    let wc ← WCOLS.get
    i := stcol.tdiv wc
    if i != endcol.tdiv wc then
      return
    -- `LINE(vcline)` with `vcline < 0` (an in-line delete pulled back onto a
    -- line above the display, REF-UB-A6X-2) reads the allocator header in
    -- front of `vlinfo`; `vtube[i]` with that row and the dereference of
    -- the cell pointer fault (20/20 runs, D-008 class 1 on terminals with
    -- DC and without IN; GEN.DEV.PTY.S1.I0000035: `ex`, `o` CR, `G`, `db`).
    if (← vcline.get) < 0 then
      Sys.crash
    i := i + (← LINE (← vcline.get))
    stcol := stcol.tmod wc
    endcol := endcol.tmod wc
    up ← rowptr i
    let mut tp := up + endcol
    tpe := up + wc
    repeat
      if !(tp < tpe) then
        break
      if (← cellGet tp) == 0 then
        break
      tp := tp + 1
    if tp - (up + stcol) < 2 * nc then
      return
    vgoto i stcol

  /-
   - Go into delete mode and do the actual delete.
   - Padding is on DC itself.
   -/
  godm
  i := nc
  while i > 0 do
    vputp (← DC.get) (← DEPTH (← vcline.get))
    i := i - 1
  vputp (← ED.get) 0

  /-
   - Straighten up.
   - With CONCEPT like terminals, characters are pulled left
   - from first following null.  HP like terminals shift rest of
   - this (single physical) line rigidly.
   -/
  if (← IN.get) then
    up := stcol
    let mut tp := endcol
    repeat
      i ← cellGet tp
      tp := tp + 1
      if i == 0 then
        break
      if (i &&& (quote ||| trim)) == quote then
        break
      cellSet up i
      up := up + 1
    repeat
      cellSet up i
      up := up + 1
      nc := nc - 1
      if nc == 0 then
        break
  else
    cellMove (up + stcol) (up + endcol) ((← WCOLS.get) - endcol)
    vclrcell (tpe - nc).toNat nc

/-! ex_vput.c:1623 `vputch` — put a character with possible tracing (the
tracing variant is not compiled). -/
forward_impl vputch := fun c => do
  vputc c

end Vi
