/-
Port of `ex_vops.c` (reference: `oracle/resolved/ex_vops.c`).

This file defines the operation sequences which interface the logical
changes to the file buffer with the internal and external display
representations.

Undo.  Undo is accomplished in two ways.  We often for small changes in the
current line know how (in terms of a change operator) how the change
occurred.  Thus on an intelligent terminal we can undo the operation by
another such operation, using insert and delete character stuff.  The
pointers `vU[AD][12]` index the buffer `vutmp` when this is possible and
provide the necessary information.  The other case is that the change
involved multiple lines or that we have moved away from the line or forgotten
how the change was accomplished.  In this case we do a redisplay and hope
that the low level optimization routines (which don't look for winning via
insert/delete character) will not lose too badly.

Representation notes
* `cursor`/`wcursor` are `Option Int` offsets into `linebuf` (`none` = null
  pointer).  Where the C code does arithmetic on or dereferences the pointer
  the port uses the offset; a null pointer there (a crash in C, not reachable
  from the callers) is taken as offset 0.  Pointer comparisons are reproduced
  literally with the null pointer below every address.
* `linebuf`, `genbuf`, `vutmp` hold C strings: storing a NUL through a pointer
  (`*cursor = 0`, `linebuf[0] = 0`, `*genindent(ind) = 0`) truncates the
  `ByteArray` there; `CP(a, b)`/`strcpy` copy the string only.  Bytes behind
  the terminator are never read by the reference.
* The scratch buffers obtained with `smalloc(LBSIZE)` (`temp`, `savelb`) are
  local `ByteArray`s (the "no space" error is unreachable, see `Vi.H.ExSubr`).
-/
import CODE.Vi.Basic
import CODE.Vi.Sys
import CODE.Vi.CStr
import CODE.Vi.Core.Fixes
import CODE.Vi.G
import CODE.Vi.H.ExCmdsub
import CODE.Vi.H.ExGet
import CODE.Vi.H.ExPut
import CODE.Vi.H.ExSubr
import CODE.Vi.H.ExTemp
import CODE.Vi.H.ExUnix
import CODE.Vi.H.ExV
import CODE.Vi.H.ExVadj
import CODE.Vi.H.ExVget
import CODE.Vi.H.ExVmain
import CODE.Vi.H.ExVops
import CODE.Vi.H.ExVops2
import CODE.Vi.H.ExVops3
import CODE.Vi.H.ExVput
import CODE.Vi.H.ExVwind

namespace Vi

/-- Character constant as a C `int`. -/
@[inline] private def ch (c : Char) : Int := c.toNat

/-- `*p & 0377` for a pointer `p` into the buffer `buf` given as an `Int`
offset; a position before the buffer reads as 0 (the byte before the
`mapmalloc` block of `linebuf`, see UB-VOPER-1 in `Vi.ExVoper`), a position
at or behind the end is the NUL terminator. -/
@[inline] private def lbAt (buf : ByteArray) (p : Int) : Int :=
  if p < 0 then 0 else cgetI buf p.toNat

/-- ex.h:554 `skipleft(linebuf, p)` for an `Int` offset (−1 for a position
before the buffer, where `p[0]` reads as 0). -/
@[inline] private def skipleftI (lb : ByteArray) (p : Int) : ViM Int :=
  if p < 0 then pure (-1) else skipleft lb 0 p.toNat

/-- `p < linebuf` for a nullable pointer into `linebuf` (NULL is below every
address). -/
@[inline] private def ptrLt0 (p : Option Int) : Bool :=
  match p with
  | none => true
  | some w => w < 0

/-- Pointer comparison `a > b` of two nullable pointers into `linebuf`: the
null pointer is below every address. -/
private def ptrGt (a b : Option Int) : Bool :=
  match a, b with
  | some x, some y => x > y
  | some _, none => true
  | none, _ => false

/-- `CP(linebuf + dst, linebuf + src)` — `memmove` of the C string at offset
`src` of `linebuf` (including its NUL) to offset `dst` (`dst ≤ src`): the
line keeps its first `dst` bytes followed by the text from `src` on
(`cutOut`, laws in `PROOF.ViProofs.Lemmas.Bytes`). -/
private def lbCP (dst src : Int) : ViM Unit :=
  linebuf.modify fun lb =>
    let s := src.toNat
    cutOut lb dst.toNat s (strend lb s)

/-- `*lastcp++ = c` (ex_vops.c:1015). -/
private def pushLast (c : Int) : ViM Unit := do
  let lc ← lastcp.get
  workcmd.modify (·.setIfInBounds lc c)
  lastcp.set (lc + 1)

/-! ex_vops.c:112 `vUndo()` — the `U` command: restore the current line to
the state it had when we arrived on it.  Avoids UU which clobbers ability to
do u. -/
forward_impl vUndo := do
  if (← vundkind.get) == VCAPU || (← vUNDdot.get) != some (← dot.get) then
    beep
    return
  let lb ← linebuf.get
  vutmp.set (cstr lb)
  vUD1.set 0
  vUD2.set (strend lb)
  putmk1 (← dot.get) (← vUNDsav.get)
  getDOT
  vUA1.set 0
  vUA2.set (strend (← linebuf.get))
  vundkind.set VCAPU
  let st ← state.get
  if st == ONEOPEN || st == HARDOPEN then
    vjumpto (← dot.get) (← vUNDcurs.get) 0
    return
  vdirty (← vcline.get) 1
  vsyncCL
  cursor.set (some 0)
  vfixcurs

/-! ex_vops.c:139 `vundo(show)` — undo the last change according to
`vundkind`; `show`: if true update the screen.

Notes
* `addr = dot - vcline` is kept as an `Int` (it is only compared and
  subtracted).
* `addr2 = undap2 - 1` (`VMANYINS`): `undap2 > undap1 ≥ one` there.
* `doomed = column(vUA2 - 1) - column(vUA1 - 1)`: the two calls are made left
  to right (unspecified in C; they only differ in the `vcolbp`/`lastsc` they
  leave behind, which `vcursat` recomputes before any use).
* `temp[vUA2 - linebuf] = 0` and the loop from `&temp[vUA1 - linebuf]`: if
  the `vU*` offsets lie behind the string copied from `vutmp` the C code reads
  uninitialised heap; the port reads the NUL terminator there (UB-VOPS-3; the
  offsets always describe the saved image when `vundkind` is `VCHNG`/`VCAPU`).
-/
forward_impl vundo := fun show_ => do
  let oldhold ← hold.get
  let kind ← vundkind.get
  if kind == VMANYINS || kind == VMANY || kind == VMCHNG then
    if kind == VMANYINS then
      wcursor.set none
      addr1.set (some (← undap1.get))
      addr2.set (some ((← undap2.get) - 1))
      vsave
      YANKreg (ch '1')
      notecnt.set 0
      -- fall into ...
    vsave
    let addr : Int := ((← dot.get) : Int) - (← vcline.get)
    notecnt.set 1
    if (← undkind.get) == UNDPUT && (← undap1.get) == (← undap2.get) then
      beep
      return
    -- Undo() call below basically replaces undap1 to undap2-1 with dol
    -- through unddol-1.  Hack screen image to reflect this replacement.
    if show_ then
      if (← undkind.get) == UNDMOVE then
        vdirty 0 (← TLINES.get)
      else
        let u1 : Int := ((← undap1.get) : Int)
        let u2 : Int := ((← undap2.get) : Int)
        let ud : Int := ((← unddol.get) : Int)
        let dl : Int := ((← dol.get) : Int)
        let uk ← undkind.get
        vreplace (u1 - addr) (u2 - u1) (if uk == UNDPUT then 0 else ud - dl)
    let savenote := (← notecnt.get) != 0
    undo true
    if show_ && ((← vundkind.get) != VMCHNG || addr != ((← dot.get) : Int)) then
      killU
    vundkind.set VMANY
    let cnt : Int := ((← dot.get) : Int) - addr
    if cnt < 0 || cnt > (← vcnt.get) || (← state.get) != VISUAL then
      if show_ then
        vjumpto (← dot.get) none (ch '.')
      return
    if !savenote then
      notecnt.set 0
    if show_ then
      vcline.set cnt
      vrepaint (← vmcurs.get)
    vmcurs.set none
  else if kind == VCHNG || kind == VCAPU then
    vundkind.set VCHNG
    let mut temp := lcpy (← vutmp.get) (← LBSIZE.get)
    vutmp.set (cstr (← linebuf.get))
    let col2 ← column (some ((← vUA2.get) - 1))
    let col1 ← column (some ((← vUA1.get) - 1))
    doomed.set (col2 - col1)
    strcLIN temp
    let a1 ← vUA1.get
    vUA1.set (← vUD1.get)
    vUD1.set a1
    let a2 ← vUA2.get
    vUA2.set (← vUD2.get)
    vUD2.set a2
    if !show_ then
      return
    cursor.set (some (← vUD1.get))
    if (← state.get) == HARDOPEN then
      doomed.set 0
      vsave
      vopen (← dot.get) (← WBOT.get)
      vnline (← cursor.get)
      return
    -- Pseudo insert command.
    vcursat ((← cursor.get).getD 0)
    let OO ← Outchar.get
    Outchar.set .vinschar
    hold.modify (· ||| HOLDQIK)
    vprepins
    -- temp[vUA2 - linebuf] = 0;
    let ua2 ← vUA2.get
    if ua2 ≥ 0 then
      temp := ctrunc temp ua2.toNat
    let mut cp : Nat := (← vUA1.get).toNat
    while cget temp cp != 0 do
      let (c, n) ← nextc temp cp
      cp := cp + n
      discard <| putchar c
    Outchar.set OO
    hold.set oldhold
    endim
    let ci ← cindent
    physdc ci (ci + (← doomed.get))
    doomed.set 0
    vdirty (← vcline.get) 1
    vsyncCL
    -- if (cursor > linebuf && cursor >= strend(linebuf))
    --     cursor += skipleft(linebuf, cursor);
    let lb ← linebuf.get
    match (← cursor.get) with
    | some cu =>
      if cu > 0 && cu ≥ (strend lb : Int) then
        cursor.set (some (cu + (← skipleftI lb cu)))
    | none => pure ()
    vfixcurs
  else if kind == VNONE then
    beep

/-! ex_vops.c:260 `vmacchng(fromvis)` — routine to handle a change inside a
macro.  `fromvis` is true if we were called from a visual command (as opposed
to an ex command).  This has nothing to do with being in open/visual mode as
`:s/foo/bar` is not fromvis.

The loop `while ((line *) endcore - truedol < nlines) morelines();` ignores
the result of `morelines` exactly as the reference does. -/
forward_impl vmacchng := fun fromvis => do
  if (← inopen.get) == 0 then
    return
  if (← vmacp.get).isNone then
    vch_mac.set VC_NOTINMAC
  if (← vmacp.get).isSome && fromvis then
    vsave
  let m ← vch_mac.get
  if m == VC_NOCHANGE then
    vch_mac.set VC_ONECHANGE
  else if m == VC_ONECHANGE then
    -- Save current state somewhere
    let savedot ← dot.get
    let savedol ← dolN
    let savecursor ← cursor.get
    let savelb := lcpy (← linebuf.get) (← LBSIZE.get)
    let nlines : Int := ((← dol.get) : Int) - ((← zero.get) : Int)
    repeat
      if !((← endcore.get) - ((← truedol.get) : Int) < nlines) then
        break
      discard <| morelines
    copyw ((← truedolN) + 1) ((← zero.get) + 1) nlines
    truedol.modify (· + nlines)
    -- Restore state as it was at beginning of macro
    Vi.vundo false
    -- Do the saveall we should have done then
    saveall
    -- Restore current state from where saved
    let more : Int := (savedol : Int) - ((← dol.get) : Int) -- amount we shift everything by
    if more != 0 then
      let sz : Int := (← truedol.get) - (← dol.get)
      if more > 0 then
        copywR (savedol + 1) ((← dolN) + 1) sz
      else
        copyw (savedol + 1) ((← dolN) + 1) sz
    unddol.modify fun v => v + more
    truedol.modify fun v => v + more
    undap2.modify fun v => ((v : Int) + more).toNat
    truedol.modify fun v => v - nlines
    copyw ((← zero.get) + 1) ((← truedolN) + 1) nlines
    dot.set savedot
    dol.set savedol
    cursor.set savecursor
    linebuf.set (lcpy savelb (← LBSIZE.get))
    vch_mac.set VC_MANYCHANGE
    -- Arrange that no further undo saving happens within macro
    otchng.set (← tchng.get) -- Copied this line blindly - bug?
    inopen.set (-1) -- no need to save since it had to be 1 or -1 before
    vundkind.set VMANY
  -- VC_NOTINMAC, VC_MANYCHANGE: nothing to do for various reasons.

/-! ex_vops.c:349 `vnoapp()` — initialize undo information before an
append. -/
forward_impl vnoapp := do
  let cu := (← cursor.get).getD 0
  vUD2.set cu
  vUD1.set cu

/-!
All the rest of the motion sequences have one or more cases to deal with.
In the case `wdot == 0`, operation is totally within current line, from
`cursor` to `wcursor`.  If `wdot` is given, but `wcursor` is 0, then
operation affects the inclusive line range.  The hardest case is when both
`wdot` and `wcursor` are given, then operation affects from line `dot` at
`cursor` to line `wdot` at `wcursor`.
-/

/-! ex_vops.c:370 `vmove(unused)` — move is simple, except for moving onto
new lines in hardcopy open mode.

Notes
* Rubble case: `c = *cp; *cp = 0; … vreopen(…); *cp = c;` cuts `linebuf` at
  `wcursor` for the redisplay.  The port saves the line, truncates it and
  puts it back (`vreopen` only reads `linebuf`); as in C the line stays cut
  when `vreopen` fails.  With `wcursor == linebuf - 1` the C code stores the
  NUL before the buffer (UB-VOPS-2), which leaves the line whole; so does
  the port.
* `vsetcurs(wcursor)` with a null `wcursor`: `vsetcurs` only hands the
  pointer to `column`, which replaces NULL by `&linebuf[LBSIZE - 2]`; the
  port passes that offset. -/
forward_impl vmove := fun _unused => do
  match (← wdot.get) with
  | some wd =>
    if wd < (← one.get) || wd > (← dol.get) then
      beep
      return
    let cnt : Int := (wd : Int) - ((← dot.get) : Int)
    wdot.set none
    if cnt != 0 then
      killU
    vupdown cnt (← wcursor.get)
    return
  | none => pure ()
  -- When we move onto a new line, save information for U undo.
  let d ← dot.get
  if (← vUNDdot.get) != some d then
    vUNDsav.set ((← fendcore.get).getD d 0)
    vUNDcurs.set (← wcursor.get)
    vUNDdot.set (some d)
  -- In hardcopy open, type characters to left of cursor on new line, or
  -- back cursor up if its to left of where we are.  In any case if the
  -- current line is ``rubbled'' i.e. has trashy looking overstrikes on it
  -- or \'s from deletes, we reprint so it is more comprehensible (and also
  -- because we can't work if we let it get more out of sync since column()
  -- won't work right.
  if (← state.get) == HARDOPEN then
    if (← rubble.get) then
      let oldhold ← hold.get
      sethard
      let cp := (← wcursor.get).getD 0
      let saved ← linebuf.get
      if cp ≥ 0 then
        linebuf.set (ctrunc saved cp.toNat)
      hold.modify (· ||| HOLDDOL)
      discard <| vreopen (← WTOP.get) (← lineDOT) (← vcline.get)
      hold.set oldhold
      if cp ≥ 0 then
        linebuf.set saved
    else if ptrGt (← wcursor.get) (← cursor.get) then
      vfixcurs
      let wc := (← wcursor.get).getD 0
      let mut cp := (← cursor.get).getD 0
      repeat
        let lb ← linebuf.get
        if lbAt lb cp == 0 || !(cp < wc) then
          break
        let (c, n) ← nextc lb cp.toNat
        cp := cp + n
        let c := c &&& (← TRIM.get)
        discard <| putchar (if c != 0 then c else ch ' ')
  match (← wcursor.get) with
  | some wc => vsetcurs wc
  | none => vsetcurs (((← LBSIZE.get) : Int) - 2)

/-! ex_vops.c:442 `vdelete(c)` — delete operator.

Hard case of deleting a range where both `wcursor` and `wdot` are specified
is treated as a special case of change and handled by `vchange` (although
`vchange` may pass it back if it degenerates to a full line range
delete.) -/
forward_impl vdelete := fun c => do
  if (← wdot.get).isSome then
    if (← wcursor.get).isSome then
      Vi.vchange EOF
      return
    let i ← Vi.xdw
    if i < 0 then
      return
    if (← state.get) != VISUAL then
      vgoto (← LINE 0) 0
      discard <| vputchar (ch '@')
    wdot.set (some (← dot.get))
    vremote i .delete 0
    setNotenam (b!"delete")
    DEL.modify (·.setIfInBounds 0 0)
    killU
    vreplace (← vcline.get) i 0
    match (← wdot.get) with
    | some wd =>
      if wd > (← dol.get) then
        vcline.modify (· - 1)
    | none => pure ()
    vrepaint none
    return
  if ptrLt0 (← wcursor.get) then
    wcursor.set (some 0)
  if (← cursor.get) == (← wcursor.get) then
    beep
    return
  let i ← vdcMID
  let mut cp := (← cursor.get).getD 0
  setDEL
  lbCP cp ((← wcursor.get).getD 0)
  let lb ← linebuf.get
  if cp > 0 && (lbAt lb cp == 0 || c == ch '#') then
    cp := cp - 1
  if (← state.get) == HARDOPEN then
    bleep i cp
    cursor.set (some cp)
    return
  let cu := (← cursor.get).getD 0
  physdc (← column (some (cu + (← skipleftI lb cu)))) i
  setDEPTH (← vcline.get) 0
  discard <| vreopen (← LINE (← vcline.get)) (← lineDOT) (← vcline.get)
  vsyncCL
  vsetcurs cp

/-- ex_vops.c:656 label `smallchange` of `vchange` — the rest of this is just
low level hacking on changes of small numbers of characters. -/
private def vchange_small : ViM Unit := do
  if ptrLt0 (← wcursor.get) then
    wcursor.set (some 0)
  if (← cursor.get) == (← wcursor.get) then
    beep
    return
  let mut i ← vdcMID
  let cp := (← cursor.get).getD 0
  if (← state.get) != HARDOPEN then
    vfixcurs
  -- Put out the \\'s indicating changed text in hardcopy, or mark the end
  -- of the change with $ if not hardcopy.
  if (← state.get) == HARDOPEN then
    bleep i cp
  else
    let wc := (← wcursor.get).getD 0
    vcursbef wc
    let lb ← linebuf.get
    let d ← skipleftI lb wc
    -- nextc(c, &wcursor[d], n)
    let mut c : Int := 0
    if wc + d ≥ 0 then
      c := (← nextc lb (wc + d).toNat).1
    if (← colsc c) > 1 then
      discard <| putchar (ch ' ')
    discard <| putchar (ch '$')
    i ← cindent
  -- Remember the deleted text for possible put, and then prepare and
  -- execute the input portion of the change.
  cursor.set (some cp)
  setDEL
  lbCP cp ((← wcursor.get).getD 0)
  if (← state.get) != HARDOPEN then
    vcursaft (cp - 1)
    doomed.set (i - (← cindent))
  else
    doomed.set 0
  prepapp
  vappend (ch 'c') 1 0

/-! ex_vops.c:502 `vchange(c)` — change operator.

In a single line we mark the end of the changed area with '$'.  On multiple
whole lines, we clear the lines first.  Across lines with both `wcursor` and
`wdot` given, we delete and sync then append (but one operation for undo). -/
forward_impl vchange := fun c => do
  if (← wdot.get).isSome then
    -- Change/delete of lines or across line boundaries.
    let cnt ← Vi.xdw
    if cnt < 0 then
      return
    getDOT
    if (← wcursor.get).isSome && cnt == 1 then
      -- Not really.
      wdot.set none
      if c == EOF then
        Vi.vdelete c
        return
      vchange_small
      return
    let mut ind : Int := 0
    if (← cursor.get).isSome && (← wcursor.get).isSome then
      -- Across line boundaries, but not necessarily whole lines.
      -- Construct what will be left.
      let cu := (← cursor.get).getD 0
      let wc := (← wcursor.get).getD 0
      -- *cursor = 0; strcpy(genbuf, linebuf);
      if cu ≥ 0 then
        linebuf.modify (ctrunc · cu.toNat)
      genbuf.set (cstr (← linebuf.get))
      getline ((← fendcore.get).getD ((← wdot.get).getD 0) 0)
      -- `wcursor` may lie behind the terminator of the line just fetched: a
      -- word step whose last segment starts on the NUL of a line (after the
      -- previous step skipped that line's blanks) and finds a NUL behind it
      -- stops one byte past the terminator (ex_voper.c:849-853).  The reference
      -- then read the stale bytes there (fix28: `3dw` on `ltaed` / TAB SP / SP /
      -- `lvtool 0` kept `aed`).  lean-vi 1.0.6 (D-084): nothing follows such a
      -- range; the tail starts at the terminator.
      let lb ← linebuf.mem
      let g ← genbuf.get
      let tail := changeTail lb wc.toNat
      let limit ← LBSIZE.get
      if g.size + tail.size > limit - 2 then
        getDOT
        beep
        return
      -- strcat(genbuf, wcursor);
      genbuf.set (g ++ tail)
      if c == EOF then
        let g ← genbuf.get
        if cget g (← vpastwh g 0) == 0 then
          -- Although this is a delete spanning line boundaries, what would
          -- be left is all white space, so take it all away.
          wcursor.set none
          getDOT
          op.set 0
          notpart (← lastreg.get)
          notpart (ch '1')
          Vi.vdelete c
          return
      ind := -1
    else if c == EOF && (← wcursor.get).isNone then
      Vi.vdelete c
      return
    else
      -- We are just substituting text for whole lines, so determine the
      -- first autoindent.
      if (← value LISP) != 0 && (← value AUTOINDENT) != 0 then
        ind ← lindent (← dot.get)
      else
        ind ← whitecnt (← linebuf.get)
    let i ← if (← vcline.get) ≥ 0 then LINE (← vcline.get) else WTOP.get
    -- Delete the lines from the buffer, and remember how the partial stuff
    -- came about in case we are told to put.
    let addr ← dot.get
    vremote cnt .delete 0
    Vi.setpk
    setNotenam (b!"delete")
    if c != EOF then
      setNotenam (b!"change")
    -- If DEL[0] were nonzero, put would put it back rather than the
    -- deleted lines.
    DEL.modify (·.setIfInBounds 0 0)
    if cnt > 1 then
      killU
    -- Now hack the screen image coordination.
    vreplace (← vcline.get) cnt 0
    wdot.set none
    discard <| noteit false
    vcline.modify (· - 1)
    if addr ≤ (← dol.get) then
      dot.modify (· - 1)
    -- If this is a across line delete/change, cursor stays where it is;
    -- just splice together the pieces of the new line.  Otherwise generate
    -- a autoindent after a S command.
    if ind ≥ 0 then
      -- *genindent(ind) = 0;
      let e ← genindent ind
      genbuf.modify (ctrunc · e)
      vdoappend (cstr (← genbuf.get))
    else
      vmcurs.set (← cursor.get)
      strcLIN (cstr (← genbuf.get))
      vdoappend (cstr (← linebuf.get))
    -- Indicate a change on hardcopies by erasing the current line.
    if c != EOF && (← state.get) != VISUAL && (← state.get) != HARDOPEN then
      let oldhold ← hold.get
      hold.modify (· ||| HOLDAT)
      vclrlin i (← dot.get)
      hold.set oldhold
    -- Open the line (logically) on the screen, and update the screen tail.
    -- Unless we are really a delete go off and gather up inserted
    -- characters.
    vcline.modify (· + 1)
    if (← vcline.get) < 0 then
      vcline.set 0
    vopen (← dot.get) i
    vsyncCL
    discard <| noteit true
    if c != EOF then
      if ind ≥ 0 then
        cursor.set (some 0)
        linebuf.set ByteArray.empty
        vfixcurs
      else
        ind := 0
        vcursat ((← cursor.get).getD 0)
      vappend (ch 'x') 1 ind
      return
    -- if (*cursor == 0 && cursor > linebuf)
    --     cursor += skipleft(linebuf, cursor);
    let cu := (← cursor.get).getD 0
    let lb ← linebuf.get
    if lbAt lb cu == 0 && cu > 0 then
      cursor.set (some (cu + (← skipleftI lb cu)))
    vrepaint (← cursor.get)
    return
  vchange_small

/-- ex_vops.c:724 the body of `voOpen` between the two `sigprocmask`
calls. -/
private def voOpen_body (c0 : Int) (cnt : Int) : ViM Unit := do
  let mut c := c0
  let mut ind : Int := 0
  vsave
  setLAST
  if (← value AUTOINDENT) != 0 then
    ind ← whitecnt (← linebuf.get)
  -- FIX13: `O` with `dot == zero` makes `dot = zero - 1` (see
  -- `appendedBelowZero`); the cell stays at `zero`.
  let below := c == ch 'O' && (← dot.get) == (← zero.get)
  if c == ch 'O' then
    vcline.modify (· - 1)
    dot.modify (· - 1)
    if (← dot.get) > (← zero.get) then
      getDOT
  if (← value AUTOINDENT) != 0 then
    if (← value LISP) != 0 then
      let d ← dot.get
      ind ← lindent (if below then d else d + 1)
  killU
  prepapp
  if below then
    -- prepapp with addr1 = zero - 1: unddel = zero - 1, addr1 = undap1 = undap2 = zero
    let z ← zero.get
    addr1.set (some z)
    if (← FIXUNDO) then
      unddel.set ((z : Int) - 1)
      setUndap1 z
      setUndap2 (z : Int)
  if (← FIXUNDO) then
    vundkind.set VMANY
  if (← state.get) != VISUAL then
    c := (← WBOT.get) + 1
  else
    let vcl ← vcline.get
    if vcl < 0 then
      c := (← WTOP.get) - cnt
    else
      c := (← LINE vcl) + (← DEPTH vcl)
    if c < (← ZERO.get) then
      c ← ZERO.get
    let i := (← LINE (vcl + 1)) - c
    if i < cnt && c ≤ (← WBOT.get) && ((← AL.get).isNone || (← DL.get).isNone) then
      vinslin c (cint32 (cnt - i)) vcl    -- `int`: wraps
  -- *genindent(ind) = 0;
  let e ← genindent ind
  genbuf.modify (ctrunc · e)
  let odol ← dol.get
  vdoappend (cstr (← genbuf.get))
  if below then
    appendedBelowZero ((← dol.get) - odol).toNat
  vcline.modify (· + 1)
  let oldhold ← hold.get
  hold.modify (· ||| HOLDROL)
  vopen (← dot.get) c
  hold.set oldhold
  if (← value SLOWOPEN) != 0 then
    -- Oh, so lazy!
    vscrap
  else
    vsync1 (← LINE (← vcline.get))
  cursor.set (some 0)
  linebuf.set ByteArray.empty
  vappend (ch 'o') 1 ind

/-! ex_vops.c:724 `voOpen(c, cnt)` — open new lines.

Tricky thing here is slowopen.  This causes display updating to be held off
so that 300 baud dumb terminals don't lose badly.  This also suppressed
counts, which otherwise say how many blank space to open up.  Counts are also
suppressed on intelligent terminals.  Actually counts are obsoleted, since if
your terminal is slow you are better off with slowopen.

Signals.  The reference blocks SIGWINCH around the body
(`sigprocmask(SIG_BLOCK, …)` … `sigprocmask(SIG_SETMASK, &oset, NULL)`).  The
port blocks the signal in the native layer (`Sys.sigmask`), so its arrival is
not recorded before the block is lifted; SIGWINCH is never blocked on entry
(the only other user of the mask, `vappend`, restores it), hence "restore
`oset`" is "unblock".  A signal that became pending meanwhile is delivered in
C at the moment of unblocking, which runs `onwinch`; the port has a poll
point (`pollsig`) there.  When the body is left by an error, the C
`siglongjmp` restores the signal mask of the `sigsetjmp` site (SIGWINCH
unblocked) and the pending handler runs before the error handler gets
control; the port unblocks, polls and then lets the error pass. -/
forward_impl voOpen := fun c cnt0 => do
  let mut cnt := cnt0
  if (← value SLOWOPEN) != 0 || ((← value REDRAW) != 0 && (← AL.get).isSome && (← DL.get).isSome) then
    cnt := 1
  discard <| Sys.sigmask 0 Sys.SIGWINCH
  try
    voOpen_body c cnt
  catch
    | .exit code => throw (.exit code)
    | e =>
      discard <| Sys.sigmask 1 Sys.SIGWINCH
      pollsig
      throw e
  discard <| Sys.sigmask 1 Sys.SIGWINCH
  pollsig

/-- ex_vops.c:800 `vshnam` — `char vshnam[2] = { 'x', 0 }`: name buffer for
the shift notification (`notenam` points to it after a shift). -/
initialize vshnam : Cell ByteArray ← Cell.new (b!"x")

/-! ex_vops.c:804 `vshftop(unused)` — `>` `<` and `=` shift operators.

Note that `=`, which aligns lisp, is just a ragged sort of shift, since it
never distributes text between lines. -/
forward_impl vshftop := fun _unused => do
  let cnt ← Vi.xdw
  if cnt < 0 then
    return
  let addr ← dot.get
  vremote cnt .vshift 0
  -- vshnam[0] = op; notenam = vshnam;
  let o := ((← op.get) % 256).toNat.toUInt8
  vshnam.set (if o == 0 then ByteArray.empty else ByteArray.empty.push o)
  setNotenam (← vshnam.get)
  dot.set addr
  vreplace (← vcline.get) cnt cnt
  if (← state.get) == HARDOPEN then
    vcnt.set 0
  vrepaint none

/-- ex_vops.c:837 `cuxb` — `cell cuxb[UXBSIZE + 2]`, a local array of
`vfilter` holding the cell form of the last filter command.

UB-VOPS-1: when a `!` operator is repeated (`vglobp` set), the reference
points `vglobp` at this array *before* anything is stored in it during that
call, i.e. it replays whatever the stack still holds from the previous call
of `vfilter` (where `str2cell(cuxb, uxb)` stored the command), partly
overwritten by the calls made in between — measured on the frozen build:
`!!tr a-z A-Z`, `j`, `.` runs `tr a…` followed by varying garbage bytes.
Narrow decision: the array is kept across calls (the evident intent, and what
the reference does when the stack has not been clobbered), initially
empty. -/
initialize vfilter_cuxb : Cell (Array Int) ← Cell.new #[]

/-! ex_vops.c:830 `vfilter(unused)` — `!`: filter portions of the buffer
through unix commands.  `d` is a C `short`. -/
forward_impl vfilter := fun _unused => do
  let cnt ← Vi.xdw
  if cnt < 0 then
    return
  if (← vglobp.get).isSome then
    vglobp.set (some (CellPtr.ofCells (← vfilter_cuxb.get)))
  if (← readecho (ch '!')) then
    return
  let oglobp ← globp.get
  -- globp = genbuf + 1;
  globp.set (some { buf := cstr (← genbuf.get), pos := 1 })
  let d := cshort (← peekc.get)
  ungetchar 0
  vcatch.set true
  let ok ← try
      fixech
      unix0 false
      vfilter_cuxb.set (← str2cell (← uxb.get))
      pure true
    catch
      | .vreset => pure false
      | e => throw e
  if !ok then
    vcatch.set false
    splitw.set 0
    ungetchar d
    vrepaint (← cursor.get)
    globp.set oglobp
    return
  vcatch.set false
  ungetchar d
  globp.set oglobp
  let addr ← dot.get
  vcatch.set true
  let ok2 ← try
      vgoto (← WECHO.get) 0
      flusho
      vremote cnt .filter 2
      pure true
    catch
      | .vreset => pure false
      | e => throw e
  if !ok2 then
    vcatch.set false
    vdirty 0 (← TLINES.get)
  vcatch.set false
  if (← dot.get) == (← zero.get) && (← dol.get) > (← zero.get) then
    dot.set (← one.get)
  splitw.set 0
  setNotenam ByteArray.empty
  -- BUG: we shouldn't be depending on what undap2 and undap1 are, since we
  -- may be inside a macro.  What's really wanted is the number of lines we
  -- read from the filter.  However, the mistake will be an overestimate so
  -- it only results in extra work, it shouldn't cause any real screwups.
  vreplace (← vcline.get) cnt (((← undap2.get) : Int) - ((← undap1.get) : Int))
  dot.set addr
  if (← dot.get) > (← dol.get) then
    dot.modify (· - 1)
    vcline.modify (· - 1)
  vrepaint none

/-! ex_vops.c:900 `xdw()` — exchanges `dot` and `wdot` if appropriate and
also checks that `wdot` is reasonable.  Its name comes from xchange dotand
wdot. -/
forward_impl xdw := do
  match (← wdot.get) with
  | none =>
    beep
    return -1
  | some w =>
    if w < (← one.get) || w > (← dol.get) then
      beep
      return -1
  vsave
  setLAST
  let d ← dot.get
  let wd := (← wdot.get).getD 0
  if d > wd || (d == wd && (← wcursor.get).isSome && ptrGt (← cursor.get) (← wcursor.get)) then
    vcline.modify (· - ((d : Int) - (wd : Int)))
    dot.set wd
    wdot.set (some d)
    let cp ← cursor.get
    cursor.set (← wcursor.get)
    wcursor.set cp
  -- If a region is specified but wcursor is at the begining of the last
  -- line, then we move it to be the end of the previous line (actually off
  -- the end).
  let wd := (← wdot.get).getD 0
  if (← cursor.get).isSome && (← wcursor.get) == some 0 && wd > (← dot.get) then
    wdot.set (some (wd - 1))
    getDOT
    let lb ← linebuf.get
    if ((← vpastwh lb 0) : Int) ≥ (← cursor.get).getD 0 then
      wcursor.set none
    else
      getline ((← fendcore.get).getD (wd - 1) 0)
      wcursor.set (some (strend (← linebuf.get) : Int))
      getDOT
    -- Should prepare in caller for possible dot == wdot.
  let cnt : Int := (((← wdot.get).getD 0 : Nat) : Int) - ((← dot.get) : Int) + 1
  if (← vreg.get) != 0 then
    vremote cnt .YANKreg (← vreg.get)
  -- Kill buffer code.  If delete operator is c or d, then save the region
  -- in numbered buffers.
  --
  -- BUG: This may be somewhat inefficient due to the way named buffer are
  -- implemented, necessitating some optimization.
  vreg.set 0
  if any (← op.get) (b!"cd") then
    vremote cnt .YANKreg (ch '1')
  return cnt

/-! ex_vops.c:973 `vshift(unused)` — routine for `vremote` to call to
implement shifts. -/
forward_impl vshift := fun _unused => do
  shift (← op.get) 1

/-! ex_vops.c:984 `vrep(cnt)` — replace a single character with the next
input character.  A funny kind of insert. -/
forward_impl vrep := fun cnt => do
  let cu := (← cursor.get).getD 0
  if cnt > (cstrlenFrom (← linebuf.get) cu.toNat : Int) then
    beep
    return
  showmode (ch 'r')
  let i ← column (some (cu + cnt - 1))
  vcursat ((← cursor.get).getD 0)
  doomed.set (i - (← cindent))
  if (← vglobp.get).isNone then
    let c ← getesc
    if c == 0 then
      showmode 0
      vfixcurs
      return
    ungetkey c
  let lb ← linebuf.get
  vutmp.set (cstr lb)
  if (← FIXUNDO) then
    vundkind.set VCHNG
  let cu := (← cursor.get).getD 0
  let mut w := cu
  wcursor.set (some w)
  /- The count test above compares with the BYTE length: in a multibyte
  locale a count between the character count and the byte count makes the
  loop step past the terminator, and CP copies whatever older lines left
  behind it (D-008 class 2).  Both read the raw memory image; in front of
  the terminator it equals the line. -/
  let mem ← linebuf.mem
  let mut k : Int := 0
  while k < cnt do
    -- wcursor += skipright(cursor, wcursor);
    w := w + (← skipright mem cu.toNat w.toNat)
    wcursor.set (some w)
    k := k + 1
  vUD1.set cu
  vUD2.set w
  -- CP(cursor, wcursor);
  linebuf.set (lb.extract 0 cu.toNat ++ cstrFrom mem w.toNat)
  prepapp
  vappend (ch 'r') cnt 0
  pushLast ((← INS.get).getD 0 0)
  setLAST

/-! ex_vops.c:1027 `vyankit(unused)` — yank.

Yanking to string registers occurs for free (essentially) in the routine
`xdw()`. -/
forward_impl vyankit := fun _unused => do
  if (← wdot.get).isSome then
    let cnt ← Vi.xdw
    if cnt < 0 then
      return
    vremote cnt .yank 0
    Vi.setpk
    setNotenam (b!"yank")
    if (← FIXUNDO) then
      vundkind.set VNONE
    DEL.modify (·.setIfInBounds 0 0)
    wdot.set none
    if (← notecnt.get) ≤ (← vcnt.get) - (← vcline.get) && (← notecnt.get) < (← value REPORT) then
      notecnt.set 0
    vrepaint (← cursor.get)
    return
  takeout .DEL

/-! ex_vops.c:1059 `setpk()` — set pkill variables so a put can know how to
put back partial text.  This is necessary because undo needs the complete
line images to be saved, while a put wants to trim the first and last lines.
The compromise is for put to be more clever. -/
forward_impl setpk := do
  if (← wcursor.get).isSome then
    let cu ← cursor.get
    let wc ← wcursor.get
    pkill.set #[cu, wc]

/-! ex_vops.c:1073 `vkillDEL()` — kill the last deleted part of a line so
that "p" does not put it back.  This is to be called from ex commands that
delete some text. -/
forward_impl vkillDEL := do
  DEL.modify (·.setIfInBounds 0 0)

end Vi
