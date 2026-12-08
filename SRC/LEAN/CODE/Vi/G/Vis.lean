/-
Global state, constants and macros of `ex_vis.h` — open and visual mode.

There are actually 4 major states in open/visual modes.  These are visual,
crt open (where the cursor can move about the screen and the screen can
scroll and be erased), one line open (on dumb glass-crt's like the adm3), and
hardcopy open (for everything else).  The basic state is given by `bastate`,
and the current state by `state`, since we can be in pseudo-hardcopy mode if
we are on an adm3 and the line is longer than 80.

Representation summary (the conventions of the visual-layer headers
`Vi.H.ExV*` are followed)
* **Pointers into `linebuf`** (`cursor`, `wcursor`, `vUNDcurs`, `vmcurs`,
  `vcolbp`, `ncols[]`) are `Option Int` byte offsets relative to `linebuf[0]`:
  `none` is the null pointer the reference really stores (`cursor = 0`
  ex_vmain.c:856, `wcursor = 0`), and the offset is an `Int` because
  `linebuf - 1` is a legal value of `wcursor` (ex_voper.c:869).
* **`line *`** (`wdot`, `vUNDdot`) are `Option Nat` indices into `fendcore`
  (`none` = `NOLINE`).
* **The screen image.**  `vtube0` is the single block of cells the reference
  calls `atube` (ex_v.c:129) and addresses through `vtube0`; a `cell *` into
  the image is a flat `Nat` index into it.  `vtube` is the table of row
  pointers: `vtube[l]` is `some off`, the flat index of the first cell of
  physical line `l`, or `none` for a null row.  Rows are shuffled by
  permuting `vtube` (scrolls, insert/delete line) and the insert code
  indexes `vtube0` linearly across row boundaries, exactly as in C.  Cells
  are updated in place with `vtube0.modify`/`vtube_set` — never copy the
  store.
* **Cell strings** (`DEL`, `INS`, `lastcmd`, `workcmd`) are `Array Int` of
  the C capacity, zero filled; the string ends at the first 0 cell.
  `vglobp` walks cell strings with varying storage (`INS`, `DEL`, `lastcmd`,
  locals and constants) and is an `Option CellPtr` (snapshot + position, like
  `CPtr` for `globp`); `lastcp` only ever points into `workcmd` and is a
  `Nat` index.
* `vutmp` is a pointer in C (to the tail of the screen block); here it is the
  buffer itself.
* `bool`s holding only 0/1 are `Bool`; `splitw` (incremented, nests),
  `gobblebl` (3, counted down), `hold` (bit set) are `Int`.

Omitted (with reason)
* `beep` (ex_vis.h:326) — alias of the function `obeep` (ex_vput.c).
* `vputp` (ex_vis.h:328) — `tputs(cp, cnt, vputch)`; `vputc` (ex_vis.h:329) —
  `putch(c)`: both need functions of the .c files and are declared in
  `Vi.H.ExVput`.
* `var` — C plumbing.
* Not in ex_vis.h: `vUA1`, `vUA2`, `vUD1`, `vUD2` (ex_vops.c:108, declared in
  `Vi.H.ExVops`), `forbid` (a local macro of ex_vmain.c/ex_voper.c), `atube`
  (ex_v.c:129, the store behind `vtube0`).
-/
import CODE.Vi.Basic
import CODE.Vi.CStr
import CODE.Vi.G.Tune
import CODE.Vi.G.Ex
import CODE.Vi.G.Tty

namespace Vi

/-! ### States (ex_vis.h:95-100) -/

/-- ex_vis.h:96 `VISUAL` — value of `bastate`/`state`. -/
def VISUAL : Int := 0
/-- ex_vis.h:97 `CRTOPEN` — value of `bastate`/`state`. -/
def CRTOPEN : Int := 1
/-- ex_vis.h:98 `ONEOPEN` — value of `bastate`/`state`. -/
def ONEOPEN : Int := 2
/-- ex_vis.h:99 `HARDOPEN` — value of `bastate`/`state`. -/
def HARDOPEN : Int := 3

/-- ex_vis.h:100 `bastate` — the basic state (one of `VISUAL` … `HARDOPEN`). -/
initialize bastate : Cell Int ← Cell.new 0

/-- ex_vis.h:100 `state` — the current state (one of `VISUAL` … `HARDOPEN`). -/
initialize state : Cell Int ← Cell.new 0

/-! ### Maximum screen size in visual mode, dynamically set as needed
(ex_vis.h:105-107; `tubesizes`, ex_v.c:135) -/

/-- ex_vis.h:105 `TUBELINES` — number of entries of `vtube` (`TLINES`). -/
initialize TUBELINES : Cell Int ← Cell.new 0

/-- ex_vis.h:106 `TUBECOLS` — maximum line length (`max 160 TCOLUMNS`). -/
initialize TUBECOLS : Cell Int ← Cell.new 0

/-- ex_vis.h:107 `TUBESIZE` — number of screen cells (`TLINES * TCOLUMNS`);
the store `vtube0` has `TUBESIZE + LBSIZE` cells. -/
initialize TUBESIZE : Cell Int ← Cell.new 0

/-! ### Window (ex_vis.h:109-135)

The screen in visual and crtopen is of varying size; the basic window has
top `basWTOP` and `basWLINES` lines are thereby implied.  The current window
(which may have grown from the basic size) has top `WTOP` and `WLINES` lines.
The top line of the window is `WTOP`, and the bottom line `WBOT`.  The line
`WECHO` is used for messages, search strings and the like.  If `WBOT==WECHO`
then we are in ONEOPEN or HARDOPEN and there is no way back to the line we
were on if we go to `WECHO`.  There are `WCOLS` columns per line. -/

/-- ex_vis.h:122 `basWTOP` — top of the basic window. -/
initialize basWTOP : Cell Int ← Cell.new 0
/-- ex_vis.h:123 `basWLINES` — number of lines of the basic window. -/
initialize basWLINES : Cell Int ← Cell.new 0
/-- ex_vis.h:124 `WTOP` — top line of the current window. -/
initialize WTOP : Cell Int ← Cell.new 0
/-- ex_vis.h:125 `WBOT` — bottom line of the current window. -/
initialize WBOT : Cell Int ← Cell.new 0
/-- ex_vis.h:126 `WLINES` — number of lines of the current window. -/
initialize WLINES : Cell Int ← Cell.new 0
/-- ex_vis.h:127 `WCOLS` — columns per line (1000 = unknown, ex_v.c:469). -/
initialize WCOLS : Cell Int ← Cell.new 0
/-- ex_vis.h:128 `WECHO` — the line used for messages, search strings etc. -/
initialize WECHO : Cell Int ← Cell.new 0

/-- ex_vis.h:135 `splitw` — when we are dealing with the echo area we
consider the window to be "split" and set this variable.  `Int`: the
reference increments it (`splitw++`, nested uses) and tests `splitw == 0`. -/
initialize splitw : Cell Int ← Cell.new 0

/-! ### Per-line screen information (ex_vis.h:137-162) -/

/-- ex_vis.h:145 `struct vlinfo` — information about each line currently on
the screen: the y coordinate associated with the line, the printing depth of
the line (0 indicates unknown), and a mask which indicates whether the line
is "unclean". -/
structure Vlinfo where
  /-- Y coordinate -/
  vliny : Int := 0
  /-- Depth of displayed line -/
  vdepth : Int := 0
  /-- Is line potentially dirty ? (`VDIRT`, `VLONG`) -/
  vflags : Int := 0
  deriving Inhabited, BEq, Repr

/-- ex_vis.h:150 `vlinfo` — the table of `Vlinfo`, indexed by logical screen
line; `TUBELINES + 2` entries once `tubesizes` (ex_v.c:150) has allocated it
(empty = the C null pointer before that).  `malloc`ed, i.e. uninitialised, in
C; allocate zero-filled. -/
initialize vlinfo : Cell (Array Vlinfo) ← Cell.new #[]

/-- ex_vis.h:152 `DEPTH(c)` (read) — `vlinfo[c].vdepth`; 0 outside the table. -/
@[inline] def DEPTH (c : Int) : ViM Int := do
  if c < 0 then return 0
  return ((← vlinfo.get).getD c.toNat {}).vdepth

/-- ex_vis.h:152 `DEPTH(c) = v`; ignored outside the table.  The fields of
`struct vlinfo` are `short`s: every store keeps the low 16 bits (`cshort`;
a count can reach them, e.g. `vopenup`'s `vliny += cnt`). -/
@[inline] def setDEPTH (c : Int) (v : Int) : ViM Unit := do
  if c ≥ 0 then
    vlinfo.modify fun a => a.modify c.toNat fun e => { e with vdepth := cshort v }

/-- ex_vis.h:153 `LINE(c)` (read) — `vlinfo[c].vliny`; 0 outside the table. -/
@[inline] def LINE (c : Int) : ViM Int := do
  if c < 0 then return 0
  return ((← vlinfo.get).getD c.toNat {}).vliny

/-- ex_vis.h:153 `LINE(c) = v` (`short`, see `setDEPTH`); ignored outside the table. -/
@[inline] def setLINE (c : Int) (v : Int) : ViM Unit := do
  if c ≥ 0 then
    vlinfo.modify fun a => a.modify c.toNat fun e => { e with vliny := cshort v }

/-- ex_vis.h:154 `FLAGS(c)` (read) — `vlinfo[c].vflags`; 0 outside the table. -/
@[inline] def FLAGS (c : Int) : ViM Int := do
  if c < 0 then return 0
  return ((← vlinfo.get).getD c.toNat {}).vflags

/-- ex_vis.h:154 `FLAGS(c) = v` (`short`, see `setDEPTH`); ignored outside the table. -/
@[inline] def setFLAGS (c : Int) (v : Int) : ViM Unit := do
  if c ≥ 0 then
    vlinfo.modify fun a => a.modify c.toNat fun e => { e with vflags := cshort v }

/-- ex_vis.h:156 `VDIRT` — `vflags` bit: line is potentially dirty. -/
def VDIRT : Int := 1
/-- ex_vis.h:157 `VLONG` — `vflags` bit: line does not fit on a single screen. -/
def VLONG : Int := 2

/-- ex_vis.h:162 `vlcopy(i, j)` — `i = j` on `vlinfo` structures; the port
takes the two table indices: `vlinfo[i] = vlinfo[j]` (ex_vadj.c:131,565,
1080,1112). -/
@[inline] def vlcopy (i j : Int) : ViM Unit := do
  if i ≥ 0 && j ≥ 0 then
    vlinfo.modify fun a => a.setIfInBounds i.toNat (a.getD j.toNat {})

/-! ### Current line on the screen (ex_vis.h:164-171) -/

/-- ex_vis.h:170 `vcline` — the current line on the screen (index into
`vlinfo`); intimately tied to the current value of `dot`. -/
initialize vcline : Cell Int ← Cell.new 0

/-- ex_vis.h:171 `vcnt` — there are `vcnt` lines on the screen, the last
being `vcnt - 1`. -/
initialize vcnt : Cell Int ← Cell.new 0

/-! ### The screen image (ex_vis.h:173-182) -/

/-- ex_vis.h:181 `vtube` — the row pointers of the screen image: entry `l`
is the flat index into `vtube0` of the first cell of physical line `l`
(`none` = null row, lines outside `ZERO … WECHO`).  `TUBELINES` entries once
allocated by `tubesizes` (ex_v.c:151); the empty array is the C null pointer
tested by ex_vput.c:226 (`if (didphys && vtube)`). -/
initialize vtube : Cell (Array (Option Nat)) ← Cell.new #[]

/-- ex_vis.h:182 `vtube0` — the screen image: an exact image of the terminal
screen, one `cell` (`Int`: character plus `QUOTE`/`INVBIT`/`MULTICOL` bits)
per position.  In C a pointer to the block `atube` of `TUBESIZE + LBSIZE`
cells allocated by `tubesizes` (ex_v.c:152) — the port stores the block
itself (allocate it there, zero filled); the pointer value `vtube0` is flat
index 0.  `vok` (ex_v.c:477-485) lays the rows `ZERO … WECHO` out at offsets
`k * WCOLS`; the cells behind them are spare (in C they hold `vutmp`). -/
initialize vtube0 : Cell (Array Int) ← Cell.new #[]

/-- `vtube[l]` — row pointer of physical line `l` as a flat index into
`vtube0`; `none` for a null row or a line outside the table. -/
@[inline] def vtube_row (l : Int) : ViM (Option Nat) := do
  if l < 0 then return none
  return (← vtube.get).getD l.toNat none

/-- `vtube0[i]` (read) — the cell at flat index `i`; 0 outside the store. -/
@[inline] def vtube0_get (i : Nat) : ViM Int := do
  return (← vtube0.get).getD i 0

/-- `vtube0[i] = c` — in-place update of one cell; ignored outside the store. -/
@[inline] def vtube0_set (i : Nat) (c : Int) : ViM Unit :=
  vtube0.modify fun a => a.setIfInBounds i c

/-- `vtube[l][col]` (read); 0 for a null row (where C would fault) or outside
the store. -/
@[inline] def vtube_get (l col : Int) : ViM Int := do
  match ← vtube_row l with
  | some base =>
    let i := (base : Int) + col
    if i < 0 then return 0
    vtube0_get i.toNat
  | none => return 0

/-- `vtube[l][col] = c`; ignored for a null row or outside the store. -/
@[inline] def vtube_set (l col : Int) (c : Int) : ViM Unit := do
  match ← vtube_row l with
  | some base =>
    let i := (base : Int) + col
    if i ≥ 0 then
      vtube0_set i.toNat c
  | none => return ()

/-! ### Cursor (ex_vis.h:184-194)

The current cursor position within the current line is kept in `cursor`.
The current line is kept in `linebuf`.  During insertions we use the
auxiliary array `genbuf` as scratch area.  The cursor `wcursor` and `wdot`
are used in operations within/spanning lines to mark the other end of the
affected area, or the target for a motion. -/

/-- ex_vis.h:192 `cursor` — offset into `linebuf` (see the module comment);
`none` after `cursor = 0` (ex_vmain.c:856,1083,1118). -/
initialize cursor : Cell (Option Int) ← Cell.new none

/-- ex_vis.h:193 `wcursor` — offset into `linebuf` of the other end/target;
`none` = null pointer ("whole lines"); −1 = `linebuf - 1`. -/
initialize wcursor : Cell (Option Int) ← Cell.new none

/-- ex_vis.h:194 `wdot` — line of the other end/target (index into
`fendcore`); `none` = `NOLINE`. -/
initialize wdot : Cell (Option Nat) ← Cell.new none

/-! ### Undo (ex_vis.h:196-238)

Undo information is saved in a `LBSIZE` buffer at `vutmp` for changes within
the current line, or as for command mode for multi-line changes or changes
on lines no longer the current line.  The change kind `VCAPU` is used
immediately after a U undo to prevent two successive U undo's from
destroying the previous state. -/

/-- ex_vis.h:203 `VNONE` — value of `vundkind`. -/
def VNONE : Int := 0
/-- ex_vis.h:204 `VCHNG` — value of `vundkind`. -/
def VCHNG : Int := 1
/-- ex_vis.h:205 `VMANY` — value of `vundkind`. -/
def VMANY : Int := 2
/-- ex_vis.h:206 `VCAPU` — value of `vundkind`. -/
def VCAPU : Int := 3
/-- ex_vis.h:207 `VMCHNG` — value of `vundkind`. -/
def VMCHNG : Int := 4
/-- ex_vis.h:208 `VMANYINS` — value of `vundkind`. -/
def VMANYINS : Int := 5

/-- ex_vis.h:210 `vundkind` — which kind of undo - from above. -/
initialize vundkind : Cell Int ← Cell.new 0

/-- ex_vis.h:211 `vutmp` — prev line image when `VCHNG`; also borrowed as the
command buffer of `:` and `/` in visual (ex_vmain.c:1004, ex_voper.c:722).
In C a pointer set by `vok` (ex_v.c:485) to the cells behind the screen rows
of the block `atube` (at least `LBSIZE` cells, i.e. `4 * LBSIZE` bytes); the
port keeps the buffer itself. -/
initialize vutmp : Cell ByteArray ← Cell.new ByteArray.empty

/-- ex_vis.h:220 `VC_NOTINMAC` — value of `vch_mac`: not in a macro. -/
def VC_NOTINMAC : Int := 0
/-- ex_vis.h:221 `VC_NOCHANGE` — in a macro, no changes so far. -/
def VC_NOCHANGE : Int := 1
/-- ex_vis.h:222 `VC_ONECHANGE` — in a macro, one change so far. -/
def VC_ONECHANGE : Int := 2
/-- ex_vis.h:223 `VC_MANYCHANGE` — in a macro, at least 2 changes so far. -/
def VC_MANYCHANGE : Int := 3

/-- ex_vis.h:225 `vch_mac` — change state for undoing of macros - one of the
above. -/
initialize vch_mac : Cell Int ← Cell.new 0

/-- ex_vis.h:234 `vUNDcurs` — cursor just before 'U' (a saved `wcursor`,
ex_vops.c:393: offset into `linebuf`). -/
initialize vUNDcurs : Cell (Option Int) ← Cell.new none

/-- ex_vis.h:235 `vUNDdot` — the line address of line saved in `vUNDsav`
(index into `fendcore`); `none` = `NOLINE` (`killU`). -/
initialize vUNDdot : Cell (Option Nat) ← Cell.new none

/-- ex_vis.h:236 `vUNDsav` — grabbed initial "*dot" (a `line` value). -/
initialize vUNDsav : Cell Nat ← Cell.new 0

/-- ex_vis.h:238 `killU()` — `vUNDdot = NOLINE`. -/
@[inline] def killU : ViM Unit := vUNDdot.set none

/-! ### Hold (ex_vis.h:240-275)

There are a number of cases where special behaviour is needed from deeply
nested routines.  This is accomplished by setting the bits of `hold`, which
acts to change the state of the general visual editing behaviour in specific
ways. -/

/-- ex_vis.h:266 `hold` — bit set of `HOLDAT` … `HOLDWIG`. -/
initialize hold : Cell Int ← Cell.new 0

/-- ex_vis.h:267 `holdupd` — hold off update when echo line is too long
(0, 1, 2 or 3: ex_vadj.c:461,698,918). -/
initialize holdupd : Cell Int ← Cell.new 0

/-- ex_vis.h:269 `HOLDAT` — prevents the clreol routines from putting out @'s
or ~'s on empty lines. -/
def HOLDAT : Int := 1
/-- ex_vis.h:270 `HOLDDOL` — prevents the reopen routine from putting a '$'
at the end of a reopened line in list mode. -/
def HOLDDOL : Int := 2
/-- ex_vis.h:271 `HOLDROL` — prevents spurious blank lines when scrolling in
hardcopy open mode. -/
def HOLDROL : Int := 4
/-- ex_vis.h:272 `HOLDQIK` — prevents the fake insert mode during repeated
commands. -/
def HOLDQIK : Int := 8
/-- ex_vis.h:273 `HOLDPUPD` — prevents updating of the physical screen image
when mucking around while in insert mode. -/
def HOLDPUPD : Int := 16
/-- ex_vis.h:274 `HOLDECH` — prevents clearing of the echo area while rolling
the screen backwards. -/
def HOLDECH : Int := 32
/-- ex_vis.h:275 `HOLDWIG` -/
def HOLDWIG : Int := 64

/-! ### Miscellaneous variables (ex_vis.h:277-317) -/

/-- A `cell *` that walks a 0-terminated cell string whose storage varies
(`vglobp`): `buf` is the string as it was when the pointer was assigned
(cells at or after `buf.size`, and after the first 0, read as the
terminator), `pos` the current index.  See `CPtr` for the aliasing note; the
reference never modifies `INS`, `DEL` or `lastcmd` while `vglobp` reads them
(`addtext`, `setLAST` and `setBUF` are no-ops or not reached then). -/
structure CellPtr where
  /-- the cell string pointed into -/
  buf : Array Int
  /-- current index (`p - base`) -/
  pos : Nat := 0
  deriving Inhabited

namespace CellPtr

/-- Pointer to the start of the cell string `s`. -/
@[inline] def ofCells (s : Array Int) : CellPtr := { buf := s, pos := 0 }

/-- `*p` (0 at the terminator). -/
@[inline] def peek (p : CellPtr) : Int := p.buf.getD p.pos 0

/-- `p[i]` for a possibly negative `i` (`vglobp[-2]`, ex_vops2.c:990); 0
outside the string. -/
@[inline] def get (p : CellPtr) (i : Int) : Int :=
  let j := (p.pos : Int) + i
  if j < 0 then 0 else p.buf.getD j.toNat 0

/-- `p + 1`. -/
@[inline] def next (p : CellPtr) : CellPtr := { p with pos := p.pos + 1 }

end CellPtr

/-- ex_vis.h:280 `CDCNT` — count of ^D's in insert on this line. -/
initialize CDCNT : Cell Int ← Cell.new 0

/-- ex_vis.h:281 `DEL` — last deleted text: `cell[VBSIZE]`, 0-terminated
(`DEL[0] == 0` = empty; first cell `OVERBUF` = overflowed). -/
initialize DEL : Cell (Array Int) ← Cell.new (Array.replicate VBSIZE 0)

/-- ex_vis.h:282 `HADUP` — this insert line started with ^ then ^D.
Strictly 0/1 (`HADUP = 1 - HADZERO` is a negation, ex_vops2.c:981). -/
initialize HADUP : Cell Bool ← Cell.new false

/-- ex_vis.h:283 `HADZERO` — this insert line started with 0 then ^D. -/
initialize HADZERO : Cell Bool ← Cell.new false

/-- ex_vis.h:284 `INS` — last inserted text: `cell[VBSIZE]`, 0-terminated
(first cell `OVERBUF` = overflowed, not repeatable). -/
initialize INS : Cell (Array Int) ← Cell.new (Array.replicate VBSIZE 0)

/-- ex_vis.h:285 `Vlines` — number of file lines "before" vi command. -/
initialize Vlines : Cell Int ← Cell.new 0

/-- ex_vis.h:286 `Xcnt` — external variable holding last cmd's count. -/
initialize Xcnt : Cell Int ← Cell.new 0

/-- ex_vis.h:287 `Xhadcnt` — last command had explicit count? -/
initialize Xhadcnt : Cell Bool ← Cell.new false

/-- ex_vis.h:288 `ZERO` — first physical line backed by the screen image
(`TLINES - TUBESIZE / WCOLS`, clamped at 0; ex_v.c:446). -/
initialize ZERO : Cell Int ← Cell.new 0

/-- ex_vis.h:289 `dir` — direction for search (+1 or -1). -/
initialize dir : Cell Int ← Cell.new 0

/-- ex_vis.h:290 `doomed` — display chars right of cursor to be killed. -/
initialize doomed : Cell Int ← Cell.new 0

/-- ex_vis.h:291 `gobblebl` — wrapmargin space generated nl, eat a space.
`Int`: set to 3 (ex_vops2.c:857) and counted down (ex_vops2.c:644). -/
initialize gobblebl : Cell Int ← Cell.new 0

/-- ex_vis.h:292 `hadcnt` — (almost) internal to vmain(). -/
initialize hadcnt : Cell Bool ← Cell.new false

/-- ex_vis.h:293 `heldech` — we owe a clear of echo area. -/
initialize heldech : Cell Bool ← Cell.new false

/-- ex_vis.h:294 `insmode` — are in character insert mode. -/
initialize insmode : Cell Bool ← Cell.new false

/-- ex_vis.h:295 `lastcmd` — chars in last command: `cell[5]`, 0-terminated. -/
initialize lastcmd : Cell (Array Int) ← Cell.new (Array.replicate 5 0)

/-- ex_vis.h:296 `lastcnt` — count for last command. -/
initialize lastcnt : Cell Int ← Cell.new 0

/-- ex_vis.h:297 `lastcp` — save current command here to repeat: index into
`workcmd` of the next free cell (`*lastcp++ = c`, `lastcp[-1] = 'n'`). -/
initialize lastcp : Cell Nat ← Cell.new 0

/-- ex_vis.h:298 `lasthad` — last command had a count? -/
initialize lasthad : Cell Bool ← Cell.new false

/-- ex_vis.h:299 `lastvgk` — previous input key, if not from keyboard. -/
initialize lastvgk : Cell Int ← Cell.new 0

/-- ex_vis.h:300 `lastreg` — register with last command. -/
initialize lastreg : Cell Int ← Cell.new 0

/-- ex_vis.h:301 `ncols` — cursor positions of marks: `char *ncols['z'-'a'+2]`,
27 offsets into `linebuf` (saved `cursor` values; `none` = null). -/
initialize ncols : Cell (Array (Option Int)) ← Cell.new (Array.replicate 27 none)

/-- ex_vis.h:302 `notenam` — name to be noted with change count ("join",
"delete", "yank", …).  Null in C until first set (see `notenamNull`). -/
initialize notenam : Cell ByteArray ← Cell.new ByteArray.empty

/-- Model of the C null pointer in `notenam` (D-008 class 1): true until the
first assignment.  `noteit` dereferences it (`if (*notenam)`, ex_vget.c:541)
once a count of 2 or more lines is pending, so a note before any visual
operation named its change dies from SIGSEGV (GEN.DEV.PTY.S102.I0000130:
`^\`, `pu`, `vi`, `"1p`; gdb: `noteit` ← `vrepaint` ← `vmain`).  Every store
goes through `setNotenam`. -/
initialize notenamNull : Cell Bool ← Cell.new true

/-- `notenam = s` (clears `notenamNull`). -/
@[inline] def setNotenam {m : Type → Type} [Monad m] [MonadLiftT BaseIO m] (s : ByteArray) : m Unit := do
  notenam.set s
  notenamNull.set false

/-- ex_vis.h:303 `notesgn` — change count from last command: the sign word
("more ", "fewer " or ""). -/
initialize notesgn : Cell ByteArray ← Cell.new ByteArray.empty

/-- ex_vis.h:304 `op` — operation of current command. -/
initialize op : Cell Int ← Cell.new 0

/-- ex_vis.h:305 `Peekkey` — peek ahead key. -/
initialize Peekkey : Cell Int ← Cell.new 0

/-- ex_vis.h:306 `rubble` — line is filthy (in hardcopy open), redraw! -/
initialize rubble : Cell Bool ← Cell.new false

/-- ex_vis.h:307 `vSCROLL` — number lines to scroll on ^D/^U. -/
initialize vSCROLL : Cell Int ← Cell.new 0

/-- ex_vis.h:308 `vglobp` — untyped input (e.g. repeat insert text); `none`
is the null pointer.  See `CellPtr`. -/
initialize vglobp : Cell (Option CellPtr) ← Cell.new none

/-- ex_vis.h:309 `vmacbuf` — text of visual macro, hence nonnestable.
Capacity `VBSIZE`. -/
initialize vmacbuf : Cell ByteArray ← Cell.new ByteArray.empty

/-- ex_vis.h:310 `vmacp` — like `vglobp` but for visual macros: offset into
`vmacbuf` (the only buffer it ever points into); `none` is the null pointer. -/
initialize vmacp : Cell (Option Nat) ← Cell.new none

/-- ex_vis.h:311 `vmcurs` — cursor for restore after undo d), e.g. (a saved
`cursor`: offset into `linebuf`; `none` = null). -/
initialize vmcurs : Cell (Option Int) ← Cell.new none

/-- ex_vis.h:312 `vmovcol` — column to try to keep on arrow keys. -/
initialize vmovcol : Cell Int ← Cell.new 0

/-- ex_vis.h:313 `vmoving` — are trying to keep `vmovcol`. -/
initialize vmoving : Cell Bool ← Cell.new false

/-- ex_vis.h:314 `vreg` — reg for this command (0 = none; −1 is stored by
ex_temp.c:594,599 to signal a failed register read). -/
initialize vreg : Cell Int ← Cell.new 0

/-- ex_vis.h:315 `wdkind` — liberal/conservative words?  Only tested for zero;
values are 0, 1 or 040 (`wdkind = c & ' '`, ex_voper.c:255). -/
initialize wdkind : Cell Int ← Cell.new 0

/-- ex_vis.h:316 `workcmd` — temporary for `lastcmd`: `cell[5]`. -/
initialize workcmd : Cell (Array Int) ← Cell.new (Array.replicate 5 0)

/-- ex_vis.h:317 `vcolbp` — first byte of current character in column
(offset into `linebuf`, set by `column`'s scan ex_put.c:308-310 and copied to
`cursor` ex_vput.c:308; `none` = null). -/
initialize vcolbp : Cell (Option Int) ← Cell.new none

/-! ### Macros (ex_vis.h:320-329) -/

/-- ex_vis.h:323 `INF` — "infinite" count. -/
def INF : Int := 30000

/-- ex_vis.h:324 `LASTLINE` (read) — `LINE(vcnt)`. -/
@[inline] def LASTLINE : ViM Int := do
  LINE (← vcnt.get)

/-- ex_vis.h:324 `LASTLINE = v` — `LINE(vcnt) = v` (ex_vadj.c:124,577). -/
@[inline] def setLASTLINE (v : Int) : ViM Unit := do
  setLINE (← vcnt.get) v

/-- ex_vis.h:325 `OVERBUF` — `QUOTE` (a variable): the first cell of
`INS`/`DEL` when the text overflowed the buffer. -/
@[inline] def OVERBUF : ViM Int := QUOTE.get

/-- ex_vis.h:327 `cindent()` —
`((outline - vlinfo[vcline].vliny) * WCOLS + outcol)`. -/
@[inline] def cindent : ViM Int := do
  return ((← outline.get) - (← LINE (← vcline.get))) * (← WCOLS.get) + (← outcol.get)

end Vi
