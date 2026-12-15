/-
Header of `ex_vadj.c` — management of the logical versus the physical
display: opening and redisplaying lines on the screen, use of the terminal's
insert/delete-line operations, screen clean-up after a change.

Parameter conventions: see the module comment of `Vi.H.ExV`.  In this file
`p` always is a physical screen line (index into `vtube`), `l` a logical
screen line (index into `vlinfo`, 0 = top displayed line), `cnt` a number of
lines; all are `Int` because the reference passes and compares negative
values.
-/
import CODE.Vi.Basic
import CODE.Vi.Syntax

namespace Vi

/-! File-local, not declared: none (every function of ex_vadj.c is
external). -/

forward_decl vopen : (tp : Nat) → (p : Int) → ViM Unit
/-- ex_vadj.c:103 `vopen(tp, p)` — display buffer line `tp` (line-table
index) as a new logical line at `vcline`, at physical line `p`; shifts the
`vlinfo` entries from `vcline` up by one, `vcnt++`.  May move the window top
(`WTOP`) so the line can end up elsewhere than `p`.
[original prototype: `void vopen(line *, int)`] -/
add_decl_doc vopen

forward_decl vreopen : (p : Int) → (lineno : Int) → (l : Int) → ViM Int
/-- ex_vadj.c:166 `vreopen(p, lineno, l)` — redisplay logical line `l` (whose
text is in `linebuf`) at physical line `p`, numbered `lineno` (the buffer
line number given to `pline`).  Errors with "Line too long to fit on screen"
when `p < 0`.  Result: the displayed depth of the line in physical lines.
[original prototype: `int vreopen(int, int, int)`] -/
add_decl_doc vreopen

forward_decl vglitchup : (l : Int) → (o : Int) → ViM Int
/-- ex_vadj.c:256 `vglitchup(l, o)` — make room for logical line `l` growing
(by growing the window at the top or inserting lines below it); `o` is the
offset from the first physical line of `l` where the insert will go.
Result: the physical line `LINE(l) + o` after the adjustment.
[original prototype: `int vglitchup(int, int)`] -/
add_decl_doc vglitchup

forward_decl vinslin : (p : Int) → (cnt : Int) → (l : Int) → ViM Unit
/-- ex_vadj.c:297 `vinslin(p, cnt, l)` — insert `cnt` blank lines before
physical line `p`, logically and (if the terminal can) physically; `l` is
the logical line after which the lines open up (passed to `vopenup`).
[original prototype: `void vinslin(register int, register int, int)`] -/
add_decl_doc vinslin

forward_decl vopenup : (cnt : Int) → (could : Bool) → (l : Int) → ViM Unit
/-- ex_vadj.c:377 `vopenup(cnt, could, l)` — logically open up `cnt` physical
lines after logical line `l`; `could` = the terminal did it physically
(otherwise lines are only marked dirty).
[original prototype: `void vopenup(int, int, int)`] -/
add_decl_doc vopenup

forward_decl vadjAL : (p : Int) → (cnt : Int) → ViM Unit
/-- ex_vadj.c:421 `vadjAL(p, cnt)` — adjust the screen image (`vtube` row
permutation) for `cnt` blank lines inserted before physical line `p`; clears
the echo area.  [original prototype: `void vadjAL(int, int)`] -/
add_decl_doc vadjAL

forward_decl vrollup : (dl : Int) → ViM Unit
/-- ex_vadj.c:450 `vrollup(dl)` — roll the screen up logically and
physically so that physical line `dl` becomes the bottom line.
[original prototype: `void vrollup(int)`] -/
add_decl_doc vrollup

forward_decl vup1 : ViM Unit
/-- ex_vadj.c:468 `vup1()` — `vrollup(WBOT + 1)`: roll up one line.
[original prototype: `void vup1(void)`] -/
add_decl_doc vup1

forward_decl vmoveitup : (cnt : Int) → (doclr : Bool) → ViM Unit
/-- ex_vadj.c:480 `vmoveitup(cnt, doclr)` — scroll the screen up `cnt` lines
physically; `doclr` = first clear the echo line if the terminal has standout
(to keep it from scrolling up).
[original prototype: `void vmoveitup(register int, int)`] -/
add_decl_doc vmoveitup

forward_decl vscroll : (cnt : Int) → ViM Unit
/-- ex_vadj.c:512 `vscroll(cnt)` — scroll the screen image up `cnt` lines
logically (rotates `vtube`, adjusts every `LINE`).  Errors with "Internal
error: vscroll" for `cnt < 0 || cnt > TUBELINES`.
[original prototype: `void vscroll(register int)`] -/
add_decl_doc vscroll

forward_decl vscrap : ViM Unit
/-- ex_vadj.c:542 `vscrap()` — discard logical lines that have physically
wandered off the screen (top or bottom); no-op while `splitw`.
[original prototype: `void vscrap(void)`] -/
add_decl_doc vscrap

forward_decl vrepaint : (curs : Option Int) → ViM Unit
/-- ex_vadj.c:593 `vrepaint(curs)` — repaint the screen after an arbitrary
change and put the cursor at `curs` (nullable `linebuf` offset, handed to
`vnline`: `none` = column kept by `vmoving` or first non-white); handles the
notification of large changes.
[original prototype: `void vrepaint(char *)`] -/
add_decl_doc vrepaint

forward_decl vredraw : (p : Int) → ViM Unit
/-- ex_vadj.c:685 `vredraw(p)` — fully clean up the screen from physical
line `p` down, leaving no `@` lines except at the end.  Errors with
"Internal error: vredraw" for `p < 0`.
[original prototype: `void vredraw(register int)`] -/
add_decl_doc vredraw

forward_decl vdellin : (p : Int) → (cnt : Int) → (l : Int) → ViM Unit
/-- ex_vadj.c:808 `vdellin(p, cnt, l)` — delete `cnt` physical lines starting
at physical line `p` from the display; `l` is the first affected logical
line (marked dirty instead when the terminal cannot delete lines or
`cnt < 0`; callers pass `l = -1` as well).
[original prototype: `void vdellin(int, int, int)`] -/
add_decl_doc vdellin

forward_decl vadjDL : (p : Int) → (cnt : Int) → ViM Unit
/-- ex_vadj.c:854 `vadjDL(p, cnt)` — adjust the screen image for `cnt`
physical lines deleted at physical line `p`.
[original prototype: `void vadjDL(int, int)`] -/
add_decl_doc vadjDL

forward_decl vsyncCL : ViM Unit
/-- ex_vadj.c:884 `vsyncCL()` — `vsync(LINE(vcline))`: sync the screen
starting at the current line.  [original prototype: `void vsyncCL(void)`] -/
add_decl_doc vsyncCL

forward_decl vsync : (p : Int) → ViM Unit
/-- ex_vadj.c:891 `vsync(p)` — sync the screen from physical line `p`:
`vredraw(p)` if the `redraw` option is set, else `vsync1(p)`.
[original prototype: `void vsync(register int)`] -/
add_decl_doc vsync

forward_decl vsync1 : (p : Int) → ViM Unit
/-- ex_vadj.c:905 `vsync1(p)` — the guts of a sync from physical line `p`:
like `vredraw` but lazy, willing to leave `@` lines.
[original prototype: `void vsync1(register int)`] -/
add_decl_doc vsync1

forward_decl vcloseup : (l : Int) → (cnt : Int) → ViM Unit
/-- ex_vadj.c:981 `vcloseup(l, cnt)` — subtract `cnt` physical lines from the
displayed position of every logical line after `l`.
[original prototype: `void vcloseup(int, register int)`] -/
add_decl_doc vcloseup

forward_decl vreplace : (l : Int) → (cnt : Int) → (newcnt : Int) → ViM Unit
/-- ex_vadj.c:1004 `vreplace(l, cnt, newcnt)` — rearrange the line
descriptors after `cnt` buffer lines starting at logical line `l` were
replaced by `newcnt` lines.  All three may be "ridiculous" (`l` far negative
after an undo); clears `notecnt` unless the change is noteworthy.
[original prototype: `void vreplace(int, int, int)`] -/
add_decl_doc vreplace

forward_decl sethard : ViM Unit
/-- ex_vadj.c:1143 `sethard()` — start hardcopy open: `state = HARDOPEN`,
roll up one line and print the line number prefix in number mode (no-op in
visual; suppressed by `HOLDROL`).
[original prototype: `void sethard(void)`] -/
add_decl_doc sethard

forward_decl vdirty : (base : Int) → (i : Int) → ViM Unit
/-- ex_vadj.c:1164 `vdirty(base, i)` — mark `i` logical lines starting at
logical line `base` (limited by `vcnt`) as dirty (`VDIRT`).
[original prototype: `void vdirty(register int, register int)`] -/
add_decl_doc vdirty

end Vi
