/-
Header of `ex_vput.c` — screen output of open/visual: clearing, physical
mapping of the logical cursor position, cursor motions, the insert-character
and delete-character functions of intelligent and unintelligent terminals,
control of the screen image and its updating.

Parameter conventions: see the module comment of `Vi.H.ExV`.  `y`/`l`/`p`
are physical screen lines, `x`/`col` display columns (both `Int`).  A
`cell *` into the screen image is a flat `Nat` index into `vtube0`.
-/
import CODE.Vi.Basic
import CODE.Vi.CStr
import CODE.Vi.H.ExPut

namespace Vi

/-!
File-local, not declared (owned by `Vi.ExVput`):
* the insert-mode variables `int linend, tabstart, tabend, tabsize, tabslack,
  inssiz, inscol, insmc0, insmc1, shft, slakused` (ex_vput.c:526–536) —
  external in C but referenced only inside ex_vput.c.
-/

/-- ex_vis.h:328 `#define vputp(cp, cnt) tputs(cp, cnt, vputch)` — send the
terminal capability string `cp` with padding for `cnt` affected lines,
character by character through `vputch`.  `cp` is nullable like the
capability variables of ex_tty.h (the reference calls `vputp(ED, 0)`,
`vputp(DC, …)`, `vputp(SC, 1)` … without checking; `tputs` ignores a null
string, so `none` outputs nothing).  Defined here, although the macro lives
in ex_vis.h, because it needs `tputs` (`Vi.H.ExPut`). -/
@[inline] def vputp (cp : Option ByteArray) (cnt : Int) : ViM Unit :=
  tputs cp cnt .vputch

/-- ex_vis.h:329 `#define vputc(c) putch(c)` — output one character to the
terminal; result as `putch` (ex_put.c:998).  Defined here for the same
reason as `vputp`. -/
@[inline] def vputc (c : Int) : ViM Int :=
  putch c

forward_decl vclear : ViM Unit
/-- ex_vput.c:93 `vclear()` — clear the physical screen (`CL`), reset
`outline`/`outcol`/`destline`/`destcol` and, in open/visual, the screen
image.  [original prototype: `void vclear(void)`] -/
add_decl_doc vclear

forward_decl vclrcell : (cp : Nat) → (i : Int) → ViM Unit
/-- ex_vput.c:113 `vclrcell(cp, i)` — clear memory: zero `i` cells of the
screen image starting at flat index `cp` of `vtube0` (callers pass
`vtube0` itself = 0, a row start `vtube[l]`, or `vtube[l] + col`); nothing
for `i <= 0`.  The run may span several rows (`WCOLS * (WECHO - ZERO + 1)`).
[original prototype: `void vclrcell(register cell *, register int)`] -/
add_decl_doc vclrcell

forward_decl vclrlin : (l : Int) → (tp : Nat) → ViM Unit
/-- ex_vput.c:125 `vclrlin(l, tp)` — clear physical line `l`, high level:
put `~` (`^` on upper-case-only terminals) if the buffer line `tp`
(line-table index, may be `dol + 1` or beyond) is past the end of the
buffer, else `@` (unless `HOLDAT`), then clear to end of line.
[original prototype: `void vclrlin(int, line *)`] -/
add_decl_doc vclrlin

forward_decl vclreol : ViM Unit
/-- ex_vput.c:144 `vclreol()` — clear from (`destline`, `destcol`) to the end
of the physical line, on the terminal and in the screen image.  Errors with
"Internal error: vclreol".  [original prototype: `void vclreol(void)`] -/
add_decl_doc vclreol

forward_decl vclrech : (didphys : Bool) → ViM Unit
/-- ex_vput.c:185 `vclrech(didphys)` — clear the echo line; `didphys` = it
has already been cleared physically (as a side effect of a clear to end of
display), so only the image needs clearing.  Held off under `HOLDECH`
(recorded in `heldech`).  [original prototype: `void vclrech(bool)`] -/
add_decl_doc vclrech

forward_decl fixech : ViM Unit
/-- ex_vput.c:237 `fixech()` — fix the echo area for use: `splitw++` (so
moving there does not roll the screen), clean a line in the open modes, go
to (`WECHO`, 0) and flush.  [original prototype: `void fixech(void)`] -/
add_decl_doc fixech

forward_decl vcursbef : (cp : Int) → ViM Unit
/-- ex_vput.c:252 `vcursbef(cp)` — put the screen cursor "before" the
character at `linebuf` offset `cp`: on the last display column of the
preceding character (`column(cp - 1) - 1`), or on the column after the
number prefix (`value(NUMBER) << 3`) when `cp <= 0`.
[original prototype: `void vcursbef(register char *)`] -/
add_decl_doc vcursbef

forward_decl vcursat : (cp : Int) → ViM Unit
/-- ex_vput.c:265 `vcursat(cp)` — put the screen cursor "at" the character
at `linebuf` offset `cp` (`column` of the preceding character; the column
after the number prefix when `cp <= 0` and the line is empty).
[original prototype: `void vcursat(register char *)`] -/
add_decl_doc vcursat

forward_decl vcursaft : (cp : Int) → ViM Unit
/-- ex_vput.c:278 `vcursaft(cp)` — put the screen cursor "after" the
character at `linebuf` offset `cp` (`vgotoCL(column(cp))`).  The reference
calls it with `cursor - 1`, i.e. possibly −1 (ex_vops.c:697).
[original prototype: `void vcursaft(register char *)`] -/
add_decl_doc vcursaft

forward_decl vfixcurs : ViM Unit
/-- ex_vput.c:289 `vfixcurs()` — `vsetcurs(cursor)`: fix the cursor in the
correct place to accept a command.
[original prototype: `void vfixcurs(void)`] -/
add_decl_doc vfixcurs

forward_decl vsetcurs : (nc : Int) → ViM Unit
/-- ex_vput.c:300 `vsetcurs(nc)` — compute the column implied by a cursor at
`linebuf` offset `nc`, move the screen cursor there and set
`cursor = vcolbp` (the first byte of the character in that column).  `nc`
may be −1 (`vmove` passes a `wcursor` that fell off the left edge).
[original prototype: `void vsetcurs(register char *)`] -/
add_decl_doc vsetcurs

forward_decl vigoto : (y : Int) → (x : Int) → ViM Unit
/-- ex_vput.c:315 `vigoto(y, x)` — move the cursor invisibly: only remember
the destination in `destline`/`destcol`.
[original prototype: `void vigoto(int, int)`] -/
add_decl_doc vigoto

forward_decl vcsync : ViM Unit
/-- ex_vput.c:327 `vcsync()` — really move the cursor to the position
implied by a previous `vigoto` (`vgoto(destline, destcol)`).
[original prototype: `void vcsync(void)`] -/
add_decl_doc vcsync

forward_decl vgotoCL : (x : Int) → ViM Unit
/-- ex_vput.c:337 `vgotoCL(x)` — go to column `x` of the current line (of
the echo line while `splitw`).
[original prototype: `void vgotoCL(register int)`] -/
add_decl_doc vgotoCL

forward_decl vigotoCL : (x : Int) → ViM Unit
/-- ex_vput.c:350 `vigotoCL(x)` — invisible go to column `x` of the current
line (of the echo line while `splitw`).
[original prototype: `void vigotoCL(register int)`] -/
add_decl_doc vigotoCL

forward_decl vgoto : (y : Int) → (x : Int) → ViM Unit
/-- ex_vput.c:363 `vgoto(y, x)` — move the cursor to physical line `y`,
column `x` (`x >= WCOLS` wraps onto following lines), handling scrolling;
in the hardcopy/one-line open modes prints or backspaces over the text
implied by the motion.  Errors with "Internal error: vgoto" (`y < 0`) and
"Line too long for open".
[original prototype: `void vgoto(register int, register int)`] -/
add_decl_doc vgoto

forward_decl vgotab : ViM Unit
/-- ex_vput.c:514 `vgotab()` — expand a tab at `destcol` by calling the
current `Outchar` with `QUOTE` once per implied column.
[original prototype: `void vgotab(void)`] -/
add_decl_doc vgotab

forward_decl vprepins : ViM Unit
/-- ex_vput.c:545 `vprepins()` — must be called before insert mode is run:
brings all screen segments of the current line to the top of the screen
image store (`vtube0`) with `vmaktop`.
[original prototype: `void vprepins(void)`] -/
add_decl_doc vprepins

forward_decl vmaktop : (p : Int) → (cp : Nat) → ViM Unit
/-- ex_vput.c:557 `vmaktop(p, cp)` — make physical line `p` use the storage
at flat index `cp` of `vtube0` (a multiple of `WCOLS`), exchanging contents
and row pointers with the line currently stored there; nothing for `p < 0`.
Errors with "Line too long" when no row uses that storage.
[original prototype: `void vmaktop(register int, cell *)`] -/
add_decl_doc vmaktop

forward_decl vinschar : (c : Int) → ViM Int
/-- ex_vput.c:584 `vinschar(c)` — insert character `c` at the current cursor
position on the screen, using or faking the terminal's insert mode (an
`Outchar` routine during input).  Result: the character (or a line number
in two early-return paths, as in C; callers ignore it).
[original prototype: `int vinschar(int)`] -/
add_decl_doc vinschar

forward_decl vrigid : ViM Unit
/-- ex_vput.c:818 `vrigid()` — insert-mode helper: rigidify the rest of the
line after the first group of following tabs, typing blanks over "spaces"
(null cells) on terminals with `IN`.
[original prototype: `void vrigid(void)`] -/
add_decl_doc vrigid

forward_decl vneedpos : (npcnt : Int) → ViM Unit
/-- ex_vput.c:841 `vneedpos(npcnt)` — insert-mode helper: we need `npcnt`
more positions on this line; open up new space on the screen with
`vnpins(1)` if they are not available (this may be a screen rollup).
[original prototype: `void vneedpos(int)`] -/
add_decl_doc vneedpos

forward_decl vnpins : (dosync : Bool) → ViM Unit
/-- ex_vput.c:880 `vnpins(dosync)` — insert-mode helper: open up one more
physical line for the current logical line; `dosync` = sync the screen below
afterwards.  [original prototype: `void vnpins(int)`] -/
add_decl_doc vnpins

forward_decl vishft : ViM Unit
/-- ex_vput.c:914 `vishft()` — insert-mode helper: do the shift of the next
tab stop implied by the insertion so it expands (`shft = tabstop`), on the
screen and in the image.
[original prototype: `void vishft(void)`] -/
add_decl_doc vishft

forward_decl viin : (c : Int) → ViM Unit
/-- ex_vput.c:1011 `viin(c)` — insert-mode helper: now do the insert of the
characters (finally): `inssiz` copies of the cell `c` at `inscol`, adjusting
the following tabs and the screen image.
[original prototype: `void viin(int)`] -/
add_decl_doc viin

forward_decl godm : ViM Unit
/-- ex_vput.c:1169 `godm()` — go into the terminal's delete mode (`DM`); if
that sequence equals the insert-mode one and we are in insert mode, we are
there already.
[original prototype: `void godm(void)`] -/
add_decl_doc godm

forward_decl enddm : ViM Unit
/-- ex_vput.c:1189 `enddm()` — leave delete mode (`ED`); if delete and insert
mode use the same sequence just pretend to be in insert mode now.
[original prototype: `void enddm(void)`] -/
add_decl_doc enddm

forward_decl goim : ViM Unit
/-- ex_vput.c:1207 `goim()` — enter the terminal's insert mode (`IM`) if not
already in it (`insmode`).  [original prototype: `void goim(void)`] -/
add_decl_doc goim

forward_decl endim : ViM Unit
/-- ex_vput.c:1216 `endim()` — leave the terminal's insert mode (`EI`) if in
it.  [original prototype: `void endim(void)`] -/
add_decl_doc endim

forward_decl vputchar : (c : Int) → ViM Int
/-- ex_vput.c:1236 `vputchar(c)` — put the character `c` (with flag bits:
`QUOTE` = part of a tab expansion, `MULTICOL` …) on the screen at the
destination cursor position, updating the screen image; handles wraparound
and scrolling, and does not roll while `splitw`.  The `Outchar` routine of
open/visual.  Result: the C return value (`c` as transformed inside the
routine); callers ignore it.
[original prototype: `int vputchar(register int)`] -/
add_decl_doc vputchar

forward_decl physdc : (stcol : Int) → (endcol : Int) → ViM Unit
/-- ex_vput.c:1482 `physdc(stcol, endcol)` — delete the display positions
`stcol` up to (not including) `endcol` of the current line (`endcol -
stcol` positions) physically, with the terminal's delete character if it has
one (`DC`; otherwise nothing is done), and in the image.
[original prototype: `void physdc(int, int)`] -/
add_decl_doc physdc

forward_decl vputch : (c : Int) → ViM Int
/-- ex_vput.c:1623 `vputch(c)` — put a byte to the terminal (`vputc(c)`;
the tracing variant is not compiled); the `tputs` callback of `vputp`.
[original prototype: `int vputch(int)`] -/
add_decl_doc vputch

end Vi
