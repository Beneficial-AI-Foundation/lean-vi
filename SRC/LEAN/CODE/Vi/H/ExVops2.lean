/-
Header of `ex_vops2.c` — low-level routines for the operator sequences of
ex_vops.c and, mostly, insert mode, including the routine that reads an
input line (also in the echo area).

Parameter conventions: see the module comment of `Vi.H.ExV`.
-/
import CODE.Vi.Basic
import CODE.Vi.CStr
import CODE.Vi.H.ExVget

namespace Vi

/-!
File-local, not declared (owned by `Vi.ExVops2`):
* `static void xgappend(int c, char **gp)` (ex_vops2.c:573) and the macro
  `gappend(c)`.
* `bool vaifirst`, `bool gobbled`, `char *ogcursor` (ex_vops2.c:228–230) and
  `char *vsplitpt` (ex_vops2.c:1027) — not referenced by any other file.

`vUA1`, `vUA2`, `vUD1`, `vUD2` (declared `extern` at ex_vops2.c:91–92) are
owned by `Vi.H.ExVops`.
-/

forward_decl bleep : (i : Int) → (cp : Int) → ViM Unit
/-- ex_vops2.c:99 `bleep(i, cp)` — obliterate characters in hardcopy open
with `\`s: prints `i - column(cp) + 1` (at least one) quoted backslashes and
sets `rubble`.  `i` is a display column, `cp` an offset into `linebuf`.
[original prototype: `void bleep(register int, char *)`] -/
add_decl_doc bleep

forward_decl vdcMID : ViM Int
/-- ex_vops2.c:114 `vdcMID()` — common middle part of delete and change
within a line: `squish`, `setLAST`, save the line in `vutmp` for undo, order
`cursor`/`wcursor`, set `vUA*`/`vUD*`.  Result: the display column of
`wcursor` (`column(wcursor + skipleft(linebuf, wcursor))`).
[original prototype: `int vdcMID(void)`] -/
add_decl_doc vdcMID

forward_decl takeout : (BUF : VBuf) → ViM Unit
/-- ex_vops2.c:134 `takeout(BUF)` — take the text between `cursor` and
`wcursor` (ordered first; beep if empty) from `linebuf` into the cell buffer
`BUF` (only ever `DEL`); beeps when it overflowed.
[original prototype: `void takeout(cell *)`] -/
add_decl_doc takeout

forward_decl ateopr : ViM Bool
/-- ex_vops2.c:159 `ateopr()` — are we at the end of the printed
representation of the line, i.e. is the screen image from
(`destline`, `destcol`) to the end of that row blank?
[original prototype: `int ateopr(void)`] -/
add_decl_doc ateopr

forward_decl showmode : (mode : Int) → ViM Unit
/-- ex_vops2.c:175 `showmode(mode)` — display the input mode in the echo
line (`showmode` option): `mode` is the command character (`a A c C o O R
r`, anything else = insert) or 0 to blank the message.
[original prototype: `void showmode(int)`] -/
add_decl_doc showmode

forward_decl addc : (c : Int) → ViM Unit
/-- ex_vops2.c:237 `addc(c)` — append the single cell `c` (a character,
possibly `OVERBUF` = `QUOTE` as the `^D` marker) to `INS`, like
`addtext`/`addto`.  No-op while `vglobp` is set.
[original prototype: `void addc(cell)`] -/
add_decl_doc addc

forward_decl vappend : (ch : Int) → (cnt : Int) → (indent : Int) → ViM Unit
/-- ex_vops2.c:257 `vappend(ch, cnt, indent)` — the top level of insert
mode: `ch` is the command character (`a i o c r R x` …; `'r'` limits the
input to one character, `'o'` positions on a fresh line), `cnt` the repeat
count for the inserted text, `indent` the autoindent column for the first
line (0 = none).  Gathers text with `vgetline`, appends continuation lines
to the buffer and arranges repeatability and undo.
[original prototype: `void vappend(int, int, int)`] -/
add_decl_doc vappend

forward_decl back1 : ViM Unit
/-- ex_vops2.c:561 `back1()` — back up a single character position on the
screen, backwards around the end of screen lines
(`vgoto(destline - 1, WCOLS + destcol - 1)`).
[original prototype: `void back1(void)`] -/
add_decl_doc back1

forward_decl vgetline : (cnt : Int) → (gcursor : Nat) → (commch : Int) → ViM (Nat × Int)
/-- ex_vops2.c:607 `vgetline(cnt, gcursor, aescaped, commch)` — get input
text into `genbuf` starting at offset `gcursor`, echoing it, with
erase/kill/`^D`/`^W`/`^V` processing, insert-mode maps, abbreviations,
wrapmargin and showmatch.  `cnt` limits the number of input characters when
non-zero (2 for the `r` command); `commch` is the command character
involved, or the prompt character when reading in the echo area.  Result
`(gcursor', escaped)`: the offset in `genbuf` just after the gathered text
(the C return value; `genbuf` is NUL-terminated there) and the value stored
through `aescaped` — `'\n'` (10) if the input ended with newline/return
(a new line is to be started), 0 otherwise (ESCAPE, interrupt, count
exhausted).  `vappend` compares it with `'\n'`, hence `Int`.
[original prototype: `char *vgetline(int, register char *, bool *, int)`] -/
add_decl_doc vgetline

forward_decl vdoappend : (lp : ByteArray) → ViM Unit
/-- ex_vops2.c:1034 `vdoappend(lp)` — append the line `lp` to the buffer
after `dot` (through `append(vgetsplit, dot)` with `inglobal` forced on).
`lp` is the text of the line as a value: the reference passes a pointer
(`""`, `genbuf`, `linebuf`) that `vgetsplit` copies into `linebuf` before
anything else modifies those buffers, so the caller passes the C string at
that pointer.  [original prototype: `void vdoappend(char *)`] -/
add_decl_doc vdoappend

forward_decl vgetsplit : ViM Int
/-- ex_vops2.c:1048 `vgetsplit()` — line source handed to `append` by
`vdoappend`: the first call copies the pending line into `linebuf` and
returns 0, the next call returns `EOF` (−1).  Passed as a function pointer
to `append` (ex_cmdsub.c).  [original prototype: `int vgetsplit(void)`] -/
add_decl_doc vgetsplit

forward_decl vmaxrep : (ch : Int) → (cnt : Int) → ViM Int
/-- ex_vops2.c:1064 `vmaxrep(ch, cnt)` — limit the repetition count `cnt` of
the text in `genbuf` so that the line stays below `LBSIZE`, and for
`ch == 'R'` remove the replaced characters after `cursor`.  Result: the
allowed count; errors with "Line too long" when not even one fits.
[original prototype: `int vmaxrep(int, register int)`] -/
add_decl_doc vmaxrep

end Vi
