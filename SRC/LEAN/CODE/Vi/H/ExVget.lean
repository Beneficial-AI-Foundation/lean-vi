/-
Header of `ex_vget.c` — input of single keys in open/visual, reading a line
from the echo area, memory for repeated commands and the small saved texts of
inserts and partial-line deletes (`INS`, `DEL`), notification of multi-line
changes in the echo area, keypad/macro mapping.

Parameter conventions: see the module comment of `Vi.H.ExV`.
-/
import CODE.Vi.Basic
import CODE.Vi.CStr
import CODE.Vi.Syntax

namespace Vi

/-!
File-local, not declared (owned by `Vi.ExVget`):
* `static int readwc(int fd, int *cp)` (ex_vget.c:137) — read one (wide)
  character from the terminal, with its function-local static state.
* `static void imacpush(int *ip, int canundo)` (ex_vget.c:576) — push a
  wide-character string as a macro.
* `short precbksl` (ex_vget.c:132) — UPPERCASE-terminal backslash state of
  `getbr`; not referenced by any other file.
* `JMP_BUF readbuf` (ex_vget.c:133) — see `doingread`.
-/

/-- Tag for a `cell *` argument that designates one of the two global
`VBSIZE` cell buffers of ex_vis.h (`setBUF(DEL)`, `takeout(DEL)`,
`addto(INS, …)`, `addto(BUF, …)`); no other buffer is ever passed. -/
inductive VBuf where
  /-- `DEL` — last deleted text (part of a line). -/
  | DEL
  /-- `INS` — last inserted text. -/
  | INS
  deriving DecidableEq, Repr, Inhabited

/-- Tag for the `struct maps *` argument of `map`.  The C code compares the
pointer (`maps == arrows`, ex_vget.c:673, 686).  Only these two tables of
ex_tty.h are ever passed: `arrows` (ex_vmain.c:229, ex_voper.c:231) and
`immacs` (ex_vops2.c:656); `abbrevs` is searched by `vgetline` directly.
(The three-table selector for `addmac1` is `MapSel` of `Vi.H.ExCmdsub`.) -/
inductive MapsTab where
  /-- `arrows` — command-mode maps (`:map`, built-in keypad keys). -/
  | arrows
  /-- `immacs` — insert-mode maps (`:map!`). -/
  | immacs
  deriving DecidableEq, Repr, Inhabited

/-- ex_vget.c:134 `doingread` — true while `getbr` is blocked in the terminal
`read`.  Set/cleared by `getbr`; tested and cleared by `vintr` (ex_v.c:512),
which in C then does `LONGJMP(readbuf, 1)` back into `getbr`.  In the port
`vintr` runs synchronously at `getbr`'s poll point, clears this flag and
returns; `getbr` treats "flag was cleared behind my back" as the
`SETJMP(readbuf)` return (`goto getATTN`).  C type `int`, used strictly as
0/1.  (`readbuf` itself has no counterpart.) -/
initialize doingread : Cell Bool ← Cell.new false

forward_decl ungetkey : (c : Int) → ViM Unit
/-- ex_vget.c:96 `ungetkey(c)` — return key `c` to the input (stored in
`Peekkey` unless an `ATTN` is already pending there).
[original prototype: `void ungetkey(int)`] -/
add_decl_doc ungetkey

forward_decl getkey : ViM Int
/-- ex_vget.c:109 `getkey()` — return a keystroke, but never a `^@`
(beeps and reads again).  [original prototype: `int getkey(void)`] -/
add_decl_doc getkey

forward_decl peekbr : ViM Bool
/-- ex_vget.c:125 `peekbr()` — read the next key into `Peekkey`; result: it
is a `^@` (0).  [original prototype: `int peekbr(void)`] -/
add_decl_doc peekbr

forward_decl getbr : ViM Int
/-- ex_vget.c:216 `getbr()` — get a keystroke, including `^@`: first the
`ungetkey`ed one, then untyped input (`vglobp`: result `ESCAPE` at its end),
then macro text (`vmacp`), finally a new character from the terminal
(after `flusho`; UPPERCASE-terminal backslash processing).  Result is the
(wide) character, `ATTN` for an interrupt.  Errors with "Input read error".
[original prototype: `int getbr(void)`] -/
add_decl_doc getbr

forward_decl getesc : ViM Int
/-- ex_vget.c:365 `getesc()` — get a key, but return 0 for `ESCAPE`, and for
`ATTN`/`QUIT` (which are pushed back with `ungetkey`) so a partial command
is aborted; `^V`/`^Q` quote the following key.
[original prototype: `int getesc(void)`] -/
add_decl_doc getesc

forward_decl peekkey : ViM Int
/-- ex_vget.c:394 `peekkey()` — peek at the next keystroke (read with
`getkey`, left in `Peekkey`).  [original prototype: `int peekkey(void)`] -/
add_decl_doc peekkey

forward_decl readecho : (c : Int) → ViM Bool
/-- ex_vget.c:406 `readecho(c)` — read a line from the echo area with the
single-character prompt `c`; the text ends up in `genbuf` after
`genbuf[0] = c`.  Result `true` = the user blew it away (interrupt, quit or
backspace over the prompt; the screen is restored), `false` = a line was
read.  [original prototype: `int readecho(int)`] -/
add_decl_doc readecho

forward_decl setLAST : ViM Unit
/-- ex_vget.c:455 `setLAST()` — a complete command has been defined for the
purposes of repeat (`.`): copy `workcmd` to `lastcmd` and record
`vreg`/`Xhadcnt`/`Xcnt` (no-op while reading `vglobp`/`vmacp`).
[original prototype: `void setLAST(void)`] -/
add_decl_doc setLAST

forward_decl addtext : (cp : ByteArray) → ViM Unit
/-- ex_vget.c:473 `addtext(cp)` — gather up more text from an insert into
`INS`; `cp` is the C string to add (the reference passes a pointer into
`genbuf`, i.e. the caller passes the bytes from that offset up to the NUL).
If `INS` overflows the repeatability of the insert is destroyed.  No-op
while `vglobp` is set.  [original prototype: `void addtext(char *)`] -/
add_decl_doc addtext

forward_decl setDEL : ViM Unit
/-- ex_vget.c:484 `setDEL()` — `setBUF(DEL)`.
[original prototype: `void setDEL(void)`] -/
add_decl_doc setDEL

forward_decl setBUF : (BUF : VBuf) → ViM Unit
/-- ex_vget.c:494 `setBUF(BUF)` — put the text of `linebuf` from `cursor` up
to (not including) `wcursor` into the cell buffer `BUF`.
[original prototype: `void setBUF(register cell *)`] -/
add_decl_doc setBUF

forward_decl addto : (buf : VBuf) → (str : ByteArray) → ViM Unit
/-- ex_vget.c:507 `addto(buf, str)` — append the C string `str` (a value; in
C a pointer to NUL-terminated text) converted with `str2cell` to the cell
buffer `buf`; on overflow (`VBSIZE`) the buffer becomes `OVERBUF`.
[original prototype: `void addto(register cell *, register char *)`] -/
add_decl_doc addto

forward_decl noteit : (must : Bool) → ViM Bool
/-- ex_vget.c:528 `noteit(must)` — note a change affecting many or
non-visible lines in the echo area ("%d %sline…", from `notecnt`, `notesgn`,
`notenam`).  With `must = false` this is only done in the open modes (visual
saves it for later).  Result: a note was printed.
[original prototype: `int noteit(int)`] -/
add_decl_doc noteit

forward_decl obeep : ViM Unit
/-- ex_vget.c:563 `beep()` (linked as `obeep` because of
`#define beep obeep` in ex_vis.h) — ring the bell, using the visual bell
`VB` when the `flash` option is set.
[original prototype: `void obeep(void)`] -/
add_decl_doc obeep

/-- ex_vis.h:324 `#define beep obeep` — the name the reference's source uses
for `obeep`. -/
@[inline] def beep : ViM Unit := obeep

forward_decl map : (c : Int) → (maps : MapsTab) → ViM Int
/-- ex_vget.c:600 `map(c, maps)` — map the input character `c` through the
table `maps` (keypad strings and user maps): reads further keys with
`fastpeekkey`/`getkey` while they match a `cap`, pushes the replacement (or
the unmatched look-ahead) with `macpush` and returns the first character of
the result; returns `c` unchanged when nothing matches; `c = 0` passes
through.  [original prototype: `int map(register int, register struct maps *)`] -/
add_decl_doc map

forward_decl macpush : (st : ByteArray) → (canundo : Bool) → ViM Unit
/-- ex_vget.c:714 `macpush(st, canundo)` — push the C string `st` (a value)
onto the front of the macro input `vmacp`/`vmacbuf`; an empty string is
ignored (no caller passes NULL).  Errors with "Macro too long@ - maybe
recursive?".  `canundo` = arrange for the whole macro to be undoable as a
unit (`vch_mac = VC_NOCHANGE`).
[original prototype: `void macpush(char *, int)`] -/
add_decl_doc macpush

forward_decl vgetcnt : ViM Int
/-- ex_vget.c:797 `vgetcnt()` — get a count from the keyed input (0 = no
count); sets `Xhadcnt`, `Xcnt`.  [original prototype: `int vgetcnt(void)`] -/
add_decl_doc vgetcnt

forward_decl trapalarm : (signum : Int) → ViM Unit
/-- ex_vget.c:815 `trapalarm(signum)` — SIGALRM/SIGINT handler used by
`fastpeekkey`: cancels the alarm and, if `vcatch` is set, does
`LONGJMP(vreslab, 1)` (throws `Unwind.vreset`); otherwise returns.
[original prototype: `void trapalarm(int)`] -/
add_decl_doc trapalarm

forward_decl fastpeekkey : ViM Int
/-- ex_vget.c:829 `fastpeekkey()` — like `peekkey` but the character must
arrive within one second (unless `notimeout` or inside a macro); result 0
when it timed out or was interrupted.
[original prototype: `int fastpeekkey(void)`] -/
add_decl_doc fastpeekkey

end Vi
