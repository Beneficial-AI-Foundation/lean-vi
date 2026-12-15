/-
Header of `ex_get.c` — command mode input routines.  The end of a terminal
read is turned into an implied `^D`; the different flavours of routines do or
do not return these.

Conventions: see the module comment of `Vi.H.ExSubr`.  `lastc` (defined in
ex_get.c:91 but declared `extern` in ex.h) is in `Vi.G.Ex`.
-/
import CODE.Vi.Basic
import CODE.Vi.CStr
import CODE.Vi.Syntax

namespace Vi

/-!
File-local, not declared (owned by `Vi.ExGet`):
* `static bool junkbs` (ex_get.c:90) — "^H discarded" was reported already.
* `static short lastin` (ex_get.c:250) — indent of the last input line, kept
  between `gettty` calls and set by `setin`.
* `static char in_line[BUFSIZ]` inside `getach` (ex_get.c:103) — the terminal
  input line that `input` walks.
-/

forward_decl ignchar : ViM Unit
/-- ex_get.c:94 `ignchar()` — read and discard one command character
(`getchar()`).  [original prototype: `void ignchar(void)`] -/
add_decl_doc ignchar

forward_decl getach : ViM Int
/-- ex_get.c:100 `getach()` — lowest level of command input: the pushed-back
`peekc`, else the next byte of `globp` (`EOF` and `globp = 0` at its end),
else the next byte of the current input line `input`, reading a new line from
standard input when that is exhausted (a terminal read that does not end in
a newline gets a `^D` appended; NUL bytes become `\200`).  Result: the
character (`& TRIM` for terminal/file input) or `EOF` (−1).  `lastc` is set
for characters taken from `input` and for `EOF`, not for `peekc`/`globp`
characters.
[original prototype: `int getach(void)`] -/
add_decl_doc getach

forward_decl getchar : ViM Int
/-- ex_get.c:157 `getchar()` — next command character, skipping the implied
`^D`s of terminal reads (`getcd()` until it is not `^D`, unless reading from
`globp`).  Result: character or `EOF` (−1).
[original prototype: `int getchar(void)`] -/
add_decl_doc getchar

forward_decl checkjunk : (c : Int) → ViM Unit
/-- ex_get.c:168 `checkjunk(c)` — the first time a discarded character `c` is
a backspace, write the message `cntrlhm` ("^H discarded\n", 13 bytes) to
file descriptor 2.  [original prototype: `void checkjunk(int)`] -/
add_decl_doc checkjunk

forward_decl getcd : ViM Int
/-- ex_get.c:178 `getcd()` — next command character including `^D`
(`getach() & TRIM`); outside open/visual a `^D` not from `globp` sets
`lastc = '\n'`, and junk characters (`junk`) are dropped.  Result: character
or `EOF` (−1).  [original prototype: `int getcd(void)`] -/
add_decl_doc getcd

forward_decl peekchar : ViM Int
/-- ex_get.c:199 `peekchar()` — look at the next command character without
consuming it (`peekc`, filled with `getchar()` when empty).
[original prototype: `int peekchar(void)`] -/
add_decl_doc peekchar

forward_decl peekcd : ViM Int
/-- ex_get.c:208 `peekcd()` — like `peekchar` but filling `peekc` with
`getcd()`, so a `^D` is seen.  [original prototype: `int peekcd(void)`] -/
add_decl_doc peekcd

forward_decl smunch : (col : Int) → (ocp : ByteArray) → ViM (Int × ByteArray)
/-- ex_get.c:223 `smunch(col, ocp)` — crunch the indent: `ocp` is the C
string in the buffer the reference edits in place (`genbuf` or `linebuf`,
always from its start).  Result `(col', rest)`: the column reached from the
starting column `col` by the leading blanks and tabs of `ocp` (tab stops
every `tabstop`), and `ocp` with that leading white space removed — the
caller stores `rest` back into the buffer it passed.
[original prototype: `int smunch(register int, char *)`] -/
add_decl_doc smunch

forward_decl gettty : ViM Int
/-- ex_get.c:253 `gettty()` — the input routine of `append`/`insert`/`change`
in command mode (an `AppendFn`): read one text line into `linebuf`, handling
autoindent (`^D`, `^^D`, `0^D`) and the line-number prompt.  Result 0 if a
line was read, `EOF` (−1) at the terminating `.` line or end of input.
Error "Input line too long".  [original prototype: `int gettty(void)`] -/
add_decl_doc gettty

forward_decl setin : (addr : Nat) → ViM Unit
/-- ex_get.c:349 `setin(addr)` — set the autoindent for the following
`gettty` calls from the indent of the line at line-table index `addr`
(0 for `zero`); fetches that line into `linebuf`.
[original prototype: `void setin(line *)`] -/
add_decl_doc setin

end Vi
