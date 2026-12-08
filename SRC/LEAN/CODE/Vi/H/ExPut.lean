/-
Header of `ex_put.c` — terminal driving and line formatting: the output
indirection (`Putchar`/`Outchar`/`Pline`), formatting of characters and lines
for printing (list mode, line numbers), the two-level output buffering with
cursor motion optimisation (`flush1`, `fgoto`, `plod`), and tty mode handling.

Conventions: see the module comment of `Vi.H.ExSubr`.  The pointer variables
`Outchar`, `Putchar`, `Pline` and their tag types (`OutcharTag`,
`PutcharTag`, `PlineTag`) are in `Vi.G.Ex`, which this header imports; the
dispatchers are declared here and implemented by `Vi.ExPut`:

| C | port |
| --- | --- |
| `(*Putchar)(c)` | only inside `putchar` (ex_put.c:368) |
| `outchar(c)` = `(*Outchar)(c)` (ex.h:456) | `outchar c` |
| `pline(no, max)` = `(*Pline)(no, max)` (ex.h:458) | `pline no max` |

`struct termios` values (`ostart`, `ostop`, `normal`, `setty`) are the raw
bytes produced by `Sys.tcgetattr`, like the globals `tty` and `normf`: the
type `Termios` of `Vi.G.Tty`, which is an abbreviation of `ByteArray`.

(`ostart`, `tostart`, `ostop`, `tostop`, `setty`, `gTTY`, `noonl` are listed
under ex_tty.c in ex_proto.h but are defined in ex_put.c.)
-/
import CODE.Vi.Basic
import CODE.Vi.Sys
import CODE.Vi.CStr
import CODE.Vi.G.Ex
import CODE.Vi.H.Printf

namespace Vi

/-!
File-local, not declared (owned by `Vi.ExPut`):
* `static char linb[66+MB_LEN_MAX]`, `char *linp` (ex_put.c:346-347) — the
  small line buffer `termchar` fills and `flush1` empties.
* `static bool phadnl` (ex_put.c:355).
* `static int plodcnt, plodflg` (ex_put.c:507) — cost counting state of
  `plod`/`plodput`.
* `char *obp` (ex_put.c:960) — fill pointer of `obuf`; not referenced by any
  other file.
-/

/-- The output functions handed to the termcap routine `tputs` as its third
argument (`int (*)(int)`): every function ever passed is listed. -/
inductive TputsFn where
  /-- `putch` (ex_put.c:998) — really output (ex_put.c, `putpad`, `vclear`). -/
  | putch
  /-- `plodput` (ex_put.c:517) — output or just count (`plod`). -/
  | plodput
  /-- `countnum` (ex_tty.c:402) — count only (`cost`). -/
  | countnum
  /-- `vputch` (ex_vput.c) — the `vputp(cp, cnt)` macro of ex_vis.h:328. -/
  | vputch
  deriving DecidableEq, Repr, Inhabited

forward_decl tputs : (cp : Option ByteArray) → (affcnt : Int) → (outc : TputsFn) → ViM Unit
/-- The termcap library's `tputs(cp, affcnt, outc)` as the reference uses it:
send the capability string `cp` with its padding (computed for `affcnt`
affected lines, the current `ospeed` and the pad character `PC`), one byte
at a time through the function selected by `outc`.  `cp = none` (a NULL
capability) outputs nothing.  No C file of the editor defines it; the port
routes it through `Sys.tputs` (which returns the bytes) so that all callers
handle `ospeed`/`PC` identically.  Implemented by `Vi.ExPut`. -/
add_decl_doc tputs

forward_decl outchar : (c : Int) → ViM Int
/-- ex.h:456 macro `outchar(c)` — `(*Outchar)(c)`: call whatever `Outchar`
currently is (`termchar`, `vputchar`, `vinschar` or `qcount`) and return its
result.  Implemented by `Vi.ExPut`. -/
add_decl_doc outchar

forward_decl pline : (no : Int) → (max : Int) → ViM Int
/-- ex.h:458 macro `pline(no, max)` — `(*Pline)(no, max)`: print `linebuf`
with the current line printer (`normline` or `numbline`); see those for the
arguments and the result.  Implemented by `Vi.ExPut`. -/
add_decl_doc pline

forward_decl setlist : (t : Bool) → ViM PutcharTag
/-- ex_put.c:107 `setlist(t)` — set list mode on (`t`) or off: `listf = t`,
`Putchar = t ? listchar : normchar`.  Result: the previous `Putchar` (C
returns the function pointer; only `vlprintf` uses it, to restore).
[original prototype: `int (*setlist(int))(int)`] -/
add_decl_doc setlist

forward_decl setnumb : (t : Bool) → ViM PlineTag
/-- ex_put.c:118 `setnumb(t)` — set line numbering on (`t`) or off:
`numberf = t`, `Pline = t ? numbline : normline`.  Result: the previous
`Pline` (ignored by every caller).
[original prototype: `int (*setnumb(int))(int, int)`] -/
add_decl_doc setnumb

forward_decl listchar : (c : Int) → ViM Int
/-- ex_put.c:133 `listchar(c)` — `Putchar` routine of list mode: tab and
backspace print as `^I`/`^H`, the end of line (`'\n' | QUOTE`) as `$`, other
unprintable characters through `printof`; then `normchar`.  `c` may carry
`QUOTE`/`MULTICOL`.  Result: what `normchar` returns.
[original prototype: `int listchar(int)`] -/
add_decl_doc listchar

forward_decl normchar : (c : Int) → ViM Int
/-- ex_put.c:174 `normchar(c)` — the normal `Putchar` routine: format `c` for
printing (unprintable characters through `printof`, `~` on Hazeltines,
upper-case-only terminals) and send it to `outchar`.  `c` may carry `QUOTE`
(quoted characters are sent as they are) and `MULTICOL`.  Result: the
character finally sent (`MULTICOL` for a bare filler, `QUOTE` for a bare
`QUOTE`).  [original prototype: `int normchar(register int)`] -/
add_decl_doc normchar

forward_decl slobber : (c : Int) → ViM Unit
/-- ex_put.c:245 `slobber(c)` — given the first character `c` of a line about
to be printed, obliterate the prompt that precedes it if printing the line
would not (blank, tab, NUL): clears `shudclob`.
[original prototype: `void slobber(int)`] -/
add_decl_doc slobber

forward_decl numbline : (i : Int) → (max : Int) → ViM Int
/-- ex_put.c:277 `numbline(i, max)` — `Pline` routine with numbering: print
`"%6d  "` for line number `i`, then `normline(0, max - n)` where `n` is the
count returned by that `ex_printf` (8 for numbers up to 999999); if columns
remain it presets `vcntcol = value(NUMBER) << 3`.  Result: that of
`normline`.
[original prototype: `int numbline(int, int)`] -/
add_decl_doc numbline

forward_decl normline : (unused : Int) → (max : Int) → ViM Int
/-- ex_put.c:293 `normline(unused, max)` — the normal `Pline` routine: print
`linebuf` through `putchar`, followed by `'\n' | QUOTE` outside open/visual.
`max` limits the output: 0 prints nothing of the line, a negative value
means no limit, a positive value is a column limit (counted with `qcount`)
at which the line is cut with `@`.  The first parameter (the line number) is
unused.  Result: 1 if the line was cut, else 0.  Leaves `vcolbp` at the last
character printed.  [original prototype: `int normline(int, int)`] -/
add_decl_doc normline

forward_decl putchar : (c : Int) → ViM Int
/-- ex_put.c:361 `putchar(c)` — print character `c` through the current
`Putchar` routine (`normchar` or `listchar`).  `c` is a (wide) character
possibly with `QUOTE` and/or `MULTICOL`; a bare `MULTICOL` filler is not
printed and returned as `MULTICOL`.  Result: `c` without `MULTICOL`.
[original prototype: `int putchar(int)`] -/
add_decl_doc putchar

forward_decl termchar : (c : Int) → ViM Int
/-- ex_put.c:379 `termchar(c)` — the `Outchar` routine of command mode: store
`c` (multibyte-encoded if necessary) in the small line buffer, flushing it
(`flush1`, `fgoto`) when it fills, and watch for the chance to switch to
-nl mode (`pstart`).  Result: `c`.  [original prototype: `int termchar(int)`] -/
add_decl_doc termchar

forward_decl flush2 : ViM Unit
/-- ex_put.c:406 `flush2()` — `fgoto(); flusho(); pstop();`.
[original prototype: `void flush2(void)`] -/
add_decl_doc flush2

forward_decl flush : ViM Unit
/-- ex_put.c:415 `flush()` — `flush1(); flush2();`: bring the terminal up to
date.  [original prototype: `void flush(void)`] -/
add_decl_doc flush

forward_decl flush1 : ViM Unit
/-- ex_put.c:428 `flush1()` — flush the small line buffer into the output
buffer: motion characters only update `destline`/`destcol`, printing
characters are positioned with `fgoto()` and output with `putch`.
[original prototype: `void flush1(void)`] -/
add_decl_doc flush1

forward_decl plodput : (c : Int) → ViM Int
/-- ex_put.c:517 `plodput(c)` — output function of `plod`: when only costing
(`plodflg`) decrement `plodcnt`, else `putch(c)`.  Result: `c`.
[original prototype: `int plodput(int)`] -/
add_decl_doc plodput

forward_decl plod : (cnt : Int) → ViM Int
/-- ex_put.c:528 `plod(cnt)` — move (slowly, with local motions) from
(`outline`, `outcol`) to (`destline`, `destcol`).  `cnt = 0`: really do it.
`cnt > 0`: only compute the cost with a budget of `cnt` characters, leaving
the position unchanged.  Result: the remaining budget `plodcnt` (negative =
over budget; 500 = impossible).  [original prototype: `int plod(int)`] -/
add_decl_doc plod

forward_decl fgoto : ViM Unit
/-- ex_put.c:817 `fgoto()` — sync the terminal cursor with the destination
(`destline`, `destcol`): normalise for line wrap, scroll if the destination
is below the screen, then use cursor addressing or `plod`, whichever is
cheaper.  [original prototype: `void fgoto(void)`] -/
add_decl_doc fgoto

forward_decl tab : (col : Int) → ViM Unit
/-- ex_put.c:906 `tab(col)` — move to column `col`: `flush1(); destcol = col`.
[original prototype: `void tab(int)`] -/
add_decl_doc tab

forward_decl noteinp : ViM Unit
/-- ex_put.c:920 `noteinp()` — an input line arrived (the terminal echoed a
newline): advance `outline`/`destline` (clamped to the screen), column 0.
[original prototype: `void noteinp(void)`] -/
add_decl_doc noteinp

forward_decl termreset : ViM Unit
/-- ex_put.c:939 `termreset()` — we lost track of the terminal state: end
insert mode, send `TI`, and set the cursor to "unknown" (`UKCOL`) or the
bottom line.  [original prototype: `void termreset(void)`] -/
add_decl_doc termreset

forward_decl draino : ViM Unit
/-- ex_put.c:963 `draino()` — discard buffered output (`obp = obuf`).
[original prototype: `void draino(void)`] -/
add_decl_doc draino

forward_decl flusho : ViM Unit
/-- ex_put.c:970 `flusho()` — write the output buffer `obuf` to file
descriptor 1.  This is the "output flush" poll point of PORTING.md §5.
[original prototype: `void flusho(void)`] -/
add_decl_doc flusho

forward_decl putnl : ViM Unit
/-- ex_put.c:980 `putnl()` — `putchar('\n')`.
[original prototype: `void putnl(void)`] -/
add_decl_doc putnl

forward_decl putS : (cp : Option ByteArray) → ViM Unit
/-- ex_put.c:987 `putS(cp)` — output the C string `cp` byte by byte with
`putch`; `none` (NULL): nothing.  Not called by the reference.
[original prototype: `void putS(char *)`] -/
add_decl_doc putS

forward_decl putch : (c : Int) → ViM Int
/-- ex_put.c:998 `putch(c)` — store character `c` in the output buffer `obuf`
(multibyte-encoded if necessary, `INVBIT` stripped, `& TRIM`), flushing with
`flusho` when it is full.  A bare `MULTICOL` filler is not output.  Result:
`c` without `MULTICOL`/`INVBIT` (resp. `MULTICOL`).
[original prototype: `int putch(int)`] -/
add_decl_doc putch

forward_decl putpad : (cp : Option ByteArray) → ViM Unit
/-- ex_put.c:1037 `putpad(cp)` — `flush()`, then send the capability string
`cp` with padding (`tputs(cp, 0, putch)`).  `cp = none`: a capability the
terminal does not have — the reference passes NULL freely (`putpad(TE)`);
only the `flush()` happens then.  [original prototype: `void putpad(char *)`] -/
add_decl_doc putpad

forward_decl setoutt : ViM Unit
/-- ex_put.c:1048 `setoutt()` — `Outchar = termchar`.
[original prototype: `void setoutt(void)`] -/
add_decl_doc setoutt

forward_decl vlprintf : (cp : ByteArray) → (args : Array FmtArg) → ViM Unit
/-- ex_put.c:1059 `vlprintf(cp, ap)` — `vprintf` temporarily in list mode
(`setlist(1)`; afterwards `Putchar` is restored, `listf` stays set).
[original prototype: `void vlprintf(char *, va_list)`] -/
add_decl_doc vlprintf

forward_decl lprintf : (cp : ByteArray) → (args : Array FmtArg) → ViM Unit
/-- ex_put.c:1069 `lprintf(cp, ...)` — `printf` in list mode (`vlprintf`):
used for text that may contain control characters, e.g. file names.
[original prototype: `void lprintf(char *, ...)`] -/
add_decl_doc lprintf

forward_decl putNFL : ViM Unit
/-- ex_put.c:1082 `putNFL()` — `putnl(); flush();`.
[original prototype: `void putNFL(void)`] -/
add_decl_doc putNFL

forward_decl sTTY : (i : Int) → ViM Unit
/-- ex_put.c:1094 `sTTY(i)` — set the modes of file descriptor `i` from the
global `tty` (`tcsetattr(i, TCSADRAIN, &tty)`).
[original prototype: `void sTTY(int)`] -/
add_decl_doc sTTY

forward_decl pstart : ViM Unit
/-- ex_put.c:1104 `pstart()` — try to start -nl mode (output without
NL→CR-NL mapping, for cheaper motion): only with `optimize`, when
interruptible and not already `pfast`.  [original prototype: `void pstart(void)`] -/
add_decl_doc pstart

forward_decl pstop : ViM Unit
/-- ex_put.c:1133 `pstop()` — stop -nl mode (no-op in open/visual): drain the
output, restore the normal tty modes (`normal(normf)`), `pfast &= ~1`.
[original prototype: `void pstop(void)`] -/
add_decl_doc pstop

forward_decl ttcharoff : ViM Unit
/-- ex_put.c:1152 `ttcharoff()` — disable in the global `tty` the special
characters that would interfere with visual: `VQUIT` and — where the system
defines them, see the `#ifdef`s of the source — `VSUSP`, `VDSUSP`,
`VREPRINT`, `VDISCRD`, `VWERASE`, `VLNEXT`, `VSTATUS`, and `VSTART`/`VSTOP`
unless they are `^Q`/`^S`.
[original prototype: `void ttcharoff(void)`] -/
add_decl_doc ttcharoff

forward_decl ostart : ViM ByteArray
/-- ex_put.c:1211 `ostart()` — prepare the tty for open/visual mode (no echo,
no canonical input, no output mapping), `tostart()`, `pfast |= 2`.
Result: the tty modes that were in effect before (raw `struct termios`), to
be handed to `ostop`.  Error "Open and visual must be used interactively".
[original prototype: `struct termios ostart(void)`] -/
add_decl_doc ostart

forward_decl tostart : ViM Unit
/-- ex_put.c:1242 `tostart()` — the terminal-side actions of entering open
mode: send `VS` and `KS`, and with `nomesg` make the tty unwritable for
others (remembering its mode in `ttymesg`).
[original prototype: `void tostart(void)`] -/
add_decl_doc tostart

forward_decl ostop : (f : ByteArray) → ViM Unit
/-- ex_put.c:1280 `ostop(f)` — stop open mode: `termreset`, flush, restore the
tty modes `f` (raw `struct termios`, the result of `ostart`, or `normf`) and
`tostop()`.  [original prototype: `void ostop(struct termios)`] -/
add_decl_doc ostop

forward_decl tostop : ViM Unit
/-- ex_put.c:1291 `tostop()` — send `VE` and `KE` and restore the tty's
permission bits changed by `tostart`.  [original prototype: `void tostop(void)`] -/
add_decl_doc tostop

forward_decl normal : (f : ByteArray) → ViM Unit
/-- ex_put.c:1303 `normal(f)` — restore the tty modes to `f` (raw
`struct termios`) if they were changed (`normtty > 0`; decrements it).
[original prototype: `void normal(struct termios)`] -/
add_decl_doc normal

forward_decl setty : (f : ByteArray) → ViM ByteArray
/-- ex_put.c:1316 `setty(f)` — set the tty modes to `f` (raw
`struct termios`): `tty = f; sTTY(1)`.  Result: the previous content of the
global `tty`.  [original prototype: `struct termios setty(struct termios)`] -/
add_decl_doc setty

forward_decl gTTY : (i : Int) → ViM Unit
/-- ex_put.c:1329 `gTTY(i)` — read the modes of file descriptor `i` into the
global `tty` (`tcgetattr`; on failure `tty` is left unchanged).
[original prototype: `void gTTY(int)`] -/
add_decl_doc gTTY

forward_decl noonl : ViM Unit
/-- ex_put.c:1339 `noonl()` — print a newline, or a blank if output is not
going through `termchar` (open/visual).  [original prototype: `void noonl(void)`] -/
add_decl_doc noonl

end Vi
