/-
Header of `ex_cmds2.c` — subroutines of the command decoder (`commands`),
processing of the argument list, and the routines that print error messages
and reset the editor state when an error occurs (`error`, `serror`).

Conventions: see the module comment of `Vi.H.ExSubr`.
-/
import CODE.Vi.Basic
import CODE.Vi.CStr
import CODE.Vi.H.Printf

namespace Vi

/-!
File-local, not declared (owned by `Vi.ExCmds2`):
* `char tcommand[20]` (ex_cmds2.c:540) — the command word collected by
  `tailprim`; not referenced by any other file.
* `static char foocmd[2]` inside `tailspec` (ex_cmds2.c:516).

Globals of other files used here: `pflag`, `nflag`, `poffset` (ex_cmds.c,
declared in `Vi.H.ExCmds`), `isalt` (ex_io.c, declared in `Vi.H.ExIo`).
-/

forward_decl cmdreg : ViM Int
/-- ex_cmds2.c:99 `cmdreg()` — is a single letter naming a buffer next in the
command input: skips white space and, if there was some and a letter
(`isalpha`) follows, consumes and returns that letter; otherwise 0.
[original prototype: `int cmdreg(void)`] -/
add_decl_doc cmdreg

forward_decl endcmd : (ch : Int) → ViM Bool
/-- ex_cmds2.c:113 `endcmd(ch)` — does character `ch` end a command: `\n` and
`EOF` do (setting `endline = 1`), `|` and `"` do (setting `endline = 0`);
anything else does not (and leaves `endline` alone).
[original prototype: `int endcmd(int)`] -/
add_decl_doc endcmd

forward_decl eol : ViM Unit
/-- ex_cmds2.c:134 `eol()` — insist on the end of the command (error "Extra
chars|Extra characters at end of command"), then `ignnEOF()`.
[original prototype: `void eol(void)`] -/
add_decl_doc eol

forward_decl error0 : ViM Unit
/-- ex_cmds2.c:150 `error0()` — the processing before an error message is
printed: in a visual `CATCH` only fix up the echo area (and ring the bell);
otherwise discard pending `input`, reset the output state (`setoutt`,
`flush`, `resetflav`), ring the bell, and leave open/visual ungracefully if
we were in it (`inopen = 0`, `holdcm = 0`).
[original prototype: `void error0(void)`] -/
add_decl_doc error0

forward_decl error1_ : (str : Option ByteArray) → ViM Unit
/-- ex_cmds2.c:198 `error1(str)` — raw entry, never returns; use `error1`. -/
add_decl_doc error1_

/-- ex_cmds2.c:198 `error1(str)` — the processing after an error message was
printed: close `io`, clear `inappend`/`inglobal`/`globp`/`vmacp`/`vglobp`; if
a visual `CATCH` is active (and we are not a forked child) `throw .vreset`;
otherwise finish the line (`putNFL` if `str` is not NULL), exit if we are a
child, discard the rest of the input line and `throw .reset`.  `str` is the
message that was printed and is only tested for NULL (`none`).  Never
returns.  [original prototype: `int error1(char *)`] -/
@[inline] def error1 {α : Type} (str : Option ByteArray) : ViM α := do
  error1_ str
  throw Unwind.reset

forward_decl error_ : (str : Option ByteArray) → (args : Array FmtArg) → ViM Unit
/-- ex_cmds2.c:238 `error(str, ...)` — raw entry, never returns; use `error`. -/
add_decl_doc error_

/-- ex_cmds2.c:238 `error(str, ...)` — report an error and unwind:
`error0()`, print the message with `vmerror(str, args)` (`str` is a `printf`
format in terse/verbose notation, see `mesg`), add the " [Warning - %s is
incomplete]" `serror` if a file write was in progress (`writing`), then
`error1(str)`.  `str = none` is C's `error(0)`/`error(NOSTR)`: no message,
just the state reset and the unwind.  A plain `ByteArray` coerces to `some`:
`error b!"No lines@in the buffer"`, `error b!"Nothing in register %c" #[.chr c]`.
Never returns: ends in `throw Unwind.reset`/`.vreset` or the exit of a forked
child.  [original prototype: `void error(char *, ...)`] -/
@[inline] def error {α : Type} (str : Option ByteArray) (args : Array FmtArg := #[]) : ViM α := do
  error_ str args
  throw Unwind.reset

forward_decl verror_ : (str : Option ByteArray) → (args : Array FmtArg) → ViM Unit
/-- ex_cmds2.c:259 `verror(str, ap)` — raw entry, never returns; use `verror`. -/
add_decl_doc verror_

/-- ex_cmds2.c:259 `verror(str, ap)` — "same as `error()` but with a
`va_list`" (used by `safecp`/`safecat`).  Not identical to `error`: it does
`error0(); vmerror(str, ap); error(NULL)`, i.e. the state reset runs twice
and the final `error1` gets NULL (no `putNFL`); the code after `error(NULL)`
is unreachable.  Never returns.
[original prototype: `void verror(char *, va_list)`] -/
@[inline] def verror {α : Type} (str : Option ByteArray) (args : Array FmtArg := #[]) : ViM α := do
  verror_ str args
  throw Unwind.reset

forward_decl erewind : ViM Unit
/-- ex_cmds2.c:277 `erewind()` — rewind the argument list (`argc = argc0`, …)
and announce "%d files@to edit" if there is more than one.
[original prototype: `void erewind(void)`] -/
add_decl_doc erewind

forward_decl fixol : ViM Unit
/-- ex_cmds2.c:293 `fixol()` — prepare the output state for a message in
open/visual: switch `Outchar` to `vputchar` (flush, `vcontin(1)`), or if it
already is, clear to end of line and `vclean()`.
[original prototype: `void fixol(void)`] -/
add_decl_doc fixol

forward_decl exclam : ViM Bool
/-- ex_cmds2.c:312 `exclam()` — does a `!` follow in the command input; if so
it is consumed.  [original prototype: `int exclam(void)`] -/
add_decl_doc exclam

forward_decl makargs : ViM Unit
/-- ex_cmds2.c:326 `makargs()` — make a new argument list (for `:next files`)
from the words in `genbuf`: `gglob(&frob)`, set `argc0`/`argv0`/`args0` and
`erewind()`.  [original prototype: `void makargs(void)`] -/
add_decl_doc makargs

forward_decl next : ViM Unit
/-- ex_cmds2.c:340 `next()` — advance to the next file of the argument list:
error "No more files@to edit" if there is none; otherwise remember the old
name as `altfile`, copy the argument to `savedfile` (error "File name too
long") and step `argc`/`argv`/`args`.  [original prototype: `void next(void)`] -/
add_decl_doc next

forward_decl newline : ViM Unit
/-- ex_cmds2.c:360 `newline()` — eat the trailing flags and offsets of a
command (`+ - ^ l # p`, blanks, a `"` comment), saving them in `pflag`,
`nflag`, `listf`, `poffset` for the print after the command; error "Extra
chars|Extra characters at end of "%s" command" if anything else precedes the
end of the command.  [original prototype: `void newline(void)`] -/
add_decl_doc newline

forward_decl nomore : ViM Unit
/-- ex_cmds2.c:417 `nomore()` — before quit or a respecified argument list:
error "%d more file(s) to edit" if arguments remain and the user was not
warned yet (`morargc`).  [original prototype: `void nomore(void)`] -/
add_decl_doc nomore

forward_decl quickly : ViM Bool
/-- ex_cmds2.c:432 `quickly()` — before editing a new file: `true` if a `!`
follows (consumed); otherwise error "No write@since last change (:%s!
overrides)" if the buffer is modified and non-empty, else `false`.
[original prototype: `int quickly(void)`] -/
add_decl_doc quickly

forward_decl resetflav : ViM Unit
/-- ex_cmds2.c:452 `resetflav()` — reset the flavor of the output to print
mode without numbering (`listf`, `nflag`, `pflag`, `poffset` = 0, then
`setflav()`); no-op in open/visual.  [original prototype: `void resetflav(void)`] -/
add_decl_doc resetflav

forward_decl serror_ : (str : Option ByteArray) → (args : Array FmtArg) → ViM Unit
/-- ex_cmds2.c:469 `serror(str, ...)` — raw entry: returns normally only when
`str` is `none` (C: `if (str == NULL) return;`); otherwise never returns.
Use `serror`. -/
add_decl_doc serror_

/-- ex_cmds2.c:469 `serror(str, ...)` — like `error` but the message is
printed with `vsmerror`, i.e. in list mode, for messages with `%s` arguments
that may contain control characters (file names, command words):
`error0(); vsmerror(str, args); error1(str)`.  No "incomplete" warning.
Never returns (every call site passes a non-NULL format; the NULL case of the
C function is only available through `serror_`).
[original prototype: `void serror(char *, ...)`] -/
@[inline] def serror {α : Type} (str : ByteArray) (args : Array FmtArg := #[]) : ViM α := do
  serror_ (some str) args
  throw Unwind.reset

forward_decl setflav : ViM Unit
/-- ex_cmds2.c:489 `setflav()` — set the flavor of the output from the flags
and options: `setnumb(nflag || value(NUMBER))`, `setlist(listf ||
value(LIST))`, `setoutt()`; no-op in open/visual.
[original prototype: `void setflav(void)`] -/
add_decl_doc setflav

forward_decl skipend : ViM Bool
/-- ex_cmds2.c:503 `skipend()` — skip white space and tell whether the command
ends there (`endcmd(peekchar())`, but a `"` does not count).
[original prototype: `int skipend(void)`] -/
add_decl_doc skipend

forward_decl tailspec : (c : Int) → ViM Unit
/-- ex_cmds2.c:514 `tailspec(c)` — set `Command` to the one-character name
`c` (for the non-word commands).  [original prototype: `void tailspec(int)`] -/
add_decl_doc tailspec

forward_decl tail : (comm : ByteArray) → ViM Unit
/-- ex_cmds2.c:527 `tail(comm)` — `tailprim(comm, 1, 0)`: read off the rest of
the command word `comm` (its first character has been consumed already).
[original prototype: `void tail(char *)`] -/
add_decl_doc tail

forward_decl tail2of : (comm : ByteArray) → ViM Unit
/-- ex_cmds2.c:534 `tail2of(comm)` — `tailprim(comm, 2, 0)`.
[original prototype: `void tail2of(char *)`] -/
add_decl_doc tail2of

forward_decl tailprim : (comm : ByteArray) → (xi : Int) → (notinvis : Bool) → ViM Unit
/-- ex_cmds2.c:543 `tailprim(comm, xi, notinvis)` — set `Command = comm` and
consume the rest of the command word from the input: the first `xi`
characters of `comm` are taken as already read, further input characters are
consumed while they continue `comm`.  If a letter follows (or `notinvis`
is set, or with `xi == 0` a byte with the 0200 bit) this is not the command:
`serror` "What?|%s: Not an editor command" (resp. "What?|%s: No such command
from open/visual" for `notinvis`), except for the historical `dl`/`dp` and
`sg`/`sc`/`sr` forms.
[original prototype: `void tailprim(register char *, int, bool)`] -/
add_decl_doc tailprim

forward_decl vcontin : (ask : Bool) → ViM Unit
/-- ex_cmds2.c:591 `vcontin(ask)` — continue after a `:` command from
open/visual: in visual, with `ask`, print "[Hit return to continue] " and
wait for a key (a `:` starts another command), then clear the echo area and
restart the terminal (`putpad(TI)`, `tostart()`); in the open modes just get
the cursor to a sane place.  Negates a positive `vcnt` first.
[original prototype: `void vcontin(bool)`] -/
add_decl_doc vcontin

forward_decl vnfl : ViM Unit
/-- ex_cmds2.c:658 `vnfl()` — put out a newline before a shell escape if in
open/visual (move to the echo line, clear it, `tostop()`), then `flush()`.
[original prototype: `void vnfl(void)`] -/
add_decl_doc vnfl

end Vi
