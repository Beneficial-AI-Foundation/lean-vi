/-
Header of `ex_unix.c` — the `!` command and its variations (shell escapes,
filters), waiting for children, and the recover helper process.

Conventions: see the module comment of `Vi.H.ExSubr`.  `struct termios`
values are the raw bytes produced by `Sys.tcgetattr` (`Termios` of
`Vi.G.Tty`, an abbreviation of `ByteArray`).
-/
import CODE.Vi.Basic
import CODE.Vi.CStr
import CODE.Vi.Syntax

namespace Vi

/-!
File-local, not declared (owned by `Vi.ExUnix`):
* `static int pvec[2]` inside `filter` (ex_unix.c:325) and inside `recover`
  (ex_unix.c:388) — the pipe descriptors.
-/

forward_decl unix0 : (warn : Bool) → ViM Unit
/-- ex_unix.c:97 `unix0(warn)` — first part of a shell escape: parse the
command from the command input into `uxb`, expanding `%`, `#` and `!` (the
previous command), and echo it if something was expanded.  With `warn` do
the autowrite and print "[No write]|[No write since last change]" when the
buffer is modified.  Errors "Incomplete shell escape command@- use 'shell'
to get a shell", "Command too long", "No previous command@to substitute for
!", "No alternate filename@to substitute for #", "No filename@to substitute
for %%", "No previous command@to repeat".
[original prototype: `void unix0(int)`] -/
add_decl_doc unix0

forward_decl unixex : (opt : ByteArray) → (up : Option ByteArray) → (newstdin : Int) →
    (mode : Int) → ViM ByteArray
/-- ex_unix.c:217 `unixex(opt, up, newstdin, mode)` — fork and run the shell:
`execl(svalue(SHELL), "sh", opt, up, 0)` with `opt` = `"-c"` or `"-i"` and
`up` the command (`none`: NULL, for `:shell`).  `mode` is a bit set like an
`open` mode: bit 0 = the command's output is to be read by the editor (a
pipe is created and its read end left in `io`), bit 1 = the command's input
comes from file descriptor `newstdin` (closed in the parent afterwards if
nonzero).  The tty is set to `normf` first.  Result: the previous tty modes
(raw `struct termios`), to be handed to `unixwt`.  Errors "Can't make pipe
for filter", "No more processes".
[original prototype: `struct termios unixex(char *, char *, int, int)`] -/
add_decl_doc unixex

forward_decl unixwt : (c : Bool) → (f : ByteArray) → ViM Unit
/-- ex_unix.c:297 `unixwt(c, f)` — wait for the command started by `unixex`
to complete (`waitfor`), re-arm the signals, restore the tty modes `f` (raw
`struct termios`) if in open/visual, and — with `c`, outside open/visual and
unless `hush` — print `"!\n"` and resynchronise the terminal state.
[original prototype: `void unixwt(int, struct termios)`] -/
add_decl_doc unixwt

forward_decl filter : (mode : Int) → ViM Unit
/-- ex_unix.c:323 `filter(mode)` — run the command in `uxb` as a filter.
`mode` + 1 is the `unixex` bit set: 0 = read the command's output into the
buffer after `addr2` (`:r !cmd`), 1 = write lines `addr1..addr2` to the
command (`:w !cmd`), 2 = both, replacing the lines (`:addr!cmd`, and visual
`!`).  A child editor process feeds the lines when input is required.
Errors "Can't make pipe", "No more processes".  Also called through
`vremote` (`void (*)(int)`, with 2).
[original prototype: `void filter(register int)`] -/
add_decl_doc filter

forward_decl recover : ViM Unit
/-- ex_unix.c:386 `recover()` — set up a recover: start `exrecover <directory>
<file>` with its standard output on a pipe whose read end becomes `io`.
Errors " Can't make pipe for recovery", " Can't fork to execute recovery"
(and " No recovery routine" in the child if the `exec` fails).
[original prototype: `void recover(void)`] -/
add_decl_doc recover

forward_decl waitfor : ViM Unit
/-- ex_unix.c:416 `waitfor()` — wait until no child is left (`wait` returns
−1), recording `rpid` and the exit status of the child `pid` in `status`
(0 if it did not exit normally).  A poll point (PORTING.md §5).
[original prototype: `void waitfor(void)`] -/
add_decl_doc waitfor

forward_decl revocer : ViM Unit
/-- ex_unix.c:442 `revocer()` — the end of a recover operation: `waitfor()`;
if the recover process exited non-zero force "not edited", otherwise mark
the buffer changed.  [original prototype: `void revocer(void)`] -/
add_decl_doc revocer

end Vi
