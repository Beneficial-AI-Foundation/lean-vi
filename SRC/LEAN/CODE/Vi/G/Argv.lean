/-
Global state of `ex_argv.h` — the argument list.

The current implementation of the argument list is poor, using an argv even
for internally done "next" commands.

Representation
* `argv0` is the argument vector itself (C: `char **`, either `main`'s `av`,
  ex.c:560, or `frob.argv` after `makargs`, ex_cmds2.c:331), *without* the
  terminating null pointer; `argc0` its length.
* `argv` — the C pointer that walks the vector (`*++argv`, ex_cmds2.c:352) —
  is the index of the current element in `argv0`.
* `args`/`args0` are the strings `*argv`/`argv0[0]`; `none` is the null
  pointer (the vector's terminator, reached after the last argument, or an
  empty vector).
* `struct glob` keeps its argument strings by value in `argv`; the character
  store `argspac` they point into in C is not represented (the port of
  `gglob` enforces the `NCARGS`/`NARGS` limits with its counters, exactly as
  the reference does with `nleft` and `argc0`).

Aliasing: `argv0`/`args0`/`args` hold values, but in C they point into
`frob` whenever the list came from `makargs`.  A `gglob(&frob)` that fails
half way ("Arg list too long") has by then overwritten part of the storage
the current list lives in, and the reference goes on using the overwritten
list (`:args` shows the first words of the failed expansion, `:next` edits
whatever `args` now points at).  To reproduce that, the C layout of `frob`
is kept beside the values (`frobSpac`, `frobPtr`), together with the pointer
values of `args0`/`args` (`args0Off`, `argsOff`) and the fact that the list
aliases `frob` (`argvIsFrob`); `gglob` refreshes the values from that layout
when it fails (`Vi.ExIo`).

Omitted (with reason)
* `gglob` (ex_argv.h:105) — function prototype (`Vi.H.ExIo`).
* `var` — C plumbing.
* There are no `xargc`/`xargv` variables in this version of the source.
-/
import CODE.Vi.Basic
import CODE.Vi.CStr
import CODE.Vi.G.Tune

namespace Vi

/-- ex_argv.h:85 `argv` — position in the argument list: index into `argv0`
of the element `args` was taken from.  (The C pointer is null until the
first `erewind`; the reference's fallback for a null `argv`, walking packed
strings with `strend(args) + 1`, is unreachable because `argv0` is always
set.) -/
initialize argv : Cell Nat ← Cell.new 0

/-- ex_argv.h:86 `argv0` — the argument vector (without its null
terminator). -/
initialize argv0 : Cell (Array ByteArray) ← Cell.new #[]

/-- ex_argv.h:87 `args` — the current argument (`*argv`), i.e. the next file
to edit; `none` = null pointer (past the last argument). -/
initialize args : Cell (Option ByteArray) ← Cell.new none

/-- ex_argv.h:88 `args0` — the first argument (`argv0[0]`); `none` = null
pointer (empty list). -/
initialize args0 : Cell (Option ByteArray) ← Cell.new none

/-- ex_argv.h:89 `argc` — number of arguments not yet visited. -/
initialize argc : Cell Int ← Cell.new 0

/-- ex_argv.h:90 `argc0` — number of arguments in `argv0`. -/
initialize argc0 : Cell Int ← Cell.new 0

/-- ex_argv.h:91 `morargc` — used with "More files to edit...". -/
initialize morargc : Cell Int ← Cell.new 0

/-- ex_argv.h:93 `firstln` — from +lineno (declared but never used by the
compiled source). -/
initialize firstln : Cell Int ← Cell.new 0

/-- ex_argv.h:94 `firstpat` — from +/pat: the command to run on the first
file (C string; `none` = null pointer).  In C a pointer into `main`'s `av`
(ex.c:401,451,453) or into the function-static `fpatbuf` of `getargs`
(ex_io.c:211); held by value. -/
initialize firstpat : Cell (Option ByteArray) ← Cell.new none

/-- ex_argv.h:97 `struct glob` — result of globbing an argument list
("Yech...").  `argv` holds the argument strings (C: `char *argv[NARGS + 1]`
pointing into `char argspac[NCARGS + sizeof (int)]`, null terminated). -/
structure Glob where
  /-- Index of current file in argv (never used by the compiled source) -/
  argc : Int := 0
  /-- Number of arguments in argv -/
  argc0 : Int := 0
  /-- the arguments ("WHAT A WASTE!") -/
  argv : Array ByteArray := #[]
  deriving Inhabited

/-- ex_argv.h:103 `frob` — the glob structure of the `next`/`args` argument
list (`makargs`, ex_cmds2.c:329). -/
initialize frob : Cell Glob ← Cell.new {}

/-- `frob.argspac` (ex_argv.h:101) as the reference fills it: the words of
the latest `gglob(&frob)` packed from offset 0, each followed by a NUL; bytes
behind the part written by the latest call keep their older contents (bytes
beyond the end of the array are the zeros of the static storage). -/
initialize frobSpac : Cell ByteArray ← Cell.new ByteArray.empty

/-- The pointer slots `frob.argv[]` (ex_argv.h:100) as offsets into
`frobSpac`; `none` = null pointer.  Slots behind those written by the latest
`gglob(&frob)` keep their older values. -/
initialize frobPtr : Cell (Array (Option Nat)) ← Cell.new #[]

/-- True while `argv0` is `frob.argv` (after `makargs`, ex_cmds2.c:331);
false while it is `main`'s `av` (ex.c:560). -/
initialize argvIsFrob : Cell Bool ← Cell.new false

/-- The pointer value of `args0` as an offset into `frobSpac` (meaningful
while `argvIsFrob`). -/
initialize args0Off : Cell (Option Nat) ← Cell.new none

/-- The pointer value of `args` as an offset into `frobSpac` (meaningful
while `argvIsFrob`). -/
initialize argsOff : Cell (Option Nat) ← Cell.new none

end Vi
