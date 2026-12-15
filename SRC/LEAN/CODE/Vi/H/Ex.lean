/-
Header of `ex.c` — entry point, command-line processing, initialisation
before editing a new file.

Conventions: see the module comment of `Vi.H.ExSubr`.

Declared elsewhere:
* `setsig` (ex.c:219, the function behind the `signal(a, b)` macro of ex.h) —
  declared in `Vi.H.ExSubr` together with `pollsig`, because the two share the
  handler table of the port's signal layer (PORTING.md §5).
-/
import CODE.Vi.Basic
import CODE.Vi.CStr
import CODE.Vi.Syntax

namespace Vi

/-!
File-local, not declared (owned by `Vi.Ex`):
* `static char *progname` (ex.c:145) — `av[0]` after `tailpath`, used by
  `usage`, `needarg`, `invopt`.
-/

forward_decl erropen : ViM Unit
/-- ex.c:148 `erropen()` — redirect standard output to standard error
(`close(1); dup(2)`), for the option diagnostics.
[original prototype: `void erropen(void)`] -/
add_decl_doc erropen

forward_decl usage_ : ViM Unit
/-- ex.c:155 `usage()` — raw entry, never returns; use `usage`. -/
add_decl_doc usage_

/-- ex.c:155 `usage()` — print the usage message with `ex_printf`, `flush()`
and `exitex(1)`.  Never returns.  [original prototype: `void usage(void)`] -/
@[inline] def usage {α : Type} : ViM α := do
  usage_
  throw (Unwind.exit 1)

forward_decl needarg_ : (c : Int) → ViM Unit
/-- ex.c:166 `needarg(c)` — raw entry, never returns; use `needarg`. -/
add_decl_doc needarg_

/-- ex.c:166 `needarg(c)` — "%s: option requires an argument -- %c" for the
option letter `c`, then `usage()`.  Never returns.
[original prototype: `void needarg(int)`] -/
@[inline] def needarg {α : Type} (c : Int) : ViM α := do
  needarg_ c
  throw (Unwind.exit 1)

forward_decl invopt_ : (c : Int) → ViM Unit
/-- ex.c:175 `invopt(c)` — raw entry, never returns; use `invopt`. -/
add_decl_doc invopt_

/-- ex.c:175 `invopt(c)` — "%s: illegal option -- %c" for the option letter
`c`, then `usage()`.  Never returns.  [original prototype: `void invopt(int)`] -/
@[inline] def invopt {α : Type} (c : Int) : ViM α := do
  invopt_ c
  throw (Unwind.exit 1)

/-- ex.c:186 `tailpath(p)` — the last component of the path name `p` (the
text after the last `/`; empty if `p` ends in `/`).  Pure.
[original prototype: `char *tailpath(register char *)`] -/
def tailpath (p : ByteArray) : ByteArray := Id.run do
  let mut r := 0
  let mut i := 0
  while cget p i != 0 do
    if cget p i == 0x2f then
      r := i + 1
    i := i + 1
  return p.extract r i

forward_decl iownit : (file : ByteArray) → ViM Bool
/-- ex.c:201 `iownit(file)` — may the start-up file `file` be sourced: it
exists, and either `sourceany` is set or it is owned by the user and not
writable by group or others; a name starting with `.` additionally requires
the `exrc` option.  [original prototype: `int iownit(char *)`] -/
add_decl_doc iownit

forward_decl init : ViM Unit
/-- ex.c:248 `init()` — initialisation before editing a new file: a new temp
file (`fileinit`), empty line table (`dot = zero = truedol = unddol = dol =
fendcore`, `one = zero + 1`), `undkind = UNDNONE`, `chng = edited = 0`, all
marks cleared (`names[i] = 1`, `anymarks = 0`).
[original prototype: `void init(void)`] -/
add_decl_doc init

forward_decl main : (av : Array ByteArray) → ViM Int
/-- ex.c:273 `main(ac, av)` — the editor: process the arguments, initialise
terminal, signals and locale, read `EXINIT`/`.exrc`, run the initial
commands, then the main command loop; ends with `cleanup(1); exitex(0)`,
i.e. by throwing `Unwind.exit` (the `Int` result is C's unreachable
`return 0`).  `av` is the complete argument vector including `av[0]`
(`Sys.argv`), `ac` its size.  Called by `Main.lean`, which is the only place
that catches `Unwind.exit`.
[original prototype: `int main(register int ac, register char *av[])`] -/
add_decl_doc main

end Vi
