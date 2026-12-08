/-
Header of `ex_io.c` — file input/output: file name parsing, argument
globbing, reading and writing files, the `source` command, mode lines.

Conventions: see the module comment of `Vi.H.ExSubr`.  This header imports
`Vi.G.Ex` for the `ckaw` macro of ex.h (it needs `chng` and `value`).

Declared elsewhere:
* `mbtowi` (ex_io.c:984) and `widthok` (ex_io.c:1000) — declared with the
  other multibyte helpers in `Vi.H.ExSubr`; `Vi.ExIo` provides the
  `forward_impl`s.
-/
import CODE.Vi.Basic
import CODE.Vi.Sys
import CODE.Vi.CStr
import CODE.Vi.G.Ex

namespace Vi

/-!
File-local, not declared (owned by `Vi.ExIo`):
* `int altdot`, `int oldadot`, `bool wasalt` (ex_io.c:96-98) — where dot was
  in the alternate file; not referenced by any other file.
* `long cntch`, `long cntln`, `long cntnull` (ex_io.c:101-103) — i/o
  statistics (cleared by `clrstats`, printed by `iostats`); referenced only
  by ex_io.c within the editor (exrecover.c has its own copies).
* `struct glob G` (ex_io.c:366) — glob result of `getone` (`GlobSel.G`).
* `char *nextip` (ex_io.c:742) — read position of `getfile` in `genbuf`.
* `static int ovro`, `static int denied` inside `rop` (ex_io.c:407-408).
* `static char fpatbuf[32]` inside `getargs` (ex_io.c:198) — storage of the
  `+pattern` that `firstpat` points to.
* `EDF` (0), `NOTEDF` (−1), `PARTBUF` (1) (ex_io.c:603-605) — results of
  `edfile`.
-/

/-! ### Globals defined in ex_io.c (not in any header) -/

/-- ex_io.c:99 `isalt` — set by `next` (ex_cmds2.c:347) to 1 + "the next
argument is the alternate file" (so 1 or 2), consumed and reset to 0 by
`filename`.  C type `short`. -/
initialize isalt : Cell Int ← Cell.new 0

/-- ex_io.c:864 `slevel` — nesting depth of `source` commands (0 = input comes
from the original standard input).  Read by `readwc`'s caller in ex_vget.c
(`slevel == 0 ? 0 : ttyindes`).  C type `short`. -/
initialize slevel : Cell Int ← Cell.new 0

/-- ex_io.c:865 `ttyindes` — the file descriptor that holds the original
standard input (the terminal) while a `source` is active (`dup(0)` of the
outermost `source`).  C type `short`. -/
initialize ttyindes : Cell Int ← Cell.new 0

/-- Selects the `struct glob` that `gglob` fills (C passes its address). -/
inductive GlobSel where
  /-- `frob` (ex_argv.h:103) — the argument list built by `makargs`; `argv0`
  keeps pointing into it. -/
  | frob
  /-- `G` (ex_io.c:366) — the scratch result of `getone`. -/
  | G
  deriving DecidableEq, Repr, Inhabited

forward_decl filename : (comm : Int) → ViM Unit
/-- ex_io.c:114 `filename(comm)` — parse the file name argument of the
command whose character is `comm` (`'e'`, `'E'` = a doomed edit parsed only
so the user need not retype the name, `'f'`, `'r'`, `'w'`, …) into `file`,
maintaining `savedfile`, `altfile`, `altdot`, `edited`, and print the name
(with status for `'f'`).  Error "No file|No current filename".
[original prototype: `void filename(int)`] -/
add_decl_doc filename

forward_decl getargs : ViM Bool
/-- ex_io.c:194 `getargs()` — get the argument words of a command into
`genbuf` as `"echo " + words`, expanding `%` and `#` and stripping a leading
`+pattern` into `firstpat`.  Result: `false` if there are no arguments.
Errors "Pattern too long", "Argument buffer overflow", "No alternate
filename@to substitute for #", "No current filename@to substitute for %%".
[original prototype: `int getargs(void)`] -/
add_decl_doc getargs

forward_decl gscan : ViM Bool
/-- ex_io.c:270 `gscan()` — does `genbuf` contain a shell metacharacter
(one of ``~{[*?$`'"\``).  [original prototype: `int gscan(void)`] -/
add_decl_doc gscan

forward_decl gglob : (gp : GlobSel) → ViM Unit
/-- ex_io.c:285 `gglob(gp)` — split the argument words in `genbuf` into the
glob structure selected by `gp` (`argc0`, `argv`, `argspac`), running them
through the shell (`sh -c "echo …"`) when `gscan()` finds metacharacters.
The structure is filled in place, also when an error interrupts it.  Errors
"Can't make pipe to glob", "Can't fork to do glob", "Arg list too long",
"No match".  Declared in ex_argv.h:105.
[original prototype: `void gglob(struct glob *)`] -/
add_decl_doc gglob

forward_decl getone : ViM Unit
/-- ex_io.c:368 `getone()` — parse exactly one file name into `file`
(`getargs`, `gglob(&G)`).  Errors "Missing filename", "Ambiguous|Too many
file names", "Filename too long".  [original prototype: `void getone(void)`] -/
add_decl_doc getone

forward_decl samei : (sp : Sys.Stat) → (cp : ByteArray) → ViM Bool
/-- ex_io.c:390 `samei(sp, cp)` — is the file named `cp` the same inode
(device and inode number) as the one described by the `stat` result `sp`;
`false` if `cp` cannot be `stat`ed.
[original prototype: `int samei(struct stat *, char *)`] -/
add_decl_doc samei

forward_decl rop : (c : Int) → ViM Unit
/-- ex_io.c:404 `rop(c)` — read the file `file` into the buffer.  `c` is the
command character: `'e'` for an edit (or recover), `'r'` for a read.  Opens
`io`, refuses special files (" Block special file", " Teletype", …), sets
`readonly` for unwritable files, then `rop2()` and `rop3(c)`.  A missing
file is " [New file]" for `'e'`.  [original prototype: `void rop(int)`] -/
add_decl_doc rop

forward_decl rop2 : ViM Unit
/-- ex_io.c:483 `rop2()` — append the lines read from `io` after `addr2`
(`append(getfile, addr2)`) and process mode lines if `modelines` is set.
[original prototype: `void rop2(void)`] -/
add_decl_doc rop2

forward_decl iostats : ViM Bool
/-- ex_io.c:519 `iostats()` — i/o is finished: `fsync`, close `io`
(`io = -1`) and print the statistics (" %ld/%ld" or " %ld line%s, %ld
character%s", plus " (%d null)") unless `hush`.  Result: the file contained
NUL bytes (`cntnull != 0`).  [original prototype: `int iostats(void)`] -/
add_decl_doc iostats

forward_decl rop3 : (c : Int) → ViM Unit
/-- ex_io.c:565 `rop3(c)` — finish a read: `iostats()`, and for `c = 'e'`
mark the buffer edited, position dot (alternate-file line, `+pattern`
command, or line 1) and reset undo.  [original prototype: `void rop3(int)`] -/
add_decl_doc rop3

forward_decl edfile : ViM Int
/-- ex_io.c:614 `edfile()` — is `file` the edited file: `NOTEDF` (−1) if not,
`EDF` (0) if it is and the whole buffer is addressed, `PARTBUF` (1) if it is
but only part of the buffer is addressed.  [original prototype: `int edfile(void)`] -/
add_decl_doc edfile

forward_decl wop : (dofname : Bool) → ViM Unit
/-- ex_io.c:626 `wop(dofname)` — write lines `addr1..addr2` to a file.
`dofname = true`: parse `!`, `>>` and the file name from the command
(`filename('w')`); `false` (autowrite, `ckaw`): write the whole buffer to
`savedfile`.  Errors "Write forms are 'w' and 'w>>'", " File exists…",
" File is read only", " Use "w!" to write partial buffer", system errors.
[original prototype: `void wop(bool)`] -/
add_decl_doc wop

/-- ex.h:451 macro `ckaw()` — `{if (chng && value(AUTOWRITE)) wop(0);}`:
autowrite the buffer if it was changed. -/
@[inline] def ckaw : ViM Unit := do
  if (← chng.get) != 0 && (← value AUTOWRITE) != 0 then
    wop false

forward_decl getfile : ViM Int
/-- ex_io.c:745 `getfile()` — `AppendFn` for reading a file: extract the next
line from the stream `io` (buffered in `genbuf`, `ninbuf`, `nextip`) into
`linebuf`, counting characters, lines and NULs (a NUL becomes `\200`).
Result 0, or `EOF` (−1) at end of file; an unterminated last line is
delivered with the note " [Incomplete last line]".
[original prototype: `int getfile(void)`] -/
add_decl_doc getfile

forward_decl putfile : (isfilter : Bool) → ViM Unit
/-- ex_io.c:798 `putfile(isfilter)` — write lines `addr1..addr2` onto the
stream `io` (blocked through `genbuf`), counting lines and characters;
`wrerror()` on a short write.  `isfilter` is unused (true only on the call
from the filter child, ex_unix.c:346).  [original prototype: `void putfile(int)`] -/
add_decl_doc putfile

forward_decl wrerror_ : ViM Unit
/-- ex_io.c:852 `wrerror()` — raw entry, never returns; use `wrerror`. -/
add_decl_doc wrerror_

/-- ex_io.c:852 `wrerror()` — a write error occurred: if the file being
written is the edited file consider the buffer changed (`change()`), then
`syserror()`.  Never returns.  [original prototype: `void wrerror(void)`] -/
@[inline] def wrerror {α : Type} : ViM α := do
  wrerror_
  throw Unwind.reset

forward_decl source : (fil : ByteArray) → (okfail : Bool) → ViM Unit
/-- ex_io.c:868 `source(fil, okfail)` — execute the commands in file `fil`
(nested sources allowed): standard input is replaced by the file while
`commands(1, 1)` runs, with the input state saved and restored; an error
inside a nested source is passed on to the outer level.  `okfail`: do not
complain (`filioerr`) if the file cannot be opened.  Error "Too many nested
sources".  [original prototype: `void source(char *, bool)`] -/
add_decl_doc source

forward_decl clrstats : ViM Unit
/-- ex_io.c:944 `clrstats()` — clear the i/o statistics before a read or
write (`ninbuf`, `cntch`, `cntln`, `cntnull` = 0).
[original prototype: `void clrstats(void)`] -/
add_decl_doc clrstats

forward_decl checkmodeline : (lin : ByteArray) → ViM Unit
/-- ex_io.c:961 `checkmodeline(lin)` — if the line `lin` (the reference
passes `linebuf`) contains `ex:` or `vi:` followed by commands and another
`:`, execute those commands.  [original prototype: `void checkmodeline(char *)`] -/
add_decl_doc checkmodeline

forward_decl GETWC : ViM (Int × ByteArray)
/-- ex_io.c:1007 `GETWC(mb)` — read one (possibly multibyte) character from
the command input with `getchar()`.  Result `(c, mb)`: the (wide) character
or `EOF` (−1), and the C string the function leaves in the caller's buffer
`mb` — the bytes read (for `EOF`: the single byte 0377).  Error "illegal
multibyte sequence".  [original prototype: `int GETWC(char *)`] -/
add_decl_doc GETWC

end Vi
