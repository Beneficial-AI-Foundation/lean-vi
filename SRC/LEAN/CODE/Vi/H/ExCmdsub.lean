/-
Header of `ex_cmdsub.c` — the subroutines that implement the command mode
functions append, args, copy, delete, join, move, put, shift, tag, yank, z,
undo, map and macro execution.

Conventions: see the module comment of `Vi.H.ExSubr`.  `endline` (defined in
ex_cmdsub.c:94 but declared `extern` in ex.h) is in `Vi.G.Ex`.
-/
import CODE.Vi.Basic
import CODE.Vi.CStr
import CODE.Vi.Syntax

namespace Vi

/-!
File-local, not declared (owned by `Vi.ExCmdsub`):
* `static int jnoop(void)` (ex_cmdsub.c:320) — the line source of `join`
  (`AppendFn.jnoop`); returns `--jcount`.
* `static int jcount` (ex_cmdsub.c:274).
* `static void splitit(void)` (ex_cmdsub.c:894) — the dashed separator line
  of `z=`.
* `static void intmac(int **dp, char *cp)` (ex_cmdsub.c:1306) — builds the
  wide-character copy (`icap`) of a macro's `cap` in `imapspace`.
* `line *tad1` (ex_cmdsub.c:95) — source position of `getcopy`/`getput`;
  not referenced by any other file.
* `bool zhadpr`, `bool znoclear`, `short zweight` (ex_cmdsub.c:828-830) —
  state shared by `zop` and `zop2`; not referenced by any other file.
-/

/-- The line-source functions passed to `append` (`int (*f)(void)`): each
call delivers the next line in `linebuf` and returns 0, or returns `EOF`
(−1) when there are no more lines.  `append` compares the pointer
(`f == getsub`, `f == gettty`), hence a tag.  Every function ever passed is
listed. -/
inductive AppendFn where
  /-- `gettty` (ex_get.c:253) — text input of `a`/`i`/`c` (ex_cmds.c:252,317,396). -/
  | gettty
  /-- `jnoop` (ex_cmdsub.c:320, static) — the single joined line (`join`). -/
  | jnoop
  /-- `getcopy` (ex_cmdsub.c:409) — lines `tad1..addr2` (`move1` for copy). -/
  | getcopy
  /-- `getput` (ex_cmdsub.c:422) — the lines of the undo save area (`put`). -/
  | getput
  /-- `getsub` (ex_re.c:575) — the remainder of a line split by substitute. -/
  | getsub
  /-- `getREG` (ex_temp.c:633) — the lines of a named register (`putreg`). -/
  | getREG
  /-- `getfile` (ex_io.c:745) — lines of the file/pipe open on `io`
  (`rop2`, `filter`). -/
  | getfile
  /-- `vgetsplit` (ex_vops2.c) — the parts of a line split in visual insert
  (`vdoappend`, ex_vops2.c:1040). -/
  | vgetsplit
  deriving DecidableEq, Repr, Inhabited

/-- Selects one of the three macro tables of ex_tty.h for the
`struct maps *` argument of `addmac1`/`addmac` (the C code compares the
pointer: `mp == arrows`).  (`Vi.MapsTab` of `Vi.H.ExVget` is the two-table
subset that `map` accepts.) -/
inductive MapSel where
  /-- `arrows` — command-mode maps (`:map`), the first five being the keypad
  keys. -/
  | arrows
  /-- `immacs` — insert-mode maps (`:map!`). -/
  | immacs
  /-- `abbrevs` — abbreviations (`:abbreviate`). -/
  | abbrevs
  deriving DecidableEq, Repr, Inhabited

forward_decl append : (f : AppendFn) → (a : Nat) → ViM Int
/-- ex_cmdsub.c:104 `append(f, a)` — append after the line with line-table
index `a` the lines delivered by `f` (called until it returns nonzero),
keeping `dot`, `dol`, `unddol`, `truedol`, `undap2` consistent after each
line and setting up undo (`undap1`, `undap2`, `undkind`) unless
`f == getsub`.  Result: the number of lines appended.  Error "Out of
memory@- too many lines in file" when `morelines()` fails.
[original prototype: `int append(int (*)(void), line *)`] -/
add_decl_doc append

forward_decl appendnone : ViM Unit
/-- ex_cmdsub.c:147 `appendnone()` — set the undo state for "nothing was
appended at `addr1`" (if `FIXUNDO`).  [original prototype: `void appendnone(void)`] -/
add_decl_doc appendnone

forward_decl pargs : ViM Unit
/-- ex_cmdsub.c:160 `pargs()` — print the argument list with `[]` around the
current file (`:args`).  [original prototype: `void pargs(void)`] -/
add_decl_doc pargs

forward_decl delete : (hush : Bool) → ViM Unit
/-- ex_cmdsub.c:183 `delete(hush)` — delete lines `addr1..addr2`: normally
move them to the undo save area behind `dol`, inside a global/macro
(`!FIXUNDO`) really remove them.  Unless `hush`, report with `killed()`.
Also called through `vremote` (`void (*)(int)`, always with 0).
[original prototype: `void delete(int)`] -/
add_decl_doc delete

forward_decl deletenone : ViM Unit
/-- ex_cmdsub.c:243 `deletenone()` — set the undo state for "nothing was
deleted" (`squish()`, `unddel = addr1`; if `FIXUNDO`).
[original prototype: `void deletenone(void)`] -/
add_decl_doc deletenone

forward_decl squish : ViM Unit
/-- ex_cmdsub.c:258 `squish()` — crush out the undo save area (`dol+1 ..
unddol`), moving the open/visual save area down in its place.
[original prototype: `void squish(void)`] -/
add_decl_doc squish

forward_decl join : (c : Bool) → ViM Unit
/-- ex_cmdsub.c:281 `join(c)` — join lines `addr1..addr2` into one.  With
`c = false` leading white space of the joined lines is replaced by one space
(two after a `.`, none before a `)`); `c = true` is `j!` (lines are
concatenated as they are).  Error "Line overflow|Result line of join would
be too long" only if `grow` fails.  Also called through `vremote`
(`void (*)(int)`, with 0).  The linker name is `xjoin`
(`#define join xjoin`, ex_proto.h:81).  [original prototype: `void join(int)`] -/
add_decl_doc join

forward_decl move1 : (cflag : Bool) → (addrt : Nat) → ViM Unit
/-- ex_cmdsub.c:332 `move1(cflag, addrt)` — move (`cflag = false`) or copy
(`cflag = true`) lines `addr1..addr2` to after the line with line-table index
`addrt`; the hard work of `move`, also used by `undo`.  Errors "That move
would do nothing!", "Move to a moved line".
[original prototype: `void move1(int, line *)`] -/
add_decl_doc move1

forward_decl move : ViM Unit
/-- ex_cmdsub.c:386 `move()` — the `move` and `copy`/`t` commands (decided by
`Command[0] == 'm'`): parse the destination address (`serror` "%s
where?|%s requires a trailing address"), `newline()`, `move1`, `killed()`.
[original prototype: `void move(void)`] -/
add_decl_doc move

forward_decl getcopy : ViM Int
/-- ex_cmdsub.c:409 `getcopy()` — `AppendFn` of copy: fetch the next line
`*tad1++` into `linebuf`; `EOF` (−1) when `tad1 > addr2`, else 0.
[original prototype: `int getcopy(void)`] -/
add_decl_doc getcopy

forward_decl getput : ViM Int
/-- ex_cmdsub.c:422 `getput()` — `AppendFn` of `put`: fetch the next line of
the undo save area (`tad1`, up to `unddol`) into `linebuf`; `EOF` (−1) at
its end, else 0.  [original prototype: `int getput(void)`] -/
add_decl_doc getput

forward_decl put : (unused : Int) → ViM Unit
/-- ex_cmdsub.c:434 `put(unused)` — put the lines of the undo save area back
into the buffer after `addr2` (in open/visual a ragged put via `pragged(1)`
when `pkill` is set).  Error "Cannot put inside global/macro".  The
parameter is unused; it exists because the function is also called through
`vremote` (`void (*)(int)`).  [original prototype: `void put(int)`] -/
add_decl_doc put

forward_decl pragged : (kill : Bool) → ViM Unit
/-- ex_cmdsub.c:460 `pragged(kill)` — a put of a group of lines into the
middle of the current line (open/visual only).  `kill = true`: the `pkill`
trims have meaning (called from `put`); `false` on the call from `putreg`.
[original prototype: `void pragged(int)`] -/
add_decl_doc pragged

forward_decl shift : (c : Int) → (cnt : Int) → ViM Unit
/-- ex_cmdsub.c:497 `shift(c, cnt)` — shift lines `addr1..addr2` by
`cnt * shiftwidth` columns: right for `c = '>'`, left for `'<'`; any other
`c` (`'='`) re-indents for lisp with `lindent`.
[original prototype: `void shift(int, int)`] -/
add_decl_doc shift

forward_decl tagfind : (quick : Bool) → ViM Unit
/-- ex_cmdsub.c:554 `tagfind(quick)` — the `tag` command: read the tag name
from the command input (default `lasttag`), binary-search the files of the
`tags` option, edit the file found (unless it is the current one; `quick` =
a `!` was given, i.e. no autowrite and no "No write" check) and execute the
tag's search command.  Errors "Bad tag|Give one tag per line", "No previous
tag", "%s: Bad tags file entry", "No tags file", "%s: No such tag@in tags
file".  [original prototype: `void tagfind(bool)`] -/
add_decl_doc tagfind

forward_decl yank : (unused : Int) → ViM Unit
/-- ex_cmdsub.c:808 `yank(unused)` — save lines `addr1..addr2` in the undo
save area as though they had been deleted.  Error "Can't yank inside
global/macro".  The parameter is unused (called through `vremote`,
`void (*)(int)`).  [original prototype: `void yank(int)`] -/
add_decl_doc yank

forward_decl zop : (hadpr : Bool) → ViM Unit
/-- ex_cmdsub.c:833 `zop(hadpr)` — the `z` command: parse its operator
(`+ - ^ . =`, repeated for a weight) and line count, set the addresses and
call `zop2`.  `hadpr` = a prompt was printed for this command (so `z` at
end of input can overprint it).  [original prototype: `void zop(int)`] -/
add_decl_doc zop

forward_decl zop2 : (lines : Int) → (op : Int) → ViM Unit
/-- ex_cmdsub.c:904 `zop2(lines, op)` — print a window of `lines` lines
positioned according to the operator character `op` (`'+'`, `'-'`, `'^'`,
`'.'`, `'='`, 0, or `EOF` for a plain `z`/end of input) relative to `addr2`.
Errors "At EOF", "Hit BOTTOM", "Hit TOP".  Also called from visual
(ex_vmain.c:1338).  [original prototype: `void zop2(register int, register int)`] -/
add_decl_doc zop2

forward_decl plines : (adr1 : Int) → (adr2 : Int) → (movedot : Bool) → ViM Unit
/-- ex_cmdsub.c:983 `plines(adr1, adr2, movedot)` — print the lines with
line-table indices `adr1..adr2` (inclusive; nothing if `adr1 > adr2`) with
the current `Pline`; with `movedot` set `dot` to each line as it is printed.
[original prototype: `void plines(line *, register line *, bool)`] -/
add_decl_doc plines

forward_decl pofix : ViM Unit
/-- ex_cmdsub.c:1000 `pofix()` — in open/visual with `Outchar != termchar`:
`vnfl()` and `setoutt()`, so that following output is printed below the
screen image.  [original prototype: `void pofix(void)`] -/
add_decl_doc pofix

forward_decl somechange : ViM Unit
/-- ex_cmdsub.c:1014 `somechange()` — be (almost) sure there was a change
before claiming to undo: errors "Nothing to undo" / "Nothing changed|Last
undoable command didn't change anything".
[original prototype: `void somechange(void)`] -/
add_decl_doc somechange

forward_decl undo : (c : Bool) → ViM Unit
/-- ex_cmdsub.c:1066 `undo(c)` — undo the last change (its own inverse).
`c = false` checks with `somechange()` first; `c = true` (`u!`, and the
internal calls from `pragged` and visual) skips the check.  Error "Can't
undo in global@commands".  [original prototype: `void undo(bool)`] -/
add_decl_doc undo

forward_decl mapcmd : (un : Bool) → (ab : Bool) → ViM Unit
/-- ex_cmdsub.c:1212 `mapcmd(un, ab)` — the `map`, `unmap`, `abbreviate` and
`unabbreviate` commands: `un` = this is an un-command, `ab` = it concerns
abbreviations (otherwise `arrows`, or `immacs` if a `!` follows).  Without
arguments lists the table.  Errors "Missing lhs", "Missing rhs" and those of
`addmac`.  [original prototype: `void mapcmd(int, int)`] -/
add_decl_doc mapcmd

forward_decl addmac1 : (src : Option ByteArray) → (dest : Option ByteArray) →
    (dname : Option ByteArray) → (mp : MapSel) → (force : Bool) → ViM Unit
/-- ex_cmdsub.c:1330 `addmac1(src, dest, dname, mp, force)` — add a macro
definition to table `mp`: the character sequence `src` is mapped to `dest`,
overriding an existing mapping of `src`; `dest = none` (NOSTR) unmaps;
`dname` is what listings show (`none`: `src`).  `src = none` occurs for the
keypad keys the terminal does not have (`addmac1(KU, "k", "up", arrows, 1)`).
`force` (only `setterm`'s built-in arrow keys) skips the "No tail
recursion"/"Too dangerous to map that" checks and the "Missing lhs" check.
Other errors: "Not mapped|That macro wasn't mapped", "Too many macros",
"Too much macro text".  Declared in ex_tty.h:247.
[original prototype: `void addmac1(register char *, register char *, register char *, register struct maps *, int)`] -/
add_decl_doc addmac1

/-- ex_tty.h:249 macro `addmac(a, b, c, d)` — `addmac1(a, b, c, d, 0)`. -/
@[inline] def addmac (src dest dname : Option ByteArray) (mp : MapSel) : ViM Unit :=
  addmac1 src dest dname mp false

forward_decl cmdmac : (c : Int) → ViM Unit
/-- ex_cmdsub.c:1432 `cmdmac(c)` — execute the contents of register `c` as
command mode commands (`@c`, `*c`), once for each line `addr1..addr2` with
`dot` set to it.  `c` is the register character (a `char` in C; stored in
`lastmac`).  [original prototype: `void cmdmac(char)`] -/
add_decl_doc cmdmac

end Vi
