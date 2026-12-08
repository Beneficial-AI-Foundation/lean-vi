/-
Header of `ex_vops3.c` — structured motions of open/visual: the `( ) { }
[ ]` operators (s-expressions/sentences, lists/paragraphs, defuns/sections),
indent for lisp, `()`/`{}` balancing (`%`, showmatch) and the `~` command.
(The multibyte helpers `wskipleft`/`wskipright`/`wsamechar` of this file are
declared in `Vi.H.ExSubr`, see below.)

Parameter conventions: see the module comment of `Vi.H.ExV`.  The scanning
routines (`lnext`, `lskip*`, `ltos*`) all work on the position
(`wdot`, `wcursor`) in direction `dir`, bounded by the file-static `llimit`;
they load buffer lines into `linebuf` as they go.
-/
import CODE.Vi.Basic
import CODE.Vi.CStr
import CODE.Vi.H.ExVops

namespace Vi

/-!
File-local, not declared (owned by `Vi.ExVops3`):
* `static void cswitch(char *dst, int *dn, const char *src, int *sn)`
  (ex_vops3.c:632) — case-switch one character for `vswitch`.
* `line *llimit` (ex_vops3.c:102), `void (*lf)(int)` (ex_vops3.c:103; an
  `Option VOp`, see the `VOp.lindent` marker), `bool wasend`
  (ex_vops3.c:105) — not referenced by any other file.

`xwcwidth(wint_t)` is declared in ex_proto.h (line 513) but neither defined
nor used in the frozen build; it is not declared here.
-/

/-!
Declared in `Vi.H.ExSubr`, not here (but implemented by `Vi.ExVops3`, which
must provide the `forward_impl`s):
* `int wskipleft(char *lp, char *pos)` (ex_vops3.c:704),
* `int wskipright(char *line, char *pos)` (ex_vops3.c:716),
* `int wsamechar(char *cp, int d)` (ex_vops3.c:726)
— the multibyte parts of the `skipleft`/`skipright`/`samechar` macros of
ex.h, which PORTING.md §6 assigns to `Vi.H.ExSubr` together with the macros.
-/

forward_decl llfind : (pastatom : Int) → (cnt : Int) → (f : VOp) → (limit : Option Nat) → ViM Int
/-- ex_vops3.c:115 `llfind(pastatom, cnt, f, limit)` — find over structure,
repeated `cnt` times, in direction `dir`, for the eventual operator `f`;
sets `wdot`/`wcursor`.  `pastatom` is declared `bool` but carries a mode:
0 = sentence / s-expression (`(` `)`), 1 = paragraph / past atoms (`{` `}`),
2 = word motion (`w b W B`: `word(f, cnt)` repeatedly), 3 = end-of-word
motion (`e E`: `cnt` words then `eend(f)`).  `limit` is the line not to go
past (`none` = C null pointer: `one` or `dol` depending on `dir`).  Result:
0, or −1 when the motion is impossible.
[original prototype: `int llfind(bool, int, void (*)(int), line *)`] -/
add_decl_doc llfind

forward_decl endsent : (pastatom : Int) → ViM Bool
/-- ex_vops3.c:295 `endsent(pastatom)` — is `wcursor` at the end of a
sentence (or, at the beginning of a line, at a paragraph/section
boundary)?  The argument (0/1, passed on from `llfind`) is ignored.
[original prototype: `int endsent(bool)`] -/
add_decl_doc endsent

forward_decl endPS : ViM Bool
/-- ex_vops3.c:333 `endPS()` — is `linebuf` the end of a paragraph/section:
an empty line or one of the `paragraphs`/`sections` macros?
[original prototype: `int endPS(void)`] -/
add_decl_doc endPS

forward_decl lindent : (addr : Nat) → ViM Int
/-- ex_vops3.c:343 `lindent(addr)` — lisp indent for the line `addr` (a
line-table index; callers pass `dot`, `dot + 1`, `addr`): the indent the
line should get from the structure of the preceding lines.  Clobbers
`linebuf`, `dir`, `llimit`; preserves `wcursor`/`wdot`.  Also called from
ex_cmdsub.c and ex_get.c.  [original prototype: `int lindent(line *)`] -/
add_decl_doc lindent

forward_decl lmatchp : (addr : Option Nat) → ViM Bool
/-- ex_vops3.c:399 `lmatchp(addr)` — find the parenthesis/bracket/brace
matching the first one at or after `cursor`; sets `wcursor`/`wdot` to it.
`addr` is the line limit of the search (`none` = C null pointer: `one` or
`dol` depending on the direction; `dot` while `splitw`).  Result: found.
[original prototype: `int lmatchp(line *)`] -/
add_decl_doc lmatchp

forward_decl lsmatch : (cp : Nat) → ViM Unit
/-- ex_vops3.c:427 `lsmatch(cp)` — showmatch: `cp` is the offset in `genbuf`
just after the `)`/`}` typed in insert mode (the caller's `gcursor`);
briefly moves the cursor to the matching open parenthesis if it is on the
screen (sleeps one second), beeps if there is none.  Restores `linebuf`
and `cursor`, clears `wdot`/`wcursor`.
[original prototype: `void lsmatch(char *)`] -/
add_decl_doc lsmatch

forward_decl ltosolid : ViM Bool
/-- ex_vops3.c:466 `ltosolid()` — `ltosol1("()")`.
[original prototype: `int ltosolid(void)`] -/
add_decl_doc ltosolid

forward_decl ltosol1 : (parens : ByteArray) → ViM Bool
/-- ex_vops3.c:473 `ltosol1(parens)` — skip white space (and, if `parens` is
non-empty, line ends) to something solid, then when going backwards back up
to the beginning of the atom.  `parens` is a C string value (`"()"` or
`""`).  Result: false when the limit was hit.
[original prototype: `int ltosol1(register char *)`] -/
add_decl_doc ltosol1

forward_decl lskipbal : (parens : ByteArray) → ViM Bool
/-- ex_vops3.c:492 `lskipbal(parens)` — skip to the balancing parenthesis:
`parens` is the two-character C string of the pair (`"()"`, `"[]"`,
`"{}"`).  Result: false (and `wdot = NOLINE`) when the limit was hit.
[original prototype: `int lskipbal(register char *)`] -/
add_decl_doc lskipbal

forward_decl lskipatom : ViM Bool
/-- ex_vops3.c:512 `lskipatom()` — `lskipa1("()")`.
[original prototype: `int lskipatom(void)`] -/
add_decl_doc lskipatom

forward_decl lskipa1 : (parens : ByteArray) → ViM Bool
/-- ex_vops3.c:519 `lskipa1(parens)` — skip an atom (up to white space or a
character of the C string `parens`, `"()"` or `""`), then `ltosol1(parens)`.
Result: false when the limit was hit.
[original prototype: `int lskipa1(register char *)`] -/
add_decl_doc lskipa1

forward_decl lnext : ViM Bool
/-- ex_vops3.c:541 `lnext()` — advance (`wdot`, `wcursor`) one character in
direction `dir`, moving to the next/previous line (loaded into `linebuf`)
at a line end.  Result: false when `llimit` was reached.  Also used by
`word`/`eend` (ex_voper.c).  [original prototype: `int lnext(void)`] -/
add_decl_doc lnext

forward_decl lbrack : (c : Int) → (f : VOp) → ViM Bool
/-- ex_vops3.c:578 `lbrack(c, f)` — the `[[` / `]]` motions: `c` is `'['` or
`']'`, `f` the operator.  Scans lines in direction `dir` for a section
start; sets `wdot`/`wcursor`.  Result: false when no other line was found.
Leaves the scanned line in `linebuf`.
[original prototype: `int lbrack(register int, void (*)(int))`] -/
add_decl_doc lbrack

forward_decl isa : (cp : ByteArray) → ViM Bool
/-- ex_vops3.c:616 `isa(cp)` — does `linebuf` start with `.` followed by one
of the two-character macro names listed in the C string `cp` (the value of
the `paragraphs` or `sections` option)?
[original prototype: `int isa(register char *)`] -/
add_decl_doc isa

forward_decl vswitch : (cnt : Int) → ViM Unit
/-- ex_vops3.c:667 `vswitch(cnt)` — the `~` command: switch the case of
`cnt` characters at the cursor, implemented by pushing an `r…`/`…s…ESC`
macro with `macpush`.  [original prototype: `void vswitch(int)`] -/
add_decl_doc vswitch

end Vi
