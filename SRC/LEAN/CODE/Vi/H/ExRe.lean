/-
Header of `ex_re.c` — the global command, substitute, and regular expression
compilation and execution (through the regcomp/regexec of the bundled
libuxre).

Conventions: see the module comment of `Vi.H.ExSubr`.  `loc1`, `loc2`,
`braslist`, `braelist` (defined in ex_re.c:89-92 but declared `extern` in
ex_re.h) and the three `struct regexp` variables `re`, `scanre`, `subre`
belong to the ex_re.h globals module.
-/
import CODE.Vi.Basic
import CODE.Vi.CStr
import CODE.Vi.Syntax

namespace Vi

/-!
File-local, not declared (owned by `Vi.ExRe`):
* `static void compile1(void)` (ex_re.c:919) — runs `regcomp` on `re.Patbuf`.
* `bool cflag` (ex_re.c:337) — the `c` (confirm) flag of substitute;
  `int scount, slines, stotal` (ex_re.c:338) — substitution counters;
  `int casecnt`, `bool destuc` (ex_re.c:662-663) — `\u \l \U \L` state of
  `dosub`/`fixcase`/`place`.  None is referenced by another file.
* `static int gsubf` inside `compsub` (ex_re.c:390).

Prototypes of ex_proto.h without a definition in the frozen build (nothing to
port): `same` (ex_proto.h:246) and `ecmp` (ex_proto.h:247), relics of the old
built-in matcher.
-/

/-- Selects one of the three global `struct regexp` variables of ex_re.h for
the pointer arguments of `savere`, `resre` and `refree` (which compares the
pointer with `&re`, `&scanre`, `&subre`). -/
inductive ReSel where
  /-- `re` — the last regular expression. -/
  | re
  /-- `scanre` — the last scanning (address/global) regular expression. -/
  | scanre
  /-- `subre` — the last substitute regular expression. -/
  | subre
  deriving DecidableEq, Repr, Inhabited

forward_decl global : (k : Bool) → ViM Unit
/-- ex_re.c:181 `global(k)` — the `global` (`k = true`) and `v`/`g!`
(`k = false`) commands: read the pattern and the command list from the
command input, mark every line of `addr1..addr2` whose match result
(`execute(0, a)`) equals `k`, then run the command list with dot at each
marked line.  Errors "Global within global@not allowed", "Global needs
re|Missing regular expression for global", "Global command too long".
[original prototype: `void global(int)`] -/
add_decl_doc global

forward_decl gdelete : ViM Unit
/-- ex_re.c:314 `gdelete()` — the special case `g/re/d`: all lines to be
deleted are marked already; squeeze the remaining lines together.
[original prototype: `void gdelete(void)`] -/
add_decl_doc gdelete

forward_decl substitute : (c : Int) → ViM Int
/-- ex_re.c:341 `substitute(c)` — the substitute command; `c` is the command
character (`'s'`, `'&'`, `'~'`) passed on to `compsub`.  Result: the total
number of substitutions made (`stotal`).  Errors "substitution loop",
"Fail|Substitute pattern match failed" and those of `compsub`.
[original prototype: `int substitute(int)`] -/
add_decl_doc substitute

forward_decl compsub : (ch : Int) → ViM Bool
/-- ex_re.c:386 `compsub(ch)` — parse a substitute command (`ch` = `'s'`,
`'&'` or `'~'`): the pattern and right-hand side (for `'s'`), the `g`/`c`/`r`
suffixes, the count and trailing flags; selects `re`/`subre`.  Result: the
`g` (global on the line) flag `gsubf`.  Errors "Substitute needs re|Missing
regular expression for substitute", "No previous re|…", "No previous
substitute re|…".  [original prototype: `int compsub(int)`] -/
add_decl_doc compsub

forward_decl comprhs : (seof : Int) → ViM Unit
/-- ex_re.c:457 `comprhs(seof)` — read the right-hand side of a substitute up
to the delimiter character `seof` into `rhsbuf` (with the quote indicators
in `rhsquo`), handling `\`, `&`, `~` and `%` according to `magic`.  Error
"Replacement pattern too long@- limit 256 characters".
[original prototype: `void comprhs(int)`] -/
add_decl_doc comprhs

forward_decl getsub : ViM Int
/-- ex_re.c:575 `getsub()` — `AppendFn` of substitute: if `linebp` is set (a
substituted line contained a newline) make the text from `linebp` the new
`linebuf`, clear `linebp` and return 0; otherwise `EOF` (−1).
[original prototype: `int getsub(void)`] -/
add_decl_doc getsub

forward_decl dosubcon : (f : Bool) → (a : Nat) → ViM Bool
/-- ex_re.c:587 `dosubcon(f, a)` — try one substitution on the line with
line-table index `a`: `execute(f, a)` (`f = false`: fetch the line and match
from its start; `true`: continue after the previous match in `linebuf`); on
a match do the substitution (`dosub`, `scount++`) if `confirmed(a)`.
Result: whether the pattern matched.
[original prototype: `int dosubcon(bool, line *)`] -/
add_decl_doc dosubcon

forward_decl confirmed : (a : Nat) → ViM Bool
/-- ex_re.c:600 `confirmed(a)` — for the `c` flag: show line `a` with the
match underlined by `^` and read the user's answer; result `true` if it
starts with `y` (always `true` without the `c` flag).
[original prototype: `int confirmed(line *)`] -/
add_decl_doc confirmed

forward_decl ugo : (cnt : Int) → (with_ : Int) → ViM Unit
/-- ex_re.c:653 `ugo(cnt, with)` — print the character `with_` `cnt` times
(nothing if `cnt ≤ 0`).  [original prototype: `void ugo(int, int)`] -/
add_decl_doc ugo

forward_decl dosub : ViM Unit
/-- ex_re.c:666 `dosub()` — perform one substitution in `linebuf` for the
match `loc1..loc2`, building the new line in `genbuf` from `rhsbuf`/`rhsquo`
(`&`, `\1`…`\9`, case conversions; `\r` becomes a newline that later splits
the line) and copying it back; `loc2` is moved behind the inserted text.
Error "Line overflow@in substitute".  [original prototype: `void dosub(void)`] -/
add_decl_doc dosub

forward_decl fixcase : (c : Int) → ViM Int
/-- ex_re.c:788 `fixcase(c)` — apply the pending case conversion
(`casecnt`/`destuc` from `\u \l \U \L`) to the character `c` and count it
down; `c` unchanged if none is pending or `c` carries `INVBIT`.
[original prototype: `int fixcase(register int)`] -/
add_decl_doc fixcase

forward_decl place : (sp : Nat) → (l1 : Nat) → (l2 : Nat) → ViM (Option Nat)
/-- ex_re.c:818 `place(sp, l1, l2)` — copy the piece `[l1, l2)` of `linebuf`
(byte offsets: `loc1`/`loc2` or a `braslist`/`braelist` pair) to `genbuf` at
offset `sp`, through `fixcase`.  Result: the offset in `genbuf` behind the
copy, or `none` (C: NULL) when `genbuf` would overflow (`LBSIZE`).  For a
`\(…\)` group that did not take part in the match both C pointers are NULL
and nothing is copied; the caller then passes `l1 = l2`.
[original prototype: `char *place(register char *, register char *, register char *)`] -/
add_decl_doc place

forward_decl snote : (total : Int) → (lines : Int) → ViM Unit
/-- ex_re.c:855 `snote(total, lines)` — report "%d subs|%d substitutions"
(and " on %d lines") if notable.
[original prototype: `void snote(register int, register int)`] -/
add_decl_doc snote

forward_decl cerror_ : (s : ByteArray) → ViM Unit
/-- ex_re.c:868 `cerror(s)` — raw entry, never returns; use `cerror`. -/
add_decl_doc cerror_

/-- ex_re.c:868 `cerror(s)` — a regular expression error: forget the pattern
text (`re.Patbuf[0] = 0`) and `error(s)`.  Never returns.
[original prototype: `void cerror(char *)`] -/
@[inline] def cerror {α : Type} (s : ByteArray) : ViM α := do
  cerror_ s
  throw Unwind.reset

forward_decl refree : (rp : ReSel) → ViM Unit
/-- ex_re.c:876 `refree(rp)` — release the compiled expression (`Expbuf`) of
the selected regexp unless one of the other two shares it (same `Re_ident`),
and clear the field.  Not in ex_proto.h (used inside ex_re.c only, but with
external linkage).  [original prototype: `void refree(struct regexp *)`] -/
add_decl_doc refree

forward_decl savere : (store : ReSel) → ViM Unit
/-- ex_re.c:903 `savere(store)` — `refree(store)`, then copy `re` to the
selected regexp (`.scanre` or `.subre`).  The C result (`store`) is unused.
[original prototype: `struct regexp *savere(struct regexp *)`] -/
add_decl_doc savere

forward_decl resre : (store : ReSel) → ViM Unit
/-- ex_re.c:911 `resre(store)` — `refree(&re)`, then copy the selected regexp
(`.scanre` or `.subre`) to `re`.  The C result (`store`) is unused.
[original prototype: `struct regexp *resre(struct regexp *)`] -/
add_decl_doc resre

forward_decl compile : (eof : Int) → (oknl : Bool) → ViM Int
/-- ex_re.c:1020 `compile(eof, oknl)` — read a regular expression from the
command input up to the delimiter character `eof` and compile it into `re`
(translating `nomagic` and `~`).  `eof = '\\'` selects a previous expression
(`\/`, `\?` → `scanre`, `\&` → `subre`).  `oknl`: a newline may end the
pattern (every call of the reference passes 1).  Result: the delimiter to
use from here on — `eof`, or for `eof = '\\'` the character that followed.
Many errors ("Regular expressions cannot be delimited by letters or
digits", "No previous re|…", "Re too complex|…", regcomp messages, …).
[original prototype: `int compile(int, int)`] -/
add_decl_doc compile

forward_decl execute : (gf : Bool) → (addr : Option Nat) → ViM Bool
/-- ex_re.c:1249 `execute(gf, addr)` — match `re`.  `gf = false`: fetch the
line with line-table index `addr` into `linebuf` and match from its start
(`false` immediately for `addr = zero`; recompiles if `ignorecase` changed).
`gf = true`: continue in the current `linebuf` at `loc2` (not at beginning
of line; `false` if the pattern is anchored with `^`); `addr` is not used
then and the reference passes NULL (`none`).  On a match sets `loc1`, `loc2`
(and `braslist`/`braelist` when `re` is the substitute expression) and
returns `true`.  Error "Re too complex|Regular expression too complicated".
[original prototype: `int execute(int, line *)`] -/
add_decl_doc execute

end Vi
