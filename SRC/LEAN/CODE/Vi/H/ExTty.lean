/-
Header of `ex_tty.c` — terminal type initialisation from the termcap data
base and calculation of the flags that depend on the tty modes.

Conventions: see the module comment of `Vi.H.ExSubr`.  `ATTN` (defined in
ex_tty.c:86 but declared `extern` in ex_tune.h) belongs to the globals
modules.  The functions `ostart`, `tostart`, `ostop`, `tostop`, `setty`,
`gTTY`, `noonl`, which ex_proto.h lists under ex_tty.c, are defined in
ex_put.c and declared in `Vi.H.ExPut`.
-/
import CODE.Vi.Basic
import CODE.Vi.CStr
import CODE.Vi.Syntax

namespace Vi

/-!
File-local, not declared (owned by `Vi.ExTty`):
* `char *xPC` (ex_tty.c:130) — the `pc` capability string (`PC = xPC[0]`).
* `char **sstrs[]`, `bool *sflags[]`, `char **fkeys[10]` (ex_tty.c:131-148)
  — tables of pointers to the capability variables, in the order of the
  two-letter names in `zap`; `fkeys` backs `fkey`.
* `static int costnum` (ex_tty.c:389) — counter of `cost`/`countnum`.
* `static char sc[2]` inside `setterm` (ex_tty.c:201).
-/

forward_decl gettmode : ViM Unit
/-- ex_tty.c:96 `gettmode()` — read the tty modes of file descriptor 1 into
`tty` and derive `ospeed` (and `slowopen` when the speed changed), `normf`,
`GT`, `NONL`, `ATTN` (and `UPPERCASE`); `ospeed = B0` if the descriptor is
not a tty.  [original prototype: `void gettmode(void)`] -/
add_decl_doc gettmode

forward_decl setterm : (type : ByteArray) → ViM Unit
/-- ex_tty.c:150 `setterm(type)` — set the terminal type to the termcap entry
named `type` (empty → `"xx"`; an unknown type is treated as `dumb` and
reported at the end with `serror` "%s: Unknown terminal type"): load the
capabilities (`zap`), window size (`setsize`), the built-in arrow-key and
suspend-character macros, cursor-motion costs, `ttylongname`, and the
`redraw`/`optimize`/`slowopen` options.
[original prototype: `void setterm(char *)`] -/
add_decl_doc setterm

forward_decl setsize : ViM Unit
/-- ex_tty.c:266 `setsize()` — determine `TLINES` and `TCOLUMNS` (environment
`LINES`/`COLUMNS`, else the tty window size, else termcap `li`/`co`) and set
the `window` and `scroll` options from them, `ospeed` and `defwind`.
[original prototype: `void setsize(void)`] -/
add_decl_doc setsize

forward_decl zap : ViM Unit
/-- ex_tty.c:324 `zap()` — fetch all boolean (`tgetflag`) and string
(`tgetstr`) capabilities of the current termcap entry into their variables.
[original prototype: `void zap(void)`] -/
add_decl_doc zap

/-- ex_tty.c:353 `gettlongname(bp, def)` — the long name of a terminal from
its termcap entry text `bp`: the second `|`-separated name of the first
field, or `dflt` (C: `def`) if the entry has only one name.  Pure (the C
function cuts the name out of `bp` in place).
[original prototype: `char *gettlongname(register char *, char *)`] -/
def gettlongname (bp : ByteArray) (dflt : ByteArray) : ByteArray := Id.run do
  let stop (c : UInt8) : Bool := c == 0 || c == 0x3a || c == 0x7c
  let mut i := 0
  while !stop (cget bp i) do
    i := i + 1
  if cget bp i != 0x7c then
    return dflt
  let s := i + 1
  let mut j := s
  while !stop (cget bp j) do
    j := j + 1
  return bp.extract s j

forward_decl fkey : (i : Int) → ViM (Option ByteArray)
/-- ex_tty.c:371 `fkey(i)` — the string sent by function key `i`: the
capability `F0`…`F9` for `0 ≤ i ≤ 9` (which may itself be NULL), `none`
(NOSTR) for any other `i`.  [original prototype: `char *fkey(int)`] -/
add_decl_doc fkey

forward_decl cost : (str : Option ByteArray) → ViM Int
/-- ex_tty.c:391 `cost(str)` — how many characters it costs to send the
capability string `str` including padding (for `TLINES` affected lines):
`tputs(str, TLINES, countnum)`.  10000 ("infinity") for `none` (NULL) and
for a string starting with `O` ("OOPS").  [original prototype: `int cost(char *)`] -/
add_decl_doc cost

forward_decl countnum : (ch : Int) → ViM Int
/-- ex_tty.c:402 `countnum(ch)` — the counting output function of `cost`
(`TputsFn.countnum`): `costnum++`; result `ch`.
[original prototype: `int countnum(int)`] -/
add_decl_doc countnum

end Vi
