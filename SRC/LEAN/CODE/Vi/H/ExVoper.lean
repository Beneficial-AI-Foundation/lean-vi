/-
Header of `ex_voper.c` — decoding of operator/operand sequences of
open/visual, contextual scans, implementation of the word motions.

Parameter conventions: see the module comment of `Vi.H.ExV`.  The operator
pointer arguments are `VOp` tags (declared in `Vi.H.ExVops`, with the
dispatcher `VOp.call`).
-/
import CODE.Vi.Basic
import CODE.Vi.CStr
import CODE.Vi.H.ExVops

namespace Vi

/-!
File-local, not declared (owned by `Vi.ExVoper`):
* `static int cblank(char *cp)` (ex_voper.c:89) and the macro `blank()`.
* `cell vscandir[2]` (ex_voper.c:104) — direction of the last `/`/`?`
  search, used by `n`/`N`; not referenced by any other file.
* `static int lastFKND, lastFCHR` (ex_voper.c:126, function statics of
  `operate`) — last `f`/`F`/`t`/`T` kind and character.
-/

forward_decl operate : (c : Int) → (cnt : Int) → ViM Unit
/-- ex_voper.c:117 `operate(c, cnt)` — decode an operator/operand command:
`c` is the (mapped) command character, `cnt` the count.  Sets up the
operator routine (`moveop`/`deleteop`, see `VOp`), reads the motion, sets
`wcursor`/`wdot` to the other end of the affected area and finally calls
the operator with the motion character.
[original prototype: `void operate(register int, register int)`] -/
add_decl_doc operate

forward_decl find : (c : Int) → ViM Bool
/-- ex_voper.c:821 `find(c)` — find the single character `c` in direction
`dir` from `wcursor` within `linebuf`, advancing `wcursor`.  Result: found
(false when the edge of the line was hit).
[original prototype: `int find(int)`] -/
add_decl_doc find

forward_decl word : (op : VOp) → (cnt : Int) → ViM Bool
/-- ex_voper.c:839 `word(op, cnt)` (linked as `xword`) — do one word motion
in direction `dir` for operator `op`, with `cnt` more words to go including
this one; moves `wcursor`/`wdot` (via `lnext`).  Result: false when the
motion ran into the limit.
[original prototype: `int word(register void (*)(int), int)`] -/
add_decl_doc word

forward_decl eend : (op : VOp) → ViM Unit
/-- ex_voper.c:896 `eend(op)` — move `wcursor` to the end of the word, for
operator `op` (the cursor stays on the last character unless `op` is
`vchange` or `vdelete`).
[original prototype: `void eend(register void (*)(int))`] -/
add_decl_doc eend

forward_decl wordof : (which : Bool) → (buf : ByteArray) → (wc : Int) → ViM Bool
/-- ex_voper.c:923 `wordof(which, wc)` — is the character at `*wc` in a word
of kind `which` (the `wordch` value of the word's first character; with
liberal words, `wdkind == 0`, every non-blank qualifies)?  The C pointer
`wc` is given as buffer contents `buf` plus offset `wc`: the reference
passes pointers into `linebuf` (`wcursor`) and into `genbuf` (`cp - 1` in
`vgetline`).  [original prototype: `int wordof(int, register char *)`] -/
add_decl_doc wordof

forward_decl wordch : (buf : ByteArray) → (wc : Int) → ViM Bool
/-- ex_voper.c:936 `wordch(wc)` — is the character at `*wc` a word character
(alphanumeric or underscore; an invalid multibyte sequence counts as one)?
`buf`/`wc` as for `wordof`; the reference also passes a 2-byte local
(`cstr` in `vgetline`).  `wc` is an `Int` because the reference evaluates
`wordch(wcursor)` with `wcursor == linebuf - 1` (ex_voper.c:884) and
`wordch(cp - 1)` with `cp == genbuf` (ex_vops2.c:728, 873), i.e. reads the
byte before the buffer; the implementation must fix what that byte is.
[original prototype: `int wordch(char *)`] -/
add_decl_doc wordch

forward_decl edge : ViM Bool
/-- ex_voper.c:965 `edge()` — is `wcursor` at the last character of the
current line in direction `dir` (always true on an empty line)?
[original prototype: `int edge(void)`] -/
add_decl_doc edge

forward_decl margin : ViM Bool
/-- ex_voper.c:980 `margin()` — has `wcursor` fallen off the end of the line
(`wcursor < linebuf || wcursor[0] == 0`)?
[original prototype: `int margin(void)`] -/
add_decl_doc margin

end Vi
