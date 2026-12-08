/-
Global state of `ex_re.h` — regular expressions, as compiled with `UXRE`
(the regular expression matcher is libuxre's `regcomp`/`regexec`; the
historic node constants, `circfl`, `nbra`, `locs`, `expbuf` … of the built-in
matcher are not compiled).

There are three regular expressions here, the previous (in `re`), the
previous substitute (in `subre`) and the previous scanning (in `scanre`).

Representation of `struct regexp`
* `Expbuf` (a `void *` to a heap allocated, compiled `regex_t`) is the field
  `Expr : Option ByteArray`: the UXRE-syntax pattern text that was handed to
  `regcomp` (`none` = null pointer = nothing compiled).  Together with
  `Flags` it identifies the compiled expression; the regex module caches the
  compilation internally, so copying a `ReState` (`savere`/`resre`) shares
  the compiled form exactly like the C pointer copy, and `refree` only has to
  clear the field.
* `Patbuf` (a `char *` to a heap buffer of `2*LBSIZE + 1` bytes) is an
  `Option (IO.Ref ByteArray)`, i.e. still a *pointer*: `savere`/`resre` copy
  the structure bitwise, so `scanre.Patbuf`/`subre.Patbuf` alias `re.Patbuf`,
  `cerror` writes through it (`re.Patbuf[0] = '\0'`, ex_re.c:871) and the
  tests `scanre.Patbuf[0] == 0` (ex_re.c:1043,1049) read through the alias —
  after `compile` has `free`d and re-allocated the buffer (ex_re.c:1031).
  A by-value string could not express this; how the freed/re-allocated
  buffer is modelled (the allocator normally hands out the same block again)
  is decided and documented by the owner of ex_re.c.

Omitted (with reason)
* `savere`, `resre` (ex_re.h:114,115) — function prototypes (`Vi.H.ExRe`).
* `var` — C plumbing.
* The `REG_*` flag and error constants are libuxre's (`regex.h`), not
  ex_re.h's: they come with the regex module.
-/
import CODE.Vi.Basic
import CODE.Vi.CStr
import CODE.Vi.G.Tune
import CODE.Vi.G.Ex

namespace Vi

/-- ex_re.h:87 `struct regexp` — a regular expression in its three forms:
source text, compiled expression, and the facts `compile` derived from it.
See the module comment for `Patbuf` and `Expr`. -/
structure ReState where
  /-- `char *Patbuf` — the pattern text in libuxre syntax as built by
  `compile` (ex_re.c:1031-1242); a shared, mutable heap buffer; `none` = null
  pointer (nothing compiled yet). -/
  Patbuf : Option (IO.Ref ByteArray) := none
  /-- `long Re_ident` — identity of the compiled expression: incremented by
  every `compile1` (ex_re.c:1016); equal idents mean a shared `Expbuf`. -/
  Re_ident : Int := 0
  /-- `void *Expbuf` — the compiled `regex_t`, represented by the pattern
  text given to `regcomp`; `none` = null pointer. -/
  Expr : Option ByteArray := none
  /-- `bool Circfl` — pattern starts with `^` (ex_re.c:1070-1072; 0/1). -/
  Circfl : Bool := false
  /-- `short Nbra` — number of `\( \)` pairs, at most `NBRA`. -/
  Nbra : Int := 0
  /-- `int Flags` — the `regcomp` flags used (`REG_ICASE`, `REG_ANGLES`, …). -/
  Flags : Int := 0
  /-- `int Length` — size estimate `rcnt*32 + 2*strlen(Patbuf) + 5`
  (ex_re.c:1242). -/
  Length : Int := 0
  deriving Inhabited

/-- The C field name of `Expr`: `rp->Expbuf` (compare with `none` for the
null tests of the reference). -/
@[inline] def ReState.Expbuf (r : ReState) : Option ByteArray := r.Expr

/-- ex_re.h:103 `re` — last re. -/
initialize re : Cell ReState ← Cell.new {}

/-- ex_re.h:104 `scanre` — last scanning re. -/
initialize scanre : Cell ReState ← Cell.new {}

/-- ex_re.h:105 `subre` — last substitute re. -/
initialize subre : Cell ReState ← Cell.new {}

/-- ex_re.h:107 `loc1` (ex_re.c:91) — where re began to match: offset into
`linebuf`; `none` is the null pointer (ex_addr.c:233,363, tested by
ex_voper.c:786). -/
initialize loc1 : Cell (Option Nat) ← Cell.new none

/-- ex_re.h:108 `loc2` (ex_re.c:92) — first char after re match: offset into
`linebuf` (null in C until the first match; never tested for null). -/
initialize loc2 : Cell Nat ← Cell.new 0

/-! ### Definitions for substitute (ex_re.h:117-124) -/

/-- ex_re.h:120 `braslist` (ex_re.c:89) — starts of `\(\)`'ed text in lhs:
`NBRA` offsets into `linebuf`; `none` = null (group did not participate,
ex_re.c:1290). -/
initialize braslist : Cell (Array (Option Nat)) ← Cell.new (Array.replicate NBRA none)

/-- ex_re.h:121 `braelist` (ex_re.c:90) — ends of `\(\)`'ed text in lhs:
`NBRA` offsets into `linebuf`; `none` = null. -/
initialize braelist : Cell (Array (Option Nat)) ← Cell.new (Array.replicate NBRA none)

/-- ex_re.h:122 `rhsbuf` — rhs of last substitute (C string).  Capacity
`RHSSIZE`. -/
initialize rhsbuf : Cell ByteArray ← Cell.new ByteArray.empty

/-- ex_re.h:124 `rhsquo` — quote indicator for `rhsbuf`: byte `i` is nonzero
iff `rhsbuf[i]` was quoted.  A parallel array, not a C string (its length is
that of `rhsbuf`).  Capacity `RHSSIZE`. -/
initialize rhsquo : Cell ByteArray ← Cell.new ByteArray.empty

end Vi
