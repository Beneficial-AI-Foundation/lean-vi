/-
Two's-complement bit operations on `Int`.

PORTING.md §3 maps every C integer that carries flag bits (`QUOTE`, `INVBIT`,
`MULTICOL`, `TRIM`, `hold`, tty mode words held as `int` …) to `Int` and
prescribes `&&&`, `|||`, `^^^` for the bit operations.  The Lean 4.36 core
library only provides `~~~`, `<<<` and `>>>` on `Int`, so the missing
instances are defined here (infinite two's complement, i.e. exactly C's
semantics for values that fit the C type).

Usage note: a numeric literal next to these operators is elaborated as `Nat`
unless its type is given — write `c &&& (0o177 : Int)` or use a named `Int`
constant.

(This module has no counterpart in the reference; it is imported by
`Vi.G.Ex` so that every engine module sees the instances.  It belongs in the
foundation — see the note in the final report of the `Vi.G` work.)
-/
import CODE.Vi.Basic

namespace Vi

/-- `a & b` on two's-complement integers of unbounded width (general case). -/
private def intLandGen (a b : Int) : Int :=
  match a, b with
  | .ofNat m, .ofNat n => .ofNat (m &&& n)
  -- `-[n+1]` is `~n`:  m & ~n  =  m ^ (m & n)
  | .ofNat m, .negSucc n => .ofNat (m ^^^ (m &&& n))
  | .negSucc m, .ofNat n => .ofNat (n ^^^ (n &&& m))
  -- ~m & ~n = ~(m | n)
  | .negSucc m, .negSucc n => .negSucc (m ||| n)

/-- `a | b` on two's-complement integers of unbounded width (general case). -/
private def intLorGen (a b : Int) : Int :=
  match a, b with
  | .ofNat m, .ofNat n => .ofNat (m ||| n)
  -- m | ~n = ~(n & ~m) = ~(n ^ (n & m))
  | .ofNat m, .negSucc n => .negSucc (n ^^^ (n &&& m))
  | .negSucc m, .ofNat n => .negSucc (m ^^^ (m &&& n))
  -- ~m | ~n = ~(m & n)
  | .negSucc m, .negSucc n => .negSucc (m &&& n)

/-- `a ^ b` on two's-complement integers of unbounded width (general case). -/
private def intXorGen (a b : Int) : Int :=
  match a, b with
  | .ofNat m, .ofNat n => .ofNat (m ^^^ n)
  | .ofNat m, .negSucc n => .negSucc (m ^^^ n)
  | .negSucc m, .ofNat n => .negSucc (m ^^^ n)
  | .negSucc m, .negSucc n => .ofNat (m ^^^ n)

/-- Both operands fit in 32 bits (every flag word and character of the
engine): two's-complement `Int32` operations give the same result as the
unbounded definitions, without allocating.  Measured: the general `match`
versions were 8% of the CPU time of visual-mode redraws. -/
@[inline] private def fits32 (a b : Int) : Bool :=
  -2147483648 ≤ a && a ≤ 2147483647 && -2147483648 ≤ b && b ≤ 2147483647

/-- `a & b` on two's-complement integers of unbounded width. -/
def intLand (a b : Int) : Int :=
  if fits32 a b then (a.toInt32 &&& b.toInt32).toInt else intLandGen a b

/-- `a | b` on two's-complement integers of unbounded width. -/
def intLor (a b : Int) : Int :=
  if fits32 a b then (a.toInt32 ||| b.toInt32).toInt else intLorGen a b

/-- `a ^ b` on two's-complement integers of unbounded width. -/
def intXor (a b : Int) : Int :=
  if fits32 a b then (a.toInt32 ^^^ b.toInt32).toInt else intXorGen a b

instance instAndOpInt_vi : AndOp Int := ⟨intLand⟩
instance instOrOpInt_vi : OrOp Int := ⟨intLor⟩
instance instXorOpInt_vi : XorOp Int := ⟨intXor⟩

/-- The value of a C `int` expression: the unbounded result reduced to 32
bits two's complement.  Signed overflow is undefined behaviour in C; the
frozen build (gcc -O0) wraps.  Used where a count can overflow (counts are
typed in without limit: `vgetcnt`, `getnum`). -/
def cint32 (v : Int) : Int :=
  let m := v % 4294967296
  if m ≥ 2147483648 then m - 4294967296 else m

end Vi
