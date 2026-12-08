import CODE.Vi.Core.LineTab

/-! # The compact line table seen as a list of numbers
`toArray` and `pushZeros` are used only to state specs: no program runs them.  Moved verbatim
from `CODE/Vi/Core/LineTab.lean`.
-/

namespace Vi
namespace LineTab

/-- Append `n` zero entries (`morelines`). -/
def pushZeros (t : LineTab) (n : Nat) : LineTab :=
  ⟨t.data ++ ⟨Array.replicate (4 * n) 0⟩⟩

/-- The entries as an `Array Nat` (the specification's view; used by the proofs). -/
def toArray (t : LineTab) : Array Nat := (Array.range t.size).map fun i => t.getD i 0

end LineTab
end Vi
