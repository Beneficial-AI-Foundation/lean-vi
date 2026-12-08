import SPEC.ViSpec.Definitions.LineListModel

/-!
# Marks

A table entry without the global-command mark bit (`Vi.LineTable.clr`) and the line a mark
resolves to (`Vi.LineTable.Resolves`), used to state how marks follow edits.  Moved from
`PROOF/ViProofs/Lemmas/LineTable.lean`.
-/

namespace Vi.LineTable

/-- The address of a table entry without the global-command mark bit. -/
@[inline] def clr (ft : Array Nat) (i : Nat) : Nat := ft.getD i 0 - ft.getD i 0 % 2

/-- Before the edit, the mark resolves (`getmark`) to `p`: `p` is the first
line of `1 ..= dol` with the mark's value. -/
def Resolves (ft : Array Nat) (v dol p : Nat) : Prop :=
  1 ≤ p ∧ p ≤ dol ∧ clr ft p = v ∧ ∀ j, 1 ≤ j → j < p → clr ft j ≠ v

end Vi.LineTable
