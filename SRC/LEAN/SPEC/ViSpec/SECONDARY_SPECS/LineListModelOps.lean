import SPEC.ViSpec.Definitions.LineListModel
/-!
# Line list model operations

Entry-by-entry descriptions of two operations of the plain-list model of the table of lines (the
model is used to state specs; the editor does not run it): copying a run of entries towards the
front of the list, which closes a gap, and clearing the flag bit (the bit that the `:g` command
uses) on a run of entries.
-/
namespace ViSpec
open Vi Vi.LineTable

/-- SECONDARY SPEC
For `p ≤ q < stop ≤ t.size`, entry `i` after `copyDown t p q stop` is entry `q + (i - p)` of
`t` for `p ≤ i < p + (stop - q)`, and entry `i` of `t` otherwise.
-/
def model_copy_down_entries : Prop :=
  ∀ (t : Array Nat) {p q stop : Nat} (_hpq : p ≤ q) (_hq : q < stop) (_hs : stop ≤ t.size)
    (i : Nat),
    (copyDown t p q stop).getD i 0 =
      if p ≤ i ∧ i < p + (stop - q) then t.getD (q + (i - p)) 0 else t.getD i 0

/-- SECONDARY SPEC
Entry `i` after `clearMarks t lo hi` is entry `i` of `t` with the mark bit cleared for
`lo ≤ i ≤ hi`, and entry `i` of `t` otherwise.
-/
def model_clear_marks_entries : Prop :=
  ∀ (t : Array Nat) (lo hi i : Nat),
    (clearMarks t lo hi).getD i 0 =
      if lo ≤ i ∧ i ≤ hi then t.getD i 0 - t.getD i 0 % 2 else t.getD i 0

end ViSpec
