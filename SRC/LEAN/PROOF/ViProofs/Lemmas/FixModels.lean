import SPEC.ViSpec.SPECS_FOR_HUMANS.Correctness.FixesOfInheritedBugs

namespace ViProofs.FixModels
open Vi ViSpec

theorem readState (edits : List EditOutcome) :
    (edits.flatMap editEvents).foldl partReadStep none = incompleteFile edits := by
  cases h : edits.reverse with
  | nil => simp [List.reverse_eq_nil_iff.mp h, incompleteFile]
  | cons edit rest =>
    have last := congrArg List.reverse h
    simp only [List.reverse_reverse, List.reverse_cons] at last
    rw [last]
    cases edit <;> simp [incompleteFile, editEvents, List.foldl_append, partReadStep]

end ViProofs.FixModels
