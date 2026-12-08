import SPEC.ViSpec.SPECS_FOR_HUMANS.Correctness.Marks
import PROOF.ViProofs.Lemmas.LineTable
namespace ViProofs

theorem model_marks_after_delete : ViSpec.model_marks_after_delete :=
  ⟨@Vi.LineTable.mark_survives_delete, @Vi.LineTable.mark_lost_delete⟩

theorem model_marks_follow_moved_and_inserted_lines : ViSpec.model_marks_follow_moved_and_inserted_lines :=
  ⟨@Vi.LineTable.mark_follows_move, @Vi.LineTable.mark_follows_append⟩

end ViProofs
