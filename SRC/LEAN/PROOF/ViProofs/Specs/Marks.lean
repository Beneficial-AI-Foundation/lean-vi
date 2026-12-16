import SPEC.ViSpec.SPECS_FOR_HUMANS.Correctness.Marks
import PROOF.ViProofs.Lemmas.LineTab
namespace ViProofs

theorem table_marks_after_delete : ViSpec.table_marks_after_delete :=
  ⟨@Vi.LineTab.mark_survives_delete, @Vi.LineTab.mark_lost_delete⟩

theorem table_marks_follow_moved_and_inserted_lines : ViSpec.table_marks_follow_moved_and_inserted_lines :=
  ⟨@Vi.LineTab.mark_follows_move, @Vi.LineTab.mark_follows_append⟩

end ViProofs
