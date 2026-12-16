import SPEC.ViSpec.SECONDARY_SPECS.SwapAndBack
import PROOF.ViProofs.Lemmas.LineTab
namespace ViProofs

theorem table_undo_of_delete_restores_lines_and_marks : ViSpec.table_undo_of_delete_restores_lines_and_marks :=
  ⟨@Vi.LineTab.undo_of_delete_restores_table, @Vi.LineTab.mark_restored_undo⟩

end ViProofs
