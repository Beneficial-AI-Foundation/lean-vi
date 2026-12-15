import SPEC.ViSpec.SPECS_FOR_HUMANS.Correctness.LineListEditing
import PROOF.ViProofs.Lemmas.LineTab
import PROOF.ViProofs.Lemmas.EditSteps
namespace ViProofs

theorem table_undo_of_delete_restores_lines_and_marks : ViSpec.table_undo_of_delete_restores_lines_and_marks :=
  ⟨@Vi.LineTab.undo_of_delete_restores_table, @Vi.LineTab.mark_restored_undo⟩

theorem table_insert_then_delete_restores : ViSpec.table_insert_then_delete_restores :=
  @Vi.LineTab.delete_after_insert

theorem table_block_swap : ViSpec.table_block_swap :=
  @Vi.LineTab.block_swap

theorem table_open_slot : ViSpec.table_open_slot :=
  @Vi.LineTab.open_slot

theorem delete_steps_remove_exactly_the_lines : ViSpec.delete_steps_remove_exactly_the_lines :=
  @Vi.EditSteps.delete_removes_range

theorem undo_steps_after_delete_restore : ViSpec.undo_steps_after_delete_restore :=
  @Vi.EditSteps.undo_restores_delete

end ViProofs
