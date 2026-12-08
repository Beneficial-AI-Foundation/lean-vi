import SPEC.ViSpec.SPECS_FOR_HUMANS.Correctness.LineListEditing
import PROOF.ViProofs.Lemmas.LineTable
namespace ViProofs

theorem model_undo_of_delete_restores_lines_and_marks : ViSpec.model_undo_of_delete_restores_lines_and_marks :=
  ⟨@Vi.LineTable.undo_delete_table, @Vi.LineTable.mark_restored_undo⟩

theorem model_insert_then_delete_restores : ViSpec.model_insert_then_delete_restores :=
  @Vi.LineTable.delete_after_insert

theorem model_block_swap : ViSpec.model_block_swap :=
  @Vi.LineTable.rotate_eq

theorem model_open_slot : ViSpec.model_open_slot :=
  @Vi.LineTable.openSlot_eq

end ViProofs
