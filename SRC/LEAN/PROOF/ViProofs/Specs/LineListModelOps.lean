import SPEC.ViSpec.SECONDARY_SPECS.LineListModelOps
import PROOF.ViProofs.Lemmas.LineTable
namespace ViProofs

theorem model_copy_down_entries : ViSpec.model_copy_down_entries :=
  @Vi.LineTable.getD_copyDown

theorem model_clear_marks_entries : ViSpec.model_clear_marks_entries :=
  @Vi.LineTable.getD_clearMarks

end ViProofs
