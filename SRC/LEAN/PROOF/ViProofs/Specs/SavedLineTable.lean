import SPEC.ViSpec.SECONDARY_SPECS.SavedLineTable
import PROOF.ViProofs.Lemmas.LineTab
namespace ViProofs

theorem line_table_image_read_back : ViSpec.line_table_image_read_back :=
  @Vi.TempFile.ptrAt_ptrBytes

theorem table_saved_image_matches_model : ViSpec.table_saved_image_matches_model :=
  @Vi.LineTab.ptrBytes_eq

end ViProofs
