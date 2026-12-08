import SPEC.ViSpec.SECONDARY_SPECS.LineTableEntries
import PROOF.ViProofs.Lemmas.LineTab
namespace ViProofs

theorem table_entry_read_matches_model : ViSpec.table_entry_read_matches_model :=
  @Vi.LineTab.getD_toArray

theorem table_set_if_in_bounds_matches_model : ViSpec.table_set_if_in_bounds_matches_model :=
  @Vi.LineTab.toArray_setIfInBounds

theorem table_set_matches_model : ViSpec.table_set_matches_model :=
  @Vi.LineTab.toArray_set!

theorem table_modify_matches_model : ViSpec.table_modify_matches_model :=
  @Vi.LineTab.toArray_modify

end ViProofs
