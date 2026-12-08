import SPEC.ViSpec.SPECS_FOR_HUMANS.Correctness.LineTableStorage
import PROOF.ViProofs.Lemmas.LineTab
namespace ViProofs

theorem table_block_operations_match_model : ViSpec.table_block_operations_match_model :=
  ⟨@Vi.LineTab.toArray_rotate, @Vi.LineTab.toArray_reverseRange, @Vi.LineTab.toArray_openSlot,
   @Vi.LineTab.toArray_copyDown, @Vi.LineTab.toArray_copyAsc, @Vi.LineTab.toArray_copyDesc,
   @Vi.LineTab.toArray_clearMarks⟩

theorem table_searches_match_model : ViSpec.table_searches_match_model :=
  ⟨@Vi.LineTab.findMarked_eq, @Vi.LineTab.findLine_eq⟩

theorem table_reads_and_appends_match_model : ViSpec.table_reads_and_appends_match_model :=
  ⟨@Vi.LineTab.get!_eq, @Vi.LineTab.toArray_push_of_reachable, @Vi.LineTab.toArray_single,
   @Vi.LineTab.toArray_lt⟩

theorem table_entry_store_and_read : ViSpec.table_entry_store_and_read :=
  ⟨@Vi.LineTab.rd_wr_self, @Vi.LineTab.rd_wr_other⟩

theorem table_saved_image_matches_model : ViSpec.table_saved_image_matches_model :=
  @Vi.LineTab.ptrBytes_eq

end ViProofs
