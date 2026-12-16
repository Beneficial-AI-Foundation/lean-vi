import SPEC.ViSpec.SPECS_FOR_HUMANS.Correctness.TempFileAddresses
import PROOF.ViProofs.Lemmas.TempFile
import PROOF.ViProofs.Lemmas.TempEnd
namespace ViProofs

theorem line_address_roundtrip : ViSpec.line_address_roundtrip :=
  ⟨@Vi.TempFile.mkLine_decode, @Vi.TempFile.decompose⟩

theorem line_address_mark_bit_irrelevant : ViSpec.line_address_mark_bit_irrelevant :=
  @Vi.TempFile.mark_bit_irrelevant

theorem line_address_ranges_do_not_overlap : ViSpec.line_address_ranges_do_not_overlap :=
  ⟨⟨rfl, rfl⟩, @Vi.TempFile.text_disjoint, @Vi.TempFile.ptrblock_disjoint, @Vi.TempFile.tlineNext_even⟩

theorem long_line_continues_in_next_block : ViSpec.long_line_continues_in_next_block :=
  ⟨⟨rfl, rfl⟩, @Vi.TempFile.span_next, @Vi.TempFile.span_iter⟩

theorem stored_places_do_not_overlap : ViSpec.stored_places_do_not_overlap :=
  ⟨fun _ steps he => (Vi.storedPlaces_bounds steps he).2, Vi.storedPlaces_reserved⟩

end ViProofs
