import SPEC.ViSpec.SPECS_FOR_HUMANS.Correctness.TextBuffers
import PROOF.ViProofs.Lemmas.Bytes
namespace ViProofs

theorem stored_text_reads_back : ViSpec.stored_text_reads_back :=
  ⟨@Vi.cstr_overlayCStr, @Vi.cget_overlayCStr⟩

theorem cut_and_split_keep_text : ViSpec.cut_and_split_keep_text :=
  ⟨@Vi.cget_cutOut, @Vi.size_cutOut, @Vi.extract_split⟩

end ViProofs
