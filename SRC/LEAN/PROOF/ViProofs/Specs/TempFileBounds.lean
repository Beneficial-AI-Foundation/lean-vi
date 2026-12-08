import SPEC.ViSpec.SPECS_FOR_HUMANS.Stability.TempFileBounds
import PROOF.ViProofs.Lemmas.TempFile
namespace ViProofs

theorem line_position_stays_in_block : ViSpec.line_position_stays_in_block :=
  ⟨@Vi.TempFile.lineBlock_lt, @Vi.TempFile.nleft_bounds⟩

end ViProofs
