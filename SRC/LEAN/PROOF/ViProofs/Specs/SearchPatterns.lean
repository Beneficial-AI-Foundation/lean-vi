import SPEC.ViSpec.SPECS_FOR_HUMANS.Correctness.SearchPatterns
import PROOF.ViProofs.Lemmas.Regex
namespace ViProofs

theorem unsupported_pattern_options_rejected : ViSpec.unsupported_pattern_options_rejected :=
  @Vi.Regex.compile_unsupported

end ViProofs
