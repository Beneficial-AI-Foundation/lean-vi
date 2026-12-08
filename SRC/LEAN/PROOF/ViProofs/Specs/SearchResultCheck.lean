import SPEC.ViSpec.SECONDARY_SPECS.SearchResultCheck
import PROOF.ViProofs.Lemmas.RegexProbe
import PROOF.ViProofs.Lemmas.Regex
namespace ViProofs

theorem search_result_passes_check : ViSpec.search_result_passes_check :=
  @Vi.Regex.regexec_matched_valid_probe

theorem search_check_whole_match : ViSpec.search_check_whole_match :=
  @Vi.Regex.validMatch_whole

theorem search_check_group : ViSpec.search_check_group :=
  @Vi.Regex.validMatch_group

end ViProofs
