import SPEC.ViSpec.SPECS_FOR_HUMANS.Stability.SearchResultBounds
import PROOF.ViProofs.Lemmas.RegexProbe
namespace ViProofs

theorem search_match_stays_inside_text : ViSpec.search_match_stays_inside_text :=
  ⟨@Vi.Regex.regexec_whole_probe, @Vi.Regex.regexec_group_probe⟩

theorem search_success_reports_whole_match : ViSpec.search_success_reports_whole_match :=
  @Vi.Regex.regexec_whole_present

end ViProofs
