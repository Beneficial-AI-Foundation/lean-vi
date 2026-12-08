import SPEC.ViSpec.SECONDARY_SPECS.StringLength
import PROOF.ViProofs.Lemmas.Bytes
namespace ViProofs

theorem string_length_is_distance_to_first_zero : ViSpec.string_length_is_distance_to_first_zero :=
  @Vi.cstrlenFrom_spec

theorem string_length_within_buffer : ViSpec.string_length_within_buffer :=
  @Vi.cstrlenFrom_le_size

end ViProofs
