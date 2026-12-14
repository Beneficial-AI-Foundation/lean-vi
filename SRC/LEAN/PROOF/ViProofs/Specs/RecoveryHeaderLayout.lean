import SPEC.ViSpec.SECONDARY_SPECS.RecoveryHeaderLayout
import PROOF.ViProofs.Lemmas.TempFile
namespace ViProofs

theorem recovery_header_size : ViSpec.recovery_header_size :=
  @Vi.Header.encode_size

end ViProofs
