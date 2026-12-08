import SPEC.ViSpec.SECONDARY_SPECS.IntegerCodec
import PROOF.ViProofs.Lemmas.TempFile
namespace ViProofs

theorem integer_store_then_read : ViSpec.integer_store_then_read :=
  @Vi.TempFile.leGet_lePut

theorem integer_store_keeps_other_bytes : ViSpec.integer_store_keeps_other_bytes :=
  @Vi.TempFile.cget_lePut_outside

theorem integer_store_keeps_size : ViSpec.integer_store_keeps_size :=
  @Vi.TempFile.size_lePut

end ViProofs
