import SPEC.ViSpec.SPECS_FOR_HUMANS.Correctness.RecoveryFile
import PROOF.ViProofs.Lemmas.TempFile
namespace ViProofs

theorem recovery_header_roundtrip : ViSpec.recovery_header_roundtrip :=
  @Vi.Header.decode_encode

theorem recovery_header_time_read_back : ViSpec.recovery_header_time_read_back :=
  @Vi.Header.timeOf_encode

theorem recovery_header_user_id_read_back : ViSpec.recovery_header_user_id_read_back :=
  @Vi.Header.uidOf_encode_mod

theorem recovery_header_line_count_read_back : ViSpec.recovery_header_line_count_read_back :=
  @Vi.Header.flinesOf_encode

theorem recovery_header_block_bits_read_back : ViSpec.recovery_header_block_bits_read_back :=
  @Vi.Header.blockRawOf_encode

theorem recovery_header_block_number_read_back : ViSpec.recovery_header_block_number_read_back :=
  @Vi.Header.blockOf_encode

theorem recovery_header_file_name_read_back : ViSpec.recovery_header_file_name_read_back :=
  @Vi.Header.savedfileOf_encode

theorem recovery_header_size : ViSpec.recovery_header_size :=
  @Vi.Header.encode_size

theorem line_table_image_read_back : ViSpec.line_table_image_read_back :=
  @Vi.TempFile.ptrAt_ptrBytes

theorem line_text_block_roundtrip : ViSpec.line_text_block_roundtrip :=
  @Vi.TempFile.block_roundtrip

end ViProofs
