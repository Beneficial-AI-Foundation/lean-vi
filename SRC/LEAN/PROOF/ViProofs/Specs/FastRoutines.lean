import SPEC.ViSpec.SPECS_FOR_HUMANS.Correctness.FastRoutines
import CODE.Vi.CStr
import CODE.Vi.Core.TempFile
import SPEC.ViSpec.Definitions.TempFileModel
namespace ViProofs

theorem fast_routines_equal_simple_definitions : ViSpec.fast_routines_equal_simple_definitions :=
  ⟨Vi.cstrlenFrom_eq_impl, Vi.ccopyN_eq_impl, Vi.Header.encode_eq_impl⟩

end ViProofs
