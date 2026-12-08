import CODE.Vi.CStr
import CODE.Vi.Core.TempFile
import SPEC.ViSpec.Definitions.TempFileModel
/-!
# Fast routines

For three jobs the compiled editor runs a fast routine in place of the simple definition that
the other proofs are about.  The specs of this group say that each fast routine gives the same
result as the simple one for every input, so the replacement changes nothing.
-/
namespace ViSpec
open Vi Vi.Header

/-- PRIMARY SPEC
For three jobs (measuring how long a piece of text is, copying a run of bytes, and laying out the
information block at the start of the recovery file) the compiled editor runs a fast routine instead
of the simple step-by-step definition. For every possible input, each fast routine gives exactly the
same result as the simple one.

The statement is the conjunction of 3 parts, in this order:

1. The fast C-string length `cstrlenFromImpl` is equal to its definition `cstrlenFrom`.
2. The fast byte copy `ccopyNImpl` is equal to its definition `ccopyN`.
3. The fast header encoder `encodeImpl` is equal to its definition `encode`.
-/
def fast_routines_equal_simple_definitions : Prop :=
  (@cstrlenFrom = @cstrlenFromImpl) ∧
  (@ccopyN = @ccopyNImpl) ∧
  (@encode = @encodeImpl)

end ViSpec
