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
For each of three jobs, the editor's two routines, a simple definition and a second routine written
to run faster, give the same result for every input: counting the bytes from a given place that come
before the first byte of value zero or the end of the memory, copying a given number of bytes, and
producing the information block at the start of its scratch file (the temporary file holding your
text while you edit). This does not show that either is right, or anything about speed.

Read in the code, not proved: the code marks each equality (`@[csimp]`) to tell the compiler (the
program that turns the code into the executable) to use the second routine instead of the simple
definition.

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
