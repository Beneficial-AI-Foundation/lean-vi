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
For every input, three routines written for speed agree with their simple definitions: measuring
text up to a zero byte or the end, copying bytes, and building the recovery header. So using the
fast routines changes no result. This proves neither correctness nor speed.

For three jobs the editor has a simple definition and a second routine written to run faster, and
the two give the same result for every input. The jobs are counting the bytes from a given place
that come before the first byte of value zero or the end of the memory, copying a given number of
bytes, and building the block of information for the start of the temporary file (which holds your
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
