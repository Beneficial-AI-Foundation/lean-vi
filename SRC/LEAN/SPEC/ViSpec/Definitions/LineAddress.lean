import CODE.Vi.Core.TempFile
import SPEC.ViSpec.Definitions.TempFileModel

/-!
# Line addresses

The constructor of a temp-file line address (`Vi.TempFile.mkLine`), used to state the pointer
codec.  Moved from `PROOF/ViProofs/Lemmas/TempFile.lean`.
-/

namespace Vi.TempFile

/-- Constructor of a line address: block `b`, even offset `o`, global-mark
bit `g` (specification of the pointer codec). -/
def mkLine (b o g : Nat) : Nat := b * INCRMT + o + g

end Vi.TempFile
