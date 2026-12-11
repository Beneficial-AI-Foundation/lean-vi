import CODE.Vi.Core.TempFile
import CODE.Vi.G.Tune
import SPEC.ViSpec.Definitions.TempFileModel
/-!
# Temp file bounds

While you edit, vi keeps your text in a scratch file (the temp file) that is divided into blocks
of 2,048 bytes.  For every line it remembers one number, the line's storage number, and works out
from it which block the line's text is in and where in the block it starts.  The spec of this
group bounds that arithmetic.  It is a fact about the arithmetic only; it does not show that the
editor never fails.
-/
namespace ViSpec
open Vi Vi.TempFile

/-- PRIMARY SPEC
While you edit, the editor keeps your text in a scratch file divided into blocks of 2,048 bytes, and
remembers where each line is stored by a single number. Whatever that number is, the editor's
arithmetic turns it into a block number below 32,768 and a starting place inside the block that
leaves at least 1,026 bytes before the block's end. This is a fact about the editor's position
arithmetic; it does not by itself show that the editor never fails.

The statement is the conjunction of 2 parts, in this order:

1. The block number of every line address `p` is below 32768 (`BLKMSK + 1`).
2. For every line address `p`, the bytes left in the block after the line's offset (`Vi.BUFSIZ -
   lineOff p`) are at least 1026, and offset plus remaining bytes is exactly `Vi.BUFSIZ` (so the
   offset is not beyond the end of the block).

Both parts are about the functions `lineBlock` and `lineOff` and the constant `Vi.BUFSIZ` (2048)
alone.  `Vi.BUFSIZ` is the editor's own block size (`CODE/Vi/G/Tune.lean`), the constant from
which its `getblock` works out the bytes left in a block.  What the editor does with these values
(block look-ups, file seeks, reading and writing lines) is not part of the statement.
-/
def line_position_stays_in_block : Prop :=
  (∀ (p : Nat), lineBlock p < 32768) ∧
  (∀ (p : Nat), 1026 ≤ Vi.BUFSIZ - lineOff p ∧ lineOff p + (Vi.BUFSIZ - lineOff p) = Vi.BUFSIZ)

end ViSpec
