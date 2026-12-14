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
The editor keeps the text of your lines in a scratch file, a temporary file made of blocks of 2,048
bytes, and finds each line's text from a number it keeps for the line, its storage number. In the
arithmetic it uses for this, every storage number gives a block number below 32,768 and a starting
place from which at least 1,026 of the block's 2,048 bytes remain to its end. From 33,554,432 on,
the block number stays below 32,768 only because it is moved into the range 0 to 32,767 by
subtracting a multiple of 32,768 (33,554,432 gives block 0).

This is about arithmetic the editor uses to find a line's text in its scratch file. It is not about
whether the editor's storing and reading of lines succeed. For every storage number, the arithmetic
gives a block number below 32,768 and a starting place from which at least 1,026 of the block's
2,048 bytes remain to its end. From 33,554,432 on, the block number is below 32,768 only because the
number divided by 1,024, rounded down, is moved into the range 0 to 32,767 by subtracting a multiple
of 32,768 (33,554,432 gives block 0).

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
