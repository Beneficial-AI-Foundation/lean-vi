import CODE.Vi.Core.TempFile
import CODE.Vi.G.Tune

/-!
# Places in the editor's scratch file

In ex_temp.c:214-241 a line starts at the free number and advances it by
`TempFile.tlineNext`. In ex_temp.c:379-388 a new line-table block starts at
`TempFile.alignBlock` of the free number and takes one block.
-/

namespace Vi

/-- lean-vi 1.0.1, a deliberate difference from the reference (D-075; README section
"Deliberate differences from the original"): a storage number `p` is past the end of the temp
file when its block number `p >>> OFFBTS` is above `BLKMSK`, that is when `p ≥ 33,554,432`.
`lineBlock` keeps only the low 15 bits of the block number and the check in `getblock` sees only
those, so for such a `p` the reference stores a line (`putline`) or places a block of the line
table (`synctmp`) in a block with a lower number, which can hold earlier text, part of the line
table or the header at the start of the file, and prints no message.  Here both stop instead,
with the message of that check.  Below 33,554,432 this is never true. -/
def pastTempEnd (p : Nat) : Bool := (p >>> TempFile.OFFBTS) > TempFile.BLKMSK

/-- A storage number checked before asking for a write buffer (ex_temp.c:214-241)
or recording a line-table block (ex_temp.c:381-384). The proof is erased. -/
abbrev CheckedPlace := { p : Nat // pastTempEnd p = false }

/-- Block number to record in `synctmp` (ex_temp.c:381-384). -/
@[inline] def CheckedPlace.block (p : CheckedPlace) : Nat := TempFile.lineBlock p.val

/-- The first free number in `fileinit` (ex_temp.c:118-123), after the header
and the first two blocks of the line table. -/
def TempFile.firstFree : Nat := INCRMT * (HBLKS + 2)

/-- Advance one block for a continuation of a line (ex_temp.c:229-237)
or past a newly placed line-table block (ex_temp.c:379-388). -/
@[inline] def TempFile.nextBlock (p : Nat) : Nat := p + INCRMT

end Vi
