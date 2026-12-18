import CODE.Vi.Core.TempFile
import CODE.Vi.G.Tune
import SPEC.ViSpec.Definitions.TempFileModel
import SPEC.ViSpec.Definitions.LineAddress
import SPEC.ViSpec.Definitions.StoredPlaces
/-!
# Temp file addresses

The storage number the editor keeps for each line packs three things: which 2,048-byte block of
the scratch file (the temp file) holds the line's text, where in the block the text starts, and
one flag bit (0 or 1) that the `:g` command uses.  The specs of this group are arithmetic facts
about packing and unpacking these numbers and about the places in the file that follow from them.
The packing rule (`mkLine`: block number times 1,024 plus starting place plus flag bit) and the
rule for a place in the file (`fileOff`: block number times 2,048 plus starting place) are
definitions in `SPEC/ViSpec/Definitions/`. So is `storedPlaces`, which models a sequence of
requests for lines and new blocks of the line table. The editor uses the address calculations
in `CODE/Vi/Core/TempFile.lean` and `CODE/Vi/Core/StorePlace.lean`. The proofs leave open
whether the editor always supplies the right numbers and reads and writes the calculated bytes.
-/
namespace ViSpec
open Vi Vi.TempFile

/-- PRIMARY SPEC
A rule used only in proofs rebuilds any line address below 33,554,432 from its block, offset and
`:g` flag as the editor calculates them. Conversely the editor's calculations recover all three
parts from that rule for any block below 32,768, any even offset below 1,024 and a flag of 0 or 1.

The editor keeps a storage number for each line and takes it apart into the number of a 2,048-byte
block of its temporary file (which holds your text while you edit), a starting place inside that
block and the flag the `:g` command sets on lines. For every storage number below 33,554,432, a rule
written for the proofs, which the editor does not run, puts these three together again to the same
number. The other way round, a block number below 32,768, an even starting place below 1,024 and a
flag of 0 or 1, put together by that rule, are taken apart into the same three.

The rule is: block number × 1,024 + starting place + flag. Not covered: whether the storage numbers
the editor uses stay within these bounds.

The statement is the conjunction of 2 parts, in this order:

1. For a block `b < 32768`, an even offset `o < 1024` and a mark bit `g < 2`, the line address
   `mkLine b o g` has block `b`, offset `o` and mark bit `g`.
2. Every address `p < 33554432` is the line address built from its block, offset and mark bit.
-/
def line_address_roundtrip : Prop :=
  (∀ {b o g : Nat} (_hb : b < 32768) (_ho : o < 1024) (_he : o % 2 = 0) (_hg : g < 2),
     lineBlock (mkLine b o g) = b ∧ lineOff (mkLine b o g) = o ∧ mkLine b o g % 2 = g) ∧
  (∀ {p : Nat} (_hp : p < 33554432),
     p = mkLine (lineBlock p) (lineOff p) (p % 2))

/-- PRIMARY SPEC
For any line address, setting its `:g` flag (the lowest bit) to zero or one leaves the block and
offset the editor calculates for the line's text unchanged.

The editor keeps a storage number for each line, from which it works out where the line's text is in
its temporary file (which holds your text while you edit): in which 2,048-byte block, and at which
starting place inside it. The number also holds the flag the `:g` command sets on lines. For every
storage number, setting this flag to 0 or to 1 changes neither the block nor the starting place.

Not covered: whether the text found there is right. The flag is the number's lowest bit (0 in an
even number, 1 in an odd one). Read in the code, not proved: the `:g` command sets it on the lines
it is going to work on; it is not a bookmark set with the `m` command.

For every address `v` and mark bit `g < 2`, replacing the mark bit of `v` by `g` changes
neither the block nor the offset.
-/
def line_address_mark_bit_irrelevant : Prop :=
  ∀ (v g : Nat) (_hg : g < 2),
    lineBlock (v - v % 2 + g) = lineBlock v ∧ lineOff (v - v % 2 + g) = lineOff v

/-- PRIMARY SPEC
For a line at an even address with under 2,147,483,646 bytes, the next free address is even. By the
proofs' placement rule, any even address from there on below 33,554,432 lies beyond the text and its
zero end marker. Rounded up to a multiple of 1,024, it starts a 2,048-byte block also beyond them,
ending where the multiple plus 1,024 points, if that is below 33,554,432; both sizes are the
editor's own.

In the editor's arithmetic for its temporary file (which holds your text while you edit), a line of
fewer than 2,147,483,646 bytes at an even storage number (a number from which the editor finds the
line's text) is followed by a next free number, which is even too: the storage number plus the
line's length plus one, rounded up to an even number. A line at any even number from there on and
below 33,554,432 starts in the file (its place worked out by a rule written for the proofs) after
the earlier line's text and its end marker, a byte of value zero. If such a number is rounded up to
a multiple of 1,024, and that multiple plus 1,024 is below 33,554,432, then a 2,048-byte block
starts at the multiple, also after that text and marker, and the multiple plus 1,024 points just
past the block's end; both sizes are the editor's own.

Not covered: that the editor always places lines, and the blocks of its table of lines (its list of
where each line's text is kept), this way. The multiple of 1,024 is the place meant for such a block
of the table.

The statement is the conjunction of 4 parts, in this order.  In parts 2 and 3, `BUFSIZ` (2048)
and `INCRMT` (1024) are the constants of `SPEC/ViSpec/Definitions/TempFileModel.lean`, with which
`fileOff` is defined.

1. The editor's own constants `Vi.BUFSIZ` (its block size) and `Vi.INCRMT` (the step by which it
   moves a storage number on by one block; both in `CODE/Vi/G/Tune.lean`) are that `BUFSIZ` and
   that `INCRMT`.
2. For even addresses `p` and `q` with `q < 33554432`, a line length `len` with `len + 2 <
   2147483648`, and `tlineNext p len ≤ q`, the `len + 1` bytes stored at `p` end at or before the file
   position of `q`.
3. For even `p` and `tl`, `len + 2 < 2147483648`, `tlineNext p len ≤ tl` and `alignBlock tl + INCRMT
   < 33554432`: the aligned block `alignBlock tl` starts at offset 0, the `len + 1` bytes stored at `p`
   end at or before that block's file position, and the next allocation `alignBlock tl + INCRMT` starts
   right behind the block.
4. For an even address `tl` and a line length `len` with `len + 2 < 2147483648`, the next allocation
   address `tlineNext tl len` is even.

Since 1.0.1 the editor reports "Tmp file too large" if `pastTempEnd` is true. This is exactly
when the storage number is at least 33,554,432 (`Vi.pastTempEnd_iff`). In 1.0.3 every WRITE
request from `putline` to `getblock` requires a `CheckedPlace`, even for a continuation.
Its type requires proof that this number passes the check. In `synctmp`, `CheckedPlace.block`
computes the new block number to record from a checked number.

Part 3 also requires the number one block further on to be below the limit. This follows
for an accepted table block (`Vi.checked_pointer_block`). The line length bound follows
from the checks through the end marker (`Vi.checked_line_length`).

We read in `CODE/Vi/ExTemp.lean` that stored line text enters a block only through a buffer
from `getblock`. We also read there that `synctmp` records the block number before refusing
numbers above 32,760. A later sync can still use such a number, even 32,767. The proofs
do not cover that use or show that callers always supply the right values.
-/
def line_address_ranges_do_not_overlap : Prop :=
  (Vi.BUFSIZ = Vi.TempFile.BUFSIZ ∧ Vi.INCRMT = Vi.TempFile.INCRMT) ∧
  (∀ {p q len : Nat} (_hp2 : p % 2 = 0) (_hq2 : q % 2 = 0)
     (_hl : len + 2 < 2147483648) (_hq : tlineNext p len ≤ q) (_hqb : q < 33554432),
     fileOff p + (len + 1) ≤ fileOff q) ∧
  (∀ {p tl len : Nat} (_hp2 : p % 2 = 0) (_ht2 : tl % 2 = 0)
     (_hl : len + 2 < 2147483648) (_hpt : tlineNext p len ≤ tl)
     (_hb : alignBlock tl + Vi.TempFile.INCRMT < 33554432),
     lineOff (alignBlock tl) = 0 ∧
     fileOff p + (len + 1) ≤ lineBlock (alignBlock tl) * Vi.TempFile.BUFSIZ ∧
     fileOff (alignBlock tl + Vi.TempFile.INCRMT) =
       lineBlock (alignBlock tl) * Vi.TempFile.BUFSIZ + Vi.TempFile.BUFSIZ) ∧
  (∀ {tl len : Nat} (_ht : tl % 2 = 0) (_hl : len + 2 < 2147483648),
     tlineNext tl len % 2 = 0)

/-- PRIMARY SPEC
Advancing by the editor's 1,024 step from the start of a line's 2,048-byte block gives the start of
the next block, which the proofs' placement rule puts exactly where the line's block ends. Advancing
any number of steps gives the start of the block that many further on. Each result requires the
destination block number to be below 32,768.

When a line is too long for the rest of its 2,048-byte block in the temporary file (which holds your
text while you edit), the editor goes on from the storage number of the block's start (a number from
which it finds text) plus 1,024. That is the start of the next block, which lies in the file (its
place worked out by a rule written for the proofs) right where the line's block ends, if the line's
block number plus 1 is below 32,768. Adding 1,024 any number of times gives the start of the block
that many numbers higher, if that block's number is below 32,768; both sizes are the editor's own.

Not covered: that the editor stores and reads back such a line this way.

The statement is the conjunction of 3 parts, in this order.  In parts 2 and 3, `BUFSIZ` (2048)
and `INCRMT` (1024) are the constants of `SPEC/ViSpec/Definitions/TempFileModel.lean`, with which
`fileOff` is defined.

1. The editor's own constants `Vi.BUFSIZ` (its block size) and `Vi.INCRMT` (the step by which its
   `getline` and `putline` move a storage number on by one block; both in `CODE/Vi/G/Tune.lean`)
   are that `BUFSIZ` and that `INCRMT`.
2. For an address `p` with `lineBlock p + 1 < 32768`, the continuation address `blockStart p +
   INCRMT` has offset 0, is in block `lineBlock p + 1`, and its file position by `fileOff` is
   `fileOff p + (BUFSIZ - lineOff p)`, the position where the block of `p` ends.
3. For an address `p` and `k` with `lineBlock p + k < 32768`, the address `blockStart p + k *
   INCRMT` has offset 0 and is in block `lineBlock p + k`.
-/
def long_line_continues_in_next_block : Prop :=
  (Vi.BUFSIZ = Vi.TempFile.BUFSIZ ∧ Vi.INCRMT = Vi.TempFile.INCRMT) ∧
  (∀ {p : Nat} (_hp : lineBlock p + 1 < 32768),
     lineOff (blockStart p + Vi.TempFile.INCRMT) = 0 ∧
     lineBlock (blockStart p + Vi.TempFile.INCRMT) = lineBlock p + 1 ∧
     fileOff (blockStart p + Vi.TempFile.INCRMT) =
       fileOff p + (Vi.TempFile.BUFSIZ - lineOff p)) ∧
  (∀ {p k : Nat} (_hp : lineBlock p + k < 32768),
     lineOff (blockStart p + k * Vi.TempFile.INCRMT) = 0 ∧
     lineBlock (blockStart p + k * Vi.TempFile.INCRMT) = lineBlock p + k)

/-- PRIMARY SPEC
In a proof model starting at any even address, accepted lines and line table blocks never
overlap, in any order and for any line lengths. Acceptance checks the start and all required
blocks but omits the table block count limit. From the editor's usual start, the first 8,192
bytes also stay free.

In a sequence written for the proofs, the editor's calculation places any number of lines and new
blocks of its table of lines (its list of where each line's text is kept) one after another in its
temporary file (which holds your text while you edit), and each accepted one starts after the last
byte of every one accepted before it. This holds from any even starting number, for lines of any
length and in any order; accepted means that the starting number and the numbers of all the blocks
needed pass the editor's checks, leaving out its limit on how many blocks the table can have. From
the editor's own starting number, 4,096, the first 8,192 bytes of the file also stay free, which are
kept for information about the file and for the first two blocks of the table.

Not covered: the editor's limit on how many blocks the table can have (the information block has
900 places for their numbers; past them the editor refuses too), the actual reads and writes,
changes to the free number during a request, or later use of a block number recorded before a
refusal. Read in the code, a failed line can already have copied some bytes, and `synctmp` records
a block number before its second check.

`storedPlaces` runs through the requests in order. A line starts at the free number and takes
its length plus one byte. A new table block starts at the free number rounded up to a multiple
of 1,024 and reserves 2,048 bytes. Both starts must be below 33,554,432 (`pastTempEnd` is false).
Every block needed for a line through its end marker must have number below 32,760. A table
block may also use 32,760.
On success the next free number is `tlineNext` for a line or the aligned number plus 1,024 for
a table block. A refusal contributes no range and leaves the free number unchanged for a line
or rounded up for a table block.

For each pair of accepted places in order, the first one's `fileOff` plus its byte count is
at most the second one's `fileOff`. From `firstFree` every accepted range starts at or beyond
the end of the `HBLKS + 2` reserved blocks.
-/
def stored_places_do_not_overlap : Prop :=
  (∀ (p : Nat) (steps : List StoreRequest) (_he : p % 2 = 0),
    (storedPlaces p steps).Pairwise (fun a b => fileOff a.1 + a.2 ≤ fileOff b.1)) ∧
  (∀ (steps : List StoreRequest) (r : Nat × Nat), r ∈ storedPlaces firstFree steps →
    (Vi.HBLKS + 2) * Vi.BUFSIZ ≤ fileOff r.1)

end ViSpec
