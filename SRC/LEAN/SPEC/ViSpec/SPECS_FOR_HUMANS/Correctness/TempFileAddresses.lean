import CODE.Vi.Core.TempFile
import CODE.Vi.G.Tune
import SPEC.ViSpec.Definitions.TempFileModel
import SPEC.ViSpec.Definitions.LineAddress
/-!
# Temp file addresses

The storage number the editor keeps for each line packs three things: which 2,048-byte block of
the scratch file (the temp file) holds the line's text, where in the block the text starts, and
one flag bit (0 or 1) that the `:g` command uses.  The specs of this group are arithmetic facts
about packing and unpacking these numbers and about the places in the file that follow from them.
The packing rule (`mkLine`: block number times 1,024 plus starting place plus flag bit) and the
rule for a place in the file (`fileOff`: block number times 2,048 plus starting place) are
definitions of `SPEC/ViSpec/Definitions/`, written down only to state these specs; the editor
does not run them.  What the editor itself runs here is: taking the block number and the
starting place out of a number (`lineBlock`, `lineOff`) and working out the start of a block, the
next free place and the next block boundary (`blockStart`, `tlineNext`, `alignBlock`).  Each spec
holds in the ranges it names; that the editor only ever uses numbers in these ranges, and that it
stores and reads lines the way the arithmetic suggests, is not proved.
-/
namespace ViSpec
open Vi Vi.TempFile

/-- PRIMARY SPEC
The editor's arithmetic that takes a storage number (a number it keeps for each line, from which it
finds the line's text) apart into a block number, a starting place inside the block and the flag the
`:g` command sets on lines, and a rule written for the proofs (which the editor does not run) that
puts them together again, undo each other within these bounds: a block number below 32,768, an even
starting place below 1,024 and a flag of 0 or 1, put together and taken apart, come back the same,
and every storage number below 33,554,432, taken apart and put together, comes back the same. The
blocks are the 2,048-byte pieces of the editor's scratch file (the temporary file holding your text
while you edit).

This is about the arithmetic the editor uses to take a line's storage number apart into a block
number, a starting place inside the block and the `:g` flag. The rule that puts them together, block
number × 1,024 + starting place + flag, is used only in the proofs, not by the editor. A block
number below 32,768, an even starting place below 1,024 and a flag of 0 or 1, put together and taken
apart, come back the same. Every storage number below 33,554,432, taken apart and put together,
comes back the same.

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
In the editor's arithmetic, the flag the `:g` command sets on lines, which is held in every storage
number (a number it keeps for each line, from which it finds the line's text), has no effect on
where that number points in its scratch file (the temporary file holding your text while you edit):
for every storage number, setting the flag to 0 or to 1 changes neither the block (the 2,048-byte
piece of the file) nor the starting place inside it that the number gives.

This is about the arithmetic the editor uses to find a line's text in its scratch file. It does not
show that the text found there is right. From a line's storage number the editor works out a block
number and a starting place inside that block. Setting the number's lowest bit, the `:g` flag, to 0
or to 1 changes neither, for every storage number. The `:g` command sets this flag on the lines it
is going to work on; the flag is not a mark set with the `m` command.

For every address `v` and mark bit `g < 2`, replacing the mark bit of `v` by `g` changes
neither the block nor the offset.
-/
def line_address_mark_bit_irrelevant : Prop :=
  ∀ (v g : Nat) (_hg : g < 2),
    lineBlock (v - v % 2 + g) = lineBlock v ∧ lineOff (v - v % 2 + g) = lineOff v

/-- PRIMARY SPEC
In the editor's arithmetic for its scratch file (the temporary file holding your text while you
edit), one line's text is not placed over an earlier line's: if the earlier line is shorter than
2,147,483,646 bytes and at an even storage number (a number it keeps for each line, from which it
finds the line's text), its next free number (its storage number plus its length plus one, rounded
up to an even number) is even, and another line at an even number from that next free number on and
below 33,554,432 starts in the file after the earlier line's text and its end marker (a byte of
value zero). If an even number from that next free number on, rounded up to a multiple of 1,024,
plus 1,024 is below 33,554,432, that multiple starts a block after the same text and end marker, and
the sum lies 2,048 bytes after the block's start. The 2,048 bytes and 1,024 storage numbers per
block used in this arithmetic are the editor's own.

This is about the arithmetic the editor uses to place text in its scratch file. It is not proved
that the editor always places text this way. For a line shorter than 2,147,483,646 bytes at an even
storage number, the next free number, about the line's length higher, is even. Another line at an
even number from there on, below 33,554,432, starts in the file after the first line's text and end
marker. Round an even number from there on up to a multiple of 1,024; if that multiple plus 1,024 is
below 33,554,432, the multiple starts a block after that text and end marker, and that sum lies
2,048 bytes after the block's start. The 2,048 bytes and 1,024 numbers per block are the editor's
own.

In more detail: In the editor's allocation arithmetic for the scratch file: the next free place
after a stored line is an even number when the line's own place is even; a second line stored at or
after that next free place starts, in the file, at or after the end of the first line's text and end
marker; and an even free place at or after that next free place, rounded up to a block boundary (the
place meant for a block of the table of lines), is the start of a block that lies in the file at or
after the end of that text and end marker, and the place one block further on is exactly 2,048 bytes
further on in the file. This holds for even storage numbers and lines shorter than 2,147,483,646
bytes; the fact about the second line needs that line's storage number to be below 33,554,432, and
the facts about the block boundary need the place one block past it to be below 33,554,432. The
block size of 2,048 bytes and the step of 1,024 storage numbers from one block to the next, with
which these places are worked out, are the editor's own block size and step. These are facts about
the arithmetic; that the editor always places lines and blocks of the table of lines this way is not
proved.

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

Read in the code, not proved: since version 1.0.1 the editor stops with "Tmp file too large" before
it stores a line, or places a block of its table of lines, at a storage number of 33,554,432 or more
(`pastTempEnd` in `CODE/Vi/ExTemp.lean`). For a line, this is the condition above that the second
line's storage number be below 33,554,432. For a block of the table, the condition above asks for
one block less, and the editor, like the original, can still place a block of the table at storage
number 33,553,408 (block 32,767): the original's own check in `synctmp` refuses a block numbered
above 32,760 only after recording it, so a later sync writes the block there. The other conditions
(even numbers, the length of a line) are not checked by the editor.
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
In the arithmetic the editor uses for a line too long for the rest of its block, adding 1,024 to the
storage number (a number it keeps for each line, from which it finds the line's text) of the block's
start gives the start of the next block, which lies in its scratch file (the temporary file holding
your text while you edit) right where the line's block ends, if the line's block number plus 1 is
below 32,768. Adding 1,024 any number of times gives the start of the block that many numbers
higher, if that block's number is below 32,768; the 2,048-byte block and the step of 1,024 used here
are the editor's own.

This is about the arithmetic the editor uses for a line too long for the rest of its block. It is
not proved that the editor stores and reads back such a line this way. To go on, the editor adds
1,024 to the storage number of the line's block start. If the line's block number plus 1 is below
32,768, the result is the start of the next block, right behind the line's block in the file. Adding
1,024 to that block start a number of times gives the start of the block that many numbers higher,
if that block's number is below 32,768. The 2,048-byte block and the step of 1,024 are the editor's
own.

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

end ViSpec
