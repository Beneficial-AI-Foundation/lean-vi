import CODE.Vi.CStr
import CODE.Vi.Core.TempFile
import SPEC.ViSpec.Definitions.TempFileModel
import SPEC.ViSpec.Definitions.HeaderWellFormed
/-!
# Recovery file

When the editor is killed, or on `:preserve`, its scratch file is kept so that the text can be
recovered later (`vi -r`).  The file begins with an information block (the header), and it holds
the editor's table of line positions and the text of the lines.  The specs of this group say
that the routines which write these pieces and the routines which read them back agree.  They
are about the conversion routines only: not about the disk, the operating system or a damaged
file.  For the table of line positions the layout routine of this group is the plain-list
model's, which the editor does not run; `table_saved_image_matches_model` (Line table storage)
says that the editor's own routine gives the same bytes.
-/
namespace ViSpec
open Vi Vi.TempFile Vi.Header

/-- PRIMARY SPEC
The scratch file that is kept for recovering your text begins with an information block: a time, the
user's ID number, the number of lines, the file's name and a list of 900 block numbers. Taking the
whole block that the editor's routine builds apart again according to its layout gives exactly the
information that was put in, provided each number fits the space reserved for it, the list has
exactly 900 entries, and the name is shorter than 256 bytes and contains no zero byte (the marker
that ends a name). This is a fact about that routine and the block's layout, and it does not cover
the blocks a running editor writes: the editor hands the routine the name as the full 256-byte field
it is kept in, which the condition on the name leaves out. The recovery programs do not take the
block apart in one piece: they read single fields, which the six specs that follow cover, and the
one about the name also applies to a name handed over in its full field, provided the name is
shorter than 256 bytes. Nothing here is about the disk or the operating system.

For every well-formed header `h` (every field in the range of its C type, a file name shorter
than `FNSIZE` without NUL bytes, `LBLKS` block entries), decoding the encoded header gives `h` back:
`decode (encode h) = h`.
-/
def recovery_header_roundtrip : Prop :=
  ∀ (h : Header) (_wf : WellFormed h), decode (encode h) = h

/-- PRIMARY SPEC
The recovery programs read the time kept in the information block at the start of the recovery
file. Read from the block the editor builds, it is exactly the time that was put in, provided the
time fits in 64 bits (with a sign).

For every header `h` whose `Time` is a signed 64-bit value, `timeOf (encode h) = h.Time`
(`timeOf` is the reader the helper programs run).
-/
def recovery_header_time_read_back : Prop :=
  ∀ (h : Header) (_h1 : -2^63 ≤ h.Time) (_h2 : h.Time < 2^63), timeOf (encode h) = h.Time

/-- PRIMARY SPEC
The recovery programs read the user's ID number kept in the information block of the recovery
file. Read from the block the editor builds, a number from 0 to 4,294,967,295 that was put in is
read back exactly; any other number is read back as its remainder modulo 2^32, a number in that
range (so -1 is read back as 4,294,967,295). Read in the code, not proved: the editor puts the
user's ID in as a 32-bit number with a sign, so an ID of 2,147,483,648 or more goes in as a negative
number, and the recovery programs compare what they read with the caller's ID taken without a sign.
That a number put in as a 32-bit number with a sign is read back as the same 32 bits taken without
a sign follows from this spec; the proofs contain it as a theorem of its own, which is not one of
the listed specs (`Vi.Header.uidOf_encode_int32`).

For every header `h`, `uidOf (encode h) = h.Uid % 2^32` (`uidOf` is the reader the recovery
programs run; `h.Uid` is any integer).
-/
def recovery_header_user_id_read_back : Prop :=
  ∀ (h : Header), (uidOf (encode h) : Int) = h.Uid % 2^32

/-- PRIMARY SPEC
The recovery programs read the number of lines kept in the information block of the recovery file.
Read from the block the editor builds, it is exactly the number that was put in, provided the number
fits in 32 bits (with a sign).

For every header `h` whose `Flines` is a signed 32-bit value, `flinesOf (encode h) = h.Flines`.
-/
def recovery_header_line_count_read_back : Prop :=
  ∀ (h : Header) (_h1 : -2147483648 ≤ h.Flines) (_h2 : h.Flines < 2147483648),
    flinesOf (encode h) = h.Flines

/-- PRIMARY SPEC
The information block of the recovery file holds a list of 900 block numbers, two bytes each. Read
as a number without a sign, entry i of the list in the block the editor builds (i below 900) is the
entry that was put in, cut to what fits in two bytes; an entry the list did not have counts as 0.

For `i < LBLKS`, `blockRawOf (encode h) i = h.Blocks.getD i 0 % 65536`.
-/
def recovery_header_block_bits_read_back : Prop :=
  ∀ (h : Header) {i : Nat} (_hi : i < LBLKS),
    (blockRawOf (encode h) i : Int) = h.Blocks.getD i 0 % 65536

/-- PRIMARY SPEC
`expreserve`, one of the two recovery programs, reads the list of block numbers kept in the
information block of the recovery file as numbers with a sign. Read that way from the block the
editor builds, entry i of the list (i below 900) is exactly the number that was put in, provided
that number fits in two bytes (with a sign). The other recovery program, `exrecover`, reads the same
two bytes without a sign and keeps their low 15 bits; that reading is not part of this spec (what
the two bytes hold, read without a sign, is the spec about the list read without a sign, in this
group). Which program reads the list in which way is read in the code, not proved.

For `i < LBLKS` and a signed 16-bit entry `h.Blocks.getD i 0`, `blockOf (encode h) i` is that entry.
-/
def recovery_header_block_number_read_back : Prop :=
  ∀ (h : Header) {i : Nat} (_hi : i < LBLKS)
    (_h1 : -32768 ≤ h.Blocks.getD i 0) (_h2 : h.Blocks.getD i 0 < 32768),
    blockOf (encode h) i = h.Blocks.getD i 0

/-- PRIMARY SPEC
The recovery programs read the name of the file you were editing from the information block of the
recovery file. Read from the block the editor builds, it is exactly the name that was put in, cut
off before its first zero byte (the marker that ends a name; not cut if it has none), provided what
remains is shorter than 256 bytes.

If the first zero byte of `h.Savedfile` is at position `k < FNSIZE`, then
`savedfileOf (encode h) = cstr h.Savedfile` (`cstr`: the bytes before the first zero byte).
-/
def recovery_header_file_name_read_back : Prop :=
  ∀ (h : Header) {k : Nat} (_hk : k < FNSIZE)
    (_hz : cget h.Savedfile k = 0) (_hnz : ∀ j < k, cget h.Savedfile j ≠ 0),
    savedfileOf (encode h) = cstr h.Savedfile

/-- PRIMARY SPEC
The editor's routine that builds the information block for the start of the recovery file always
produces exactly 2,072 bytes, whatever information is put into it.

For every header `h`, `(encode h).size = SIZE` (2072, `sizeof (struct header)`).
-/
def recovery_header_size : Prop :=
  ∀ (h : Header), (encode h).size = SIZE

/-- PRIMARY SPEC
In the plain-list model of the table of lines: a stretch of the list is laid out for the scratch
file as a run of 4-byte numbers, and reading entry number k of such a run (k below the number of
entries in the run) with the routine the recovery program uses gives the list entry it was made
from, cut to what fits in 4 bytes, and 0 for a position past the end of the list. This holds for
every list and every stretch. The editor does not run the model's layout routine: that the bytes it
writes for a stretch of its compact table are the same bytes is a separate spec, under Line table
storage. Nothing here is about the disk or the operating system.

For `k < n`, entry `k` of the pointer-block image `TempFile.ptrBytes ft a n` of the list `ft` (its
entries `a ..< a + n`) reads back with `ptrAt` (the reader of `Exrecover.lineAt`) as the low 32 bits
of list entry `a + k`, 0 past the end.  `synctmp` calls `LineTab.ptrBytes`, not this function;
`table_saved_image_matches_model` says that the two give the same bytes.
-/
def line_table_image_read_back : Prop :=
  ∀ (ft : Array Nat) (a n k : Nat) (_hk : k < n),
    ptrAt (ptrBytes ft a n) k = ft.getD (a + k) 0 % 2 ^ 32

/-- PRIMARY SPEC
When a line of text is copied into a block of bytes (the editor works on its scratch file in such
blocks, 2,048 bytes each) and an end marker (a zero byte) is put behind it, looking for the end
marker from the line's starting place finds it directly behind the line, and the bytes in front of
it are exactly the line's text (the bytes that stand in front of the first end-of-line or zero byte
of the buffer the line is copied from, or the whole buffer when it holds neither). This holds when
the block has room for the line and its marker at that place. It covers a line that fits into one
block; a line that runs on into the next block is not covered. This is a fact about the copying and
the looking-up as such: that the editor's routines for storing and fetching a line perform exactly
these steps is not proved; the program that recovers your text fetches lines with a routine of its
own, which this spec is not about; and nothing here is about the disk or the operating system.

Let `e = scanEol lb` be the length of the line in `lb`, let the block `d` hold at least
`off + nl` bytes, and `e < nl`.  Copying the `e` bytes of the line to offset `off` of `d` and
storing a NUL behind them, then scanning from `off` (limit `off + nl`) for the NUL finds it at
`off + e`, and the bytes before it are the first `e` bytes of `lb`.
-/
def line_text_block_roundtrip : Prop :=
  ∀ {lb d : ByteArray} {off nl e : Nat} (_hE : scanEol lb = e)
    (_hnl : off + nl ≤ d.size) (_he : e < nl),
    scanNul ((lb.copySlice 0 d off e).set! (off + e) 0) off (off + nl) = off + e ∧
    ((lb.copySlice 0 d off e).set! (off + e) 0).extract off (off + e) = lb.extract 0 e

end ViSpec
