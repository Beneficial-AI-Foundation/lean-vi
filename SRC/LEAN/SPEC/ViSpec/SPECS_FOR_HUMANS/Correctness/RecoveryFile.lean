import CODE.Vi.CStr
import CODE.Vi.Core.TempFile
import CODE.Vi.Core.LineTab
import SPEC.ViSpec.Definitions.TempFileModel
import SPEC.ViSpec.Definitions.HeaderWellFormed
/-!
# Recovery file

When the editor is killed, or on `:preserve`, its scratch file is kept so that the text can be
recovered later (`vi -r`).  The file begins with an information block (the header), and it holds
the editor's table of line positions and the text of the lines.  The specs of this group say
that the routines which write these pieces and the routines which read them back agree.  They
are about the conversion routines only: not about the disk, the operating system or a damaged
file.  For the table of line positions, `saved_line_table_reads_back` is about the editor's own
layout routine and the reader of `exrecover`; its proof uses two SECONDARY specs
(`SECONDARY_SPECS/SavedLineTable.lean`).  The length of the information block is the SECONDARY
spec `recovery_header_size`.
-/
namespace ViSpec
open Vi Vi.TempFile Vi.Header

/-- PRIMARY SPEC
Everything put in by the editor's routine that builds the information block at the start of its
scratch file (the temporary file holding your text while you edit) is given back exactly by a
reading written only for the proofs that takes the whole block apart, if five conditions hold: the
time is from -9,223,372,036,854,775,808 to 9,223,372,036,854,775,807, the user's ID number from 0 to
4,294,967,295, the number of lines from -2,147,483,648 to 2,147,483,647, the file's name is shorter
than 256 bytes with no byte of value zero, and the list of block numbers has exactly 900 entries,
each from -32,768 to 32,767 (the block the running editor builds gives the name 256 bytes, so it is
not covered).

Not covered: the file on disk and anything about the operating system. No program runs this reading:
the recovery programs read single fields, which `recovery_header_time_read_back`,
`recovery_header_user_id_read_back`, `recovery_header_line_count_read_back`,
`recovery_header_file_name_read_back`, `recovery_header_block_number_read_back` and
`recovery_header_block_bits_read_back` cover. The one about the name also applies to a name handed
over in its full 256-byte field, as the editor does (read in the code), provided the name is shorter
than 256 bytes.

For every well-formed header `h` (every field in the range of its C type, a file name shorter
than `FNSIZE` without NUL bytes, `LBLKS` block entries), decoding the encoded header gives `h` back:
`decode (encode h) = h`.
-/
def recovery_header_roundtrip : Prop :=
  ∀ (h : Header) (_wf : WellFormed h), decode (encode h) = h

/-- PRIMARY SPEC
The time put in by the editor's routine that builds the information block at the start of its
scratch file (the temporary file holding your text while you edit) is given back exactly by the
routine that both recovery programs (which save that file and bring your text back) use to read it,
if that time is from -9,223,372,036,854,775,808 to 9,223,372,036,854,775,807, whatever else the
block holds.

Not covered: the file on disk. Read in the code, not proved: the editor puts in the current time
when it writes the information block.

For every header `h` whose `Time` is a signed 64-bit value, `timeOf (encode h) = h.Time`
(`timeOf` is the reader the helper programs run).
-/
def recovery_header_time_read_back : Prop :=
  ∀ (h : Header) (_h1 : -2^63 ≤ h.Time) (_h2 : h.Time < 2^63), timeOf (encode h) = h.Time

/-- PRIMARY SPEC
The user's ID number put in by the editor's routine that builds the information block at the start
of its scratch file (the temporary file holding your text while you edit) is given back exactly by
the routine that both recovery programs (which save that file and bring your text back) use to read
it, if that number is from 0 to 4,294,967,295, and any other number is given back moved into that
range by adding or subtracting a multiple of 4,294,967,296 (so -1 becomes 4,294,967,295), whatever
else the block holds.

Not covered: the file on disk. Read in the code, not proved: the editor puts the user's ID in as a
32-bit number with a sign, so an ID of 2,147,483,648 or more goes in as a negative number;
`exrecover` and, for standard input only, `expreserve` compare what they read with the caller's ID
taken without a sign. Proved: such a negative number is read back as the ID; this is also a theorem
of its own, which is not a listed spec (`Vi.Header.uidOf_encode_int32`).

For every header `h`, `uidOf (encode h) = h.Uid % 2^32` (`uidOf` is the reader the recovery
programs run; `h.Uid` is any integer).
-/
def recovery_header_user_id_read_back : Prop :=
  ∀ (h : Header), (uidOf (encode h) : Int) = h.Uid % 2^32

/-- PRIMARY SPEC
The number of lines put in by the editor's routine that builds the information block at the start of
its scratch file (the temporary file holding your text while you edit) is given back exactly by the
routine that both recovery programs (which save that file and bring your text back) use to read it,
if that number is from -2,147,483,648 to 2,147,483,647, whatever else the block holds.

Not covered: the file on disk, and whether the number of lines put in is the true one.

For every header `h` whose `Flines` is a signed 32-bit value, `flinesOf (encode h) = h.Flines`.
-/
def recovery_header_line_count_read_back : Prop :=
  ∀ (h : Header) (_h1 : -2147483648 ≤ h.Flines) (_h2 : h.Flines < 2147483648),
    flinesOf (encode h) = h.Flines

/-- PRIMARY SPEC
The entry at any place from 0 to 899 of the list of block numbers put in by the editor's routine
that builds the information block at the start of its scratch file (the temporary file holding your
text while you edit), read from that block as a number from 0 to 65,535, is the number put in moved
into that range by adding or subtracting a multiple of 65,536 (so -1 becomes 65,535), and a place
missing from a shorter list reads as 0, whatever else the block holds (the block numbers tell where
in that file the editor's table of lines is kept).

Not covered: the file on disk. Read in the code, not proved: the recovery program `exrecover` first
reads the entries this way.

For `i < LBLKS`, `blockRawOf (encode h) i = h.Blocks.getD i 0 % 65536`.
-/
def recovery_header_block_bits_read_back : Prop :=
  ∀ (h : Header) {i : Nat} (_hi : i < LBLKS),
    (blockRawOf (encode h) i : Int) = h.Blocks.getD i 0 % 65536

/-- PRIMARY SPEC
The entry at any place from 0 to 899 of the list of block numbers put in by the editor's routine
that builds the information block at the start of its scratch file (the temporary file holding your
text while you edit), read from that block as a number from -32,768 to 32,767, comes back exactly as
put in if it is in that range, and a place missing from a shorter list reads as 0, whatever else the
block holds (the block numbers tell where in that file the editor's table of lines is kept).

Not covered: the file on disk. Read in the code, not proved: of the recovery programs, only
`expreserve` reads entries this way, and only the first two; `exrecover` reads them without a sign
and subtracts 32,768 from any number above 32,767.

For `i < LBLKS` and a signed 16-bit entry `h.Blocks.getD i 0`, `blockOf (encode h) i` is that entry.
-/
def recovery_header_block_number_read_back : Prop :=
  ∀ (h : Header) {i : Nat} (_hi : i < LBLKS)
    (_h1 : -32768 ≤ h.Blocks.getD i 0) (_h2 : h.Blocks.getD i 0 < 32768),
    blockOf (encode h) i = h.Blocks.getD i 0

/-- PRIMARY SPEC
The file's name put in by the editor's routine that builds the information block at the start of its
scratch file (the temporary file holding your text while you edit) is given back, by the routine
that both recovery programs (which save that file and bring your text back) use to read it, as the
part of the name before its first byte of value zero (the whole name if there is none), provided
that part has fewer than 256 bytes, whatever else the block holds.

Not covered: the file on disk, and a name with 256 or more bytes before its first byte of value zero
(or in all, if it has none).

If the first zero byte of `h.Savedfile` is at position `k < FNSIZE`, then
`savedfileOf (encode h) = cstr h.Savedfile` (`cstr`: the bytes before the first zero byte).
-/
def recovery_header_file_name_read_back : Prop :=
  ∀ (h : Header) {k : Nat} (_hk : k < FNSIZE)
    (_hz : cget h.Savedfile k = 0) (_hnz : ∀ j < k, cget h.Savedfile j ≠ 0),
    savedfileOf (encode h) = cstr h.Savedfile

/-- PRIMARY SPEC
When the editor lays out a run of entries of its table of lines (its list of where each line's text
is kept) as bytes for its scratch file (the temporary file holding your text while you edit), the
routine the recovery program reads them with gives back every entry of the run exactly as it was in
the table (0 for a place past the table's end). This is about these two routines, not about the
file on disk.

Not covered: the writing itself and the file on disk. Read in the code, not proved: `synctmp`
calls this layout routine and `exrecover` this reader.

For `k < n`, `ptrAt (LineTab.ptrBytes t a n) k = t.getD (a + k) 0`. The proof uses
`table_saved_image_matches_model` and `line_table_image_read_back`.
-/
def saved_line_table_reads_back : Prop :=
  ∀ (t : LineTab) (a n k : Nat) (_hk : k < n),
    ptrAt (LineTab.ptrBytes t a n) k = t.getD (a + k) 0

/-- PRIMARY SPEC
When a line's text (what comes before its first newline or byte of value zero, or all of it if there
is neither) is copied into a stretch of memory with a byte of value zero behind it as an end marker,
a search for that marker in a part of the memory that starts where the text goes, ends no later than
the memory's end and is longer than the text finds it directly behind the text, with exactly the
text before it.

Not covered: that the editor or the recovery program `exrecover` does exactly these steps, and a
line that runs on into another 2,048-byte block of the editor's scratch file.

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
