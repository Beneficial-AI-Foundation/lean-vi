import CODE.Vi.CStr
import CODE.Vi.Core.TempFile
import CODE.Vi.Core.LineTab
import SPEC.ViSpec.Definitions.TempFileModel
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
Both recovery programs' name reader returns the file name from the encoded header up to the
first zero byte, or the whole name if none occurs. This holds if the name before that byte, or
the whole name without one, is shorter than 256 bytes.

The editor builds a block of information for the start of its temporary file (which holds your text
while you edit), and both recovery programs (which save that file and bring your text back) use the
same routine to read the name of the edited file from it. That routine gives back the part of the
name put in that comes before its first byte of value zero, or the whole name if there is none. This
holds if that part has fewer than 256 bytes, whatever else the block holds.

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
Both recovery programs' time reader returns the time put into the header unchanged whenever it is
from -9,223,372,036,854,775,808 to 9,223,372,036,854,775,807.

The editor builds a block of information for the start of its temporary file (which holds your text
while you edit), and both recovery programs (which save that file and bring your text back) use the
same routine to read the time from it. That routine gives back exactly the time put in when the
block was built, if it is from -9,223,372,036,854,775,808 to 9,223,372,036,854,775,807, whatever
else the block holds.

Not covered: the file on disk. Read in the code, not proved: the editor puts in the current time
when it writes the information block.

For every header `h` whose `Time` is a signed 64-bit value, `timeOf (encode h) = h.Time`
(`timeOf` is the reader the helper programs run).
-/
def recovery_header_time_read_back : Prop :=
  ∀ (h : Header) (_h1 : -2^63 ≤ h.Time) (_h2 : h.Time < 2^63), timeOf (encode h) = h.Time

/-- PRIMARY SPEC
Both recovery programs' user ID reader returns the ID put into the header, brought into the range 0
to 4,294,967,295 by adding or subtracting a multiple of 4,294,967,296 (so -1 becomes 4,294,967,295).
Every ID in that range comes back unchanged.

The editor builds a block of information for the start of its temporary file (which holds your text
while you edit), and both recovery programs (which save that file and bring your text back) use the
same routine to read the user's ID number from it. A number from 0 to 4,294,967,295 comes back
exactly as it was put in when the block was built, whatever else the block holds. Any other number
comes back moved into that range by adding or subtracting a multiple of 4,294,967,296, so -1 becomes
4,294,967,295.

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
Both recovery programs' line count reader returns the count put into the header unchanged whenever
it is from -2,147,483,648 to 2,147,483,647.

The editor builds a block of information for the start of its temporary file (which holds your text
while you edit), and both recovery programs (which save that file and bring your text back) use the
same routine to read the number of lines from it. That routine gives back exactly the number put in
when the block was built, if it is from -2,147,483,648 to 2,147,483,647, whatever else the block
holds.

Not covered: the file on disk, and whether the number of lines put in is the true one.

For every header `h` whose `Flines` is a signed 32-bit value, `flinesOf (encode h) = h.Flines`.
-/
def recovery_header_line_count_read_back : Prop :=
  ∀ (h : Header) (_h1 : -2147483648 ≤ h.Flines) (_h2 : h.Flines < 2147483648),
    flinesOf (encode h) = h.Flines

/-- PRIMARY SPEC
In memory, copy a line's bytes before the first newline or zero byte, or all bytes if neither
occurs, to the start of a longer region, and put a zero byte after them as an end marker. Scanning
that region finds the marker immediately after the copy and yields exactly the copied text. This is
about these steps alone, not about a program that takes them.

Take a line's text (what comes before its first newline or byte of value zero, or all of it if there
is neither), copy it to the start of a stretch of memory that is longer than the text, and put a
byte of value zero behind it as an end marker. A search for the marker from the start of that
stretch to its end finds it directly behind the text, and what comes before it is exactly the text.
This is about these steps on their own, not about a program that takes them.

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

/-- PRIMARY SPEC
For any run of line table entries encoded by the editor, the recovery reader returns the original
entry at each position within the run. Positions beyond the table read as zero. This is about these
two routines, not the file on disk.

The editor turns runs of entries of its table of lines (its list of where each line's text is kept)
into bytes for its temporary file (which holds your text while you edit). The routine with which the
recovery program reads these bytes gives back every entry of the run exactly as it was in the table,
or 0 for a place past the table's end. This is about these two routines, not about the file on disk.

Not covered: the writing itself and the file on disk. Read in the code, not proved: `synctmp`
calls this layout routine and `exrecover` this reader.

For `k < n`, `ptrAt (LineTab.ptrBytes t a n) k = t.getD (a + k) 0`. The proof uses
`table_saved_image_matches_model` and `line_table_image_read_back`.
-/
def saved_line_table_reads_back : Prop :=
  ∀ (t : LineTab) (a n k : Nat) (_hk : k < n),
    ptrAt (LineTab.ptrBytes t a n) k = t.getD (a + k) 0

/-- PRIMARY SPEC
At each of the header's 900 block places, the unsigned reader returns the number put there, brought
into the range 0 to 65,535 by adding or subtracting a multiple of 65,536 (so -1 becomes 65,535). A
place beyond the end of the list put in reads as zero.

The editor builds a block of information for the start of its temporary file (which holds your text
while you edit); a list in it, with places 0 to 899, holds the block numbers that tell where in that
file its table of lines (its list of where each line's text is kept) is stored. Read from this block
as a number from 0 to 65,535, each place of the list gives the number put in there, moved into that
range by adding or subtracting a multiple of 65,536 if it is outside (so -1 becomes 65,535), and 0
if the list put in was too short to have that place. This is so whatever else the block holds.

Not covered: the file on disk. Read in the code, not proved: the recovery program `exrecover` first
reads the entries this way.

For `i < LBLKS`, `blockRawOf (encode h) i = h.Blocks.getD i 0 % 65536`.
-/
def recovery_header_block_bits_read_back : Prop :=
  ∀ (h : Header) {i : Nat} (_hi : i < LBLKS),
    (blockRawOf (encode h) i : Int) = h.Blocks.getD i 0 % 65536

/-- PRIMARY SPEC
At each of the header's 900 block places, the signed reader returns the number put there unchanged
if it is from -32,768 to 32,767. A place beyond the end of the list put in reads as zero.

The editor builds a block of information for the start of its temporary file (which holds your text
while you edit); a list in it, with places 0 to 899, holds the block numbers that tell where in that
file its table of lines (its list of where each line's text is kept) is stored. Read from this block
as a number from -32,768 to 32,767, each place of the list gives exactly the number put in there, if
that is in this range, and 0 if the list put in was too short to have that place. This is so
whatever else the block holds.

Not covered: the file on disk. Read in the code, not proved: of the recovery programs, only
`expreserve` reads entries this way, and only the first two; `exrecover` reads them without a sign
and subtracts 32,768 from any number above 32,767.

For `i < LBLKS` and a signed 16-bit entry `h.Blocks.getD i 0`, `blockOf (encode h) i` is that entry.
-/
def recovery_header_block_number_read_back : Prop :=
  ∀ (h : Header) {i : Nat} (_hi : i < LBLKS)
    (_h1 : -32768 ≤ h.Blocks.getD i 0) (_h2 : h.Blocks.getD i 0 < 32768),
    blockOf (encode h) i = h.Blocks.getD i 0

end ViSpec
