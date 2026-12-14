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
Everything put in by the editor's routine that builds the information block at the start of its
scratch file (the temporary file holding your text while you edit) is given back exactly by a
reading written only for the proofs that takes the whole block apart, if five conditions hold: the
time is from -9,223,372,036,854,775,808 to 9,223,372,036,854,775,807, the user's ID number from 0 to
4,294,967,295, the number of lines from -2,147,483,648 to 2,147,483,647, the file's name is shorter
than 256 bytes with no byte of value zero, and the list of block numbers has exactly 900 entries,
each from -32,768 to 32,767 (the block the running editor builds gives the name 256 bytes, so it is
not covered).

This is about one routine of the editor: the one that builds the information block of its scratch
file. It covers neither the file on disk nor the information block the running editor builds, which
gives the file's name 256 bytes where the condition below asks for fewer. Taken apart by a reading
written for the proofs (no program runs it), the information block gives back exactly what was put
in when: the time is from -9,223,372,036,854,775,808 to 9,223,372,036,854,775,807; the user's ID
number from 0 to 4,294,967,295; the number of lines from -2,147,483,648 to 2,147,483,647; the file's
name shorter than 256 bytes, with no byte of value zero; the list of block numbers exactly 900
entries, each from -32,768 to 32,767.

In more detail: The scratch file begins with an information block: a time, the user's ID number, the
number of lines, the file's name and a list of 900 block numbers. Taking the whole block that the
editor's routine builds apart again according to its layout gives exactly the information that was
put in, provided each number fits the space reserved for it (the user's ID number without a sign,
from 0 to 4,294,967,295; the other numbers with a sign), the list has exactly 900 entries, and the
name is shorter than 256 bytes and contains no zero byte (the marker that ends a name). This is a
fact about that routine and the block's layout, and it does not cover the blocks a running editor
writes: the editor hands the routine the name as the full 256-byte field it is kept in, which the
condition on the name leaves out. The recovery programs do not take the block apart in one piece:
they read single fields, which `recovery_header_time_read_back`,
`recovery_header_user_id_read_back`, `recovery_header_line_count_read_back`,
`recovery_header_file_name_read_back`, `recovery_header_block_number_read_back` and
`recovery_header_block_bits_read_back` cover, and the one about the name also applies to a name
handed over in its full field, provided the name is shorter than 256 bytes. Nothing here is about
the disk or the operating system.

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

This is about one routine of the editor: the one that builds the information block of its scratch
file. It says nothing about the file on disk. When the time put in is from
-9,223,372,036,854,775,808 to 9,223,372,036,854,775,807, the routine both recovery programs use to
read the time gives it back exactly, whatever else the information block holds. Read in the code,
not proved: the editor puts in the current time when it writes the information block.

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

This is about one routine of the editor: the one that builds the information block of its scratch
file. It says nothing about the file on disk. Read back with the routine both recovery programs use,
a user's ID number put in from 0 to 4,294,967,295 comes back exactly; any other is moved into that
range by adding or subtracting a multiple of 4,294,967,296 (so -1 becomes 4,294,967,295), as only
four bytes are kept. Read in the code, not proved: the editor puts an ID of 2,147,483,648 or more in
as a negative number, which this turns back into the ID.

In more detail: The recovery programs read the user's ID number kept in the information block of the
recovery file. Read from the block the editor builds, a number from 0 to 4,294,967,295 that was put
in is read back exactly; any other number is read back as its remainder modulo 2^32, a number in
that range (so -1 is read back as 4,294,967,295). Read in the code, not proved: the editor puts the
user's ID in as a 32-bit number with a sign, so an ID of 2,147,483,648 or more goes in as a negative
number, and the recovery programs compare what they read with the caller's ID taken without a sign.
That a number put in as a 32-bit number with a sign is read back as the same 32 bits taken without a
sign follows from this spec; the proofs contain it as a theorem of its own, which is not one of the
listed specs (`Vi.Header.uidOf_encode_int32`).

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

This is about one routine of the editor: the one that builds the information block of its scratch
file. It says nothing about the file on disk, or about whether the number of lines put in is the
true one. When that number is from -2,147,483,648 to 2,147,483,647, the routine both recovery
programs use to read it gives it back exactly, whatever else the information block holds.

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

This is about one routine of the editor: the one that builds the information block of its scratch
file. It says nothing about the file on disk. Read without a sign, as the recovery program
`exrecover` first reads it, the entry at any place from 0 to 899 of its list of block numbers is the
number put in, moved into the range 0 to 65,535 by adding or subtracting a multiple of 65,536 (so -1
becomes 65,535), as only two bytes are kept; a place missing from a shorter list reads as 0.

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

This is about one routine of the editor: the one that builds the information block of its scratch
file. It says nothing about the file on disk. Read with a sign, the entry at any place from 0 to 899
of its list of block numbers comes back exactly as put in when that is from -32,768 to 32,767; a
place missing from a shorter list reads as 0. Read in the code, not proved: of the recovery
programs, only `expreserve` reads entries this way, and only the first two; `exrecover` reads it
without a sign and subtracts 32,768 from any number above 32,767.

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

This is about one routine of the editor: the one that builds the information block of its scratch
file. It says nothing about the file on disk. When the file's name has fewer than 256 bytes before
its first end marker (a byte of value zero), or fewer than 256 bytes in all if it has none, the
routine both recovery programs use to read the name gives back exactly the bytes before that end
marker (all bytes if there is none), whatever else the information block holds.

If the first zero byte of `h.Savedfile` is at position `k < FNSIZE`, then
`savedfileOf (encode h) = cstr h.Savedfile` (`cstr`: the bytes before the first zero byte).
-/
def recovery_header_file_name_read_back : Prop :=
  ∀ (h : Header) {k : Nat} (_hk : k < FNSIZE)
    (_hz : cget h.Savedfile k = 0) (_hnz : ∀ j < k, cget h.Savedfile j ≠ 0),
    savedfileOf (encode h) = cstr h.Savedfile

/-- PRIMARY SPEC
The editor's routine that builds the information block at the start of its scratch file (the
temporary file holding your text while you edit) makes it exactly 2,072 bytes long whatever is put
in, a little more than one block of 2,048 bytes.

This is about one routine of the editor: the one that builds the information block at the start of
its scratch file. It says only how long the result is, not that everything put in fits or can be
read back, and nothing about the file on disk. Whatever is put in, the routine builds exactly 2,072
bytes, more than one block (2,048 bytes). Read in the code, not proved: a file name longer than 256
bytes is cut off at 256 bytes.

For every header `h`, `(encode h).size = SIZE` (2072, `sizeof (struct header)`).
-/
def recovery_header_size : Prop :=
  ∀ (h : Header), (encode h).size = SIZE

/-- PRIMARY SPEC
In the simplified list of lines (a plain list written for the proofs, which the editor does not
run), laying a run of entries out as bytes, four per entry, and reading any one of them back as a
number from 0 to 4,294,967,295 gives the list entry it was laid out from (0 past the list's end),
moved into that range by subtracting a multiple of 4,294,967,296 (so 4,294,967,296 becomes 0).

This is about the simplified list of lines used in the proofs, not the editor's own table; that the
editor's compact table gives the same bytes is `table_saved_image_matches_model`. It says nothing
about the file on disk. When a run of places of the list is laid out as four-byte numbers, reading
any one of them without a sign, as the recovery program `exrecover` first does, gives the list's
entry at that place (0 where the list has ended), moved into the range 0 to 4,294,967,295 by
subtracting a multiple of 4,294,967,296 (so 4,294,967,296 becomes 0), as only four bytes are kept.

For `k < n`, entry `k` of the pointer-block image `TempFile.ptrBytes ft a n` of the list `ft` (its
entries `a ..< a + n`) reads back with `ptrAt` (the reader of `Exrecover.lineAt`) as the low 32 bits
of list entry `a + k`, 0 past the end.  `synctmp` calls `LineTab.ptrBytes`, not this function;
`table_saved_image_matches_model` says that the two give the same bytes.
-/
def line_table_image_read_back : Prop :=
  ∀ (ft : Array Nat) (a n k : Nat) (_hk : k < n),
    ptrAt (ptrBytes ft a n) k = ft.getD (a + k) 0 % 2 ^ 32

/-- PRIMARY SPEC
When a line's text (what comes before its first newline or byte of value zero, or all of it if there
is neither) is copied into a stretch of memory with a byte of value zero behind it as an end marker,
a search for that marker in a part of the memory that starts where the text goes, ends no later than
the memory's end and is longer than the text finds it directly behind the text, with exactly the
text before it.

This is about two steps: copying a line's text into memory with a zero byte (the end marker) behind
it, then searching for that marker. It is not shown that the editor or the recovery program
`exrecover` does exactly these steps, and a line that runs on into another block is not covered. The
text is what stands before the first newline or zero byte of its source (all of it if there is
neither); nothing from there on is copied. If a part of the receiving memory starts where the text
goes, ends no later than that memory's end and is longer than the text, the first zero byte in it is
directly behind the text, and the bytes before it are exactly the text.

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
