import CODE.Vi.Core.LineTab
import SPEC.ViSpec.Definitions.LineListModel
import SPEC.ViSpec.Definitions.LineTabView
import CODE.Vi.Core.TempFile
import SPEC.ViSpec.Definitions.TempFileModel
import SPEC.ViSpec.Definitions.ReachableTable
/-!
# Line table storage

The editor does not run the plain list of the model: it stores its table of lines compactly, four
bytes per line.  The specs of this group say that each operation on the compact table gives the
same result as the corresponding operation on the plain list, when the compact table is read as
a list of numbers.  They link the compact table to the model one operation at a time; no spec
covers a whole editing command.
-/
namespace ViSpec
open Vi Vi.LineTab

/-- PRIMARY SPEC
Seven routines of the editor that change its compact table of lines (its list of where each line's
text is kept) give the same entries as the same steps on the simplified list of lines (a plain list
written for the proofs, which the editor does not run), for every table and all positions and counts
(even past the table's end), which shows that the two agree, not that either is right. The routines
are written to exchange two neighbouring runs of entries, reverse a run, open a place holding 0,
copy a run (three ways) and clear, on a run, the flag the `:g` command sets on lines.

This compares seven routines of the editor that change its compact table of lines with the same
steps on the simplified list of lines used in the proofs. It shows only that the two agree; it does
not show that either is right. For every table and all positions, even past the table's end, both
give the same entries. The routines are written to exchange two neighbouring runs of entries,
reverse a run, open a place holding 0, copy a run (three ways) and clear the `:g` flag on a run.

The statement is the conjunction of 7 parts, in this order:

1. For every packed table `a` and all `lo mid hi`, the block swap on the packed table gives the
   block swap of the model: `(rotate a lo mid hi).toArray = LineTable.rotate a.toArray lo mid hi`.
2. For every packed table `a` and all `lo hi`, reversing a range of the packed table gives the
   reversal on the model.
3. For every packed table `t` and all `rdot top`, opening a slot on the packed table gives the slot
   opening on the model.
4. For every packed table `t` and all `p q stop`, the ascending copy-down on the packed table gives
   the copy-down on the model.
5. For every packed table `a` and all `to src n`, the ascending block copy on the packed table gives
   the ascending copy on the model.
6. For every packed table `a` and all `to src n`, the descending block copy on the packed table
   gives the descending copy on the model.
7. For every packed table `t` and all `lo hi`, clearing the mark bits on the packed table gives the
   clearing on the model.
-/
def table_block_operations_match_model : Prop :=
  (∀ (a : LineTab) (lo mid hi : Nat),
     (rotate a lo mid hi).toArray = LineTable.rotate a.toArray lo mid hi) ∧
  (∀ (a : LineTab) (lo hi : Nat),
     (reverseRange a lo hi).toArray = LineTable.reverseRange a.toArray lo hi) ∧
  (∀ (t : LineTab) (rdot top : Nat),
     (openSlot t rdot top).toArray = LineTable.openSlot t.toArray rdot top) ∧
  (∀ (t : LineTab) (p q stop : Nat),
     (copyDown t p q stop).toArray = LineTable.copyDown t.toArray p q stop) ∧
  (∀ (a : LineTab) (to src n : Nat),
     (copyAsc a to src n).toArray = LineTable.copyAsc a.toArray to src n) ∧
  (∀ (a : LineTab) (to src n : Nat),
     (copyDesc a to src n).toArray = LineTable.copyDesc a.toArray to src n) ∧
  (∀ (t : LineTab) (lo hi : Nat),
     (clearMarks t lo hi).toArray = LineTable.clearMarks t.toArray lo hi)

/-- PRIMARY SPEC
Two look-up routines of the editor for its compact table of lines (its list of where each line's
text is kept) give the same answers as the same look-ups on the simplified list of lines (a plain
list written for the proofs, which the editor does not run), which shows that the two agree, not
that either is right. One finds the first entry carrying the flag the `:g` command sets on lines,
the other the first position whose entry, ignoring that flag, equals a given number (a missing entry
counts as 0), and each gives the same answer as its counterpart on the list, a position or none, for
every table, range of positions (both ends included, even past the table's end) and number.

This compares two look-up routines of the editor's compact table of lines, for the first entry with
the `:g` flag set and for the first equal to a given number ignoring that flag, with those on the
simplified list of lines used in the proofs. It shows only that the two agree; it does not show that
either is right. For every table, number and range of positions (both ends included), they give the
same answer, a position or none. Both read a missing entry as 0, so a look-up for 0 reaching past
the table's end can give a position with no entry; whether the editor asks this is not covered.

In more detail: The two look-ups in the editor's compact table of lines (for the next entry with the
`:g` flag set, and for the first line whose storage number, the `:g` flag set aside, is a given
number) give the same answers as the same look-ups in the simplified list of lines used in the
proofs, for every table and every range. This is agreement between the two, not a statement that an
answer lies inside the table: both read a missing entry as 0, so the look-up for a storage number,
asked for the number 0 over a range that reaches past the end of the table, can answer with a
position that has no entry (in an empty table it answers with the first position of any range that
is not empty). The look-up for an entry with the `:g` flag set cannot do this, since a missing
entry, read as 0, does not have the `:g` flag set; this is read in the definitions and is not part
of the statement.

The statement is the conjunction of 2 parts, in this order:

1. For every packed table `t` and all `a hi`, the search for a marked entry on the packed table
   gives the result of the search on the model.
2. For every packed table `ft` and all `v addr d`, the search for a line value on the packed table
   gives the result of the search on the model.
-/
def table_searches_match_model : Prop :=
  (∀ (t : LineTab) (a hi : Nat),
     t.findMarked a hi = LineTable.findMarked t.toArray a hi) ∧
  (∀ (ft : LineTab) (v addr d : Nat),
     ft.findLine v addr d = LineTable.findLine ft.toArray v addr d)

/-- PRIMARY SPEC
The editor's routine that reads an entry of its compact table of lines (its list of where each
line's text is kept) gives the entry at that place in the table seen as a plain list of numbers
(through a view written for the proofs), or 0 if there is none, and every entry of that list is
below 4,294,967,296. Making a table of one number gives a table holding just that number, and adding
a number at the end keeps the other entries and puts the number after them, in both cases moved into
the range 0 to 4,294,967,295 by subtracting a multiple of 4,294,967,296 (so 4,294,967,296 becomes
0); adding at the end is covered only for tables built from an empty table or a table of one number
by the table's own changing routines and by adding entries that hold 0.

This compares three routines of the editor's compact table of lines with the simplified list of
lines used in the proofs: four facts only. `get!` gives the list's entry, or 0 if none (then also
printing "index out of bounds"; whether the editor ever asks for a missing entry is not covered).
Every entry of the table is below 4,294,967,296. `single` makes a table of one number and `push`
adds a number at the end, the number in both moved into the range 0 to 4,294,967,295 by subtracting
a multiple of 4,294,967,296 (so 4,294,967,296 becomes 0). The `push` fact is shown only for tables
built from an empty table or a table of one number by the table's own changing routines and by
adding entries that hold 0; that the editor's table is always so built is not proved.

The statement is the conjunction of 4 parts, in this order:

1. For every packed table `t` and index `i`, `t.get! i` is entry `i` of the model (0 out of range;
   the panic message that `get!` prints then is outside the statement).
2. For every table `t` reachable from `empty`/`single` by the table operations and every `v`,
   appending `v` to the packed table appends `v % 2^32` to the model.
3. For every `v`, the one-entry packed table `single v` has the model `#[v % 2^32]`.
4. For every packed table `t`, every entry of its model is below 2^32.
-/
def table_reads_and_appends_match_model : Prop :=
  (∀ (t : LineTab) (i : Nat), t.get! i = t.toArray.getD i 0) ∧
  (∀ {t : LineTab} (_h : Reachable t) (v : Nat),
     (t.push v).toArray = t.toArray.push (v % 2 ^ 32)) ∧
  (∀ (v : Nat), (single v).toArray = #[v % 2 ^ 32]) ∧
  (∀ (t : LineTab), ∀ x ∈ t.toArray, x < 2 ^ 32)

/-- PRIMARY SPEC
Two routines of the editor, one storing a number in four consecutive bytes of memory and one reading
four bytes back as a number, used for the entries of its compact table of lines (its list of where
each line's text is kept), give back the stored number moved into the range 0 to 4,294,967,295 by
subtracting a multiple of 4,294,967,296 (so 4,294,967,296 becomes 0), when the four stored bytes lie
inside the memory after the store; reading four other bytes, inside the memory before and after the
store and sharing no position with the stored ones, gives the same as before.

This is about two editor routines that store a number in four consecutive bytes of memory and read
four bytes as a number; the compact table of lines uses them for its entries. When the four stored
bytes lie inside the memory after the store, reading them gives the number, moved into the range 0
to 4,294,967,295 by subtracting a multiple of 4,294,967,296 (so 4,294,967,296 becomes 0). Reading
four bytes inside the memory before and after the store, sharing no position with the stored ones,
gives the same as before, wherever the store was.

The statement is the conjunction of 2 parts, in this order:

1. For every byte array `d`, offset `o` and value `v`, if `o + 3` is inside `wr d o v`, then reading
   the 4-byte entry at `o` after writing `v` there gives `v % 2^32`.
2. For every byte array `d` and offsets `o`, `o'` whose 4-byte entries do not overlap, with `o' + 3`
   inside both `wr d o v` and `d`, writing `v` at `o` does not change the entry read at `o'`.
-/
def table_entry_store_and_read : Prop :=
  (∀ (d : ByteArray) (o v : Nat) (h : o + 3 < (wr d o v).size),
     rd (wr d o v) o h = v % 2 ^ 32) ∧
  (∀ (d : ByteArray) (o o' v : Nat) (_ho : o' + 4 ≤ o ∨ o + 4 ≤ o')
     (h : o' + 3 < (wr d o v).size) (h' : o' + 3 < d.size),
     rd (wr d o v) o' h = rd d o' h')

/-- PRIMARY SPEC
The editor's routine that lays out a run of entries of its compact table of lines (its list of where
each line's text is kept) as bytes, for writing into its scratch file (the temporary file holding
your text while you edit), gives exactly the bytes that the layout written for the simplified list
of lines (a plain list written for the proofs, which the editor does not run) gives for the same
entries, for every table and every run (even one reaching past the table's end), which shows that
the two agree, not that either is right.

This is about one routine of the editor: the one that lays out a run of entries of its compact table
as bytes, which the editor then writes into its scratch file. It says nothing about that writing or
the file on disk. For every table and every run, the routine gives exactly the bytes that the layout
written for the simplified list of lines used in the proofs gives for a list holding the same
entries. It shows only that the two agree; it does not show that either is right.

For every packed table `t` and all `a n`, the pointer-block image of the packed table is the
pointer-block image of its model: `ptrBytes t a n = TempFile.ptrBytes t.toArray a n`.
-/
def table_saved_image_matches_model : Prop :=
  ∀ (t : LineTab) (a n : Nat), ptrBytes t a n = TempFile.ptrBytes t.toArray a n

end ViSpec
