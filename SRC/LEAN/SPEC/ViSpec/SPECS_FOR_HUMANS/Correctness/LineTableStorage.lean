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
The editor stores its table of lines compactly, four bytes per line. Seven operations on the compact
table (exchanging two neighbouring runs of entries, reversing a run, opening a free place, closing a
gap, copying a run forwards, copying a run backwards, clearing the flag bit on a run) each give the
same table, read as a list of numbers, as the same operation in the plain-list model. This holds for
every table and every choice of positions.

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
The two look-ups in the editor's compact table of lines (for the next entry with the flag bit set,
and for the line that carries a given storage number) give the same answers as the same look-ups in
the plain-list model, for every table and every range. This is agreement between the two, not a
statement that an answer lies inside the table: both read a missing entry as 0, so the look-up for a
storage number, asked for the number 0 over a range that reaches past the end of the table, can
answer with a position that has no entry (in an empty table it answers with the first position of
any range that is not empty). The look-up for an entry with the flag bit set cannot do this, since a
missing entry, read as 0, has no flag bit; this is read in the definitions and is not part of the
statement.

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
Read as a list of numbers, the editor's compact table of lines behaves like the plain list: reading
entry number i gives the list's entry i, and 0 when i is past the end (this is about the value that
is read; the running routine also prints an error message in that case); every entry fits in four
bytes; a table made of one number is the one-entry list of that number cut to four bytes; and adding
a number at the end adds it, cut to four bytes, at the end of the list. The last is proved for
tables built from an empty or a one-entry table by the table's own operations; that the editor's
table is always of this kind is not proved.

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
Storing a number in a four-byte entry of the editor's compact table and reading that entry again
gives the number back, cut to what fits in four bytes, and does not change what is read from any
other entry that does not overlap it, provided the entries lie inside the table's bytes.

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
The routine with which the editor lays out a stretch of its compact table of lines as bytes, to be
written into the scratch file, gives exactly the bytes that the plain-list model of the table gives
for the same stretch, for every table and every stretch. This is a fact about the two layouts;
nothing here is about the writing itself (the disk or the operating system).

For every packed table `t` and all `a n`, the pointer-block image of the packed table is the
pointer-block image of its model: `ptrBytes t a n = TempFile.ptrBytes t.toArray a n`.
-/
def table_saved_image_matches_model : Prop :=
  ∀ (t : LineTab) (a n : Nat), ptrBytes t a n = TempFile.ptrBytes t.toArray a n

end ViSpec
