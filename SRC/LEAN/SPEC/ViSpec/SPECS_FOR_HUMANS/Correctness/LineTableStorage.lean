import CODE.Vi.Core.LineTab
import SPEC.ViSpec.Definitions.LineListModel
import SPEC.ViSpec.Definitions.LineTabView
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
Seven line table routines (swap, reverse, open a slot, three kinds of copy, and clearing the `:g`
flag) give the same entries as their list models, written only for the proofs, for every table,
position and count, even past the table's end. This proves agreement only, leaving the correctness
of the models open.

Seven routines of the editor change its compact table of lines (its list of where each line's text
is kept): they are written to swap two neighbouring runs of entries, reverse a run, open a place
holding 0, copy a run (three ways) and clear, on a run, the flag the `:g` command sets on lines.
Each gives the same entries as the same step on a simplified list of the table's numbers, for every
table and all positions and counts, even past the table's end. The list was written for the proofs
and the editor does not run it, so this shows only that the two agree, not that either is right.

Not covered: which commands of the editor use these routines, and with which positions.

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
For any line table, target number and inclusive range, even beyond the table, both searches
agree with their list models. They look for the first flagged entry or the first matching number
ignoring the flag, counting missing entries as zero. The models themselves could be wrong.

Two routines of the editor search its compact table of lines (its list of where each line's text is
kept): one for the first entry carrying the flag the `:g` command sets on lines, the other for the
first position whose entry, ignoring that flag, equals a given number (a missing entry counts as 0).
Each gives the same answer, a position or none, as the same search of a simplified list of the
table's numbers, for every table, number and range of positions (both ends included, even past the
table's end). The list was written for the proofs and the editor does not run it, so this shows only
that the two agree, not that either is right.

Not covered: that an answer is a position with an entry. Both look-ups read a missing entry as 0, so
a look-up for the number 0 that reaches past the table's end can give a position with no entry;
whether the editor ever asks this is not covered. A look-up for the `:g` flag cannot do this (read
in the definitions, not part of the statement).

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
In the proof model, line table entries are numbers below 4,294,967,296, and the editor's reading
routine returns the model's entry, or zero for a missing one. A single-entry table holds the low 32
bits of its number. On tables built from empty or single-entry tables by the table routines and by
adding entries that hold zero, appending keeps earlier entries and adds the low 32 bits of the new
number.

Seen as a plain list of numbers (through a view written for the proofs), the editor's compact table
of lines (its list of where each line's text is kept) holds only numbers below 4,294,967,296, and
the editor's reading routine gives the number at the place asked for, or 0 if there is none. Making
a table of one number gives a table holding just that number, and adding a number at the end keeps
the others and puts it after them; in both cases a larger number is first moved below 4,294,967,296
by subtracting a multiple of it (so 4,294,967,296 itself becomes 0). Adding at the end is covered
only for tables built from an empty table or a table of one number by the table's own changing
routines and by adding entries that hold 0.

Not covered: that the editor's table is always built in the way the fact about adding at the end
needs, and whether the editor ever asks for a missing entry. Read in the code, not proved: for a
missing entry the reading routine (`get!`) also prints "index out of bounds".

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
The editor's routine for line table entries stores a number in four bytes of memory; if all four
fit, reading them returns the low 32 bits of the number. A separate four-byte read gives its old
result if it fits and shares no bytes with the store.

Two routines of the editor, used for its compact table of lines (its list of where each line's text
is kept), store a whole number from 0 upwards in four consecutive bytes of memory and read four
consecutive bytes back as a number. Reading the four stored bytes gives back the number, if they all
lie inside the memory after the store; a number of 4,294,967,296 or more comes back moved below that
by subtracting a multiple of 4,294,967,296 (so 4,294,967,296 becomes 0). Reading four others gives
the same as before the store, if they lie inside the memory before and after it and share no
position with the stored ones.

The fact about four other bytes holds wherever the store was. Not covered: what is read back when
the four stored bytes do not all lie inside the memory.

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

end ViSpec
