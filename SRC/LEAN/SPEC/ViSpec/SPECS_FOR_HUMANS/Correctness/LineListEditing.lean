import SPEC.ViSpec.Definitions.LineListModel
import SPEC.ViSpec.Definitions.Marks
/-!
# Line list editing

The editor keeps one storage number per line of the file, in order, in a table.  The edit
commands rearrange this table: Delete moves lines out of the way behind the last line, Undo moves
them back, inserting a line opens a free place.  The specs of this group describe these
rearrangements on a plain list of numbers, the model of the table.  They are facts about the
model's operations.  That the running commands perform exactly these operations is not proved;
the group "Line table storage" links each operation of the table the editor really runs to the
model, one operation at a time.
-/
namespace ViSpec
open Vi Vi.LineTable

/-- PRIMARY SPEC
In the simplified list of lines (a plain list written for the proofs, which the editor does not
run), with an entry for every line, moving a run of one or more lines anywhere from line 1 to the
last line behind the other lines and then back gives back exactly the list as it was. A mark set
with the `m` command (a bookmark), found as the first line whose entry equals the number the mark
keeps, ignoring the flag the `:g` command sets on lines, is found on the same line afterwards.

This is about the simplified list of lines used in the proofs, not the editor's own table. It is not
proved that the editor's Delete and Undo commands make these changes. This needs a run of one or
more lines anywhere from line 1 to the last line and an entry in the list for every line. Moving the
run behind the other lines and then back gives back exactly the simplified list as it was, and a
mark set with the `m` command, found as the first line with the storage number it keeps (the `:g`
flag set aside), is found on the same line afterwards.

The statement is the conjunction of 2 parts, in this order:

1. For `1 ≤ a1 ≤ a2 ≤ dol < a.size`, the block swap of `delete` (lines `a1 ..= a2` moved to the
   places `dol - (a2 - a1) ..= dol`) followed by the restoring block swap of `undo` gives the line table `a` back.
2. For `1 ≤ a1 ≤ a2 ≤ dol < a.size`, if a mark with value `v` resolves to line `p` in `a`, then
   after `delete` of `a1 ..= a2` and the restoring step of `undo` it resolves to `p` again.
-/
def model_undo_of_delete_restores_lines_and_marks : Prop :=
  (∀ (a : Array Nat) {a1 a2 dol : Nat} (_h0 : 1 ≤ a1) (_h1 : a1 ≤ a2) (_h2 : a2 ≤ dol)
     (_h3 : dol < a.size),
     rotate (rotate a a1 (a2 + 1) (dol + 1)) a1 (dol - (a2 + 1 - a1) + 1) (dol + 1) = a) ∧
  (∀ (a : Array Nat) {a1 a2 dol v p : Nat} (_h0 : 1 ≤ a1) (_h1 : a1 ≤ a2)
     (_h2 : a2 ≤ dol) (_h3 : dol < a.size) (_hr : Resolves a v dol p),
     findLine (rotate (rotate a a1 (a2 + 1) (dol + 1)) a1 (dol - (a2 + 1 - a1) + 1) (dol + 1)) v 1 dol =
       some p)

/-- PRIMARY SPEC
In the simplified list of lines (a plain list written for the proofs, which the editor does not
run), opening a free place at a chosen position (moving the entries from there up to just before a
top position one place along), putting any number in it and closing it again (moving those entries
back) keeps the list's length and every entry before the top position as it was, if the chosen
position is at or before the top position and the list has an entry at the top position.

This is about the simplified list of lines used in the proofs, not the editor's own table. It says
nothing about the entries from a chosen top position on, nor whether these are spare entries behind
the last line. This needs a place at or before the top position and an entry of the list at the top
position. Moving the entries from that place to just before the top position one place along,
putting any number in the freed place, and moving those entries back keeps the list's length and
every entry before the top position as it was.

For `rdot ≤ top < t.size`: opening a slot at `rdot`, storing `v` there, and then copying the
entries `rdot + 1 ..= top` down by one (delete without undo saving) gives a table of the same
size whose entries below `top` are those of `t`.
-/
def model_insert_then_delete_restores : Prop :=
  ∀ (t : Array Nat) {rdot top : Nat} (_h1 : rdot ≤ top) (_h2 : top < t.size) (v : Nat),
    let t' := (openSlot t rdot top).setIfInBounds rdot v
    let t'' := copyDown t' rdot (rdot + 1) (top + 1)
    t''.size = t.size ∧ ∀ i < top, t''.getD i 0 = t.getD i 0

/-- PRIMARY SPEC
In the simplified list of lines (a plain list written for the proofs, which the editor does not
run), exchanging two neighbouring runs of entries puts them in exactly the expected order: for a
start, a middle at or after it and an end at or after the middle and at most the number of entries
(positions counted from 0), the result is the entries before the start, then those from the middle
to just before the end, then those from the start to just before the middle, then those from the end
on.

This is about the simplified list of lines used in the proofs, not the editor's own table. Take
three positions, counted from 0: a start, a middle at or after it, and an end at or after the middle
and at most the number of entries. Exchanging the two runs between them gives, in order: the entries
before the start, those from the middle to just before the end, those from the start to just before
the middle, and those from the end on.

For `lo ≤ mid ≤ hi ≤ a.size`, `rotate a lo mid hi` is `a` with the blocks `lo ..< mid` and
`mid ..< hi` exchanged.
-/
def model_block_swap : Prop :=
  ∀ (a : Array Nat) {lo mid hi : Nat} (_h1 : lo ≤ mid) (_h2 : mid ≤ hi) (_h3 : hi ≤ a.size),
    rotate a lo mid hi = a.extract 0 lo ++ a.extract mid hi ++ a.extract lo mid ++ a.extract hi a.size

/-- PRIMARY SPEC
In the simplified list of lines (a plain list written for the proofs, which the editor does not
run), opening a free place at a chosen position puts 0 there, moves the entries from there to just
before a top position one place along, drops the entry at the top position and keeps all other
entries, if the top position is at or after the chosen position and the list has an entry at the top
position.

This is about the simplified list of lines used in the proofs, not the editor's own table. Opening a
free place at a chosen position puts 0 there, moves the entries from there to just before a top
position one place along, drops the entry at the top position (the statement does not say whether it
is a spare one behind the last line), and keeps all other entries. This needs the top position at or
after the chosen position and an entry of the list at the top position.

For `rdot ≤ top < t.size`, `openSlot t rdot top` is `t` with a zero entry inserted at `rdot`
and the entry at `top` dropped.
-/
def model_open_slot : Prop :=
  ∀ (t : Array Nat) {rdot top : Nat} (_h1 : rdot ≤ top) (_h2 : top < t.size),
    openSlot t rdot top = t.extract 0 rdot ++ #[0] ++ t.extract rdot top ++ t.extract (top + 1) t.size

end ViSpec
