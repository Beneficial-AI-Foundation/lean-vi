import SPEC.ViSpec.Definitions.LineListModel
import SPEC.ViSpec.Definitions.Marks
/-!
# Marks

A mark is a bookmark you set on a line (`ma`) and jump back to (`'a`).  The editor does not keep
a line number for a mark: it keeps the line's storage number and later looks for the line that
carries it.  The specs of this group say, for the plain-list model of the table of lines, where
that look-up lands after lines were deleted, moved or inserted.  Each holds under the conditions
it names; that the running commands perform exactly these rearrangements is not proved.
-/
namespace ViSpec
open Vi Vi.LineTable

/-- PRIMARY SPEC
In the simplified list of lines (a plain list written for the proofs, which the editor does not
run), with an entry for every line, a mark set with the `m` command (a bookmark) stays on its line
when a run of one or more other lines anywhere from line 1 to the last line is moved behind the
rest, which alone are then searched: if the mark is found as the first line whose entry equals the
number it keeps, ignoring the flag the `:g` command sets on lines, its line number is unchanged if
that line came before the run and goes down by the run's length if it came after. A mark whose
number, ignoring that flag, belongs to a line of the run and to no other line is then not found.

This is about the simplified list of lines used in the proofs, not the editor's own table. It is not
proved that the editor's Delete command does this. A mark set with the `m` command is found as the
first line with the storage number it keeps, the `:g` flag set aside in every comparison here. A run
of one or more lines anywhere from line 1 to the last line, in a list with an entry for every line,
is moved behind the other lines, which alone are searched. A mark found above the run keeps its line
number, one found below it gets its line number minus the run's length, and one whose number belongs
to a line of the run and to no other line is not found.

The statement is the conjunction of 2 parts, in this order:

1. For `1 ≤ a1 ≤ a2 ≤ dol < a.size`, if a mark with value `v` resolves to line `p` outside the
   deleted range `a1 ..= a2`, then after the `delete` it resolves to the same line: `p` when `p < a1`,
   else `p` shifted down by the number of deleted lines.
2. For `1 ≤ a1 ≤ a2 ≤ dol < a.size`, if line `p` in `a1 ..= a2` has value `v` and no other line of
   `1 ..= dol` has it (values compared ignoring the mark bit), then after the `delete` a mark with
   value `v` resolves to no line.
-/
def model_marks_after_delete : Prop :=
  (∀ (a : Array Nat) {a1 a2 dol v p : Nat} (_h0 : 1 ≤ a1) (_h1 : a1 ≤ a2)
     (_h2 : a2 ≤ dol) (_h3 : dol < a.size) (_hr : Resolves a v dol p) (_hp : p < a1 ∨ a2 < p),
     findLine (rotate a a1 (a2 + 1) (dol + 1)) v 1 (dol - (a2 + 1 - a1)) =
       some (if p < a1 then p else p - (a2 + 1 - a1))) ∧
  (∀ (a : Array Nat) {a1 a2 dol v p : Nat} (_h0 : 1 ≤ a1) (_h1 : a1 ≤ a2)
     (_h2 : a2 ≤ dol) (_h3 : dol < a.size) (_hp1 : a1 ≤ p) (_hp2 : p ≤ a2) (_hpv : clr a p = v)
     (_huniq : ∀ j, 1 ≤ j → j ≤ dol → clr a j = v → j = p),
     findLine (rotate a a1 (a2 + 1) (dol + 1)) v 1 (dol - (a2 + 1 - a1)) = none)

/-- PRIMARY SPEC
In the simplified list of lines (a plain list written for the proofs, which the editor does not
run), with an entry for every line, a mark set with the `m` command (a bookmark) stays on its line
when two neighbouring runs of lines (either may be empty) anywhere from line 1 to the last line are
exchanged, if exactly one line holds the number the mark keeps and is found by, ignoring the flag
the `:g` command sets on lines: its line number goes up by the second run's length if its line was
in the first run, down by the first run's length if in the second, and is unchanged otherwise. For
such a mark, putting in a line whose entry, ignoring that flag, differs from the number the mark
keeps, anywhere from line 1 to one after the last line, which needs an entry behind the last line
and drops it, raises the mark's line number by one if its line was at or after that place, and
leaves it unchanged otherwise.

This is about the simplified list of lines used in the proofs, not the editor's own table. It is not
proved that the editor's commands make these changes. A mark set with the `m` command is found by
the storage number it keeps, the `:g` flag set aside in every comparison here. This needs exactly
one line with the mark's number, an entry in the list for every line and, for putting in a line, an
entry behind the last line, which is dropped. Exchanging two neighbouring runs of lines (either may
be empty) anywhere from line 1 to the last line raises the mark's line number by the second run's
length if its line was in the first run, lowers it by the first run's length if in the second, and
leaves it unchanged otherwise. Putting in a line without the mark's number anywhere from line 1 to
one after the last line raises the mark's line number by one if its line was at or below that place,
and leaves it unchanged otherwise.

The statement is the conjunction of 2 parts, in this order:

1. For `1 ≤ lo ≤ mid ≤ hi ≤ dol + 1` and `dol < a.size`, if line `p` in `1 ..= dol` has value `v`
   and no other line of `1 ..= dol` has it, then after the block swap of `move` a mark with value `v`
   resolves to the new position of that line.
2. For `1 ≤ rdot ≤ dol + 1`, `dol < top < t.size`, if line `p` in `1 ..= dol` has value `v`, no
   other line of `1 ..= dol` has it, and the new line's address `w` differs from `v` (ignoring the mark
   bit), then after `append` opens a slot at `rdot` and stores `w` there, a mark with value `v`
   resolves to `p`, or `p + 1` when `p ≥ rdot`.  (For the packed table, with the condition on
   `w % 2^32`: `Vi.LineTab.mark_follows_append_packed` in `PROOF/ViProofs/Lemmas/LineTab.lean`.)
-/
def model_marks_follow_moved_and_inserted_lines : Prop :=
  (∀ (a : Array Nat) {lo mid hi dol v p : Nat} (_h0 : 1 ≤ lo) (_h1 : lo ≤ mid)
     (_h2 : mid ≤ hi) (_h3 : hi ≤ dol + 1) (_h4 : dol < a.size) (_hp1 : 1 ≤ p) (_hp2 : p ≤ dol)
     (_hpv : clr a p = v) (_huniq : ∀ j, 1 ≤ j → j ≤ dol → clr a j = v → j = p),
     findLine (rotate a lo mid hi) v 1 dol =
       some (if p < lo ∨ hi ≤ p then p else if p < mid then p + (hi - mid) else p - (mid - lo))) ∧
  (∀ (t : Array Nat) {rdot top dol v p w : Nat} (_h0 : 1 ≤ rdot)
     (_h1 : rdot ≤ dol + 1) (_h2 : dol < top) (_h3 : top < t.size) (_hp1 : 1 ≤ p) (_hp2 : p ≤ dol)
     (_hpv : clr t p = v) (_huniq : ∀ j, 1 ≤ j → j ≤ dol → clr t j = v → j = p)
     (_hw : w - w % 2 ≠ v),
     findLine ((openSlot t rdot top).setIfInBounds rdot w) v 1 (dol + 1) =
       some (if p < rdot then p else p + 1))

end ViSpec
