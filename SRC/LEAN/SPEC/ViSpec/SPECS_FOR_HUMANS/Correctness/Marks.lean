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
In the plain-list model of the table of lines, after a run of lines is deleted (in the model: moved
out of the way behind the last line): a mark (a bookmark set on a line) found on a line outside the
deleted run is found on the same line (at the same line number when the line is above the run, at a
number lowered by the count of deleted lines when it is below); and a mark on a deleted line is
found on no line, provided no other line of the file carries the same storage number, flag bits
aside. This holds for every run of lines inside the file, when the list has an entry for every
line. That the running Delete command performs exactly this rearrangement is not proved.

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
In the plain-list model of the table of lines, a mark keeps a line's storage number without its flag
bit and is found again as the first line of the file that carries that number; in every comparison
named here the flag bit is left aside. After a block of lines is moved by exchanging it with the
neighbouring block, the mark is found on the same line (at its old line number if the line is
outside the two blocks; at a number raised by the length of the second block if it is in the first
block, the one nearer the start of the file; and at a number lowered by the length of the first
block if it is in the second); and after a new line is inserted, it is found on the same line (at
its old line number if the line is above the place of insertion, one higher if it is at or below
it). This holds provided no other line of the file carries the marked line's storage number and (for
an insertion) the new line's storage number differs from it; the two blocks lie between line 1 and
the last line and the list has an entry for every line; and (for an insertion) the place of
insertion is at line 1 or later and at most one behind the last line, and the top position, whose
entry the insertion drops, lies behind the last line and inside the list. The model keeps whole
numbers; the editor's compact table keeps only the low four bytes of a storage number. To carry this
over to that table, the new line's number must differ from the marked one after it is cut to four
bytes; this spec states nothing about the compact table (for the insertion, the proofs contain the
compact-table case, with that condition, as a theorem of its own, which is not one of the listed
specs). That the running commands perform exactly these rearrangements is not proved.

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
