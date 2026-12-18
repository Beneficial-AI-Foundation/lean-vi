import CODE.Vi.Core.LineTab
/-!
# Marks

A mark is a bookmark. The editor's table of lines (its list of where each line's text is
kept) is a `Vi.LineTab` held in `fendcore`. These specs describe how the search routine
`findLine` answers before and after other routines rearrange that table. The search uses the
same number `v` throughout. It compares `v` with each entry rounded down to an even number,
which removes the flag used by `:g`.

Read in the code (`ExSubr.lean`), `getmark` calls `LineTab.findLine` with the table, a number
from `names`, the value of `one` and `dol` converted to a natural number. The proofs concern
the table and the search. They do not cover changes to `names`, the choice of arguments by
commands or the jump to a mark.
-/
namespace ViSpec
open Vi

/-- PRIMARY SPEC
With an entry for every line and exactly one line carrying a mark's number, the table search finds
that line at its new number after a swap of adjacent runs of lines, even empty ones, or an insertion
anywhere among the lines or just after them. Insertion needs a spare entry beyond the last line and
a new stored value distinct from the mark's number. Comparisons ignore the `:g` flag.

When the editor's routines swap two neighbouring runs of lines in its table of lines (its list of
where each line's text is kept), or insert a line there, its search routine still finds a mark (a
bookmark) on the line it was on, at that line's new number. This holds for runs anywhere from line
1 through the last (either may be empty) and for a new line anywhere from line 1 to one past the
last, if every line has an entry and exactly one line's entry equals the mark's number, ignoring
the flag the `:g` command sets on lines. An insertion also needs an entry after the last line that
can be dropped, and the entry stored for the new line must differ from the mark's number, again
ignoring that flag.

Not covered: which commands call these routines and with which positions, whether the conditions
always hold when a command runs, changes to the marks' numbers, or whether Delete, Undo, Move or
a jump to a mark works as a whole.

In both parts `p` is the only line in `1 ..= dol` whose entry rounded down to an even number
equals `v`.

1. For `1 ≤ lo ≤ mid ≤ hi ≤ dol + 1` and `dol < a.size`, the search through `dol` after
   `rotate` returns `p + (hi - mid)` in the first run, `p - (mid - lo)` in the second
   and `p` outside both.
2. For `1 ≤ rdot ≤ dol + 1` and `dol < top < t.size`, open a slot at `rdot` through `top`
   and store `w` at `rdot`. If `w % 2^32` rounded down to an even number differs from `v`,
   the search through `dol + 1` returns `p` when `p < rdot` and `p + 1` otherwise.
-/
def table_marks_follow_moved_and_inserted_lines : Prop :=
  (∀ (a : LineTab) {lo mid hi dol v p : Nat} (_h0 : 1 ≤ lo) (_h1 : lo ≤ mid)
     (_h2 : mid ≤ hi) (_h3 : hi ≤ dol + 1) (_h4 : dol < a.size) (_hp1 : 1 ≤ p) (_hp2 : p ≤ dol)
     (_hpv : a.getD p 0 - a.getD p 0 % 2 = v)
     (_huniq : ∀ j, 1 ≤ j → j ≤ dol → a.getD j 0 - a.getD j 0 % 2 = v → j = p),
     (a.rotate lo mid hi).findLine v 1 dol =
       some (if p < lo ∨ hi ≤ p then p else if p < mid then p + (hi - mid) else p - (mid - lo))) ∧
  (∀ (t : LineTab) {rdot top dol v p w : Nat} (_h0 : 1 ≤ rdot)
     (_h1 : rdot ≤ dol + 1) (_h2 : dol < top) (_h3 : top < t.size) (_hp1 : 1 ≤ p) (_hp2 : p ≤ dol)
     (_hpv : t.getD p 0 - t.getD p 0 % 2 = v)
     (_huniq : ∀ j, 1 ≤ j → j ≤ dol → t.getD j 0 - t.getD j 0 % 2 = v → j = p)
     (_hw : w % 2 ^ 32 - w % 2 ^ 32 % 2 ≠ v),
     ((t.openSlot rdot top).setIfInBounds rdot w).findLine v 1 (dol + 1) =
       some (if p < rdot then p else p + 1))

/-- PRIMARY SPEC
In a table covering every line, move a nonempty run of lines behind the other lines and search the
rest for a mark (a bookmark), ignoring the `:g` flag. If the first match was outside the run, the
search finds that line at its new number. If the only match was inside, it finds none.

The editor's swap routine can move one or more consecutive lines, anywhere from line 1 through the
last, behind all later ones in its table of lines (its list of where each line's text is kept),
which must have an entry for every line; this is how Delete sets lines aside when saving for Undo is
on (read in the code, not proved here). If its search routine then leaves out the moved lines, it
finds a mark (a bookmark) at the same line number if the first line carrying it was before the moved
lines, at that number minus the number of moved lines if it was after them, and nowhere if the only
line carrying it was moved. A line carries the mark if its entry equals the mark's number, ignoring
the flag the `:g` command sets on lines.

Not covered: which commands call these routines and with which positions, whether the conditions
always hold when a command runs, changes to the marks' numbers, or whether Delete, Undo, Move or
a jump to a mark works as a whole.

For `1 ≤ a1 ≤ a2 ≤ dol < a.size`, swap lines `a1 ..= a2` with the lines after them through
`dol`. Search from line 1 through `dol - (a2 + 1 - a1)` in the result.

1. If the original search through `dol` found `p` outside the run, the new search returns
   `p` before the run and `p - (a2 + 1 - a1)` after it.
2. If `p` in the run was the only line in `1 ..= dol` whose entry rounded down to an even
   number equalled `v`, the new search returns `none`.
-/
def table_marks_after_delete : Prop :=
  (∀ (a : LineTab) {a1 a2 dol v p : Nat} (_h0 : 1 ≤ a1) (_h1 : a1 ≤ a2)
     (_h2 : a2 ≤ dol) (_h3 : dol < a.size) (_hr : a.findLine v 1 dol = some p)
     (_hp : p < a1 ∨ a2 < p),
     (a.rotate a1 (a2 + 1) (dol + 1)).findLine v 1 (dol - (a2 + 1 - a1)) =
       some (if p < a1 then p else p - (a2 + 1 - a1))) ∧
  (∀ (a : LineTab) {a1 a2 dol v p : Nat} (_h0 : 1 ≤ a1) (_h1 : a1 ≤ a2)
     (_h2 : a2 ≤ dol) (_h3 : dol < a.size) (_hp1 : a1 ≤ p) (_hp2 : p ≤ a2)
     (_hpv : a.getD p 0 - a.getD p 0 % 2 = v)
     (_huniq : ∀ j, 1 ≤ j → j ≤ dol → a.getD j 0 - a.getD j 0 % 2 = v → j = p),
     (a.rotate a1 (a2 + 1) (dol + 1)).findLine v 1 (dol - (a2 + 1 - a1)) = none)

end ViSpec
