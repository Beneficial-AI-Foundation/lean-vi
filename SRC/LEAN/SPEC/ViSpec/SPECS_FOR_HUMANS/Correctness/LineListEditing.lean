import CODE.Vi.Core.LineTab
import CODE.Vi.Core.EditSteps
/-!
# Line list editing

The editor's table of lines (its list of where each line's text is kept) is a `Vi.LineTab`
held in `fendcore`. These specs describe routines the editor runs on that table. Positions
start at 0. When a spec speaks of lines, their entries occupy positions 1 through `dol`.
The table can have more entries after them.

Read in the code (`ExCmdsub.lean` and `ExSubr.lean`), `append` opens a place at `rdot` with
`LineTab.openSlot` and calls `putmark rdot`. Its helper `putmk1` writes the number with
`setIfInBounds`. The specs cover the table operations with the arguments shown below.
They do not establish which calls a command makes or what the command does as a whole.
-/
namespace ViSpec
open Vi

/-- PRIMARY SPEC
Moving one or more consecutive lines behind all later lines and then back, both times with the
editor's routine that swaps two neighbouring runs of entries, restores the editor's table of lines
(its list of where each line's text is kept) exactly. This holds for any such lines from line 1
through the last, if every line has an entry. If the editor's search routine found a mark (a
bookmark) before, it finds it at the same line number afterwards. It looks from line 1 through the
last for the first entry equal to the mark's number, ignoring the flag the `:g` command sets on
lines.

Not covered: which commands call these routines and with which positions, whether the conditions
always hold when a command runs, or whether Delete, Undo, Move or a jump to a mark works as a whole.

For `1 ≤ a1 ≤ a2 ≤ dol < a.size`, swap lines `a1 ..= a2` with the lines after them through
`dol`, then swap the two runs back at their new boundary `dol - (a2 + 1 - a1) + 1`.

1. The resulting table equals `a`, byte for byte.
2. If `findLine v 1 dol` returned `some p` on `a`, it returns `some p` on the result.
-/
def table_undo_of_delete_restores_lines_and_marks : Prop :=
  (∀ (a : LineTab) {a1 a2 dol : Nat} (_h0 : 1 ≤ a1) (_h1 : a1 ≤ a2) (_h2 : a2 ≤ dol)
     (_h3 : dol < a.size),
     (a.rotate a1 (a2 + 1) (dol + 1)).rotate a1 (dol - (a2 + 1 - a1) + 1) (dol + 1) = a) ∧
  (∀ (a : LineTab) {a1 a2 dol v p : Nat} (_h0 : 1 ≤ a1) (_h1 : a1 ≤ a2)
     (_h2 : a2 ≤ dol) (_h3 : dol < a.size) (_hr : a.findLine v 1 dol = some p),
     ((a.rotate a1 (a2 + 1) (dol + 1)).rotate a1 (dol - (a2 + 1 - a1) + 1) (dol + 1)).findLine
       v 1 dol = some p)

/-- PRIMARY SPEC
Opening a place in the editor's table of lines (its list of where each line's text is kept),
writing any whole number from 0 upwards there and then copying the later entries back by one place,
each with the editor's routine for it, leaves the table's size and every entry before a chosen end
position as they were. The opening moves the entries from there to just before the end position one
place later; both positions must be in the table, with the opening at or before the end position.

Not covered: entries at or after the end position, which commands call these routines and with
which positions, whether the conditions always hold when a command runs, or whether Delete,
Undo, Move or a jump to a mark works as a whole.

For `rdot ≤ top < t.size`, apply `openSlot`, store `v` (kept modulo 2^32) at `rdot` and apply
`copyDown` from `rdot + 1` to `rdot` with stop `top + 1`. The size and all entries at `i < top`
are restored.
When `rdot = top`, `copyDown` still copies once, into `top` itself.
-/
def table_insert_then_delete_restores : Prop :=
  ∀ (t : LineTab) {rdot top : Nat} (_h1 : rdot ≤ top) (_h2 : top < t.size) (v : Nat),
    let t' := (t.openSlot rdot top).setIfInBounds rdot v
    let t'' := t'.copyDown rdot (rdot + 1) (top + 1)
    t''.size = t.size ∧ ∀ i < top, t''.getD i 0 = t.getD i 0

/-- PRIMARY SPEC
The editor's routine that swaps two neighbouring runs of entries in its table of lines (its list of
where each line's text is kept) keeps the order within each run, every other entry and the size of
the table. The positions, counted from 0, at which the first run starts, the second run starts and
the first entry after both runs stands must be in this order, with the last of them at most the
number of entries; they may be equal, so either run or both may be empty.

Not covered: which commands call this routine and with which positions, whether the conditions
always hold when a command runs, or whether Delete, Undo, Move or a jump to a mark works as a whole.

For `lo ≤ mid ≤ hi ≤ a.size`, `rotate` preserves the size and leaves positions outside
`lo ..< hi` unchanged. Starting at `lo`, the result takes `hi - mid` entries from `mid`
and then `mid - lo` entries from `lo`. Reads past the table's end give 0.
-/
def table_block_swap : Prop :=
  ∀ (a : LineTab) {lo mid hi : Nat} (_h1 : lo ≤ mid) (_h2 : mid ≤ hi) (_h3 : hi ≤ a.size),
    let b := a.rotate lo mid hi
    b.size = a.size ∧ ∀ i, b.getD i 0 =
      if i < lo ∨ hi ≤ i then a.getD i 0
      else if i < lo + (hi - mid) then a.getD (i - lo + mid) 0
      else a.getD (i - (hi - mid)) 0

/-- PRIMARY SPEC
The editor's routine that opens a place in its table of lines (its list of where each line's text
is kept) puts 0 there, moves the entries from there to just before a chosen end position one place
later, drops the old entry at the end position and keeps all other entries and the size of the
table. Both positions must be in the table, with the opening at or before the end position.

Not covered: whether the dropped entry is spare, which commands call this routine and with
which positions, whether the conditions always hold when a command runs, or whether Delete,
Undo, Move or a jump to a mark works as a whole.

For `rdot ≤ top < t.size`, `openSlot` preserves the size, sets entry `rdot` to 0 and puts
the old entry `i - 1` at each `rdot < i ≤ top`. All other positions are unchanged, including
reads past the table's end, which give 0.
-/
def table_open_slot : Prop :=
  ∀ (t : LineTab) {rdot top : Nat} (_h1 : rdot ≤ top) (_h2 : top < t.size),
    let b := t.openSlot rdot top
    b.size = t.size ∧ ∀ i, b.getD i 0 =
      if i < rdot ∨ top < i then t.getD i 0
      else if i = rdot then 0 else t.getD (i - 1) 0

open Vi.EditSteps

/-- PRIMARY SPEC
The steps with which the editor's Delete changes its table of lines (its list of where each line's
text is kept) remove exactly the chosen lines: the lines before and after them stay, in order, and
the last line number goes down by the number of lines removed. The entries of the removed lines
then stand directly behind the remaining lines, in their order, and the table keeps its size and
all other entries. This holds for one or more consecutive lines anywhere from line 1 through the
last, with an entry for every line, when saving for Undo is on; the table is the one left after the
lines saved for an earlier Undo were cleared.

Not covered: clearing the previous save (`squish`), a global command or macro in which undo
saving is off, which positions the editor supplies, or the Delete command as a whole.
Read in the code, `squish` can overwrite entries after `dol`. The input table is the one
left by `squish`.

For `1 ≤ a1 ≤ a2 ≤ dol < t.size`, let `n = a2 + 1 - a1`. In the undo-saving branch
(`FIXUNDO`), `deleteDol` gives `dol - n`. In `deleteTable`, positions `a1` through that new
last line take their entries from `n` places later. The next `n` positions take the original
entries from `a1` through `a2`. Positions before `a1` and after `dol` are unchanged, including
reads past the end, which give 0.
-/
def delete_steps_remove_exactly_the_lines : Prop :=
  ∀ (t : LineTab) {a1 a2 dol : Nat} (_h0 : 1 ≤ a1) (_h1 : a1 ≤ a2) (_h2 : a2 ≤ dol)
    (_h3 : dol < t.size),
    let n := a2 + 1 - a1
    let last := deleteDol dol a1 a2
    let b := deleteTable t a1 a2 dol
    last = ((dol - n : Nat) : Int) ∧ b.size = t.size ∧ ∀ i, b.getD i 0 =
      if i < a1 ∨ dol < i then t.getD i 0
      else if i ≤ last.toNat then t.getD (i + n) 0
      else t.getD (a1 + (i - (last.toNat + 1))) 0

/-- PRIMARY SPEC
The steps with which the editor's Undo changes its table of lines (its list of where each line's
text is kept), taken after the steps of Delete, give back exactly the table and the last line
number from before, and make the first removed line the current line. This holds for one or more
consecutive lines anywhere from line 1 through the last, with an entry for every line, when saving
for Undo is on, no line was added, and the table and the positions Delete remembered are unchanged.
The table from before is the one left after the lines saved for an earlier Undo were cleared, and
the command's final check of the current line is not included.

Not covered: clearing the previous save (`squish`), a global command or macro in which undo
saving is off, the final range check, or either command as a whole. Read in the code, with
`FIXUNDO` on, `squish` sets `unddol` to the old `dol`, and `cmds_d` calls `appendnone` after
`delete` to set both ends of the added range to `addr1`. The proof assumes these inputs.

For `1 ≤ a1 ≤ a2 ≤ dol < t.size`, use the table, last line, remembered place and current
line from the Delete steps. Take `unddol = dol` (the old last line) and `undap1 = undap2 = a1`.
Apply the two non-move Undo steps for an ordinary change. Both locate the saved lines using
the last line after Delete. The result is `t` byte for byte, with `newdol = dol` and `dot = a1`.
-/
def undo_steps_after_delete_restore : Prop :=
  ∀ (t : LineTab) {a1 a2 dol : Nat} (_h0 : 1 ≤ a1) (_h1 : a1 ≤ a2) (_h2 : a2 ≤ dol)
    (_h3 : dol < t.size),
    let b := deleteTable t a1 a2 dol
    let last := deleteDol dol a1 a2
    let place := deleteUnddel a1
    let current := deleteDot a1 last
    let c := undoAddedTable b last a1 a1
    let target := undoAddedUnddel place a1 a1
    let added := undoAddedPos last current a1 a1
    let restored := undoSavedTable c last dol target
    let shifted := undoSavedUndap1 a1 last dol target
    let saved := undoSavedPos added last dol target shifted
    restored = t ∧ saved.newdol = dol ∧ saved.dot = a1

end ViSpec
