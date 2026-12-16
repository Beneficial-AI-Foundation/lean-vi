import CODE.Vi.Core.LineTab
/-!
# Swap and back

The step from which `undo_steps_after_delete_restore` (Line list editing) is proved: the editor's
swap routine, used twice, puts its table of lines back.  The spec covers the two swaps on their own,
not which commands make them or with which positions.
-/
namespace ViSpec
open Vi

/-- SECONDARY SPEC
Moving one or more consecutive lines behind all later lines and then back, both times with the
editor's routine that swaps two neighbouring runs of entries, restores the editor's table of lines
(its list of where each line's text is kept) exactly, for any such lines from line 1 through the
last, if every line has an entry. If the editor's search routine found a mark (a bookmark) in lines
1 through the last before, it finds it at the same line number afterwards.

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

end ViSpec
