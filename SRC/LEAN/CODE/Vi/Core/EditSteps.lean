import CODE.Vi.Core.LineTab

/-!
The line-table steps of `delete` with undo saving and of `undo` for a non-move.
Positions stay signed until a table access or a store to `dot`. The commands
check for faults before passing the table to a step that moves entries.
-/
namespace Vi.EditSteps

/-- ex_cmdsub.c:201-205. Put the deleted lines after the remaining lines.
When the range ends at the last line they are already there. -/
@[inline] def deleteTable (t : LineTab) (a1 a2 dol : Int) : LineTab :=
  if a2 != dol then t.rotate a1.toNat (a2 + 1).toNat (dol + 1).toNat else t

/-- ex_cmdsub.c:206. Last line after deleting the inclusive range. -/
@[inline] def deleteDol (dol a1 a2 : Int) : Int := dol - (a2 + 1 - a1)

/-- ex_cmdsub.c:207. The saved lines go back after this position. -/
@[inline] def deleteUnddel (a1 : Int) : Int := a1 - 1

/-- ex_cmdsub.c:208-210. Current line given the new last line. -/
@[inline] def deleteDot (a1 newdol : Int) : Nat :=
  if a1 > newdol then newdol.toNat else a1.toNat

/-- ex_cmdsub.c:1135-1140. Move the added lines just before the saved lines. -/
@[inline] def undoAddedTable (t : LineTab) (dol undap1 undap2 : Int) : LineTab :=
  if undap2 - undap1 > 0 && undap2 != dol + 1 then
    t.rotate undap1.toNat undap2.toNat (dol + 1).toNat
  else t

/-- ex_cmdsub.c:1145-1146. The command reads the target only for a nonempty
range of added lines. -/
@[inline] def undoAddedUnddel (unddel undap1 undap2 : Int) : Int :=
  let i := undap2 - undap1
  if i > 0 ∧ unddel ≥ undap1 then unddel - i else unddel

structure AddedPos where
  newdol : Int
  dot : Int

/-- ex_cmdsub.c:1112, 1135, 1147-1152. Keep the running last line separate
from `dol`, which still locates the saved lines in the table. -/
@[inline] def undoAddedPos (dol dot undap1 undap2 : Int) : AddedPos :=
  let i := undap2 - undap1
  if i > 0 then ⟨dol - i, undap1 - 1⟩ else ⟨dol, dot⟩

/-- ex_cmdsub.c:1162-1168. Put the saved lines back after `unddel`. -/
@[inline] def undoSavedTable (t : LineTab) (dol unddol unddel : Int) : LineTab :=
  let jp := unddel + 1
  if unddol - dol > 0 && jp != dol + 1 then
    t.rotate jp.toNat (dol + 1).toNat (unddol + 1).toNat
  else t

/-- ex_cmdsub.c:1173-1174. Shift the start of the added lines if the
restored lines precede it. -/
@[inline] def undoSavedUndap1 (undap1 dol unddol unddel : Int) : Int :=
  let i := unddol - dol
  if i > 0 ∧ undap1 ≥ unddel + 1 then undap1 + i else undap1

structure SavedPos where
  newdol : Int
  dot : Int
  unddel : Int
  undap1 : Int
  undap2 : Int

/-- ex_cmdsub.c:1162-1163, 1178-1187. The first restored line becomes current.
Use `undap1` after its possible shift. The range for the next undo uses the
signed difference even when no lines were restored. -/
@[inline] def undoSavedPos (pos : AddedPos) (dol unddol unddel undap1 : Int) : SavedPos :=
  let jp := unddel + 1
  let i := unddol - dol
  { newdol := if i > 0 then pos.newdol + i else pos.newdol
    dot := if i > 0 then jp else pos.dot
    unddel := undap1 - 1
    undap1 := jp
    undap2 := jp + i }

end Vi.EditSteps
