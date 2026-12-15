import CODE.Vi.Core.EditSteps
import PROOF.ViProofs.Lemmas.LineTab

namespace Vi.EditSteps

theorem deleteDol_eq {a1 a2 dol : Nat} (h0 : 1 ≤ a1) (h1 : a1 ≤ a2) (h2 : a2 ≤ dol) :
    deleteDol dol a1 a2 = ((dol - (a2 + 1 - a1) : Nat) : Int) := by
  unfold deleteDol
  omega

theorem delete_removes_range (t : LineTab) {a1 a2 dol : Nat}
    (h0 : 1 ≤ a1) (h1 : a1 ≤ a2) (h2 : a2 ≤ dol) (h3 : dol < t.size) :
    let n := a2 + 1 - a1
    let last := deleteDol dol a1 a2
    let b := deleteTable t a1 a2 dol
    last = ((dol - n : Nat) : Int) ∧ b.size = t.size ∧ ∀ i, b.getD i 0 =
      if i < a1 ∨ dol < i then t.getD i 0
      else if i ≤ last.toNat then t.getD (i + n) 0
      else t.getD (a1 + (i - (last.toNat + 1))) 0 := by
  dsimp only
  have hd := deleteDol_eq h0 h1 h2
  refine ⟨hd, ?_⟩
  rw [hd]
  simp [deleteTable, Int.natCast_inj]
  split
  · -- Deleting through the last line changes the boundary only.
    refine ⟨rfl, fun i => ?_⟩
    repeat' split
    all_goals first | rfl | omega | (congr 1; omega)
  · have hs := LineTab.block_swap t (Nat.le_succ_of_le h1) (Nat.succ_le_succ h2) h3
    refine ⟨hs.1, fun i => ?_⟩
    rw [hs.2]
    repeat' split
    all_goals first | rfl | omega | (congr 1; omega)

theorem undo_restores_delete (t : LineTab) {a1 a2 dol : Nat}
    (h0 : 1 ≤ a1) (h1 : a1 ≤ a2) (h2 : a2 ≤ dol) (h3 : dol < t.size) :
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
    restored = t ∧ saved.newdol = dol ∧ saved.dot = a1 := by
  dsimp only
  have hd := deleteDol_eq h0 h1 h2
  have hp : deleteDol dol a1 a2 < (dol : Int) := by omega
  -- Undo skips the swap exactly when Delete skipped it.
  have hskip : (a1 : Int) = deleteDol dol a1 a2 + 1 ↔ a2 = dol := by omega
  simp [undoAddedTable, undoAddedUnddel, undoAddedPos, undoSavedTable, undoSavedPos,
    deleteUnddel, hp, hskip, deleteTable, Int.natCast_inj]
  refine ⟨?_, by omega⟩
  split
  · rfl
  · rw [hd]
    simpa using LineTab.undo_of_delete_restores_table t h0 h1 h2 h3

end Vi.EditSteps
