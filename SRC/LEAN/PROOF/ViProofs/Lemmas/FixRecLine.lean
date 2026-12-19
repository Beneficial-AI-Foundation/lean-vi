import SPEC.ViSpec.SPECS_FOR_HUMANS.Correctness.FixesOfInheritedBugs
import PROOF.ViProofs.Lemmas.Bytes

namespace ViProofs.FixRecLine
open Vi ViSpec

theorem bytes_list (b : ByteArray) : b.toList = b.data.toList := by
  suffices ∀ i r, ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i by
    simpa [ByteArray.toList] using this 0 []
  intro i r
  induction i, r using ByteArray.toList.loop.induct b with
  | case1 i r h ih =>
    rw [ByteArray.toList.loop, ite_eq_left h, ih,
      List.drop_eq_getElem_cons (l := b.data.toList) (i := i) (by simpa using h)]
    simp [ByteArray.get!, h]
  | case2 i r h =>
    rw [ByteArray.toList.loop, ite_eq_right h, List.drop_eq_nil_of_le (by simpa using h), List.append_nil]

def chunk (b : ByteArray) (off n : Nat) :=
  (List.range n).map fun j => cget b (off + j)

theorem copy_chunk (b acc : ByteArray) (off n : Nat) (h : n ≤ cstrlenFrom b off) :
    (b.copySlice off acc acc.size n).data.toList = acc.data.toList ++ chunk b off n := by
  have hn : n ≤ b.size - off := by
    apply Nat.le_of_not_gt
    intro he
    exact (cstrlenFrom_spec b off).1 _ (by exact Nat.lt_of_lt_of_le he h)
      (cget_of_ge (by omega))
  rw [ByteArray.copySlice_eq_append, ByteArray.size_data, ByteArray.size_data, ByteArray.extract_add_left,
    ByteArray.toList_data_append, ByteArray.toList_data_append]
  simp [ByteArray.data_extract]
  apply List.ext_getElem
  · simp [chunk]; omega
  · intro i hi hj
    simp [chunk] at hj
    simp [chunk, cget_of_lt (show off + i < b.size by omega)]
    rfl

theorem model_step (f : Nat → ByteArray) (a n : Nat) :
    recoveryBytes f a (n+1) =
      chunk (f ((a >>> 10) &&& 0o77777)) (a &&& 0o1776) (2048 - (a &&& 0o1776)) ++
      recoveryBytes f ((a / 1024 + 1) * 1024) n := by
  unfold recoveryBytes
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  congr 1
  congr 1
  funext k
  have e : (if k = 0 then (a / 1024 + 1) * 1024 else
      ((a / 1024 + 1) * 1024 / 1024 + k) * 1024) = (a / 1024 + k.succ) * 1024 := by
    rw [Nat.mul_div_cancel _ (by decide)]
    split <;> omega
  simp only [Nat.succ_ne_zero, ↓reduceIte, e]

theorem scan_chunk (b : ByteArray) (off left : Nat) (rest : List UInt8) :
    (chunk b off left ++ rest).takeWhile (· ≠ 0) =
      chunk b off (min left (cstrlenFrom b off)) ++
        (if min left (cstrlenFrom b off) < left then [] else rest.takeWhile (· ≠ 0)) := by
  have good : ∀ n ≤ cstrlenFrom b off, ∀ x ∈ chunk b off n, decide (x ≠ 0) = true := by
    intro n hn x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact decide_eq_true ((cstrlenFrom_spec b off).1 j (Nat.lt_of_lt_of_le (List.mem_range.mp hj) hn))
  by_cases h : left ≤ cstrlenFrom b off
  · rw [Nat.min_eq_left h, ite_eq_right (Nat.lt_irrefl _), List.takeWhile_append_of_pos (good _ h)]
  · let m := cstrlenFrom b off
    obtain ⟨k, hk⟩ : ∃ k, left = m + (k+1) := ⟨left - m - 1, by unfold m; omega⟩
    rw [Nat.min_eq_right (by omega), ite_eq_left (by omega), hk]
    unfold chunk at good ⊢
    rw [List.range_add, List.map_append, List.append_assoc,
      List.takeWhile_append_of_pos (good m (Nat.le_refl _)), List.range_succ_eq_map]
    simp [m, (cstrlenFrom_spec b off).2]

theorem go_spec (f : Nat → ByteArray) (fuel a : Nat) (acc : ByteArray) :
    (recoverLine.go f fuel a acc).data.toList =
      acc.data.toList ++ (recoveryBytes f a fuel).takeWhile (· ≠ 0) := by
  induction fuel generalizing a acc with
  | zero => simp [recoverLine.go, recoveryBytes]
  | succ n ih =>
    rw [recoverLine.go, model_step, scan_chunk]
    split <;> simp only [ih, copy_chunk _ _ _ _ (Nat.min_le_right _ _), List.append_assoc,
      List.append_nil]

end ViProofs.FixRecLine
