import PROOF.ViProofs.Lemmas.Bytes
import SPEC.ViSpec.Definitions.OriginalRoutines

namespace Vi

/-- At the end of the array the implicit zero serves as the terminator. -/
theorem readTerminated (r : ByteArray) (n z j : Nat) :
    cget (if n != 0 && z < n && z < r.size then r.set! z 0 else r) j =
      if j = z ∧ z < n then 0 else cget r j := by
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  split
  · rw [cget_set!]
    split <;> split <;> first | rfl | omega
  · split
    · exact cget_of_ge (by omega)
    · rfl

theorem readJoin (img src : ByteArray) (n j d k : Nat)
    (hd : d = min (cstrlenFrom img 0) n)
    (hk : k = min (cstrlenFrom src 0) (n - d - 1)) :
    cget (lcatRaw img src n) j =
      if j = d + k ∧ d + k < n then 0
      else if d ≤ j ∧ j < d + k then cget src (j - d) else cget img j := by
  have hcopy : (if min (cstrlenFrom src 0) (n - d) < n - d then
      min (cstrlenFrom src 0) (n - d) else n - d - 1) = k := by split <;> omega
  have hs := cstrlenFrom_le_size src 0 (Nat.zero_le _)
  have hp := size_padZero img (d + k)
  simp only [lcatRaw, ← hd, hcopy]
  rw [readTerminated, cget_copySlice (by omega) (by omega), Nat.zero_add, cget_padZero]

theorem cstr_lcatRaw (img src : ByteArray) (n : Nat) (h : cstrlenFrom img 0 < n) :
    cstr (lcatRaw img src n) = cstr img ++ (cstr src).extract 0 (n - 1 - cstrlenFrom img 0) := by
  let d := cstrlenFrom img 0
  let k := min (cstrlenFrom src 0) (n - 1 - d)
  have hr := fun j => readJoin img src n j d k (by omega) (by omega)
  have hl : cstrlenFrom (lcatRaw img src n) 0 = d + k := by
    apply cstrlenFrom_eq
    · intro j hj
      rw [Nat.zero_add, hr, ite_eq_right (by omega)]
      split
      · simpa only [Nat.zero_add] using (cstrlenFrom_spec src 0).1 (j - d) (by omega)
      · simpa only [Nat.zero_add] using (cstrlenFrom_spec img 0).1 j (by omega)
    · rw [Nat.zero_add, hr, ite_eq_left (by omega)]
  have hi : (cstr img).size = d := cstrFrom_size img 0 (Nat.zero_le _)
  have hs : (cstr src).size = cstrlenFrom src 0 := cstrFrom_size src 0 (Nat.zero_le _)
  apply ByteArray.ext_cget
  · rw [ByteArray.size_append, ByteArray.size_extract, hi, hs, cstr,
        cstrFrom_size _ _ (Nat.zero_le _), hl]
    omega
  · intro j hj
    rw [cstr, cstrFrom_size _ _ (Nat.zero_le _), hl] at hj
    rw [cstr, cget_cstrFrom (by omega), Nat.zero_add, hr, ite_eq_right (by omega), cget_append, hi]
    by_cases hjd : j < d
    · rw [ite_eq_right (by omega), ite_eq_left hjd, cstr, cget_cstrFrom hjd, Nat.zero_add]
    · have he : j - d < ((cstr src).extract 0 (n - 1 - d)).size := by
        rw [ByteArray.size_extract, hs]
        omega
      have hb : j - d < (cstr src).size := by omega
      rw [ite_eq_left (by omega), ite_eq_right hjd, cget_of_lt he, ByteArray.getElem_extract]
      simp only [Nat.zero_add]
      rw [← cget_of_lt hb, cstr, cget_cstrFrom (by omega), Nat.zero_add]

theorem cget_lcatRaw_ge (img src : ByteArray) (n j : Nat) (h : n ≤ j) :
    cget (lcatRaw img src n) j = cget img j := by
  rw [readJoin img src n j _ _ rfl rfl, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem lcatRawOriginal_empty (img src : ByteArray) (n : Nat) (h : cstrlenFrom img 0 = 0) :
    ViSpec.lcatRawOriginal img src n = lcatRaw img src n := by
  simp only [ViSpec.lcatRawOriginal, lcatRaw, h, Nat.zero_min, Nat.zero_add]

end Vi
