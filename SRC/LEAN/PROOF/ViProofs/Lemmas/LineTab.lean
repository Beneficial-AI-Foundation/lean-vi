/-
Laws of `Vi.LineTab` (CODE/Vi/Core/LineTab.lean): every operation commutes with
`LineTab.toArray` and the `Array Nat` specification of `SPEC.ViSpec.Definitions.LineListModel`
(decision D-055 of the evidence repository).  Values are stored modulo 2^32, so a store of `v` shows
up as `v % 2 ^ 32`; reads of table entries are already below 2^32
(`getD_lt`).  `push`/`pushZeros` need whole entries (`t.data.size % 4 = 0`,
which every operation keeps).  The last section proves the editing and mark
specs directly on the packed table under the bounds of each spec.
-/
import CODE.Vi.Core.LineTab
import SPEC.ViSpec.Definitions.LineListModel
import SPEC.ViSpec.Definitions.LineTabView
import PROOF.ViProofs.Lemmas.LineTable
import PROOF.ViProofs.Lemmas.TempFile
import SPEC.ViSpec.Definitions.ReachableTable

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Vi.LineTab
open Vi.TempFile

theorem size_empty : LineTab.empty.size = 0 := rfl

/-! ### Bytes and entries -/

theorem or_shl_eq_add {a b i : Nat} (h : a < 2 ^ i) : a ||| b <<< i = b <<< i + a := by
  rw [Nat.or_comm, Nat.shiftLeft_add_eq_or_of_lt h]

theorem or4 (b0 b1 b2 b3 : UInt8) :
    (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)).toNat =
      b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32]
  simp only [UInt32.reduceToNat, Nat.reduceMod]
  generalize b0.toNat = x0 at *
  generalize b1.toNat = x1 at *
  generalize b2.toNat = x2 at *
  generalize b3.toNat = x3 at *
  have e1 : x1 <<< 8 % 4294967296 = x1 <<< 8 := by rw [Nat.shiftLeft_eq]; apply Nat.mod_eq_of_lt; omega
  have e2 : x2 <<< 16 % 4294967296 = x2 <<< 16 := by rw [Nat.shiftLeft_eq]; apply Nat.mod_eq_of_lt; omega
  have e3 : x3 <<< 24 % 4294967296 = x3 <<< 24 := by rw [Nat.shiftLeft_eq]; apply Nat.mod_eq_of_lt; omega
  rw [e1, e2, e3]
  have s1 : x0 ||| x1 <<< 8 = x1 <<< 8 + x0 := or_shl_eq_add (by omega)
  rw [s1]
  have s2 : x1 <<< 8 + x0 ||| x2 <<< 16 = x2 <<< 16 + (x1 <<< 8 + x0) :=
    or_shl_eq_add (by rw [Nat.shiftLeft_eq]; omega)
  rw [s2]
  have s3 : x2 <<< 16 + (x1 <<< 8 + x0) ||| x3 <<< 24 = x3 <<< 24 + (x2 <<< 16 + (x1 <<< 8 + x0)) :=
    or_shl_eq_add (by rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; omega)
  rw [s3]
  simp only [Nat.shiftLeft_eq]
  omega

theorem rd_eq (d : ByteArray) (o : Nat) (h : o + 3 < d.size) : rd d o h = leGet d o 4 := by
  simp only [rd, or4, leGet, cget_of_lt (show o < d.size by omega), cget_of_lt (show o + 1 < d.size by omega),
    cget_of_lt (show o + 1 + 1 < d.size by omega), cget_of_lt h]
  simp only [Nat.mul_zero, Nat.add_zero]

theorem toUInt8_shr (v : Nat) (k : Nat) (hk : k < 4) :
    (v.toUInt32 >>> (8 * k).toUInt32).toUInt8 = UInt8.ofNat (v / 256 ^ k % 256) := by
  apply UInt8.toNat.inj
  simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, UInt8.toNat_ofNat', Nat.toUInt32_eq, UInt32.toNat_ofNat']
  have : (8 * k) % 2 ^ 32 % 32 = 8 * k := by omega
  rw [this, Nat.shiftRight_eq_div_pow]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with h | h | h | h <;> subst h <;> simp <;> omega

theorem wr_eq (d : ByteArray) (o v : Nat) : wr d o v = lePut d o 4 v := by
  have e0 : v.toUInt32.toUInt8 = UInt8.ofNat (v % 256) := by simpa using toUInt8_shr v 0 (by omega)
  have e1 : (v.toUInt32 >>> 8).toUInt8 = UInt8.ofNat (v / 256 % 256) := by simpa using toUInt8_shr v 1 (by omega)
  have e2 : (v.toUInt32 >>> 16).toUInt8 = UInt8.ofNat (v / 256 / 256 % 256) := by
    simpa [Nat.div_div_eq_div_mul] using toUInt8_shr v 2 (by omega)
  have e3 : (v.toUInt32 >>> 24).toUInt8 = UInt8.ofNat (v / 256 / 256 / 256 % 256) := by
    simpa [Nat.div_div_eq_div_mul] using toUInt8_shr v 3 (by omega)
  simp only [wr, lePut, e0, e1, e2, e3]

theorem size_wr (d : ByteArray) (o v : Nat) : (wr d o v).size = d.size := by
  rw [wr_eq, size_lePut]

theorem leGet4 (b : ByteArray) (o : Nat) :
    leGet b o 4 = (cget b o).toNat + 256 * ((cget b (o+1)).toNat + 256 * ((cget b (o+2)).toNat +
      256 * (cget b (o+3)).toNat)) := by
  simp [leGet]

theorem leGet_lt (b : ByteArray) (o n : Nat) : leGet b o n < 256 ^ n := by
  induction n generalizing o with
  | zero => simp [leGet]
  | succ n ih =>
    have := ih (o + 1); have := (cget b o).toNat_lt
    simp only [leGet, Nat.pow_succ]
    omega

theorem leGet_congr {b c : ByteArray} {o p : Nat} (h : ∀ k < 4, cget b (o + k) = cget c (p + k)) :
    leGet b o 4 = leGet c p 4 := by
  rw [leGet4, leGet4, ← h 1 (by omega), ← h 2 (by omega), ← h 3 (by omega)]
  have := h 0 (by omega); simp only [Nat.add_zero] at this; rw [this]

theorem rd_wr_self (d : ByteArray) (o v : Nat) (h : o + 3 < (wr d o v).size) :
    rd (wr d o v) o h = v % 2 ^ 32 := by
  rw [rd_eq, wr_eq, leGet_lePut _ _ _ _ (by rw [size_wr] at h; omega)]

theorem rd_wr_other (d : ByteArray) (o o' v : Nat) (ho : o' + 4 ≤ o ∨ o + 4 ≤ o')
    (h : o' + 3 < (wr d o v).size) (h' : o' + 3 < d.size) :
    rd (wr d o v) o' h = rd d o' h' := by
  rw [rd_eq, rd_eq, wr_eq]
  apply leGet_congr
  intro k hk
  rw [cget_lePut_outside _ _ _ _ _ (by omega)]

theorem lt_size_iff (t : LineTab) (i : Nat) : 4 * i + 3 < t.data.size ↔ i < t.size := by
  unfold size; omega

theorem getD_eq (t : LineTab) (i dflt : Nat) :
    t.getD i dflt = if i < t.size then leGet t.data (4 * i) 4 else dflt := by
  unfold getD
  by_cases h : 4 * i + 3 < t.data.size
  · rw [dif_pos h, if_pos ((lt_size_iff t i).1 h), rd_eq]
  · rw [dif_neg h, if_neg (fun h' => h ((lt_size_iff t i).2 h'))]

theorem getD_lt (t : LineTab) (i : Nat) : t.getD i 0 < 2 ^ 32 := by
  rw [getD_eq]; split
  · exact leGet_lt _ _ _
  · decide

@[simp] theorem size_toArray (t : LineTab) : t.toArray.size = t.size := by
  simp [toArray]

theorem getD_toArray (t : LineTab) (i d : Nat) : t.toArray.getD i d = t.getD i d := by
  simp only [toArray, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range]
  by_cases h : i < t.size
  · simp only [h, if_true, Option.map_some, Option.getD_some]
    rw [getD_eq, getD_eq, if_pos h, if_pos h]
  · simp only [h, if_false, Option.map_none, Option.getD_none]
    rw [getD_eq, if_neg h]

theorem toArray_lt (t : LineTab) : ∀ x ∈ t.toArray, x < 2 ^ 32 := by
  intro x hx
  simp only [toArray, Array.mem_map, Array.mem_range] at hx
  obtain ⟨i, -, rfl⟩ := hx
  exact getD_lt t i

/-- A table equals an array of the same size with the same entries. -/
theorem toArray_eq_of {t : LineTab} {a : Array Nat} (hs : t.size = a.size)
    (h : ∀ i < t.size, t.getD i 0 = a.getD i 0) : t.toArray = a :=
  LineTable.ext_getD (by simp [hs]) (fun i hi => by rw [getD_toArray]; exact h i (by simpa using hi))

theorem getD_wr (t : LineTab) {i : Nat} (hi : i < t.size) (v j : Nat) :
    (⟨wr t.data (4 * i) v⟩ : LineTab).getD j 0 = if j = i then v % 2 ^ 32 else t.getD j 0 := by
  have hs : (⟨wr t.data (4 * i) v⟩ : LineTab).size = t.size := by simp [size, size_wr]
  rw [getD_eq, getD_eq, hs]
  simp only [wr_eq]
  by_cases hj : j = i
  · subst hj; rw [if_pos hi, if_pos rfl, leGet_lePut _ _ _ _ (by have := (lt_size_iff t j).2 hi; omega)]
  · rw [if_neg hj]
    split
    · apply leGet_congr; intro k hk; rw [cget_lePut_outside _ _ _ _ _ (by omega)]
    · rfl

theorem set!_eq_setIfInBounds (t : LineTab) (i v : Nat) : t.set! i v = t.setIfInBounds i v := by
  unfold set! setIfInBounds
  split
  · rfl
  · congr 1
    exact ByteArray.ext_cget (by simp) (fun j _ => by rw [cget_set!, if_neg (by omega)])

theorem toArray_setIfInBounds (t : LineTab) (i v : Nat) :
    (t.setIfInBounds i v).toArray = t.toArray.setIfInBounds i (v % 2 ^ 32) := by
  unfold setIfInBounds
  by_cases h : 4 * i + 3 < t.data.size
  · rw [if_pos h]
    have hi := (lt_size_iff t i).1 h
    apply toArray_eq_of (by simp [size, size_wr])
    intro j _
    rw [getD_wr t hi, LineTable.getD_setIfInBounds, getD_toArray, size_toArray]
    by_cases hj : j = i
    · subst hj; simp [hi]
    · rw [if_neg hj, if_neg (by omega)]
  · rw [if_neg h, Array.setIfInBounds_eq_of_size_le (by simp; have := lt_size_iff t i; omega)]

theorem toArray_set! (t : LineTab) (i v : Nat) :
    (t.set! i v).toArray = t.toArray.set! i (v % 2 ^ 32) := by
  rw [set!_eq_setIfInBounds, toArray_setIfInBounds, Array.set!_eq_setIfInBounds]

theorem getD_modify_array (a : Array Nat) (i j : Nat) (g : Nat → Nat) :
    (a.modify i g).getD j 0 = if i = j ∧ i < a.size then g (a.getD i 0) else a.getD j 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases h1 : i = j
  · subst h1
    by_cases h2 : i < a.size
    · simp [Array.getElem?_eq_getElem h2, h2]
    · simp [Array.getElem?_eq_none (show a.size ≤ i by omega), h2]
  · simp [h1]

theorem toArray_modify (t : LineTab) (i : Nat) (f : Nat → Nat) :
    (t.modify i f).toArray = t.toArray.modify i (fun x => f x % 2 ^ 32) := by
  unfold modify
  by_cases h : 4 * i + 3 < t.data.size
  · rw [dif_pos h]
    have hi := (lt_size_iff t i).1 h
    apply toArray_eq_of (by simp [size, size_wr])
    intro j _
    rw [getD_wr t hi, getD_modify_array, getD_toArray, getD_toArray, size_toArray]
    have : rd t.data (4 * i) h = t.getD i 0 := by simp [getD, h]
    rw [this]
    by_cases hj : j = i
    · subst hj; simp [hi]
    · rw [if_neg hj, if_neg (by omega)]
  · rw [dif_neg h]
    apply LineTable.ext_getD (by simp)
    intro j _
    rw [getD_modify_array, size_toArray, if_neg (by have := lt_size_iff t i; omega)]

theorem get!_eq_getD (t : LineTab) (i : Nat) : t.get! i = t.getD i 0 := by
  unfold get! getD
  split
  · rfl
  · rfl

theorem get!_eq (t : LineTab) (i : Nat) : t.get! i = t.toArray.getD i 0 := by
  rw [get!_eq_getD, getD_toArray]

theorem cget_push (b : ByteArray) (x : UInt8) (j : Nat) :
    cget (b.push x) j = if j < b.size then cget b j else if j = b.size then x else 0 := by
  unfold cget
  simp only [ByteArray.size_push, ByteArray.getElem_eq_getElem_data, ByteArray.data_push]
  by_cases h1 : j < b.size
  · rw [dif_pos (by omega), if_pos h1, dif_pos h1, Array.getElem_push_lt]
  · rw [if_neg h1]
    by_cases h2 : j = b.size
    · subst h2; rw [dif_pos (by omega), if_pos rfl]; exact Array.getElem_push_eq
    · rw [dif_neg (by omega), if_neg h2]

/-- Well-formed table: whole entries only (every operation keeps this). -/
def WF (t : LineTab) : Prop := t.data.size % 4 = 0

theorem cget_push4 (d : ByteArray) (a b c e : UInt8) (j : Nat) :
    cget ((((d.push a).push b).push c).push e) j =
      if j < d.size then cget d j else if j = d.size then a else if j = d.size + 1 then b
      else if j = d.size + 2 then c else if j = d.size + 3 then e else 0 := by
  simp only [cget_push, ByteArray.size_push]
  repeat' split
  all_goals first | rfl | (exfalso; omega) | (subst_vars; omega)

theorem push_toNat (v : Nat) :
    (v.toUInt32.toUInt8).toNat + 256 * (((v.toUInt32 >>> 8).toUInt8).toNat + 256 * (((v.toUInt32 >>> 16).toUInt8).toNat
      + 256 * ((v.toUInt32 >>> 24).toUInt8).toNat)) = v % 2 ^ 32 := by
  have e0 : v.toUInt32.toUInt8 = UInt8.ofNat (v % 256) := by simpa using toUInt8_shr v 0 (by omega)
  have e1 : (v.toUInt32 >>> 8).toUInt8 = UInt8.ofNat (v / 256 % 256) := by simpa using toUInt8_shr v 1 (by omega)
  have e2 : (v.toUInt32 >>> 16).toUInt8 = UInt8.ofNat (v / 65536 % 256) := by
    simpa using toUInt8_shr v 2 (by omega)
  have e3 : (v.toUInt32 >>> 24).toUInt8 = UInt8.ofNat (v / 16777216 % 256) := by
    simpa using toUInt8_shr v 3 (by omega)
  rw [e0, e1, e2, e3]
  simp only [UInt8.toNat_ofNat', Nat.reducePow]
  omega

theorem getD_push (t : LineTab) (hw : t.data.size % 4 = 0) (v j : Nat) :
    (t.push v).getD j 0 = if j < t.size then t.getD j 0 else if j = t.size then v % 2 ^ 32 else 0 := by
  have hs : (t.push v).data.size = t.data.size + 4 := by simp [push, ByteArray.size_push]
  have hsz : (t.push v).size = t.size + 1 := by simp only [size, hs]; omega
  have hj : 4 * t.size = t.data.size := by unfold size; omega
  rw [getD_eq, getD_eq, hsz]
  by_cases h1 : j < t.size
  · rw [if_pos (by omega), if_pos h1, if_pos h1]
    apply leGet_congr; intro k hk
    have := (lt_size_iff t j).2 h1
    simp only [push, cget_push4, if_pos (show 4 * j + k < t.data.size by omega)]
  · rw [if_neg h1]
    by_cases h2 : j = t.size
    · subst h2
      rw [if_pos (by omega), if_pos rfl, leGet4]
      simp only [push, cget_push4, hj, Nat.lt_irrefl, if_false, if_true,
        show ¬ t.data.size + 1 < t.data.size by omega, show ¬ t.data.size + 2 < t.data.size by omega,
        show ¬ t.data.size + 3 < t.data.size by omega, show ¬ t.data.size + 1 = t.data.size by omega,
        show ¬ t.data.size + 2 = t.data.size by omega, show ¬ t.data.size + 3 = t.data.size by omega,
        show ¬ t.data.size + 2 = t.data.size + 1 by omega, show ¬ t.data.size + 3 = t.data.size + 1 by omega,
        show ¬ t.data.size + 3 = t.data.size + 2 by omega]
      exact push_toNat v
    · rw [if_neg (by omega), if_neg h2]

theorem getD_push_array (a : Array Nat) (x j : Nat) :
    (a.push x).getD j 0 = if j < a.size then a.getD j 0 else if j = a.size then x else 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  by_cases h1 : j < a.size
  · rw [if_neg (by omega), if_pos h1]
  · rw [if_neg h1]
    by_cases h2 : j = a.size
    · rw [if_pos h2, if_pos h2]; rfl
    · rw [if_neg h2, if_neg h2, Array.getElem?_eq_none (by omega)]; rfl

theorem toArray_push (t : LineTab) (hw : t.data.size % 4 = 0) (v : Nat) :
    (t.push v).toArray = t.toArray.push (v % 2 ^ 32) := by
  have hs : (t.push v).data.size = t.data.size + 4 := by simp [push, ByteArray.size_push]
  apply toArray_eq_of (by simp only [size, hs, Array.size_push, size_toArray]; omega)
  intro j _
  rw [getD_push t hw, getD_push_array, size_toArray, getD_toArray]

theorem cget_zeros (m i : Nat) : cget ⟨Array.replicate m 0⟩ i = 0 := by
  unfold cget; split
  · simp [ByteArray.getElem_eq_getElem_data]
  · rfl

theorem getD_pushZeros (t : LineTab) (hw : t.data.size % 4 = 0) (n j : Nat) :
    (t.pushZeros n).getD j 0 = if j < t.size then t.getD j 0 else 0 := by
  have hs : (t.pushZeros n).data.size = t.data.size + 4 * n := by
    rw [pushZeros, ByteArray.size_append]
    show _ + (Array.replicate (4 * n) (0 : UInt8)).size = _
    rw [Array.size_replicate]
  have hj : 4 * t.size = t.data.size := by unfold size; omega
  rw [getD_eq, getD_eq]
  by_cases h1 : j < t.size
  · rw [if_pos (by simp only [size, hs]; omega), if_pos h1, if_pos h1]
    apply leGet_congr; intro k hk
    simp only [pushZeros, cget_append, if_pos (show 4 * j + k < t.data.size by omega)]
  · rw [if_neg h1]
    split
    · rw [leGet4]
      simp only [pushZeros, cget_append, cget_zeros, if_neg (show ¬ 4 * j < t.data.size by omega),
        if_neg (show ¬ 4 * j + 1 < t.data.size by omega), if_neg (show ¬ 4 * j + 2 < t.data.size by omega),
        if_neg (show ¬ 4 * j + 3 < t.data.size by omega)]
      rfl
    · rfl

theorem toArray_pushZeros (t : LineTab) (hw : t.data.size % 4 = 0) (n : Nat) :
    (t.pushZeros n).toArray = t.toArray ++ Array.replicate n 0 := by
  have hs : (t.pushZeros n).data.size = t.data.size + 4 * n := by
    rw [pushZeros, ByteArray.size_append]
    show _ + (Array.replicate (4 * n) (0 : UInt8)).size = _
    rw [Array.size_replicate]
  apply toArray_eq_of (by simp only [size, hs, Array.size_append, Array.size_replicate, size_toArray]; omega)
  intro j _
  rw [getD_pushZeros t hw, LineTable.getD_append, size_toArray, getD_toArray]
  split
  · rfl
  · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split <;> rfl

theorem toArray_empty : LineTab.empty.toArray = #[] := by
  simp [toArray, size, empty, ByteArray.size_empty]

theorem toArray_single (v : Nat) : (single v).toArray = #[v % 2 ^ 32] := by
  rw [single, toArray_push _ rfl, toArray_empty]; rfl

/-! ### Block moves -/

theorem size_moveBlock (d : ByteArray) {to src n : Nat} (h1 : 4 * (src + n) ≤ d.size)
    (h2 : 4 * (to + n) ≤ d.size) : (moveBlock d to src n).size = d.size := by
  unfold moveBlock
  rw [size_copySlice (by simp [ByteArray.size_extract]; omega) (by omega)]

theorem cget_moveBlock (d : ByteArray) {to src n : Nat} (h1 : 4 * (src + n) ≤ d.size)
    (h2 : 4 * (to + n) ≤ d.size) (j : Nat) :
    cget (moveBlock d to src n) j =
      if 4 * to ≤ j ∧ j < 4 * to + 4 * n then cget d (4 * src + (j - 4 * to)) else cget d j := by
  unfold moveBlock
  rw [cget_copySlice (by simp [ByteArray.size_extract]; omega) (by omega)]
  split
  · rw [cget_extract h1, if_pos (by omega), Nat.zero_add]
  · rfl

theorem getD_moveBlock (t : LineTab) {to src n : Nat} (h1 : 4 * (src + n) ≤ t.data.size)
    (h2 : 4 * (to + n) ≤ t.data.size) (i : Nat) :
    (⟨moveBlock t.data to src n⟩ : LineTab).getD i 0 =
      if to ≤ i ∧ i < to + n then t.getD (src + (i - to)) 0 else t.getD i 0 := by
  have hs : (⟨moveBlock t.data to src n⟩ : LineTab).size = t.size := by
    simp only [size, size_moveBlock t.data h1 h2]
  have ht : 4 * t.size + 3 ≥ t.data.size := by unfold size; omega
  rw [getD_eq, getD_eq, hs]
  by_cases hb : to ≤ i ∧ i < to + n
  · rw [if_pos hb, if_pos (by omega), if_pos (by omega)]
    apply leGet_congr; intro k hk
    rw [cget_moveBlock t.data h1 h2, if_pos (by omega)]
    congr 1; omega
  · rw [if_neg hb, getD_eq t i]
    split
    · apply leGet_congr; intro k hk
      rw [cget_moveBlock t.data h1 h2, if_neg (by omega)]
    · rfl

theorem size_mkMoveBlock (t : LineTab) {to src n : Nat} (h1 : 4 * (src + n) ≤ t.data.size)
    (h2 : 4 * (to + n) ≤ t.data.size) : (⟨moveBlock t.data to src n⟩ : LineTab).size = t.size := by
  simp only [size, size_moveBlock t.data h1 h2]

/-! ### Loops of the specification -/

@[simp] theorem getD_mod (t : LineTab) (i : Nat) : t.getD i 0 % 2 ^ 32 = t.getD i 0 :=
  Nat.mod_eq_of_lt (getD_lt t i)

theorem toArray_reverseRange (a : LineTab) (lo hi : Nat) :
    (reverseRange a lo hi).toArray = LineTable.reverseRange a.toArray lo hi := by
  induction a, lo, hi using reverseRange.induct with
  | case1 a lo hi h t ih =>
    rw [reverseRange, if_pos h, LineTable.reverseRange, if_pos h]
    dsimp only
    rw [ih, toArray_setIfInBounds, toArray_setIfInBounds, getD_mod, getD_mod, getD_toArray, getD_toArray]
  | case2 a lo hi h =>
    rw [reverseRange, if_neg h, LineTable.reverseRange, if_neg h]

theorem size_reverseRange (a : LineTab) (lo hi : Nat) : (reverseRange a lo hi).size = a.size := by
  rw [← size_toArray, toArray_reverseRange, LineTable.size_reverseRange, size_toArray]

theorem toArray_rotate (a : LineTab) (lo mid hi : Nat) :
    (rotate a lo mid hi).toArray = LineTable.rotate a.toArray lo mid hi := by
  unfold rotate
  split
  · rename_i hc
    obtain ⟨h1, h2, h3⟩ := hc
    have hm1 : 4 * (mid + (hi - mid)) ≤ a.data.size := by omega
    have hm2 : 4 * (lo + (hi - mid)) ≤ a.data.size := by omega
    have hmb := size_moveBlock a.data hm1 hm2
    have hx : 0 + 4 * (mid - lo) ≤ (a.data.extract (4 * lo) (4 * mid)).size := by
      simp [ByteArray.size_extract]; omega
    have hy : 4 * (lo + (hi - mid)) + 4 * (mid - lo) ≤ (moveBlock a.data lo mid (hi - mid)).size := by
      rw [hmb]; omega
    have hsz : (⟨(a.data.extract (4 * lo) (4 * mid)).copySlice 0 (moveBlock a.data lo mid (hi - mid))
        (4 * (lo + (hi - mid))) (4 * (mid - lo))⟩ : LineTab).size = a.size := by
      simp only [size, size_copySlice hx hy, hmb]
    have hhi : hi ≤ a.size := by unfold size; omega
    apply toArray_eq_of (by rw [hsz, LineTable.size_rotate, size_toArray])
    intro i hi'
    rw [hsz] at hi'
    rw [LineTable.getD_rotate _ h1 h2 (by simpa using hhi), getD_toArray, getD_toArray, getD_toArray,
      getD_eq, hsz, if_pos hi']
    by_cases hb : lo + (hi - mid) ≤ i ∧ i < hi
    · rw [if_pos ⟨by omega, hb.2⟩, if_neg (by omega), getD_eq, if_pos (by omega)]
      apply leGet_congr; intro k hk
      rw [cget_copySlice hx hy, if_pos (by omega), cget_extract (by omega), if_pos (by omega)]
      congr 1; omega
    · have e : leGet (ByteArray.copySlice (a.data.extract (4 * lo) (4 * mid)) 0
          (moveBlock a.data lo mid (hi - mid)) (4 * (lo + (hi - mid))) (4 * (mid - lo))) (4 * i) 4 =
          (⟨moveBlock a.data lo mid (hi - mid)⟩ : LineTab).getD i 0 := by
        rw [getD_eq, if_pos (by simp only [size, hmb]; exact hi')]
        apply leGet_congr; intro k hk
        rw [cget_copySlice hx hy, if_neg (by omega)]
      rw [e, getD_moveBlock a hm1 hm2]
      repeat' split
      all_goals first | rfl | (exfalso; omega) | (congr 1; omega)
  · rw [toArray_reverseRange, toArray_reverseRange, toArray_reverseRange]; rfl

theorem toArray_shiftUpLoop (t : LineTab) (lo p : Nat) :
    (shiftUpLoop t lo p).toArray = LineTable.shiftUp t.toArray lo p := by
  induction t, p using shiftUpLoop.induct lo with
  | case1 t p h ih =>
    rw [shiftUpLoop, if_pos h, LineTable.shiftUp, if_pos h, ih, toArray_set!, getD_mod, getD_toArray]
  | case2 t p h =>
    rw [shiftUpLoop, if_neg h, LineTable.shiftUp, if_neg h]

theorem toArray_shiftUp (t : LineTab) (lo p : Nat) :
    (shiftUp t lo p).toArray = LineTable.shiftUp t.toArray lo p := by
  unfold shiftUp
  split
  · rename_i hc
    have hm1 : 4 * (lo + (p - lo)) ≤ t.data.size := by omega
    have hm2 : 4 * (lo + 1 + (p - lo)) ≤ t.data.size := by omega
    have hp : p < t.toArray.size := by rw [size_toArray]; exact (lt_size_iff t p).1 hc.2
    apply toArray_eq_of (by rw [size_mkMoveBlock t hm1 hm2, LineTable.size_shiftUp, size_toArray])
    intro i _
    rw [getD_moveBlock t hm1 hm2, LineTable.getD_shiftUp _ _ _ hp, getD_toArray, getD_toArray]
    repeat' split
    all_goals first | rfl | (exfalso; omega) | (congr 1; omega)
  · exact toArray_shiftUpLoop t lo p

theorem toArray_openSlot (t : LineTab) (rdot top : Nat) :
    (openSlot t rdot top).toArray = LineTable.openSlot t.toArray rdot top := by
  rw [openSlot, LineTable.openSlot, toArray_set!, toArray_shiftUp]

theorem toArray_copyDownLoop (t : LineTab) (p q stop : Nat) :
    (copyDownLoop t p q stop).toArray = LineTable.copyDown t.toArray p q stop := by
  induction t, p, q using copyDownLoop.induct stop with
  | case1 t p q t' h ih =>
    rw [copyDownLoop, LineTable.copyDown]
    rw [if_pos h, if_pos h, ih, toArray_set!, getD_mod, getD_toArray]
  | case2 t p q h =>
    rw [copyDownLoop, LineTable.copyDown]
    rw [if_neg h, if_neg h, toArray_set!, getD_mod, getD_toArray]

theorem toArray_copyDown (t : LineTab) (p q stop : Nat) :
    (copyDown t p q stop).toArray = LineTable.copyDown t.toArray p q stop := by
  unfold copyDown
  by_cases hn : q + 1 < stop
  · simp only [hn, if_true]
    split
    · rename_i hc
      obtain ⟨hpq, hs⟩ := hc
      have hm2 : 4 * (p + (stop - q)) ≤ t.data.size := by omega
      have hst : stop ≤ t.toArray.size := by rw [size_toArray]; unfold size; omega
      apply toArray_eq_of (by rw [size_mkMoveBlock t hs hm2, LineTable.size_copyDown, size_toArray])
      intro i _
      rw [getD_moveBlock t hs hm2, LineTable.getD_copyDown _ hpq (by omega) hst, getD_toArray, getD_toArray]
    · exact toArray_copyDownLoop t p q stop
  · simp only [hn, if_false]
    split
    · rename_i hc
      obtain ⟨hpq, hs⟩ := hc
      have hm2 : 4 * (p + 1) ≤ t.data.size := by omega
      rw [LineTable.copyDown]
      rw [if_neg hn]
      apply toArray_eq_of (by rw [size_mkMoveBlock t hs hm2, Array.set!_eq_setIfInBounds,
        Array.size_setIfInBounds, size_toArray])
      intro i _
      rw [getD_moveBlock t hs hm2, Array.set!_eq_setIfInBounds, LineTable.getD_setIfInBounds, getD_toArray,
        getD_toArray, size_toArray]
      have hq : q < t.size := by unfold size; omega
      repeat' split
      all_goals first | rfl | (exfalso; omega) | (congr 1; omega)
    · exact toArray_copyDownLoop t p q stop

/-! #### `copyAsc` / `copyDesc` -/

theorem size_copyAsc_spec (a : Array Nat) (to src n : Nat) : (LineTable.copyAsc a to src n).size = a.size := by
  simp only [LineTable.copyAsc]
  generalize List.range n = l
  induction l generalizing a with
  | nil => rfl
  | cons x l ihl => simp only [List.foldl_cons]; rw [ihl]; simp

/-- The specification's ascending copy without a harmful overlap. -/
theorem getD_copyAsc_spec (a : Array Nat) {to src n : Nat} (ho : to ≤ src ∨ src + n ≤ to)
    (hs : to + n ≤ a.size) (i : Nat) :
    (LineTable.copyAsc a to src n).getD i 0 =
      if to ≤ i ∧ i < to + n then a.getD (src + (i - to)) 0 else a.getD i 0 := by
  induction n generalizing i with
  | zero => simp only [LineTable.copyAsc, List.range_zero, List.foldl_nil]; rw [if_neg (by omega)]
  | succ n ih =>
    have e : LineTable.copyAsc a to src (n + 1) =
        (LineTable.copyAsc a to src n).setIfInBounds (to + n)
          ((LineTable.copyAsc a to src n).getD (src + n) 0) := by
      simp only [LineTable.copyAsc, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hsz := size_copyAsc_spec a to src n
    rw [e, LineTable.getD_setIfInBounds, ih (by omega) (by omega), ih (by omega) (by omega), hsz]
    repeat' split
    all_goals first | rfl | (exfalso; omega) | (congr 1; omega)

theorem toArray_copyAscLoop (a : LineTab) (to src n i : Nat) :
    (copyAscLoop a to src n i).toArray =
      (List.range' i (n - i)).foldl (fun a j => a.setIfInBounds (to + j) (a.getD (src + j) 0)) a.toArray := by
  induction a, i using copyAscLoop.induct to src n with
  | case1 a i h ih =>
    rw [copyAscLoop, if_pos h, ih, show n - i = (n - (i + 1)) + 1 by omega, List.range'_succ, List.foldl_cons,
      toArray_setIfInBounds, getD_mod, getD_toArray]
  | case2 a i h =>
    rw [copyAscLoop, if_neg h, show n - i = 0 by omega]; rfl

theorem toArray_copyAsc (a : LineTab) (to src n : Nat) :
    (copyAsc a to src n).toArray = LineTable.copyAsc a.toArray to src n := by
  unfold copyAsc
  split
  · rename_i hc
    obtain ⟨ho, h1, h2⟩ := hc
    have hs : to + n ≤ a.toArray.size := by rw [size_toArray]; unfold size; omega
    apply toArray_eq_of (by rw [size_mkMoveBlock a h1 h2, size_copyAsc_spec, size_toArray])
    intro i _
    rw [getD_moveBlock a h1 h2, getD_copyAsc_spec _ ho hs, getD_toArray, getD_toArray]
  · rw [toArray_copyAscLoop, LineTable.copyAsc, List.range_eq_range', Nat.sub_zero]

theorem size_copyDesc_spec (a : Array Nat) (to src n : Nat) : (LineTable.copyDesc a to src n).size = a.size := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [LineTable.copyDesc, ih]; simp

/-- The specification's descending copy without a harmful overlap. -/
theorem getD_copyDesc_spec (a : Array Nat) {to src n : Nat} (ho : src ≤ to ∨ to + n ≤ src)
    (hs : to + n ≤ a.size) (i : Nat) :
    (LineTable.copyDesc a to src n).getD i 0 =
      if to ≤ i ∧ i < to + n then a.getD (src + (i - to)) 0 else a.getD i 0 := by
  induction n generalizing a i with
  | zero => rw [LineTable.copyDesc, if_neg (by omega)]
  | succ n ih =>
    rw [LineTable.copyDesc, ih _ (by omega) (by simp; omega), LineTable.getD_setIfInBounds,
      LineTable.getD_setIfInBounds]
    repeat' split
    all_goals first | rfl | (exfalso; omega) | (congr 1; omega)

theorem toArray_copyDescLoop (a : LineTab) (to src n : Nat) :
    (copyDescLoop a to src n).toArray = LineTable.copyDesc a.toArray to src n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [copyDescLoop, LineTable.copyDesc, ih, toArray_setIfInBounds, getD_mod, getD_toArray]

theorem toArray_copyDesc (a : LineTab) (to src n : Nat) :
    (copyDesc a to src n).toArray = LineTable.copyDesc a.toArray to src n := by
  unfold copyDesc
  split
  · rename_i hc
    obtain ⟨ho, h1, h2⟩ := hc
    have hs : to + n ≤ a.toArray.size := by rw [size_toArray]; unfold size; omega
    apply toArray_eq_of (by rw [size_mkMoveBlock a h1 h2, size_copyDesc_spec, size_toArray])
    intro i _
    rw [getD_moveBlock a h1 h2, getD_copyDesc_spec _ ho hs, getD_toArray, getD_toArray]
  · exact toArray_copyDescLoop a to src n

/-! ### Pointer blocks (`synctmp`) -/

theorem getD_leBytes (n x k : Nat) (hk : k < n) :
    (leBytes n x).getD k 0 = UInt8.ofNat (x / 256 ^ k % 256) := by
  induction n generalizing x k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [leBytes]
    | succ k =>
      simp only [leBytes, List.getD_cons_succ]
      rw [ih _ _ (by omega), Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm (256 ^ k) 256]

theorem cget_ptrBytes_spec (ft : Array Nat) (a n j : Nat) (hj : j < 4 * n) :
    cget (TempFile.ptrBytes ft a n) j = UInt8.ofNat (ft.getD (a + j / 4) 0 / 256 ^ (j % 4) % 256) := by
  obtain ⟨rest, hr⟩ := drop_flatMap_range (f := fun i => leBytes 4 (ft.getD (a + i) 0)) (k := 4)
    (fun _ => leBytes_length 4 _) (show j / 4 < n by omega)
  unfold TempFile.ptrBytes
  rw [cget_mk, List.range'_eq_map_range, List.flatMap_map]
  have e : ((List.range n).flatMap fun i => leBytes 4 (ft.getD (a + i) 0)).getD j 0 =
      (((List.range n).flatMap fun i => leBytes 4 (ft.getD (a + i) 0)).drop (4 * (j / 4))).getD (j % 4) 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
    congr 2; omega
  simp only [Nat.add_comm a] at hr e ⊢
  rw [e, hr, ← getD_leBytes 4 _ _ (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp; omega)]

/-- Byte `k` of entry `i` is the `k`-th little-endian byte of its value. -/
theorem cget_entry (t : LineTab) {i k : Nat} (hi : i < t.size) (hk : k < 4) :
    cget t.data (4 * i + k) = UInt8.ofNat (t.getD i 0 / 256 ^ k % 256) := by
  rw [getD_eq, if_pos hi, leGet4]
  have h0 := (cget t.data (4 * i)).toNat_lt
  have h1 := (cget t.data (4 * i + 1)).toNat_lt
  have h2 := (cget t.data (4 * i + 2)).toNat_lt
  have h3 := (cget t.data (4 * i + 3)).toNat_lt
  apply UInt8.toNat.inj
  rw [UInt8.toNat_ofNat']
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with h | h | h | h <;> subst h <;> simp <;> omega

theorem ptrBytes_eq (t : LineTab) (a n : Nat) : ptrBytes t a n = TempFile.ptrBytes t.toArray a n := by
  unfold ptrBytes
  split
  · rename_i h
    apply ByteArray.ext_cget (by rw [ByteArray.size_extract, TempFile.size_ptrBytes]; omega)
    intro j hj
    rw [ByteArray.size_extract] at hj
    rw [cget_extract h, if_pos (by omega), cget_ptrBytes_spec _ _ _ _ (by omega), getD_toArray,
      show 4 * a + j = 4 * (a + j / 4) + j % 4 by omega, cget_entry t (by unfold size; omega) (by omega)]
  · apply ByteArray.ext_cget (by rw [TempFile.size_ptrBytes]; simp [ByteArray.size])
    intro j hj
    simp only [ByteArray.size, Array.size_ofFn] at hj
    rw [cget_ptrBytes_spec _ _ _ _ hj, getD_toArray, cget_of_lt (by simp [ByteArray.size]; omega)]
    simp only [ByteArray.getElem_eq_getElem_data, Array.getElem_ofFn]
    rw [toUInt8_shr _ _ (by omega)]

/-- The bytes `LineTab.ptrBytes` lays out (the routine `synctmp` calls), read back with `ptrAt`
(the reader of `Exrecover.lineAt`), are the entries of the table. -/
theorem ptrAt_ptrBytes_getD (t : LineTab) (a n k : Nat) (hk : k < n) :
    ptrAt (LineTab.ptrBytes t a n) k = t.getD (a + k) 0 := by
  rw [ptrBytes_eq, TempFile.ptrAt_ptrBytes _ _ _ _ hk, getD_toArray, Nat.mod_eq_of_lt (getD_lt _ _)]

/-! ### Mark-bit scans -/

theorem usize_add4 {o lim : USize} (h : o.toNat + 4 ≤ lim.toNat) : (o + 4).toNat = o.toNat + 4 := by
  have := lim.toNat_lt_size
  rw [USize.toNat_add, ← USize.size_eq_two_pow]
  have h4 : (4 : USize).toNat = 4 := USize.toNat_ofNat_of_lt_32 (by decide)
  rw [h4, Nat.mod_eq_of_lt (by omega)]

theorem usize_add4' {o : USize} (hw : o < o + 4) : (o + 4).toNat = o.toNat + 4 := by
  have hw' := USize.lt_iff_toNat_lt.mp hw
  have ho := o.toNat_lt_size
  have h4 : (4 : USize).toNat = 4 := USize.toNat_ofNat_of_lt_32 (by decide)
  rw [USize.toNat_add, ← USize.size_eq_two_pow, h4] at hw' ⊢
  by_cases hs : o.toNat + 4 < USize.size
  · exact Nat.mod_eq_of_lt hs
  · exfalso
    rw [Nat.mod_eq_sub_mod (by omega)] at hw'
    have := Nat.mod_le (o.toNat + 4 - USize.size) USize.size
    have := USize.size_eq
    omega

theorem set_eq_set! (d : ByteArray) (i : Nat) (v : UInt8) (h : i < d.size) : d.set i v h = d.set! i v := by
  obtain ⟨data⟩ := d
  simp only [ByteArray.set, ByteArray.set!, Array.set!_eq_setIfInBounds, Array.setIfInBounds]
  exact congrArg ByteArray.mk (dif_pos (show i < data.size from h)).symm

theorem cget_set (d : ByteArray) (i : Nat) (v : UInt8) (h : i < d.size) (j : Nat) :
    cget (d.set i v h) j = if i = j then v else cget d j := by
  rw [set_eq_set!, cget_set!]
  by_cases hij : i = j
  · rw [if_pos ⟨hij, h⟩, if_pos hij]
  · rw [if_neg (fun h' => hij h'.1), if_neg hij]

/-- `clearOdd` clears bit 0 of the bytes `o, o+4, … < lim`. -/
theorem clearOdd_spec (lim : USize) (d : ByteArray) (o : USize) (hl : lim.toNat ≤ d.size) :
    (clearOdd d o lim hl).size = d.size ∧ ∀ j, cget (clearOdd d o lim hl) j =
      if o.toNat ≤ j ∧ j < lim.toNat ∧ (j - o.toNat) % 4 = 0 then cget d j &&& 254 else cget d j := by
  induction d, o, hl using clearOdd.induct lim with
  | case1 d o hl hlt ho d' hw ih =>
    have hlt' := USize.lt_iff_toNat_lt.mp hlt
    have hw' := USize.lt_iff_toNat_lt.mp hw
    unfold clearOdd
    rw [dif_pos hlt]
    dsimp only
    rw [dif_pos hw]
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨by rw [ih1]; simp [d', size_set], fun j => ?_⟩
    rw [ih2, cget_set, ← cget_of_lt ho, usize_add4' hw]
    repeat' split
    all_goals first | rfl | (exfalso; omega) | (subst_vars; rfl)
  | case2 d o hl hlt ho hw =>
    have hlt' := USize.lt_iff_toNat_lt.mp hlt
    have hov : lim.toNat < o.toNat + 4 := by
      by_cases h4 : o.toNat + 4 ≤ lim.toNat
      · exact absurd (USize.lt_iff_toNat_lt.mpr (by rw [usize_add4 h4]; omega)) hw
      · omega
    unfold clearOdd
    rw [dif_pos hlt]
    dsimp only
    rw [dif_neg hw]
    refine ⟨by simp [size_set], fun j => ?_⟩
    rw [cget_set, ← cget_of_lt ho]
    repeat' split
    all_goals first | rfl | (exfalso; omega) | (subst_vars; rfl)
  | case3 d o hl hlt =>
    have hlt' : lim.toNat ≤ o.toNat := Nat.le_of_not_lt (fun h => hlt (USize.lt_iff_toNat_lt.mpr h))
    unfold clearOdd
    rw [dif_neg hlt]
    exact ⟨rfl, fun j => by rw [if_neg (by omega)]⟩

theorem toNat_toUSize {n : Nat} (h : n < USize.size) : n.toUSize.toNat = n := by
  simp only [Nat.toUSize_eq, USize.toNat_ofNat', ← USize.size_eq_two_pow]
  exact Nat.mod_eq_of_lt h

theorem toNat_and_254 (c : UInt8) : (c &&& 254).toNat = c.toNat - c.toNat % 2 := by
  rw [UInt8.toNat_and]
  have h := and_mask_even c.toNat 7
  have hc := c.toNat_lt
  have : c.toNat % 2 ^ (7 + 1) = c.toNat := Nat.mod_eq_of_lt hc
  rw [this] at h
  exact h

theorem toArray_clearMarksLoop (t : LineTab) (lo hi : Nat) :
    (clearMarksLoop t lo hi).toArray = LineTable.clearMarks t.toArray lo hi := by
  induction t, lo using clearMarksLoop.induct hi with
  | case1 t lo h ih =>
    rw [clearMarksLoop, if_pos h, LineTable.clearMarks, if_pos h, ih, toArray_modify]
    congr 1
    apply LineTable.ext_getD (by simp)
    intro j _
    rw [getD_modify_array, getD_modify_array, getD_toArray]
    split
    · have := getD_lt t lo; rw [Nat.mod_eq_of_lt (by omega)]
    · rfl
  | case2 t lo h =>
    rw [clearMarksLoop, if_neg h, LineTable.clearMarks, if_neg h]

theorem leGet_clearOdd (d : ByteArray) (o L : USize) (hl : L.toNat ≤ d.size) {lo m : Nat}
    (ho : o.toNat = 4 * lo) (hL : L.toNat = 4 * m) (i : Nat) :
    leGet (clearOdd d o L hl) (4 * i) 4 =
      if lo ≤ i ∧ i < m then leGet d (4 * i) 4 - leGet d (4 * i) 4 % 2 else leGet d (4 * i) 4 := by
  rw [leGet4, leGet4]
  simp only [(clearOdd_spec _ _ _ _).2, ho, hL]
  have e1 : ¬ (4 * lo ≤ 4 * i + 1 ∧ 4 * i + 1 < 4 * m ∧ (4 * i + 1 - 4 * lo) % 4 = 0) := by omega
  have e2 : ¬ (4 * lo ≤ 4 * i + 2 ∧ 4 * i + 2 < 4 * m ∧ (4 * i + 2 - 4 * lo) % 4 = 0) := by omega
  have e3 : ¬ (4 * lo ≤ 4 * i + 3 ∧ 4 * i + 3 < 4 * m ∧ (4 * i + 3 - 4 * lo) % 4 = 0) := by omega
  rw [if_neg e1, if_neg e2, if_neg e3]
  have h0 := (cget d (4 * i)).toNat_lt
  by_cases hin : lo ≤ i ∧ i < m
  · rw [if_pos (by omega), if_pos hin, toNat_and_254]; omega
  · rw [if_neg (by omega), if_neg hin]

theorem toArray_clearMarks (t : LineTab) (lo hi : Nat) :
    (clearMarks t lo hi).toArray = LineTable.clearMarks t.toArray lo hi := by
  unfold clearMarks
  dsimp only
  split
  · rename_i hc
    obtain ⟨hc1, hc2⟩ := hc
    have hm : 4 * min (hi + 1) t.size ≤ t.data.size := by unfold size; omega
    have ho : (4 * lo).toUSize.toNat = 4 * lo := toNat_toUSize (by omega)
    have hL : (4 * min (hi + 1) t.size).toUSize.toNat = 4 * min (hi + 1) t.size := toNat_toUSize hc2
    have hs : ∀ (hl : _ ≤ t.data.size),
        (⟨clearOdd t.data (4 * lo).toUSize (4 * min (hi + 1) t.size).toUSize hl⟩ : LineTab).size = t.size :=
      fun hl => by rw [size, (clearOdd_spec _ _ _ hl).1]; rfl
    apply toArray_eq_of (by rw [hs, LineTable.size_clearMarks, size_toArray])
    intro i hi'
    rw [hs] at hi'
    rw [getD_eq, hs, if_pos hi', LineTable.getD_clearMarks, getD_toArray, getD_eq, if_pos hi',
      leGet_clearOdd _ _ _ _ ho hL]
    by_cases hin : lo ≤ i ∧ i ≤ hi
    · rw [if_pos (by omega), if_pos hin]
    · rw [if_neg (by omega), if_neg hin]
  · exact toArray_clearMarksLoop t lo hi

theorem findMarkedLoop_eq (t : LineTab) (a hi : Nat) :
    findMarkedLoop t a hi = LineTable.findMarked t.toArray a hi := by
  induction a using findMarkedLoop.induct t hi with
  | case1 a h hb =>
    rw [findMarkedLoop, if_pos h, if_pos hb, LineTable.findMarked, if_pos h, getD_toArray, if_pos hb]
  | case2 a h hb ih =>
    rw [findMarkedLoop, if_pos h, if_neg hb, ih]
    rw [LineTable.findMarked.eq_1 t.toArray a hi]
    rw [if_pos h, getD_toArray, if_neg hb]
  | case3 a h =>
    rw [findMarkedLoop, if_neg h, LineTable.findMarked, if_neg h]

theorem findMarked_spec_none (arr : Array Nat) (hi : Nat) :
    ∀ a, (∀ j, a ≤ j → arr.getD j 0 % 2 ≠ 1) → LineTable.findMarked arr a hi = none := by
  intro a
  induction a using LineTable.findMarked.induct arr hi with
  | case1 a h hb => intro hn; exact absurd (by simpa using hb) (hn a (Nat.le_refl _))
  | case2 a h hb ih =>
    intro hn
    rw [LineTable.findMarked, if_pos h, if_neg hb]
    exact ih (fun j hj => hn j (by omega))
  | case3 a h => intro _; rw [LineTable.findMarked, if_neg h]

theorem mark_bit (t : LineTab) {a : Nat} (ha : a < t.size) :
    t.getD a 0 % 2 = (cget t.data (4 * a)).toNat % 2 := by
  rw [getD_eq, if_pos ha, leGet4]; omega

theorem scanOdd_spec (t : LineTab) (hi m : Nat) (L : USize) (hl : L.toNat ≤ t.data.size)
    (hL : L.toNat = 4 * m) (hm : m = min (hi + 1) t.size) (o : USize) :
    ∀ a, o.toNat = 4 * a → a ≤ m →
      (if (scanOdd t.data o L hl).toNat < 4 * m then some ((scanOdd t.data o L hl).toNat / 4) else none) =
        LineTable.findMarked t.toArray a hi := by
  induction o using scanOdd.induct t.data L hl with
  | case1 o hlt ho hb =>
    intro a hoa ham
    have hlt' := USize.lt_iff_toNat_lt.mp hlt
    unfold scanOdd
    rw [dif_pos hlt, if_pos hb, hoa, if_pos (by omega), LineTable.findMarked, if_pos (by omega),
      getD_toArray, mark_bit t (by omega)]
    have h1 : (t.data[o.toNat] &&& 1).toNat = 1 := by rw [eq_of_beq hb]; rfl
    rw [UInt8.toNat_and, show (1 : UInt8).toNat = 1 from rfl, Nat.and_one_is_mod, ← cget_of_lt ho, hoa] at h1
    rw [h1]
    simp
  | case2 o hlt ho hb hw ih =>
    intro a hoa ham
    have hlt' := USize.lt_iff_toNat_lt.mp hlt
    have h1 : (t.data[o.toNat] &&& 1).toNat ≠ 1 := by
      intro h; apply hb; rw [beq_iff_eq]; exact UInt8.toNat.inj h
    rw [UInt8.toNat_and, show (1 : UInt8).toNat = 1 from rfl, Nat.and_one_is_mod, ← cget_of_lt ho, hoa] at h1
    unfold scanOdd
    rw [dif_pos hlt, if_neg hb, dif_pos hw, ih (a + 1) (by rw [usize_add4' hw]; omega) (by omega)]
    rw [LineTable.findMarked.eq_1 t.toArray a hi]
    rw [if_pos (by omega), getD_toArray, mark_bit t (by omega)]
    rw [if_neg (by simpa using h1)]
  | case3 o hlt ho hb hw =>
    intro a hoa ham
    have hlt' := USize.lt_iff_toNat_lt.mp hlt
    exact absurd (USize.lt_iff_toNat_lt.mpr (by rw [usize_add4 (lim := L) (by omega)]; omega)) hw
  | case4 o hlt =>
    intro a hoa ham
    have hlt' : L.toNat ≤ o.toNat := Nat.le_of_not_lt (fun h => hlt (USize.lt_iff_toNat_lt.mpr h))
    unfold scanOdd
    rw [dif_neg hlt, if_neg (by omega)]
    have ha : a = m := by omega
    subst ha
    by_cases hh : a = hi + 1
    · rw [LineTable.findMarked, if_neg (by omega)]
    · symm
      apply findMarked_spec_none
      intro j hj
      rw [getD_toArray, getD_eq, if_neg (by omega)]
      decide

theorem findMarked_eq (t : LineTab) (a hi : Nat) :
    t.findMarked a hi = LineTable.findMarked t.toArray a hi := by
  unfold findMarked
  dsimp only
  split
  · rename_i hc
    obtain ⟨hc1, hc2⟩ := hc
    exact scanOdd_spec t hi _ _ _ (toNat_toUSize hc2) rfl _ a (toNat_toUSize (by omega)) (by omega)
  · exact findMarkedLoop_eq t a hi

theorem findLine_eq (ft : LineTab) (v addr d : Nat) :
    ft.findLine v addr d = LineTable.findLine ft.toArray v addr d := by
  induction addr using findLine.induct ft v d with
  | case1 a h e hb =>
    rw [findLine, if_pos h, LineTable.findLine, if_pos h]
    simp only [getD_toArray]
    rw [if_pos hb, if_pos hb]
  | case2 a h e hb ih =>
    rw [findLine, if_pos h, LineTable.findLine, if_pos h]
    simp only [getD_toArray]
    rw [if_neg hb, if_neg hb, ih]
  | case3 a h =>
    rw [findLine, if_neg h, LineTable.findLine, if_neg h]

/-- `LineTable.mark_follows_append` for the packed table.  The table stores the new line's
address `w` modulo 2^32, so the address has to differ from the mark's value after that
reduction (`2` and `2^32 + 2` differ as numbers and are stored as the same entry).  With
this condition a mark on an old line resolves, in the packed table, to the same line, one
further down when it was at or behind `rdot`.  The other conditions are those of the model
theorem, read on `t.toArray`. -/
theorem mark_follows_append_packed (t : LineTab) {rdot top dol v p w : Nat} (h0 : 1 ≤ rdot)
    (h1 : rdot ≤ dol + 1) (h2 : dol < top) (h3 : top < t.toArray.size) (hp1 : 1 ≤ p)
    (hp2 : p ≤ dol) (hpv : LineTable.clr t.toArray p = v)
    (huniq : ∀ j, 1 ≤ j → j ≤ dol → LineTable.clr t.toArray j = v → j = p)
    (hw : w % 2 ^ 32 - w % 2 ^ 32 % 2 ≠ v) :
    ((t.openSlot rdot top).setIfInBounds rdot w).findLine v 1 (dol + 1) =
      some (if p < rdot then p else p + 1) := by
  rw [findLine_eq, toArray_setIfInBounds, toArray_openSlot]
  exact LineTable.mark_follows_append _ h0 h1 h2 h3 hp1 hp2 hpv huniq hw


/-! ### Whole entries (`WF`) are kept by every operation

The `push`/`pushZeros` laws need `WF t` (`t.data.size % 4 = 0`).  Every
operation of `CODE.Vi.Core.LineTab` keeps the byte size of the table, except `push`
(4 more bytes) and `pushZeros` (`4 * n` more); so `WF` holds for `empty`,
`single`, and everything reachable from them (`Reachable`), and there the
`push`/`pushZeros` laws hold unconditionally (`toArray_push_of_reachable`,
`toArray_pushZeros_of_reachable`). -/

theorem dataSize_empty : LineTab.empty.data.size = 0 := rfl

theorem dataSize_setIfInBounds (t : LineTab) (i v : Nat) :
    (t.setIfInBounds i v).data.size = t.data.size := by
  unfold setIfInBounds; split
  · exact size_wr _ _ _
  · rfl

theorem dataSize_set! (t : LineTab) (i v : Nat) : (t.set! i v).data.size = t.data.size := by
  rw [set!_eq_setIfInBounds, dataSize_setIfInBounds]

theorem dataSize_modify (t : LineTab) (i : Nat) (f : Nat → Nat) :
    (t.modify i f).data.size = t.data.size := by
  unfold modify; split
  · exact size_wr _ _ _
  · rfl

theorem dataSize_push (t : LineTab) (v : Nat) : (t.push v).data.size = t.data.size + 4 := by
  simp [push, ByteArray.size_push]

theorem dataSize_pushZeros (t : LineTab) (n : Nat) :
    (t.pushZeros n).data.size = t.data.size + 4 * n := by
  rw [pushZeros, ByteArray.size_append]
  show _ + (Array.replicate (4 * n) (0 : UInt8)).size = _
  rw [Array.size_replicate]

theorem dataSize_single (v : Nat) : (single v).data.size = 4 := by
  rw [single, dataSize_push, dataSize_empty]

theorem dataSize_reverseRange (a : LineTab) (lo hi : Nat) :
    (reverseRange a lo hi).data.size = a.data.size := by
  induction a, lo, hi using reverseRange.induct with
  | case1 a lo hi h t ih =>
    rw [reverseRange, if_pos h]
    dsimp only
    rw [ih, dataSize_setIfInBounds, dataSize_setIfInBounds]
  | case2 a lo hi h =>
    rw [reverseRange, if_neg h]

theorem dataSize_rotate (a : LineTab) (lo mid hi : Nat) :
    (rotate a lo mid hi).data.size = a.data.size := by
  unfold rotate
  split
  · rename_i hc
    obtain ⟨h1, h2, h3⟩ := hc
    have hm1 : 4 * (mid + (hi - mid)) ≤ a.data.size := by omega
    have hm2 : 4 * (lo + (hi - mid)) ≤ a.data.size := by omega
    have hmb := size_moveBlock a.data hm1 hm2
    have hx : 0 + 4 * (mid - lo) ≤ (a.data.extract (4 * lo) (4 * mid)).size := by
      simp [ByteArray.size_extract]; omega
    have hy : 4 * (lo + (hi - mid)) + 4 * (mid - lo) ≤ (moveBlock a.data lo mid (hi - mid)).size := by
      rw [hmb]; omega
    show (ByteArray.copySlice _ _ _ _ _).size = _
    rw [size_copySlice hx hy, hmb]
  · rw [dataSize_reverseRange, dataSize_reverseRange, dataSize_reverseRange]

theorem dataSize_shiftUpLoop (t : LineTab) (lo p : Nat) :
    (shiftUpLoop t lo p).data.size = t.data.size := by
  induction t, p using shiftUpLoop.induct lo with
  | case1 t p h ih => rw [shiftUpLoop, if_pos h, ih, dataSize_set!]
  | case2 t p h => rw [shiftUpLoop, if_neg h]

theorem dataSize_shiftUp (t : LineTab) (lo p : Nat) :
    (shiftUp t lo p).data.size = t.data.size := by
  unfold shiftUp
  split
  · rename_i hc
    exact size_moveBlock t.data (by omega) (by omega)
  · exact dataSize_shiftUpLoop t lo p

theorem dataSize_openSlot (t : LineTab) (rdot top : Nat) :
    (openSlot t rdot top).data.size = t.data.size := by
  rw [openSlot, dataSize_set!, dataSize_shiftUp]

theorem dataSize_copyDownLoop (t : LineTab) (p q stop : Nat) :
    (copyDownLoop t p q stop).data.size = t.data.size := by
  induction t, p, q using copyDownLoop.induct stop with
  | case1 t p q t' h ih =>
    rw [copyDownLoop, if_pos h, ih, dataSize_set!]
  | case2 t p q h =>
    rw [copyDownLoop, if_neg h, dataSize_set!]

theorem dataSize_copyDown (t : LineTab) (p q stop : Nat) :
    (copyDown t p q stop).data.size = t.data.size := by
  unfold copyDown
  by_cases hn : q + 1 < stop
  · simp only [hn, if_true]
    split
    · rename_i hc
      exact size_moveBlock t.data hc.2 (by omega)
    · exact dataSize_copyDownLoop t p q stop
  · simp only [hn, if_false]
    split
    · rename_i hc
      exact size_moveBlock t.data hc.2 (by omega)
    · exact dataSize_copyDownLoop t p q stop

theorem dataSize_copyAscLoop (a : LineTab) (to src n i : Nat) :
    (copyAscLoop a to src n i).data.size = a.data.size := by
  induction a, i using copyAscLoop.induct to src n with
  | case1 a i h ih => rw [copyAscLoop, if_pos h, ih, dataSize_setIfInBounds]
  | case2 a i h => rw [copyAscLoop, if_neg h]

theorem dataSize_copyAsc (a : LineTab) (to src n : Nat) :
    (copyAsc a to src n).data.size = a.data.size := by
  unfold copyAsc
  split
  · rename_i hc
    exact size_moveBlock a.data hc.2.1 hc.2.2
  · exact dataSize_copyAscLoop a to src n 0

theorem dataSize_copyDescLoop (a : LineTab) (to src n : Nat) :
    (copyDescLoop a to src n).data.size = a.data.size := by
  induction n generalizing a with
  | zero => rfl
  | succ k ih => rw [copyDescLoop, ih, dataSize_setIfInBounds]

theorem dataSize_copyDesc (a : LineTab) (to src n : Nat) :
    (copyDesc a to src n).data.size = a.data.size := by
  unfold copyDesc
  split
  · rename_i hc
    exact size_moveBlock a.data hc.2.1 hc.2.2
  · exact dataSize_copyDescLoop a to src n

theorem dataSize_clearMarksLoop (t : LineTab) (lo hi : Nat) :
    (clearMarksLoop t lo hi).data.size = t.data.size := by
  induction t, lo using clearMarksLoop.induct hi with
  | case1 t lo h ih => rw [clearMarksLoop, if_pos h, ih, dataSize_modify]
  | case2 t lo h => rw [clearMarksLoop, if_neg h]

theorem dataSize_clearMarks (t : LineTab) (lo hi : Nat) :
    (clearMarks t lo hi).data.size = t.data.size := by
  unfold clearMarks
  dsimp only
  split
  · exact (clearOdd_spec _ _ _ _).1
  · exact dataSize_clearMarksLoop t lo hi

/-! #### `WF` preservation -/

theorem wf_iff (t : LineTab) : WF t ↔ t.data.size % 4 = 0 := Iff.rfl

theorem wf_of_dataSize {t u : LineTab} (h : u.data.size = t.data.size) (ht : WF t) : WF u := by
  unfold WF at *; rw [h]; exact ht

theorem wf_empty : WF LineTab.empty := rfl
theorem wf_single (v : Nat) : WF (single v) := by unfold WF; rw [dataSize_single]

theorem wf_setIfInBounds {t : LineTab} (ht : WF t) (i v : Nat) : WF (t.setIfInBounds i v) :=
  wf_of_dataSize (dataSize_setIfInBounds t i v) ht
theorem wf_set! {t : LineTab} (ht : WF t) (i v : Nat) : WF (t.set! i v) :=
  wf_of_dataSize (dataSize_set! t i v) ht
theorem wf_modify {t : LineTab} (ht : WF t) (i : Nat) (f : Nat → Nat) : WF (t.modify i f) :=
  wf_of_dataSize (dataSize_modify t i f) ht
theorem wf_push {t : LineTab} (ht : WF t) (v : Nat) : WF (t.push v) := by
  unfold WF at *; rw [dataSize_push]; omega
theorem wf_pushZeros {t : LineTab} (ht : WF t) (n : Nat) : WF (t.pushZeros n) := by
  unfold WF at *; rw [dataSize_pushZeros]; omega
theorem wf_reverseRange {t : LineTab} (ht : WF t) (lo hi : Nat) : WF (reverseRange t lo hi) :=
  wf_of_dataSize (dataSize_reverseRange t lo hi) ht
theorem wf_rotate {t : LineTab} (ht : WF t) (lo mid hi : Nat) : WF (rotate t lo mid hi) :=
  wf_of_dataSize (dataSize_rotate t lo mid hi) ht
theorem wf_shiftUpLoop {t : LineTab} (ht : WF t) (lo p : Nat) : WF (shiftUpLoop t lo p) :=
  wf_of_dataSize (dataSize_shiftUpLoop t lo p) ht
theorem wf_shiftUp {t : LineTab} (ht : WF t) (lo p : Nat) : WF (shiftUp t lo p) :=
  wf_of_dataSize (dataSize_shiftUp t lo p) ht
theorem wf_openSlot {t : LineTab} (ht : WF t) (rdot top : Nat) : WF (openSlot t rdot top) :=
  wf_of_dataSize (dataSize_openSlot t rdot top) ht
theorem wf_copyDownLoop {t : LineTab} (ht : WF t) (p q stop : Nat) : WF (copyDownLoop t p q stop) :=
  wf_of_dataSize (dataSize_copyDownLoop t p q stop) ht
theorem wf_copyDown {t : LineTab} (ht : WF t) (p q stop : Nat) : WF (copyDown t p q stop) :=
  wf_of_dataSize (dataSize_copyDown t p q stop) ht
theorem wf_copyAscLoop {t : LineTab} (ht : WF t) (to src n i : Nat) : WF (copyAscLoop t to src n i) :=
  wf_of_dataSize (dataSize_copyAscLoop t to src n i) ht
theorem wf_copyAsc {t : LineTab} (ht : WF t) (to src n : Nat) : WF (copyAsc t to src n) :=
  wf_of_dataSize (dataSize_copyAsc t to src n) ht
theorem wf_copyDescLoop {t : LineTab} (ht : WF t) (to src n : Nat) : WF (copyDescLoop t to src n) :=
  wf_of_dataSize (dataSize_copyDescLoop t to src n) ht
theorem wf_copyDesc {t : LineTab} (ht : WF t) (to src n : Nat) : WF (copyDesc t to src n) :=
  wf_of_dataSize (dataSize_copyDesc t to src n) ht
theorem wf_clearMarksLoop {t : LineTab} (ht : WF t) (lo hi : Nat) : WF (clearMarksLoop t lo hi) :=
  wf_of_dataSize (dataSize_clearMarksLoop t lo hi) ht
theorem wf_clearMarks {t : LineTab} (ht : WF t) (lo hi : Nat) : WF (clearMarks t lo hi) :=
  wf_of_dataSize (dataSize_clearMarks t lo hi) ht

/-! #### Reachable tables -/

theorem wf_of_reachable {t : LineTab} (h : Reachable t) : WF t := by
  induction h with
  | empty => exact wf_empty
  | single v => exact wf_single v
  | setIfInBounds i v _ ih => exact wf_setIfInBounds ih i v
  | set! i v _ ih => exact wf_set! ih i v
  | modify i f _ ih => exact wf_modify ih i f
  | push v _ ih => exact wf_push ih v
  | pushZeros n _ ih => exact wf_pushZeros ih n
  | reverseRange lo hi _ ih => exact wf_reverseRange ih lo hi
  | rotate lo mid hi _ ih => exact wf_rotate ih lo mid hi
  | shiftUpLoop lo p _ ih => exact wf_shiftUpLoop ih lo p
  | shiftUp lo p _ ih => exact wf_shiftUp ih lo p
  | openSlot rdot top _ ih => exact wf_openSlot ih rdot top
  | copyDownLoop p q stop _ ih => exact wf_copyDownLoop ih p q stop
  | copyDown p q stop _ ih => exact wf_copyDown ih p q stop
  | copyAscLoop to src n i _ ih => exact wf_copyAscLoop ih to src n i
  | copyAsc to src n _ ih => exact wf_copyAsc ih to src n
  | copyDescLoop to src n _ ih => exact wf_copyDescLoop ih to src n
  | copyDesc to src n _ ih => exact wf_copyDesc ih to src n
  | clearMarksLoop lo hi _ ih => exact wf_clearMarksLoop ih lo hi
  | clearMarks lo hi _ ih => exact wf_clearMarks ih lo hi

/-- The `push` law holds for every table reachable from `empty`/`single`. -/
theorem toArray_push_of_reachable {t : LineTab} (h : Reachable t) (v : Nat) :
    (t.push v).toArray = t.toArray.push (v % 2 ^ 32) :=
  toArray_push t (wf_of_reachable h) v

/-- The `pushZeros` law holds for every table reachable from `empty`/`single`. -/
theorem toArray_pushZeros_of_reachable {t : LineTab} (h : Reachable t) (n : Nat) :
    (t.pushZeros n).toArray = t.toArray ++ Array.replicate n 0 :=
  toArray_pushZeros t (wf_of_reachable h) n

/-! ### Editing and mark searches on the packed table

The entry and search proofs use the model internally. For equality of whole
tables we follow the bytes, since the list view omits any incomplete entry. -/

theorem block_swap (a : LineTab) {lo mid hi : Nat} (h1 : lo ≤ mid) (h2 : mid ≤ hi)
    (h3 : hi ≤ a.size) :
    let b := a.rotate lo mid hi
    b.size = a.size ∧ ∀ i, b.getD i 0 =
      if i < lo ∨ hi ≤ i then a.getD i 0
      else if i < lo + (hi - mid) then a.getD (i - lo + mid) 0
      else a.getD (i - (hi - mid)) 0 := by
  dsimp only
  constructor
  · rw [← size_toArray, toArray_rotate, LineTable.size_rotate, size_toArray]
  · intro i
    rw [← getD_toArray, toArray_rotate, LineTable.getD_rotate _ h1 h2 (by simpa using h3),
      Nat.add_comm mid (i - lo)]
    simp only [getD_toArray]
    repeat' split
    all_goals first | rfl | omega

theorem open_slot (t : LineTab) {rdot top : Nat} (h1 : rdot ≤ top) (h2 : top < t.size) :
    let b := t.openSlot rdot top
    b.size = t.size ∧ ∀ i, b.getD i 0 =
      if i < rdot ∨ top < i then t.getD i 0
      else if i = rdot then 0 else t.getD (i - 1) 0 := by
  dsimp only
  constructor
  · rw [← size_toArray, toArray_openSlot, LineTable.size_openSlot, size_toArray]
  · intro i
    rw [← getD_toArray, toArray_openSlot, LineTable.getD_openSlot _ h1 (by simpa using h2)]
    simp only [getD_toArray]
    repeat' split
    all_goals first | rfl | omega

/-- Follow each byte through the two block copies, including any trailing bytes
that do not make up a whole entry and so are invisible in `toArray`. -/
theorem cget_rotate (a : LineTab) {lo mid hi : Nat}
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) (h3 : hi ≤ a.size) (j : Nat) :
    cget (a.rotate lo mid hi).data j =
      if j < 4 * lo ∨ 4 * hi ≤ j then cget a.data j
      else if j < 4 * (lo + (hi - mid)) then cget a.data (j + 4 * (mid - lo))
      else cget a.data (j - 4 * (hi - mid)) := by
  unfold size at h3
  rw [rotate, ite_eq_left ⟨h1, h2, by omega⟩]
  have hm1 : 4 * (mid + (hi - mid)) ≤ a.data.size := by omega
  have hm2 : 4 * (lo + (hi - mid)) ≤ a.data.size := by omega
  dsimp only
  rw [cget_copySlice (by rw [ByteArray.size_extract]; omega)
    (by rw [size_moveBlock a.data hm1 hm2]; omega)]
  split
  · rw [cget_extract (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    congr 1; omega
  · rw [cget_moveBlock a.data hm1 hm2]
    split
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      congr 1; omega
    · rw [ite_eq_left (by omega)]

theorem undo_of_delete_restores_table (a : LineTab) {a1 a2 dol : Nat}
    (h0 : 1 ≤ a1) (h1 : a1 ≤ a2) (h2 : a2 ≤ dol) (h3 : dol < a.size) :
    (a.rotate a1 (a2 + 1) (dol + 1)).rotate a1 (dol - (a2 + 1 - a1) + 1) (dol + 1) = a := by
  have hfirst := cget_rotate a (Nat.le_succ_of_le h1) (Nat.succ_le_succ h2) h3
  have hs : (a.rotate a1 (a2 + 1) (dol + 1)).size = a.size := by rw [size, dataSize_rotate]; rfl
  have ext {x y : LineTab} (h : x.data = y.data) : x = y := congrArg LineTab.mk h
  apply ext
  apply ByteArray.ext_cget (by rw [dataSize_rotate, dataSize_rotate])
  intro j _
  rw [cget_rotate _ (by omega) (by omega) (by omega)]
  split
  · rw [hfirst, ite_eq_left (by omega)]
  · split
    · rw [hfirst, ite_eq_right (by omega), ite_eq_right (by omega)]
      congr 1; omega
    · rw [hfirst, ite_eq_right (by omega), ite_eq_left (by omega)]
      congr 1; omega

theorem mark_restored_undo (a : LineTab) {a1 a2 dol v p : Nat} (h0 : 1 ≤ a1) (h1 : a1 ≤ a2)
    (h2 : a2 ≤ dol) (h3 : dol < a.size) (hr : a.findLine v 1 dol = some p) :
    ((a.rotate a1 (a2 + 1) (dol + 1)).rotate a1 (dol - (a2 + 1 - a1) + 1) (dol + 1)).findLine
      v 1 dol = some p := by
  rw [undo_of_delete_restores_table a h0 h1 h2 h3]
  exact hr

theorem delete_after_insert (t : LineTab) {rdot top : Nat} (h1 : rdot ≤ top) (h2 : top < t.size)
    (v : Nat) :
    let t' := (t.openSlot rdot top).setIfInBounds rdot v
    let t'' := t'.copyDown rdot (rdot + 1) (top + 1)
    t''.size = t.size ∧ ∀ i < top, t''.getD i 0 = t.getD i 0 := by
  simpa only [← size_toArray, ← getD_toArray, toArray_copyDown, toArray_setIfInBounds,
    toArray_openSlot] using
    LineTable.delete_after_insert t.toArray h1 (by simpa using h2) (v % 2 ^ 32)

/-- A successful search gives the first match, even if later entries also match. -/
theorem resolves_of_findLine {a : LineTab} {v dol p : Nat} (h : a.findLine v 1 dol = some p) :
    LineTable.Resolves a.toArray v dol p := by
  unfold LineTable.Resolves
  simp only [LineTable.clr, getD_toArray]
  generalize 1 = start at h ⊢
  induction start using findLine.induct a v dol with
  | case1 i hi e hm =>
    rw [findLine, ite_eq_left hi, ite_eq_left hm, Option.some.injEq] at h
    subst p
    exact ⟨Nat.le_refl _, hi, (beq_iff_eq.mp hm).symm, fun j hj hj' => by omega⟩
  | case2 i hi e hm ih =>
    rw [findLine, ite_eq_left hi, ite_eq_right hm] at h
    obtain ⟨hp, hd, hv, first⟩ := ih h
    refine ⟨by omega, hd, hv, ?_⟩
    intro j hj hj'
    by_cases he : j = i
    · subst j
      exact fun eq => hm (beq_iff_eq.mpr eq.symm)
    · exact first j (by omega) hj'
  | case3 i hi => rw [findLine, ite_eq_right hi] at h; contradiction

theorem mark_survives_delete (a : LineTab) {a1 a2 dol v p : Nat} (h0 : 1 ≤ a1) (h1 : a1 ≤ a2)
    (h2 : a2 ≤ dol) (h3 : dol < a.size) (hr : a.findLine v 1 dol = some p) (hp : p < a1 ∨ a2 < p) :
    (a.rotate a1 (a2 + 1) (dol + 1)).findLine v 1 (dol - (a2 + 1 - a1)) =
      some (if p < a1 then p else p - (a2 + 1 - a1)) := by
  rw [findLine_eq, toArray_rotate]
  exact LineTable.mark_survives_delete _ h0 h1 h2 (by simpa using h3) (resolves_of_findLine hr) hp

theorem mark_lost_delete (a : LineTab) {a1 a2 dol v p : Nat} (h0 : 1 ≤ a1) (h1 : a1 ≤ a2)
    (h2 : a2 ≤ dol) (h3 : dol < a.size) (hp1 : a1 ≤ p) (hp2 : p ≤ a2)
    (hpv : a.getD p 0 - a.getD p 0 % 2 = v)
    (huniq : ∀ j, 1 ≤ j → j ≤ dol → a.getD j 0 - a.getD j 0 % 2 = v → j = p) :
    (a.rotate a1 (a2 + 1) (dol + 1)).findLine v 1 (dol - (a2 + 1 - a1)) = none := by
  rw [findLine_eq, toArray_rotate]
  simp only [← getD_toArray] at hpv huniq
  exact LineTable.mark_lost_delete _ h0 h1 h2 (by simpa using h3) hp1 hp2 hpv huniq

theorem mark_follows_move (a : LineTab) {lo mid hi dol v p : Nat} (h0 : 1 ≤ lo) (h1 : lo ≤ mid)
    (h2 : mid ≤ hi) (h3 : hi ≤ dol + 1) (h4 : dol < a.size) (hp1 : 1 ≤ p) (hp2 : p ≤ dol)
    (hpv : a.getD p 0 - a.getD p 0 % 2 = v)
    (huniq : ∀ j, 1 ≤ j → j ≤ dol → a.getD j 0 - a.getD j 0 % 2 = v → j = p) :
    (a.rotate lo mid hi).findLine v 1 dol =
      some (if p < lo ∨ hi ≤ p then p else if p < mid then p + (hi - mid) else p - (mid - lo)) := by
  rw [findLine_eq, toArray_rotate]
  simp only [← getD_toArray] at hpv huniq
  exact LineTable.mark_follows_move _ h0 h1 h2 h3 (by simpa using h4) hp1 hp2 hpv huniq

theorem mark_follows_append (t : LineTab) {rdot top dol v p w : Nat} (h0 : 1 ≤ rdot)
    (h1 : rdot ≤ dol + 1) (h2 : dol < top) (h3 : top < t.size) (hp1 : 1 ≤ p) (hp2 : p ≤ dol)
    (hpv : t.getD p 0 - t.getD p 0 % 2 = v)
    (huniq : ∀ j, 1 ≤ j → j ≤ dol → t.getD j 0 - t.getD j 0 % 2 = v → j = p)
    (hw : w % 2 ^ 32 - w % 2 ^ 32 % 2 ≠ v) :
    ((t.openSlot rdot top).setIfInBounds rdot w).findLine v 1 (dol + 1) =
      some (if p < rdot then p else p + 1) := by
  simp only [← getD_toArray] at hpv huniq
  exact mark_follows_append_packed t h0 h1 h2 (by simpa using h3) hp1 hp2 hpv huniq hw

end Vi.LineTab
