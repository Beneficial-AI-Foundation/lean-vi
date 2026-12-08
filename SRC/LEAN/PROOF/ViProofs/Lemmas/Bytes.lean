/-
Laws of the byte-string helpers of `Vi.CStr` (used by every module) and of
the buffer splices of `CODE.Vi.Core.Bytes`.
-/
import CODE.Vi.CStr
import CODE.Vi.Core.Bytes


set_option linter.deprecated false

namespace Vi

theorem ByteArray.ext_getElem {a b : ByteArray} (hs : a.size = b.size)
    (he : ∀ i (h₁ : i < a.size) (h₂ : i < b.size), a[i] = b[i]) : a = b := by
  apply ByteArray.ext
  apply Array.ext (by simpa only [ByteArray.size_data] using hs)
  intro i h₁ h₂
  have := he i (by simpa only [ByteArray.size_data] using h₁) (by simpa only [ByteArray.size_data] using h₂)
  simpa [ByteArray.getElem_eq_getElem_data] using this

theorem cget_of_lt {b : ByteArray} {i : Nat} (h : i < b.size) : cget b i = b[i] := by
  simp [cget, h]

theorem cget_of_ge {b : ByteArray} {i : Nat} (h : b.size ≤ i) : cget b i = 0 := by
  simp [cget, Nat.not_lt.mpr h]

theorem lt_size_of_cget_ne {b : ByteArray} {i : Nat} (h : cget b i ≠ 0) : i < b.size := by
  by_cases hi : i < b.size
  · exact hi
  · exact absurd (cget_of_ge (Nat.not_lt.mp hi)) h

/-- `cstrlenFrom b i` is the distance to the first NUL at or after `i` (the
end of the buffer counts as a NUL). -/
theorem cstrlenFrom_eq {b : ByteArray} {i k : Nat}
    (hnz : ∀ j < k, cget b (i + j) ≠ 0) (hz : cget b (i + k) = 0) :
    cstrlenFrom b i = k := by
  suffices ∀ d n, n + d = k → cstrlenFrom.go b i n = k by
    exact this k 0 (by omega)
  intro d
  induction d with
  | zero =>
    intro n hn
    simp only [Nat.add_zero] at hn
    subst hn
    unfold cstrlenFrom.go
    split
    · rename_i h
      rw [cget_of_lt h] at hz
      simp [hz]
    · rfl
  | succ d ih =>
    intro n hn
    have hlt : n < k := by omega
    have hc := hnz n hlt
    have hs := lt_size_of_cget_ne hc
    rw [cget_of_lt hs] at hc
    unfold cstrlenFrom.go
    simp only [hs, dite_true, bne_iff_ne, ne_eq, hc, not_false_eq_true, ite_true]
    exact ih (n + 1) (by omega)

/-- Every byte before the first NUL is non-NUL and the NUL (or the end) is
where `cstrlenFrom` stops. -/
theorem cstrlenFrom_spec (b : ByteArray) (i : Nat) :
    (∀ j < cstrlenFrom b i, cget b (i + j) ≠ 0) ∧ cget b (i + cstrlenFrom b i) = 0 := by
  suffices ∀ d n, b.size - (i + n) = d → (∀ j < n, cget b (i + j) ≠ 0) →
      (∀ j < cstrlenFrom.go b i n, cget b (i + j) ≠ 0) ∧ cget b (i + cstrlenFrom.go b i n) = 0 by
    exact this _ 0 rfl (fun _ h => absurd h (Nat.not_lt_zero _))
  intro d
  induction d with
  | zero =>
    intro n hd hp
    unfold cstrlenFrom.go
    have : ¬ i + n < b.size := by omega
    simp only [this, dite_false]
    exact ⟨hp, cget_of_ge (by omega)⟩
  | succ d ih =>
    intro n hd hp
    have hs : i + n < b.size := by omega
    unfold cstrlenFrom.go
    simp only [hs, dite_true]
    split
    · rename_i hne
      apply ih (n + 1) (by omega)
      intro j hj
      by_cases hjn : j < n
      · exact hp j hjn
      · have : j = n := by omega
        subst this
        rw [cget_of_lt hs]
        simpa using hne
    · rename_i heq
      refine ⟨hp, ?_⟩
      rw [cget_of_lt hs]
      simpa using heq

theorem cstrlenFrom_le_size (b : ByteArray) (i : Nat) (hi : i ≤ b.size) :
    i + cstrlenFrom b i ≤ b.size := by
  have ⟨h1, _⟩ := cstrlenFrom_spec b i
  by_cases h : cstrlenFrom b i = 0
  · omega
  · have := lt_size_of_cget_ne (h1 (cstrlenFrom b i - 1) (by omega))
    omega

/-- Size of the C string at `i`. -/
theorem cstrFrom_size (b : ByteArray) (i : Nat) (hi : i ≤ b.size) :
    (cstrFrom b i).size = cstrlenFrom b i := by
  have := cstrlenFrom_le_size b i hi
  simp only [cstrFrom, ByteArray.size_extract]
  omega

/-- The C string at `i` contains no NUL. -/
theorem cstrFrom_getElem (b : ByteArray) (i j : Nat) (h : j < (cstrFrom b i).size) :
    (cstrFrom b i)[j] = b[i + j]'(by simp [cstrFrom, ByteArray.size_extract] at h; omega) := by
  simp [cstrFrom, ByteArray.getElem_extract]

/-- `cstr` is the identity on byte strings without NUL. -/
theorem cstr_of_no_nul {s : ByteArray} (h : ∀ i (hi : i < s.size), s[i] ≠ 0) : cstr s = s := by
  have hlen : cstrlenFrom s 0 = s.size := by
    apply cstrlenFrom_eq
    · intro j hj
      rw [Nat.zero_add, cget_of_lt hj]
      exact h j hj
    · exact cget_of_ge (by omega)
  apply ByteArray.ext_getElem
  · rw [cstr, cstrFrom_size s 0 (Nat.zero_le _), hlen]
  · intro i h₁ h₂
    simp [cstr, cstrFrom, ByteArray.getElem_extract]

theorem ByteArray.ext_cget {a b : ByteArray} (hs : a.size = b.size)
    (he : ∀ j < a.size, cget a j = cget b j) : a = b := by
  apply ByteArray.ext_getElem hs
  intro i h₁ h₂
  have := he i h₁
  rwa [cget_of_lt h₁, cget_of_lt h₂] at this

/-- The bytes of the C string at `i`. -/
theorem cget_cstrFrom {b : ByteArray} {i j : Nat} (hj : j < cstrlenFrom b i) :
    cget (cstrFrom b i) j = cget b (i + j) := by
  have hnz := (cstrlenFrom_spec b i).1 j hj
  have hs := lt_size_of_cget_ne hnz
  have hsz := cstrFrom_size b i (by omega)
  rw [cget_of_lt (by omega), cget_of_lt hs, cstrFrom_getElem]

/-! ### Splices: `set!` and `copySlice` (in-place stores into a buffer) -/

/-- A one-byte store changes exactly that byte (and nothing when it is
outside the buffer). -/
theorem cget_set! (b : ByteArray) (i j : Nat) (v : UInt8) :
    cget (b.set! i v) j = if i = j ∧ i < b.size then v else cget b j := by
  by_cases hj : j < b.size
  · have hj' : j < (b.set! i v).size := by rw [ByteArray.size_set!]; exact hj
    rw [cget_of_lt hj', cget_of_lt hj]
    by_cases hij : i = j
    · subst hij; simp [hj, ByteArray.getElem_set!_self]
    · simp only [hij, false_and, if_false]
      exact ByteArray.getElem_set!_ne b i j v hij hj
  · rw [cget_of_ge (by rw [ByteArray.size_set!]; omega), cget_of_ge (by omega)]
    split
    · omega
    · rfl

/-- `src.copySlice so dest doff len` copying a range that lies inside both
buffers keeps the size of `dest`. -/
theorem size_copySlice {src dest : ByteArray} {so doff len : Nat}
    (hs : so + len ≤ src.size) (hd : doff + len ≤ dest.size) :
    (src.copySlice so dest doff len).size = dest.size := by
  rw [ByteArray.copySlice_eq_append, ByteArray.size_append, ByteArray.size_append,
    ByteArray.size_extract, ByteArray.size_extract, ByteArray.size_extract, ByteArray.size_data,
    ByteArray.size_data]
  have : min len (src.size - so) = len := by omega
  rw [this]
  omega

/-- Splice law: inside the destination range the bytes come from the source,
every byte outside it is unchanged. -/
theorem cget_copySlice {src dest : ByteArray} {so doff len : Nat}
    (hs : so + len ≤ src.size) (hd : doff + len ≤ dest.size) (j : Nat) :
    cget (src.copySlice so dest doff len) j =
      if doff ≤ j ∧ j < doff + len then cget src (so + (j - doff)) else cget dest j := by
  have hsz := size_copySlice hs hd
  have hmin : min len (src.size - so) = len := by omega
  by_cases hj : j < dest.size
  · rw [cget_of_lt (by omega)]
    simp only [ByteArray.copySlice_eq_append, ByteArray.size_data, hmin]
    by_cases h1 : j < doff
    · rw [ByteArray.getElem_append_left (by simp [ByteArray.size_append, ByteArray.size_extract]; omega),
        ByteArray.getElem_append_left (by simp [ByteArray.size_extract]; omega),
        ByteArray.getElem_extract, if_neg (by omega), cget_of_lt hj]
      simp
    · by_cases h2 : j < doff + len
      · rw [ByteArray.getElem_append_left (by simp [ByteArray.size_append, ByteArray.size_extract]; omega),
          ByteArray.getElem_append_right (by simp [ByteArray.size_extract]; omega),
          ByteArray.getElem_extract, if_pos (by omega), cget_of_lt (by omega)]
        simp only [ByteArray.size_extract]
        congr 1
        omega
      · rw [ByteArray.getElem_append_right (by simp [ByteArray.size_append, ByteArray.size_extract]; omega),
          ByteArray.getElem_extract, if_neg (by omega), cget_of_lt hj]
        simp only [ByteArray.size_append, ByteArray.size_extract]
        congr 1
        omega
  · rw [if_neg (by omega), cget_of_ge (b := dest) (by omega),
      cget_of_ge (b := src.copySlice so dest doff len) (by omega)]

/-- `b.extract i j` holds the bytes `i ..< j` (for `j ≤ b.size`). -/
theorem cget_extract {b : ByteArray} {i j k : Nat} (hj : j ≤ b.size) :
    cget (b.extract i j) k = if k < j - i then cget b (i + k) else 0 := by
  split
  · rw [cget_of_lt (by rw [ByteArray.size_extract]; omega), cget_of_lt (by omega),
      ByteArray.getElem_extract]
  · rw [cget_of_ge (by rw [ByteArray.size_extract]; omega)]

/-! ### The memory image of `linebuf` (`overlayCStr`) -/

theorem size_padZero (img : ByteArray) (n : Nat) : (padZero img n).size = max img.size n := by
  induction img using padZero.induct n with
  | case1 img h ih => rw [padZero, if_pos h, ih, ByteArray.size_push]; omega
  | case2 img h => rw [padZero, if_neg h]; omega

/-- Padding adds only bytes that read as NUL anyway. -/
theorem cget_padZero (img : ByteArray) (n j : Nat) : cget (padZero img n) j = cget img j := by
  induction img using padZero.induct n with
  | case1 img h ih =>
    rw [padZero, if_pos h, ih]
    by_cases hj : j < img.size
    · rw [cget_of_lt (by rw [ByteArray.size_push]; omega), cget_of_lt hj]
      simp [ByteArray.getElem_eq_getElem_data, ByteArray.data_push, Array.getElem_push_lt, hj]
    · rw [cget_of_ge (b := img) (by omega)]
      by_cases hj' : j = img.size
      · subst hj'
        rw [cget_of_lt (by rw [ByteArray.size_push]; omega)]
        simp only [ByteArray.getElem_eq_getElem_data, ByteArray.data_push]
        rw [Array.getElem_push]
        simp
      · exact cget_of_ge (by rw [ByteArray.size_push]; omega)
  | case2 img h => rw [padZero, if_neg h]

theorem size_overlayCStr (img s : ByteArray) :
    (overlayCStr img s).size = max img.size (s.size + 1) := by
  unfold overlayCStr
  rw [ByteArray.size_set!, size_copySlice (by omega) (by rw [size_padZero]; omega), size_padZero]

/-- A store into `linebuf`: the image holds the new string, its NUL, and
behind them the old bytes, untouched. -/
theorem cget_overlayCStr (img s : ByteArray) (j : Nat) :
    cget (overlayCStr img s) j =
      if j < s.size then cget s j else if j = s.size then 0 else cget img j := by
  unfold overlayCStr
  have hp := size_padZero img (s.size + 1)
  rw [cget_set!, size_copySlice (by omega) (by omega), cget_copySlice (by omega) (by omega)]
  by_cases h1 : j < s.size
  · rw [if_neg (by omega), if_pos ⟨Nat.zero_le _, by omega⟩, if_pos h1, Nat.zero_add, Nat.sub_zero]
  · by_cases h2 : j = s.size
    · rw [if_pos ⟨h2.symm, by omega⟩, if_neg h1, if_pos h2]
    · rw [if_neg (by omega), if_neg (by omega), if_neg h1, if_neg h2, cget_padZero]

/-- The C string of the image after a store is the stored value (for values
without NUL bytes): `linebuf.mem` and `linebuf` agree on the string. -/
theorem cstr_overlayCStr (img s : ByteArray) (h : ∀ i (hi : i < s.size), s[i] ≠ 0) :
    cstr (overlayCStr img s) = s := by
  have hl : cstrlenFrom (overlayCStr img s) 0 = s.size := by
    apply cstrlenFrom_eq
    · intro j hj
      rw [Nat.zero_add, cget_overlayCStr, if_pos hj, cget_of_lt hj]
      exact h j hj
    · rw [Nat.zero_add, cget_overlayCStr, if_neg (Nat.lt_irrefl _), if_pos rfl]
  have hsz := size_overlayCStr img s
  apply ByteArray.ext_cget
  · rw [cstr, cstrFrom_size _ _ (Nat.zero_le _), hl]
  · intro j hj
    rw [cstr, cstrFrom_size _ _ (Nat.zero_le _), hl] at hj
    rw [cstr, cget_cstrFrom (by rw [hl]; exact hj), Nat.zero_add, cget_overlayCStr, if_pos hj]

/-! ### `cutOut` (`CP(linebuf + dst, linebuf + src)`) -/

theorem size_cutOut (b : ByteArray) {d src e : Nat} (hd : d ≤ b.size) (hs : src ≤ e) (he : e ≤ b.size) :
    (cutOut b d src e).size = d + (e - src) := by
  simp only [cutOut, ByteArray.size_append, ByteArray.size_extract]
  omega

/-- Bytes of a concatenation. -/
theorem cget_append (a b : ByteArray) (j : Nat) :
    cget (a ++ b) j = if j < a.size then cget a j else cget b (j - a.size) := by
  by_cases hj : j < (a ++ b).size
  · rw [cget_of_lt hj]
    rw [ByteArray.size_append] at hj
    split
    · rename_i h1
      rw [cget_of_lt h1]
      exact ByteArray.getElem_append_left h1
    · rename_i h1
      rw [cget_of_lt (show j - a.size < b.size by omega)]
      exact ByteArray.getElem_append_right (by omega)
  · rw [cget_of_ge (by omega)]
    rw [ByteArray.size_append] at hj
    rw [if_neg (by omega), cget_of_ge (by omega)]

/-- The first `d` bytes are kept, the bytes `src ..< e` follow them. -/
theorem cget_cutOut (b : ByteArray) {d src e : Nat} (hd : d ≤ b.size) (hs : src ≤ e) (he : e ≤ b.size)
    (j : Nat) :
    cget (cutOut b d src e) j =
      if j < d then cget b j else if j < d + (e - src) then cget b (src + (j - d)) else 0 := by
  simp only [cutOut, cget_append, ByteArray.size_extract, cget_extract hd, cget_extract he]
  have : min d b.size - 0 = d := by omega
  rw [this]
  by_cases h1 : j < d
  · rw [if_pos h1, if_pos h1, if_pos (by omega), Nat.zero_add]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : j < d + (e - src)
    · rw [if_pos (by omega), if_pos h2]
    · rw [if_neg (by omega), if_neg h2]

/-- Split/concat: cutting a buffer at `i` and concatenating the two parts
gives the buffer back. -/
theorem extract_split (b : ByteArray) {i : Nat} (hi : i ≤ b.size) :
    b.extract 0 i ++ b.extract i b.size = b := by
  apply ByteArray.ext_cget
  · simp only [ByteArray.size_append, ByteArray.size_extract]; omega
  · intro j hj
    have := cget_cutOut b (d := i) (src := i) (e := b.size) hi hi (Nat.le_refl _) j
    simp only [cutOut] at this
    rw [this]
    simp only [ByteArray.size_append, ByteArray.size_extract] at hj
    split
    · rfl
    · rw [if_pos (by omega)]; congr 1; omega

end Vi
