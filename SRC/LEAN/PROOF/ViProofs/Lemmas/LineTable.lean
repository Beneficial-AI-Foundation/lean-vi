import SPEC.ViSpec.Definitions.LineListModel
import SPEC.ViSpec.Definitions.Marks


set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Vi.LineTable

theorem getD_setIfInBounds (a : Array Nat) (j v i : Nat) :
    (a.setIfInBounds j v).getD i 0 = if j = i ∧ j < a.size then v else a.getD i 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h1 : j = i
  · subst h1
    by_cases h2 : j < a.size
    · simp [h2]
    · simp only [h2, if_false, true_and, if_true]
      rw [Array.getElem?_eq_none (by omega)]
  · simp [h1]

/-- Arrays of the same size with the same entries (`getD`) are equal. -/
theorem ext_getD {a b : Array Nat} (hs : a.size = b.size) (h : ∀ i < a.size, a.getD i 0 = b.getD i 0) :
    a = b := by
  apply Array.ext hs
  intro i h1 h2
  have := h i h1
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2,
    Option.getD_some] at this
  exact this

@[simp] theorem size_reverseRange (a : Array Nat) (lo hi : Nat) :
    (reverseRange a lo hi).size = a.size := by
  induction a, lo, hi using reverseRange.induct with
  | case1 a lo hi h t ih => rw [reverseRange, if_pos h]; dsimp only; rw [ih]; simp
  | case2 a lo hi h => rw [reverseRange, if_neg h]

/-- `reverseRange` reverses the entries `lo ..< hi` and leaves all others. -/
theorem getD_reverseRange (a : Array Nat) (lo hi : Nat) (hhi : hi ≤ a.size) (i : Nat) :
    (reverseRange a lo hi).getD i 0 = if lo ≤ i ∧ i < hi then a.getD (lo + hi - 1 - i) 0 else a.getD i 0 := by
  induction a, lo, hi using reverseRange.induct generalizing i with
  | case1 a lo hi h t ih =>
    rw [reverseRange, if_pos h]
    dsimp only
    rw [ih (by simp; omega)]
    simp only [Array.set!_eq_setIfInBounds, getD_setIfInBounds, Array.size_setIfInBounds, t]
    repeat' split
    all_goals first
      | rfl
      | (exfalso; omega)
      | (congr 1; omega)
  | case2 a lo hi h =>
    rw [reverseRange, if_neg h]
    split
    · congr 1; omega
    · rfl

/-! ### Block swap (`delete`, `move1`, `undo`) -/

@[simp] theorem size_rotate (a : Array Nat) (lo mid hi : Nat) : (rotate a lo mid hi).size = a.size := by
  simp [rotate]

/-- `rotate a lo mid hi` swaps the blocks `lo ..< mid` and `mid ..< hi`: the
entries `mid ..< hi` move to `lo`, the entries `lo ..< mid` follow them, all
entries outside `lo ..< hi` are unchanged. -/
theorem getD_rotate (a : Array Nat) {lo mid hi : Nat} (h1 : lo ≤ mid) (h2 : mid ≤ hi) (h3 : hi ≤ a.size)
    (i : Nat) :
    (rotate a lo mid hi).getD i 0 =
      if lo ≤ i ∧ i < hi then
        (if i < lo + (hi - mid) then a.getD (mid + (i - lo)) 0 else a.getD (i - (hi - mid)) 0)
      else a.getD i 0 := by
  unfold rotate
  have hs1 : hi ≤ (reverseRange (reverseRange a lo mid) mid hi).size := by simp; omega
  have hs2 : hi ≤ (reverseRange a lo mid).size := by simp; omega
  have hs3 : mid ≤ a.size := by omega
  simp only [getD_reverseRange _ _ _ hs1, getD_reverseRange _ _ _ hs2, getD_reverseRange _ _ _ hs3]
  repeat' split
  all_goals first
    | rfl
    | (exfalso; omega)
    | (congr 1; omega)

theorem getD_append (a b : Array Nat) (i : Nat) :
    (a ++ b).getD i 0 = if i < a.size then a.getD i 0 else b.getD (i - a.size) 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append]
  split <;> rfl

theorem getD_extract (a : Array Nat) {s e : Nat} (he : e ≤ a.size) (i : Nat) :
    (a.extract s e).getD i 0 = if i < e - s then a.getD (s + i) 0 else 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  have : min e a.size = e := by omega
  rw [this]
  split <;> rfl

theorem size_extract' (a : Array Nat) {s e : Nat} (he : e ≤ a.size) : (a.extract s e).size = e - s := by
  simp [Array.size_extract]; omega

/-- Flattening law of the block swap (`Array.toList_append` /
`Array.toList_extract` give the list form). -/
theorem rotate_eq (a : Array Nat) {lo mid hi : Nat} (h1 : lo ≤ mid) (h2 : mid ≤ hi) (h3 : hi ≤ a.size) :
    rotate a lo mid hi = a.extract 0 lo ++ a.extract mid hi ++ a.extract lo mid ++ a.extract hi a.size := by
  apply ext_getD (by simp [Array.size_append, size_extract' a h3, size_extract' a (Nat.le_refl _),
    size_extract' a (show lo ≤ a.size by omega), size_extract' a (show mid ≤ a.size by omega)]; omega)
  intro i hi
  simp only [size_rotate] at hi
  rw [getD_rotate a h1 h2 h3]
  simp only [getD_append, Array.size_append, size_extract' a h3, size_extract' a (Nat.le_refl _),
    size_extract' a (show lo ≤ a.size by omega), size_extract' a (show mid ≤ a.size by omega),
    getD_extract a h3, getD_extract a (Nat.le_refl _), getD_extract a (show lo ≤ a.size by omega),
    getD_extract a (show mid ≤ a.size by omega)]
  generalize Array.getD a = g
  repeat' split
  all_goals first
    | rfl
    | (exfalso; omega)
    | (congr 1; omega)

/-- The block swap is undone by the block swap of the exchanged sizes: this
is what makes `undo` of `delete`/`move` (and `undo` of `undo`) restore the
line table. -/
theorem rotate_rotate (a : Array Nat) {lo mid hi : Nat} (h1 : lo ≤ mid) (h2 : mid ≤ hi) (h3 : hi ≤ a.size) :
    rotate (rotate a lo mid hi) lo (lo + (hi - mid)) hi = a := by
  apply ext_getD (by simp)
  intro i _
  have hs : hi ≤ (rotate a lo mid hi).size := by simp; omega
  simp only [getD_rotate _ (show lo ≤ lo + (hi - mid) by omega) (show lo + (hi - mid) ≤ hi by omega) hs,
    getD_rotate _ h1 h2 h3]
  repeat' split
  all_goals first
    | rfl
    | (exfalso; omega)
    | (congr 1; omega)

/-- `delete` followed by the restoring step of `undo` gives back the line
table.  `delete` (with undo saving, ex_cmdsub.c:197-205) moves the lines
`a1 ..= a2` behind `dol` (`rotate a a1 (a2+1) (dol+1)`, then
`dol -= a2 - a1 + 1`); `undo` puts the saved lines `dol'+1 ..= unddol` back
before `unddel + 1 = a1` (`rotate _ a1 (dol'+1) (unddol+1)`, ex_cmdsub.c:
1123-1127), with `unddol = dol` (`squish` at the start of `delete`). -/
theorem undo_delete_table (a : Array Nat) {a1 a2 dol : Nat} (h0 : 1 ≤ a1) (h1 : a1 ≤ a2) (h2 : a2 ≤ dol)
    (h3 : dol < a.size) :
    rotate (rotate a a1 (a2 + 1) (dol + 1)) a1 (dol - (a2 + 1 - a1) + 1) (dol + 1) = a := by
  have := rotate_rotate a (lo := a1) (mid := a2 + 1) (hi := dol + 1) (by omega) (by omega) (by omega)
  rwa [show a1 + (dol + 1 - (a2 + 1)) = dol - (a2 + 1 - a1) + 1 by omega] at this

/-- `undo` is its own inverse on the line table: each `undo` step is a block
swap and the next `undo` swaps the blocks back (`u` `u` after a `delete`, a
`move` or an `undo`). -/
theorem rotate_involutive_step (a : Array Nat) {lo mid hi : Nat} (h1 : lo ≤ mid) (h2 : mid ≤ hi)
    (h3 : hi ≤ a.size) :
    rotate (rotate (rotate a lo mid hi) lo (lo + (hi - mid)) hi) lo mid hi = rotate a lo mid hi := by
  rw [rotate_rotate a h1 h2 h3]

/-! ### Opening a slot (`append`) and copying down (`squish`, `delete`) -/

@[simp] theorem size_shiftUp (t : Array Nat) (lo p : Nat) : (shiftUp t lo p).size = t.size := by
  induction t, p using shiftUp.induct lo with
  | case1 t p h ih => rw [shiftUp, if_pos h, ih]; simp
  | case2 t p h => rw [shiftUp, if_neg h]

theorem getD_shiftUp (t : Array Nat) (lo p : Nat) (hp : p < t.size) (i : Nat) :
    (shiftUp t lo p).getD i 0 = if lo < i ∧ i ≤ p then t.getD (i - 1) 0 else t.getD i 0 := by
  induction t, p using shiftUp.induct lo generalizing i with
  | case1 t p h ih =>
    rw [shiftUp, if_pos h, ih (by simp; omega)]
    simp only [Array.set!_eq_setIfInBounds, getD_setIfInBounds, Array.size_setIfInBounds]
    generalize Array.getD t = g
    repeat' split
    all_goals first
      | rfl
      | (exfalso; omega)
      | (congr 1; omega)
  | case2 t p h =>
    rw [shiftUp, if_neg h, if_neg (by omega)]

@[simp] theorem size_openSlot (t : Array Nat) (rdot top : Nat) : (openSlot t rdot top).size = t.size := by
  simp [openSlot]

/-- `append` opens a zero entry at `rdot`; the entries `rdot ..< top` move up
by one into the free slot `top`; everything else is unchanged. -/
theorem getD_openSlot (t : Array Nat) {rdot top : Nat} (h1 : rdot ≤ top) (h2 : top < t.size) (i : Nat) :
    (openSlot t rdot top).getD i 0 =
      if i = rdot then 0 else if rdot < i ∧ i ≤ top then t.getD (i - 1) 0 else t.getD i 0 := by
  simp only [openSlot, Array.set!_eq_setIfInBounds, getD_setIfInBounds, size_shiftUp, getD_shiftUp t rdot top h2]
  generalize Array.getD t = g
  repeat' split
  all_goals first
    | rfl
    | (exfalso; omega)
    | (congr 1; omega)

/-- Flattening law of `append`'s slot opening. -/
theorem openSlot_eq (t : Array Nat) {rdot top : Nat} (h1 : rdot ≤ top) (h2 : top < t.size) :
    openSlot t rdot top = t.extract 0 rdot ++ #[0] ++ t.extract rdot top ++ t.extract (top + 1) t.size := by
  have e1 := size_extract' t (s := 0) (e := rdot) (by omega)
  have e2 := size_extract' t (s := rdot) (e := top) (by omega)
  have e3 := size_extract' t (s := top + 1) (e := t.size) (Nat.le_refl _)
  apply ext_getD (by simp only [size_openSlot, Array.size_append, e1, e2, e3, List.size_toArray,
    List.length_cons, List.length_nil]; omega)
  intro i hi
  simp only [size_openSlot] at hi
  rw [getD_openSlot t h1 h2]
  simp only [getD_append, Array.size_append, e1, e2, e3, List.size_toArray, List.length_cons,
    List.length_nil, getD_extract t (show rdot ≤ t.size by omega), getD_extract t (show top ≤ t.size by omega),
    getD_extract t (Nat.le_refl _)]
  generalize Array.getD t = g
  repeat' split
  all_goals first
    | rfl
    | (exfalso; omega)
    | (congr 1; omega)
    | simp_all
    | (simp_all; omega)

@[simp] theorem size_copyDown (t : Array Nat) (p q stop : Nat) : (copyDown t p q stop).size = t.size := by
  induction t, p, q using copyDown.induct stop with
  | case1 t p q t' h ih => rw [copyDown]; rw [if_pos h, ih]; simp [t']
  | case2 t p q h => rw [copyDown]; rw [if_neg h]; simp

/-- Ascending copy: the entries `q ..< stop` are copied down to `p ..`
(`p ≤ q`, overlapping allowed: the C loop reads every source entry before it
is overwritten); every other entry is unchanged. -/
theorem getD_copyDown (t : Array Nat) {p q stop : Nat} (hpq : p ≤ q) (hq : q < stop) (hs : stop ≤ t.size)
    (i : Nat) :
    (copyDown t p q stop).getD i 0 =
      if p ≤ i ∧ i < p + (stop - q) then t.getD (q + (i - p)) 0 else t.getD i 0 := by
  induction t, p, q using copyDown.induct stop generalizing i with
  | case1 t p q t' h ih =>
    rw [copyDown]; rw [if_pos h, ih (by omega) (by omega) (by simp [t']; omega)]
    simp only [t', Array.set!_eq_setIfInBounds, getD_setIfInBounds]
    generalize Array.getD t = g
    repeat' split
    all_goals first
      | rfl
      | (exfalso; omega)
      | (congr 1; omega)
  | case2 t p q h =>
    rw [copyDown]; rw [if_neg h]
    simp only [Array.set!_eq_setIfInBounds, getD_setIfInBounds]
    generalize Array.getD t = g
    repeat' split
    all_goals first
      | rfl
      | (exfalso; omega)
      | (congr 1; omega)

/-- Inserting a line and deleting it again without undo saving (`append`,
then `delete` with `FIXUNDO` off: `do *a1++ = *a2++; while (a2 <= a3)` with
`a3 = truedol`) restores every entry below the slot that `append` consumed;
that slot keeps a stale copy of the last entry. -/
theorem delete_after_insert (t : Array Nat) {rdot top : Nat} (h1 : rdot ≤ top) (h2 : top < t.size) (v : Nat) :
    let t' := (openSlot t rdot top).setIfInBounds rdot v
    let t'' := copyDown t' rdot (rdot + 1) (top + 1)
    t''.size = t.size ∧ ∀ i < top, t''.getD i 0 = t.getD i 0 := by
  intro t' t''
  refine ⟨by simp [t'', t'], ?_⟩
  intro i hi
  by_cases hrt : rdot < top
  · simp only [t'', t']
    rw [getD_copyDown _ (by omega) (by omega) (by simp; omega)]
    simp only [Array.set!_eq_setIfInBounds, getD_setIfInBounds, size_openSlot, getD_openSlot t h1 h2]
    generalize Array.getD t = g
    repeat' split
    all_goals first
      | rfl
      | (exfalso; omega)
      | (congr 1; omega)
  · -- rdot = top: the slot is the last entry, only it is rewritten
    have hrt' : rdot = top := by omega
    subst hrt'
    simp only [t'', t']
    rw [copyDown, if_neg (by omega)]
    simp only [Array.set!_eq_setIfInBounds, getD_setIfInBounds, size_openSlot, getD_openSlot t h1 h2]
    generalize Array.getD t = g
    repeat' split
    all_goals first
      | rfl
      | (exfalso; omega)
      | (congr 1; omega)

/-! ### The global-command mark bit -/

/-- `move1` clears the mark bit of `lo ..= hi` and nothing else. -/
theorem getD_clearMarks (t : Array Nat) (lo hi i : Nat) :
    (clearMarks t lo hi).getD i 0 =
      if lo ≤ i ∧ i ≤ hi then t.getD i 0 - t.getD i 0 % 2 else t.getD i 0 := by
  induction t, lo using clearMarks.induct hi generalizing i with
  | case1 t lo h ih =>
    rw [clearMarks, if_pos h, ih]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
    by_cases h1 : lo = i
    · subst h1
      by_cases h2 : lo < t.size
      · simp [Array.getElem?_eq_getElem h2, h]; intro; omega
      · simp [Array.getElem?_eq_none (show t.size ≤ lo by omega), h]
    · rw [if_neg h1]
      repeat' split
      all_goals first
        | rfl
        | (exfalso; omega)
  | case2 t lo h =>
    rw [clearMarks, if_neg h, if_neg (by omega)]

@[simp] theorem size_clearMarks (t : Array Nat) (lo hi : Nat) : (clearMarks t lo hi).size = t.size := by
  induction t, lo using clearMarks.induct hi with
  | case1 t lo h ih => rw [clearMarks, if_pos h, ih]; simp
  | case2 t lo h => rw [clearMarks, if_neg h]

/-! ### Marks (`getmark`): resolution by line value -/

/-- `findLine` returns the first matching index in `addr ..= d`. -/
theorem findLine_eq_some {ft : Array Nat} {v addr d k : Nat} (h1 : addr ≤ k) (h2 : k ≤ d)
    (hk : clr ft k = v) (hfirst : ∀ j, addr ≤ j → j < k → clr ft j ≠ v) :
    findLine ft v addr d = some k := by
  induction addr using findLine.induct ft v d with
  | case1 x hx e hm =>
    rw [findLine, if_pos hx]
    simp only [e] at hm
    rw [if_pos hm]
    rw [beq_iff_eq] at hm
    by_cases hxk : x = k
    · rw [hxk]
    · exfalso
      exact hfirst x (Nat.le_refl _) (by omega) hm.symm
  | case2 x hx e hm ih =>
    rw [findLine, if_pos hx]
    simp only [e] at hm
    rw [if_neg hm]
    by_cases hxk : x = k
    · subst hxk
      exfalso; rw [beq_iff_eq] at hm; exact hm hk.symm
    · exact ih (by omega) (fun j hj1 hj2 => hfirst j (by omega) hj2)
  | case3 x hx =>
    omega

/-- `findLine` fails when no entry of `addr ..= d` matches. -/
theorem findLine_eq_none {ft : Array Nat} {v addr d : Nat}
    (h : ∀ j, addr ≤ j → j ≤ d → clr ft j ≠ v) : findLine ft v addr d = none := by
  induction addr using findLine.induct ft v d with
  | case1 x hx e hm =>
    exfalso
    simp only [e] at hm
    rw [beq_iff_eq] at hm
    exact h x (Nat.le_refl _) hx hm.symm
  | case2 x hx e hm ih =>
    rw [findLine, if_pos hx]
    simp only [e] at hm
    rw [if_neg hm]
    exact ih (fun j hj1 hj2 => h j (by omega) hj2)
  | case3 x hx =>
    rw [findLine, if_neg hx]

theorem findLine_of_resolves {ft : Array Nat} {v dol p : Nat} (h : Resolves ft v dol p) :
    findLine ft v 1 dol = some p :=
  findLine_eq_some h.1 h.2.1 h.2.2.1 h.2.2.2

/-- Mark relocation by `delete` (with undo saving, `rotate a a1 (a2+1)
(dol+1)` and `dol' = dol - (a2 - a1 + 1)`): a mark on a line outside the
deleted range still resolves to that same line — same index before the
range, shifted down by the number of deleted lines behind it. -/
theorem mark_survives_delete (a : Array Nat) {a1 a2 dol v p : Nat} (h0 : 1 ≤ a1) (h1 : a1 ≤ a2)
    (h2 : a2 ≤ dol) (h3 : dol < a.size) (hr : Resolves a v dol p) (hp : p < a1 ∨ a2 < p) :
    findLine (rotate a a1 (a2 + 1) (dol + 1)) v 1 (dol - (a2 + 1 - a1)) =
      some (if p < a1 then p else p - (a2 + 1 - a1)) := by
  obtain ⟨hp1, hp2, hpv, hfirst⟩ := hr
  have hg := getD_rotate a (lo := a1) (mid := a2 + 1) (hi := dol + 1) (by omega) (by omega) (by omega)
  apply findLine_eq_some
  · split <;> omega
  · split <;> omega
  · unfold clr at hpv ⊢
    rw [hg]
    split
    · rw [if_neg (by omega)]; exact hpv
    · rw [if_pos (by omega), if_pos (by omega)]
      rw [show a2 + 1 + (p - (a2 + 1 - a1) - a1) = p by omega]; exact hpv
  · intro j hj1 hj2
    unfold clr at hfirst ⊢
    rw [hg]
    split
    · split
      · rw [show a2 + 1 + (j - a1) = j + (a2 + 1 - a1) by omega]
        apply hfirst _ (by omega)
        split at hj2 <;> omega
      · exfalso; split at hj2 <;> omega
    · apply hfirst j hj1
      split at hj2 <;> omega

/-- A mark on a deleted line does not resolve after the `delete` (`getmark`
fails: "Undefined mark referenced"), provided the line's value occurs
nowhere else in the buffer (temp-file addresses are unique per stored line). -/
theorem mark_lost_delete (a : Array Nat) {a1 a2 dol v p : Nat} (h0 : 1 ≤ a1) (h1 : a1 ≤ a2)
    (h2 : a2 ≤ dol) (h3 : dol < a.size) (hp1 : a1 ≤ p) (hp2 : p ≤ a2) (hpv : clr a p = v)
    (huniq : ∀ j, 1 ≤ j → j ≤ dol → clr a j = v → j = p) :
    findLine (rotate a a1 (a2 + 1) (dol + 1)) v 1 (dol - (a2 + 1 - a1)) = none := by
  have hg := getD_rotate a (lo := a1) (mid := a2 + 1) (hi := dol + 1) (by omega) (by omega) (by omega)
  apply findLine_eq_none
  intro j hj1 hj2 hjv
  unfold clr at hjv huniq
  rw [hg] at hjv
  split at hjv
  · split at hjv
    · have := huniq _ (by omega) (by omega) hjv; omega
    · omega
  · have := huniq j hj1 (by omega) hjv; omega

/-- ... and `undo` brings it back: after the restoring block swap of `undo`
the mark resolves to its original line again. -/
theorem mark_restored_undo (a : Array Nat) {a1 a2 dol v p : Nat} (h0 : 1 ≤ a1) (h1 : a1 ≤ a2)
    (h2 : a2 ≤ dol) (h3 : dol < a.size) (hr : Resolves a v dol p) :
    findLine (rotate (rotate a a1 (a2 + 1) (dol + 1)) a1 (dol - (a2 + 1 - a1) + 1) (dol + 1)) v 1 dol =
      some p := by
  rw [undo_delete_table a h0 h1 h2 h3]
  exact findLine_of_resolves hr

/-- Mark relocation by `move` (`move1` without copy, target `adt` before the
range: `rotate (adt+1) ad1 (ad2+1)`; all lines stay in `1 ..= dol`): a mark
follows its line to the new position, provided the value occurs only once
in the buffer. -/
theorem mark_follows_move (a : Array Nat) {lo mid hi dol v p : Nat} (h0 : 1 ≤ lo) (h1 : lo ≤ mid)
    (h2 : mid ≤ hi) (h3 : hi ≤ dol + 1) (h4 : dol < a.size) (hp1 : 1 ≤ p) (hp2 : p ≤ dol)
    (hpv : clr a p = v) (huniq : ∀ j, 1 ≤ j → j ≤ dol → clr a j = v → j = p) :
    findLine (rotate a lo mid hi) v 1 dol =
      some (if p < lo ∨ hi ≤ p then p else if p < mid then p + (hi - mid) else p - (mid - lo)) := by
  have hg := getD_rotate a (lo := lo) (mid := mid) (hi := hi) h1 h2 (by omega)
  apply findLine_eq_some
  · split
    · exact hp1
    · split <;> omega
  · split
    · exact hp2
    · split <;> omega
  · unfold clr at hpv ⊢
    rw [hg]
    split
    · rw [if_neg (by omega)]; exact hpv
    · split
      · rw [if_pos (by omega), if_neg (by omega)]
        rw [show p + (hi - mid) - (hi - mid) = p by omega]; exact hpv
      · rw [if_pos (by omega), if_pos (by omega)]
        rw [show mid + (p - (mid - lo) - lo) = p by omega]; exact hpv
  · intro j hj1 hj2 hjv
    have hjd : j ≤ dol := by
      split at hj2
      · omega
      · split at hj2 <;> omega
    unfold clr at huniq hjv
    rw [hg] at hjv
    split at hjv
    · split at hjv
      · have := huniq _ (by omega) (by omega) hjv
        split at hj2
        · omega
        · split at hj2 <;> omega
      · have := huniq _ (by omega) (by omega) hjv
        split at hj2
        · omega
        · split at hj2 <;> omega
    · have := huniq j hj1 hjd hjv
      split at hj2
      · omega
      · split at hj2 <;> omega

/-- Mark relocation by `append`: after the slot opening at `rdot` (`dot + 1`,
`rdot ≤ dol + 1`) and `putmark` storing the new line's address `w` there, a
mark on an old line resolves to the same line, one further down when it was
at or behind `rdot`.  (The free slot `top = truedol + 1` lies behind the
buffer, `dol < top`; the new address differs from the mark's value.) -/
theorem mark_follows_append (t : Array Nat) {rdot top dol v p w : Nat} (h0 : 1 ≤ rdot)
    (h1 : rdot ≤ dol + 1) (h2 : dol < top) (h3 : top < t.size) (hp1 : 1 ≤ p) (hp2 : p ≤ dol)
    (hpv : clr t p = v) (huniq : ∀ j, 1 ≤ j → j ≤ dol → clr t j = v → j = p) (hw : w - w % 2 ≠ v) :
    findLine ((openSlot t rdot top).setIfInBounds rdot w) v 1 (dol + 1) =
      some (if p < rdot then p else p + 1) := by
  have hg := getD_openSlot t (rdot := rdot) (top := top) (by omega) h3
  have hs : rdot < (openSlot t rdot top).size := by simp; omega
  have key : ∀ j, (((openSlot t rdot top).setIfInBounds rdot w).getD j 0) =
      if j = rdot then w else (openSlot t rdot top).getD j 0 := by
    intro j
    rw [getD_setIfInBounds]
    by_cases hj : rdot = j
    · subst hj; rw [if_pos ⟨rfl, hs⟩, if_pos rfl]
    · rw [if_neg (by omega), if_neg (Ne.symm hj)]
  apply findLine_eq_some
  · split <;> omega
  · split <;> omega
  · unfold clr at hpv ⊢
    rw [key, hg]
    split
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact hpv
    · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      rw [show p + 1 - 1 = p by omega]; exact hpv
  · intro j hj1 hj2 hjv
    unfold clr at huniq hjv
    rw [key, hg] at hjv
    by_cases hjr : j = rdot
    · rw [if_pos hjr] at hjv; exact hw hjv
    · rw [if_neg hjr, if_neg hjr] at hjv
      by_cases hr : rdot < j ∧ j ≤ top
      · rw [if_pos hr] at hjv
        have := huniq (j - 1) (by omega) (by split at hj2 <;> omega) hjv
        split at hj2 <;> omega
      · rw [if_neg hr] at hjv
        have := huniq j hj1 (by split at hj2 <;> omega) hjv
        split at hj2 <;> omega

end Vi.LineTable
