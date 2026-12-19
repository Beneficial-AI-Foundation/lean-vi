import SPEC.ViSpec.SPECS_FOR_HUMANS.Correctness.FixesOfInheritedBugs
import PROOF.ViProofs.Lemmas.Bytes

namespace ViProofs.FixMaps
open Vi

def clean (f : ByteArray) : Prop :=
  f.size = 224 ∧ ∀ j, 216 ≤ j → j < 224 → cget f j = 0

theorem cleanStore (f : ByteArray) (base : Nat) (s : ByteArray)
    (hf : clean f) (hs : base + s.size ≤ 216) :
    clean (((List.range s.size).foldl (fun a i => a.set! (base + i) s[i]!) f).set!
      (base + s.size) 0) := by
  have loop (xs : List Nat) (h : ∀ i ∈ xs, i < s.size) (a : ByteArray) (ha : clean a) :
      clean (xs.foldl (fun b i => b.set! (base + i) s[i]!) a) := by
    induction xs generalizing a with
    | nil => exact ha
    | cons i xs ih =>
      apply ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
      refine ⟨by rw [ByteArray.size_set!, ha.1], ?_⟩
      intro j lo hi
      have := h i (by simp)
      rw [cget_set!, ite_eq_right (by omega), ha.2 j lo hi]
  have hc := loop (List.range s.size) (fun _ h => List.mem_range.mp h) f hf
  refine ⟨by rw [ByteArray.size_set!, hc.1], ?_⟩
  intro j lo hi
  rw [cget_set!, hc.2 j lo hi, ite_self]

theorem frameClean (l : ByteArray) (r : Option ByteArray)
    (hl : l.size ≤ 216) (hr : ∀ x, r = some x → x.size ≤ 104) :
    clean (mapFrame l r).1 := by
  have init : clean (ByteArray.mk (Array.replicate 224 0)) := by
    have sz : (ByteArray.mk (Array.replicate 224 0)).size = 224 := by simp [ByteArray.size]
    refine ⟨sz, ?_⟩
    intro j _ hi
    rw [cget_of_lt (by rw [sz]; exact hi), ByteArray.getElem_eq_getElem_data]
    simp
  have left := cleanStore _ 0 l init (by omega)
  cases r with
  | none =>
    have sz : max 224 (max (l.size + 1) (112 + 0 + 1)) = 224 := by omega
    simp only [mapFrame, Option.map_none, Option.getD_none, sz]
    exact left
  | some x =>
    have hx := hr x rfl
    have sz : max 224 (max (l.size + 1) (112 + x.size + 1)) = 224 := by omega
    simp only [mapFrame, Option.map_some, Option.getD_some, sz]
    exact cleanStore _ 112 x left (by omega)

theorem flag (l : ByteArray) (r : Option ByteArray) :
    (mapFrame l r).2 = false ↔
      (l.size ≤ 216 ∧ ∀ x, r = some x → x.size ≤ 104) ∧ (mapFrame l r).1[216]! = 0 := by
  cases r <;> simp [mapFrame] <;> omega

theorem extendKeys (b : Array Int) (n : Nat) :
    let a := n.fold (fun _ _ a => a.push 0) b
    a.size = b.size + n ∧ ∀ j, j < a.size →
      a[j]! = if j < b.size then b[j]! else 0 := by
  induction n with
  | zero =>
    simp only [Nat.fold_zero, Nat.add_zero]
    exact ⟨trivial, fun j hj => by simp [hj]⟩
  | succ n ih =>
    rw [Nat.fold_succ]
    let a := n.fold (fun _ _ a => a.push 0) b
    have sz : a.size = b.size + n := ih.1
    refine ⟨by rw [Array.size_push, sz, Nat.add_assoc], ?_⟩
    intro j hj
    rw [getElem!_pos (a.push 0) j hj, Array.getElem_push]
    by_cases h : j < a.size
    · rw [dite_eq_left h, ← getElem!_pos a j h, ih.2 j h]
    · rw [dite_eq_right h, ite_eq_right (by omega)]

end ViProofs.FixMaps
