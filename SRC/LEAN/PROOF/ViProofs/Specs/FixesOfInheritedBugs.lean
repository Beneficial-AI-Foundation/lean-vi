import SPEC.ViSpec.SPECS_FOR_HUMANS.Correctness.FixesOfInheritedBugs
import PROOF.ViProofs.Lemmas.Join
import PROOF.ViProofs.Lemmas.FixMaps
import PROOF.ViProofs.Lemmas.FixModels
import PROOF.ViProofs.Lemmas.FixRecLine
import PROOF.ViProofs.Lemmas.FixRecovery
import PROOF.ViProofs.Lemmas.FixSmall
namespace ViProofs

theorem joined_text_has_no_left_over_bytes : ViSpec.joined_text_has_no_left_over_bytes :=
  ⟨@Vi.cstr_lcatRaw, @Vi.cget_lcatRaw_ge, @Vi.lcatRawOriginal_empty⟩

section
open FixRecovery
open Vi (scrapStartBlock scrapMaxt BUFSIZ pastTempEnd_iff pastTempEnd_iff_lineBlock_lt)
open Vi.TempFile hiding BUFSIZ
theorem long_line_check_fires_exactly_past_the_end :
    ViSpec.long_line_check_fires_exactly_past_the_end :=
  ⟨pastTempEnd_iff, pastTempEnd_iff_lineBlock_lt⟩
end

section
open FixSmall
open Vi ViSpec
theorem hangup_line_keeps_what_you_typed : ViSpec.hangup_line_keeps_what_you_typed := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p t r n l h
    unfold hupLine at h
    dsimp only at h
    split at h <;> simp_all
    · rw [← h.2, ByteArray.size_append]
      exact h.1
    · rw [← h]
      simp only [ByteArray.size_append]
      assumption
  · intro p t r n h
    simp only [hupLine, ite_eq_right (Nat.not_lt.mpr h)]
  · intro p t r n h k
    simp only [hupLine, ite_eq_left h, ite_eq_right (Nat.not_lt.mpr k)]
  · intro p t r n h
    have k : n < (p ++ t ++ r).size + 2 := by
      simp only [ByteArray.size_append] at *
      omega
    simp only [hupLine, ite_eq_left k, ite_eq_left h]
end

section
open FixRecovery
open Vi (scrapStartBlock scrapMaxt BUFSIZ pastTempEnd_iff pastTempEnd_iff_lineBlock_lt)
open Vi.TempFile hiding BUFSIZ
theorem recovery_finds_the_end_of_the_text : ViSpec.recovery_finds_the_end_of_the_text := by
  refine ⟨fun _ => Nat.min_le_right _ _, ?_, ?_, ?_, ?_, ?_⟩
  · intro s _
    unfold scrapStartBlock
    simp only [start_shift, BUFSIZ]
    omega
  · intro s hs
    simp only [scrapStartBlock, start_shift, BLKMSK]
    rw [show (0o77777 : Nat) = 2^15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    change min (s / 1024) 32767 = s / 1024 % 32768
    omega
  · intro b c p hb hc he hp ho
    have hu := original_bound b c
    change b ≤ 32767 at hb
    change c < 2048 at hc
    rw [Nat.shiftRight_eq_div_pow] at hp
    change p / 1024 = b at hp
    rw [lineOff_eq] at ho
    simp only [scrapMaxt, SHFT, Nat.shiftRight_zero, capped]
    rw [rounded _ (by omega)]
    omega
  · intro b c hb hc
    have hu := original_bound b c
    change b ≤ 32767 at hb
    change c < 2048 at hc
    simp only [scrapMaxt, SHFT, Nat.shiftRight_zero, capped]
    rw [rounded _ (by omega), rounded _ (by omega)]
    omega
  · intro b c _ hc h
    simp only [scrapMaxt, SHFT, Nat.shiftRight_zero]
    rcases h with h | h
    · rw [Nat.min_eq_left (show c ≤ OFFMSK by change c ≤ 1023; omega), Nat.max_self]
    · change c < 2048 at hc
      have base : b <<< OFFBTS = 2^11 * (b / 2) := by
        rw [Nat.shiftLeft_eq]
        change b * 1024 = 2048 * (b / 2)
        omega
      rw [capped, base, ← Nat.two_pow_add_eq_or_of_lt (i := 11) hc]
      change max (2048 * (b / 2) + c) _ &&& _ = _
      rw [Nat.max_eq_left (by omega)]
end

section
open FixSmall
open Vi ViSpec
theorem move_marks_no_line_before_the_table : ViSpec.move_marks_no_line_before_the_table := by
  constructor
  · intro a b d z x ha hb h
    simp [moveMarkTarget] at h
    split at h <;> omega
  · intro a b d z h
    simp [moveMarkTarget, h]
end

section
open FixSmall
open Vi ViSpec
theorem shift_width_steps_to_the_tab_stops : ViSpec.shift_width_steps_to_the_tab_stops := by
  refine ⟨backPositive, ?_, ?_, fun _ => rfl, fun _ => rfl⟩
  · intro sw i hs hi
    have h := Int.emod_add_mul_ediv (-i) sw
    have := Int.mul_nonneg (Int.le_of_lt hs)
      (Int.ediv_nonneg (show 0 ≤ -i by omega) (Int.le_of_lt hs))
    rw [← Int.tmod_eq_emod_of_nonneg (by omega), Int.neg_tmod] at h
    simp only [backtabCol, beq_iff_eq, show sw ≠ 0 by omega, ite_false]
    split <;> omega
  · intro sw c hs hc
    simp only [ctrlTIndent, beq_iff_eq, show sw ≠ 0 by omega, ite_false]
    rw [backPositive sw _ hs (by omega), Int.add_sub_cancel,
      Int.add_ediv_of_dvd_right (Int.dvd_refl sw), Int.ediv_self (by omega)]
end

section
open FixMaps
open Vi
theorem mapping_check_passes_exactly_for_short_sides :
    ViSpec.mapping_check_passes_exactly_for_short_sides := by
  have read (f : ByteArray) (h : clean f) (j : Nat) (lo : 216 ≤ j) (hi : j < 224) :
      f[j]! = 0 := by
    have hj : j < f.size := by rw [h.1]; exact hi
    rw [getElem!_pos f j hj, ← cget_of_lt hj, h.2 j lo hi]
  constructor
  · intro l r
    rw [flag]
    exact ⟨And.left, fun h => ⟨h, read _ (frameClean l r h.1 h.2) 216 (Nat.le_refl _) (by decide)⟩⟩
  · intro l r h
    obtain ⟨hl, hr⟩ := ((flag l r).mp h).1
    have hc := frameClean l r hl hr
    exact ⟨hc.1, read _ hc⟩
end

section
open FixSmall
open Vi ViSpec
theorem scroll_count_does_not_wrap : ViSpec.scroll_count_does_not_wrap := by
  unfold ViSpec.scroll_count_does_not_wrap addCount
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> omega
end

section
open FixSmall
open Vi ViSpec
theorem register_run_stays_within_2056_bytes : ViSpec.register_run_stays_within_2056_bytes := by
  constructor
  · rintro n ⟨p, t⟩ st b hn hp h
    simp only [regbufStep, Bool.and_eq_true, decide_eq_true_eq] at h
    dsimp only at hp
    split at h
    · contradiction
    · split at h <;> cases h <;> simp only [ByteArray.size_push, ByteArray.size_append,
        ByteArray.size_extract] at * <;> omega
  · intro n p b t h
    simp only [regbufStep, regbufStepOriginal, ite_eq_right (Nat.not_le.mpr h)]
    split <;> rfl
end

section
open FixSmall
open Vi ViSpec
theorem kept_window_starts_inside_the_table : ViSpec.kept_window_starts_inside_the_table := by
  constructor
  · intro r d a z n v m h
    simp [fixupRedraw] at h ⊢
    omega
  · intro r d a z n v m h
    simp only [fixupRedraw] at h
    simp [fixupRedraw, fixupRedrawOriginal, show ¬ r + (d - a) > d - z by omega]
end

section
open FixSmall
open Vi ViSpec
theorem change_keeps_only_the_rest_of_the_line : ViSpec.change_keeps_only_the_rest_of_the_line := by
  constructor
  · intro b i
    rw [changeTail, suffix _ _ (Nat.min_le_right _ _), cstr, cstrFrom,
      ByteArray.extract_extract]
    simp only [Nat.zero_add, Nat.min_self]
    by_cases h : i ≤ cstrlenFrom b 0
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right (by omega), ByteArray.extract_same, eq_comm,
        ByteArray.extract_eq_empty_iff]
      omega
  · intro b i h
    rw [changeTail, Nat.min_eq_left h]
end

section
open FixModels
open Vi ViSpec
theorem paging_keeps_the_current_line_in_the_buffer :
    ViSpec.paging_keeps_the_current_line_in_the_buffer := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s addr negative zero one dol tildeRow landing h
    unfold pageFwdModel
    split
    · exact h
    next allowed =>
      simp [pageFwdRefused] at allowed
      have lt : addr < dol := by omega
      cases tildeRow <;> simp [vzopVisual, Char.toNat, allowed.1.2, Int.not_le.mpr lt]
  · intro s addr odot zero one dol tildeRow rounds h
    induction rounds generalizing s addr with
    | nil => exact h
    | cons round rest ih =>
      obtain ⟨row, landing⟩ := round
      rw [pageBackModel]
      split
      · exact h
      next allowed =>
        simp [pageBackRefused] at allowed
        have safe : ¬ addr - row - 1 < one := by omega
        simp [vzopVisual, Char.toNat, safe]
        split
        · exact ih ⟨landing, landing⟩ (addr - 1) rfl
        · rfl
  · exact ⟨⟨1, 1⟩, 3, 0, 1, 3, false, 3, rfl, by decide⟩
  · exact ⟨⟨3, 3⟩, 1, 3, 0, 1, 3, false, [(0, 1)], rfl, by decide⟩

-- Every edit starts by clearing the previous state, so only the last edit matters.
end

section
open FixModels
open Vi ViSpec
theorem no_write_over_a_partly_read_file : ViSpec.no_write_over_a_partly_read_file := by
  intro edits c t
  rw [readState]
  cases incompleteFile edits <;> cases t <;>
    (apply Bool.eq_iff_iff.mpr <;> simp [partialWriteRefused, and_assoc, Prod.ext_iff])
end

section
open FixRecLine
open Vi ViSpec
theorem recovered_line_is_complete : ViSpec.recovered_line_is_complete := by
  intro f a fuel
  rw [bytes_list, recoverLine, go_spec]
  rfl
end

section
open FixMaps
open Vi
theorem mapping_lookahead_keeps_every_key : ViSpec.mapping_lookahead_keeps_every_key := by
  intro b i v
  let a := (i + 1 - b.size).fold (fun _ _ a => a.push 0) b
  have ext := extendKeys b (i + 1 - b.size)
  have sz : a.size = max b.size (i + 1) := by rw [show a.size = _ from ext.1]; omega
  have hi : i < a.size := by omega
  have store : bset b i v = a.set i v hi := by
    change a.set! i v = _
    rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds, dite_eq_left hi]
  rw [store, Array.size_set]
  have other (j : Nat) (hj : j < a.size) (hne : j ≠ i) :
      (a.set i v hi)[j]! = if j < b.size then b[j]! else 0 := by
    rw [getElem!_pos (a.set i v hi) j (by simpa using hj), Array.getElem_set_ne hi hj (Ne.symm hne),
      ← getElem!_pos a j hj, ext.2 j hj]
  refine ⟨sz, ?_, ?_, ?_⟩
  · rw [getElem!_pos (a.set i v hi) i (by simpa using hi), Array.getElem_set_self]
  · intro j hj hne
    rw [other j (by omega) hne, ite_eq_left hj]
  · intro j lo lt
    rw [other j (by omega) (by omega), ite_eq_right (by omega)]
end

end ViProofs
