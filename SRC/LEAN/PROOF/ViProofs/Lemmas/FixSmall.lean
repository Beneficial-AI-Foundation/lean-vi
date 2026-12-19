import SPEC.ViSpec.SPECS_FOR_HUMANS.Correctness.FixesOfInheritedBugs
import PROOF.ViProofs.Lemmas.Bytes

namespace ViProofs.FixSmall
open Vi ViSpec

theorem backPositive (sw i : Int) (hs : 0 < sw) (hi : 0 < i) :
    backtabCol sw i = sw * ((i - 1) / sw) := by
  have hn : sw ≠ 0 := by omega
  have hp := Int.mul_nonneg (Int.le_of_lt hs)
    (Int.ediv_nonneg (show 0 ≤ i - 1 by omega) (Int.le_of_lt hs))
  have hd := Int.emod_add_mul_ediv (i - 1) sw
  have hr : (i - 1) % sw = (i % sw - 1) % sw := by
    rw [Int.sub_emod i 1 sw, Int.sub_emod_emod]
  rw [hr] at hd
  simp only [backtabCol, beq_iff_eq, hn, ite_false, Int.tmod_eq_emod_of_nonneg (Int.le_of_lt hi)]
  have hl := Int.emod_lt_of_pos i hs
  have hz := Int.emod_nonneg i hn
  split
  · rename_i h
    rw [h, show (0 : Int) - 1 = (sw - 1) - sw by omega, Int.sub_emod_right,
      Int.emod_eq_of_lt (by omega) (by omega)] at hd
    omega
  · rw [Int.emod_eq_of_lt (by omega) (by omega)] at hd
    omega

theorem suffix (b : ByteArray) (i : Nat) (hi : i ≤ cstrlenFrom b 0) :
    cstrFrom b i = b.extract i (cstrlenFrom b 0) := by
  obtain ⟨hn, hz⟩ := cstrlenFrom_spec b 0
  simp only [Nat.zero_add] at hn hz
  have he : cstrlenFrom b i = cstrlenFrom b 0 - i := by
    apply cstrlenFrom_eq
    · intro j hj
      exact hn _ (by omega)
    · rwa [Nat.add_sub_of_le hi]
  simp only [cstrFrom, he, Nat.add_sub_of_le hi]

end ViProofs.FixSmall
