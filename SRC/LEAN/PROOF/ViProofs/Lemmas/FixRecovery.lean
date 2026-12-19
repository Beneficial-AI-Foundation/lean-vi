import SPEC.ViSpec.SPECS_FOR_HUMANS.Correctness.FixesOfInheritedBugs
import PROOF.ViProofs.Lemmas.TempEnd

namespace ViProofs.FixRecovery
open Vi (scrapStartBlock scrapMaxt BUFSIZ pastTempEnd_iff pastTempEnd_iff_lineBlock_lt)
open Vi.TempFile hiding BUFSIZ

theorem start_shift (s : Nat) :
    (((s >>> SHFT) ||| (BNDRY - 1)) >>> OFFBTS) = s / 1024 := by
  rw [Nat.shiftRight_or_distrib, SHFT, Nat.shiftRight_zero,
      show (BNDRY - 1) >>> OFFBTS = 0 by decide, Nat.or_zero, Nat.shiftRight_eq_div_pow]
  rfl

-- The capped offset occupies only the ten bits below the block number.
theorem capped (b c : Nat) :
    (b <<< OFFBTS) ||| min c OFFMSK = 1024 * b + min c 1023 := by
  rw [Nat.shiftLeft_eq, Nat.mul_comm]
  exact (Nat.two_pow_add_eq_or_of_lt (i := 10) (b := min c 1023)
    (by change min c 1023 < 1024; omega) b).symm

theorem rounded (x : Nat) (h : x < 4294967296) :
    x &&& 0xFFFFFFFE = x - x % 2 := by
  change x &&& (2^(31+1) - 2) = _
  rw [and_mask_even, Nat.mod_eq_of_lt h]

theorem original_bound (b c : Nat) :
    (b <<< OFFBTS) ||| c ≤ 1024 * b + c := by
  rw [Nat.shiftLeft_eq, Nat.mul_comm]
  exact Nat.or_le_add

end ViProofs.FixRecovery
