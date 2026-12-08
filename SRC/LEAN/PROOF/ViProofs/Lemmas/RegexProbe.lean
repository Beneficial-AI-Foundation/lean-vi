/-
`Vi.Regex` — the guarantees of `regexec_matched_valid`, `regexec_whole` and
`regexec_group` (`PROOF.ViProofs.Lemmas.Regex`) for every interrupt probe
`intr`, not only the default one.  The editor calls
`Regex.regexec … Sys.sigPeek` (`CODE/Vi/ExRe.lean`), so these cover its
real call.
-/
import CODE.Vi.Core.Regex
import PROOF.ViProofs.Lemmas.Regex

namespace Vi.Regex

/-- `regexec` only reports matches whose spans pass `validMatch`, whatever
the interrupt probe `intr`. -/
theorem regexec_matched_valid_probe {re re' : Regex} {subject : ByteArray} {start nmatch eflags : Nat}
    {intr : Nat → Bool} {m : Array (Option (Nat × Nat))}
    (h : regexec re subject start nmatch eflags intr = (.matched m, re')) :
    validMatch m start subject.size = true := by
  unfold regexec at h
  split at h
  · rename_i m' re'' heq
    split at h
    · rename_i hv
      injection h with h1 h2
      injection h1 with h1
      subst h1
      exact hv
    · injection h with h1 h2
      cases h1
  · rename_i r hne
    rw [h] at hne
    exact absurd rfl (hne m re')

/-- The whole-match span reported by `regexec` (any interrupt probe) lies
inside the subject, at or after `start`, and is ordered:
`start ≤ so ≤ eo ≤ subject.size`. -/
theorem regexec_whole_probe {re re' : Regex} {subject : ByteArray} {start nmatch eflags : Nat}
    {intr : Nat → Bool} {m : Array (Option (Nat × Nat))}
    (h : regexec re subject start nmatch eflags intr = (.matched m, re'))
    {x : Option (Nat × Nat)} (h0 : m[0]? = some x) :
    ∃ so0 eo0, x = some (so0, eo0) ∧ start ≤ so0 ∧ so0 ≤ eo0 ∧ eo0 ≤ subject.size :=
  validMatch_whole (regexec_matched_valid_probe h) h0

/-- Every group span reported by `regexec` (any interrupt probe) is ordered
and contained in the whole-match span (hence inside the subject). -/
theorem regexec_group_probe {re re' : Regex} {subject : ByteArray} {start nmatch eflags : Nat}
    {intr : Nat → Bool} {m : Array (Option (Nat × Nat))}
    (h : regexec re subject start nmatch eflags intr = (.matched m, re'))
    {so0 eo0 : Nat} (h0 : m[0]? = some (some (so0, eo0)))
    {i : Nat} (hi : i < m.size) {so eo : Nat} (hm : m[i] = some (so, eo)) :
    start ≤ so ∧ so ≤ eo ∧ eo ≤ subject.size ∧ so0 ≤ so ∧ eo ≤ eo0 := by
  have hv := regexec_matched_valid_probe h
  obtain ⟨a, b, hab, h1, _, h3⟩ := validMatch_whole hv h0
  injection hab with hab
  injection hab with ha hb
  subst ha hb
  have hg := validMatch_group hv h0 hi hm
  exact ⟨Nat.le_trans h1 hg.1, hg.2.1, Nat.le_trans hg.2.2 h3, hg.1, hg.2.2⟩

end Vi.Regex
