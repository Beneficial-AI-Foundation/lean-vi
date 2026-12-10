/-
`Vi.Regex` — the guarantees of `regexec_matched_valid`, `regexec_whole` and
`regexec_group` (`PROOF.ViProofs.Lemmas.Regex`) for every interrupt probe
`intr`, not only the default one.  The editor calls
`Regex.regexec … Sys.sigPeek` (`CODE/Vi/ExRe.lean`), so these cover its
real call.  The last section adds that a match reported to a caller that asked
for at least one span has its whole-match span (`regexec_whole_present`).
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

/-! ### A match is reported with its position

`validMatch` accepts an empty result, and the engines can leave slot 0 empty, so neither alone
says that a reported match has a position.  Together with the size of the result they do: both
success paths of `regexecCore` fill the result up to `nmatch` entries, and `validMatch` rejects
a first entry that is empty.  The engines' loops are `partial`; nothing here looks inside them. -/

/-- Filling a result up to `nmatch` entries gives at least `nmatch` entries. -/
theorem size_fill_ge (nmatch : Nat) (m : Array (Option (Nat × Nat))) :
    nmatch ≤ (m ++ Array.replicate (nmatch - m.size) none).size := by
  rw [Array.size_append, Array.size_replicate]; omega

/-- A match reported by `regexecCore` (either engine, any interrupt probe) has at least
`nmatch` entries. -/
theorem regexecCore_matched_size {re re' : Regex} {subject : ByteArray}
    {start nmatch eflags : Nat} {intr : Nat → Bool} {m : Array (Option (Nat × Nat))}
    (h : regexecCore re subject start nmatch eflags intr = (.matched m, re')) :
    nmatch ≤ m.size := by
  unfold regexecCore at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (injection h with h1 h2; injection h1 with h1; subst h1; exact size_fill_ge _ _)
    | (injection h with h1 h2; cases h1)

/-- A match reported by `regexec` is the match `regexecCore` reported: the final check
only turns matches into errors. -/
theorem regexec_matched_core {re re' : Regex} {subject : ByteArray}
    {start nmatch eflags : Nat} {intr : Nat → Bool} {m : Array (Option (Nat × Nat))}
    (h : regexec re subject start nmatch eflags intr = (.matched m, re')) :
    regexecCore re subject start nmatch eflags intr = (.matched m, re') := by
  unfold regexec at h
  split at h
  · rename_i m' re'' heq
    split at h
    · injection h with h1 h2
      injection h1 with h1
      subst h1 h2
      exact heq
    · injection h with h1 h2
      cases h1
  · exact h

/-- When `regexec` (any interrupt probe) is asked for at least one span and reports a match,
slot 0 holds the whole-match span, and it lies inside the subject, at or after `start`,
and is ordered.  The editor's call asks for `nsub + 1` spans (`CODE/Vi/ExRe.lean`,
`execute`), so this is the fact behind its "not reachable" branch for a match without a
whole-match span. -/
theorem regexec_whole_present {re re' : Regex} {subject : ByteArray}
    {start nmatch eflags : Nat} {intr : Nat → Bool} {m : Array (Option (Nat × Nat))}
    (h : regexec re subject start nmatch eflags intr = (.matched m, re')) (hn : 0 < nmatch) :
    ∃ so0 eo0, m[0]? = some (some (so0, eo0)) ∧ start ≤ so0 ∧ so0 ≤ eo0 ∧
      eo0 ≤ subject.size := by
  have hs : 0 < m.size :=
    Nat.lt_of_lt_of_le hn (regexecCore_matched_size (regexec_matched_core h))
  have h0 : m[0]? = some m[0] := Array.getElem?_eq_getElem hs
  obtain ⟨so0, eo0, hx, hb⟩ := validMatch_whole (regexec_matched_valid_probe h) h0
  exact ⟨so0, eo0, by rw [h0, hx], hb⟩

end Vi.Regex
