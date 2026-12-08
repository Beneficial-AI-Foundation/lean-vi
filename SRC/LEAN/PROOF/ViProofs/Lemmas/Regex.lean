/-
`Vi.Regex` — proved properties of the production API (`CODE.Vi.Core.Regex`).

The engines themselves are ports of loop-heavy C code (`partial` functions).
Proved here, for `regexec` with the default interrupt probe (the editor's own
call passes another probe; `RegexProbe.lean` has the same theorems for every
probe, and the specs wrap those):

* `regexec_matched_valid`, `regexec_whole`, `regexec_group`: every span
  reported by `regexec` lies inside the subject at or after `start`, is
  ordered, and every group span lies inside the whole-match span.  (The port
  of `ex_re.c:execute()` turns these spans into `loc1`, `loc2`, `braslist`,
  `braelist`, which index `linebuf`.)
* `execute_matched_valid`: the same guarantee for the two call shapes of
  `Regex.execute`, a function the editor does not run.
* `compile_unsupported`: flags outside `supportedCflags` are rejected.
-/
import CODE.Vi.Core.Regex

namespace Vi.Regex

/-- A span list accepted by `validMatch` has a whole-match span inside
`[start, limit]`. -/
theorem validMatch_whole {m : Array (Option (Nat × Nat))} {start limit : Nat}
    (h : validMatch m start limit = true) {x : Option (Nat × Nat)} (h0 : m[0]? = some x) :
    ∃ so0 eo0, x = some (so0, eo0) ∧ start ≤ so0 ∧ so0 ≤ eo0 ∧ eo0 ≤ limit := by
  unfold validMatch at h
  rw [h0] at h
  cases x with
  | none => simp at h
  | some p =>
    obtain ⟨so0, eo0⟩ := p
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨so0, eo0, rfl, h.1.1.1, h.1.1.2, h.1.2⟩

/-- Every group span accepted by `validMatch` lies inside the whole-match
span and is ordered. -/
theorem validMatch_group {m : Array (Option (Nat × Nat))} {start limit so0 eo0 : Nat}
    (h : validMatch m start limit = true) (h0 : m[0]? = some (some (so0, eo0)))
    {i : Nat} (hi : i < m.size) {so eo : Nat} (hm : m[i] = some (so, eo)) :
    so0 ≤ so ∧ so ≤ eo ∧ eo ≤ eo0 := by
  unfold validMatch at h
  rw [h0] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hall := h.2
  rw [Array.all_eq_true] at hall
  have := hall i hi
  rw [hm] at this
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

/-- `regexec` only reports matches whose spans pass `validMatch`. -/
theorem regexec_matched_valid {re re' : Regex} {subject : ByteArray} {start nmatch eflags : Nat}
    {m : Array (Option (Nat × Nat))}
    (h : regexec re subject start nmatch eflags = (.matched m, re')) :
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

/-- The whole-match span reported by `regexec` lies inside the subject, at
or after `start`, and is ordered: `start ≤ so ≤ eo ≤ subject.size`. -/
theorem regexec_whole {re re' : Regex} {subject : ByteArray} {start nmatch eflags : Nat}
    {m : Array (Option (Nat × Nat))}
    (h : regexec re subject start nmatch eflags = (.matched m, re'))
    {x : Option (Nat × Nat)} (h0 : m[0]? = some x) :
    ∃ so0 eo0, x = some (so0, eo0) ∧ start ≤ so0 ∧ so0 ≤ eo0 ∧ eo0 ≤ subject.size :=
  validMatch_whole (regexec_matched_valid h) h0

/-- Every group span reported by `regexec` is ordered and contained in the
whole-match span (hence inside the subject). -/
theorem regexec_group {re re' : Regex} {subject : ByteArray} {start nmatch eflags : Nat}
    {m : Array (Option (Nat × Nat))}
    (h : regexec re subject start nmatch eflags = (.matched m, re'))
    {so0 eo0 : Nat} (h0 : m[0]? = some (some (so0, eo0)))
    {i : Nat} (hi : i < m.size) {so eo : Nat} (hm : m[i] = some (so, eo)) :
    start ≤ so ∧ so ≤ eo ∧ eo ≤ subject.size ∧ so0 ≤ so ∧ eo ≤ eo0 := by
  have hv := regexec_matched_valid h
  obtain ⟨a, b, hab, h1, _, h3⟩ := validMatch_whole hv h0
  injection hab with hab
  injection hab with ha hb
  subst ha hb
  have hg := validMatch_group hv h0 hi hm
  exact ⟨Nat.le_trans h1 hg.1, hg.2.1, Nat.le_trans hg.2.2 h3, hg.1, hg.2.2⟩

/-- The same guarantee for the two call shapes of `ex_re.c:execute()`:
`loc1`/`loc2` and the group pointers never leave `linebuf`. -/
theorem execute_matched_valid {re re' : Regex} {linebuf : ByteArray} {resume : Option Nat}
    {subst : Bool} {m : Array (Option (Nat × Nat))}
    (h : re.execute linebuf resume subst = (.matched m, re')) :
    validMatch m (resume.getD 0) linebuf.size = true := by
  unfold Regex.execute at h
  cases resume with
  | none => exact regexec_matched_valid h
  | some loc2 => exact regexec_matched_valid h

/-- `compile` rejects every flag outside `supportedCflags` (instead of
silently behaving unlike the C library). -/
theorem compile_unsupported (env : Env) (pattern : ByteArray) (cflags : Nat)
    (h : cflags &&& supportedCflags ≠ cflags) :
    ∃ e, compile env pattern cflags = .error e := by
  unfold compile
  simp [h]

end Vi.Regex
