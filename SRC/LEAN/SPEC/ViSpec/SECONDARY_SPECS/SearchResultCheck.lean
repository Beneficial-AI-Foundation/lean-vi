import CODE.Vi.Core.Regex
/-!
# Search result check

A search only reports matches that pass the span check, and the span check guarantees that
the whole match lies inside the allowed range and every group span inside the whole match.
-/
namespace ViSpec
open Vi Vi.Regex

/-- SECONDARY SPEC
This is about the editor's search routine and the check `validMatch`. It does not show that the
match found is the right one. Whenever the routine reports a match, its answer passes the check,
with the place where the search began as starting place and the end of the stretch of memory handed
over as limit. Read in the code, not proved: the routine runs this check itself and reports an error
instead of a match that fails it. `search_check_whole_match` and `search_check_group` say what
passing means.

If `regexec` (with any interrupt probe `intr`) reports a match `m`, then `m` passes
`validMatch m start subject.size`.
-/
def search_result_passes_check : Prop :=
  ∀ {re re' : Regex} {subject : ByteArray} {start nmatch eflags : Nat} {intr : Nat → Bool}
    {m : Array (Option (Nat × Nat))}
    (_h : regexec re subject start nmatch eflags intr = (.matched m, re')),
    validMatch m start subject.size = true

/-- SECONDARY SPEC
This is about the check `validMatch`, not about the editor's search (`search_result_passes_check`
says the search's answers pass it). The check takes a starting place, a limit and a list of entries,
each a start and an end, or nothing; in a search's answer the first entry is the whole match. If a
list passes and has at least one entry, the first entry holds a start and an end: it starts at or
after the starting place, ends at or before the limit, and does not end before it starts.

If `validMatch m start limit` holds and the first entry of `m` is `x`, then `x` is a span
`(so0, eo0)` with `start ≤ so0 ≤ eo0 ≤ limit`.
-/
def search_check_whole_match : Prop :=
  ∀ {m : Array (Option (Nat × Nat))} {start limit : Nat}
    (_h : validMatch m start limit = true) {x : Option (Nat × Nat)} (_h0 : m[0]? = some x),
    ∃ so0 eo0, x = some (so0, eo0) ∧ start ≤ so0 ∧ so0 ≤ eo0 ∧ eo0 ≤ limit

/-- SECONDARY SPEC
This is about the check `validMatch`, not about the editor's search (`search_result_passes_check`
says the search's answers pass it). The check takes a starting place, a limit and a list of entries,
each a start and an end, or nothing; in a search's answer the first entry is the whole match, later
ones the parts of the pattern in `\(` and `\)`. If a list passes and its first entry holds a start
and an end, every entry holding a start and an end lies within the first one and does not end before
it starts.

If `validMatch m start limit` holds and the whole-match span is `(so0, eo0)`, then every span
`(so, eo)` at an index `i` of `m` satisfies `so0 ≤ so ≤ eo ≤ eo0`.
-/
def search_check_group : Prop :=
  ∀ {m : Array (Option (Nat × Nat))} {start limit so0 eo0 : Nat}
    (_h : validMatch m start limit = true) (_h0 : m[0]? = some (some (so0, eo0)))
    {i : Nat} (hi : i < m.size) {so eo : Nat} (_hm : m[i] = some (so, eo)),
    so0 ≤ so ∧ so ≤ eo ∧ eo ≤ eo0

end ViSpec
