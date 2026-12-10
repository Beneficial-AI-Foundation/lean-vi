import CODE.Vi.Core.Regex
/-!
# Search result bounds

When the editor searches for a pattern (a regular expression), its search routine reports where
the match starts and ends and where each group of the pattern (a part enclosed in `\(` and `\)`)
matched.  The one spec of this group says that the reported positions lie inside the buffer that
was handed to the routine, at or after the place where the search began.  In the editor that
buffer is the stretch of memory that holds the line; it can be longer than the line (and when a
search begins behind the end of that memory, the editor hands over that memory followed by zero
bytes up to the starting place), so the spec does not say that a match ends inside the line.  It
holds because the routine checks every result before it reports it (a result that failed the
check would be reported as an error instead); it says nothing about whether the right text was
matched.
-/
namespace ViSpec
open Vi Vi.Regex

/-- PRIMARY SPEC
When the editor's pattern-search routine reports a match and its position, the whole match starts at
or after the place where the search was told to begin, does not end before it starts, and ends at or
before the end of the buffer that was handed to the routine; and every position it reports for a
group of the pattern (a part enclosed in backslash-parentheses) lies inside the whole match and does
not end before it starts. In the editor the buffer handed over is the stretch of memory that holds
the line, which can be longer than the line; when a search begins behind the end of that memory, the
editor hands over that memory followed by zero bytes up to the starting place. This holds for every
search the routine can be asked to make, including the editor's own searches, which look out for the
interrupt key while they run. It says where a reported match lies, not that it is the right match or
that it ends inside the line. The caller says how many positions it wants; when it asks for none, a
match that the routine reports carries none, and this spec then says nothing. That a search which
asks for at least one position and reports a match gets the position of the whole match is not
proved.

The statement is the conjunction of 2 parts, in this order:

1. If `regexec` (with any interrupt probe `intr`) reports a match `m` and the first entry of `m` is
   `x`, then `x` is a span `(so0, eo0)` with `start ≤ so0 ≤ eo0 ≤ subject.size`.
2. If `regexec` (with any interrupt probe `intr`) reports a match `m` whose whole-match span is
   `(so0, eo0)`, then every group span `(so, eo)` at an index `i` of `m` satisfies `start ≤ so ≤ eo ≤
   subject.size` and lies inside the whole match (`so0 ≤ so`, `eo ≤ eo0`).
-/
def search_match_stays_inside_text : Prop :=
  (∀ {re re' : Regex} {subject : ByteArray} {start nmatch eflags : Nat} {intr : Nat → Bool}
     {m : Array (Option (Nat × Nat))}
     (_h : regexec re subject start nmatch eflags intr = (.matched m, re'))
     {x : Option (Nat × Nat)} (_h0 : m[0]? = some x),
     ∃ so0 eo0, x = some (so0, eo0) ∧ start ≤ so0 ∧ so0 ≤ eo0 ∧ eo0 ≤ subject.size) ∧
  (∀ {re re' : Regex} {subject : ByteArray} {start nmatch eflags : Nat} {intr : Nat → Bool}
     {m : Array (Option (Nat × Nat))}
     (_h : regexec re subject start nmatch eflags intr = (.matched m, re'))
     {so0 eo0 : Nat} (_h0 : m[0]? = some (some (so0, eo0)))
     {i : Nat} (hi : i < m.size) {so eo : Nat} (_hm : m[i] = some (so, eo)),
     start ≤ so ∧ so ≤ eo ∧ eo ≤ subject.size ∧ so0 ≤ so ∧ eo ≤ eo0)

end ViSpec
