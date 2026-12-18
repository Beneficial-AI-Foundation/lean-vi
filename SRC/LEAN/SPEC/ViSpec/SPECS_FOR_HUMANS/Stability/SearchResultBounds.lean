import CODE.Vi.Core.Regex
/-!
# Search result bounds

When the editor searches for a pattern (a regular expression), its search routine reports where
the match starts and ends and, when asked for them, where the groups of the pattern (the parts
enclosed in `\(` and `\)`) matched.  The spec of this group says that the reported positions lie inside the buffer
that was handed to the routine, at or after the place where the search began.  In the editor
that buffer is the stretch of memory that holds the line; it can be longer than the line (and
when a search begins behind the end of that memory, the editor hands over that memory followed
by zero bytes up to the starting place), so the spec does not say that a match ends inside the
line.  It holds because the routine checks every result before it reports it (a result that
failed the check would be reported as an error instead); it says nothing about whether the right
text was matched.  Its third part says that a search which is asked for at least one position
and reports a match also reports the position of the whole match.
-/
namespace ViSpec
open Vi Vi.Regex

/-- PRIMARY SPEC
When the editor's search routine reports a match, its first entry, present whenever one was
requested, marks the whole match: it starts at or after the search start, ends no earlier than it
starts and lies within the memory handed over, which may reach past the line. Each reported group (a
remembered part of the pattern) lies inside it, starting no later than it ends. This holds even for
a wrong match.

If the editor's search routine, asked for at least one entry, reports a match, the first entry of
its answer says where the whole match lies: it starts at or after the place where the search began,
does not end before it starts, and does not go past the end of the memory handed to the routine
(which can reach past the end of the line). If the answer also gives a place for a group (a part of
the pattern marked to be remembered), that place lies inside the whole match and does not end before
it starts. This does not show that the match is the right one.

Not covered: whether the match ends inside the line, and whether a match is found when there is
one. Read in the code, not proved: the editor always asks for at least one entry.

The statement is the conjunction of 3 parts, in this order:

1. If `regexec` (with any interrupt probe `intr`) reports a match `m` and the first entry of `m` is
   `x`, then `x` is a span `(so0, eo0)` with `start ≤ so0 ≤ eo0 ≤ subject.size`.
2. If `regexec` reports a match `m` whose whole-match span is `(so0, eo0)`, then every span
   `(so, eo)` at an index `i` of `m` satisfies `start ≤ so ≤ eo ≤ subject.size`, `so0 ≤ so` and
   `eo ≤ eo0`.
3. If `regexec` is called with `0 < nmatch` and reports a match `m`, then `m[0]?` is
   `some (some (so0, eo0))` with the bounds of part 1.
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
     start ≤ so ∧ so ≤ eo ∧ eo ≤ subject.size ∧ so0 ≤ so ∧ eo ≤ eo0) ∧
  (∀ {re re' : Regex} {subject : ByteArray} {start nmatch eflags : Nat} {intr : Nat → Bool}
     {m : Array (Option (Nat × Nat))}
     (_h : regexec re subject start nmatch eflags intr = (.matched m, re')) (_hn : 0 < nmatch),
     ∃ so0 eo0, m[0]? = some (some (so0, eo0)) ∧ start ≤ so0 ∧ so0 ≤ eo0 ∧ eo0 ≤ subject.size)

end ViSpec
