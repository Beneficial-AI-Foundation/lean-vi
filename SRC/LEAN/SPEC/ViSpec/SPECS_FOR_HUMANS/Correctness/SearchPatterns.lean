import CODE.Vi.Core.Regex
/-!
# Search patterns

Before the editor can search for a pattern, one of its routines turns the pattern into an internal
form (it compiles the pattern).  The one spec of this group is about the internal switches the
editor's code hands that routine, not about the patterns themselves and not about the options you
set with `:set` (the editor derives one of the switches from `ignorecase`).
-/
namespace ViSpec
open Vi Vi.Regex

/-- PRIMARY SPEC
Before the editor searches for a pattern, one of its routines turns the pattern into an internal
form (programmers call this compiling the pattern); with the pattern, the editor's code hands that
routine a set of internal switches that say how the pattern is to be treated. If the set contains a
switch the routine does not support, the routine answers with an error instead of a compiled
pattern, whatever the pattern is. Read in the code, not proved: the editor chooses these switches
itself (your ignorecase setting only turns one supported switch on or off) and hands over supported
switches only, so this error should not appear while you edit.

For every environment, pattern and compile flags `cflags` with a flag outside
`supportedCflags`, `compile` returns an error.
-/
def unsupported_pattern_options_rejected : Prop :=
  ∀ (env : Env) (pattern : ByteArray) (cflags : Nat)
    (_h : cflags &&& supportedCflags ≠ cflags),
    ∃ e, compile env pattern cflags = .error e

end ViSpec
