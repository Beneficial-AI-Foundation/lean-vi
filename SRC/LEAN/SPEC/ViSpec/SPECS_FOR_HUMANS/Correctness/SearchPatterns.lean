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
The editor's routine that turns a search pattern into an internal form answers with an error
whenever the set of switches it is given (which say how to treat the pattern) holds any switch other
than the four it supports, whatever the pattern and the rest of its input.

This is about the editor's routine that turns a search pattern into an internal form, given a set of
switches that say how to treat the pattern. It does not cover the routine's other errors. If the set
holds any switch other than the four the routine supports, the routine answers with an error,
whatever the pattern and the rest of its input. Read in the code, not proved: the editor passes
supported switches only (the `ignorecase` setting turns one of them on or off).

For every environment, pattern and compile flags `cflags` with a flag outside
`supportedCflags`, `compile` returns an error.
-/
def unsupported_pattern_options_rejected : Prop :=
  ∀ (env : Env) (pattern : ByteArray) (cflags : Nat)
    (_h : cflags &&& supportedCflags ≠ cflags),
    ∃ e, compile env pattern cflags = .error e

end ViSpec
