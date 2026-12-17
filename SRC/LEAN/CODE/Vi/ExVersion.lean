/-
Port of `ex_version.c` (reference: `oracle/resolved/ex_version.c`).

The version string and the `version` command.  (`ex_data.c`, the other
data-only file of the reference, declares no function: its tables and
initial values live in `Vi.G.Ex`/`Vi.G.Tty`.)
-/
import CODE.Vi.Basic
import CODE.Vi.CStr
import CODE.Vi.H.Printf
import CODE.Vi.H.ExVersion

namespace Vi

/-- ex_version.c:78 `versionstring` (static; never assigned). -/
private def versionstring : ByteArray := b!"@(#)Version 4.1.3 (gritter) 11/14/16"

/-- lean-vi's own release, printed after the original's version line (not in the
reference, since 1.0.4).  It must equal `version` in `SRC/LEAN/lakefile.lean`;
`SRC/packaging/linux/checks.sh` checks that. -/
private def leanviVersion : ByteArray := b!"1.0.4"

/-- ex_version.c:81 `printver` — print the version: the string without its
`@(#)` prefix; the two `%s` arguments are the build's configuration suffixes,
empty in the reference.  lean-vi (since 1.0.4, not in the reference) puts
` (lean-vi <release>)` in the first, so the original's line is kept as it is
and followed by lean-vi's release; `ex --version` prints the same line. -/
forward_impl printver := do
  discard <| ex_printf b!"%s%s%s"
    #[.str (versionstring.extract 4 versionstring.size),
      .str (b!" (lean-vi " ++ leanviVersion ++ b!")"), .str ByteArray.empty]

end Vi
