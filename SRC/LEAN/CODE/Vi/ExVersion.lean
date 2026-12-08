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

/-- ex_version.c:81 `printver` — print the version: the string without its
`@(#)` prefix; the two empty `%s` arguments are the build's (empty)
configuration suffixes. -/
forward_impl printver := do
  discard <| ex_printf b!"%s%s%s"
    #[.str (versionstring.extract 4 versionstring.size), .str ByteArray.empty,
      .str ByteArray.empty]

end Vi
