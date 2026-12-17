/-
Header of `ex_version.c` — the version string.

Conventions: see the module comment of `Vi.H.ExSubr`.
-/
import CODE.Vi.Basic
import CODE.Vi.Syntax

namespace Vi

/-!
File-local, not declared (owned by `Vi.ExVersion`):
* `static char *versionstring` (ex_version.c:78) —
  `"@(#)Version 4.1.3 (gritter) 11/14/16"`.
-/

forward_decl printver : ViM Unit
/-- ex_version.c:81 `printver()` — print the version (`:version`):
`ex_printf("%s%s%s", versionstring + 4, "", "")`, i.e. the string without
its `@(#)` prefix; lean-vi (since 1.0.3, not in the reference) fills the first
empty suffix with ` (lean-vi <release>)`, and `ex --version` calls it too.
[original prototype: `void printver(void)`] -/
add_decl_doc printver

end Vi
