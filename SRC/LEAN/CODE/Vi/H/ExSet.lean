/-
Header of `ex_set.c` — the `set` command and the printing of options.

Conventions: see the module comment of `Vi.H.ExSubr`.
-/
import CODE.Vi.Basic
import CODE.Vi.CStr
import CODE.Vi.Syntax

namespace Vi

/-!
File-local, not declared (owned by `Vi.ExSet`):
* `char optname[ONMSZ]` (ex_set.c:89) — the option name / string value being
  parsed; not referenced by any other file.
-/

forward_decl set : ViM Unit
/-- ex_set.c:92 `set()` — the `set` command: without arguments print the
changed options (`propts`); otherwise process each `opt`, `noopt`, `opt?`,
`opt=value`, `all` (and the `w300`/`w1200`/`w9600` window forms).  Errors
"%s: No such option@- 'set all' gives all option values", "Option %s is not
a toggle", "Missing =@in assignment to option %s", "Digits required@after
=", "String too long@in option assignment", "Can't change type of terminal
from within open/visual".  [original prototype: `void set(void)`] -/
add_decl_doc set

forward_decl setend : ViM Bool
/-- ex_set.c:236 `setend()` — does the current option word end here: the next
command character is white space or ends the command.
[original prototype: `int setend(void)`] -/
add_decl_doc setend

forward_decl prall : ViM Unit
/-- ex_set.c:243 `prall()` — print all options in three columns (`set all`).
[original prototype: `void prall(void)`] -/
add_decl_doc prall

forward_decl propts : ViM Unit
/-- ex_set.c:262 `propts()` — print the options whose value differs from the
default (string options: those that were assigned), except `ttytype`.
[original prototype: `void propts(void)`] -/
add_decl_doc propts

forward_decl propt : (op : Nat) → ViM Unit
/-- ex_set.c:290 `propt(op)` — print one option as `name`, `noname`,
`name=number` or `name=string`.  `op` is the index of the option in the
`options` table (C: a pointer to the entry).
[original prototype: `void propt(register struct option *)`] -/
add_decl_doc propt

end Vi
