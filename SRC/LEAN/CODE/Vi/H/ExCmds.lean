/-
Header of `ex_cmds.c` — the main loop of command mode command decoding.

Conventions: see the module comment of `Vi.H.ExSubr`.
-/
import CODE.Vi.Basic
import CODE.Vi.CStr
import CODE.Vi.Syntax

namespace Vi

/-! ### Globals defined in ex_cmds.c (not in any header; shared with
ex_cmds2.c through `extern` declarations, ex_cmds2.c:88-89) -/

/-- ex_cmds.c:88 `pflag` — a print of the current line is pending after the
command (trailing `p`, `l`, `#`, `+`, `-` flags).  C type `bool` (`short`),
but the reference increments it (`pflag++`, ex_cmds2.c:408), so it is an
`Int` used as a truth value. -/
initialize pflag : Cell Int ← Cell.new 0

/-- ex_cmds.c:88 `nflag` — the pending print is to be numbered (`#` flag).
C type `bool`, incremented with `nflag++` (ex_cmds2.c:383): `Int` used as a
truth value. -/
initialize nflag : Cell Int ← Cell.new 0

/-- ex_cmds.c:89 `poffset` — offset from dot of the line to print after the
command (`+`/`-`/`^` flags).  C type `int`. -/
initialize poffset : Cell Int ← Cell.new 0

forward_decl commands : (noprompt : Bool) → (exitoneof_ : Bool) → ViM Unit
/-- ex_cmds.c:100 `commands(noprompt, _exitoneof)` — the main loop of command
mode: for each command print the prompt (unless `noprompt`, `hush`, input
from `globp`, …), do the pending autoprint, parse the addresses and decode
and execute the command.  Returns when the input is exhausted (`EOF`: end of
`globp`, of a sourced file or of the standard input); `quit` terminates the
process (`exitex`) and errors unwind through the loop.  `exitoneof_` is stored into the global `exitoneof` at the top of every
iteration.  All calls of the reference are `commands(1, 1)` (commands from a
string or sourced file) or `commands(0, 0)` (the interactive loop in `main`).
[original prototype: `void commands(int, int)`] -/
add_decl_doc commands

end Vi
