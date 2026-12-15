/-
Header of `ex_addr.c` — address parsing for command mode and the routines
that set and check the address range `addr1`, `addr2` of a command.

Conventions: see the module comment of `Vi.H.ExSubr`.  `addr1`/`addr2` are
`Option Nat` in `Vi.G.Ex` (`none` = the C null pointer, "no address given").
-/
import CODE.Vi.Basic
import CODE.Vi.CStr
import CODE.Vi.Syntax

namespace Vi

/-!
File-local, not declared (owned by `Vi.ExAddr`):
* `static bool bigmove` (ex_addr.c:100) — set by `address` when the address
  expression involved a non-local motion, read by `setdot`.
-/

forward_decl setdot : ViM Unit
/-- ex_addr.c:106 `setdot()` — set up `addr1`, `addr2` for commands whose
default address is dot (`setdot1()`), and set the previous-context mark
(`markDOT()`) if the address involved a big move.
[original prototype: `void setdot(void)`] -/
add_decl_doc setdot

forward_decl setdot1 : ViM Unit
/-- ex_addr.c:119 `setdot1()` — default the addresses to dot (`addr2 == 0` →
`addr1 = addr2 = dot`) and check `addr1 <= addr2` (error "Addr1 >
addr2|First address exceeds second", `failed = 1`); never sets the context
mark.  [original prototype: `void setdot1(void)`] -/
add_decl_doc setdot1

forward_decl setcount : ViM Unit
/-- ex_addr.c:139 `setcount()` — implement a trailing count (`delete 5`): if a
digit follows, the range becomes `addr2 .. addr2 + count - 1` (clipped to
`dol`; error "Bad count|Nonzero count required"); otherwise `setdot()`.
[original prototype: `void setcount(void)`] -/
add_decl_doc setcount

forward_decl getnum : ViM Int
/-- ex_addr.c:163 `getnum()` — parse a decimal number out of the command
input (0 if no digit follows).  [original prototype: `int getnum(void)`] -/
add_decl_doc getnum

forward_decl setall : ViM Unit
/-- ex_addr.c:177 `setall()` — default addresses for commands that use the
whole buffer (`1,$`; with an empty buffer `dot = zero` and return), then
`setdot1()`.  [original prototype: `void setall(void)`] -/
add_decl_doc setall

forward_decl setnoaddr : ViM Unit
/-- ex_addr.c:198 `setnoaddr()` — error "No address allowed@on this command"
(`failed = 1`) if an address was given.
[original prototype: `void setnoaddr(void)`] -/
add_decl_doc setnoaddr

forward_decl address : (in_line : Option Int) → ViM (Option Nat)
/-- ex_addr.c:217 `address(in_line)` — parse one address from the command
input (numbers, `.`, `$`, `'x`, `/re/`, `?re?`, `\/`, `\?`, `\&`, `+`/`-`/`^`
offsets).  Result: the addressed line as an index into the line table, or
`none` (C: NULL) if no address is present.  Errors for malformed or
out-of-range addresses and failed searches.
`in_line` is `none` (NULL) in command mode.  From open/visual
(ex_voper.c:729) it is the cursor, a byte offset into `linebuf`: a pattern
search then also looks for a match in the current line after (`/`) or before
(`?`) that offset, leaving the match position in `loc1`/`loc2`.
[original prototype: `line *address(char *)`] -/
add_decl_doc address

forward_decl setCNL : ViM Unit
/-- ex_addr.c:393 `setCNL()` — `setcount(); newline();`.
[original prototype: `void setCNL(void)`] -/
add_decl_doc setCNL

forward_decl setNAEOL : ViM Unit
/-- ex_addr.c:401 `setNAEOL()` — `setnoaddr(); eol();`.
[original prototype: `void setNAEOL(void)`] -/
add_decl_doc setNAEOL

end Vi
