/-
Header of `ex_vops.c` — the major operator interfaces of open/visual: undos,
motions, deletes, changes, opening new lines, shifts, filters, replacements
and yanks, coordinating the logical changes to the buffer with the display.

Parameter conventions: see the module comment of `Vi.H.ExV`.

The operator routines `vmove`, `vdelete`, `vchange`, `vshftop`, `vfilter`,
`vyankit` all have the C type `void (*)(int)` because `operate` calls them
through a pointer with the command character; they act on the region between
(`dot`, `cursor`) and (`wdot`, `wcursor`):  `wdot == NOLINE` — within the
current line from `cursor` to `wcursor`; `wdot` set and `wcursor == 0` — the
inclusive line range; both set — from line `dot` at `cursor` to line `wdot`
at `wcursor`.
-/
import CODE.Vi.Basic
import CODE.Vi.CStr
import CODE.Vi.H.ExVget

namespace Vi

/-!
File-local, not declared (owned by `Vi.ExVops`):
* `char vshnam[2]` (ex_vops.c:800) — name buffer for the shift notification
  (`notenam`); not referenced by any other file.
-/

/-- Tag for the `void (*)(int)` operator pointers of the visual layer:
`operate`'s `moveop`/`deleteop`/`opf` (ex_voper.c:120), the `op`/`f`
parameters of `word`, `eend`, `llfind`, `lbrack`, and the file-static `lf`
of ex_vops3.c.  The C code compares these pointers (`opf == vmove`,
`op != vchange`, `lf == (void (*)(int))lindent`).  Every function ever
assigned or passed is listed. -/
inductive VOp where
  /-- `vmove` — the default `moveop`. -/
  | vmove
  /-- `vdelete` — `moveop` of `d`, default `deleteop` (`x`, `X`). -/
  | vdelete
  /-- `vchange` — `moveop` of `c`, `s`. -/
  | vchange
  /-- `vfilter` — `moveop` of `!`. -/
  | vfilter
  /-- `vyankit` — `moveop` of `y`. -/
  | vyankit
  /-- `vshftop` — `moveop` of `<`, `>`, `=`. -/
  | vshftop
  /-- `(void (*)(int))beep` — `deleteop` once an operator was given. -/
  | beep
  /-- `(void (*)(int))lindent` — marker value only: stored in ex_vops3.c's
  `lf` by `lindent` and compared in `lnext`; never called through the
  pointer. -/
  | lindent
  deriving DecidableEq, Repr, Inhabited

/-- ex_vops.c:108 `vUA1` — undo information for a `VCHNG` change: start of
the text that was added, as an offset into `linebuf` (same `Int` offset
convention as `cursor`).  Defined in ex_vops.c, also assigned in ex_vops2.c
(`vdcMID`, `vappend`).  Initially NULL in C (never read before set). -/
initialize vUA1 : Cell Int ← Cell.new 0

/-- ex_vops.c:108 `vUA2` — end of the added text (offset into `linebuf`);
see `vUA1`. -/
initialize vUA2 : Cell Int ← Cell.new 0

/-- ex_vops.c:109 `vUD1` — start of the deleted text (offset into `linebuf`,
valid for the saved image in `vutmp`); see `vUA1`. -/
initialize vUD1 : Cell Int ← Cell.new 0

/-- ex_vops.c:109 `vUD2` — end of the deleted text (offset into `linebuf`);
see `vUA1`.  Also advanced by `vmaxrep` (ex_vops2.c:1087). -/
initialize vUD2 : Cell Int ← Cell.new 0

forward_decl vUndo : ViM Unit
/-- ex_vops.c:112 `vUndo()` — the `U` command: restore the current line to
its state when the cursor first arrived on it (`vUNDsav`); beeps after a
previous `U` or when the line is not the saved one.
[original prototype: `void vUndo(void)`] -/
add_decl_doc vUndo

forward_decl vundo : (show_ : Bool) → ViM Unit
/-- ex_vops.c:139 `vundo(show)` — undo the last visual change according to
`vundkind`; `show` = update the screen afterwards (false when called from
`vmacchng` to restore the pre-macro state).
[original prototype: `void vundo(int)`] -/
add_decl_doc vundo

forward_decl vmacchng : (fromvis : Bool) → ViM Unit
/-- ex_vops.c:260 `vmacchng(fromvis)` — handle a change made inside a macro
so that the whole macro can be undone as a unit (state `vch_mac`);
`fromvis` = called from a visual command (as opposed to an ex command, which
passes false).  No-op outside open/visual.
[original prototype: `void vmacchng(int)`] -/
add_decl_doc vmacchng

forward_decl vnoapp : ViM Unit
/-- ex_vops.c:349 `vnoapp()` — initialise the undo information before an
append (`vUD1 = vUD2 = cursor`).
[original prototype: `void vnoapp(void)`] -/
add_decl_doc vnoapp

forward_decl vmove : (unused : Int) → ViM Unit
/-- ex_vops.c:370 `vmove(unused)` — the move "operator": go to
(`wdot`, `wcursor`), or to `wcursor` within the line; saves the `U`-undo
image when arriving on a new line; in hardcopy open types the characters
passed over.  The argument is ignored (callers pass the command character
or 0).  [original prototype: `void vmove(int)`] -/
add_decl_doc vmove

forward_decl vdelete : (c : Int) → ViM Unit
/-- ex_vops.c:442 `vdelete(c)` — the delete operator; `c` is the command
character that selected it (`'#'` makes it step the cursor back, `EOF` (−1)
when called from `vchange`).  [original prototype: `void vdelete(int)`] -/
add_decl_doc vdelete

forward_decl vchange : (c : Int) → ViM Unit
/-- ex_vops.c:502 `vchange(c)` — the change operator; `c` is the command
character, `EOF` (−1) when called from `vdelete` for a delete spanning line
boundaries (then no text is gathered).
[original prototype: `void vchange(int)`] -/
add_decl_doc vchange

forward_decl voOpen : (c : Int) → (cnt : Int) → ViM Unit
/-- ex_vops.c:724 `voOpen(c, cnt)` — open a new line: `c` is `'o'` (below
the current line) or `'O'` (above), `cnt` the number of blank screen lines
to open up on dumb terminals (forced to 1 with slowopen or on terminals
with insert/delete line); then gathers text with `vappend('o', 1, indent)`.
[original prototype: `void voOpen(int, register int)`] -/
add_decl_doc voOpen

forward_decl vshftop : (unused : Int) → ViM Unit
/-- ex_vops.c:804 `vshftop(unused)` — the `>`, `<` and `=` shift operators
(the operator character is taken from the global `op`); argument ignored.
[original prototype: `void vshftop(int)`] -/
add_decl_doc vshftop

forward_decl vfilter : (unused : Int) → ViM Unit
/-- ex_vops.c:830 `vfilter(unused)` — the `!` operator: read a command from
the echo area and filter the line range through it; argument ignored.
[original prototype: `void vfilter(int)`] -/
add_decl_doc vfilter

forward_decl xdw : ViM Int
/-- ex_vops.c:900 `xdw()` — exchange `dot`/`cursor` and `wdot`/`wcursor` if
needed so that `dot` comes first, check `wdot` (beep and result −1 when it
is unreasonable), `vsave`, `setLAST`, and yank the region into the named
register `vreg` and, for `c`/`d`, into register `1`.  Result: the number of
lines `wdot - dot + 1`, or −1.  [original prototype: `int xdw(void)`] -/
add_decl_doc xdw

forward_decl vshift : (unused : Int) → ViM Unit
/-- ex_vops.c:973 `vshift(unused)` — routine for `vremote` to implement
shifts: `shift(op, 1)`; argument ignored.
[original prototype: `void vshift(int)`] -/
add_decl_doc vshift

forward_decl vrep : (cnt : Int) → ViM Unit
/-- ex_vops.c:984 `vrep(cnt)` — the `r` command: replace `cnt` characters at
the cursor with the next input character (beeps when fewer than `cnt`
characters remain).  [original prototype: `void vrep(register int)`] -/
add_decl_doc vrep

forward_decl vyankit : (unused : Int) → ViM Unit
/-- ex_vops.c:1027 `vyankit(unused)` — the yank operator: line ranges via
`yank`, text within a line into `DEL` (`takeout(DEL)`); argument ignored.
[original prototype: `void vyankit(int)`] -/
add_decl_doc vyankit

forward_decl setpk : ViM Unit
/-- ex_vops.c:1059 `setpk()` — set the `pkill` variables from `cursor` and
`wcursor` so that a put knows how to put back partial text (only when
`wcursor` is non-null).  [original prototype: `void setpk(void)`] -/
add_decl_doc setpk

forward_decl vkillDEL : ViM Unit
/-- ex_vops.c:1073 `vkillDEL()` — `DEL[0] = 0`: kill the last deleted part
of a line so that `p` does not put it back (called from ex commands that
delete text).  [original prototype: `void vkillDEL(void)`] -/
add_decl_doc vkillDEL

/-- ex_voper.c:813 `(*opf)(c)` — call the operator routine designated by the
tag with the command character `c`.  `beep` ignores the argument (it is
`void beep(void)` cast to `void (*)(int)`).  `lindent` is never called
through the pointer in the reference (unreachable; no-op here). -/
def VOp.call (f : VOp) (c : Int) : ViM Unit :=
  match f with
  | .vmove => Vi.vmove c
  | .vdelete => Vi.vdelete c
  | .vchange => Vi.vchange c
  | .vfilter => Vi.vfilter c
  | .vyankit => Vi.vyankit c
  | .vshftop => Vi.vshftop c
  | .beep => Vi.beep
  | .lindent => pure ()

end Vi
