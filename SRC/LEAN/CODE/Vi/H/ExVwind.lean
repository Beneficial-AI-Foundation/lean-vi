/-
Header of `ex_vwind.c` — window-level control of the open/visual display:
showing specified lines in certain positions on the screen, forward and
backward rolls, absolute motions, contextual displays, line depth
determination.

Parameter conventions: see the module comment of `Vi.H.ExV`.  `addr`/`tp`/
`top` are line-table indices; `curs` is the nullable `linebuf` offset where
the cursor should go on the new line (`none` = `NOSTR`: the column kept by
`vmoving`, else the first non-white character; a value of −1 is legal, see
`Vi.H.ExV`); a `context`/`where` argument is one of the characters `'.'`
(centre), `'-'` (bottom), `'^'` (previous screenful), 0 or anything else
(top of screen; `'+'`, CR).
-/
import CODE.Vi.Basic
import CODE.Vi.Syntax

namespace Vi

/-! File-local, not declared: none (every function of ex_vwind.c is
external). -/

forward_decl vmoveto : (addr : Nat) → (curs : Option Int) → (context : Int) → ViM Unit
/-- ex_vwind.c:99 `vmoveto(addr, curs, context)` — move in a non-local way to
buffer line `addr`: marks the previous context (`markit`), `vsave`s, then
`vjumpto(addr, curs, context)`.
[original prototype: `void vmoveto(register line *, char *, int)`] -/
add_decl_doc vmoveto

forward_decl vjumpto : (addr : Nat) → (curs : Option Int) → (context : Int) → ViM Unit
/-- ex_vwind.c:112 `vjumpto(addr, curs, context)` — like `vmoveto` but
without marking the previous context or saving `linebuf`: show line `addr`
(in context `context` if that is non-zero, else wherever `vshow` puts it),
with change notification, and put the cursor at `curs`.
[original prototype: `void vjumpto(register line *, char *, int)`] -/
add_decl_doc vjumpto

forward_decl vupdown : (cnt : Int) → (curs : Option Int) → ViM Unit
/-- ex_vwind.c:128 `vupdown(cnt, curs)` — go down `cnt` lines (up if
negative) to the new cursor position `curs`.
[original prototype: `void vupdown(register int, char *)`] -/
add_decl_doc vupdown

forward_decl vup : (cnt : Int) → (ind : Int) → (scroll : Bool) → ViM Unit
/-- ex_vwind.c:148 `vup(cnt, ind, scroll)` — go up `cnt` lines, afterwards
preferring to be `ind` logical lines from the top of the screen.  `scroll` =
we MUST use a scroll (`^U`, `^Y`); otherwise clear and redraw if the motion
is far.  Beeps at the first line.
[original prototype: `void vup(register int, register int, int)`] -/
add_decl_doc vup

forward_decl vdown : (cnt : Int) → (ind : Int) → (scroll : Bool) → ViM Unit
/-- ex_vwind.c:196 `vdown(cnt, ind, scroll)` — like `vup`, but going down
(`ind` = preferred distance from the bottom after a scroll).  Beeps at the
last line.  [original prototype: `void vdown(register int, register int, int)`] -/
add_decl_doc vdown

forward_decl vcontext : (addr : Nat) → (where_ : Int) → ViM Unit
/-- ex_vwind.c:244 `vcontext(addr, where)` — show buffer line `addr` in the
context `where` on the screen (see the module comment): computes the new
top line and redraws from there with `vshow`.
[original prototype: `void vcontext(register line *, int)`] -/
add_decl_doc vcontext

forward_decl vclean : ViM Unit
/-- ex_vwind.c:287 `vclean()` — get a clean line in the hardcopy/one-line
open modes (rolls up one line unless the current one is blank); no-op in
visual and CRT open.  [original prototype: `void vclean(void)`] -/
add_decl_doc vclean

forward_decl vshow : (addr : Nat) → (top : Option Nat) → ViM Unit
/-- ex_vwind.c:305 `vshow(addr, top)` — show buffer line `addr` with line
`top` at the top of the screen; `top = none` (C `NOLINE`) lets `vcontext`
compute the top.  If `addr` is already on the screen only `dot`/`vcline`
change; otherwise the screen is cleared and redrawn.  Sets `dot = addr`.
[original prototype: `void vshow(line *, line *)`] -/
add_decl_doc vshow

forward_decl vreset : (inecho : Bool) → ViM Unit
/-- ex_vwind.c:347 `vreset(inecho)` — reset the display state (`vcnt`,
`vcline`, `WTOP`, `WLINES`); `inecho` = leave us at the beginning of the echo
area with `splitw` set.  (Not the `LONGJMP(vreslab, 1)` unwind, which is
`Unwind.vreset`.)  [original prototype: `void vreset(int)`] -/
add_decl_doc vreset

forward_decl vback : (tp : Nat) → (cnt : Int) → ViM Nat
/-- ex_vwind.c:362 `vback(tp, cnt)` — starting from which line preceding
buffer line `tp` do the lines use almost (but not more than) `cnt` physical
lines?  Result: that line-table index (`tp` itself for `cnt <= 0`).
Clobbers `linebuf`.
[original prototype: `line *vback(register line *, register int)`] -/
add_decl_doc vback

forward_decl vfit : (tp : Nat) → (cnt : Int) → ViM Int
/-- ex_vwind.c:381 `vfit(tp, cnt)` — how much scrolling (physical lines) will
it take to roll the `cnt` buffer lines starting at `tp` onto the screen?
Clobbers `linebuf`.  [original prototype: `int vfit(register line *, int)`] -/
add_decl_doc vfit

forward_decl vroll : (cnt : Int) → ViM Unit
/-- ex_vwind.c:400 `vroll(cnt)` — roll `cnt` lines onto the screen from
below (advancing `dot`/`vcline`), stopping early on a pending `ATTN`.
[original prototype: `void vroll(register int)`] -/
add_decl_doc vroll

forward_decl vrollR : (cnt : Int) → ViM Unit
/-- ex_vwind.c:430 `vrollR(cnt)` — roll backwards: bring `cnt` lines onto
the screen from above (moving `dot` back).
[original prototype: `void vrollR(register int)`] -/
add_decl_doc vrollR

forward_decl vcookit : (cnt : Int) → ViM Bool
/-- ex_vwind.c:463 `vcookit(cnt)` — should a scroll of `cnt` lines be done in
cooked mode (slow terminal and not a `vi` command, or more than two
screens)?  Not called anywhere in the reference.
[original prototype: `int vcookit(register int)`] -/
add_decl_doc vcookit

forward_decl vdepth : ViM Int
/-- ex_vwind.c:473 `vdepth()` — the displayed depth, in physical lines, of
the line in `linebuf` (at least 1).
[original prototype: `int vdepth(void)`] -/
add_decl_doc vdepth

forward_decl vnline : (curs : Option Int) → ViM Unit
/-- ex_vwind.c:489 `vnline(curs)` — move onto a new line: set `wcursor` from
`curs` (or, for `none`, from `vmovcol` when `vmoving`, else the first
non-white position), `cursor = linebuf`, then `vmove(0)`.
[original prototype: `void vnline(char *)`] -/
add_decl_doc vnline

end Vi
