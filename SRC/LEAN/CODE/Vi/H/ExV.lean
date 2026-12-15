/-
Header of `ex_v.c` — entry points to open and visual mode from the command
mode processor, checking of terminal characteristics, set-up and tear-down of
the visual state.

Conventions shared by all visual-layer headers (`Vi.H.ExV*`):

* **Pointers into `linebuf`** (`cursor`, `wcursor`, `curs`, `nc`, `cp` …) are
  `Int` byte offsets relative to `linebuf[0]`, **not** `Nat` (deviation from
  PORTING.md §3): the reference deliberately lets `wcursor` take the value
  `linebuf - 1` ("fell off the left edge", ex_voper.c:869/882/915, tested by
  `margin()`, `wcursor < linebuf` in `vdelete`/`vchange`/`takeout`) and passes
  such pointers on (`vupdown(cnt, wcursor)` → `vnline` → `vsetcurs` →
  `column`, `vcursaft(cursor - 1)`).  Offset `-1` therefore is a legal value.
  A *nullable* pointer (`NOSTR`, `wcursor = 0`) is `Option Int`.
* **Pointers into `genbuf`** (`gcursor`) are `Nat` offsets.
* **`line *`** is a `Nat` index into the line table; a nullable one
  (`NOLINE`) is `Option Nat`.
* **`cell *` into the screen image** is a flat `Nat` index into the backing
  store `vtube0` (the reference's `vtube[l]` are pointers into that single
  block; `vtube[l] + col` is "offset of row `l`" + `col`).
* Physical screen lines/columns, logical line numbers `l`, counts and depths
  are `Int` (the reference passes negative values, e.g. `vreplace(-1000, …)`,
  `vdellin(WTOP, need, -1)`).
* C `int` parameters/results that are strictly truth values are `Bool`.
-/
import CODE.Vi.Basic
import CODE.Vi.Sys
import CODE.Vi.CStr
import CODE.Vi.Syntax

namespace Vi

/-!
File-local, not declared (owned by `Vi.ExV`):
* `static void tubesizes(void)` (ex_v.c:135) — (re)allocates `vlinfo`, `vtube`
  and the screen store `atube`.
* `static cell *atube` (ex_v.c:129) — the screen backing store handed to
  `vok`; in the port it is the storage behind `vtube0`.
* `JMP_BUF venv` (ex_v.c:128) — target of `onwinch`'s `LONGJMP(venv, 1)`;
  the `SETJMP(venv)` sites are in `oop` and `vop` only.
-/

forward_decl oop : ViM Unit
/-- ex_v.c:161 `oop()` — enter open mode (`:open`).  Parses the optional
`/pat/` from the command input, chooses `bastate`
(HARDOPEN/CRTOPEN/ONEOPEN), runs `vmain` and restores the terminal with
`ovend`.  Contains a `SETJMP(venv)` re-entry point for window-size changes
(see `onwinch`).  [original prototype: `void oop(void)`] -/
add_decl_doc oop

forward_decl ovbeg : ViM Unit
/-- ex_v.c:241 `ovbeg()` — common checks before open/visual (`open` option
set, not recursive), sets `Vlines`, calls `fixzero`, `setdot`, skips white
space in the command input and sets `dot = addr2`.
[original prototype: `void ovbeg(void)`] -/
add_decl_doc ovbeg

forward_decl ovend : (f : ByteArray) → ViM Unit
/-- ex_v.c:258 `ovend(f)` — leave open/visual: clear the echo line, restore
the terminal modes `f` (the value returned by `ostart()` when the mode was
entered; raw `struct termios` bytes as produced by `Sys.tcgetattr`), undo
`savevis`, reset `inopen` and report line-count changes.
[original prototype: `void ovend(struct termios)`] -/
add_decl_doc ovend

forward_decl vop : ViM Unit
/-- ex_v.c:280 `vop()` — enter visual mode (`:visual`), falling back to
`oop` with "[Using open mode]" when the terminal cannot do visual and the
editor was started as `vi` (`initev`).  Contains the second `SETJMP(venv)`
re-entry point (see `onwinch`).  [original prototype: `void vop(void)`] -/
add_decl_doc vop

forward_decl fixzero : ViM Unit
/-- ex_v.c:358 `fixzero()` — hack to allow entry to visual with an empty
buffer: appends one empty line (keeping `chng`), bumps `fixedzero`, sets
`addr1 = addr2 = one`; otherwise only turns `addr2 == zero` into `one`.
[original prototype: `void fixzero(void)`] -/
add_decl_doc fixzero

forward_decl savevis : ViM Unit
/-- ex_v.c:387 `savevis()` — save all buffer lines between `unddol` and
`truedol` before visual (no-op inside a global).
[original prototype: `void savevis(void)`] -/
add_decl_doc savevis

forward_decl undvis : ViM Unit
/-- ex_v.c:403 `undvis()` — restore a sensible undo state after
open/visual (moves the saved lines back, clears `pkill`, re-arms SIGINT).
[original prototype: `void undvis(void)`] -/
add_decl_doc undvis

forward_decl setwind : ViM Unit
/-- ex_v.c:424 `setwind()` — set the window parameters (`WCOLS`, `basWTOP`,
`WTOP`, `WBOT`, `WECHO`, `ZERO`, `state`, `WLINES` …) from `bastate` and the
screen-buffer size.  [original prototype: `void setwind(void)`] -/
add_decl_doc setwind

forward_decl vok : ViM Unit
/-- ex_v.c:465 `vok(atube)` — can we do open/visual on this terminal?  If so
divide the screen store into lines (`vtube[ZERO..WECHO]`), clear it and
initialise the visual state variables (`inopen = 1`, SIGINT → `vintr`, …).
The C parameter is always the file-static `atube` of ex_v.c, i.e. the block
that becomes `vtube0`; the port has no separate pointer to it, so the
parameter is dropped (rows are flat offsets `k * WCOLS` into `vtube0`, and
`vutmp`, which C places behind the screen cells in the same block, is a
buffer of its own).  [original prototype: `void vok(register cell *)`] -/
add_decl_doc vok

forward_decl vintr : (signum : Int) → ViM Unit
/-- ex_v.c:501 `vintr(signum)` — SIGINT handler while in open/visual:
re-arms itself, calls `onintr` when `vcatch` is set (never returns then),
otherwise ungets `ATTN`, drains output and, if a terminal read is in progress
(`doingread`, declared in `Vi.H.ExVget`), clears `doingread` and does
`LONGJMP(readbuf, 1)`.  In the port handlers run synchronously from `pollsig`;
`doingread` can only be set while `getbr` is inside its read, so the longjmp
is modelled by returning with `doingread = false`: `getbr` checks the flag
after the read/poll point and takes its `SETJMP(readbuf)` return path
(`goto getATTN`).  `signum` is the signal number (ignored).
[original prototype: `void vintr(int)`] -/
add_decl_doc vintr

forward_decl vsetsiz : (size : Int) → ViM Unit
/-- ex_v.c:523 `vsetsiz(size)` — set the visual window size to `size` lines
(takes effect at the next redraw); only in `bastate == VISUAL`.
[original prototype: `void vsetsiz(int)`] -/
add_decl_doc vsetsiz

forward_decl onwinch_ : (signum : Int) → ViM Unit
/-- ex_v.c:540 `onwinch(signum)` — SIGWINCH handler: `vsave()`,
`setty(normf)`, then `LONGJMP(venv, 1)` back into `oop`/`vop`.  Never returns
normally; this declaration is the raw entry (use `onwinch`).  The non-local
exit to the `SETJMP(venv)` site is `throw Unwind.winch`, which passes
through every `.reset`/`.vreset` handler and is caught only in `oop`/`vop`.  [original prototype: `void onwinch(int)`] -/
add_decl_doc onwinch_

/-- ex_v.c:540 `onwinch(signum)` — polymorphic wrapper of `onwinch_`
(never returns; the trailing throw is unreachable and only provides the
type). -/
@[inline] def onwinch (signum : Int) : ViM α := do
  onwinch_ signum
  throw Unwind.winch

end Vi
