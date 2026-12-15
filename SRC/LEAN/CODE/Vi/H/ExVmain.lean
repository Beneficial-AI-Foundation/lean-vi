/-
Header of `ex_vmain.c` — the main command decoding loop of open/visual,
some command processing, and the `cell` string helpers.

Parameter conventions: see the module comment of `Vi.H.ExV`.

Cell strings.  A C `cell *` *string* (0-terminated array of `cell` = `int`)
is an `Array Int`; its content ends at the first 0 cell or at the end of the
array, whichever comes first.  The global cell buffers of `Vi.G.Vis` (`DEL`,
`INS`, `lastcmd`, `workcmd`) are arrays of the C capacity, zero filled, and
must keep that size (in-place `set!` relies on it): `cellcpy`/`cellcat` take
the destination buffer and return it updated *without shrinking it*; a
destination that is too small grows (the C code would overflow — callers
check the capacity first, as the reference does).  `str2cell` returns just
the converted string (trimmed); store it with `cellcpy`/`cellcat`.
-/
import CODE.Vi.Basic
import CODE.Vi.CStr
import CODE.Vi.Syntax

namespace Vi

/-! File-local, not declared: none (every function of ex_vmain.c is
external). -/

/-- Tag for the `void (*f)(int)` argument of `vremote`: every function ever
passed (ex_vmain.c:585, 872, 1294; ex_vops.c:459, 579, 813, 870, 942, 959,
1035; ex_vops2.c:506).  The dispatch `(*f)(arg)` happens only inside
`vremote`, so the dispatcher is private to `Vi.ExVmain` (which imports the
headers of ex_cmdsub.c, ex_temp.c, ex_unix.c and ex_vops.c).  All of them
are `void (int)` in C; `join` and `delete` are declared with a `Bool`
parameter in `Vi.H.ExCmdsub`, so the dispatcher passes `arg != 0` to those
(every call site passes 0). -/
inductive VRemoteFn where
  /-- `join(int)` (ex_cmdsub.c; linked as `xjoin`). -/
  | join
  /-- `putreg(int)` (ex_temp.c). -/
  | putreg
  /-- `put(int)` (ex_cmdsub.c). -/
  | put
  /-- `yank(int)` (ex_cmdsub.c). -/
  | yank
  /-- `delete(int)` (ex_cmdsub.c). -/
  | delete
  /-- `vshift(int)` (ex_vops.c). -/
  | vshift
  /-- `filter(int)` (ex_unix.c). -/
  | filter
  /-- `YANKreg(int)` (ex_temp.c). -/
  | YANKreg
  deriving DecidableEq, Repr, Inhabited

forward_decl vmain : ViM Unit
/-- ex_vmain.c:97 `vmain()` — the command loop of open/visual: reads counts,
buffer names and commands, maps keys, dispatches the commands it handles
itself (redraw, scrolls, marks, `:`-escapes, puts, undo …) and passes the
rest to `operate`.  Returns on `Q`, `^\` (QUIT) or a double interrupt.
[original prototype: `void vmain(void)`] -/
add_decl_doc vmain

forward_decl grabtag : ViM Unit
/-- ex_vmain.c:1217 `grabtag()` — copy the word after `cursor` (in
`linebuf`) to `lasttag` for a `^]` tag search.
[original prototype: `void grabtag(void)`] -/
add_decl_doc grabtag

forward_decl prepapp : ViM Unit
/-- ex_vmain.c:1243 `prepapp()` — before appending lines: set `addr1` and the
command-mode undo information (`deletenone`, `appendnone`).
[original prototype: `void prepapp(void)`] -/
add_decl_doc prepapp

forward_decl vremote : (cnt : Int) → (f : VRemoteFn) → (arg : Int) → ViM Unit
/-- ex_vmain.c:1257 `vremote(cnt, f, arg)` — execute the ex-level function
`f(arg)` with the address bounds `addr1 = dot`, `addr2 = dot + cnt - 1`
(`inglobal` cleared during the call), then set `vundkind = VMANY` (if
`FIXUNDO`) and `vmcurs = 0`.
[original prototype: `void vremote(int, void (*)(int), int)`] -/
add_decl_doc vremote

forward_decl vsave : ViM Unit
/-- ex_vmain.c:1277 `vsave()` — save the current contents of `linebuf` to
the buffer if it has changed (syncing the `vutmp` undo state into the
temp file first).  [original prototype: `void vsave(void)`] -/
add_decl_doc vsave

forward_decl vzop : (hadcnt : Bool) → (cnt : Int) → (c : Int) → ViM Unit
/-- ex_vmain.c:1322 `vzop(hadcnt, cnt, c)` — do a `z` operation: `hadcnt` =
an explicit line number `cnt` was given, `c` is the context character
(`+ - ^ .` CR NL; `=`-style in open mode).
[original prototype: `void vzop(int, int, register int)`] -/
add_decl_doc vzop

forward_decl str2cell : (src : ByteArray) → ViM (Array Int)
/-- ex_vmain.c:1408 `str2cell(dst, src)` — convert the C string `src` (up to
its first NUL byte / its end) into a cell string, one cell per (multibyte)
character as decoded by `nextc` (reads `mb_cur_max`, hence `ViM`).  The
result is the converted string, exactly `cellen` cells without the
terminating 0; the C function stores it (with the terminator) at `dst`,
which the caller does with `cellcpy dst (← str2cell src)` — or with
`cellcat` when `dst` is the end of an existing string as in `addto`
(ex_vget.c:516–518) — and returns `dst`.
[original prototype: `cell *str2cell(cell *, register char *)`] -/
add_decl_doc str2cell

/-- ex_vmain.c:1445 `cellen(cp)` — length of the cell string `cp` (number of
cells before the first 0 cell / the end of the array).
[original prototype: `size_t cellen(register cell *)`] -/
def cellen (cp : Array Int) : Nat := Id.run do
  let mut n := 0
  while n < cp.size && cp[n]! != 0 do
    n := n + 1
  return n

/-- Helper of `cellcpy`/`cellcat` (no C counterpart): store the cell string
`src` followed by a 0 cell into `dst` starting at index `pos`; the other
cells of `dst` are unchanged and `dst` never shrinks. -/
def cellstore (dst : Array Int) (pos : Nat) (src : Array Int) : Array Int := Id.run do
  let n := cellen src
  let mut d := dst
  while d.size < pos + n + 1 do
    d := d.push 0
  for i in [0:n] do
    d := d.set! (pos + i) src[i]!
  return d.set! (pos + n) 0

/-- ex_vmain.c:1436 `cellcpy(dst, src)` — copy the cell string `src`
(including its terminating 0) to the start of the buffer `dst`; the result
is the updated `dst` (same size, cells behind the terminator unchanged, as
in C).  E.g. `lastcmd.modify (cellcpy · workcmd)`.
[original prototype: `cell *cellcpy(cell *, register cell *)`] -/
def cellcpy (dst src : Array Int) : Array Int :=
  cellstore dst 0 src

/-- ex_vmain.c:1455 `cellcat(dst, src)` — append the cell string `src` to
the cell string in the buffer `dst`; the result is the updated `dst`.
[original prototype: `cell *cellcat(cell *, register cell *)`] -/
def cellcat (dst src : Array Int) : Array Int :=
  cellstore dst (cellen dst) src

/-- ex_vmain.c:1427 `cell2str(dst, src)` — convert a cell string to a C
string by truncating every cell to a `char` (`*cp++ = *src++`); like the C
loop it stops at the first cell whose low byte is 0.  The result is the
string written to `dst` (without NUL).  Not called anywhere in the
reference.  [original prototype: `char *cell2str(char *, register cell *)`] -/
def cell2str (src : Array Int) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for c in src do
    let ch := (c % 256).toNat.toUInt8
    if ch == 0 then
      break
    b := b.push ch
  return b

end Vi
