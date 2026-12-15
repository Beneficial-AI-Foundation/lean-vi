/-
`SPEC.ViSpec.Definitions.LineListModel` (namespace `Vi.LineTable`) — the pure transformations of
the line table, on a plain list of numbers.  The editor and its helper programs do not run these
definitions (the unit test `implequiv` does). Some storage specs use this model in their
statements. The editing and mark specs use it only in proofs.
(Formerly `CODE/Vi/Core/LineTable.lean`.)

The reference keeps the buffer as an array of temp-file addresses
(`line *fendcore`; `zero` = index 0, `one` = 1, `dot`, `dol`), followed by
the lines saved for undo (`dol+1 .. unddol`) and the open/visual save area
(`unddol+1 .. truedol`). The operations modelled here rearrange addresses
without moving the line text. The loops are specified here on
`Array Nat`; the engine runs the `Vi.LineTab` versions (4-byte entries in a
`ByteArray`, block moves by `ByteArray.copySlice`), which are proved equal to
these definitions under `LineTab.toArray` (`PROOF.ViProofs.Lemmas.LineTab`):

* `reverseRange` — ex_subr.c:734 `reverse(a1, a2)`;
* `rotate` — the three-`reverse` block swap of `delete`, `move1` and `undo`
  (ex_cmdsub.c);
* `openSlot` — the slot opening of `append` (ex_cmdsub.c:126-131);
* `copyDown` — the ascending copies of `squish` and of `delete` without undo
  (ex_cmdsub.c:224-226, 268-271);
* `clearMarks` — `for (ad1 = addr1; ad1 <= ad2;) *ad1++ &= ~01;` of `move1`;
* `findLine` — the search of ex_subr.c:302 `getmark`.

Stores use `set!` where the loop of the port used it (`append`, `squish`,
`delete`) and `setIfInBounds` where it used that (`reverse`): logically the
same function (`Array.set!_eq_setIfInBounds`).  Where the model is run (the unit test
`implequiv`; the editor and its helper programs do not run it), `Array.set!` also
reports an out-of-bounds index with a panic message.  The packed table's own `set!`
(`CODE/Vi/Core/LineTab.lean`) stores through `ByteArray.set!`, which is silent out of
range.

Laws: `PROOF.ViProofs.Lemmas.LineTable`.
-/

namespace Vi.LineTable

/-! These definitions are the specification of the line-table operations on
`Array Nat`.  The engine stores the table as `Vi.LineTab` (4-byte entries in a
`ByteArray`, `CODE/Vi/Core/LineTab.lean`), whose operations are proved to commute
with these definitions (`PROOF.ViProofs.Lemmas.LineTab`).  An earlier version
replaced the compiled code of these definitions by native loops (`lv_lt_*`);
there is no native code for them any more (decision D-055 of the evidence repository). -/

/-- ex_subr.c:734 `reverse(a1, a2)` — reverse the entries `lo ..< hi`:

```c
for (;;) {
    t = *--a2;
    if (a2 <= a1) return;
    *a2 = *a1;
    *a1++ = t;
}
```
Out-of-range indices read as 0 and are not stored (`getD` /
`setIfInBounds`), exactly as the previous loop of the port did. -/
def reverseRange (a : Array Nat) (lo hi : Nat) : Array Nat :=
  if lo + 1 < hi then
    let t := a.getD (hi - 1) 0
    reverseRange ((a.setIfInBounds (hi - 1) (a.getD lo 0)).setIfInBounds lo t) (lo + 1) (hi - 1)
  else a
termination_by hi - lo

/-- `reverse(lo, mid); reverse(mid, hi); reverse(lo, hi);` — swap the blocks
`lo ..< mid` and `mid ..< hi` (the block `mid ..< hi` ends up at `lo`). -/
def rotate (a : Array Nat) (lo mid hi : Nat) : Array Nat :=
  reverseRange (reverseRange (reverseRange a lo mid) mid hi) lo hi

/-- The loop `for (rdot = dot; a1 > rdot;) *--a2 = *--a1;` of `append`
(ex_cmdsub.c:129): entries `lo ..< p` move up by one (descending). -/
def shiftUp (t : Array Nat) (lo p : Nat) : Array Nat :=
  if lo < p then shiftUp (t.set! p (t.getD (p - 1) 0)) lo (p - 1) else t
termination_by p

/-- ex_cmdsub.c:126-131 — open a zero slot at `rdot` for a new line, using the
free entry `top` (= the old `truedol + 1`): `shiftUp`, then `*rdot = 0`. -/
def openSlot (t : Array Nat) (rdot top : Nat) : Array Nat :=
  (shiftUp t rdot top).set! rdot 0

/-- `do *a1++ = *a2++; while (a2 < stop);` — ascending copy of the entries
`q ..< stop` to `p ..` (at least one entry is copied). -/
def copyDown (t : Array Nat) (p q stop : Nat) : Array Nat :=
  let t := t.set! p (t.getD q 0)
  if q + 1 < stop then copyDown t (p + 1) (q + 1) stop else t
termination_by stop - q

/-- `for (ad1 = lo; ad1 <= hi;) *ad1++ &= ~01;` — clear the global-command
mark bit of the entries `lo ..= hi`. -/
def clearMarks (t : Array Nat) (lo hi : Nat) : Array Nat :=
  if lo ≤ hi then clearMarks (t.modify lo fun v => v - v % 2) (lo + 1) hi else t
termination_by hi + 1 - lo

/-- The search of ex_subr.c:302 `getmark`: the first index in `addr ..= d`
whose entry, without the mark bit, equals `v`. -/
def findLine (ft : Array Nat) (v addr d : Nat) : Option Nat :=
  if addr ≤ d then
    let e := ft.getD addr 0
    if v == e - e % 2 then some addr else findLine ft v (addr + 1) d
  else none
termination_by d + 1 - addr

/-- The scan `for (a1 = …; a1 <= dol; a1++) if (*a1 & 01)` of `global`
(ex_re.c:284-285): the first index in `a ..= hi` whose entry has the
global-command mark bit (entries past the end read as 0).  The reference
restarts it from line 1 after every marked line, so `:g` is quadratic there
too; the native version scans as fast as the C loop. -/
def findMarked (t : Array Nat) (a hi : Nat) : Option Nat :=
  if a ≤ hi then
    if t.getD a 0 % 2 == 1 then some a else findMarked t (a + 1) hi
  else none
termination_by hi + 1 - a

/-- ex_subr.c:222 `copyw(to, from, size)` — `for (i = 0; i < size; i++)
to[i] = from[i]` on the line table: ascending copy of `n` entries (reads past
the end give 0, stores past the end are dropped, as the port's loop did). -/
def copyAsc (a : Array Nat) (to src n : Nat) : Array Nat :=
  (List.range n).foldl (fun a i => a.setIfInBounds (to + i) (a.getD (src + i) 0)) a

/-- ex_subr.c:232 `copywR(to, from, size)` — `while (--size >= 0)
to[size] = from[size]`: the same copy in descending order. -/
def copyDesc (a : Array Nat) (to src : Nat) : Nat → Array Nat
  | 0 => a
  | k + 1 => copyDesc (a.setIfInBounds (to + k) (a.getD (src + k) 0)) to src k

end Vi.LineTable
