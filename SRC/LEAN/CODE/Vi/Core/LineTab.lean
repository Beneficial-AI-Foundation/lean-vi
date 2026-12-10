/-
`CODE.Vi.Core.LineTab` — the line table as the engine stores it.

The reference keeps the buffer as an array of `line` values (`int`, 4 bytes in
the frozen build: ex.h:192 `typedef int line;`), starting at `fendcore`.  The
port stores the same thing: a `ByteArray` with one 4-byte little-endian entry
per `line`, i.e. exactly the bytes the reference has in memory (and writes to
the temp file in `synctmp`, ex_temp.c:393).  Entry `i` occupies bytes
`4*i .. 4*i+3`; a stored value is kept modulo 2^32, as the C `int` store keeps
it.

Why bytes and not `Array Nat` (session 11, docs/DECISIONS.md D-055): the
editing commands move large blocks of the table (the block swaps of `delete`,
`move` and `undo`, the slot opening of `append`, the undo snapshots of
`save`).  On a `ByteArray` these moves are `ByteArray.copySlice`, a Lean-core
primitive (a `memmove` in the runtime), so the editor needs no project-native
code for them; per-element loops over `Array Nat` measured 2-9 times slower
than the reference's C loops and missed the D-009 ceilings.

Every operation here has a specification in `SPEC.ViSpec.Definitions.LineListModel` (on
`Array Nat`, the representation the proofs were first written for); `toArray`
decodes a table, and `PROOF.ViProofs.Lemmas.LineTab` proves that each operation
commutes with it.  Operations take a fast path (block copies, byte scans) when
every index is in range, and otherwise run the specification's own loop on the
table — out-of-range indices read as 0, stores past the end are dropped (by
`set!` too, and without a message: unlike `Array.set!`, `ByteArray.set!` prints none).
-/
-- (the list model is SPEC.ViSpec.Definitions.LineListModel; this module does not use it)

namespace Vi

/-- The line table: 4-byte little-endian entries (see the module comment). -/
structure LineTab where
  /-- The bytes; entry `i` is `data[4*i] … data[4*i+3]`. -/
  data : ByteArray
deriving Inhabited

namespace LineTab

/-- Number of entries. -/
@[inline] def size (t : LineTab) : Nat := t.data.size / 4

/-- The empty table. -/
def empty : LineTab := ⟨ByteArray.empty⟩

/-- Little-endian 32-bit value of the bytes at `o … o+3`. -/
@[inline] def rd (d : ByteArray) (o : Nat) (h : o + 3 < d.size) : Nat :=
  ((d[o]'(by omega)).toUInt32 ||| ((d[o+1]'(by omega)).toUInt32 <<< 8) |||
    ((d[o+2]'(by omega)).toUInt32 <<< 16) ||| ((d[o+3]'(by omega)).toUInt32 <<< 24)).toNat

/-- Store `v % 2^32` little-endian at `o … o+3` (bytes past the end are dropped). -/
@[inline] def wr (d : ByteArray) (o : Nat) (v : Nat) : ByteArray :=
  let w := v.toUInt32
  (((d.set! o w.toUInt8).set! (o+1) (w >>> 8).toUInt8).set! (o+2) (w >>> 16).toUInt8).set! (o+3)
    (w >>> 24).toUInt8

/-- Entry `i`, or `dflt` past the end (`Array.getD`). -/
@[inline] def getD (t : LineTab) (i dflt : Nat) : Nat :=
  if h : 4 * i + 3 < t.data.size then rd t.data (4 * i) h else dflt

/-- Entry `i`; past the end: the runtime's out-of-bounds panic, then 0 (`Array.get!`).  The panic text is
written out with the module name and position it had before the module was renamed: it is behaviour. -/
@[inline] def get! (t : LineTab) (i : Nat) : Nat :=
  if h : 4 * i + 3 < t.data.size then rd t.data (4 * i) h else panicWithPosWithDecl "Vi.Core.LineTab" "Vi.LineTab.get!" 64 63 "index out of bounds"

/-- Store `v` (modulo 2^32) as entry `i`; no effect past the end
(`Array.setIfInBounds`). -/
@[inline] def setIfInBounds (t : LineTab) (i v : Nat) : LineTab :=
  if 4 * i + 3 < t.data.size then ⟨wr t.data (4 * i) v⟩ else t

/-- Like `setIfInBounds`: a store past the end leaves the table alone and prints nothing (the
`else` branch was meant to keep the message of `Array.set!`; `ByteArray.set!` has none). -/
@[inline] def set! (t : LineTab) (i v : Nat) : LineTab :=
  if 4 * i + 3 < t.data.size then ⟨wr t.data (4 * i) v⟩
  else ⟨t.data.set! t.data.size 0⟩    -- always out of range: no change, no message

/-- Apply `f` to entry `i` (no effect past the end; `Array.modify`). -/
@[inline] def modify (t : LineTab) (i : Nat) (f : Nat → Nat) : LineTab :=
  if h : 4 * i + 3 < t.data.size then ⟨wr t.data (4 * i) (f (rd t.data (4 * i) h))⟩ else t

/-- Append an entry (`Array.push`). -/
@[inline] def push (t : LineTab) (v : Nat) : LineTab :=
  let w := v.toUInt32
  ⟨(((t.data.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push (w >>> 24).toUInt8⟩

-- (pushZeros: SPEC/ViSpec/Definitions/LineTabView.lean)
--
--

/-- The table with one entry `v` (`#[v]`). -/
def single (v : Nat) : LineTab := empty.push v

-- (toArray: SPEC/ViSpec/Definitions/LineTabView.lean)
--

/-! ### Block operations (specifications: `SPEC.ViSpec.Definitions.LineListModel`) -/

/-- Move `n` entries from `src` to `to` (`memmove`: correct for overlapping
blocks).  Caller guarantees both blocks are inside the table. -/
@[inline] def moveBlock (d : ByteArray) (to src n : Nat) : ByteArray :=
  (d.extract (4 * src) (4 * (src + n))).copySlice 0 d (4 * to) (4 * n)

/-- `LineTable.reverseRange` (ex_subr.c:734 `reverse`): the specification's
loop on the table (the engine moves blocks with `rotate`). -/
def reverseRange (a : LineTab) (lo hi : Nat) : LineTab :=
  if lo + 1 < hi then
    let t := a.getD (hi - 1) 0
    reverseRange ((a.setIfInBounds (hi - 1) (a.getD lo 0)).setIfInBounds lo t) (lo + 1) (hi - 1)
  else a
termination_by hi - lo

/-- `LineTable.rotate`: swap the blocks `lo ..< mid` and `mid ..< hi`
(`reverse(lo, mid); reverse(mid, hi); reverse(lo, hi);`). -/
def rotate (a : LineTab) (lo mid hi : Nat) : LineTab :=
  if lo ≤ mid ∧ mid ≤ hi ∧ 4 * hi ≤ a.data.size then
    let left := a.data.extract (4 * lo) (4 * mid)
    let d := moveBlock a.data lo mid (hi - mid)
    ⟨left.copySlice 0 d (4 * (lo + (hi - mid))) (4 * (mid - lo))⟩
  else
    reverseRange (reverseRange (reverseRange a lo mid) mid hi) lo hi

/-- `LineTable.shiftUp`, the specification's loop. -/
def shiftUpLoop (t : LineTab) (lo p : Nat) : LineTab :=
  if lo < p then shiftUpLoop (t.set! p (t.getD (p - 1) 0)) lo (p - 1) else t
termination_by p

/-- `LineTable.shiftUp`: entries `lo ..< p` move up by one (the loop
`for (rdot = dot; a1 > rdot;) *--a2 = *--a1;` of `append`). -/
def shiftUp (t : LineTab) (lo p : Nat) : LineTab :=
  if lo < p ∧ 4 * p + 3 < t.data.size then ⟨moveBlock t.data (lo + 1) lo (p - lo)⟩
  else shiftUpLoop t lo p

/-- `LineTable.openSlot` (ex_cmdsub.c:126-131). -/
def openSlot (t : LineTab) (rdot top : Nat) : LineTab :=
  (shiftUp t rdot top).set! rdot 0

/-- `LineTable.copyDown`, the specification's loop. -/
def copyDownLoop (t : LineTab) (p q stop : Nat) : LineTab :=
  let t := t.set! p (t.getD q 0)
  if q + 1 < stop then copyDownLoop t (p + 1) (q + 1) stop else t
termination_by stop - q

/-- `LineTable.copyDown`: `do *a1++ = *a2++; while (a2 < stop);` (at least one
entry).  An ascending copy downwards (`p ≤ q`) is a `memmove`. -/
def copyDown (t : LineTab) (p q stop : Nat) : LineTab :=
  let n := if q + 1 < stop then stop - q else 1
  if p ≤ q ∧ 4 * (q + n) ≤ t.data.size then ⟨moveBlock t.data p q n⟩
  else copyDownLoop t p q stop

/-- `LineTable.copyAsc`, the specification's loop. -/
def copyAscLoop (a : LineTab) (to src n : Nat) (i : Nat) : LineTab :=
  if i < n then copyAscLoop (a.setIfInBounds (to + i) (a.getD (src + i) 0)) to src n (i + 1) else a
termination_by n - i

/-- `LineTable.copyAsc` (ex_subr.c:222 `copyw`): ascending copy of `n`
entries.  Without a harmful overlap (`to ≤ src`, or disjoint blocks) it is a
`memmove`. -/
def copyAsc (a : LineTab) (to src n : Nat) : LineTab :=
  if (to ≤ src ∨ src + n ≤ to) ∧ 4 * (src + n) ≤ a.data.size ∧ 4 * (to + n) ≤ a.data.size then
    ⟨moveBlock a.data to src n⟩
  else copyAscLoop a to src n 0

/-- `LineTable.copyDesc`, the specification's loop. -/
def copyDescLoop (a : LineTab) (to src : Nat) : Nat → LineTab
  | 0 => a
  | k + 1 => copyDescLoop (a.setIfInBounds (to + k) (a.getD (src + k) 0)) to src k

/-- `LineTable.copyDesc` (ex_subr.c:232 `copywR`): descending copy of `n`
entries; a `memmove` unless the blocks overlap with `to < src`. -/
def copyDesc (a : LineTab) (to src n : Nat) : LineTab :=
  if (src ≤ to ∨ to + n ≤ src) ∧ 4 * (src + n) ≤ a.data.size ∧ 4 * (to + n) ≤ a.data.size then
    ⟨moveBlock a.data to src n⟩
  else copyDescLoop a to src n

/-! ### Scans over the global-command mark bit (bit 0 of the low byte) -/

theorem size_set (d : ByteArray) (i : Nat) (b : UInt8) (h : i < d.size) : (d.set i b h).size = d.size := by
  cases d; simp [ByteArray.set, ByteArray.size]

/-- Clear bit 0 of the bytes at offsets `o, o+4, … < lim`. -/
def clearOdd (d : ByteArray) (o lim : USize) (hl : lim.toNat ≤ d.size) : ByteArray :=
  if h : o < lim then
    have ho : o.toNat < d.size := by have := USize.lt_iff_toNat_lt.mp h; omega
    let d' := d.set o.toNat ((d[o.toNat]'ho) &&& 0xFE) ho
    if hw : o < o + 4 then clearOdd d' (o + 4) lim (by rw [size_set]; exact hl) else d'
  else d
termination_by lim.toNat - o.toNat
decreasing_by
  have h1 := USize.lt_iff_toNat_lt.mp h
  have h2 := USize.lt_iff_toNat_lt.mp hw
  omega

/-- The first offset among `o, o+4, … < lim` whose byte is odd, else `lim`. -/
def scanOdd (d : ByteArray) (o lim : USize) (hl : lim.toNat ≤ d.size) : USize :=
  if h : o < lim then
    have ho : o.toNat < d.size := by have := USize.lt_iff_toNat_lt.mp h; omega
    if (d[o.toNat]'ho) &&& 1 == 1 then o
    else if hw : o < o + 4 then scanOdd d (o + 4) lim hl else lim
  else lim
termination_by lim.toNat - o.toNat
decreasing_by
  have h1 := USize.lt_iff_toNat_lt.mp h
  have h2 := USize.lt_iff_toNat_lt.mp hw
  omega

/-- `LineTable.clearMarks`, the specification's loop. -/
def clearMarksLoop (t : LineTab) (lo hi : Nat) : LineTab :=
  if lo ≤ hi then clearMarksLoop (t.modify lo fun v => v - v % 2) (lo + 1) hi else t
termination_by hi + 1 - lo

/-- `LineTable.clearMarks`: `for (ad1 = lo; ad1 <= hi;) *ad1++ &= ~01;`
(entries past the end are not stored). -/
def clearMarks (t : LineTab) (lo hi : Nat) : LineTab :=
  let lim := 4 * min (hi + 1) t.size
  if hc : 4 * lo < lim ∧ lim < USize.size then
    ⟨clearOdd t.data (4 * lo).toUSize lim.toUSize (by
      simp only [Nat.toUSize_eq, USize.toNat_ofNat']
      have : lim ≤ t.data.size :=
        Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.min_le_right _ _)) (Nat.mul_div_le t.data.size 4)
      rw [Nat.mod_eq_of_lt hc.2]; exact this)⟩
  else clearMarksLoop t lo hi

/-- `LineTable.findMarked`, the specification's loop. -/
def findMarkedLoop (t : LineTab) (a hi : Nat) : Option Nat :=
  if a ≤ hi then
    if t.getD a 0 % 2 == 1 then some a else findMarkedLoop t (a + 1) hi
  else none
termination_by hi + 1 - a

/-- `LineTable.findMarked` (the scan of `global`, ex_re.c:284-285): the first
index in `a ..= hi` whose entry has the mark bit (entries past the end read
as 0). -/
def findMarked (t : LineTab) (a hi : Nat) : Option Nat :=
  let lim := 4 * min (hi + 1) t.size
  if hc : 4 * a < lim ∧ lim < USize.size then
    let r := scanOdd t.data (4 * a).toUSize lim.toUSize (by
      simp only [Nat.toUSize_eq, USize.toNat_ofNat']
      have : lim ≤ t.data.size :=
        Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.min_le_right _ _)) (Nat.mul_div_le t.data.size 4)
      rw [Nat.mod_eq_of_lt hc.2]; exact this)
    if r.toNat < lim then some (r.toNat / 4) else none
  else findMarkedLoop t a hi

/-- `LineTable.findLine` (the search of `getmark`, ex_subr.c:302). -/
def findLine (ft : LineTab) (v addr d : Nat) : Option Nat :=
  if addr ≤ d then
    let e := ft.getD addr 0
    if v == e - e % 2 then some addr else findLine ft v (addr + 1) d
  else none
termination_by d + 1 - addr

/-- `TempFile.ptrBytes`: the `n` entries from index `a` as `write` sees them
(4 bytes each, little endian; entries past the end read as 0). -/
def ptrBytes (ft : LineTab) (a n : Nat) : ByteArray :=
  if 4 * (a + n) ≤ ft.data.size then ft.data.extract (4 * a) (4 * (a + n))
  else ⟨Array.ofFn (n := 4 * n) fun k =>
    let v := (ft.getD (a + k.val / 4) 0).toUInt32
    (v >>> (8 * (k.val % 4)).toUInt32).toUInt8⟩

end LineTab
end Vi
