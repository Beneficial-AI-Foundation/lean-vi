/-
Equivalence test of the compiled line-table and `strlen` code against the
specifications (run by `SRC/scripts/proofs-check.sh`; session 11, D-055).

The engine stores the line table as `Vi.LineTab` (4-byte entries in a
`ByteArray`, `CODE/Vi/Core/LineTab.lean`); the specifications are the `Array Nat`
definitions of `SPEC/ViSpec/Definitions/LineListModel.lean` and `Vi.TempFile.ptrBytes`.  For every
input, the `LineTab` operation applied to `ofArray a` is decoded with
`toArray` and compared with the specification applied to `a` with every entry
reduced modulo 2^32 (the `int` store of the reference; `LineTab` keeps values
modulo 2^32).  `strlen` and `ccopyN`: compiled code runs `cstrlenFromImpl` and
`ccopyNImpl`
(`@[implemented_by]` or `@[csimp]`); it is compared with a copy of the
definition proved equal to it below.  The theorems of
`PROOF.ViProofs.Lemmas.LineTab` prove the same equalities; this test is the
executable cross-check.

Input families (as the former native-equivalence test):
* exhaustive small shapes: every array length 0..8 with several contents
  (odd/even entries, an entry of 2^70 + i), every index tuple drawn from
  0..10 plus huge indices (2^63, 2^64 + 3), except tuples whose specification
  would iterate more than 64 times;
* byte arrays: every array of length 0..8 over {0, 1, 255}, every start 0..10
  and 2^64 + 3;
* random large shapes from the recorded seed `SEED` (arrays up to 3000
  entries / 5000 bytes, indices up to the size + 5).

Prints the number of comparisons per function; exit status 1 if any differs.
-/
import CODE.Vi.Core.LineTab
import SPEC.ViSpec.Definitions.LineListModel
import SPEC.ViSpec.Definitions.LineTabView
import CODE.Vi.Core.TempFile
import SPEC.ViSpec.Definitions.TempFileModel
import CODE.Vi.CStr

set_option linter.deprecated false

namespace ImplEquiv
open Vi

/-! ### Copy of the `strlen` definition, proved equal to it -/

def specCstrlenFrom (b : ByteArray) (i : Nat) : Nat := go 0
where
  go (n : Nat) : Nat :=
    if h : i + n < b.size then
      if b[i + n] != 0 then go (n + 1) else n
    else n
  termination_by b.size - (i + n)

theorem specCstrlenFrom_eq : @specCstrlenFrom = @cstrlenFrom := by
  funext b i
  suffices ∀ n, specCstrlenFrom.go b i n = cstrlenFrom.go b i n from this 0
  intro n
  induction n using cstrlenFrom.go.induct b i with
  | case1 n h hne ih => rw [specCstrlenFrom.go, cstrlenFrom.go, dif_pos h, dif_pos h, if_pos hne, if_pos hne]; exact ih
  | case2 n h hz => rw [specCstrlenFrom.go, cstrlenFrom.go, dif_pos h, dif_pos h, if_neg hz, if_neg hz]
  | case3 n h => rw [specCstrlenFrom.go, cstrlenFrom.go, dif_neg h, dif_neg h]

/-- Copy of `ccopyN` (whose compiled code is `ccopyNImpl`). -/
def specCcopyN (g : ByteArray) (dst : Nat) (src : ByteArray) (srcOff : Nat) : Nat → ByteArray
  | 0 => g
  | n + 1 => specCcopyN (cset g dst (cget src srcOff)) (dst + 1) src (srcOff + 1) n

theorem specCcopyN_eq : @specCcopyN = @ccopyN := by
  funext g dst src srcOff n
  induction n generalizing g dst srcOff with
  | zero => rfl
  | succ n ih => simp only [specCcopyN, ccopyN, ih]

/-! ### Driver -/

/-- Seed of the random large shapes. -/
def SEED : Nat := 20261202

def H1 : Nat := 2 ^ 63
def H2 : Nat := 2 ^ 64 + 3
def idxs : List Nat := List.range 11 ++ [H1, H2]

/-- Array contents of length `n`. -/
def contents (n : Nat) : List (Array Nat) :=
  [ (Array.range n).map (fun i => 2 * i + 3),
    (Array.range n).map (fun i => if i % 3 == 1 then 2 ^ 70 + i else 2 * i + 2),
    (Array.range n).map (fun i => if i % 2 == 0 then 2 * i + 1 else 2 * i) ]

def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

def ofArray (a : Array Nat) : LineTab := a.foldl LineTab.push LineTab.empty
def m32 (a : Array Nat) : Array Nat := a.map (· % 2 ^ 32)

structure Count where
  n : Nat := 0
  bad : Nat := 0

def check {α} [BEq α] [ToString α] (name : String) (args : String) (x y : α) (c : Count) : IO Count := do
  if x == y then return { c with n := c.n + 1 }
  IO.println s!"DIFFERENCE {name} {args}: compiled {x} specification {y}"
  return { n := c.n + 1, bad := c.bad + 1 }

/-- Spans whose specification terminates quickly (≤ 64 iterations). -/
def small (lo hi : Nat) : Bool := hi ≤ lo + 64

abbrev Counts := List (String × Count)

def chk {α} [BEq α] [ToString α] (m : Counts) (name args : String) (x y : α) : IO Counts := do
  let c ← check name args x y ((m.lookup name).getD {})
  return (name, c) :: m.filter (·.1 != name)

/-- All comparisons for one array and index triple. -/
def one (m : Counts) (a : Array Nat) (x y z : Nat) (args : String) : IO Counts := do
  let t := ofArray a
  let s := m32 a
  let mut m := m
  m ← chk m "ofArray/toArray" args t.toArray s
  m ← chk m "getD" args (t.getD x 7) (s.getD x 7)
  m ← chk m "setIfInBounds" args (t.setIfInBounds x (y + 2 ^ 33)).toArray (s.setIfInBounds x ((y + 2 ^ 33) % 2 ^ 32))
  m ← chk m "modify" args (t.modify x (· + 5)).toArray (s.modify x fun v => (v + 5) % 2 ^ 32)
  m ← chk m "push" args (t.push (x + 2 ^ 40)).toArray (s.push ((x + 2 ^ 40) % 2 ^ 32))
  if x < s.size then
    m ← chk m "get!/set!" args (t.get! x, (t.set! x y).toArray) (s[x]!, (s.set! x (y % 2 ^ 32)))
  if small x y then
    m ← chk m "reverseRange" args (t.reverseRange x y).toArray (LineTable.reverseRange s x y)
    m ← chk m "shiftUp" args (t.shiftUp x y).toArray (LineTable.shiftUp s x y)
    m ← chk m "openSlot" args (t.openSlot x y).toArray (LineTable.openSlot s x y)
    m ← chk m "clearMarks" args (t.clearMarks x y).toArray (LineTable.clearMarks s x y)
    m ← chk m "findMarked" args (t.findMarked x y) (LineTable.findMarked s x y)
    m ← chk m "findLine" args (t.findLine (z % 2 ^ 32) x y) (LineTable.findLine s (z % 2 ^ 32) x y)
  if small x y && small y z && small x z then
    m ← chk m "rotate" args (t.rotate x y z).toArray (LineTable.rotate s x y z)
  if small y z then
    m ← chk m "copyDown" args (t.copyDown x y z).toArray (LineTable.copyDown s x y z)
  if z ≤ 64 then
    m ← chk m "copyAsc" args (t.copyAsc x y z).toArray (LineTable.copyAsc s x y z)
    m ← chk m "copyDesc" args (t.copyDesc x y z).toArray (LineTable.copyDesc s x y z)
  if y ≤ 64 && x ≤ 2 ^ 40 then
    m ← chk m "ptrBytes" args (t.ptrBytes x y).toList (TempFile.ptrBytes s x y).toList
  return m

def main : IO UInt32 := do
  let mut m : Counts := {}
  for n in List.range 9 do
    for a in contents n do
      for x in idxs do
        for y in idxs do
          for z in idxs do
            m ← one m a x y z s!"{a} {x} {y} {z}"
  -- byte arrays over {0, 1, 255}
  let alphabet : List UInt8 := [0, 1, 255]
  let mut arrs : List (List UInt8) := [[]]
  let mut all : List (List UInt8) := [[]]
  for _ in List.range 8 do
    arrs := arrs.flatMap fun l => alphabet.map (· :: l)
    all := all ++ arrs
  for l in all do
    let b : ByteArray := ⟨l.toArray⟩
    for i in idxs do
      m ← chk m "cstrlenFrom" s!"{l} {i}" (cstrlenFromImpl b i) (specCstrlenFrom b i)
  -- ccopyN: every byte array of length 0..4 over {0, 1, 255} as source and
  -- destination, every dst/srcOff 0..6, n 0..7
  let small4 := all.filter (·.length ≤ 4)
  for gl in small4 do
    for sl in small4 do
      for dst in List.range 7 do
        for so in List.range 7 do
          for n in List.range 8 do
            let g : ByteArray := ⟨gl.toArray⟩
            let src : ByteArray := ⟨sl.toArray⟩
            m ← chk m "ccopyN" s!"{gl} {dst} {sl} {so} {n}" (ccopyNImpl g dst src so n).toList (specCcopyN g dst src so n).toList
  -- random large shapes
  let mut s := SEED
  for _ in List.range 3000 do
    s := lcg s
    let n := s % 3000
    let a := (Array.range n).map fun i => (lcg (s + i)) % 1000
    s := lcg s; let x := s % (n + 6)
    s := lcg s; let y := s % (n + 6)
    s := lcg s; let z := s % (n + 6)
    let args := s!"(random seed state {s}, size {n}) {x} {y} {z}"
    let (lo, hi) := (min x y, max x y)
    m ← one m a x y z args
    m ← one m a lo hi z args
    m ← one m a lo ((lo + hi) / 2) hi args
    m ← one m a (min z lo) lo hi args
    let bl := s % 5000
    let b : ByteArray := ⟨(Array.range bl).map fun i => if (lcg (s + 7 * i)) % 97 == 0 then 0 else UInt8.ofNat ((lcg (s + i)) % 256)⟩
    m ← chk m "cstrlenFrom" s!"(random byte array size {bl}) {x}" (cstrlenFromImpl b x) (specCstrlenFrom b x)
    let b2 : ByteArray := ⟨(Array.range bl).map fun i => if i == x + 9 then 0 else UInt8.ofNat ((lcg (s + i)) % 255 + 1)⟩
    m ← chk m "cstrlenFrom" s!"(random byte array size {bl}, NUL at {x + 9}) {x}" (cstrlenFromImpl b2 x) (specCstrlenFrom b2 x)
    let gn := (s / 7) % 300
    let g : ByteArray := ⟨(Array.range gn).map fun i => UInt8.ofNat ((lcg (s + 3 * i)) % 256)⟩
    let cn := (s / 11) % 400
    m ← chk m "ccopyN" s!"(random: g size {gn}, src size {bl}) {y % 320} {x} {cn}" (ccopyNImpl g (y % 320) b x cn).toList (specCcopyN g (y % 320) b x cn).toList
  let mut total := 0
  let mut bad := 0
  for (name, c) in m.mergeSort (fun p q => p.1 ≤ q.1) do
    IO.println s!"{name}: {c.n} comparisons, {c.bad} differences"
    total := total + c.n
    bad := bad + c.bad
  IO.println s!"impl-equiv: {total} comparisons, {bad} differences (seed {SEED})"
  return if bad == 0 then 0 else 1

end ImplEquiv

def main : IO UInt32 := ImplEquiv.main
