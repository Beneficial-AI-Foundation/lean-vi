import CODE.Vi.Core.TempFile
import CODE.Vi.G.IntBits

namespace Vi

/-- 1.0.6 D-084.2, ex_vops.c:502 (ex_voper.c:849-853). Keep the suffix
of the last changed line, stopping the cursor at the first NUL. -/
def changeTail (lb : ByteArray) (wc : Nat) : ByteArray :=
  cstrFrom lb (min wc (cstrlenFrom lb 0))

/-- 1.0.3 D-077.1, exrecover.c:671. Cap the initial search block at the
largest block number instead of wrapping it. -/
def scrapStartBlock (size : Nat) : Nat :=
  let maxt := (size >>> TempFile.SHFT) ||| (TempFile.BNDRY - 1)
  min (maxt >>> TempFile.OFFBTS) TempFile.BLKMSK

/-- 1.0.3 D-077.2, exrecover.c:671. Compute the last valid pointer from
the last NUL, counting every possible start if its offset exceeds the mask. -/
def scrapMaxt (bno cnt : Nat) : Nat :=
  let base := bno <<< TempFile.OFFBTS
  let off := cnt >>> TempFile.SHFT
  max (base ||| off) (base ||| min off TempFile.OFFMSK) &&& 0xFFFFFFFE

/-- 1.0.3 D-078, ex_cmdsub.c:386. Select the line to mark unless moving
from line zero through the current line would mark before the table. -/
def moveMarkTarget (a1 a2 dot z : Nat) : Option Nat :=
  if a2 == dot && a1 == z then none
  else some (if a2 == dot then a1 - 1 else a2 + 1)

/-- 1.0.4 shift width zero, ex_subr.c:106. Back up to the previous stop
unless the width is zero, clamping the result at column zero. -/
def backtabCol (sw i : Int) : Int :=
  if sw == 0 then max 0 i
  else
    let j := Int.tmod i sw
    max 0 (i - (if j == 0 then sw else j))

/-- 1.0.4 shift width zero, ex_vops2.c:937. Advance the indent with Ctrl-T,
leaving it unchanged at width zero. -/
def ctrlTIndent (sw c : Int) : Int :=
  if sw == 0 then c else backtabCol sw (c + sw + 1)

/-- 1.0.4 long mappings and abbreviations, ex_cmdsub.c:1212 (LIM-EX-011).
Store the terminated left side at 0 then the optional right side at 112.
Report a changed byte 216 or any store beyond it, including a terminator. -/
def mapFrame (lhsb : ByteArray) (rhsb : Option ByteArray) : ByteArray × Bool :=
  let size := max 224 (max (lhsb.size + 1) (112 + (rhsb.map (·.size)).getD 0 + 1))
  let store := fun (f : ByteArray) (base : Nat) (s : ByteArray) =>
    let f := (List.range s.size).foldl (fun a i => a.set! (base + i) s[i]!) f
    f.set! (base + s.size) 0
  let f := store (ByteArray.mk (Array.replicate size 0)) 0 lhsb
  let f := match rhsb with
    | none => f
    | some r => store f 112 r
  (f, lhsb.size > 216 || 112 + (rhsb.map (·.size)).getD 0 > 216 || f[216]! != 0)

/-- 1.0.4 large counts, ex_vmain.c:391-460. Cap a scroll sum at INT_MAX. -/
def addCount (cnt lines : Int) : Int :=
  min (cnt + lines) 2147483647

/-- 1.0.4 large counts, ex_vmain.c:500-509. Return the Ctrl-F address
and whether the wrapped product sent it below zero. -/
def pageFwdTarget (dot vc row cnt height : Int) : Int × Bool :=
  let addr := dot + (vc - row) - 2 + cint32 ((cnt - 1) * height)
  (addr, decide (addr < 0))

/-- 1.0.4 large counts, ex_vmain.c:515-533. Return the Ctrl-B address
and whether the wrapped product sent it past the last line. -/
def pageBackTarget (dot row cnt height dol : Int) : Int × Bool :=
  let addr := dot - row + 2 - cint32 ((cnt - 1) * height)
  (addr, decide (addr > dol))

/-- 1.0.6 D-082.2, ex_temp.c:752. Reject excess text immediately.
A newline at or beyond offset 2056 sets the deferred error flag. -/
def regbufStep (buflen : Nat) (st : ByteArray × Bool) (lb : ByteArray) :
    Except Unit (ByteArray × Bool) :=
  let (p, toolong) := st
  let n := cstrlenFrom lb 0
  if n > 0 && p.size + n > buflen then .error ()
  else
    let p := p ++ lb.extract 0 n
    if p.size ≥ 2056 then .ok (p, true) else .ok (p.push 10, toolong)

/-- 1.0.6 D-082.5, ex_vmain.c:1069-1182. Return the new screen row and
whether the window would start before the buffer, miss the current line,
or need a redraw after moving in open mode. -/
def fixupRedraw (vcline dot addr zero vcnt : Int) (visual dotMoved : Bool) : Int × Bool :=
  let i := vcline + (dot - addr)
  (i, i < 0 || i > dot - zero || (vcnt >= 0 && i >= vcnt) ||
    (vcnt < 0 && i >= -vcnt) || (!visual && dotMoved))

/-- 1.0.2 D-076, Lean-only hupSaveLine (no C line). Choose the hangup
line with typed text if possible, otherwise omit it, reserving two bytes. -/
def hupLine (pre typed tail : ByteArray) (lbsize : Nat) : Option ByteArray :=
  let line := pre ++ typed ++ tail
  let line := if line.size + 2 > lbsize then pre ++ tail else line
  if line.size + 2 > lbsize then none else some line

/-- 1.0.6 D-083, ex_io.c:626. Refuse a non-append write to the device
and inode of a file whose read stopped early. -/
def partialWriteRefused (c : Int) (part target : Option (Nat × Nat)) : Bool :=
  match part, target with
  | some (d, i), some (dev, ino) => c != 2 && dev == d && ino == i
  | _, _ => false

/-- 1.0.3 D-077.3, ex_vmain.c:500–509. Refuse a forward page past
the end or, in visual mode, exactly onto the last line. -/
def pageFwdRefused (addr dol : Int) (visual : Bool) : Bool :=
  addr > dol || (addr == dol && visual)

/-- 1.0.3 D-077.3, ex_vmain.c:515–533. Check each backward retry
before moving the current line in visual mode. -/
def pageBackRefused (addr one vcline : Int) (visual : Bool) : Bool :=
  visual && addr <= one + vcline

/-- 1.0.3 D-077.3, ex_vmain.c:1322. Clamp a counted z address before marking. -/
def vzopCountAddr (zero cnt one dol : Int) : Int :=
  min (max (zero + cnt) one) dol

/-- 1.0.3 D-077.3, ex_vmain.c:1322. Decide the visual z jump, with
none indicating a beep. An uncounted caret becomes a minus. -/
def vzopVisual (hadcnt : Bool) (cnt c0 dot vcnt vcline zero one dol : Int)
    (tildeRow : Bool) : Option (Int × Int) :=
  let plus : Int := '+'.toNat
  let caret : Int := '^'.toNat
  let minus : Int := '-'.toNat
  let cr : Int := 0o15
  let addr := if hadcnt then vzopCountAddr zero cnt one dol
              else if c0 == plus then dot + vcnt - vcline
              else if c0 == caret then dot - vcline - 1
              else dot
  if c0 == caret then
    if hadcnt then if addr <= one then none else some (addr, c0)
    else if addr < one then none else some (addr, minus)
  else if c0 == '.'.toNat || c0 == minus then some (addr, c0)
  else if c0 == plus then
    if tildeRow || dot == dol then
      if addr >= dol then none else some (addr, cr)
    else some (min addr dol, cr)
  else if c0 == cr || c0 == 0o12 then some (addr, cr)
  else none

/-- 1.0.6 D-083, ex_io.c:404. Stages of an edit that change partread. -/
inductive PartReadEvent
  | editStart
  | opened (id : Nat × Nat)
  | finished

/-- 1.0.6 D-083, ex_io.c:404. Protect the opened file until the read finishes. -/
def partReadStep (_ : Option (Nat × Nat)) : PartReadEvent → Option (Nat × Nat)
  | .editStart | .finished => none
  | .opened id => some id

/-- 1.0.0 UB-4, exrecover.c:817. Copy through consecutive getline requests
until NUL or exhaustion of the supplied blocks. Each 0o2000 address increment
advances the masked block number by one. -/
def recoverLine (blockAt : Nat → ByteArray) (tl fuel : Nat) : ByteArray :=
  go fuel tl (ByteArray.emptyWithCapacity 4096)
where
  /-- 1.0.0 UB-4, exrecover.c:817. Append the nonzero part of one block. -/
  go : Nat → Nat → ByteArray → ByteArray
    | 0, _, lb => lb
    | n + 1, addr, lb =>
      let buf := blockAt ((addr >>> 10) &&& 0o77777)
      let off := addr &&& 0o1776
      let left := 2048 - off
      let len := min left (cstrlenFrom buf off)
      let lb := buf.copySlice off lb lb.size len
      if len < left then lb else go n ((addr / 0o2000 + 1) * 0o2000) lb

/-- 1.0.6 D-082.3, ex_vget.c:600. Zero-extend the mapping look-ahead
array through index i, then store the key or terminator. -/
def bset (b : Array Int) (i : Nat) (v : Int) : Array Int :=
  ((i + 1 - b.size).fold (fun _ _ a => a.push 0) b).set! i v

end Vi
