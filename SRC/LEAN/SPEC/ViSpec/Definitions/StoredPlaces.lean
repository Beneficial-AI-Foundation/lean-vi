import CODE.Vi.Core.StorePlace

/-!
# Sequences of scratch-file allocations

Only the sequence is a model. The editor computes the places, block numbers
and next free numbers with the functions in `Core.TempFile` and `Core.StorePlace`.
-/

namespace Vi.TempFile

/-- A request for a line of `len` text bytes or for a new block of the line table. -/
inductive StoreRequest where
  | line (len : Nat)
  | tableBlock

/-- Accepted places in order, as pairs (storage number, byte count). The last
block a line needs contains the end marker at byte `lineOff p + len` relative
to the first block. Index zero tests the first block, then each addition of
`Vi.INCRMT` tests a continuation. The extra `pastTempEnd` check on continuations
cannot fail after the preceding blocks passed (`Vi.next_block_checked`).

A refusal adds no place. A line leaves `p` unchanged on refusal, even if part
of its text was copied. A table request aligns `p` before either check. -/
def storedPlaces (p : Nat) : List StoreRequest → List (Nat × Nat)
  | [] => []
  | .line len :: rest =>
    if pastTempEnd p then storedPlaces p rest
    else if ∀ j ≤ (lineOff p + len) / Vi.BUFSIZ,
        lineBlock (blockStart p + j * Vi.INCRMT) < Vi.NMBLKS then
      (p, len + 1) :: storedPlaces (tlineNext p len) rest
    else storedPlaces p rest
  | .tableBlock :: rest =>
    let t := alignBlock p
    if h : pastTempEnd t then storedPlaces t rest
    else
      let place : CheckedPlace := ⟨t, Bool.eq_false_iff.mpr h⟩
      if place.block > Vi.NMBLKS then storedPlaces t rest
      else (t, Vi.BUFSIZ) :: storedPlaces (nextBlock t) rest

end Vi.TempFile
