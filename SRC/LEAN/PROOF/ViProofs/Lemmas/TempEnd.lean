import CODE.Vi.ExTemp
import CODE.Vi.G.Tune
import SPEC.ViSpec.Definitions.TempFileModel
import SPEC.ViSpec.Definitions.LineAddress
import PROOF.ViProofs.Lemmas.TempFile

/-!
# The end check of lean-vi 1.0.1 (D-075)

`Vi.pastTempEnd` (`CODE/Vi/ExTemp.lean`) is the check that `putline` runs on the storage number
at which it is about to store a line, and that `synctmp` runs on the storage number at which it is
about to place a block of the line table; when it is true, both stop with " Tmp file too large".
The theorems below are about that function, and about the arithmetic of the storage numbers that
pass it.  That `putline` and `synctmp` run it on exactly the number they then store at, and that
`getblock` stops on a block number of `Vi.NMBLKS` or more, is read in the code (both are `IO`
code of the engine, which no theorem is about).
-/

namespace Vi
open TempFile

/-- Arithmetic form of the check. -/
theorem pastTempEnd_eq (p : Nat) : pastTempEnd p = decide (33554432 ≤ p) := by
  unfold pastTempEnd TempFile.OFFBTS TempFile.BLKMSK
  rw [Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 10 = 1024 from rfl]
  exact decide_eq_decide.mpr (by omega)

/-- The check fires exactly for the storage numbers 33,554,432 (2^25) and above. -/
theorem pastTempEnd_iff (p : Nat) : pastTempEnd p = true ↔ 33554432 ≤ p := by
  rw [pastTempEnd_eq]; exact decide_eq_true_iff

/-- The check stays silent exactly for the storage numbers below 33,554,432. -/
theorem pastTempEnd_eq_false_iff (p : Nat) : pastTempEnd p = false ↔ p < 33554432 := by
  rw [pastTempEnd_eq, decide_eq_false_iff_not]; omega

/-- The check fires exactly when the block number the editor works out (`lineBlock p`, the low
15 bits of `p / INCRMT`) is smaller than the block `p` designates (`p / INCRMT`): exactly when a
store at `p` would land in a lower block. -/
theorem pastTempEnd_iff_lineBlock_lt (p : Nat) : pastTempEnd p = true ↔ lineBlock p < p / Vi.INCRMT := by
  rw [pastTempEnd_iff, lineBlock_eq]
  unfold Vi.INCRMT
  omega

/-- A storage number that passes the check: it is below 33,554,432, its block number is the
whole of `p / INCRMT` (nothing is cut off), it is the packing of its own block, offset and mark
bit (`decompose`), and the text of a line stored earlier at `q`, with `p` at or after the next
free place behind that line, ends in the file at or before the place of `p` (`text_disjoint`):
the line `putline` stores at `p` does not go over it. -/
theorem checked_line_address {p : Nat} (hg : pastTempEnd p = false) :
    p < 33554432 ∧ lineBlock p = p / Vi.INCRMT ∧
    p = mkLine (lineBlock p) (lineOff p) (p % 2) ∧
    ∀ {q len : Nat}, q % 2 = 0 → p % 2 = 0 → len + 2 < 2147483648 → tlineNext q len ≤ p →
      fileOff q + (len + 1) ≤ fileOff p := by
  have hp := (pastTempEnd_eq_false_iff p).mp hg
  refine ⟨hp, ?_, decompose hp, fun hq2 hp2 hl hqp => text_disjoint hq2 hp2 hl hqp hp⟩
  rw [lineBlock_eq]; unfold Vi.INCRMT; omega

/-- `blockStart p` is in the block of `p`. -/
theorem lineBlock_blockStart (p : Nat) : lineBlock (blockStart p) = lineBlock p := by
  unfold blockStart TempFile.OFFMSK
  rw [lineBlock_eq, lineBlock_eq]
  have : (p - p % (1023 + 1)) / 1024 = p / 1024 := by omega
  rw [this]

/-- The continuation blocks of a long line (`putline`: the `k`-th `tl += INCRMT` from
`blockStart tl0`, each one asked for with `getblock`).  If the check passed for the line's
storage number `p` and `getblock`'s test (block number below `Vi.NMBLKS`) passed for the block
of `p` and for each of the first `k` continuation blocks, then the block numbers have not wrapped
round (`lineBlock p + k < NMBLKS`, so below 32768 as `span_iter` needs), the `k`-th continuation
block is block `lineBlock p + k` at offset 0, its storage number is below 33,554,432, and for
`k ≥ 1` it starts in the file exactly where the line's bytes in the blocks before it end. -/
theorem checked_continuation {p k : Nat} (hg : pastTempEnd p = false)
    (hk : ∀ j, j ≤ k → lineBlock (blockStart p + j * Vi.INCRMT) < Vi.NMBLKS) :
    lineBlock p + k < Vi.NMBLKS ∧
    blockStart p + k * Vi.INCRMT < 33554432 ∧
    lineOff (blockStart p + k * Vi.INCRMT) = 0 ∧
    lineBlock (blockStart p + k * Vi.INCRMT) = lineBlock p + k ∧
    (1 ≤ k → fileOff (blockStart p + k * Vi.INCRMT) =
      fileOff p + (TempFile.BUFSIZ - lineOff p) + (k - 1) * TempFile.BUFSIZ) := by
  have hp := (pastTempEnd_eq_false_iff p).mp hg
  -- no wrap: induction on the number of continuation blocks
  have hnw : ∀ i, i ≤ k → lineBlock p + i < Vi.NMBLKS := by
    intro i
    induction i with
    | zero =>
      intro _
      have := hk 0 (Nat.zero_le _)
      rw [Nat.zero_mul, Nat.add_zero, lineBlock_blockStart] at this
      simpa using this
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have hs := (span_iter (p := p) (k := i + 1) (by unfold Vi.NMBLKS at h1; omega)).2
      have h2 := hk (i + 1) hi
      rw [show Vi.INCRMT = TempFile.INCRMT from rfl, hs] at h2
      omega
  have hn := hnw k (Nat.le_refl _)
  have hsi := span_iter (p := p) (k := k) (by unfold Vi.NMBLKS at hn; omega)
  have hlb : lineBlock p = p / 1024 := by rw [lineBlock_eq]; omega
  refine ⟨hn, ?_, hsi.1, hsi.2, ?_⟩
  · unfold blockStart TempFile.OFFMSK Vi.INCRMT
    unfold Vi.NMBLKS at hn
    omega
  · intro hk1
    have h0 := lineOff_lt p
    unfold fileOff
    rw [show Vi.INCRMT = TempFile.INCRMT from rfl, hsi.1, hsi.2]
    unfold TempFile.BUFSIZ
    omega

/-- `alignBlock` gives a block boundary, so aligning again changes nothing. -/
theorem alignBlock_alignBlock (tl : Nat) : alignBlock (alignBlock tl) = alignBlock tl := by
  rw [alignBlock_eq, alignBlock_eq]
  omega

/-- The block of the line table that `synctmp` places at `alignBlock tl` (`tl` the free place
behind every stored line).  If the check passed for `alignBlock tl`: the block starts at offset 0,
the block number recorded for it is the whole of `alignBlock tl / INCRMT` (nothing is cut off),
and the text of a line stored at `p` below `tl` ends in the file at or before the block
(`text_disjoint`).  If moreover `synctmp`'s own test passes (block number at most `Vi.NMBLKS`),
the place one block further on is below 33,554,432 (the condition of `ptrblock_disjoint`) and
starts right behind the block in the file. -/
theorem checked_pointer_block {p tl len : Nat} (hp2 : p % 2 = 0)
    (hl : len + 2 < 2147483648) (hpt : tlineNext p len ≤ tl)
    (hg : pastTempEnd (alignBlock tl) = false) :
    lineOff (alignBlock tl) = 0 ∧
    lineBlock (alignBlock tl) = alignBlock tl / Vi.INCRMT ∧
    fileOff p + (len + 1) ≤ lineBlock (alignBlock tl) * TempFile.BUFSIZ ∧
    (¬ lineBlock (alignBlock tl) > Vi.NMBLKS →
      alignBlock tl + Vi.INCRMT < 33554432 ∧
      fileOff (alignBlock tl + Vi.INCRMT) =
        lineBlock (alignBlock tl) * TempFile.BUFSIZ + TempFile.BUFSIZ) := by
  have ha := (pastTempEnd_eq_false_iff _).mp hg
  have hae : alignBlock tl = (tl + 1023) / 1024 * 1024 := alignBlock_eq tl
  have hoff : lineOff (alignBlock tl) = 0 := by rw [lineOff_eq, hae]; omega
  have hq2 : alignBlock tl % 2 = 0 := by rw [hae]; omega
  have htq : tl ≤ alignBlock tl := by rw [hae]; omega
  have hd := text_disjoint hp2 hq2 hl (Nat.le_trans hpt htq) ha
  refine ⟨hoff, ?_, ?_, ?_⟩
  · rw [lineBlock_eq]; unfold Vi.INCRMT; omega
  · have hfa : fileOff (alignBlock tl) = lineBlock (alignBlock tl) * TempFile.BUFSIZ := by
      unfold fileOff; rw [hoff, Nat.add_zero]
    rw [hfa] at hd; exact hd
  · intro hn
    have hb : alignBlock tl + Vi.INCRMT < 33554432 := by
      rw [lineBlock_eq] at hn; unfold Vi.NMBLKS at hn; unfold Vi.INCRMT; omega
    have hpb := ptrblock_disjoint (p := p) (tl := alignBlock tl) (len := len) hp2 hq2 hl
      (Nat.le_trans hpt htq) (by rw [alignBlock_alignBlock]; exact hb)
    rw [alignBlock_alignBlock] at hpb
    exact ⟨hb, hpb.2.2⟩

end Vi
