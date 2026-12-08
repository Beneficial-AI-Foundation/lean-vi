import CODE.Vi.Core.TempFile

/-!
# Well-formed recovery-file headers

The condition under which the header codec round trip is stated (`Vi.Header.WellFormed`).  It does
not describe the headers the editor writes: the editor passes the file name to `Header.encode` as
the raw `FNSIZE`-byte field (`savedfile_image` in `CODE/Vi/ExTemp.lean`), which `name_size`
excludes.  Moved from `PROOF/ViProofs/Lemmas/TempFile.lean`.
-/

namespace Vi.Header
open Vi.TempFile

/-- The condition of the header round trip (`decode (encode h) = h`): every field in the range of
its C type, a file name shorter than `FNSIZE` without NUL bytes, `LBLKS` block entries.  Sufficient,
not necessary; the header the editor encodes does not meet `name_size` (see the module comment). -/
structure WellFormed (h : Header) : Prop where
  time : -2^63 ≤ h.Time ∧ h.Time < 2^63
  uid : 0 ≤ h.Uid ∧ h.Uid < 2^32
  flines : -2147483648 ≤ h.Flines ∧ h.Flines < 2147483648
  name_size : h.Savedfile.size < FNSIZE
  name_nonul : ∀ i (hi : i < h.Savedfile.size), h.Savedfile[i] ≠ 0
  blocks_size : h.Blocks.size = LBLKS
  blocks : ∀ i (hi : i < h.Blocks.size), -32768 ≤ h.Blocks[i] ∧ h.Blocks[i] < 32768

end Vi.Header
