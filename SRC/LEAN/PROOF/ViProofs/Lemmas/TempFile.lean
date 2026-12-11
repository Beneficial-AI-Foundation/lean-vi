import CODE.Vi.Core.TempFile
import SPEC.ViSpec.Definitions.TempFileModel
import PROOF.ViProofs.Lemmas.Bytes
import SPEC.ViSpec.Definitions.HeaderWellFormed
import SPEC.ViSpec.Definitions.LineAddress


set_option linter.deprecated false

namespace Vi.TempFile

theorem cget_mk (l : List UInt8) (i : Nat) : cget ⟨l.toArray⟩ i = l.getD i 0 := by
  unfold cget
  by_cases h : i < l.length
  · have h' : i < (ByteArray.mk l.toArray).size := by simpa [ByteArray.size] using h
    simp [h', ByteArray.getElem_eq_getElem_data, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  · have h' : ¬ i < (ByteArray.mk l.toArray).size := by simpa [ByteArray.size] using h
    simp only [h', dite_false]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

@[simp] theorem leBytes_length (n x : Nat) : (leBytes n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [leBytes, ih]

theorem leGet_of_drop {l rest : List UInt8} {off n x : Nat}
    (h : l.drop off = leBytes n x ++ rest) :
    leGet ⟨l.toArray⟩ off n = x % 256 ^ n := by
  induction n generalizing off x with
  | zero => simp [leGet, Nat.mod_one]
  | succ n ih =>
    simp only [leBytes, List.cons_append] at h
    have h1 : l.getD off 0 = UInt8.ofNat (x % 256) := by
      have := congrArg (fun l => l.getD 0 0) h
      simpa [List.getD_eq_getElem?_getD] using this
    have h2 : l.drop (off + 1) = leBytes n (x / 256) ++ rest := by
      have := congrArg List.tail h
      simpa [List.tail_drop] using this
    simp only [leGet, cget_mk, h1, ih h2]
    have : (UInt8.ofNat (x % 256)).toNat = x % 256 := by
      simp [UInt8.toNat_ofNat']
    rw [this, Nat.pow_succ, Nat.mul_comm (256 ^ n) 256, Nat.mod_mul]

end Vi.TempFile

namespace Vi.TempFile

theorem length_flatMap_range {f : Nat → List α} {k : Nat} (hf : ∀ j, (f j).length = k) (n : Nat) :
    ((List.range n).flatMap f).length = k * n := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, List.flatMap_append, ih, hf, Nat.mul_succ]

theorem drop_flatMap_range {f : Nat → List α} {k : Nat} (hf : ∀ j, (f j).length = k) :
    ∀ {n i : Nat}, i < n → ∃ rest, ((List.range n).flatMap f).drop (k * i) = f i ++ rest
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
    rw [List.range_succ, List.flatMap_append]
    by_cases hi : i < n
    · obtain ⟨rest, hr⟩ := drop_flatMap_range hf hi
      refine ⟨rest ++ [f n].flatMap id, ?_⟩
      rw [List.drop_append_of_le_length (by rw [length_flatMap_range hf]; exact Nat.mul_le_mul_left _ (Nat.le_of_lt hi)), hr]
      simp
    · have : i = n := by omega
      subst this
      refine ⟨[], ?_⟩
      rw [List.drop_left' (length_flatMap_range hf i)]
      simp

end Vi.TempFile

namespace Vi.Header
open Vi.TempFile

@[simp] theorem leBytesI_length (n : Nat) (v : Int) : (leBytesI n v).length = n := by
  simp [leBytesI]

/-- `encode` produces exactly `sizeof (struct header)` = 2072 bytes. -/
theorem encode_size (h : Header) : (encode h).size = SIZE := by
  simp only [encode, ByteArray.size, List.size_toArray, encodeList, List.length_append,
    leBytesI_length, List.length_map, List.length_range]
  rw [length_flatMap_range (k := 2) (fun _ => leBytesI_length 2 _)]
  rfl

theorem encodeList_drop_time (h : Header) :
    ∃ rest, (encodeList h).drop 0 = leBytesI 8 h.Time ++ rest :=
  ⟨_, by simp only [encodeList, List.append_assoc, List.drop_zero]; exact rfl⟩

theorem encodeList_drop_uid (h : Header) :
    ∃ rest, (encodeList h).drop 8 = leBytesI 4 h.Uid ++ rest :=
  ⟨_, by simp only [encodeList, List.append_assoc]; exact List.drop_left' (by simp)⟩

theorem encodeList_drop_flines (h : Header) :
    ∃ rest, (encodeList h).drop 12 = leBytesI 4 h.Flines ++ rest :=
  ⟨(List.range FNSIZE).map (cget h.Savedfile) ++
    (List.range LBLKS).flatMap (fun i => leBytesI 2 (h.Blocks.getD i 0)), by
    simp only [encodeList, List.append_assoc]
    rw [show (12 : Nat) = (leBytesI 8 h.Time ++ leBytesI 4 h.Uid).length by simp,
      ← List.append_assoc (leBytesI 8 h.Time)]
    exact List.drop_left' rfl⟩

theorem encodeList_drop_blocks (h : Header) {i : Nat} (hi : i < LBLKS) :
    ∃ rest, (encodeList h).drop (272 + 2 * i) = leBytesI 2 (h.Blocks.getD i 0) ++ rest := by
  obtain ⟨rest, hr⟩ := drop_flatMap_range (f := fun i => leBytesI 2 (h.Blocks.getD i 0)) (k := 2)
    (fun _ => leBytesI_length 2 _) hi
  refine ⟨rest, ?_⟩
  simp only [encodeList]
  rw [← List.drop_drop, List.drop_left' (by simp; rfl)]
  exact hr

/-- `H.Time` survives the round trip (any `time_t` value). -/
theorem timeOf_encode (h : Header) (h1 : -2^63 ≤ h.Time) (h2 : h.Time < 2^63) :
    timeOf (encode h) = h.Time := by
  obtain ⟨rest, hr⟩ := encodeList_drop_time h
  unfold timeOf encode
  rw [leGet_of_drop hr]
  unfold sext
  simp only [Nat.reducePow, Nat.reduceSub] at *
  split <;> omega

/-- `H.Uid` as the helpers read it, for every `Int`: the value modulo 2^32. -/
theorem uidOf_encode_mod (h : Header) : (uidOf (encode h) : Int) = h.Uid % 2^32 := by
  obtain ⟨rest, hr⟩ := encodeList_drop_uid h
  unfold uidOf encode
  rw [leGet_of_drop hr]
  simp only [Nat.reducePow] at *
  omega

/-- The unsigned view of an `Int32` is its signed value modulo 2^32. -/
theorem int32_toInt_emod (u : Int32) : u.toInt % 2^32 = (u.toUInt32.toNat : Int) := by
  have h1 : u.toInt = u.toBitVec.toInt := rfl
  have h2 : u.toUInt32.toNat = u.toBitVec.toNat := rfl
  rw [h1, h2, BitVec.toInt_eq_toNat_cond]
  have := u.toBitVec.isLt
  split <;> omega

/-- A `Uid` put in as a signed 32-bit number (as `synctmp` does: `(← Sys.getuid).toInt`) is read
back as the same 32 bits without a sign (what the helpers compare it with:
`(← Sys.getuid).toUInt32.toNat`). -/
theorem uidOf_encode_int32 (h : Header) (u : Int32) (hu : h.Uid = u.toInt) :
    uidOf (encode h) = u.toUInt32.toNat := by
  have h1 := uidOf_encode_mod h
  rw [hu, int32_toInt_emod] at h1
  exact Int.ofNat.inj h1

/-- `H.Uid` survives the round trip (any `uid_t` value). -/
theorem uidOf_encode (h : Header) (h1 : 0 ≤ h.Uid) (h2 : h.Uid < 2^32) :
    (uidOf (encode h) : Int) = h.Uid := by
  have := uidOf_encode_mod h
  simp only [Int.reducePow] at *
  omega

/-- `H.Flines` survives the round trip (any `int` value). -/
theorem flinesOf_encode (h : Header) (h1 : -2147483648 ≤ h.Flines) (h2 : h.Flines < 2147483648) :
    flinesOf (encode h) = h.Flines := by
  obtain ⟨rest, hr⟩ := encodeList_drop_flines h
  unfold flinesOf encode
  rw [leGet_of_drop hr]
  unfold sext
  simp only [Nat.reducePow, Nat.reduceSub] at *
  split <;> omega

/-- The bits of `H.Blocks[i]` as the helpers read them. -/
theorem blockRawOf_encode (h : Header) {i : Nat} (hi : i < LBLKS) :
    (blockRawOf (encode h) i : Int) = h.Blocks.getD i 0 % 65536 := by
  obtain ⟨rest, hr⟩ := encodeList_drop_blocks h hi
  unfold blockRawOf encode
  rw [leGet_of_drop hr]
  simp only [Nat.reducePow]
  omega

/-- `H.Blocks[i]` survives the round trip (any `short` value). -/
theorem blockOf_encode (h : Header) {i : Nat} (hi : i < LBLKS)
    (h1 : -32768 ≤ h.Blocks.getD i 0) (h2 : h.Blocks.getD i 0 < 32768) :
    blockOf (encode h) i = h.Blocks.getD i 0 := by
  have hr := blockRawOf_encode h hi
  unfold blockOf sext
  simp only [Nat.reducePow, Nat.reduceSub]
  split <;> omega

end Vi.Header

namespace Vi.Header
open Vi.TempFile

/-- The `Savedfile` field occupies bytes 16..271 of the image. -/
theorem cget_encode_savedfile (h : Header) {j : Nat} (hj : j < FNSIZE) :
    cget (encode h) (16 + j) = cget h.Savedfile j := by
  unfold encode
  rw [cget_mk, List.getD_eq_getElem?_getD]
  simp only [encodeList, List.append_assoc]
  rw [← List.append_assoc (leBytesI 8 h.Time), ← List.append_assoc (leBytesI 8 h.Time ++ _),
    List.getElem?_append_right (by simp), List.getElem?_append_left (by simp; omega)]
  simp [List.getElem?_range hj]

/-- `H.Savedfile` as the helpers read it (`strcmp`, `%s`) is the C string the
editor stored, provided the 256-byte field contains its terminating NUL —
always the case for the editor's `savedfile_image` (names are shorter than
`FNSIZE`, ex_temp.c / `noteSavedfile`). -/
theorem savedfileOf_encode (h : Header) {k : Nat} (hk : k < FNSIZE)
    (hz : cget h.Savedfile k = 0) (hnz : ∀ j < k, cget h.Savedfile j ≠ 0) :
    savedfileOf (encode h) = cstr h.Savedfile := by
  have hl1 : cstrlenFrom (encode h) 16 = k := by
    apply cstrlenFrom_eq
    · intro j hj
      rw [cget_encode_savedfile h (by omega)]
      exact hnz j hj
    · rw [cget_encode_savedfile h hk]; exact hz
  have hl2 : cstrlenFrom h.Savedfile 0 = k := by
    apply cstrlenFrom_eq
    · intro j hj; rw [Nat.zero_add]; exact hnz j hj
    · rw [Nat.zero_add]; exact hz
  have hsz := encode_size h
  have hks : k ≤ h.Savedfile.size := by
    by_cases h0 : k = 0
    · omega
    · have := lt_size_of_cget_ne (hnz (k - 1) (by omega)); omega
  have hsz' : 16 ≤ (encode h).size := by rw [hsz]; decide
  apply ByteArray.ext_cget
  · rw [savedfileOf, cstr, cstrFrom_size _ _ hsz', cstrFrom_size _ _ (Nat.zero_le _), hl1, hl2]
  · intro j hj
    have hj' : j < k := by rwa [savedfileOf, cstrFrom_size _ _ hsz', hl1] at hj
    rw [savedfileOf, cstr, cget_cstrFrom (by rw [hl1]; exact hj'), cget_cstrFrom (by rw [hl2]; exact hj'),
      Nat.zero_add, cget_encode_savedfile h (by omega)]

/-- Header codec round trip: `decode (encode h) = h` for every well-formed
header. -/
theorem decode_encode (h : Header) (wf : WellFormed h) : decode (encode h) = h := by
  have hname : savedfileOf (encode h) = h.Savedfile := by
    rw [savedfileOf_encode h wf.name_size (cget_of_ge (Nat.le_refl _)), cstr_of_no_nul wf.name_nonul]
    intro j hj
    rw [cget_of_lt (by omega)]
    exact wf.name_nonul j (by omega)
  have hblocks : (Array.range LBLKS).map (blockOf (encode h)) = h.Blocks := by
    apply Array.ext (by simp [wf.blocks_size])
    intro i h₁ h₂
    have hi : i < LBLKS := by simpa using h₁
    have hb := wf.blocks i h₂
    simp only [Array.getElem_map, Array.getElem_range]
    rw [blockOf_encode h hi] <;> simp [Array.getD, h₂, hb.1, hb.2]
  cases h with
  | mk t u f s b =>
    simp only [decode]
    rw [timeOf_encode _ wf.time.1 wf.time.2, flinesOf_encode _ wf.flines.1 wf.flines.2, hname, hblocks]
    have := uidOf_encode _ wf.uid.1 wf.uid.2
    simp only at this
    simp only [Header.mk.injEq, true_and, and_true]
    exact this

end Vi.Header

/-! ### Line addresses -/

namespace Vi.TempFile

theorem and_shl (x m : Nat) : x &&& (m <<< 1) = ((x >>> 1) &&& m) <<< 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h : i ≥ 1
  · simp [h]
  · simp [h]

/-- Masking with `2^(k+1) - 2` keeps the low `k+1` bits except bit 0. -/
theorem and_mask_even (x k : Nat) : x &&& (2^(k+1) - 2) = x % 2^(k+1) - x % 2 := by
  have : 2^(k+1) - 2 = (2^k - 1) <<< 1 := by
    rw [Nat.shiftLeft_eq, Nat.pow_succ, Nat.sub_mul]
  rw [this, and_shl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.pow_one, Nat.pow_succ]
  have := Nat.mod_mul (x := x) (a := 2) (b := 2^k)
  rw [Nat.mul_comm 2 (2^k)] at this
  omega

/-- Arithmetic form of `lineBlock`. -/
theorem lineBlock_eq (p : Nat) : lineBlock p = p / 1024 % 32768 := by
  unfold lineBlock OFFBTS BLKMSK
  rw [Nat.shiftRight_eq_div_pow, show (0o77777 : Nat) = 2^15 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-- Arithmetic form of `lineOff`. -/
theorem lineOff_eq (p : Nat) : lineOff p = p % 1024 - p % 2 := by
  unfold lineOff SHFT LBTMSK
  rw [Nat.shiftLeft_zero, show (0o1776 : Nat) = 2^(9+1) - 2 from rfl, and_mask_even]

/-- The block number is below `BLKMSK + 1` = 32768 (so `blocks[]`/`lseek`
arguments are bounded). -/
theorem lineBlock_lt (p : Nat) : lineBlock p < 32768 := by
  rw [lineBlock_eq]; omega

/-- The in-block offset of a line is even and below 1024 — the text of a line
always starts in the lower half of its 2048-byte block. -/
theorem lineOff_lt (p : Nat) : lineOff p < 1024 := by
  rw [lineOff_eq]; omega

theorem lineOff_even (p : Nat) : lineOff p % 2 = 0 := by
  rw [lineOff_eq]; omega

/-- `nleft = BUFSIZ - off` (getblock) leaves at least 1026 bytes of the block
for the text: the scan of `getline` and the copy of `putline` stay inside the
`BUFSIZ`-byte buffer. -/
theorem nleft_bounds (p : Nat) : 1026 ≤ BUFSIZ - lineOff p ∧ lineOff p + (BUFSIZ - lineOff p) = BUFSIZ := by
  have := lineOff_lt p
  have := lineOff_even p
  simp only [BUFSIZ]
  exact ⟨by omega, by omega⟩

/-- Pointer codec round trip: block, offset and mark bit of `mkLine` are
recovered by `lineBlock`, `lineOff` and `% 2`. -/
theorem mkLine_decode {b o g : Nat} (hb : b < 32768) (ho : o < 1024) (he : o % 2 = 0) (hg : g < 2) :
    lineBlock (mkLine b o g) = b ∧ lineOff (mkLine b o g) = o ∧ mkLine b o g % 2 = g := by
  unfold mkLine INCRMT
  rw [lineBlock_eq, lineOff_eq]
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- Every address below `33554432` (the 32768 block numbers that an address can hold) is
the encoding of its block, offset and mark bit.  This is the range of the encoding, not
the range the editor uses for line text: `getblock`, through which a line's text is
fetched and stored, refuses a block number of `NMBLKS` (32760) or more with "Tmp file too
large", so it accepts none of the last eight block numbers that can be encoded.
(`synctmp` places blocks of line pointers under a check of its own, `> NMBLKS`, which
lets block 32760 through.) -/
theorem decompose {p : Nat} (hp : p < 33554432) :
    p = mkLine (lineBlock p) (lineOff p) (p % 2) := by
  unfold mkLine INCRMT
  rw [lineBlock_eq, lineOff_eq]
  omega

/-- The global-command mark bit (bit 0, set by `:g`, cleared with
`v - v % 2` / `&= ~01`) never changes the block or offset a line address
designates. -/
theorem mark_bit_irrelevant (v g : Nat) (hg : g < 2) :
    lineBlock (v - v % 2 + g) = lineBlock v ∧ lineOff (v - v % 2 + g) = lineOff v := by
  rw [lineBlock_eq, lineBlock_eq, lineOff_eq, lineOff_eq]
  constructor <;> omega

/-- Spanning rule.  When the text of a line reaches the end of its block,
`getline`/`putline` continue at `blockStart tl + INCRMT`: offset 0 of the
next block, whose file position is exactly where the bytes of the current
block ended (`fileOff p + nleft`).  This is the arithmetic behind a line's
text being one contiguous byte string in the temp file; that
`getline`/`putline` store and read it so is not proved. -/
theorem span_next {p : Nat} (hp : lineBlock p + 1 < 32768) :
    lineOff (blockStart p + INCRMT) = 0 ∧
    lineBlock (blockStart p + INCRMT) = lineBlock p + 1 ∧
    fileOff (blockStart p + INCRMT) = fileOff p + (BUFSIZ - lineOff p) := by
  have h1 := lineOff_lt p
  rw [lineBlock_eq] at hp
  unfold fileOff blockStart INCRMT OFFMSK BUFSIZ at *
  rw [lineBlock_eq, lineBlock_eq, lineOff_eq, lineOff_eq] at *
  have e1 : (p - p % (1023 + 1) + 1024) / 1024 = p / 1024 + 1 := by omega
  have e2 : (p / 1024 + 1) % 32768 = p / 1024 % 32768 + 1 := by omega
  rw [e1, e2]
  refine ⟨?_, rfl, ?_⟩ <;> omega

/-- Repeating the step: the `k`-th continuation block (the `k`-th
`tl += INCRMT` of `getline`/`putline`) is block `lineBlock p + k`. -/
theorem span_iter {p k : Nat} (hp : lineBlock p + k < 32768) :
    lineOff (blockStart p + k * INCRMT) = 0 ∧
    lineBlock (blockStart p + k * INCRMT) = lineBlock p + k := by
  unfold blockStart INCRMT OFFMSK at *
  rw [lineBlock_eq] at hp
  simp only [lineBlock_eq, lineOff_eq]
  constructor
  · omega
  · have : (p - p % 1024 + k * 1024) / 1024 = p / 1024 + k := by omega
    rw [this]; omega

/-- Allocation step of `putline`: for a line of `len` bytes (`len + 2 < 2147483648`,
far beyond any reachable length) `tline` advances by `len + 1` rounded up to
even, so it stays even. -/
theorem tlineNext_eq (tl len : Nat) (hl : len + 2 < 2147483648) :
    tlineNext tl len = tl + (len + 2 - (len + 2) % 2) := by
  unfold tlineNext BNDRY SHFT TLNMSK
  rw [Nat.shiftRight_zero, show (0o17777777776 : Nat) = 2^(30+1) - 2 from rfl, and_mask_even,
    show len + 1 + 2 - 1 = len + 2 by omega, Nat.mod_eq_of_lt hl]

theorem tlineNext_even {tl len : Nat} (ht : tl % 2 = 0) (hl : len + 2 < 2147483648) :
    tlineNext tl len % 2 = 0 := by
  rw [tlineNext_eq tl len hl]; omega

/-- The file position grows at least as fast as the address: for even
addresses `p ≤ q` below `33554432`, `fileOff q ≥ fileOff p + (q - p)`. -/
theorem fileOff_mono {p q : Nat} (hpq : p ≤ q) (hq : q < 33554432) (hp2 : p % 2 = 0) (hq2 : q % 2 = 0) :
    fileOff p + (q - p) ≤ fileOff q := by
  unfold fileOff BUFSIZ
  rw [lineBlock_eq, lineBlock_eq, lineOff_eq, lineOff_eq]
  have : p / 1024 ≤ q / 1024 := Nat.div_le_div_right hpq
  have h1 : p / 1024 % 32768 = p / 1024 := Nat.mod_eq_of_lt (by omega)
  have h2 : q / 1024 % 32768 = q / 1024 := Nat.mod_eq_of_lt (by omega)
  rw [h1, h2]
  omega

/-- Text is append-only and never overlaps: the `len + 1` bytes (text and
NUL) of a line stored at the (even) address `p` end at or before the file
position of any later allocation `q ≥ tlineNext p len`.  (`putline` stores
each line at the current `tline` and then advances it with `tlineNext`.) -/
theorem text_disjoint {p q len : Nat} (hp2 : p % 2 = 0) (hq2 : q % 2 = 0)
    (hl : len + 2 < 2147483648) (hq : tlineNext p len ≤ q) (hqb : q < 33554432) :
    fileOff p + (len + 1) ≤ fileOff q := by
  rw [tlineNext_eq p len hl] at hq
  have := fileOff_mono (p := p) (q := q) (by omega) hqb hp2 hq2
  omega

/-- A new pointer block of `synctmp` (block `lineBlock (alignBlock tl)` at
file offset `lineBlock (alignBlock tl) * BUFSIZ`) lies behind every text
byte stored below `tline`, and the allocation pointer after it
(`alignBlock tl + INCRMT`) starts exactly behind the pointer block. -/
theorem alignBlock_eq (tl : Nat) : alignBlock tl = (tl + 1023) / 1024 * 1024 := by
  unfold alignBlock OFFMSK; omega

/-- A new pointer block of `synctmp` (block `lineBlock (alignBlock tl)` at
file offset `lineBlock (alignBlock tl) * BUFSIZ`) lies behind every text
byte stored below `tline`, and the allocation pointer after it
(`alignBlock tl + INCRMT`) starts exactly behind the pointer block. -/
theorem ptrblock_disjoint {p tl len : Nat} (hp2 : p % 2 = 0) (ht2 : tl % 2 = 0)
    (hl : len + 2 < 2147483648) (hpt : tlineNext p len ≤ tl) (hb : alignBlock tl + INCRMT < 33554432) :
    lineOff (alignBlock tl) = 0 ∧
    fileOff p + (len + 1) ≤ lineBlock (alignBlock tl) * BUFSIZ ∧
    fileOff (alignBlock tl + INCRMT) = lineBlock (alignBlock tl) * BUFSIZ + BUFSIZ := by
  rw [alignBlock_eq] at *
  unfold INCRMT at *
  have hy1 : tl ≤ (tl + 1023) / 1024 * 1024 := by omega
  generalize (tl + 1023) / 1024 = y at *
  have hy : y + 1 < 32768 := by omega
  have hq : y * 1024 < 33554432 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hb
  clear hb
  have hd := text_disjoint (q := y * 1024) hp2 (by omega) hl (by omega) hq
  have hoff : lineOff (y * 1024) = 0 := by
    rw [lineOff_eq]; omega
  refine ⟨hoff, ?_, ?_⟩
  · unfold fileOff at hd ⊢; rw [hoff] at hd; omega
  · unfold fileOff BUFSIZ
    rw [lineOff_eq, lineBlock_eq, lineBlock_eq]
    have e1 : (y * 1024 + 1024) / 1024 = y + 1 := by
      rw [show y * 1024 + 1024 = (y + 1) * 1024 by rw [Nat.succ_mul]]; exact Nat.mul_div_cancel _ (by decide)
    have e2 : y * 1024 / 1024 = y := Nat.mul_div_cancel _ (by decide)
    rw [e1, e2]
    omega

end Vi.TempFile

/-! ### Scans, line text in a block, pointer blocks, `lePut` -/

namespace Vi.TempFile

/-- `scanNul b i lim` stops at the first NUL in `[i, lim)`, or at `lim`. -/
theorem scanNul_spec (b : ByteArray) (i lim : Nat) (h : i ≤ lim) :
    i ≤ scanNul b i lim ∧ scanNul b i lim ≤ lim ∧
    (∀ j, i ≤ j → j < scanNul b i lim → cget b j ≠ 0) ∧
    (scanNul b i lim < lim → cget b (scanNul b i lim) = 0) := by
  induction i using scanNul.induct b lim with
  | case1 i hlt hne ih =>
    rw [scanNul, if_pos hlt, if_pos hne]
    have := ih (by omega)
    refine ⟨by omega, this.2.1, ?_, this.2.2.2⟩
    intro j hj1 hj2
    by_cases hji : j = i
    · subst hji; simpa using hne
    · exact this.2.2.1 j (by omega) hj2
  | case2 i hlt hz =>
    rw [scanNul, if_pos hlt, if_neg hz]
    refine ⟨Nat.le_refl _, h, fun j h1 h2 => absurd h2 (by omega), fun _ => by simpa using hz⟩
  | case3 i hge =>
    rw [scanNul, if_neg hge]
    exact ⟨Nat.le_refl _, h, fun j h1 h2 => absurd h2 (by omega), fun h' => absurd h' (by omega)⟩

/-- `scanNul` returns `i + k` when the `k` bytes from `i` are non-NUL and the
next one (inside the limit) is NUL. -/
theorem scanNul_eq {b : ByteArray} {i k lim : Nat} (hk : i + k < lim)
    (hnz : ∀ j < k, cget b (i + j) ≠ 0) (hz : cget b (i + k) = 0) : scanNul b i lim = i + k := by
  have ⟨h1, h2, h3, h4⟩ := scanNul_spec b i lim (by omega)
  by_cases hlt : scanNul b i lim < i + k
  · exact absurd (h4 (by omega)) (by
      have := hnz (scanNul b i lim - i) (by omega)
      rwa [show i + (scanNul b i lim - i) = scanNul b i lim by omega] at this)
  · by_cases hgt : scanNul b i lim > i + k
    · exact absurd hz (h3 (i + k) (by omega) hgt)
    · omega

/-- `scanEolFrom b i` stops at the first NUL or newline at or after `i`
(the end of the buffer counts as NUL). -/
theorem scanEolFrom_spec (b : ByteArray) (i : Nat) :
    i ≤ scanEolFrom b i ∧ scanEolFrom b i ≤ max i b.size ∧
    (∀ j, i ≤ j → j < scanEolFrom b i → cget b j ≠ 0 ∧ cget b j ≠ 10) ∧
    (cget b (scanEolFrom b i) = 0 ∨ cget b (scanEolFrom b i) = 10) := by
  induction i using scanEolFrom.induct b with
  | case1 i hlt hne ih =>
    rw [scanEolFrom, dif_pos hlt, if_pos hne]
    refine ⟨by omega, by omega, ?_, ih.2.2.2⟩
    intro j hj1 hj2
    by_cases hji : j = i
    · subst hji; rw [cget_of_lt hlt]; simpa using hne
    · exact ih.2.2.1 j (by omega) hj2
  | case2 i hlt hz =>
    rw [scanEolFrom, dif_pos hlt, if_neg hz]
    refine ⟨Nat.le_refl _, by omega, fun j h1 h2 => absurd h2 (by omega), ?_⟩
    rw [cget_of_lt hlt]
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, Decidable.not_not] at hz
    by_cases h0 : b[i] = 0
    · exact Or.inl h0
    · exact Or.inr (hz h0)
  | case3 i hge =>
    rw [scanEolFrom, dif_neg hge]
    exact ⟨Nat.le_refl _, by omega, fun j h1 h2 => absurd h2 (by omega), Or.inl (cget_of_ge (by omega))⟩

/-- Text of a line inside one block (`putline` followed by `getline`, the
case `len < nleft`).  `putline` copies the `e` bytes before the end of line
(`e = scanEol linebuf`) with `copySlice` to offset `off` of the block
buffer and stores the NUL behind them; `getline` scans the block from `off`
with `scanNul` (limit `off + nleft`) and extracts the bytes before the NUL:
it gets exactly the stored text back, whatever the block held before. -/
theorem block_roundtrip {lb d : ByteArray} {off nl e : Nat} (hE : scanEol lb = e)
    (hnl : off + nl ≤ d.size) (he : e < nl) :
    scanNul ((lb.copySlice 0 d off e).set! (off + e) 0) off (off + nl) = off + e ∧
    ((lb.copySlice 0 d off e).set! (off + e) 0).extract off (off + e) = lb.extract 0 e := by
  have ⟨_, hes, hnz, _⟩ := scanEolFrom_spec lb 0
  unfold scanEol at hE
  rw [hE] at hes hnz
  have hes' : e ≤ lb.size := by
    by_cases h0 : e = 0
    · omega
    · have := (hnz (e - 1) (by omega) (by omega)).1
      have := lt_size_of_cget_ne this
      omega
  have hcs : (lb.copySlice 0 d off e).size = d.size := size_copySlice (by omega) (by omega)
  generalize hd' : (lb.copySlice 0 d off e).set! (off + e) 0 = d'
  have hbyte : ∀ j < e, cget d' (off + j) = cget lb j := by
    intro j hj
    rw [← hd', cget_set!, hcs, if_neg (by omega), cget_copySlice (by omega) (by omega), if_pos (by omega)]
    congr 1; omega
  have hnul : cget d' (off + e) = 0 := by
    rw [← hd', cget_set!, hcs, if_pos (by constructor <;> omega)]
  have hd's : d'.size = d.size := by rw [← hd', ByteArray.size_set!, hcs]
  constructor
  · apply scanNul_eq (by omega)
    · intro j hj; rw [hbyte j hj]; exact (hnz j (by omega) hj).1
    · exact hnul
  · apply ByteArray.ext_cget
    · simp only [ByteArray.size_extract]; omega
    · intro j hj
      simp only [ByteArray.size_extract] at hj
      rw [cget_extract (by omega), cget_extract hes', if_pos (by omega), if_pos (by omega),
        hbyte j (by omega), Nat.zero_add]

/-- `lePut` keeps the size of the buffer. -/
theorem size_lePut (b : ByteArray) (off n v : Nat) : (lePut b off n v).size = b.size := by
  induction n generalizing b off v with
  | zero => rfl
  | succ n ih => simp [lePut, ih]

/-- `lePut` changes only the bytes `off ..< off + n`. -/
theorem cget_lePut_outside (b : ByteArray) (off n v j : Nat) (hj : j < off ∨ off + n ≤ j) :
    cget (lePut b off n v) j = cget b j := by
  induction n generalizing b off v with
  | zero => rfl
  | succ n ih =>
    simp only [lePut]
    rw [ih _ _ _ (by omega), cget_set!, if_neg (by omega)]

/-- Store/load round trip of `lePut`/`leGet` (exrecover: `set_H_Flines`, the
lost-line pointers of `scrapbad`). -/
theorem leGet_lePut (b : ByteArray) (off n v : Nat) (h : off + n ≤ b.size) :
    leGet (lePut b off n v) off n = v % 256 ^ n := by
  induction n generalizing b off v with
  | zero => simp [leGet, Nat.mod_one]
  | succ n ih =>
    simp only [lePut, leGet]
    rw [ih _ _ _ (by rw [ByteArray.size_set!]; omega), cget_lePut_outside _ _ _ _ _ (by omega),
      cget_set!, if_pos ⟨rfl, by omega⟩]
    have : (UInt8.ofNat (v % 256)).toNat = v % 256 := by simp [UInt8.toNat_ofNat']
    rw [this, Nat.pow_succ, Nat.mul_comm (256 ^ n) 256, Nat.mod_mul]

theorem size_ptrBytes (ft : Array Nat) (a n : Nat) : (ptrBytes ft a n).size = 4 * n := by
  simp only [ptrBytes, ByteArray.size, List.size_toArray, List.range'_eq_map_range, List.flatMap_map]
  rw [length_flatMap_range (k := 4) (fun _ => leBytes_length 4 _)]

/-- Pointer-block round trip: entry `k` of the image `synctmp` writes for
the table entries `a ..< a + n` reads back (exrecover's `*ip`) as the low 32
bits of table entry `a + k`. -/
theorem ptrAt_ptrBytes (ft : Array Nat) (a n k : Nat) (hk : k < n) :
    ptrAt (ptrBytes ft a n) k = ft.getD (a + k) 0 % 2 ^ 32 := by
  obtain ⟨rest, hr⟩ := drop_flatMap_range (f := fun i => leBytes 4 (ft.getD (a + i) 0)) (k := 4)
    (fun _ => leBytes_length 4 _) hk
  unfold ptrAt ptrBytes
  rw [List.range'_eq_map_range, List.flatMap_map]
  rw [leGet_of_drop hr]

end Vi.TempFile
