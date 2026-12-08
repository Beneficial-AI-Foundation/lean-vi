/-
Byte-string helpers shared by all ported modules.  C strings are represented
as `ByteArray`s without the terminating NUL; reading at or past the end yields
0, which is how the ported code observes "the NUL terminator".
-/
import CODE.Vi.Basic

namespace Vi

/-- `b!"text"` is the `ByteArray` of the (UTF-8/ASCII) literal. -/
macro:max "b!" s:str : term => `(String.toUTF8 $s)

/-- Byte at index `i`, or 0 at/after the end (the C NUL terminator). -/
@[inline] def cget (b : ByteArray) (i : Nat) : UInt8 :=
  if h : i < b.size then b[i] else 0

/-- Byte at index `i` as an `Int` in 0..255 (C `*p & 0377`), 0 past the end. -/
@[inline] def cgetI (b : ByteArray) (i : Nat) : Int :=
  (cget b i).toNat

/-! ### `strlen`

`cstrlenFrom` below is the specification (a byte loop with proved bounds).
Compiled code runs `cstrlenFromImpl`, which reads eight bytes per step
(`wordScan`: the word has a zero byte iff `(w - 0x01…01) &&& ~~~w &&&
0x80…80 ≠ 0`) and finishes with a byte loop.  The byte loop over boxed `Nat`
indices took 39% of the CPU time of `:%s/a/A/g` on 4095-byte lines
(`dosub`/`strcLIN` measure the line once per substitution, as the reference's
`strcpy`s do); this loop is about nine times faster. -/

namespace CStrImpl

theorem usz_add (j : USize) (k : Nat) (h : j.toNat + k < USize.size) :
    (j + k.toUSize).toNat = j.toNat + k := by
  rw [USize.toNat_add]
  simp only [Nat.toUSize_eq, USize.toNat_ofNat']
  have e : USize.size = 2 ^ System.Platform.numBits := rfl
  rw [← e, Nat.mod_eq_of_lt (show k < USize.size by omega), Nat.mod_eq_of_lt h]

@[inline] def word8 (b : ByteArray) (j : USize) (hn : b.size < USize.size) (h : j.toNat + 7 < b.size) : UInt64 :=
  (b.uget j (by omega)).toUInt64 |||
  ((b.uget (j + (1 : Nat).toUSize) (by rw [usz_add j 1 (by omega)]; omega)).toUInt64 <<< 8) |||
  ((b.uget (j + (2 : Nat).toUSize) (by rw [usz_add j 2 (by omega)]; omega)).toUInt64 <<< 16) |||
  ((b.uget (j + (3 : Nat).toUSize) (by rw [usz_add j 3 (by omega)]; omega)).toUInt64 <<< 24) |||
  ((b.uget (j + (4 : Nat).toUSize) (by rw [usz_add j 4 (by omega)]; omega)).toUInt64 <<< 32) |||
  ((b.uget (j + (5 : Nat).toUSize) (by rw [usz_add j 5 (by omega)]; omega)).toUInt64 <<< 40) |||
  ((b.uget (j + (6 : Nat).toUSize) (by rw [usz_add j 6 (by omega)]; omega)).toUInt64 <<< 48) |||
  ((b.uget (j + (7 : Nat).toUSize) (by rw [usz_add j 7 (by omega)]; omega)).toUInt64 <<< 56)

/-- byte loop from j: first NUL index or size -/
def tailScan (b : ByteArray) (j : USize) (hn : b.size < USize.size) : USize :=
  if h : j.toNat < b.size then
    if b.uget j h != 0 then tailScan b (j + (1 : Nat).toUSize) hn else j
  else j
termination_by b.size - j.toNat
decreasing_by rw [usz_add j 1 (by omega)]; omega

def wordScan (b : ByteArray) (j : USize) (hn : b.size < USize.size) : USize :=
  if h : j.toNat + 7 < b.size then
    let w := word8 b j hn h
    if (w - 0x0101010101010101) &&& (~~~ w) &&& 0x8080808080808080 == 0 then
      wordScan b (j + (8 : Nat).toUSize) hn
    else tailScan b j hn
  else tailScan b j hn
termination_by b.size - j.toNat
decreasing_by rw [usz_add j 8 (by omega)]; omega

/-- The specification's byte loop (fallback for arrays of `USize.size` bytes or more). -/
def slowLen (b : ByteArray) (i n : Nat) : Nat :=
  if h : i + n < b.size then
    if b[i + n] != 0 then slowLen b i (n + 1) else n
  else n
termination_by b.size - (i + n)

end CStrImpl

/-- Compiled code of `cstrlenFrom` (see above). -/
def cstrlenFromImpl (b : ByteArray) (i : Nat) : Nat :=
  if h : b.size < USize.size then
    if i < b.size then (CStrImpl.wordScan b i.toUSize h).toNat - i else 0
  else CStrImpl.slowLen b i 0

/-- `strlen` of the C string starting at offset `i` inside `b` (stops at the
first NUL byte or at the end).  Written with well-founded recursion (a loop
after compilation) so that its laws can be proved (`PROOF.ViProofs.Lemmas.Bytes`). -/
def cstrlenFrom (b : ByteArray) (i : Nat) : Nat := go 0
where
  /-- `n` bytes from `i` on are known to be non-NUL. -/
  go (n : Nat) : Nat :=
    if h : i + n < b.size then
      if b[i + n] != 0 then go (n + 1) else n
    else n
  termination_by b.size - (i + n)

/-! #### `cstrlenFrom_eq_impl`

The `@[csimp]` equation stands right after the definition, before its first
caller (`cstrFrom`): the compiler substitutes `cstrlenFromImpl` in the code
of every declaration compiled after it, here and in every importing module.

The SWAR test `(w - 0x01…01) &&& ~~~w &&& 0x80…80 == 0` implies that all
eight bytes of `w` are non-NUL (`word8_test`, a byte-wise argument on `Nat`:
the lowest NUL byte sets its top bit in the test), so a word step skips eight
bytes the byte loop `go` also skips (`go_step`).  The converse is not needed:
when the test fires, the exact byte loop `tailScan` continues from the same
index (`tailScan_eq`, `wordScan_eq`). -/

namespace CStrImpl

theorem uget_eq (b : ByteArray) (j : USize) (h : j.toNat < b.size) : b.uget j h = b[j.toNat] := rfl

theorem toNat_or_shift (x : UInt64) (y : UInt8) (sh : UInt64) (s : Nat) (hss : sh.toNat = s)
    (hs : s + 8 ≤ 64) (hx : x.toNat < 2 ^ s) :
    (x ||| y.toUInt64 <<< sh).toNat = x.toNat + 2 ^ s * y.toNat := by
  have hy := y.toNat_lt
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, hss, Nat.mod_eq_of_lt (by omega : s < 64),
    Nat.shiftLeft_eq]
  have : y.toNat * 2 ^ s < 2 ^ 64 := by
    have : 2 ^ s * 2 ^ 8 ≤ 2 ^ 64 := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) hs
    have : y.toNat * 2 ^ s < 2 ^ 8 * 2 ^ s := Nat.mul_lt_mul_of_pos_right (by simpa using hy) (Nat.two_pow_pos s)
    rw [Nat.mul_comm (2 ^ 8)] at this; omega
  rw [Nat.mod_eq_of_lt this, Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hx,
    Nat.shiftLeft_eq, Nat.add_comm, Nat.mul_comm]

theorem swar_bit {x y z : Nat} (h : x &&& y &&& z = 0) (i : Nat) :
    ¬ (x / 2 ^ i % 2 = 1 ∧ y / 2 ^ i % 2 = 1 ∧ z / 2 ^ i % 2 = 1) := by
  intro ⟨hx, hy, hz⟩
  have := congrArg (Nat.testBit · i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at this
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_eq_decide_div_mod_eq, decide_eq_true hx, decide_eq_true hy, decide_eq_true hz] at this
  exact Bool.noConfusion this

theorem swar_bit' {x y z : Nat} (h : x &&& y &&& z = 0) (i p : Nat) (hp : 2 ^ i = p)
    (hx : x / p % 2 = 1) (hy : y / p % 2 = 1) (hz : z / p % 2 = 1) : False := by
  subst hp; exact swar_bit h i ⟨hx, hy, hz⟩

theorem swar_nat (W b0 b1 b2 b3 b4 b5 b6 b7 : Nat) (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256)
    (h3 : b3 < 256) (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256)
    (hW : W = b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 + 4294967296 * b4 +
        1099511627776 * b5 + 281474976710656 * b6 + 72057594037927936 * b7)
    (h : (18374403900871474943 + W) % 18446744073709551616 &&& (18446744073709551615 - W) &&&
      9259542123273814144 = 0) :
    0 < b0 ∧ 0 < b1 ∧ 0 < b2 ∧ 0 < b3 ∧ 0 < b4 ∧ 0 < b5 ∧ 0 < b6 ∧ 0 < b7 := by
  have n0 : 0 < b0 := Nat.pos_of_ne_zero fun hk =>
    swar_bit' h 7 128 rfl (by omega) (by omega) (by omega)
  have n1 : 0 < b1 := Nat.pos_of_ne_zero fun hk =>
    swar_bit' h 15 32768 rfl (by omega) (by omega) (by omega)
  have n2 : 0 < b2 := Nat.pos_of_ne_zero fun hk =>
    swar_bit' h 23 8388608 rfl (by omega) (by omega) (by omega)
  have n3 : 0 < b3 := Nat.pos_of_ne_zero fun hk =>
    swar_bit' h 31 2147483648 rfl (by omega) (by omega) (by omega)
  have n4 : 0 < b4 := Nat.pos_of_ne_zero fun hk =>
    swar_bit' h 39 549755813888 rfl (by omega) (by omega) (by omega)
  have n5 : 0 < b5 := Nat.pos_of_ne_zero fun hk =>
    swar_bit' h 47 140737488355328 rfl (by omega) (by omega) (by omega)
  have n6 : 0 < b6 := Nat.pos_of_ne_zero fun hk =>
    swar_bit' h 55 36028797018963968 rfl (by omega) (by omega) (by omega)
  have n7 : 0 < b7 := Nat.pos_of_ne_zero fun hk =>
    swar_bit' h 63 9223372036854775808 rfl (by omega) (by omega) (by omega)
  exact ⟨n0, n1, n2, n3, n4, n5, n6, n7⟩

theorem word_toNat (a0 a1 a2 a3 a4 a5 a6 a7 : UInt8) :
    (a0.toUInt64 |||
      a1.toUInt64 <<< 8 |||
      a2.toUInt64 <<< 16 |||
      a3.toUInt64 <<< 24 |||
      a4.toUInt64 <<< 32 |||
      a5.toUInt64 <<< 40 |||
      a6.toUInt64 <<< 48 |||
      a7.toUInt64 <<< 56).toNat =
    a0.toNat + 256 * a1.toNat + 65536 * a2.toNat + 16777216 * a3.toNat + 4294967296 * a4.toNat +
      1099511627776 * a5.toNat + 281474976710656 * a6.toNat + 72057594037927936 * a7.toNat := by
  have l0 := a0.toNat_lt
  have l1 := a1.toNat_lt
  have l2 := a2.toNat_lt
  have l3 := a3.toNat_lt
  have l4 := a4.toNat_lt
  have l5 := a5.toNat_lt
  have l6 := a6.toNat_lt
  have l7 := a7.toNat_lt
  have h0 : a0.toUInt64.toNat = a0.toNat := UInt8.toNat_toUInt64 a0
  have h1 : (a0.toUInt64 ||| a1.toUInt64 <<< 8).toNat = a0.toNat + 2 ^ 8 * a1.toNat := by
    rw [toNat_or_shift _ _ _ 8 rfl (by omega) (by rw [h0]; omega), h0]
  have h2 : (a0.toUInt64 ||| a1.toUInt64 <<< 8 ||| a2.toUInt64 <<< 16).toNat = a0.toNat + 2 ^ 8 * a1.toNat + 2 ^ 16 * a2.toNat := by
    rw [toNat_or_shift _ _ _ 16 rfl (by omega) (by rw [h1]; omega), h1]
  have h3 : (a0.toUInt64 ||| a1.toUInt64 <<< 8 ||| a2.toUInt64 <<< 16 ||| a3.toUInt64 <<< 24).toNat = a0.toNat + 2 ^ 8 * a1.toNat + 2 ^ 16 * a2.toNat + 2 ^ 24 * a3.toNat := by
    rw [toNat_or_shift _ _ _ 24 rfl (by omega) (by rw [h2]; omega), h2]
  have h4 : (a0.toUInt64 ||| a1.toUInt64 <<< 8 ||| a2.toUInt64 <<< 16 ||| a3.toUInt64 <<< 24 ||| a4.toUInt64 <<< 32).toNat = a0.toNat + 2 ^ 8 * a1.toNat + 2 ^ 16 * a2.toNat + 2 ^ 24 * a3.toNat + 2 ^ 32 * a4.toNat := by
    rw [toNat_or_shift _ _ _ 32 rfl (by omega) (by rw [h3]; omega), h3]
  have h5 : (a0.toUInt64 ||| a1.toUInt64 <<< 8 ||| a2.toUInt64 <<< 16 ||| a3.toUInt64 <<< 24 ||| a4.toUInt64 <<< 32 ||| a5.toUInt64 <<< 40).toNat = a0.toNat + 2 ^ 8 * a1.toNat + 2 ^ 16 * a2.toNat + 2 ^ 24 * a3.toNat + 2 ^ 32 * a4.toNat + 2 ^ 40 * a5.toNat := by
    rw [toNat_or_shift _ _ _ 40 rfl (by omega) (by rw [h4]; omega), h4]
  have h6 : (a0.toUInt64 ||| a1.toUInt64 <<< 8 ||| a2.toUInt64 <<< 16 ||| a3.toUInt64 <<< 24 ||| a4.toUInt64 <<< 32 ||| a5.toUInt64 <<< 40 ||| a6.toUInt64 <<< 48).toNat = a0.toNat + 2 ^ 8 * a1.toNat + 2 ^ 16 * a2.toNat + 2 ^ 24 * a3.toNat + 2 ^ 32 * a4.toNat + 2 ^ 40 * a5.toNat + 2 ^ 48 * a6.toNat := by
    rw [toNat_or_shift _ _ _ 48 rfl (by omega) (by rw [h5]; omega), h5]
  have h7 : (a0.toUInt64 ||| a1.toUInt64 <<< 8 ||| a2.toUInt64 <<< 16 ||| a3.toUInt64 <<< 24 ||| a4.toUInt64 <<< 32 ||| a5.toUInt64 <<< 40 ||| a6.toUInt64 <<< 48 ||| a7.toUInt64 <<< 56).toNat = a0.toNat + 2 ^ 8 * a1.toNat + 2 ^ 16 * a2.toNat + 2 ^ 24 * a3.toNat + 2 ^ 32 * a4.toNat + 2 ^ 40 * a5.toNat + 2 ^ 48 * a6.toNat + 2 ^ 56 * a7.toNat := by
    rw [toNat_or_shift _ _ _ 56 rfl (by omega) (by rw [h6]; omega), h6]
  rw [h7]

theorem word8_toNat (b : ByteArray) (j : USize) (hn : b.size < USize.size) (h : j.toNat + 7 < b.size) :
    (word8 b j hn h).toNat = (b[j.toNat]).toNat + 256 * (b[j.toNat + 1]).toNat +
      65536 * (b[j.toNat + 2]).toNat + 16777216 * (b[j.toNat + 3]).toNat +
      4294967296 * (b[j.toNat + 4]).toNat + 1099511627776 * (b[j.toNat + 5]).toNat +
      281474976710656 * (b[j.toNat + 6]).toNat + 72057594037927936 * (b[j.toNat + 7]).toNat := by
  have e : ∀ k (hk : j.toNat + k < b.size) (hk' : (j + k.toUSize).toNat < b.size),
      b.uget (j + k.toUSize) hk' = b[j.toNat + k] := by
    intro k hk hk'
    rw [uget_eq]; congr 1; exact usz_add j k (by omega)
  unfold word8
  rw [e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega), e 5 (by omega),
    e 6 (by omega), e 7 (by omega), uget_eq, word_toNat]
theorem word8_test (b : ByteArray) (j : USize) (hn : b.size < USize.size) (h : j.toNat + 7 < b.size)
    (ht : ((word8 b j hn h - 0x0101010101010101) &&& ~~~(word8 b j hn h) &&& 0x8080808080808080 == 0) = true)
    (k : Nat) (hk : k < 8) : b[j.toNat + k] ≠ 0 := by
  have ht' := congrArg UInt64.toNat (eq_of_beq ht)
  rw [UInt64.toNat_and, UInt64.toNat_and, UInt64.toNat_sub, UInt64.toNat_not, word8_toNat] at ht'
  have := swar_nat _ _ _ _ _ _ _ _ _ (b[j.toNat]).toNat_lt (b[j.toNat + 1]).toNat_lt
    (b[j.toNat + 2]).toNat_lt (b[j.toNat + 3]).toNat_lt (b[j.toNat + 4]).toNat_lt
    (b[j.toNat + 5]).toNat_lt (b[j.toNat + 6]).toNat_lt (b[j.toNat + 7]).toNat_lt rfl ht'
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7⟩ := this
  intro hz
  have hz' := congrArg UInt8.toNat hz
  rw [UInt8.toNat_zero] at hz'
  match k, hk with
  | 0, _ => simp only [Nat.add_zero] at hz'; omega
  | 1, _ => omega
  | 2, _ => omega
  | 3, _ => omega
  | 4, _ => omega
  | 5, _ => omega
  | 6, _ => omega
  | 7, _ => omega

theorem go_step (b : ByteArray) (i n k : Nat) (hk : i + n = k) (h : k < b.size) (hb : b[k] ≠ 0) :
    cstrlenFrom.go b i n = cstrlenFrom.go b i (n + 1) := by
  subst hk; rw [cstrlenFrom.go]; simp [h, hb]

theorem go_nul (b : ByteArray) (i n k : Nat) (hk : i + n = k) (h : k < b.size) (hb : b[k] = 0) :
    cstrlenFrom.go b i n = n := by
  subst hk; rw [cstrlenFrom.go]; simp [h, hb]

theorem go_end (b : ByteArray) (i n : Nat) (h : b.size ≤ i + n) : cstrlenFrom.go b i n = n := by
  rw [cstrlenFrom.go]; simp [show ¬ (i + n < b.size) by omega]

theorem tailScan_eq (b : ByteArray) (hn : b.size < USize.size) (i : Nat) (j : USize) (hij : i ≤ j.toNat) :
    (tailScan b j hn).toNat = i + cstrlenFrom.go b i (j.toNat - i) := by
  fun_induction tailScan b j hn with
  | case1 j h hb ih =>
    have e1 := usz_add j 1 (by omega)
    rw [ih (by omega), e1, go_step b i (j.toNat - i) j.toNat (by omega) h (by simpa [uget_eq] using hb)]
    congr 2; omega
  | case2 j h hb =>
    rw [go_nul b i (j.toNat - i) j.toNat (by omega) h (by simpa [uget_eq] using hb)]
    omega
  | case3 j h =>
    rw [go_end b i _ (by omega)]
    omega

theorem wordScan_eq (b : ByteArray) (hn : b.size < USize.size) (i : Nat) (j : USize) (hij : i ≤ j.toNat) :
    (wordScan b j hn).toNat = i + cstrlenFrom.go b i (j.toNat - i) := by
  fun_induction wordScan b j hn with
  | case1 j h w ht ih =>
    have e8 := usz_add j 8 (by omega)
    have nz := word8_test b j hn h ht
    rw [go_step b i (j.toNat - i) (j.toNat + 0) (by omega) (by omega) (nz 0 (by omega)),
      go_step b i _ (j.toNat + 1) (by omega) (by omega) (nz 1 (by omega)),
      go_step b i _ (j.toNat + 2) (by omega) (by omega) (nz 2 (by omega)),
      go_step b i _ (j.toNat + 3) (by omega) (by omega) (nz 3 (by omega)),
      go_step b i _ (j.toNat + 4) (by omega) (by omega) (nz 4 (by omega)),
      go_step b i _ (j.toNat + 5) (by omega) (by omega) (nz 5 (by omega)),
      go_step b i _ (j.toNat + 6) (by omega) (by omega) (nz 6 (by omega)),
      go_step b i _ (j.toNat + 7) (by omega) (by omega) (nz 7 (by omega)), ih (by omega), e8]
    congr 2; omega
  | case2 j h w ht => exact tailScan_eq b hn i j hij
  | case3 j h => exact tailScan_eq b hn i j hij

theorem slowLen_eq (b : ByteArray) (i n : Nat) : slowLen b i n = cstrlenFrom.go b i n := by
  fun_induction slowLen b i n with
  | case1 n h hb ih => rw [ih, go_step b i n (i + n) rfl h (by simpa using hb)]
  | case2 n h hb => rw [go_nul b i n (i + n) rfl h (by simpa using hb)]
  | case3 n h => rw [go_end b i n (by omega)]

end CStrImpl

/-- The compiled code of `cstrlenFrom` computes the specification. -/
@[csimp] theorem cstrlenFrom_eq_impl : @cstrlenFrom = @cstrlenFromImpl := by
  funext b i
  unfold cstrlenFrom cstrlenFromImpl
  split
  · rename_i hn
    split
    · rename_i hi
      have hu : i.toUSize.toNat = i := by
        rw [Nat.toUSize_eq, USize.toNat_ofNat']
        exact Nat.mod_eq_of_lt (by have : USize.size = 2 ^ System.Platform.numBits := rfl; omega)
      rw [CStrImpl.wordScan_eq b hn i _ (by omega), hu]
      simp
    · rw [CStrImpl.go_end b i 0 (by omega)]
  · rw [CStrImpl.slowLen_eq]

/-- The C string starting at offset `i` (up to, not including, the first NUL). -/
def cstrFrom (b : ByteArray) (i : Nat) : ByteArray :=
  b.extract i (i + cstrlenFrom b i)

/-- Truncate at the first NUL byte (C string view of a buffer). -/
def cstr (b : ByteArray) : ByteArray := cstrFrom b 0

/-- Set byte `i`, growing the buffer with NULs if needed (writes through a C
pointer into a buffer whose logical end is the NUL terminator). -/
def cset (b : ByteArray) (i : Nat) (v : UInt8) : ByteArray := Id.run do
  let mut b := b
  while b.size < i do
    b := b.push 0
  if i < b.size then b.set! i v else b.push v

/-- Zero bytes written with `cset` at `i, i+1, …` (`k` of them); the tail of
`ccopyNImpl`. -/
def czeroFill (g : ByteArray) (i : Nat) : Nat → ByteArray
  | 0 => g
  | k + 1 => czeroFill (cset g i 0) (i + 1) k

/-- Compiled code of `ccopyN`: pad to `dst` as `cset` does, copy the bytes
`src` has with `ByteArray.copySlice` (a Lean-core block copy), then the
zeros `cget` reads past the end of `src`. -/
def ccopyNImpl (g : ByteArray) (dst : Nat) (src : ByteArray) (srcOff n : Nat) : ByteArray :=
  if n = 0 then g
  else
    let g := if g.size < dst then g ++ ⟨Array.replicate (dst - g.size) 0⟩ else g
    let m := min n (src.size - srcOff)
    czeroFill (src.copySlice srcOff g dst m) (dst + m) (n - m)

/-- `n` iterations of `*dp++ = *sp++` through C-string views: byte `k` of the
source (`cget`, 0 past the end) is stored with `cset` at `dst + k`.  Compiled
code: `ccopyNImpl` (block copy). -/
def ccopyN (g : ByteArray) (dst : Nat) (src : ByteArray) (srcOff : Nat) : Nat → ByteArray
  | 0 => g
  | n + 1 => ccopyN (cset g dst (cget src srcOff)) (dst + 1) src (srcOff + 1) n

/-! #### `ccopyN_eq_impl`

Both sides are characterised by their size and their bytes (`cget`): `cset`
(its `while` loop unfolds by `Lean.Loop.forIn_eq_of_monadTail`, `cset_eq`),
`ccopyN`, `czeroFill`, the zero padding and `ByteArray.copySlice`
(`size_copySlice`, `cget_copySlice`).  The equation stands right after the
definition (no caller in this module before it). -/

namespace CStrImpl

theorem cget_lt {b : ByteArray} {i : Nat} (h : i < b.size) : cget b i = b[i] := by simp [cget, h]
theorem cget_ge {b : ByteArray} {i : Nat} (h : b.size ≤ i) : cget b i = 0 := by
  simp [cget, Nat.not_lt.mpr h]

theorem cget_push (b : ByteArray) (v : UInt8) (j : Nat) :
    cget (b.push v) j = if j = b.size then v else cget b j := by
  by_cases hj : j < b.size
  · rw [ite_eq_right (by omega), cget_lt (by rw [ByteArray.size_push]; omega), cget_lt hj]
    simp [ByteArray.getElem_eq_getElem_data, ByteArray.data_push, Array.getElem_push_lt, hj]
  · split
    · subst j
      rw [cget_lt (by rw [ByteArray.size_push]; omega)]
      simp only [ByteArray.getElem_eq_getElem_data, ByteArray.data_push]
      rw [Array.getElem_push]; simp
    · rw [cget_ge (by rw [ByteArray.size_push]; omega), cget_ge (by omega)]

theorem cget_set (b : ByteArray) (i j : Nat) (v : UInt8) :
    cget (b.set! i v) j = if i = j ∧ i < b.size then v else cget b j := by
  by_cases hj : j < b.size
  · have hj' : j < (b.set! i v).size := by rw [ByteArray.size_set!]; exact hj
    rw [cget_lt hj', cget_lt hj]
    by_cases hij : i = j
    · subst hij; simp [hj, ByteArray.getElem_set!_self]
    · simp only [hij, false_and, ite_false]
      exact ByteArray.getElem_set!_ne b i j v hij hj
  · rw [cget_ge (by rw [ByteArray.size_set!]; omega), cget_ge (by omega)]
    split
    · omega
    · rfl

theorem padLoop (i : Nat) (b : ByteArray) :
    (forIn (m := Id) Lean.Loop.mk b (fun _ (s : ByteArray) =>
      if s.size < i then pure (ForInStep.yield (s.push 0)) else pure (ForInStep.done s))) =
      b ++ ⟨Array.replicate (i - b.size) 0⟩ := by
  induction h : i - b.size generalizing b with
  | zero =>
    show Lean.Loop.forIn _ _ _ = _
    rw [Lean.Loop.forIn_eq_of_monadTail, ite_eq_right (by omega)]
    show b = _
    apply ByteArray.ext
    rw [ByteArray.data_append]; simp
  | succ k ih =>
    show Lean.Loop.forIn _ _ _ = _
    rw [Lean.Loop.forIn_eq_of_monadTail, ite_eq_left (by omega)]
    show forIn (m := Id) Lean.Loop.mk (b.push 0) _ = _
    rw [ih (b.push 0) (by rw [ByteArray.size_push]; omega)]
    apply ByteArray.ext
    rw [ByteArray.data_append, ByteArray.data_append, ByteArray.data_push, Array.replicate_succ',
      Array.push_eq_append, Array.append_assoc]

theorem cget_append (a b : ByteArray) (j : Nat) :
    cget (a ++ b) j = if j < a.size then cget a j else cget b (j - a.size) := by
  by_cases hj : j < (a ++ b).size
  · rw [cget_lt hj]
    rw [ByteArray.size_append] at hj
    split
    · rename_i h1
      rw [cget_lt h1]
      exact ByteArray.getElem_append_left h1
    · rename_i h1
      rw [cget_lt (show j - a.size < b.size by omega)]
      exact ByteArray.getElem_append_right (by omega)
  · rw [cget_ge (by omega)]
    rw [ByteArray.size_append] at hj
    rw [ite_eq_right (by omega), cget_ge (by omega)]

theorem cget_zeros (k j : Nat) : cget ⟨Array.replicate k 0⟩ j = 0 := by
  unfold cget
  split
  · simp only [ByteArray.getElem_eq_getElem_data, Array.getElem_replicate]
  · rfl

theorem cget_pad (b : ByteArray) (k j : Nat) : cget (b ++ ⟨Array.replicate k 0⟩) j = cget b j := by
  rw [cget_append, cget_zeros]
  split
  · rfl
  · rw [cget_ge (by omega)]

theorem size_pad (b : ByteArray) (k : Nat) : (b ++ ⟨Array.replicate k 0⟩).size = b.size + k := by
  rw [ByteArray.size_append, ← ByteArray.size_data, ← ByteArray.size_data, ByteArray.size_data, Array.size_replicate]

theorem cset_eq (b : ByteArray) (i : Nat) (v : UInt8) :
    cset b i v = (if i < (b ++ ⟨Array.replicate (i - b.size) 0⟩).size
      then (b ++ ⟨Array.replicate (i - b.size) 0⟩).set! i v
      else (b ++ ⟨Array.replicate (i - b.size) 0⟩).push v) := by
  unfold cset
  simp only [Id.run]
  rw [padLoop]
  rfl

theorem size_cset (b : ByteArray) (i : Nat) (v : UInt8) : (cset b i v).size = max b.size (i + 1) := by
  rw [cset_eq]
  have := size_pad b (i - b.size)
  split
  · rw [ByteArray.size_set!]; omega
  · rw [ByteArray.size_push]; omega

theorem cget_cset (b : ByteArray) (i : Nat) (v : UInt8) (j : Nat) :
    cget (cset b i v) j = if j = i then v else cget b j := by
  rw [cset_eq]
  have := size_pad b (i - b.size)
  split
  · rw [cget_set, cget_pad]
    by_cases hj : j = i
    · rw [ite_eq_left ⟨hj.symm, by omega⟩, ite_eq_left hj]
    · rw [ite_eq_right (by omega), ite_eq_right hj]
  · rw [cget_push, cget_pad]
    by_cases hj : j = i
    · rw [ite_eq_left (by omega), ite_eq_left hj]
    · rw [ite_eq_right (by omega), ite_eq_right hj]

theorem size_czeroFill (g : ByteArray) (i k : Nat) :
    (czeroFill g i k).size = if k = 0 then g.size else max g.size (i + k) := by
  induction k generalizing g i with
  | zero => rfl
  | succ k ih =>
    rw [czeroFill, ih, size_cset, ite_eq_right (Nat.succ_ne_zero k)]
    split <;> omega

theorem cget_czeroFill (g : ByteArray) (i k j : Nat) :
    cget (czeroFill g i k) j = if i ≤ j ∧ j < i + k then 0 else cget g j := by
  induction k generalizing g i with
  | zero => rw [czeroFill, ite_eq_right (by omega)]
  | succ k ih =>
    rw [czeroFill, ih, cget_cset]
    by_cases h1 : i + 1 ≤ j ∧ j < i + 1 + k
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : j = i
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]

theorem size_ccopyN (g : ByteArray) (dst : Nat) (src : ByteArray) (srcOff n : Nat) :
    (ccopyN g dst src srcOff n).size = if n = 0 then g.size else max g.size (dst + n) := by
  induction n generalizing g dst srcOff with
  | zero => rfl
  | succ k ih =>
    rw [ccopyN, ih, size_cset, ite_eq_right (Nat.succ_ne_zero k)]
    split <;> omega

theorem cget_ccopyN (g : ByteArray) (dst : Nat) (src : ByteArray) (srcOff n j : Nat) :
    cget (ccopyN g dst src srcOff n) j =
      if dst ≤ j ∧ j < dst + n then cget src (srcOff + (j - dst)) else cget g j := by
  induction n generalizing g dst srcOff with
  | zero => rw [ccopyN, ite_eq_right (by omega)]
  | succ k ih =>
    rw [ccopyN, ih, cget_cset]
    by_cases h1 : dst + 1 ≤ j ∧ j < dst + 1 + k
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
      congr 1; omega
    · rw [ite_eq_right h1]
      by_cases h2 : j = dst
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
        congr 1; omega
      · rw [ite_eq_right h2, ite_eq_right (by omega)]

theorem ext_cget {a b : ByteArray} (hs : a.size = b.size)
    (he : ∀ j < a.size, cget a j = cget b j) : a = b := by
  apply ByteArray.ext
  apply Array.ext (by simpa only [ByteArray.size_data] using hs)
  intro i h₁ h₂
  have := he i (by simpa only [ByteArray.size_data] using h₁)
  rw [cget_lt (by simpa only [ByteArray.size_data] using h₁),
    cget_lt (by simpa only [ByteArray.size_data] using h₂)] at this
  simpa [ByteArray.getElem_eq_getElem_data] using this

theorem cget_extract (b : ByteArray) (i e k : Nat) :
    cget (b.extract i e) k = if k < min e b.size - i then cget b (i + k) else 0 := by
  split
  · rw [cget_lt (by rw [ByteArray.size_extract]; omega), cget_lt (by omega),
      ByteArray.getElem_extract]
  · rw [cget_ge (by rw [ByteArray.size_extract]; omega)]

theorem size_copySlice (src dest : ByteArray) (so doff len : Nat) (hd : doff ≤ dest.size)
    (hl : len ≤ src.size - so) :
    (src.copySlice so dest doff len).size = max dest.size (doff + len) := by
  rw [ByteArray.copySlice_eq_append, ByteArray.size_append, ByteArray.size_append,
    ByteArray.size_extract, ByteArray.size_extract, ByteArray.size_extract, ByteArray.size_data,
    ByteArray.size_data]
  have : min len (src.size - so) = len := by omega
  rw [this]
  omega

theorem cget_copySlice (src dest : ByteArray) (so doff len : Nat) (hd : doff ≤ dest.size)
    (hl : len ≤ src.size - so) (j : Nat) :
    cget (src.copySlice so dest doff len) j =
      if doff ≤ j ∧ j < doff + len then cget src (so + (j - doff)) else cget dest j := by
  have hmin : min len (src.size - so) = len := by omega
  rw [ByteArray.copySlice_eq_append, ByteArray.size_data, ByteArray.size_data, hmin, cget_append,
    cget_append, ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract,
    cget_extract, cget_extract, cget_extract]
  by_cases h1 : j < doff
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
    simp
  · by_cases h2 : j < doff + len
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
      congr 1; omega
    · rw [ite_eq_right (by omega), ite_eq_right (c := doff ≤ j ∧ j < doff + len) (by omega)]
      by_cases h3 : j < dest.size
      · rw [ite_eq_left (by omega)]; congr 1; omega
      · rw [ite_eq_right (by omega), cget_ge (by omega)]

theorem pad_spec (g : ByteArray) (dst : Nat) :
    (if g.size < dst then g ++ ⟨Array.replicate (dst - g.size) 0⟩ else g).size = max g.size dst ∧
      ∀ j, cget (if g.size < dst then g ++ ⟨Array.replicate (dst - g.size) 0⟩ else g) j = cget g j := by
  split
  · exact ⟨by rw [size_pad]; omega, fun j => cget_pad g _ j⟩
  · exact ⟨by omega, fun _ => rfl⟩

end CStrImpl

/-- The compiled code of `ccopyN` computes the specification. -/
@[csimp] theorem ccopyN_eq_impl : @ccopyN = @ccopyNImpl := by
  funext g dst src srcOff n
  unfold ccopyNImpl
  split
  · rename_i h; subst h; rfl
  · rename_i hn
    obtain ⟨hs, hc⟩ := CStrImpl.pad_spec g dst
    generalize (if g.size < dst then g ++ ⟨Array.replicate (dst - g.size) 0⟩ else g) = g' at hs hc ⊢
    have hm : min n (src.size - srcOff) ≤ src.size - srcOff := Nat.min_le_right _ _
    apply CStrImpl.ext_cget
    · rw [CStrImpl.size_ccopyN, CStrImpl.size_czeroFill,
        CStrImpl.size_copySlice _ _ _ _ _ (by omega) hm, ite_eq_right hn]
      split <;> omega
    · intro j _
      rw [CStrImpl.cget_ccopyN, CStrImpl.cget_czeroFill, CStrImpl.cget_copySlice _ _ _ _ _ (by omega) hm, hc]
      by_cases h1 : dst ≤ j ∧ j < dst + min n (src.size - srcOff)
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left h1]
      · rw [ite_eq_right h1]
        by_cases h2 : dst ≤ j ∧ j < dst + n
        · rw [ite_eq_left h2, ite_eq_left (by omega), CStrImpl.cget_ge (by omega)]
        · rw [ite_eq_right h2, ite_eq_right (by omega)]

/-- Keep only the first `n` bytes (`p[n] = 0`). -/
@[inline] def ctrunc (b : ByteArray) (n : Nat) : ByteArray :=
  if n < b.size then b.extract 0 n else b

/-- Lexicographic comparison of C strings (`strcmp`): negative, 0, positive. -/
def cstrcmp (a b : ByteArray) : Int := Id.run do
  let n := max a.size b.size
  for i in [0:n] do
    let x := cget a i
    let y := cget b i
    if x != y then
      return (x.toNat : Int) - (y.toNat : Int)
  return 0

/-- Byte-wise equality. -/
def beq (a b : ByteArray) : Bool := a.size == b.size && cstrcmp a b == 0

/-- Index of the first occurrence of byte `c` at or after `start`. -/
def cindex (b : ByteArray) (c : UInt8) (start : Nat := 0) : Option Nat := Id.run do
  for i in [start:b.size] do
    if b[i]! == c then
      return some i
  return none

/-- Is `c` one of the bytes of `set` (C `any(c, s)` for byte arguments)? -/
def cany (c : UInt8) (set : ByteArray) : Bool := (cindex set c).isSome

/-- Does `b` start with `p`? -/
def cstartsWith (b p : ByteArray) : Bool := Id.run do
  if p.size > b.size then
    return false
  for i in [0:p.size] do
    if b[i]! != p[i]! then
      return false
  return true

/-- Decimal rendering of an integer (C `%d`). -/
def decBytes (n : Int) : ByteArray := (toString n).toUTF8

/-- Lossy rendering for debugging output only (never for editor data). -/
def dbgStr (b : ByteArray) : String :=
  String.ofList (b.toList.map fun c => Char.ofNat c.toNat)

end Vi
