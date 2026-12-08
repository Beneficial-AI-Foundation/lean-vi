/-
`CODE.Vi.Core.TempFile` — the pure part of the temp-file / preserve-file format
(`ex_temp.h`, `ex_temp.c`, `expreserve.c`, `exrecover.c`; format description:
`docs/notes/recovery-format.md`).

What the production code calls here (the rest states or proves facts):

* line-address arithmetic (`lineBlock`, `lineOff`, `blockStart`,
  `tlineNext`, `alignBlock`): `getblock`, `getline`, `putline`, `synctmp` of
  `Vi.ExTemp`;
* the little-endian integer codec (`leGet`, `lePut`, `sext`) and the header
  field accessors (`Header.timeOf` …): the helpers `Vi.Exrecover` and
  `Vi.Expreserve`, which keep the header as its raw 2072-byte image;
* `Header.encode`: the header image `synctmp` writes;
* `ptrBytes`: plain-list model; only the unit test runs it (`synctmp` writes with `LineTab.ptrBytes`);
* `scanNul`, `scanEol`: the NUL / end-of-line scans of `getline`, `putline`
  and `YANKline`.

The functions are written with structural or well-founded recursion (no
`while`), so that their laws can be proved (`PROOF.ViProofs.Lemmas.TempFile`).  They
compute exactly what the loops they replace computed.
-/
import CODE.Vi.CStr

set_option linter.deprecated false

namespace Vi.TempFile

/-! ### Constants of the frozen build (ex.h, ex_tune.h, ex_temp.h) -/

-- (BUFSIZ: SPEC/ViSpec/Definitions/TempFileModel.lean)
--
/-- ex_temp.h:129 `OFFBTS`. -/
def OFFBTS : Nat := 10
/-- ex_temp.h:130 `OFFMSK`. -/
def OFFMSK : Nat := 0o1777
/-- ex_temp.h:119 `BLKMSK`. -/
def BLKMSK : Nat := 0o77777
/-- ex_temp.h:123 `LBTMSK`. -/
def LBTMSK : Nat := 0o1776
-- (INCRMT: SPEC/ViSpec/Definitions/TempFileModel.lean)
--
/-- ex_temp.h:127 `NMBLKS`. -/
def NMBLKS : Nat := 0o77770
/-- ex_temp.h:121 `BNDRY`. -/
def BNDRY : Nat := 2
/-- ex_temp.h:131 `SHFT`. -/
def SHFT : Nat := 0
/-- ex_temp.h:132 `TLNMSK`. -/
def TLNMSK : Nat := 0o17777777776
/-- ex_tune.h:118 `FNSIZE`. -/
def FNSIZE : Nat := 256
/-- ex_tune.h:152 `LBLKS`. -/
def LBLKS : Nat := 900

/-! ### Line addresses (`line` values) -/

/-- `(atl >> OFFBTS) & BLKMSK` — the block number of a line address
(ex_temp.c:249 `getblock`, exrecover.c:839). -/
@[inline] def lineBlock (p : Nat) : Nat := (p >>> OFFBTS) &&& BLKMSK

/-- `(atl << SHFT) & LBTMSK` — the byte offset of a line address inside its
block (ex_temp.c:250); the global-mark bit 0 is dropped. -/
@[inline] def lineOff (p : Nat) : Nat := (p <<< SHFT) &&& LBTMSK

/-- `tl &= ~OFFMSK` — the address of offset 0 of the block of `p`
(ex_temp.c:205, 224). -/
@[inline] def blockStart (p : Nat) : Nat := p - p % (OFFMSK + 1)

/-- `tline += (((lp - linebuf) + BNDRY - 1) >> SHFT) & TLNMSK` — the
allocation pointer after storing a line of `len` bytes (its NUL makes
`lp - linebuf = len + 1`; ex_temp.c:238). -/
@[inline] def tlineNext (tl len : Nat) : Nat :=
  tl + ((((len + 1) + BNDRY - 1) >>> SHFT) &&& TLNMSK)

/-- `tline = (tline + OFFMSK) & ~OFFMSK` — the next block boundary, where
`synctmp` places a new pointer block (ex_temp.c:381). -/
@[inline] def alignBlock (tl : Nat) : Nat :=
  (tl + OFFMSK) - (tl + OFFMSK) % (OFFMSK + 1)

-- (fileOff: SPEC/ViSpec/Definitions/TempFileModel.lean)
--
--
--
--

/-! ### Scans of the text routines -/

/-- First index in `[i, lim)` holding a NUL byte (`cget`), else `lim` (or
`i` when `lim ≤ i`).  The scan of `getline` (ex_temp.c:200-211) inside one
block. -/
def scanNul (b : ByteArray) (i lim : Nat) : Nat :=
  if i < lim then
    if cget b i != 0 then scanNul b (i + 1) lim else i
  else i
termination_by lim - i

/-- First index `≥ i` whose byte is NUL or a newline (bytes at and past the
end read as NUL), the scan of `putline`/`YANKline` (ex_temp.c:229, 718). -/
def scanEolFrom (b : ByteArray) (i : Nat) : Nat :=
  if h : i < b.size then
    if b[i] != 0 && b[i] != 10 then scanEolFrom b (i + 1) else i
  else i
termination_by b.size - i

/-- `scanEolFrom b 0`. -/
@[inline] def scanEol (b : ByteArray) : Nat := scanEolFrom b 0

/-! ### Little-endian integers -/

/-- Unsigned little-endian integer of `n` bytes at `off` (bytes past the end
read as 0, `cget`). -/
def leGet (b : ByteArray) (off : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (cget b off).toNat + 256 * leGet b (off + 1) n

/-- Two's-complement interpretation of a `bits`-wide value. -/
def sext (bits : Nat) (v : Nat) : Int :=
  if v ≥ 2 ^ (bits - 1) then (v : Int) - ((2 ^ bits : Nat) : Int) else (v : Int)

/-- The `n` low-order bytes of `x`, little endian. -/
def leBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, x => UInt8.ofNat (x % 256) :: leBytes n (x / 256)

/-- The `n` low-order bytes of the two's complement representation of `v`. -/
@[inline] def leBytesI (n : Nat) (v : Int) : List UInt8 :=
  leBytes n (v % ((256 ^ n : Nat) : Int)).toNat

/-- Store the low `n` bytes of `v` little-endian at `off` (`set!`: bytes
past the end are not stored). -/
def lePut (b : ByteArray) (off : Nat) : Nat → Nat → ByteArray
  | 0, _ => b
  | n + 1, v => lePut (b.set! off (UInt8.ofNat (v % 256))) (off + 1) n (v / 256)

/-! ### Pointer blocks -/

/-- `out` followed by `leBytes n x` (compiled code of `ptrBytes` and
`Header.encode`: no intermediate list). -/
def pushLE (out : ByteArray) : Nat → Nat → ByteArray
  | 0, _ => out
  | n + 1, x => pushLE (out.push (UInt8.ofNat (x % 256))) n (x / 256)

/-- Compiled code of `ptrBytes` (through the proved `@[csimp]` equation
`ptrBytes_eq_impl`): the same bytes, appended to one buffer.  The
list-building definition allocated a cons cell per byte and a list per entry
on every temp-file sync (measured: 40% of the CPU time of 10,000 `s`/`u`
cycles on a 22,000-line buffer). -/
def ptrBytesImpl (ft : Array Nat) (a n : Nat) : ByteArray :=
  go (ByteArray.emptyWithCapacity (4 * n)) a (a + n)
where
  go (out : ByteArray) (i stop : Nat) : ByteArray :=
    if i < stop then go (pushLE out 4 (ft.getD i 0)) (i + 1) stop else out
  termination_by stop - i

/-- The `n` line-table entries from index `a` as `write` sees them
(`sizeof (line)` = 4 bytes each, little endian; ex_temp.c:393). -/
def ptrBytes (ft : Array Nat) (a n : Nat) : ByteArray :=
  ⟨((List.range' a n).flatMap fun i => leBytes 4 (ft.getD i 0)).toArray⟩

theorem pushLE_toList (out : ByteArray) (n x : Nat) :
    (pushLE out n x).data.toList = out.data.toList ++ leBytes n x := by
  induction n generalizing out x with
  | zero => simp [pushLE, leBytes]
  | succ n ih => simp [pushLE, leBytes, ih, ByteArray.data_push]

theorem ptrBytesImpl_go_toList (ft : Array Nat) (out : ByteArray) (i stop : Nat) :
    (ptrBytesImpl.go ft out i stop).data.toList =
      out.data.toList ++ (List.range' i (stop - i)).flatMap fun j => leBytes 4 (ft.getD j 0) := by
  induction out, i using ptrBytesImpl.go.induct ft stop with
  | case1 out i h ih =>
    rw [ptrBytesImpl.go, if_pos h, ih, pushLE_toList,
      show stop - i = (stop - (i + 1)) + 1 by omega, List.range'_succ, List.flatMap_cons,
      List.append_assoc]
  | case2 out i h =>
    rw [ptrBytesImpl.go, if_neg h, show stop - i = 0 by omega]
    simp

/-- The compiled code of `ptrBytes` is justified by this equation. -/
@[csimp] theorem ptrBytes_eq_impl : @ptrBytes = @ptrBytesImpl := by
  funext ft a n
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [ptrBytesImpl, ptrBytesImpl_go_toList, show a + n - a = n by omega]
  have : (ByteArray.emptyWithCapacity (4 * n)).data = #[] := rfl
  simp [ptrBytes, this]

/-- `*ip` — entry `i` of a line table held as its byte image (exrecover.c,
the table read from the pointer blocks): bits of a C `int`. -/
@[inline] def ptrAt (tbl : ByteArray) (i : Nat) : Nat := leGet tbl (4 * i) 4

end Vi.TempFile

namespace Vi

open TempFile in
/-- ex_temp.h:181 `struct header` — the descriptor block which resides in
the first block(s) of the temporary file and is the guiding light for crash
recovery (the definition also appears in expreserve.c:203).

Binary layout of this build (x86-64, verified with an `offsetof` probe; all
integers little endian, no padding):

| field | C type | offset | size |
| --- | --- | --- | --- |
| `Time` | `time_t` (signed 64 bit) | 0 | 8 |
| `Uid` | `uid_t` (unsigned 32 bit) | 8 | 4 |
| `Flines` | `bbloc` = `int` (signed 32 bit) | 12 | 4 |
| `Savedfile` | `char[FNSIZE]` (256) | 16 | 256 |
| `Blocks` | `bloc[LBLKS]` = `short[900]` (signed 16 bit) | 272 | 1800 |

`sizeof (struct header)` = 2072, i.e. more than one `BUFSIZ` block: the
header occupies the first `HBLKS` = 2 blocks. -/
structure Header where
  /-- Time temp file last updated -/
  Time : Int := 0
  /-- owner of the temp file -/
  Uid : Int := 0
  /-- Number of lines in file -/
  Flines : Int := 0
  /-- The current file name (C string, without the NUL) -/
  Savedfile : ByteArray := ByteArray.empty
  /-- Blocks where line pointers stashed (`LBLKS` entries) -/
  Blocks : Array Int := Array.replicate 900 0
  deriving Inhabited

namespace Header

open TempFile

/-- `sizeof (struct header)`. -/
def SIZE : Nat := 2072

/-- The bytes of `encode`. -/
def encodeList (h : Header) : List UInt8 :=
  leBytesI 8 h.Time ++ leBytesI 4 h.Uid ++ leBytesI 4 h.Flines ++
  (List.range FNSIZE).map (cget h.Savedfile) ++
  (List.range LBLKS).flatMap (fun i => leBytesI 2 (h.Blocks.getD i 0))

/-- `out` followed by `leBytesI n v`. -/
@[inline] def pushLEI (out : ByteArray) (n : Nat) (v : Int) : ByteArray :=
  pushLE out n (v % ((256 ^ n : Nat) : Int)).toNat

/-- `out` followed by the bytes `cget s i` for `i ∈ [i, stop)`. -/
def pushSaved (s out : ByteArray) (i stop : Nat) : ByteArray :=
  if i < stop then pushSaved s (out.push (cget s i)) (i + 1) stop else out
termination_by stop - i

/-- `out` followed by `leBytesI 2 (bl.getD i 0)` for `i ∈ [i, stop)`. -/
def pushBlocks (bl : Array Int) (out : ByteArray) (i stop : Nat) : ByteArray :=
  if i < stop then pushBlocks bl (pushLEI out 2 (bl.getD i 0)) (i + 1) stop else out
termination_by stop - i

/-- Compiled code of `encode` (through the proved `@[csimp]` equation
`encode_eq_impl`): `encodeList` appended to one buffer instead of built as a
list. -/
def encodeImpl (h : Header) : ByteArray :=
  let out := ByteArray.emptyWithCapacity SIZE
  let out := pushLEI out 8 h.Time
  let out := pushLEI out 4 h.Uid
  let out := pushLEI out 4 h.Flines
  let out := pushSaved h.Savedfile out 0 FNSIZE
  pushBlocks h.Blocks out 0 LBLKS

/-- The `SIZE`-byte image `write(tfile, &H, sizeof H)` produces
(ex_temp.c:402).  `Savedfile` is NUL padded / cut to `FNSIZE` bytes (the
editor passes the raw 256-byte image of the field, `savedfile_image`), and
`Blocks` is padded/truncated to `LBLKS` entries. -/
def encode (h : Header) : ByteArray := ⟨(encodeList h).toArray⟩

theorem pushSaved_toList (s out : ByteArray) (i stop : Nat) :
    (pushSaved s out i stop).data.toList =
      out.data.toList ++ (List.range' i (stop - i)).map (cget s) := by
  induction out, i using pushSaved.induct s stop with
  | case1 out i h ih =>
    rw [pushSaved, if_pos h, ih, show stop - i = (stop - (i + 1)) + 1 by omega, List.range'_succ]
    simp [ByteArray.data_push]
  | case2 out i h =>
    rw [pushSaved, if_neg h, show stop - i = 0 by omega]
    simp

theorem pushBlocks_toList (bl : Array Int) (out : ByteArray) (i stop : Nat) :
    (pushBlocks bl out i stop).data.toList =
      out.data.toList ++ (List.range' i (stop - i)).flatMap (fun j => leBytesI 2 (bl.getD j 0)) := by
  induction out, i using pushBlocks.induct bl stop with
  | case1 out i h ih =>
    rw [pushBlocks, if_pos h, ih, pushLEI, pushLE_toList,
      show stop - i = (stop - (i + 1)) + 1 by omega, List.range'_succ, List.flatMap_cons,
      List.append_assoc]
    rfl
  | case2 out i h =>
    rw [pushBlocks, if_neg h, show stop - i = 0 by omega]
    simp

/-- The compiled code of `encode` is justified by this equation. -/
@[csimp] theorem encode_eq_impl : @encode = @encodeImpl := by
  funext h
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp only [encodeImpl, pushBlocks_toList, pushSaved_toList, pushLEI, pushLE_toList]
  have : (ByteArray.emptyWithCapacity SIZE).data = #[] := rfl
  simp [encode, encodeList, leBytesI, List.range_eq_range', this]

/-- `H.Time` of a raw header image. -/
def timeOf (b : ByteArray) : Int := sext 64 (leGet b 0 8)
/-- `H.Uid` of a raw header image (`uid_t`, unsigned). -/
def uidOf (b : ByteArray) : Nat := leGet b 8 4
/-- `H.Flines` of a raw header image. -/
def flinesOf (b : ByteArray) : Int := sext 32 (leGet b 12 4)
/-- `H.Savedfile` of a raw header image as a C string: it starts at offset
16 and, when unterminated, runs on into `Blocks` (as it does for `strcmp` /
`%s` in the helpers). -/
def savedfileOf (b : ByteArray) : ByteArray := cstrFrom b 16
/-- The bits of `H.Blocks[i]` (`unsigned short` view). -/
def blockRawOf (b : ByteArray) (i : Nat) : Nat := leGet b (272 + 2 * i) 2
/-- `H.Blocks[i]` (`short`). -/
def blockOf (b : ByteArray) (i : Nat) : Int := sext 16 (blockRawOf b i)

-- (Header.decode: SPEC/ViSpec/Definitions/TempFileModel.lean)
--
--
--
--
--
--
--

end Header

end Vi
