/-
`CODE.Vi.Core.Bytes` — pure byte-buffer operations with proofs
(`PROOF.ViProofs.Lemmas.Bytes`).

* `overlayCStr` — the store of a C string into a memory image
  (`memcpy(img, s, |s|); img[|s|] = 0`).  The stores into `linebuf` made with
  `LineBuf.set/modify/swap` (`Vi.G.Ex`) go through it to keep the raw image
  `linebuf.mem`; `pragged` (`ExCmdsub.linebufSetMem`) replaces the image itself.
* `cutOut` — `CP(linebuf + dst, linebuf + src)` of the visual operators
  (`ExVops.lbCP`): keep the first `dst` bytes, then the bytes `src ..< e`.
-/
import CODE.Vi.CStr

namespace Vi

/-- Append NUL bytes until the buffer holds at least `n` bytes (the
never-written, zero-initialised memory of a C allocation). -/
def padZero (img : ByteArray) (n : Nat) : ByteArray :=
  if img.size < n then padZero (img.push 0) n else img
termination_by n - img.size
decreasing_by simp [ByteArray.size_push]; omega

/-- `memcpy(img, s, |s|); img[|s|] = 0` on a memory image (grown with NULs
when it is shorter than `|s| + 1`). -/
def overlayCStr (img s : ByteArray) : ByteArray :=
  let img := padZero img (s.size + 1)
  (s.copySlice 0 img 0 s.size).set! s.size 0

/-- The C string `b[0 ..< dst]` followed by `b[src ..< e]` (a `memmove` of a
string tail down to `dst`). -/
@[inline] def cutOut (b : ByteArray) (dst src e : Nat) : ByteArray :=
  b.extract 0 dst ++ b.extract src e

/-- ex_subr.c:195 `lcat(dst, src, dstsize)` — the editor's `strlcat`, as far
as the bytes it copies are concerned: the old `dst` followed by as much of
`src` as fits into a buffer of `dstsize` bytes including a NUL.

lean-vi 1.0.6 (D-084): the NUL immediately follows the appended bytes.
The return value of the C function is unused.
[original prototype: `size_t lcat(char *, const char *, size_t)`] -/
def lcat (dst src : ByteArray) (dstsize : Nat) : ByteArray :=
  let dstlen := min (cstrlenFrom dst 0) dstsize
  let room := dstsize - dstlen
  let srclen := cstrlenFrom src 0
  dst.extract 0 dstlen ++ src.extract 0 (if srclen < room then srclen else room - 1)

/-- lean-vi 1.0.6 (D-084): apply `lcat` to a buffer image, preserving bytes
after the new terminator. Bytes beyond the image are implicitly zero.
(1.0.7: the zero padding is `padZero`, the same steps as the loop it replaces.) -/
def lcatRaw (img src : ByteArray) (dstsize : Nat) : ByteArray :=
  let dstlen := min (cstrlenFrom img 0) dstsize
  let room := dstsize - dstlen
  let srclen := min (cstrlenFrom src 0) room
  let copylen := if srclen < room then srclen else room - 1
  let r := src.copySlice 0 (padZero img (dstlen + copylen)) dstlen copylen
  let z := dstlen + copylen
  if dstsize != 0 && z < dstsize && z < r.size then r.set! z 0 else r

end Vi
