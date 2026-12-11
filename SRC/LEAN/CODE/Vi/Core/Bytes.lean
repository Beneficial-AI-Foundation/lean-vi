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

end Vi
