import CODE.Vi.Core.Bytes
import CODE.Vi.Core.Fixes

/-!
# The original's routines, as lean-vi copied them before a fix

lean-vi first copied the original editor step by step, faults included. Where a later release
changed a routine to fix a bug inherited from the original, the copy as it was before the fix is
kept here, so that the specs can compare the fixed routine with it. These definitions are not
used by the editor. That each one does what the original's C code does is read in the code and
tested (the recorded tests of the release that still had it), not proved.
-/

namespace ViSpec
open Vi

/-- `lcat` of the original (ex_subr.c:195) on a buffer image, as lean-vi 1.0.5 ran it
(`Vi.lcatRaw` before decision D-084): after copying `copylen` bytes of `src` behind the
`dstlen` bytes of text already in the buffer, the original puts the zero byte at offset
`2 * dstlen + copylen` instead of `dstlen + copylen`. The bytes between are whatever the buffer
held before. -/
def lcatRawOriginal (img src : ByteArray) (dstsize : Nat) : ByteArray :=
  let dstlen := min (cstrlenFrom img 0) dstsize
  let room := dstsize - dstlen
  let srclen := min (cstrlenFrom src 0) room
  let copylen := if srclen < room then srclen else room - 1
  let r := src.copySlice 0 (padZero img (dstlen + copylen)) dstlen copylen
  let z := dstlen + dstlen + copylen
  if dstsize != 0 && z < dstsize && z < r.size then r.set! z 0 else r

/-- The redraw decision of `vmFixup` (ex_vmain.c:1069-1182) as lean-vi 1.0.5 made it: the
same as `Vi.fixupRedraw` without the test added by decision D-082 (the window's first line
`dot - i` before the start of the line table). -/
def fixupRedrawOriginal (vcline dot addr zero vcnt : Int) (visual dotMoved : Bool) : Int × Bool :=
  let _ := zero
  let i := vcline + (dot - addr)
  (i, i < 0 || (vcnt >= 0 && i >= vcnt) || (vcnt < 0 && i >= -vcnt) || (!visual && dotMoved))

/-- One line of `regbuf` (ex_temp.c:752) as lean-vi 1.0.5 ran it: the text of the line,
then a newline, with no check of the newline (before decision D-082). -/
def regbufStepOriginal (buflen : Nat) (p lb : ByteArray) : Except Unit ByteArray :=
  let n := cstrlenFrom lb 0
  if n > 0 && p.size + n > buflen then .error () else .ok ((p ++ lb.extract 0 n).push 10)

end ViSpec
