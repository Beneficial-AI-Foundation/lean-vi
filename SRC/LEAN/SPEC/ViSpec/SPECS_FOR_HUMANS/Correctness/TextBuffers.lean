import CODE.Vi.CStr
import CODE.Vi.Core.Bytes
/-!
# Text buffers

The editor works on the current line in a buffer of bytes (a stretch of memory; not one of vi's
named buffers), in which a piece of text ends with a zero byte.  The specs of this group describe
two small routines of the editor: storing a piece of text into a buffer, and cutting a stretch
out of a buffer.
-/
namespace ViSpec
open Vi

/-- PRIMARY SPEC
When the editor's store routine puts text into the memory that holds the current line, that memory
reads as the text followed by a zero byte, whatever it held before; every later position reads as
before, which is zero past the old end. If the text contains no zero byte, reading up to the first
zero gives exactly that text. Other ways of changing that memory are not covered.

After the editor's routine stores a text in the memory that holds the line it is working on, that
memory reads as the text followed by a byte of value zero as an end marker, whatever it held before
and however long it was. Every later place reads as it did before, which is a byte of value zero at
or past the end of the old memory. If the text contains no byte of value zero, reading the memory up
to its first byte of value zero gives exactly the text.

Not covered: changes to that memory that do not go through this routine; there are some (read in the
code).

The statement is the conjunction of 2 parts, in this order:

1. For a string `s` without NUL bytes, the C string of the image `overlayCStr img s` (`s` stored
   into the buffer `img`) is `s`.
2. Byte `j` of `overlayCStr img s` is byte `j` of `s` for `j < s.size`, NUL at `j = s.size`, and
   byte `j` of the old buffer `img` behind that.
-/
def stored_text_reads_back : Prop :=
  (∀ (img s : ByteArray) (_h : ∀ i (hi : i < s.size), s[i] ≠ 0),
     cstr (overlayCStr img s) = s) ∧
  (∀ (img s : ByteArray) (j : Nat),
     cget (overlayCStr img s) j =
       if j < s.size then cget s j else if j = s.size then 0 else cget img j)

/-- PRIMARY SPEC
The cut routine, given three positions in its input, joins the bytes before the first to the bytes
from the second up to but excluding the third. The first and third may be anywhere through the end
of the input, and the second must not exceed the third. The result has exactly the combined length
and reads as zero at or beyond its end.

The editor's routine that cuts a piece out of a line's bytes is given three places: where the cut
begins, where the bytes to keep begin again, and where those end. It returns exactly the bytes
before the first place, followed by those from the second place up to, but not including, the third;
reading at or past the end of the result gives a byte of value zero. This holds if the first and
third places are within the line's bytes or at their end, and the second is not after the third.

Not covered: whether the places the editor gives the routine meet these conditions.

The statement is the conjunction of 2 parts, in this order:

1. For `d ≤ b.size` and `src ≤ e ≤ b.size`, byte `j` of `cutOut b d src e` is byte `j` of `b` for `j
   < d`, byte `src + (j - d)` of `b` for `d ≤ j < d + (e - src)`, and NUL behind that.
2. For `d ≤ b.size` and `src ≤ e ≤ b.size`, `cutOut b d src e` has `d + (e - src)` bytes.
-/
def cut_and_split_keep_text : Prop :=
  (∀ (b : ByteArray) {d src e : Nat} (_hd : d ≤ b.size) (_hs : src ≤ e) (_he : e ≤ b.size)
     (j : Nat),
     cget (cutOut b d src e) j =
       if j < d then cget b j else if j < d + (e - src) then cget b (src + (j - d)) else 0) ∧
  (∀ (b : ByteArray) {d src e : Nat} (_hd : d ≤ b.size) (_hs : src ≤ e) (_he : e ≤ b.size),
     (cutOut b d src e).size = d + (e - src))

end ViSpec
