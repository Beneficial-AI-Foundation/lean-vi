import CODE.Vi.CStr
import CODE.Vi.Core.Bytes
/-!
# Text buffers

The editor works on the current line in a buffer of bytes (a stretch of memory; not one of vi's
named buffers), in which a piece of text ends with a zero byte.  The specs of this group describe
two small routines of the editor (storing a piece of text into a buffer, and cutting a stretch
out of a buffer) and one general fact about runs of bytes (splitting a run in two and joining the
pieces gives the run back), which is not about a routine of the editor.
-/
namespace ViSpec
open Vi

/-- PRIMARY SPEC
The editor keeps the bytes of the line it is working on in a buffer (a stretch of memory; not one of
vi's named buffers), with a zero byte marking the end of the text. After the editor's routine for
storing a piece of text into this buffer has run, the buffer holds the bytes of the text at the
front, then one zero byte as the end marker, and behind that its old contents unchanged (a position
past the end of a buffer counts as a zero byte); and reading the text back, up to the first zero
byte, gives exactly the text that was stored, provided the text itself contains no zero byte.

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
The editor's routine for cutting a stretch out of the bytes of the current line is given a buffer (a
stretch of memory; not one of vi's named buffers) and three positions: where the cut begins, where
the text to keep begins again, and where that text ends. Its result holds the bytes in front of the
first position, directly behind them the bytes from the second position up to, but not including,
the third, and nothing after that; it is exactly as long as these two parts together. This holds
when the first and third positions lie in the buffer or at its end and the second is not after the
third. Separately, as a general fact about runs of bytes and not about a routine of the editor:
splitting a run at any position in it, or at its end, and joining the two pieces again gives exactly
the original run.

The statement is the conjunction of 3 parts, in this order:

1. For `d ≤ b.size` and `src ≤ e ≤ b.size`, byte `j` of `cutOut b d src e` is byte `j` of `b` for `j
   < d`, byte `src + (j - d)` of `b` for `d ≤ j < d + (e - src)`, and NUL behind that.
2. For `d ≤ b.size` and `src ≤ e ≤ b.size`, `cutOut b d src e` has `d + (e - src)` bytes.
3. For `i ≤ b.size`, the bytes of `b` before `i` followed by the bytes from `i` on are `b`.
-/
def cut_and_split_keep_text : Prop :=
  (∀ (b : ByteArray) {d src e : Nat} (_hd : d ≤ b.size) (_hs : src ≤ e) (_he : e ≤ b.size)
     (j : Nat),
     cget (cutOut b d src e) j =
       if j < d then cget b j else if j < d + (e - src) then cget b (src + (j - d)) else 0) ∧
  (∀ (b : ByteArray) {d src e : Nat} (_hd : d ≤ b.size) (_hs : src ≤ e) (_he : e ≤ b.size),
     (cutOut b d src e).size = d + (e - src)) ∧
  (∀ (b : ByteArray) {i : Nat} (_hi : i ≤ b.size),
     b.extract 0 i ++ b.extract i b.size = b)

end ViSpec
