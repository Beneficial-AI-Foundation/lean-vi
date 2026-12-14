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
The editor's routine that stores a text into the memory holding the line it is working on leaves
that memory, whatever it held before and however long it was, reading as the text, then a byte of
value zero as an end marker, then at each later place what it held there before (a byte of value
zero at or past the old memory's end). If the text contains no byte of value zero, reading the
memory up to its first byte of value zero then gives exactly the text.

This is about the routine with which the editor stores a text into the memory that holds the line it
is working on. Some changes to that memory do not go through this routine. After it has run,
whatever the memory held before and however long it was, the memory reads as the text, then a zero
byte (the end marker), then at each later place what it read there before (a zero byte at every
place at or past the old memory's end). If the text contains no zero byte, reading the memory up to
its first zero byte gives exactly the text.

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
The editor's routine that cuts a piece out of a line's bytes, given where the cut begins, where kept
bytes begin again and where they end, returns exactly the bytes before the first place followed by
those from the second place up to, not including, the third (reading at or past its end gives a byte
of value zero), if the first and third places are within the bytes or at their end and the second is
not after the third. Separately, and not about the editor, a stretch of memory split at a place
within it or at its end and joined again is unchanged.

This is about the editor's routine that cuts a piece out of a line's bytes, given three places:
where the cut begins, where kept bytes begin again, and where they end. Whether the editor's places
meet the conditions below is not shown. If the first and third places are within the bytes or at
their end, and the second is not after the third, the result is exactly the bytes before the first
place, then those from the second place up to the third, not included. Separately, not about the
editor: a stretch of memory split at a place within it or at its end and joined again is unchanged.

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
