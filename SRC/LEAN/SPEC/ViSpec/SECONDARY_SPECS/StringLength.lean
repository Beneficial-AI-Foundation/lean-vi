import CODE.Vi.CStr
/-!
# String length

The length routine (`cstrlenFrom`) gives, for a piece of text in a buffer (a C string), the
distance from its start to the first zero byte (NUL), where the end of the buffer counts as a
zero byte.  A piece of text that starts inside the buffer or at its end does not run past the
end of the buffer.
-/
namespace ViSpec
open Vi

/-- SECONDARY SPEC
This is about `cstrlenFrom`, the routine with which the editor measures a text ended by a zero byte.
It is not about how the editor uses the count. Started at any place of a stretch of memory, it
counts the bytes up to the first zero byte, or up to the memory's end if none comes first: none of
the counted bytes is zero, and right behind them is a zero byte or the memory's end. Started at the
end or beyond, it counts none.

For every buffer `b` and offset `i`, the `cstrlenFrom b i` bytes from `i` are not NUL and the
byte behind them is NUL (reading past the end gives NUL).
-/
def string_length_is_distance_to_first_zero : Prop :=
  ∀ (b : ByteArray) (i : Nat),
    (∀ j < cstrlenFrom b i, cget b (i + j) ≠ 0) ∧ cget b (i + cstrlenFrom b i) = 0

/-- SECONDARY SPEC
This is about `cstrlenFrom`, the routine with which the editor counts the bytes of a text up to the
first zero byte. It is not about other routines that read memory. Started at a place inside a
stretch of memory or at its end, it never counts past the memory's end: the starting place plus the
count is at most the memory's length.

For an offset `i ≤ b.size`, the C string at `i` ends inside the buffer:
`i + cstrlenFrom b i ≤ b.size`.
-/
def string_length_within_buffer : Prop :=
  ∀ (b : ByteArray) (i : Nat) (_hi : i ≤ b.size),
    i + cstrlenFrom b i ≤ b.size

end ViSpec
