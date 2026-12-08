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
For every buffer `b` and offset `i`, the `cstrlenFrom b i` bytes from `i` are not NUL and the
byte behind them is NUL (reading past the end gives NUL).
-/
def string_length_is_distance_to_first_zero : Prop :=
  ∀ (b : ByteArray) (i : Nat),
    (∀ j < cstrlenFrom b i, cget b (i + j) ≠ 0) ∧ cget b (i + cstrlenFrom b i) = 0

/-- SECONDARY SPEC
For an offset `i ≤ b.size`, the C string at `i` ends inside the buffer:
`i + cstrlenFrom b i ≤ b.size`.
-/
def string_length_within_buffer : Prop :=
  ∀ (b : ByteArray) (i : Nat) (_hi : i ≤ b.size),
    i + cstrlenFrom b i ≤ b.size

end ViSpec
