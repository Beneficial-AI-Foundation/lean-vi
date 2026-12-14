import CODE.Vi.Core.TempFile
import SPEC.ViSpec.Definitions.TempFileModel
/-!
# Integer codec

How a whole number is kept in a field of `n` bytes of a buffer, lowest byte first
(little-endian).  Storing a number and reading the field back gives the number cut to what fits
in `n` bytes (the number modulo `256^n`), provided the field lies inside the buffer.  Wherever
the field is, storing keeps the length of the buffer and every byte outside the field.
-/
namespace ViSpec
open Vi Vi.TempFile

/-- SECONDARY SPEC
This is about two routines of the recovery programs: one, used by `exrecover`, stores a whole number
in a field of a given number of bytes of a stretch of memory; the other, used by both, reads such a
field. It covers only a field inside the memory (it may end at the memory's end). Reading the field
after the store gives the number moved into the range from 0 to 256 to the power of the field's
length, minus 1, by subtracting a multiple of that power; for a field of 4 bytes, 4,294,967,296
comes back as 0.

For a field `off ..< off + n` inside `b`, reading the `n`-byte little-endian integer after
storing `v` there gives `v % 256^n`.
-/
def integer_store_then_read : Prop :=
  ∀ (b : ByteArray) (off n v : Nat) (_h : off + n ≤ b.size),
    leGet (lePut b off n v) off n = v % 256 ^ n

/-- SECONDARY SPEC
This is about the routine with which the recovery program `exrecover` stores a whole number in a
field of a stretch of memory, a given number of bytes from a given place. It is not about what the
field then holds (see `integer_store_then_read`). Wherever the field lies, even past the memory's
end, every place outside it reads the same after the store as before (a place past the memory's end
reads as a zero byte).

Storing an `n`-byte integer at `off` leaves every byte `j` outside `off ..< off + n`
unchanged.
-/
def integer_store_keeps_other_bytes : Prop :=
  ∀ (b : ByteArray) (off n v j : Nat) (_hj : j < off ∨ off + n ≤ j),
    cget (lePut b off n v) j = cget b j

/-- SECONDARY SPEC
This is about the routine with which the recovery program `exrecover` stores a whole number in a
field of a stretch of memory, a given number of bytes from a given place. It is not about what the
field then holds (see `integer_store_then_read`). Wherever the field lies, even past the memory's
end, the memory's length stays as it was: bytes that would lie past the end are left out.

Storing an integer keeps the size of the buffer.
-/
def integer_store_keeps_size : Prop :=
  ∀ (b : ByteArray) (off n v : Nat), (lePut b off n v).size = b.size

end ViSpec
