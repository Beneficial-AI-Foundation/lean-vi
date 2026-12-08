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
For a field `off ..< off + n` inside `b`, reading the `n`-byte little-endian integer after
storing `v` there gives `v % 256^n`.
-/
def integer_store_then_read : Prop :=
  ∀ (b : ByteArray) (off n v : Nat) (_h : off + n ≤ b.size),
    leGet (lePut b off n v) off n = v % 256 ^ n

/-- SECONDARY SPEC
Storing an `n`-byte integer at `off` leaves every byte `j` outside `off ..< off + n`
unchanged.
-/
def integer_store_keeps_other_bytes : Prop :=
  ∀ (b : ByteArray) (off n v j : Nat) (_hj : j < off ∨ off + n ≤ j),
    cget (lePut b off n v) j = cget b j

/-- SECONDARY SPEC
Storing an integer keeps the size of the buffer.
-/
def integer_store_keeps_size : Prop :=
  ∀ (b : ByteArray) (off n v : Nat), (lePut b off n v).size = b.size

end ViSpec
