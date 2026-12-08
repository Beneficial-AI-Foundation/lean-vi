import CODE.Vi.Core.TempFile

/-! # The scratch file and the recovery header, as the specs describe them
`BUFSIZ`, `INCRMT`, `fileOff` and `Header.decode` are used only to state specs: no program runs
them (the programs read single header fields with `timeOf`, `uidOf`, ...).  Moved verbatim from
`CODE/Vi/Core/TempFile.lean`.
-/

namespace Vi.TempFile

/-- ex.h:238 `BUFSIZ` (`LINE_MAX`): bytes per temp-file block. -/
def BUFSIZ : Nat := 2048
/-- ex_temp.h:122 `INCRMT`. -/
def INCRMT : Nat := 0o2000

/-- The file offset of the first byte of the text of line address `p`
(block `lineBlock p` lies at `lineBlock p * BUFSIZ`).  Specification only:
the engine seeks to `lineBlock p * BUFSIZ` and indexes the block with
`lineOff p`. -/
def fileOff (p : Nat) : Nat := lineBlock p * BUFSIZ + lineOff p

end Vi.TempFile

namespace Vi
namespace Header
open TempFile

/-- Interpret a raw header image (`read(tfile, &H, sizeof H)`; missing
bytes read as 0).  The fields are those the helpers read. -/
def decode (b : ByteArray) : Header :=
  { Time := timeOf b
    Uid := uidOf b
    Flines := flinesOf b
    Savedfile := savedfileOf b
    Blocks := (Array.range LBLKS).map (blockOf b) }

end Header
end Vi
