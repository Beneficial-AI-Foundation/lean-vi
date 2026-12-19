import CODE.Vi.CStr
import CODE.Vi.Core.Fixes

/-!
# Models used to state the specs of the group "Fixes of inherited bugs"

The editor's commands run in its IO monad, about which nothing is proved. For two fixes the
specs are stated over a small model of the command instead. Each model calls the editor's own
pure routines (`Vi.vzopVisual`, `Vi.pageFwdRefused`, `Vi.pageBackRefused`, `Vi.partReadStep`,
`Vi.partialWriteRefused`) for every decision; the steps between those calls are read in the
code (`CODE/Vi/ExVmain.lean`, `CODE/Vi/ExIo.lean`). No program runs these definitions.
-/

namespace ViSpec

/-! ### Paging in visual mode (decision D-077, lean-vi 1.0.3) -/

/-- The current line `dot`, and the line whose text the editor's line buffer holds. They are
the same after every command that ends normally: the editor edits a line in the line buffer and
stores the buffer back into the current line. -/
structure LineHeld where
  dot : Int
  held : Int
deriving DecidableEq, Repr

/-- Ctrl-F in visual mode with more than 2 lines on the screen (`vmPageFwd`,
ex_vmain.c:500-509), from the point where the line buffer has been stored (`vsave`), for a
target line `addr` and the flag `negative` that the target went below line 0. `refused` is the
test made before the move: `Vi.pageFwdRefused` since 1.0.3, `addr > dol` in the original.
If the test refuses, or the target is negative, nothing moves. Otherwise the current line
becomes `addr`, the row and the count of screen lines become 0, and `vzop` decides with
`Vi.vzopVisual`. Where it decides to beep, it returns and the line buffer still holds the old
line. Where it jumps, `vjumpto` makes some line `landing` current and loads its text. -/
def pageFwdModel (refused : Int → Int → Bool → Bool) (s : LineHeld) (addr : Int)
    (negative : Bool) (zero one dol : Int) (tildeRow : Bool) (landing : Int) : LineHeld :=
  if refused addr dol true || negative then s
  else
    match Vi.vzopVisual false 0 ('+'.toNat) addr 0 0 zero one dol tildeRow with
    | none => { s with dot := addr }
    | some _ => ⟨landing, landing⟩

/-- The retries of Ctrl-B in visual mode (`vmPageBackLoop`, ex_vmain.c:522-530). Each round
gets the screen row of the current line that `vzop` will see (0 in the first round, set before
the loop) and the line `landing` that its jump makes current. `refused` is the test made before
the move: `Vi.pageBackRefused` since 1.0.3; the original made none. If the test refuses, the
loop ends without a move. Otherwise the current line becomes `addr` and `vzop` decides with
`Vi.vzopVisual`; where it beeps, the loop ends with the old line in the line buffer. After a
jump the loop goes on with `addr - 1` while the jump landed on the line where Ctrl-B started
(`odot`) and `addr - 1` is after line 0. -/
def pageBackModel (refused : Int → Int → Int → Bool → Bool) (s : LineHeld)
    (addr odot zero one dol : Int) (tildeRow : Bool) : List (Int × Int) → LineHeld
  | [] => s
  | (row, landing) :: rest =>
    if refused addr one row true then s
    else
      match Vi.vzopVisual false 0 ('^'.toNat) addr 0 row zero one dol tildeRow with
      | none => { s with dot := addr }
      | some _ =>
        if landing == odot && addr - 1 > zero then
          pageBackModel refused ⟨landing, landing⟩ (addr - 1) odot zero one dol tildeRow rest
        else ⟨landing, landing⟩

/-! ### Writing over a file that was read only in part (decision D-083, lean-vi 1.0.6) -/

/-- How one read of a file into the buffer (`rop` with `c = 'e'`: start-up, `:e`, `:n` and
the like) ended: the file could not be opened (or was refused before its lines were read), its
read stopped with an error after it was opened, or it was read to the end. `id` is the file's
device and inode number. -/
inductive EditOutcome
  | notOpened
  | stopped (id : Nat × Nat)
  | whole (id : Nat × Nat)

/-- The steps `rop` takes on the cell `partread` for each outcome (ExIo.lean, read in the
code): clear it at the start, record the file once it is open, and clear it again once all its
lines are read. A read that stops with an error leaves the loop of `rop2` by an exception, so
the last step is skipped. -/
def editEvents : EditOutcome → List Vi.PartReadEvent
  | .notOpened => [.editStart]
  | .stopped id => [.editStart, .opened id]
  | .whole id => [.editStart, .opened id, .finished]

/-- The file of which the buffer holds only a part: the file of the last read, if that read
stopped after the file was opened; none if there was no read, or the last read did not open its
file or read it to the end. Commands other than these reads do not change it. -/
def incompleteFile (edits : List EditOutcome) : Option (Nat × Nat) :=
  match edits.getLast? with
  | some (.stopped id) => some id
  | _ => none

/-! ### Recovering long lines (bug 4) -/

/-- The bytes the recovery program reads for a line at address `tl`, block after block:
`fuel` blocks in all, from the line's offset in its block to the block's end in the first block
and from offset 0 in each following one, with block numbers and offsets computed as the
scratch file's addresses are (`(addr >>> 10) &&& 0o77777` and `addr &&& 0o1776`). A byte past
the end of a short block counts as 0 (`cget`). -/
def recoveryBytes (blockAt : Nat → ByteArray) (tl fuel : Nat) : List UInt8 :=
  (List.range fuel).flatMap fun k =>
    let addr := if k = 0 then tl else (tl / 1024 + k) * 1024
    let buf := blockAt ((addr >>> 10) &&& 0o77777)
    let off := addr &&& 0o1776
    (List.range (2048 - off)).map fun j => Vi.cget buf (off + j)

end ViSpec
