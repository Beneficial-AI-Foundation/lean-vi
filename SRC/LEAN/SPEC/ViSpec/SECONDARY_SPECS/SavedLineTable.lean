import CODE.Vi.Core.LineTab
import CODE.Vi.Core.TempFile
import SPEC.ViSpec.Definitions.LineTabView
import SPEC.ViSpec.Definitions.TempFileModel
/-!
# Saved line table

The two steps from which `saved_line_table_reads_back` (Recovery file) is proved: the layout
written for the simplified list of lines reads back as the low 32 bits of the list's entries, and
the editor's own layout routine gives the same bytes as that layout.  The proof also uses that
the table's entries are those of its list view (`table_entry_read_matches_model`).
-/
namespace ViSpec
open Vi Vi.TempFile

/-- SECONDARY SPEC
This is about the simplified list of lines used in the proofs, not the editor's own table; that the
editor's compact table gives the same bytes is `table_saved_image_matches_model`. It says nothing
about the file on disk. When a run of places of the list is laid out as four-byte numbers, reading
any one of them without a sign, as the recovery program `exrecover` first does, gives the list's
entry at that place (0 where the list has ended), moved into the range 0 to 4,294,967,295 by
subtracting a multiple of 4,294,967,296 (so 4,294,967,296 becomes 0), as only four bytes are kept.

For `k < n`, entry `k` of the pointer-block image `TempFile.ptrBytes ft a n` of the list `ft` (its
entries `a ..< a + n`) reads back with `ptrAt` (the reader of `Exrecover.lineAt`) as the low 32 bits
of list entry `a + k`, 0 past the end.  `synctmp` calls `LineTab.ptrBytes`, not this function;
`table_saved_image_matches_model` says that the two give the same bytes.
-/
def line_table_image_read_back : Prop :=
  ∀ (ft : Array Nat) (a n k : Nat) (_hk : k < n),
    ptrAt (ptrBytes ft a n) k = ft.getD (a + k) 0 % 2 ^ 32

/-- SECONDARY SPEC
This is about one routine of the editor: the one that lays out a run of entries of its compact table
as bytes, which the editor then writes into its scratch file. It says nothing about that writing or
the file on disk. For every table and every run, the routine gives exactly the bytes that the layout
written for the simplified list of lines used in the proofs gives for a list holding the same
entries. It shows only that the two agree; it does not show that either is right.

For every packed table `t` and all `a n`, the pointer-block image of the packed table is the
pointer-block image of its model: `LineTab.ptrBytes t a n = TempFile.ptrBytes t.toArray a n`.
-/
def table_saved_image_matches_model : Prop :=
  ∀ (t : LineTab) (a n : Nat), LineTab.ptrBytes t a n = TempFile.ptrBytes t.toArray a n

end ViSpec
