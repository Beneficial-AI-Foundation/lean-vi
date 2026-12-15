import CODE.Vi.Core.TempFile
/-!
# Recovery header layout

The length of the information block (the header) that the editor's routine builds for the start
of its scratch file.  The proof that the file's name is read back from the block
(`recovery_header_file_name_read_back`) uses it.
-/
namespace ViSpec
open Vi Vi.TempFile Vi.Header

/-- SECONDARY SPEC
This is about one routine of the editor: the one that builds the information block at the start of
its scratch file. It says only how long the result is, not that everything put in fits or can be
read back, and nothing about the file on disk. Whatever is put in, the routine builds exactly 2,072
bytes, more than one block (2,048 bytes). Read in the code, not proved: a file name longer than 256
bytes is cut off at 256 bytes.

For every header `h`, `(encode h).size = SIZE` (2072, `sizeof (struct header)`).
-/
def recovery_header_size : Prop :=
  ∀ (h : Header), (encode h).size = SIZE

end ViSpec
