/-
Header of `ex_tagio.c` — buffered, seekable reading of tags files for the
binary search in `tagfind` (ex_cmdsub.c).

Conventions: see the module comment of `Vi.H.ExSubr`.
-/
import CODE.Vi.Basic
import CODE.Vi.CStr
import CODE.Vi.Syntax

namespace Vi

/-!
File-local, not declared (owned by `Vi.ExTagio`):
* `static long offset`, `static long block`, `static int bcnt`,
  `static int b_size`, `static char *ibuf` (ex_tagio.c:92-96) — position
  within the current block, file offset of the current block, number of valid
  bytes in it, block size, and the i/o buffer.
-/

forward_decl topen : (file : ByteArray) → ViM Int
/-- ex_tagio.c:99 `topen(file, buf)` — open the tags file `file` for reading.
Result: the file descriptor, or −1 if it cannot be opened or `fstat`ed.
Resets the block state; the block size becomes `st_blksize` if that is at
most `MAXBSIZE`, else `MAXBSIZE`.  The C parameter `buf` is the caller's
i/o buffer of `MAXBSIZE` bytes (`ibuf = buf`; `tagfind` allocates it with
`smalloc`); in the port the buffer is a file-static of `Vi.ExTagio` and the
parameter is dropped.  [original prototype: `int topen(char *, char *)`] -/
add_decl_doc topen

forward_decl tseek : (fd : Int) → (off : Int) → ViM Int
/-- ex_tagio.c:120 `tseek(fd, off)` — position the tag reader at byte offset
`off` of the file open on `fd`, reading the block that contains it unless it
is the current one.  Result 0, or −1 if `lseek`/`read` fails.
[original prototype: `int tseek(int, off_t)`] -/
add_decl_doc tseek

forward_decl tgets : (cnt : Int) → (fd : Int) → ViM (Bool × ByteArray)
/-- ex_tagio.c:137 `tgets(buf, cnt, fd)` — read the rest of the current line
(up to `cnt − 1` bytes) from the tags file.  The C function stores into the
caller's buffer `buf` (always `linebuf` with `cnt = LBSIZE`); the port
returns the bytes instead.  Result `(true, line)` (C: 1): a line was read;
`line` is the C string left in `buf` — the text without its newline (C
overwrites the last byte stored with the NUL, so an over-long line loses its
last byte).  Result `(false, bytes)` (C: 0): end of file or read error;
`bytes` are the bytes C had
already stored into `buf` at that point, **without** a terminating NUL
(empty when nothing was stored) — a caller that must reproduce the state of
`linebuf` overlays them on its old content.
[original prototype: `int tgets(register char *, int, int)`] -/
add_decl_doc tgets

forward_decl tclose : (fd : Int) → ViM Unit
/-- ex_tagio.c:171 `tclose(fd)` — close the tags file and reset the block
state.  [original prototype: `void tclose(int)`] -/
add_decl_doc tclose

end Vi
