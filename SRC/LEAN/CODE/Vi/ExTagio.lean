/-
Port of `ex_tagio.c` (reference: `oracle/resolved/ex_tagio.c`).

Buffered, seekable reading of tags files for the binary search of `tagfind`
(ex_cmdsub.c).

Representation notes
* The file-statics `offset`, `block`, `bcnt`, `b_size`, `ibuf`
  (ex_tagio.c:92-96) carry the file tag (`tagio_offset`, …): the bare C names
  are common words used as locals all over the reference.
* `ibuf` is the caller's buffer in C (`topen(file, buf)`); the header drops
  the parameter and the buffer is the cell `tagio_ibuf`.  Only the first
  `bcnt` bytes of it are ever read back (`++cc > bcnt` guards every access),
  so the cell holds exactly the bytes of the last successful `read`.
* A `read` interrupted by a caught signal (the native layer installs handlers
  without `SA_RESTART`) is a poll point (PORTING.md §5): the pending handlers
  run and the `read` is restarted, which is what `SA_RESTART` does in the
  reference when the handler returns.
-/
import CODE.Vi.Basic
import CODE.Vi.Sys
import CODE.Vi.CStr
import CODE.Vi.G
import CODE.Vi.H.ExSubr
import CODE.Vi.H.ExTagio

namespace Vi

/-- C `int` file descriptor as the adapter's `UInt32` (−1 stays an invalid
descriptor, as in C). -/
@[inline] private def fdU (fd : Int) : UInt32 := fd.toInt32.toUInt32

/-- ex_tagio.c:92 `static long offset = -1` — position within the current
block (−1: nothing read yet). -/
initialize tagio_offset : Cell Int ← Cell.new (-1)

/-- ex_tagio.c:93 `static long block = -1` — file offset of the current
block. -/
initialize tagio_block : Cell Int ← Cell.new (-1)

/-- ex_tagio.c:94 `static int bcnt = 0` — number of valid bytes in the
current block (−1 after a failed `read` in `tseek`). -/
initialize tagio_bcnt : Cell Int ← Cell.new 0

/-- ex_tagio.c:95 `static int b_size` — block size. -/
initialize tagio_b_size : Cell Int ← Cell.new 0

/-- ex_tagio.c:96 `static char *ibuf` — the i/o buffer: the bytes delivered
by the last successful `read`. -/
initialize tagio_ibuf : Cell ByteArray ← Cell.new ByteArray.empty

/-- `bcnt = read(fd, ibuf, b_size)`: on success the block replaces the buffer
content; on failure `errno` is recorded and the buffer is left alone.
Result: the new `bcnt`. -/
private partial def tagio_read (fd : Int) : ViM Int := do
  let n ← tagio_b_size.get
  let (rc, data) ← Sys.read (fdU fd) n.toNat.toUSize
  pollsig
  if rc == -Sys.EINTR then
    tagio_read fd
  else if rc < 0 then
    errno.set (-rc).toInt
    tagio_bcnt.set (-1)
    return -1
  else
    if rc > 0 then
      tagio_ibuf.set data
    tagio_bcnt.set rc.toInt
    return rc.toInt

/-! ex_tagio.c:99 `topen` — open the tags file. -/
forward_impl topen := fun file => do
  tagio_b_size.set (← MAXBSIZE)
  tagio_offset.set (-1)
  tagio_block.set (-1)
  let fd ← Sys.openRaw file Sys.O_RDONLY 0
  if fd < 0 then
    errno.set (-fd).toInt
    return -1
  match ← Sys.fstat fd.toUInt32 with
  | .error e =>
    errno.set e.toInt
    discard <| Sys.close fd.toUInt32
    return -1
  | .ok statb =>
    -- ibuf = buf;
    if statb.blksize ≤ (← MAXBSIZE) then
      tagio_b_size.set statb.blksize
    return fd.toInt

/-! ex_tagio.c:120 `tseek` — position the reader at byte offset `off`. -/
forward_impl tseek := fun fd off => do
  let b_size ← tagio_b_size.get
  let nblock := Int.tdiv off b_size * b_size
  tagio_offset.set (Int.tmod off b_size)
  if nblock == (← tagio_block.get) then
    return 0
  tagio_block.set nblock
  let r ← Sys.lseek (fdU fd) nblock.toInt64 Sys.SEEK_SET
  if r < 0 then
    errno.set (-r).toInt
    return -1
  if (← tagio_read fd) < 0 then
    return -1
  return 0

/-! ex_tagio.c:137 `tgets` — read the rest of the current line.

`*--buf = 0` after the loop overwrites the last byte stored (the newline, or
the last text byte when `cnt` ran out).  With `cnt ≤ 1` nothing is stored and
C writes the NUL before the caller's buffer (undefined behaviour; the only
caller passes `LBSIZE`): the port returns the empty string then. -/
forward_impl tgets := fun cnt fd => do
  let mut cc ← tagio_offset.get
  if cc == -1 then
    if (← tagio_read fd) ≤ 0 then
      return (false, ByteArray.empty)
    cc := 0
    tagio_block.set 0
  if (← tagio_bcnt.get) == 0 then           -- EOF
    return (false, ByteArray.empty)
  let mut ib ← tagio_ibuf.get
  let mut bcnt ← tagio_bcnt.get
  -- `cp = ibuf + cc`
  let mut cp : Nat := cc.toNat
  let mut buf : ByteArray := ByteArray.empty
  let mut cnt := cnt
  repeat
    cnt := cnt - 1
    if !(cnt > 0) then
      break
    cc := cc + 1
    if cc > bcnt then
      tagio_block.modify (· + (← tagio_b_size.get))
      bcnt ← tagio_read fd
      if bcnt ≤ 0 then
        tagio_offset.set cc
        return (false, buf)
      ib ← tagio_ibuf.get
      cp := 0
      cc := 1
    let b := cget ib cp
    cp := cp + 1
    buf := buf.push b
    if b == 10 then
      break
  -- *--buf = 0;
  let line := cstr (buf.extract 0 (buf.size - 1))
  tagio_offset.set cc
  return (true, line)

/-! ex_tagio.c:171 `tclose` — close the tags file and reset the block state. -/
forward_impl tclose := fun fd => do
  discard <| Sys.close (fdU fd)
  tagio_offset.set (-1)
  tagio_block.set (-1)
  tagio_bcnt.set 0

end Vi
