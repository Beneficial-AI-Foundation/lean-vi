/-
Port of `ex_temp.c` (reference: `oracle/resolved/ex_temp.c`).

Editor temporary file routines.  Very similar to those of ed, except uses 2
input buffers.  Second half: the named buffer ("register") routines.

Representation notes
* The block buffers `ibuff`, `ibuff2`, `obuff` (`Vi.G.Temp`) and the register
  block buffers are fixed-size `ByteArray`s of `BUFSIZ` bytes that are only
  ever overwritten in place (`copySlice`/`set!` inside `modify`): stale bytes
  of earlier blocks stay in them exactly as in the reference, because they
  reach the temp file (the on-disk recovery artefact) when the buffer is
  written.
* `incorb[INCORB+1][BUFSIZ]` with the `pagrnd` rounding of the reference is
  one contiguous area of `INCORB` blocks (block `b` at byte `b * BUFSIZ`):
  `pagrnd(incorb[b+1])` is the `BUFSIZ`-aligned address inside row `b`, so
  consecutive blocks are adjacent and `tflush` writes the first `stilinc` of
  them with one `write`.  The area is never cleared (not even by `fileinit`).
* The per-byte copy loops of `getline`, `putline`, `getREG` and `YANKline`
  are done block-wise; the calls of `getblock`/`regio`/`REGblk` happen at the
  same byte positions and all globals have the reference's values at every
  such call and at every exit.
* `struct header H` is written with `Header.encode` (`CODE.Vi.Core.TempFile`; layout
  re-verified with a C probe against the frozen build: 2072 bytes, `Time` 0,
  `Uid` 8, `Flines` 12, `Savedfile` 16, `Blocks` 272, no padding).  The
  `Savedfile` field is taken from `savedfile_image` (see there).
* The address arithmetic (`lineBlock`, `lineOff`, `blockStart`,
  `tlineNext`, `alignBlock`) and the scans (`scanNul`, `scanEol`) are pure
  functions of `CODE.Vi.Core.TempFile`; the pointer-block image is
  `LineTab.ptrBytes` (`CODE.Vi.Core.LineTab`).  Laws: `PROOF.ViProofs.Lemmas.{TempFile,LineTab}`.
* Temp-file and register-file `read`/`write` are poll points (PORTING.md §5):
  `EINTR` restarts the call after `pollsig` (what `SA_RESTART` does in the
  reference), and `pollsig` runs once more when the call has completed.
* `errno`: only failing calls store into `Vi.errno`.  A short transfer that is
  not an error (`read`/`write` returning fewer bytes) leaves it alone, like
  the C library; the value `filioerr` then reports is whatever the port's
  last failing call left there, which need not be the value the reference's
  process would have.
-/
import CODE.Vi.Basic
import CODE.Vi.Sys
import CODE.Vi.CStr
import CODE.Vi.G
import CODE.Vi.H.ExCmds2
import CODE.Vi.H.ExCmdsub
import CODE.Vi.H.ExPut
import CODE.Vi.H.ExSubr
import CODE.Vi.H.ExTemp
import CODE.Vi.H.ExVput
import CODE.Vi.H.ExVwind
import CODE.Vi.H.Printf
import CODE.Vi.Core.TempFile
import CODE.Vi.Core.StorePlace

namespace Vi

/-- ex_temp.c:93 `READ`. -/
private def READ : Int := 0
/-- ex_temp.c:94 `WRITE`. -/
private def WRITE : Int := 1

/-- ex_temp.c:99 `ATTEMPTS` — maximum number of attempts to create temporary
file. -/
private def ATTEMPTS : Int := 20

/-- ex_temp.c:101 `tfname` — name of the temp file (C: `char *`, NULL until
the first `fileinit`). -/
initialize tfname : Cell ByteArray ← Cell.new ByteArray.empty

/-- `tfname == NULL`: true until the first `fileinit` allocates the name. -/
initialize tfname_null : Cell Bool ← Cell.new true

/-- `tfname` as an argument of `filioerr` (printed with `%s`).  Before the
first `fileinit` the pointer is NULL and the reference's own printf prints
"(null pointer)" for it (printf.c:219) — reachable with `preserve` in a
start-up command string, where `synctmp` fails on `tfile == -1`. -/
private def tfnameArg : ViM ByteArray := do
  if (← tfname_null.get) then
    return b!"(null pointer)"
  tfname.get

/-- ex_temp.c:102 `rfname` — name of the register file. -/
initialize rfname : Cell ByteArray ← Cell.new ByteArray.empty

/-- ex_temp.c:103 `havetmp` — the temp file exists (C `int` used as 0/1). -/
initialize havetmp : Cell Bool ← Cell.new false

/-- ex_temp.c:105 `rfile` — register file unit, −1 while there is none. -/
initialize rfile : Cell Int ← Cell.new (-1)

/-- ex_temp.c:297 `incorb` — the in-core copies of the first `INCORB` temp
file blocks (see the module comment for the layout). -/
initialize incorb : Cell ByteArray ← Cell.new ⟨Array.replicate (INCORB * BUFSIZ) 0⟩

/-- ex_temp.c:299 `stilinc` — up to here not written yet. -/
initialize stilinc : Cell Int ← Cell.new 0

/-- The raw 256 bytes of `H.Savedfile`.  `Vi.G.Temp.savedfile` holds the file
name as a C string value, so the bytes an earlier, longer name left behind
the terminating NUL are not part of it — but they are part of the header the
reference writes.  This cell replays the reference's stores
(`memmove(savedfile, name, strlen(name) + 1)`) from the values `savedfile`
has when `fileinit`, `synctmp` and `TSYNC` are entered (the editor passes
`TSYNC` before every command), which reproduces the buffer exactly unless
the name is changed twice in between.  No C counterpart of its own. -/
initialize savedfile_image : Cell ByteArray ← Cell.new ⟨Array.replicate FNSIZE 0⟩

/-- Bring `savedfile_image` up to date with `savedfile`. -/
private def noteSavedfile : ViM Unit := do
  let s ← savedfile.get
  let n := min (cstrlenFrom s 0) FNSIZE
  savedfile_image.modify fun r =>
    let r := s.copySlice 0 r 0 n
    if n < FNSIZE then r.set! n 0 else r

/-- The cell behind a `TmpBuf`. -/
@[inline] private def bufRef : TmpBuf → Cell ByteArray
  | .ibuff => ibuff
  | .ibuff2 => ibuff2
  | .obuff => obuff

/-- A file descriptor held in a C `int` as the `Sys` argument (−1 stays an
invalid descriptor). -/
@[inline] private def fdU (fd : Int) : UInt32 := fd.toInt32.toUInt32

/-- `lseek(fd, (off_t) ((b & BLKMSK) * BUFSIZ), SEEK_SET)`. -/
private def seekBlk (fd : Int) (b : Int) : ViM Unit := do
  let off : Int := (b &&& ((BLKMSK : Nat) : Int)) * (BUFSIZ : Nat)
  discard <| Sys.lseek (fdU fd) off.toInt64 Sys.SEEK_SET

/-- `read(fd, buf, n)` into the first bytes of the buffer cell `r`: the bytes
received overwrite the start of the buffer, the rest stays.  Result: the C
return value (−1 with `errno` set on failure).  Poll point. -/
private partial def readInto (fd : Int) (r : Cell ByteArray) (n : Nat) : ViM Int := do
  let (rc, data) ← Sys.read (fdU fd) n.toUSize
  if rc == -Sys.EINTR then
    pollsig
    readInto fd r n
  else if rc < 0 then
    errno.set (-rc).toInt
    pollsig
    return -1
  else
    if data.size > 0 then
      r.modify fun d => data.copySlice 0 d 0 data.size
    pollsig
    return rc.toInt

/-- `write(fd, data, len)`.  Result: the C return value (−1 with `errno` set
on failure).  Poll point. -/
private partial def writeFrom (fd : Int) (data : ByteArray) (len : Nat) : ViM Int := do
  let rc ← Sys.write (fdU fd) data 0 len.toUSize
  if rc == -Sys.EINTR then
    pollsig
    writeFrom fd data len
  else if rc < 0 then
    errno.set (-rc).toInt
    pollsig
    return -1
  else
    pollsig
    return rc.toInt

/-- `pread(fd, buf, n, pos)` into the buffer cell `r` (the positional twin of `readInto`). -/
private partial def preadInto (fd : Int) (r : Cell ByteArray) (n : Nat) (pos : Int) : ViM Int := do
  let (rc, data) ← Sys.pread (fdU fd) n.toUSize pos.toInt64
  if rc == -Sys.EINTR then
    pollsig
    preadInto fd r n pos
  else if rc < 0 then
    errno.set (-rc).toInt
    pollsig
    return -1
  else
    if data.size > 0 then
      r.modify fun d => data.copySlice 0 d 0 data.size
    pollsig
    return rc.toInt

/-- `pwrite(fd, data, len, pos)` (the positional twin of `writeFrom`). -/
private partial def pwriteFrom (fd : Int) (data : ByteArray) (len : Nat) (pos : Int) : ViM Int := do
  let rc ← Sys.pwrite (fdU fd) data len.toUSize pos.toInt64
  if rc == -Sys.EINTR then
    pollsig
    pwriteFrom fd data len pos
  else if rc < 0 then
    errno.set (-rc).toInt
    pollsig
    return -1
  else
    pollsig
    return rc.toInt

/-- The ten digits of the temp-file names:
`for (p = end, i = 10, j = …; i > 0; i--, j /= 10) *--p = j % 10 | '0';` -/
private def stampDigits (name : ByteArray) (j : Int) : ByteArray := Id.run do
  let mut name := name
  let mut j := j
  let mut p := name.size
  for _ in [0:10] do
    if p == 0 then
      break
    p := p - 1
    name := name.set! p (UInt8.ofNat ((Int.tmod j 10 ||| (48 : Int)) % 256).toNat)
    j := Int.tdiv j 10
  return name

/-- ex_temp.c:134 label `dumbness` of `fileinit`: report the system error for
`tfname`, clean up and exit with status 1. -/
private def dumbness : ViM α := do
  -- setexit(): `resetlab` is this (live) frame now.
  resetlabFileinit.set false
  try
    (filioerr (← tfnameArg) : ViM Unit)
  catch
    | .reset => putNFL
    | e =>
      -- `resetlab` stays armed in this (dead) frame (`resetlabFileinit`).
      resetlabFileinit.set true
      throw e
  cleanup true
  exitex 1

/-! `reset()` landing in the dead `dumbness` frame (see the header and
`resetlabFileinit`): the `setexit() != 0` branch of ex_temp.c:135-140. -/
forward_impl fileinitResume := do
  if (← resetlabFileinit.get) then
    putNFL
    cleanup true
    exitex 1

/-! ex_temp.c:108 `fileinit()`. -/
forward_impl fileinit := do
  let mypid ← Sys.getpid
  let mut attempts : Int := 0
  noteSavedfile
  if (← tline.get) == TempFile.firstFree then
    return
  cleanup false
  if (← tfile.get) != -1 then
    discard <| Sys.close (fdU (← tfile.get))
  tline.set TempFile.firstFree
  blocks.modify fun b =>
    ((b.setIfInBounds 0 (HBLKS : Nat)).setIfInBounds 1 ((HBLKS + 1 : Nat) : Int)).setIfInBounds 2 (-1)
  dirtcnt.set 0
  iblock.set (-1)
  iblock2.set (-1)
  oblock.set (-1)
  /- tfname = realloc(tfname, strlen(svalue(DIRECTORY)) + 14); CP(tfname, svalue(DIRECTORY)); -/
  tfname.set (cstr (← svalue DIRECTORY))
  tfname_null.set false
  match (← Sys.stat (← tfname.get)) with
  | .error e =>
    errno.set e.toInt
    dumbness
  | .ok stbuf =>
    if stbuf.mode &&& Sys.S_IFMT != Sys.S_IFDIR then
      errno.set Sys.ENOTDIR.toInt
      dumbness
  ichanged.set false
  ichang2.set 0
  tfname.modify (· ++ b!"/ExXXXXXXXXXX")
  repeat
    tfname.modify fun n => stampDigits n (mypid.toInt + attempts)
    let rc ← Sys.openRaw (← tfname.get)
      (Sys.O_CREAT ||| Sys.O_EXCL ||| Sys.O_RDWR ||| Sys.O_NOFOLLOW) 0o600
    if rc < 0 then
      errno.set (-rc).toInt
      tfile.set (-1)
    else
      tfile.set rc.toInt
    /- while (tfile < 0 && attempts++ < ATTEMPTS) -/
    if !((← tfile.get) < 0) then
      break
    let a := attempts
    attempts := attempts + 1
    if !(a < ATTEMPTS) then
      break
  if (← tfile.get) < 0 then
    dumbness
  stilinc.set 0
  havetmp.set true

/-! ex_temp.c:180 `cleanup(all)`. -/
forward_impl cleanup := fun all => do
  if all then
    putpad (← TE.get)
    flush
  if (← havetmp.get) then
    discard <| Sys.unlink (← tfname.get)
  havetmp.set false
  if all && (← rfile.get) ≥ 0 then
    discard <| Sys.unlink (← rfname.get)
    discard <| Sys.close (fdU (← rfile.get))
    rfile.set (-1)

/-! ex_temp.c:197 `getline(tl)`.  The bytes of the line are appended to
`linebuf` from its start; if the line continues in another block the part
copied so far is in `linebuf` (unterminated, as in C) while `getblock`
fetches the next one. -/
forward_impl getline := fun tl => do
  let (sel0, off0) ← getblock false tl
  let mut sel := sel0
  let mut off := off0
  let mut nl := (← nleft.get).toNat
  let mut tl := TempFile.blockStart tl
  let mut acc : Option ByteArray := none
  repeat
    let lim := off + nl
    let e := TempFile.scanNul (← (bufRef sel).get) off lim
    let part := (← (bufRef sel).get).extract off e
    let line := match acc with
      | some a => a ++ part
      | none => part
    if e < lim then
      /- the terminating NUL was copied -/
      linebuf.set line
      break
    /- --nl == 0 -/
    linebuf.modify fun old => if old.size ≤ line.size then line else line.copySlice 0 old 0 line.size
    acc := some line
    tl := tl + INCRMT
    let (s, o) ← getblock false tl
    sel := s
    off := o
    nl := (← nleft.get).toNat

/-! ex_temp.c:214 `putline()`. -/
forward_impl putline := do
  dirtcnt.modify (· + 1)
  change
  let lb ← linebuf.get
  let tl0 ← tline.get
  -- D-075 (lean-vi 1.0.1): the reference stores this line in a lower block (see `pastTempEnd`)
  let (sel0, off0) ←
    if h : pastTempEnd tl0 then
      error (b!" Tmp file too large")
    else
      getblock true ⟨tl0, Bool.eq_false_iff.mpr h⟩
  let mut sel := sel0
  let mut off := off0
  let mut nl := (← nleft.get).toNat
  let mut tl := TempFile.blockStart tl0
  /- the text ends at the NUL or at the first newline -/
  let e := TempFile.scanEol lb
  let mut pos : Nat := 0
  while pos < e do
    let n := min (e - pos) nl
    (bufRef sel).modify fun d => lb.copySlice pos d off n
    pos := pos + n
    off := off + n
    nl := nl - n
    if nl == 0 then
      tl := TempFile.nextBlock tl
      -- The preceding block passed getblock (< 32760), so this one is
      -- at most 32760, still below the wrap at 32768 (next_block_checked).
      let (s, o) ←
        if h : pastTempEnd tl then
          error (b!" Tmp file too large")
        else
          getblock true ⟨tl, Bool.eq_false_iff.mpr h⟩
      sel := s
      off := o
      nl := (← nleft.get).toNat
  /- the terminator: the NUL itself, or the newline replaced by one -/
  (bufRef sel).modify fun d => d.set! off 0
  if cget lb e == 10 then
    linebp.set (some (e + 1))
  let tl1 ← tline.get
  /- tline += (((lp - linebuf) + BNDRY - 1) >> SHFT) & TLNMSK; -/
  tline.set (TempFile.tlineNext tl1 e)
  return tl1

/-! ex_temp.c:244 `getblock(atl, iof)`. -/
forward_impl getblock := fun write addr => do
  let atl : Nat := match write, addr with
    | false, p => p
    | true, p => p.val
  let iof := if write then WRITE else READ
  let bno : Int := (TempFile.lineBlock atl : Int)
  let off : Nat := TempFile.lineOff atl
  if bno ≥ (NMBLKS : Nat) then
    error (b!" Tmp file too large")
  nleft.set ((BUFSIZ : Int) - (off : Int))
  if bno == (← iblock.get) then
    ichanged.modify (· || iof != 0)
    hitin2.set 0
    return (.ibuff, off)
  if bno == (← iblock2.get) then
    ichang2.modify (· ||| iof)
    hitin2.set 1
    return (.ibuff2, off)
  if bno == (← oblock.get) then
    return (.obuff, off)
  if iof == READ then
    if (← hitin2.get) == 0 then
      if (← ichang2.get) != 0 then
        blkio (← iblock2.get) .ibuff2 .write
      ichang2.set 0
      iblock2.set bno
      blkio bno .ibuff2 .read
      hitin2.set 1
      return (.ibuff2, off)
    hitin2.set 0
    if (← ichanged.get) then
      blkio (← iblock.get) .ibuff .write
    ichanged.set false
    iblock.set bno
    blkio bno .ibuff .read
    return (.ibuff, off)
  if (← oblock.get) ≥ 0 then
    blkio (← oblock.get) .obuff .write
  oblock.set bno
  return (.obuff, off)

/-! ex_temp.c:303 `blkio(b, buf, iofcn)`. -/
forward_impl blkio := fun b buf iofcn => do
  if b < (INCORB : Nat) then
    let at_ := b.toNat * BUFSIZ
    if iofcn == .read then
      /- copy(buf, pagrnd(incorb[b+1]), (size_t) BUFSIZ); -/
      let src ← incorb.get
      (bufRef buf).modify fun d => src.copySlice at_ d 0 BUFSIZ
      return
    /- copy(pagrnd(incorb[b+1]), buf, (size_t) BUFSIZ); -/
    let src ← (bufRef buf).get
    incorb.modify fun d => src.copySlice 0 d at_ BUFSIZ
    if (← laste.get) then
      if b ≥ (← stilinc.get) then
        stilinc.set (b + 1)
      return
  else if (← stilinc.get) != 0 then
    tflush
  let tf ← tfile.get
  if (← tfilePositional.get) && iofcn != .shread then
    /- Filter-writer child: positional i/o, the shared offset stays where the editor put it
       (REF-UB-S3-2; see `tfileChildPos`). -/
    let off : Int := (b &&& ((BLKMSK : Nat) : Int)) * (BUFSIZ : Nat)
    let n ← match iofcn with
      | .read => preadInto tf (bufRef buf) BUFSIZ off
      | _ => do
        let data ← (bufRef buf).get
        pwriteFrom tf data BUFSIZ off
    tfileChildPos.set (some (off + (if n > 0 then n else 0)))
    if n != (BUFSIZ : Nat) then
      filioerr (← tfnameArg)
    return
  seekBlk tf b
  let n ← match iofcn with
    | .read => readInto tf (bufRef buf) BUFSIZ
    | .write => do
      let data ← (bufRef buf).get
      writeFrom tf data BUFSIZ
    | .shread => shread
  if n != (BUFSIZ : Nat) then
    filioerr (← tfnameArg)

/-! ex_temp.c:328 `tlaste()`. -/
forward_impl tlaste := do
  if (← stilinc.get) != 0 then
    dirtcnt.set 0

/-! ex_temp.c:336 `tflush()`. -/
forward_impl tflush := do
  let i ← stilinc.get
  stilinc.set 0
  let tf ← tfile.get
  let len := i.toNat * BUFSIZ
  if (← tfilePositional.get) then
    -- filter-writer child: positional, see `blkio`
    let n ← pwriteFrom tf (← incorb.get) len 0
    tfileChildPos.set (some (if n > 0 then n else 0))
    if n != (len : Int) then
      filioerr (← tfnameArg)
    return
  discard <| Sys.lseek (fdU tf) 0 Sys.SEEK_SET
  let n ← writeFrom tf (← incorb.get) len
  if n != (len : Int) then
    filioerr (← tfnameArg)

/-- `*zero = v`. -/
private def setZeroSlot (v : Nat) : ViM Unit := do
  let z ← zero.get
  fendcore.modify (·.setIfInBounds z v)

/-! ex_temp.c:352 `synctmp()` — synchronize the state of the temporary file in
case a crash occurs.

UB note: `bp[1] = -1` for the last slot of `H.Blocks` (more than 459 776
lines) stores behind the array in C; the port drops that store. -/
forward_impl synctmp := do
  noteSavedfile
  if (← stilinc.get) != 0 then
    return
  if (← dol.get) == (← zero.get) then
    return
  if (← ichanged.get) then
    blkio (← iblock.get) .ibuff .write
  ichanged.set false
  if (← ichang2.get) != 0 then
    blkio (← iblock2.get) .ibuff2 .write
  ichang2.set 0
  if (← oblock.get) != -1 then
    blkio (← oblock.get) .obuff .write
  let now ← Sys.time
  H_Time.set now
  uid.set (← Sys.getuid).toInt
  /- *zero = (line) H.Time; -/
  setZeroSlot (now % 4294967296)
  let tf ← tfile.get
  let perblk := BUFSIZ / 4
  let mut a ← zero.get
  let mut bi : Nat := 0
  while a ≤ (← dol.get) do
    if bi ≥ LBLKS then
      error (b!" Tmp file too large")
    if (← blocks.get).getD bi 0 < 0 then
      let tl := TempFile.alignBlock (← tline.get)
      tline.set tl
      -- D-075 (lean-vi 1.0.1): the reference places this block in a lower block (see
      -- `pastTempEnd`); checked before `blocks` records it, so the next sync checks again
      if h : pastTempEnd tl then
        error (b!" Tmp file too large")
      else
        let place : CheckedPlace := ⟨tl, Bool.eq_false_iff.mpr h⟩
        let nb : Int := place.block
        blocks.modify (·.setIfInBounds bi nb)
        if nb > (NMBLKS : Nat) then
          error (b!" Tmp file too large")
        tline.set (TempFile.nextBlock place.val)
        oblock.set (nb + 1)
        blocks.modify (·.setIfInBounds (bi + 1) (-1))
    seekBlk tf ((← blocks.get).getD bi 0)
    let mut cnt : Nat := (((← dol.get) - (a : Int)) + 2).toNat * 4  -- a ≤ dol in the loop
    if cnt > BUFSIZ then
      cnt := BUFSIZ
    let chunk := LineTab.ptrBytes (← fendcore.get) a (cnt / 4)
    if (← writeFrom tf chunk cnt) != (cnt : Int) then
      setZeroSlot 0
      filioerr (← tfnameArg)
    setZeroSlot 0
    a := a + perblk
    bi := bi + 1
  flines.set (← lineDOL)
  discard <| Sys.lseek (fdU tf) 0 Sys.SEEK_SET
  let hdr : Header := { (← H) with Savedfile := (← savedfile_image.get) }
  if (← writeFrom tf hdr.encode Header.SIZE) != (Header.SIZE : Int) then
    setZeroSlot 0
    filioerr (← tfnameArg)

/-! ex_temp.c:416 `TSYNC()`. -/
forward_impl TSYNC := do
  noteSavedfile
  if (← dirtcnt.get) > (MAXDIRT : Nat) then    /- mjm: 12 --> MAXDIRT -/
    if (← stilinc.get) != 0 then
      tflush
    dirtcnt.set 0
    synctmp

/-!
### Named buffer routines

These are implemented differently than the main buffer.  Each named buffer
has a chain of blocks in the register file.  Each block contains roughly 508
chars of text, and a previous and next block number.  We also have
information about which blocks came from deletes of multiple partial lines,
e.g. deleting a sentence or a LISP object.

We maintain a free map for the temp file.  To free the blocks in a register
we must read the blocks to find how they are chained together.

BUG: The default savind of deleted lines in numbered buffers may be rather
inefficient; it hasn't been profiled.
-/

/-- ex_temp.c:445 `struct strreg` (four `short`s). -/
structure Strreg where
  rg_flags : Int := 0
  rg_nleft : Int := 0
  rg_first : Int := 0
  rg_last : Int := 0
  deriving Inhabited

/-- ex_temp.c:450 `strregs[('z'-'a'+1) + ('9'-'0'+1)]` — the register
descriptors: 0–25 = `a`–`z`, 26–35 = `0`–`9`.

UB note: `mapreg` indexes this table with `c - 'a'` for anything that is not
a digit, and its callers let through every character the locale's
`isalpha`/`iswalpha` accepts — e.g. the byte 0303 typed after `"` in a UTF-8
locale gives index 98.  In the frozen binary such an index addresses the
memory behind the table (`strp`, `rbuf`, then the never-written text part of
`KILLrbuf`), where the eight bytes behave like one more, independent,
zero-initialised descriptor.  The port keeps that observable behaviour by
giving the table 256 entries; indices outside 0–255 (negative `char`
arguments address memory *before* the table in C) read as an empty
descriptor and ignore stores. -/
initialize strregs : Cell (Array Strreg) ← Cell.new (Array.replicate 256 {})

/-- ex_temp.c:450 `strp` — descriptor of the register being written (index
into `strregs`; C: pointer, NULL until the first `YANKreg`). -/
initialize strp : Cell Nat ← Cell.new 0

/-- Selects one of the four register block buffers (the values of the C
pointer `rbuf`). -/
inductive RbufSel where
  | KILLrbuf
  | putrbuf
  | YANKrbuf
  | regrbuf
  deriving DecidableEq, Repr, Inhabited

/-- ex_temp.c:456 `KILLrbuf` — a `struct rbuf`: `short rb_prev` (bytes 0–1),
`short rb_next` (bytes 2–3), `char rb_text[BUFSIZ - 4]`. -/
initialize KILLrbuf : Cell ByteArray ← Cell.new ⟨Array.replicate BUFSIZ 0⟩
/-- ex_temp.c:456 `putrbuf`. -/
initialize putrbuf : Cell ByteArray ← Cell.new ⟨Array.replicate BUFSIZ 0⟩
/-- ex_temp.c:456 `YANKrbuf`. -/
initialize YANKrbuf : Cell ByteArray ← Cell.new ⟨Array.replicate BUFSIZ 0⟩
/-- ex_temp.c:456 `regrbuf`. -/
initialize regrbuf : Cell ByteArray ← Cell.new ⟨Array.replicate BUFSIZ 0⟩

/-- ex_temp.c:456 `rbuf` — the register block buffer in use (C: pointer,
NULL until the first register operation; every entry point sets it before
use). -/
initialize rbuf : Cell RbufSel ← Cell.new .KILLrbuf

/-- ex_temp.c:461 `rused[256]` — free map of the register file: 256 `short`s
used as 16-bit masks (kept as the unsigned bit pattern). -/
initialize rused : Cell (Array Nat) ← Cell.new (Array.replicate 256 0)

/-- ex_temp.c:466 `rnleft` — bytes left in the current register block. -/
initialize rnleft : Cell Int ← Cell.new 0
/-- ex_temp.c:467 `rblock` — number of the block in `rbuf`. -/
initialize rblock : Cell Int ← Cell.new 0
/-- ex_temp.c:468 `rnext` — next block of the register being read. -/
initialize rnext : Cell Int ← Cell.new 0
/-- ex_temp.c:469 `rbufcp` — position in a register block buffer: the buffer
and the byte offset from the start of its `struct rbuf` (`rb_text` starts at
offset 4). -/
initialize rbufcp : Cell (RbufSel × Nat) ← Cell.new (.KILLrbuf, 0)

/-- `offsetof (struct rbuf, rb_text)`. -/
private def RBTEXT : Nat := 4
/-- `sizeof rbuf->rb_text`. -/
private def RBTEXTSZ : Nat := BUFSIZ - 4

/-- The cell behind an `RbufSel`. -/
@[inline] private def rbufRef : RbufSel → Cell ByteArray
  | .KILLrbuf => KILLrbuf
  | .putrbuf => putrbuf
  | .YANKrbuf => YANKrbuf
  | .regrbuf => regrbuf

/-- A `short` stored at byte offset `off`. -/
private def getS16 (b : ByteArray) (off : Nat) : Int :=
  let x := (cget b off).toNat + (cget b (off + 1)).toNat * 256
  if x ≥ 32768 then (x : Int) - 65536 else (x : Int)

/-- Store a `short` at byte offset `off`. -/
private def setS16 (b : ByteArray) (off : Nat) (v : Int) : ByteArray :=
  let x := (v % 65536).toNat
  (b.set! off (UInt8.ofNat x)).set! (off + 1) (UInt8.ofNat (x / 256))

/-- `rbuf->rb_next`. -/
private def rb_next : ViM Int := do
  return getS16 (← (rbufRef (← rbuf.get)).get) 2

/-- `*sp` for a descriptor index. -/
private def getReg (sp : Nat) : ViM Strreg := do
  return (← strregs.get).getD sp {}

/-- `*sp = f(*sp)` for a descriptor index. -/
private def modReg (sp : Nat) (f : Strreg → Strreg) : ViM Unit :=
  strregs.modify fun a => if sp < a.size then a.modify sp f else a

/-! ex_temp.c:472 `regio(b, iofcn)`.

UB note: `rfname` is allocated for `strlen(svalue(DIRECTORY)) + 14` bytes but
receives a copy of `tfname`; if the `directory` option was shortened after
the temp file was created the C copy overruns the allocation.  The port
copies the name. -/
forward_impl regio := fun b iofcn => do
  let mut attempts : Int := 0
  let mypid ← Sys.getpid
  if (← rfile.get) == -1 then
    /- rfname = realloc(…); CP(rfname, tfname); rfend = strend(rfname); -/
    rfname.set (cstr (← tfname.get))
    /- *(rfend - 12) = 'R'; -/
    rfname.modify fun n => if n.size ≥ 12 then n.set! (n.size - 12) 82 else n
    repeat
      rfname.modify fun n => stampDigits n (mypid.toInt + attempts)
      let rc ← Sys.openRaw (← rfname.get)
        (Sys.O_CREAT ||| Sys.O_EXCL ||| Sys.O_RDWR ||| Sys.O_NOFOLLOW) 0o600
      if rc < 0 then
        errno.set (-rc).toInt
        rfile.set (-1)
      else
        rfile.set rc.toInt
      /- while (rfile < 0 && attempts++ < ATTEMPTS) -/
      if !((← rfile.get) < 0) then
        break
      let a := attempts
      attempts := attempts + 1
      if !(a < ATTEMPTS) then
        break
    if (← rfile.get) < 0 then
      filioerr (← rfname.get)
  let rf ← rfile.get
  seekBlk rf b
  let cur := rbufRef (← rbuf.get)
  let n ← match iofcn with
    | .read => readInto rf cur BUFSIZ
    | .write => do
      let data ← cur.get
      writeFrom rf data BUFSIZ
    | .shread => shread
  if n != (BUFSIZ : Nat) then
    filioerr (← rfname.get)
  rblock.set b

/-! ex_temp.c:510 `REGblk()`. -/
forward_impl REGblk := do
  let ru ← rused.get
  for i in [0:256] do
    let mut m := (ru.getD i 0 ^^^ 0o177777) &&& 0o177777
    if i == 0 then
      m := m - m % 2
    if m != 0 then
      let mut j : Nat := 0
      while m % 2 == 0 do
        j := j + 1
        m := m >>> 1
      rused.modify fun u => u.modify i (· ||| (1 <<< j))
      return ((i * 16 + j : Nat) : Int)
  error (b!"Out of register space (ugh)")

/-! ex_temp.c:535 `mapreg(c)` — see the UB note at `strregs`. -/
forward_impl mapreg := fun c => do
  let mut c := c
  if (← isupper c) then
    c ← tolower c
  let i : Int := if isdigit c then 26 + (c - 48) else c - 97
  if i < 0 || i > 255 then
    return 256
  return i.toNat

/-! ex_temp.c:544 `KILLreg(c)`. -/
forward_impl KILLreg := fun c => do
  rbuf.set .KILLrbuf
  let sp ← mapreg c
  rblock.set (← getReg sp).rg_first
  modReg sp fun r => { r with rg_first := 0, rg_last := 0, rg_flags := 0, rg_nleft := 0 }
  while (← rblock.get) != 0 do
    let rb ← rblock.get
    let k := (Int.tdiv rb 16).toNat
    let bit := (Int.tmod rb 16).toNat
    rused.modify fun u =>
      if k < u.size then u.modify k (fun m => m &&& (0o177777 ^^^ (1 <<< bit))) else u
    regio rb .shread
    rblock.set (← rb_next)

/-! ex_temp.c:564 `shread()` — read only the two link fields of a register
block. -/
forward_impl shread := do
  let n ← readInto (← rfile.get) (rbufRef (← rbuf.get)) 4
  if n == 4 then
    return (BUFSIZ : Nat)
  return 0

/-! ex_temp.c:576 `putreg(c)`. -/
forward_impl putreg := fun c => do
  let odot ← dot.get
  let odol ← dol.get
  deletenone
  appendnone
  rbuf.set .putrbuf
  rnleft.set 0
  rblock.set 0
  rnext.set (← getReg (← mapreg c)).rg_first
  if (← rnext.get) == 0 then
    if (← inopen.get) != 0 then
      splitw.modify (· + 1)
      vclean
      vgoto (← WECHO.get) 0
    vreg.set (-1)
    error (b!"Nothing in register %c") #[.chr c]
  if (← inopen.get) != 0 && (← partreg c) then
    if !(← FIXUNDO) then
      splitw.modify (· + 1)
      vclean
      vgoto (← WECHO.get) 0
      vreg.set (-1)
      error (b!"Can't put partial line inside macro")
    squish
    addr2.set (some (← dolN))  -- open/visual only
    addr1.set (← addr2.get)
  let a2 := match (← addr2.get) with
    | some a => a
    | none => 0
  let cnt ← append .getREG a2
  if (← inopen.get) != 0 && (← partreg c) then
    unddol.set (← dol.get)
    dol.set odol
    dot.set odot
    pragged false
  killcnt cnt
  notecnt.set cnt

/-! ex_temp.c:618 `partreg(c)`. -/
forward_impl partreg := fun c => do
  return (← getReg (← mapreg c)).rg_flags != 0

/-! ex_temp.c:625 `notpart(c)`. -/
forward_impl notpart := fun c => do
  if c != 0 then
    modReg (← mapreg c) fun r => { r with rg_flags := 0 }

/-- The loop of `getREG`: `acc` is what has been stored to `linebuf` so far. -/
private partial def getREGloop (acc : ByteArray) : ViM (Int × ByteArray × Bool) := do
  if (← rnleft.get) == 0 then
    if (← rnext.get) == 0 then
      return (EOF, acc, false)
    regio (← rnext.get) .read
    rnext.set (← rb_next)
    rbufcp.set ((← rbuf.get), RBTEXT)
    rnleft.set (RBTEXTSZ : Nat)
  let (sel, p) ← rbufcp.get
  let n := (← rnleft.get).toNat
  let buf ← (rbufRef sel).get
  /- first NUL or newline among the next `n` bytes -/
  let mut j : Nat := 0
  while j < n && cget buf (p + j) != 0 && cget buf (p + j) != 10 do
    j := j + 1
  let acc := acc ++ buf.extract p (p + j)
  if j < n then
    if cget buf (p + j) == 0 then
      /- c == 0: return (EOF) without consuming it -/
      rbufcp.set (sel, p + j)
      rnleft.set ((n - j : Nat) : Int)
      return (EOF, acc, false)
    /- the newline: consumed, *lp++ = 0 -/
    rbufcp.set (sel, p + j + 1)
    rnleft.set ((n - j - 1 : Nat) : Int)
    return (0, acc, true)
  rbufcp.set (sel, p + n)
  rnleft.set 0
  getREGloop acc

/-! ex_temp.c:633 `getREG()`.  On `EOF` the bytes copied before the end was
noticed are in `linebuf` without a terminator (the rest of the old content
stays), as in C. -/
forward_impl getREG := do
  let (r, acc, terminated) ← getREGloop ByteArray.empty
  if terminated then
    linebuf.set acc
  else if acc.size > 0 then
    linebuf.modify fun old => if old.size ≤ acc.size then acc else acc.copySlice 0 old 0 acc.size
  return r

/-! ex_temp.c:660 `YANKreg(c)`.  `savelb` (a `smalloc`ed copy of `linebuf`) is
a local value.

UB note: `*wcursor = 0` and `lcpy(linebuf, cursor, LBSIZE)` with a pointer
before `linebuf` (offset −1) store/read outside the buffer in C; the port
ignores such a store and reads from offset 0. -/
forward_impl YANKreg := fun c => do
  if isdigit c then
    kshift
  if (← islower c) then
    KILLreg c
  let sp ← mapreg c
  strp.set sp
  let flags := (← inopen.get) != 0 && (← cursor.get).isSome && (← wcursor.get).isSome
  modReg sp fun r => { r with rg_flags := if flags then 1 else 0 }
  rbuf.set .YANKrbuf
  if (← getReg sp).rg_last != 0 then
    regio (← getReg sp).rg_last .read
    rnleft.set (← getReg sp).rg_nleft
    /- rbufcp = &rbuf->rb_text[sizeof rbuf->rb_text - rnleft]; -/
    rbufcp.set ((← rbuf.get), RBTEXT + (RBTEXTSZ - (← rnleft.get).toNat))
  else
    rblock.set 0
    rnleft.set 0
  let savelb := lcpy (← linebuf.get) (← LBSIZE.get)
  scratchCopy savelb   -- the LBSIZE scratch block (`scratchLb`)
  let a1 : Int := match (← addr1.get) with
    | some a => (a : Int)
    | none => 0
  let mut addr := a1
  repeat
    let a2 : Int := match (← addr2.get) with
      | some a => (a : Int)
      | none => 0
    if !(addr ≤ a2) then
      break
    pollsig
    if (← preinit.get) then
      -- lean-vi 1.0.6 (D-082): refused (REF-UB-A3-002).
      error (b!"Can't use the buffer during start-up")
    if (← endcore.get) < 0 then
      -- REF-UB-A1-4 / A3-002 (D-008 class 1): no line slot has been
      -- obtained yet (`zero` is the program break, or NULL before init):
      -- `*addr` faults.
      Sys.crash
    getline ((← fendcore.get).getD addr.toNat 0)
    if (← getReg sp).rg_flags != 0 then
      let lb ← linebuf.get
      /- if (addr == addr2) *wcursor = 0; -/
      let mut cut : Option Nat := none
      if addr == a2 then
        match (← wcursor.get) with
        | some w => if w ≥ 0 && w.toNat < lb.size then cut := some w.toNat
        | none => pure ()
      if addr == a1 then
        /- lcpy(linebuf, cursor, LBSIZE): the C string that starts at
           `cursor` — it ends at the NUL just stored if that lies at or
           behind `cursor`, else at the end of the line. -/
        let cu := match (← cursor.get) with
          | some cu => cu.toNat
          | none => 0
        let e := match cut with
          | some k => if cu ≤ k then k else lb.size
          | none => lb.size
        /- the two stores are made one after the other, as in C, so that
           the memory image of `linebuf` gets the NUL at `wcursor` too -/
        match cut with
        | some k => linebuf.set (lb.extract 0 k)
        | none => pure ()
        linebuf.set (lcpy (lb.extract cu e) (← LBSIZE.get))
      else
        match cut with
        | some k => linebuf.set (lb.extract 0 k)
        | none => pure ()
    YANKline
    addr := addr + 1
  rbflush
  killed
  linebuf.set (lcpy savelb (← LBSIZE.get))

/-! ex_temp.c:700 `kshift()`. -/
forward_impl kshift := do
  KILLreg 57
  let mut i : Int := 56
  while i ≥ 48 do
    /- copy(mapreg(i+1), mapreg(i), sizeof (struct strreg)); -/
    let dst ← mapreg (i + 1)
    let src ← getReg (← mapreg i)
    modReg dst fun _ => src
    i := i - 1

/-! ex_temp.c:710 `YANKline()`. -/
forward_impl YANKline := do
  let lb ← linebuf.get
  let rp ← rbuf.get
  /- the characters delivered by the loop: the line up to its NUL (or an
     embedded newline), then a newline -/
  let e := TempFile.scanEol lb
  let total := e + 1
  let mut pos : Nat := 0
  while pos < total do
    if (← rnleft.get) == 0 then
      let nb ← REGblk
      (rbufRef rp).modify fun d => setS16 d 2 nb
      rbflush
      rblock.set (getS16 (← (rbufRef rp).get) 2)
      (rbufRef rp).modify fun d => setS16 d 2 0
      let rb ← rblock.get
      (rbufRef rp).modify fun d => setS16 d 0 rb
      rnleft.set (RBTEXTSZ : Nat)
      rbufcp.set (rp, RBTEXT)
    let (sel, p) ← rbufcp.get
    let room := (← rnleft.get).toNat
    let n := min (total - pos) room
    /- of these `n` characters the last one is the final newline iff the
       chunk reaches `total` -/
    let fromLine := if pos + n == total then n - 1 else n
    (rbufRef sel).modify fun d =>
      let d := lb.copySlice pos d p fromLine
      if fromLine < n then d.set! (p + fromLine) 10 else d
    rbufcp.set (sel, p + n)
    rnleft.set ((room - n : Nat) : Int)
    pos := pos + n
  if (← rnleft.get) != 0 then
    let (sel, p) ← rbufcp.get
    (rbufRef sel).modify fun d => d.set! p 0

/-! ex_temp.c:737 `rbflush()`. -/
forward_impl rbflush := do
  let sp ← strp.get
  if (← rblock.get) == 0 then
    return
  regio (← rblock.get) .write
  let rb ← rblock.get
  let nl ← rnleft.get
  modReg sp fun r =>
    { r with rg_first := if r.rg_first == 0 then rb else r.rg_first, rg_last := rb, rg_nleft := nl }

/-! ex_temp.c:752 `regbuf(c, buf, buflen)` — register `c` to a char buffer of
size `buflen`.  `c` is a `char` in C.

UB notes: the newline behind a line and the final NUL are stored without the
bounds check (a register of exactly `buflen` bytes overruns the caller's
buffer by two bytes in C; the port returns the string and records how far
the stores went in `regbufEnd`, REF-UB-FIX3-1), and `p--` on an
empty partial-line register would step before the buffer (the port returns
the empty string). -/
forward_impl regbuf := fun c buflen => do
  /- conversion of the argument to `char` -/
  let c8 := c % 256
  let c : Int := if c8 ≥ 128 then c8 - 256 else c8
  rbuf.set .regrbuf
  rnleft.set 0
  rblock.set 0
  rnext.set (← getReg (← mapreg c)).rg_first
  regbufEnd.set 0
  if (← rnext.get) == 0 then
    error (b!"Nothing in register %c") #[.chr c]
  let mut p := ByteArray.empty
  let mut toolong := false
  while (← getREG) == 0 do
    let lb ← linebuf.get
    let n := cstrlenFrom lb 0
    if n > 0 && p.size + n > buflen then
      /- C stored the text bytes up to `buf[buflen - 1]` (when `p` was
         still below it) before the check failed. -/
      regbufEnd.set (max p.size buflen)
      error (b!"Register too long@to fit in memory")
    p := p ++ lb.extract 0 n
    -- lean-vi 1.0.6 (D-082): the newline is checked as well: from index 2056 on it
    -- would change the stack-protector canary of `cmdmac`/`vmain` (REF-UB-V39-1, FIX3).
    -- It is not stored; the loop goes on, so that a later line with text still gets
    -- the check above, and the error comes after `getDOT`.
    if p.size ≥ 2056 then
      toolong := true
    else
      p := p.push 10
  if (← partreg c) then
    p := p.extract 0 (p.size - 1)
  regbufEnd.set p.size
  getDOT
  -- lean-vi 1.0.6 (D-082): the message the original gives later for such a register
  -- (in vi `macpush`'s, ex_vget.c:736; for `@` in ex none, it ran the text).
  if toolong then
    if buflen < BUFSIZ then
      error (b!"Macro too long@ - maybe recursive?")
    else
      error (b!"Register too long@to fit in memory")
  return p

end Vi
