/-
Port of `exrecover.c` (reference: Heirloom ex/vi, `oracle/resolved/exrecover.c`),
the helper the editor executes for `:recover`, `ex -r file` (as
`exrecover <directory> <file>`, recovered text on stdout, messages on stderr)
and for `ex -r` without a file (`exrecover -r`, the list of saved files on
stderr).

This is a separate program in the reference.  It re-defines many names of the
editor (`getline`, `getblock`, `blkio`, `error`, `syserror`, `putfile`, `H`,
`dot`, …), so — as a documented exception to docs/PORTING.md §1 — everything
lives in the namespace `Vi.Exrecover` and the module imports only the
foundation (`Vi.Basic`, `Vi.Sys`, `Vi.CStr`, `Vi.Config`).

Representation
* `struct header H` is kept as its raw 2072-byte image (`H`), exactly as it is
  read from and compared with the file; the accessors below decode the fields
  (little-endian x86-64 layout, verified with a C probe: `Time` 0..8, `Uid`
  8..12, `Flines` 12..16, `Savedfile` 16..272, `Blocks` 272..2072).
* The line table (memory obtained with `sbrk` in the reference) is the byte
  image `core` of the `line` (32-bit) array; `zero`, `one`, `dot`, `dol`,
  `addr1`, `addr2` are indices into it (`Int`, because `dol` becomes `zero - 1`
  for an empty table).
* `errno` is modelled explicitly: several messages of the reference print a
  *stale* `errno` (a short read does not set it), so every system-call wrapper
  below records failures in the same order as the C program.

Undefined behaviour of the reference and the decisions taken are listed in
`docs/notes/helpers-port.md`; the affected functions point there.
-/
import CODE.Vi.Basic
import CODE.Vi.Sys
import CODE.Vi.CStr
import CODE.Vi.Config
import CODE.Vi.Core.TempFile

namespace Vi.Exrecover

/-! ### constants (ex.h, ex_tune.h, ex_temp.h, exrecover.c) -/

/-- ex.h:238 `BUFSIZ` — `LINE_MAX` (2048): temp-file block size. -/
def BUFSIZ : Nat := 2048
/-- ex_tune.h:118 `FNSIZE` — `_POSIX_PATH_MAX` (256). -/
def FNSIZE : Nat := 256
/-- ex_tune.h:131 `LBLKS`. -/
def LBLKS : Nat := 900
/-- ex_tune.h:132 `HBLKS` — `1 + (FNSIZE + LBLKS * sizeof(bloc)) / BUFSIZ` = 2. -/
def HBLKS : Nat := 2
/-- exrecover.c:116 `MAXNAMLEN` (255, from `<dirent.h>`). -/
def MAXNAMLEN : Nat := 255
/-- exrecover.c:128 `TMP`. -/
def TMP : ByteArray := b!"/var/tmp"
/-- exrecover.c:181 `NENTRY` — limit on the number of printed entries. -/
def NENTRY : Nat := 50
/-- ex_temp.h `BLKMSK`. -/
def BLKMSK : Nat := 0o77777
/-- ex_temp.h `BNDRY`. -/
def BNDRY : Nat := 2
/-- ex_temp.h `INCRMT`. -/
def INCRMT : Nat := 0o2000
/-- ex_temp.h `LBTMSK`. -/
def LBTMSK : Nat := 0o1776
/-- ex_temp.h `NMBLKS`. -/
def NMBLKS : Nat := 0o77770
/-- ex_temp.h `OFFBTS`. -/
def OFFBTS : Nat := 10
/-- ex_temp.h `OFFMSK`. -/
def OFFMSK : Nat := 0o1777
/-- ex_temp.h `SHFT`. -/
def SHFT : Nat := 0
/-- `sizeof (struct header)`. -/
def HSIZE : Nat := 2072
/-- `sizeof (line)`. -/
def LINESZ : Nat := 4
/-- exrecover.c:813 `READ`. -/
def READ : Int := 0
/-- exrecover.c:814 `WRITE`. -/
def WRITE : Int := 1
/-- `<termios.h>` `ICANON`. -/
def ICANON : Nat := 0o2

/-! ### state -/

/-- `errno` of the C program (see the module comment). -/
initialize errno : Cell Int ← Cell.new 0

/-- ex_temp.h:164 `H` — raw image of the temp-file header. -/
initialize H : Cell ByteArray ← Cell.new (ByteArray.mk (Array.replicate 2072 0))
/-- ex.h:385 `file` — working file name (`char file[FNSIZE]`). -/
initialize file : Cell ByteArray ← Cell.new ByteArray.empty
/-- ex.h:403 `linebuf` — the primary line buffer (the line without its NUL). -/
initialize linebuf : Cell ByteArray ← Cell.new ByteArray.empty
/-- ex.h:404 `LBSIZE`. -/
initialize LBSIZE : Cell Int ← Cell.new 0
/-- ex.h:387 `genbuf` — output buffer of `putfile` (`MAXBSIZE` = 2 * `LBSIZE`). -/
initialize genbuf : Cell ByteArray ← Cell.new ByteArray.empty
/-- Byte image of the line table that starts at `fendcore` (ex.h:384). -/
initialize core : Cell ByteArray ← Cell.new ByteArray.empty
/-- ex.h:498 `zero` (index into `core`). -/
initialize zero : Cell Int ← Cell.new 0
/-- ex.h:495 `one`. -/
initialize one : Cell Int ← Cell.new 0
/-- ex.h:494 `dot`. -/
initialize dot : Cell Int ← Cell.new 0
/-- ex.h:493 `dol`. -/
initialize dol : Cell Int ← Cell.new 0
/-- ex.h:491 `addr1`. -/
initialize addr1 : Cell Int ← Cell.new 0
/-- ex.h:492 `addr2`. -/
initialize addr2 : Cell Int ← Cell.new 0
/-- ex.h `io` — file descriptor `putfile` writes to. -/
initialize io : Cell Int ← Cell.new 0
/-- ex.h:376 `dirtcnt`. -/
initialize dirtcnt : Cell Int ← Cell.new 0
/-- ex_tty.h:207 `tty` — raw `struct termios` (60 bytes, zero until
`tcgetattr` succeeds). -/
initialize tty : Cell ByteArray ← Cell.new (ByteArray.mk (Array.replicate 60 0))
/-- ex_temp.h `ichanged`. -/
initialize ichanged : Cell Bool ← Cell.new false
/-- ex_temp.h `iblock` (`bloc`, −1 when `ibuff` is empty). -/
initialize iblock : Cell Int ← Cell.new 0
/-- ex_temp.h `oblock`. -/
initialize oblock : Cell Int ← Cell.new 0
/-- ex_temp.h `ninbuf`. -/
initialize ninbuf : Cell Int ← Cell.new 0
/-- ex_temp.h `nleft`. -/
initialize nleft : Cell Int ← Cell.new 0
/-- ex_temp.h `ibuff`. -/
initialize ibuff : Cell ByteArray ← Cell.new (ByteArray.mk (Array.replicate 2048 0))
/-- ex_temp.h `obuff`. -/
initialize obuff : Cell ByteArray ← Cell.new (ByteArray.mk (Array.replicate 2048 0))

/-- exrecover.c:135 `tfile`. -/
initialize tfile : Cell Int ← Cell.new (-1)
/-- exrecover.c:174 `mydir` — the preserve directory. -/
def mydir : ByteArray := Vi.Config.PRESERVEDIR
/-- exrecover.c:183 `nb` — name of the temp file being examined / recovered
(`char nb[BUFSIZ]`). -/
initialize nb : Cell ByteArray ← Cell.new ByteArray.empty
/-- exrecover.c:184 `vercnt` — number of versions of the file found. -/
initialize vercnt : Cell Int ← Cell.new 0
/-- exrecover.c:510 `bestnb` — name of the best one. -/
initialize bestnb : Cell ByteArray ← Cell.new ByteArray.empty
/-- exrecover.c:511 `besttime` — time at which the best file was saved. -/
initialize besttime : Cell Int ← Cell.new 0
/-- exrecover.c:512 `bestfd` — keeps the best file open so it does not vanish. -/
initialize bestfd : Cell Int ← Cell.new 0
/-- exrecover.c:751 `cntch`. -/
initialize cntch : Cell Int ← Cell.new 0
/-- exrecover.c:751 `cntln`. -/
initialize cntln : Cell Int ← Cell.new 0
/-- exrecover.c:751 `cntodd`. -/
initialize cntodd : Cell Int ← Cell.new 0
/-- exrecover.c:751 `cntnull`. -/
initialize cntnull : Cell Int ← Cell.new 0

/-! ### C library and system-call layer (records `errno` like the C program) -/

/-- `exit(code)`: the reference never buffers output, so `_exit` is
equivalent. -/
def exit (code : Nat) : ViM α := do
  discard <| Sys.exitNow code.toUInt32
  throw (.exit code.toUInt8)

/-- A C `int` file descriptor as the adapter's argument (−1 stays −1). -/
@[inline] def fdU (fd : Int) : UInt32 := (Int32.ofInt fd).toUInt32

/-- Convert an adapter result (`-errno` on failure) to the C convention
(−1 and `errno` set). -/
def rcI (rc : Int32) : ViM Int := do
  if rc < 0 then
    errno.set (-(rc.toInt))
    return -1
  return rc.toInt

def c_open (path : ByteArray) (flags : UInt32) : ViM Int := do
  rcI (← Sys.openRaw path flags 0)

def c_close (fd : Int) : ViM Int := do
  rcI (← Sys.close (fdU fd))

def c_dup (fd : Int) : ViM Int := do
  rcI (← Sys.dup (fdU fd))

def c_chdir (path : ByteArray) : ViM Int := do
  rcI (← Sys.chdir path)

def c_unlink (path : ByteArray) : ViM Int := do
  rcI (← Sys.unlink path)

/-- `read(fd, buf, n)`: the return value and the bytes stored in `buf`. -/
def c_read (fd : Int) (n : Nat) : ViM (Int × ByteArray) := do
  let (rc, data) ← Sys.read (fdU fd) n.toUSize
  return (← rcI rc, data)

/-- `write(fd, data, len)`. -/
def c_write (fd : Int) (data : ByteArray) (len : Nat) : ViM Int := do
  rcI (← Sys.write (fdU fd) data 0 len.toUSize)

/-- `lseek(fd, off, SEEK_SET)`. -/
def c_lseek (fd : Int) (off : Int) : ViM Int := do
  let r ← Sys.lseek (fdU fd) (Int64.ofInt off) Sys.SEEK_SET
  if r < 0 then
    errno.set (-(r.toInt))
    return -1
  return r.toInt

/-- `opendir(name)`: the descriptor the `DIR` occupies until `closedir`
(−1 and `errno` when the directory cannot be opened) and the names `readdir`
will deliver.  The descriptor is held open only so that descriptor numbers
are allocated exactly as in the C program (it matters when the program is
started with standard descriptors closed); the names are read at once. -/
def opendir (name : ByteArray) : ViM (Int × Array ByteArray) := do
  -- O_RDONLY|O_NONBLOCK|O_DIRECTORY|O_CLOEXEC, as the C library opens it
  let fd ← rcI (← Sys.openRaw name (0o4000 ||| 0o200000 ||| 0o2000000) 0)
  if fd < 0 then
    return (-1, #[])
  let (rc, ents) ← Sys.readdir name
  if rc < 0 then
    discard <| Sys.close (fdU fd)
    errno.set (-(rc.toInt))
    return (-1, #[])
  return (fd, ents)

/-- `closedir(dir)`. -/
def closedir (dirfd : Int) : ViM Unit := do
  discard <| rcI (← Sys.close (fdU dirfd))

/-- `strlcpy(dst, src, size)`: the resulting contents of `dst`. -/
def strlcpy (src : ByteArray) (size : Nat) : ByteArray :=
  ctrunc src (size - 1)

/-- `strlcat(dst, src, size)`: the resulting contents of `dst`. -/
def strlcat (dst src : ByteArray) (size : Nat) : ByteArray :=
  if dst.size ≥ size - 1 then dst else ctrunc (dst ++ src) (size - 1)

/-- `perror(s)` of the C library: `s: strerror(errno)\n` on fd 2. -/
def perror (s : ByteArray) : ViM Unit := do
  let e ← errno.get
  let msg ← Sys.strerror e.toNat.toUInt32
  let out := if s.size == 0 then msg ++ b!"\n" else s ++ b!": " ++ msg ++ b!"\n"
  discard <| Sys.write 2 out 0 out.size.toUSize

/-- Terminate like the reference does when it dereferences the NULL pointer
returned by `ctime` (time stamp whose year overflows `int`): death by
SIGSEGV.  The editor treats a signalled helper differently from a non-zero
exit status, so the manner of death is part of the behaviour. -/
def segv : ViM α := do
  discard <| Sys.signal Sys.SIGSEGV .dfl
  discard <| Sys.kill (← Sys.getpid).toUInt32 Sys.SIGSEGV
  -- the signal is delivered asynchronously when the runtime runs `main` on a
  -- secondary thread: wait for it instead of racing it with `exit`
  for _ in [0:100] do
    discard <| Sys.sleepMs 100
  exit 139

/-- `ctime(&t)` (with the trailing newline). -/
def ctime (t : Int) : ViM ByteArray := do
  let (ok, s) ← Sys.ctimeStatic (Int64.ofInt t).toUInt64
  -- ctime's own errno store (exrecover.c:255: tzset ENOENT for a TZ naming a
  -- missing zone; fix29c)
  let ce ← Sys.ctimeErrno
  if ce ≥ 0 then
    errno.set ce.toInt
  if ok == 0 then
    segv
  return s

/-! ### header access

The field accessors of the raw image are `Vi.Header.timeOf` … of
`CODE.Vi.Core.TempFile`; `PROOF.ViProofs.Lemmas.TempFile` proves that they return the
fields the editor encoded (`Header.timeOf_encode` …) and the pointer-block
and `lePut` round trips (`ptrAt_ptrBytes`, `leGet_lePut`). -/

/-- Little-endian unsigned value of `n` bytes at `off` (`CODE.Vi.Core.TempFile`). -/
@[inline] def leGet (b : ByteArray) (off n : Nat) : Nat := TempFile.leGet b off n

/-- Store the low `n` bytes of `v` little-endian at `off` (`CODE.Vi.Core.TempFile`). -/
@[inline] def lePut (b : ByteArray) (off n : Nat) (v : Nat) : ByteArray := TempFile.lePut b off n v

/-- `H.Time` (`time_t`). -/
def H_Time : ViM Int := return Header.timeOf (← H.get)
/-- `H.Uid` (`uid_t`). -/
def H_Uid : ViM Nat := return Header.uidOf (← H.get)
/-- `H.Flines` (`bbloc` = `int`). -/
def H_Flines : ViM Int := return Header.flinesOf (← H.get)
/-- Assign `H.Flines` (wraps like the C `int`). -/
def set_H_Flines (v : Int) : ViM Unit :=
  H.modify fun h => lePut h 12 4 (Int32.ofInt v).toUInt32.toNat
/-- ex_temp.h `savedfile` — `H.Savedfile` as a C string.  An unterminated
name runs on into `H.Blocks` (as it does for `strcmp`/`%s` in the reference);
the string ends at the latest with the header image (helpers-port.md, UB-3). -/
def savedfile : ViM ByteArray := return Header.savedfileOf (← H.get)
/-- ex_temp.h `blocks[b] & BLKMSK`.  For `b >= LBLKS` the reference reads the
zero-initialised globals that follow `H` (helpers-port.md, UB-2): 0. -/
def blocksMasked (b : Nat) : ViM Nat := do
  if b < LBLKS then
    return (Header.blockRawOf (← H.get) b) &&& BLKMSK
  else
    return 0

/-- `read(fd, (char *) &H, sizeof H)`: a short read overwrites the front of
`H`, as in C. -/
def readH (fd : Int) : ViM Int := do
  let (rc, data) ← c_read fd HSIZE
  if rc > 0 then
    H.modify fun h => data.copySlice 0 h 0 data.size
  return rc

/-- `*ip` — entry `i` of the line table (a C `int`). -/
def lineAt (tbl : ByteArray) (i : Nat) : Int32 :=
  (TempFile.ptrAt tbl i).toUInt32.toInt32

/-! ### exrecover.c -/

/-- exrecover.c:158 `struct svfile` — what is remembered about a saved file
for the `-r` listing. -/
structure Svfile where
  /-- `char sf_name[FNSIZE + 1]` -/
  sf_name : ByteArray
  /-- `int sf_lines` -/
  sf_lines : Int
  /-- `char sf_entry[MAXNAMLEN + 1]` -/
  sf_entry : ByteArray
  /-- `time_t sf_time` -/
  sf_time : Int
  deriving Inhabited

/-- Argument of the `printf`-style functions (`%s`, `%d` are the only
conversions the program uses). -/
inductive Arg where
  | s (v : ByteArray)
  | d (v : Int)

/-- The text `vsnprintf(buf, size, fmt, …)` leaves in `buf`. -/
def vsnprintf (size : Nat) (fmt : ByteArray) (args : Array Arg) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let mut ai := 0
  let mut i := 0
  while i < fmt.size do
    let c := fmt[i]!
    if c == 37 && i + 1 < fmt.size then
      let k := fmt[i + 1]!
      if k == 115 || k == 100 then
        match (args[ai]? : Option Arg) with
        | some (Arg.s v) => out := out ++ v
        | some (Arg.d v) => out := out ++ decBytes v
        | none => pure ()
        ai := ai + 1
        i := i + 2
      else if k == 37 then
        out := out.push 37
        i := i + 2
      else
        out := out.push c
        i := i + 1
    else
      out := out.push c
      i := i + 1
  return ctrunc out (size - 1)

/-- exrecover.c:892 `xvfprintf` — the `fp` argument is `xstderr` at every call
site, so it is omitted: format into a `BUFSIZ` buffer and write it to fd 2. -/
def xvfprintf (fmt : ByteArray) (args : Array Arg) : ViM Unit := do
  let buf := vsnprintf BUFSIZ fmt args
  discard <| c_write 2 buf buf.size

/-- exrecover.c:903 `xfprintf` (always on `xstderr`). -/
def xfprintf (fmt : ByteArray) (args : Array Arg := #[]) : ViM Unit :=
  xvfprintf fmt args

/-- exrecover.c:340 `error` — print an error message.  If the terminal on
fd 2 is in canonical mode a newline follows (in RAW mode we are writing for
"vi", a newline would spoil the screen).  Exits with status 1. -/
def error (str : ByteArray) (args : Array Arg := #[]) : ViM α := do
  xvfprintf str args
  let (rc, raw) ← Sys.tcgetattr 2
  if rc < 0 then
    errno.set (-(rc.toInt))
  else
    tty.set raw
  -- tty.c_lflag: offset 12, 4 bytes
  if (leGet (← tty.get) 12 4) &&& ICANON != 0 then
    xfprintf b!"\n"
  exit 1

/-- Size of `struct svfile` in the frozen build (`sizeof svbuf[0]`). -/
def SVFILE_SIZE : Nat := 528

/-- The record `enter` (exrecover.c:482-488) leaves in its `svbuf` slot, as the
listing reads it back.

**Modelled overrun of `sf_name` (BUF-sf_name, REF-UB-FIX6-1, D-008).**
`while ((*cp2++ = *cp++));` (:484-485) copies `savedfile` without a bound.
Only expreserve's own images end the name within 257 bytes (its `Blocks[0..1]
== 2, 3` check); `exrecover -r` lists any `E*` image of the user, whose
unterminated `Savedfile` runs on into `H.Blocks` (at most 2056 bytes: the zero
padding behind `H` ends it, `savedfileOf`).  The frozen layout of the 528-byte
record: `sf_name` @0 (257), padding 257..259, `int sf_lines` @260, `sf_entry`
@264 (256), `time_t sf_time` @520.  `sf_time` and `sf_lines` are stored
first, then the `n` name bytes and their NUL from offset 0 on, then
`sf_entry` (<= 14 bytes of `d_name` + NUL).  So a name of 260..263 bytes
changes the line count, one of 264 bytes or more also the count and the
listed name (264 name bytes followed by the entry name), one of 520 bytes or
more also the time (listing, `qucmp`, and `ctime` == NULL -> SIGSEGV).  Bytes
stored into the following records are overwritten by those records' own
`enter` or never read (`ecount` limits sort and print).  Not modelled: a store
past `svbuf` (`528 * slot + n >= 528 * NENTRY`, only for slots 47..49):
REF-UB-FIX6-1; the candidate then lists as if the table went on. -/
def svfileRecord (time lines : Int) (name fname : ByteArray) : Svfile := Id.run do
  let mut img := ByteArray.mk (Array.replicate SVFILE_SIZE 0)
  img := lePut img 520 8 (Int64.ofInt time).toUInt64.toNat
  img := lePut img 260 4 (Int32.ofInt lines).toUInt32.toNat
  let stored := name.push 0
  img := stored.copySlice 0 img 0 (min stored.size SVFILE_SIZE)
  let ent := (fname.extract 0 14).push 0
  img := ent.copySlice 0 img 264 ent.size
  return { sf_name := cstrFrom img 0
           sf_lines := TempFile.sext 32 (leGet img 260 4)
           sf_entry := cstrFrom img 264
           sf_time := TempFile.sext 64 (leGet img 520 8) }

/-- exrecover.c:452 `enter` — enter a new file into the saved file
information.  `fp` is the index into `svbuf` (`fp - count` is `&svbuf[0]`). -/
def enter (svbuf : Array Svfile) (fp : Nat) (fname : ByteArray) (count : Nat) :
    ViM (Array Svfile) := do
  let mut fp := fp
  if count >= NENTRY then
    /-
     - My god, a huge number of saved files.  Trash the oldest as the most
     - useless.  (I wonder if this code has ever run?)
     -/
    let base := fp - count
    let fl := base + NENTRY - 1
    let mut curtime := svbuf[fl]!.sf_time
    let mut f := fl
    repeat
      f := f - 1
      if !(f > base) then break
      if svbuf[f]!.sf_time < curtime then
        curtime := svbuf[f]!.sf_time
    f := fl
    repeat
      f := f - 1
      if !(f > base) then break
      if svbuf[f]!.sf_time == curtime then break
    fp := f
  /-
   - Gotcha.
   -/
  let e := svfileRecord (← H_Time) (← H_Flines) (← savedfile) fname
  if fp < svbuf.size then
    return svbuf.set! fp e
  else
    return svbuf.push e

/-- exrecover.c:496 `qucmp` — sort the entries first by file name, then by
modify time (newest first). -/
def qucmp (p1 p2 : Svfile) : Int :=
  let t := cstrcmp p1.sf_name p2.sf_name
  if t != 0 then t
  else if p1.sf_time > p2.sf_time then -1
  else if p1.sf_time < p2.sf_time then 1 else 0

/-- `qsort(&svbuf[0], ecount, sizeof svbuf[0], qucmp)`.  The C library of the
frozen build (glibc 2.39) sorts with a stable merge sort; any stable sort
gives the same permutation, an insertion sort is used here. -/
def qsort (a : Array Svfile) : Array Svfile := Id.run do
  let mut out : Array Svfile := #[]
  for x in a do
    let mut i := out.size
    while i > 0 && qucmp out[i - 1]! x > 0 do
      i := i - 1
    out := (out.extract 0 i).push x ++ out.extract i out.size
  return out

/-- exrecover.c:354 `listfiles` — list the files saved for the invoking user
in directory `dirname` (on stderr). -/
def listfiles (dirname : ByteArray) : ViM Unit := do
  /-
   - Open /usr/preserve, and go there to make things quick.
   -/
  let (dir, ents) ← opendir dirname
  if dir < 0 then
    perror dirname
    return
  if (← c_chdir dirname) < 0 then
    perror dirname
    return
  xfprintf b!"%s:\n" #[.s dirname]

  /-
   - Look at the candidate files in /usr/preserve.
   -/
  let mut svbuf : Array Svfile := #[]
  let mut fp : Nat := 0
  let mut ecount : Nat := 0
  for d_name in ents do
    if cget d_name 0 != 69 then
      continue
    /-
     - Name begins with E; open it and make sure the uid in the header is
     - our uid.  If not, then don't bother with this file, it can't be ours.
     -/
    let f ← c_open d_name Sys.O_RDONLY
    if f < 0 then
      continue
    if (← readH f) != HSIZE then
      discard <| c_close f
      continue
    discard <| c_close f
    if (← Sys.getuid).toUInt32.toNat != (← H_Uid) then
      continue
    /-
     - Saved the day!
     -/
    svbuf ← enter svbuf fp d_name ecount
    fp := fp + 1
    ecount := ecount + 1
  closedir dir

  /-
   - If any files were saved, then sort them and print them out.
   -/
  if ecount == 0 then
    xfprintf b!"No files saved.\n"
    return
  -- More than NENTRY entries make the reference sort and print memory beyond
  -- `svbuf` (helpers-port.md, UB-1); only the NENTRY real entries are used.
  let sorted := qsort (svbuf.extract 0 (min ecount NENTRY))
  for e in sorted do
    let cp ← ctime e.sf_time
    xfprintf b!"On %s at " #[.s (cp.extract 0 10)]
    xfprintf (cp.extract 11 16)
    xfprintf b!" saved %d lines of file \"%s\"\n" #[.d e.sf_lines, .s e.sf_name]

/-- exrecover.c:625 `yeah` — given a candidate file to be recovered, see if
it is really an editor temporary and of this user and the file specified. -/
def yeah (name : ByteArray) : ViM Bool := do
  tfile.set (← c_open name Sys.O_RDWR)
  if (← tfile.get) < 0 then
    return false
  let nope : ViM Bool := do
    discard <| c_close (← tfile.get)
    return false
  if (← readH (← tfile.get)) != HSIZE then
    return ← nope
  if cstrcmp (← savedfile) (← file.get) != 0 then
    return ← nope
  if (← Sys.getuid).toUInt32.toNat != (← H_Uid) then
    return ← nope
  /-
   - This is old and stupid code, which puts a word LOST in the header
   - block, so that lost lines can be made to point at it.
   -/
  discard <| c_lseek (← tfile.get) (BUFSIZ * HBLKS - 8)
  discard <| c_write (← tfile.get) (b!"LOST".push 0) 5
  return true

/-- exrecover.c:573 `searchdir` — search for the file in directory
`dirname`. -/
def searchdir (dirname : ByteArray) : ViM Unit := do
  let (dir, ents) ← opendir dirname
  if dir < 0 then
    return
  for d_name in ents do
    if cget d_name 0 != 69 then
      continue
    /-
     - Got a file in the directory starting with E...  Save a consed up name
     - for the file to unlink later, and check that this is really a file we
     - are looking for.
     -/
    nb.set (strlcpy dirname BUFSIZ)
    nb.modify fun n => strlcat n b!"/" BUFSIZ
    nb.modify fun n => strlcat n d_name BUFSIZ
    if (← yeah (← nb.get)) then
      /-
       - Well, it is the file we are looking for.  Is it more recent than
       - any version we found before?
       -/
      if (← H_Time) > (← besttime.get) then
        /-
         - A winner.
         -/
        discard <| c_close (← bestfd.get)
        bestfd.set (← c_dup (← tfile.get))
        besttime.set (← H_Time)
        bestnb.set (strlcpy (← nb.get) BUFSIZ)
      /-
       - Count versions so user can be told there are ``yet more pages to
       - be turned''.
       -/
      vercnt.modify (· + 1)
    discard <| c_close (← tfile.get)
  closedir dir

/-- exrecover.c:520 `findtmp` — look for a file, both in the users directory
option value (i.e. usually /var/tmp) and in the preserve directory.  Want to
find the newest so we search on and on. -/
def findtmp (dir : ByteArray) : ViM Unit := do
  /-
   - No name or file so far.
   -/
  bestnb.set ByteArray.empty
  bestfd.set (-1)

  /-
   - Search the users "directory" option and, if we can get there, the
   - preserve directory.
   -/
  searchdir dir
  if (← c_chdir mydir) == 0 then
    searchdir mydir
  if (← bestfd.get) != -1 then
    /-
     - Gotcha.  Put the file (which is already open) in the file used by
     - the temp file routines, and save its name for later unlinking.
     -/
    tfile.set (← bestfd.get)
    nb.set (strlcpy (← bestnb.get) BUFSIZ)
    discard <| c_lseek (← tfile.get) 0

    /-
     - Gotta be able to read the header or fall through to lossage.
     -/
    if (← readH (← tfile.get)) == HSIZE then
      return

  /-
   - Extreme lossage...
   -/
  error b!" File not found"

/-- exrecover.c:651 `preserve` — stub that satisfies the editor's sources. -/
def preserve : ViM Int :=
  return 0

/-- exrecover.c:671 `scrapbad` — find the true end of the scratch file, and
``LOSE'' lines which point into thin air.  Lines which are lost are replaced
with a pointer to the text LOST so they are easy to find. -/
def scrapbad : ViM Unit := do
  let tf ← tfile.get
  -- ignore(fstat(tfile, &stbuf)); `tfile` is open here, fstat cannot fail
  let size : Nat ← match ← Sys.fstat (fdU tf) with
    | .ok st => pure st.size
    | .error e => do errno.set e.toInt; pure 0
  let maxt0 : Nat := (size >>> SHFT) ||| (BNDRY - 1)
  -- Since 1.0.3 a deliberate difference: the original masks (`& BLKMSK`) where this
  -- takes the minimum.  `size >> OFFBTS` is about twice the number of blocks (a block
  -- has 2,048 bytes), so from 33,554,432 bytes on the mask gave a block before the
  -- end of the text, and the lines behind it were reported as lost.  The search
  -- below goes down from here, so a start behind the end of the file does no harm.
  let mut bno : Int := (min (maxt0 >>> OFFBTS) BLKMSK : Nat)
  let mut cnt : Int := 0

  /-
   - Look for a null separating two lines in the temp file; if last line was
   - split across blocks, then it is lost if the last block is.
   -/
  let mut found := false
  while !found && bno > 0 do
    discard <| c_lseek tf ((BUFSIZ * (bno.toNat &&& BLKMSK) : Nat) : Int)
    let (rc, bk) ← c_read tf BUFSIZ
    cnt := rc
    while cnt > 0 do
      cnt := cnt - 1
      if cget bk cnt.toNat == 0 then
        found := true
        break
    if !found then
      bno := bno - 1

  /-
   - Magically calculate the largest valid pointer in the temp file, consing
   - it up from the block number and the count.
   -/
  -- ((bno << OFFBTS) | (cnt >> SHFT)) & ~1; cnt is −1 after a failed read
  let maxt : Int :=
    if cnt < 0 then -2
    else
      -- Since 1.0.3 a deliberate difference: `cnt` can be up to 2,047, but a pointer has
      -- ten bits for the offset in its block, so in a block with an odd number the
      -- original's `|` loses bit 10 of `cnt` and gives an end before lines that are
      -- there.  A zero byte at 1,024 or later comes after every start in the block, so
      -- all of them count.  The result is never smaller than the original's.
      let orig := (bno.toNat <<< OFFBTS) ||| (cnt.toNat >>> SHFT)
      let whole := (bno.toNat <<< OFFBTS) ||| min (cnt.toNat >>> SHFT) OFFMSK
      ((max orig whole &&& (0xFFFFFFFE : Nat) : Nat) : Int)

  /-
   - Now cycle through the line pointers, trashing the Lusers.
   -/
  let zeroI ← zero.get
  let oneI ← one.get
  let dolI ← dol.get
  let mut was : Int := 0
  let mut bad : Int := 0
  let mut tbl ← core.modifyGet fun t => (t, ByteArray.empty)
  let mut ip := oneI
  while ip <= dolI do
    if (lineAt tbl ip.toNat).toInt > maxt then
      if was == 0 then
        was := ip - zeroI
      tbl := lePut tbl (LINESZ * ip.toNat) LINESZ ((HBLKS * BUFSIZ - 8) >>> SHFT)
    else if was != 0 then
      if bad == 0 then
        xfprintf b!" [Lost line(s):"
      xfprintf b!" %d" #[.d was]
      if (ip - 1) - zeroI > was then
        xfprintf b!"-%d" #[.d ((ip - 1) - zeroI)]
      bad := bad + 1
      was := 0
    ip := ip + 1
  core.set tbl
  if was != 0 then
    if bad == 0 then
      xfprintf b!" [Lost line(s):"
    xfprintf b!" %d" #[.d was]
    if dolI - zeroI != was then
      xfprintf b!"-%d" #[.d (dolI - zeroI)]
    bad := bad + 1
  if bad != 0 then
    xfprintf b!"]"

/-- exrecover.c:874 `syserror`. -/
def syserror : ViM α := do
  dirtcnt.set 0
  discard <| c_write 2 b!" " 1
  let e ← errno.get
  error b!"%s" #[.s (← Sys.strerror e.toNat.toUInt32)]

/-- exrecover.c:796 `wrerror`. -/
def wrerror : ViM α :=
  syserror

/-- exrecover.c:803 `clrstats`. -/
def clrstats : ViM Unit := do
  ninbuf.set 0
  cntch.set 0
  cntln.set 0
  cntnull.set 0
  cntodd.set 0

/-- Which temp-file buffer a `getblock` result points into. -/
inductive Buf where
  | ibuff
  | obuff

/-- The `iofcn` argument of `blkio` (`read` or `write`). -/
inductive IoFcn where
  | read
  | write

/-- exrecover.c:865 `blkio` — transfer block `b` of the temp file from/to
`buf`. -/
def blkio (b : Int) (buf : Buf) (iofcn : IoFcn) : ViM Unit := do
  let tf ← tfile.get
  let r := match buf with
    | .ibuff => ibuff
    | .obuff => obuff
  discard <| c_lseek tf ((((Int32.ofInt b).toUInt32.toNat &&& BLKMSK) * BUFSIZ : Nat) : Int)
  match iofcn with
  | .read =>
    let (rc, data) ← c_read tf BUFSIZ
    if rc > 0 then
      r.modify fun old => data.copySlice 0 old 0 data.size
    if rc != BUFSIZ then
      syserror
  | .write =>
    if (← c_write tf (← r.get) BUFSIZ) != BUFSIZ then
      syserror

/-- exrecover.c:834 `getblock` — the buffer holding the text that temp-file
address `atl` points at and the offset of that text in it (the C function
returns the pointer `buf + off`); sets `nleft`. -/
def getblock (atl : Int32) (iof : Int) : ViM (ByteArray × Nat) := do
  let bno : Int := (((atl >>> 10) &&& 0o77777 : Int32)).toInt
  let off : Int := (((atl <<< 0) &&& 0o1776 : Int32)).toInt
  if bno >= NMBLKS then
    error b!" Tmp file too large"
  nleft.set (BUFSIZ - off)
  if bno == (← iblock.get) then
    ichanged.modify (· || iof != 0)
    return (← ibuff.get, off.toNat)
  if bno == (← oblock.get) then
    return (← obuff.get, off.toNat)
  if iof == READ then
    if (← ichanged.get) then
      blkio (← iblock.get) .ibuff .write
    ichanged.set false
    iblock.set bno
    blkio bno .ibuff .read
    return (← ibuff.get, off.toNat)
  if (← oblock.get) >= 0 then
    blkio (← oblock.get) .obuff .write
  oblock.set bno
  return (← obuff.get, off.toNat)

/-- exrecover.c:817 `getline` — fetch the line at temp-file address `tl` into
`linebuf`.  The reference copies without a bound (a line of a damaged file
that is longer than `LBSIZE` overruns the heap, helpers-port.md UB-4); here
`linebuf` simply holds the whole line. -/
def getline (tl : Int32) : ViM Unit := do
  let mut lb := ByteArray.emptyWithCapacity 4096
  let (b0, p0) ← getblock tl READ
  let mut buf := b0
  let mut bp := p0
  let mut nl ← nleft.get
  let mut tl : Int32 := tl &&& ~~~(0o1777 : Int32)
  repeat
    let c := cget buf bp
    bp := bp + 1
    if c == 0 then break
    lb := lb.push c
    nl := nl - 1
    if nl == 0 then
      tl := tl + 0o2000
      let (b1, p1) ← getblock tl READ
      buf := b1
      bp := p1
      nl ← nleft.get
  linebuf.set lb

/-- exrecover.c:757 `putfile` — write lines `addr1`..`addr2` to `io`
("stolen mercilessly from ex").  `genbuf` is flushed after the first
`BUFSIZ` bytes and then whenever it holds `MAXBSIZE` bytes. -/
def putfile (_unused : Int) : ViM Unit := do
  let mut a1 ← addr1.get
  let a2 ← addr2.get
  clrstats
  cntln.set (a2 - a1 + 1)
  if (← cntln.get) == 0 then
    return
  let maxbsize := (2 * (← LBSIZE.get)).toNat
  let fd ← io.get
  let mut nib : Int := BUFSIZ
  -- `fp - genbuf` is `gen.size`
  let mut gen := ByteArray.emptyWithCapacity maxbsize
  repeat
    getline (lineAt (← core.get) a1.toNat)
    a1 := a1 + 1
    let lb ← linebuf.get
    let mut lp := 0
    repeat
      nib := nib - 1
      if nib < 0 then
        nib := gen.size
        if (← c_write fd gen nib.toNat) != nib then
          wrerror
        cntch.modify (· + nib)
        nib := maxbsize - 1
        gen := ByteArray.emptyWithCapacity maxbsize
      let c := cget lb lp
      lp := lp + 1
      if c == 0 then
        gen := gen.push 10
        break
      gen := gen.push c
    if !(a1 <= a2) then break
  nib := gen.size
  if (← c_write fd gen nib.toNat) != nib then
    wrerror
  cntch.modify (· + nib)
  genbuf.set gen

/-- exrecover.c:206 `main`. -/
def main (argv : Array ByteArray) : ViM Unit := do
  let argc := argv.size

  -- linebuf = calloc(LBSIZE = BUFSIZ<4096?4096:BUFSIZ, …); genbuf = calloc(MAXBSIZE, …)
  LBSIZE.set (if BUFSIZ < 4096 then 4096 else BUFSIZ)
  linebuf.set ByteArray.empty
  genbuf.set ByteArray.empty

  /-
   - Initialize as though the editor had just started.
   -/
  core.set ByteArray.empty
  zero.set 0
  dot.set 0
  dol.set 0
  one.set 1
  iblock.set (-1)
  oblock.set (-1)

  /-
   - If given only a -r argument, then list the saved files.
   -/
  if argc == 2 && cstrcmp argv[1]! b!"-r" == 0 then
    listfiles mydir
    listfiles TMP
    exit 0
  if argc != 3 then
    error b!" Wrong number of arguments to exrecover"

  file.set (strlcpy argv[2]! FNSIZE)

  /-
   - Search for this file.
   -/
  findtmp argv[1]!

  /-
   - Got (one of the versions of) it, write it back to the editor.
   -/
  let cp ← ctime (← H_Time)
  xfprintf b!" [Dated: %s" #[.s (cp.extract 0 19)]
  let vc ← vercnt.get
  xfprintf (if vc > 1 then b!", newest of %d saved]" else b!"]") #[.d vc]
  set_H_Flines ((← H_Flines) + 1)

  /-
   - Allocate space for the line pointers from the temp file.
   - `sbrk(H.Flines * sizeof (line))`: a negative count is a request to
   - shrink the break below its start, which the kernel ignores and the C
   - library reports as success (helpers-port.md, UB-5); a positive one is
   - checked against the kernel with a probe mapping of the same size.
   -/
  let fl0 ← H_Flines
  if fl0 > 0 then
    let rc ← Sys.vmProbe (fl0.toNat * LINESZ).toUInt64
    if rc < 0 then
      errno.set (-(rc.toInt))
      /-
       - Good grief.
       -/
      error b!" Not enough core for lines"

  /-
   - Now go get the blocks of seek pointers which are scattered throughout
   - the temp file, reconstructing the incore line pointers at point of
   - crash.
   -/
  let tf ← tfile.get
  let mut b : Nat := 0
  while (← H_Flines) > 0 do
    let fl ← H_Flines
    discard <| c_lseek tf (((← blocksMasked b) * BUFSIZ : Nat) : Int)
    let i : Nat := if fl < (BUFSIZ / LINESZ : Nat) then fl.toNat * LINESZ else BUFSIZ
    let (rc, data) ← c_read tf i
    if rc > 0 then
      core.modify fun t => t ++ data
    if rc != i then
      perror (← nb.get)
      exit 1
    dot.modify (· + (i / LINESZ : Nat))
    set_H_Flines (fl - (i / LINESZ : Nat))
    b := b + 1
  dot.modify (· - 1)
  dol.set (← dot.get)

  /-
   - Sigh... due to sandbagging some lines may really not be there.
   - Find and discard such.  This shouldn't happen much.
   -/
  scrapbad

  /-
   - Now if there were any lines in the recovered file write them to the
   - standard output.
   -/
  if (← dol.get) > (← zero.get) then
    addr1.set (← one.get)
    addr2.set (← dol.get)
    io.set 1
    putfile 0

  /-
   - Trash the saved buffer.  (Not when its name is relative: we may have
   - chdir'ed.)
   -/
  if cget (← nb.get) 0 == 47 then
    discard <| c_unlink (← nb.get)

  /-
   - Adieu.
   -/
  exit 0

/-- Process entry: undo what the Lean runtime start-up changed in the process
state a C program would have inherited untouched (the SIGPIPE disposition,
which the runtime sets to "ignore"; standard descriptors that were closed),
run `main`, and terminate with its status. -/
def run : IO UInt32 := do
  if (← Sys.initialSigmode Sys.SIGPIPE) == 0 then
    discard <| Sys.signal Sys.SIGPIPE .dfl
  -- descriptors 0-2 that were closed when the program was started are closed
  -- again (the adapter parks them on /dev/null while the runtime starts)
  discard <| Sys.restoreClosedStdio
  let argv ← Sys.argv
  match ← (main argv).toBaseIO with
  | .ok _ =>
    discard <| Sys.exitNow 0
    return 0
  | .error (.exit c) =>
    discard <| Sys.exitNow c.toUInt32
    return c.toUInt32
  | .error _ =>
    discard <| Sys.exitNow 70
    return 70

end Vi.Exrecover
