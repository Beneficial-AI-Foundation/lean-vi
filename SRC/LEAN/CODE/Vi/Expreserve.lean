/-
Port of `expreserve.c` (reference: Heirloom ex/vi,
`oracle/resolved/expreserve.c`), the helper that copies an editor temp file
into the preserve directory and mails the owner.

It is called in two ways: by the editor with no arguments and the standard
input open (read/write) on the temp file (`:preserve`, hangup), and with an
argument (conventionally `-a`) to preserve the entire contents of `/var/tmp`
(root only, e.g. at boot).

This is a separate program in the reference with its own copy of the
temp-file header definition, so — as a documented exception to
docs/PORTING.md §1 — everything lives in the namespace `Vi.Expreserve` and
the module imports only the foundation.

`errno` is modelled explicitly (`perror(pattern)` after a short write prints a
stale value), see `CODE/Vi/Exrecover.lean`.  Undefined behaviour of the reference
and the decisions taken: `docs/notes/helpers-port.md`.
-/
import CODE.Vi.Basic
import CODE.Vi.Sys
import CODE.Vi.CStr
import CODE.Vi.Config
import CODE.Vi.Core.TempFile

namespace Vi.Expreserve

/-! ### constants -/

/-- expreserve.c:118 `BUFSIZ` — `LINE_MAX` (2048); the `<stdio.h>` value is
undefined first. -/
def BUFSIZ : Nat := 2048
/-- expreserve.c:144 `TMP`. -/
def TMP : ByteArray := b!"/var/tmp"
/-- expreserve.c:153 `LBLKS`. -/
def LBLKS : Nat := 900
/-- expreserve.c:157 `FNSIZE` — `_POSIX_PATH_MAX` (256). -/
def FNSIZE : Nat := 256
/-- expreserve.c:163 `HBLKS` — `1 + (FNSIZE + LBLKS * sizeof(bloc)) / BUFSIZ` = 2. -/
def HBLKS : Nat := 2
/-- `sizeof (struct header)` (`Time` 0..8, `Uid` 8..12, `Flines` 12..16,
`Savedfile` 16..272, `Blocks` 272..2072). -/
def HSIZE : Nat := 2072

/-! ### state -/

/-- `errno` of the C program. -/
initialize errno : Cell Int ← Cell.new 0

/-- expreserve.c:192 `H` — raw image of `struct header`. -/
initialize H : Cell ByteArray ← Cell.new (ByteArray.mk (Array.replicate 2072 0))

/-- expreserve.c:264 `pattern` — `PRESERVEDIR "/Exa`XXXXXXXXXX"`: name of the
copy; the X's become the process number, the letters make it unique. -/
initialize pattern : Cell ByteArray ←
  Cell.new (Vi.Config.PRESERVEDIR ++ b!"/Exa`XXXXXXXXXX")

/-- expreserve.c:343 `reenter` (function-local `static` of `copyout`). -/
initialize reenter : Cell Int ← Cell.new 0

/-! ### C library and system-call layer (records `errno` like the C program) -/

/-- `exit(code)`.  The only stdio stream with buffered data is the mail pipe,
which `notify` closes itself, so `_exit` is equivalent. -/
def exit (code : Nat) : ViM α := do
  discard <| Sys.exitNow code.toUInt32
  throw (.exit code.toUInt8)

/-- A C `int` file descriptor as the adapter's argument. -/
@[inline] def fdU (fd : Int) : UInt32 := (Int32.ofInt fd).toUInt32

/-- Convert an adapter result (`-errno` on failure) to the C convention. -/
def rcI (rc : Int32) : ViM Int := do
  if rc < 0 then
    errno.set (-(rc.toInt))
    return -1
  return rc.toInt

def c_open (path : ByteArray) (flags : UInt32) (mode : UInt32 := 0) : ViM Int := do
  rcI (← Sys.openRaw path flags mode)

def c_close (fd : Int) : ViM Int := do
  rcI (← Sys.close (fdU fd))

def c_chdir (path : ByteArray) : ViM Int := do
  rcI (← Sys.chdir path)

def c_unlink (path : ByteArray) : ViM Int := do
  rcI (← Sys.unlink path)

def c_chown (path : ByteArray) (uid gid : Nat) : ViM Int := do
  rcI (← Sys.chown path uid.toUInt32 gid.toUInt32)

/-- `stat(path, &st)`: `none` (and `errno`) on failure. -/
def c_stat (path : ByteArray) : ViM (Option Sys.Stat) := do
  match ← Sys.stat path with
  | .ok st => return some st
  | .error e =>
    errno.set e.toInt
    return none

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

/-- `perror(s)`: `s: strerror(errno)\n` on fd 2. -/
def perror (s : ByteArray) : ViM Unit := do
  let e ← errno.get
  let msg ← Sys.strerror e.toNat.toUInt32
  let out := if s.size == 0 then msg ++ b!"\n" else s ++ b!": " ++ msg ++ b!"\n"
  discard <| Sys.write 2 out 0 out.size.toUSize

/-- `fprintf(stderr, text)` (stderr is unbuffered: one `write`). -/
def eprint (text : ByteArray) : ViM Unit := do
  discard <| c_write 2 text text.size

/-- Terminate like the reference does when it dereferences the NULL pointer
returned by `ctime` (year overflows `int`): death by SIGSEGV. -/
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
  -- ctime's own errno store (expreserve.c:300: tzset ENOENT for a TZ naming a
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
fields the editor encoded (`Header.timeOf_encode` …). -/

/-- Little-endian unsigned value of `n` bytes at `off` (`CODE.Vi.Core.TempFile`). -/
@[inline] def leGet (b : ByteArray) (off n : Nat) : Nat := TempFile.leGet b off n

/-- `H.Time` (`time_t`). -/
def H_Time : ViM Int := return Header.timeOf (← H.get)
/-- `H.Uid` (`uid_t`). -/
def H_Uid : ViM Nat := return Header.uidOf (← H.get)
/-- `H.Flines` (`bbloc` = `int`). -/
def H_Flines : ViM Int := return Header.flinesOf (← H.get)
/-- `H.Blocks[i]` (`bloc` = `short`). -/
def H_Blocks (i : Nat) : ViM Int := return Header.blockOf (← H.get) i
/-- `H.Savedfile` as a C string (an unterminated name runs on into
`H.Blocks`, helpers-port.md UB-3). -/
def H_Savedfile : ViM ByteArray := return Header.savedfileOf (← H.get)

/-- `read(fd, (char *) &H, sizeof H)`: a short read overwrites the front of
`H`, as in C. -/
def readH (fd : Int) : ViM Int := do
  let (rc, data) ← c_read fd HSIZE
  if rc > 0 then
    H.modify fun h => data.copySlice 0 h 0 data.size
  return rc

/-! ### expreserve.c -/

/-- Argument of the `printf`-style calls (`%s` is the only conversion the
program uses). -/
inductive Arg where
  | s (v : ByteArray)

/-- The text a `printf`-family call produces for `fmt`. -/
def format (fmt : ByteArray) (args : Array Arg) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let mut ai := 0
  let mut i := 0
  while i < fmt.size do
    let c := fmt[i]!
    if c == 37 && i + 1 < fmt.size && fmt[i + 1]! == 115 then
      match (args[ai]? : Option Arg) with
      | some (Arg.s v) => out := out ++ v
      | none => pure ()
      ai := ai + 1
      i := i + 2
    else
      out := out.push c
      i := i + 1
  return out

/-- `popen(cmd, "w")` as the C library does it: `sh -c -- cmd` with the read
end of a pipe as its standard input (everything else is inherited — including
fd 1, which is the preserve file).  Returns the child's pid and the write end
of the pipe, or `none` when the pipe or the process cannot be created. -/
def popen (cmd : ByteArray) : ViM (Option (Int × Int)) := do
  let (rc, rfd, wfd) ← Sys.pipe
  if rc < 0 then
    errno.set (-(rc.toInt))
    return none
  let pid ← Sys.fork
  if pid < 0 then
    errno.set (-(pid.toInt))
    discard <| Sys.close rfd
    discard <| Sys.close wfd
    return none
  if pid == 0 then
    if rfd != 0 then
      discard <| Sys.dup2 rfd 0
      discard <| Sys.close rfd
    discard <| Sys.close wfd
    discard <| Sys.execv b!"/bin/sh" #[b!"sh", b!"-c", b!"--", cmd]
    discard <| Sys.exitNow 127
  discard <| Sys.close rfd
  return some (pid.toInt, wfd.toNat)

/-- `pclose(mf)`: flush the stream buffer `text` (the whole message: the
stream was given a buffer larger than any message, so it reaches the pipe in
one `write` here), close the pipe and wait for the command. -/
def pclose (pid wfd : Int) (text : ByteArray) : ViM Unit := do
  let mut off : Nat := 0
  while off < text.size do
    let rc ← Sys.write (fdU wfd) text off.toUSize (text.size - off).toUSize
    if rc <= 0 then
      errno.set (-(rc.toInt))
      break
    off := off + rc.toInt.toNat
  discard <| c_close wfd
  repeat
    let (rc, _) ← Sys.waitpid (Int32.ofInt pid).toUInt32 0
    if rc < 0 && rc == -Sys.EINTR then
      continue
    if rc < 0 then
      errno.set (-(rc.toInt))
    break

/-- expreserve.c:271 `notify` — notify user `uid` that his file `fname` has
been saved (by mail through `/bin/mail`).  `flag` says how the editor
croaked. -/
def notify (uid : Nat) (fname : ByteArray) (flag : Bool) (time : Int) : ViM Unit := do
  let (found, pw_name) ← Sys.getpwuidNameRaw uid.toUInt32
  if found == 0 then
    return
  let hostname ← Sys.unameNodename
  let timestamp := (← ctime time).extract 0 16   -- blast from seconds on
  discard <| Sys.setenv b!"MAILRC" b!"/dev/null"
  let cmd := ctrunc (format b!"/bin/mail %s" #[.s pw_name]) (BUFSIZ - 1)
  discard <| Sys.setuid (← Sys.getuid).toUInt32
  let some (pid, wfd) ← popen cmd
    | return
  -- setbuf(mf, cmd): everything below stays in the stream buffer until pclose
  let mut mf := ByteArray.empty
  /-
   -	flag says how the editor croaked:
   - "the editor was killed" is perhaps still not an ideal error message.
   - Usually, either it was forcably terminated or the phone was hung up,
   - but we don't know which.
   -/
  let croak := ctrunc (if flag then b!"the system went down" else b!"the editor was killed") 127
  let mut fname := fname
  if cget fname 0 == 0 then
    fname := b!"LOST"
    mf := mf ++ b!"Subject: editor saved ``LOST''\n"
    mf := mf ++ b!"You were editing a file without a name\n"
    mf := mf ++ format b!"at <%s> on the machine ``%s'' when %s.\n"
      #[.s timestamp, .s hostname, .s croak]
    mf := mf ++ b!"Since the file had no name, it has been named \"LOST\".\n"
  else
    mf := mf ++ format b!"Subject: editor saved ``%s''\n" #[.s fname]
    mf := mf ++ format b!"You were editing the file \"%s\"\n" #[.s fname]
    mf := mf ++ format b!"at <%s> on the machine ``%s''\n" #[.s timestamp, .s hostname]
    mf := mf ++ format b!"when %s.\n" #[.s croak]
  mf := mf ++ b!"\nYou can retrieve most of your changes to this file\n"
  mf := mf ++ b!"using the \"recover\" command of the editor.\n"
  mf := mf ++ format b!"An easy way to do this is to give the command \"vi -r %s\".\n" #[.s fname]
  mf := mf ++ b!"This method also works using \"ex\" and \"edit\".\n"
  pclose pid wfd mf

/-- expreserve.c:592 `mkdigits` — blast the last 10 characters of `pattern`
to be the process number. -/
def mkdigits : ViM Unit := do
  let mut i : Int := (← Sys.getpid).toInt
  let mut p ← pattern.get
  let mut cp := p.size
  let mut j := 10
  while j > 0 do
    cp := cp - 1
    p := p.set! cp ((i % 10).toNat ||| 48).toUInt8
    i := i / 10
    j := j - 1
  pattern.set p

/-- expreserve.c:613 `mknext` — make the name in `pattern` unique by
clobbering up to two alphabetic characters into a sequence of the form 'aa',
'ab', etc. -/
def mknext : ViM Unit := do
  let mut cp ← pattern.get
  let mut dcp := cp.size - 1
  while 48 ≤ cget cp dcp && cget cp dcp ≤ 57 do
    dcp := dcp - 1
  repeat
    if cget cp dcp == 122 then
      cp := cp.set! dcp 97
      if cget cp (dcp - 1) == 122 then
        eprint b!"Can't find a name\t"
      else
        cp := cp.set! (dcp - 1) (cget cp (dcp - 1) + 1)
    else
      cp := cp.set! dcp (cget cp dcp + 1)
    pattern.set cp
    if (← c_stat cp).isNone then break

/-- expreserve.c:339 `copyout` — copy file `name` into the preserve
directory.  If `name` is `none`, then do the standard input.  We make some
checks on the input to make sure it is really an editor temporary, generate a
name for the file, and finally copy the file. -/
def copyout (name : Option ByteArray) : ViM Int := do
  /-
   - The first time we put in the digits of our process number at the end of
   - the pattern.
   -/
  if (← reenter.get) == 0 then
    mkdigits
    reenter.modify (· + 1)

  /-
   - If a file name was given, make it the standard input if possible.
   -/
  if let some nm := name then
    discard <| c_close 0
    /-
     - Need read/write access for arcane reasons (see below).
     -/
    if (← c_open nm Sys.O_RDWR) < 0 then
      return -1

  let format_ : ViM Int := do
    if name.isNone then
      eprint b!"Buffer format error\t"
    return -1

  /-
   - Get the header block.
   -/
  discard <| c_lseek 0 0
  if (← readH 0) != HSIZE then
    return ← format_

  /-
   - Consistency checsks so we don't copy out garbage.
   -/
  if (← H_Flines) < 0 then
    return ← format_
  if (← H_Blocks 0) != HBLKS || (← H_Blocks 1) != HBLKS + 1 then
    return ← format_
  if name.isNone then
    -- (nested: `getuid` is only called for the standard input, as in C)
    if (← H_Uid) != (← Sys.getuid).toUInt32.toNat then
      return ← format_
  if (← c_lseek 0 0) != 0 then
    return ← format_

  /-
   - If no name was assigned to the file, then give it the name LOST, by
   - putting this in the header.
   -/
  if cget (← H.get) 16 == 0 then
    H.modify fun h => (b!"LOST".push 0).copySlice 0 h 16 5
    discard <| c_write 0 (← H.get) HSIZE
    H.modify fun h => h.set! 16 0
    discard <| c_lseek 0 0

  /-
   - File is good.  Get a name and create a file for the copy.
   -/
  mknext
  discard <| c_close 1
  let pat ← pattern.get
  if (← c_open pat
        (Sys.O_CREAT ||| Sys.O_EXCL ||| Sys.O_WRONLY ||| Sys.O_TRUNC ||| Sys.O_NOFOLLOW)
        0o600) < 0 then
    if name.isNone then
      perror pat
    return 1

  /-
   - Make the target be owned by the owner of the file.
   -/
  discard <| c_chown pat (← H_Uid) 0

  /-
   - Copy the file.
   -/
  repeat
    let (i, buf) ← c_read 0 BUFSIZ
    if i < 0 then
      if name.isSome then
        perror b!"Buffer read error"
      discard <| c_unlink pat
      return -1
    if i == 0 then
      if let some nm := name then
        discard <| c_unlink nm
      notify (← H_Uid) (← H_Savedfile) name.isSome (← H_Time)
      return 0
    if (← c_write 1 buf i.toNat) != i then
      if name.isNone then
        perror pat
      discard <| c_unlink pat
      return -1
  return -1

/-- expreserve.c:197 `main`.  Returns the status of the final `return 0`;
the other paths leave through `exit`. -/
def main (argv : Array ByteArray) : ViM Int := do
  let argc := argv.size

  /-
   - If only one argument, then preserve the standard input.
   -/
  if argc == 1 then
    if (← copyout none) != 0 then
      exit 1
    exit 0

  /-
   - If not super user, then can only preserve standard input.
   -/
  if (← Sys.getuid) != 0 then
    eprint b!"NOT super user\n"
    exit 1

  /-
   - ... else preserve all the stuff in /var/tmp, removing it as we go.
   -/
  if (← c_chdir TMP) < 0 then
    perror TMP
    exit 1

  -- tf = opendir("."): the descriptor is held until closedir so that
  -- descriptor numbers are allocated as in the C program; the names are
  -- read at once
  let tf ← c_open b!"." (0o4000 ||| 0o200000 ||| 0o2000000)
  if tf < 0 then
    perror TMP
    exit 1
  let (rc, ents) ← Sys.readdir b!"."
  if rc < 0 then
    errno.set (-(rc.toInt))
    perror TMP
    exit 1
  for d_name in ents do
    /- Ex temporaries must begin with Ex. -/
    if cget d_name 0 != 69 || cget d_name 1 != 120 then
      continue
    let some stbuf ← c_stat d_name
      | continue
    if stbuf.mode &&& Sys.S_IFMT != Sys.S_IFREG then
      continue
    /-
     - Save the bastard.
     -/
    discard <| copyout (some d_name)
  discard <| c_close tf
  return 0

/-- Process entry: undo what the Lean runtime start-up changed in the process
state a C program — and the mail command it starts — would have inherited
untouched (the SIGPIPE disposition, which the runtime sets to "ignore";
standard descriptors that were closed), run `main`, and terminate with its
status. -/
def run : IO UInt32 := do
  if (← Sys.initialSigmode Sys.SIGPIPE) == 0 then
    discard <| Sys.signal Sys.SIGPIPE .dfl
  -- descriptors 0-2 that were closed when the program was started are closed
  -- again (the adapter parks them on /dev/null while the runtime starts)
  discard <| Sys.restoreClosedStdio
  let argv ← Sys.argv
  match ← (main argv).toBaseIO with
  | .ok c =>
    discard <| Sys.exitNow (Int32.ofInt c).toUInt32
    return 0
  | .error (.exit c) =>
    discard <| Sys.exitNow c.toUInt32
    return c.toUInt32
  | .error _ =>
    discard <| Sys.exitNow 70
    return 70

end Vi.Expreserve
