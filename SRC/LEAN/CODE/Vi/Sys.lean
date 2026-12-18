/-
Typed declarations of the native OS adapter (`SRC/NATIVE/lvplat.c`).

Conventions: every call that can fail returns a signed result where a
negative value is `-errno`.  Paths, environment values and all file data are
`ByteArray`s (never `String`): Unix names and editor text are bytes.
-/
import CODE.Vi.Basic

namespace Vi.Sys

/-! ### errno values and flags used by the engine (Linux x86-64) -/
def EPERM : Int32 := 1
def ENOENT : Int32 := 2
def EINTR : Int32 := 4
def EIO : Int32 := 5
def ENXIO : Int32 := 6
def E2BIG : Int32 := 7
def EBADF : Int32 := 9
def ECHILD : Int32 := 10
def EAGAIN : Int32 := 11
def ENOMEM : Int32 := 12
def EACCES : Int32 := 13
def EEXIST : Int32 := 17
def ENOTDIR : Int32 := 20
def EISDIR : Int32 := 21
def EINVAL : Int32 := 22
def ENFILE : Int32 := 23
def EMFILE : Int32 := 24
def ETXTBSY : Int32 := 26
def EFBIG : Int32 := 27
def ENOSPC : Int32 := 28
def EROFS : Int32 := 30
def EPIPE : Int32 := 32
def ENAMETOOLONG : Int32 := 36
def ELOOP : Int32 := 40

def O_RDONLY : UInt32 := 0
def O_WRONLY : UInt32 := 1
def O_RDWR : UInt32 := 2
def O_CREAT : UInt32 := 0o100
def O_EXCL : UInt32 := 0o200
def O_TRUNC : UInt32 := 0o1000
def O_APPEND : UInt32 := 0o2000
def O_NOFOLLOW : UInt32 := 0o400000

def SEEK_SET : UInt32 := 0
def SEEK_CUR : UInt32 := 1
def SEEK_END : UInt32 := 2

def S_IFMT : Nat := 0o170000
def S_IFDIR : Nat := 0o040000
def S_IFCHR : Nat := 0o020000
def S_IFBLK : Nat := 0o060000
def S_IFREG : Nat := 0o100000
def S_IFIFO : Nat := 0o010000
def S_IFLNK : Nat := 0o120000
def S_IFSOCK : Nat := 0o140000

def R_OK : UInt32 := 4
def W_OK : UInt32 := 2
def X_OK : UInt32 := 1
def F_OK : UInt32 := 0

def SIGHUP : UInt32 := 1
def SIGINT : UInt32 := 2
def SIGQUIT : UInt32 := 3
def SIGILL : UInt32 := 4
def SIGTRAP : UInt32 := 5
def SIGABRT : UInt32 := 6
def SIGBUS : UInt32 := 7
def SIGFPE : UInt32 := 8
def SIGKILL : UInt32 := 9
def SIGSEGV : UInt32 := 11
def SIGPIPE : UInt32 := 13
def SIGALRM : UInt32 := 14
def SIGTERM : UInt32 := 15
def SIGCHLD : UInt32 := 17
def SIGCONT : UInt32 := 18
def SIGSTOP : UInt32 := 19
def SIGTSTP : UInt32 := 20
def SIGTTIN : UInt32 := 21
def SIGTTOU : UInt32 := 22
def SIGXFSZ : UInt32 := 25
def SIGWINCH : UInt32 := 28

/-! ### files -/
@[extern "lv_open"] opaque openRaw (path : @& ByteArray) (flags : UInt32) (mode : UInt32) : IO Int32
@[extern "lv_close"] opaque close (fd : UInt32) : IO Int32
/-- `(rc, data)`: `rc` = byte count, 0 at EOF, `-errno` on error. -/
@[extern "lv_read"] opaque read (fd : UInt32) (n : USize) : IO (Int32 × ByteArray)
/-- Write `len` bytes of `data` starting at `off`; count or `-errno`. -/
@[extern "lv_write"] opaque write (fd : UInt32) (data : @& ByteArray) (off : USize) (len : USize) : IO Int32
@[extern "lv_lseek"] opaque lseek (fd : UInt32) (off : Int64) (whence : UInt32) : IO Int64
/-- `pread(fd, buf, n, pos)`: like `read`, at file offset `pos`, without moving the descriptor's
offset.  Only the filter-writer child uses it (`Vi.ExTemp.blkio`). -/
@[extern "lv_pread"] opaque pread (fd : UInt32) (n : USize) (pos : Int64) : IO (Int32 × ByteArray)
/-- `pwrite(fd, data, len, pos)`: write the first `len` bytes of `data` at file offset `pos`. -/
@[extern "lv_pwrite"] opaque pwrite (fd : UInt32) (data : @& ByteArray) (len : USize) (pos : Int64) : IO Int32
@[extern "lv_stat"] opaque statRaw (path : @& ByteArray) : IO (Int32 × Array Nat)
@[extern "lv_lstat"] opaque lstatRaw (path : @& ByteArray) : IO (Int32 × Array Nat)
@[extern "lv_fstat"] opaque fstatRaw (fd : UInt32) : IO (Int32 × Array Nat)
@[extern "lv_unlink"] opaque unlink (path : @& ByteArray) : IO Int32
@[extern "lv_chdir"] opaque chdir (path : @& ByteArray) : IO Int32
@[extern "lv_rmdir"] opaque rmdir (path : @& ByteArray) : IO Int32
@[extern "lv_chmod"] opaque chmod (path : @& ByteArray) (mode : UInt32) : IO Int32
@[extern "lv_mkdir"] opaque mkdir (path : @& ByteArray) (mode : UInt32) : IO Int32
@[extern "lv_access"] opaque access (path : @& ByteArray) (mode : UInt32) : IO Int32
@[extern "lv_link"] opaque link (src : @& ByteArray) (dst : @& ByteArray) : IO Int32
@[extern "lv_rename"] opaque rename (src : @& ByteArray) (dst : @& ByteArray) : IO Int32
@[extern "lv_getcwd"] opaque getcwd : IO (Int32 × ByteArray)
@[extern "lv_fsync"] opaque fsync (fd : UInt32) : IO Int32
@[extern "lv_dup"] opaque dup (fd : UInt32) : IO Int32
@[extern "lv_dup2"] opaque dup2 (fd : UInt32) (newfd : UInt32) : IO Int32
@[extern "lv_umask"] opaque umask (mask : UInt32) : IO Int32
@[extern "lv_isatty"] opaque isatty (fd : UInt32) : IO Bool
/-- `isatty(3)` with its `errno` side effect: 1 if a terminal, else `-errno`
(ENOTTY, EBADF; 0 if the library stored nothing). -/
@[extern "lv_isatty_rc"] opaque isattyRc (fd : UInt32) : IO Int32
@[extern "lv_pipe"] opaque pipeRaw : IO (Int32 × Nat)
@[extern "lv_ttyname"] opaque ttyname (fd : UInt32) : IO (Int32 × ByteArray)
@[extern "lv_readdir"] opaque readdir (path : @& ByteArray) : IO (Int32 × Array ByteArray)

/-- Result of `stat`-family calls. -/
structure Stat where
  dev : Nat
  ino : Nat
  mode : Nat
  nlink : Nat
  uid : Nat
  gid : Nat
  rdev : Nat
  size : Nat
  blksize : Nat
  blocks : Nat
  atime : Nat
  mtime : Nat
  ctime : Nat
  mtimeNsec : Nat
  deriving Inhabited, Repr

private def mkStat (a : Array Nat) : Stat :=
  { dev := a[0]!, ino := a[1]!, mode := a[2]!, nlink := a[3]!, uid := a[4]!, gid := a[5]!,
    rdev := a[6]!, size := a[7]!, blksize := a[8]!, blocks := a[9]!, atime := a[10]!,
    mtime := a[11]!, ctime := a[12]!, mtimeNsec := a[13]! }

/-- `stat(2)`: `.ok st` or `.error errno` (positive errno). -/
def stat (path : ByteArray) : IO (Except Int32 Stat) := do
  let (rc, a) ← statRaw path
  return if rc < 0 then .error (-rc) else .ok (mkStat a)

def lstat (path : ByteArray) : IO (Except Int32 Stat) := do
  let (rc, a) ← lstatRaw path
  return if rc < 0 then .error (-rc) else .ok (mkStat a)

def fstat (fd : UInt32) : IO (Except Int32 Stat) := do
  let (rc, a) ← fstatRaw fd
  return if rc < 0 then .error (-rc) else .ok (mkStat a)

/-- `pipe(2)`: `(rc, readFd, writeFd)`. -/
def pipe : IO (Int32 × UInt32 × UInt32) := do
  let (rc, packed) ← pipeRaw
  return (rc, (packed >>> 32).toUInt32, (packed % 4294967296).toUInt32)

/-! ### environment, identity, time -/
/-- `(1, value)` when set, `(0, empty)` otherwise. -/
@[extern "lv_getenv"] opaque getenvRaw (name : @& ByteArray) : IO (Int32 × ByteArray)
@[extern "lv_setenv"] opaque setenv (name : @& ByteArray) (value : @& ByteArray) : IO Int32
/-- Raw `argv`, including `argv[0]`. -/
@[extern "lv_argv"] opaque argv : IO (Array ByteArray)
@[extern "lv_getpid"] opaque getpid : IO Int32
@[extern "lv_getppid"] opaque getppid : IO Int32
@[extern "lv_getuid"] opaque getuid : IO Int32
@[extern "lv_geteuid"] opaque geteuid : IO Int32
@[extern "lv_getgid"] opaque getgid : IO Int32
@[extern "lv_getpwuid_name"] opaque getpwuidNameRaw (uid : UInt32) : IO (Int32 × ByteArray)
@[extern "lv_time"] opaque time : IO Nat
@[extern "lv_ctime"] opaque ctime (t : UInt64) : IO ByteArray
@[extern "lv_sleep_ms"] opaque sleepMs (ms : UInt32) : IO Int32

def getenv (name : String) : IO (Option ByteArray) := do
  let (rc, v) ← getenvRaw name.toUTF8
  return if rc == 1 then some v else none

/-! ### processes -/
@[extern "lv_fork"] opaque fork : IO Int32
/-- Returns only on failure (`-errno`). -/
@[extern "lv_execv"] opaque execv (path : @& ByteArray) (argv : @& Array ByteArray) : IO Int32
/-- `wait(2)`: `(pid or -errno, raw status)`. -/
@[extern "lv_wait"] opaque wait : IO (Int32 × UInt32)
@[extern "lv_waitpid"] opaque waitpid (pid : UInt32) (options : UInt32) : IO (Int32 × UInt32)
@[extern "lv_kill"] opaque kill (pid : UInt32) (sig : UInt32) : IO Int32
/-- `_exit(code)`. -/
@[extern "lv_exit"] opaque exitNow (code : UInt32) : IO Int32
/-- D-008 class 1: terminate the process with signal `sig` at default
disposition (the reference dies from SIGSEGV at a fixed point).  Never
returns. -/
@[extern "lv_crash"] opaque crashRaw (sig : UInt32) : IO Int32
/-- D-008 class 1: the reference dies from `sig` (default SIGSEGV) at this
point; the candidate terminates itself the same way.  Never returns. -/
def crash {α : Type} [Inhabited α] (sig : UInt32 := SIGSEGV) : IO α := do
  let _ ← crashRaw sig
  return default
@[extern "lv_getpgrp"] opaque getpgrp : IO Int32
@[extern "lv_tcgetpgrp"] opaque tcgetpgrp (fd : UInt32) : IO Int32
@[extern "lv_tcsetpgrp"] opaque tcsetpgrp (fd : UInt32) (pgrp : UInt32) : IO Int32
@[extern "lv_setpgid"] opaque setpgid (pid : UInt32) (pgrp : UInt32) : IO Int32

/-! ### signals -/
/-- Signal disposition. -/
inductive SigMode where
  | dfl | ign | catch
  deriving Inhabited, BEq, Repr

def SigMode.toUInt32 : SigMode → UInt32
  | .dfl => 0 | .ign => 1 | .catch => 2

def SigMode.ofInt32 (v : Int32) : SigMode :=
  if v == 1 then .ign else if v == 2 then .catch else .dfl

@[extern "lv_signal"] opaque signalRaw (sig : UInt32) (mode : UInt32) : IO Int32
@[extern "lv_signal_query"] opaque signalQueryRaw (sig : UInt32) : IO Int32
/-- Test-and-clear the pending flag of a caught signal. -/
@[extern "lv_sig_take"] opaque sigTake (sig : UInt32) : IO Bool
/-- Has any caught signal arrived since the previous call? (cheap poll) -/
@[extern "lv_sig_any"] opaque sigAny : IO Bool
/-- Peek (without clearing) at the flag `sigAny` reports: a pure probe for
computations that cannot call `pollsig` (the regex NFA, `NfaK.intr`).  The
argument only keeps the compiler from sharing one call between iterations. -/
@[extern "lv_sig_peek"] opaque sigPeek (n : @& Nat) : Bool
@[extern "lv_alarm"] opaque alarm (secs : UInt32) : IO Int32
/-- Block (`how = 0`) or unblock (`how = 1`) a signal. -/
@[extern "lv_sigmask"] opaque sigmask (how : UInt32) (sig : UInt32) : IO Int32

/-- Set a signal's disposition, returning the previous one. -/
def signal (sig : UInt32) (mode : SigMode) : IO SigMode := do
  return SigMode.ofInt32 (← signalRaw sig mode.toUInt32)

def signalQuery (sig : UInt32) : IO SigMode := do
  return SigMode.ofInt32 (← signalQueryRaw sig)

/-! ### terminal -/
/-- `(rc, raw struct termios)`; see `Vi.Termios` for field access. -/
@[extern "lv_tcgetattr"] opaque tcgetattr (fd : UInt32) : IO (Int32 × ByteArray)
@[extern "lv_tcsetattr"] opaque tcsetattr (fd : UInt32) (when : UInt32) (raw : @& ByteArray) : IO Int32
@[extern "lv_cfgetospeed"] opaque cfgetospeed (raw : @& ByteArray) : IO Int32
/-- `(rc, rows <<< 16 ||| cols)` from `TIOCGWINSZ`. -/
@[extern "lv_winsize"] opaque winsizeRaw (fd : UInt32) : IO (Int32 × UInt32)
@[extern "lv_vdisable"] opaque vdisable (fd : UInt32) : IO Int32
/-- 1 readable, 0 timeout, `-errno`; a negative timeout waits forever. -/
@[extern "lv_poll_read"] opaque pollRead (fd : UInt32) (timeoutMs : UInt32) : IO Int32

/-! ### terminal capabilities (termcap emulation of the system library) -/
@[extern "lv_tgetent"] opaque tgetent (name : @& ByteArray) : IO Int32
/-- The `errno` value the library left in the last `tgetent`, -1 if it stored
nothing. -/
@[extern "lv_tgetent_errno"] opaque tgetentErrno : IO Int32
@[extern "lv_tgetflag"] opaque tgetflag (id : @& ByteArray) : IO Int32
@[extern "lv_tgetnum"] opaque tgetnum (id : @& ByteArray) : IO Int32
@[extern "lv_tgetstr"] opaque tgetstrRaw (id : @& ByteArray) : IO (Int32 × ByteArray)
@[extern "lv_tgoto"] opaque tgoto (cap : @& ByteArray) (col : UInt32) (line : UInt32) : IO ByteArray
/-- The bytes `tputs(str, affcnt, putc)` emits with the given `ospeed`/`PC`. -/
@[extern "lv_tputs"] opaque tputs (str : @& ByteArray) (affcnt : UInt32) (ospeed : UInt32) (pc : UInt32) : IO ByteArray

def tgetstr (id : String) : IO (Option ByteArray) := do
  let (rc, v) ← tgetstrRaw id.toUTF8
  return if rc == 1 then some v else none

/-! ### locale primitives -/
/-- `setlocale(LC_CTYPE, "")`; returns `MB_CUR_MAX`. -/
@[extern "lv_setlocale_ctype"] opaque setlocaleCtype : IO Int32
@[extern "lv_setlocale_collate"] opaque setlocaleCollate : IO Int32

/-- Evidence that the process locale has been initialised; the pure
classification primitives take it so they cannot be evaluated early. -/
structure Locale where
  mbCurMax : Nat
  deriving Inhabited, Repr

/-- `mbtowc` on `data[off ..]` limited to `maxlen` bytes (bytes past the end
read as NUL): result `n <<< 32 ||| wc`, `n` being the signed return value. -/
@[extern "lv_mbtowc"] opaque mbtowcRaw (data : @& ByteArray) (off : USize) (maxlen : USize) : UInt64
/-- Clear the flag `mbtowcRaw` sets when its `mbtowc` stores EILSEQ. -/
@[extern "lv_mb_eilseq_reset"] opaque mbEilseqReset : IO Int32
/-- 1 if a `mbtowcRaw` call stored EILSEQ since the last reset (and clear it);
`dep` (unused) orders the read after the computation of its argument. -/
@[extern "lv_mb_eilseq_take"] opaque mbEilseqTake {α : Type} (dep : @& α) : IO Int32
/-- `mbtowc` with its `errno`: bits 0-31 `wc`, 32-47 the result (Int16), 48-63 the
`errno` value it stored (0xffff: none). -/
@[extern "lv_mbtowc_e"] opaque mbtowcE (data : @& ByteArray) (off : USize) (maxlen : USize) : UInt64
@[extern "lv_wctomb"] opaque wctombRaw (wc : UInt32) : ByteArray
@[extern "lv_wcwidth"] opaque wcwidthRaw (wc : UInt32) : UInt32
@[extern "lv_iswclass"] opaque iswclassRaw (cls : UInt8) (wc : UInt32) : Bool
@[extern "lv_isclass"] opaque isclassRaw (cls : UInt8) (c : UInt32) : Bool
/-- `isalpha(c)` (cls 1) / `isdigit(c)` (cls 3) of the C library with an
argument above 255 (MB-014: the reference hands wide characters to the byte
ctype functions; glibc reads past its table - deterministic for the pinned
libc and locale data, reproduced by making the same call). -/
@[extern "lv_isclass_wide"] opaque isclassWide (cls : UInt8) (c : UInt32) : Bool
@[extern "lv_towupper"] opaque towupperRaw (wc : UInt32) : UInt32
@[extern "lv_towlower"] opaque towlowerRaw (wc : UInt32) : UInt32
@[extern "lv_toupper"] opaque toupperRaw (c : UInt32) : UInt32
@[extern "lv_tolower"] opaque tolowerRaw (c : UInt32) : UInt32
@[extern "lv_iswctype_name"] opaque iswctypeNameRaw (name : @& ByteArray) (wc : UInt32) : UInt8
@[extern "lv_btowc"] opaque btowcRaw (c : UInt32) : UInt32

/-! ### primitives used by the exrecover / expreserve helper ports -/
/-- `strerror(3)` text of an errno value. -/
@[extern "lv_strerror"] opaque strerror (errnum : UInt32) : IO ByteArray
/-- `ctime(3)` (static-buffer variant, as the reference helpers call it):
`(1, text with trailing newline)` or `(0, empty)` when `ctime` returns NULL. -/
@[extern "lv_ctime_static"] opaque ctimeStatic (t : UInt64) : IO (Int32 × ByteArray)
/-- errno left by the last `ctimeStatic` (−1: it stored nothing; fix29c). -/
@[extern "lv_ctime_errno"] opaque ctimeErrno : IO Int32
@[extern "lv_chown"] opaque chown (path : @& ByteArray) (uid : UInt32) (gid : UInt32) : IO Int32
@[extern "lv_setuid"] opaque setuid (uid : UInt32) : IO Int32
/-- `uname(2)` nodename. -/
@[extern "lv_uname_nodename"] opaque unameNodename : IO ByteArray
/-- Disposition of a signal inherited at process start, before the Lean
runtime changed it (0 = `SIG_DFL`, 1 = `SIG_IGN`). -/
@[extern "lv_initial_sigmode"] opaque initialSigmode (sig : UInt32) : IO Int32
/-- Would the kernel grant `n` more bytes of private writable memory?
0 or `-errno` (nothing stays mapped). -/
@[extern "lv_vm_probe"] opaque vmProbe (n : UInt64) : IO Int32

/-! ### session queries, incremental multibyte decoding -/
@[extern "lv_getsid"] opaque getsid (pid : UInt32) : IO Int32
@[extern "lv_getpgid"] opaque getpgid (pid : UInt32) : IO Int32
/-- `mbrtowc` on the whole of `data` with a fresh state: `n <<< 32 ||| wc`,
`n` (signed 32-bit) = -2 incomplete, -1 invalid, 0 NUL, else bytes consumed. -/
@[extern "lv_mbrtowc"] opaque mbrtowcRaw (data : @& ByteArray) : UInt64
/-- Standard descriptors (0–2) that were closed when the program started are
parked on `/dev/null` by the adapter before the Lean runtime starts (the
runtime would otherwise occupy them with descriptors of its own).  This closes
the parked ones again — call it first thing in `main` to see the descriptor
table a C program would have seen.  Returns a bit mask of the descriptors
closed (bit n = fd n). -/
@[extern "lv_restore_closed_stdio"] opaque restoreClosedStdio : IO Int32

/-! ### thread set-up -/
/-- Must be the first action of the program's `main`: makes the calling
thread (the one the Lean runtime runs `main` on) the receiver of asynchronous
signals and restores the signal mask the process was started with. -/
@[extern "lv_editor_thread_init"] opaque editorThreadInit : IO Int32

end Vi.Sys
