/-
Port of `ex_io.c` (reference: `oracle/resolved/ex_io.c`).

File input/output, source, preserve and recover: file name parsing
(`filename`, `getargs`, `gglob`, `getone`), reading (`rop`, `rop2`, `rop3`,
`getfile`), writing (`wop`, `putfile`), the `source` command, mode lines, and
the multibyte helpers `mbtowi`, `widthok`, `GETWC`.

Representation notes
* Descriptor shuffling (`close(0); open(fil, …)`, `close(1); dup(pvec[1])`)
  is written exactly as in the reference with the same system calls, so the
  lowest free descriptor rule yields the same layout as in the C program.
  The glob child keeps, as in the reference, `tfile` and the write end of the
  pipe open on their original descriptors; their *numbers* equal the
  reference's only if the editor's own descriptors are allocated from 3
  upwards (a property of the OS adapter/runtime, not of this module).
* `read`/`write` interrupted by a caught signal (the native layer installs
  handlers without `SA_RESTART`) are poll points (PORTING.md §5): the pending
  handlers run and the call is repeated, which is what `SA_RESTART` does in
  the reference when the handler returns.  Completed calls poll as well.
* `genbuf` as i/o buffer (`getfile`, `putfile`): the block transferred
  replaces the start of the cell and the bytes behind it stay, like `read`
  into / stores through the C buffer.
* `getargs` builds `"echo " + words` locally and stores `genbuf` once at the
  end: every way out of its loop other than the normal one is an `error`,
  which overwrites `genbuf` with the message text (`mesg`).
* `firstpat` is held by value (`Vi.G.Argv`).  In C it points into the
  function-static `fpatbuf` of `getargs`; the cell `fpat_alias` records that
  so that a later, failing `+pattern` parse changes a still pending
  `firstpat` exactly as it does in C.
* `struct glob`: the argument strings are kept by value in `Glob.argv`; the
  cell is updated word by word, so an error in the middle of `gglob` leaves
  the words completed so far (and their count), as in C.
-/
import CODE.Vi.Basic
import CODE.Vi.Sys
import CODE.Vi.CStr
import CODE.Vi.Core.Fixes
import CODE.Vi.G
import CODE.Vi.H.ExAddr
import CODE.Vi.H.ExCmds
import CODE.Vi.H.ExCmds2
import CODE.Vi.H.ExCmdsub
import CODE.Vi.H.ExGet
import CODE.Vi.H.ExIo
import CODE.Vi.H.ExPut
import CODE.Vi.H.ExSubr
import CODE.Vi.H.ExTemp
import CODE.Vi.H.ExUnix
import CODE.Vi.H.ExVadj
import CODE.Vi.H.ExVput
import CODE.Vi.H.Printf

namespace Vi

/-- Character constant as a C `int`. -/
@[inline] private def ch (c : Char) : Int := c.toNat

/-- A byte read through a C `char *` (signed `char` on the frozen platform)
converted to `int`. -/
@[inline] private def schar (b : UInt8) : Int :=
  if b ≥ 128 then (b.toNat : Int) - 256 else (b.toNat : Int)

/-- The byte a C `int` leaves when stored into a `char`. -/
@[inline] private def tochar (c : Int) : UInt8 := (c % 256).toNat.toUInt8

/-- C `int` file descriptor as the adapter's `UInt32` (−1 stays an invalid
descriptor, as in C). -/
@[inline] private def fdU (fd : Int) : UInt32 := fd.toInt32.toUInt32

/-- `close(fd)`, result ignored as in the reference. -/
@[inline] private def cclose (fd : Int) : ViM Unit :=
  discard <| Sys.close (fdU fd)

/-- `dup(fd)`, result ignored as in the reference (the lowest free descriptor
is the one just closed). -/
@[inline] private def cdup (fd : Int) : ViM Unit :=
  discard <| Sys.dup (fdU fd)

/-- `open(path, flags, mode)` as a poll point: an `open` that blocks (a FIFO
without a peer) and is interrupted by a caught signal returns `EINTR` in the
port; the pending handlers run (`onintr` unwinds from here, as the
reference's handler longjmps out of the blocked `open`) and the call is
repeated, which is what `SA_RESTART` does in the reference when the handler
returns.  Result as `Sys.openRaw`. -/
private partial def openio (path : ByteArray) (flags mode : UInt32) : ViM Int32 := do
  let fd ← Sys.openRaw path flags mode
  if fd == -Sys.EINTR then
    pollsig
    openio path flags mode
  else
    return fd

/-- `read(io, buf, n)` with the poll-point handling described in the module
comment.  Result `(rc, data)` as `Sys.read`; a failure is recorded in
`errno`. -/
private partial def readio (n : Nat) : ViM (Int32 × ByteArray) := do
  let r ← Sys.read (fdU (← io.get)) n.toUSize
  pollsig
  if r.1 == -Sys.EINTR then
    readio n
  else
    if r.1 < 0 then
      errno.set (-r.1).toInt
    return r

/-- `write(io, data, data.size)` with the poll-point handling described in
the module comment.  Result: count or `-errno` (recorded in `errno`). -/
private partial def writeio (data : ByteArray) : ViM Int32 := do
  let rc ← Sys.write (fdU (← io.get)) data 0 data.size.toUSize
  pollsig
  if rc == -Sys.EINTR then
    writeio data
  else
    if rc < 0 then
      errno.set (-rc).toInt
    return rc

/-- The block size computation of ex_io.c:491-497 and 811-817:
`bsize = st_blksize` of `io` unless `fstat` fails or it exceeds `LBSIZE` or
is not positive. -/
private def setbsize : ViM Unit := do
  let lb ← LBSIZE.get
  match ← Sys.fstat (fdU (← io.get)) with
  | .error e =>
    errno.set e.toInt
    bsize.set lb
  | .ok statb =>
    if statb.blksize > lb then
      bsize.set lb
    else
      bsize.set statb.blksize
      if statb.blksize == 0 then
        bsize.set lb

/-! ### Following remember where . was in the previous file for return on
file switching (ex_io.c:96-98). -/

/-- ex_io.c:96 `altdot` — line number of dot in the alternate file. -/
initialize altdot : Cell Int ← Cell.new 0

/-- ex_io.c:97 `oldadot` — `altdot` as it was before the current command. -/
initialize oldadot : Cell Int ← Cell.new 0

/-- ex_io.c:98 `wasalt` — the file being edited is the previous alternate
file (C `bool`; only 0/1 is ever stored). -/
initialize wasalt : Cell Bool ← Cell.new false

/-- ex_io.c:101 `cntch` — count of characters on unit io. -/
initialize cntch : Cell Int ← Cell.new 0

/-- ex_io.c:102 `cntln` — count of lines on unit io. -/
initialize cntln : Cell Int ← Cell.new 0

/-- ex_io.c:103 `cntnull` — count of nulls on unit io. -/
initialize cntnull : Cell Int ← Cell.new 0

/-! ex_io.c:114 `filename` — parse file name for command encoded by comm.
If comm is E then command is doomed and we are parsing just so user won't
have to retype the name. -/
forward_impl filename := fun comm => do
  let mut c := comm
  let d ← getchar
  if (← endcmd d) then
    if cget (← savedfile.get) 0 == 0 && comm != ch 'f' then
      error b!"No file|No current filename"
    file.set (lcpy (← savedfile.get) FNSIZE)
    let ia ← isalt.get
    wasalt.set (if ia > 0 then ia - 1 != 0 else false)
    isalt.set 0
    oldadot.set (← altdot.get)
    if c == ch 'e' || c == ch 'E' then
      altdot.set (← lineDOT)
    if d == EOF then
      ungetchar d
  else
    ungetchar d
    getone
    eol
    if cget (← savedfile.get) 0 == 0 && c != ch 'E' && c != ch 'e' then
      c := ch 'e'
      edited.set false
    wasalt.set (eq (some (← file.get)) (some (← altfile.get)))
    oldadot.set (← altdot.get)
    if c == ch 'f' || c == ch 'e' then
      if c == ch 'f' then
        edited.set false
      -- fall into ...
      if cget (← savedfile.get) 0 != 0 then
        altdot.set (← lineDOT)
        altfile.set (lcpy (← savedfile.get) FNSIZE)
      savedfile.set (lcpy (← file.get) FNSIZE)
    else
      if cget (← file.get) 0 != 0 then
        if c != ch 'E' then
          altdot.set (← lineDOT)
        altfile.set (lcpy (← file.get) FNSIZE)
  if ((← hush.get) && comm != ch 'f') || comm == ch 'E' then
    return
  if cget (← file.get) 0 != 0 then
    lprintf b!"\"%s\"" #[.str (cstr (← file.get))]
    if comm == ch 'f' then
      if (← value READONLY) != 0 then
        discard <| ex_printf b!" [Read only]" #[]
      if !(← edited.get) then
        discard <| ex_printf b!" [Not edited]" #[]
      if (← tchng.get) != 0 then
        discard <| ex_printf b!" [Modified]" #[]
    flush
  else
    discard <| ex_printf b!"No file " #[]
  if comm == ch 'f' then
    let mut i ← lineDOL
    if i == 0 then
      i := i + 1
    let ld ← lineDOT
    let ll ← lineDOL
    discard <| ex_printf b!" line %d of %d --%ld%%--"
      #[.int ld, .int ll, .int (Int.tdiv (100 * (← lineDOT)) i)]

/-- ex_io.c:198 `static char fpatbuf[32]` inside `getargs` — storage of the
`+pattern` ("hence limit on :next +/pat").  Always 32 bytes. -/
initialize fpatbuf : Cell ByteArray ← Cell.new ⟨Array.replicate 32 0⟩

/-- Port-only companion of `fpatbuf`: `firstpat`, when it is not null, points
to `&fpatbuf[1]` (ex_io.c:211).  Set when `getargs` assigns `firstpat`; the
only other assignments are those of `main` (before any `getargs`), the reset
in `rop3` and the save/restore in `tagfind`. -/
initialize fpat_alias : Cell Bool ← Cell.new false

/-- `isspace(c)` for a `c` that went through a `char` (ex_io.c:203-208): the
values −128…−2 index the C library's table at the entries that mirror
128…254; −1 is `EOF`. -/
private def isspaceSC (c : Int) : ViM Bool := do
  if c == -1 then
    return false
  isspace (c % 256)

/-! ex_io.c:194 `getargs` — get the argument words for a command into genbuf
expanding `#` and `%`.

`c = *cp++ = getchar()` gives `c` the value of the stored `char`: bytes
≥ 0200 become negative and the byte 0377 compares equal to `EOF`.
When the pattern does not fit, all 32 bytes of `fpatbuf` are in use and a
`firstpat` still pending from an earlier command runs into the memory behind
the buffer in C (UB-IO-3); the port ends it at the end of the buffer. -/
forward_impl getargs := do
  pastwh
  if (← peekchar) == ch '+' then
    let mut cp : Nat := 0
    repeat
      let b := tochar (← getchar)
      fpatbuf.modify (·.set! cp b)
      if (← fpat_alias.get) && (← firstpat.get).isSome then
        firstpat.set (some (cstrFrom (← fpatbuf.get) 1))
      let mut c : Int := schar b
      cp := cp + 1
      if cp ≥ 32 then
        error b!"Pattern too long"
      if c == ch '\\' then
        if (← isspace (← peekchar)) then
          c ← getchar
      if c == EOF || (← isspaceSC c) then
        ungetchar c
        cp := cp - 1
        fpatbuf.modify (·.set! cp 0)
        firstpat.set (some (cstrFrom (← fpatbuf.get) 1))
        fpat_alias.set true
        break
  if (← skipend) then
    return false
  let lbsize ← LBSIZE.get
  let mut gb : ByteArray := b!"echo "
  repeat
    let mut c ← getchar
    if (← endcmd c) then
      ungetchar c
      break
    if c == ch '#' || c == ch '%' then
      let mut fp := ByteArray.empty
      if c == ch '#' then
        fp := cstr (← altfile.get)
        if fp.size == 0 then
          error b!"No alternate filename@to substitute for #"
      else
        fp := cstr (← savedfile.get)
        if fp.size == 0 then
          error b!"No current filename@to substitute for %%"
      -- filexp:
      for b in fp do
        if gb.size > lbsize - 2 then
          error b!"Argument buffer overflow"
        gb := gb.push b
    else
      if c == ch '\\' then
        if any (← peekchar) b!"#%|" then
          c ← getchar
      -- fall into...
      if gb.size > lbsize - 2 then
        error b!"Argument buffer overflow"
      gb := gb.push (tochar c)
  genbuf.set gb
  return true

/-! ex_io.c:270 `gscan` — scan genbuf for shell metacharacters.  Set is union
of v7 shell and csh metas. -/
forward_impl gscan := do
  let gb ← genbuf.get
  for b in gb do
    if b == 0 then
      break
    if cany b b!"~{[*?$`'\"\\" then
      return true
  return false

/-- ex_io.c:366 `struct glob G` — the scratch glob result of `getone`. -/
initialize G : Cell Glob ← Cell.new {}

/-- The `struct glob` selected by a `GlobSel` (C: `&frob`, `&G`). -/
private def globRef : GlobSel → Cell Glob
  | .frob => frob
  | .G => G

/-- `isspace(c)` for `c = ch & TRIM` in `gglob` (ex_io.c:340-341).  In a
multibyte locale a byte ≥ 0200 gives a value far outside the domain of
`isspace` (`ch` is a signed `char`, `TRIM` is `0x6fffffff`): `isspace` reads
the class table about 3.5 GB behind the locale's `LC_CTYPE` mapping, above
the top of the mmap area and below the stack, where nothing is mapped, and
the reference dies with SIGSEGV at this point (UB-IO-2, D-008 class 1, cases
`FIX9.GLOB.MB.*`).  lean-vi 1.0.5 and earlier faulted the same way (`Sys.crash`);
since 1.0.6 (D-082) such a value is not a space. -/
private def glob_isspace (c : Int) : ViM Bool := do
  -- lean-vi 1.0.6 (D-082): a value outside the domain of `isspace` is not a space.
  if c > 255 then
    return false
  isspace c

/-- Store byte `v` at offset `i` of the model of `frob.argspac`. -/
private def spacSet (b : ByteArray) (i : Nat) (v : UInt8) : ByteArray := Id.run do
  if i < b.size then
    return b.set! i v
  let mut b := b
  while b.size < i do
    b := b.push 0
  return b.push v

/-- Store pointer `v` in slot `k` of the model of `frob.argv`. -/
private def ptrSet (a : Array (Option Nat)) (k : Nat) (v : Option Nat) : Array (Option Nat) :=
  Id.run do
    if k < a.size then
      return a.set! k v
    let mut a := a
    while a.size < k do
      a := a.push none
    return a.push v

/-- After a `gglob(&frob)` that did not return normally: if the current
argument list is `frob` itself (`argvIsFrob`), `argv0[i]`, `args0` and `args`
now show whatever the failed call left in the storage they point into. -/
private def frobAliasRefresh : ViM Unit := do
  if !(← argvIsFrob.get) then
    return
  let spac ← frobSpac.get
  let ptrs ← frobPtr.get
  let str (o : Option Nat) : Option ByteArray := o.map (cstrFrom spac ·)
  let n := (← argc0.get).toNat
  let mut v : Array ByteArray := #[]
  for i in [0:n] do
    v := v.push ((str (ptrs.getD i none)).getD ByteArray.empty)
  argv0.set v
  if (← args0.get).isSome then
    args0.set (str (← args0Off.get))
  if (← args.get).isSome then
    args.set (str (← argsOff.get))

/-- Body of `gglob`.  `isFrob`: the structure is `frob`, whose C storage is
modelled byte by byte in `frobSpac`/`frobPtr` (see `Vi.G.Argv`). -/
private def gglob_body (ref : Cell Glob) (isFrob : Bool) : ViM Unit := do
  let mut nleft : Int := NCARGS
  let mut cp : Nat := 0                     -- gp->argspac
  let mut k : Nat := 0                      -- argv - gp->argv
  ref.modify fun g => { g with argc0 := 0, argv := #[] }
  if !(← gscan) then
    let gb := cstr (← genbuf.get)
    let mut v : Nat := 5                    -- strlen("echo ")
    repeat
      while (← isspace (cgetI gb v)) do
        v := v + 1
      if cget gb v == 0 then
        break
      let start := v
      while cget gb v != 0 && !(← isspace (cgetI gb v)) do
        v := v + 1
      let word := gb.extract start v
      if isFrob then
        let cp0 := cp
        let k0 := k
        frobPtr.modify (ptrSet · k0 (some cp0))            -- *argv++ = cp
        frobSpac.modify fun sp => Id.run do
          let mut sp := sp
          for j in [0:word.size] do
            sp := spacSet sp (cp0 + j) word[j]!
          return spacSet sp (cp0 + word.size) 0            -- *cp++ = 0
        cp := cp + word.size + 1
        k := k + 1
      ref.modify fun g => { g with argc0 := g.argc0 + 1, argv := g.argv.push word }
    if isFrob then
      let k0 := k
      frobPtr.modify (ptrSet · k0 none)                    -- *argv = 0
      -- LIM-037 / REF-UB-RV12-1: argv has NARGS+1 slots and argspac follows
      -- it in struct glob, so the terminator of an 854-name list is stored
      -- over argspac[0..8) and empties the first names (deterministic,
      -- RV12.L.L037.SPLIT-854).  The pointer stores of 855+ names are the
      -- excluded, ASLR-dependent domain and are not modelled.
      if k0 == NARGS + 1 then
        frobSpac.modify fun sp => Id.run do
          let mut sp := sp
          for j in [0:8] do
            sp := spacSet sp j 0
          return sp
        let spac ← frobSpac.get
        let ptrs ← frobPtr.get
        ref.modify fun g => { g with argv := (Array.range g.argv.size).map fun i =>
          ((ptrs.getD i none).map (cstrFrom spac ·)).getD ByteArray.empty }
    return
  let (rc, r, w) ← Sys.pipe
  if rc < 0 then
    errno.set (-rc).toInt
    error b!"Can't make pipe to glob"
  let pvec0 : Int := r.toNat
  let pvec1 : Int := w.toNat
  let p ← Sys.fork
  pid.set (if p < 0 then -1 else p.toInt)
  io.set pvec0
  if p < 0 then
    errno.set (-p).toInt
    cclose pvec1
    error b!"Can't fork to do glob"
  if p == 0 then
    cclose 1
    cdup pvec1
    cclose pvec0
    cclose 2                               -- so errors don't mess up the screen
    discard <| Sys.openRaw b!"/dev/null" Sys.O_WRONLY 0
    let e ← Sys.execv (cstr (← svalue SHELL)) #[b!"sh", b!"-c", cstr (← genbuf.get)]
    -- oerrno = errno; close(1); dup(2); errno = oerrno;
    cclose 1
    cdup 2
    errno.set (-e).toInt
    filioerr (cstr (← svalue SHELL))
  cclose pvec1
  let trim ← TRIM.get
  let mut c : Int := 0
  repeat
    let mut word := ByteArray.empty
    if isFrob then
      let cp0 := cp
      let k0 := k
      frobPtr.modify (ptrSet · k0 (some cp0))              -- *argv = cp
    repeat
      let (n, data) ← readio 1
      if n != 1 then
        cclose (← io.get)
        c := -1
      else
        c := schar (cget data 0) &&& trim
      if c ≤ 0 then
        break
      if (← glob_isspace c) then
        break
      word := word.push (tochar c)
      if isFrob then
        let cp0 := cp
        frobSpac.modify (spacSet · cp0 (tochar c))         -- *cp++ = c
        cp := cp + 1
      nleft := nleft - 1
      if nleft ≤ 0 then
        error b!"Arg list too long"
    if word.size != 0 then
      nleft := nleft - 1
      if isFrob then
        let cp0 := cp
        frobSpac.modify (spacSet · cp0 0)                  -- *cp++ = 0
        cp := cp + 1
        k := k + 1                                         -- argv++ (below in C)
      ref.modify fun g => { g with argc0 := g.argc0 + 1, argv := g.argv.push word }
      if (← ref.get).argc0 ≥ NARGS then
        error b!"Arg list too long"
    if !(c ≥ 0) then
      break
  waitfor
  if (← ref.get).argc0 == 0 then
    error b!"No match"

/-! ex_io.c:285 `gglob` — glob the argument words in genbuf, or if no
globbing is implied, just split them up directly.

The direct split has no limit checks in the reference: more than `NARGS`
words or `NCARGS` bytes overflow `gp->argv`/`gp->argspac` (UB-IO-1); the port
stores every word.  In the child the write end of the pipe stays open on its
original descriptor, as in the reference.

`gglob(&frob)` writes into the storage a current argument list made by
`makargs` lives in.  When the call fails ("Arg list too long") the reference
is left with a list whose first entries are the words read so far; the port
models the storage (`frobSpac`, `frobPtr`) and refreshes `argv0`/`args0`/
`args` from it on the way out (`frobAliasRefresh`). -/
forward_impl gglob := fun gp => do
  match gp with
  | .G => gglob_body G false
  | .frob =>
    try
      gglob_body frob true
    catch e =>
      frobAliasRefresh
      throw e

/-! ex_io.c:368 `getone` — parse one filename into file.

With no word at all (`:e "x`: `getargs` succeeds with an empty list and the
direct split stores none) the reference reads `G.argv[-1]`, i.e. the bytes of
`G.argc`/`G.argc0` and the padding before the array, which are all zero: a
null pointer, hence "Missing filename" (confirmed against the reference). -/
forward_impl getone := do
  if !(← getargs) then
    error b!"Missing filename"
  gglob .G
  let g ← G.get
  if g.argc0 > 1 then
    error b!"Ambiguous|Too many file names"
  let str ← match (if g.argc0 ≥ 1 then g.argv[(g.argc0 - 1).toNat]? else none) with
    | some s => pure s
    | none => error b!"Missing filename"
  if str.size > FNSIZE - 4 then
    error b!"Filename too long"
  -- samef:
  file.set (lcpy str FNSIZE)

/-! ex_io.c:390 `samei` — are these two really the same inode? -/
forward_impl samei := fun sp cp => do
  match ← Sys.stat cp with
  | .error e =>
    errno.set e.toInt
    return false
  | .ok stb =>
    if sp.dev != stb.dev then
      return false
    return sp.ino == stb.ino

/-- ex_io.c:407 `static int ovro` inside `rop` — old `value(READONLY)`. -/
initialize ovro : Cell Int ← Cell.new 0

/-- ex_io.c:408 `static int denied` inside `rop` — 1 if READONLY was set due
to file permissions. -/
initialize denied : Cell Bool ← Cell.new false

/-! ex_io.c:404 `rop` — read a file from the world.  C is command, 'e' if
this really an edit (or a recover).

`if (1 || !seenprompt)`: the " [New file]" branch is unconditional for an
edit of a nonexistent file. -/
/-- lean-vi 1.0.6 (D-083): the last edit read (`rop` with `c = 'e'`) stopped before the end
of the file, for example with "Tmp file too large"; `wop` then refuses to write over that
file (the same device and inode as at the read). -/
private initialize partread : Cell (Option (Nat × Nat)) ← Cell.new none

forward_impl rop := fun c => do
  if c == ch 'e' then
    partread.modify (partReadStep · .editStart)
  let fd ← openio (cstr (← file.get)) Sys.O_RDONLY 0
  if fd < 0 then
    io.set (-1)
    errno.set (-fd).toInt
    if c == ch 'e' && -fd == Sys.ENOENT then
      edited.set true
      -- If the user just did "ex foo" he is probably creating a new file.
      -- Don't be an error, since this is ugly, and it screws up the + option.
      -- POSIX.2 specifies that this be done for all "edit" commands, not
      -- just for the first one.
      discard <| ex_printf b!" [New file]" #[]
      noonl
      return
    failed.set 1
    syserror
  io.set fd.toInt
  let stbuf ← match ← Sys.fstat fd.toUInt32 with
    | .error e => do
      errno.set e.toInt
      syserror
    | .ok s => pure s
  let fmt := stbuf.mode &&& Sys.S_IFMT
  if fmt == Sys.S_IFBLK then
    error b!" Block special file"
  else if fmt == Sys.S_IFCHR then
    if (← c_isatty fd.toUInt32) then
      error b!" Teletype"
    if !(← samei stbuf b!"/dev/null") then
      error b!" Character special file"
  else if fmt == Sys.S_IFDIR then
    error b!" Directory"
  else if fmt == Sys.S_IFSOCK then
    error b!" Socket"
  else if fmt == Sys.S_IFIFO then
    error b!" Named pipe"
  if c != ch 'r' then
    if (← value READONLY) != 0 && (← denied.get) then
      setvalue READONLY (← ovro.get)
      denied.set false
    let mut ro := stbuf.mode &&& 0o222 == 0
    if !ro then
      let rc ← Sys.access (cstr (← file.get)) Sys.W_OK
      if rc < 0 then
        errno.set (-rc).toInt
        ro := true
    if ro then
      ovro.set (← value READONLY)
      denied.set true
      setvalue READONLY 1
  if (← value READONLY) != 0 && !(← hush.get) then
    discard <| ex_printf b!" [Read only]" #[]
    flush
  if c == ch 'r' then
    setdot
  else
    setall
  if (← FIXUNDO) && (← inopen.get) != 0 && c == ch 'r' then
    let a := (← addr1.get).getD 0 + 1
    undap2.set a
    setUndap1 a
  if c == ch 'e' then
    partread.modify (partReadStep · (.opened (stbuf.dev, stbuf.ino)))
  rop2
  if c == ch 'e' then
    partread.modify (partReadStep · .finished)
  rop3 c

/-! ex_io.c:483 `rop2` — append the lines of `io` after `addr2`; if the
modelines variable is set, check the first and last five lines of the file
for a mode line.

The loop bounds are C pointers (`first = addr2 + 1`, `last = dot`); they are
`Int`s here because `last` may be below `first`. -/
forward_impl rop2 := do
  deletenone
  clrstats
  let first : Int := ((← addr2.get).getD 0 : Nat) + 1
  setbsize
  discard <| append .getfile ((← addr2.get).getD 0)
  let last : Int := ((← dot.get) : Nat)
  if (← value MODELINES) != 0 then
    let mut a := first
    while a ≤ last do
      if a == first + 5 && last - first > 10 then
        a := last - 4
      getline ((← fendcore.get).getD a.toNat 0)
      checkmodeline (cstr (← linebuf.get))
      pollsig
      a := a + 1

/-! ex_io.c:519 `iostats` — io is finished, close the unit and print
statistics. -/
forward_impl iostats := do
  -- ex_io.c:522 fsync(io): EINVAL on /dev/null, a pipe or a terminal; the
  -- errno stays visible (fix29, `:w /dev/null`, `:r /dev/null`)
  let frc ← Sys.fsync (fdU (← io.get))
  if frc < 0 then
    errno.set (-frc).toInt
  cclose (← io.get)
  io.set (-1)
  if !(← hush.get) then
    let ln ← cntln.get
    let chs ← cntch.get
    if (← value TERSE) != 0 then
      discard <| ex_printf b!" %ld/%ld" #[.int ln, .int chs]
    else
      discard <| ex_printf b!" %ld line%s, %ld character%s"
        #[.int ln, .str (plural ln), .int chs, .str (plural chs)]
    if (← cntnull.get) != 0 then
      discard <| ex_printf b!" (" #[]
      if (← cntnull.get) != 0 then
        discard <| ex_printf b!"%d null" #[.int (← cntnull.get)]
      discard <| putchar (ch ')')
    noonl
    flush
  return (← cntnull.get) != 0

/-! ex_io.c:565 `rop3` — finish a read: statistics, and for an edit the
positioning of dot (alternate-file line, `+pattern` command, or line 1). -/
forward_impl rop3 := fun c => do
  let hadnull ← iostats
  if !hadnull && c == ch 'e' then
    edited.set true
  if c == ch 'e' then
    -- other:
    let other : ViM Unit := do
      if (← dol.get) > (← zero.get) then
        if (← inopen.get) != 0 then
          dot.set (← one.get)
        markpr (← one.get)
    if (← wasalt.get) || (← firstpat.get).isSome then
      let mut addr : Int := ((← zero.get) : Nat) + (← oldadot.get)
      if addr > (← dol.get) then
        addr := (← dol.get)
      match (← firstpat.get) with
      | some fp =>
        globp.set (some (CPtr.ofStr (if cget fp 0 != 0 then fp else b!"$")))
        commands true true
        firstpat.set none
      | none =>
        if addr ≥ ((← one.get) : Nat) then
          if (← inopen.get) != 0 then
            dot.set addr.toNat
          markpr addr.toNat
        else
          other
    else
      other
    if (← FIXUNDO) then
      undkind.set UNDNONE
    if (← inopen.get) != 0 then
      vcline.set 0
      vreplace 0 (← TLINES.get) (← lineDOL)

/-- ex_io.c:603 `EDF` — returns from `edfile()`: edited file. -/
def EDF : Int := 0
/-- ex_io.c:604 `NOTEDF` — not edited file. -/
def NOTEDF : Int := -1
/-- ex_io.c:605 `PARTBUF` — write of partial buffer to edited file. -/
def PARTBUF : Int := 1

/-! ex_io.c:614 `edfile` — is file the edited file?  Work here is that it is
not considered edited if this is a partial buffer, and distinguish all
cases. -/
forward_impl edfile := do
  if !(← edited.get) || !(eq (some (← file.get)) (some (← savedfile.get))) then
    return NOTEDF
  if (← addr1I) == some ((← one.get) : Int) && (← addr2I) == some (← dol.get) then
    return EDF
  return PARTBUF

/-! ex_io.c:626 `wop` — write a file.  `dofname`: if 1 call filename, else
use savedfile.

`creat(file, 0666)` is `open(file, O_WRONLY|O_CREAT|O_TRUNC, 0666)`.  The
label `cre` (reached by falling out of `case 0` and by `goto` from `case 2`)
is the local action `cre`. -/
forward_impl wop := fun dofname => do
  let mut c : Int := 0
  let mut exclam := false
  let mut saddr1 : Option Nat := none
  let mut saddr2 : Option Nat := none
  let mut saddr2Neg : Option Int := none
  if dofname then
    if (← peekchar) == ch '!' then
      exclam := true
      ignchar
    discard skipwh
    while (← peekchar) == ch '>' do
      ignchar
      c := c + 1
      discard skipwh
    if c != 0 && c != 2 then
      error b!"Write forms are 'w' and 'w>>'"
    filename (ch 'w')
  else
    if cget (← savedfile.get) 0 == 0 then
      error b!"No file|No current filename"
    saddr1 ← addr1.get
    saddr2 ← addr2.get
    saddr2Neg ← addr2Neg.get
    addr1.set (some (← one.get))
    setAddr2I (← dol.get)   -- FIX10: ckaw's wop(0) with `dol` below `zero`
    file.set (lcpy (← savedfile.get) FNSIZE)
    if (← inopen.get) != 0 then
      vclrech false
      splitw.modify (· + 1)
    lprintf b!"\"%s\"" #[.str (cstr (← file.get))]
  let fname := cstr (← file.get)
  let st ← Sys.stat fname
  let nonexist ← match st with
    | .error e => do
      errno.set e.toInt
      pure true
    | .ok _ => pure false
  -- lean-vi 1.0.6 (D-082): during start-up, refused before the file is opened.
  if (← preinit.get) && !(← fixedzero.get) then
    error (b!"Can't use the buffer during start-up")
  -- lean-vi 1.0.6 (D-083): the buffer holds only part of this file.
  if c != 2 then
    let part ← partread.get
    let target := st.toOption.map fun s => (s.dev, s.ino)
    if partialWriteRefused c part target then
      error b!" Buffer incomplete| Buffer incomplete - write it to another file"
  let cre : ViM Unit := do
    -- synctmp();
    let fd ← openio fname (Sys.O_WRONLY ||| Sys.O_CREAT ||| Sys.O_TRUNC) 0o666
    if fd < 0 then
      io.set (-1)
      errno.set (-fd).toInt
      syserror
    io.set fd.toInt
    writing.set true
    if !(← hush.get) then
      if nonexist then
        discard <| ex_printf b!" [New file]" #[]
      else if (← value WRITEANY) != 0 then
        if (← edfile) != EDF then
          discard <| ex_printf b!" [Existing file]" #[]
  if c == 0 then
    if !exclam && ((← value WRITEANY) == 0 || (← value READONLY) != 0) then
      let e ← edfile
      if e == NOTEDF then
        match st with
        | .error _ => pure ()                -- if (nonexist) break;
        | .ok stbuf =>
          let mut skip := false
          if stbuf.mode &&& Sys.S_IFMT == Sys.S_IFCHR then
            if (← samei stbuf b!"/dev/null") then
              skip := true
            else if (← samei stbuf b!"/dev/tty") then
              skip := true
          if !skip then
            let fd ← openio fname Sys.O_WRONLY 0
            if fd < 0 then
              io.set (-1)
              errno.set (-fd).toInt
              syserror
            io.set fd.toInt
            if !(← c_isatty fd.toUInt32) then
              serror b!" File exists| File exists - use \"w! %s\" to overwrite" #[.str fname]
            cclose (← io.get)
      else if e == EDF then
        if (← value READONLY) != 0 then
          error b!" File is read only"
      else if e == PARTBUF then
        if (← value READONLY) != 0 then
          error b!" File is read only"
        error b!" Use \"w!\" to write partial buffer"
    cre
  else if c == 2 then
    let fd ← openio fname Sys.O_WRONLY 0
    if fd < 0 then
      io.set (-1)
      errno.set (-fd).toInt
      if exclam || (← value WRITEANY) != 0 then
        cre
      else
        syserror
    else
      io.set fd.toInt
      -- ex_io.c:722 lseek(io, 0, SEEK_END) of `:w >>`: a failure (ESPIPE) stores errno
      let r ← Sys.lseek fd.toUInt32 0 Sys.SEEK_END
      if r < 0 then
        errno.set (-r).toInt
  putfile false
  discard iostats
  if c != 2 && (← addr1I) == some ((← one.get) : Int) && (← addr2I) == some (← dol.get) then
    if eq (some (← file.get)) (some (← savedfile.get)) then
      edited.set true
    synced
  if !dofname then
    addr1.set saddr1
    addr2.set saddr2
    addr2Neg.set saddr2Neg
  writing.set false

/-- ex_io.c:742 `nextip` — read position of `getfile`: offset into `genbuf`
of the first byte not yet delivered. -/
initialize nextip : Cell Nat ← Cell.new 0

/-- First index in `i ..< lim` whose byte (`cget`: 0 past the end) is NUL or
newline, else `lim` (the fast path of `getfile`). -/
private partial def scanPlain (b : ByteArray) (i lim : Nat) : Nat :=
  if i < lim then
    let c := cget b i
    if c == 0 || c == 10 then i else scanPlain b (i + 1) lim
  else i

/-! ex_io.c:745 `getfile` — extract the next line from the io stream.

`ninbuf` is kept up to date in the global before every call that can unwind
(`read`, `grow`, `ex_printf`), `nextip` only at the end of a line, as in the
reference.  The line is assembled locally and becomes the content of
`linebuf` when it is complete (`*--lp = 0`); `lp >= &linebuf[LBSIZE]` is the
length check against `LBSIZE`. -/
forward_impl getfile := do
  let mut lb : ByteArray := ByteArray.empty
  let mut fp ← nextip.get
  let mut gb ← genbuf.get
  let mut nin ← ninbuf.get
  let mut lbsize ← LBSIZE.get
  repeat
    -- Fast path (performance only): consume, in one copy, the run of bytes
    -- that the per-byte step below would just push — neither NUL nor
    -- newline, at most `nin` of them (no refill needed) and at most
    -- `lbsize - lb.size` (no `grow` needed).  The step below then handles
    -- the byte that ended the run exactly as before.
    if nin > 0 && lb.size < lbsize then
      let lim := fp + min nin.toNat (lbsize - lb.size)
      let e := scanPlain gb fp lim
      if e > fp then
        lb := gb.copySlice fp lb lb.size (e - fp)
        nin := nin - ((e - fp : Nat) : Int)
        fp := e
    nin := nin - 1
    if nin < 0 then
      ninbuf.set nin
      gb := ByteArray.empty
      let (rc, data) ← readio (← bsize.get).toNat
      nin := (if rc < 0 then -1 else rc.toInt) - 1
      ninbuf.set nin
      if nin < 0 then
        if lb.size != 0 then
          -- lp++;
          discard <| ex_printf b!" [Incomplete last line]" #[]
          break
        return EOF
      let n := data.size
      genbuf.modify fun g => if g.size > n then data ++ g.extract n g.size else data
      gb ← genbuf.get
      fp := 0
      cntch.modify (· + nin + 1)
    if lb.size ≥ lbsize then
      ninbuf.set nin
      gb := ByteArray.empty
      grow b!" Line too long"
      gb ← genbuf.get
      lbsize ← LBSIZE.get
    let b := cget gb fp
    fp := fp + 1
    if b == 10 then
      break
    if b == 0 then
      cntnull.modify (· + 1)
      lb := lb.push 0o200
    else
      lb := lb.push b
  -- *--lp = 0;
  linebuf.set lb
  nextip.set fp
  ninbuf.set nin
  cntln.modify (· + 1)
  return 0

/-- One block of `putfile`: the `nib` bytes gathered in `genbuf` are written
to `io` (`wrerror()` unless all of them are taken) and counted. -/
private def putblock (ob : ByteArray) : ViM Unit := do
  let nib := ob.size
  genbuf.modify fun g => if g.size > nib then ob ++ g.extract nib g.size else ob
  let rc ← writeio ob
  if rc.toInt != (nib : Int) then
    wrerror
  cntch.modify (· + (nib : Int))

/-! ex_io.c:798 `putfile` — write a range onto the io stream.

`nib` of the reference counts the room left in the block; the port tests the
fill level of the block (`bsize - nib`) instead.  `cntln` is the pointer
difference `addr2 - a1 + 1` and may be negative; the loop is a `do … while`
and runs at least once whenever it is nonzero. -/
forward_impl putfile := fun _isfilter => do
  let mut a1 : Int := (← addr1I).getD 0   -- signed (FIX10)
  clrstats
  if (← preinit.get) && !(← fixedzero.get) then
    -- REF-UB-A3-002: addr1 == addr2 == NULL (one, dol), cntln = 1 and
    -- `getline(*a1)` faults.
    -- lean-vi 1.0.6 (D-082): refused.
    error (b!"Can't use the buffer during start-up")
  let a2 : Int := (← addr2I).getD 0   -- `dol` below `zero` after `u!` (FIX10)
  cntln.set (if (← fixedzero.get) then 0 else a2 - a1 + 1)
  if (← cntln.get) == 0 || (← fixedzero.get) then
    return
  setbsize
  let bs := (← bsize.get).toNat
  let mut ob : ByteArray := ByteArray.emptyWithCapacity bs
  repeat
    -- `getline(*a1++)`: on the virgin table (no core obtained since start-up,
    -- `endcore < 0`) `zero` is the bare program break and the read faults
    -- (D-008 class 1, as REF-UB-A1-4; `,w file` after `ex missing.txt`,
    -- GEN.DEV.EX.S105.I0006398).
    getline (← lineDeref a1)
    a1 := a1 + 1
    let lb ← linebuf.get
    let n := cstrlenFrom lb 0
    for i in [0:n + 1] do
      if ob.size ≥ bs then
        putblock ob
        ob := ByteArray.emptyWithCapacity bs
      ob := ob.push (if i < n then cget lb i else 10)
    pollsig
    if !(a1 ≤ a2) then
      break
  putblock ob

/-! ex_io.c:852 `wrerror` — a write error has occurred; if the file being
written was the edited file then we consider it to have changed since it is
now likely scrambled. -/
forward_impl wrerror_ := do
  if eq (some (← file.get)) (some (← savedfile.get)) && (← edited.get) then
    change
  syserror

/-! ex_io.c:868 `source` — source command, handles nested sources.  Traps
errors since it mungs unit 0 during the source.

`saveinline` (the copy of the rest of the input line that `strcpy` puts back
at `input`) is the saved `input` cell itself: `input` is a snapshot pointer
(`Vi.G.Ex`), and the rest of a line never exceeds `sizeof saveinline`.
`getexit`/`setexit`/`resexit` are the `try … catch`. -/
forward_impl source := fun fil okfail => do
  discard <| setsig Sys.SIGINT .ign
  let saveinp ← Sys.dup 0
  let savepeekc ← peekc.get
  let savelastc ← lastc.get
  let saveglobp ← globp.get
  let saveinput ← input.get
  peekc.set 0
  lastc.set 0
  globp.set none
  input.set none
  if saveinp < 0 then
    errno.set (-saveinp).toInt
    error b!"Too many nested sources"
  if (← slevel.get) ≤ 0 then
    ttyindes.set saveinp.toInt
  cclose 0
  let fd ← openio fil Sys.O_RDONLY 0
  if fd < 0 then
    let oerrno := (-fd).toInt
    setrupt
    cdup saveinp.toInt
    cclose saveinp.toInt
    input.set saveinput
    lastc.set savelastc
    errno.set oerrno
    if !okfail then
      filioerr fil
    return
  slevel.modify (· + 1)
  let ointty ← intty.get
  intty.set (← c_isatty 0)
  oprompt.set (← value PROMPT)
  setvalue PROMPT ((← value PROMPT) &&& (if (← intty.get) then (1 : Int) else 0))
  -- getexit(osetexit): `resetlabFileinit` is part of the saved `resetlab`.
  let osetexitFileinit ← resetlabFileinit.get
  setrupt
  -- setexit() re-arms `resetlab` here.
  resetlabFileinit.set false
  let ok ← try
      commands true true
      pure true
    catch
      | .reset => pure false
      | e => throw e
  if !ok && (← slevel.get) > 1 then
    cclose 0
    cdup saveinp.toInt
    cclose saveinp.toInt
    input.set saveinput
    lastc.set savelastc
    slevel.modify (· - 1)
    -- resexit(osetexit); reset();
    resetlabFileinit.set osetexitFileinit
    fileinitResume
    throw Unwind.reset
  intty.set ointty
  setvalue PROMPT (← oprompt.get)
  cclose 0
  cdup saveinp.toInt
  cclose saveinp.toInt
  globp.set saveglobp
  input.set saveinput
  peekc.set savepeekc
  lastc.set savelastc
  slevel.modify (· - 1)
  -- resexit(osetexit)
  resetlabFileinit.set osetexitFileinit

/-! ex_io.c:944 `clrstats` — clear io statistics before a read or write. -/
forward_impl clrstats := do
  ninbuf.set 0
  cntch.set 0
  cntln.set 0
  cntnull.set 0

/-! ex_io.c:961 `checkmodeline` — execute the commands of a mode line
(`ex:…:` / `vi:…:`).

`strncpy(cmdbuf, beg+1, sizeof cmdbuf)` leaves `cmdbuf[BUFSIZ]` without a
terminating NUL when `BUFSIZ` or more bytes follow the colon, and `rindex`
then runs into the stack behind the buffer (UB-IO-4); the port searches the
`BUFSIZ` bytes of the buffer only. -/
forward_impl checkmodeline := fun lin0 => do
  let lin := cstr lin0
  let some beg := cindex lin 0x3a | return
  if beg < 2 then
    return
  if !((cget lin (beg - 2) == 0x65 && cget lin (beg - 1) == 0x78)
      || (cget lin (beg - 2) == 0x76 && cget lin (beg - 1) == 0x69)) then
    return
  let cmdbuf := lin.extract (beg + 1) (min lin.size (beg + 1 + BUFSIZ))
  let mut end_ : Option Nat := none
  for i in [0:cmdbuf.size] do
    if cget cmdbuf i == 0x3a then
      end_ := some i
  let some e := end_ | return
  globp.set (some (CPtr.ofStr (cmdbuf.extract 0 e)))
  commands true true

/-! ex_io.c:984 `mbtowi` — decode one character, marking undecodable or
undisplayable ones with `INVBIT`. -/
forward_impl mbtowi := fun s off n => do
  let (i, wc) ← mbtowc s off n
  if i ≥ 0 then
    if (← widthok wc) then
      if wc &&& (0x70000000 : Int) == 0 then
        return (i, wc)
  return (1, cgetI s off ||| INVBIT)

/-! ex_io.c:1000 `widthok` — may the wide character be displayed. -/
forward_impl widthok := fun c => do
  if (← inopen.get) != 0 then
    return (← wcwidth c) ≤ 2
  return true

/-! ex_io.c:1007 `GETWC` — read one (possibly multibyte) character from the
command input.  `wc` is only looked at when `mbtowc` succeeded. -/
forward_impl GETWC := do
  let mut n : Int := 1
  let mut c ← getchar
  let mut mb : ByteArray := ByteArray.empty.push (tochar c)
  let mcm ← mb_cur_max.get
  if mcm > 1 && c &&& (0o200 : Int) != 0 && c != EOF then
    let mut m : Int := 0
    let mut wc : Int := 0
    repeat
      let r ← mbtowc mb 0 mcm.toNat
      m := r.1
      wc := r.2
      if !(m < 0 && n < mcm) then
        break
      c ← getchar
      mb := mb.push (tochar c)
      n := n + 1
      if c == ch '\n' || c == EOF then
        break
    if m != n || c &&& (0x70000000 : Int) != 0 then
      error b!"illegal multibyte sequence"
    return (wc, mb)
  else
    return (c, mb)

end Vi
