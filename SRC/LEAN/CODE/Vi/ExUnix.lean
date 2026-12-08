/-
Port of `ex_unix.c` (reference: `oracle/resolved/ex_unix.c`).

Unix escapes and filtering: parsing of the `!` command line (`unix0`), the
fork/exec of the shell (`unixex`), waiting for it (`unixwt`, `waitfor`), the
filter pipeline (`filter`) and the recover helper process (`recover`,
`revocer`).

Representation notes
* Descriptor shuffling in the children is written exactly as in the reference
  (`close(0); dup(newstdin);` …) with the same system calls, so the lowest
  free descriptor rule yields the same layout as in the C program.
* After `fork` the child keeps executing Lean code exactly like the C child
  keeps executing C code; it leaves through `exec`, `exitex` or the "children
  die" branch of `error1`.
* `uxb` is written through progressively as the reference does (`*up++ = c`
  over the previous command), and cut at `up` where the reference stores the
  terminating NUL.  `uxb[0] = 0` empties the cell.
* `wait` interrupted by a caught signal is a poll point (PORTING.md §5): the
  pending handlers run and the `wait` is repeated, which is what `SA_RESTART`
  does in the reference when the handler returns.
-/
import CODE.Vi.Basic
import CODE.Vi.Sys
import CODE.Vi.CStr
import CODE.Vi.Config
import CODE.Vi.G
import CODE.Vi.H.ExCmds2
import CODE.Vi.H.ExCmdsub
import CODE.Vi.H.ExGet
import CODE.Vi.H.ExIo
import CODE.Vi.H.ExPut
import CODE.Vi.H.ExSubr
import CODE.Vi.H.ExTty
import CODE.Vi.H.ExUnix
import CODE.Vi.H.ExVput
import CODE.Vi.H.ExVwind
import CODE.Vi.H.Printf

namespace Vi

/-- Character constant as a C `int`. -/
@[inline] private def ch (c : Char) : Int := c.toNat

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

/-- The block size computation shared by ex_unix.c:362-368 (and ex_io.c):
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

/-- ex_unix.c:118 label `tunix` — `uxb[0] = 0; error("Command too long")`. -/
private def unix0_tunix {α : Type} : ViM α := do
  uxb.set ByteArray.empty
  error b!"Command too long"

/-! ex_unix.c:97 `unix0` — first part of a shell escape, parse the line,
expanding `#` and `%` and `!` and printing if implied.

`short c` holds the `getchar()` result; `char printub` is only a truth value
(it is incremented at most once per byte stored, so it cannot wrap to 0). -/
forward_impl unix0 := fun warn0 => do
  let mut warn := warn0
  let mut printub := false
  let puxb := lcpy (← uxb.get) (UXBSIZE + 4)
  let mut c ← getchar
  if c == ch '\n' || c == EOF then
    error b!"Incomplete shell escape command@- use 'shell' to get a shell"
  let mut up : Nat := 0
  repeat
    if c == ch '!' then
      if cget puxb 0 == 0 then
        uxb.set ByteArray.empty
        error b!"No previous command@to substitute for !"
      printub := true
      for b in puxb do
        if up ≥ UXBSIZE then
          unix0_tunix
        uxb.modify (cset · up b)
        up := up + 1
    else if c == ch '#' || c == ch '%' then
      let mut fp := ByteArray.empty
      if c == ch '#' then
        fp := cstr (← altfile.get)
        if fp.size == 0 then
          uxb.set ByteArray.empty
          error b!"No alternate filename@to substitute for #"
      else
        fp := cstr (← savedfile.get)
        if fp.size == 0 then
          uxb.set ByteArray.empty
          error b!"No filename@to substitute for %%"
      -- uexp:
      printub := true
      for b in fp do
        if up ≥ UXBSIZE then
          unix0_tunix
        uxb.modify (cset · up b)
        up := up + 1
    else
      if c == ch '\\' then
        if any (← peekchar) b!"%#!" then
          c ← getchar
      -- default:
      if up ≥ UXBSIZE then
        unix0_tunix
      uxb.modify (cset · up (tochar c))
      up := up + 1
    c ← getchar
    -- while (c == '"' || c == '|' || !endcmd(c))
    let more ← if c == ch '"' || c == ch '|' then pure true else do pure !(← endcmd c)
    if !more then
      break
  if c == EOF then
    ungetchar c
  uxb.modify (ctrunc · up)
  if (← inopen.get) == 0 then
    resetflav
  if warn then
    ckaw
  if warn && !(← hush.get) && (← chng.get) != 0 && (← xchng.get) != (← chng.get)
      && (← value WARN) != 0 && (← dol.get) > (← zero.get) then
    xchng.set (← chng.get)
    vnfl
    discard <| ex_printf (← mesg b!"[No write]|[No write since last change]") #[]
    noonl
    flush
  else
    warn := false
  if printub then
    if cget (← uxb.get) 0 == 0 then
      error b!"No previous command@to repeat"
    if (← inopen.get) != 0 then
      splitw.modify (· + 1)
      vclean
      vgoto (← WECHO.get) 0
    if warn then
      vnfl
    if !(← hush.get) then
      lprintf b!"!%s" #[.str (cstr (← uxb.get))]
    if (← inopen.get) != 0 && (← Outchar.get) != .termchar then
      vclreol
      vgoto (← WECHO.get) 0
    else
      putnl
    flush

/-! ex_unix.c:217 `unixex` — do the real work for execution of a shell
escape.  Mode is like the number passed to open system calls and indicates
filtering.  If input is implied, newstdin must have been setup already.

`pvec` is an uninitialised automatic array in C; it is only read when
`mode & 1`, after `pipe` has filled it. -/
forward_impl unixex := fun opt up newstdin mode => do
  let mut pvec0 : Int := 0
  let mut pvec1 : Int := 0
  discard <| setsig Sys.SIGINT .ign
  if (← dosusp.get) then
    discard <| setsig Sys.SIGTSTP .dfl
  -- if (inopen)
  let f ← setty (← normf.get)
  if mode &&& (1 : Int) != 0 then
    let (rc, r, w) ← Sys.pipe
    if rc < 0 then
      errno.set (-rc).toInt
      -- Newstdin should be io so it will be closed
      if (← inopen.get) != 0 then
        discard <| setty f
      error b!"Can't make pipe for filter"
    pvec0 := r.toNat
    pvec1 := w.toNat
  let p ← Sys.fork
  pid.set (if p < 0 then -1 else p.toInt)
  if p < 0 then
    errno.set (-p).toInt
    if mode &&& (1 : Int) != 0 then
      cclose pvec0
      cclose pvec1
    setrupt
    error b!"No more processes"
  if p == 0 then
    if mode &&& (2 : Int) != 0 then
      cclose 0
      cdup newstdin
      cclose newstdin
    if mode &&& (1 : Int) != 0 then
      cclose pvec0
      cclose 1
      cdup pvec1
      if (← inopen.get) != 0 then
        cclose 2
        cdup 1
      cclose pvec1
    if (← io.get) != 0 then
      cclose (← io.get)
    if (← tfile.get) != 0 then
      cclose (← tfile.get)
    discard <| setsig Sys.SIGHUP (← oldhup.get)
    discard <| setsig Sys.SIGQUIT (← oldquit.get)
    discard <| setsig Sys.SIGXFSZ (← oldxfsz.get)
    if (← ruptible.get) then
      discard <| setsig Sys.SIGINT .dfl
    let argv : Array ByteArray :=
      match up with
      | some u => #[b!"sh", opt, u]
      | none => #[b!"sh", opt]
    let e ← Sys.execv (cstr (← svalue SHELL)) argv
    errno.set (-e).toInt
    discard <| ex_printf b!"No %s!\n" #[.str (cstr (← svalue SHELL))]
    error none
  if mode &&& (1 : Int) != 0 then
    io.set pvec0
    cclose pvec1
  if newstdin != 0 then
    cclose newstdin
  return f

/-! ex_unix.c:416 `waitfor` — wait for the process (pid an external) to
complete.

`wait` fails with `ECHILD` when no child is left, which ends the loop
(`wpid == -1`); `EINTR` cannot be seen by the reference (handlers are
installed with `SA_RESTART`, or they `longjmp`), so the port polls the
pending signals and waits again. -/
forward_impl waitfor := do
  let mut stat : Int := 0
  repeat
    let (rc, st) ← Sys.wait
    pollsig
    if rc == -Sys.EINTR then
      continue
    let wpid : Int := if rc < 0 then -1 else rc.toInt
    if rc < 0 then
      errno.set (-rc).toInt
    else
      stat := st.toNat
    if wpid == (← pid.get) then
      status.set stat
      rpid.set wpid
    if wpid == -1 then
      break
  let s ← status.get
  if s != 0 then
    -- WIFEXITED(status) ? WEXITSTATUS(status) : 0
    if s &&& (0x7f : Int) == 0 then
      status.set ((s >>> 8) &&& (0xff : Int))
    else
      status.set 0

/-! ex_unix.c:297 `unixwt` — wait for the command to complete.  F is for
restoration of tty mode if from open/visual.  C flags suppression of
printing. -/
forward_impl unixwt := fun c f => do
  waitfor
  if (← dosusp.get) then
    discard <| setsig Sys.SIGTSTP .onsusp
  if (← inopen.get) != 0 then
    discard <| setty f
  setrupt
  if (← inopen.get) == 0 && c && !(← hush.get) then
    discard <| ex_printf b!"!\n" #[]
    flush
    termreset
    gettmode

/-- ex_unix.c:325 `static int pvec[2]` inside `filter`. -/
initialize filter_pvec : Cell (Int × Int) ← Cell.new (0, 0)

/-! ex_unix.c:323 `filter` — setup a pipeline for the filtration implied by
mode which is like a open number.  If input is required to the filter, then a
child editor is created to write it.  If output is catch it from io which is
created by unixex. -/
forward_impl filter := fun mode0 => do
  let lines ← lineDOL
  let mode := mode0 + 1
  if mode &&& (2 : Int) != 0 then
    discard <| setsig Sys.SIGINT .ign
    let (rc, r, w) ← Sys.pipe
    if rc < 0 then
      errno.set (-rc).toInt
      error b!"Can't make pipe"
    filter_pvec.set (r.toNat, w.toNat)
    let p ← Sys.fork
    pid.set (if p < 0 then -1 else p.toInt)
    io.set (← filter_pvec.get).1
    if p < 0 then
      errno.set (-p).toInt
      setrupt
      cclose (← filter_pvec.get).2
      error b!"No more processes"
    if p == 0 then
      setrupt
      io.set (← filter_pvec.get).2
      cclose (← filter_pvec.get).1
      /- The child reads the range from the temp file with positional i/o and sets the
         shared offset once at the end (REF-UB-S3-2, `tfileChildPos`). -/
      tfilePositional.set true
      tfileChildPos.set none
      let tfU := (← tfile.get).toInt32.toUInt32
      let pos0 ← Sys.lseek tfU 0 Sys.SEEK_CUR
      putfile true
      match (← tfileChildPos.get) with
      | some pos =>
        /- Leave the offset where the reference's last `lseek`+transfer of this process would
           have left it - but only while the editor itself has not used the descriptor since the
           fork (the offset is still the one found at the start).  If it has, the two processes
           overlap, which is the scheduler-dependent domain, and the child stays out of the way. -/
        if (← Sys.lseek tfU 0 Sys.SEEK_CUR) == pos0 then
          discard <| Sys.lseek tfU pos.toInt64 Sys.SEEK_SET
      | none => pure ()
      exitex 0
    cclose (← filter_pvec.get).2
    io.set (← filter_pvec.get).1
    setrupt
  let pvec0 := (← filter_pvec.get).1
  let f ← unixex b!"-c" (some (cstr (← uxb.get)))
    (if mode &&& (2 : Int) != 0 then pvec0 else 0) mode
  if mode == 3 then
    delete false
    -- addr2 = addr1 - 1;
    addr2.set (some ((← addr1.get).getD 0 - 1))
  else if mode == 1 then
    deletenone
  if mode &&& (1 : Int) != 0 then
    let a2 := (← addr2.get).getD 0
    if (← FIXUNDO) then
      undap2.set (a2 + 1)
      setUndap1 (a2 + 1)
    setbsize
    discard <| append .getfile a2
  cclose (← io.get)
  io.set (-1)
  unixwt ((← inopen.get) == 0) f
  netchHAD lines

/-- ex_unix.c:388 `static int pvec[2]` inside `recover`. -/
initialize recover_pvec : Cell (Int × Int) ← Cell.new (0, 0)

/-! ex_unix.c:386 `recover` — set up to do a recover, getting io to be a pipe
from the recover process. -/
forward_impl recover := do
  let (rc, r, w) ← Sys.pipe
  if rc < 0 then
    errno.set (-rc).toInt
    error b!" Can't make pipe for recovery"
  recover_pvec.set (r.toNat, w.toNat)
  let p ← Sys.fork
  pid.set (if p < 0 then -1 else p.toInt)
  io.set (← recover_pvec.get).1
  if p < 0 then
    errno.set (-p).toInt
    cclose (← recover_pvec.get).2
    error b!" Can't fork to execute recovery"
  if p == 0 then
    cclose 2
    cdup 1
    cclose 1
    cdup (← recover_pvec.get).2
    cclose (← recover_pvec.get).2
    let e ← Sys.execv Config.EXRECOVER
      #[b!"exrecover", cstr (← svalue DIRECTORY), cstr (← file.get)]
    errno.set (-e).toInt
    cclose 1
    cdup 2
    error b!" No recovery routine"
  cclose (← recover_pvec.get).2

/-! ex_unix.c:442 `revocer` — the end of a recover operation.  If the process
exits non-zero, force not edited; otherwise force a write. -/
forward_impl revocer := do
  waitfor
  if (← pid.get) == (← rpid.get) && (← status.get) != 0 then
    edited.set false
  else
    change

end Vi
