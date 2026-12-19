/-
Port of `ex.c` (reference: `oracle/resolved/ex.c`).

Entry point and initialisation code: option diagnostics (`erropen`, `usage`,
`needarg`, `invopt`), the start-up file check `iownit`, `init`, and `main`.
(`tailpath` is defined in the header; `setsig`, ex.c:219, is provided by
`Vi.ExSubr` together with `pollsig`, see `Vi.H.ExSubr`.)

Representation notes
* `main`'s `ac`/`av` walk is an index into the argument vector; `av[0]++`
  (option grouping) advances a local copy of the current argument, which is
  what `av[0]` denotes until the walk leaves that argument.
* The `setexit()` regions of `main` are `try … catch` blocks.  `cp` is
  assigned inside such regions and read after a `longjmp` back into `main`
  (the reference guards it with `CLOBBGRD`), so it is a reference cell rather
  than a `let mut` (whose assignments inside a `try` body are lost when the
  body throws).  An unwind that reaches `main` outside any region re-enters
  the most recently armed `setexit()`, exactly as `longjmp` does: `init()`
  is retried, and the final `setexit(); commands(0, 0); cleanup(1);
  exitex(0);` is a loop.
* Not in the reference: the first statement of `main` undoes the Lean
  runtime's change of the inherited SIGPIPE disposition (it sets it to
  "ignore" before `main`; a C program inherits it untouched, and so must the
  shells and filters the editor starts).
* Not in the reference (lean-vi, since 1.0.3): `--version` prints the line
  of `:version` and exits with status 0, where the reference calls it an
  illegal option.
* Not in the reference (lean-vi, since 1.0.6): on a terminal and without `-s`
  or `-`, `main` prints a warning at start for each helper
  (`Config.EXPRESERVE`, `Config.EXRECOVER`) that cannot be run, naming what
  will not work without it.
-/
import CODE.Vi.Basic
import CODE.Vi.Sys
import CODE.Vi.CStr
import CODE.Vi.Config
import CODE.Vi.G
import CODE.Vi.H.Ex
import CODE.Vi.H.ExCmds
import CODE.Vi.H.ExCmds2
import CODE.Vi.H.ExIo
import CODE.Vi.H.ExPut
import CODE.Vi.H.ExSubr
import CODE.Vi.H.ExTemp
import CODE.Vi.H.ExTty
import CODE.Vi.H.ExVersion
import CODE.Vi.H.Printf

namespace Vi

/-- Character constant as a C `int`. -/
@[inline] private def ch (c : Char) : Int := c.toNat

/-- A byte read through a C `char *` (signed `char` on the frozen platform)
converted to `int`. -/
@[inline] private def schar (b : UInt8) : Int :=
  if b ≥ 128 then (b.toNat : Int) - 256 else (b.toNat : Int)

/-- ex.c:145 `static char *progname` — `av[0]` after `tailpath`. -/
initialize progname : Cell ByteArray ← Cell.new ByteArray.empty

/-! ex.c:148 `erropen` — redirect standard output to standard error. -/
forward_impl erropen := do
  discard <| Sys.close 1
  discard <| Sys.dup 2

/-! ex.c:155 `usage` — print the usage message and exit with status 1. -/
forward_impl usage_ := do
  discard <| ex_printf
    b!"Usage: %s [- | -s] [-l] [-L] [-R] [-r [file]] [-t tag]\n       [-v] [-V] [-w size] [+cmd | -c cmd] file...\n"
    #[.str (← progname.get)]
  flush
  exitex 1

/-! ex.c:166 `needarg` — "option requires an argument", then `usage()`. -/
forward_impl needarg_ := fun c => do
  erropen
  discard <| ex_printf b!"%s: option requires an argument -- %c\n" #[.str (← progname.get), .chr c]
  usage

/-! ex.c:175 `invopt` — "illegal option", then `usage()`. -/
forward_impl invopt_ := fun c => do
  erropen
  discard <| ex_printf b!"%s: illegal option -- %c\n" #[.str (← progname.get), .chr c]
  usage

/-! ex.c:201 `iownit` — check ownership of file.  Return nonzero if it exists
and is owned by the user or the option sourceany is used. -/
forward_impl iownit := fun file => do
  if cget file 0 == 0x2e && (← value EXRC) == 0 then
    return false
  match ← Sys.stat file with
  | .error e =>
    errno.set e.toInt
    return false
  | .ok sb =>
    if (← value SOURCEANY) != 0 then
      return true
    if (sb.uid : Int) != (← Sys.getuid).toInt then
      return false
    -- S_IWOTH | S_IWGRP
    if sb.mode &&& 0o022 != 0 then
      return false
    return true

/-! ex.c:248 `init` — initialization, before editing a new file.  Main thing
here is to get a new buffer (in fileinit), rest is peripheral state
resetting.  (`fendcore` is index 0 of the line table.) -/
forward_impl init := do
  fileinit
  preinit.set false
  dol.set 0
  unddol.set 0
  truedol.set 0
  zero.set 0
  dot.set 0
  one.set 1
  undkind.set UNDNONE
  chng.set 0
  edited.set false
  -- for (i = 0; i <= 'z'-'a'+1; i++) names[i] = 1;
  names.modify fun a => Id.run do
    let mut a := a
    for i in [0:27] do
      a := a.set! i 1
    return a
  anymarks.set false

/-- C library `atoi` (ex.c:505, the `-w` argument): optional white space, an
optional sign and decimal digits; the `long` result of `strtol` (clamped to
the range of `long`) is converted to `int`.  White space is the set of the
"C" locale. -/
private def atoi (s : ByteArray) : Int := Id.run do
  let mut i := 0
  while cget s i == 32 || (9 ≤ cget s i && cget s i ≤ 13) do
    i := i + 1
  let mut neg := false
  if cget s i == 0x2d then
    neg := true
    i := i + 1
  else if cget s i == 0x2b then
    i := i + 1
  let mut v : Int := 0
  while 48 ≤ cget s i && cget s i ≤ 57 do
    v := v * 10 + ((cget s i).toNat - 48 : Nat)
    i := i + 1
  if neg then
    v := -v
  if v > 9223372036854775807 then
    v := 9223372036854775807
  if v < -9223372036854775808 then
    v := -9223372036854775808
  let m := v % 4294967296
  return if m ≥ 2147483648 then m - 4294967296 else m

/-! ex.c:273 `main` — main procedure.  Process arguments and then transfer
control to the main command processing loop in the routine commands.  We are
entered as either "ex", "edit", "vi" or "view" and the distinction is made
here.  Actually, we are "vi" if there is a 'v' in our name, "view" is there
is a 'w', and "edit" if there is a 'd' in our name.  For edit we just diddle
options; for vi we actually force an early visual command.

Unwinds before the first `setexit()` (`safecp` of an over-long `-t` argument or
recover file name; since 1.0.7 also a failed start-up `morelines`, D-086) `longjmp`
through a zeroed `resetlab` in the reference (UB-EX-1: it dies with SIGSEGV after
printing the message), and the port did the same up to 1.0.5 (D-008 class 1). Since
1.0.6 (D-082) the unwind leaves `main`; `Main.lean` ends the line and exits with 125. -/
forward_impl main := fun av => do
  if (← Sys.initialSigmode Sys.SIGPIPE) == 0 then
    discard <| Sys.signal Sys.SIGPIPE .dfl
  -- The reference installs no SIGSEGV/SIGBUS handler: a SIGSEGV or SIGBUS sent
  -- to it ends it by the default action (SIG-036, RV14.SIG.DEFAULT.SEGV.EX);
  -- the Lean runtime's stack-overflow handlers are removed again.
  for s in [Sys.SIGSEGV, Sys.SIGBUS] do
    if (← Sys.initialSigmode s) == 0 then
      discard <| Sys.signal s .dfl
  let cp : IO.Ref (Option ByteArray) ← IO.mkRef none
  let mut ivis := false
  let mut fast := false
  -- Initialize the built-in memory allocator: poolsbrk(0) — nothing to do.
  -- Initialize the primary buffers which were originally static.
  LBSIZE.set LBSIZE0
  linebuf.set ByteArray.empty
  genbuf.set ByteArray.empty
  -- Immediately grab the tty modes so that we wont get messed up if an
  -- interrupt comes in quickly.
  gTTY 1
  normf.set (← tty.get)
  ppid.set (← Sys.getpid).toInt
  -- Defend against d's, v's, w's, and a's in directories of path leading to
  -- our true name.
  let av0 := tailpath (av.getD 0 ByteArray.empty)
  -- Figure out how we were invoked: ex, edit, vi, view.
  ivis := any (ch 'v') av0                  -- "vi"
  if any (ch 'w') av0 then                  -- "view"
    setvalue READONLY 1
  if any (ch 'd') av0 then                  -- "edit"
    setvalue SHOWMODE 1
    -- value(OPEN) = 0;
    setvalue REPORT 1
    setvalue MAGIC 0
  progname.set av0
  -- Open the error message file.
  draino
  pstop
  -- Initialize interrupt handling.
  oldhup.set (← setsig Sys.SIGHUP .ign)
  if (← oldhup.get) == .dfl then
    discard <| setsig Sys.SIGHUP .onhup
  oldquit.set (← setsig Sys.SIGQUIT .ign)
  oldxfsz.set (← setsig Sys.SIGXFSZ .ign)
  ruptible.set ((← setsig Sys.SIGINT .ign) == .dfl)
  if (← setsig Sys.SIGTERM .ign) == .dfl then
    discard <| setsig Sys.SIGTERM .onhup
  let mcm ← Sys.setlocaleCtype
  mb_cur_max.set mcm.toInt
  TRIM.set (if mcm > 1 then 0x6fffffff else 0xff)
  QUOTE.set (if mcm > 1 then 0x10000000 else 0x100)
  -- Process flag arguments.
  let n := av.size
  let mut i : Nat := 1                      -- ac--, av++
  let mut argend := false
  while i < n && !argend do
    let mut a := av[i]!                     -- av[0]
    if cget a 0 == 0x2b then                -- '+'
      firstpat.set (some (cstrFrom a 1))
    else if cget a 0 == 0x2d then           -- '-'
      let mut arggroup := true
      while arggroup do
        arggroup := false
        let c : Int := schar (cget a 1)
        if c == 0 || c == ch 's' then
          hush.set true
          setvalue AUTOPRINT 0
          fast := true
        else if c == ch '-' then
          if cget a 2 != 0 then
            -- lean-vi, not in the reference (an illegal option there): `--version`
            -- prints the line of `:version` and exits with status 0.
            if cstrcmp a b!"--version" == 0 then
              printver
              discard <| ex_printf b!"\n" #[]
              flush
              exitex 0
            invopt (ch '-')
          i := i + 1                        -- ac--, av++
          argend := true                    -- goto argend
        else if c == ch 'R' then
          setvalue READONLY 1
        else if c == ch 'c' then
          if cget a 2 == 0 then
            let missing := match av[i + 1]? with
              | none => true
              | some nx => cget nx 0 == 0x2d || cget nx 0 == 0x2b
            if missing then
              needarg (ch 'c')
          if cget a 2 != 0 then
            firstpat.set (some (cstrFrom a 2))
          else
            firstpat.set (some (cstr av[i + 1]!))
            i := i + 1                      -- ac--, av++
            a := av[i]!
        else if c == ch 'e' then
          ivis := false
        else if c == ch 'l' then
          setvalue LISP 1
          setvalue SHOWMATCH 1
        else if c == ch 'L' || c == ch 'r' then
          recov.set true
        else if c == ch 't' then
          if cget a 2 != 0 then
            tflag.set 1
            safecp lasttag.set (cstr a) TAGSIZE b!"argument to -t too long" #[]
          else if i + 1 < n && cget av[i + 1]! 0 != 0x2d && cget av[i + 1]! 0 != 0x2b then
            i := i + 1                      -- ac--, av++
            a := av[i]!
            tflag.set 1
            safecp lasttag.set (cstr a) TAGSIZE b!"argument to -t too long" #[]
          else
            needarg (ch 't')
        else if c == ch 'v' then
          ivis := true
        else if c == ch 'V' then
          verbose.set true
        else if c == ch 'w' then
          if cget a 2 != 0 then
            cp.set (some (cstrFrom a 2))
          else if i + 1 < n && cget av[i + 1]! 0 != 0x2d && cget av[i + 1]! 0 != 0x2b then
            cp.set (some (cstr av[i + 1]!))
            i := i + 1                      -- ac--, av++
            a := av[i]!
          else
            needarg (ch 'w')
          -- `defwind` is a `short` (ex.h:375): the `int` of atoi is truncated
          defwind.set (cshort (atoi ((← cp.get).getD ByteArray.empty)))
        else
          invopt c
        if !argend then
          if c != 0 && c != ch 'c' && c != ch 't' && c != ch 'w' && cget a 2 != 0 then
            a := a.extract 1 a.size         -- av[0]++
            arggroup := true                -- goto arggroup
    else
      break
    if !argend then
      i := i + 1                            -- ac--, av++
  -- argend:
  cntrlhm.set b!"^H discarded\n"
  -- Initialize end of core pointers: fendcore = sbrk(0) is index 0 of the
  -- line table.
  endcore.set (-2)
  -- lean-vi 1.0.6 (D-082): the table gets its first slots at once, so `*zero` of an
  -- empty or missing file is a slot (REF-UB-A1-4: the reference faulted there).
  -- lean-vi 1.0.7 (D-086): if that fails, stop with the message `append` gives
  -- (ex_cmdsub.c:124) instead of going on without the slots.
  if (← morelines) < 0 then
    error (b!"Out of memory@- too many lines in file")
  if !(← hush.get) then
    if (← setsig Sys.SIGTSTP .ign) == .dfl then
      discard <| setsig Sys.SIGTSTP .onsusp
      dosusp.set true
  -- If we are doing a recover and no filename was given, then execute an
  -- exrecover command with the -r option to type out the list of saved file
  -- names.  Otherwise set the remembered file name to the first argument
  -- file name so the "recover" initial command will find it.
  if (← recov.get) then
    if i ≥ n then                           -- ac == 0
      ppid.set 0
      setrupt
      let e ← Sys.execv Config.EXRECOVER #[b!"exrecover", b!"-r"]
      errno.set (-e).toInt
      filioerr Config.EXRECOVER
      exitex 1
    safecp savedfile.set (cstr av[i]!) FNSIZE b!"Filename too long" #[]
    i := i + 1                              -- *av++, ac--
  -- Initialize the argument list.
  let rest := av.extract i n
  argv0.set rest
  argc0.set rest.size
  args0.set rest[0]?
  erewind
  -- Initialize a temporary file (buffer) and set up terminal environment.
  -- Read user startup commands.
  resetlabFileinit.set false          -- setexit() (see `resetlabFileinit`)
  try
    setrupt
    intty.set (← c_isatty 0)
    -- lean-vi, not in the reference: on a terminal, and without `-s` or `-`, say at
    -- once for each helper that cannot be run from its compiled-in place (the
    -- package is not installed in /opt/lean-vi) what will not work.  The reference
    -- says nothing until `:preserve` or a recovery fails.
    if !fast && (← intty.get) then
      for (h, what) in [(Config.EXPRESERVE, b!":preserve and the copy at a hangup"),
                        (Config.EXRECOVER, b!"recovery (-r, :recover)")] do
        if (← Sys.access h Sys.X_OK) != 0 then
          let msg := (← progname.get) ++ b!": warning: cannot run " ++ h ++ b!": " ++
            what ++ b!" will not work\n"
          discard <| Sys.write 2 msg 0 msg.size.toUSize
    setvalue PROMPT (if (← intty.get) then 1 else 0)
    cp.set (← Sys.getenv "SHELL")
    match (← cp.get) with
    | some s =>
      if cget s 0 != 0 then
        safecp shell.set s ONMSZ b!"$SHELL too long" #[]
    | none => pure ()
    if fast || !(← intty.get) then
      setterm b!"dumb"
    else
      gettmode
      cp.set (← Sys.getenv "TERM")
      match (← cp.get) with
      | some t =>
        if cget t 0 != 0 then
          setterm t
      | none => pure ()
  catch
    | .reset => pure ()
    | e => throw e
  resetlabFileinit.set false          -- setexit()
  try
    -- "This is necessary because 'if (setexit() == 0 && !fast)' is rejected
    -- on the Cray": if (fast) goto skip;
    if !fast then
      let exinit ← Sys.getenv "EXINIT"
      globp.set (exinit.map CPtr.ofStr)
      if (match exinit with | some s => cget s 0 != 0 | none => false) then
        commands true true
      else
        globp.set none
        cp.set (← Sys.getenv "HOME")
        match (← cp.get) with
        | some home =>
          if cget home 0 != 0 then
            let max ← MAXBSIZE
            safecp genbuf.set home max b!"$HOME too long" #[]
            safecat (cstr (← genbuf.get)) genbuf.set b!"/.exrc" max b!"$HOME too long" #[]
            if (← iownit (cstr (← genbuf.get))) then
              source (cstr (← genbuf.get)) true
        | none => pure ()
      -- Allow local .exrc too.  This loses if . is $HOME, but nobody should
      -- notice unless they do stupid things like putting a version command
      -- in .exrc.  Besides, they should be using EXINIT, not .exrc, right?
      -- This may not be done anymore. GR
      let mut local_ := false
      match (← cp.get) with
      | none => local_ := true
      | some c =>
        if cget c 0 == 0 then
          local_ := true
        else
          -- getcwd(genbuf, MAXBSIZE) == NULL || strcmp(cp, genbuf) != 0
          let (rc, cwd) ← Sys.getcwd
          if rc < 0 then
            errno.set (-rc).toInt
            local_ := true
          else if cwd.size + 1 > (← MAXBSIZE) then
            errno.set 34                    -- ERANGE
            local_ := true
          else
            genbuf.set cwd
            if !(eq (some c) (some cwd)) then
              local_ := true
      if local_ then
        if (← iownit b!".exrc") then
          source b!".exrc" true
  catch
    | .reset => pure ()
    | e => throw e
  -- skip: init();  moved after prev 2 chunks to fix directory option
  let mut initdone := false
  while !initdone do
    initdone ← try
        init
        pure true
      catch
        | .reset => pure false
        | e => throw e
  -- Initial processing.  Handle tag, recover, and file argument implied next
  -- commands.  If going in as 'vi', then don't do anything, just set initev
  -- so we will do it later (from within visual).
  resetlabFileinit.set false          -- setexit()
  try
    if (← recov.get) then
      globp.set (some (CPtr.ofStr b!"recover"))
    else if (← tflag.get) != 0 then
      globp.set (some (CPtr.ofStr (if ivis then b!"tag" else b!"tag|p")))
    else if (← argc.get) != 0 then
      globp.set (some (CPtr.ofStr b!"next"))
    if ivis then
      initev.set (← globp.get)
    else if (← globp.get).isSome then
      inglobal.set 1
      commands true true
      inglobal.set 0
  catch
    | .reset => pure ()
    | e => throw e
  -- Vi command... go into visual.  Strange... everything in vi usually
  -- happens before we ever "start".
  if ivis then
    -- Don't have to be upward compatible with stupidity of starting editing
    -- at line $.
    if (← dol.get) > (← zero.get) then
      dot.set (← one.get)
    globp.set (some (CPtr.ofStr b!"visual"))
    -- setexit(): an error of the start-up visual session that is not caught
    -- by a visual CATCH comes back here, unless a caught `fileinit` failure
    -- has re-armed `resetlab` in the meantime (`fileinitResume`).
    resetlabFileinit.set false
    try
      commands true true
    catch
      | .reset => pure ()
      | e => throw e
  -- Clear out trash in state accumulated by startup, and then do the main
  -- command loop for a normal edit.  If you quit out of a 'vi' command by
  -- doing Q or ^\, you also fall through to here.
  seenprompt.set true
  ungetchar 0
  globp.set none
  initev.set none
  setlastchar (ch '\n')
  -- setexit(); commands(0, 0); cleanup(1); exitex(0);
  -- (this `setexit()` re-arms `resetlab`, see `resetlabFileinit`)
  resetlabFileinit.set false
  repeat
    try
      commands false false
      cleanup true
      exitex 0
    catch
      | .reset =>
        -- a `reset()` while `resetlab` is `fileinit`'s dead frame never gets
        -- here: it exits at the `reset()` site (`fileinitResume`).
        pure ()
      | e => throw e
  -- NOTREACHED
  return 0

end Vi
