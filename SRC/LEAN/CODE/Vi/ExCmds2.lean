/-
Port of `ex_cmds2.c` (reference: `oracle/resolved/ex_cmds2.c`).

Subroutines for the major command loop (`commands`, ex_cmds.c), processing of
the argument list, and the central error routines (`error`, `serror`,
`error0`, `error1`).

Representation notes
* The routines that never return in C (`error`, `error1`, `verror`, and
  `serror` with a non-NULL format) are implemented as the raw entries
  `error_`, `error1_`, `verror_`, `serror_` of the header; every path through
  them ends in `throw Unwind.reset`, `throw Unwind.vreset` or the exit of the
  process (`exitex`).
* `pflag`/`nflag` are C `bool`s (`short`) that the reference increments; the
  cells are `Int` and `pflag++`/`nflag++` wrap like a `short` (`cshort`).
-/
import CODE.Vi.Basic
import CODE.Vi.Sys
import CODE.Vi.CStr
import CODE.Vi.G
import CODE.Vi.H.ExCmds
import CODE.Vi.H.ExCmds2
import CODE.Vi.H.ExGet
import CODE.Vi.H.ExIo
import CODE.Vi.H.ExPut
import CODE.Vi.H.ExSubr
import CODE.Vi.H.ExTemp
import CODE.Vi.H.ExV
import CODE.Vi.H.ExVadj
import CODE.Vi.H.ExVget
import CODE.Vi.H.ExVput
import CODE.Vi.H.ExVwind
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

/-! ex_cmds2.c:99 `cmdreg` — is there a single letter indicating a named
buffer next? -/
forward_impl cmdreg := do
  let mut c : Int := 0
  let wh ← skipwh
  -- `wh && isalpha(peekchar())`: no look-ahead unless white space was skipped
  if wh != 0 then
    if (← isalpha (← peekchar)) then
      c ← getchar
  return c

/-! ex_cmds2.c:113 `endcmd` — tell whether the character ends a command. -/
forward_impl endcmd := fun c => do
  if c == ch '\n' || c == EOF then
    endline.set true
    return true
  if c == ch '|' || c == ch '"' then
    endline.set false
    return true
  return false

/-! ex_cmds2.c:134 `eol` — insist on the end of the command. -/
forward_impl eol := do
  if !(← skipend) then
    error (b!"Extra chars|Extra characters at end of command")
  ignnEOF

/-! ex_cmds2.c:150 `error0` — guts of the pre-printing error processing.
If in visual and catching errors, then we dont mung up the internals, just
fixing up the echo area for the print.  Otherwise we reset a number of
externals, and discard unused input.

`input = strend(input) - 1; if (*input == '\n')`: with nothing left of the
input line this looks at the last character consumed (`input[-1]`).  If
`input` stands at the very start of an empty string, C reads the byte before
the string; the port reads 0 there (`CPtr.get`), see UB-CMDS2-1. -/
forward_impl error0 := do
  if (← vcatch.get) then
    if (← splitw.get) == 0 then
      fixech
    if (← SO.get).isNone || (← SE.get).isNone then
      dingdong
    return
  match (← input.get) with
  | some p =>
    if (← exitoneof.get) != 0 then
      let n := cstrlenFrom p.buf p.pos
      if p.get ((n : Int) - 1) == 10 then
        setlastchar (ch '\n')
      input.set none
  | none => pure ()
  setoutt
  flush
  resetflav
  if (← SO.get).isNone || (← SE.get).isNone then
    dingdong
  if (← inopen.get) != 0 then
    -- We are coming out of open/visual ungracefully.
    -- Restore TCOLUMNS, undo, and fix tty mode.
    TCOLUMNS.set (← OCOLUMNS.get)
    undvis
    ostop (← normf.get)
    putnl
  inopen.set 0
  holdcm.set false

/-! ex_cmds2.c:198 `error1` — post error printing processing.  Close the i/o
file if left open.  If catching in visual then throw to the visual catch,
else if a child after a fork, then exit.  Otherwise, in the normal command
mode error case, finish state reset, and throw to top.

`if (inglobal) setlastchar('\n')` is dead code in the reference (`inglobal`
was cleared a few lines above); it is kept as written. -/
forward_impl error1_ := fun str => do
  if (← io.get) > 0 then
    -- close(io) (ex_cmds2.c:203) stores its errno when it fails: EBADF after
    -- gglob closed io at the end of the shell's output without resetting it
    -- (ex_io.c:337, then "No match"; fix29c)
    let rc ← Sys.close (← io.get).toNat.toUInt32
    if rc < 0 then
      errno.set (-rc).toInt
    io.set (-1)
  let die := (← Sys.getpid).toInt != (← ppid.get)    -- Only children die
  inglobal.set 0
  inappend.set false
  globp.set none
  vmacp.set none
  vglobp.set none
  if (← vcatch.get) && !die then
    inopen.set 1
    vcatch.set false
    if str.isSome then
      noonl
    fixol
    throw Unwind.vreset
  if str.isSome && !(← vcatch.get) then
    putNFL
  if die then
    exitex 1
  if (← exitoneof.get) != 0 then
    -- ex_cmds2.c:222 lseek(0, 0, SEEK_END): fails with ESPIPE on a pipe or a
    -- terminal and that errno stays visible (fix29: a failed register write in vi)
    let r ← Sys.lseek 0 0 Sys.SEEK_END
    if r < 0 then
      errno.set (-r).toInt
  if (← inglobal.get) != 0 then
    setlastchar (ch '\n')
  while (← lastchar) != ch '\n' && (← lastchar) != EOF do
    ignchar
  ungetchar 0
  endline.set true
  -- reset(): jumps to whatever `resetlab` holds; a dead `fileinit` frame
  -- (`resetlabFileinit`) exits here, nothing in between runs.
  fileinitResume
  throw Unwind.reset

/-! ex_cmds2.c:238 `error` — print out the message in the error message file
at `str`, with the `printf` arguments `args`.

`serror` never returns, so the reference's `writing = 0` behind it is
unreachable (`writing` stays set); kept as written. -/
forward_impl error_ := fun str args => do
  error0
  vmerror str args
  if (← writing.get) then
    serror (b!" [Warning - %s is incomplete]") #[.str (← file.get)]
    writing.set false
  error1 str

/-! ex_cmds2.c:259 `verror` — same as `error()`, but using a `va_list` as
argument.  `error(NULL)` never returns; the statements behind it are
unreachable in the reference and kept as written. -/
forward_impl verror_ := fun str args => do
  error0
  vmerror str args
  error none
  if (← writing.get) then
    serror (b!" [Warning - %s is incomplete]") #[.str (← file.get)]
    writing.set false
  error1 str

/-! ex_cmds2.c:277 `erewind` — rewind the argument list. -/
forward_impl erewind := do
  argc.set (← argc0.get)
  argv.set 0
  args.set (← args0.get)
  argsOff.set (← args0Off.get)
  if (← argc.get) > 1 && !(← hush.get) then
    discard <| ex_printf (← mesg (b!"%d files@to edit")) #[.int (← argc.get)]
    if (← inopen.get) != 0 then
      discard <| putchar (ch ' ')
    else
      putNFL

/-! ex_cmds2.c:293 `fixol` — prepare the output state for a message in
open/visual. -/
forward_impl fixol := do
  if (← Outchar.get) != .vputchar then
    flush
    if (← state.get) == ONEOPEN || (← state.get) == HARDOPEN then
      destline.set 0
      outline.set 0
    Outchar.set .vputchar
    vcontin true
  else
    if (← destcol.get) != 0 then
      vclreol
    vclean

/-! ex_cmds2.c:312 `exclam` — does an `!` character follow in the command
stream? -/
forward_impl exclam := do
  if (← peekchar) == ch '!' then
    ignchar
    return true
  return false

/-! ex_cmds2.c:326 `makargs` — make an argument list for e.g. next.

In C `argv0`/`args0` (and `args` after `erewind`) point into `frob`; the port
keeps values and records the aliasing (`argvIsFrob`, `args0Off`, see
`Vi.G.Argv`), so that a later `gglob(&frob)` which fails after overwriting
part of `frob` changes the current list as it does in the reference. -/
forward_impl makargs := do
  gglob .frob
  let f ← frob.get
  argc0.set f.argc0
  argv0.set f.argv
  args0.set f.argv[0]?
  argvIsFrob.set true
  args0Off.set ((← frobPtr.get).getD 0 none)
  erewind

/-! ex_cmds2.c:340 `next` — advance to next file in argument list.

`args` is non-null whenever `argc != 0` (`args` is `argv0[argc0 - argc]`);
`argv` is never null in the port, so `strend(args) + 1` is not needed. -/
forward_impl next := do
  if (← argc.get) == 0 then
    error (b!"No more files@to edit")
  morargc.set (← argc.get)
  let a := (← args.get).getD ByteArray.empty
  isalt.set ((if cstrcmp (cstr (← altfile.get)) (cstr a) == 0 then 1 else 0) + 1)
  if cget (← savedfile.get) 0 != 0 then
    altfile.set (lcpy (← savedfile.get) FNSIZE)
  safecp savedfile.set a FNSIZE (b!"File name too long") #[]
  argc.modify (· - 1)
  argv.modify (· + 1)
  args.set (← argv0.get)[(← argv.get)]?
  argsOff.set ((← frobPtr.get).getD (← argv.get) none)

/-! ex_cmds2.c:360 `newline` — eat trailing flags and offsets after a
command, saving for possible later post-command prints.

`listf` is a `Bool` cell: `listf++` makes it true (the reference's `short`
would wrap to 0 after 65536 `l` flags in one command, DEV-CMDS2-2). -/
forward_impl newline := do
  resetflav
  repeat
    let c ← getchar
    if c == ch '^' || c == ch '-' then
      poffset.modify (· - 1)
    else if c == ch '+' then
      poffset.modify (· + 1)
    else if c == ch 'l' then
      listf.set true
    else if c == ch '#' then
      nflag.modify fun v => cshort (v + 1)
    else if c == ch 'p' then
      listf.set false
    else if c == ch ' ' || c == ch '\t' then
      continue
    else if c == ch '"' then
      comment
      setflav
      return
    else
      if !(← endcmd c) then
        serror (b!"Extra chars|Extra characters at end of \"%s\" command") #[.str (← Command.get)]
      if c == EOF then
        ungetchar c
      setflav
      return
    pflag.modify fun v => cshort (v + 1)

/-! ex_cmds2.c:417 `nomore` — before quit or respec of arg list, check that
there are no more files in the arg list. -/
forward_impl nomore := do
  if (← argc.get) == 0 || (← morargc.get) == (← argc.get) then
    return
  morargc.set (← argc.get)
  merror (b!"%d more file") #[.int (← argc.get)]
  serror (b!"%s@to edit") #[.str (plural (← argc.get))]

/-! ex_cmds2.c:432 `quickly` — before edit of new file check that either an
`!` follows or the file has not been changed. -/
forward_impl quickly := do
  if (← exclam) then
    return true
  if (← chng.get) != 0 && (← dol.get) > (← zero.get) then
    xchng.set 0
    error (b!"No write@since last change (:%s! overrides)") #[.str (← Command.get)]
  return false

/-! ex_cmds2.c:452 `resetflav` — reset the flavor of the output to print mode
with no numbering. -/
forward_impl resetflav := do
  if (← inopen.get) != 0 then
    return
  listf.set false
  nflag.set 0
  pflag.set 0
  poffset.set 0
  setflav

/-! ex_cmds2.c:469 `serror` — print an error message with a `%s` type
argument to printf.  Message text comes from error message file. -/
forward_impl serror_ := fun str args => do
  if str.isNone then
    return
  error0
  vsmerror str args
  error1 str

/-! ex_cmds2.c:489 `setflav` — set the flavor of the output based on the
flags given and the number and list options to either number or not number
lines and either use normally decoded (ARPAnet standard) characters or list
mode, where end of lines are marked and tabs print as ^I. -/
forward_impl setflav := do
  if (← inopen.get) != 0 then
    return
  discard <| setnumb ((← nflag.get) != 0 || (← value NUMBER) != 0)
  discard <| setlist ((← listf.get) || (← value LIST) != 0)
  setoutt

/-! ex_cmds2.c:503 `skipend` — skip white space and tell whether command ends
then. -/
forward_impl skipend := do
  pastwh
  if !(← endcmd (← peekchar)) then
    return false
  return (← peekchar) != ch '"'

/-- ex_cmds2.c:516 `foocmd` — function-local `static char foocmd[2]` of
`tailspec`: the one-character command name `Command` points to. -/
initialize tailspec_foocmd : Cell ByteArray ← Cell.new ⟨#[0, 0]⟩

/-! ex_cmds2.c:514 `tailspec` — set the command name for non-word commands.
`Command = foocmd`: `Command` holds the C string value of `foocmd` (the byte
`(char)c`; empty for a NUL).  The only writer of `foocmd` is this function,
so the value never goes stale. -/
forward_impl tailspec := fun c => do
  tailspec_foocmd.modify fun f => f.set! 0 (tochar c)
  Command.set (cstr (← tailspec_foocmd.get))

/-! ex_cmds2.c:527 `tail` — try to read off the rest of the command word.
If alphabetics follow, then this is not the command we seek. -/
forward_impl tail := fun comm => do
  tailprim comm 1 false

/-! ex_cmds2.c:534 `tail2of`. -/
forward_impl tail2of := fun comm => do
  tailprim comm 2 false

/-- ex_cmds2.c:540 `tcommand` — the command word collected by `tailprim`
(`char tcommand[20]`).  The buffer persists between calls: with `xi == 0`
and nothing matched `tailprim` looks at a stale `tcommand[0]`. -/
initialize tcommand : Cell ByteArray ← Cell.new ⟨Array.replicate 20 0⟩

/-! ex_cmds2.c:543 `tailprim`.  `cp` is the offset into `tcommand`, `ci` the
offset into `comm`. -/
forward_impl tailprim := fun comm xi notinvis => do
  let mut cp : Nat := 0
  let mut ci : Nat := 0
  let mut i := xi
  Command.set comm
  while i > 0 do
    let b := cget comm ci
    tcommand.modify fun t => t.set! cp b
    cp := cp + 1
    ci := ci + 1
    i := i - 1
  repeat
    -- `*comm && peekchar() == *comm`
    if cget comm ci == 0 then
      break
    if (← peekchar) != schar (cget comm ci) then
      break
    let g ← getchar
    tcommand.modify fun t => t.set! cp (tochar g)
    cp := cp + 1
    ci := ci + 1
  let mut c ← peekchar
  let hibit := (0o200 : Int) ||| (← QUOTE.get)
  if notinvis || (← isalpha c) || (xi == 0 && (c &&& hibit) == 0o200) then
    -- Of the trailing lp funny business, only dl and dp
    -- survive the move from ed to ex.
    let t0 := cget (← tcommand.get) 0
    let ret := (t0 == 0x64 && any c (b!"lp")) || (t0 == 0x73 && any c (b!"gcr"))
    if !ret then
      repeat
        if !(cp < 19) then
          break
        c ← peekchar
        if !((← isalpha c) || (xi == 0 && (c &&& hibit) == 0o200)) then
          break
        let g ← getchar
        tcommand.modify fun t => t.set! cp (tochar g)
        cp := cp + 1
      tcommand.modify fun t => t.set! cp 0
      if notinvis then
        serror (b!"What?|%s: No such command from open/visual") #[.str (cstr (← tcommand.get))]
      else
        serror (b!"What?|%s: Not an editor command") #[.str (cstr (← tcommand.get))]
  -- ret:
  tcommand.modify fun t => t.set! cp 0

/-! ex_cmds2.c:591 `vcontin` — continue after a `:` command from
open/visual.  (`EATQS` is not defined in the frozen build.) -/
forward_impl vcontin := fun ask => do
  if (← vcnt.get) > 0 then
    vcnt.modify fun v => -v
  if (← inopen.get) != 0 then
    if (← state.get) != VISUAL then
      -- We don't know what a shell command may have left on
      -- the screen, so we move the cursor to the right place
      -- and then put out a newline.  But this makes an extra
      -- blank line most of the time so we only do it for :sh
      -- since the prompt gets left on the screen.
      --
      -- BUG: :!echo longer than current line \\c
      -- will screw it up, but be reasonable!
      if (← state.get) == CRTOPEN then
        termreset
        vgoto (← WECHO.get) 0
      if !ask then
        discard <| putch (ch '\r')
        discard <| putch (ch '\n')
      return
    if ask then
      merror (b!"[Hit return to continue] ") #[]
      getline ((← fendcore.get).get! (← dot.get))
      flush
    if ask then
      if (← getkey) == ch ':' then
        -- Ugh. Extra newlines, but no other way
        discard <| putch (ch '\n')
        outline.set (← WECHO.get)
        ungetkey (ch ':')
    vclrech true
    if (← Peekkey.get) != ch ':' then
      putpad (← TI.get)
      tostart

/-! ex_cmds2.c:658 `vnfl` — put out a newline (before a shell escape) if in
open/visual.  `vtube[WECHO]` is a valid row whenever `inopen` is set; a null
row (C: `vclrcell(NULL, WCOLS)`, a crash) is skipped. -/
forward_impl vnfl := do
  if (← inopen.get) != 0 then
    if (← state.get) != VISUAL && (← state.get) != CRTOPEN && (← destline.get) ≤ (← WECHO.get) then
      vclean
    else
      vmoveitup 1 false
    vgoto (← WECHO.get) 0
    match (← vtube.get)[(← WECHO.get).toNat]? with
    | some (some row) => vclrcell row (← WCOLS.get)
    | _ => pure ()
    tostop
  flush

end Vi
