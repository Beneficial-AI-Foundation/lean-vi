/-
Port of `ex_cmds.c` (reference: `oracle/resolved/ex_cmds.c`).

Main loop for command mode command decoding.  A few commands are executed
here, but the main function is to strip command addresses, do a little
address oriented processing and call command routines to do the real work.

Structure of the port
* The reference's `commands()` is one `for (;;)` around a big `switch` with
  `goto`s between the cases.  Each case is a private function `cmds_…` below
  (named after the command or the C label); a function returns what the C
  code does next:
  - `.cont`  — `continue` (next command),
  - `.ret`   — `return` from `commands()`,
  - `.again` — control reaches `switch (c)` again (the code behind the label
    `notinvis:`, should `tailprim` ever return there).
  Shared tails reached by `goto` (`print:`, `quit:`, `wq:`, `editcmd:`,
  `doecmd:`, `recovnext:`, `changdir:`, `casek:`, `suspend:`, `substitute:`,
  `caseline:`, `numberit:`) are functions called by every case that jumps
  there, so the order of effects is the one of the C code.
* The locals of `commands()` that live across iterations (`lchng`, `hadpr`)
  are per-invocation cells in `CmdsCtx` (`commands` is re-entered
  recursively by `global`, `source`, macros, …); `given` and `seensemi` are
  set once per iteration and passed by value.
* `commands()` installs no `setexit`: an error unwinds through it to the
  `setexit()` of the caller (`main`, `source`, …), which re-enters
  `commands()` from the top (fresh `lchng`, `hadpr`).  Nothing is caught
  here.
* `addr1`/`addr2` are `Option Nat` (`none` = null pointer).
-/
import CODE.Vi.Basic
import CODE.Vi.Sys
import CODE.Vi.CStr
import CODE.Vi.G
import CODE.Vi.H.Ex
import CODE.Vi.H.ExAddr
import CODE.Vi.H.ExCmds
import CODE.Vi.H.ExCmds2
import CODE.Vi.H.ExCmdsub
import CODE.Vi.H.ExGet
import CODE.Vi.H.ExIo
import CODE.Vi.H.ExPut
import CODE.Vi.H.ExRe
import CODE.Vi.H.ExSet
import CODE.Vi.H.ExSubr
import CODE.Vi.H.ExTemp
import CODE.Vi.H.ExUnix
import CODE.Vi.H.ExV
import CODE.Vi.H.ExVersion
import CODE.Vi.H.ExVops
import CODE.Vi.H.ExVops2
import CODE.Vi.H.ExVput
import CODE.Vi.H.Printf

namespace Vi

/-- Character constant as a C `int`. -/
@[inline] private def ch (c : Char) : Int := c.toNat

/-- What the C code does after a case of the `switch` in `commands()`. -/
private inductive CmdsNext where
  /-- `continue;` — go on with the next command. -/
  | cont
  /-- `return;` — leave `commands()`. -/
  | ret
  /-- Control arrives at `switch (c)` again (after `notinvis:`). -/
  | again

/-- The locals of one invocation of `commands()`. -/
private structure CmdsCtx where
  /-- `lchng` — the value of `chng` at the last `nochng()`. -/
  lchng : IO.Ref Int
  /-- `hadpr` — a prompt was printed (never cleared within one invocation). -/
  hadpr : IO.Ref Bool
  /-- `given` — number of addresses given with the current command. -/
  given : Int := 0
  /-- `seensemi` — the addresses were separated by `;`. -/
  seensemi : Bool := false

/-- ex_cmds.c:91 macro `nochng()` — `lchng = chng`. -/
@[inline] private def nochng (ctx : CmdsCtx) : ViM Unit := do
  ctx.lchng.set (← chng.get)

/-- `addr1` as a line-table index where the C code dereferences or passes the
pointer (non-null there). -/
@[inline] private def A1 : ViM Nat := do
  return (← addr1.get).getD 0

/-- `addr2` as a line-table index (see `A1`). -/
@[inline] private def A2 : ViM Nat := do
  return (← addr2.get).getD 0

/-- ex_cmds.c:530 label `print:` — the tail of `print`, `list`, `number`
and of the autoprint. -/
private def cmds_print : ViM CmdsNext := do
  nonzero
  if (← CL.get).isSome then
    if (← span) > (← TLINES.get) then
      flush1
      vclear
  -- signed (FIX10): `p 2` / `%p 2` with a `dol` below `zero`
  plines ((← addr1I).getD 0) ((← addr2I).getD 0) true
  return .cont

/-- ex_cmds.c:216 label `notinvis:` — `tailprim(Command, 1, 1)`: the command
is not available from open/visual.  `tailprim` ends in `serror` for every
command that jumps here (`tcommand[0]` is `a`, `c`, `i` or `o`); should it
return, the C code continues with `switch (c)`. -/
private def cmds_notinvis : ViM CmdsNext := do
  tailprim (← Command.get) 1 true
  return .again

/-- ex_cmds.c:351 label `doecmd:` — read in the new file for `edit`, `next`,
`rewind`. -/
private def cmds_doecmd (ctx : CmdsCtx) (c : Int) : ViM CmdsNext := do
  init
  addr2.set (some (← zero.get))
  laste.set true
  synced
  rop c
  tlaste
  laste.set false
  synced
  nochng ctx
  return .cont

/-- ex_cmds.c:342 label `editcmd:` — `edit`/`ex` (and `visual` from
open/visual, with `c = 'e'`). -/
private def cmds_editcmd (ctx : CmdsCtx) (c0 : Int) : ViM CmdsNext := do
  let mut c := c0
  let bang ← exclam
  if !bang && (← chng.get) != 0 then
    c := ch 'E'
  filename c
  if c == ch 'E' then
    ungetchar (← lastchar)
    discard quickly
  setnoaddr
  cmds_doecmd ctx c

/-- ex_cmds.c:596 label `recovnext:` — the body of `recover` (also reached
from `next` when `recov` is set). -/
private def cmds_recovnext (ctx : CmdsCtx) (c : Int) : ViM CmdsNext := do
  init
  addr2.set (some (← zero.get))
  laste.set true
  synced
  recover
  rop2
  revocer
  if (← status.get) == 0 then
    rop3 c
  if (← dol.get) != (← zero.get) then
    change
  tlaste
  laste.set false
  nochng ctx
  return .cont

/-- ex_cmds.c:279 label `changdir:` — the body of `cd`/`chdir`. -/
private def cmds_changdir : ViM CmdsNext := do
  if cget (← savedfile.get) 0 == 0x2f || (← value WARN) == 0 then
    discard exclam
  else
    discard quickly
  let mut p : ByteArray := ByteArray.empty
  if (← skipend) then
    match (← Sys.getenv "HOME") with
    | some h => p := h
    | none => error (b!"Home directory unknown")
  else
    getone
    p ← file.get
  eol
  let rc ← Sys.chdir p
  if rc < 0 then
    errno.set (-rc).toInt
    filioerr p
  if cget (← savedfile.get) 0 != 0x2f then
    edited.set false
  return .cont

/-- ex_cmds.c:222 `case 'a'` — abbreviate, args, append. -/
private def cmds_a (ctx : CmdsCtx) : ViM CmdsNext := do
  let pc ← peekchar
  if pc == ch 'b' then
    -- abbreviate
    tail (b!"abbreviate")
    setnoaddr
    mapcmd false true
    anyabbrs.set true
    return .cont
  if pc == ch 'r' then
    -- args
    tail (b!"args")
    setnoaddr
    eol
    pargs
    return .cont
  -- append
  if (← inopen.get) != 0 then
    return (← cmds_notinvis)
  tail (b!"append")
  setdot
  aiflag.set (← exclam)
  newline
  vmacchng false
  deletenone
  setin (← A2)
  inappend.set true
  discard <| append .gettty (← A2)
  inappend.set false
  nochng ctx
  return .cont

/-- ex_cmds.c:257 `case 'c'` — copy, cd, chdir, change. -/
private def cmds_c (ctx : CmdsCtx) : ViM CmdsNext := do
  let pc ← peekchar
  if pc == ch 'o' then
    -- copy
    tail (b!"copy")
    vmacchng false
    move
    return .cont
  else if pc == ch 'd' then
    -- cd
    tail (b!"cd")
    return (← cmds_changdir)
  else if pc == ch 'h' then
    -- chdir
    ignchar
    if (← peekchar) == ch 'd' then
      tail2of (b!"chdir")
      return (← cmds_changdir)
    if (← inopen.get) != 0 then
      tailprim (b!"change") 2 true
    tail2of (b!"change")
  else
    if (← inopen.get) != 0 then
      return (← cmds_notinvis)
    tail (b!"change")
  -- change
  aiflag.set (← exclam)
  setCNL
  vmacchng false
  -- FIX10: after `%` `addr1` may be a `dol` below `zero`: setin's
  -- `getline(*addr)` reads in front of the line table
  if (← addr1I).getD 0 < 0 then
    Sys.crash
  setin (← A1)
  delete false
  inappend.set true
  -- `addr1 - 1`: `delete` has checked `addr1 != zero` (`nonzero()`)
  discard <| append .gettty ((← A1) - 1)
  inappend.set false
  nochng ctx
  return .cont

/-- ex_cmds.c:323 `case 'd'` — delete.  Caution: dp and dl have special
meaning already. -/
private def cmds_d : ViM CmdsNext := do
  tail (b!"delete")
  let c ← cmdreg
  setCNL
  vmacchng false
  if c != 0 then
    YANKreg c
  delete false
  appendnone
  vkillDEL
  return .cont

/-- ex_cmds.c:340 `case 'e'` — edit, ex. -/
private def cmds_e (ctx : CmdsCtx) (c : Int) : ViM CmdsNext := do
  if (← peekchar) == ch 'x' then
    tail (b!"ex")
  else
    tail (b!"edit")
  cmds_editcmd ctx c

/-- ex_cmds.c:366 `case 'f'` — file. -/
private def cmds_f (c : Int) : ViM CmdsNext := do
  tail (b!"file")
  setnoaddr
  filename c
  noonl
  return .cont

/-- ex_cmds.c:377 `case 'g'` — global. -/
private def cmds_g (ctx : CmdsCtx) : ViM CmdsNext := do
  tail (b!"global")
  let bang ← exclam
  global (!bang)
  nochng ctx
  return .cont

/-- ex_cmds.c:384 `case 'i'` — insert. -/
private def cmds_i (ctx : CmdsCtx) : ViM CmdsNext := do
  if (← inopen.get) != 0 then
    return (← cmds_notinvis)
  tail (b!"insert")
  setdot
  nonzero
  aiflag.set (← exclam)
  newline
  vmacchng false
  deletenone
  setin (← A2)
  inappend.set true
  -- `addr2 - 1`: `nonzero()` above guarantees `addr2 >= addr1 > zero`
  discard <| append .gettty ((← A2) - 1)
  inappend.set false
  if (← dot.get) == (← zero.get) && (← dol.get) > (← zero.get) then
    dot.set (← one.get)
  nochng ctx
  return .cont

/-- ex_cmds.c:404 `case 'j'` — join. -/
private def cmds_j (ctx : CmdsCtx) : ViM CmdsNext := do
  tail (b!"join")
  let c ← exclam
  setcount
  nonzero
  newline
  vmacchng false
  -- `if (given < 2 && addr2 != dol) addr2++;` (FIX10: signed, `addr2I`)
  if ctx.given < 2 && (← addr2I) != some (← dol.get) then
    setAddr2I ((← addr2I).getD 0 + 1)
  join c
  return .cont

/-- ex_cmds.c:418 label `casek:` — the body of `k` and `mark`.

UB note (UB-CMDS-1): `names[c - 'a']` is indexed with any character the
locale calls lower case; for a byte above `z` (single-byte non-C locales) the
reference writes outside `names[27]`.  The port ignores a store outside the
array. -/
private def cmds_casek : ViM CmdsNext := do
  pastwh
  let c ← getchar
  if (← endcmd c) then
    serror (b!"Mark what?|%s requires following letter") #[.str (← Command.get)]
  newline
  if !(← islower c) then
    error (b!"Bad mark|Mark must specify a letter")
  setdot
  nonzero
  let v := (← fendcore.get).get! (← A2)
  let i := c - ch 'a'
  if 0 ≤ i && i < 27 then
    names.modify fun a => a.set! i.toNat (v - v % 2)
  anymarks.set true
  return .cont

/-- ex_cmds.c:435 `case 'l'` — list. -/
private def cmds_l : ViM CmdsNext := do
  tail (b!"list")
  setCNL
  discard <| setlist true
  pflag.set 0
  cmds_print

/-- ex_cmds.c:442 `case 'm'` — map, mark, move. -/
private def cmds_m : ViM CmdsNext := do
  if (← peekchar) == ch 'a' then
    ignchar
    if (← peekchar) == ch 'p' then
      -- map
      tail2of (b!"map")
      setnoaddr
      mapcmd false false
      return .cont
    -- mark
    tail2of (b!"mark")
    return (← cmds_casek)
  -- move
  tail (b!"move")
  vmacchng false
  move
  return .cont

/-- ex_cmds.c:919 label `numberit:` — the body of `#` and `number`. -/
private def cmds_numberit : ViM CmdsNext := do
  setCNL
  discard <| setnumb true
  pflag.set 0
  cmds_print

/-- ex_cmds.c:462 `case 'n'` — number, next. -/
private def cmds_n (ctx : CmdsCtx) : ViM CmdsNext := do
  if (← peekchar) == ch 'u' then
    tail (b!"number")
    return (← cmds_numberit)
  -- next
  tail (b!"next")
  setnoaddr
  if !(← exclam) then
    ckaw
  discard quickly
  if (← getargs) then
    makargs
  next
  let c := ch 'e'
  filename c
  if (← recov.get) then
    return (← cmds_recovnext ctx c)
  cmds_doecmd ctx c

/-- ex_cmds.c:483 `case 'o'` — open. -/
private def cmds_o (ctx : CmdsCtx) : ViM CmdsNext := do
  tail (b!"open")
  oop
  pflag.set 0
  nochng ctx
  return .cont

/-- ex_cmds.c:490 `case 'p': case 'P'` — put, preserve, print. -/
private def cmds_p : ViM CmdsNext := do
  let pc ← peekchar
  if pc == ch 'u' then
    -- put
    tail (b!"put")
    setdot
    let c ← cmdreg
    eol
    vmacchng false
    if c != 0 then
      putreg c
    else
      put 0
    return .cont
  else if pc == ch 'r' then
    ignchar
    if (← peekchar) == ch 'e' then
      -- preserve
      tail2of (b!"preserve")
      eol
      if !(← preserve) then
        error (b!"Preserve failed!")
      else
        error (b!"File preserved.")
    tail2of (b!"print")
  else
    tail (b!"print")
  -- print
  setCNL
  pflag.set 0
  cmds_print

/-- ex_cmds.c:546 label `quit:` — leave the editor.  `callNomore` is false
only for `quit!` (the C code jumps over `nomore()` there: `if (!c) quit:
nomore();`). -/
private def cmds_quit (callNomore : Bool) : ViM CmdsNext := do
  if callNomore then
    nomore
  if (← inopen.get) != 0 then
    vgoto (← WECHO.get) 0
    if !(← ateopr) then
      vnfl
    else
      tostop
    flush
    discard <| setty (← normf.get)
  cleanup true
  exitex 0

/-- ex_cmds.c:540 `case 'q'` — quit. -/
private def cmds_q : ViM CmdsNext := do
  tail (b!"quit")
  setnoaddr
  let c ← quickly
  eol
  cmds_quit (!c)

/-- ex_cmds.c:561 `case 'r'` — rewind, recover, read. -/
private def cmds_r (ctx : CmdsCtx) (c0 : Int) : ViM CmdsNext := do
  let mut c := c0
  if (← peekchar) == ch 'e' then
    ignchar
    let pc ← peekchar
    if pc == ch 'w' then
      -- rewind
      tail2of (b!"rewind")
      setnoaddr
      if !(← exclam) then
        ckaw
        if (← chng.get) != 0 && (← dol.get) > (← zero.get) then
          error (b!"No write@since last change (:rewind! overrides)")
      eol
      erewind
      next
      c := ch 'e'
      ungetchar (← lastchar)
      filename c
      return (← cmds_doecmd ctx c)
    else if pc == ch 'c' then
      -- recover
      tail2of (b!"recover")
      setnoaddr
      c := ch 'e'
      let bang ← exclam
      if !bang && (← chng.get) != 0 then
        c := ch 'E'
      filename c
      if c == ch 'E' then
        ungetchar (← lastchar)
        discard quickly
      return (← cmds_recovnext ctx c)
    tail2of (b!"read")
  else
    tail (b!"read")
  -- read
  if cget (← savedfile.get) 0 == 0 && (← dol.get) == (← zero.get) then
    c := ch 'e'
  pastwh
  vmacchng false
  if (← peekchar) == ch '!' then
    setdot
    ignchar
    unix0 false
    filter 0
    return .cont
  filename c
  rop c
  nochng ctx
  if (← inopen.get) != 0 && (← endline.get) then
    -- `addr1 > zero && addr1 < dol` (a null `addr1` is not above `zero`)
    match (← addr1.get) with
    | some a1 =>
      if a1 > (← zero.get) && a1 < (← dol.get) then
        dot.set (a1 + 1)
    | none => pure ()
  return .cont

/-- ex_cmds.c:686 label `suspend:` — the body of `stop`/`suspend`. -/
private def cmds_suspend : ViM CmdsNext := do
  if (← ldisc.get) == 0 then
    error (b!"Old tty driver|Not using new tty driver/shell")
  let c ← exclam
  eol
  if !c then
    ckaw
  onsusp (Sys.SIGTSTP.toNat : Int)
  return .cont

/-- ex_cmds.c:711 label `substitute:` — run the substitute; `c` is the
command character (`s`, `&` or `~`). -/
private def cmds_substitute (c : Int) : ViM CmdsNext := do
  vmacchng false
  if (← substitute c) == 0 then
    pflag.set 0
  return .cont

/-- ex_cmds.c:706 `case '&': case '~':` and the fall-through from `case 's'`
— substitute. -/
private def cmds_amp (c : Int) : ViM CmdsNext := do
  Command.set (b!"substitute")
  if c == ch 's' then
    tail (← Command.get)
  cmds_substitute c

/-- ex_cmds.c:637 `case 's'` — set, shell, source, stop, suspend,
substitute.  Caution: 2nd char cannot be c, g, or r because these have
meaning to substitute. -/
private def cmds_s (c : Int) : ViM CmdsNext := do
  let pc ← peekchar
  if pc == ch 'e' then
    -- set
    tail (b!"set")
    setnoaddr
    set
    return .cont
  else if pc == ch 'h' then
    -- shell
    tail (b!"shell")
    setNAEOL
    vnfl
    putpad (← TE.get)
    flush
    let f ← unixex (b!"-i") none 0 0
    unixwt true f
    vcontin false
    return .cont
  else if pc == ch 'o' then
    -- source
    tail (b!"source")
    setnoaddr
    getone
    eol
    source (← file.get) false
    return .cont
  else if pc == ch 't' then
    -- stop
    tail (b!"stop")
    return (← cmds_suspend)
  else if pc == ch 'u' then
    discard getchar
    if (← peekchar) == ch 'b' then
      tail2of (b!"substitute")
      return (← cmds_substitute c)
    -- suspend
    tail2of (b!"suspend")
    return (← cmds_suspend)
  -- fall into ...
  cmds_amp c

/-- ex_cmds.c:718 `case 't'` — tag, t. -/
private def cmds_t (ctx : CmdsCtx) : ViM CmdsNext := do
  if (← peekchar) == ch 'a' then
    tail (b!"tag")
    tagfind (← exclam)
    if (← inopen.get) == 0 then
      ctx.lchng.set ((← chng.get) - 1)
    else
      nochng ctx
    return .cont
  tail (b!"t")
  vmacchng false
  move
  return .cont

/-- ex_cmds.c:733 `case 'u'` — unmap, unabbreviate, undo. -/
private def cmds_u : ViM CmdsNext := do
  if (← peekchar) == ch 'n' then
    ignchar
    let pc ← peekchar
    if pc == ch 'm' then
      -- unmap
      tail2of (b!"unmap")
      setnoaddr
      mapcmd true false
      return .cont
    else if pc == ch 'a' then
      -- unabbreviate
      tail2of (b!"unabbreviate")
      setnoaddr
      mapcmd true true
      anyabbrs.set true
      return .cont
    -- undo
    tail2of (b!"undo")
  else
    tail (b!"undo")
  setnoaddr
  markDOT
  let c ← exclam
  newline
  undo c
  return .cont

/-- ex_cmds.c:762 `case 'v'` — version, visual, v. -/
private def cmds_v (ctx : CmdsCtx) : ViM CmdsNext := do
  let pc ← peekchar
  if pc == ch 'e' then
    -- version
    tail (b!"version")
    setNAEOL
    printver
    noonl
    return .cont
  else if pc == ch 'i' then
    -- visual
    tail (b!"visual")
    if (← inopen.get) != 0 then
      return (← cmds_editcmd ctx (ch 'e'))
    vop
    pflag.set 0
    nochng ctx
    return .cont
  -- v
  tail (b!"v")
  global false
  nochng ctx
  return .cont

/-- ex_cmds.c:795 label `wq:` — the body of `write`, `wq` and `xit`; `c` is
`'q'` when the editor is to be left afterwards. -/
private def cmds_wq (ctx : CmdsCtx) (c : Int) : ViM CmdsNext := do
  -- `skipwh() && peekchar() == '!'`
  let mut bang := false
  if (← skipwh) != 0 then
    if (← peekchar) == ch '!' then
      bang := true
  if bang then
    pofix
    ignchar
    setall
    unix0 false
    -- Drop out of cap mode before running the filter so that ANSI escape
    -- sequences in the command's output (from syntax highlighters like
    -- hi-col.sh or source-highlight) are rendered by the terminal instead
    -- of being scrambled by vi's screen addressing.  Mirrors the dance done
    -- by bare :!cmd.
    if (← inopen.get) != 0 then
      putpad (← TE.get)
      flush
    filter 1
    if (← inopen.get) != 0 then
      vclrech true
  else
    setall
    wop true
    nochng ctx
  if c == ch 'q' then
    return (← cmds_quit true)
  return .cont

/-- ex_cmds.c:792 `case 'w'` — write, wq. -/
private def cmds_w (ctx : CmdsCtx) : ViM CmdsNext := do
  let c ← peekchar
  if c == ch 'q' then
    tail (b!"wq")
  else
    tail (b!"write")
  cmds_wq ctx c

/-- ex_cmds.c:828 `case 'x'` — xit. -/
private def cmds_x (ctx : CmdsCtx) : ViM CmdsNext := do
  tail (b!"xit")
  if (← chng.get) == 0 then
    return (← cmds_quit true)
  cmds_wq ctx (ch 'q')

/-- ex_cmds.c:836 `case 'y'` — yank. -/
private def cmds_y : ViM CmdsNext := do
  tail (b!"yank")
  let c ← cmdreg
  setcount
  eol
  vmacchng false
  if c != 0 then
    YANKreg c
  else
    yank 0
  vkillDEL
  return .cont

/-- ex_cmds.c:850 `case 'z'` — z. -/
private def cmds_z : ViM CmdsNext := do
  zop false
  pflag.set 0
  return .cont

/-- ex_cmds.c:857 `case '*': case '@':` — execute a register as a macro.
`lastmac` is a C `char` (sign-extended when it is assigned to `c`). -/
private def cmds_star : ViM CmdsNext := do
  let mut c ← getchar
  if c == ch '\n' || c == ch '\r' then
    ungetchar c
  if any c (b!"@*\n\r") then
    let m ← lastmac.get
    c := if m ≥ 128 then (m.toNat : Int) - 256 else (m.toNat : Int)
    if c == 0 then
      failed.set 1
  if (← isupper c) then
    c ← tolower c
  if !(← islower c) then
    error (b!"Bad register")
  newline
  setdot
  cmdmac c
  return .cont

/-- ex_cmds.c:884 label `caseline:` — the body of the empty command (`\n`)
and of `|`: print the next line (or the addressed lines). -/
private def cmds_caseline (ctx : CmdsCtx) (c0 : Int) : ViM CmdsNext := do
  let mut c := c0
  notempty
  if (← addr2.get).isNone then
    if (← UP.get).isSome && c == ch '\n' && (← inglobal.get) == 0 then
      c := CTRL (ch 'k')
    if (← inglobal.get) != 0 then
      let d ← dot.get
      addr2.set (some d)
      addr1.set (some d)
    else
      if (← dot.get) == (← dol.get) then
        error (b!"At EOF|At end-of-file")
      let d ← dot.get
      addr2.set (some (d + 1))
      addr1.set (some (d + 1))
  setdot
  nonzero
  if ctx.seensemi then
    addr1.set (← addr2.get)
  getline ((← fendcore.get).get! (← A1))
  if c == CTRL (ch 'k') then
    flush1
    destline.modify (· - 1)
    if (← ctx.hadpr.get) then
      shudclob.set true
  plines (← A1) (← A2) true
  return .cont

/-- ex_cmds.c:926 `case '='` — print the line number of the addressed
line. -/
private def cmds_equals : ViM CmdsNext := do
  newline
  setall
  if (← inglobal.get) == 2 then
    pofix
  discard <| ex_printf (b!"%d") #[.int (lineno (← A2))]
  noonl
  return .cont

/-- ex_cmds.c:936 `case '!'` — shell escape or filter. -/
private def cmds_bang (ctx : CmdsCtx) : ViM CmdsNext := do
  if (← addr2.get).isSome then
    vmacchng false
    unix0 false
    setdot
    filter 2
  else
    unix0 true
    pofix
    putpad (← TE.get)
    flush
    let f ← unixex (b!"-c") (some (← uxb.get)) 0 0
    unixwt true f
    vclrech true    -- vcontin(0);
    nochng ctx
  return .cont

/-- ex_cmds.c:955 `case '<': case '>':` — shift. -/
private def cmds_shift (c : Int) : ViM CmdsNext := do
  let mut cnt : Int := 1
  while (← peekchar) == c do
    ignchar
    cnt := cnt + 1
  setCNL
  vmacchng false
  shift c cnt
  return .cont

/-- ex_cmds.c:966 `case CTRL('d'): case EOF:` — end of the input, or scroll
on a terminal. -/
private def cmds_eof (ctx : CmdsCtx) : ViM CmdsNext := do
  if (← exitoneof.get) != 0 then
    if let some a := (← addr2.get) then
      dot.set a
    return .ret
  if !(← c_isatty 0) then
    if (← intty.get) then
      -- Chtty sys call at UCB may cause a input which was a tty to
      -- suddenly be turned into /dev/null.
      onhup (Sys.SIGHUP.toNat : Int)
    return .ret
  if (← addr2.get).isSome then
    setlastchar (ch '\n')
    putnl
  if (← dol.get) == (← zero.get) then
    if (← addr2.get).isNone then
      putnl
    notempty
  ungetchar EOF
  zop (← ctx.hadpr.get)
  return .cont

/-- ex_cmds.c:996 `default:` of the `switch` and the `error` behind the
`switch` (ex_cmds.c:1002). -/
private def cmds_default (c : Int) : ViM CmdsNext := do
  if !(!(← isalpha c) && (c &&& (0o200 : Int)) == 0) then
    ungetchar c
    tailprim ByteArray.empty 0 false
  error (b!"What?|Unknown command character '%c'") #[.chr c]

/-- ex_cmds.c:220 `switch (c)` — decode the command character. -/
private def cmds_switch (ctx : CmdsCtx) (c : Int) : ViM CmdsNext := do
  if c == ch 'a' then cmds_a ctx
  else if c == ch 'c' then cmds_c ctx
  else if c == ch 'd' then cmds_d
  else if c == ch 'e' then cmds_e ctx c
  else if c == ch 'f' then cmds_f c
  else if c == ch 'g' then cmds_g ctx
  else if c == ch 'i' then cmds_i ctx
  else if c == ch 'j' then cmds_j ctx
  else if c == ch 'k' then cmds_casek
  else if c == ch 'l' then cmds_l
  else if c == ch 'm' then cmds_m
  else if c == ch 'n' then cmds_n ctx
  else if c == ch 'o' then cmds_o ctx
  else if c == ch 'p' || c == ch 'P' then cmds_p
  else if c == ch 'q' then cmds_q
  else if c == ch 'r' then cmds_r ctx c
  else if c == ch 's' then cmds_s c
  else if c == ch '&' || c == ch '~' then cmds_amp c
  else if c == ch 't' then cmds_t ctx
  else if c == ch 'u' then cmds_u
  else if c == ch 'v' then cmds_v ctx
  else if c == ch 'w' then cmds_w ctx
  else if c == ch 'x' then cmds_x ctx
  else if c == ch 'y' then cmds_y
  else if c == ch 'z' then cmds_z
  else if c == ch '*' || c == ch '@' then cmds_star
  else if c == ch '|' then
    endline.set false
    cmds_caseline ctx c
  else if c == ch '\n' then
    endline.set true
    cmds_caseline ctx c
  else if c == ch '"' then
    comment
    return .cont
  else if c == ch '#' then cmds_numberit
  else if c == ch '=' then cmds_equals
  else if c == ch '!' then cmds_bang ctx
  else if c == ch '<' || c == ch '>' then cmds_shift c
  else if c == CTRL (ch 'd') || c == EOF then cmds_eof ctx
  else cmds_default c

/-- One iteration of the `for (;;)` of `commands()` (ex_cmds.c:112-1004).
Result: `true` to go on with the next iteration (`continue`), `false` when
the C function returns. -/
private def cmds_iter (ctx0 : CmdsCtx) (noprompt : Bool) (exitoneof_ : Bool) : ViM Bool := do
  exitoneof.set (if exitoneof_ then 1 else 0)
  -- If dot at last command ended up at zero, advance to one if there is
  -- a such.
  if (← dot.get) ≤ (← zero.get) then
    dot.set (← zero.get)
    if (← dol.get) > (← zero.get) then
      dot.set (← one.get)
  shudclob.set false

  -- If autoprint or trailing print flags, print the line at the specified
  -- offset before the next command.
  if (← pflag.get) != 0 ||
      ((← ctx0.lchng.get) != (← chng.get) && (← value AUTOPRINT) != 0 && (← inglobal.get) == 0
        && (← inopen.get) == 0 && (← endline.get)) then
    pflag.set 0
    nochng ctx0
    if (← dol.get) != (← zero.get) then
      -- `addr1 = addr2 = dot + poffset`: a pointer below `zero` cannot be
      -- stored in the cells; it is rejected right below and never read.
      let a : Int := ((← dot.get) : Int) + (← poffset.get)
      addr2.set (some a.toNat)
      addr1.set (some a.toNat)
      if a < ((← one.get) : Int) || a > ((← dol.get) : Int) then
        error (b!"Offset out-of-bounds|Offset after command too large")
      setdot1
      -- goto print;
      match (← cmds_print) with
      | .ret => return false
      | _ => return true
  nochng ctx0

  -- Print prompt if appropriate.  If not in global flush output first to
  -- prevent going into pfast mode unreasonably.
  if (← inglobal.get) == 0 then
    flush
    if !(← hush.get) && (← value PROMPT) != 0 && (← globp.get).isNone && !noprompt
        && (← endline.get) then
      discard <| putchar (ch ':')
      ctx0.hadpr.set true
    TSYNC

  -- Gobble up the address.  Degenerate addresses yield ".".
  addr2.set none
  clrAddrNeg
  let mut given : Int := 0
  let mut seensemi := false
  let mut c : Int := 0
  repeat
    addr1.set (← addr2.get)
    let mut addr ← address none
    c ← getcd
    if addr.isNone then
      if c == ch ',' then
        addr := some (← dot.get)
      else if (← addr1.get).isSome then
        addr2.set (some (← dot.get))
        break
      else
        break
    addr2.set addr
    given := given + 1
    if c == ch ';' then
      c := ch ','
      if let some a := addr then
        dot.set a
      seensemi := true
    if c != ch ',' then
      break
  if c == ch '%' then
    -- %: same as 1,$
    addr1.set (some (← one.get))
    setAddr2I (← dol.get)   -- FIX10: `dol` may lie below `zero`
    given := 2
    c ← getchar
  if (← addr1.get).isNone then
    addr1.set (← addr2.get)
  if c == ch ':' then
    c ← getchar

  -- Set command name for special character commands.
  tailspec c

  -- If called via : escape from open or visual, limit the set of available
  -- commands here to save work below.
  if (← inopen.get) != 0 then
    if c == ch '\n' || c == ch '\r' || c == CTRL (ch 'd') || c == EOF then
      if let some a := (← addr2.get) then
        dot.set a
      if c == EOF then
        return false
      return true
    if any c (b!"o") then
      -- notinvis:
      tailprim (← Command.get) 1 true

  -- choice:
  let ctx : CmdsCtx := { ctx0 with given := given, seensemi := seensemi }
  repeat
    match (← cmds_switch ctx c) with
    | .cont => return true
    | .ret => return false
    | .again => continue
  return true

/-! ex_cmds.c:100 `commands(noprompt, _exitoneof)` — main loop for command
mode command decoding.  The loop body is `cmds_iter`; `lchng` and `hadpr`
are the cells of this invocation. -/
forward_impl commands := fun noprompt exitoneof_ => do
  resetflav
  let lchng ← IO.mkRef (← chng.get)
  let hadpr ← IO.mkRef false
  let ctx : CmdsCtx := { lchng := lchng, hadpr := hadpr }
  let mut go := true
  while go do
    go ← cmds_iter ctx noprompt exitoneof_

end Vi
