/-
Port of `ex_vget.c` (reference: `oracle/resolved/ex_vget.c`).

Input routines for open/visual.  We handle reading from the echo area here as
well as notification on large changes which appears in the echo area.

Representation notes
* **Terminal read and signals.**  `getbr` blocks in `read(2)` on the terminal
  (`Sys.read fd 1`), exactly like the reference.  The reference's handlers run
  asynchronously inside that `read`; in the port the native layer makes the
  `read` return `-EINTR` for every caught signal and the handlers run at the
  poll point right behind it (`pollsig`, PORTING.md §5):
  * `vintr` (SIGINT in open/visual) clears `doingread`, which stands for its
    `LONGJMP(readbuf, 1)`: `getbr` restarts at `getATTN` and returns the
    `ATTN` that `vintr` has put into `Peekkey`.
  * `trapalarm` (SIGALRM, and SIGINT inside `fastpeekkey`) throws
    `Unwind.vreset` when `vcatch` is set — its `LONGJMP(vreslab, 1)`, caught
    by the `CATCH` of `fastpeekkey`.  When it returns instead, a SIGALRM
    makes the `read` fail with `EINTR` as in the reference (`setsig` installs
    SIGALRM without `SA_RESTART`); the file-static `sawalarm` records that.
  * any other handler that returns (`onsusp`) corresponds to a signal the
    reference installs with `SA_RESTART`: the `read` is simply repeated.
  A `read` that completed while a caught signal was pending (the byte and
  the signal arrived together) runs the handlers at once, with `doingread`
  still set, as the kernel delivers the signal on the syscall's return: a
  `vintr` jump then drops the byte (fix30).  Otherwise `pollsig` is called
  once `doingread` is clear again (a signal that arrives later is treated
  as having arrived just behind the `read`).
* `readwc`'s function-local statics are the cell `rwc` (one `RwcState` per
  descriptor class).  The `mbstate_t` is represented by the bytes of the
  incomplete character it has consumed so far (see `mbrtowcSt`).
* `JMP_BUF readbuf` has no counterpart (see above); `doingread` is declared
  in the header because `vintr` (ex_v.c) uses it.
-/
import CODE.Vi.Basic
import CODE.Vi.Sys
import CODE.Vi.CStr
import CODE.Vi.G
import CODE.Vi.H.ExCmds2
import CODE.Vi.H.ExIo
import CODE.Vi.H.ExPut
import CODE.Vi.H.ExSubr
import CODE.Vi.H.ExV
import CODE.Vi.H.ExVadj
import CODE.Vi.H.ExVget
import CODE.Vi.H.ExVmain
import CODE.Vi.H.ExVops2
import CODE.Vi.H.ExVput
import CODE.Vi.H.ExVwind
import CODE.Vi.H.Printf
import CODE.Vi.ExGet

namespace Vi

/-- Character constant as a C `int`. -/
@[inline] private def ch (c : Char) : Int := c.toNat

/-- A byte read through a C `char *` (signed `char` on the frozen platform)
converted to `int`. -/
@[inline] private def schar (b : UInt8) : Int :=
  if b ≥ 128 then (b.toNat : Int) - 256 else (b.toNat : Int)

/-- The byte a C `int` leaves when stored into a `char`. -/
@[inline] private def tochar (c : Int) : UInt8 := (c % 256).toNat.toUInt8

/-- A C `int` argument as the `UInt32` the OS adapter takes. -/
private def u32 (i : Int) : UInt32 :=
  -- `Int.toInt32` wraps modulo 2^32 like `% 4294967296` but stays in machine
  -- integers (2^32 is a big `Int`: the `%` went through GMP on every call)
  i.toInt32.toUInt32

/-- Wrap-around of a C `int` (32 bit two's complement). -/
private def cint (v : Int) : Int :=
  let m := v % 4294967296
  if m ≥ 2147483648 then m - 4294967296 else m

/-! ex_vget.c:96 `ungetkey` — return the key. -/
forward_impl ungetkey := fun c => do
  if (← Peekkey.get) != (← ATTN.get) then
    Peekkey.set c

/-- ex_vget.c:109 `getkey` — return a keystroke, but never a ^@. -/
private partial def getkeyLoop : ViM Int := do
  let c ← getbr
  if c == 0 then
    beep
    getkeyLoop
  else
    return c

/-! ex_vget.c:109 `getkey` -/
forward_impl getkey := getkeyLoop

/-! ex_vget.c:125 `peekbr` — tell whether next keystroke would be a ^@. -/
forward_impl peekbr := do
  Peekkey.set (← getbr)
  return (← Peekkey.get) == 0

/-- ex_vget.c:132 `precbksl` — UPPERCASE-terminal backslash state of `getbr`
(0, 1 or 2).  C type `short`. -/
initialize precbksl : Cell Int ← Cell.new 0

/-- Set by `trapalarm` when it is run for SIGALRM (and returns): the signal
that interrupted the terminal `read` was installed without `SA_RESTART`, so
the `read` fails with `EINTR` instead of being repeated.  No C counterpart
(part of the signal emulation, see the module comment). -/
initialize sawalarm : Cell Bool ← Cell.new false

/-- Outcome of one `read(fd, &b, 1)` on the terminal. -/
private inductive TtyRead where
  /-- `read` returned 1: the byte. -/
  | ok (b : UInt8)
  /-- `read` returned `c <= 0` (0 = end of file, −1 = error with `errno` set). -/
  | fail (c : Int)
  /-- `vintr` did `LONGJMP(readbuf, 1)` out of the `read`. -/
  | jumped

/-- `read(fd, &b, 1)` on the terminal as the reference experiences it: blocks
in `read(2)`; a caught signal makes the native `read` return `-EINTR`, the
handlers run in `pollsig`, and then
* `doingread` was cleared (by `vintr`): `.jumped`;
* a SIGALRM was handled and `trapalarm` returned: `.fail (-1)`, `errno = EINTR`;
* otherwise (handlers of `SA_RESTART` signals returned): the `read` is
  repeated.
Handlers may also throw (`trapalarm` → `.vreset`, `onintr`, `onhup`, …). -/
private partial def ttyread (fd : Int) : ViM TtyRead := do
  sawalarm.set false
  let (rc, data) ← Sys.read (u32 fd) 1
  if rc > 0 then
    -- fix30: ex_vget.c:202 `read(fd, &b, 1)` inside ex_vget.c:271-273 (`doingread = 1;
    -- readwc(...); doingread = 0;`).  A signal caught while the read was completing (^C and
    -- the following bytes in one write: the read returns the byte and the signal is
    -- delivered on the syscall's return) runs its handler before `doingread = 0`, so
    -- `vintr`'s LONGJMP(readbuf, 1) (ex_v.c:512-514) drops the byte just read.
    if Sys.sigPeek rc.toInt.natAbs then
      pollsig
      if !(← doingread.get) then
        return .jumped
    return .ok (cget data 0)
  if rc == 0 then
    return .fail 0
  if rc == -Sys.EINTR then
    -- Did a caught signal interrupt the read?  If none arrived, the EINTR is
    -- the read's own result (e.g. an injected fault) and the reference's
    -- `read` fails with it as well: no restart.
    -- (`sigPeek` does not clear the flag `pollsig` consumes; the argument is
    -- a run-time value so the probe is not shared or hoisted.)
    let sig := Sys.sigPeek rc.toInt.natAbs
    pollsig
    if !(← doingread.get) then
      return .jumped
    if (← sawalarm.get) || !sig then
      errno.set Sys.EINTR.toInt
      return .fail (-1)
    ttyread fd
  else
    errno.set (-rc).toInt
    return .fail (-1)

/-- The function-local statics of `readwc` (ex_vget.c:144-146) for one
descriptor class (`idx`). -/
structure RwcState where
  /-- `pbuf[idx]` — `char[MB_LEN_MAX]` -/
  pbuf : ByteArray := ⟨Array.replicate MB_LEN_MAX 0⟩
  /-- `pend[idx]` as an offset into `pbuf[idx]` (`none` = NULL) -/
  pend : Option Nat := none
  /-- `pcur[idx]` as an offset into `pbuf[idx]` (`none` = NULL) -/
  pcur : Option Nat := none
  /-- `state[idx]` — the `mbstate_t`: the bytes of an incomplete multibyte
  character consumed so far (empty = initial state) -/
  st : ByteArray := ByteArray.empty
  /-- `incompl[idx]` -/
  incompl : Bool := false
  deriving Inhabited

/-- ex_vget.c:144-146 — the statics of `readwc`: index 0 for descriptor 0,
index 1 for any other descriptor. -/
initialize rwc : Cell (Array RwcState) ← Cell.new #[{}, {}]

/-- `mbrtowc(&wc, data, data.size, &st)` with the conversion state `st`
represented as the bytes it has already consumed: result `(sz, wc, st')`,
`sz` = −2 incomplete (the state then holds `data` too), −1 invalid (state
unspecified in C — the caller zeroes it; left unchanged here), 0 for a NUL,
else the number of bytes of `data` that complete the character.  `@[noinline]`
so that the pure locale primitive is only evaluated at run time. -/
@[noinline] private def mbrtowcSt (st data : ByteArray) : ViM (Int × Int × ByteArray) := do
  let all := if st.size == 0 then data else st ++ data
  let r := Sys.mbrtowcRaw all
  let hi := (r >>> 32).toNat
  let n : Int := if hi ≥ 2147483648 then (hi : Int) - 4294967296 else (hi : Int)
  let lo := (r &&& 0xffffffff).toNat
  let wc : Int := if lo ≥ 2147483648 then (lo : Int) - 4294967296 else (lo : Int)
  if n == -2 then
    return (-2, wc, all)
  if n == -1 then
    -- glibc's mbrtowc stores EILSEQ when it returns (size_t)-1 (ex_vget.c:171):
    -- visible as a stale errno when the byte is consumed without being
    -- displayed (`f\377`, `m\377`, a count, ...; fix29c)
    errno.set 84                                      -- EILSEQ
    return (-1, wc, st)
  if n == 0 then
    return (0, wc, ByteArray.empty)
  return (n - st.size, wc, ByteArray.empty)

/-- ex_vget.c:137 `readwc(fd, cp)` — read one (wide) character from the
terminal.  Result `some (c, ch)`: the C return value (`<= 0`: end of file or
error, else the byte length of the character) and the value stored through
`cp`; `none`: `vintr` jumped out of the `read` (`LONGJMP(readbuf, 1)`), the
statics being left as they were at that moment.

Single-byte locale: `*cp = b` assigns a (signed) `char`; `getbr` masks it
with `TRIM`.  Multibyte locale: an undecodable byte is returned as
`pbuf[0] | INVBIT` where `pbuf[0]` is a negative `char`, i.e. sign-extended
(`getbr`'s `& TRIM` then leaves `0x6fffff00 | byte`) — kept as in the
reference.  `incompl` is never reset by the reference. -/
private def readwc (fd : Int) : ViM (Option (Int × Int)) := do
  if (← mb_cur_max.get) > 1 then
    let idx : Nat := if fd != 0 then 1 else 0
    let mut s := (← rwc.get)[idx]!
    let save (s : RwcState) : ViM Unit := rwc.modify (·.set! idx s)
    let mut i : Nat := 0
    let mut c : Int := 0
    let mut rest : Nat := (s.pend.getD 0) - (s.pcur.getD 0)
    if rest != 0 && (s.pcur.getD 0) > 0 then
      let pc := s.pcur.getD 0
      repeat
        s := { s with pbuf := s.pbuf.set! i (cget s.pbuf (pc + i)) }
        i := i + 1
        rest := rest - 1
        if rest == 0 then
          break
    else if s.incompl then
      s := { s with pend := none, pcur := none }
      save s
      return some (-1, 0)
    if i == 0 then
      save s
      match ← ttyread fd with
      | .jumped => return none
      | .fail c' =>
        s := { s with pend := none, pcur := none }
        save s
        return some (c', 0)
      | .ok b =>
        s := { s with pbuf := s.pbuf.set! i b }
        i := i + 1
    let mut chv : Int := 0
    if (cget s.pbuf 0) &&& 0x80 != 0 then
      let mut sz : Int := 1
      let mut wc : Int := 0
      repeat
        let (sz', wc', st') ← mbrtowcSt s.st (s.pbuf.extract 0 i)
        sz := sz'
        if sz' != -2 && sz' != -1 then
          wc := wc'
        s := { s with st := st' }
        unless sz == -2 && (i : Int) < (← mb_cur_max.get) do
          break
        save s
        -- poll point for the previous read; `doingread` is still set
        pollsig
        if !(← doingread.get) then
          return none
        match ← ttyread fd with
        | .jumped => return none
        | .fail c' =>
          -- D-076: the terminal is gone in the middle of a character: store the line
          -- with the text typed before it (not for an interrupted read, as in `getbr`)
          if (← errno.get) != Sys.EINTR.toInt then
            hupSaveLine
            hupdone.set true
          c := c'
          s := { s with incompl := true }
          break
        | .ok b =>
          s := { s with pbuf := s.pbuf.set! i b }
          i := i + 1
        s := { s with st := ByteArray.empty }
      let bad ← if sz == -2 || sz == -1 then pure true else do
        pure !(← widthok wc)
      if bad then
        s := { s with st := ByteArray.empty }
        c := 1
        chv := schar (cget s.pbuf 0) ||| INVBIT
      else if sz == 0 then
        c := 1
        chv := wc
      else
        c := sz
        chv := wc
    else
      c := 1
      chv := schar (cget s.pbuf 0)
    -- pcur[idx] = &pbuf[idx][c]; pend[idx] = &pcur[idx][i-c];
    s := { s with pcur := some c.toNat, pend := some (c.toNat + (i - c.toNat)) }
    save s
    return some (c, chv)
  else
    match ← ttyread fd with
    | .jumped => return none
    | .fail c => return some (c, 0)
    | .ok b => return some (1, schar b)

/-- ex_vget.c:267 — the part of `getbr` from the label `again` on: read a
character from the terminal and do the UPPERCASE-terminal processing.
Result `none` = `goto getATTN` (the `SETJMP(readbuf)` return and the `EINTR`
case). -/
private partial def getbrAgain : ViM (Option Int) := do
  -- if (SETJMP(readbuf)) goto getATTN;
  doingread.set true
  let tfd ← ttyindes.get
  let fd := if (← slevel.get) == 0 then 0 else tfd
  match ← readwc fd with
  | none => return none
  | some (rc, chv) =>
    doingread.set false
    pollsig
    if rc < 1 then
      if (← errno.get) == Sys.EINTR.toInt then
        return none
      -- D-076: the terminal is gone (the hangup signal may come later): store the line
      hupSaveLine
      hupdone.set true
      error (b!"Input read error")
    let mut c := chv &&& (← TRIM.get)

    -- The algorithm here is that of the UNIX kernel.  See the description
    -- in the programmers manual.
    if (← UPPERCASE.get) then
      if (← xisupper c) then
        c ← xtolower c
      if c == ch '\\' then
        if (← precbksl.get) < 2 then
          precbksl.modify (· + 1)
        if (← precbksl.get) == 1 then
          return (← getbrAgain)
      else if (← precbksl.get) != 0 then
        let mut d : Int := 0
        if (← xislower c) then
          d ← xtoupper c
        else
          let colp := (b!"({)}!|^~'~")
          let mut k := 0
          repeat
            d := cgetI colp k
            k := k + 1
            if d == 0 then
              break
            if d == c then
              d := cgetI colp k
              k := k + 1
              break
            else
              k := k + 1
        if (← precbksl.get) == 2 then
          if d == 0 then
            Peekkey.set c
            precbksl.set 0
            c := ch '\\'
        else if d != 0 then
          c := d
        else
          Peekkey.set c
          precbksl.set 0
          c := ch '\\'
      if c != ch '\\' then
        precbksl.set 0
    lastvgk.set 0
    return some c

/-- ex_vget.c:216 `getbr` — get a keystroke, including a ^@.  If an key was
returned with ungetkey, that comes back first.  Next comes unread input (e.g.
from repeating commands with .), and finally new keystrokes.

Poll point (PORTING.md §5): while macro text is being consumed no terminal
`read` happens, so `pollsig` is called here once per character taken from a
macro (an interrupt then shows up as `Peekkey == ATTN`, as when `vintr` runs
asynchronously in the reference).

UB-VGET-3 (ex_vget.c:264): the scan `for (c = 0; abbrevs[c].mapto; c++)` has
no bound; with all `MAXNOMACS` slots in use it reaches `abbrevs[MAXNOMACS]`,
whose `mapto` is padding (NULL, see `mapsGet` of `Vi.G.Tty`), and stops there:
the port stopping at the end of the table is the same. -/
private partial def getbrLoop : ViM Int := do
  -- getATTN:
  if (← vmacp.get).isSome then
    pollsig
  let pk ← Peekkey.get
  if pk != 0 then
    Peekkey.set 0
    return pk
  match ← vglobp.get with
  | some p =>
    let c := p.peek
    if c != 0 then
      vglobp.set (some p.next)
      lastvgk.set c
      return c
    lastvgk.set 0
    return ESCAPE
  | none => pure ()
  match ← vmacp.get with
  | some off =>
    let buf ← vmacbuf.get
    if cget buf off != 0 then
      let (c, n) ← nextc buf off
      vmacp.set (some (off + n))
      return c
    -- End of a macro or set of nested macros
    vmacp.set none
    if (← inopen.get) == -1 then     -- don't screw up undo for esc esc
      vundkind.set VMANY
    inopen.set 1                     -- restore old setting now that macro done
    vch_mac.set VC_NOTINMAC
  | none => pure ()
  flusho
  abbrevs.modify fun a => Id.run do
    let mut a := a
    let mut c := 0
    while c < a.size && a[c]!.mapto.isSome do
      a := a.modify c fun e => { e with hadthis := false }
      c := c + 1
    return a
  match ← getbrAgain with
  | some c => return c
  | none => getbrLoop

/-! ex_vget.c:216 `getbr` -/
forward_impl getbr := getbrLoop

/-! ex_vget.c:365 `getesc` — get a key, but if a delete, quit or attention is
typed return 0 so we will abort a partial command. -/
forward_impl getesc := do
  let c ← getkey
  if c == (← ATTN.get) || c == QUIT then
    -- case QUIT: case_ATTN:
    ungetkey c
    return 0
  if c == CTRL (ch 'v') || c == CTRL (ch 'q') then
    return (← getkey)
  if c == ESCAPE then
    return 0
  return c

/-! ex_vget.c:394 `peekkey` — peek at the next keystroke. -/
forward_impl peekkey := do
  Peekkey.set (← getkey)
  return (← Peekkey.get)

/-! ex_vget.c:406 `readecho` — read a line from the echo area, with single
character prompt c.  A return value of 1 means the user blewit or blewit
away. -/
forward_impl readecho := fun c => do
  let sc ← cursor.get
  let blewit : ViM Bool := do
    let pk ← Peekkey.get
    let OPeek := if pk == CTRL (ch 'h') then 0 else pk
    Peekkey.set 0
    splitw.set 0
    vclean
    vshow (← dot.get) none
    vnline sc
    Peekkey.set OPeek
    return true
  if (← WBOT.get) == (← WECHO.get) then
    vclean
  else
    vclrech false
  splitw.modify (· + 1)
  vgoto (← WECHO.get) 0
  discard <| putchar c
  vclreol
  vgoto (← WECHO.get) 1
  cursor.set (some 0)
  linebuf.set ByteArray.empty
  genbuf.modify (cset · 0 (tochar c))
  if (← peekbr) then
    let ins ← INS.get
    let i0 := ins.getD 0 0
    if i0 == 0 || (i0 &&& ((← QUOTE.get) ||| (← TRIM.get))) == (← OVERBUF) then
      return (← blewit)
    vglobp.set (some (CellPtr.ofCells ins))
  let OP ← Pline.get
  Pline.set .normline
  discard <| vgetline 0 1 c
  if (← Outchar.get) == .termchar then
    discard <| putchar (ch '\n')
  vscrap
  Pline.set OP
  let pk ← Peekkey.get
  if pk != (← ATTN.get) && pk != QUIT && pk != CTRL (ch 'h') then
    cursor.set sc
    vclreol
    return false
  blewit

/-! ex_vget.c:455 `setLAST` — a complete command has been defined for the
purposes of repeat, so copy it from the working to the previous command
buffer. -/
forward_impl setLAST := do
  if (← vglobp.get).isSome || (← vmacp.get).isSome then
    return
  lastreg.set (← vreg.get)
  lasthad.set (← Xhadcnt.get)
  lastcnt.set (← Xcnt.get)
  let lp ← lastcp.get
  workcmd.modify (·.setIfInBounds lp 0)
  let w ← workcmd.get
  lastcmd.modify (cellcpy · w)

/-! ex_vget.c:473 `addtext` — gather up some more text from an insert.  If
the insertion buffer oveflows, then destroy the repeatability of the
insert. -/
forward_impl addtext := fun cp => do
  if (← vglobp.get).isSome then
    return
  addto .INS cp
  if (((← INS.get).getD 0 0) &&& ((← QUOTE.get) ||| (← TRIM.get))) == (← OVERBUF) then
    lastcmd.modify (·.setIfInBounds 0 0)

/-! ex_vget.c:484 `setDEL` -/
forward_impl setDEL := setBUF .DEL

/-- The global cell buffer designated by a `VBuf` tag. -/
private def vbufRef : VBuf → Cell (Array Int)
  | .DEL => DEL
  | .INS => INS

/-! ex_vget.c:494 `setBUF` — put text from cursor upto wcursor in BUF.

The reference stores a NUL at `wcursor` for the duration of the copy: the
text is the C string at `cursor`, cut at `wcursor` if that lies at or behind
`cursor` (a `wcursor` before `cursor` cuts nothing).  A null `cursor`/
`wcursor` (a null-pointer dereference in C) is treated as offset 0. -/
forward_impl setBUF := fun BUF => do
  let lb ← linebuf.get
  let wp := (← wcursor.get).getD 0
  let cu := (← cursor.get).getD 0
  let cuN := cu.toNat
  let e0 := cuN + cstrlenFrom lb cuN
  let e := if wp ≥ cu && wp.toNat < e0 then wp.toNat else e0
  (vbufRef BUF).modify (·.setIfInBounds 0 0)
  addto BUF (lb.extract cuN e)

/-! ex_vget.c:507 `addto` -/
forward_impl addto := fun buf str => do
  let r := vbufRef buf
  let ovb ← OVERBUF
  let mask := (← QUOTE.get) ||| (← TRIM.get)
  let (b0, len) ← (do let b ← r.get; pure (b.getD 0 0, cellen b) : ViM (Int × Nat))
  if (b0 &&& mask) == ovb then
    return
  let str := cstr str
  if len + str.size + 1 ≥ VBSIZE then
    r.modify (·.setIfInBounds 0 ovb)
    return
  -- while (*buf) buf++; str2cell(buf, str);
  let cells ← str2cell str
  r.modify (cellcat · cells)

/-! ex_vget.c:528 `noteit` — note a change affecting a lot of lines, or
non-visible lines.  If the parameter must is set, then we only want to do
this for open modes now; return and save for later notification in visual. -/
forward_impl noteit := fun must => do
  let sdl ← destline.get
  let sdc ← destcol.get
  if (← notecnt.get) < 2 || (!must && (← state.get) == VISUAL) then
    return false
  splitw.modify (· + 1)
  if (← WBOT.get) == (← WECHO.get) then
    vmoveitup 1 true
  vigoto (← WECHO.get) 0
  discard <| ex_printf (b!"%d %sline") #[.int (← notecnt.get), .str (← notesgn.get)]
  if (← notecnt.get) > 1 then
    discard <| putchar (ch 's')
  -- `*notenam` with the never-assigned null pointer (see `notenamNull`).
  if (← notenamNull.get) then
    Sys.crash
  let nn ← notenam.get
  if cget nn 0 != 0 then
    discard <| ex_printf (b!" %s") #[.str nn]
    if cgetI nn (strend nn - 1) != ch 'e' then
      discard <| putchar (ch 'e')
    discard <| putchar (ch 'd')
  vclreol
  notecnt.set 0
  if (← state.get) != VISUAL then
    vcline.set 0
    vcnt.set 0
  splitw.set 0
  if (← state.get) == ONEOPEN || (← state.get) == CRTOPEN then
    vup1
  destline.set sdl
  destcol.set sdc
  return true

/-! ex_vget.c:563 `beep` (linked as `obeep`) — Rrrrringgggggg.  If possible,
use flash (VB). -/
forward_impl obeep := do
  if (← VB.get).isSome && (← value FLASH) != 0 then
    vputp (← VB.get) 0
  else
    discard <| vputc (CTRL (ch 'g'))

/-- ex_vget.c:576 `imacpush(ip, canundo)` — push an integer string as a
macro.  `ip` is the cell string `b` of `map` starting at index `start`.

UB-VGET-1: `n = wctomb(bp, *ip & TRIM); bp += n;` does not check for
`n == -1` (a character the locale cannot encode, e.g. one carrying `INVBIT`
or, in a single-byte ASCII locale, a byte ≥ 0200): `bp` then steps *back* by
one, the next character overwrites the previous one (or the byte in front of
`buf`), and a string that starts with such a character leaves `buf[0]`
uninitialised.  The port performs the same pointer arithmetic on a
zero-filled buffer and ignores stores in front of it, so the result equals
the reference's wherever that is determined by the code (an uninitialised
`buf[0]` reads as NUL: nothing is pushed). -/
private def imacpush (ip : Array Int) (start : Nat) (canundo : Bool) : ViM Unit := do
  let trim ← TRIM.get
  let mut buf := ByteArray.empty
  let mut bp : Int := 0
  let mut k := start
  repeat
    let cell := ip.getD k 0
    let (n, bytes) ← wctomb (cell &&& trim)
    for j in [0:bytes.size] do
      let pos := bp + j
      if pos ≥ 0 then
        buf := cset buf pos.toNat bytes[j]!
    bp := bp + n
    k := k + 1
    if cell == 0 then
      break
  macpush (cstr buf) canundo

/-- `b[i] = v` for the look-ahead array of `map` (grows instead of
overflowing, see UB-VGET-2). -/
private def bset (b : Array Int) (i : Nat) (v : Int) : Array Int := Id.run do
  let mut b := b
  while b.size ≤ i do
    b := b.push 0
  return b.set! i v

/-- MAP-448: `__stack_chk_fail` as `map` returns after the look-ahead stores
reached the canary behind `b` (see `map`): glibc writes its message to
standard error and the process dies from SIGABRT (D-008 fourth note). -/
private def mapSmash : ViM Unit := do
  let msg := b!"*** stack smashing detected ***: terminated\n"
  discard <| Sys.write 2 msg 0 msg.size.toUSize
  Sys.crash Sys.SIGABRT

/-! ex_vget.c:600 `map` — map the command input character c, for keypads and
labelled keys which do cursor motions.  I.e. on an adm3a we might map ^K to
^P.  DM1520 for example has a lot of mappable characters.

Mapping for special keys on the terminal only.  BUG: if there's a long
sequence and it matches some chars and then misses, we lose some chars.
(See the reference for the full comment.)

If c==0, the char came from getesc typing escape.  Pass it through unchanged.
0 messes up the following code anyway.

UB-VGET-2 / MAP-448: `int b[10+MB_LEN_MAX]` "assumes no keypad sends a string
longer than 10", but `:map` accepts any length; a `cap` of more than 25
characters that keeps matching overflows `b`.  In the frozen binary `b` lies at
`rbp-0xa0` and the stack-protector canary right behind it at `rbp-0x38`
(objdump of `map`), and the look-ahead pointer, table index and loop variables
are registers: the store `q[1] = 0` for the 26th look-ahead key (b[26]) changes
the canary (its first byte is NUL, the next three random), later stores reach
the saved registers and the caller's frame, but nothing reads them before
`map` returns, where `__stack_chk_fail` aborts (SIGABRT, 20/20 reference runs;
D-008 fourth note).  The port lets the array grow and aborts like the
reference when `map` returns normally after such a store (an `error()` raised
by a key read unwinds without the check).
UB-VGET-3: `for (d=0; maps[d].mapto; d++)` has no bound: with a full table
the scan runs on into the tables behind it (`arrows` -> `immacs` ->
`abbrevs`), read through `mapsGet` of `Vi.G.Tty`, the one model of that
static layout (BUF-abbrevs); the entry behind `abbrevs` has a NULL `mapto`. -/
forward_impl map := fun c maps => do
  if c == 0 then
    return 0
  let start := match maps with
    | .arrows => 0
    | .immacs => 1
  let isArrows := maps == .arrows
  let mut b : Array Int := Array.replicate (10 + MB_LEN_MAX) 0
  b := b.set! 0 c
  let mut d := 0
  while (← mapsGet start d).mapto.isSome do
    let ent ← mapsGet start d
    match ent.icap with
    | some p =>
      let mut q := 0
      let mut matched := true
      for pc in p do
        if pc == 0 then
          break
        if b.getD q 0 == 0 then
          -- Is there another char waiting?
          --
          -- This test is oversimplified, but should work mostly.  It
          -- handles the case where we get an ESCAPE that wasn't part of a
          -- keypad string.
          let k ← if c == ch '#' then peekkey else fastpeekkey
          if k == 0 then
            -- Nothing waiting.  Push back what we peeked at & return
            -- failure (c).
            --
            -- We want to be able to undo commands, but it's nonsense to
            -- undo part of an insertion so if in input mode don't.
            imacpush b 1 isArrows
            if b.size > 10 + MB_LEN_MAX then
              mapSmash
            return c
          b := bset b q (← getkey)
          b := bset b (q + 1) 0
        if pc != b.getD q 0 then
          matched := false
          break
        q := q + 1
      if matched then
        macpush (ent.mapto.getD ByteArray.empty) isArrows
        let r ← getkey          -- first char of map string
        if b.size > 10 + MB_LEN_MAX then
          mapSmash
        return r
    | none => pure ()
    d := d + 1
  imacpush b 1 false
  if b.size > 10 + MB_LEN_MAX then
    mapSmash
  return c

/-- `lcpy(vmacbuf, src, VBSIZE)` on the *physical* image of `vmacbuf`
(ex_subr.c:169): the first `copylen` bytes and the terminator are stored,
every other byte of the buffer keeps its old value (bytes at or behind the
end of the `ByteArray` are 0). -/
private def vmacLcpy (dst src : ByteArray) : ByteArray := Id.run do
  let srclen := min (cstrlenFrom src 0) VBSIZE
  let copylen := if srclen < VBSIZE then srclen else VBSIZE - 1
  let mut d := dst
  for k in [0:copylen] do
    d := cset d k src[k]!
  return cset d copylen 0

/-- `lcat(vmacbuf, src, VBSIZE)` on the physical image of `vmacbuf`, exactly
as ex_subr.c:195 does it: the function advances `dst` by `dstlen` and then
stores the terminator at `dst[dstlen + copylen]`, i.e. at offset
`2 * dstlen + copylen` of the buffer instead of `dstlen + copylen`.  The
bytes between the end of the copied text and that offset keep their old
(stale) contents and become part of the string unless one of them is NUL.

For `2 * dstlen + copylen >= VBSIZE` the terminator is stored behind
`vmacbuf` (offsets 128 … 254; `dstlen + copylen <= 127`).  The returned offset
lets `macpush` model that store on the statics that follow `vmacbuf` in the
frozen binary (`vmacStrayNul`).  Byte 127 of `vmacbuf` is only ever written
with 0 (by `lcpy` of a 127-byte text or as an `lcat` terminator), so the
string in the buffer always ends inside it. -/
private def vmacLcat (dst src : ByteArray) : ByteArray × Nat := Id.run do
  let mut dstlen := 0
  while dstlen < VBSIZE && cget dst dstlen != 0 do
    dstlen := dstlen + 1
  let room := VBSIZE - dstlen
  let srclen := min (cstrlenFrom src 0) room
  let copylen := if srclen < room then srclen else room - 1
  let mut d := dst
  for k in [0:copylen] do
    d := cset d (dstlen + k) src[k]!
  let z := 2 * dstlen + copylen
  if z < VBSIZE then
    d := cset d z 0
  return (d, z)

/-- Clear byte `b` (little endian) of a C integer of `w` bytes holding `v`,
read back as signed (`w = 2`: `short`, `w = 4`: `int`). -/
private def clearByte (v : Int) (b w : Nat) : Int :=
  let m : Nat := 2 ^ (8 * w)
  let u : Nat := (v % (m : Int)).toNat
  let u' := u &&& ((m - 1) ^^^ (0xFF <<< (8 * b)))
  if u' ≥ m / 2 then (u' : Int) - m else u'

/-- MAP-467: the NUL that `lcat` (ex_subr.c:213) stores at offset `z >= VBSIZE`
of `vmacbuf` lands in the static object that follows `vmacbuf` in the frozen
binary's `.bss` (`nm -n oracle/build/ex`: `vmacbuf` 0x4e6e0, `vmacp` +128,
`vmcurs` +136, `vmovcol` +144, `vmoving` +146, `vreg` +148, `wdkind` +150,
`workcmd` +160 (`cell[5]`), `vcolbp` +184, `junkbs` +192, `lastin` +194,
`in_line` +224).  D-008, third note: an overrun into the adjacent static
object is session data stored at a place fixed by the binary, so it is
modelled where it can be read:
* `vmovcol`, `vmoving`, `vreg`, `wdkind`, `workcmd[i]`, `junkbs`, `lastin`:
  the byte is cleared (Q39.MAP467.STRAY_NUL_* cases);
* `vmacp` (+128 … +135): overwritten by `macpush` right afterwards;
* `vcolbp` (+184 … +191): every reader (`vsetcurs`) calls `column`, which
  assigns it first;
* `in_line` (+224 …): `getach` refills it by `read` before the next use (and
  the port's `input` does not alias it);
* padding (+147, +152 … +159, +180 … +183, +193, +196 … +223): never read;
* `vmcurs` (+136 … +143): harmless while it is null; a non-null `vmcurs`
  whose byte is cleared is a corrupted pointer (REF-UB-Q39-1, outside the
  specified domain); the port leaves it unchanged. -/
private def vmacStrayNul (z : Nat) : IO Unit := do
  if 144 ≤ z && z < 146 then
    vmovcol.modify (clearByte · (z - 144) 2)
  else if z == 146 then
    vmoving.set false
  else if 148 ≤ z && z < 150 then
    vreg.modify (clearByte · (z - 148) 2)
  else if 150 ≤ z && z < 152 then
    wdkind.modify (clearByte · (z - 150) 2)
  else if 160 ≤ z && z < 180 then
    let i := (z - 160) / 4
    workcmd.modify fun a =>
      if i < a.size then a.set! i (clearByte a[i]! ((z - 160) % 4) 4) else a
  else if z == 192 then
    junkbs.set false
  else if 194 ≤ z && z < 196 then
    lastin.modify (clearByte · (z - 194) 2)

/-! ex_vget.c:714 `macpush` — push st onto the front of vmacp.  This is
tricky because we have to worry about where vmacp was previously pointing.
We also have to check for overflow (which is typically from a recursive
macro).  Finally we have to set a flag so the whole thing can be undone.
canundo is 1 iff we want to be able to undo the macro.  This is false for,
for example, pushing back lookahead from fastpeekkey(), since otherwise two
fast escapes can clobber our undo.

`sizeof vmacbuf` is `VBSIZE`: the text is silently cut to `VBSIZE - 1` bytes
by `lcpy`/`lcat`, long before the `BUFSIZ` check can fire.

The reference's `lcat` misplaces the terminator (see `vmacLcat`), so that
pushing text in front of a pending macro can leave stale bytes of the
previous buffer contents behind the new text (e.g. the look-ahead pushed
back by `map` in the middle of a macro: `"\033x\n"` becomes `"x\n\n"` after
the ESC).  To reproduce that, the cell `vmacbuf` holds the *physical* image
of the C array (text, NUL, stale bytes; bytes behind the end of the
`ByteArray` are 0); it is only ever written here and read through `vmacp`
in `getbr`. -/
forward_impl macpush := fun st canundo0 => do
  let mut canundo := canundo0
  let st := cstr st
  if st.size == 0 then
    return
  let old : Option ByteArray ← match ← vmacp.get with
    | some off => pure (some (cstrFrom (← vmacbuf.get) off))
    | none => pure none
  if (match old with | some o => o.size | none => 0) + st.size > BUFSIZ then
    error (b!"Macro too long@ - maybe recursive?")
  let mut tmpbuf := ByteArray.empty
  if let some o := old then
    tmpbuf := lcpy o BUFSIZ
    if !(← FIXUNDO) then
      canundo := false         -- can't undo inside a macro anyway
  vmacbuf.modify (vmacLcpy · st)
  if old.isSome then
    let (d, z) := vmacLcat (← vmacbuf.get) tmpbuf
    vmacbuf.set d
    if z ≥ VBSIZE then
      vmacStrayNul z
  vmacp.set (some 0)
  -- arrange to be able to undo the whole macro
  if canundo then
    vch_mac.set VC_NOCHANGE

/-! ex_vget.c:797 `vgetcnt` — get a count from the keyed input stream.  A
zero count is indistinguishable from no count.

`cnt` is a C `int`: a count with too many digits overflows (undefined in C,
wraps in the frozen build); the port wraps to 32 bits. -/
forward_impl vgetcnt := do
  let mut cnt : Int := 0
  let mut c : Int := 0
  repeat
    c ← getkey
    if !(← xisdigit c) then
      break
    cnt := cint (cint (cnt * 10) + (c - ch '0'))
  ungetkey c
  Xhadcnt.set true
  Xcnt.set cnt
  return cnt

/-! ex_vget.c:815 `trapalarm` — SIGALRM/SIGINT handler of `fastpeekkey`.
(`sawalarm`: see the module comment.) -/
forward_impl trapalarm := fun signum => do
  if signum == Sys.SIGALRM.toNat then
    sawalarm.set true
  discard <| (Sys.alarm 0 : IO Int32)
  if (← vcatch.get) then
    throw Unwind.vreset

/-! ex_vget.c:829 `fastpeekkey` — fastpeekkey is just like peekkey but insists
the character come in fast (within 1 second).  This will succeed if it is the
2nd char of a machine generated sequence (such as a function pad from an
escape flavor terminal) but fail for a human hitting escape then waiting.

If the user has set notimeout, we wait forever for a key.  If we are in a
macro we do too, but since it's already buffered internally it will return
immediately.  In other cases we force this to die in 1 second.  This is
pretty reliable (VMUNIX rounds it to .5 - 1.5 secs, but UNIX truncates it to
0 - 1 secs) but due to system delays there are times when arrow keys or very
fast typing get counted as separate.  notimeout is provided for people who
dislike such nondeterminism.

Signal emulation (no C counterpart): the `pollsig` in front delivers what
arrived earlier to the handlers that were installed then, before SIGINT is
redirected to `trapalarm`; the `pollsig` behind `alarm(0)` is the point where
an alarm (or interrupt) that came in between the end of the `read` and the
`alarm(0)` is delivered — as in the reference it then finds `vcatch` set and
the result is 0. -/
forward_impl fastpeekkey := do
  pollsig
  let Oint ← setsig Sys.SIGINT .trapalarm
  if (← value TIMEOUT) != 0 && (← inopen.get) ≥ 0 then
    discard <| setsig Sys.SIGALRM .trapalarm
    discard <| (Sys.alarm 1 : IO Int32)
  -- CATCH
  vcatch.set true
  let c ← try
      let c ← peekkey
      discard <| (Sys.alarm 0 : IO Int32)
      pollsig
      pure c
    catch
      | .vreset => do
        -- ONERR
        vcatch.set false
        pure 0
      | e => throw e
  -- ENDCATCH
  vcatch.set false
  discard <| setsig Sys.SIGINT Oint
  return c

end Vi
