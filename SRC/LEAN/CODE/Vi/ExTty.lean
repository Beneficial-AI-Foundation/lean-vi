/-
Port of `ex_tty.c` (reference: `oracle/resolved/ex_tty.c`) — terminal type
initialization routines, and calculation of flags at entry or after a shell
escape which may change them.

Notes
* `ATTN` (ex_tty.c:86) is in `Vi.G.Tune`; `gettlongname` (ex_tty.c:353) is
  the pure definition in `Vi.H.ExTty`.
* The frozen build links the system libtinfo, and the variables `ospeed`,
  `PC`, `UP`, `BC` of the reference *are* the library's variables (the
  executable only holds copy relocations).  The library's `tgetent` assigns
  them (verified with a probe against libtinfo 6.4): always `PC = 0`,
  `UP = BC = NULL`; and after a successful look-up `PC = pad_char[0]`,
  `UP = cursor_up`, `BC` = `cursor_left` unless that is "\b", and — if file
  descriptor 1 is a terminal — `ospeed` = the output speed of its modes.
  `Sys.tgetent` works on the library's own copies, so `setterm` reproduces
  these assignments (see there).
* `tspace`/`aoftspace` do not exist in the port (`Vi.G.Tty`): the assignments
  `aoftspace = tspace` have no counterpart.
* `tgoto(NULL, …)` returns NULL in libtinfo, hence `cost(tgoto(DOWN_PARM, …))`
  is 10000 for an absent capability.
-/
import CODE.Vi.Basic
import CODE.Vi.Sys
import CODE.Vi.CStr
import CODE.Vi.G
import CODE.Vi.H.Printf
import CODE.Vi.H.ExSubr
import CODE.Vi.H.ExCmds2
import CODE.Vi.H.ExCmdsub
import CODE.Vi.H.ExPut
import CODE.Vi.H.ExTty

namespace Vi

/-- C conversion of a (signed) `char` to `int`: bytes ≥ 0200 are negative. -/
private def scharI (b : UInt8) : Int :=
  if b ≥ 128 then (b.toNat : Int) - 256 else (b.toNat : Int)

/-- C conversion `int` → 32-bit argument of the OS adapter. -/
private def u32 (v : Int) : UInt32 :=
  -- `Int.toInt32` wraps modulo 2^32 like `% 4294967296` but stays in machine
  -- integers (2^32 is a big `Int`: the `%` went through GMP on every call)
  v.toInt32.toUInt32

/-- The termcap library's `tgoto(cap, col, line)`; `tgoto(NULL, …)` is NULL. -/
private def tgotoS (cap : Option ByteArray) (col line : Int) : ViM (Option ByteArray) := do
  match cap with
  | none => return none
  | some s => return some (← Sys.tgoto s (u32 col) (u32 line))

/-- C library `atoi(s)` (`(int) strtol(s, NULL, 10)`): white space of the
current locale, an optional sign, decimal digits; the `long` result saturates
and is then truncated to `int`. -/
private def atoi (s : ByteArray) : ViM Int := do
  let mut i := 0
  while ← isspace (cgetI s i) do
    i := i + 1
  let mut neg := false
  if cget s i == 45 then
    neg := true
    i := i + 1
  else if cget s i == 43 then
    i := i + 1
  let mut v : Int := 0
  while isdigit (cgetI s i) do
    v := v * 10 + (cgetI s i - 48)
    i := i + 1
  if neg then
    v := -v
  -- strtol stores ERANGE when the value does not fit a `long` (the
  -- `atoi(COLUMNS/LINES)` of setsize, ex_tty.c:281/292; fix29c)
  if v > 9223372036854775807 then
    v := 9223372036854775807
    errno.set 34                                     -- ERANGE
  if v < -9223372036854775808 then
    v := -9223372036854775808
    errno.set 34                                     -- ERANGE
  let m := v % 4294967296
  return if m ≥ 2147483648 then m - 4294967296 else m

/-- ex_tty.c:96 `gettmode()`.  (`tcgetattr` leaves `tty` alone when it fails;
`UPPERCASE` is compiled: `UCVISUAL` and `IUCLC` are defined.) -/
forward_impl gettmode := do
  let (rc, t) ← Sys.tcgetattr 1
  if rc < 0 then
    -- the failed tcgetattr leaves its errno for a later syserror()
    errno.set (-rc).toInt
    ospeed.set B0
    return
  tty.set t
  let pospeed : Int := (← Sys.cfgetospeed t).toInt
  if (← ospeed.get) != pospeed then
    setvalue SLOWOPEN (if pospeed < B1200 then 1 else 0)
  ospeed.set pospeed
  normf.set t
  UPPERCASE.set (Termios.c_iflag t &&& IUCLC != 0)
  GT.set ((Termios.c_oflag t &&& TABDLY) != TAB3 && !(← XT.get))
  /- Tabs and multi-column characters do not combine properly unless vi
  performs a look-ahead on the current line. Just do not use them for now. -/
  if (← mb_cur_max.get) > 1 then
    GT.set false
  NONL.set (Termios.c_oflag t &&& ONLCR == 0)
  ATTN.set ((Termios.c_cc t VINTR).toNat : Int)

/-- ex_tty.c:130 `xPC` — the `pc` capability string (`PC = xPC[0]`). -/
initialize xPC : Cell (Option ByteArray) ← Cell.new none

/-- ex_tty.c:131 `sstrs` — the string capability variables in the order of
the two-letter names in `zap`. -/
def sstrs : Array (Cell (Option ByteArray)) := #[
  AL, BC, BT, CD, CE, CL, CM, xCR, xCS, DC, DL, DM, DO,
  ED, EI, F0, F1, F2, F3, F4, F5, F6, F7, F8, F9,
  HO, IC, IM, IP, KD, KE, KH, KL, KR, KS, KU, LL, ND, xNL,
  xPC, RC, SC, SE, SF, SO, SR, TA, TE, TI, UP, VB, VS, VE,
  AL_PARM, DL_PARM, UP_PARM, DOWN_PARM, LEFT_PARM, RIGHT_PARM
]

/-- ex_tty.c:138 `sflags` — the boolean capability variables in the order of
the two-letter names in `zap`. -/
def sflags : Array (Cell Bool) := #[
  AM, BS, DA, DB, EO, HC,
  xHZ,
  IN, MI, NC, NS, OS, UL,
  XB, XN, XT, XX
]

/-- ex_tty.c:146 `fkeys` — the function key capability variables. -/
def fkeys : Array (Cell (Option ByteArray)) := #[
  F0, F1, F2, F3, F4, F5, F6, F7, F8, F9
]

/-- ex_tty.c:201 `sc` (function-local `static char sc[2]` of `setterm`) —
the user's susp character as a C string. -/
initialize setterm_sc : Cell ByteArray ← Cell.new ByteArray.empty

/-- ex_tty.c:150 `setterm(type)`.

Library side effects of `tgetent` on the reference's variables (see the
module comment) are reproduced right after the call: `PC`, `UP`, `BC` are
reset (and `PC` set from the `pc` capability after a successful look-up —
`UP`/`BC` are overwritten by `zap` before anything can read them, `PC` only
at ex_tty.c:249, after the `addmac1` calls, which can raise an error), and
`ospeed` becomes the output speed of file descriptor 1 if that is a terminal
(if it is not, the following `gettmode` sets `B0` whatever the library
stored).

`ltcbuf`: libtinfo's `tgetent` does not store anything into the caller's
buffer, so after a successful look-up the reference runs `gettlongname` on an
uninitialised stack array; the port takes it to be the empty string (the
long name is then `type`, which is what the reference binary shows).

`sysconf(_SC_JOB_CONTROL)` is never −1 on Linux (the branch is always
taken). -/
forward_impl setterm := fun type0 => do
  let mut type := cstr type0
  if cget type 0 == 0 then
    type := b!"xx"
  let mut unknown : Int := 0
  let mut ltcbuf := ByteArray.empty
  putpad (← TE.get)
  let trc ← Sys.tgetent type
  -- what the library's tgetent left in errno (ENOENT for an unknown terminal,
  -- 0 from ncurses' _nc_get_screensize after a successful look-up; fix29)
  let te ← Sys.tgetentErrno
  if te ≥ 0 then
    errno.set te.toInt
  -- assignments made by the library's tgetent to the shared variables
  PC.set 0
  UP.set none
  BC.set none
  if trc == 1 then
    if let some pc ← Sys.tgetstr "pc" then
      PC.set (cget pc 0)
    let (rc, t) ← Sys.tcgetattr 1
    -- (no errno store here: this tcgetattr stands for the library's own,
    -- whose errno effect `tgetentErrno` above already carries; fix29)
    if rc ≥ 0 then
      ospeed.set (← Sys.cfgetospeed t).toInt
  if trc != 1 then
    unknown := unknown + 1
    ltcbuf := lcpy (b!"xx|dumb:") 2048
  gettmode  /- must call gettmode() before setsize(). GR -/
  setsize
  zap
  /- Initialize keypad arrow keys. -/
  addmac1 (← KU.get) (some (b!"k")) (some (b!"up")) .arrows true
  addmac1 (← KD.get) (some (b!"j")) (some (b!"down")) .arrows true
  addmac1 (← KL.get) (some (b!"h")) (some (b!"left")) .arrows true
  addmac1 (← KR.get) (some (b!"l")) (some (b!"right")) .arrows true
  addmac1 (← KH.get) (some (b!"H")) (some (b!"home")) .arrows true
  /- Handle funny termcap capabilities -/
  if (← xCS.get).isSome && (← SC.get).isSome && (← RC.get).isSome then
    if (← AL.get).isNone then
      AL.set (some ByteArray.empty)
    if (← DL.get).isNone then
      DL.set (some ByteArray.empty)
  if (← AL_PARM.get).isSome && (← AL.get).isNone then
    AL.set (some ByteArray.empty)
  if (← DL_PARM.get).isSome && (← DL.get).isNone then
    DL.set (some ByteArray.empty)
  if (← IC.get).isSome && (← IM.get).isNone then
    IM.set (some ByteArray.empty)
  if (← IC.get).isSome && (← EI.get).isNone then
    EI.set (some ByteArray.empty)
  if !(← GT.get) then
    BT.set none  /- If we can't tab, we can't backtab either -/
  /- Now map users susp char to ^Z, being careful that the susp overrides any
  arrow key, but only for hackers (=new tty driver). -/
  /- If a system supports job control but no job control shell is used, only
  one method of detection remains: Our session id equals our process group
  id. Any job control shell would have created at least one new process
  group.  But as the VSUSP key may be active, we have to override arrow keys
  either. -/
  if (← Sys.getsid 0) != (← Sys.getpgid 0) then
    ldisc.set 2  /- value of NTTYDISC -/
  let susp := Termios.c_cc (← tty.get) VSUSP
  let sc : ByteArray := if susp == 0 then ByteArray.empty else ByteArray.empty.push susp
  setterm_sc.set sc
  if susp.toNat == (CTRL 122).toNat then
    for i in [0:5] do
      let ent := (← arrows.get)[i]!
      match ent.cap with
      | some cap =>
        if cgetI cap 0 == CTRL 122 then
          addmac (some sc) none none .arrows
      | none => pure ()
  else if scharI susp != 0 && scharI susp != (← Sys.vdisable 1).toInt then
    addmac (some sc) (some (ByteArray.empty.push 0o32)) (some (b!"susp")) .arrows
  let cm ← CM.get
  if cm.isSome then
    if cget ((← tgotoS cm 2 2).getD ByteArray.empty) 0 == 79 then  /- OOPS -/
      CA.set false
      CM.set none
    else
      CA.set true
      costCM.set (← cost (← tgotoS cm 8 10))
  else
    CA.set false
    CM.set none
  costSR.set (← cost (← SR.get))
  costAL.set (← cost (← AL.get))
  costDP.set (← cost (← tgotoS (← DOWN_PARM.get) 10 10))
  costLP.set (← cost (← tgotoS (← LEFT_PARM.get) 10 10))
  costRP.set (← cost (← tgotoS (← RIGHT_PARM.get) 10 10))
  PC.set (match ← xPC.get with
    | some s => cget s 0
    | none => 0)
  safecp ttylongname.set (gettlongname ltcbuf type) ONMSZ (b!"Terminal name too long") #[]
  /- proper strings to change tty type -/
  termreset
  gettmode
  setvalue REDRAW (if (← AL.get).isSome && (← DL.get).isSome then 1 else 0)
  setvalue OPTIMIZE (if !(← CA.get) && !(← GT.get) then 1 else 0)
  if (← ospeed.get) == B1200 && (← value REDRAW) == 0 then
    setvalue SLOWOPEN 1  /- see also gettmode above -/
  if unknown != 0 then
    serror (b!"%s: Unknown terminal type") #[.str type]

/-- ex_tty.c:266 `setsize()`. -/
forward_impl setsize := do
  let (wrc, wraw) ← Sys.winsizeRaw 0
  let ws_row : Int := (wraw >>> 16).toNat
  let ws_col : Int := (wraw &&& 0xffff).toNat
  let mut i : Int := wrc.toInt
  -- ioctl(0, TIOCGWINSZ) stores its errno when it fails (ex_tty.c:276):
  -- ENOTTY with stdin not a terminal (fix29c)
  if wrc < 0 then
    errno.set (-wrc).toInt
  TLINES.set 0
  TCOLUMNS.set 0
  match ← Sys.getenv "COLUMNS" with
  | some e =>
    if cget e 0 != 0 then
      TCOLUMNS.set (cshort (← atoi e))  -- `short TCOLUMNS` (ex_data.c)
  | none => pure ()
  if (← TCOLUMNS.get) ≤ 0 then
    if i ≥ 0 && ws_col != 0 then
      winsz.modify fun w => { w with ws_col := ws_col }
      TCOLUMNS.set ws_col
    else
      TCOLUMNS.set (cshort (← Sys.tgetnum (b!"co")).toInt)
  match ← Sys.getenv "LINES" with
  | some e =>
    if cget e 0 != 0 then
      TLINES.set (cshort (← atoi e))  -- `short TLINES` (ex_data.c)
  | none => pure ()
  if (← TLINES.get) ≤ 0 then
    if i ≥ 0 && ws_row != 0 then
      winsz.modify fun w => { w with ws_row := ws_row }
      TLINES.set ws_row
    else
      TLINES.set (cshort (← Sys.tgetnum (b!"li")).toInt)
  i ← TLINES.get
  if (← TLINES.get) ≤ 5 then
    TLINES.set 24
  let mut l ← TLINES.get
  if (← ospeed.get) < B1200 then
    l := 9  /- including the message line at the bottom -/
  else if (← ospeed.get) < B2400 then
    l := 17
  if l > (← TLINES.get) then
    l ← TLINES.get
  if (← TCOLUMNS.get) ≤ 4 then
    TCOLUMNS.set 1000
  let w := cshort (l - 1)
  options.modify fun o => o.modify WINDOW fun e => { e with ovalue := w, odefault := w }
  let dw ← defwind.get
  if dw != 0 then
    setvalue WINDOW dw
    l := dw + 1
  let s := cshort (if (← HC.get) then 11 else (l - 1).tdiv 2)
  options.modify fun o => o.modify SCROLL fun e => { e with ovalue := s, odefault := s }
  if i ≤ 0 then
    TLINES.set 2

/-- ex_tty.c:324 `zap()`.  Like the reference, the library is handed the
pointer into the name list (the two-letter name followed by the rest of the
list), not a two-character string. -/
forward_impl zap := do
  let namp := b!"ambsdadbeohchzinmincnsosulxbxnxtxx"
  let mut k := 0
  for fp in sflags do
    let flag ← Sys.tgetflag (namp.extract k namp.size)
    fp.set (flag != 0)
    k := k + 2
  let namp := b!"albcbtcdceclcmcrcsdcdldmdoedeik0k1k2k3k4k5k6k7k8k9hoicimipkdkekhklkrkskullndnlpcrcscsesfsosrtatetiupvbvsveALDLUPDOLERI"
  k := 0
  for sp in sstrs do
    let (rc, string) ← Sys.tgetstrRaw (namp.extract k namp.size)
    sp.set (if rc == 1 then some string else none)
    k := k + 2

/-- ex_tty.c:371 `fkey(i)`. -/
forward_impl fkey := fun i => do
  if 0 ≤ i && i ≤ 9 then
    match fkeys[i.toNat]? with
    | some r => r.get
    | none => return none
  else
    return none  /- NOSTR -/

/-- ex_tty.c:389 `costnum` — counter of `cost`/`countnum`. -/
initialize costnum : Cell Int ← Cell.new 0

/-- ex_tty.c:391 `cost(str)` — cost figures out how much (in characters) it
costs to send the string str to the terminal.  It takes into account padding
information, as much as it can, for a typical case.  (Right now the typical
case assumes the number of lines affected is the size of the screen, since
this is mainly used to decide if AL or SR is better, and this always happens
at the top of the screen.  We assume cursor motion (CM) has little padding,
if any, required, so that case, which is really more important than AL vs
SR, won't be really affected.) -/
forward_impl cost := fun str => do
  match str with
  | none => return 10000  /- infinity -/
  | some s =>
    if cget s 0 == 79 then  /- OOPS -/
      return 10000
    costnum.set 0
    tputs (some s) (← TLINES.get) .countnum
    costnum.get

/-- ex_tty.c:402 `countnum(ch)`. -/
forward_impl countnum := fun ch => do
  costnum.modify (· + 1)
  return ch

end Vi
