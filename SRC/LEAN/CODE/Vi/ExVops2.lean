/-
Port of `ex_vops2.c` (reference: `oracle/resolved/ex_vops2.c`).

Low level routines for operations sequences, and mostly, insert mode (and a
subroutine to read an input line, including in the echo area.)

Representation notes
* `cursor`/`wcursor` are `Option Int` offsets into `linebuf`; where the
  reference dereferences them or does arithmetic without a null check the
  port reads `none` as offset 0 (`curI`).  Pointer comparisons between
  nullable pointers (`wcursor < cursor`, `wcursor < linebuf`) order the null
  pointer before every buffer address (`ptrLt`).
* `gcursor`, `ogcursor` and the local `cp` of `vgetline` are `Nat` offsets
  into `genbuf`.
* `genbuf` while text is gathered.  `vgetline` keeps `genbuf` a clean C
  string: `*gcursor = 0` / `*cp = 0` truncate the `ByteArray` (the reference
  never reads behind those NULs again), single bytes are stored with `cset`.
  `vappend` then parks the rest of the line behind the NUL
  (`CP(gcursor + 1, cursor)`): `genbuf` really holds `text NUL tail` there,
  exactly as in C, until the tail is copied back or made the next line.
* `linebuf`.  `CP(cursor, …)` produces the C string the buffer holds
  afterwards (`cpTrunc`); bytes behind the new NUL are not kept (the
  reference never reads them, with the exception recorded at `vmaxrep`).
* The goto structure of `vgetline` is unfolded into one function per label
  (`vglBackup` = `vbackup:`, `vglBakchar` = `bakchar:`, `vglBtrp` = `btrp:`,
  `vglDef` = `def:`), the loop state lives in `Vgl`, and every section of the
  loop body reports how the reference leaves it (`VglOut`).
* `sigprocmask(SIG_BLOCK, {SIGWINCH})` … `sigprocmask(SIG_SETMASK, &oset)`
  in `vappend` is `Sys.sigmask 0/1 Sys.SIGWINCH`, followed by a poll point
  (a pending SIGWINCH is delivered when the mask is restored).  An error
  raised in between leaves through `siglongjmp`, which restores the mask
  saved by the `sigsetjmp` site (SIGWINCH unblocked): the port unblocks
  before re-throwing.  The one caller that already holds SIGWINCH blocked
  (`voOpen`, ex_vops.c:740) restores its own mask directly after `vappend`
  returns, with no poll point in between, so unblocking here is equivalent
  to restoring `oset`.
-/
import CODE.Vi.Basic
import CODE.Vi.Sys
import CODE.Vi.CStr
import CODE.Vi.G
import CODE.Vi.H.ExCmds2
import CODE.Vi.H.ExCmdsub
import CODE.Vi.H.ExPut
import CODE.Vi.H.ExSubr
import CODE.Vi.H.ExV
import CODE.Vi.H.ExVadj
import CODE.Vi.H.ExVget
import CODE.Vi.H.ExVmain
import CODE.Vi.H.ExVoper
import CODE.Vi.H.ExVops
import CODE.Vi.H.ExVops2
import CODE.Vi.H.ExVops3
import CODE.Vi.H.ExVput
import CODE.Vi.H.ExVwind
import CODE.Vi.H.Printf

namespace Vi

/-- Character constant as a C `int`. -/
@[inline] private def chr (c : Char) : Int := c.toNat

/-- A byte read through a C `char *` (signed `char` on the frozen platform)
converted to `int`. -/
@[inline] private def schar (b : UInt8) : Int :=
  if b ≥ 128 then (b.toNat : Int) - 256 else (b.toNat : Int)

/-- The byte a C `int` leaves when stored into a `char` (`c & 0377`). -/
@[inline] private def tochar (c : Int) : UInt8 := (c % 256).toNat.toUInt8

/-- `linebuf[off]` for a possibly negative offset.  The byte in front of the
buffer reads as 0: `linebuf` is a mapmalloc.c block whose header word in
front of the data is the pool pointer (mapmalloc.c:302), the top byte of a
user-space address. -/
private def lbAt (off : Int) : ViM UInt8 := do
  if off < 0 then
    return 0
  return cget (← linebuf.get) off.toNat

/-- `*p = v` for a pointer into `linebuf`: a one-byte store into the raw
memory image (`linebuf.mem`); the string value is what the C string of the
image then is.  Storing a non-NUL over the terminator therefore joins the
stale bytes an older line left behind it (vappend's hardopen retype,
ex_vops2.c:276-282: `*gcursor = ' '` on an empty line), and the store writes
nothing but that one byte. -/
private def lbPoke (off : Int) (v : UInt8) : ViM Unit := do
  if off < 0 then
    return
  let mem ← linebuf.mem
  linebuf.set (cstr (cset mem off.toNat v))

/-- `cursor` as an offset (null pointer read as 0). -/
@[inline] private def curI : ViM Int := do
  return (← cursor.get).getD 0

/-- `a < b` for nullable pointers into `linebuf` (null sorts first). -/
private def ptrLt (a b : Option Int) : Bool :=
  match a, b with
  | none, none => false
  | none, some _ => true
  | some _, none => false
  | some x, some y => x < y

/-- `skipleft(linebuf, p)` for an `Int` offset `p` (for `p < 0` the macro sees
the 0 byte in front of the buffer and `p > l` is false: −1). -/
private def skipleftLB (p : Int) : ViM Int := do
  if p < 0 then
    return -1
  skipleft (← linebuf.get) 0 p.toNat

/-- `strcpy(buf + off, s)`: the first `off` bytes of `buf` are kept byte for
byte (padded with NULs if `buf` is shorter), followed by `s`; nothing is kept
behind the copied string.  With `off` behind a NUL of `buf` this yields the
`text NUL tail` layout `vappend` uses in `genbuf`. -/
private def cpTrunc (buf : ByteArray) (off : Nat) (s : ByteArray) : ByteArray := Id.run do
  let mut b := buf.extract 0 off
  while b.size < off do
    b := b.push 0
  return b ++ s

/-! ex_vops2.c:99 `bleep(i, cp)` — obleeperate characters in hardcopy open
with \'s. -/
forward_impl bleep := fun i0 cp => do
  let mut i := i0 - (← column (some cp))
  let q ← QUOTE.get
  repeat
    discard <| putchar (chr '\\' ||| q)
    i := i - 1
    if !(i ≥ 0) then
      break
  rubble.set true

/-! ex_vops2.c:114 `vdcMID()` — common code for middle part of delete and
change operating on parts of lines. -/
forward_impl vdcMID := do
  squish
  setLAST
  if (← FIXUNDO) then
    vundkind.set VCHNG
    vutmp.set (cstr (← linebuf.get))
  let wc ← wcursor.get
  let cu ← cursor.get
  if ptrLt wc cu then
    wcursor.set cu
    cursor.set wc
  let cuI ← curI
  vUD1.set cuI
  vUA1.set cuI
  vUA2.set cuI
  let wcI : Int := (← wcursor.get).getD 0
  vUD2.set wcI
  column (some (wcI + (← skipleftLB wcI)))

/-! ex_vops2.c:134 `takeout(BUF)` — take text from linebuf and stick it in
the VBSIZE buffer BUF.  Used to save deleted text of part of line. -/
forward_impl takeout := fun BUF => do
  /- if (wcursor < linebuf) wcursor = linebuf; -/
  if ptrLt (← wcursor.get) (some 0) then
    wcursor.set (some 0)
  if (← cursor.get) == (← wcursor.get) then
    beep
    return
  let wc ← wcursor.get
  let cu ← cursor.get
  if ptrLt wc cu then
    wcursor.set cu
    cursor.set wc
  setBUF BUF
  let b0 ← match BUF with
    | .DEL => pure ((← DEL.get).getD 0 0)
    | .INS => pure ((← INS.get).getD 0 0)
  if (b0 &&& ((← QUOTE.get) ||| (← TRIM.get))) == (← OVERBUF) then
    beep

/-! ex_vops2.c:159 `ateopr()` — are we at the end of the printed
representation of the line?  Used internally in hardcopy open. -/
forward_impl ateopr := do
  let dl ← destline.get
  let dc ← destcol.get
  let q ← QUOTE.get
  let mut i := (← WCOLS.get) - dc
  /- `vtube[destline]` is NULL for a row outside `ZERO … WECHO` (hardcopy open
     lays out row 0 only, ex_v.c:436-437, 479-484): the first `*cp++` reads
     NULL + destcol cells and the reference dies there (D-008 class 1; cases
     `FIX11.HARD.*`, GEN.HELDOUT.PTY.S7002.I0002424 / I0003968). -/
  -- lean-vi 1.0.6 (D-082): a row that hardcopy open does not lay out is blank.
  if dl ≥ 0 && dl < ((← vtube.get).size : Int) && (← vtube_row dl).isNone then
    return true
  let mut k : Int := 0
  while i > 0 do
    let c ← vtube_get dl (dc + k)
    k := k + 1
    if c == 0 then
      return true
    if c != chr ' ' && (c &&& q) == 0 then
      return false
    i := i - 1
  return true

/-! ex_vops2.c:175 `showmode(mode)`. -/
forward_impl showmode := fun mode => do
  let sdc ← destcol.get
  let sdl ← destline.get
  if (← value SHOWMODE) == 0 || (← TCOLUMNS.get) ≤ 20 || (← state.get) == ONEOPEN
      || (← state.get) == HARDOPEN then
    return
  let ocurs ← cursor.get
  fixech
  vgoto (← WECHO.get) ((← TCOLUMNS.get) - 20)
  let str : ByteArray :=
    if mode == 0 then (b!"               ")
    else if mode == chr 'A' || mode == chr 'a' then (b!"AAPPEND MODE")
    else if mode == chr 'C' || mode == chr 'c' then (b!"CCHANGE MODE")
    else if mode == chr 'O' || mode == chr 'o' then (b!"OOPEN MODE")
    else if mode == chr 'R' then (b!"RREPLACE MODE")
    else if mode == chr 'r' then (b!"rREPLACE 1 CHAR")
    else (b!"IINSERT MODE")
  if (← value TERSE) != 0 then
    discard <| putchar (schar (cget str 0))
  else
    discard <| ex_printf (str.extract 1 str.size) #[]
  vgoto sdl sdc
  cursor.set ocurs
  splitw.set 0

/-- ex_vops2.c:228 `vaifirst` — the first line of this append has no
autoindent of its own (`indent == 0` on entry to `vappend`). -/
initialize vaifirst : Cell Bool ← Cell.new false

/-- ex_vops2.c:229 `gobbled` — `vgetline` silently ate a blank after a
wrapmargin line break. -/
initialize gobbled : Cell Bool ← Cell.new false

/-- ex_vops2.c:230 `ogcursor` — offset into `genbuf` where the text of the
current `vgetline` call starts (behind the autoindent; moved by `^D`/`^T`).
A null pointer in C until the first `vgetline`. -/
initialize ogcursor : Cell Nat ← Cell.new 0

/-! ex_vops2.c:237 `addc(c)` — the addtext() and addto() routines combined,
accepting a single cell character. -/
forward_impl addc := fun c => do
  if (← vglobp.get).isSome then
    return
  let ins ← INS.get
  let qt := (← QUOTE.get) ||| (← TRIM.get)
  let over ← OVERBUF
  if (ins.getD 0 0 &&& qt) != over then
    let n := cellen ins
    if n + 2 ≥ VBSIZE then
      INS.modify (·.set! 0 over)
      lastcmd.modify (·.set! 0 0)
    else
      INS.modify fun a => (a.set! n c).set! (n + 1) 0

/-- ex_vops2.c:573 `xgappend(c, gp)` (macro `gappend(c)`) — append the
character `c` to `genbuf` at `gcursor`; result: the new `gcursor`. -/
private def xgappend (c : Int) (gcursor : Nat) : ViM Nat := do
  let mcm ← mb_cur_max.get
  if (gcursor : Int) ≥ ((← MAXBSIZE) : Int) - mcm - 1 then
    beep
    return gcursor
  if mcm > 1 && (c &&& INVBIT) == 0 then
    let (n, mb) ← wctomb c
    let mut gp := gcursor
    let mut i : Int := 0
    while i < n do
      let b := cget mb i.toNat
      let at_ := gp
      genbuf.modify (cset · at_ b)
      gp := gp + 1
      i := i + 1
    return gp
  else
    genbuf.modify (cset · gcursor (tochar c))
    return gcursor + 1

/-- The locals of `vgetline` (ex_vops2.c:607) that live across iterations of
its input loop. -/
private structure Vgl where
  /-- `cnt` — remaining input-character budget (0 = unlimited) -/
  cnt : Int
  /-- `gcursor` — offset into `genbuf` behind the gathered text -/
  gcursor : Nat
  /-- `commch` — the command character / prompt -/
  commch : Int
  /-- `iwhite` — columns of white space at the beginning of the line -/
  iwhite : Int
  /-- `backsl` — a backslash was typed and the key behind it pushed back -/
  backsl : Bool := false
  /-- `iglobp` — `vglobp` on entry (null = reading typed input) -/
  iglobp : Option CellPtr
  /-- `ch` — the input character after mapping (`^T` test in `btrp:`) -/
  ch : Int := 0
  /-- `*aescaped` -/
  escaped : Int := 0

/-- How a section of the `vgetline` loop body is left. -/
private inductive VglOut where
  /-- fall through to the following section with character `c` -/
  | next (st : Vgl) (c : Int)
  /-- `continue` -/
  | cont (st : Vgl)
  /-- `goto vadone` -/
  | done (st : Vgl)
  /-- `goto def` with character `c` -/
  | def_ (st : Vgl) (c : Int)

/-- ex_vops2.c:739 `vbackup:` — back the input up to offset `cp` of
`genbuf` (always followed by `continue`). -/
private def vglBackup (st : Vgl) (cp : Nat) : ViM Vgl := do
  if cp == st.gcursor then
    beep
    return st
  endim
  /- *cp = 0 -/
  genbuf.modify (ctrunc · cp)
  let c ← cindent
  let cu ← curI
  let lim := cu + (← skipleftLB cu)
  vgotoCL (← qcolumn (some lim) (some (cstr (← genbuf.get))))
  if (← doomed.get) ≥ 0 then
    let c2 ← cindent
    doomed.modify (· + (c - c2))
  return { st with gcursor := cp }

/-- ex_vops2.c:703 `bakchar:` — `^H`: back up a character in the input.
`c` is the value of the C variable `c` at the jump (pushed back with
`ungetkey` when backspacing over the `readecho` prompt).  Result: the state
and whether the loop ends (`goto vadone`). -/
private def vglBakchar (st : Vgl) (c : Int) : ViM (Vgl × Bool) := do
  let og ← ogcursor.get
  let sk ← skipleft (← genbuf.get) og st.gcursor
  let cp : Int := (st.gcursor : Int) + sk
  if cp < (og : Int) then
    if (← splitw.get) != 0 then
      /- Backspacing over readecho prompt.  Pretend delete but don't beep. -/
      ungetkey c
      return (st, true)
    beep
    return (st, false)
  return (← vglBackup st cp.toNat, false)

/-- ex_vops2.c:664-796 — erase-kill type processing.  Only happens if we were
not reading from untyped input when we started.  Map users erase to ^H, kill
to -1 for switch. -/
private def vglErase (st : Vgl) (c0 : Int) : ViM VglOut := do
  let mut c := c0
  let t ← tty.get
  let erase : Int := (Termios.c_cc t VERASE).toNat
  let kill : Int := (Termios.c_cc t VKILL).toNat
  if c == erase then
    c := CTRL (chr 'h')
  else if c == kill then
    c := -1
  /- ^?  Interrupt drops you back to visual command mode with an unread
  interrupt still in the input buffer.
     ^\  Quit does the same as interrupt.  If you are a ex command rather
  than a vi command this will drop you back to command mode for sure. -/
  if c == (← ATTN.get) || c == QUIT then
    ungetkey c
    return .done st
  /- ^H  Backs up a character in the input.
     BUG: Can't back around line boundaries.  This is hard because stuff has
  already been saved for repeat. -/
  if c == CTRL (chr 'h') then
    let (st', fin) ← vglBakchar st c
    return if fin then .done st' else .cont st'
  /- ^W  Back up a white/non-white word. -/
  if c == CTRL (chr 'w') then
    wdkind.set 1
    let og ← ogcursor.get
    let g ← genbuf.get
    let mut cp := st.gcursor
    while cp > og && (← isspace (cgetI g (cp - 1))) do
      cp := cp - 1
    let which ← wordch g ((cp : Int) - 1)
    while cp > og && (← wordof which g ((cp : Int) - 1)) do
      cp := cp - 1
    return .cont (← vglBackup st cp)
  /- users kill  Kill input on this line, back to the autoindent. -/
  if c == -1 then
    return .cont (← vglBackup st (← ogcursor.get))
  /- \  Followed by erase or kill maps to just the erase or kill. -/
  if c == chr '\\' then
    let x ← destcol.get
    let y ← destline.get
    discard <| putchar (chr '\\')
    vcsync
    let c2 ← withHupVis (.ins st.gcursor st.commch) getkey  -- D-076
    let t2 ← tty.get
    if c2 == ((Termios.c_cc t2 VERASE).toNat : Int) || c2 == ((Termios.c_cc t2 VKILL).toNat : Int) then
      vgoto y x
      if (← doomed.get) ≥ 0 then
        doomed.modify (· + 1)
      return .def_ st c2
    ungetkey c2
    return .next { st with backsl := true } (chr '\\')
  /- ^Q  Super quote following character.  Only ^@ is verboten (trapped at a
  lower level) and \n forces a line split so doesn't really go in.
     ^V  Synonym for ^Q -/
  if c == CTRL (chr 'q') || c == CTRL (chr 'v') then
    let x ← destcol.get
    let y ← destline.get
    discard <| putchar (chr '^')
    vgoto y x
    let c2 ← withHupVis (.ins st.gcursor st.commch) getkey  -- D-076
    if c2 != NL then
      if (← doomed.get) ≥ 0 then
        doomed.modify (· + 1)
      return .def_ st c2
    return .next st c2
  return .next st c

/-- ex_vops2.c:798-861 — if we get a blank not in the echo area consider
splitting the window in the wrapmargin. -/
private def vglWrap (st : Vgl) (c0 : Int) : ViM VglOut := do
  let mut c := c0
  if c != NL && (← splitw.get) == 0 then
    if c == chr ' ' && (← gobblebl.get) != 0 then
      gobbled.set true
      return .cont st
    let wm ← value WRAPMARGIN
    if wm != 0 &&
        ((← outcol.get) ≥ (← OCOLUMNS.get) - wm || (st.backsl && (← outcol.get) == 0)) &&
        st.commch != chr 'r' then
      /- At end of word and hit wrapmargin.  Move the word to next line and
      keep going. -/
      wdkind.set 1
      let mut gcursor ← xgappend c st.gcursor
      if st.backsl then
        let k ← withHupVis (.ins gcursor st.commch) getkey  -- D-076
        gcursor ← xgappend k gcursor
      /- *gcursor = 0 -/
      genbuf.modify (ctrunc · gcursor)
      let og ← ogcursor.get
      let g ← genbuf.get
      /- Find end of previous word if we are past it. -/
      let mut cp := gcursor
      while cp > og && (← isspace (cgetI g (cp - 1))) do
        cp := cp - 1
      let ocols ← OCOLUMNS.get
      if (← outcol.get) + (if st.backsl then ocols else 0) - ((gcursor : Int) - (cp : Int))
          ≥ ocols - (← value WRAPMARGIN) then
        /- Find beginning of previous word. -/
        while cp > og && !(← isspace (cgetI g (cp - 1))) do
          cp := cp - 1
        if cp ≤ og then
          /- There is a single word that is too long to fit.  Just let it
          pass, but beep for each new letter to warn the luser.
          c = *--gcursor; *gcursor = 0;  (with `gcursor == genbuf` the
          reference reads and writes the byte in front of `genbuf`, a 0, and
          continues with `gcursor == genbuf - 1`; the port stays at
          `genbuf` — see the UB note of the final report) -/
          if gcursor == 0 then
            c := 0
          else
            gcursor := gcursor - 1
            c := schar (cget g gcursor)
          let gc := gcursor
          genbuf.modify (ctrunc · gc)
          beep
          return .next { st with gcursor := gcursor } c
        /- Save it for next line. -/
        macpush (cstrFrom g cp) false
        cp := cp - 1
      macpush (b!"\n") false
      /- Erase white space before the word. -/
      while cp > og && (← isspace (cgetI g (cp - 1))) do
        cp := cp - 1
      gobblebl.set 3
      return .cont (← vglBackup { st with gcursor := gcursor } cp)
  /- dontbreak: -/
  return .next st c

/-- ex_vops2.c:863-886 — word abbreviation mode.  `cstr[0] = c` keeps the low
byte of `c`; `cstr[1]` is uninitialised when `wordch(cstr)` is evaluated and
reads as NUL here (see the UB note of the final report). -/
private def vglAbbr (st : Vgl) (c : Int) : ViM VglOut := do
  let og ← ogcursor.get
  if (← anyabbrs.get) && st.gcursor > og then
    let cstr0 : ByteArray := ByteArray.empty.push (tochar c)
    let g ← genbuf.get
    let mut hit := !(← wordch cstr0 0)
    if hit then
      hit ← wordch g ((st.gcursor : Int) - 1)
    if hit then
      /- cstr[1] = 0 -/
      wdkind.set 1
      let sk ← skipleft g og st.gcursor
      let mut cp : Nat := ((st.gcursor : Int) + sk).toNat
      let wdtype ← wordch g ((cp : Int) - 1)
      while cp > og && (← wordof wdtype g ((cp : Int) - 1)) do
        cp := cp - 1
      /- *gcursor = 0 -/
      let gc := st.gcursor
      genbuf.modify (ctrunc · gc)
      let w := cstrFrom (ctrunc g gc) cp
      let tab ← abbrevs.get
      let mut abno : Nat := 0
      while (tab.getD abno {}).mapto.isSome do
        let e := tab.getD abno {}
        if !e.hadthis && eq (some w) e.cap then
          let k := abno
          abbrevs.modify fun a => a.modify k fun m => { m with hadthis := true }
          macpush (cstr cstr0) false
          macpush (e.mapto.getD ByteArray.empty) false
          return .cont (← vglBackup st cp)
        abno := abno + 1
  return .next st c

/-- ex_vops2.c:937 `btrp:` — `^D` (backtab), `^T` (software forward tab) and
`^D|QUOTE` (a backtab in a repeated command). -/
private def vglBtrp (st : Vgl) : ViM VglOut := do
  /- *gcursor = 0 -/
  let gc := st.gcursor
  genbuf.modify (ctrunc · gc)
  let g ← genbuf.get
  let cp ← vpastwh g 0
  let c ← whitecnt g
  if st.ch == CTRL (chr 't') then
    /- ^t just generates new indent replacing current white space rounded up
    to soft tab stop increment. -/
    if cp != st.gcursor then
      /- BUG: Don't hack ^T except right after initial white space. -/
      return .cont st
    let sw ← value SHIFTWIDTH
    -- `sw=0`: the original divides by 0 in `backtab`; since 1.0.4 a deliberate
    -- difference: the indent stays.
    let iw ← if sw == 0 then pure c else backtab (c + sw + 1)
    let ncp ← genindent iw
    ogcursor.set ncp
    return .cont (← vglBackup { st with iwhite := iw } ncp)
  /- ^D works only if we are at the (end of) the generated autoindent.  We
  count the ^D for repeat purposes. -/
  if c == st.iwhite && c != 0 then
    if cp == st.gcursor then
      let iw ← backtab c
      CDCNT.modify (· + 1)
      let ncp ← genindent iw
      ogcursor.set ncp
      return .cont (← vglBackup { st with iwhite := iw } ncp)
    else if cp + 1 == st.gcursor && (cget g cp == 94 || cget g cp == 48) then
      /- ^^D moves to margin, then back to current indent on next line.
         0^D moves to margin and then stays there. -/
      HADZERO.set (cget g cp == 48)
      ogcursor.set 0
      HADUP.set (cget g cp != 48)
      CDCNT.set 1
      endim
      back1
      discard <| vputchar (chr ' ')
      return .cont (← vglBackup st 0)
  /- if (vglobp && vglobp - iglobp >= 2 && (vglobp[-2] == '^' ||
     vglobp[-2] == '0') && gcursor == ogcursor + 1) goto bakchar; -/
  match (← vglobp.get) with
  | some p =>
    let far : Bool := match st.iglobp with
      | some ip => (p.pos : Int) - (ip.pos : Int) ≥ 2
      | none => true
    if far && (p.get (-2) == chr '^' || p.get (-2) == chr '0')
        && st.gcursor == (← ogcursor.get) + 1 then
      let (st', fin) ← vglBakchar st c
      return if fin then .done st' else .cont st'
  | none => pure ()
  return .cont st

/-- ex_vops2.c:1003 `def:` — echo the character and put it into `genbuf`
(always followed by `continue`). -/
private def vglDef (st : Vgl) (c : Int) : ViM Vgl := do
  if !st.backsl then
    discard <| putchar c
    flush
  if st.gcursor > (← LBSIZE.get) - 2 then
    error (some (b!"Line too long"))
  let gc ← xgappend (c &&& (← TRIM.get)) st.gcursor
  vcsync
  if (← value SHOWMATCH) != 0 && st.iglobp.isNone then
    if c == chr ')' || c == chr '}' then
      lsmatch gc
  return { st with gcursor := gc }

/-- ex_vops2.c:889-1017 — the final `switch (c)` of the loop body. -/
private def vglDispatch (st : Vgl) (c0 : Int) : ViM VglOut := do
  let mut c := c0
  if c == (← OVERBUF) then
    return (← vglBtrp st)
  /- ^M  Except in repeat maps to \n. -/
  if c == CR then
    if (← vglobp.get).isSome then
      return .def_ st c
    c := chr '\n'
    /- presto chango ... -/
  /- \n  Start new line. -/
  if c == NL then
    return .done { st with escaped := c }
  /- escape  End insert unless repeat and more to repeat. -/
  if c == ESCAPE then
    if (← lastvgk.get) != 0 then
      return .def_ st c
    return .done st
  /- ^D  Backtab.  ^T  Software forward tab.
     Unless in repeat where this means these were superquoted in. -/
  if c == CTRL (chr 'd') || c == CTRL (chr 't') then
    if (← vglobp.get).isSome then
      return .def_ st c
    return (← vglBtrp st)
  /- Possibly discard control inputs. -/
  if (← vglobp.get).isNone then
    if (← junk c) then
      beep
      return .cont st
  return .def_ st c

/-- ex_vops2.c:641-1018 — one iteration of the input loop of `vgetline`.
Result: the state and whether the loop ends (`goto vadone`). -/
private def vglIter (st0 : Vgl) : ViM (Vgl × Bool) := do
  let mut st := { st0 with backsl := false }
  if (← gobblebl.get) != 0 then
    gobblebl.modify (· - 1)
  if st.cnt != 0 then
    st := { st with cnt := st.cnt - 1 }
    if st.cnt == 0 then
      return (st, true)
  /- D-076: a hangup or termination signal while the key is read (and mapped)
  stores the line with the text typed so far, as Esc would. -/
  let (c, ch) ← withHupVis (.ins st.gcursor st.commch) do
    let mut c ← getkey
    if c != (← ATTN.get) then
      c := c &&& ((← QUOTE.get) ||| (← TRIM.get))
    let mut ch := c
    maphopcnt.set 0
    if (← vglobp.get).isNone && (← Peekkey.get) == 0 && st.commch != chr 'r' then
      repeat
        ch ← map c MapsTab.immacs
        if ch == c then
          break
        c := ch
        if (← value REMAP) == 0 then
          break
        maphopcnt.modify (· + 1)
        if (← maphopcnt.get) > 256 then
          error (some (b!"Infinite macro loop"))
    return (c, ch)
  st := { st with ch := ch }
  let mut out : VglOut := .next st c
  if st.iglobp.isNone then
    out ← vglErase st c
  match out with
  | .next s k => out ← vglWrap s k
  | _ => pure ()
  match out with
  | .next s k => out ← vglAbbr s k
  | _ => pure ()
  match out with
  | .next s k => out ← vglDispatch s k
  | _ => pure ()
  match out with
  | .cont s => return (s, false)
  | .done s => return (s, true)
  | .def_ s k => return (← vglDef s k, false)
  | .next s _ => return (s, false)

/-! ex_vops2.c:257 `vappend(ch, cnt, indent)` — Append.

This routine handles the top level append, doing work as each new line comes
in, and arranging repeatability.  It also handles append with repeat counts,
and calculation of autoindents for new lines. -/

/-- ex_vops2.c:365-549 — `vappend` from the text gathering loop to the final
cursor positioning (the part that runs with SIGWINCH blocked). -/
private def vappendMain (chArg : Int) (cnt0 indent0 i0 : Int) (gcursor0 : Nat)
    (repcnt0 : Int) (oldhold : Int) : ViM Unit := do
  let mut cnt := cnt0
  let mut indent := indent0
  let mut i := i0
  let mut gcursor := gcursor0
  let mut repcnt := repcnt0
  /- Text gathering loop.  New text goes into genbuf starting at gcursor.
  cursor preserves place in linebuf where text will eventually go. -/
  if (← lbAt (← curI)) == 0 || (← state.get) == CRTOPEN then
    hold.modify (· ||| HOLDROL)
  repeat
    let mut escape : Int := 0
    if chArg == chr 'r' && repcnt == 0 then
      escape := 0
    else
      let (g', esc) ← vgetline repcnt gcursor chArg
      gcursor := g'
      escape := esc
      /- After an append, stick information about the ^D's and ^^D's and
      0^D's in the repeated text buffer so repeated inserts of stuff indented
      with ^D as backtab's can work. -/
      if (← HADUP.get) then
        addc (chr '^')
      else if (← HADZERO.get) then
        addc (chr '0')
      while (← CDCNT.get) > 0 do
        addc (← OVERBUF)
        CDCNT.modify (· - 1)
      if (← gobbled.get) then
        addc (chr ' ')
      addtext (cstrFrom (← genbuf.get) (← ogcursor.get))
    repcnt := 0
    /- Smash the generated and preexisting indents together and generate one
    cleanly made out of tabs and spaces if we are using autoindent. -/
    if !(← vaifirst.get) && (← value AUTOINDENT) != 0 then
      i ← fixindent indent
      if !(← HADUP.get) then
        indent := i
      gcursor := strend (← genbuf.get)
    /- Limit the repetition count based on maximum possible line length; do
    output implied by further count (> 1) and cons up the new line in
    linebuf. -/
    cnt ← vmaxrep chArg cnt
    /- CP(gcursor + skipright(ogcursor, gcursor), cursor); -/
    let sk ← skipright (← genbuf.get) (← ogcursor.get) gcursor
    let tailoff : Nat := ((gcursor : Int) + sk).toNat
    let tail := cstrFrom (← linebuf.get) (← curI).toNat
    let gc0 := gcursor
    /- (`*gcursor` is the NUL stored by `vgetline` resp. found by `strend`) -/
    genbuf.modify fun g => cpTrunc (ctrunc g gc0) tailoff tail
    repeat
      /- CP(cursor, genbuf); -/
      let text := cstr (← genbuf.get)
      let cu ← curI
      linebuf.modify (cpTrunc · cu.toNat text)
      if cnt > 1 then
        let oh ← hold.get
        Outchar.set .vinschar
        hold.modify (· ||| HOLDQIK)
        discard <| ex_printf (b!"%s") #[.str text]
        hold.set oh
        Outchar.set .vputchar
      cursor.set (some (cu + (gcursor : Int)))
      cnt := cnt - 1
      if !(cnt > 0) then
        break
    endim
    vUA2.set (← curI)
    if escape != chr '\n' then
      /- CP(cursor, gcursor + skipright(ogcursor, gcursor)); -/
      let g ← genbuf.get
      let sk2 ← skipright g (← ogcursor.get) gcursor
      let rest := cstrFrom g ((gcursor : Int) + sk2).toNat
      let cu ← curI
      linebuf.modify (cpTrunc · cu.toNat rest)
    /- If doomed characters remain, clobber them, and reopen the line to get
    the display exact. -/
    if (← state.get) != HARDOPEN then
      setDEPTH (← vcline.get) 0
      let savedoomed ← doomed.get
      if (← doomed.get) > 0 then
        let cind ← cindent
        physdc cind (cind + (← doomed.get))
        doomed.set 0
      i ← vreopen (← LINE (← vcline.get)) (← lineDOT) (← vcline.get)
      if chArg == chr 'R' then
        doomed.set savedoomed
    /- All done unless we are continuing on to another line. -/
    if escape != chr '\n' then
      break
    /- Set up for the new line.  First save the current line, then construct
    a new first image for the continuation line consisting of any new
    autoindent plus the pushed ahead text. -/
    showmode 0
    killU
    addc (if (← gobblebl.get) != 0 then chr ' ' else chr '\n')
    vsave
    cnt := 1
    if (← value AUTOINDENT) != 0 then
      if (← value LISP) != 0 then
        indent ← lindent ((← dot.get) + 1)
      else if !(← HADUP.get) && (← vaifirst.get) then
        indent ← whitecnt (← linebuf.get)
      vaifirst.set false
      /- strcLIN(vpastwh(gcursor + 1)); -/
      let g ← genbuf.get
      let p ← vpastwh g (gcursor + 1)
      strcLIN (cstrFrom g p)
      gcursor ← genindent indent
      /- *gcursor = 0; -/
      let gc := gcursor
      genbuf.modify (ctrunc · gc)
      let lbs := cstr (← linebuf.get)
      if gcursor + lbs.size > (← LBSIZE.get) - 2 then
        gcursor := 0
      /- CP(gcursor, linebuf); -/
      let gc2 := gcursor
      genbuf.modify (cpTrunc · gc2 lbs)
    else
      /- CP(genbuf, gcursor + skipright(ogcursor, gcursor)); -/
      let g ← genbuf.get
      let sk3 ← skipright g (← ogcursor.get) gcursor
      genbuf.set (cstrFrom g ((gcursor : Int) + sk3).toNat)
      gcursor := 0
    /- If we started out as a single line operation and are now turning into
    a multi-line change, then we had better yank out dot before it changes so
    that undo will work correctly later. -/
    if (← FIXUNDO) && (← vundkind.get) == VCHNG then
      vremote 1 VRemoteFn.yank 0
      undap1.modify (· - 1)
    /- Now do the append of the new line in the buffer, and update the
    display.  If slowopen we don't do very much. -/
    vdoappend (cstr (← genbuf.get))
    vundkind.set VMANYINS
    vcline.modify (· + 1)
    if (← state.get) != VISUAL then
      vshow (← dot.get) none
    else
      i := i + (← LINE ((← vcline.get) - 1))
      vopen (← dot.get) i
      if (← value SLOWOPEN) != 0 then
        vscrap
      else
        vsync1 (← LINE (← vcline.get))
    strcLIN (cstrFrom (← genbuf.get) gcursor)
    /- *gcursor = 0; -/
    let gc3 := gcursor
    genbuf.modify (ctrunc · gc3)
    cursor.set (some 0)
    /- vgotoCL(qcolumn(cursor + skipleft(ogcursor, cursor), genbuf));
    `skipleft` is handed a `genbuf` pointer as line start and `cursor ==
    linebuf` as position: whatever it yields is negative (−1 or −n of
    `wskipleft`), so `qcolumn` gets a `lim` in front of `linebuf`. -/
    vgotoCL (← qcolumn (some (-1)) (some (cstr (← genbuf.get))))
    showmode chArg
  /- All done with insertion, position the cursor and sync the screen. -/
  showmode 0
  hold.set oldhold
  let cu ← curI
  if cu > 0 then
    cursor.set (some (cu + (← skipleftLB cu)))
  if (← state.get) != HARDOPEN then
    vsyncCL
  else if (← curI) > 0 then
    back1
  doomed.set 0
  wcursor.set (← cursor.get)
  vmove 0

forward_impl vappend := fun chArg cnt indent => do
  let mut i : Int := 0
  let mut gcursor : Nat := 0
  let oldhold ← hold.get
  /- Before a move in hardopen when the line is dirty or we are in the middle
  of the printed representation, we retype the line to the left of the cursor
  so the insert looks clean. -/
  let mut retype := chArg != chr 'o' && (← state.get) == HARDOPEN
  if retype then
    if !(← rubble.get) then
      retype := !(← ateopr)
  if retype then
    rubble.set true
    let gc ← curI
    let saved ← lbAt gc
    i := schar saved
    lbPoke gc 32
    wcursor.set (← cursor.get)
    vmove 0
    lbPoke gc saved
  vaifirst.set (indent == 0)
  showmode chArg
  /- Handle replace character by (eventually) limiting the number of input
  characters allowed in the vgetline routine. -/
  let repcnt : Int := if chArg == chr 'r' then 2 else 0
  /- If an autoindent is specified, then generate a mixture of blanks to tabs
  to implement it and place the cursor after the indent.  Text read by the
  vgetline routine will be placed in genbuf, so the indent is generated
  there. -/
  if (← value AUTOINDENT) != 0 && indent != 0 then
    gcursor ← genindent indent
    let gc := gcursor
    genbuf.modify (ctrunc · gc)
    /- vgotoCL(qcolumn(cursor + skipright(cursor, linebuf), genbuf));
    the macro arguments are (l = cursor, p = linebuf) in the reference. -/
    let cu ← curI
    let n : Int ← if cu ≤ 0 then skipright (← linebuf.get) 0 0 else pure 1
    vgotoCL (← qcolumn (some (cu + n)) (some (cstr (← genbuf.get))))
  else
    gcursor := 0
    genbuf.set ByteArray.empty
    if chArg == chr 'o' then
      vfixcurs
  /- Prepare for undo.  Pointers delimit inserted portion of line. -/
  vUA1.set (← curI)
  vUA2.set (← curI)
  /- If we are not in a repeated command and a ^@ comes in then this means
  the previous inserted text.  If there is none or it was too long to be
  saved, then beep() and also arrange to undo any damage done so far (e.g. if
  we are a change.) -/
  let mut reins : Bool := match (← vglobp.get) with
    | some p => p.peek == 0
    | none => false
  if !reins then
    -- D-076: the first wait for typed text
    reins ← withHupVis (.ins gcursor chArg) peekbr
  if reins then
    let ins ← INS.get
    if (ins.getD 0 0 &&& ((← QUOTE.get) ||| (← TRIM.get))) == (← OVERBUF) then
      beep
      if (← splitw.get) == 0 then
        ungetkey (chr 'u')
      doomed.set 0
      hold.set oldhold
      showmode 0
      return
    /- Unread input from INS.  An escape will be generated at end of string.
    Hold off n^^2 type update on dumb terminals. -/
    vglobp.set (some (CellPtr.ofCells ins))
    hold.modify (· ||| HOLDQIK)
  else if (← vglobp.get).isNone then
    /- Not a repeated command, get a new inserted text for repeat. -/
    INS.modify (·.set! 0 0)
  /- For wrapmargin to hack away second space after a '.' when the first
  space caused a line break we keep track that this happened in gobblebl,
  which says to gobble up a blank silently. -/
  gobblebl.set 0
  let _ ← (Sys.sigmask 0 Sys.SIGWINCH : IO Int32)
  try
    vappendMain chArg cnt indent i gcursor repcnt oldhold
  catch e =>
    let _ ← (Sys.sigmask 1 Sys.SIGWINCH : IO Int32)
    throw e
  let _ ← (Sys.sigmask 1 Sys.SIGWINCH : IO Int32)
  /- a SIGWINCH that was held back is delivered by the kernel at this point:
  run its handler (`onwinch`) here, as the reference does; D-076: a hangup or
  termination signal taken here stores `linebuf`, which now holds the typed text -/
  withHupVis .cmd pollsig

/-! ex_vops2.c:561 `back1()` — subroutine for vgetline to back up a single
character position, backwards around end of lines (vgoto can't hack columns
which are less than 0 in general). -/
forward_impl back1 := do
  vgoto ((← destline.get) - 1) ((← WCOLS.get) + (← destcol.get) - 1)

/-! ex_vops2.c:607 `vgetline(cnt, gcursor, aescaped, commch)` — get a line
into genbuf after gcursor.  Cnt limits the number of input characters
accepted and is used for handling the replace single character command.
Aescaped is the location where we stick a termination indicator (whether we
ended with an ESCAPE or a newline/return.

We do erase-kill type processing here and also are careful about the way we
do this so that it is repeatable.  (I.e. so that your kill doesn't happen,
when you repeat an insert if it was escaped with \ the first time you did it.
commch is the command character involved, including the prompt for
readline. -/
forward_impl vgetline := fun cnt gcursor commch => do
  let OO ← Outchar.get
  /- Clear the output state and counters for autoindent backwards motion
  (counts of ^D, etc.)  Remember how much white space at beginning of line so
  as not to allow backspace over autoindent. -/
  ogcursor.set gcursor
  flusho
  CDCNT.set 0
  HADUP.set false
  HADZERO.set false
  gobbled.set false
  let iwhite ← whitecnt (← genbuf.get)
  let iglobp ← vglobp.get
  /- Carefully avoid using vinschar in the echo area. -/
  if (← splitw.get) != 0 then
    Outchar.set .vputchar
  else
    Outchar.set .vinschar
    vprepins
  let mut st : Vgl := { cnt := cnt, gcursor := gcursor, commch := commch, iwhite := iwhite,
                        iglobp := iglobp }
  repeat
    let (s, fin) ← vglIter st
    st := s
    if fin then
      break
  /- vadone: -/
  let gc := st.gcursor
  genbuf.modify (ctrunc · gc)
  if (← Outchar.get) != OutcharTag.termchar then
    Outchar.set OO
  endim
  return (st.gcursor, st.escaped)

/-- ex_vops2.c:1027 `vsplitpt` — the line `vdoappend` hands to `vgetsplit`
(the C string at the pointer; `none` = null). -/
initialize vsplitpt : Cell (Option ByteArray) ← Cell.new none

/-! ex_vops2.c:1034 `vdoappend(lp)` — append the line in buffer at lp to the
buffer after dot. -/
forward_impl vdoappend := fun lp => do
  let oing ← inglobal.get
  vsplitpt.set (some lp)
  inglobal.set 1
  discard <| append AppendFn.vgetsplit (← dot.get)
  inglobal.set oing

/-! ex_vops2.c:1048 `vgetsplit()` — subroutine for vdoappend to pass to
append. -/
forward_impl vgetsplit := do
  match (← vsplitpt.get) with
  | none => return EOF
  | some s =>
    strcLIN s
    vsplitpt.set none
    return 0

/-! ex_vops2.c:1064 `vmaxrep(ch, cnt)` — Vmaxrep determines the maximum
repetitition factor allowed that will yield total line length less than
LBSIZE characters and also does hacks for the R command.

In a multibyte locale the `R` branch steps `g` characters from `cursor`
without looking for the end of the line (ex_vops2.c:1081): replacing more
characters than the line has left makes `cp` pass the NUL, and
`CP(cursor, cp)` then copies whatever the buffer holds behind it.  The port
does the same on the raw memory image `linebuf.mem` (stale bytes of older
lines; DISP.INS.SHOWMODE.U80). -/
forward_impl vmaxrep := fun chArg cnt0 => do
  let mut cnt := cnt0
  let lbsize : Int := (← LBSIZE.get)
  if cnt > lbsize - 2 then
    cnt := lbsize - 2
  let g ← genbuf.get
  let replen : Int := cstrlenFrom g 0
  if chArg == chr 'R' then
    let cu := (← curI).toNat
    let lb ← linebuf.get
    let mut len : Int := cstrlenFrom lb cu
    if replen < len then
      len := replen
    if (← mb_cur_max.get) > 1 then
      let mut gp : Nat := 0
      let mut gn : Int := 0
      while cget g gp != 0 do
        gp := (gp + (← wskipright g 0 gp)).toNat
        gn := gn + 1
      /- `cp` may pass the terminator: the bytes behind it are whatever older
      lines left in the buffer (`linebuf.mem`). -/
      let mem ← linebuf.mem
      let mut cp : Nat := cu
      let mut c : Int := 0
      while c < gn do
        cp := (cp + (← wskipright mem cu cp)).toNat
        c := c + 1
      /- CP(cursor, cp); -/
      linebuf.set (cpTrunc lb cu (cstrFrom mem cp))
    else
      /- CP(cursor, cursor + len); -/
      linebuf.set (cpTrunc lb cu (cstrFrom lb (cu + len.toNat)))
    vUD2.modify (· + len)
  let len : Int := cstrlenFrom (← linebuf.get) 0
  if len + cnt * replen ≤ lbsize - 2 then
    return cnt
  cnt := Int.tdiv (lbsize - 2 - len) replen
  if cnt == 0 then
    vsave
    error (some (b!"Line too long"))
  return cnt

end Vi
