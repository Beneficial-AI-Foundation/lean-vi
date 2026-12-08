/-
Port of `ex_get.c` (reference: `oracle/resolved/ex_get.c`) — input routines
for command mode.  Since we translate the end of reads into the implied ^D's
we have different flavors of routines which do/don't return such.

Representation notes
* `lastc` (ex_get.c:91) is in `Vi.G.Ex`.
* `in_line` (function-static of `getach`) is the cell `in_line`; `input` is
  an `Option CPtr` snapshot of it (`Vi.G.Ex`): a NUL byte inside a
  non-terminal read ends the string exactly like in C.
* `globp` is an `Option CPtr`.

Signals (PORTING.md §5): every `read(0, …)` is followed by the poll point.
The reference installs all handlers except `SIGALRM`'s with `SA_RESTART`, so
a read interrupted by a handler that returns is restarted by the kernel; the
port's reads return `EINTR` instead, and `getach` issues the read again after
`pollsig` (handlers that unwind — `onintr`, `onhup`, `onsusp` in command mode
— never return from `pollsig`).  No alarm is ever pending while `getach`
reads (`ex_vget.c` arms it around its own read only).
-/
import CODE.Vi.Basic
import CODE.Vi.Sys
import CODE.Vi.CStr
import CODE.Vi.G
import CODE.Vi.H.Printf
import CODE.Vi.H.ExSubr
import CODE.Vi.H.ExCmds2
import CODE.Vi.H.ExPut
import CODE.Vi.H.ExTemp
import CODE.Vi.H.ExVops3
import CODE.Vi.H.ExGet

namespace Vi

/-- C conversion `int` → `char` → byte: the low 8 bits. -/
private def lowByte (c : Int) : UInt8 := (c % 256).toNat.toUInt8

/-- ex_get.c:90 `junkbs` — "^H discarded" was reported already. -/
initialize junkbs : Cell Bool ← Cell.new false

/-- ex_get.c:94 `ignchar()`. -/
forward_impl ignchar := do
  discard <| getchar

/-- ex_get.c:103 `in_line` (function-static of `getach`, `char[BUFSIZ]`) —
the current input line: the bytes of the last read as a C string. -/
initialize in_line : Cell ByteArray ← Cell.new ByteArray.empty

/-- `read(0, in_line, n)` followed by the poll point; a read that was
interrupted before any data arrived is restarted (see the module comment).
Result: the C return value (−1 for an error) and the bytes read. -/
private partial def readInput (n : Nat) : ViM (Int × ByteArray) := do
  let (rc, data) ← Sys.read 0 n.toUSize
  pollsig
  if rc == -Sys.EINTR then
    readInput n
  else if rc < 0 then
    -- ex_get.c:130/148 read(0, ...) failing stores errno (EISDIR when the input
    -- is a directory: `:so dir`; fix29)
    errno.set (-rc).toInt
    return (-1, ByteArray.empty)
  else
    return (rc.toInt, data)

/-- ex_get.c:117 — the part of `getach` from the label `top:` on. -/
private partial def getachTop : ViM Int := do
  if let some p ← input.get then
    -- if ((c = *input++&0377)) {
    let c0 : Int := (p.peek).toNat
    input.set (some p.next)
    if c0 != 0 then
      if (← verbose.get) && !(← intty.get) then
        -- a failing write(2) stores its errno (ex_get.c:121): with fd 2
        -- closed at start-up the temp file is fd 2, EFBIG under a size
        -- limit (fix29c)
        let rc ← Sys.write 2 p.buf p.pos.toUSize 1
        if rc < 0 then
          errno.set (-rc).toInt
      let c := c0 &&& (← TRIM.get)
      if c != 0 then
        lastc.set c
        return c
      return ← getachTop
    input.set none
  flush
  if ← intty.get then
    let (rc, data) ← readInput (BUFSIZ - 4)
    if rc < 0 then
      lastc.set EOF
      return EOF
    let mut buf := data
    if buf.size == 0 || cget buf (buf.size - 1) != 10 then
      buf := buf.push (lowByte (CTRL 100))
    if cget buf (buf.size - 1) == 10 then
      noteinp
    -- in_line[c] = 0; for (c--; c >= 0; c--) if (in_line[c] == 0) in_line[c] = '\200';
    let mut i := 0
    while i < buf.size do
      if buf[i]! == 0 then
        buf := buf.set! i 0o200
      i := i + 1
    in_line.set buf
    input.set (some (CPtr.ofStr buf))
    getachTop
  else
    let (rc, data) ← readInput (BUFSIZ - 1)
    if rc ≤ 0 then
      lastc.set EOF
      return EOF
    in_line.set data
    input.set (some (CPtr.ofStr data))
    getachTop

/-- ex_get.c:100 `getach()`. -/
forward_impl getach := do
  let c ← peekc.get
  if c != 0 then
    peekc.set 0
    return c
  if let some g ← globp.get then
    if g.peek != 0 then
      globp.set (some g.next)
      return (g.peek.toNat : Int)
    globp.set none
    lastc.set EOF
    return EOF
  getachTop

/-- ex_get.c:157 — the `do … while` loop of `getchar`. -/
private partial def getcharLoop : ViM Int := do
  let c ← getcd
  if (← globp.get).isNone && c == CTRL 100 then
    getcharLoop
  else
    return c

/-- ex_get.c:157 `getchar()`. -/
forward_impl getchar := getcharLoop

/-- ex_get.c:168 `checkjunk(c)`. -/
forward_impl checkjunk := fun c => do
  if !(← junkbs.get) && c == 8 then
    -- a failing write(2) stores its errno (ex_get.c:172; fix29c)
    let rc ← Sys.write 2 (← cntrlhm.get) 0 13
    if rc < 0 then
      errno.set (-rc).toInt
    junkbs.set true

/-- ex_get.c:178 — `getcd` (the label `again:` is the recursion). -/
private partial def getcdLoop : ViM Int := do
  let mut c ← getach
  if c == EOF then
    return c
  c := c &&& (← TRIM.get)
  if (← inopen.get) == 0 then
    if (← globp.get).isNone && c == CTRL 100 then
      setlastchar 10
    else if ← junk c then
      checkjunk c
      return ← getcdLoop
  return c

/-- ex_get.c:178 `getcd()`. -/
forward_impl getcd := getcdLoop

/-- ex_get.c:199 `peekchar()`. -/
forward_impl peekchar := do
  if (← peekc.get) == 0 then
    peekc.set (← getchar)
  peekc.get

/-- ex_get.c:208 `peekcd()`. -/
forward_impl peekcd := do
  if (← peekc.get) == 0 then
    peekc.set (← getcd)
  peekc.get

/-- ex_get.c:223 `smunch(col, ocp)` — crunch the indent.  Hard thing here is
that in command mode some of the indent is only implicit, so we must seed the
column counter.  This should really be done differently so as to use the
whitecnt routine and also to hack indenting for LISP.
(`CP(ocp, cp)` is the second component of the result.) -/
forward_impl smunch := fun col0 ocp => do
  let mut col := col0
  let mut cp : Nat := 0
  repeat
    let ch := cget ocp cp
    if ch == 32 then
      col := col + 1
      cp := cp + 1
    else if ch == 9 then
      col := col + (← value TABSTOP) - col.tmod (← value TABSTOP)
      cp := cp + 1
    else
      break
  return (col, cstrFrom ocp cp)

/-- ex_get.c:250 `lastin` — indent of the last input line (`short`). -/
initialize lastin : Cell Int ← Cell.new 0

/-- ex_get.c:253 `gettty()` — input routine for insert/append/change in
command mode.  Most work here is in handling autoindent.

`isatty(0) == -1` (ex_get.c:276) can never hold (`isatty` returns 0 or 1),
so that early return is dead in the reference too; the call is kept.
The typed characters are stored into `genbuf` one by one as in C (the buffer
is cut at the terminator only once the line is complete). -/
forward_impl gettty := do
  let mut c : Int := 0
  let mut cp : Nat := 0  -- offset into genbuf
  let mut hadup := false
  let offset : Int := if (← Pline.get) == .numbline then 8 else 0
  if (← intty.get) && (← inglobal.get) == 0 then
    if offset != 0 then
      holdcm.set true
      discard <| ex_printf (b!"  %4d  ") #[.int ((← lineDOT) + 1)]
      flush
      holdcm.set false
    if ((← value AUTOINDENT) ^^^ (if (← aiflag.get) then (1 : Int) else 0)) != 0 then
      holdcm.set true
      if (← value LISP) != 0 then
        lastin.set (cshort (← lindent ((← dot.get) + 1)))
      tab ((← lastin.get) + offset)
      repeat
        c ← getcd
        if c != CTRL 100 then
          break
        if (← lastin.get) == 0 then
          let istty : Int := if (← c_isatty 0) then 1 else 0
          if istty == -1 then
            holdcm.set false
            return EOF
        lastin.set (cshort (← backtab (← lastin.get)))
        tab ((← lastin.get) + offset)
      if c == 94 || c == 48 then
        -- case '^': case '0':
        let ch ← getcd
        if ch == CTRL 100 then
          if c == 48 then
            lastin.set 0
          if !(← OS.get) then
            let quote ← QUOTE.get
            discard <| putchar ((8 : Int) ||| quote)
            discard <| putchar ((32 : Int) ||| quote)
            discard <| putchar ((8 : Int) ||| quote)
          tab offset
          hadup := true
          c ← getchar
        else
          ungetchar ch
      else if c == 46 then
        -- case '.':
        if (← peekchar) == 10 then
          ignchar
          noteinp
          holdcm.set false
          return EOF
      else if c == 10 then
        -- case '\n':
        hadup := true
    flush
    holdcm.set false
  if c == 0 then
    c ← getchar
  while c != EOF && c != 10 do
    if (cp : Int) > ((← LBSIZE.get) : Int) - 2 then
      error (some (b!"Input line too long"))
    let b := lowByte c
    let at_ := cp
    genbuf.modify fun g => cset g at_ b
    cp := cp + 1
    c ← getchar
  if c == EOF then
    if (← inglobal.get) != 0 then
      ungetchar EOF
    return EOF
  -- *cp = 0;
  let len := cp
  genbuf.modify fun g => ctrunc g len
  -- cp = linebuf;
  let mut lb := ByteArray.empty
  if ((← value AUTOINDENT) ^^^ (if (← aiflag.get) then (1 : Int) else 0)) != 0 && !hadup &&
      (← intty.get) && (← inglobal.get) == 0 then
    let (col, rest) ← smunch (← lastin.get) (← genbuf.get)
    genbuf.set rest
    lastin.set (cshort col)
    c ← lastin.get
    while c ≥ (← value TABSTOP) do
      lb := lb.push 9
      c := c - (← value TABSTOP)
    while c > 0 do
      lb := lb.push 32
      c := c - 1
  -- lcpy(cp, genbuf, LBSIZE - (cp - linebuf));
  let line := lb ++ lcpy (← genbuf.get) ((← LBSIZE.get) - lb.size)
  linebuf.set line
  if cget line 0 == 46 && cget line 1 == 0 then
    return EOF
  return 0

/-- ex_get.c:349 `setin(addr)` (`smunch` strips the indent of `linebuf` in
place). -/
forward_impl setin := fun addr => do
  if addr == (← zero.get) then
    lastin.set 0
  else
    getline ((← fendcore.get).get! addr)
    let (col, rest) ← smunch 0 (← linebuf.get)
    linebuf.set rest
    lastin.set (cshort col)

end Vi
