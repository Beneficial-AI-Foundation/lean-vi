/-
Port of `ex_set.c` (reference: `oracle/resolved/ex_set.c`).

The `set` command and the printing of option values.

Representation notes
* `struct option *op` is the index of the entry in the `options` table of
  `Vi.G.Ex`; `op->ovalue = v` goes through `setvalue` (C `short` store).
* `optname` (the file-level scratch buffer for the option word and for a
  string value) is kept as a cell holding the C string; the words are
  collected in locals and stored where the reference terminates them
  (`*cp = 0`).
-/
import CODE.Vi.Basic
import CODE.Vi.Sys
import CODE.Vi.CStr
import CODE.Vi.G
import CODE.Vi.H.Printf
import CODE.Vi.H.ExSubr
import CODE.Vi.H.ExAddr
import CODE.Vi.H.ExCmds2
import CODE.Vi.H.ExCmdsub
import CODE.Vi.H.ExGet
import CODE.Vi.H.ExPut
import CODE.Vi.H.ExSet
import CODE.Vi.H.ExTty
import CODE.Vi.H.ExV

namespace Vi

/-- Character constant as a C `int`. -/
@[inline] private def ch (c : Char) : Int := c.toNat

/-- The byte a C `int` leaves when stored into a `char`. -/
@[inline] private def tochar (c : Int) : UInt8 := (c % 256).toNat.toUInt8

/-- ex_set.c:89 `optname` — the option word / string value being parsed.
Capacity `ONMSZ`. -/
initialize optname : Cell ByteArray ← Cell.new ByteArray.empty

/-- ex_set.c:236 `setend` — does the current option word end here.
(`is_white(peekchar()) || endcmd(peekchar())`: `endcmd`, which sets
`endline`, is only called when the character is not white.) -/
forward_impl setend := do
  if (← is_white (← peekchar)) then
    return true
  endcmd (← peekchar)

/-- ex_set.c:290 `propt` — print one option. -/
forward_impl propt := fun op => do
  let o := (← options.get).getD op default
  let name := o.oname
  if o.otype == ONOFF then
    discard <| ex_printf b!"%s%s"
      #[.str (if o.ovalue != 0 then ByteArray.empty else b!"no"), .str name]
  else if o.otype == NUMERIC then
    discard <| ex_printf b!"%s=%d" #[.str name, .int o.ovalue]
  else if o.otype == STRING || o.otype == OTERM then
    let v : FmtArg ← match o.osvalue with
      | some _ => do pure (FmtArg.str (← svalue op))
      | none => pure FmtArg.null
    discard <| ex_printf b!"%s=%s" #[.str name, v]

/-- ex_set.c:243 `prall` — print all options in three columns. -/
forward_impl prall := do
  let incr := (NOPTS + 2) / 3
  let mut rows := incr
  let mut op : Nat := 0
  while rows != 0 do
    propt op
    tab 24
    propt (op + incr)
    if op + 2 * incr < NOPTS then
      tab 56
      propt (op + 2 * incr)
    putNFL
    rows := rows - 1
    op := op + 1

/-- ex_set.c:262 `propts` — print the options that differ from their
defaults (except `ttytype`). -/
forward_impl propts := do
  for op in [0:NOPTS] do
    if op == TTYTYPE then
      continue
    let o := (← options.get).getD op default
    if o.otype == ONOFF || o.otype == NUMERIC then
      if o.ovalue == o.odefault then
        continue
    else if o.otype == STRING then
      if o.odefault == 0 then
        continue
    propt op
    discard <| putchar (ch ' ')
  noonl
  flush

/-- One round of the `do … while (!skipend())` loop of `set` (ex_set.c:103).
Result `true`: the round ended at the label `setnext` (the caller does the
`flush()`); `false`: it ended with `continue` (the `dontset` path of the
`w300`/`w1200`/`w9600` forms), which skips the `flush()`.

* The word loop `do { if (cp < &optname[ONMSZ - 2]) *cp++ = getchar(); }
  while (isalnum(peekchar()));` does not consume input once `optname` is
  full: an option word of `ONMSZ - 2` or more alphanumeric characters makes
  the reference spin until it is interrupted.  The port spins likewise, with
  a signal poll point in the loop so that the interrupt gets through.
* UB-SET-1: a string value of exactly `ONMSZ` characters passes the length
  check; its terminating NUL is then stored one byte behind `optname` and,
  by `CP(op->osvalue, optname)`, one byte behind the option's buffer (in the
  frozen binary: the low byte of `lastsc`, and the first byte of the next of
  `direct`, `paragraphs`, `sections`, `shell`, `tags`, `ttylongname`).  The
  port models the second store (`setsvalue`: the next buffer reads as empty,
  and the full buffer reads on into it, `svalue`); the `lastsc` byte is not
  modelled. -/
private def set1 : ViM Bool := do
  let mut name : ByteArray := ByteArray.empty
  repeat
    if name.size < ONMSZ - 2 then
      let c ← getchar
      name := name.push (tochar c)
    else
      pollsig
    if !(← isalnum (← peekchar)) then
      break
  name := cstr name
  optname.set name
  let mut cp := name
  if eq (some b!"all") (some cp) then
    if (← inopen.get) != 0 then
      pofix
    prall
    return true
  let mut no := false
  if cget cp 0 == 0x6e && cget cp 1 == 0x6f then
    cp := cp.extract 2 cp.size
    no := true
  -- Implement w300, w1200, and w9600 specially
  let mut dontset := false
  if eq (some cp) (some b!"w300") then
    if (← ospeed.get) ≥ B1200 then
      dontset := true
    else
      cp := b!"window"
  else if eq (some cp) (some b!"w1200") then
    if (← ospeed.get) < B1200 || (← ospeed.get) ≥ B2400 then
      dontset := true
    else
      cp := b!"window"
  else if eq (some cp) (some b!"w9600") then
    if (← ospeed.get) < B2400 then
      dontset := true
    else
      cp := b!"window"
  if dontset then
    discard getchar  -- =
    discard getnum  -- value
    return false
  let opts ← options.get
  let mut op : Nat := NOPTS
  for i in [0:NOPTS] do
    let o := opts.getD i default
    if eq (some o.oname) (some cp) || (o.oabbrev.isSome && eq o.oabbrev (some cp)) then
      op := i
      break
  if op ≥ NOPTS then
    serror b!"%s: No such option@- 'set all' gives all option values" #[.str cp]
  let o := opts.getD op default
  let c ← skipwh
  let mut printone := false
  if (← peekchar) == ch '?' then
    ignchar
    printone := true
  else
    if o.otype == ONOFF then
      setvalue op (if no then 0 else 1)
      if op == PROMPT then
        oprompt.set (if no then 0 else 1)
      return true
    if no then
      serror b!"Option %s is not a toggle" #[.str o.oname]
    if c != 0 then
      printone := true
    else
      if (← setend) then
        printone := true
  if printone then
    propt op
    noonl
    return true
  if (← getchar) != ch '=' then
    serror b!"Missing =@in assignment to option %s" #[.str o.oname]
  if o.otype == NUMERIC then
    if !isdigit (← peekchar) then
      error b!"Digits required@after ="
    setvalue op (← getnum)
    if (← value TABSTOP) ≤ 0 then
      setvalue TABSTOP TABS
    if (← value HARDTABS) ≤ 0 then
      setvalue HARDTABS TABS
    if op == WINDOW then
      if (← value WINDOW) ≥ (← TLINES.get) then
        setvalue WINDOW ((← TLINES.get) - 1)
      vsetsiz (← value WINDOW)
  else if o.otype == STRING || o.otype == OTERM then
    let mut v : ByteArray := ByteArray.empty
    repeat
      if (← setend) then
        break
      if v.size ≥ ONMSZ then
        error b!"String too long@in option assignment"
      -- adb change:  allow whitepace in strings
      let mut b := tochar (← getchar)
      if b == 0x5c then
        if (← peekchar) != EOF then
          b := tochar (← getchar)
      v := v.push b
    v := cstr v
    optname.set v
    if o.otype == OTERM then
      -- At first glance it seems like we shouldn't care if the terminal type
      -- is changed inside visual mode, as long as we assume the screen is a
      -- mess and redraw it.  However, it's a much harder problem than that.
      -- (See the reference for the full story.)
      if (← inopen.get) != 0 then
        error b!"Can't change type of terminal from within open/visual"
      setterm v
    else
      setsvalue op v
      options.modify fun os => os.modify op fun e => { e with odefault := 1 }
  return true

/-- ex_set.c:92 `set` — the set command. -/
forward_impl set := do
  setnoaddr
  if (← skipend) then
    if (← peekchar) != EOF then
      ignchar
    propts
    return
  repeat
    if (← set1) then
      flush
    if (← skipend) then
      break
  eol

end Vi
