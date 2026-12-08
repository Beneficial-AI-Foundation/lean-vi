/-
Port of `ex_vops3.c` (reference: `oracle/resolved/ex_vops3.c`).

Routines to handle structure.  Operations supported are `( ) { } [ ]`:

|       | LISP          | TEXT       |
| ---   | ---           | ---        |
| `( )` | s-exprs       | sentences  |
| `{ }` | list at same  | paragraphs |
| `[ ]` | defuns        | sections   |

plus the `~` command (`vswitch`) and the multibyte helpers `wskipleft`,
`wskipright`, `wsamechar` that `Vi.H.ExSubr` assigns to this file.

Representation notes
* `wcursor`/`cursor` are `Option Int` offsets into `linebuf`.  Where the
  reference dereferences or does arithmetic on them without a null check the
  port reads `none` as offset 0 (`wcI`); pointer *comparisons* with `linebuf`
  (`wcursor == linebuf`) compare the cell with `some 0`.
* A read through a pointer that stands one byte before `linebuf`
  (`wcursor == linebuf - 1`, possible on entry to `lnext` from `word`,
  ex_voper.c) yields 0: in the frozen build `linebuf` is a block of
  mapmalloc.c, whose header word directly in front of the data is the pool
  pointer (`p[1].pool = o`, mapmalloc.c:302) — the most significant byte of a
  user-space address on x86-64, i.e. 0 (`lbAt`).
* `linebuf[0] = 0` (ex_vops3.c:163, 369) empties the `ByteArray`: the
  reference never looks behind that NUL before the buffer is reloaded.
* `wdot`, `llimit` are line-table indices; `wdot` is `Option Nat`
  (`NOLINE`), read as index 0 where the reference would use the null pointer
  in arithmetic.
* `lf` is the operator tag `Option VOp` (`none` = null pointer).
* `smalloc(LBSIZE)` save areas are ordinary `ByteArray` values.
-/
import CODE.Vi.Basic
import CODE.Vi.Sys
import CODE.Vi.CStr
import CODE.Vi.G
import CODE.Vi.H.ExCmds2
import CODE.Vi.H.ExPut
import CODE.Vi.H.ExSubr
import CODE.Vi.H.ExTemp
import CODE.Vi.H.ExVget
import CODE.Vi.H.ExVoper
import CODE.Vi.H.ExVops
import CODE.Vi.H.ExVops3
import CODE.Vi.H.ExVput
import CODE.Vi.H.Printf

namespace Vi

/-- C `int` arithmetic result reduced to 32 bits two's complement (signed
overflow wraps in the frozen build). -/
private def wrap32 (v : Int) : Int :=
  let m := v % 4294967296
  if m ≥ 2147483648 then m - 4294967296 else m

/-- Character constant as a C `int`. -/
@[inline] private def chr (c : Char) : Int := c.toNat

/-- A byte read through a C `char *` (signed `char` on the frozen platform)
converted to `int`. -/
@[inline] private def schar (b : UInt8) : Int :=
  if b ≥ 128 then (b.toNat : Int) - 256 else (b.toNat : Int)

/-- The byte a C `int` leaves when stored into a `char`. -/
@[inline] private def tochar (c : Int) : UInt8 := (c % 256).toNat.toUInt8

/-- `linebuf[off]` for a possibly negative offset: the byte in front of the
buffer reads as 0 (see the module comment). -/
private def lbAt (off : Int) : ViM UInt8 := do
  if off < 0 then
    return 0
  return cget (← linebuf.get) off.toNat

/-- `wcursor` as an offset (null pointer read as 0). -/
@[inline] private def wcI : ViM Int := do
  return (← wcursor.get).getD 0

/-- `linebuf[0]`. -/
@[inline] private def lb0 : ViM UInt8 := do
  return cget (← linebuf.get) 0

/-- `skipleft(linebuf, p)` for an `Int` offset `p`.  For `p < 0` the macro
reads `p[0]` in front of the buffer (0, see the module comment) and `p > l`
is false: −1. -/
private def skipleftLB (p : Int) : ViM Int := do
  if p < 0 then
    return -1
  skipleft (← linebuf.get) 0 p.toNat

/-- `skipright(linebuf, p)` for an `Int` offset `p` (`p >= l` is false for
`p < 0`: 1). -/
private def skiprightLB (p : Int) : ViM Int := do
  if p < 0 then
    return 1
  skipright (← linebuf.get) 0 p.toNat

/-- `strcpy(buf + off, s)` on a C string buffer: the string that `buf` holds
afterwards (its first `off` bytes followed by `s`). -/
private def cpTrunc (buf : ByteArray) (off : Nat) (s : ByteArray) : ByteArray := Id.run do
  let mut b := buf.extract 0 off
  while b.size < off do
    b := b.push 0
  return b ++ s

/-- `getline(*addr)` for a line-table index. -/
private def getlineAt (addr : Nat) : ViM Unit := do
  getline ((← fendcore.get).getD addr 0)

/-- ex_vops3.c:102 `llimit` — the line the structure scans must not pass
(line-table index; a null pointer in C until first set). -/
initialize llimit : Cell Nat ← Cell.new 0

/-- ex_vops3.c:103 `lf` — the operator the current scan is for (`none` = the
null pointer `lmatchp` stores; `some .lindent` is the marker of `lindent`). -/
initialize lf : Cell (Option VOp) ← Cell.new none

/-- ex_vops3.c:105 `wasend` — cleared by `llfind`, never read. -/
initialize wasend : Cell Bool ← Cell.new false

/-- ex_vops3.c:149-236 — the text (non-lisp) branch of `llfind`: sentences
and paragraphs.  Result: `rc` (every `goto ret` returns the current `rc`). -/
private def llfindText (pastatom : Int) (cnt0 : Int) : ViM Int := do
  let mut cnt := cnt0
  let mut icurs : Option Int := none
  let mut idot : Option Nat := none
  let mut tobegin := false
  if (← lb0) == 0 then
    /- do if (!lnext()) goto ret; while (linebuf[0] == 0); -/
    repeat
      if !(← lnext) then
        return 0
      if (← lb0) != 0 then
        break
    if (← dir.get) > 0 then
      wdot.modify fun w => w.map (· - 1)
      linebuf.set ByteArray.empty
      wcursor.set (some 0)
      /- If looking for sentence, next line starts one. -/
      if pastatom == 0 then
        icurs ← wcursor.get
        idot ← wdot.get
        tobegin := true
  if !tobegin then
    icurs ← wcursor.get
    idot ← wdot.get
    /- Advance so as to not find same thing again. -/
    if (← dir.get) > 0 then
      if !(← lnext) then
        return (-1)
    else
      discard <| lskipa1 ByteArray.empty
  /- begin: Count times find end of sentence/paragraph. -/
  repeat
    repeat
      if (← endsent pastatom) then
        break
      if !(← lnext) then
        return 0
    let mut counts := pastatom == 0
    if !counts then
      if (← wcursor.get) == some 0 then
        counts ← endPS
    if counts then
      cnt := cnt - 1
      if cnt ≤ 0 then
        break
    if (← lb0) == 0 then
      repeat
        if !(← lnext) then
          return 0
        if (← lb0) != 0 then
          break
    else
      if !(← lnext) then
        return 0
  /- If going backwards, and didn't hit the end of the buffer, then reverse
  direction. -/
  if (← dir.get) < 0 &&
      ((← wdot.get) != some (← llimit.get) || (← wcursor.get) != some 0) then
    dir.set 1
    llimit.set (← dot.get)
    /- Empty line needs special treatement.  If moved to it from other than
    begining of next line, then a sentence starts on next line. -/
    let wdI : Option Int := (← wdot.get).map fun w => (w : Int)
    if (← lb0) == 0 && pastatom == 0 &&
        (wdI != some (((← dot.get) : Int) - 1) || (← cursor.get) != some 0) then
      discard <| lnext
      return 0
  /- If we are not at a section/paragraph division, advance to next. -/
  let mut adv := ((← wcursor.get) == icurs && (← wdot.get) == idot) || (← wcursor.get) != some 0
  if !adv then
    adv := !(← endPS)
  if adv then
    discard <| lskipa1 ByteArray.empty
  return 0

/-- ex_vops3.c:238-283 — the lisp branch of `llfind`: s-expressions. -/
private def llfindLisp (pastatom : Int) (cnt0 : Int) : ViM Int := do
  let mut cnt := cnt0
  let c0 := schar (← lbAt (← wcI))
  /- Startup by skipping if at a ( going left or a ) going right to keep from
  getting stuck immediately. -/
  if ((← dir.get) < 0 && c0 == chr '(') || ((← dir.get) > 0 && c0 == chr ')') then
    if !(← lnext) then
      return (-1)
  /- Now chew up repitition count.  Each time around if at the beginning of
  an s-exp (going forwards) or the end of an s-exp (going backwards) skip the
  s-exp.  If not at beg/end resp, then stop if we hit a higher level paren,
  else skip an atom, counting it unless pastatom. -/
  while cnt > 0 do
    let c := schar (← lbAt (← wcI))
    let d ← dir.get
    if (d < 0 && c == chr ')') || (d > 0 && c == chr '(') then
      if !(← lskipbal (b!"()")) then
        return 0
      /- Unless this is the last time going backwards, skip past the matching
      paren so we don't think it is a higher level paren. -/
      if (← dir.get) < 0 && cnt == 1 then
        return 0
      if !(← lnext) then
        return 0
      if !(← ltosolid) then
        return 0
      cnt := cnt - 1
    else if (d < 0 && c == chr '(') || (d > 0 && c == chr ')') then
      /- Found a higher level paren -/
      return 0
    else
      if !(← lskipatom) then
        return 0
      if pastatom == 0 then
        cnt := cnt - 1
  return 0

/-! ex_vops3.c:115 `llfind(pastatom, cnt, f, limit)` — find over structure,
repeated count times.  Don't go past line limit.  F is the operation to be
performed eventually.  If pastatom then the user said {} rather than (),
implying past atoms in a list (or a paragraph rather than a sentence. -/
forward_impl llfind := fun pastatom cnt0 f limit => do
  let mut rc : Int := 0
  let mut cnt := cnt0
  /- Initialize, saving the current line buffer state and computing the
  limit; a 0 argument means directional end of file. -/
  wasend.set false
  lf.set (some f)
  let save := lcpy (← linebuf.get) (← LBSIZE.get)
  scratchCopy save   -- the LBSIZE scratch block (`scratchLb`)
  let lim ← match limit with
    | some l => pure l
    | none => if (← dir.get) < 0 then one.get else dolN
  llimit.set lim
  wdot.set (some (← dot.get))
  wcursor.set (← cursor.get)
  if pastatom ≥ 2 then
    repeat
      if !(cnt > 0) then
        break
      if !(← word f cnt) then
        break
      cnt := cnt - 1
    if pastatom == 3 then
      eend f
    if some (← dot.get) == (← wdot.get) then
      wdot.set none
      if (← cursor.get) == (← wcursor.get) then
        rc := -1
  else if (← value LISP) == 0 then
    rc ← llfindText pastatom cnt
  else
    rc ← llfindLisp pastatom cnt
  /- ret: -/
  strcLIN save
  return rc

/-! ex_vops3.c:295 `endsent(pastatom)` — is this the end of a sentence? -/
forward_impl endsent := fun _pastatom => do
  let mut cp ← wcI
  /- If this is the beginning of a line, then check for the end of a
  paragraph or section. -/
  if (← wcursor.get) == some 0 then
    return (← endPS)
  /- Sentences end with . ! ? not at the beginning of the line, and must be
  either at the end of the line, or followed by 2 spaces.  Any number of
  intervening ) ] ' " characters are allowed. -/
  if any (schar (← lbAt cp)) (b!".!?") then
    repeat
      cp := cp + 1
      let d := schar (← lbAt cp)
      if d == 0 then
        return true
      if !(any d (b!")]'")) then
        break
    /- if (*cp == 0 || (*cp++ == ' ' && *cp == ' ')) return (1); -/
    let b ← lbAt cp
    if b == 0 then
      return true
    cp := cp + 1
    if b == 32 && (← lbAt cp) == 32 then
      return true
  /- tryps: -/
  if (← lbAt (cp + 1)) == 0 then
    return (← endPS)
  return false

/-! ex_vops3.c:333 `endPS()` — end of paragraphs/sections are respective
macros as well as blank lines and form feeds. -/
forward_impl endPS := do
  if (← lb0) == 0 then
    return true
  if (← isa (← svalue PARAGRAPHS)) then
    return true
  isa (← svalue SECTIONS)

/-! ex_vops3.c:343 `lindent(addr)` — lisp indent of the line `addr`. -/
forward_impl lindent := fun addr0 => do
  let swcurs ← wcursor.get
  let swdot ← wdot.get
  let mut addr := addr0
  /- again: -/
  repeat
    if addr > (← one.get) then
      let mut cnt : Int := 0
      addr := addr - 1
      getlineAt addr
      let lb ← linebuf.get
      let mut k : Nat := 0
      while cget lb k != 0 do
        if cget lb k == 40 then
          cnt := cnt + 1
        else if cget lb k == 41 then
          cnt := cnt - 1
        k := k + 1
      let cp ← vpastwh lb 0
      if cget lb cp == 0 then
        continue
      if cnt == 0 then
        return (← whitecnt lb)
      addr := addr + 1
    break
  wcursor.set (some 0)
  linebuf.set ByteArray.empty
  wdot.set (some addr)
  dir.set (-1)
  llimit.set (← one.get)
  lf.set (some VOp.lindent)
  let mut i : Int := 0
  if !(← lskipbal (b!"()")) then
    i := 0
  else if (← wcursor.get) == some 0 then
    i := 2
  else
    let wp ← wcursor.get
    dir.set 1
    llimit.set ((← wdot.get).getD 0)
    /- if (!lnext() || !ltosolid() || !lskipatom()) -/
    let mut ok ← lnext
    if ok then
      ok ← ltosolid
    if ok then
      ok ← lskipatom
    if !ok then
      wcursor.set wp
      i := 1
    else
      i := 0
    i := i + (← column (← wcursor.get)) - 1
    if (← inopen.get) == 0 then
      i := i - 1
  wdot.set swdot
  wcursor.set swcurs
  return i

/-! ex_vops3.c:399 `lmatchp(addr)` — find the parenthesis matching the first
one at or after `cursor`. -/
forward_impl lmatchp := fun addr => do
  let mut cp : Int := (← cursor.get).getD 0
  /- for (cp = cursor; !any(*cp, "({[)}]");) if (*cp++ == 0) return (0); -/
  repeat
    let b ← lbAt cp
    if any (schar b) (b!"({[)}]") then
      break
    cp := cp + 1
    if b == 0 then
      return false
  lf.set none
  let c := schar (← lbAt cp)
  let parens : ByteArray :=
    if any c (b!"()") then (b!"()") else if any c (b!"[]") then (b!"[]") else (b!"{}")
  if c == schar (cget parens 1) then
    dir.set (-1)
    llimit.set (← one.get)
  else
    dir.set 1
    llimit.set (← dolN)
  match addr with
  | some a => llimit.set a
  | none => pure ()
  if (← splitw.get) != 0 then
    llimit.set (← dot.get)
  wcursor.set (some cp)
  wdot.set (some (← dot.get))
  lskipbal parens

/-! ex_vops3.c:427 `lsmatch(cp)` — showmatch.  `cp` is the caller's `gcursor`
(offset into `genbuf`).  The reference parks that `genbuf` pointer in
`wcursor` (`wcursor = cp; … *wcursor = 0;`) only to terminate the typed text;
`lmatchp` then overwrites `wcursor` (the typed `)`/`}` is always found) and
the function ends with `wcursor = 0`, so the port stores the NUL directly and
does not put the foreign offset into the `linebuf` cell `wcursor`.

`sleep(1)` is `Sys.sleepMs 1000`; signals that arrived meanwhile are run at
the poll point directly behind it (the C handlers run during the sleep). -/
forward_impl lsmatch := fun cp => do
  let save := lcpy (← linebuf.get) (← LBSIZE.get)
  scratchCopy save   -- the LBSIZE scratch block (`scratchLb`)
  let scurs ← cursor.get
  let sc : Nat := (scurs.getD 0).toNat
  /- *wcursor = 0 -/
  genbuf.modify (ctrunc · cp)
  /- strcpy(cursor, genbuf) -/
  let gs := cstr (← genbuf.get)
  linebuf.modify (cpTrunc · sc gs)
  cursor.set (some ((strend (← linebuf.get) : Int) - 1))
  let lim : Int := ((← dot.get) : Int) - (← vcline.get)
  if (← lmatchp (some lim.toNat)) then
    let i ← insmode.get
    let c ← outcol.get
    let l ← outline.get
    if !(← MI.get) then
      endim
    let row ←
      if (← splitw.get) != 0 then
        WECHO.get
      else
        LINE ((((← wdot.get).getD 0 : Nat) : Int) - (← llimit.get))
    vgoto row ((← column (← wcursor.get)) - 1)
    flush
    let sr ← (Sys.sleepMs 1000 : IO Int32)
    pollsig
    -- sleep(1) (ex_vops3.c:447) interrupted by a handler that returns
    -- (onsusp, vintr) stores EINTR after the handler has run (fix29c)
    if sr < 0 then
      errno.set (-sr).toInt
    vgoto l c
    if i then
      goim
  else
    strcLIN save
    /- strcpy(scurs, genbuf) -/
    let gs := cstr (← genbuf.get)
    linebuf.modify (cpTrunc · sc gs)
    if !(← lmatchp none) then
      beep
  strcLIN save
  wdot.set none
  wcursor.set none
  cursor.set scurs

/-! ex_vops3.c:466 `ltosolid()`. -/
forward_impl ltosolid := ltosol1 (b!"()")

/-! ex_vops3.c:473 `ltosol1(parens)`. -/
forward_impl ltosol1 := fun parens => do
  let p0 := cget parens 0
  /- if (*parens && !*wcursor && !lnext()) return (0); -/
  if p0 != 0 then
    if (← lbAt (← wcI)) == 0 then
      if !(← lnext) then
        return false
  /- while (isspace(*wcursor&0377) || (*wcursor == 0 && *parens)) -/
  repeat
    let b ← lbAt (← wcI)
    if !((← isspace (b.toNat : Int)) || (b == 0 && p0 != 0)) then
      break
    if !(← lnext) then
      return false
  let wc ← wcI
  if any (schar (← lbAt wc)) parens || (← dir.get) > 0 then
    return true
  let mut cp := wc
  while cp > 0 do
    let b ← lbAt (cp - 1)
    if (← isspace (b.toNat : Int)) || any (schar b) parens then
      break
    cp := cp - 1
  wcursor.set (some cp)
  return true

/-! ex_vops3.c:492 `lskipbal(parens)`. -/
forward_impl lskipbal := fun parens => do
  let mut level ← dir.get
  let p0 := schar (cget parens 0)
  let p1 := schar (cget parens 1)
  repeat
    if !(← lnext) then
      wdot.set none
      return false
    let c := schar (← lbAt (← wcI))
    if c == p1 then
      level := level - 1
    else if c == p0 then
      level := level + 1
    if level == 0 then
      break
  return true

/-! ex_vops3.c:512 `lskipatom()`. -/
forward_impl lskipatom := lskipa1 (b!"()")

/-! ex_vops3.c:519 `lskipa1(parens)`.  `isspace(c)` is called with the plain
(signed) `char` value, as in the reference. -/
forward_impl lskipa1 := fun parens => do
  repeat
    if (← dir.get) < 0 && (← wcursor.get) == some 0 then
      if !(← lnext) then
        return false
      break
    let c := schar (← lbAt (← wcI))
    if c != 0 then
      if (← isspace c) || any c parens then
        break
    if !(← lnext) then
      return false
    if (← dir.get) > 0 && (← wcursor.get) == some 0 then
      break
  ltosol1 parens

/-! ex_vops3.c:541 `lnext()` — advance (`wdot`, `wcursor`) one character in
direction `dir`. -/
forward_impl lnext := do
  if (← dir.get) > 0 then
    let mut wc ← wcI
    if (← lbAt wc) != 0 then
      wc := wc + (← skiprightLB wc)
      wcursor.set (some wc)
    if (← lbAt wc) != 0 then
      return true
    let wd := (← wdot.get).getD 0
    if wd ≥ (← llimit.get) then
      if (← lf.get) == some VOp.vmove && wc > 0 then
        wcursor.set (some (wc + (← skipleftLB wc)))
      return false
    wdot.set (some (wd + 1))
    getlineAt (wd + 1)
    wcursor.set (some 0)
    return true
  else
    let wc0 ← wcI
    let wc := wc0 + (← skipleftLB wc0)
    wcursor.set (some wc)
    if wc ≥ 0 then
      return true
    if (← lf.get) == some VOp.lindent && (← lb0) == 40 then
      llimit.set ((← wdot.get).getD 0)
    let wd := (← wdot.get).getD 0
    if wd ≤ (← llimit.get) then
      wcursor.set (some 0)
      return false
    wdot.set (some (wd - 1))
    getlineAt (wd - 1)
    let lb ← linebuf.get
    wcursor.set (some (if cget lb 0 == 0 then 0 else (strend lb : Int) - 1))
    return true

/-! ex_vops3.c:578 `lbrack(c, f)` — the `[[` / `]]` motions. -/
forward_impl lbrack := fun c f => do
  let d ← dir.get
  let dotI : Int := ((← dot.get) : Int)
  let mut addr : Int := dotI
  repeat
    addr := addr + d
    if addr < ((← one.get) : Int) || addr > ((← dol.get) : Int) then
      addr := addr - d
      break
    getlineAt addr.toNat
    let b ← lb0
    let mut hit := b == 123 || ((← value LISP) != 0 && b == 40)
    if !hit then
      hit ← isa (← svalue SECTIONS)
    if hit then
      if c == chr ']' && f != VOp.vmove then
        addr := addr - 1
        getlineAt addr.toNat
      break
    if c == chr ']' && f != VOp.vmove && (← lb0) == 125 then
      break
  if addr == dotI then
    return false
  if f != VOp.vmove then
    let e : Int := strend (← linebuf.get)
    wcursor.set (some (if c == chr ']' then e else 0))
  else
    wcursor.set none
  wdot.set (some addr.toNat)
  vmoving.set false
  return true

/-! ex_vops3.c:616 `isa(cp)` — does `linebuf` start with one of the macros
listed in `cp`? -/
forward_impl isa := fun cp => do
  let lb ← linebuf.get
  if cget lb 0 != 46 then
    return false
  let mut k : Nat := 0
  while cget cp k != 0 && cget cp (k + 1) != 0 do
    if cget lb 1 == cget cp k then
      if cget lb 2 == cget cp (k + 1) then
        return true
      if cget lb 2 == 0 && cget cp (k + 1) == 32 then
        return true
    k := k + 2
  return false

/-- ex_vops3.c:632 `cswitch(dst, dn, src, sn)` — switch the case of the
character at offset `off` of `src`.  Result `(dst, dn, sn)`: the bytes
written to `dst`, their count as stored in `*dn` and the number of source
bytes `*sn`.  When `wctomb` fails (`*dn == -1`, not `> *sn`) the reference
leaves `dst` unwritten and `*dn = -1`; the port returns no bytes and −1. -/
private def cswitch (src : ByteArray) (off : Nat) : ViM (ByteArray × Int × Int) := do
  let b0 := cget src off
  if (← mb_cur_max.get) > 1 then
    let (c0, n) ← nextc src off
    if (c0 &&& INVBIT) != 0 then
      return (ByteArray.empty.push b0, 1, 1)
    let mut c := c0
    if (← iswupper c) then
      c ← towlower c
    else if (← iswlower c) then
      c ← towupper c
    let (dn, mb) ← wctomb c
    if dn > (n : Int) then
      return (ByteArray.empty.push b0, 1, 1)
    return (mb, dn, (n : Int))
  else
    let c : Int := b0.toNat
    let d ←
      if (← isupper c) then
        tolower c
      else if (← islower c) then
        toupper c
      else
        pure c
    return (ByteArray.empty.push (tochar d), 1, 1)

/-- Store through a C pointer at a possibly negative index of a local buffer
(nothing for a negative index). -/
private def csetI (b : ByteArray) (i : Int) (v : UInt8) : ByteArray :=
  if i < 0 then b else cset b i.toNat v

/-! ex_vops3.c:667 `vswitch(cnt)` — the `~` command.  The local `mbuf` is
built as a `ByteArray`; `macpush` receives the C string in it. -/
forward_impl vswitch := fun cnt => do
  if cnt ≤ 1 then
    setLAST
    let cu : Int := (← cursor.get).getD 0
    let lb ← linebuf.get
    let (dst, dn, _) ← cswitch lb cu.toNat
    /- mbuf[0] = 'r'; cswitch(&mbuf[1], &n1, cursor, &n0); -/
    let mut mbuf : ByteArray := (ByteArray.empty.push 114) ++ dst
    let mut n1 := dn
    /- if (cursor[n1] != '\0') mbuf[1+n1++] = ' '; -/
    if (← lbAt (cu + n1)) != 0 then
      mbuf := csetI mbuf (1 + n1) 32
      n1 := n1 + 1
    mbuf := csetI mbuf (1 + n1) 0
    macpush (cstr mbuf) true
  else
    /- cnt > 1.  `smalloc(MAXDIGS + cnt*(mb_cur_max+1) + 5)`: the size is
    computed in 32-bit `int` (the frozen build wraps: `imul`, `add $0xf`,
    `cltq`) and sign-extended to `size_t`; a negative value is a request
    near 2^64 that `mapmalloc` refuses, so `smalloc` raises "no space"
    before `setLAST`.  A positive size (≤ 2^31) is always satisfied. -/
    let sz := wrap32 (wrap32 (cnt * ((← mb_cur_max.get) + 1)) + (MAXDIGS : Int) + 5)
    if sz < 0 then
      error b!"no space"
    setLAST
    let cu : Int := (← cursor.get).getD 0
    let lb ← linebuf.get
    /- the text stored at &mbuf[MAXDIGS + 1] -/
    let mut text : ByteArray := ByteArray.empty.push 115
    let mut num : Int := 0
    let mut m : Int := 0
    while num < cnt && (← lbAt (cu + m)) != 0 do
      text := text.push (tochar (CTRL (chr 'v')))
      let (dst, n1, n0) ← cswitch lb (cu + m).toNat
      /- p += n1 -/
      if n1 ≥ 0 then
        text := text ++ dst
      else
        text := text.extract 0 (text.size - 1)
      m := m + n0
      num := num + 1
    text := text.push (tochar ESCAPE)
    if (← lbAt (cu + m)) != 0 then
      text := text.push 32
    /- The block `mapmalloc` returns for `sz` bytes holds
       `((sz + 2*WORD + WORD-1)/WORD)*WORD - 2*WORD` bytes; the text plus its
       NUL ends at `MAXDIGS + 1 + text.size + 1`.  When that overruns the
       block by a whole word the next block's header pointer is text: the
       next `malloc` faults (`mallocSmashed`).  A shorter overrun only
       rewrites the low bytes of that pointer and is not modelled. -/
    let cap : Int := ((max sz 1) + 23) / 8 * 8 - 16
    if (MAXDIGS : Int) + 1 + text.size + 1 ≥ cap + 8 then
      mallocSmashed.set true
    macpush (cstr (p_dconv num ++ text)) true
    lastvgk.set 0

/-! ex_vops3.c:704 `wskipleft(lp, pos)`. -/
forward_impl wskipleft := fun buf lp0 pos => do
  let mut lp := lp0
  let mut n : Nat := 0
  repeat
    let (_, k) ← nextc buf lp
    n := k
    lp := lp + n
    if !(lp < pos) then
      break
  return -(n : Int)

/-! ex_vops3.c:716 `wskipright(line, pos)`. -/
forward_impl wskipright := fun buf _line pos => do
  let (_, n) ← nextc buf pos
  return (n : Int)

/-! ex_vops3.c:726 `wsamechar(cp, d)`. -/
forward_impl wsamechar := fun buf cp d => do
  let (n, c) ← mbtowi buf cp (← mb_cur_max.get).toNat
  return n ≥ 0 && c == d

end Vi
