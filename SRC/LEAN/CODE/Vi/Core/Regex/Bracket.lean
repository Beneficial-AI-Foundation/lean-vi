/-
`Vi.Regex` — bracket expressions: a port of libuxre `bracket.c`
(`libuxre_bktmbcomp`, `libuxre_bktmbexec` and their helpers) for the
configuration of the reference build, in which collation is stubbed out
(`libuxre_collelem` always returns `ELEM_ENCODED`, so there are no
multi-character collating elements, weights or scattered equivalence
classes: an equivalence class `[=x=]` and a collating symbol `[.x.]` denote
the single character `x`, and ranges compare encoded values).
-/
import CODE.Vi.Core.Regex.Defs

namespace Vi.Regex

/-- re.h:44 `Bracket` — a compiled `[...]`.

* `bytes` is the bit set `byte[NBYTE]` for the characters `0..255` (bit `n`
  is bit `n % 8` of byte `n / 8`);
* `wide` is `wide[]`/`exwide[]`: the wide characters above 255, where a
  range `lo-hi` is stored as `lo, lo+1, RANGE, hi` (`RANGE` is `'-'`);
* `types` are the `[:class:]` tests (`type[]`/`extype[]`). -/
structure Bracket where
  negated : Bool := false
  onecase : Bool := false
  bytes : ByteArray := ByteArray.mk (Array.replicate 32 0)
  wide : Array WChar := #[]
  types : Array (WChar → Bool) := #[]

instance : Inhabited Bracket := ⟨{}⟩

/-- bracket.c:71 `RANGE` — separates wide chars in ranges. -/
def RANGE : WChar := 45

namespace Bracket

/-- `bp->byte[PLIND(n)] |= PLBIT(n)` for `0 ≤ n ≤ 255`. -/
@[inline] def setBit (bp : Bracket) (n : Nat) : Bracket :=
  if n < 256 then
    { bp with bytes := bp.bytes.set! (n / 8) (bp.bytes.get! (n / 8) ||| ((1 : UInt8) <<< (n % 8).toUInt8)) }
  else bp

/-- `bp->byte[PLIND(n)] & PLBIT(n)`.

The reference evaluates this for values outside `0..255` in two situations
and then reads outside `byte[]`:
* `n = -1` (an invalid multibyte sequence, NFA only): `byte[-1]` is the upper
  half of `wide[31]`, whose tested bit (the sign bit) is never set — `false`;
* `n > 255`: the upper case form of a character below 256 under `REG_ICASE`
  (glibc: `towupper(0xff) = 0x178`, `towupper(0xb5) = 0x39c`).  `0x178`
  addresses the zeroed tail padding of the structure — `false`; `0x39c`
  addresses heap memory behind the `Bracket` object (undefined, see
  `compat/discrepancies/regex-2.md`) and is taken as `false` here. -/
@[inline] def testBit (bp : Bracket) (n : WChar) : Bool :=
  if 0 ≤ n && n < 256 then
    let k := n.toNat
    (bp.bytes.get! (k / 8) >>> (k % 8).toUInt8) &&& 1 == 1
  else false

/-- bracket.c:44 `addwide`. -/
@[inline] def addwide (bp : Bracket) (ord : WChar) : Bracket :=
  { bp with wide := bp.wide.push ord }

/-- bracket.c:74 `addrange` — install `ord`, as the upper end of a range
starting at `prev` if `prev > 0`.  `none` is `BKT_ERANGE`. -/
def addrange (bp : Bracket) (ord : WChar) (prev : WChar) (badrange : Bool) : Option Bracket := Id.run do
  let mut bp := bp
  if prev > 0 && prev != ord then
    if prev > ord then
      if !badrange then
        return none
    else
      let mut p := prev + 1
      if p ≤ 255 then
        -- "prev" already there
        let hi := if ord ≤ 255 then ord else 255
        for k in [p.toNat : hi.toNat + 1] do
          bp := bp.setBit k
        if ord ≤ 255 then
          return some bp
        p := 256
      bp := bp.addwide p
      p := p + 1
      if p > ord then
        return some bp
      if p < ord then
        bp := bp.addwide RANGE
      return some (bp.addwide ord)
  if ord ≤ 255 then
    -- `ord` may be 0 (`[\` followed by the terminator) or -1 (invalid
    -- sequence; the reference then writes outside `byte[]` and the caller
    -- reports `REG_ILLSEQ`)
    if ord ≥ 0 then
      bp := bp.setBit ord.toNat
    return some bp
  if prev == ord then
    return some bp
  return some (bp.addwide ord)

/-- bracket.c:162 `mcce` at compile time (`[=x=]`, `[.x.]`): the single
character occupying exactly the bytes `p[s .. max)`, lower-cased if
`BKT_ONECASE`.  `none` covers every failure (`BKT_ILLSEQ`, `BKT_EEQUIV`,
`BKT_ECOLLATE`): `libuxre_bktmbcomp` turns all of them into `BKT_ILLSEQ`. -/
def mcceComp (env : Env) (onecase : Bool) (p : ByteArray) (s max : Nat) : Option WChar :=
  let c := cget p s
  let r : Option (WChar × Nat) :=
    if env.isOneByte c then
      if c == 0 then none else some (Int.ofNat c.toNat, s + 1)
    else
      let (wc, n) := env.mb2wc p s
      if n < 0 then none else some (wc, s + 1 + n.toNat)
  match r with
  | none => none
  | some (wc, aft) =>
    if aft != max then none
    else some (if onecase then env.toLower wc else wc)

/-- bracket.c:457 `libuxre_bktmbcomp` — compile the bracket expression whose
text starts at `p[start]` (just after the `[` and the optional `^`).
Returns the bracket and the offset just after the closing `]`, or the
`REG_*` error code.

`p` is read like the C string: offsets at and after the end yield NUL.  A
`\` directly followed by the terminating NUL makes the reference continue
*behind* the terminator (bracket.c:521 has no test for it); this port then
keeps reading NULs, i.e. it reports `REG_EBRACK`
(`compat/discrepancies/regex-1.md`). -/
def comp (env : Env) (p : ByteArray) (start : Nat) (negated onecase badrange escape : Bool) :
    Except Nat (Bracket × Nat) := Id.run do
  let mut bp : Bracket := { negated := negated, onecase := onecase }
  let mut pat := start
  let mut wc : WChar := Int.ofNat (cget p pat).toNat
  let mut prev : WChar := 0
  let mut n : WChar := 0
  -- every iteration consumes at least one byte; reading NULs behind the end
  -- terminates with REG_EBRACK
  for _ in [0 : p.size + 4] do
    let c := wc
    let mut regular := false
    if c == 0 then
      return .error REG_EBRACK
    else if c == 92 && escape then  -- '\\'
      pat := pat + 1
      wc := Int.ofNat (cget p pat).toNat
      regular := true
    else if c == 91 then  -- '['
      let d := cget p (pat + 1)
      if d == 58 || d == 61 || d == 46 then  -- ':' '=' '.'
        pat := pat + 1
        let mut cnt := 0
        pat := pat + 1
        let mut bad := false
        while !(cget p pat == d && cget p (pat + 1) == 93) do
          if cget p pat == 0 then
            bad := true
            break
          cnt := cnt + 1
          pat := pat + 1
        if bad then
          return .error REG_BADPAT
        if cnt == 0 then
          return .error REG_EMPTYSUBBKT
        let s := pat - cnt
        if d == 58 then
          -- chcls
          if cnt > 127 then
            return .error REG_ILLSEQ
          match env.wctype (p.extract s pat) with
          | none => return .error REG_ILLSEQ
          | some f =>
            bp := { bp with types := bp.types.push f }
            n := 0
        else
          match mcceComp env onecase p s pat with
          | none => return .error REG_ILLSEQ
          | some w =>
            if d == 61 then
              -- eqcls
              let mut pv := prev
              if pv ≤ 0 then
                pv := w - 1
                if pv ≤ 0 then
                  match bp.addrange w 0 badrange with
                  | none => return .error REG_ILLSEQ
                  | some b => bp := b
                  pv := 0
              match bp.addrange w pv badrange with
              | none => return .error REG_ILLSEQ
              | some b => bp := b
              n := w
            else
              -- clsym
              match bp.addrange w prev badrange with
              | none => return .error REG_ILLSEQ
              | some b => bp := b
              n := w
        pat := pat + 1
      else
        regular := true
    else
      let b := cget p pat
      if !env.isOneByte b then
        let (w, k) := env.mb2wc p pat
        wc := w
        if k > 0 then
          pat := pat + k.toNat
      regular := true
    if regular then
      -- place()
      match bp.addrange wc prev badrange with
      | none => return .error REG_ILLSEQ
      | some b => bp := b
      n := wc
    if n < 0 then
      return .error REG_ILLSEQ
    pat := pat + 1
    wc := Int.ofNat (cget p pat).toNat
    if wc == 93 then  -- ']'
      return .ok (bp, pat + 1)
    let mut isRange := false
    if wc == 45 && n != 0 then  -- '-'
      pat := pat + 1
      wc := Int.ofNat (cget p pat).toNat
      if wc != 93 then
        isRange := true  -- valid range
      else
        wc := 45
        pat := pat - 1
    if isRange then
      prev := n
    else
      n := 0
      prev := 0
  return .error REG_EBRACK

/-- The set membership part of `libuxre_bktmbexec` (bracket.c:717-770) for
the character `mw` (`mcbuf.wc`, already lower-cased under `BKT_ONECASE`). -/
def inSet (env : Env) (bp : Bracket) (mw : WChar) : Bool := Id.run do
  let lc := if bp.onecase then env.toLower mw else mw
  let uc := if bp.onecase then env.toUpper mw else mw
  if mw ≤ 255 then
    if bp.testBit lc then
      return true
    if lc != uc && bp.testBit uc then
      return true
    return false
  let nw := bp.wide.size
  if nw == 0 then
    return false
  let mut i := nw
  let mut idx := 0
  while true do
    let w := bp.wide[idx]!
    let lcmp := lc - w
    if lcmp == 0 then
      return true
    let ucmp := uc - w
    if lc != uc && ucmp == 0 then
      return true
    i := i - 1
    if i == 0 then
      break
    idx := idx + 1
    if bp.wide[idx]! == RANGE then
      idx := idx + 1
      let hi := bp.wide[idx]!
      if lcmp > 0 && lc ≤ hi then
        return true
      if lc != uc && ucmp > 0 && uc < hi then
        return true
      if i ≤ 2 then
        break
      i := i - 2
      idx := idx + 1
  return false

/-- bracket.c:656 `libuxre_bktmbexec(bp, wc, str, mb_cur_max)`: does the
character `wc` match the bracket expression?  The result is the C return
value: `-1` no match, otherwise the number of *extra* bytes consumed, which
is `0` except in the situation described below.

`str`/`after` are the string and the offset just after `wc` (C `str`).  They
are only looked at when `wc` is 0, which the NFA engine (and only it) passes
at the end of the string: the reference then takes the character *behind*
the terminating NUL (bracket.c:185) as the one to test.  The result of that
test cannot influence the match being computed (the scan is over), but it
decides whether a loop frame is pushed (regnfa.c:824), so it is ported; at
the true end of `str` the next byte reads as NUL and the answer is `-1`. -/
def exec (env : Env) (bp : Bracket) (wc : WChar) (str : ByteArray) (after : Nat) : Int := Id.run do
  let mut ch := wc      -- mcbuf.ch
  let mut w := wc
  let mut extra : Int := 0   -- mcbuf.aft - str
  let nt := bp.types.size
  let mut cls := false
  if nt != 0 then
    if bp.onecase then
      w := env.toLower wc
      if w == ch then
        ch := env.toUpper w
    for t in bp.types do
      if t w then
        cls := true
        break
      if w != ch && t ch then
        cls := true
        break
  if cls then
    return if bp.negated then -1 else 0
  -- mcce(), execution time
  let mut mw := ch
  if ch == 0 then
    let (c, nxt) := env.nextc str after
    if c ≤ 0 then
      return -1   -- NUL or an invalid sequence: never matches
    mw := c
    extra := Int.ofNat (nxt - after)
  if bp.onecase then
    mw := env.toLower mw
  if inSet env bp mw then
    return if bp.negated then -1 else extra
  else
    return if bp.negated then extra else -1

end Bracket

end Vi.Regex
