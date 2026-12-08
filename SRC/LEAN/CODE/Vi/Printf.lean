/-
Port of `printf.c` (reference: `oracle/resolved/printf.c`) — the editor's
private `printf`.  This version of printf is compatible with the Version 7 C
printf.  The differences are only minor except that this printf assumes it is
to print through putchar.

Representation notes
* `width`, `sign`, `fill` (printf.c:95) are the cells `printf_width`,
  `printf_sign`, `printf_fill` (the C names are too generic for the shared
  namespace).
* The format is walked with a byte offset; reading at or past the end yields
  the terminating NUL.
* `buf[134]` of `vprintf`: every conversion builds the bytes `bptr .. ptr` as
  a `ByteArray` of its own and hands it to `p_emit`.
* Frozen build: `LONG_BIT` is undefined, so `MAXOCT` = 11, `BIG` = 10⁹,
  `MAXDIGS` = 10 although `long` has 64 bits (`Vi.G.Tune`); `p_dconv`
  reproduces what the reference computes with these values.

Undefined behaviour of the reference (decisions are local to the function
named):
* a format that ends in `%` (`vprintf`): the reference steps over the
  terminating NUL and continues with whatever follows the string in memory;
  the port stops at the end of the format.
* `%c` with a byte ≥ 0200 in a multibyte locale and `p_dconv` results whose
  first byte is not a digit (`p_emit`): `nextc` may look at bytes of `buf`
  behind the field that were never written; in the port those read as NUL.
-/
import CODE.Vi.Basic
import CODE.Vi.Sys
import CODE.Vi.CStr
import CODE.Vi.G
import CODE.Vi.H.Printf
import CODE.Vi.H.ExSubr
import CODE.Vi.H.ExPut

namespace Vi

/-- printf.c:95 `width` — field width shared between `vprintf` and `p_emit`. -/
initialize printf_width : Cell Int ← Cell.new 0

/-- printf.c:95 `sign` — nonzero if the field is to be left-justified. -/
initialize printf_sign : Cell Int ← Cell.new 0

/-- printf.c:95 `fill` — 0: pad with '0', positive: pad with ' ', negative:
an initial '-' goes before the zero padding. -/
initialize printf_fill : Cell Int ← Cell.new 0

/-- C conversion to `int` (32-bit two's complement). -/
private def wrap32 (v : Int) : Int :=
  let m := v % 4294967296
  if m ≥ 2147483648 then m - 4294967296 else m

/-- C conversion to `long` (64-bit two's complement). -/
private def wrap64 (v : Int) : Int :=
  let m := v % 18446744073709551616
  if m ≥ 9223372036854775808 then m - 18446744073709551616 else m

/-- C conversion `int` → `char` → byte: the low 8 bits. -/
private def lowByte (c : Int) : UInt8 := (c % 256).toNat.toUInt8

/-- `va_arg(ap, int)` / `va_arg(ap, long)`: the next argument as a number
(a missing or non-numeric argument — undefined behaviour in C, a programming
error of the port — reads as 0). -/
private def argNum (args : Array FmtArg) (i : Nat) : Int :=
  match args[i]? with
  | some (.int v) => v
  | some (.chr v) => v
  | _ => 0

/-- printf.c:102 `ex_printf(fmt, ...)`. -/
forward_impl ex_printf := fun fmt args => do
  vprintf fmt args

/-- printf.c:395 `p_emit(s, send)` — this program sends string "s" to
putchar.  The character after the end of "s" is given by "send".  This allows
the size of the field to be computed; it is stored in "alen".  "width"
contains the user specified length.  If width<alen, the width will be taken
to be alen.  "sign" is zero if the string is to be right-justified in the
field, nonzero if it is to be left-justified.  "fill" is 0 if the string is
to be padded with '0', positive if it is to be padded with ' ', and negative
if an initial '-' should appear before any padding in right-justification
(to avoid printing "-3" as "000-3" where "-0003" was intended).
`b` is the buffer both pointers point into (`s0`, `send` are offsets). -/
private def p_emit (b : ByteArray) (s0 send : Nat) : ViM Int := do
  let mut s := s0
  let mut cnt : Int := 0
  let mut alen : Int := (send : Int) - (s0 : Int)
  if alen > (← printf_width.get) then
    printf_width.set alen
  let cfill : Int := if (← printf_fill.get) > 0 then 32 else 48
  /- we may want to print a leading '-' before anything -/
  if cget b s == 45 && (← printf_fill.get) < 0 then
    discard <| putchar 45
    s := s + 1
    cnt := cnt + 1
    alen := alen - 1
    printf_width.modify (· - 1)
  let mut npad := (← printf_width.get) - alen
  /- emit any leading pad characters -/
  if (← printf_sign.get) == 0 then
    repeat
      npad := npad - 1
      if npad < 0 then
        break
      discard <| putchar cfill
      cnt := cnt + 1
  /- emit the string itself -/
  repeat
    alen := alen - 1
    if alen < 0 then
      break
    let (c, m) ← nextc b s
    s := s + m
    discard <| putchar c
    cnt := cnt + m
    alen := alen - ((m : Int) - 1)
  /- emit trailing pad characters -/
  if (← printf_sign.get) != 0 then
    repeat
      npad := npad - 1
      if npad < 0 then
        break
      discard <| putchar cfill
      cnt := cnt + 1
  return cnt

/-- printf.c:114 `vprintf(fmt, ap)`. -/
forward_impl vprintf := fun fmt args => do
  let mut cnt : Int := 0
  let mut fp : Nat := 0
  let mut ai : Nat := 0
  repeat
    /- process format string first -/
    let mut fcode : Int := 0
    let mut m : Nat := 1
    repeat
      let (c, n) ← nextc fmt fp
      fcode := c
      m := n
      fp := fp + n
      if fcode == 37 then
        break
      /- ordinary (non-%) character -/
      if fcode == 0 then
        return cnt
      discard <| putchar fcode
      cnt := cnt + m
    /- length modifier: -1 for h, 1 for l, 0 for none -/
    let mut length : Int := 0
    /- check for a leading - sign -/
    printf_sign.set 0
    if cget fmt fp == 45 then
      printf_sign.modify (· + 1)
      fp := fp + 1
    /- a '0' may follow the - sign -/
    /- this is the requested fill character -/
    printf_fill.set 1
    if cget fmt fp == 48 then
      printf_fill.modify (· - 1)
      fp := fp + 1
    /- Now comes a digit string which may be a '*' -/
    if cget fmt fp == 42 then
      let mut w := wrap32 (argNum args ai)
      ai := ai + 1
      if w < 0 then
        w := wrap32 (-w)
        printf_sign.set (if (← printf_sign.get) == 0 then 1 else 0)
      printf_width.set w
      fp := fp + 1
    else
      let mut w : Int := 0
      while 48 ≤ cget fmt fp && cget fmt fp ≤ 57 do
        w := wrap32 (w * 10 + (cgetI fmt fp - 48))
        fp := fp + 1
      printf_width.set w
    /- maybe a decimal point followed by more digits (or '*') -/
    let mut prec : Int := -1
    if cget fmt fp == 46 then
      fp := fp + 1
      if cget fmt fp == 42 then
        prec := wrap32 (argNum args ai)
        ai := ai + 1
        fp := fp + 1
      else
        prec := 0
        while 48 ≤ cget fmt fp && cget fmt fp ≤ 57 do
          prec := wrap32 (prec * 10 + (cgetI fmt fp - 48))
          fp := fp + 1
    /- At this point, "sign" is nonzero if there was a sign, "fill" is 0 if
    there was a leading zero and 1 otherwise, "width" and "prec" contain
    numbers corresponding to the digit strings before and after the decimal
    point, respectively, and "fmt" addresses the next character after the
    whole mess. If there was no decimal point, "prec" will be -1. -/
    let lc := cget fmt fp
    if lc == 76 || lc == 108 then
      -- case 'L': case 'l': length = 2; /* no break!! */ … length--; fmt++;
      length := 1
      fp := fp + 1
    else if lc == 104 || lc == 72 then
      -- case 'h': case 'H':
      length := -1
      fp := fp + 1
    /- At exit from the following switch, we will emit the characters
    starting at "bptr" and ending at "ptr"-1, unless fcode is '\0'. -/
    let (c, n) ← nextc fmt fp
    fcode := c
    m := n
    fp := fp + n
    -- the field: bytes `fb[bptr .. ptr)`
    let mut fb : ByteArray := ByteArray.empty
    let mut bptr : Nat := 0
    let mut ptr : Nat := 0
    if fcode == 99 then
      /- process characters and strings first -/
      -- case 'c':
      let b0 := lowByte (argNum args ai)
      ai := ai + 1
      fb := ByteArray.empty.push b0
      bptr := 0
      ptr := if b0 != 0 then 1 else 0
    else if fcode == 115 then
      -- case 's':
      let sv : ByteArray := match args[ai]? with
        | some (.str v) => v
        | _ => b!"(null pointer)"
      ai := ai + 1
      if prec < 0 then
        prec := LRGINT
      let len : Int := cstrlenFrom sv 0
      fb := sv
      bptr := 0
      ptr := (if len < prec then len else prec).toNat
    else if fcode == 79 || fcode == 111 || fcode == 88 || fcode == 120 then
      -- case 'O': length = 1; fcode = 'o'; /* no break */
      -- case 'o': case 'X': case 'x':
      if fcode == 79 then
        length := 1
        fcode := 111
      let mut num : Int :=
        if length > 0 then wrap64 (argNum args ai)
        else (argNum args ai) % 4294967296
      ai := ai + 1
      let mask1 : Int := if fcode == 111 then 0x7 else 0xf
      let mask2 : Int := if fcode == 111 then 0x1fffffff else 0x0fffffff
      let nbits : Nat := if fcode == 111 then 3 else 4
      let nz := num != 0
      -- digits, last one first (`*--bptr = …`)
      let mut rev : Array UInt8 := #[]
      /- shift and mask for speed -/
      repeat
        let d := num &&& mask1
        if d < 10 then
          rev := rev.push (lowByte (d + 0o60))
        else
          rev := rev.push (lowByte (d + 0o127))
        num := (num >>> nbits) &&& mask2
        if num == 0 then
          break
      if fcode == 111 then
        if nz then
          rev := rev.push 48
      else
        if (← printf_sign.get) == 0 && (← printf_fill.get) ≤ 0 then
          discard <| putchar 48
          discard <| putchar fcode
          printf_width.modify (· - 2)
        else
          rev := rev.push (lowByte fcode)
          rev := rev.push 48
      fb := ⟨rev.reverse⟩
      bptr := 0
      ptr := fb.size
    else if fcode == 68 || fcode == 85 || fcode == 73 ||
        fcode == 100 || fcode == 105 || fcode == 117 then
      -- case 'D': case 'U': case 'I': length = 1; fcode = fcode + 'a' - 'A';
      -- case 'd': case 'i': case 'u':
      if fcode == 68 || fcode == 85 || fcode == 73 then
        length := 1
        fcode := fcode + 97 - 65
      let mut num : Int := 0
      if length > 0 then
        num := wrap64 (argNum args ai)
      else
        let nn := wrap32 (argNum args ai)
        if fcode == 117 then
          num := nn % 4294967296
        else
          num := nn
      ai := ai + 1
      let neg := fcode != 117 && num < 0
      if neg then
        num := wrap64 (-num)
      /- now convert to digits -/
      let d := p_dconv num
      fb := if neg then (ByteArray.empty.push 45) ++ d else d
      if (← printf_fill.get) == 0 then
        printf_fill.set (-1)
      bptr := 0
      ptr := fb.size
    else
      /- not a control character, print it. -/
      fb := fmt
      bptr := fp - m
      ptr := bptr + 1
    if fcode != 0 then
      cnt := cnt + (← p_emit fb bptr ptr)
  return cnt

/-- printf.c:325 `p_dconv(value, buffer)` — converts the unsigned long integer
"value" to printable decimal and places it in "buffer", right-justified.  The
value returned is the address of the first non-zero character, or the address
of the last character if all are zero.  The result is NOT null terminated,
and is MAXDIGS characters long, starting at buffer[1] (to allow for insertion
of a sign).

The reference develops the leading "digit" `n` by repeated subtraction of
`BIG` (10⁹ in this build, with a 64-bit `long`); the port computes the same
`n` and remainder in closed form:
* `while (value < 0) { value -= BIG; n++; }` runs until the subtraction
  wraps below `LONG_MIN` ("will eventually underflow"): `k` =
  `⌊(value + 2⁶³) / BIG⌋ + 1` iterations, leaving `value − k·BIG + 2⁶⁴`;
* `while (value >= BIG && (lval = value - BIG) >= 0)` adds `value / BIG` and
  leaves `value % BIG`.
`buffer[1] = n + '0'` keeps the low 8 bits (so the wrap-around of the `int`
counter `n` is immaterial).  The remainder is below 10⁹, so the first digit
loop (`value > LRGINT`) never runs.  If `buffer[1]` is not `'0'` the nine
positions `buffer[2..10]` are zero filled and the result starts at
`buffer[1]`; otherwise it starts at the first digit of the remainder (and is
empty if the remainder is 0 — only possible when `n` is a nonzero multiple
of 256). -/
forward_impl p_dconv := fun value =>
  /- zero is a special case -/
  if value == 0 then
    ByteArray.empty.push 48
  else Id.run do
    /- develop the leading digit of the value in "n" -/
    let mut n : Int := 0
    let mut v : Int := value
    if v < 0 then
      let k := (v + 9223372036854775808) / (BIG : Int) + 1
      v := v - k * (BIG : Int) + 18446744073709551616
      n := k
    n := n + v / (BIG : Int)
    v := v % (BIG : Int)
    /- stash it in buffer[1] to allow for a sign -/
    let lead : UInt8 := lowByte (n + 48)
    /- Now develop the rest of the digits. -/
    let mut rev : Array UInt8 := #[]
    let mut sv := v
    while sv > 0 do
      rev := rev.push (lowByte (sv % 10 + 48))
      sv := sv / 10
    /- fill in intermediate zeroes if needed -/
    if lead != 48 then
      while rev.size < MAXDIGS - 1 do
        rev := rev.push 48
      rev := rev.push lead
    return ⟨rev.reverse⟩

end Vi
