/-
`Vi.Regex` — constants of the reference's UXRE `regex.h`/`re.h`, the locale
environment `Env` through which every locale dependent decision of the engine
is made, and `regerror`.

The engine itself is pure: it never calls the C library.  `Env.ofLocale`
builds the environment of the process locale from the primitive locale
queries of `Vi.Sys` (`mbtowc`, `towlower`, `iswctype`, …).
-/
import CODE.Vi.Basic
import CODE.Vi.CStr
import CODE.Vi.Sys

namespace Vi.Regex

/-! ### `regexec()` flags (regex.h:38-44) -/
/-- regex.h:38 start of string does not match `^`. -/
def REG_NOTBOL : Nat := 0x000001
/-- regex.h:39 end of string does not match `$` (never passed by ex; not implemented). -/
def REG_NOTEOL : Nat := 0x000002
/-- regex.h:44 do not match empty at start of string (never passed by ex; not implemented). -/
def REG_NONEMPTY : Nat := 0x000004

/-! ### `regcomp()` flags (regex.h:50-93) -/
def REG_OR : Nat := 0x0000001
def REG_PLUS : Nat := 0x0000002
def REG_QUEST : Nat := 0x0000004
def REG_BRACES : Nat := 0x0000008
def REG_PARENS : Nat := 0x0000010
def REG_ANCHORS : Nat := 0x0000020
def REG_NOBACKREF : Nat := 0x0000040
def REG_NOAUTOQUOTE : Nat := 0x0000080
def REG_EXTENDED : Nat :=
  REG_OR ||| REG_PLUS ||| REG_QUEST ||| REG_BRACES ||| REG_PARENS ||| REG_ANCHORS |||
  REG_NOBACKREF ||| REG_NOAUTOQUOTE
/-- regex.h:65 ignore case. -/
def REG_ICASE : Nat := 0x0000100
def REG_NOSUB : Nat := 0x0000200
def REG_NEWLINE : Nat := 0x0000400
def REG_ONESUB : Nat := 0x0000800
def REG_MTPARENFAIL : Nat := 0x0001000
def REG_MTPARENBAD : Nat := 0x0002000
/-- regex.h:77 accept `[m-a]` ranges as `[ma]`. -/
def REG_BADRANGE : Nat := 0x0004000
def REG_ODDRANGE : Nat := 0x0008000
def REG_SEPRANGE : Nat := 0x0010000
def REG_BKTQUOTE : Nat := 0x0020000
def REG_BKTEMPTY : Nat := 0x0040000
/-- regex.h:82 enable the `\<`, `\>` operators. -/
def REG_ANGLES : Nat := 0x0080000
def REG_ESCNL : Nat := 0x0100000
def REG_NLALT : Nat := 0x0200000
def REG_ESCSEQ : Nat := 0x0400000
/-- regex.h:86 allow `\` in `[]`s to quote next anything. -/
def REG_BKTESCAPE : Nat := 0x0800000
def REG_NOBRACES : Nat := 0x1000000
def REG_ADDITIVE : Nat := 0x2000000
def REG_NOI18N : Nat := 0x4000000
def REG_OLDESC : Nat := 0x8000000
def REG_AVOIDNULL : Nat := 0x10000000
def REG_OLDBRE : Nat := REG_BADRANGE ||| REG_ANGLES ||| REG_ESCNL
/-- re.h:92-94 internal flags kept in `re_flags`. -/
def REG_NFA : Nat := 0x20000000
def REG_DFA : Nat := 0x40000000
def REG_GOTBKT : Nat := 0x80000000

/-- The flags ex passes to `regcomp` (ex_re.c:929-933), without `REG_ICASE`. -/
def exCflags : Nat := REG_ANGLES ||| REG_BKTESCAPE ||| REG_BADRANGE

/-- The `regcomp` flags implemented by the Lean engine. -/
def supportedCflags : Nat := REG_ICASE ||| REG_ANGLES ||| REG_BKTESCAPE ||| REG_BADRANGE

/-! ### Error return values (regex.h:101-121) -/
/-- regex.h:101 `REG_ENOSYS` is `-1` in C. -/
def REG_ENOSYS : Int := -1
def REG_NOMATCH : Nat := 1
def REG_BADPAT : Nat := 2
def REG_ECOLLATE : Nat := 3
def REG_ECTYPE : Nat := 4
def REG_EEQUIV : Nat := 5
def REG_EBKTCHAR : Nat := 6
def REG_EESCAPE : Nat := 7
def REG_ESUBREG : Nat := 8
def REG_EBRACK : Nat := 9
def REG_EMPTYSUBBKT : Nat := 10
def REG_EMPTYPAREN : Nat := 11
def REG_NOPAT : Nat := 12
def REG_EPAREN : Nat := 13
def REG_EBRACE : Nat := 14
def REG_BADBR : Nat := 15
def REG_ERANGE : Nat := 16
def REG_ESPACE : Nat := 17
def REG_BADRPT : Nat := 18
def REG_BADESC : Nat := 19
def REG_ILLSEQ : Nat := 20
/-- Not a reference value: returned by `compile` for `cflags` outside
`supportedCflags` (the C library would behave differently; ex never passes
such flags). -/
def REG_EUNSUPPORTED : Nat := 255

/-! ### re.h limits -/
/-- re.h:96 `BRACE_INF` (`USHRT_MAX`). -/
def BRACE_INF : Nat := 65535
/-- re.h:97 `BRACE_MAX`. -/
def BRACE_MAX : Nat := 5100
/-- re.h:98 `BRACE_DFAMAX` — max amount for r.e. duplication. -/
def BRACE_DFAMAX : Nat := 255
/-- ex_tune.h `NBRA`: ex asks for `NBRA + 1` `regmatch_t`s. -/
def NBRA : Nat := 9

/-- regerror.c:36 `regerror` — the message text of an error code (without the
terminating NUL).  `err` is the C `int`. -/
def regerror (err : Int) : ByteArray :=
  let msgs : Array String := #[
    "feature not implemented",
    "",
    "regular expression failed to match",
    "invalid regular expression",
    "invalid collating element construct",
    "invalid character class construct",
    "invalid equivalence class construct",
    "invalid character in '[ ]' construct",
    "trailing \\ in pattern",
    "'\\digit' out of range",
    "'[ ]' imbalance",
    "empty nested '[ ]' construct",
    "empty '\\( \\)' or '( )'",
    "empty pattern",
    "'\\( \\)' or '( )' imbalance",
    "'\\{ \\} or '{ }' imbalance",
    "invalid '\\{ \\}' or '{ }'",
    "invalid endpoint in range",
    "out of regular expression memory",
    "invalid *, +, ?, \\{\\} or {} operator",
    "invalid escape sequence (e.g. \\0)",
    "illegal byte sequence"]
  if err < -1 || 20 < err then
    "unknown regular expression error".toUTF8
  else
    (msgs.getD (err + 1).toNat "").toUTF8

/-! ### Locale environment -/

/-- A wide character as UXRE holds it (`w_type`, a signed `int`): the
character code, or `-1` (`WEOF`) for a byte sequence `mbtowc` rejects. -/
abbrev WChar := Int

/-- The locale primitives the engine depends on.  UXRE's collation support is
stubbed out in the reference build (`stubs.c`: `libuxre_lc_collate` returns
an all-zero table, so `libuxre_collelem` always answers `ELEM_ENCODED`):
ranges, equivalence classes and collating symbols work on encoded values in
every locale, and no collation query is needed here. -/
structure Env where
  /-- `MB_CUR_MAX` at `regcomp` time. -/
  mbCurMax : Nat
  /-- `mbtowc(&wc, s + i, MB_LEN_MAX)` on the NUL terminated string `s`
  (bytes at and after `s.size` read as NUL): `n <<< 32 ||| wc` where `n` is
  the return value as a 32 bit two's complement number. -/
  mbtowc : ByteArray → Nat → UInt64
  /-- wcharm.h:57 `to_lower`: `towlower` if `MB_CUR_MAX > 1`, else `tolower`. -/
  toLower : WChar → WChar
  /-- wcharm.h:58 `to_upper`. -/
  toUpper : WChar → WChar
  /-- `wctype(name)`: `none` if the locale has no such class, else the
  membership test `iswctype(mb_cur_max == 1 ? btowc(wc) : (wint_t)wc, t)`. -/
  wctype : ByteArray → Option (WChar → Bool)
  /-- `iswalnum(mb_cur_max == 1 ? btowc(wc) : (wint_t)wc)` (word characters
  of `\<` and `\>`, together with `_`). -/
  isAlnum : WChar → Bool

instance : Inhabited Env :=
  ⟨{ mbCurMax := 1, mbtowc := fun _ _ => 0, toLower := id, toUpper := id,
     wctype := fun _ => none, isAlnum := fun _ => false }⟩

/-- Names of the twelve standard classes in the numbering of
`Sys.iswclassRaw`. -/
def stdClassNames : Array String :=
  #["print", "alpha", "alnum", "digit", "space", "upper", "lower", "punct", "cntrl",
    "graph", "xdigit", "blank"]

/-- The environment of the process locale.  The `Sys.Locale` token is the
evidence that `setlocale` has run. -/
def Env.ofLocale (loc : Sys.Locale) : Env :=
  let mb := loc.mbCurMax
  -- the `wint_t` handed to the `isw*` functions
  let conv : WChar → UInt32 := fun wc =>
    if mb == 1 then Sys.btowcRaw wc.toNat.toUInt32
    else if wc < 0 then 0xFFFFFFFF else wc.toNat.toUInt32
  { mbCurMax := mb
    mbtowc := fun b i => Sys.mbtowcRaw b i.toUSize 16
    toLower := fun wc =>
      if mb > 1 then
        if wc < 0 then wc else Int.ofNat (Sys.towlowerRaw wc.toNat.toUInt32).toNat
      else Int.ofNat (Sys.tolowerRaw wc.toNat.toUInt32).toNat
    toUpper := fun wc =>
      if mb > 1 then
        if wc < 0 then wc else Int.ofNat (Sys.towupperRaw wc.toNat.toUInt32).toNat
      else Int.ofNat (Sys.toupperRaw wc.toNat.toUInt32).toNat
    wctype := fun name =>
      match stdClassNames.findIdx? (fun n => n.toUTF8 == name) with
      | some id => some fun wc => Sys.iswclassRaw id.toUInt8 (conv wc)
      | none =>
        if Sys.iswctypeNameRaw name 0 == 2 then none
        else some fun wc => Sys.iswctypeNameRaw name (conv wc) == 1
    isAlnum := fun wc => Sys.iswclassRaw 2 (conv wc) }

/-- A locale independent environment equal to glibc's `C`/`POSIX` locale
(single byte, ASCII classes and case mapping, bytes `0x80..0xff` in no class).
Used by tests and proofs; the editor uses `Env.ofLocale`. -/
def Env.posix : Env :=
  let isUp : WChar → Bool := fun c => 65 ≤ c && c ≤ 90
  let isLo : WChar → Bool := fun c => 97 ≤ c && c ≤ 122
  let isDig : WChar → Bool := fun c => 48 ≤ c && c ≤ 57
  let isAl : WChar → Bool := fun c => isUp c || isLo c
  let isSp : WChar → Bool := fun c => c == 32 || (9 ≤ c && c ≤ 13)
  let isPr : WChar → Bool := fun c => 32 ≤ c && c ≤ 126
  let isGr : WChar → Bool := fun c => 33 ≤ c && c ≤ 126
  { mbCurMax := 1
    mbtowc := fun b i => if cget b i == 0 then 0 else ((1 : UInt64) <<< 32) ||| (cget b i).toUInt64
    toLower := fun c => if isUp c then c + 32 else c
    toUpper := fun c => if isLo c then c - 32 else c
    wctype := fun name =>
      match stdClassNames.findIdx? (fun n => n.toUTF8 == name) with
      | some 0 => some isPr
      | some 1 => some isAl
      | some 2 => some fun c => isAl c || isDig c
      | some 3 => some isDig
      | some 4 => some isSp
      | some 5 => some isUp
      | some 6 => some isLo
      | some 7 => some fun c => isGr c && !(isAl c || isDig c)
      | some 8 => some fun c => (0 ≤ c && c < 32) || c == 127
      | some 9 => some isGr
      | some 10 => some fun c => isDig c || (65 ≤ c && c ≤ 70) || (97 ≤ c && c ≤ 102)
      | some 11 => some fun c => c == 32 || c == 9
      | _ => none
    isAlnum := fun c => isAl c || isDig c }

/-- wcharm.h:56 `ISONEBYTE(ch)`. -/
@[inline] def Env.isOneByte (env : Env) (c : UInt8) : Bool :=
  c < 0x80 || env.mbCurMax == 1

/-- stubs.c:41 `libuxre_mb2wc(&wc, s)` for the character whose first byte is
at offset `i`: `(wc, n)` where `n` is the C return value (`len - 1` for a
valid character of `len` bytes, `0` for NUL, `-1` for an invalid sequence, in
which case `wc` is `WEOF = -1`). -/
@[inline] def Env.mb2wc (env : Env) (b : ByteArray) (i : Nat) : WChar × Int :=
  let r := env.mbtowc b i
  let n := (r >>> 32).toUInt32
  if n == 0 then (0, 0)
  else if n ≥ 0x80000000 then (-1, -1)
  else (Int.ofNat (r &&& 0xFFFFFFFF).toNat, Int.ofNat (n.toNat - 1))

/-- The ubiquitous
`wc = *s++; if (!ISONEBYTE(wc) && (i = libuxre_mb2wc(&wc, s)) > 0) s += i;`
— the character at offset `i` and the offset after it.  At the end of the
string (and at an embedded NUL) the character is `0`. -/
@[inline] def Env.nextc (env : Env) (b : ByteArray) (i : Nat) : WChar × Nat :=
  let c := cget b i
  if env.isOneByte c then (Int.ofNat c.toNat, i + 1)
  else
    let r := env.mbtowc b i
    let n := (r >>> 32).toUInt32
    if n == 0 then (0, i + 1)
    else if n ≥ 0x80000000 then (-1, i + 1)
    else (Int.ofNat (r &&& 0xFFFFFFFF).toNat, i + n.toNat)

end Vi.Regex
