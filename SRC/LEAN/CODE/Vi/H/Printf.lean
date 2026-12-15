/-
Header of `printf.c` — the editor's private `printf`, which prints through
`putchar` (so through the current `Putchar`/`Outchar` routines), and the type
of `printf`-style arguments used by every message function of the port
(`ex_printf`, `lprintf`, `error`, `serror`, `merror`, `smerror`, …).

Conversions implemented by the reference's `vprintf` (printf.c:114):
`%c`, `%s` (a NULL pointer prints "(null pointer)"), `%d %i %u` (and
`%D %U %I` = long), `%o %x %X` (`%O` = long), with the flags `-`, `0`, a
width and a precision (digits or `*`, which consume an `int` argument) and
the length modifiers `l`/`L` (long) and `h`/`H`.  Any other character after
`%` (including `%`) is printed as itself.  The conversions that occur in the
editor's own format strings are `%s %d %ld %c %o %4d %6d %%`.
-/
import CODE.Vi.Basic
import CODE.Vi.CStr
import CODE.Vi.Syntax

namespace Vi

/-- One variadic argument of a `printf`-style call.

The reference fetches arguments with `va_arg` according to the conversion
character, so the constructor does not have to "match" the C type exactly:
* `%d %i %u %o %x %X` and a `*` width/precision take `.int v` (or `.chr v`).
  Without `l` the value is taken as a C `int` (`%u %o %x`: `unsigned`), with
  `l` as a C `long` — the implementation truncates accordingly.
* `%c` takes `.chr v` (or `.int v`): the value is stored into a `char`
  (`buf[0] = va_arg(ap, int)`); nothing is printed when that byte is 0.
* `%s` takes `.str v` (the C string value, without NUL) or `.null` (a NULL
  `char *`, printed as "(null pointer)").

Passing a constructor of the wrong kind (e.g. `.str` for `%d`) or too few
arguments corresponds to undefined behaviour in C and is a programming error
of the port. -/
inductive FmtArg where
  /-- An `int`/`long` argument (`%d`, `%ld`, `%o`, `*`, …). -/
  | int (v : Int)
  /-- A `char *` argument for `%s`: the string value without the NUL. -/
  | str (v : ByteArray)
  /-- An `int` argument holding a character for `%c`. -/
  | chr (v : Int)
  /-- A NULL `char *` passed for `%s` (printf.c:217). -/
  | null
  deriving Inhabited

instance : Coe Int FmtArg := ⟨.int⟩
instance : Coe Nat FmtArg := ⟨fun n => .int n⟩
instance : Coe ByteArray FmtArg := ⟨.str⟩
instance : Coe (Option ByteArray) FmtArg := ⟨fun | some s => .str s | none => .null⟩

/-!
File-local, not declared (owned by `Vi.Printf`):
* `static int p_emit(char *s, char *send)` (printf.c:395) — sends the
  converted field to `putchar` with padding.
* `static int width, sign, fill` (printf.c:95) — field state shared between
  `vprintf` and `p_emit`.
-/

forward_decl ex_printf : (fmt : ByteArray) → (args : Array FmtArg) → ViM Int
/-- printf.c:102 `ex_printf(fmt, ...)` — formatted output through `putchar`
(see the module comment for the conversions).  `fmt` is the format string
value (never NULL at any call site); `args` are the variadic arguments in
order.  Result: the value `vprintf` returns (number of bytes of the format
and of the converted fields that were sent, padding included); almost every
caller ignores it, `numbline` (ex_put.c:283) subtracts it from `max`.
[original prototype: `int ex_printf(char *, ...)`] -/
add_decl_doc ex_printf

forward_decl vprintf : (fmt : ByteArray) → (args : Array FmtArg) → ViM Int
/-- printf.c:114 `vprintf(fmt, ap)` — the worker behind `ex_printf`,
`vlprintf`, `vmerror`; `args` plays the role of the `va_list`.  Characters of
the format are decoded with `nextc` and sent with `putchar`.  Result as for
`ex_printf`.  [original prototype: `int vprintf(const char *, va_list)`] -/
add_decl_doc vprintf

forward_decl p_dconv : (value : Int) → ByteArray
/-- printf.c:325 `p_dconv(value, buffer)` — convert the C `long` `value` to
decimal the way the reference does (leading "digit" developed by repeated
subtraction of `BIG`, so values ≥ 10·`BIG` yield a non-digit first byte;
see the source).  C writes the digits right-justified into
`buffer[1..MAXDIGS]` and returns a pointer to the first significant one; the
port returns exactly the bytes from that pointer up to (not including)
`buffer + MAXDIGS + 1`.  A caller that relies on the text placed directly
behind the digits (`vswitch`, ex_vops3.c:696: `macpush(p_dconv(num, mbuf), 1)`
with the macro text stored at `&mbuf[MAXDIGS + 1]`) appends that text to the
result.  Pure (no globals).  [original prototype: `char *p_dconv(long, char *)`] -/
add_decl_doc p_dconv

end Vi
