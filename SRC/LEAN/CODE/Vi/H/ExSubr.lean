/-
Header of `ex_subr.c` — "loads of miscellaneous subroutines" — plus the
pieces of the port that have no C file of their own and that every other
module needs:

* the signal layer of PORTING.md §5 (`setsig`, `pollsig`; the handler tag
  type `SigHandler` is defined in `Vi.G.Ex`, which is why this header imports
  that module);
* the multibyte/locale helpers of PORTING.md §6: the macros of ex.h
  (`nextc`, `colsc`, `skipleft`, `skipright`, `samechar`, `xis…`, `xto…`,
  `printable`), the functions they call (`mbtowi`, `widthok` of ex_io.c;
  `wskipleft`, `wskipright`, `wsamechar` of ex_vops3.c) and the C library
  `<ctype.h>`/`<wctype.h>`/`<wchar.h>` functions the reference calls
  directly;
* the C library's `errno`;
* the note on the memory allocator (`mapmalloc.c`), which has no header.

Conventions used by all ex-layer headers (`Vi.H.Ex*`, `Vi.H.Printf`)
* A C string *value* is a `ByteArray` without the NUL; nullable → `Option`.
* A pointer into `linebuf` that the reference may move one position before
  the buffer (`column(loc1 - 1)`, `qcolumn(linebuf - 1, …)`) is an `Int`
  offset (same convention as the visual-layer headers, see `Vi.H.ExV`);
  nullable → `Option Int`.  Generic "pointer into some buffer" parameters are
  a pair `(buf : ByteArray) (off : Nat)`; a returned pointer is the `Nat`
  offset into the same buffer.
* `line *` is a `Nat` index into the line table (`zero` = 0); nullable →
  `Option Nat`.  `line` (a temp-file address) is `Nat`.
* C `int` parameters/results that are strictly truth values are `Bool`
  (the original prototype is quoted in every doc comment); characters,
  counts, columns and return codes are `Int`.
* Functions that never return (`error`, `syserror`, `exitex`, …) are declared
  as `name_ : … → ViM Unit` with a polymorphic wrapper `name : … → ViM α`
  next to them; always call the wrapper.
* `struct termios` values are the raw bytes produced by `Sys.tcgetattr`, i.e.
  the type `Termios` of `Vi.G.Tty` (an abbreviation of `ByteArray`; the
  signatures say `ByteArray` so that the headers need not import that module).
-/
import CODE.Vi.Basic
import CODE.Vi.Sys
import CODE.Vi.CStr
import CODE.Vi.G.Ex
import CODE.Vi.H.Printf

namespace Vi

/-!
### Memory allocator (`mapmalloc.c`; `malloc.c` is not linked)

The frozen build links `mapmalloc.o`: `malloc`/`realloc`/`calloc`/`free` on
top of `mmap`, and `poolsbrk()` (mapmalloc.c:458), which is a no-op there.
None of these is declared in the port — the Lean runtime allocates.

* `poolsbrk(0)` in `main` (ex.c:294): nothing to port.
* `smalloc(size)` (ex_subr.c:1219: `malloc` or `error("no space")`) is **not
  declared**: every caller only needs a scratch buffer (`tagfind`, `compile`,
  `YANKreg`, the visual-layer line copies), which is an ordinary `ByteArray`/
  `Array` in the port.  `malloc` of the reference fails only when `mmap`
  fails, so "no space" is unreachable in the port — except in `vswitch`
  (ex_vops3.c:680), whose size is a count computed in 32-bit `int`: a
  wrapped negative size fails there and the error is raised in place.
* `grow` (ex_subr.c:1196) is declared below; its `realloc` failure branch
  (`synced(); error(msg)`) is likewise unreachable.
* The line table is **not** `malloc`ed: `fendcore = sbrk(0)` (ex.c:530) and
  `morelines()` extends it with `sbrk(pg * sizeof (line))`.  The port keeps
  the reference's bookkeeping exactly — `endcore = fendcore - 2` at start-up
  (so the very first `append` already calls `morelines`), increments of
  `pg = sysconf(_SC_PAGESIZE) / sizeof (line)` = 1024 lines — because
  `truedol >= endcore` and `more > endcore - truedol` decide when `morelines`
  is called and `markpr` tests `which <= endcore`.  `morelines` returns −1
  (→ "Out of memory@- too many lines in file", "Out of memory@saving lines
  for undo - try using ed") only when the simulated `sbrk` fails.  In the
  reference that is the kernel refusing to move the break (RLIMIT_DATA /
  address space exhaustion), not an editor limit; `Vi.ExSubr` models it with
  a file-static line-capacity limit (default: unlimited) that `morelines`
  checks before growing, so the error paths stay executable and testable.
-/

/-!
File-local, not declared (owned by `Vi.ExSubr`):
* `smalloc` — see the allocator note above.
* `static long pg` inside `morelines` (ex_subr.c:532).

Prototypes of ex_proto.h without a definition in the frozen build (nothing to
port): `onemt` (ex_proto.h:325; the SIGEMT handler is not compiled) and
`xwcwidth` (ex_proto.h:513; `colsc` calls `wcwidth` directly).
-/

/-! ### Globals defined in ex_subr.c (not in any header) -/

/-- ex_subr.c:88 `lastsc` — number of screen columns of the last character
counted by `qcount` (1 after a tab; > 1 for a multi-column character).
Read by `lcolumn` and by `normline` (ex_put.c:295).  C type `short`. -/
initialize lastsc : Cell Int ← Cell.new 0

/-- ex_subr.c:681 `vcntcol` — column counter of `qcount`/`qcolumn`; also set
and read by `numbline`/`normline` (ex_put.c:280, 295) and `vfindcol`.
C type `short`. -/
initialize vcntcol : Cell Int ← Cell.new 0

/-- The C library's `errno`.  `Sys` primitives return failures as `-errno`
instead of setting a global; ported code that calls a primitive whose failure
the reference later inspects through `errno` (`syserror`, `filioerr`,
`rop`: `errno == ENOENT`, `source`, `fileinit`: `errno = ENOTDIR`, …) stores
the positive errno value here, and saves/restores it wherever the C code
saves/restores `errno` (`oerrno`). -/
initialize errno : Cell Int ← Cell.new 0

/-- `isatty(fd)` as the reference calls it: glibc's `isatty` is `tcgetattr`,
which stores ENOTTY (EBADF for a closed descriptor) into `errno` when `fd` is
not a terminal and leaves `errno` alone when it is.  Every call site of the
reference's `isatty` (ex.c:571, ex_cmds.c:973, ex_io.c:439, 679, 906,
ex_get.c:276) goes through here, so that the stale value a later
`strerror(errno)` prints is the same (fix29: `:so`, `:w` of an existing file,
`.exrc`/EXINIT start-up in ex mode report ENOTTY on a later short write). -/
def c_isatty (fd : UInt32) : IO Bool := do
  let r ← Sys.isattyRc fd
  if r == 1 then
    return true
  if r < 0 then
    errno.set (-r).toInt
  return false

/-! ### Signals (PORTING.md §5) -/

forward_decl setsig : (signum : UInt32) → (handler : SigHandler) → ViM SigHandler
/-- ex.c:219 `setsig(signum, handler)` — what the reference's `signal(a, b)`
macro (ex.h:158) expands to: install `handler` for signal `signum`
(`Sys.SIGINT` …) and return the previous disposition.  `SigHandler` is the
tag type of `Vi.G.Ex` (`shand`).  The C function returns `SIG_ERR` when
`sigaction` fails; that cannot happen for the signals the editor uses, no
caller tests for it, and there is no tag for it.
In the port the native layer only records the arrival of a caught signal;
`setsig` remembers the tag per signal and sets the native disposition
(`Sys.signal` with `handler.toSigMode`), `pollsig` later runs the handler.
The SA_RESTART/SA_INTERRUPT distinction of the C code (`SIGALRM` interrupts
system calls, all other signals restart them) is part of the contract of the
native layer.  The `forward_impl` is provided by `Vi.ExSubr` together with
`pollsig` (they share the handler table), although the C definition lives in
ex.c.  [original prototype: `shand setsig(int, shand)`] -/
add_decl_doc setsig

forward_decl pollsig : ViM Unit
/-- Poll point (PORTING.md §5; no C counterpart): for every caught signal
that has arrived since the last poll (`Sys.sigAny`/`Sys.sigTake`) run the
handler currently installed with `setsig` — `onhup`, `onintr`, `onsusp`,
`vintr`, `onwinch`, `trapalarm` — in the main thread, with the signal number
as argument.  Handlers may throw (`onintr` → `error`, `onhup` → `exitex`),
so `pollsig` may not return.  Provided by `Vi.ExSubr`. -/
add_decl_doc pollsig

/-! ### C library character classification (current `LC_CTYPE` locale)

The reference calls these `<ctype.h>`/`<wctype.h>`/`<wchar.h>` functions
directly.  They are provided once by `Vi.ExSubr` on top of the `Sys` locale
primitives.  All of them are `ViM` actions because they depend on the locale
installed by `setlocale` at start-up (they must never be evaluated before).
The single-byte functions are defined by C for `EOF` and `0..255` only: for
`EOF` (−1) the predicates are false and the conversions return their
argument; any other argument outside `0..255` is undefined behaviour in C
(record a decision in docs/DECISIONS.md if a call site can reach it). -/

/-- `isdigit(c)` — true exactly for `'0'..'9'` in every locale, hence pure. -/
@[inline] def isdigit (c : Int) : Bool := 48 ≤ c && c ≤ 57

forward_decl isalpha : (c : Int) → ViM Bool
/-- C library `isalpha(c)` (single byte, current locale). -/
add_decl_doc isalpha

forward_decl isalnum : (c : Int) → ViM Bool
/-- C library `isalnum(c)` (single byte, current locale). -/
add_decl_doc isalnum

forward_decl isspace : (c : Int) → ViM Bool
/-- C library `isspace(c)` (single byte, current locale). -/
add_decl_doc isspace

forward_decl isupper : (c : Int) → ViM Bool
/-- C library `isupper(c)` (single byte, current locale). -/
add_decl_doc isupper

forward_decl islower : (c : Int) → ViM Bool
/-- C library `islower(c)` (single byte, current locale). -/
add_decl_doc islower

forward_decl isprint : (c : Int) → ViM Bool
/-- C library `isprint(c)` (single byte, current locale). -/
add_decl_doc isprint

forward_decl toupper : (c : Int) → ViM Int
/-- C library `toupper(c)` (single byte, current locale). -/
add_decl_doc toupper

forward_decl tolower : (c : Int) → ViM Int
/-- C library `tolower(c)` (single byte, current locale). -/
add_decl_doc tolower

forward_decl iswprint : (c : Int) → ViM Bool
/-- C library `iswprint(c)` for the wide character `c`. -/
add_decl_doc iswprint

forward_decl iswspace : (c : Int) → ViM Bool
/-- C library `iswspace(c)` for the wide character `c`. -/
add_decl_doc iswspace

forward_decl iswupper : (c : Int) → ViM Bool
/-- C library `iswupper(c)` for the wide character `c`. -/
add_decl_doc iswupper

forward_decl iswlower : (c : Int) → ViM Bool
/-- C library `iswlower(c)` for the wide character `c`. -/
add_decl_doc iswlower

forward_decl towupper : (c : Int) → ViM Int
/-- C library `towupper(c)` for the wide character `c`. -/
add_decl_doc towupper

forward_decl towlower : (c : Int) → ViM Int
/-- C library `towlower(c)` for the wide character `c`. -/
add_decl_doc towlower

forward_decl wcwidth : (c : Int) → ViM Int
/-- C library `wcwidth(c)`: number of screen columns of the wide character
`c`, −1 if it is not printable, 0 for NUL/combining characters. -/
add_decl_doc wcwidth

forward_decl wctomb : (wc : Int) → ViM (Int × ByteArray)
/-- C library `wctomb(mb, wc)`: result `(n, bytes)` where `n` is the C return
value (the number of bytes stored, −1 if `wc` cannot be represented) and
`bytes` are the `n` bytes written to `mb` (empty when `n ≤ 0`). -/
add_decl_doc wctomb

forward_decl mbtowc : (s : ByteArray) → (off : Nat) → (n : Nat) → ViM (Int × Int)
/-- C library `mbtowc(&wc, s + off, n)` on the buffer `s` (bytes at or past
the end of `s` read as NUL): result `(i, wc)` with the C return value `i`
(byte length of the character, 0 for a NUL, −1 for an invalid or incomplete
sequence) and the decoded wide character (meaningful for `i ≥ 0` only). -/
add_decl_doc mbtowc

/-! ### Multibyte helpers (ex.h macros and their functions)

`mb_cur_max`, `TRIM`, `QUOTE`, `INVBIT`, `MULTICOL` are globals/constants of
ex.h (`Vi.G.Ex`).  A character with flag bits is an `Int`. -/

forward_decl mbtowi : (s : ByteArray) → (off : Nat) → (n : Nat) → ViM (Int × Int)
/-- ex_io.c:984 `mbtowi(&c, s + off, n)` — decode one character of the buffer
`s` starting at byte offset `off`, looking at no more than `n` bytes (callers
pass `mb_cur_max`).  Result `(i, c)`: if `mbtowc` succeeds (`≥ 0`), the
character passes `widthok` and has none of the bits `0x70000000`, then `c` is
the wide character and `i` the `mbtowc` result (0 for a NUL byte); otherwise
`c = (byte at off) ||| INVBIT` and `i = 1`.  Never returns a negative `i`.
Implemented by `Vi.ExIo`.
[original prototype: `int mbtowi(int *c, const char *s, size_t n)`] -/
add_decl_doc mbtowi

forward_decl widthok : (c : Int) → ViM Bool
/-- ex_io.c:1000 `widthok(c)` — may the wide character `c` be displayed:
always true outside open/visual, `wcwidth(c) <= 2` when `inopen` is nonzero.
Implemented by `Vi.ExIo`.  [original prototype: `int widthok(int c)`] -/
add_decl_doc widthok

forward_decl nextc : (s : ByteArray) → (off : Nat) → ViM (Int × Nat)
/-- ex.h:549 macro `nextc(c, s, n)` — fetch the character of buffer `s` at
byte offset `off`.  Result `(c, n)`: the character and the number of bytes it
occupies (always ≥ 1, also for the terminating NUL, for which `c = 0`).
Single-byte locale, or a byte without the 0200 bit: `c` = that byte, `n = 1`.
Otherwise `mbtowi(&c, s, mb_cur_max)`: `n` is its result, or 1 when that is
0; an undecodable byte gives `c = byte ||| INVBIT`, `n = 1`. -/
add_decl_doc nextc

forward_decl colsc : (c : Int) → ViM Int
/-- ex.h:553 macro `colsc(c)` — screen columns of character `c`: 1 in a
single-byte locale or for `c < 0200`, else `wcwidth(c)` (which is −1 for
non-printable characters; callers strip flag bits first). -/
add_decl_doc colsc

forward_decl wskipleft : (buf : ByteArray) → (lp : Nat) → (pos : Nat) → ViM Int
/-- ex_vops3.c:704 `wskipleft(lp, pos)` — both arguments are byte offsets into
the same buffer `buf`, `lp` the start of the line and `pos` a position in it:
walk with `nextc` from `lp` (at least one step) until reaching or passing
`pos` and return minus the byte length of the last character stepped over,
i.e. the (negative) distance from `pos` to the start of the character before
it.  Implemented by `Vi.ExVops3`.
[original prototype: `int wskipleft(char *, char *)`] -/
add_decl_doc wskipleft

forward_decl wskipright : (buf : ByteArray) → (line : Nat) → (pos : Nat) → ViM Int
/-- ex_vops3.c:716 `wskipright(line, pos)` — byte length of the character at
offset `pos` of `buf` (the `n` of `nextc`); `line` is unused.  Implemented by
`Vi.ExVops3`.  [original prototype: `int wskipright(char *, char *)`] -/
add_decl_doc wskipright

forward_decl wsamechar : (buf : ByteArray) → (cp : Nat) → (d : Int) → ViM Bool
/-- ex_vops3.c:726 `wsamechar(cp, d)` — is the character at offset `cp` of
`buf`, decoded with `mbtowi(…, mb_cur_max)`, equal to `d`.  Implemented by
`Vi.ExVops3`.  [original prototype: `int wsamechar(char *, int)`] -/
add_decl_doc wsamechar

forward_decl skipleft : (buf : ByteArray) → (l : Nat) → (p : Nat) → ViM Int
/-- ex.h:554 macro `skipleft(l, p)` — distance (negative) from offset `p` of
`buf` to the start of the previous character, `l` being the offset of the
line start: −1 unless `mb_cur_max > 1` and (the byte at `p` has the 0200 bit,
or `p > l` and the byte at `p − 1` has it), in which case
`wskipleft(l, p)`.  Typical use: `cursor += skipleft(linebuf, cursor)`.
Both offsets refer to the one buffer `buf`; the one call site of the
reference that passes pointers into two different buffers
(ex_vops2.c:531, `skipleft(ogcursor, cursor)`) has to be resolved by its
porter. -/
add_decl_doc skipleft

forward_decl skipright : (buf : ByteArray) → (l : Nat) → (p : Nat) → ViM Int
/-- ex.h:556 macro `skipright(l, p)` — byte length of the character at offset
`p` of `buf`: 1 unless `mb_cur_max > 1`, `p >= l` and the byte at `p` has the
0200 bit, in which case `wskipright(l, p)`. -/
add_decl_doc skipright

forward_decl samechar : (buf : ByteArray) → (cp : Nat) → (c : Int) → ViM Bool
/-- ex.h:558 macro `samechar(cp, c)` — is the character at offset `cp` of
`buf` equal to `c`: byte comparison (`(*cp & 0377) == c`) unless
`mb_cur_max > 1` and the byte has the 0200 bit, then `wsamechar(cp, c)`. -/
add_decl_doc samechar

forward_decl xisdigit : (c : Int) → ViM Bool
/-- ex.h:560 macro `xisdigit(c)` — `iswdigit` if `mb_cur_max > 1`, else
`isdigit`. -/
add_decl_doc xisdigit

forward_decl xisalpha : (c : Int) → ViM Bool
/-- ex.h:561 macro `xisalpha(c)` — `iswalpha` if `mb_cur_max > 1`, else
`isalpha`. -/
add_decl_doc xisalpha

forward_decl xisalnum : (c : Int) → ViM Bool
/-- ex.h:562 macro `xisalnum(c)` — `iswalnum` if `mb_cur_max > 1`, else
`isalnum`. -/
add_decl_doc xisalnum

forward_decl xisspace : (c : Int) → ViM Bool
/-- ex.h:563 macro `xisspace(c)` — `iswspace` if `mb_cur_max > 1`, else
`isspace`. -/
add_decl_doc xisspace

forward_decl xisupper : (c : Int) → ViM Bool
/-- ex.h:564 macro `xisupper(c)` — `iswupper` if `mb_cur_max > 1`, else
`isupper`. -/
add_decl_doc xisupper

forward_decl xislower : (c : Int) → ViM Bool
/-- ex.h:565 macro `xislower(c)` — `iswlower` if `mb_cur_max > 1`, else
`islower`. -/
add_decl_doc xislower

forward_decl xtolower : (c : Int) → ViM Int
/-- ex.h:566 macro `xtolower(c)` — `towlower` if `mb_cur_max > 1`, else
`tolower`. -/
add_decl_doc xtolower

forward_decl xtoupper : (c : Int) → ViM Int
/-- ex.h:567 macro `xtoupper(c)` — `towupper` if `mb_cur_max > 1`, else
`toupper`. -/
add_decl_doc xtoupper

forward_decl printable : (c : Int) → ViM Bool
/-- ex.h:344 macro `printable(c)` — `(c & INVBIT) == 0` and `iswprint(c & TRIM)`
(`mb_cur_max > 1`) resp. `isprint(c & TRIM)`. -/
add_decl_doc printable

/-! ### ex_subr.c — pure helpers (defined here) -/

/-- ex_subr.c:95 `any(c, s)` — does the character `c` occur in the C string
`s`.  As in C the bytes of `s` are compared as (signed) `char`s: a byte
≥ 0200 of `s` only matches the negative value `byte − 256`, never a positive
`c`.  The scan stops at the first NUL.
[original prototype: `int any(int, register char *)`] -/
def any (c : Int) (s : ByteArray) : Bool := Id.run do
  for b in s do
    if b == 0 then
      return false
    let x : Int := if b ≥ 128 then (b.toNat : Int) - 256 else (b.toNat : Int)
    if x == c then
      return true
  return false

/-- ex_subr.c:169 `lcpy(dst, src, dstsize)` — the editor's `strlcpy`: the C
string that `dst` holds afterwards, i.e. `src` (up to its first NUL)
truncated to `dstsize − 1` bytes.  The caller stores the result
(`file.set (lcpy (← savedfile.get) FNSIZE)`).  With `dstsize = 0` C leaves
`dst` untouched (no call site does that).  The C return value (`strlen(src)`,
counted only up to `dstsize`) is unused everywhere.
[original prototype: `size_t lcpy(char *, const char *, size_t)`] -/
def lcpy (src : ByteArray) (dstsize : Nat) : ByteArray :=
  let srclen := cstrlenFrom src 0
  src.extract 0 (if srclen < dstsize then srclen else dstsize - 1)

/-- ex_subr.c:195 `lcat(dst, src, dstsize)` — the editor's `strlcat`, as far
as the bytes it copies are concerned: the old `dst` followed by as much of
`src` as fits into a buffer of `dstsize` bytes including a NUL.

REF-BUG (ex_subr.c:202 and 216): the reference advances `dst` by `dstlen`
(`dst += dstlen`) and afterwards stores the terminator at
`dst[dstlen + copylen]`, i.e. at offset `2*dstlen + copylen` of the buffer —
`dstlen` bytes *behind* the end of the appended text.  The `dstlen` bytes in
between keep whatever the buffer held before and belong to the resulting C
string up to the first NUL among them.  This function returns the result for
a buffer whose byte directly behind the appended text is NUL (true when the
buffer never held a longer string); `lcatRaw` below is the exact operation on
a memory image of the destination.  The three callers of the reference:
ex_cmdsub.c:477 (`linebuf`: bytes of longer lines fetched earlier end up in
the line being put), ex_cmdsub.c:740 (the stack buffer `cmdbuf2`) and
ex_vget.c:734 (`vmacbuf`).  The C return value is unused everywhere.
[original prototype: `size_t lcat(char *, const char *, size_t)`] -/
def lcat (dst src : ByteArray) (dstsize : Nat) : ByteArray :=
  let dstlen := min (cstrlenFrom dst 0) dstsize
  let room := dstsize - dstlen
  let srclen := cstrlenFrom src 0
  dst.extract 0 dstlen ++ src.extract 0 (if srclen < room then srclen else room - 1)

/-- ex_subr.c:195 `lcat(dst, src, dstsize)` exactly as the frozen reference
executes it (see the REF-BUG note at `lcat`), on a memory image of the
destination buffer: `img` holds the bytes of the buffer from its start (bytes
behind the end of the `ByteArray` are NUL — never-written, zero-initialised
memory), `src` is the C string appended.  Result: the image afterwards (it
may contain NULs; the C string in the buffer is `cstr` of it).  Steps of the
C code: `dstlen` = length of the string in `dst` (at most `dstsize`);
`copylen` = `strlen(src)` if that is below `dstsize - dstlen`, else
`dstsize - dstlen - 1` (0 if no room); `memcpy(dst + dstlen, src, copylen)`;
if `dstsize != 0`, a NUL at offset `2*dstlen + copylen`.  UB note: for
`2*dstlen + copylen >= dstsize` that NUL is stored behind the buffer in C;
here it is not stored (the image then simply ends behind the copied text or
runs on into older bytes, as the C string does). -/
def lcatRaw (img src : ByteArray) (dstsize : Nat) : ByteArray := Id.run do
  let dstlen := min (cstrlenFrom img 0) dstsize
  let room := dstsize - dstlen
  let srclen := min (cstrlenFrom src 0) room
  let copylen := if srclen < room then srclen else room - 1
  let mut r := img
  while r.size < dstlen + copylen do
    r := r.push 0
  r := src.copySlice 0 r dstlen copylen
  let z := dstlen + dstlen + copylen
  if dstsize != 0 && z < dstsize && z < r.size then
    r := r.set! z 0
  return r

/-- ex_subr.c:240 `ctlof(c)` — the character printed after `^` for the
control character `c`: `'?'` for DELETE (0177), else `c | ('A' - 1)`.
[original prototype: `int ctlof(int)`] -/
@[inline] def ctlof (c : Int) : Int := if c == DELETE then 63 else c ||| (64 : Int)

/-- ex_subr.c:314 `getn(cp)` — value of the decimal number that makes up the
whole C string `cp`; 0 if anything follows the digits (and for an empty
string).  Not called by the reference.
[original prototype: `int getn(register char *)`] -/
def getn (cp : ByteArray) : Int := Id.run do
  let mut i : Int := 0
  let mut k := 0
  while isdigit (cgetI cp k) do
    i := i * 10 + cgetI cp k - 48
    k := k + 1
  return if cget cp k != 0 then 0 else i

/-- ex_subr.c:402 `lineno(a)` — the line number of line-table address `a`:
`a - zero`, and `zero` is index 0 of the line table in the port.
[original prototype: `int lineno(line *)`] -/
@[inline] def lineno (a : Int) : Int := a

/-- ex_subr.c:441 `markreg(c)` — map a mark name to its register character:
`'z' + 1` for `'` and `` ` `` (the previous-context mark), `c` itself for
`a`–`z`, 0 for anything else.  [original prototype: `int markreg(register int)`] -/
@[inline] def markreg (c : Int) : Int :=
  if c == 39 || c == 96 then 123 else if 97 ≤ c && c ≤ 122 then c else 0

/-- ex_subr.c:674 `plural(i)` — `""` for 1, `"s"` otherwise.
[original prototype: `char *plural(long)`] -/
def plural (i : Int) : ByteArray := if i == 1 then ByteArray.empty else (b!"s")

/-- ex_subr.c:854 `strend(cp)` — offset of the terminating NUL of the C string
that starts at offset `off` of `buf` (for a whole-buffer string:
`strend buf` = its length).  [original prototype: `char *strend(register char *)`] -/
@[inline] def strend (buf : ByteArray) (off : Nat := 0) : Nat := off + cstrlenFrom buf off

/-! ### ex_subr.c — declarations -/

forward_decl backtab : (i : Int) → ViM Int
/-- ex_subr.c:106 `backtab(i)` — the column one `shiftwidth` stop to the left
of column `i` (never below 0).  [original prototype: `int backtab(register int)`] -/
add_decl_doc backtab

forward_decl change : ViM Unit
/-- ex_subr.c:120 `change()` — note that the buffer was modified: `tchng++`,
`chng = tchng`, `fixedzero = 0`.  [original prototype: `void change(void)`] -/
add_decl_doc change

forward_decl column : (cp : Option Int) → ViM Int
/-- ex_subr.c:135 `column(cp)` — number of screen columns occupied by printing
`linebuf` through the character at byte offset `cp` (inclusive), computed by
`qcolumn(cp, NULL)`.  `cp` may be −1 (the reference passes `loc1 - 1`,
`cursor - 1`, …: "before the first character", result = the columns of the
line-number prefix only); `none` is `NOSTR` and stands for
`&linebuf[LBSIZE - 2]`, i.e. the whole line.
[original prototype: `int column(register char *)`] -/
add_decl_doc column

forward_decl lcolumn : (cp : Option Int) → ViM Int
/-- ex_subr.c:144 `lcolumn(cp)` — `column(cp) - (lastsc - 1)`: the column of
the *first* cell of the (possibly multi-column) character at offset `cp` of
`linebuf`.  [original prototype: `int lcolumn(register char *)`] -/
add_decl_doc lcolumn

forward_decl comment : ViM Unit
/-- ex_subr.c:154 `comment()` — skip command input to the end of the line
(eats the newline; an `EOF` is pushed back with `ungetchar`).
[original prototype: `void comment(void)`] -/
add_decl_doc comment

forward_decl copyw : (to : Nat) → (from_ : Nat) → (size : Int) → ViM Unit
/-- ex_subr.c:222 `copyw(to, from, size)` — copy `size` line-table entries
from index `from_` to index `to`, ascending (for moving down); nothing if
`size ≤ 0`.  [original prototype: `void copyw(register line *, register line *, register int)`] -/
add_decl_doc copyw

forward_decl copywR : (to : Nat) → (from_ : Nat) → (size : Int) → ViM Unit
/-- ex_subr.c:232 `copywR(to, from, size)` — like `copyw` but copying from the
highest entry downwards (for moving up).
[original prototype: `void copywR(register line *, register line *, register int)`] -/
add_decl_doc copywR

forward_decl dingdong : ViM Unit
/-- ex_subr.c:247 `dingdong()` — visible bell (`putpad(VB)`) if the terminal
has one, else an audible bell (`putch('\207')`) if `errorbells` is set.
[original prototype: `void dingdong(void)`] -/
add_decl_doc dingdong

forward_decl fixindent : (indent : Int) → ViM Int
/-- ex_subr.c:257 `fixindent(indent)` — canonicalise the leading white space
of `genbuf` into tabs and spaces (or empty `genbuf` if it is all white, has
exactly `indent` columns and `linebuf` is empty); result: the indent of
`genbuf` in columns.  [original prototype: `int fixindent(int)`] -/
add_decl_doc fixindent

forward_decl filioerr_ : (cp : ByteArray) → ViM Unit
/-- ex_subr.c:273 `filioerr(cp)` — raw entry, never returns; use `filioerr`. -/
add_decl_doc filioerr_

/-- ex_subr.c:273 `filioerr(cp)` — print the file name `cp` in quotes
(`lprintf("\"%s\"", cp)`) and then fail with `syserror()` for the `errno`
that was current on entry (`Vi.errno`).  Never returns.
[original prototype: `void filioerr(char *)`] -/
@[inline] def filioerr {α : Type} (cp : ByteArray) : ViM α := do
  filioerr_ cp
  throw Unwind.reset

forward_decl genindent : (indent : Int) → ViM Nat
/-- ex_subr.c:283 `genindent(indent)` — store white space for `indent` columns
(tabs every `tabstop`, then spaces) at the start of `genbuf`, without a
terminating NUL; result: the offset into `genbuf` just behind it (C returns
that pointer; callers continue writing there or store a NUL).
[original prototype: `char *genindent(register int)`] -/
add_decl_doc genindent

forward_decl getDOT : ViM Unit
/-- ex_subr.c:295 `getDOT()` — `getline(*dot)`: fetch the current line into
`linebuf`.  [original prototype: `void getDOT(void)`] -/
add_decl_doc getDOT

forward_decl getmark : (c : Int) → ViM (Option Nat)
/-- ex_subr.c:302 `getmark(c)` — the line (index into the line table) that
carries the mark with register character `c` (`'a'..'z'`, or `'z' + 1` for
the previous-context mark, as returned by `markreg`); `none` (C: NULL) when
no line of the buffer has it.  [original prototype: `line *getmark(register int)`] -/
add_decl_doc getmark

forward_decl ignnEOF : ViM Unit
/-- ex_subr.c:326 `ignnEOF()` — read one command character: push it back if
it is `EOF`, skip a comment if it is `"`, otherwise discard it.
[original prototype: `void ignnEOF(void)`] -/
add_decl_doc ignnEOF

forward_decl is_white : (c : Int) → ViM Bool
/-- ex_subr.c:337 `is_white(c)` — `isspace(c & 0377)` but not `\n`, `\r`,
`\f`, `\v` (so: blank, tab and whatever else the locale calls a space).
[original prototype: `int is_white(int)`] -/
add_decl_doc is_white

forward_decl junk : (c : Int) → ViM Bool
/-- ex_subr.c:349 `junk(c)` — should the input character `c` be discarded
(the `beautify` option): false if `c` is nonzero and the option is off;
otherwise false for printable characters and for `\t`, `\n`, `\f`, true for
everything else.  A NUL (`c == 0`) is therefore junk regardless of the
option.
[original prototype: `int junk(register int)`] -/
add_decl_doc junk

forward_decl killed : ViM Unit
/-- ex_subr.c:373 `killed()` — `killcnt(addr2 - addr1 + 1)`.
[original prototype: `void killed(void)`] -/
add_decl_doc killed

forward_decl killcnt : (cnt : Int) → ViM Unit
/-- ex_subr.c:380 `killcnt(cnt)` — report "`cnt` lines <Command>ed" if notable
(in open/visual only record `notecnt`, `notenam`, `notesgn`).
[original prototype: `void killcnt(register int)`] -/
add_decl_doc killcnt

forward_decl lineDOL : ViM Int
/-- ex_subr.c:409 `lineDOL()` — line number of the last line (`lineno(dol)`).
[original prototype: `int lineDOL(void)`] -/
add_decl_doc lineDOL

forward_decl lineDOT : ViM Int
/-- ex_subr.c:416 `lineDOT()` — line number of the current line.
[original prototype: `int lineDOT(void)`] -/
add_decl_doc lineDOT

forward_decl markDOT : ViM Unit
/-- ex_subr.c:423 `markDOT()` — `markpr(dot)`.
[original prototype: `void markDOT(void)`] -/
add_decl_doc markDOT

forward_decl markpr : (which : Nat) → ViM Unit
/-- ex_subr.c:430 `markpr(which)` — set the previous-context mark (`''`) to
line-table index `which` (and its column `ncols` to `cursor` in open/visual);
no-op inside a global outside open/visual or when `which > endcore`.
[original prototype: `void markpr(line *)`] -/
add_decl_doc markpr

forward_decl mesg : (str : ByteArray) → ViM ByteArray
/-- ex_subr.c:458 `mesg(str)` — decode a terse/verbose message:
`xxx@yyy` → `xxx` (terse) or `xxx yyy`; `xxx|yyy` → `xxx` (terse) or `yyy`.
C copies `str` into `genbuf`, edits it there and returns a pointer into
`genbuf`; the port must leave `genbuf` in the same state (the edited copy)
and returns the selected C string as a value.
[original prototype: `char *mesg(register char *)`] -/
add_decl_doc mesg

forward_decl merror1 : (seekpt : ByteArray) → ViM Unit
/-- ex_subr.c:483 `merror1(seekpt)` — copy the message text `seekpt` into
`linebuf` (`lcpy(linebuf, seekpt, LBSIZE)`).  The C parameter is an
`intptr_t` that is the message's address (a relic of the error-message file).
[original prototype: `void merror1(intptr_t)`] -/
add_decl_doc merror1

forward_decl vmerror : (seekpt : Option ByteArray) → (args : Array FmtArg) → ViM Unit
/-- ex_subr.c:497 `vmerror(seekpt, ap)` — print the message `seekpt` (a
`printf` format in terse/verbose notation) with arguments `args`, in standout
if the terminal can: `merror1`, a leading `\n` is output with `putnl`, clear
to end of line in open/visual, `vprintf(mesg(...), ap)`.  Clobbers `linebuf`
and `genbuf`.  `none` (NULL): no-op.
[original prototype: `void vmerror(char *, va_list)`] -/
add_decl_doc vmerror

forward_decl merror : (cp : Option ByteArray) → (args : Array FmtArg) → ViM Unit
/-- ex_subr.c:517 `merror(cp, ...)` — `vmerror` with variadic arguments; does
not raise an error (returns normally).  `none` (NULL): no-op.
[original prototype: `void merror(char *, ...)`] -/
add_decl_doc merror

forward_decl morelines : ViM Int
/-- ex_subr.c:529 `morelines()` — make room for more lines in the line table:
`endcore += pg` (`pg` = page size / `sizeof (line)` = 1024); result 0, or −1
when the core cannot be extended (see the allocator note at the top of this
file).  [original prototype: `int morelines(void)`] -/
add_decl_doc morelines

forward_decl nonzero : ViM Unit
/-- ex_subr.c:553 `nonzero()` — error "Nonzero address required@on this
command" if `addr1 == zero` (after `notempty()`).
[original prototype: `void nonzero(void)`] -/
add_decl_doc nonzero

forward_decl notable : (i : Int) → ViM Bool
/-- ex_subr.c:564 `notable(i)` — is a change of `i` lines worth a message:
not `hush`, not in a global, and `i > value(REPORT)`.
[original prototype: `int notable(int)`] -/
add_decl_doc notable

forward_decl notempty : ViM Unit
/-- ex_subr.c:572 `notempty()` — error "No lines@in the buffer" if
`dol == zero`.  [original prototype: `void notempty(void)`] -/
add_decl_doc notempty

forward_decl netchHAD : (cnt : Int) → ViM Unit
/-- ex_subr.c:581 `netchHAD(cnt)` — `netchange(lineDOL() - cnt)`: report the
net change given the line count `cnt` before the command.
[original prototype: `void netchHAD(int)`] -/
add_decl_doc netchHAD

forward_decl netchange : (i : Int) → ViM Unit
/-- ex_subr.c:588 `netchange(i)` — report "`|i|` more/fewer lines in file
after <Command>" if notable (in open/visual record it in `notecnt`,
`notenam`, `notesgn`).  [original prototype: `void netchange(register int)`] -/
add_decl_doc netchange

forward_decl printof : (c : Int) → ViM Int
/-- ex_subr.c:613 `printof(c)` — print (through `normchar`) all but the last
character of the escape sequence for the unprintable character `c` (`^X`,
`\ooo`; a multibyte character byte by byte) and return that last character,
which the caller prints.  [original prototype: `int printof(int)`] -/
add_decl_doc printof

forward_decl putmark : (addr : Nat) → ViM Unit
/-- ex_subr.c:652 `putmark(addr)` — `putmk1(addr, putline())`: write `linebuf`
to the temp file and make line-table entry `addr` refer to it.
[original prototype: `void putmark(line *)`] -/
add_decl_doc putmark

forward_decl putmk1 : (addr : Nat) → (n : Nat) → ViM Unit
/-- ex_subr.c:659 `putmk1(addr, n)` — replace the temp-file address of
line-table entry `addr` by `n` (keeping the entry's global-mark bit) and
retarget every mark (`names`) that referred to the old address.
[original prototype: `void putmk1(register line *, int)`] -/
add_decl_doc putmk1

forward_decl qcolumn : (lim : Option Int) → (gp : Option ByteArray) → ViM Int
/-- ex_subr.c:684 `qcolumn(lim, gp)` — screen columns needed to print
`linebuf` through the character at byte offset `lim` (inclusive; the line is
cut temporarily behind that character) followed by the C string `gp`, counted
by printing with `Outchar = qcount` through `pline`.  `lim = none` (NULL):
the whole of `linebuf`; `lim < 0` (C: `lim < linebuf`): nothing of the line
(only what `pline` prints before it, e.g. the line number).  `gp = none`:
nothing appended (every non-NULL `gp` of the reference is `genbuf`).
Leaves the count in `vcntcol` too.
[original prototype: `int qcolumn(register char *, register char *)`] -/
add_decl_doc qcolumn

forward_decl qcount : (c : Int) → ViM Int
/-- ex_subr.c:715 `qcount(c)` — the `Outchar` routine that only counts
columns into `vcntcol` (tab stops, multi-column characters and their filler
at the right margin `WCOLS`), recording the width in `lastsc`; returns `c`.
[original prototype: `int qcount(int)`] -/
add_decl_doc qcount

forward_decl reverse : (a1 : Nat) → (a2 : Nat) → ViM Unit
/-- ex_subr.c:734 `reverse(a1, a2)` — reverse the line-table entries with
indices in `[a1, a2)`.  [original prototype: `void reverse(register line *, register line *)`] -/
add_decl_doc reverse

forward_decl save : (a1 : Int) → (a2 : Int) → ViM Unit
/-- ex_subr.c:748 `save(a1, a2)` — save the line-table entries `a1..a2`
(inclusive) in the undo area behind `dol` and set up the undo variables
(`undkind = UNDALL`, …); no-op unless `FIXUNDO`.  May fail with "Out of
memory@saving lines for undo - try using ed".
[original prototype: `void save(line *, register line *)`] -/
add_decl_doc save

forward_decl save12 : ViM Unit
/-- ex_subr.c:782 `save12()` — `save(addr1, addr2)`.
[original prototype: `void save12(void)`] -/
add_decl_doc save12

forward_decl saveall : ViM Unit
/-- ex_subr.c:789 `saveall()` — `save(one, dol)`.
[original prototype: `void saveall(void)`] -/
add_decl_doc saveall

forward_decl span : ViM Int
/-- ex_subr.c:796 `span()` — `addr2 - addr1 + 1`.
[original prototype: `int span(void)`] -/
add_decl_doc span

forward_decl synced : ViM Unit
/-- ex_subr.c:803 `synced()` — the buffer is in sync with the file:
`chng = tchng = xchng = 0`.  [original prototype: `void synced(void)`] -/
add_decl_doc synced

forward_decl skipwh : ViM Int
/-- ex_subr.c:813 `skipwh()` — skip white space (`is_white`) in the command
input; result: the number of characters skipped.
[original prototype: `int skipwh(void)`] -/
add_decl_doc skipwh

/-- ex.h:457 macro `pastwh()` — `ignore(skipwh())`. -/
@[inline] def pastwh : ViM Unit := discard skipwh

forward_decl vsmerror : (seekpt : Option ByteArray) → (args : Array FmtArg) → ViM Unit
/-- ex_subr.c:826 `vsmerror(seekpt, ap)` — like `vmerror` but printing with
`vlprintf` (list mode, so file names etc. show control characters) and
without the leading-newline handling.  `none` (NULL): no-op.
[original prototype: `void vsmerror(char *, va_list)`] -/
add_decl_doc vsmerror

forward_decl smerror : (seekpt : Option ByteArray) → (args : Array FmtArg) → ViM Unit
/-- ex_subr.c:842 `smerror(seekpt, ...)` — `vsmerror` with variadic arguments;
returns normally.  Not called by the reference.
[original prototype: `void smerror(char *, ...)`] -/
add_decl_doc smerror

forward_decl strcLIN : (dp : ByteArray) → ViM Unit
/-- ex_subr.c:863 `strcLIN(dp)` — `lcpy(linebuf, dp, LBSIZE)`: make the C
string `dp` the content of `linebuf`.  `dp` is passed as a value (callers
that pass a pointer into `genbuf`/`linebuf` extract the string first).
[original prototype: `void strcLIN(char *)`] -/
add_decl_doc strcLIN

forward_decl syserror_ : ViM Unit
/-- ex_subr.c:870 `syserror()` — raw entry, never returns; use `syserror`. -/
add_decl_doc syserror_

/-- ex_subr.c:870 `syserror()` — `dirtcnt = 0; putchar(' ');
error("%s", strerror(errno))` with `Vi.errno`.  Never returns.
[original prototype: `void syserror(void)`] -/
@[inline] def syserror {α : Type} : ViM α := do
  syserror_
  throw Unwind.reset

forward_decl tabcol : (col : Int) → (ts : Int) → ViM Int
/-- ex_subr.c:884 `tabcol(col, ts)` — the column reached by a tab from column
`col` with tab stops every `ts` columns, also right for `col ≥ TCOLUMNS`.
[original prototype: `int tabcol(int, int)`] -/
add_decl_doc tabcol

forward_decl vfindcol : (i : Int) → ViM Nat
/-- ex_subr.c:898 `vfindcol(i)` — byte offset into `linebuf` of the character
that is printed at screen column `i` (the last character if the line is
shorter; 0 for an empty line).  [original prototype: `char *vfindcol(int)`] -/
add_decl_doc vfindcol

forward_decl vskipwh : (buf : ByteArray) → (cp : Nat) → ViM Nat
/-- ex_subr.c:917 `vskipwh(cp)` — starting at offset `cp` of `buf` skip white
space (`is_white`) but stop on the last character of the string; result: the
new offset.  [original prototype: `char *vskipwh(register char *)`] -/
add_decl_doc vskipwh

forward_decl vpastwh : (buf : ByteArray) → (cp : Nat) → ViM Nat
/-- ex_subr.c:927 `vpastwh(cp)` — offset of the first non-white (`is_white`)
character of `buf` at or after offset `cp` (possibly the terminating NUL).
[original prototype: `char *vpastwh(register char *)`] -/
add_decl_doc vpastwh

forward_decl whitecnt : (cp : ByteArray) → ViM Int
/-- ex_subr.c:936 `whitecnt(cp)` — width in columns of the leading blanks and
tabs of the C string `cp` (tab stops every `tabstop`).
[original prototype: `int whitecnt(register char *)`] -/
add_decl_doc whitecnt

forward_decl markit : (addr : Nat) → ViM Unit
/-- ex_subr.c:958 `markit(addr)` — set the previous-context mark at `dot`
(`markDOT()`) if `addr` is a buffer line other than `dot`.
[original prototype: `void markit(line *)`] -/
add_decl_doc markit

forward_decl onhup_ : (signum : Int) → ViM Unit
/-- ex_subr.c:1000 `onhup(signum)` — raw entry, never returns; use `onhup`.
This is the entry `pollsig` dispatches to for `SigHandler.onhup`. -/
add_decl_doc onhup_

/-- ex_subr.c:1000 `onhup(signum)` — SIGHUP/SIGTERM handler: if the buffer is
unmodified remove the temp files and exit 0; otherwise try `preserve()` and
exit (0 if it worked, else 1 leaving the temp file).  Never returns.
[original prototype: `void onhup(int)`] -/
@[inline] def onhup {α : Type} (signum : Int) : ViM α := do
  onhup_ signum
  throw (Unwind.exit 1)

forward_decl onintr_ : (signum : Int) → ViM Unit
/-- ex_subr.c:1030 `onintr(signum)` — raw entry, never returns; use `onintr`.
This is the entry `pollsig` dispatches to for `SigHandler.onintr`. -/
add_decl_doc onintr_

/-- ex_subr.c:1030 `onintr(signum)` — SIGINT handler in command mode (also
called by `vintr`): cancel a pending alarm, drain output, leave -nl mode
unless in open/visual, then `error("\nInterrupt")` (without the `\n` in
open/visual).  Never returns.  [original prototype: `void onintr(int)`] -/
@[inline] def onintr {α : Type} (signum : Int) : ViM α := do
  onintr_ signum
  throw Unwind.reset

forward_decl setrupt : ViM Unit
/-- ex_subr.c:1048 `setrupt()` — if interrupts are enabled (`ruptible`)
install the SIGINT handler (`vintr` in open/visual, else `onintr`) and, with
`dosusp`, `onsusp` for SIGTSTP.  [original prototype: `void setrupt(void)`] -/
add_decl_doc setrupt

forward_decl preserve : ViM Bool
/-- ex_subr.c:1061 `preserve()` — flush and sync the temp file and run
`expreserve` on it (stdin = `tfile`); result: the helper exited with status 0.
[original prototype: `int preserve(void)`] -/
add_decl_doc preserve

forward_decl exitex_ : (i : Int) → ViM Unit
/-- ex_subr.c:1084 `exitex(i)` — raw entry, never returns; use `exitex`. -/
add_decl_doc exitex_

/-- ex_subr.c:1084 `exitex(i)` — terminate the editor with status `i`, or
with `failed` if `i == 0` and `failed != 0` (C: `_exit`).  In the port:
`throw (Unwind.exit …)` in the main process, `Sys.exitNow` in a forked child
(PORTING.md §5).  Never returns.  [original prototype: `int exitex(int)`] -/
@[inline] def exitex {α : Type} (i : Int) : ViM α := do
  exitex_ i
  throw (Unwind.exit 0)

forward_decl onsusp : (signum : Int) → ViM Unit
/-- ex_subr.c:1103 `onsusp(signum)` — SIGTSTP handler (also the `:stop`
path): restore the tty, stop the process (`kill(0, SIGTSTP)` with the default
action), and after the continue re-arm, restore the tty mode and either
`error(0)` (command mode: never returns in that case) or repaint the screen
(open/visual; calls `onwinch` if the window size changed).
[original prototype: `void onsusp(int)`] -/
add_decl_doc onsusp

forward_decl safecp : (store : ByteArray → ViM Unit) → (s2 : ByteArray) → (max : Nat) →
    (msg : ByteArray) → (args : Array FmtArg) → ViM Unit
/-- ex_subr.c:1154 `safecp(s1, s2, max, msg, ...)` — `strcpy(s1, s2)` for a
destination of `max` bytes.  The destination is abstracted as the action
`store`, which is called exactly once with the bytes C has written to `s1`:
* the C string `s2` fits (`strlen(s2) < max`): `store s2`, then return;
* overflow: `store` receives the first `max` bytes of `s2` — C has filled
  the destination completely and **without a NUL** at that point — and then
  the error `msg` (a `printf` format, arguments `args`) is raised with
  `verror`; never returns in this case (C would `exitex(0175)` if `verror`
  returned).
Typical call: `safecp savedfile.set args FNSIZE b!"File name too long" #[]`.
The C result (`s1`) is not returned; the one caller that uses it
(ex.c:596) passes the same buffer on to `safecat`.
[original prototype: `char *safecp(char *, const char *, size_t, char *, ...)`] -/
add_decl_doc safecp

forward_decl safecat : (s1 : ByteArray) → (store : ByteArray → ViM Unit) → (s2 : ByteArray) →
    (max : Nat) → (msg : ByteArray) → (args : Array FmtArg) → ViM Unit
/-- ex_subr.c:1174 `safecat(s1, s2, max, msg, ...)` — `strcat(s1, s2)` for a
destination of `max` bytes: `s1` is the current C-string content of the
destination, `store` is called exactly once with its complete new content
(old content followed by `s2`, or by as many bytes of `s2` as fit — then
unterminated — before the error `msg` is raised as in `safecp`).
[original prototype: `char *safecat(char *, const char *, size_t, char *, ...)`] -/
add_decl_doc safecat

forward_decl grow : (msg : ByteArray) → ViM Unit
/-- ex_subr.c:1196 `grow(msg, tolb0, tolb1, togb0, togb1)` — enlarge `linebuf`
and `genbuf`: `LBSIZE += 4096` (`genbuf` has room for `2 * LBSIZE`).  The four
pointer-to-pointer parameters of the C function relocate the caller's
pointers into the reallocated buffers; offsets do not move in the port, so
they are dropped.  `msg` is the error raised (after `synced()`) if `realloc`
fails — unreachable in the port, see the allocator note.
[original prototype: `void grow(char *, char **, char **, char **, char **)`] -/
add_decl_doc grow

/-- D-076 (lean-vi only: the original has no such state).  While visual or open
mode waits for a key, this says what the line under the cursor holds that is not
yet stored, so that `onhup_` can store it before it makes the recovery copy:

* `cmd`: waiting for a command (`vmain`, from the top of its loop to the
  decoded command character), or at the end of `vappend`; `linebuf` is line
  `dot`, perhaps changed.
* `ins gcursor commch`: waiting for a key of text being typed (`vgetline` for
  the command `commch`, in the text area); `genbuf` up to `gcursor` holds the
  text typed so far, which goes into `linebuf` at `cursor`, as Esc would put it
  there (`vappend`). -/
inductive HupVis where
  | cmd
  | ins (gcursor : Nat) (commch : Int)
  deriving Inhabited

/-- D-076: the state of `HupVis` in force, `none` outside those waits. -/
initialize hupvis : Cell (Option HupVis) ← Cell.new none

/-- D-076: `hupSaveLine` has stored (or tried to store) the line once, or a read
of the terminal has failed (in any wait, also one where `hupvis` is not set);
`hupSaveLine` does nothing after that, so that what is handled after the
terminal is gone (half a multibyte character, say after `r`) is not stored. -/
initialize hupdone : Cell Bool ← Cell.new false

/-- D-076: run `act` (a wait for a key) with `hupvis` set to `v`; the value
before is put back afterwards, also when `act` leaves with an error. -/
def withHupVis {α : Type} (v : HupVis) (act : ViM α) : ViM α := do
  let old ← hupvis.get
  hupvis.set (some v)
  try
    let r ← act
    hupvis.set old
    return r
  catch e =>
    hupvis.set old
    throw e

forward_decl hupSaveLine : ViM Unit
/-- D-076 (lean-vi only): while `hupvis` is set, store the line under the cursor
as Esc would leave it (see `HupVis`); `onhup_` calls it before the recovery
copy, and `getbr`/`readwc` when the terminal read fails (the terminal was
closed: the hangup signal may come only later).  Clears `hupvis`; acts once. -/
add_decl_doc hupSaveLine

end Vi
