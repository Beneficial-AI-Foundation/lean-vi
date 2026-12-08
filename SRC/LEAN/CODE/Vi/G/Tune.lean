/-
Constants of `ex_tune.h` and `config.h` (plus the `BUFSIZ`/`MB_LEN_MAX`
values of `ex.h` and the temp-file address parameters of `ex_temp.h`, which
the tuning constants depend on), with the values of the frozen build
(`-DLISPCODE -DCHDIR -DFASTTAG -DUCVISUAL -DMB -DBIT8 -DVMUNIX -DUXRE`,
no `LARGEF`).  Every value was verified with a C probe compiled against a
copy of `oracle/build` with exactly these flags.

Typing convention of this module
* capacities, limits and temp-file address parameters are `Nat` (they bound
  `Nat` offsets and coerce to `Int` automatically in `Int` contexts);
* characters (`QUIT`, `ATTN`) and signed quantities (`UKCOL`, `LRGINT`) are
  `Int`.

Omitted (with reason)
* `EXRECOVER`, `EXPRESERVE` (ex_tune.h:92,95) — install paths injected by the
  reference Makefile (`$(LIBEXECDIR)/exrecover`, `…/expreserve`); the location
  of the candidate's helpers is decided by the owners of `ex.c`/`ex_unix.c`/
  `ex_subr.c` (the candidate is one executable selected by `argv[0]`).
* `var`, `signal`, `CLOBBGRD`, `NULL`, `SETJMP`, `LONGJMP` and the
  `intptr_t`/`ssize_t` remarks of config.h — C plumbing with no Lean
  counterpart (see `Vi.G.Ex` for the ex.h part).
-/
import CODE.Vi.Basic

namespace Vi

/-! ### ex.h values the tuning constants are built from -/

/-- ex.h:238 `BUFSIZ` — `LINE_MAX` (the build does not include `<stdio.h>`),
i.e. 2048 with glibc: size of a temp-file block and of the tty output and
command-line input buffers. -/
def BUFSIZ : Nat := 2048

/-- ex.h:166 `MB_LEN_MAX` — taken from `<limits.h>` (glibc: 16); sizes the
multibyte scratch buffers (`mb[MB_LEN_MAX]`, `b[10+MB_LEN_MAX]`). -/
def MB_LEN_MAX : Nat := 16

/-! ### config.h -/

/-- config.h:89 `ESIZE` — regular expression buffer size (overrides the 512
of ex_tune.h:124). -/
def ESIZE : Nat := 1024

/-- config.h:90 `RHSSIZE` — size of `rhsbuf`/`rhsquo` (substitute rhs). -/
def RHSSIZE : Nat := 512

/-- config.h:91 `TAGSIZE` — tag length (`lasttag`, tag line buffers). -/
def TAGSIZE : Nat := 256

/-- config.h:92 `ONMSZ` — option name/string option value size (`direct`,
`shell`, `ttylongname`, `paragraphs`, `sections`, `tags`). -/
def ONMSZ : Nat := 256

/-! ### ex_tune.h -/

/-- ex_tune.h:108 `TABS` — width the system expands tabs to. -/
def TABS : Nat := 8

/-- ex_tune.h:118 `FNSIZE` — `_POSIX_PATH_MAX` (256): file name buffer size
(`file`, `altfile`, `savedfile`). -/
def FNSIZE : Nat := 256

/-- ex_tune.h:126 `CRSIZE` — crypt buffer size (`BUFSIZ`; encryption is not
compiled, the constant is unused). -/
def CRSIZE : Nat := 2048

/-- ex_tune.h:140 `NBRA` — number of re `\( \)` pairs. -/
def NBRA : Nat := 9

/-- ex_tune.h:141 `GBSIZE` — buffer size of the global command (`globuf`). -/
def GBSIZE : Nat := 256

/-- ex_tune.h:142 `UXBSIZE` — Unix command buffer size (`uxb`). -/
def UXBSIZE : Nat := 128

/-- ex_tune.h:143 `VBSIZE` — partial line max size in visual (`INS`, `DEL`,
`vmacbuf`). -/
def VBSIZE : Nat := 128

/-- ex_tune.h:152 `LBLKS` — number of slots of `H.Blocks` (blocks where line
pointers are stashed). -/
def LBLKS : Nat := 900

/-- ex_tune.h:154 `HBLKS` — `1 + (FNSIZE + LBLKS * sizeof(bloc)) / BUFSIZ`
= `1 + (256 + 900*2) / 2048` = 2: temp-file blocks reserved for the header. -/
def HBLKS : Nat := 2

/-- ex_tune.h:156 `MAXDIRT` — max `dirtcnt` before the temp file is synced. -/
def MAXDIRT : Nat := 12

/-- ex_tune.h:167 `INCORB` — `65536/BUFSIZ` = 32: number of in-core temp-file
blocks (`incorb[INCORB+1][BUFSIZ]` in ex_temp.c). -/
def INCORB : Nat := 32

/-- ex_tune.h:187 `NCARGS` — argument character space (`struct glob.argspac`). -/
def NCARGS : Nat := 5120

/-- ex_tune.h:188 `NARGS` — `NCARGS/6` = 853: maximum number of arguments. -/
def NARGS : Nat := 853

/-- ex_tune.h:196 `UKCOL` — prototype unknown column: `outcol`/`outline` are
set to this on cursor addressable terminals when track of the cursor is lost. -/
def UKCOL : Int := -20

/-- ex_tune.h:202 `ATTN` (defined ex_tty.c:86, initial value `DELETE`) — the
interrupt character; `gettmode` sets it to `tty.c_cc[VINTR]`. -/
initialize ATTN : Cell Int ← Cell.new 0o177

/-- ex_tune.h:203 `QUIT` — `'\\' & 037` (control-\): quits open/visual. -/
def QUIT : Int := 0o34

/-- ex_tune.h:205 `LRGINT` — `INT_MAX`, largest normal length positive integer. -/
def LRGINT : Int := 2147483647

/-- ex_tune.h:218 `MAXOCT` — maximum octal digits in a long.  `LONG_BIT` is
not defined in this build (no `_XOPEN_SOURCE`), so the 32-bit branch is
compiled even though `long` has 64 bits. -/
def MAXOCT : Nat := 11

/-- ex_tune.h:219 `BIG` — "largest power of 10 < unsigned long" of the
compiled (`!LONG_BIT`) branch. -/
def BIG : Nat := 1000000000

/-- ex_tune.h:220 `MAXDIGS` — number of digits in `BIG` (compiled branch). -/
def MAXDIGS : Nat := 10

/-! ### ex_temp.h: temp-file address layout (VMUNIX, no LARGEF)

A `line` is `block number << OFFBTS | offset within block`, the low bit being
the global-command mark. -/

/-- ex_temp.h:119 `BLKMSK` — mask of the block number part (after `>> OFFBTS`). -/
def BLKMSK : Nat := 0o77777

/-- ex_temp.h:121 `BNDRY` — lines start on a multiple of `BNDRY` bytes. -/
def BNDRY : Nat := 2

/-- ex_temp.h:122 `INCRMT` — address increment of one block. -/
def INCRMT : Nat := 0o2000

/-- ex_temp.h:123 `LBTMSK` — mask of the in-block offset of a line address. -/
def LBTMSK : Nat := 0o1776

/-- ex_temp.h:127 `NMBLKS` — number of blocks addressable in the temp file. -/
def NMBLKS : Nat := 0o77770

/-- ex_temp.h:129 `OFFBTS` — number of offset bits in a line address. -/
def OFFBTS : Nat := 10

/-- ex_temp.h:130 `OFFMSK` — mask of the offset bits. -/
def OFFMSK : Nat := 0o1777

/-- ex_temp.h:131 `SHFT` — shift applied to line addresses (0 on VMUNIX). -/
def SHFT : Nat := 0

/-- ex_temp.h:132 `TLNMSK` — mask applied to the length when advancing `tline`. -/
def TLNMSK : Nat := 0o17777777776

/-! ### Initial sizes of the variable-size buffers -/

/-- ex.c:301 — the value `main` assigns to the variable `LBSIZE` (ex.h:404):
`BUFSIZ < 4096 ? 4096 : BUFSIZ`.  `grow()` (ex_subr.c:1196) later adds 4096
at a time. -/
def LBSIZE0 : Nat := 4096

end Vi
