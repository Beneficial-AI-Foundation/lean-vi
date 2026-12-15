/-
Header of `ex_temp.c` — the editor's temporary file: the main buffer file
(line text addressed by `line` descriptors, three block buffers) and the
named-buffer ("register") file.

Conventions: see the module comment of `Vi.H.ExSubr`.  `tfile` (defined in
ex_temp.c:104 but declared `extern` in ex.h) is in `Vi.G.Ex`; the block
buffers `ibuff`, `ibuff2`, `obuff` and their bookkeeping are ex_temp.h
globals.
-/
import CODE.Vi.Basic
import CODE.Vi.CStr
import CODE.Vi.Core.StorePlace
import CODE.Vi.Syntax

namespace Vi

/-!
File-local, not declared (owned by `Vi.ExTemp`; none of these is referenced
by another file of the editor):
* `char *tfname`, `char *rfname` (ex_temp.c:101-102) — names of the temp and
  register files; `int havetmp` (ex_temp.c:103); `int rfile = -1`
  (ex_temp.c:105) — register file descriptor.
* `char incorb[INCORB+1][BUFSIZ]`, `bloc stilinc` (ex_temp.c:297-299) — the
  in-core copies of the first `INCORB` temp-file blocks and the number of
  them not yet written.
* `struct strreg { short rg_flags, rg_nleft, rg_first, rg_last; }
  strregs[('z'-'a'+1) + ('9'-'0'+1)], *strp` (ex_temp.c:445-450) — the
  register descriptors; `mapreg` returns an index into `strregs`.
* `struct rbuf { short rb_prev, rb_next; char rb_text[BUFSIZ - 2 * sizeof
  (short)]; } *rbuf, KILLrbuf, putrbuf, YANKrbuf, regrbuf`
  (ex_temp.c:452-456) — register block buffers.
* `short rused[256]`, `short rnleft`, `short rblock`, `short rnext`,
  `char *rbufcp` (ex_temp.c:461-469).
* `READ` (0), `WRITE` (1), `ATTEMPTS` (20) (ex_temp.c:93-99).
-/

/-- Selects one of the three temp-file block buffers of ex_temp.h, for the
`char *buf` argument of `blkio` and the pointer result of `getblock`. -/
inductive TmpBuf where
  /-- `ibuff` — first input buffer. -/
  | ibuff
  /-- `ibuff2` — second input buffer. -/
  | ibuff2
  /-- `obuff` — the output buffer (last block of the temp file). -/
  | obuff
  deriving DecidableEq, Repr, Inhabited

/-- The i/o functions passed to `blkio` and `regio`
(`ssize_t (*)(int, void *, size_t)`); `blkio` compares the pointer with
`read`.  Every function ever passed is listed. -/
inductive IoFcn where
  /-- `read(2)`. -/
  | read
  /-- `write(2)`. -/
  | write
  /-- `shread` (ex_temp.c:564) — read only the block links (`regio` from
  `KILLreg`); never passed to `blkio`. -/
  | shread
  deriving DecidableEq, Repr, Inhabited

forward_decl fileinit : ViM Unit
/-- ex_temp.c:108 `fileinit()` — get a fresh temp file for a new buffer
(no-op if the current one is still unused): remove the old one, reset
`tline`, `blocks`, the block buffers, and create `<directory>/ExNNNNNNNNNN`
(pid-based name, up to 20 attempts).  On failure prints the system error and
exits with status 1.  [original prototype: `void fileinit(void)`] -/
add_decl_doc fileinit

forward_decl fileinitResume : ViM Unit
/-- `reset()` (ex.h:459, `LONGJMP(resetlab, 1)`) when `resetlab` is still the
frame `fileinit`'s label `dumbness` armed (`resetlabFileinit`, D-008 class 1):
the jump resumes `fileinit` after its `setexit()` (ex_temp.c:135-140) and runs
`putNFL(); cleanup(1); exitex(1)`.  Returns (nothing done) when `resetlab` is
an armed `setexit()` elsewhere; the caller then throws `Unwind.reset`.  Called
at the two `reset()` sites of the reference (`error1`, `source`). -/
add_decl_doc fileinitResume

forward_decl cleanup : (all : Bool) → ViM Unit
/-- ex_temp.c:180 `cleanup(all)` — unlink the temp file; with `all` first send
`TE` and flush, and also remove and close the register file.
[original prototype: `void cleanup(bool)`] -/
add_decl_doc cleanup

forward_decl getline : (tl : Nat) → ViM Unit
/-- ex_temp.c:197 `getline(tl)` — fetch the text of the line with temp-file
address `tl` (a line-table entry; its low global-mark bit is ignored by the
address arithmetic) into `linebuf`.  The linker name is `xgetline`
(`#define getline xgetline`, ex_proto.h:83).
[original prototype: `void getline(line)`] -/
add_decl_doc getline

forward_decl putline : ViM Nat
/-- ex_temp.c:214 `putline()` — append the text of `linebuf` to the temp file
and return its temp-file address (a new `line` descriptor, global-mark bit
clear).  The text ends at the NUL or at the first `\n`; in the latter case
`linebp` is set to the offset in `linebuf` just behind that newline (the
rest becomes another line, see `getsub`).  Calls `change()` and counts
`dirtcnt`.  [original prototype: `line putline(void)`] -/
add_decl_doc putline

forward_decl getblock : (write : Bool) → (atl : if write then CheckedPlace else Nat) → ViM (TmpBuf × Nat)
/-- ex_temp.c:244 `getblock(atl, iof)` — make the temp-file block that
contains address `atl` available and return a pointer to the addressed byte:
the buffer holding the block and the byte offset in it.  A read takes a plain
number, a write requires a checked one.  The corresponding `iof` is `READ` (0)
or `WRITE` (1) (it is or-ed into `ichanged`/`ichang2`).  Sets `nleft` to the
number of bytes left in the block from that offset.  Error " Tmp file too
large".  [original prototype: `char *getblock(line, int)`] -/
add_decl_doc getblock

forward_decl blkio : (b : Int) → (buf : TmpBuf) → (iofcn : IoFcn) → ViM Unit
/-- ex_temp.c:303 `blkio(b, buf, iofcn)` — read (`.read`) or write (`.write`)
temp-file block number `b` from/to the block buffer `buf`; the first
`INCORB` blocks live in core (`incorb`) and reach the file only through
`tflush`.  `filioerr(tfname)` on a short transfer.
[original prototype: `void blkio(bloc, char *, ssize_t (*)(int, void *, size_t))`] -/
add_decl_doc blkio

forward_decl tlaste : ViM Unit
/-- ex_temp.c:328 `tlaste()` — after an `e`-type command: `dirtcnt = 0` while
in-core blocks are still unwritten (`stilinc`).
[original prototype: `void tlaste(void)`] -/
add_decl_doc tlaste

forward_decl tflush : ViM Unit
/-- ex_temp.c:336 `tflush()` — write the in-core blocks (`incorb`, `stilinc`
of them) to the start of the temp file; `filioerr(tfname)` on failure.
[original prototype: `void tflush(void)`] -/
add_decl_doc tflush

forward_decl synctmp : ViM Unit
/-- ex_temp.c:352 `synctmp()` — synchronise the temp file for crash recovery:
write the dirty block buffers, the line table (in the blocks listed in
`H.Blocks`) and the header `H`.  No-op while blocks are still in core or the
buffer is empty.  Errors " Tmp file too large", `filioerr(tfname)`.
[original prototype: `void synctmp(void)`] -/
add_decl_doc synctmp

forward_decl TSYNC : ViM Unit
/-- ex_temp.c:416 `TSYNC()` — `synctmp()` (after `tflush()` if needed) when
more than `MAXDIRT` lines were written since the last sync.
[original prototype: `void TSYNC(void)`] -/
add_decl_doc TSYNC

forward_decl regio : (b : Int) → (iofcn : IoFcn) → ViM Unit
/-- ex_temp.c:472 `regio(b, iofcn)` — transfer block `b` of the register file
from/to the current register buffer `rbuf` with `iofcn` (`.read`, `.write`
or `.shread`), creating the register file on first use; sets `rblock = b`.
`filioerr(rfname)` on failure.
[original prototype: `void regio(short, ssize_t (*)(int, void *, size_t))`] -/
add_decl_doc regio

forward_decl REGblk : ViM Int
/-- ex_temp.c:510 `REGblk()` — allocate a free block of the register file
(marks it in `rused`); result: its number (never 0).  Error "Out of register
space (ugh)".  [original prototype: `int REGblk(void)`] -/
add_decl_doc REGblk

forward_decl mapreg : (c : Int) → ViM Nat
/-- ex_temp.c:535 `mapreg(c)` — the descriptor of register `c` (`a`–`z`,
upper case = same register, `0`–`9`): the index into the file-static table
`strregs` of `Vi.ExTemp` (C: a pointer to the entry).  Uses the locale's
`isupper`/`tolower`.  [original prototype: `struct strreg *mapreg(register int)`] -/
add_decl_doc mapreg

forward_decl KILLreg : (c : Int) → ViM Unit
/-- ex_temp.c:544 `KILLreg(c)` — empty register `c`, freeing its blocks.
[original prototype: `void KILLreg(register int)`] -/
add_decl_doc KILLreg

forward_decl shread : ViM Int
/-- ex_temp.c:564 `shread()` — the "short read" i/o function of `regio`: read
only the two link fields at the start of a register block into `rbuf`;
result `sizeof (struct rbuf)` (= `BUFSIZ`) on success, 0 otherwise.  (Passed
as `IoFcn.shread`; the C function ignores the arguments it is called with.)
[original prototype: `ssize_t shread(void)`] -/
add_decl_doc shread

forward_decl putreg : (c : Int) → ViM Unit
/-- ex_temp.c:576 `putreg(c)` — put the contents of register `c` into the
buffer after `addr2` (a partial-line register in open/visual through
`pragged(0)`).  Errors "Nothing in register %c", "Can't put partial line
inside macro".  Also called through `vremote` (`void (*)(int)`).
[original prototype: `void putreg(int)`] -/
add_decl_doc putreg

forward_decl partreg : (c : Int) → ViM Bool
/-- ex_temp.c:618 `partreg(c)` — does register `c` hold a partial-line
(character-wise) text (`rg_flags`, which is only ever 0 or 1).
[original prototype: `int partreg(int)`] -/
add_decl_doc partreg

forward_decl notpart : (c : Int) → ViM Unit
/-- ex_temp.c:625 `notpart(c)` — mark register `c` as holding whole lines
(`rg_flags = 0`); no-op for `c = 0`.  [original prototype: `void notpart(register int)`] -/
add_decl_doc notpart

forward_decl getREG : ViM Int
/-- ex_temp.c:633 `getREG()` — `AppendFn` of `putreg` (also used by
`regbuf`): extract the next line of the register being read (`rnext`,
`rbufcp`, `rnleft`) into `linebuf`; result 0, or `EOF` (−1) at its end.
[original prototype: `int getREG(void)`] -/
add_decl_doc getREG

forward_decl YANKreg : (c : Int) → ViM Unit
/-- ex_temp.c:660 `YANKreg(c)` — yank lines `addr1..addr2` into register `c`
(lower case: replace; upper case: append; a digit shifts the numbered
registers first).  In open/visual with `cursor` and `wcursor` set only the
text between them is taken (partial-line register).  `linebuf` is preserved.
Also called through `vremote` (`void (*)(int)`).
[original prototype: `void YANKreg(register int)`] -/
add_decl_doc YANKreg

forward_decl kshift : ViM Unit
/-- ex_temp.c:700 `kshift()` — shift the numbered registers: kill `9`, then
`i+1 ← i` for `8` down to `0`.  [original prototype: `void kshift(void)`] -/
add_decl_doc kshift

forward_decl YANKline : ViM Unit
/-- ex_temp.c:710 `YANKline()` — append `linebuf` plus a newline to the
register being written.  [original prototype: `void YANKline(void)`] -/
add_decl_doc YANKline

forward_decl rbflush : ViM Unit
/-- ex_temp.c:737 `rbflush()` — write the current register block and update
the descriptor `strp` (`rg_first`, `rg_last`, `rg_nleft`).
[original prototype: `void rbflush(void)`] -/
add_decl_doc rbflush

forward_decl regbuf : (c : Int) → (buflen : Nat) → ViM ByteArray
/-- ex_temp.c:752 `regbuf(c, buf, buflen)` — the contents of register `c` as
one C string, lines separated by `\n` (and terminated by one unless it is a
partial-line register).  The C function fills the caller's buffer `buf` of
size `buflen` (a local in both callers: `cmdmac`, ex_vmain.c:340); the port
returns the string.  Errors "Nothing in register %c", "Register too long@to
fit in memory" (more than `buflen` bytes before a line's newline).  Ends
with `getDOT()` (it clobbers `linebuf`).  `c` is a `char` in C.
[original prototype: `void regbuf(char, char *, int)`] -/
add_decl_doc regbuf

end Vi
