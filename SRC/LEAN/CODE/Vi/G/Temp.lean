/-
Global state and constants of `ex_temp.h` — the temporary file.

The editor uses a temporary file for files being edited, in a structure
similar to that of ed.  The first blocks of the file are used for a header
which guides recovery after editor/system crashes.  Lines are represented in
core by a pointer into the temporary file (a `line`, here `Nat`): all but the
low bit index the temp file; the last is used by global commands.  The
address parameters (`BLKMSK`, `BNDRY`, `INCRMT`, `LBTMSK`, `NMBLKS`, `OFFBTS`,
`OFFMSK`, `SHFT`, `TLNMSK`; ex_temp.h:119-132) are in `Vi.G.Tune`.

The editor uses three buffers into the temporary file: two read buffers
(`ibuff`, `ibuff2`, 2-buffer LRU) and one write buffer (`obuff`).  Each is one
`BUFSIZ` block and is a fixed-size `ByteArray` (not a C string).

Representation of `struct header H`: the fields the reference reaches through
the macros `uid`, `flines`, `savedfile`, `blocks` are separate cells with
those names (they are used as plain variables all over the source), `H.Time`
is the cell `H_Time`; `H`/`setH` read/write the whole structure and
`Header.encode`/`Header.decode` give its on-disk image.

Not declared here: ex_temp.h of this source version contains no register
("named buffer") declarations.  `struct strreg`/`strregs`/`strp`,
`struct rbuf`/`rbuf`/`KILLrbuf`/`putrbuf`/`YANKrbuf`/`regrbuf`, `READ`/`WRITE`
(ex_temp.c:93-94,445-456) and the other file-level definitions of ex_temp.c
(`tfname`, `rfname`, `havetmp`, `rfile`, `rused`, `rnleft`, `rblock`, `rnext`,
`rbufcp`, `incorb`, `ATTEMPTS` …) are referenced by no other file and are
owned by `Vi.ExTemp` (PORTING.md §4; see the list in `Vi.H.ExTemp`).  `tfile`
(ex_temp.c:104, extern in ex.h) is in `Vi.G.Ex`.

Omitted (with reason)
* `var` — C plumbing.
* `BLKMSK`, `BNDRY`, `INCRMT`, `LBTMSK`, `NMBLKS`, `OFFBTS`, `OFFMSK`, `SHFT`,
  `TLNMSK` — declared in `Vi.G.Tune` (with the other tuning constants).
-/
import CODE.Vi.Basic
import CODE.Vi.CStr
import CODE.Vi.G.Tune
import CODE.Vi.G.Ex
import CODE.Vi.Core.TempFile

namespace Vi

/-! ### Buffers into the temporary file (ex_temp.h:135-164) -/

/-- ex_temp.h:152 `hitin2` — last read hit was `ibuff2` not `ibuff`.  `Int`,
not `Bool`: the `short`'s two stored bytes (bit pattern 0..0xffff, low byte
`% 256`).  `getblock` stores 0/1 as a whole `short` and tests the whole
`short`; `comprhs`'s overrun stores single bytes into it (`rhsquo[512]`,
`[513]`, D-020 items 3 and 8, `rhsquoStore` in `Vi.ExRe`). -/
initialize hitin2 : Cell Int ← Cell.new 0

/-- ex_temp.h:153 `ichang2` — have actually changed `ibuff2`.  `Int`, not
`Bool`: the `short`'s two stored bytes (bit pattern 0..0xffff).  0/1 from
`ichang2 |= iof` (`iof` ∈ {`READ`, `WRITE`}, ex_temp.c:259) and `= 0`, but
`comprhs`'s overrun stores any byte into the low byte (`rhsquo[514]`, D-020
items 3 and 8); tested as a whole `short`. -/
initialize ichang2 : Cell Int ← Cell.new 0

/-- ex_temp.h:154 `ichanged` — have actually changed `ibuff`.  Strictly 0/1
(`ichanged |= iof`, ex_temp.c:254). -/
initialize ichanged : Cell Bool ← Cell.new false

/-- ex_temp.h:155 `iblock` — temp file block number of `ibuff` (or -1). -/
initialize iblock : Cell Int ← Cell.new 0

/-- ex_temp.h:156 `iblock2` — temp file block number of `ibuff2` (or -1). -/
initialize iblock2 : Cell Int ← Cell.new 0

/-- Model state (no C variable), REF-UB-FIX3-1: the number of bytes the last
`regbuf` stored into its caller's buffer before its terminating NUL or before
its "Register too long" error — `p - buf` at that point (ex_temp.c:765-775).
The newlines and the NUL are stored without the bounds check, so it may exceed
`buflen`; visual `@` (`vmain`'s 2048-byte `tmpbuf`) uses it to know whether the
stores reached `vmain`'s stack-protector canary. -/
initialize regbufEnd : Cell Nat ← Cell.new 0

/-- ex_temp.h:157 `ninbuf` — number useful chars left in input buffer (used
by the file reader `getfile`, ex_io.c:753, for `genbuf`). -/
initialize ninbuf : Cell Int ← Cell.new 0

/-- ex_temp.h:158 `nleft` — number usable chars left in output buffer. -/
initialize nleft : Cell Int ← Cell.new 0

/-- ex_temp.h:159 `oblock` — temp file block number of `obuff` (or -1). -/
initialize oblock : Cell Int ← Cell.new 0

/-- ex_temp.h:160 `tline` — current temp file ptr: the address the next line
will get (a `line` value without mark bit; starts at `INCRMT * (HBLKS+2)`,
ex_temp.c:123). -/
initialize tline : Cell Nat ← Cell.new 0

/-- ex_temp.h:162 `ibuff` — first read buffer: one block, always `BUFSIZ`
bytes. -/
initialize ibuff : Cell ByteArray ← Cell.new ⟨Array.replicate BUFSIZ 0⟩

/-- ex_temp.h:163 `ibuff2` — second read buffer: one block, always `BUFSIZ`
bytes. -/
initialize ibuff2 : Cell ByteArray ← Cell.new ⟨Array.replicate BUFSIZ 0⟩

/-- ex_temp.h:164 `obuff` — write buffer: one block, always `BUFSIZ` bytes. -/
initialize obuff : Cell ByteArray ← Cell.new ⟨Array.replicate BUFSIZ 0⟩

/-! ### The header block (ex_temp.h:166-193)

`struct header` (`Vi.Header`), its on-disk image `Header.encode` and the field
accessors of a raw image are pure code with proofs: `CODE.Vi.Core.TempFile`. -/

/-- ex_temp.h:188 `H.Time` — time temp file last updated (`time(&H.Time)`,
ex_temp.c:372). -/
initialize H_Time : Cell Int ← Cell.new 0

/-- ex_temp.h:190 `uid` — `H.Uid`. -/
initialize uid : Cell Int ← Cell.new 0

/-- ex_temp.h:191 `flines` — `H.Flines`: number of lines in file. -/
initialize flines : Cell Int ← Cell.new 0

/-- ex_temp.h:192 `savedfile` — `H.Savedfile`: the current file name.
Capacity `FNSIZE`. -/
initialize savedfile : Cell ByteArray ← Cell.new ByteArray.empty

/-- ex_temp.h:193 `blocks` — `H.Blocks`: blocks where line pointers are
stashed; always `LBLKS` entries (`bloc` = `short`; −1 terminates the used
part, ex_temp.c:126). -/
initialize blocks : Cell (Array Int) ← Cell.new (Array.replicate LBLKS 0)

/-- ex_temp.h:188 `H` (read) — the whole header structure, assembled from
`H_Time`, `uid`, `flines`, `savedfile`, `blocks`. -/
def H : ViM Header := do
  return { Time := ← H_Time.get, Uid := ← uid.get, Flines := ← flines.get,
           Savedfile := ← savedfile.get, Blocks := ← blocks.get }

/-- ex_temp.h:188 `H = h` — overwrite the whole header structure (e.g. after
`read(tfile, &H, sizeof H)` in the recovery code). -/
def setH (h : Header) : ViM Unit := do
  H_Time.set h.Time
  uid.set h.Uid
  flines.set h.Flines
  savedfile.set h.Savedfile
  blocks.set h.Blocks

end Vi
