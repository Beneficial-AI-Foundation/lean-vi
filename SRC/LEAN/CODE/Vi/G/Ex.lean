/-
Global state and constants of `ex.h` (instantiated by `ex_extern.c`, initial
values from `ex_data.c`, `ex_put.c`, `ex_get.c`, `ex_cmdsub.c`, `ex_temp.c`).

Representation summary (PORTING.md §3/§4)
* `line *` pointers are `Nat` indices into the line table `fendcore`
  (`zero` = index 0, `one` = index 1); only `addr1`/`addr2`, which the
  reference really sets to the null pointer ("no address given"), are
  `Option Nat`.
* `char *` cursors into `linebuf`: `linebp` is an `Option Nat` offset; `pkill`
  holds copies of the visual `cursor`/`wcursor` and is therefore `Option Int`.
* `globp`, `initev` and `input` walk strings whose storage is *not* one fixed
  global buffer (string literals, the environment, locals of the caller,
  `genbuf + 1`, `vutmp`, the function-static `in_line` of `getach`): they are
  `Option CPtr`, a snapshot of the string taken at assignment plus a position.
* `bool`s that only ever hold 0/1 are `Bool`; `inglobal` (0,1,2), `inopen`
  (−1,0,1), `tflag` (−1,0,1) and `pfast` (bit set 1|2) are `Int`.
* C `short` variables are `Int`; overflow wrap-around is only reproduced
  where user input can reach it (`setvalue` wraps to 16 bits like the `short
  ovalue` field).
* Bit operations on `Int` (`&&&`, `|||`, `^^^`) come from `Vi.G.IntBits`,
  which this module re-exports by importing it; give numeric literals next
  to them a type (`c &&& (0o177 : Int)`).

Omitted (with reason)
* `resetlab`, `vreslab` (ex.h:423,435), `JMP_BUF`, `SETJMP`, `LONGJMP`,
  `getexit`, `resexit`, `setexit`, `reset`, `CATCH`, `ONERR`, `ENDCATCH` —
  not state: non-local exits are `throw Unwind.reset`/`.vreset` and
  `try … catch` (PORTING.md §5).  `CATCH`/`ONERR`/`ENDCATCH` users must still
  set/clear `vcatch` exactly as the macros do.
* `var`, `signal` (→ `setsig`, owned by `Vi.H.Ex`), `CLOBBGRD`, `NULL`,
  `NOSTR`, `NOLINE` (→ `none`), `ignore`, `ignorf`, `catgets` (→ its last
  argument), `Copy`, `CP`, `copy` (`memmove`: `ByteArray`/`Array` operations)
  — C plumbing.
* `MB_LEN_MAX`, `BUFSIZ` — in `Vi.G.Tune`.
* typedefs: `line` → `Nat`, `bool` → `Bool`/`Int`, `bloc`/`bbloc` → `Int`
  (`tline` is `Nat`), `cell` → `Int`, `shand` → `SigHandler`.
* `ckaw` (ex.h:451) — calls `wop` (ex_io.c); defined by the `Vi.H.ExIo` owner.
* `outchar`, `pline` (ex.h:456,458) — the dispatchers over `Outchar`/`Pline`
  belong to `Vi.H.ExPut` (owner of the pointers); `Putchar` likewise.
* `pastwh` (ex.h:457) — `ignore(skipwh())`; `skipwh` is ex_subr.c.
* `printable` (ex.h:344) and `nextc`, `colsc`, `skipleft`, `skipright`,
  `samechar`, `xisdigit`, `xisalpha`, `xisalnum`, `xisspace`, `xisupper`,
  `xislower`, `xtolower`, `xtoupper` (ex.h:549-567) — need the locale
  primitives; defined once by the `Vi.H.ExSubr` owner (PORTING.md §6).
* `ex_proto.h` — function prototypes: the `Vi.H.*` modules.
* `wcwidth` (ex.h:139) — libc prototype; the port uses `Sys.wcwidthRaw`.
-/
import CODE.Vi.Basic
import CODE.Vi.Sys
import CODE.Vi.CStr
import CODE.Vi.Core.Bytes
import CODE.Vi.Core.LineTab
import CODE.Vi.G.IntBits
import CODE.Vi.G.Tune
import CODE.Vi.G.Vars
import CODE.Vi.Syntax

namespace Vi

/-! ### Helper types -/

/-- C conversion of an `int` to `short` (16 bit two's complement), for the
places where the reference stores user-controlled numbers in a `short`. -/
@[inline] def cshort (v : Int) : Int :=
  let m := v % 65536
  if m ≥ 32768 then m - 65536 else m

/-- A C `char *` that walks a NUL-terminated string whose storage is not one
fixed global buffer (`globp`, `initev`, `input`, `firstpat` …).  `buf` is the
string as it was when the pointer was assigned, `pos` the current offset;
bytes at or after `buf.size` (and any NUL inside) read as the terminator.

Deviation from C: the pointer does not alias its source.  The reference
assigns `globp` from live buffers in a few places (`genbuf + 1` ex_vops.c:851,
`vutmp` ex_voper.c:723 / ex_vmain.c:1005, locals `cmdbuf`, `globuf`, `macbuf`);
none of them is modified while the pointer is being consumed by the command
executed from it, except by a nested visual `:` command re-using `vutmp`. -/
structure CPtr where
  /-- the string pointed into -/
  buf : ByteArray
  /-- current offset (`p - base`) -/
  pos : Nat := 0
  deriving Inhabited

namespace CPtr

/-- Pointer to the start of the C string `s`. -/
@[inline] def ofStr (s : ByteArray) : CPtr := { buf := s, pos := 0 }

/-- `*p` as a byte (0 at the terminator). -/
@[inline] def peek (p : CPtr) : UInt8 := cget p.buf p.pos

/-- `p[i]` for a possibly negative `i` (`input[-1]`, `vglobp[-2]`); 0 when the
address is before the start or past the end. -/
@[inline] def get (p : CPtr) (i : Int) : UInt8 :=
  let j := (p.pos : Int) + i
  if j < 0 then 0 else cget p.buf j.toNat

/-- `p + n`. -/
@[inline] def add (p : CPtr) (n : Nat) : CPtr := { p with pos := p.pos + n }

/-- `p + 1`. -/
@[inline] def next (p : CPtr) : CPtr := { p with pos := p.pos + 1 }

/-- `p - 1` (`--globp`, ex_voper.c:744); stays at 0 at the start. -/
@[inline] def prev (p : CPtr) : CPtr := { p with pos := p.pos - 1 }

/-- The C string `p` points to (up to, not including, the terminator). -/
def rest (p : CPtr) : ByteArray := cstrFrom p.buf p.pos

end CPtr

/-- Values of the `shand` variables (`oldhup`, `oldquit`, `oldxfsz`, the
locals `dsavint`, `Oint`): `SIG_DFL`, `SIG_IGN`, or one of the reference's
handler functions (every function ever passed to `signal`/`setsig`: ex.c:360
`onhup`, ex_v.c:407 `onintr`, ex.c:535 `onsusp`, ex_v.c:176 `onwinch`,
ex_v.c:490 `vintr`, ex_vget.c:849 `trapalarm`).  The C code stores and
compares these pointers (`oldhup == SIG_DFL`). -/
inductive SigHandler where
  | dfl
  | ign
  | onhup
  | onintr
  | onsusp
  | onwinch
  | vintr
  | trapalarm
  deriving Inhabited, BEq, DecidableEq, Repr

/-- The disposition the OS adapter has to install for a handler value. -/
def SigHandler.toSigMode : SigHandler → Sys.SigMode
  | .dfl => .dfl
  | .ign => .ign
  | _ => .catch

/-! ### Options (ex.h:284-308, ex_data.c) -/

/-- ex.h:291 `struct option` — an entry of the option table.  `osvalue` is the
C pointer to the option's string buffer: a reference to the *shared* cell
(`direct`, `paragraphs`, `sections`, `shell`, `tags`, `ttylongname`), so that
e.g. `svalue(SHELL)` and `shell` stay the same object and `term`/`ttytype`
share `ttylongname`, exactly as in the reference.  `ovalue`/`odefault` are C
`short`s. -/
structure Option_ where
  /-- option name -/
  oname : ByteArray
  /-- abbreviation (`0` in ex_data.c → `none`) -/
  oabbrev : Option ByteArray := none
  /-- Types -- `ONOFF`, `NUMERIC`, `STRING`, `OTERM` -/
  otype : Int
  /-- Default value -/
  odefault : Int := 0
  /-- Current value -/
  ovalue : Int := 0
  /-- string value buffer (null for non-string options) -/
  osvalue : Option (Cell ByteArray) := none
  deriving Inhabited

/-- ex.h:300 `ONOFF` — option type: toggle. -/
def ONOFF : Int := 0
/-- ex.h:301 `NUMERIC` — option type: number. -/
def NUMERIC : Int := 1
/-- ex.h:302 `STRING` — option type: string (SHELL or DIRECTORY …). -/
def STRING : Int := 2
/-- ex.h:303 `OTERM` — option type: terminal type. -/
def OTERM : Int := 3

/-- ex.h:473 `direct` (ex_data.c:97) — temp file goes here; the buffer behind
`svalue(DIRECTORY)`.  Capacity `ONMSZ`. -/
initialize direct : Cell ByteArray ← Cell.new (b!"/var/tmp")

/-- ex_data.c:100 `paragraphs` — the buffer behind `svalue(PARAGRAPHS)`:
-ms, -mm, -me macros and bare nroff.  Capacity `ONMSZ`. -/
initialize paragraphs : Cell ByteArray ← Cell.new (b!"IPLPPPQPP LIpplpipbp")

/-- ex_data.c:106 `sections` — the buffer behind `svalue(SECTIONS)`.
Capacity `ONMSZ`. -/
initialize sections : Cell ByteArray ← Cell.new (b!"NHSHH HUnhsh")

/-- ex.h:474 `shell` (ex_data.c:111) — copied to be settable; the buffer
behind `svalue(SHELL)`.  Capacity `ONMSZ`. -/
initialize shell : Cell ByteArray ← Cell.new (b!"/bin/sh")

/-- ex_data.c:113 `tags` — the buffer behind `svalue(TAGS)`.  Capacity
`ONMSZ`. -/
initialize tags : Cell ByteArray ← Cell.new (b!"tags /usr/lib/tags")

/-- ex.h:475 `ttylongname` (ex_data.c:117) — a long and pretty name of the
terminal; the buffer behind both `svalue(TERM)` and `svalue(TTYTYPE)`.
Capacity `ONMSZ`. -/
initialize ttylongname : Cell ByteArray ← Cell.new (b!"dumb")

/-- ex.h:308 `options` (ex_data.c:123) — the option table, indexed by the
constants of `Vi.G.Vars`.  It has `NOPTS` entries: the reference's terminating
all-zero entry `options[NOPTS]` is not stored (loops `for (op = options;
op->oname; op++)` run over `0 … NOPTS-1`). -/
initialize options : Cell (Array Option_) ← Cell.new #[
  { oname := (b!"autoindent"), oabbrev := some (b!"ai"), otype := ONOFF },
  { oname := (b!"autoprint"), oabbrev := some (b!"ap"), otype := ONOFF, odefault := 1, ovalue := 1 },
  { oname := (b!"autowrite"), oabbrev := some (b!"aw"), otype := ONOFF },
  { oname := (b!"beautify"), oabbrev := some (b!"bf"), otype := ONOFF },
  { oname := (b!"directory"), oabbrev := some (b!"dir"), otype := STRING, osvalue := some direct },
  { oname := (b!"edcompatible"), oabbrev := some (b!"ed"), otype := ONOFF },
  { oname := (b!"errorbells"), oabbrev := some (b!"eb"), otype := ONOFF },
  { oname := (b!"exrc"), oabbrev := some (b!"ex"), otype := ONOFF },
  { oname := (b!"flash"), oabbrev := some (b!"fl"), otype := ONOFF, odefault := 1, ovalue := 1 },
  { oname := (b!"hardtabs"), oabbrev := some (b!"ht"), otype := NUMERIC, odefault := 8, ovalue := 8 },
  { oname := (b!"ignorecase"), oabbrev := some (b!"ic"), otype := ONOFF },
  { oname := (b!"lisp"), otype := ONOFF },
  { oname := (b!"list"), otype := ONOFF },
  { oname := (b!"magic"), otype := ONOFF, odefault := 1, ovalue := 1 },
  { oname := (b!"mesg"), otype := ONOFF, odefault := 1, ovalue := 1 },
  { oname := (b!"modelines"), oabbrev := some (b!"ml"), otype := ONOFF },
  { oname := (b!"number"), oabbrev := some (b!"nu"), otype := ONOFF },
  { oname := (b!"open"), otype := ONOFF, odefault := 1, ovalue := 1 },
  { oname := (b!"optimize"), oabbrev := some (b!"opt"), otype := ONOFF },
  { oname := (b!"paragraphs"), oabbrev := some (b!"para"), otype := STRING, osvalue := some paragraphs },
  { oname := (b!"prompt"), otype := ONOFF, odefault := 1, ovalue := 1 },
  { oname := (b!"readonly"), oabbrev := some (b!"ro"), otype := ONOFF },
  { oname := (b!"redraw"), otype := ONOFF },
  { oname := (b!"remap"), otype := ONOFF, odefault := 1, ovalue := 1 },
  { oname := (b!"report"), otype := NUMERIC, odefault := 5, ovalue := 5 },
  { oname := (b!"scroll"), oabbrev := some (b!"scr"), otype := NUMERIC, odefault := 12, ovalue := 12 },
  { oname := (b!"sections"), oabbrev := some (b!"sect"), otype := STRING, osvalue := some sections },
  { oname := (b!"shell"), oabbrev := some (b!"sh"), otype := STRING, osvalue := some shell },
  { oname := (b!"shiftwidth"), oabbrev := some (b!"sw"), otype := NUMERIC, odefault := TABS, ovalue := TABS },
  { oname := (b!"showmatch"), oabbrev := some (b!"sm"), otype := ONOFF },
  { oname := (b!"showmode"), oabbrev := some (b!"smd"), otype := ONOFF },
  { oname := (b!"slowopen"), oabbrev := some (b!"slow"), otype := ONOFF },
  { oname := (b!"sourceany"), otype := ONOFF },
  { oname := (b!"tabstop"), oabbrev := some (b!"ts"), otype := NUMERIC, odefault := TABS, ovalue := TABS },
  { oname := (b!"taglength"), oabbrev := some (b!"tl"), otype := NUMERIC },
  { oname := (b!"tags"), oabbrev := some (b!"tag"), otype := STRING, osvalue := some tags },
  { oname := (b!"term"), otype := OTERM, osvalue := some ttylongname },
  { oname := (b!"terse"), otype := ONOFF },
  { oname := (b!"timeout"), oabbrev := some (b!"to"), otype := ONOFF, odefault := 1, ovalue := 1 },
  { oname := (b!"ttytype"), oabbrev := some (b!"tty"), otype := OTERM, osvalue := some ttylongname },
  { oname := (b!"warn"), otype := ONOFF, odefault := 1, ovalue := 1 },
  { oname := (b!"window"), oabbrev := some (b!"wi"), otype := NUMERIC, odefault := 23, ovalue := 23 },
  { oname := (b!"wrapscan"), oabbrev := some (b!"ws"), otype := ONOFF, odefault := 1, ovalue := 1 },
  { oname := (b!"wrapmargin"), oabbrev := some (b!"wm"), otype := NUMERIC },
  { oname := (b!"writeany"), oabbrev := some (b!"wa"), otype := ONOFF }
]

/-- ex.h:305 `value(a)` (read) — `options[a].ovalue`. -/
@[inline] def value (i : Nat) : ViM Int := do
  return (← options.get)[i]!.ovalue

/-- ex.h:305 `value(a) = v` — store into the `short ovalue` field (the value
is truncated to 16 bits like the C assignment). -/
@[inline] def setvalue (i : Nat) (v : Int) : ViM Unit :=
  options.modify fun o => o.modify i fun e => { e with ovalue := cshort v }

/-- The string option buffers in the frozen binary's memory order: ex_data.c
defines `direct`, `paragraphs`, `sections`, `shell`, `tags`, `ttylongname`
(`char [ONMSZ]` each) one after the other and the linker keeps them
contiguous (nm: 0x40020, 0x40120, … 0x40520). -/
def optionBufs : Array (Cell ByteArray) := #[direct, paragraphs, sections, shell, tags, ttylongname]

/-- Position in `optionBufs` of the buffer behind string option `i`. -/
def optionBufPos (i : Nat) : Option Nat :=
  if i == DIRECTORY then some 0 else if i == PARAGRAPHS then some 1
  else if i == SECTIONS then some 2 else if i == SHELL then some 3
  else if i == TAGS then some 4 else if i == TERM || i == TTYTYPE then some 5 else none

/-- The C string read from buffer `k` of `optionBufs`.  A buffer holding
`ONMSZ` bytes without a terminator (`safecp(shell, $SHELL, ONMSZ, …)` of an
overlong `$SHELL` copies exactly `ONMSZ` bytes before it raises
"$SHELL too long", ex.c:574 / ex_subr.c:1159) runs on into the next buffer
(D-008 class 2: the bytes read are the neighbour option's value; case
RV14.START.SHELL_256.*).  The bytes behind `ttylongname` (`TCOLUMNS`) are not
modelled: no path fills `ttylongname` without a terminator. -/
def optionBufView (k : Nat) : ViM ByteArray := do
  let mut out := ByteArray.empty
  for r in optionBufs.toList.drop k do
    let b := cstr (← r.get)
    if b.size < ONMSZ then
      return out ++ b
    out := out ++ b.extract 0 ONMSZ
  return out

/-- ex.h:306 `svalue(a)` (read) — the C string at `options[a].osvalue`
(see `optionBufView`); empty for options without a string buffer (C: null
pointer). -/
def svalue (i : Nat) : ViM ByteArray := do
  match optionBufPos i with
  | some k => optionBufView k
  | none =>
    match (← options.get)[i]!.osvalue with
    | some r => r.get
    | none => return ByteArray.empty

/-- `CP(options[a].osvalue, s)` (ex_set.c:224) — overwrite the option's string
buffer; visible through every alias of the buffer (`shell`, `direct`, …).
The caller performs the reference's `ONMSZ` length check, which lets a value
of exactly `ONMSZ` bytes through (UB-SET-1): its terminating NUL then lands
on the first byte of the next buffer in memory (`optionBufs`), whose string
reads as empty from then on. -/
def setsvalue (i : Nat) (s : ByteArray) : ViM Unit := do
  match (← options.get)[i]!.osvalue with
  | some r =>
    r.set s
    if s.size ≥ ONMSZ then
      if let some k := optionBufPos i then
        if let some n := optionBufs[k + 1]? then
          n.set ByteArray.empty
  | none => return ()

/-! ### Character constants and bits (ex.h:310-346) -/

/-- ex.h:321 `CTRL(c)` — `(c) & 037`. -/
@[inline] def CTRL (c : Int) : Int := c &&& (0o37 : Int)

/-- ex.h:322 `NL` — `CTRL('j')`. -/
def NL : Int := 0o12
/-- ex.h:323 `CR` — `CTRL('m')`. -/
def CR : Int := 0o15
/-- ex.h:324 `DELETE` — see also `ATTN`, `QUIT` in `Vi.G.Tune`. -/
def DELETE : Int := 0o177
/-- ex.h:325 `ESCAPE` -/
def ESCAPE : Int := 0o33

/-- ex.h:333 `INVBIT` — cell flag: invalid/unprintable character. -/
def INVBIT : Int := 0x20000000
/-- ex.h:334 `MULTICOL` — cell flag: continuation column of a multi-column
character. -/
def MULTICOL : Int := 0x40000000

/-- ex.h:269 `EOF` -/
def EOF : Int := -1

/-- ex.h:342 `TRIM` — mask of the character part of a cell; set by `main`
(ex.c:386) to `0x6fffffff` if `mb_cur_max > 1`, else `0xff`. -/
initialize TRIM : Cell Int ← Cell.new 0

/-- ex.h:343 `QUOTE` — the quote flag passed on with characters, e.g. to the
putchar routines; set by `main` (ex.c:387) to `0x10000000` if
`mb_cur_max > 1`, else `0x100`. -/
initialize QUOTE : Cell Int ← Cell.new 0

/-- ex.h:346 `ext(c)` — `((c) & 0177) == 0`. -/
@[inline] def ext (c : Int) : Bool := c &&& (0o177 : Int) == 0

/-! ### Miscellaneous random variables used in more than one place (ex.h:367-439) -/

/-- ex.h:370 `aiflag` — append/change/insert with autoindent. -/
initialize aiflag : Cell Bool ← Cell.new false

/-- ex.h:371 `anymarks` — we have used '[a-z]. -/
initialize anymarks : Cell Bool ← Cell.new false

/-- ex.h:372 `bsize` — block size for disk i/o (`LBSIZE` or `st_blksize`). -/
initialize bsize : Cell Int ← Cell.new 0

/-- ex.h:373 `chng` — warn "No write" (change counter, compared with saved
copies: `lchng = chng - 1`). -/
initialize chng : Cell Int ← Cell.new 0

/-- ex.h:374 `Command` — name of the command being executed (for messages).
C initial value is the null pointer; it is never tested for null. -/
initialize Command : Cell ByteArray ← Cell.new ByteArray.empty

/-- ex.h:375 `defwind` — -w# change default window size. -/
initialize defwind : Cell Int ← Cell.new 0

/-- ex.h:376 `dirtcnt` — when >= `MAXDIRT`, should sync temporary. -/
initialize dirtcnt : Cell Int ← Cell.new 0

/-- ex.h:377 `dosusp` — do SIGTSTP in visual when ^Z typed. -/
initialize dosusp : Cell Bool ← Cell.new false

/-- ex.h:378 `edited` — current file is [Edited] (`edited++` only ever makes
it true). -/
initialize edited : Cell Bool ← Cell.new false

/-- ex.h:384 `fendcore` — first address in line pointer space.  In the port
this cell *is* the line table: element `i` is the `line` value `fendcore[i]`
(temp-file address incl. the global-mark bit); `zero` is index 0.  Its size
is the amount of core obtained so far: in C `main` starts with no core at
all (`fendcore = sbrk(0)`, ex.c:530) and `morelines()` (ex_subr.c:529)
obtains 1024 more `line`s per call (page size / `sizeof (line)`); the port's
`morelines` appends 1024 zero slots.  The table starts with the single slot
`zero`, because the reference stores to `*zero` regardless of the amount of
core (`synctmp`, ex_temp.c:374) — hence `fendcore.size = endcore + 3`, and
every index the reference may touch (`0 … endcore + 1`) exists.  Update with
`fendcore.modify` only (never `get` + `set`, which copies the table). -/
initialize fendcore : Cell LineTab ← Cell.new (LineTab.single 0)

/-- ex.h:379 `endcore` — last available core location, as an index into
`fendcore`.  `Int` because `main` sets it to `fendcore - 2` (ex.c:531), i.e.
−2, before the first `morelines()` (which adds 1024); the cell is
initialised to that value (the C variable is a null pointer until then). -/
initialize endcore : Cell Int ← Cell.new (-2)

/-- `*addr` for a line pointer `addr` (index into `fendcore`, given as `Int`)
that a 32-bit count overflow can drive outside the line table.  In the frozen
build `fendcore` is the start of the program break (page aligned) and the
table occupies exactly the pages obtained by `morelines` (`0 … endcore + 1`);
the break region is preceded by an unmapped gap (brk randomisation, up to
1 GiB) and followed by unmapped space, so a dereference outside
`0 … endcore + 1` dies from SIGSEGV (D-008 class 1, cases
`GENREG.CNT.V.CTRLD.MAX`, `.CTRLU.MAX`, `.CTRLF.W1`).  Inside the table the
(possibly stale) slot is read. -/
def lineDeref (addr : Int) : ViM Nat := do
  if addr < 0 || addr ≥ (← endcore.get) + 2 then
    Sys.crash
  return (← fendcore.get).getD addr.toNat 0

/-- Model of a smashed `mapmalloc` free list (D-008 class 1): set by `vswitch`
when its `mbuf`, whose size is a count computed in 32-bit `int` that wrapped
to a small positive value, is overrun by at least one whole word past the
block, i.e. the next block's header pointer is replaced by command text.  The
next `malloc` follows that pointer and dies from SIGSEGV; after `vswitch`
that is the `smalloc` at the start of `vsave`, reached by the `s` command of
the pushed macro (`operate` → `vmacchng` → `vsave`, gdb backtrace of
GENREG.CNT.V.TILDE.MAX). -/
initialize mallocSmashed : Cell Bool ← Cell.new false

/-- Model of `resetlab` left pointing into the frame of `fileinit` (D-008
class 1, deterministic): label `dumbness` arms `setexit()` and calls
`filioerr`; when that error is taken by the visual catch (`vcatch`,
`LONGJMP(vreslab)`) `resetlab` stays that dead frame until the next
`setexit()` re-arms it, and every `reset()` in between resumes `fileinit`
after its `setexit` and runs `putNFL(); cleanup(1); exitex(1)`
(ex_temp.c:134-140).  The flag is `true` exactly while `resetlab` is that
frame: set by `dumbness` when the error leaves it by another way, cleared at
every `setexit()` (`main`'s five, `source`, `onhup`, `dumbness` itself),
saved and restored by `source`'s `getexit`/`resexit`, and consulted at the
two `reset()` sites (`error1`, `source`) through `fileinitResume`, before
anything unwinds.  So an error outside the visual CATCH exits 1 in the
start-up visual session (the `setexit()` before `commands(1, 1)` in `main`
was armed before the failure; Z17.VIS.BIGFILE.READ.CLOSED) as well as after
`Q` from a `vi` command given in ex mode (GEN.DEV.MIXED.S108.I0000000); `Q`
from start-up visual returns to `main`, whose last `setexit()` re-arms. -/
initialize resetlabFileinit : Cell Bool ← Cell.new false

/-- Model of the `mapmalloc` block that the visual layer's `LBSIZE` scratch
buffers keep reusing (stale memory; the reference's choice of block depends on
the heap layout, so this is only the common case: REF-UB-GEN-3).  `vsave`, `vredraw`,
`vsync1`, `llfind`, `lsmatch` and `YANKreg` (ex_temp.c:666) each do `temp = smalloc(LBSIZE);
lcpy(temp, linebuf, LBSIZE); … free(temp)`: LIFO allocation hands them the
same block, and `lcpy` writes only the line and its NUL, so the block holds
the latest line over the tails of older ones.  The first `compile()` of a
session (`free(NULL); re.Patbuf = smalloc(2*LBSIZE + 1)`) gets that block
too (gdb: `"one two"` after `N` on a file whose first line is `one two`;
`"\0ive six"` after an empty line copied over `five six`), so
`re.Patbuf[0]` is the first byte of the last copied line — tested by
`compsub` (`&`, `~`, `s` without a pattern: "No previous substitute to
repeat" instead of "No previous regular expression", GEN.DEV.MIXED.S101.I0000005,
GEN.DEV.PTY.S102.I0000000).  Not modelled: the temporary of `vundo` (nested
around `vsave`) and blocks of other sizes carved from the same region. -/
initialize scratchLb : Cell ByteArray ← Cell.new ByteArray.empty

/-- `lcpy(temp, s, LBSIZE)` into the scratch block of `scratchLb`: the C
string `s` and its NUL over the old contents. -/
def scratchCopy (s : ByteArray) : ViM Unit :=
  scratchLb.modify fun old =>
    let t := s.push 0
    if old.size ≤ t.size then t else t ++ old.extract t.size old.size

/-- ex.h:380 `endline` (ex_cmdsub.c:94, initial value 1) — last cmd mode
command ended with \n. -/
initialize endline : Cell Bool ← Cell.new true

/-- ex.h:385 `file` — working file name.  Capacity `FNSIZE`. -/
initialize file : Cell ByteArray ← Cell.new ByteArray.empty

/-- ex.h:386 `fixedzero` — zero file size was fixed (for visual). -/
initialize fixedzero : Cell Bool ← Cell.new false

/-- ex.h:387 `genbuf` — working buffer when manipulating `linebuf`.
Capacity `MAXBSIZE` = `2*LBSIZE` bytes (calloc'ed in ex.c:302, regrown by
`grow()`). -/
initialize genbuf : Cell ByteArray ← Cell.new ByteArray.empty

/-- ex.h:388 `hush` — command line option - was given, hush up! -/
initialize hush : Cell Bool ← Cell.new false

/-- ex.h:389 `globp` — (untyped) input string to command mode; `none` is the
null pointer.  See `CPtr` for the representation. -/
initialize globp : Cell (Option CPtr) ← Cell.new none

/-- ex.h:390 `holdcm` — don't cursor address. -/
initialize holdcm : Cell Bool ← Cell.new false

/-- ex.h:391 `inappend` — in ex command append mode. -/
initialize inappend : Cell Bool ← Cell.new false

/-- ex.h:392 `inglobal` — inside g//... or v//...  `Int`: 0, 1 or 2
(ex_re.c:253 sets 2, ex_cmdsub.c:1444 tests `inglobal < 2`). -/
initialize inglobal : Cell Int ← Cell.new 0

/-- ex.h:393 `initev` — initial : escape for visual (a saved `globp`,
ex.c:641). -/
initialize initev : Cell (Option CPtr) ← Cell.new none

/-- ex.h:394 `inopen` — inside open or visual.  `Int`: −1 (ex_re.c:276,
ex_vops.c:331), 0 or 1; also used in arithmetic (ex_subr.c:1039). -/
initialize inopen : Cell Int ← Cell.new 0

/-- ex.h:395 `input` — current position in cmd line input buffer (`in_line`,
a function-static of `getach`, ex_get.c:103, capacity `BUFSIZ`); `none` is the
null pointer.  A `CPtr` because ex_io.c:881-933 and ex_cmds2.c:160 use the
pointer without access to `in_line`: the snapshot makes the reference's
"copy the rest of the line away and back" in `source()` a plain save/restore
of this cell. -/
initialize input : Cell (Option CPtr) ← Cell.new none

/-- ex.h:396 `intty` — input is a tty. -/
initialize intty : Cell Bool ← Cell.new false

/-- ex.h:397 `io` — general i/o unit (auto-closed on error!). -/
initialize io : Cell Int ← Cell.new 0

/-- ex.h:398 `lastc` (ex_get.c:91, initial value '\n') — last character
ret'd from cmd input. -/
initialize lastc : Cell Int ← Cell.new 0o12

/-- ex.h:399 `laste` — last command was an "e" (or "rec"). -/
initialize laste : Cell Bool ← Cell.new false

/-- ex.h:400 `lastmac` — last macro called for ** (a `char`). -/
initialize lastmac : Cell UInt8 ← Cell.new 0

/-- ex.h:401 `lasttag` — last argument to a tag command.  Capacity `TAGSIZE`. -/
initialize lasttag : Cell ByteArray ← Cell.new ByteArray.empty

/-- ex.h:402 `linebp` — used in substituting in \n: offset into `linebuf`
of the rest of a line split by `putline` (ex_temp.c:230); `none` is the null
pointer (ex_re.c:579). -/
initialize linebp : Cell (Option Nat) ← Cell.new none

/-- ex.h:403 `linebuf` — the primary line buffer.  Capacity `LBSIZE` bytes
(calloc'ed in ex.c:301, regrown by `grow()`). -/
initialize linebufCell : Cell ByteArray ← Cell.new ByteArray.empty

/-- Raw memory image of the reference's `linebuf` allocation.  The C buffer
keeps whatever older, longer lines left behind the current terminator, and
several reference code paths read those stale bytes deterministically
(`substitute` after an empty match at end of line, `R` in multibyte locales, …).
lean-vi 1.0.6 (D-084): ragged puts still use this image for `pkill`.
Every store into `linebuf`
is mirrored here as "the new string followed by a NUL, written from offset 0",
leaving the bytes behind it untouched — which is what the C stores do.  Read
it with `linebuf.mem`; bytes that were never written read as 0 (`cget`). -/
initialize linebufMemCell : Cell ByteArray ← Cell.new ByteArray.empty

/- `overlayCStr` (`memcpy(img, s, |s|); img[|s|] = 0` on a memory image) is
in `CODE.Vi.Core.Bytes`; `PROOF.ViProofs.Lemmas.Bytes` proves that the C string of the
image is the stored value and that the bytes behind the terminator are
untouched. -/

/-- The type of the `linebuf` variable: a `Cell ByteArray` (the C string
value, without NUL) whose stores are mirrored into the raw memory image. -/
structure LineBuf where
  private mk ::

namespace LineBuf

@[inline] def get {m : Type → Type} [MonadLiftT BaseIO m] (_ : LineBuf) : m ByteArray :=
  linebufCell.get

def set {m : Type → Type} [MonadLiftT BaseIO m] (_ : LineBuf) (v : ByteArray) : m Unit :=
  monadLift (do
    linebufMemCell.modify (overlayCStr · v)
    linebufCell.set v : BaseIO Unit)

def modify {m : Type → Type} [MonadLiftT BaseIO m] (_ : LineBuf) (f : ByteArray → ByteArray) :
    m Unit :=
  monadLift (do
    linebufCell.modify f
    let v ← linebufCell.get
    linebufMemCell.modify (overlayCStr · v) : BaseIO Unit)

def swap {m : Type → Type} [MonadLiftT BaseIO m] (_ : LineBuf) (v : ByteArray) : m ByteArray :=
  monadLift (do
    linebufMemCell.modify (overlayCStr · v)
    linebufCell.swap v : BaseIO ByteArray)

/-- The raw memory image (see `linebufMemCell`). -/
@[inline] def mem {m : Type → Type} [MonadLiftT BaseIO m] (_ : LineBuf) : m ByteArray :=
  linebufMemCell.get

end LineBuf

/-- ex.h:403 `linebuf` — the primary line buffer (see the doc comment above
`linebufCell`; use `linebuf.get/.set/.modify`, and `linebuf.mem` for the raw
memory image including stale bytes behind the terminator). -/
def linebuf : LineBuf := LineBuf.mk

/-- ex.h:404 `LBSIZE` — size of `linebuf`.  The C variable is 0 until `main`
assigns `LBSIZE0` (ex.c:301); the cell starts with that value so that the
capacity checks are meaningful in any start-up order.  Only grows
(`LBSIZE += 4096`, ex_subr.c:1215); `Nat` because it bounds `Nat` offsets
(beware of truncating subtraction in `LBSIZE - (cp - linebuf)`). -/
initialize LBSIZE : Cell Nat ← Cell.new LBSIZE0

/-- ex.h:278 `MAXBSIZE` — `2*LBSIZE`, the size of `genbuf`. -/
@[inline] def MAXBSIZE : ViM Nat := do
  return 2 * (← LBSIZE.get)

/-- ex.h:405 `listf` — command should run in list mode. -/
initialize listf : Cell Bool ← Cell.new false

/-- ex.h:406 `names` — mark registers a-z,' : `names['z'-'a'+2]`, 27 `line`
values (temp-file addresses with the low bit cleared; `init()` sets them
to 1 = unset). -/
initialize names : Cell (Array Nat) ← Cell.new (Array.replicate 27 0)

/-- ex.h:407 `notecnt` — count for notify (to visual from cmd). -/
initialize notecnt : Cell Int ← Cell.new 0

/-- ex.h:408 `numberf` — command should run in number mode. -/
initialize numberf : Cell Bool ← Cell.new false

/-- ex.h:409 `obuf` — buffer for tty output.  Capacity `BUFSIZ`; the fill
pointer `obp` is a file-static of ex_put.c. -/
initialize obuf : Cell ByteArray ← Cell.new ByteArray.empty

/-- ex.h:410 `oldhup` — previous SIGHUP handler. -/
initialize oldhup : Cell SigHandler ← Cell.new .dfl

/-- ex.h:411 `oldquit` — previous SIGQUIT handler. -/
initialize oldquit : Cell SigHandler ← Cell.new .dfl

/-- ex.h:413 `oldxfsz` — previous SIGXFSZ handler. -/
initialize oldxfsz : Cell SigHandler ← Cell.new .dfl

/-- ex.h:415 `oprompt` — saved during source (`value(PROMPT)`; ex_set.c:160
stores `1 - no`). -/
initialize oprompt : Cell Int ← Cell.new 0

/-- ex.h:416 `ospeed` — output speed (from gtty): a termios baud code (`B0` …
in `Vi.G.Tty`).  Defined by the terminal library in the reference (initial
value 0); pass it to `Sys.tputs`. -/
initialize ospeed : Cell Int ← Cell.new 0

/-- ex.h:417 `otchng` — backup `tchng` to find changes in macros. -/
initialize otchng : Cell Int ← Cell.new 0

/-- ex.h:418 `peekc` — peek ahead character (cmd mode input). -/
initialize peekc : Cell Int ← Cell.new 0

/-- ex.h:419 `pkill` — trim for put with ragged (LISP) delete: two offsets
into `linebuf` (`cursor`/`wcursor` at the time of the delete, ex_vops.c:1063);
`none` is the null pointer.  Always of size 2. -/
initialize pkill : Cell (Array (Option Int)) ← Cell.new #[none, none]

/-- ex.h:420 `pfast` — have stty -nl'ed to go faster.  `Int`: bit 1 is set by
`pstart` (ex_put.c:1115), bit 2 by `ostart` (ex_put.c:1236). -/
initialize pfast : Cell Int ← Cell.new 0

/-- ex.h:421 `pid` — process id of child. -/
initialize pid : Cell Int ← Cell.new 0

/-- ex.h:422 `ppid` — process id of parent (e.g. main ex proc). -/
initialize ppid : Cell Int ← Cell.new 0

/-- ex.h:424 `rpid` — pid returned from wait(). -/
initialize rpid : Cell Int ← Cell.new 0

/-- ex.h:425 `recov` — a `n' command is executed as `recov'. -/
initialize recov : Cell Bool ← Cell.new false

/-- ex.h:426 `ruptible` — interruptible is normal state. -/
initialize ruptible : Cell Bool ← Cell.new false

/-- ex.h:427 `seenprompt` — 1 if have gotten user input. -/
initialize seenprompt : Cell Bool ← Cell.new false

/-- ex.h:428 `shudclob` — have a prompt to clobber (e.g. on ^D). -/
initialize shudclob : Cell Bool ← Cell.new false

/-- ex.h:429 `status` — status returned from wait(). -/
initialize status : Cell Int ← Cell.new 0

/-- ex.h:430 `tchng` — if nonzero, then [Modified] (change counter). -/
initialize tchng : Cell Int ← Cell.new 0

/-- ex.h:431 `tfile` (ex_temp.c:104, initial value −1) — temporary file unit. -/
initialize tfile : Cell Int ← Cell.new (-1)

/-- Not a C global.  Set only in the filter-writer child (`filter`, ex_unix.c:342-348): that
process feeds the range to the filter while the editor itself appends the filter's output, and
both use the one temp-file descriptor.  The reference positions it with `lseek` and then reads
or writes (`blkio`), so the two processes can move the shared offset under each other
(REF-UB-S3-2, scheduler dependent).  The child of the port does its temp-file i/o with
`pread`/`pwrite` instead and sets the offset once when it is done, to where its last transfer
would have left it; `some pos` = that position, `none` = this process is not the child. -/
initialize tfileChildPos : Cell (Option Int) ← Cell.new none
/-- Not a C global: true in the filter-writer child (see `tfileChildPos`). -/
initialize tfilePositional : Cell Bool ← Cell.new false

/-- ex.h:432 `tflag` — -t option given on command line.  `Int`: 1, 0 or −1
(ex_cmdsub.c:777). -/
initialize tflag : Cell Int ← Cell.new 0

/-- ex.h:433 `vcatch` — want to catch an error (open/visual). -/
initialize vcatch : Cell Bool ← Cell.new false

/-- ex.h:434 `verbose` — -V option; print command input to stderr. -/
initialize verbose : Cell Bool ← Cell.new false

/-- ex.h:436 `writing` — 1 if in middle of a file write. -/
initialize writing : Cell Bool ← Cell.new false

/-- ex.h:437 `xchng` — suppresses multiple "No writes" in !cmd (a saved
`chng`). -/
initialize xchng : Cell Int ← Cell.new 0

/-- ex.h:438 `failed` — exit with a non-zero status. -/
initialize failed : Cell Int ← Cell.new 0

/-- ex.h:439 `exitoneof` — exit command loop on EOF. -/
initialize exitoneof : Cell Int ← Cell.new 0

/-! ### Macros (ex.h:441-467) -/

/-- ex.h:450 `FIXUNDO` — do we want to mung undo vars?  Usually yes unless in
a macro or global: `(inopen >= 0 && (inopen || !inglobal))`. -/
@[inline] def FIXUNDO : ViM Bool := do
  let i ← inopen.get
  return i ≥ 0 && (i != 0 || (← inglobal.get) == 0)

/-- ex.h:453 `eq(a, b)` — both strings non-null and `strcmp(a, b) == 0`
(comparison stops at the first NUL, like `strcmp`).  Plain `ByteArray`
arguments coerce to `some`. -/
def eq (a b : Option ByteArray) : Bool :=
  match a, b with
  | some x, some y => Id.run do
    let n := max x.size y.size
    for i in [0:n] do
      let c := cget x i
      if c != cget y i then
        return false
      if c == 0 then
        return true
    return true
  | _, _ => false

/-- ex.h:455 `lastchar()` — `lastc`. -/
@[inline] def lastchar : ViM Int := lastc.get

/-- ex.h:462 `setlastchar(c)` — `lastc = c`. -/
@[inline] def setlastchar (c : Int) : ViM Unit := lastc.set c

/-- ex.h:463 `ungetchar(c)` — `peekc = c`. -/
@[inline] def ungetchar (c : Int) : ViM Unit := peekc.set c

/-! ### Environment like memory (ex.h:469-476) -/

/-- ex.h:472 `altfile` — alternate file name.  Capacity `FNSIZE`. -/
initialize altfile : Cell ByteArray ← Cell.new ByteArray.empty

/-- ex.h:476 `uxb` — last !command for !!.  Capacity `UXBSIZE + 2`. -/
initialize uxb : Cell ByteArray ← Cell.new ByteArray.empty

/-! ### The line table (ex.h:478-498)

The editor data structure for accessing the current file consists of an
incore array of pointers into the temporary file `tfile` (`fendcore`).  To
effect undo, copies of affected lines are saved after the last line
considered to be in the buffer, between `dol` and `unddol`.  During an open or
visual, which uses the command mode undo between `dol` and `unddol`, a copy of
the entire, pre-command buffer state is saved between `unddol` and `truedol`.
All of the following are indices into `fendcore`. -/

/-- ex.h:491 `addr1` — first addressed line in a command; `none` is the null
pointer the address parser uses for "not given" (ex_cmds.c:193). -/
initialize addr1 : Cell (Option Nat) ← Cell.new none

/-- ex.h:492 `addr2` — second addressed line; `none` is the null pointer
(ex_cmds.c:163, ex_addr.c:122). -/
initialize addr2 : Cell (Option Nat) ← Cell.new none

/-- FIX10: `addr2` below `zero`.  While `dol < zero` (see `dol`) the reference
stores `addr2 = dol` in three places: `%` (ex_cmds.c:197), `setall`
(ex_addr.c:182) and the clip of `setcount` (ex_addr.c:155).  The `Nat` cell
`addr2` cannot hold it; `some v` here means "`addr2` is `v` (< 0)", with
`addr2` itself holding `some 0`.  Set only by those three stores, cleared by
every other store of `addr2` that can follow them (`clrAddr2Neg`: the start of
each command in `commands`, `setdot1`'s default).  Read through `addr2I` by
the code that compares or counts with `addr2` (setdot1, setcount, zop, the
commands that take a count). -/
initialize addr2Neg : Cell (Option Int) ← Cell.new none

/-- FIX10: `addr1` below `zero`, as `addr2Neg` (the only store: `setcount`'s
`addr1 = addr2` after `%`, ex_addr.c:148). -/
initialize addr1Neg : Cell (Option Int) ← Cell.new none

/-- `addr1` as a signed pointer (`none` = the null pointer). -/
def addr1I : ViM (Option Int) := do
  if let some v ← addr1Neg.get then return some v
  return (← addr1.get).map Int.ofNat

/-- `addr2` as a signed pointer (`none` = the null pointer). -/
def addr2I : ViM (Option Int) := do
  if let some v ← addr2Neg.get then return some v
  return (← addr2.get).map Int.ofNat

/-- `addr1 = v` for a value that may lie below `zero` (FIX10). -/
def setAddr1I (v : Option Int) : ViM Unit := do
  match v with
  | some x =>
    if x < 0 then
      addr1.set (some 0)
      addr1Neg.set (some x)
    else
      addr1.set (some x.toNat)
      addr1Neg.set none
  | none =>
    addr1.set none
    addr1Neg.set none

/-- Forget the below-`zero` shadows of `addr1`/`addr2` (FIX10). -/
def clrAddrNeg : ViM Unit := do
  addr1Neg.set none
  addr2Neg.set none

/-- `addr2 = v` for a value that may lie below `zero` (FIX10). -/
def setAddr2I (v : Int) : ViM Unit := do
  if v < 0 then
    addr2.set (some 0)
    addr2Neg.set (some v)
  else
    addr2.set (some v.toNat)
    addr2Neg.set none

/-- ex.h:493 `dol` — last line in buffer.  `Int` (FIX10, D-025 item 2): the
reference can leave `dol` *below* `zero`.  `init()` (ex.c:247-260) resets
`dol`, `unddol`, `truedol` and `undkind` but keeps `undap1`/`undap2`/`unddel`
of the previous buffer; when no file is read (a file that does not exist, a
directory) nothing resets them, and `u!` (`undo(1)` skips `somechange`)
replays the stale range: `newdol -= undap2 - undap1` gives `dol = zero - k`
(ex_cmdsub.c:1137, 1187).  The value is a function of the session (D-008
class 2) and is modelled: comparisons and arithmetic on `dol` are signed as in
C; a dereference of a slot below `zero` dies from SIGSEGV (the slots in front
of the initial program break are unmapped: class 1, `lineDeref`).  Code that
needs a table index uses `dolN`. -/
initialize dol : Cell Int ← Cell.new 0

/-- `dol` as a line-table index, for the uses that index the table at or
around `dol` or that cannot be reached while `dol < zero` (each use is listed
in docs/notes/worker-reports/s5-fix10.md).  Below `zero` the reference
dereferences unmapped memory in front of the line table: SIGSEGV (D-008
class 1). -/
def dolN : ViM Nat := do
  let d ← dol.get
  if d < 0 then Sys.crash
  return d.toNat

/-- ex.h:494 `dot` — current line. -/
initialize dot : Cell Nat ← Cell.new 0

/-- ex.h:495 `one` — first line (`zero + 1`, set by `init()` ex.c:254; the
cell starts with that value). -/
initialize one : Cell Nat ← Cell.new 1

/-- ex.h:496 `truedol` — end of all lines, including saves.  `Int` like
`dol` (FIX10): `squish` (`truedol -= unddol - dol`) and `save` (`truedol +=
more`) carry a `dol` below `zero` into it. -/
initialize truedol : Cell Int ← Cell.new 0

/-- ex.h:497 `unddol` — end of undo saved lines.  `Int` like `dol` (FIX10:
`squish` sets `unddol = dol`, `save` adds a negative `more`). -/
initialize unddol : Cell Int ← Cell.new 0

/-- `truedol` as a line-table index; crashes below `zero` (see `dolN`). -/
def truedolN : ViM Nat := do
  let d ← truedol.get
  if d < 0 then Sys.crash
  return d.toNat

/-- `unddol` as a line-table index; crashes below `zero` (see `dolN`). -/
def unddolN : ViM Nat := do
  let d ← unddol.get
  if d < 0 then Sys.crash
  return d.toNat

/-- ex.h:498 `zero` — points to empty slot before one: always index 0
(`zero = fendcore`, ex.c:253). -/
initialize zero : Cell Nat ← Cell.new 0

/-! ### Undo information (ex.h:500-525)

For most commands we save lines changed by salting them away between `dol`
and `unddol` before they are changed.  The lines put here go back after
`unddel`, and to complete the undo we delete the lines [`undap1`,`undap2`). -/

/-- ex.h:514 `undkind` — one of `UNDCHANGE` … `UNDPUT`. -/
initialize undkind : Cell Int ← Cell.new 0

/-- ex.h:516 `unddel` — saved deleted lines go after here (index into
`fendcore`).  `Int` because the reference really forms `zero - 1`: `save()`
of a range that starts at line 0 (`0,2>`, `0,2s/…/…/`, `0,2y`) stores
`unddel = a1 - 1`, and `undo` puts the saved lines back at `unddel + 1`,
i.e. at `zero` itself (EXL.UNDO.SAVE.ZERO.*). -/
initialize unddel : Cell Int ← Cell.new 0

/-- ex.h:517 `undap1` — beginning of new lines (index into `fendcore`). -/
initialize undap1 : Cell Nat ← Cell.new 0

/-- ex.h:518 `undap2` — new lines end before undap2 (index into `fendcore`). -/
initialize undap2 : Cell Nat ← Cell.new 0

/-- TODO(G): move — `undap2` (ex.h:518) should be an `Int` cell.  The
reference lets it run below the start of the line table: `delete` inside a
macro (`!FIXUNDO`) does `undap2 -= i` on whatever stale value an earlier
command left, the appends of the macro count it up again (`undap2++`), and a
following `undo` computes `undap2 - undap1` from the result.  The `Nat` cell
of `Vi.G.Ex` cannot hold such a value, so this cell keeps the distance below
`zero` while the global holds 0: the pointer value is `undap2` if that is
positive, else `-undap2low`.  (Moved here from ExCmdsub by FIX10: `save` stores `a2 + 1`, below `zero` when
`a2` is a `dol` below `zero`.)  The other stores are positive values into `undap2` (which makes the excess stale, as intended) or reads it in
open/visual, where it is in range. -/
initialize undap2low : Cell Int ← Cell.new 0

/-- `undap2` as the (possibly negative) pointer value, see `undap2low`. -/
def getUndap2 : ViM Int := do
  let v ← undap2.get
  if v > 0 then
    return (v : Int)
  return -(← undap2low.get)

/-- `undap2 = v` for a possibly negative pointer value, see `undap2low`. -/
def setUndap2 (v : Int) : ViM Unit := do
  if v ≥ 0 then
    undap2.set v.toNat
    undap2low.set 0
  else
    undap2.set 0
    undap2low.set (-v)

/-- Model of the C null pointer in `undap1` (D-008 class 1): true until the
first assignment of `undap1` from a line address.  Until then the reference's
`undap1` is NULL and `undap2` is NULL plus the number of lines appended
without undo bookkeeping, so `undo` (`u!` before any undoable command)
dereferences NULL-based addresses and dies from SIGSEGV (REF-UB-A1-3,
cases `MISC.FAULT.UNDOB.*`).  Every store goes through `setUndap1`. -/
initialize undap1Null : Cell Bool ← Cell.new true

/-- FIX10: `undap1` below `zero` (the pointer is `-undap1low` while the cell
holds 0 and `undap1low > 0`).  Only `undo` stores such a value (`undap1 = jp`
with `jp = unddel + 1` after a `delete` of a range starting below `zero`:
`%d 2` while `dol < zero`); only `undo`/`somechange` read it (`getUndap1`).
Every other store goes through `setUndap1`, which clears it. -/
initialize undap1low : Cell Int ← Cell.new 0

/-- `undap1 = v` (clears the null-pointer model `undap1Null`). -/
@[inline] def setUndap1 {m : Type → Type} [Monad m] [MonadLiftT BaseIO m] (v : Nat) : m Unit := do
  undap1.set v
  undap1low.set 0
  undap1Null.set false

/-- `undap1` as a signed pointer (see `undap1low`). -/
def getUndap1 : ViM Int := do
  let l ← undap1low.get
  if l > 0 then return -l
  return ((← undap1.get : Nat) : Int)

/-- `undap1 = v` for a possibly negative pointer (see `undap1low`). -/
def setUndap1I (v : Int) : ViM Unit := do
  if v ≥ 0 then
    setUndap1 v.toNat
  else
    undap1.set 0
    undap1low.set (-v)
    undap1Null.set false

/-- FIX13 (D-008 class 2): visual can run with `dot == zero` (`:0;p` fails
after `;` stored the address), and the whole-line `O` and `P` then do
`dot--` (ex_vops.c:747, ex_vmain.c:858): `dot = zero - 1`, and the following
`append(f, zero - 1)` (ex_cmdsub.c:104) stores its first line **in slot
`zero`** and moves the old slot `zero` up behind the new lines; no slot below
`zero` is read or written on these paths.  The `Nat` cell `dot` cannot hold
`zero - 1`: the callers append after `zero` instead (new lines in slots
`zero + 1 .. zero + n`, `dot = zero + n`) and call this for the `n` lines
appended, which puts the table and `dot` where the reference has them. -/
def appendedBelowZero (n : Nat) : ViM Unit := do
  if n == 0 then
    return
  let z ← zero.get
  fendcore.modify fun t => Id.run do
    let old := t.getD z 0
    let mut t := t
    for k in [0:n] do
      t := t.setIfInBounds (z + k) (t.getD (z + k + 1) 0)
    return t.setIfInBounds (z + n) old
  dot.modify (· - 1)

/-- Model of the start-up state before `init()` (ex.c:584-625: EXINIT and the
`.exrc` files run before `init()`): the line-table pointers `zero`, `one`,
`dot`, `dol`, `unddol`, `truedol` are still C null pointers.  The reference
dies from SIGSEGV at the first dereference of one of them (REF-UB-A3-002,
D-008 class 1, cases `MISC.FAULT.PREINIT.*`); the port's index space has no
null pointers, so the dereference sites test this flag (`markpr`, `save`,
`putfile`, `append`, `getmark`, `YANKreg`).  Cleared by `init`. -/
initialize preinit : Cell Bool ← Cell.new true

/-- ex.h:519 `undadot` — if we saved all lines, dot reverts here (index into
`fendcore`). -/
initialize undadot : Cell Nat ← Cell.new 0

/-- ex.h:521 `UNDCHANGE` -/
def UNDCHANGE : Int := 0
/-- ex.h:522 `UNDMOVE` -/
def UNDMOVE : Int := 1
/-- ex.h:523 `UNDALL` -/
def UNDALL : Int := 2
/-- ex.h:524 `UNDNONE` -/
def UNDNONE : Int := 3
/-- ex.h:525 `UNDPUT` -/
def UNDPUT : Int := 4

/-! ### Output function pointers (ex.h:527-529, ex_put.c:102-104)

The C code assigns, saves, restores and compares these pointers; the port
stores a tag.  The dispatchers (`outchar`, `putchar` → `(*Putchar)(c)`,
`pline`) are declared by the `Vi.H.ExPut` owner. -/

/-- Every function ever assigned to `Outchar`: `termchar` (ex_put.c:102,1051),
`vputchar` (ex_cmds2.c:299, ex_v.c:220,337, ex_vmain.c:1343, ex_vops2.c:431,636,
ex_vput.c:897), `vinschar` (ex_vops.c:226, ex_vops2.c:427,638) and `qcount`
(ex_subr.c:691,904, ex_put.c:316). -/
inductive OutcharTag where
  | termchar
  | vputchar
  | vinschar
  | qcount
  deriving Inhabited, BEq, DecidableEq, Repr

/-- Every function ever assigned to `Putchar`: `normchar` (ex_put.c:103,113)
and `listchar` (ex_put.c:113). -/
inductive PutcharTag where
  | normchar
  | listchar
  deriving Inhabited, BEq, DecidableEq, Repr

/-- Every function ever assigned to `Pline`: `normline` (ex_put.c:104,124,
ex_vget.c:428) and `numbline` (ex_put.c:124). -/
inductive PlineTag where
  | normline
  | numbline
  deriving Inhabited, BEq, DecidableEq, Repr

/-- ex.h:527 `Outchar` (ex_put.c:102, initial value `termchar`) — the low
level character output routine currently in effect. -/
initialize Outchar : Cell OutcharTag ← Cell.new .termchar

/-- ex.h:528 `Pline` (ex_put.c:104, initial value `normline`) — the line
printing routine currently in effect. -/
initialize Pline : Cell PlineTag ← Cell.new .normline

/-- ex.h:529 `Putchar` (ex_put.c:103, initial value `normchar`) — the
character printing routine currently in effect. -/
initialize Putchar : Cell PutcharTag ← Cell.new .normchar

/-! ### Remaining variables (ex.h:543-547) -/

/-- ex.h:543 `cntrlhm` — the message "^H discarded\n" (set by `main`,
ex.c:521; `checkjunk` writes its first 13 bytes). -/
initialize cntrlhm : Cell ByteArray ← Cell.new ByteArray.empty

/-- ex.h:547 `mb_cur_max` — `MB_CUR_MAX` of the locale, set at start-up from
`Sys.setlocaleCtype` (ex.c:380). -/
initialize mb_cur_max : Cell Int ← Cell.new 0

end Vi
