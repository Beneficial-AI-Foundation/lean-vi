# Porting conventions (reference C → Lean 4 engine)

The candidate is a re-implementation of the pinned reference
(`oracle/src`, resolved copy with identical line numbers in `oracle/resolved`)
in Lean 4.  Because the compatibility contract covers intermediate screen
states, transcripts, partial effects of failed commands and limits, the Lean
engine follows the reference's structure function by function.  These rules
keep independently ported modules compatible.  **Follow them exactly; if a rule
cannot work for a specific function, document the deviation in that function's
doc comment.**

Paths that start with `SRC/` are paths of the app repository.  Paths that start
with `oracle/`, and `docs/DECISIONS.md`, are paths of the evidence repository.
`oracle/src` (the reference's source: Heirloom ex/vi at commit 3f1e9786) and
`oracle/resolved` are not committed there: the source is unpacked from
`oracle/archive/` and `oracle/resolve-source.sh` writes the resolved copy, as
`docs/BUILDING.md` of the evidence repository describes.

## 1. Project layout (`SRC/LEAN/CODE/`)

| Path | Content |
| --- | --- |
| `Vi/Basic.lean` | `ViM` monad, `Unwind`, `Cell` |
| `Vi/Syntax.lean` | the port's own syntax: `forward_decl` / `forward_impl`, `b!"…"`; kept out of the modules the proofs import |
| `Vi/Sys.lean` | OS adapter declarations (`SRC/NATIVE/lvplat.c`; on macOS `lvplat_darwin.c`, which includes it) |
| `Vi/CStr.lean` | byte-string helpers (`cget`, …) |
| `Vi/G/<Header>.lean` | global variables and constants of one C header (`Ex` = ex.h, `Tune` = ex_tune.h, `Tty` = ex_tty.h, `Vis` = ex_vis.h, `Temp` = ex_temp.h, `Re` = ex_re.h, `Argv` = ex_argv.h) |
| `Vi/H/<File>.lean` | "header" of one C file: a `forward_decl` for every function of that file that is called from another file, plus types shared with callers |
| `Vi/<File>.lean` | implementation of one C file (`ExSubr` = ex_subr.c, `ExVmain` = ex_vmain.c, …): file-static variables, private helpers and a `forward_impl` for every declared function |
| `Vi/Core/*.lean` | pure, proof-carrying functions used by the engine (line table, block codec, regex …) |
| `Main.lean` | entry point (module `CODE.Main`) |

Module naming: `ex_cmdsub.c` → `CODE.Vi.ExCmdsub` / `CODE.Vi.H.ExCmdsub`, `ex.c` → `CODE.Vi.Ex`,
`printf.c` → `CODE.Vi.Printf`, `exrecover.c` → `CODE.Vi.Exrecover`, etc.

**Import rule.** An implementation module imports `CODE.Vi.Basic`, `CODE.Vi.Sys`,
`CODE.Vi.CStr`, `CODE.Vi.G.*`, `CODE.Vi.Core.*` and **headers** `CODE.Vi.H.*` only — never another
implementation module.  Every cross-file call therefore goes through a
`forward_decl`; modules compile independently and in any order, exactly like C
translation units.  All declarations live in `namespace Vi` (no sub-namespaces
for functions and globals), so the C names stay globally unique and greppable.

Build: `SRC/scripts/build.sh` (serialises concurrent builds with a lock; pass
module names to build only those, e.g. `SRC/scripts/build.sh CODE.Vi.ExSubr`).  Do not run a
bare `lake build` while another build runs in the same tree.

## 2. Names

* Keep the C identifier for every function, global and file-static
  (`vgetline`, `dot`, `tchng`, `Putchar`).  If it is a Lean keyword or would be
  ambiguous inside `namespace Vi` (`open`, `end`, `at`, `from`, `show`, `do`,
  `in`, `then`, `else`, `if`, `fun`, `have`, `let`, `match`, `with`, `where`,
  `by`, `local`, `instance`, `variable`, `import`, `export`, `private`), append
  one underscore (`end_`).  Clashes between a file-static and a global of the
  same name in different C files: prefix the static with the file tag
  (`vmain_lastcp`).
* C macros that are functions become `@[inline] def`s with the macro's name;
  constants keep their name (`def ESCAPE : Int := 0o33`).
* Every ported function carries a doc comment with its anchor:
  `/-- ex_subr.c:412 `getmark` … -/`.

## 3. Type mapping

| C | Lean | Notes |
| --- | --- | --- |
| `char` holding one byte of text | `UInt8` | |
| `int`/`short`/`cell` holding a character, a wide character, a character with flag bits (`QUOTE`, `INVBIT`, `MULTICOL`, `TRIM`) or `EOF` (−1) | `Int` | bit operations via `&&&`, `|||`, `^^^` on `Int` |
| `int`/`short`/`long` counters, columns, sizes, flags-as-int, return codes | `Int` | **default for every C integer**; C code freely goes negative (`cnt - 1`, `-1` sentinels) |
| value that is only ever an index/offset into a buffer or table, or a file size | `Nat` | when subtracting `Nat`s guard the underflow explicitly, the C original relied on signed arithmetic |
| `bool` (`short`) used strictly as 0/1 | `Bool` | if the C code stores other values or does arithmetic/comparisons with it (e.g. `inopen` may be −1, `hold`, `splitw` counters) use `Int` and say so in the doc comment |
| `line` (temp-file address incl. the global-mark bit) | `Nat` | |
| `line *` (pointer into the line table: `dot`, `dol`, `addr1`, `zero` …) | `Nat` | index into the single line table `fendcore`; `zero` is index 0, `one` is 1. `NOLINE`/null → `Option Nat` only where the C code really uses a null pointer; otherwise plain `Nat` |
| `char *` used as a C string value (file names, option values, messages, register contents, command text) | `ByteArray` | content **without** the terminating NUL; a nullable string is `Option ByteArray` |
| `char *` pointing *into* a known buffer (`linebp`, `input`, `gcursor` …) | `Nat` | offset into that buffer (`linebuf`, `genbuf`, …); the doc comment names the buffer.  The NUL terminator is represented by the end of the `ByteArray` (`cget buf i = 0` for `i ≥ size`) |
| the visual-mode `linebuf` pointers `cursor`, `wcursor`, `vcursor` … and parameters derived from them | `Int` (nullable: `Option Int`) | offset into `linebuf`; `Int` because the reference really forms `linebuf - 1` (e.g. `wcursor` after `w` onto an empty line) and passes it on.  The declared type in `CODE.Vi.G.Vis` / the header is authoritative |
| `char buf[N]` global scratch buffers | `IO.Ref ByteArray` | keep the reference's capacity checks: a C check `if (p >= &buf[N])` stays as a length check against `N` |
| function pointers (`Putchar`, `Outchar`, `Pline`, `shand`) | an `inductive` tag + a dispatcher function | the C code compares function pointers; tags make that possible.  Dispatchers are declared in the header of the file that owns the pointer |
| `struct` | `structure` with the same field names | |
| `FILE`-less raw fds (`io`, `tfile`) | `Int` | pass `.toUInt32` to `Sys` |
| `JMP_BUF` save/restore (`getexit`/`setexit`/`resexit`) | `try … catch` | see §5 |
| `printf`-style varargs | `(fmt : ByteArray) (args : Array FmtArg)` | `FmtArg` is defined in `CODE.Vi.H.Printf` |

`Int` bit operations (`&&&`, `|||`, `^^^`, two's complement) are provided by
`CODE.Vi.G.IntBits` (imported through `CODE.Vi.G.Ex`); give numeric literals next to
them a type (`c &&& (0o177 : Int)`).  Do not `open Vi.Sys` inside
`namespace Vi` (`Sys.argv` would clash with the global `argv`); write `Sys.read`.

String literals: `b!"text"` (`ByteArray`).  `catgets(catd, 1, N, "text")` is
just `"text"` (LANGMSG is not compiled).  Keep every message byte-for-byte,
including leading spaces and the `|` terse/verbose separators.

## 4. Global state

The reference's global and file-static variables become single-owner cells
(`Vi.Cell`, defined in `CODE/Vi/Basic.lean`; same interface as `IO.Ref`):

```lean
/-- ex.h:251 `dot` — current line (index into the line table). -/
initialize dot : Cell Nat ← Cell.new 0
```

* Read with `dot.get`, write with `dot.set v`, update with `dot.modify f`
  (also `modifyGet`, `swap`).
* **Never declare a global with `IO.Ref`/`IO.mkRef`**: a reference created by
  `initialize` is a persistent runtime object and every value stored in it is
  marked shared, so arrays and byte buffers held there are copied in full on
  every update (measured: quadratic file loading).  `Cell` keeps its value in
  a plain table of the native adapter, so `modify` hands the function a
  uniquely owned value and array updates are in place.  `IO.mkRef` is fine
  for refs created at run time inside a function (locals captured across
  helper functions, heap-allocated buffers the C code reaches by pointer).
* **Arrays and byte buffers must be updated with `.modify`** (never
  `let a ← r.get; r.set (a.set! i v)`, which copies the whole array because the
  cell still holds a reference).  For loops over a large array use one
  `r.modify fun a => Id.run do …`.
* `linebuf` is a `LineBuf` (`CODE.Vi.G.Ex`): `linebuf.get/.set/.modify` work on
  the C-string value (no NUL, no stale tail), and every store is mirrored
  into a raw memory image, `linebuf.mem`, that keeps the bytes older, longer
  lines left behind the terminator.  Where the reference reads `linebuf`
  memory at or behind the NUL (`*loc2` after an empty match at end of line,
  `vmaxrep` in multibyte locales, a stale byte tested by a motion …) read
  `linebuf.mem` with `cget` — that behaviour is deterministic in the
  reference and must match.  Two such reads are not followed since 1.0.6
  (D-084): `lcat` ends its result directly after the copied bytes, and
  `vchange` takes nothing from behind the terminator when a range across
  lines ends there.
* Variables of a C header go to the matching `CODE/Vi/G/*.lean`; file-statics
  (including function-local `static`s) live in the implementation module that
  owns them, immediately above their first user.
* The initial value is the C initial value (zero/NULL when uninitialised).
* State changed before an error is thrown stays changed (like C globals across
  `longjmp`).  Do not "roll back" anything the reference does not roll back.

## 5. Control flow

* `error(...)`, `serror`, `syserror`, `filioerr`, `reset()` etc. never return:
  their Lean type ends in `ViM α`.  `reset()` is `throw Unwind.reset`;
  `LONGJMP(vreslab, 1)` is `throw Unwind.vreset`.
* A `setexit()`/`SETJMP(resetlab)` region is a `try … catch`:

  ```c
  getexit(osetexit);            // save
  if (setexit() == 0) { BODY } else { HANDLER }
  resexit(osetexit);            // restore
  ```
  becomes
  ```lean
  try BODY catch
    | .reset => HANDLER
    | e => throw e
  ```
  `CATCH … ONERR … ENDCATCH` (visual) is the same with `.vreset`, and must
  set/clear `vcatch` exactly as the macro does.  `Unwind.exit` is never caught
  except at the very top of `main`; `Unwind.winch` (the SIGWINCH handler's
  `LONGJMP(venv, 1)`) is caught only at the `SETJMP(venv)` sites in
  `oop`/`vop`.  Handlers therefore always end with `| e => throw e`.
* Header declarations use the form `forward_decl name : T` followed by
  `/-- doc -/ add_decl_doc name` (a doc comment cannot precede `forward_decl`).
  Where the C code installs a `setexit` and *returns* while it is still armed
  (the main command loops), the corresponding Lean loop body is wrapped in the
  `try`, and the code after the `setexit()` call that runs on the longjmp
  return path becomes the `catch` branch followed by re-entering the loop.
* `goto` inside a function: restructure with local `let rec`/loops/flags
  preserving the exact order of side effects.  Fall-through `switch` cases: make
  the shared tail a local function.
* `exitex(n)` terminates through `throw (Unwind.exit n)` after performing the
  reference's clean-up; in a forked child use `Sys.exitNow`.
* Asynchronous signals.  C handlers that only set a flag are ported as is.
  C handlers that run editor code or `longjmp` (`onintr`, `onhup`, `onsusp`,
  `onwinch`, `onemt`) cannot run asynchronously in Lean: `setsig` registers the
  Lean handler, the native layer only records the arrival, and the engine calls
  `pollsig` (declared in `CODE.Vi.H.ExSubr`) at its *poll points*, which runs the
  pending handlers in the main thread.  Mandatory poll points: after every
  terminal/file `read`/`write`/`wait` that returned `EINTR` or completed, once
  per iteration of every loop over buffer lines or over macro/mapping
  expansion, and once per output flush.

## 6. Bytes, characters, locale

* File text, registers, command lines and paths are bytes.  Never convert
  editor data to `String`.
* Multibyte handling mirrors the reference's macros (`nextc`, `colsc`,
  `skipleft`, `skipright`, `samechar`, `xisalpha` …): they are ported once in
  `CODE.Vi.H.ExSubr`/`CODE.Vi.ExSubr` on top of the `Sys` locale primitives and used
  everywhere else.  Do not use Lean's `Char`/Unicode tables for classification
  or width.
* `mb_cur_max` is the global set at start-up from `Sys.setlocaleCtype`.

## 7. Fidelity rules

* Port **every** branch that is compiled in the frozen build (see
  `oracle/resolved`), including error paths, limits (`LBSIZE`, `ESIZE`,
  `TUBESIZE`, register and macro limits) and odd corners.  Do not add
  behaviour, "fix" bugs, or simplify control flow in a way that changes the
  order of observable effects (terminal output bytes, file writes, state
  updates that a later command can observe).
* Where the C code has undefined behaviour or depends on uninitialised memory,
  stop and record it in `docs/DECISIONS.md` (id, source anchor, the narrow
  decision) instead of guessing silently.
* Output is produced through the ported `putchar`/`Outchar`/`putpad`/`flush`
  machinery only, so terminal byte order and flush points match the reference.
* No arbitrary recursion or input budgets.  Use `partial def` freely for loops
  the C code writes as loops; the engine is `IO` code and is not the subject of
  termination proofs.  Pure functions destined for proofs go to `CODE/Vi/Core`.
* Performance: per-line and per-byte loops must not copy buffers (see §4) and
  must not be quadratic where the C code is linear.
