# Rules for changes to lean-vi

These rules keep the repository in the shape the Lean app store (VeriApps) certifies. They
apply to every later change, whoever or whatever makes it.

## VeriApps conventions

- Layout: `SRC/LEAN` is the Lake project with `CODE` (implementation, modules `CODE.Vi.*`), `SPEC`
  (statements, namespace `ViSpec`) and `PROOF` (proofs, namespace `ViProofs`). CODE imports
  neither SPEC nor PROOF; SPEC imports CODE only (and `SPEC/ViSpec/Definitions`).
- VeriLib's analysis: no `srcDir` (module `A.B` lives in `SRC/LEAN/A/B.lean`), no custom
  `buildDir` or `leanLibDir`, and the default targets (the libraries `CODE`, `SPEC`, `PROOF` and
  the editor `ex`) load into one environment: no duplicate names, one `main`. The other
  executables (`exrecover`, `expreserve`, `retest`, `implequiv`) are built by name and are never
  default targets. Every executable root is a module of no library.
- Every guarantee is `def <name> : Prop` in SPEC with a `/-- PRIMARY SPEC` or
  `/-- SECONDARY SPEC` English description, and exactly one `theorem <name> : ViSpec.<name>` in
  PROOF (`SRC/LEAN/PROOF/ViProofs/Specs/`), usually a wrapper `:= @Original.theorem`; the original
  theorem stays where it is.
- PRIMARY = a root of the spec dependency graph (no other spec's proof uses it; isolated specs
  too), or a used spec promoted with a reason in its category README:
  `SRC/LEAN/SPEC/ViSpec/SPECS_FOR_HUMANS/<Security|Privacy|Stability|Correctness>/<Group>.lean`.
  SECONDARY = used by another spec's proof: `SRC/LEAN/SPEC/ViSpec/SECONDARY_SPECS/<Group>.lean`.
  Regenerate the graph after changing proofs (from `SRC/LEAN`, after `lake build`:
  `lake env lean --run ../TOOLS/SpecGraph.lean`); it must exit 0 and its outputs
  `SRC/LEAN/SPEC/dependencies.json` and `DEPENDENCIES.md` are committed.
- Each category folder has a `README.md` saying what is proved, what is not (open obligations)
  and what the proofs trust. Security and Privacy have nothing proved: do not move other facts
  there, and do not present memory safety or totality as proved security.
- `specs.csv` at the repository root lists every PRIMARY spec (Folder, Topic, plain-language
  description, full Lean name of the proof), ordered Security, Privacy, Stability, Correctness.
  It is generated: `python3 SRC/TOOLS/make_specs_csv.py` writes it from the docstrings, so the
  docstrings and `specs.csv` say the same thing. Regenerate it whenever specs change.
- `SRC/LEAN/SPEC/Challenge.lean` and `SRC/LEAN/SPEC/Challenge/` state the claims of the certificate:
  every PRIMARY spec once more as a theorem without its proof (`:= sorry`), with the first paragraph
  of its docstring. They are generated too (`python3 SRC/TOOLS/make_challenge.py`): do not edit
  them, regenerate them whenever specs change, and keep them out of the Lake libraries.
- Never weaken a statement to make it provable; never describe a guarantee as proved without a
  checked proof; no `sorry`/`admit` (the generated claims in `SPEC/Challenge` are the one
  exception: their `sorry` stands for the proof in `PROOF`, and no library contains them); only the axioms `propext`, `Classical.choice`, `Quot.sound`
  (`SRC/packaging/check_axioms.py`; there is no `allowed-axioms.txt`).
- `veriapps-build.toml` builds offline from pinned `[[source]]` files only; no URLs, no downloads,
  no `git` in any step.

## Rules of this repository (they come first where they differ from the convention)

- **Merging specs or changing a spec statement needs the owner's approval.** Write the proposal
  (old statements, new statement, English) and do not merge without it.
- **Proved versus tested.** That the editor behaves like the original Heirloom ex/vi is tested
  against recorded cases, not proved. Never write that the equivalence is proved or that the
  editor does not crash. Where the original, as measured, dies from a signal at a fixed point,
  lean-vi ends itself with the same signal.
  The eighteen exceptions are the move from line 0 through the current line,
  the four cases from 1.0.4, the twelve crash situations from 1.0.6 and the date in a
  recovery copy from 1.0.7.
  Where the original's behaviour varies from run to run, nothing is claimed.
- **A deliberate difference from the original (since 1.0.1).** Before it stores a line, or places a block of the
  line table, at a storage number of 33,554,432 or more, the editor stops with "Tmp file too
  large", where the original stores over other data in its temp file without a message (README,
  "Deliberate differences from the original").
- **A second one (since 1.0.2).** When a hangup or termination signal, or a failed read of the
  terminal, ends `vi` or open mode while it waits for a command or for typed text, it first
  tries to store the line under the cursor (`hupSaveLine`, `withHupVis`; decision D-076), where the
  original leaves the change out of its recovery copy (same README section). The 75 affected
  cases differed on 1.0.2 by design. The tests now use the original C program with that change.
- **Recovery (third difference, since 1.0.3).** The original can report lines as lost even
  in a complete recovery copy. In `scrapbad` in `CODE/Vi/Exrecover.lean`, the starting block
  number no longer wraps at 33,554,432 bytes of scratch file. If the last zero byte is in
  the second half of an odd-numbered block, count all possible line starts in that block.
- **Paging (fourth difference, since 1.0.3).** In visual mode, beep and keep the current
  line if Ctrl-F with a count would land exactly on the last line or Ctrl-B with a count
  on the first. Check before each retry of Ctrl-B, even without a count. If no line remains
  above the window, keep the current line. Leave open mode unchanged. See `vmPageFwd`,
  `vmPageBack` and `vmPageBackLoop` in `CODE/Vi/ExVmain.lean`. The original can move while
  keeping the old line's text. In a file of 100 short lines, after `22z<Enter>`, `j`, Ctrl-B,
  `x` and `:wq`, the original replaced line 22 with line 23's text minus its first letter.
  Seven recorded cases contain the fault; the tests now compare them with the original with
  an independent fix in its C source (D-077, `docs/TESTING.md`).
- **The version (fifth difference, since 1.0.3).** `:version` prints the original's line followed
  by ` (lean-vi <release>)` (`leanviVersion` in `CODE/Vi/ExVersion.lean`), and `--version` prints
  the same line and exits 0, where the original calls it an illegal option.
- **Moving from line 0 (sixth difference, since 1.0.3).** When a move starts at line 0 and
  ends at the current line, the original can read before the line table and die from SIGSEGV
  (UB-CMDSUB-1). In `move` in `CODE/Vi/ExCmdsub.lean`, skip `markpr` for that range. Let
  `nonzero` give the usual error and leave the text unchanged.
- **Reusing a pattern (seventh difference, since 1.0.4).**
  If you use `\/` or `\?` as a pattern before your first search, or `\&` before
  your first substitution, the original crashes and you lose your unsaved changes.
  lean-vi reports which pattern is missing. For `\/` and `\?` it says "No previous
  scanning regular expression" ("No previous scan re" in terse mode). For `\&` it
  says "No previous substitute regular expression" ("No previous substitute re" in
  terse mode).
  See `compile` in `CODE/Vi/ExRe.lean`.
- **A shift width of zero (eighth difference, since 1.0.4).**
  If you enter `:set ai sw=0` and press Ctrl-D or Ctrl-T while inserting text at
  the end of an automatic indent, the original crashes and you lose your unsaved
  changes. lean-vi leaves the indent alone for both Ctrl-D and Ctrl-T.
  See `backtab` in `CODE/Vi/ExSubr.lean` and the Ctrl-T case in
  `CODE/Vi/ExVops2.lean`.
- **Long mappings and abbreviations (ninth difference, since 1.0.4).**
  If you give `:map` or `:ab` too much text on the right side, the original
  crashes and you lose your unsaved changes. lean-vi says "Too much macro text"
  and stores no new mapping or abbreviation. In the terminal tests the original
  accepted 104 characters on the right of `:map` and crashed with 105.
  See `addmacChecked` and `mapcmd` in `CODE/Vi/ExCmdsub.lean`.
- **Scrolling and paging with large counts (tenth difference, since 1.0.4).**
  If you type `2147483647` before Ctrl-D, Ctrl-U, Ctrl-E or Ctrl-Y in a file of
  100 lines, the original can crash. It can also crash with `100000000` before
  Ctrl-F or Ctrl-B. This depends on the count and where the cursor is. If the
  editor crashes, you lose your unsaved changes. lean-vi scrolls as far as it
  can or beeps and stays on the current line.
  See `addCount`, `vmScroll`, `vmPageFwd` and `vmPageBack` in
  `CODE/Vi/ExVmain.lean`.
- **Missing helpers (eleventh difference, since 1.0.6).** If input is a terminal and neither
  `-s` nor `-` is given, `main` in `CODE/Vi/Ex.lean` warns once at start-up for each helper
  it cannot run at its compiled-in path. The `vi` screen covers the warning.
- **Nothing to undo (twelfth difference, since 1.0.6).** When there is nothing to undo,
  `u!` says "Nothing to undo" and changes nothing. See `undo` in `CODE/Vi/ExCmdsub.lean`.
- **Long register macros (thirteenth difference, since 1.0.6).** `@` refuses registers
  longer than 2,056 bytes, counting one byte per line ending. In `ex` it says "Register
  too long to fit in memory" without running the commands. In `vi` it says "Macro too long
  - maybe recursive?", as the original does. See `regbuf` in `CODE/Vi/ExTemp.lean`.
- **Typing a long mapping (fourteenth difference, since 1.0.6).** When the left side of a
  mapping has 26 keys or more, handle its keys as for a shorter mapping. See `map` in `CODE/Vi/ExVget.lean`.
- **Shell commands (fifteenth difference, since 1.0.6).** After a failed `:open` or
  `:visual`, run the next `!command` and carry on. See `vclrech` in `CODE/Vi/ExVput.lean`.
- **A second colon command (sixteenth difference, since 1.0.6).** After another `:`
  command at the prompt of one that printed a line in `vi`, if the window would start
  before the start of the buffer, redraw around the current line. Otherwise draw what the
  original draws. See `vmFixup` in `CODE/Vi/ExVmain.lean`.
- **Wildcards (seventeenth difference, since 1.0.6).** In a UTF-8 locale, use the expanded
  names even when a file name contains both a wildcard and a non-ASCII character. See
  `glob_isspace` in `CODE/Vi/ExIo.lean`.
- **A pattern that failed to compile (eighteenth difference, since 1.0.6).** Reusing it
  with `&r`, `~` or `s` with the `r` flag gives "No previous regular expression". See
  `execute_regexec` in `CODE/Vi/ExRe.lean`.
- **Reporting lines put (nineteenth difference, since 1.0.6).** With `Ctrl-\`, `pu`, `vi`,
  `"1p`, put the lines and report "3 more lines". See `noteit` in `CODE/Vi/ExVget.lean`.
- **Hardcopy terminals (twentieth difference, since 1.0.6).** In open mode, carry on after
  `x` then `A` on a line wider than the terminal. See `ateopr` in `CODE/Vi/ExVops2.lean`.
- **Using the buffer at start-up (twenty-first difference, since 1.0.6).** For commands in
  `EXINIT` or `.exrc` that use the buffer, say "Can't use the buffer during start-up".
  Write nothing and read the file to edit as usual. See `append`, `getmark`, `markpr` and
  `save` in `CODE/Vi/ExCmdsub.lean` and `CODE/Vi/ExSubr.lean`, `putfile` and `wop` in
  `CODE/Vi/ExIo.lean` and `YANKreg` in `CODE/Vi/ExTemp.lean`.
- **A buffer that has never held a line (twenty-second difference, since 1.0.6).**
  `,w file` writes one empty line. `d b` says "No lines in the buffer".
  `y a` then `pu a` puts one empty line. See `init` in `CODE/Vi/Ex.lean`.
- **Long arguments (twenty-third difference, since 1.0.6).** For a tag of 256 bytes or
  more with `ex -t` or a file name that long with `ex -r`, print the original's message
  and exit with status 125. See `main` in `SRC/LEAN/Main.lean`.
- **Writing after an incomplete read (twenty-fourth difference, since 1.0.6).** If a read
  at start-up or with `:e` stops early with an error, refuse to overwrite the same file
  even under another name. For `:w`, `:w!`, `:wq`, `:wq!` and `:x`, say
  "Buffer incomplete - write it to another file". Allow appends and writes to another file.
  A complete `:e` read ends the refusal. See `rop` and `wop` in `CODE/Vi/ExIo.lean`.
- **Joining text (twenty-fifth difference, since 1.0.6).** `lcat` ends its result
  directly after the bytes it copies. This changes the put of lines that start or end in
  the middle of a line, keys pushed while others wait (maps, abbreviations, `@`,
  `wrapmargin` breaks, `~` with a count) and the
  `e!` command for a tag in another file. See `lcat` and `lcatRaw` in
  `CODE/Vi/Core/Bytes.lean`, `pragged` in `CODE/Vi/ExCmdsub.lean` and `macpush` in
  `CODE/Vi/ExVget.lean`.
- **The end of a range across lines (twenty-sixth difference, since 1.0.6).** When a
  delete or change across lines ends beyond the terminator of its last line, join the first
  line with nothing from there. See `vchange` in `CODE/Vi/ExVops.lean` and `changeTail` in
  `CODE/Vi/Core/Fixes.lean`.
- **A damaged date in a recovery copy (twenty-seventh difference, since 1.0.7).** Where
  `ctime` cannot convert a recovery copy's date, `exrecover` shows `??? ??? ?? ??:??:?? ????`
  and carries on. See `ctime` in `CODE/Vi/Exrecover.lean`. (`expreserve` still copies the
  crash.)
- **Keep all twenty-seven.** Do not make the editor follow the original there. Do not add other
  differences without the owner.
- **Fixes of inherited bugs live in `CODE/Vi/Core/Fixes.lean` (since 1.0.7).** The decision
  each fix makes is a pure function there, which the `ViM` code calls and the group "Fixes of
  inherited bugs" (`SPEC/ViSpec/SPECS_FOR_HUMANS/Correctness/FixesOfInheritedBugs.lean`) is
  about. A new fix of an inherited bug follows the same pattern; moving code into such a
  function must not change what the editor does (the whole corpus is run again).
- **The repository's own proof gate stays**: `SRC/scripts/proofs-check.sh` with
  `SRC/scripts/proofs-trusted.json` (no `sorry`, `admit`, `axiom`, `native_decide` in a proof
  module; no native code standing in for a proved definition; the unit test `implequiv`; `#print
  axioms` for every theorem).
- **CODE holds what a program runs, and the proofs that code needs.** A definition used only to
  state specs lives in `SRC/LEAN/SPEC/ViSpec/Definitions/` (the plain-list model of the line
  table, `LineTab.toArray`, `Header.decode` and others were moved there; in CODE a comment line
  stands where each was, so that no line number moved).
- **The panic text of `Vi.LineTab.get!` is pinned**: it is written out with
  `panicWithPosWithDecl "Vi.Core.LineTab" "Vi.LineTab.get!" 64 63`, the module name and position
  it had before the modules were renamed. Do not turn it back into `panic!` and do not add a
  `panic!` elsewhere in CODE: the macro puts the current module name into text the editor prints.
- **Generated Lean modules are committed** (`CODE/Vi/Config.lean`, `CODE/Vi/Stubs.lean`,
  `CODE/Vi/All.lean`), an exception to the convention's rule against build outputs: a plain
  `lake build` of a copy without `.git` must work. `SRC/scripts/check_generated.sh` fails when a
  committed file differs from its generator's output; no step of a build writes into the source
  tree.
- **One set of installation paths.** The prefix `/opt/lean-vi` and the preserve directory
  `/var/preserve` are compiled in (`SRC/scripts/gen_config.py`). There is no second set and no
  build parameter for them.
- **The executables' inputs** are `SRC/LEAN/CODE`, `SRC/NATIVE`, the executable roots,
  `SRC/LEAN/lakefile.lean`, `lean-toolchain`, `lake-manifest.json`, `SRC/packaging/linux/build-release.sh`,
  `SRC/packaging/linux/stage.sh` and `SRC/packaging/files` (and `LICENSE`, which is packed into
  the archive). A change to any of them makes new
  executables or a new archive: build again with the release recipe and pin again. The test
  evidence (kept in a separate evidence repository, which records the sha256 of the executables
  it ran on) covers a build only if its three executables have the recorded sha256; when a
  change gives other executables, the evidence has to be produced again, and when it gives the
  same executables and another archive (a comment, a packaged document), only the checks of
  the archive are repeated. A change elsewhere (specs, proofs, documents,
  `SRC/packaging/linux/checks.sh`) changes neither.
- **macOS**: `SRC/NATIVE/lvplat_darwin.c` includes `lvplat.c` and redirects its library calls.
  A new call, constant or structure in `lvplat.c` needs a look there: does it return an error number,
  take a signal or a flag, or fill a structure that differs on macOS? `SRC/packaging/macos/sessions.py`
  compares with results of the Linux executables; after a change of the editor record them again
  (`--record`, on Linux). Nothing under `SRC/packaging/macos` and not `lvplat_darwin.c` goes into the
  Linux executables.
- The version is set in `SRC/LEAN/lakefile.lean` (and `leanviVersion` in `CODE/Vi/ExVersion.lean`,
  the package's README and NOTICE; `SRC/packaging/linux/checks.sh` compares them); nothing
  derives a version from git. `veriapps-build.toml` has no version: VeriLib's builder refuses the key.
- No personal identity in any file: no user name, home path or host name. Use paths relative to
  the repository root.
- The Heirloom ex/vi licence text in `LICENSE` below the dashed line is not to be changed.
  lean-vi's own preamble above it may be corrected.
