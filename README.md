# lean-vi

lean-vi is the classic `vi` and `ex` text editor for the terminal, written again in Lean 4. It
follows the Heirloom ex/vi editor (the descendant of the original Berkeley vi) function by
function and aims to behave exactly like it: the same commands, the same screen, the same
files. It is one program installed under five names (`ex`, `vi`, `view`, `edit`, `vedit`) and
two helpers that recover your text after a crash (`exrecover`, `expreserve`).

Linux x86-64 only.

## What is proved

**32 statements are machine-checked** (the PRIMARY specs, listed in plain English in
[`specs.csv`](specs.csv)). They are of two kinds:

* 26 are about routines that the editor or its recovery programs run. Five of these are stated
  partly with definitions that were written only to state specs and that no program runs (a
  reader that takes the whole information block of the recovery file apart, the layout of the
  table of lines as a plain list, the packing rule of a line's storage number and its position
  in the scratch file), and one part of one spec is a general fact about runs of bytes, not a
  routine of the editor.
* 6 are only about a simple list model of the table of lines (the four specs of "Line list
  editing" and the two of "Marks"). The editor and its helper programs do not run the model (a
  unit test does). Other specs show that the single operations of the compact table the editor
  really runs agree with the model's operations; that the editing commands use these operations
  as the model describes is not proved.

By category:

* **Correctness (29):** the information block at the start of the recovery file is read back
  as written, field by field, by the routines the recovery programs read it with (each under
  the condition its spec names); the editor's routines for
  storing text into the buffer of the current line and for cutting a stretch out of it do what
  their descriptions say, byte by byte; in a simple list model of the table of lines, Delete
  followed by Undo restores the list and marks follow their lines through deletes, moves and
  insertions; the operations of the compact table the editor really runs agree with that
  model (appending: for a table built by the table's own operations); the numbers under which lines are stored in the scratch file pack and unpack
  correctly, and the places the arithmetic gives to lines stored one after the other do not
  overlap; three fast routines equal their simple definitions.
* **Stability (3):** bounds of the scratch-file arithmetic; the positions of a reported
  search match always lie inside the buffer handed to the search routine (which can be longer
  than the line); and a search that asks for a position and reports a match also reports the
  position of the whole match.
* **Security (0), Privacy (0):** nothing is proved. The READMEs in
  `SRC/LEAN/SPEC/ViSpec/SPECS_FOR_HUMANS/` say what is open.

The statements and their plain-English descriptions were written by an AI system. The
repository's owner reviewed the plain-English descriptions of the 32 statements on
10 December 2026. On 11 December 2026 six of the descriptions were changed after another
review (`recovery_header_user_id_read_back`, `recovery_header_block_number_read_back`,
`search_match_stays_inside_text`, `search_success_reports_whole_match`,
`line_address_ranges_do_not_overlap`, `long_line_continues_in_next_block`); the owner has not
yet read the new wording of these six.

Every proof is about pure functions: routines of the editor's core (byte buffers, the compact
table of lines, the arithmetic and the file format of the scratch file, the wrapper around the
pattern engine), or the list model and the other definitions that exist only to state specs.
None is about an editing command as a whole, about files, the terminal or the operating
system. Each statement names its conditions, and nothing proves that the running commands
always meet them.

In numbers: 46 specs (32 PRIMARY, fifteen of them stating several facts about one subject, and
14 SECONDARY helpers), each with a proof of its own; the repository holds 292 other theorems
besides (338 theorems in all; the repository's proof gate reports 336 because it leaves out
the two theorems of the unit test); the axioms used are Lean's three standard ones only.

## What is only tested

**That lean-vi behaves like the original editor is tested, not proved.** A separate evidence
repository (not shared yet) holds a comparison harness, a corpus of recorded cases (what the
original does: screen contents, output, files, exit status, terminal state), a second corpus
written without looking at the implementation, generated command sequences, a mutation measure
of the tests and a benchmark. Its final report (`reports/FINAL_REPORT.md` there) gives the
results and the numbers for the build named below. In short:

* the three executables pass all 44,679 recorded cases and all 2,357 cases of the second
  corpus. Two earlier runs of the 44,679 cases on the same executables each missed one case.
  Both misses were traced to a race in the test (the outcome depended on which of two processes
  ran first, with the original as well as with lean-vi; in one of them lean-vi lost the race
  more often than the original when the machine was busy: in 4 of 60 rounds of one stress
  test against none of 60, and nothing more was measured). The cases were rewritten so that they no longer depend on it, recorded from the
  original again, and the whole corpus was run again; no case was repeated until it passed;
* 66,739 generated command sequences passed (60,000 in line mode, 6,500 on a terminal, 239 long
  mixed sessions) and none failed; one further mixed session has no expected result, because
  the original never finishes it (lean-vi stops at the same point);
* in the mutation measure the recorded cases caught 2,716 of the 2,818 decisions of the editor
  that they reach when each was inverted on purpose; the other 102 were examined one by one;
* every item of the benchmark is inside its limit (a keystroke is answered in under 2 ms at
  the 95th percentile on the test machine; the limit is 50 ms);
* in a trial on a freshly installed system the original and the release archive were built
  again with the same hashes, and both passed the whole corpus there.

A test covers the cases it runs and nothing else.

What the tests leave out:

* the requirements marked *outside-build* in the evidence repository's ledger (69 of 2,542):
  behaviour that the original's source or manuals describe but that is not compiled into, or
  cannot be reached in, the build of the original that lean-vi follows;
* the *reference-fault domains*: inputs on which the original itself has undefined or unstable
  behaviour (it reads memory it never wrote, or crashes). They are documented one by one in the
  evidence repository (`compat/discrepancies/`). The project's rules for them: where the
  original, as measured, dies from a signal at a fixed point, lean-vi ends itself with the
  same signal after the same effects; where the original reads stale memory whose contents
  the session itself has fixed, lean-vi keeps the same bytes; these cases are recorded and
  compared like the others. Where the original's result is not stable from run to run, and
  from the point on where the original writes over memory that it goes on using, no expected
  result exists, and lean-vi is not claimed to do what the original did (example: `exrecover`
  on a saved file that holds a line of 4,096 bytes or more, where the original's output
  differs from run to run and the register records that lean-vi recovers the line);
* everything outside one platform and one build of the original (Ubuntu 24.04, x86-64, one
  unprivileged user, the terminals of the corpus).

**A fault copied from the original: one very long line can lose text without a message.**
Because lean-vi follows the original, it has the original's faults too. The scratch file has
room for about 33.5 million bytes of text, and going past that normally stops the editor with
"Tmp file too large". One long line can get past that check; text stored after it is then
written over text stored earlier. Run on 11 December 2026 with the released `bin/ex` and with
the original: a file of three lines whose second line has 34,000,000 bytes is read without an
error; `:w` then writes the file back with 891,026 bytes instead of 34,000,012 (the long line
comes back as its first 891,010 bytes followed by the text of the third line), prints no
error, and the editor exits with status 0. The original writes the same bytes. Only this one file was run. lean-vi keeps the behaviour because it
follows the original. The proved facts about storage numbers hold for numbers below
33,554,432, and here the editor goes past that (see the open obligations in
`SRC/LEAN/SPEC/ViSpec/SPECS_FOR_HUMANS/Stability/README.md`).

No function of the editor is a stub: all 470 functions of the original's editing engine are
implemented (`SRC/scripts/gen_stubs.py --check`).

**Which build the tests cover.** The tests ran on the three executables of the release archive
built by this repository's recipe in a Debian 12 environment:

| file | sha256 |
|---|---|
| `bin/ex` | `9d2c4621efcff9c64a9d61ac53db9ac1e5deb896efa33dd7c5b8aa625fe848c7` |
| `libexec/exrecover` | `fb47b9b640a269ea0779f8afd38a8fbb08a25ea2631f10ccaec2aa5cfc405769` |
| `libexec/expreserve` | `61966c30a0434c68b941ccaed39d9e187f4cc9074dbd6436789527c2a8f9613d` |
| `lean-vi-linux-x86_64.tar.gz` (packed with `SOURCE_DATE_EPOCH=1796742526`) | `6bea5964543a4ef8419b46ed49d44b497fd1bcffdba2d92d67571fd81f1ae97f` |

A download is covered by the tests only if the sha256 of its three executables are these. (The
archive's own hash also depends on the time it was packed with.)

## Install and run

As of this commit there is no download: `lean-vi-linux-x86_64.tar.gz` below is the archive
you build yourself as described under "Build".

The installation paths are fixed and compiled into the programs:

    sudo mkdir -p /opt/lean-vi
    sudo tar -xzf lean-vi-linux-x86_64.tar.gz --strip-components=1 -C /opt/lean-vi
    sudo install -d -m 1777 /var/preserve
    /opt/lean-vi/bin/vi file.txt

`/var/preserve` is where the editor puts a recovery copy of your text when a hangup or
termination signal ends it while the buffer has changes that were not written (`vi -r` lists
and recovers it). The package brings the original's manual pages (`man -M /opt/lean-vi/share/man
vi`). At run time the editor needs glibc, `libtinfo.so.6` (ncurses) with a terminfo database,
and `/bin/sh` for shell commands. It needs no network, no account and no Lean.

Like the original, the editor runs the commands you give it (`:!command`, filters) and keeps
the text you are editing in a scratch file in the directory named by its `directory` option
(`/var/tmp` unless you set it). When a hangup or termination signal ends it while the buffer
has changes that were not written, or on `:preserve`, it has its helper program write a
recovery copy to `/var/preserve`; the helper then tries to send you a mail about it. When
nothing is unwritten, a signal makes no copy. A buffer with no lines is not written to the
scratch file, so `:preserve` in a new, empty buffer answers "Preserve failed!".

## Build

Needs the Lean toolchain named in `SRC/LEAN/lean-toolchain` (v4.36.0), a C compiler and
`/lib/x86_64-linux-gnu/libtinfo.so.6` (the release recipe also needs python3 and binutils).
There is no other dependency.

    cd SRC/LEAN
    lake build                          # the libraries CODE, SPEC, PROOF (every proof) and the editor
    lake build exrecover expreserve     # the two helpers

The release archive is built by one script, offline and reproducibly (this is what
`veriapps-build.toml` runs):

    SOURCE_DATE_EPOCH=<seconds> sh SRC/packaging/linux/build-release.sh <lean prefix> <out>/lean-vi-linux-x86_64.tar.gz

As of this commit no release exists, so no certified commit can be named here. Once VeriApps
has certified a commit, build from that commit, not from a later one, to get the code that
was certified. The tests are about executables, not about a commit: a build is covered by
them only if the sha256 of its three executables are the ones listed under "What is only
tested"; the script prints them at the end. A build with other tools than the Debian 12
environment named there can give other executables (the C adapter is compiled by the
system's `cc`).

## Layout

| path | content |
|---|---|
| `SRC/LEAN/CODE/` | the editor (modules `CODE.Vi.*`) |
| `SRC/LEAN/SPEC/` | the specs: `ViSpec/SPECS_FOR_HUMANS/<Category>/` (PRIMARY, with a README per category), `ViSpec/SECONDARY_SPECS/`, `ViSpec/Definitions/`, the dependency graph `DEPENDENCIES.md` |
| `SRC/LEAN/PROOF/` | the proofs |
| `SRC/LEAN/native/lvplat.c` | the adapter to the operating system (terminal, signals, processes, files, locale) |
| `SRC/LEAN/Tests/` | a unit test of the compiled table and string routines |
| `SRC/TOOLS/` | the spec graph tool and the generator of `specs.csv` |
| `SRC/packaging/` | the release recipe, its checks and the files the package ships |
| `SRC/scripts/` | development build, installation, the proof gate |
| `docs/` | `PROOFS.md` (what is proved, in detail), `PORTING.md` and notes the code cites |

Comments in the code and the documents under `docs/` were written for one undivided
repository. They cite the original's C source by file and line: Heirloom ex/vi at the git
commit named in `LICENSE` (`oracle/src` is that source unpacked, `oracle/resolved` the same
with its `#if`s resolved; both keep its line numbers). They also name things that the
evidence repository, which is not shared yet, holds or that its scripts create: paths that
start with `oracle/`, `compat/`, `harness/`, `tests/`, `reports/` or `stage/`;
`docs/DECISIONS.md` (decisions `D-…`), `docs/BUILDING.md`, `docs/veriapps/`,
`docs/notes/worker-reports/` and the plan (`PLAN §…`: `full-vi-lean-plan/PLAN.md`);
reference-fault domains (`REF-UB-…`); requirement and case ids (`FILE-052`, `GEN.DEV.…`,
`MUT.S968.*`); and labels of development steps and of their case suites (`session 11`,
`phase 2`, `FIX10`, `fix29c`, `prf2`). A few of these names resolve in neither repository.
In these texts "the reference" is the original editor and "the candidate" is lean-vi.

## Licence

See [`LICENSE`](LICENSE).
