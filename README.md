# lean-vi

lean-vi is the classic `vi` and `ex` text editor for the terminal, written again in Lean 4. It
follows the Heirloom ex/vi editor (the descendant of the original Berkeley vi) function by
function and aims to behave exactly like it: the same commands, the same screen, the same
files. It is one program installed under five names (`ex`, `vi`, `view`, `edit`, `vedit`) and
two helpers that recover your text after a crash (`exrecover`, `expreserve`).

Linux x86-64 only.

## Status

This repository is shared before its test evidence is complete (state of 2026-12-08). The
evidence is being produced again for the executables named below. The corpus has been recorded
again from the original editor, and these executables have passed a complete run of it (44,679
cases) and of the second corpus (2,357 cases). The generated command sequences, the mutation
measure, the benchmark and the trial on a fresh machine have not yet been repeated for these
executables. The final report in the evidence repository still describes an earlier build.
Results and numbers will be added here when the evidence is complete.

## What is proved

**31 statements about the editor's own code are machine-checked** (the PRIMARY specs, listed in
plain English in [`specs.csv`](specs.csv)):

* **Correctness (29):** the information block at the start of the recovery file is read back
  as written, field by field as the recovery programs read it; the editor's routines for
  storing text into the buffer of the current line and for cutting a stretch out of it do what
  their descriptions say, byte by byte; in a simple list model of the table of lines, Delete
  followed by Undo restores the list and marks follow their lines through deletes, moves and
  insertions; the operations of the compact table the editor really runs agree with that
  model (appending: for a table built by the table's own operations); the numbers under which lines are stored in the scratch file pack and unpack
  correctly, and the places the arithmetic gives to lines stored one after the other do not
  overlap; three fast routines equal their simple definitions.
* **Stability (2):** bounds of the scratch-file arithmetic, and the positions of a reported
  search match always lie inside the buffer handed to the search routine (which can be longer
  than the line).
* **Security (0), Privacy (0):** nothing is proved. The READMEs in
  `SRC/LEAN/SPEC/ViSpec/SPECS_FOR_HUMANS/` say what is open.

The statements and their plain-English descriptions were written by an AI system and have not
yet been reviewed by a person.

The proofs are about pure functions of the editor's core. Each statement names its conditions,
and nothing proves that the running commands always meet them. In numbers: 45 specs (31
PRIMARY, fifteen of them stating several facts about one subject, and 14 SECONDARY helpers),
each with a proof of its own, which rest on 284 other theorems (329 theorems in all; the
repository's proof gate reports 327 because it leaves out the two theorems of the unit test);
the axioms used are Lean's three standard ones only.

## What is only tested

**That lean-vi behaves like the original editor is tested, not proved**, and for the current
build the tests are not finished (see Status). A separate evidence repository (not shared
yet) holds a comparison harness, a corpus of recorded cases (what the original does:
screen contents, output, files, exit status, terminal state), a second corpus written without
looking at the implementation, generated command sequences, a mutation measure of the tests
and a benchmark. Its final report (`reports/FINAL_REPORT.md` there) will give the results and
the numbers for the build named below; the report for this build does not exist yet.

What the tests leave out:

* the requirements marked *outside-build* in the evidence repository's ledger (69 of 2,542):
  behaviour that the original's source or manuals describe but that is not compiled into, or
  cannot be reached in, the build of the original that lean-vi follows;
* the *reference-fault domains*: inputs on which the original itself has undefined or unstable
  behaviour (it reads memory it never wrote, or crashes). They are documented one by one in the
  evidence repository (`compat/discrepancies/`); lean-vi reproduces the original's crashes
  where they are deterministic and makes no promise where the original's behaviour is not a
  function of the input;
* everything outside one platform and one build of the original (Ubuntu 24.04, x86-64, one
  unprivileged user, the terminals of the corpus).

No function of the editor is a stub: all 470 functions of the original's editing engine are
implemented (`SRC/scripts/gen_stubs.py --check`).

**Which build the tests cover.** The tests are run on the three executables of the release archive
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

`/var/preserve` is where the editor keeps your text when a hangup or termination signal ends
it (`vi -r` lists and recovers it). The package brings the original's manual pages (`man -M /opt/lean-vi/share/man
vi`). At run time the editor needs glibc, `libtinfo.so.6` (ncurses) with a terminfo database,
and `/bin/sh` for shell commands. It needs no network, no account and no Lean.

Like the original, the editor runs the commands you give it (`:!command`, filters), keeps the
text you are editing in a scratch file under `/var/tmp`, and writes a recovery copy to
`/var/preserve` when a hangup or termination signal ends it or on `:preserve`, and then tries
to send you a mail about it.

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
