# lean-vi

lean-vi is the classic `vi` and `ex` text editor for the terminal, written again in Lean 4. It
follows the Heirloom ex/vi editor (the descendant of the original Berkeley vi) function by
function and aims to behave exactly like it: the same commands, the same screen, the same
files. That it does is tested, not proved, and where the original itself misbehaves, lean-vi
does not always do the same (see "What is only tested"). Since version 1.0.1 it also differs on
purpose where a long line makes the original's scratch file (the temporary file holding your
text while you edit) overflow and the original then stores text over other data without a
message: lean-vi stops there with the original's error "Tmp file too large" (see "A deliberate
difference from the original"). It is one program installed under five names (`ex`, `vi`,
`view`, `edit`, `vedit`) and two helpers that recover your text after a crash (`exrecover`,
`expreserve`).

Linux x86-64 only.

## What is proved

**Lean checks 32 statements: about some of lean-vi's internal routines (pieces of the program)
and arithmetic, and about a simplified model of its list of lines written for the proofs.**
[`specs.csv`](specs.csv) gives each in plain words, and the files under
`SRC/LEAN/SPEC/ViSpec/SPECS_FOR_HUMANS/` give the exact statements. All are about computations
that use no files, no terminal and no operating system, and none is about an editing command as
a whole:

* 26 are about routines that the editor or its recovery programs run, including the arithmetic
  the editor uses to find each line's text in its scratch file. Nine of these are stated partly
  with definitions written only for the proofs, which neither the editor nor its recovery
  programs run: five with a reading that takes the whole information block of the scratch file
  apart, a layout of the simplified list of lines as bytes, or the rules that pack a line's
  storage number and give its place in the file; four by comparing the editor's table of lines
  with the simplified list through a view of the table written for the proofs. One part of
  another of the 26 is a general fact about runs of bytes.
* 6 are only about the simplified list of lines, which the editor does not run.

**Each statement holds only under the conditions its description names**, and nothing proves
that the running editor always meets them. Stability and Correctness below are the store's
category names: a count says how many statements are filed there, not how much of the editor
they cover.

**Stability (3)**

* *Temp file bounds (1):* in the arithmetic the editor uses to find a line's text, every
  storage number (the number it keeps for each line) gives a block number below 32,768 and a
  starting place with at least 1,026 bytes left in its 2,048-byte block. From 33,554,432 on,
  the block number stays below 32,768 only because it starts again from 0, so this does not
  keep text from being stored over other text (see "A deliberate difference from the
  original").
* *Search result bounds (2):* when the editor's search routine reports a match and its answer
  has at least one entry, the first entry (the place it reports for the whole match) lies
  between the place where the search began and the end of the memory handed to the routine,
  which can reach past the end of the line. Not proved: that the match is the right one.

**Correctness (29, of them 6 only about the simplified list of lines)**

* *Recovery file (10):* the information block that the editor builds at the start of its
  scratch file is always 2,072 bytes long. The time, the user's ID number, the number of lines,
  the file's name and the list of block numbers read back from it as they were put in, each
  within the range its description names (for example, a user's ID from 0 to 4,294,967,295,
  and a name shorter than 256 bytes, read up to its first byte of value zero). One of these
  statements uses a reading written only for the proofs and does not cover the block the
  running editor builds. Two more are about laying out the simplified list of lines as bytes,
  and about finding the end marker (a byte of value zero) behind a line's text. Not proved:
  that recovering your text with `ex -r` works.
* *Text buffers (2):* two routines, not the editing commands that use them: storing a text into
  the memory holding the line being edited, and cutting a piece out of a line's bytes, give
  exactly the bytes their descriptions name.
* *Line list editing (4) and Marks (2):* only about the simplified list of lines, which the
  editor does not run. In it, moving a run of lines behind the others and back gives back the
  list, three basic steps rearrange the entries as described, and the descriptions say where a
  mark set with `m` (a bookmark) is found, or that it is not found, after lines are moved or
  put in. Not proved: that the editor's commands take these steps.
* *Line table storage (5):* the editor's compact table of lines (its list of where each line's
  text is kept) holds numbers from 0 to 4,294,967,295, and the routines the descriptions name
  give the same results as the same steps on the simplified list (adding at the end: only for
  tables built by the table's own routines, and a larger number added is moved into that
  range). This shows only that the two agree, not that either is right. Storing a number in
  four bytes of memory and reading them back gives the number, moved into that range, when
  the bytes lie inside the memory.
* *Temp file addresses (4):* in the same arithmetic, every storage number below 33,554,432,
  taken apart and put together again by a rule written for the proofs, comes back the same;
  the flag the `:g` command sets on lines does not change where a line's text is found; at
  even storage numbers below 33,554,432, a line stored after another starts after the first
  one's text; and a long line continues at the start of the next block, if that block's number
  is below 32,768. Not proved: that the editor stores lines this way.
* *Fast routines (1):* for three jobs, a routine written to run faster gives the same result as
  the simple definition, for every input. This does not show that either is right.
* *Search patterns (1):* the routine that turns a search pattern into the form the search uses
  refuses any switch (a setting that says how to read the pattern) other than the four it
  supports. The editor itself hands it supported switches only (read in the code, not proved;
  Correctness README).

**Security (0) and Privacy (0):** nothing is proved.

What is not proved:

* Tested, not proved: that lean-vi behaves like the original editor (see "What is only
  tested").
* Open: that the editor's commands use these routines, the arithmetic and the simplified list
  as the statements describe, or always meet the statements' conditions.
* Open: anything about files on disk, the terminal or the operating system; for example, that
  saving a file and reading it again gives back the text.
* Open: that the editor never hangs or never asks for more memory than there is. That it never
  crashes is not proved and not true: where the original, as measured, dies from a signal at a
  fixed point, lean-vi ends itself with the same signal.

The statements and their descriptions were written by an AI system; AI reviewers checked each
description against its statement. The owner reviewed the descriptions of the 32 statements
above on 10 December 2026, but not yet the changes since (four statements changed on 11
December, two of them by one more part; all descriptions were reworded on 13 and 14 December).
The category READMEs in `SRC/LEAN/SPEC/ViSpec/SPECS_FOR_HUMANS/` say what is proved and what is
open; the Correctness README also lists what the proofs trust and leave out (among it the C
adapter to the operating system), and `docs/PROOFS.md` gives the proofs in detail.

## A deliberate difference from the original

**From version 1.0.1, lean-vi stops with an error where the original stores text over other data
in its scratch file without a message.** This can happen after one very long line, or after a
long line once the scratch file is nearly full. Up to that point, 1.0.1 runs exactly as 1.0.0
did.

The original finds each line in its scratch file by a storage number. Its check that the file is
full looks only at the last 8 of its 32,768 blocks, and one long line can carry the next storage
number past them, to 33,554,432 or beyond. The next line is then stored over earlier text, or
over the information block at the start of the file, without a message: a file of three lines
whose second line has 34,000,000 bytes is read without an error, and `:w` writes it back with
891,026 bytes instead of 34,000,012. lean-vi 1.0.0 did the same.

Before it stores a line, or places a block of its table of lines, at a storage number of
33,554,432 or more, lean-vi 1.0.1 stops with the original's message "Tmp file too large" (read
in the code: two checks in `SRC/LEAN/CODE/Vi/ExTemp.lean`). Measured after the message:

* While a file is read, the lines up to and including the long one are kept, an empty line
  stands in place of the next, and the rest is not read. `:w` refuses to write over the file;
  `:w!` replaces it, losing every line after the long one.
* A line added with `a` becomes an empty line, which `:wq` writes; a line changed with `:s`
  keeps its old text.
* With 1,024 lines or more, the editor needs a new block for its table of lines (at 1,024 lines
  and at every further 512); if it places one after the long line, that is refused too:
  `:preserve` then saves nothing, and a hangup saves no copy and ends with exit status 1 (the
  original: 0).
* Where the original stored the next line over the information block and not over text, its `:w`
  still wrote every line correctly; 1.0.1 writes an empty line in place of the refused one.

24 boundary cases were run, with `ex` reading its commands from a pipe (not `vi` on a terminal).
In the seven where nothing is stored at 33,554,432 or more, the three editors (the original,
1.0.0 and 1.0.1) behaved the same, except in the one of them that recovers with `ex -r`. In the
six tests that tried `ex -r` (that one and five that store past the limit), none of the three
got the whole text back, and where lean-vi recovered text, it held lines or bytes that were not
in the file. [`docs/TESTING.md`](docs/TESTING.md) gives these results in more detail, the builds
they ran on and how the fault was found.

## What is only tested

**That lean-vi behaves like the original editor is tested, not proved.** A separate evidence
repository (not shared yet) compares the two on recorded cases: what the original shows on the
screen, its output, the files it writes, its exit status and the state it leaves the terminal
in.

* On version 1.0.1 (the executables below): all 44,679 recorded cases and all 2,357 cases of a
  second corpus, written without looking at the implementation, pass, and every item of the
  benchmark is inside its limit (a keystroke is answered in under 2 ms at the 95th percentile
  on the test machine; the limit is 50 ms).
* On version 1.0.0 only, not run again on 1.0.1: 66,739 generated command sequences passed; the
  recorded cases caught 2,716 of the 2,818 decisions of the editor they reach when each was
  inverted on purpose (the other 102 were examined one by one); and on a freshly installed
  system the original and the 1.0.0 release archive were built again with the same hashes and
  passed the whole corpus. Two earlier runs of the recorded cases on 1.0.0 each missed one
  case, through a race in the test that the original could lose too; in one of the two races lean-vi lost more often than the
  original when the machine was busy (4 of 60 rounds of a stress test, against none of 60 for
  the original; nothing more was measured). The cases were
  rewritten so that they no longer depend on it.
* No function of the editor is a stub: all 470 functions of the original's editing engine are
  implemented (`SRC/scripts/gen_stubs.py --check`).

A test covers the cases it runs and nothing else. Where the original, as measured, dies from a
signal at a fixed point, lean-vi ends itself with the same signal, and these cases are tested
like the others. The tests leave out behaviour that the original's source or manuals describe
but that its build does not include (69 of the 2,542 requirements of the evidence repository);
inputs on which the original's result is not stable from run to run, or on which it writes over
memory it goes on using or runs on until it is stopped, where lean-vi is not claimed to do what
the original did (for example, on some search patterns that make the original run on, lean-vi
stops at a limit of its own with the original's message "Regular expression too complicated");
and everything beyond one platform and one build of the original (Ubuntu 24.04,
x86-64, one unprivileged user, the terminals of the corpus). [`docs/TESTING.md`](docs/TESTING.md)
gives all of this in more detail.

The 1.0.1 results ran on the executables of the release archive built by this repository's
recipe in a Debian 12 environment: Debian 12.15 with gcc 12.2.0-14+deb12u1, binutils 2.40 and
glibc 2.36-9+deb12u14, as `reports/RELEASE_PINS.json` of the evidence repository records. A
download is covered by them only if the sha256 of its three executables are these:

| file | sha256 |
|---|---|
| `bin/ex` | `6c34bbb35bfbe0bb0d3544bcf72f39b83bbf08112fcff7ab6f96bd4f4f010eb3` |
| `libexec/exrecover` | `fb47b9b640a269ea0779f8afd38a8fbb08a25ea2631f10ccaec2aa5cfc405769` |
| `libexec/expreserve` | `61966c30a0434c68b941ccaed39d9e187f4cc9074dbd6436789527c2a8f9613d` |
| `lean-vi-linux-x86_64.tar.gz` (packed with `SOURCE_DATE_EPOCH=1796742526`) | `c7fb6be9b86a8da69c2b767362feed124b7d8a59fd528f4854a4068627939cf4` |

(The archive's own hash also depends on the time it was packed with.) The 1.0.0 results were
measured on `bin/ex` sha256 `9d2c4621…` with the same two helpers.

## Install and run

As of this commit there is no download: `lean-vi-linux-x86_64.tar.gz` below is the archive
you build yourself as described under "Build".

The installation paths are fixed and compiled into the programs:

    sudo mkdir -p /opt/lean-vi
    sudo tar -xzf lean-vi-linux-x86_64.tar.gz --strip-components=1 -C /opt/lean-vi
    sudo install -d -m 1777 /var/preserve
    /opt/lean-vi/bin/vi file.txt

`/var/preserve` is where the editor puts a recovery copy of your text when a hangup or
termination signal ends it while the buffer has changes that were not written (`vi -r` lists and
recovers it), except, as in the original, a change to the line the cursor is still on (see
below). The package brings the original's manual pages (`man -M /opt/lean-vi/share/man vi`). At
run time the editor needs glibc, `libtinfo.so.6` (ncurses) with a terminfo database, and
`/bin/sh` for shell commands. It needs no network, no account and no Lean.

Like the original, the editor runs the commands you give it (`:!command`, filters) and keeps the
text you are editing in a scratch file in the directory named by its `directory` option
(`/var/tmp` unless you set it). When a hangup or termination signal ends it while the buffer has
changes that were not written, or on `:preserve`, it has its helper program write a recovery
copy to `/var/preserve`; the helper then tries to send you a mail about it with `/bin/mail`, as
the original's does. On a system without that program, the shell prints an error on the screen
(on Debian and Ubuntu: "sh: 1: /bin/mail: not found"); the copy is still made. When nothing is
unwritten, a signal makes no copy. As in the original, the copy made at a hangup or termination
signal leaves out a change to the line the cursor is still on: after a hangup while you type a
new line, or after Esc without leaving it, `vi -r` gives that line back empty, and if the only
unwritten change is to an existing line the cursor is still on, no copy is made at all. Leave
the line first (for example with `j`), or use `:preserve`, to keep the change. The recorded test
cases, which record what the original does, include this for a hangup and for a termination
signal, and 1.0.1 passes them; separate runs on 14 December 2026 and two outside tests of 1.0.0
found the same (`docs/TESTING.md`). A buffer with no lines is not written to the scratch file,
so `:preserve` in a new, empty buffer answers "Preserve failed!".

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

As of this commit no release exists, so no certified commit can be named here. Once VeriApps has certified a commit, this section will name it; build from that commit, not from a later one, to get the code that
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
| `docs/` | `PROOFS.md` (what is proved, in detail), `TESTING.md` (what is tested, in more detail), `PORTING.md` and notes the code cites |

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
