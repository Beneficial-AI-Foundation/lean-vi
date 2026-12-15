# lean-vi

lean-vi is the classic `vi` and `ex` text editor for the terminal, written again in Lean 4. It
follows the Heirloom ex/vi editor (the descendant of the original Berkeley vi) function by
function and aims to behave exactly like it: the same commands, the same screen, the same
files. That it does is tested, not proved, and where the original itself misbehaves, lean-vi
does not always do the same (see "What is only tested"). It also differs on purpose in two
places (see "Deliberate differences from the original"):

* since version 1.0.1, where a long line makes the original's scratch file (the temporary file
  holding your text while you edit) overflow and the original then stores text over other data
  without a message, lean-vi stops with the original's error "Tmp file too large";
* since version 1.0.2, when the connection to your terminal is lost while `vi` waits for a command
  or for text you are typing, it first stores the line you are changing, if it can, so that the
  recovery copy has it. The original's copy has that line only as it was last stored, or is not made
  at all.

It is one program installed under five names (`ex`, `vi`, `view`, `edit`, `vedit`) and two
helpers that recover your text after a crash (`exrecover`, `expreserve`).

It builds for Linux x86-64 and for macOS 14 or later on Apple silicon. Everything below about
tests and hashes is about the Linux executables, unless it says macOS; see
[Platforms](#platforms).

## What is proved

**Lean checks 27 statements: about some of lean-vi's internal routines (pieces of the program)
and arithmetic, and about a simplified model of its list of lines written for the proofs.**
[`specs.csv`](specs.csv) gives each in plain words, `SRC/LEAN/SPEC/Challenge/` repeats them as the
claims a certificate is about (the proofs are in `SRC/LEAN/PROOF/`), and the files under
`SRC/LEAN/SPEC/ViSpec/SPECS_FOR_HUMANS/` give the exact statements. All are about computations
that use no files, no terminal and no operating system, and none is about an editing command as
a whole:

* 21 are about routines that the editor or its recovery programs run, including the arithmetic
  the editor uses to find each line's text in its scratch file. Seven of these are stated partly
  with definitions written only for the proofs, which neither the editor nor its recovery
  programs run: four with a reading that takes the whole information block of the scratch file
  apart, or the rules that pack a line's storage number and give its place in the file; three
  by comparing the editor's table of lines with the simplified list through a view of the table
  written for the proofs.
* 6 are only about the simplified list of lines, which the editor does not run.

**Each statement holds only under the conditions its description names**, and nothing proves
that the running editor always meets them. Stability and Correctness below are the store's
category names: a count says how many statements are filed there, not how much of the editor
they cover.

**Stability (1)**

* *Search result bounds (1):* when the editor's search routine is asked for at least one entry and
  reports a match, its answer always has a first entry (the place it reports for the whole match),
  and that place lies between the place where the search began and the end of the memory handed to
  the routine, which can reach past the end of the line. Every group of the pattern that is reported
  lies inside the whole match. Not proved: that the match is the right one.

**Correctness (26, of them 6 only about the simplified list of lines)**

* *Recovery file (9):* from the information block that the editor builds at the start of its scratch
  file, the time, the user's ID number, the number of lines, the file's name and the list of block
  numbers read back as they were put in, each within the range its description names (for example, a
  user's ID from 0 to 4,294,967,295, and a name shorter than 256 bytes, read up to its first byte of
  value zero). One of these statements uses a reading written only for the proofs and does not cover
  the block the running editor builds. Two more: a run of entries of the editor's table of lines,
  laid out as bytes for the scratch file, reads back entry by entry with the routine the recovery
  program uses; and finding the end marker (a byte of value zero) behind a line's text. Not proved:
  the writing of the file, and that recovering your text with `ex -r` works.
* *Text buffers (2):* two routines, not the editing commands that use them: storing a text into
  the memory holding the line being edited, and cutting a piece out of a line's bytes, give
  exactly the bytes their descriptions name.
* *Line list editing (4) and Marks (2):* only about the simplified list of lines, which the
  editor does not run. In it, moving a run of lines behind the others and back gives back the
  list, three basic steps rearrange the entries as described, and the descriptions say where a
  mark set with `m` (a bookmark) is found, or that it is not found, after lines are moved or
  put in. Not proved: that the editor's commands take these steps.
* *Line table storage (4):* the editor's compact table of lines (its list of where each line's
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
description against its statement. The owner reviewed the descriptions of the then 32 statements on
10 December 2026, but not the rewording of all of them on 13 and 14 December. On 14 December a
second person reviewed the 32 statements one by one, in the wording before the last rewording, and
proposed the changes that left the 27 above
([`docs/notes/spec-review-decisions.md`](docs/notes/spec-review-decisions.md)).
The category READMEs in `SRC/LEAN/SPEC/ViSpec/SPECS_FOR_HUMANS/` say what is proved and what is
open; the Correctness README also lists what the proofs trust and leave out (among it the C
adapter to the operating system), and `docs/PROOFS.md` gives the proofs in detail.

## Deliberate differences from the original

### Since 1.0.2: the line you are changing is stored at a hangup

**When the connection to your terminal breaks, or the system ends `vi`, while it waits for a
command or for text you are typing, lean-vi 1.0.2 first stores the line you are on, if it can, and
then makes the recovery copy.** (Exactly: at a hangup or termination signal or a failed read of the
terminal, in visual or open mode.)

The original keeps the line you are changing in memory and stores it when you leave the line,
type `:`, and at a few other points. Its copy has the line as it was last stored: after `o`, for
example, an empty line (or only its indentation) in place of the one you were typing. If it has
recorded no change since the file was last written, it makes no copy. lean-vi 1.0.0 and 1.0.1 did
the same.

What 1.0.2 stores (read in the code: `hupSaveLine` in `SRC/LEAN/CODE/Vi/ExSubr.lean`):

* While it waits for a command, also after only a number or a register name (`2`, `"a`): the
  line as it stands.
* While you type text (after `i`, `a`, `o`, `c`, `s`, `R` and the like): the line with what you
  have typed so far, without a key that still waits for the next one (a backslash or `^V`). If
  the line would then be too long for the editor, the typed text is left out. What `c`, `s` or `R`
  has already removed stays removed, even if you have typed nothing in its place yet.

**The change can still be missing from the copy:**

* when a command is half typed: after `d` or `c`, before you say what to delete or change; after
  `r`, `f` or `m`, before the character; after the first `Z` of `ZZ`. This is so even if you had
  ended the change itself with Esc, and if the editor had recorded no change until then, there is no
  copy at all;
* while a macro or a repeated command (`.`) is running, during `:g`, and in ex mode. In these two
  groups lean-vi does what the original does;
* when the signal comes while the editor is busy and not waiting for a key;
* when the line cannot be stored, for example because the scratch file is full (run with a line of
  33,554,432 bytes in the file: no copy was made).

Storing the line does not change the file you are editing. `vi -r` lists recovery copies and
`vi -r file` recovers one. If the copy cannot be made because, for example, `/var/preserve` does
not exist, the editor ends with exit status 1 and leaves its scratch file, and `vi -r file` can
still recover the text from that. If the helper program that makes the copy is itself killed, the
editor does not notice, as in the original, and removes the scratch file (read in the code).

**Check a recovered text, and write it under another name first:** recovering it removes the copy.
Two faults can spoil it. The original has both, and lean-vi has kept them:

* *A wrong line.* When you page forward or back with a count (`2` and then Ctrl-F or Ctrl-B) and
  land exactly on the last or first line, `vi` beeps and goes on with the line you came from as if
  it stood at the new place. The original's next `:w` writes it over that line: on a terminal of
  24 lines, `2` Ctrl-F on the first screen of a file of 45 short lines, then `:w`, writes line 1
  over line 45 (measured on the original and on 1.0.1). In that state a hangup makes 1.0.2 store
  the same wrong line, and it then makes a copy even if you changed nothing, where the original
  makes none.
* *A lost line.* With a very long line in the file, the recovery program can fail to find another
  line: in a file with a line of 30,000,000 bytes it printed "Lost line(s): 1", and the changed
  line came back empty, also when it had been stored before the hangup. The original's recovery
  program printed the same and gave back no text at all.

### Since 1.0.1: an overflowing scratch file stops with an error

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

Before it stores a line, or places a block of its table of lines, at a storage number of 33,554,432
or more, lean-vi 1.0.1 stops with the original's message "Tmp file too large". Proved: the test it
uses (`pastTempEnd`) is true for every storage number from 33,554,432 on and for none below
(`Vi.pastTempEnd_iff`). Read in the code, not proved: the editor runs this test on the number before
each of these two stores (`SRC/LEAN/CODE/Vi/ExTemp.lean`). Measured after the message:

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
they ran on and how the fault was found. They were run on 1.0.1; 1.0.2 does not change this code.

## What is only tested

**That lean-vi behaves like the original editor is tested, not proved.** A separate evidence
repository (not shared yet) compares the two on recorded cases: what the original shows on the
screen, its output, the files it writes, its exit status and the state it leaves the terminal
in.

* On version 1.0.2 (the executables below), run on 15 December 2026 with a local copy of that
  repository's tests: 44,599 of the 44,679 recorded cases pass, and 2,351 of the 2,357 cases of a
  second corpus, written without looking at the implementation. 75 cases (69 and 6) differ because
  of the change of 1.0.2: a hangup, a termination signal or a closed terminal ends the editor, and
  there is now a recovery copy where the original makes none (46 cases) or the copy has other text
  (29). Of the other 11, 6 could not run on the test machine, 3 fail there with the original too,
  and 2 failed once and passed in all of 5 repeats. The cases record what the original does, so they
  cannot show that the new result is right. To check it, the same change was made to the original's
  C code: 1.0.2 and this changed original gave the same result in every case that ran, apart from 16
  whose result varied from run to run; lean-vi passed all 16 when they were repeated.
* On version 1.0.1: all 44,679 recorded cases and all 2,357 cases of the second corpus passed,
  and every item of the benchmark was inside its limit (at least 95 of 100 keystrokes are
  answered in under 2 ms on the test machine; the limit is 50 ms). The benchmark was not run again
  on 1.0.2.
* On version 1.0.0 only, not run again since: 66,739 generated command sequences passed; when 2,818
  choices in the editor's code that the recorded cases reach were reversed on purpose, one at a
  time, the cases noticed 2,716 of them (the other 102 were examined one by one); and on a freshly
  installed system the original and the 1.0.0 release archive were built again with the same hashes
  and passed the whole corpus. Two earlier runs of the recorded cases on 1.0.0 each missed one case,
  through a race in the test that the original could lose too; in one of the two races lean-vi lost
  more often than the original when the machine was busy (4 of 60 rounds of a stress test, against
  none of 60 for the original; nothing more was measured). The cases were rewritten so that they no
  longer depend on it.
* No function of the editor is a stub: all 471 functions declared for the editing engine are
  implemented (`SRC/scripts/gen_stubs.py --check`).

A test covers the cases it runs and nothing else. Where the original, as measured, dies from a
signal at a fixed point, lean-vi ends itself with the same signal, and these cases are tested like
the others. The recorded cases leave out behaviour that the original's source or manuals describe
but that its build does not include (69 of the 2,542 requirements of the evidence repository);
inputs on which the original's result was found not to be stable from run to run, or on which it
writes over memory it goes on using or runs on until it is stopped, where lean-vi is not claimed to
do what the original did (for example, on some search patterns that make the original run on,
lean-vi stops at a limit of its own with the original's message "Regular expression too
complicated"); and everything beyond the one platform and the one build of the original on which the
cases were recorded (Ubuntu 24.04, x86-64, one unprivileged user, the terminals of the corpus).
[`docs/TESTING.md`](docs/TESTING.md) gives all of this in more detail.

The 1.0.2 results ran on the executables of the release archive built by this repository's recipe in
a Debian 12 environment: Debian 12.15 with gcc 12.2.0-14+deb12u1, binutils 2.40 and glibc
2.36-9+deb12u14. A download is covered by them only if the sha256 of its three executables are
these:

| file | sha256 |
|---|---|
| `bin/ex` | `263bd8442ad18043bf7b7f8edf8ed2fd8808798c3c565c69cd36b99194102ddd` |
| `libexec/exrecover` | `697ebf513607704360d608dcc80a608b7a3eb2438a666aae70759bdf3b3ab7ec` |
| `libexec/expreserve` | `5f20ecb5d62e3a6f49926610d6ed9f03aae03bc342d55ff1f035a80a4b345e59` |
| `lean-vi-linux-x86_64.tar.gz` (packed with `SOURCE_DATE_EPOCH=1796742526`) | `74c24adfd8a7b48659eef1d4637b7b77b97da0e05755b401726444b7896fc2c6` |

(The archive's own hash also depends on the time it was packed with.) The 1.0.1 results were
measured on `bin/ex` sha256 `6c34bbb3…` and the 1.0.0 results on `9d2c4621…`, both with the
helpers `exrecover` `fb47b9b6…` and `expreserve` `61966c30…`. In 1.0.2 the helpers have new hashes
only because some notation of our own, which Lean uses while it compiles the source, moved to a file
of its own; the functions they run are the same (compared in the generated C
code and, where its text differs, in the machine code).

## Platforms

* **Linux x86-64**: the platform the tests above were made on.
* **macOS on Apple silicon**: the same Lean code with the same proofs. The adapter to the operating
  system is `SRC/LEAN/native/lvplat_darwin.c`, which translates between the Linux numbers and
  structures the Lean code uses (errors, signals, open flags, terminal modes) and those of macOS,
  and includes the Linux adapter `lvplat.c` unchanged. The recorded comparison with the original
  (44,679 cases) was **not** run on macOS. What was run there is a fixed set of sessions, compared
  with what the Linux executables do: 36 in every release build (`SRC/packaging/macos/sessions.py`).
  Differences from Linux: macOS has no `/bin/mail`, so no mail is sent about a preserved buffer (the
  shell prints an error, the copy is made); macOS's ncurses sends no padding characters, which only
  hardware terminals need; which characters are letters and how wide they are on the screen, and the
  texts of system errors, come from macOS; `wvi` needs an xterm, which macOS does not bring.
* **Windows**: no build. The editor is a Unix terminal program. It sets terminal modes through
  termios, gets its signals from the terminal (interrupt, stop, window size, hangup), starts `/bin/sh`
  and its helpers with fork and exec for `:!`, filters, `:preserve` and recovery, draws through the
  terminfo library, and has Unix paths and file modes compiled in. Windows has none of these, and
  without them little but line editing of files would be left. On Windows, the Linux build is the one
  to use, in the Windows Subsystem for Linux (not tested).

## Install and run

As of this commit there is no download: `lean-vi-linux-x86_64.tar.gz` below is the archive
you build yourself as described under "Build" (on macOS `lean-vi-macos-arm64.zip`, installed with
the same commands, with `tar -xf` for `tar -xzf`; `install -d -m 1777` works there too).

The installation paths are fixed and compiled into the programs:

    sudo mkdir -p /opt/lean-vi
    sudo tar -xzf lean-vi-linux-x86_64.tar.gz --strip-components=1 -C /opt/lean-vi
    sudo install -d -m 1777 /var/preserve
    /opt/lean-vi/bin/vi file.txt

`/var/preserve` is where the editor puts a recovery copy of your text when a hangup or termination
signal ends it while the buffer has changes that were not written (`vi -r` lists the copies, `vi -r
file` recovers one; text that had no file name is listed as `LOST`). The package brings the
original's manual pages (`man -M /opt/lean-vi/share/man vi`). At run time the editor needs glibc,
`libtinfo.so.6` (ncurses) with a terminfo database, and `/bin/sh` for shell commands. It needs no
network, no account and no Lean. On macOS it needs nothing that the system does not bring.

Like the original, the editor runs the commands you give it (`:!command`, filters) and keeps the
text you are editing in a scratch file in the directory named by its `directory` option (`/var/tmp`
unless you set it). When a hangup or termination signal ends it while the buffer has changes that
were not written, or on `:preserve`, it has its helper program write a recovery copy to
`/var/preserve`; the helper then tries to send you a mail about it with `/bin/mail`, as the
original's does. On a system without that program, the shell prints an error on the screen (on
Debian and Ubuntu: "sh: 1: /bin/mail: not found"); the copy is still made. A signal makes no copy if
the editor has recorded no change. It can have recorded one although you changed nothing, for
example after `A`, Esc and then `j` or `:` with nothing typed, or after the paging fault described
above. Since 1.0.2 the editor also stores a change to the line the cursor is still on, if the signal
comes while `vi` waits for a command or for typed text; at other moments that change can be missing
(see "Deliberate differences from the original"). Moving to another line stores it (on the last line
`j` only beeps and stores nothing), and so does typing `:`; `:preserve` makes a copy at once. A
buffer with no lines is not written to the scratch file, so `:preserve` in `ex` on a new, empty
buffer answers "Preserve failed!".

## Build

Needs the Lean toolchain named in `SRC/LEAN/lean-toolchain` (v4.36.0), a C compiler and
`/lib/x86_64-linux-gnu/libtinfo.so.6` (the release recipe also needs python3 and binutils); on macOS
the toolchain and Apple's Command Line Tools. There is no other dependency.

    cd SRC/LEAN
    lake build                          # the libraries CODE, SPEC, PROOF (every proof) and the editor
    lake build exrecover expreserve     # the two helpers

The release archive is built by one script, offline and reproducibly (this is what
`veriapps-build.toml` runs):

    SOURCE_DATE_EPOCH=<seconds> sh SRC/packaging/linux/build-release.sh <lean prefix> <out>/lean-vi-linux-x86_64.tar.gz
    SOURCE_DATE_EPOCH=<seconds> bash SRC/packaging/macos/build-release.sh <out>     # on macOS

As of this commit no release exists, so no certified commit can be named here. Once VeriApps has
certified a commit, this section will name it; build from that commit, not from a later one, to get
the code that was certified. The tests are about executables, not about a commit: a build is covered
by them only if the sha256 of its three executables are the ones listed under "What is only tested";
the script prints them at the end. A build with other tools than the Debian 12 environment named
there can give other executables (the C adapter is compiled by the system's `cc`).

## Layout

| path | content |
|---|---|
| `SRC/LEAN/CODE/` | the editor (modules `CODE.Vi.*`) |
| `SRC/LEAN/SPEC/` | the specs: `ViSpec/SPECS_FOR_HUMANS/<Category>/` (PRIMARY, with a README per category), `ViSpec/SECONDARY_SPECS/`, `ViSpec/Definitions/`, the dependency graph `DEPENDENCIES.md` |
| `SRC/LEAN/PROOF/` | the proofs |
| `SRC/LEAN/native/` | the adapter to the operating system (terminal, signals, processes, files, locale): `lvplat.c`, on macOS through `lvplat_darwin.c` |
| `SRC/LEAN/Tests/` | a unit test of the compiled table and string routines |
| `SRC/TOOLS/` | the spec graph tool and the generators of `specs.csv` and `SPEC/Challenge` |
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