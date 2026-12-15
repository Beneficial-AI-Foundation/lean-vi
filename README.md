# lean-vi

lean-vi is the classic `vi` and `ex` text editor for the terminal, written again in Lean 4. It
follows the Heirloom ex/vi editor (the descendant of the original Berkeley vi) function by
function and aims to behave exactly like it: the same commands, the same screen, the same
files. That it does is tested, not proved, and where the original itself misbehaves, lean-vi
does not always do the same (see "What is only tested"). It also differs on purpose in four
places (see "Deliberate differences from the original"):

* since version 1.0.1, where a long line makes the original's scratch file (the temporary file
  holding your text while you edit) overflow and the original then stores text over other data
  without a message, lean-vi stops with the original's error "Tmp file too large";
* since version 1.0.2, when the connection to your terminal is lost while `vi` waits for a command
  or for text you are typing, it first stores the line you are changing, if it can, so that the
  recovery copy has it. The original's copy has that line only as it was last stored, or is not made
  at all;
* since version 1.0.3, recovery (`vi -r`, `ex -r`) gives back lines that the original reports as
  lost although the recovery copy contains them. One line of about 1,100 bytes or more in the file
  can be enough for that, and so can a file of about 17 MB;
* since version 1.0.3, paging with Ctrl-F or Ctrl-B near the end or the start of the file no longer
  makes `vi` write one line over another. In the original this can happen with a count (`2` Ctrl-F)
  and with Ctrl-B alone.

It is one program installed under five names (`ex`, `vi`, `view`, `edit`, `vedit`) and two
helpers that recover your text after a crash (`exrecover`, `expreserve`).

Linux x86-64 only.

## What is proved

**Lean checks 27 statements. All are about some of lean-vi's internal routines (pieces of the
program) that the editor or its recovery programs run; none covers a whole editing command.** They
include the arithmetic the editor uses to find each line's text in its scratch file.
[`specs.csv`](specs.csv) gives each in plain words, `SRC/LEAN/SPEC/Challenge/` repeats them as the
claims a certificate is about (the proofs are in `SRC/LEAN/PROOF/`), and the files under
`SRC/LEAN/SPEC/ViSpec/SPECS_FOR_HUMANS/` give the exact statements. All are about computations
that use no files, no terminal and no operating system.

Seven of the 27 statements also use definitions written only for the proofs. One uses a
reader that takes the whole information block of the scratch file apart. Three use rules for
putting a line's storage number together or finding its place in the file. Three describe the
editor's table of lines as a simplified list of numbers. The editor and its recovery programs do
not run these definitions.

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

**Correctness (26)**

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
* *Line list editing (4) and Marks (2).* Moving a run of lines behind the others and back with
  the swap routine restores the editor's table of lines (its list of where each line's text is
  kept) exactly, and a search for the same mark (a bookmark) finds it at the same line number
  as before. Two statements say where each entry goes when routines swap two runs or open a
  place. Opening a place, writing a number there and copying the shifted entries back restores
  the entries before the chosen end position. The last two statements say where a search for a
  mark finds it, or when it finds nothing, after a run is set aside, two runs are exchanged or
  a line is inserted.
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
* The proofs leave open which routines commands call, which positions and other arguments
  they use, and whether the conditions always hold. They do not show that Delete, Undo, Move
  or a jump to a mark works as a whole.
* Open: anything about files on disk, the terminal or the operating system; for example, that
  saving a file and reading it again gives back the text.
* Open: that the editor never hangs or never asks for more memory than there is. That it never
  crashes is not proved and not true: where the original, as measured, dies from a signal at a
  fixed point, lean-vi ends itself with the same signal.

The category READMEs in `SRC/LEAN/SPEC/ViSpec/SPECS_FOR_HUMANS/` say what is proved and what
is open. The Correctness README also lists what the proofs trust and leave out, including the
C adapter to the operating system. [`docs/PROOFS.md`](docs/PROOFS.md) gives the proofs in detail.

An AI system wrote the statements and their descriptions. AI reviewers checked each description
against its statement. The owner reviewed the descriptions of the then 32
statements on 10 December 2026, before the revisions on 13 and 14 December. On 14 December a
second person reviewed all 32 in the wording before the last revision that day and proposed
the changes that brought the count to 27
([`docs/notes/spec-review-decisions.md`](docs/notes/spec-review-decisions.md)).
The six new statements on line list editing and marks were written on 15 December 2026, and
neither the owner nor the second person has reviewed them yet.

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

If a read of the terminal fails, a hangup signal can interrupt the editor as it stores the
line. This can still lose the change (read in the code). The tests on 1.0.3 did not reproduce
this sequence of events (see [`docs/TESTING.md`](docs/TESTING.md)).

Storing the line does not change the file you are editing. `vi -r` lists recovery copies and
`vi -r file` recovers one. If the copy cannot be made because, for example, `/var/preserve` does
not exist, the editor ends with exit status 1 and leaves its scratch file, and `vi -r file` can
still recover the text from that. If the helper program that makes the copy is itself killed, the
editor does not notice, as in the original, and removes the scratch file (read in the code).

**Check a recovered text, and write it under another name first:** recovering it removes the copy.

### Since 1.0.3: recovering lines reported as lost

**The original's recovery can report lines as lost, and give back an empty line or other text for
them, even when the recovery copy holds all your text.** lean-vi 1.0.0 to 1.0.2 did the same.
Version 1.0.3 corrects the two mistakes in how the recovery program finds the end of the text:

* after a long line it could put the end too early. The lines stored last were then lost, which can
  be the line you just changed. The shortest long line with which this happened in our tests had
  1,097 bytes;
* once the temporary file had reached 32 MiB, it could miss most or all of the text. An ordinary
  file of about 17 MB is enough for that, or a smaller one after many changes.

In these tests `:preserve` made a complete copy. The table shows what `ex -r` gave back.

| File | Original | 1.0.2 | 1.0.3 |
|---|---|---|---|
| 3 lines, the third of 4,000 bytes, line 1 changed | line 1 lost | line 1 lost | complete |
| 400 random files with random changes, lines of up to 30,000 bytes | 127 not complete | 30 not complete | all complete |
| 212,500 lines of 80 bytes (17 MB), one changed | 196,219 lines lost | 196,219 lines lost | complete |
| 20,000 lines of 80 bytes, each changed 14 times | no line | no line | complete |

(With lines of 4,096 bytes or more the original also fails for another reason: its recovery
program writes past the space it has for a line. lean-vi never did.) If a copy was cut short, what
is missing from it stays lost, and in all three programs recovery can stop with an error up to a
few dozen lines before the cut.

### Since 1.0.3: saving after paging in visual mode

**After you paged, `vi` could save one line over another even if you made no edit.**

A number before Ctrl-F or Ctrl-B tells `vi` how many pages to move. If that would take
you exactly to the last line going forward or the first line going back, 1.0.3 beeps
and stays on the current line.

Even without a count, Ctrl-B can scroll the screen back but leave the cursor on the
same line. Before trying again, `vi` now checks that there is still a line above the window.

In a test with 100 short lines, `22z<Enter>` put line 22 at the top of the screen.
Then `j` moved the cursor to line 23. The next keys were Ctrl-B, `x` to delete a letter
and `:wq` to save and quit. The original replaced line 22 with the text of line 23
minus its first letter. Version 1.0.3 deleted that letter and left line 22 intact.
There was one fewer beep.

The change applies only in visual mode. Open mode is unchanged.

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

On 15 December 2026 the 24 cases were run again on 1.0.3. The editor behaved as 1.0.1 did in all of
them. In three of the six `ex -r` tests, 1.0.3 now gives back the whole text the editor held. In the
other three there is no copy to recover, because the editor refuses to make one as described above.

## What is only tested

**That lean-vi behaves like the original editor is tested, not proved.** A separate evidence
repository (not shared yet) compares the two on recorded cases: what the original shows on the
screen, its output, the files it writes, its exit status and the state it leaves the terminal
in.

* On 15 December 2026, version 1.0.3 passed 44,660 of 44,679 recorded cases and all 2,357
  cases of the second set. For 75 of those passes (69 and 6), the tests used the original
  C program with the hangup change of 1.0.2 (D-076). The separate scenarios for that change
  were not run again.
  Of the other 19 cases, seven differed on purpose because they recorded the paging fault.
  Six needed a block device and could not run. Three failed on the test machine with the
  original too. Three timed out but passed all five repeats.
  For the seven paging cases the tests now use recordings from the original C program
  with the independent paging fix (D-077). In that separate check, 1.0.3 passed all seven
  and 1.0.2 failed all seven. The recovery fix changed no recorded result.
* In 4,000 random paging tests without edits, the original wrote a changed file five times
  and version 1.0.3 never did. The original crashed in 34 trials before it wrote the file, and
  1.0.3 in none. In 660 tests with counts, the original and 1.0.2 each wrote 76 damaged files.
  Version 1.0.3 wrote none.
* On version 1.0.2, run on 15 December 2026 with a local copy of that
  repository's tests: 44,599 of the 44,679 recorded cases pass, and 2,351 of the 2,357 cases of a
  second corpus, written without looking at the implementation. 75 cases (69 and 6) differ because
  of the change of 1.0.2: a hangup, a termination signal or a closed terminal ends the editor, and
  there is now a recovery copy where the original makes none (46 cases) or the copy has other text
  (29). Of the other 11, 6 could not run on the test machine, 3 fail there with the original too,
  and 2 failed once and passed in all of 5 repeats. The initial recordings of the original
  cannot show that the new result is right. To check it, the same change was made to the original's
  C code: 1.0.2 and this changed original gave the same result in every case that ran, apart from 16
  whose result varied from run to run; lean-vi passed all 16 when they were repeated.
* On version 1.0.1: all 44,679 recorded cases and all 2,357 cases of the second corpus passed,
  and every item of the benchmark was inside its limit (at least 95 of 100 keystrokes are
  answered in under 2 ms on the test machine; the limit is 50 ms). The benchmark was not run again
  on 1.0.2 or 1.0.3.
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
complicated"); and everything beyond the one platform and build of the unchanged original
used for the initial recordings (Ubuntu 24.04, x86-64, one unprivileged user, the terminals
of the corpus).
No match of the screen or the cursor is claimed where the original reads past its table of screen
lines, as it can with long lines in the window, for example after `30` Ctrl-D.
[`docs/TESTING.md`](docs/TESTING.md) gives all of this in more detail.

The 1.0.3 archive was built by this repository's recipe in the same Debian 12 environment
as 1.0.2. The tests on the final build cover a download only if all three executables have
the SHA-256 values below. The archive hash also depends on `SOURCE_DATE_EPOCH=1796742526`.

| 1.0.3 file | sha256 |
|---|---|
| `bin/ex` | `3994750edad181d432327cb97bb4f8db564170034a11a25b640cdf778afd1256` |
| `libexec/exrecover` | `60106906fd438f031ecea4899219d0b9b1bb385f4da0c759722086572cca853a` |
| `libexec/expreserve` | `5f20ecb5d62e3a6f49926610d6ed9f03aae03bc342d55ff1f035a80a4b345e59` |
| `lean-vi-linux-x86_64.tar.gz` | `fd8b7267a40c683b69e0f2bd4c2fbee39c535cdbdce2deb02065efb10ebc57b2` |

That environment is Debian 12.15 with gcc 12.2.0-14+deb12u1, binutils 2.40 and glibc
2.36-9+deb12u14. The 1.0.2 results ran on `bin/ex` sha256 `263bd844…`, `exrecover` `697ebf51…` and
the same `expreserve`; [`docs/TESTING.md`](docs/TESTING.md) has the full values. The 1.0.1 results were
measured on `bin/ex` sha256 `6c34bbb3…` and the 1.0.0 results on `9d2c4621…`, both with the
helpers `exrecover` `fb47b9b6…` and `expreserve` `61966c30…`. In 1.0.2 the helpers have new hashes
only because some notation of our own, which Lean uses while it compiles the source, moved to a file
of its own; the functions they run are the same (compared in the generated C
code and, where its text differs, in the machine code).

## Install and run

As of this commit there is no download: `lean-vi-linux-x86_64.tar.gz` below is the archive
you build yourself as described under "Build".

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
network, no account and no Lean.

Like the original, the editor runs the commands you give it (`:!command`, filters) and keeps the
text you are editing in a scratch file in the directory named by its `directory` option (`/var/tmp`
unless you set it). When a hangup or termination signal ends it while the buffer has changes that
were not written, or on `:preserve`, it has its helper program write a recovery copy to
`/var/preserve`; the helper then tries to send you a mail about it with `/bin/mail`, as the
original's does. On a system without that program, the shell prints an error on the screen (on
Debian and Ubuntu: "sh: 1: /bin/mail: not found"); the copy is still made. A signal makes no copy if
the editor has recorded no change. It can have recorded one although you changed nothing, for
example after `A`, Esc and then `j` or `:` with nothing typed.

Since 1.0.2 the editor also stores a change to the line the cursor is still on, if the signal
comes while `vi` waits for a command or for typed text; at other moments that change can be missing
(see "Deliberate differences from the original"). Moving to another line stores it (on the last line
`j` only beeps and stores nothing), and so does typing `:`; `:preserve` makes a copy at once. A
buffer with no lines is not written to the scratch file, so `:preserve` in `ex` on a new, empty
buffer answers "Preserve failed!".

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
| `SRC/LEAN/native/lvplat.c` | the adapter to the operating system (terminal, signals, processes, files, locale) |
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
