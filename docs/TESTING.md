# What is tested, in more detail

This file gives in more detail what the README at the repository root sums up under "What is
only tested" and "Deliberate differences from the original". The result of every boundary case
of the change of 1.0.1 is in `reports/B1-tmpfile-boundary.md` of the evidence repository. A test
covers the cases it runs and nothing else.

## The tests and their results

**That lean-vi behaves like the original editor is tested, not proved.** A separate evidence
repository (not shared yet) holds a comparison harness, a corpus of recorded cases (what the
original does: screen contents, output, files, exit status, terminal state), a second corpus
written without looking at the implementation, generated command sequences, a mutation measure
of the tests and a benchmark. Its final report (`reports/FINAL_REPORT.md` there) was written for
version 1.0.0 (`bin/ex` sha256 `9d2c4621…`), before the changes of 1.0.1 and 1.0.2; the results
of the runs on 1.0.1 are in its `reports/evidence/final-candidate-20261213T204430Z.summary.json`,
`reports/evidence/heldout-final-20261213T221843Z.summary.json` and
`reports/perf/20261213T222044Z/`. The runs on 1.0.2 were made with a local copy of that
repository on another machine, and their records are not in it yet. The results:

* version 1.0.2 (the executables named under "Which build the tests cover") passes 44,599 of
  the 44,679 recorded cases and 2,351 of the 2,357 cases of the second corpus; the others
  are explained under "The change of 1.0.2" below;
* version 1.0.1 passes all 44,679 recorded cases and all 2,357 cases of the second corpus, and so
  did 1.0.0. Two earlier runs of the 44,679 cases on 1.0.0's executables each missed one case. Both
  misses were traced to a race in the test (the outcome depended on which of two processes ran
  first, with the original as well as with lean-vi; in one of them lean-vi lost the race more often
  than the original when the machine was busy: in 4 of 60 rounds of one stress test against none of
  60, and nothing more was measured). The cases were rewritten so that they no longer depend on it,
  recorded from the original again, and the whole corpus was run again; no case was repeated until
  it passed;
* on 1.0.0, not run again since: 66,739 generated command sequences passed (60,000 in line mode,
  6,500 on a terminal, 239 long mixed sessions) and none failed; one further mixed session has no
  expected result, because the original never finishes it (lean-vi stops at the same point);
* on 1.0.0, not run again since: in the mutation measure the recorded cases caught 2,716 of the
  2,818 decisions of the editor that they reach when each was inverted on purpose; the other 102
  were examined one by one;
* on 1.0.1, as on 1.0.0, every item of the benchmark is inside its limit, and it was not run again
  on 1.0.2 (a keystroke is answered in under 2 ms at the 95th percentile on the test machine; the
  limit is 50 ms);
* on 1.0.0, not run again since: in a trial on a freshly installed system the original and the 1.0.0
  release archive were built again with the same hashes, and both passed the whole corpus there.

**A hangup or termination signal while the cursor is still on a changed line.** The recorded cases
include it, recorded from the original, and 1.0.1 passes them. Because they record what the original
does, this shows that 1.0.1 has the same gap, not that the gap is absent. 1.0.2 closes it in the
waits named under "The change of 1.0.2" below, so some of these cases fail on it by design. The
recorded cases include: `REC.SIG.TERM_VI_OPEN_LINE` (a new line still being typed at a termination
signal comes back empty), `REC.SIG.HUP_UNNAMED` (a new line ended with Esc, the cursor still on it,
comes back empty), `REC.SIG.HUP_VI_INSERT` and `REC.SIG.HUP_VI_INSERT_ONLY` (text being typed into
an existing line is left out, and with no other change no copy is made),
`CAL.VI.SIGHUP.UNCOMMITTED_LINE` (`x`, then a hangup: no copy), `CAL.MUT.PRESERVE.KILL` (`x`, then
`:preserve`: the change is kept) and `CAL.REC.SIGHUP_RECOVER` (the line left with `j` before the
hangup: kept). Separate runs on 14 December 2026 (a hangup only; one run of each case, on a file of
two lines, each editor run as user 0 inside a private namespace, recovery with `ex -r`) found the
same on the original and on 1.0.1: after `o` and a new line still being typed, or typed and ended
with Esc without leaving it, the new line came back empty; after leaving it with `j`, in full; with
text still being typed at the end of an existing line as the only change, no copy was made, and `ex
-r` answered "File not found". Two outside tests of 1.0.0 (13 December 2026, and GitHub issue 1 of
this repository on 14 December 2026) found the same, also for a termination signal, and found that
`:preserve` keeps the change; the second also for changes made with `cw`, `x` and `A`.

A test covers the cases it runs and nothing else.

What the tests leave out:

* the requirements marked *outside-build* in the evidence repository's ledger (69 of 2,542):
  behaviour that the original's source or manuals describe but that is not compiled into, or
  cannot be reached in, the build of the original that lean-vi follows;
* the *reference-fault domains*: inputs on which the original itself has undefined or unstable
  behaviour (it reads memory it never wrote, or crashes). They are documented one by one in the
  evidence repository (`compat/discrepancies/`). The project's rules for them: where the original,
  as measured, dies from a signal at a fixed point, lean-vi ends itself with the same signal after
  the same effects; where the original reads stale memory whose contents the session itself has
  fixed, lean-vi keeps the same bytes; these cases are recorded and compared like the others. Where
  the original's result was found not to be stable from run to run, and from the point on where the
  original writes over memory that it goes on using, no expected result was recorded, and lean-vi is
  not claimed to do what the original did (example: `exrecover` on a saved file that holds a line of
  4,096 bytes or more, where the original's output differs from run to run and the register records
  that lean-vi recovers the line). Some search patterns make the original run on until it is
  interrupted or its memory is used up (the register's `regex-4` lists them). On some of them
  lean-vi stops at a limit of its own with the original's message for a pattern it cannot handle,
  "Regular expression too complicated". Example: `:s/\([0-9]\{1,3\}\.\)\{3\}[0-9]\{1,3\}/X/` on the
  line `host 192.168.1.1 up`; the original had given no answer after 2 minutes when it was stopped,
  and lean-vi 1.0.1 gave the message at once and left the line as it was. On others, the register
  records, lean-vi gives the result that the original gives when it has enough time and memory;
* everything outside the one platform and the one build of the original on which the cases were
  recorded (Ubuntu 24.04, x86-64, one unprivileged user, the terminals of the corpus).

No function of the editor is a stub: all 471 functions declared for the editing engine are
implemented (`SRC/scripts/gen_stubs.py --check`).

**Which build the tests cover.** The full runs on 1.0.2 used the three executables of the release
archive built by this repository's recipe in a Debian 12 environment:

| file | sha256 |
|---|---|
| `bin/ex` | `263bd8442ad18043bf7b7f8edf8ed2fd8808798c3c565c69cd36b99194102ddd` |
| `libexec/exrecover` | `697ebf513607704360d608dcc80a608b7a3eb2438a666aae70759bdf3b3ab7ec` |
| `libexec/expreserve` | `5f20ecb5d62e3a6f49926610d6ed9f03aae03bc342d55ff1f035a80a4b345e59` |
| `lean-vi-linux-x86_64.tar.gz` (packed with `SOURCE_DATE_EPOCH=1796742526`) | `74c24adfd8a7b48659eef1d4637b7b77b97da0e05755b401726444b7896fc2c6` |

A download is covered by the tests only if the sha256 of its three executables are these. (The
archive's own hash also depends on the time it was packed with.) The results that belong to
1.0.1 were measured on `bin/ex` sha256
`6c34bbb35bfbe0bb0d3544bcf72f39b83bbf08112fcff7ab6f96bd4f4f010eb3`, those that belong to 1.0.0 on
`9d2c4621efcff9c64a9d61ac53db9ac1e5deb896efa33dd7c5b8aa625fe848c7`, both with the helpers
`exrecover` `fb47b9b640a269ea0779f8afd38a8fbb08a25ea2631f10ccaec2aa5cfc405769` and `expreserve`
`61966c30a0434c68b941ccaed39d9e187f4cc9074dbd6436789527c2a8f9613d`. 1.0.1 changed only `bin/ex`. In
1.0.2 all three hashes are new. The helpers' functions are the same as before: some notation of our
own, which Lean uses while it compiles the source, moved from `CODE/Vi/Basic.lean` and
`CODE/Vi/CStr.lean` to a file of its own (`CODE/Vi/Syntax.lean`). The C files that Lean generates
were compared before and after the move: outside these two modules they are identical except for
start-up lines, and in these two the machine code of every function is identical except for the eight
functions of the notation itself, which moved.

## The change of 1.0.2: what was measured

**From version 1.0.2, lean-vi stores the line under the cursor, if it can, when a hangup or
termination signal, or a failed read of the terminal, ends `vi` or open mode while it waits for a
command or for the next key of typed text.** The README says when this applies and when not. In
detail, for a hangup while text is typed (read in the code, `hupSaveLine` in
`SRC/LEAN/CODE/Vi/ExSubr.lean`, and each point run in at least one of the scenarios below):

* the line is stored with the text taken in so far. An abbreviation already expanded stays
  expanded, one just typed is not expanded, and a key still waiting for the next one (after a
  backslash or `^V`) is left out;
* what Esc would do besides is not done: spaces left by autoindent are not removed, and with a
  count (`3ix`) the text is put in once;
* text that `c`, `s` or `R` has already taken away stays away;
* if the line would be too long for the editor, it is stored without the typed text. (In the
  scenario where the typed text alone was already too long, the editor refused it before the signal,
  and neither version made a copy.)

When the terminal is closed, the read of the next key can fail before the hangup signal arrives. The
line is then stored at the failed read, so it is kept also when the hangup signal is ignored. The
line is stored in this way at most once, and not at all after a read has failed at another moment:
when the terminal was closed after `r` and half of a two-byte character, no copy was made. In the
runs with a full scratch file (a line of 33,554,432 bytes), the line could not be stored: lean-vi
showed "Tmp file too large", made no copy and ended with exit status 0; the original also made no
copy and ended with status 0, without the message. With `/var/preserve` missing, a hangup after `x`
made 1.0.2 end with exit status 1 and leave its scratch file, from which `ex -r` recovered the text;
the original ended with status 0 and left nothing. After `xj`, which stores the same change in the
original too, both ended with status 1 and left the scratch file.

*How it was tested.* The recorded cases hold what the original does, so they cannot confirm the
new result. For that, the same change was made in the original's C code, which was then built
with the recipe of the recorded original on Ubuntu 24.04. This changed
original and 1.0.2 were compared with each other:

* on all recorded cases of both corpora: the same result in 44,658 of the 44,679 and in 2,356 of the
  2,357 cases. 6 cases could not run. In the other 16 one of the two passed and the other did not: 2
  times lean-vi failed, 14 times the changed original. The result of these cases varied from run to
  run. 15 of them were repeated 5 times on each: lean-vi passed every time, the changed original
  passed each at least once (one of them, `V32.SUB074.INTR_EXEC_UNDO_TWO_LINES`, only once, and so
  did the unchanged original). The last one (`HELD.FILES.FS.RENAME_THEN_WRITE`) was repeated 40
  times: the changed original failed 3 times, and so did an unchanged original built on this
  machine; lean-vi (a build of the same code before its notation moved) never failed;
* on the 431 recorded cases that are about a hangup, a termination signal or a closed terminal
  (some only check which signals the editor ignores), once more: the same result on both;
* on 89 scenarios of our own (84 of `vi`, 5 of `ex`) on a pseudo-terminal: hangup, termination
  signal, closed terminal, and closed terminal with the hangup signal ignored; typed text,
  counts, registers, abbreviations, multibyte characters, lines at the length limit, commands
  waiting for the rest of them, and a missing `/var/preserve`. Each was followed by `ex -r`: the
  recovered text, the exit status and the messages we kept (the screen output after the signal and
  the last 300 bytes of the recovery program's, apart from process numbers and times) were the same
  on both. So they were on 81 control runs, in which the same keys were followed by Esc, `:` and
  Esc; this stores the line in the original too, except after `^V`, which makes the first Esc and
  the `:` part of the text;
* on larger files: with ordinary lines (100 KB and 3 MB), `x` on line 1 and text added to line
  1000, at a hangup and at a closed terminal, both recovered the whole text with the change, 8 of 8
  each. With a very long line in the file they differ, and they differ in the same way when the
  changed line was stored before the hangup: the two recovery programs do not give the same there.
  With a line of 1,000,000 bytes, lean-vi recovered everything; the original's program, changed or
  not, gave back no lines, without an error. With a line of 30,000,000 bytes, both printed "Lost
  line(s): 1"; lean-vi recovered all but that line (the changed one), the original's program again
  nothing. Why the original gives back nothing was not examined. With a full scratch file the
  changed original, which does not have the check of 1.0.1, stores over other data.

The two versions handle signals differently in one respect. The changed original holds signals back
while it stores the line. lean-vi looks for signals when it reads or writes its scratch file, which
can happen during this step. If the terminal read fails first and the hangup signal arrives in that
instant, the change can still be lost (read in the code, not seen in a run).

Both versions of the change were written for this purpose by the same author (an AI system), so
a mistake in the idea itself would be in both.

*The cases that differ from the recording.* On 15 December 2026, 80 of the 44,679 cases did
not pass, and 6 of the 2,357:

* 75 (69 and 6) because of the change of 1.0.2. In all of them a hangup, a termination signal or a
  closed terminal ends the editor. In 46 there is now a recovery copy where the original makes none;
  in 29 the copy has other text. What follows from that differs too: the mail about the copy, what a
  later recovery shows, and in 13 cases the shell's message on the screen that there is no
  `/bin/mail`. The unchanged original passes all 75 on the same machine;
* 3 fail on this machine with the unchanged original too: two need the description of a terminal
  (`tty33`) that is not installed there (`Q29.LIM018.HARDCOPY_OPEN_6X20` and `_8X20`), and one
  depends on the order in which the system lists a directory (`Q40.XP.COLLECT_MULTI`);
* 6 could not run there, because they need a block device that was not set up (`CAL.BLK.EDIT`, four
  `HX.BLK` cases and `V33.FILE064.EBANG_MOD_ALT`);
* 2 failed in this run and passed in all of 5 repeats (`SIG.TSTP.IGNORED.EX_BYTE` and
  `IXN.SCR2.OPENHC.HARDCOPY.S40X120.Z`); their result varied from run to run.

*The fault with `^F` and `^B`* (README, same section; in the original and in lean-vi alike) was
measured on 14 December 2026 on a file of 45 lines, on the original and on 1.0.1: `2^F` on the
first screen beeps, and the next `:w` writes line 1 over line 45; `^F` and then `2^B` beeps, and
the next `:w` writes line 22 over line 1. `3^F`, which goes past the end, does no harm. 1.0.2
does not change this.

## The change of 1.0.1: what was measured

**From version 1.0.1, lean-vi stops with an error where the original stores text over other data
in its scratch file without a message.** This can happen after one very long line, or after a
long line once the scratch file is nearly full. Up to that point, 1.0.1 runs exactly as 1.0.0 did.

*What the original does.* The editor keeps your text in a scratch file and finds each line there by
a storage number, which grows by about the length of every line stored. The original's check that
the scratch file is not full looks at the block a line is to be stored in, and stops with "Tmp file
too large" for the last 8 of its 32,768 blocks. A long line can carry the next storage number past
those blocks, to 33,554,432 or beyond, without that check firing. The original then works out the
block from the number's low bits only, so the next line is stored in a lower block, one that can
hold earlier text or the information block at the start of the file, and nothing is shown. Run on 11
December 2026: a file of three lines whose second line has 34,000,000 bytes is read without an
error; `:w` then writes it back with 891,026 bytes instead of 34,000,012 (the long line comes back
as its first 891,010 bytes followed by the third line), prints no error, and the editor exits with
status 0. lean-vi 1.0.0 wrote the same bytes. In a scratch file that was nearly full, a line of
16,282 bytes was enough to carry the next line onto the information block (there the original's `:w`
still wrote every line back correctly); with a line of 252,732 bytes, text was lost. In a test with
1,101 lines, the original also wrote a block of its table of lines into the long line this way.

*What lean-vi 1.0.1 does.* Before it stores a line, or places a block of its table of lines, at a
storage number of 33,554,432 or more, it stops with the original's message "Tmp file too large".
Proved: the test it uses is true for every storage number from 33,554,432 on and for none below
(`Vi.pastTempEnd_iff`). Read in the code, not proved: the editor runs it on the number before each
of these two stores (`SRC/LEAN/CODE/Vi/ExTemp.lean`). What follows the message was measured:

* While a file is read, reading stops at the line that does not fit. The lines before it are kept
  intact, an empty line stands in its place, and the rest of the file is not read. `:w`, `:wq` and
  `:x` then refuse to write over the file ("File exists - use "w! …" to overwrite"), but `:w!`
  replaces the file with what was read: in the test, the third to fifth lines of the file were
  lost.
* A line added with `a` is replaced by an empty line, and a later `:wq` writes that empty line
  into the file.
* A line changed with `:s` keeps its old text.
* In a buffer of 1,024 lines or more, the editor needs a new block for its table of lines (one
  when the buffer first reaches 1,024 lines, and one more at every further 512 lines) and places
  it the next time it saves the table: from time to time while you edit, for `:preserve`, and
  when the terminal hangs up. If it places the block after the long line, this is refused too:
  the save while you edit shows the message and editing goes on, `:preserve` shows it and saves
  nothing, and when the terminal hangs up no copy is saved and lean-vi 1.0.1 exits with status
  1, where the original and 1.0.0 exit with status 0. In the test with 1,101 lines, the last of
  them the long one, the buffer had passed 1,024 lines before the long line was read; the block
  was placed after it, and refused, at the save before the first command. In a smaller buffer (3
  lines) `:preserve` worked, but `ex -r` did not give the long line back, and it returned the
  empty line as four bytes that were not in the file (from the original and from 1.0.0, `ex -r`
  did not get the text back either).
* In the two tests where the original stored the next line over the information block at the
  start of its scratch file, and not over text, its `:w` wrote every line back correctly. There
  lean-vi 1.0.1 writes an empty line in place of the line it refused. The first of these files,
  run again with `:preserve` working, gave this from `ex -r`: from the original's copy only the
  first line (the other two came back empty), the same from 1.0.0's, and from 1.0.1's the first
  line, an empty line and four bytes that were not in the file.

The message and the way the editor stops are the original's own (read in the code); in the three
test files that reach the original's own check, the original, 1.0.0 and 1.0.1 behaved the same.

*How it was tested.* 24 boundary cases were run with `ex` reading its commands from a pipe, each on
the 1.0.1 release build (`bin/ex` sha256 `6c34bbb3…`, run on 14 December 2026) and most also on the
original and on 1.0.0 (run on 11 December 2026) (`vi` on a terminal was not run with these files).
In the seven cases where nothing is stored at a storage number of 33,554,432 or more, the three
editors showed the same output and wrote the same files. Only `ex -r` differed, in the one such case
that recovers a buffer (lines of 30,000,000 and 3,000,000 bytes followed by 1,200 short ones): none
of the three got the text back, and all three reported lines 3 to 1,202 as lost; the original's
`exrecover` returned no line, and lean-vi's, in 1.0.0 and 1.0.1 alike, returned the first two lines
intact and, in place of the other 1,200, lines that were not in the file. On 1.0.1 the 44,679
recorded cases and the 2,357 cases of the second corpus all pass, and every item of the benchmark is
inside its limit. The exploration round, the generated command sequences, the mutation measure, the
trial on a freshly installed system and the completion audit were not run again; their results
belong to 1.0.0. These boundary cases were not run again on 1.0.2, which does not change this code.
A review on 11 December 2026 found the fault, by asking whether storage numbers stay in the range
that the proved facts about them assume.