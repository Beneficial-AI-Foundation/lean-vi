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
version 1.0.0 (`bin/ex` sha256 `9d2c4621…`), before the changes of 1.0.1 to 1.0.7; the results
of the runs on 1.0.1 are in its `reports/evidence/final-candidate-20261213T204430Z.summary.json`,
`reports/evidence/heldout-final-20261213T221843Z.summary.json` and
`reports/perf/20261213T222044Z/`. The runs on 1.0.2 were made with a local copy of that
repository on another machine, and their records are not in it yet. The results:

* On 19 December 2026, with the test disk attached, lean-vi 1.0.7 passed
  44,611 of 44,679 recorded cases and all 2,357 in the second set. The
  other 68 are those of 1.0.6. See [what we
  measured](#the-changes-of-107-what-was-measured).
* On 18 December 2026, with the test disk attached, lean-vi 1.0.6 passed
  44,611 of 44,679 recorded cases and all 2,357 in the second set.
  The other 68 wait for a crash that no longer happens.
  See [what we measured](#the-changes-of-106-what-was-measured).
* On 18 December 2026, with the test disk attached, lean-vi 1.0.5 passed
  44,652 of 44,679 recorded cases and all 2,357 in the second set.
  The same 27 cases as in 1.0.4 wait for a crash that no longer happens.
  See [what we measured](#the-change-of-105-what-was-measured).
* On 17 December 2026, lean-vi 1.0.4 passed 44,652 of 44,679 recorded cases
  and all 2,357 in the second set after accounting for the 63 deliberate differences
  and attaching the test disk. The other 27 expect a crash.
  With a save and quit added, lean-vi and the changed C editor agreed in all 27.
  See [the recorded cases and further comparisons](#recorded-cases-on-17-december-2026).
* version 1.0.3 passed 44,667 of 44,679 recorded cases and all 2,357 cases of the second
  corpus. The section on 1.0.3 below accounts for the other 12 and names the cases that were
  compared with a changed original;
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
  on 1.0.2 or 1.0.3 (a keystroke is answered in under 2 ms at the 95th percentile on the test
  machine; the limit is 50 ms);
* on 1.0.0, not run again since: in a trial on a freshly installed system the original and the 1.0.0
  release archive were built again with the same hashes, and both passed the whole corpus there.

**A hangup or termination signal while the cursor is still on a changed line.** Version 1.0.1
matched the original recordings, including the missing changes. Version 1.0.2 closes the gap
in the waits named under "The change of 1.0.2" below. The tests now use the original with
that change for the 75 affected cases. The initial recordings include
`REC.SIG.TERM_VI_OPEN_LINE` (a new line still being typed at a termination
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
  evidence repository (`compat/discrepancies/`). Where the original, as measured, dies from a
  signal at a fixed point, lean-vi ends itself with the same signal after the same effects.
  The exceptions are the move from line 0 through the current line (`0,.m$`, UB-CMDSUB-1),
  the four cases described under 1.0.4 below, the twelve situations of 1.0.6 that the
  README lists and the damaged date in a recovery copy (1.0.7). Where the original reads stale
  memory whose contents the session itself has fixed, lean-vi keeps the same bytes,
  except in the two places of 1.0.6 that the README describes under "No text left over
  from earlier lines".
  These cases are recorded and compared like the others. Where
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
* a tag in another file (`-t tag`, `:tag`), except in the recorded cases, where the original gave the
  same result each time. The original uses the file's name with up to three bytes behind it from a
  buffer it never cleared (UB-CMDSUB-7 in `SRC/LEAN/CODE/Vi/ExCmdsub.lean`). On 17 December 2026 one
  such tag was run 30 times on the original with each of 11 file names. It opened the right file
  every time for names of 3, 4, 12, 19, 20 and 21 characters, and never for names of 1, 2 and 5
  characters and two names of 8. lean-vi, run once with each name, opened the named file at the tag;
* everything outside the one platform and build of the unchanged original used for the
  initial recordings (Ubuntu 24.04, x86-64, one unprivileged user, the terminals of the corpus).

No function of the editor is a stub: all 471 functions declared for the editing engine are
implemented (`SRC/scripts/gen_stubs.py --check`).

**Which build the tests cover.**

On 19 December 2026 we built 1.0.7 several times in Debian 12 on one
Ubuntu 24.04 machine. All builds used `SOURCE_DATE_EPOCH=1796742526` and
gave the same three programs. The Linux archives built from the final
files and from the commits were identical byte for byte. The results for 1.0.7 apply to a download only if the SHA-256 values
of all three programs match this table.

| 1.0.7 file | sha256 |
|---|---|
| `bin/ex` | `8284d1d32c7ca1f8ebea3cfba3afc8e938b1f741d9d747f2c27a63247285d609` |
| `libexec/exrecover` | `84a0bb23814b5827a631157a4b8d1ee3fc8aeb19448e6213dcfb7eb2b33dacfd` |
| `libexec/expreserve` | `5f20ecb5d62e3a6f49926610d6ed9f03aae03bc342d55ff1f035a80a4b345e59` |
| `lean-vi-linux-x86_64.tar.gz` | `5d027206e9cc6f46f0e642b9d9cf35080167eb9849701b645314ce123eaa95e3` |

On 18 December 2026 we built 1.0.6 twice in Debian 12 on one Ubuntu 24.04 machine.
Both builds used `SOURCE_DATE_EPOCH=1796742526`. The two Linux archives were
identical byte for byte. The results for 1.0.6 apply to a download only
if the SHA-256 values of all three programs match this table.

| 1.0.6 file | sha256 |
|---|---|
| `bin/ex` | `c434bcdcea7a24532f206d353f4500ef9b4b3e8ac295f201e5082bc00f1ee030` |
| `libexec/exrecover` | `60106906fd438f031ecea4899219d0b9b1bb385f4da0c759722086572cca853a` |
| `libexec/expreserve` | `5f20ecb5d62e3a6f49926610d6ed9f03aae03bc342d55ff1f035a80a4b345e59` |
| `lean-vi-linux-x86_64.tar.gz` | `40e4440a5b59a00d1cfa0396537db4faf9971a8f38392c6f0a830485461046b8` |

On 18 December 2026 we built 1.0.5 twice in Debian 12 on one Ubuntu 24.04 machine.
Both builds used `SOURCE_DATE_EPOCH=1796742526`. The two Linux archives were
identical byte for byte. The results for 1.0.5 apply to a download only
if the SHA-256 values of all three programs match this table.

| 1.0.5 file | sha256 |
|---|---|
| `bin/ex` | `a94c10800471e424b6a3a461bc08e6960608d77916330be336021e5d481d6282` |
| `libexec/exrecover` | `60106906fd438f031ecea4899219d0b9b1bb385f4da0c759722086572cca853a` |
| `libexec/expreserve` | `5f20ecb5d62e3a6f49926610d6ed9f03aae03bc342d55ff1f035a80a4b345e59` |
| `lean-vi-linux-x86_64.tar.gz` | `7452d7d8aca7e77ef67f4fc17c22e9bb1e352c323d1148386bf5bb9a1920a502` |

On 17 December 2026 we built 1.0.4 twice in Debian 12 on one Ubuntu 24.04 machine.
Both builds used `SOURCE_DATE_EPOCH=1796742526`. The two Linux archives were
identical byte for byte. The results for 1.0.4 apply to a download only
if the SHA-256 values of all three programs match this table.

| 1.0.4 file | sha256 |
|---|---|
| `bin/ex` | `4d56f9f4fbaf79146a1cb086bba579b34f214ec65889a1e09af351af16ca59c0` |
| `libexec/exrecover` | `60106906fd438f031ecea4899219d0b9b1bb385f4da0c759722086572cca853a` |
| `libexec/expreserve` | `5f20ecb5d62e3a6f49926610d6ed9f03aae03bc342d55ff1f035a80a4b345e59` |
| `lean-vi-linux-x86_64.tar.gz` | `27aed065766fe6969d6f010c523e5ad26309c07c30fdef174aee0318ea75a66f` |

The 1.0.3 archive was built by this repository's recipe
in the same Debian 12 environment as 1.0.2. The tests on the final build cover a download
only if all three executables have the SHA-256 values below. The archive hash also depends
on `SOURCE_DATE_EPOCH=1796742526`.

| 1.0.3 file | sha256 |
|---|---|
| `bin/ex` | `b7ff2406ac4c7b9bf69d100edf0fabda0fb06d28db8979a09378ec00c5f7a73c` |
| `libexec/exrecover` | `60106906fd438f031ecea4899219d0b9b1bb385f4da0c759722086572cca853a` |
| `libexec/expreserve` | `5f20ecb5d62e3a6f49926610d6ed9f03aae03bc342d55ff1f035a80a4b345e59` |
| `lean-vi-linux-x86_64.tar.gz` | `2e5acafd2942dcf046065a4acca151f08654bd4a4c892d2df826c55a38dd82b6` |

The full runs on 1.0.2 used the three executables of the release archive built by this
repository's recipe in a Debian 12 environment. The archive used `SOURCE_DATE_EPOCH=1796742526`.

| 1.0.2 file | sha256 |
|---|---|
| `bin/ex` | `263bd8442ad18043bf7b7f8edf8ed2fd8808798c3c565c69cd36b99194102ddd` |
| `libexec/exrecover` | `697ebf513607704360d608dcc80a608b7a3eb2438a666aae70759bdf3b3ab7ec` |
| `libexec/expreserve` | `5f20ecb5d62e3a6f49926610d6ed9f03aae03bc342d55ff1f035a80a4b345e59` |
| Archive | `74c24adfd8a7b48659eef1d4637b7b77b97da0e05755b401726444b7896fc2c6` |

The results that belong to 1.0.1 were measured on `bin/ex` sha256
`6c34bbb35bfbe0bb0d3544bcf72f39b83bbf08112fcff7ab6f96bd4f4f010eb3`, those that belong to 1.0.0 on
`9d2c4621efcff9c64a9d61ac53db9ac1e5deb896efa33dd7c5b8aa625fe848c7`, both with the helpers
`exrecover` `fb47b9b640a269ea0779f8afd38a8fbb08a25ea2631f10ccaec2aa5cfc405769` and `expreserve`
`61966c30a0434c68b941ccaed39d9e187f4cc9074dbd6436789527c2a8f9613d`. 1.0.1 changed only `bin/ex`. In
1.0.2 all three hashes are new. The helpers' functions are the same as before: some notation of our
own, which Lean uses while it compiles the source, moved from `CODE/Vi/Basic.lean` and
`CODE/Vi/CStr.lean` to a file of its own (`CODE/Vi/Syntax.lean`). The C files that Lean generates
were compared before and after the move: outside these two modules they are identical except for
start-up lines, and in these two the machine code of every function is identical except for the
eight functions of the notation itself, which moved.

## The changes of 1.0.7: what was measured

On 19 December 2026 we built 1.0.7 in Debian 12 on one Ubuntu 24.04
machine, with the same recipe as for 1.0.6: first for the tests, then from
the final files and from the commit, again each time the documents
changed. All builds gave the same programs. The archives built from the
final files and from the commits were identical; the archive built for the
tests differs from them only in the package's README and its list of
checksums. The table above gives the SHA-256 values.
`libexec/expreserve` is identical to that of 1.0.6.

As for the earlier versions, we made the deliberate changes of 1.0.7 also
in the original C program, on top of those of 1.0.6. Where lean-vi differs
on purpose, that changed C editor gave the expected results (decisions
D-085 and D-086 of the evidence repository).

* The damaged date in a recovery copy (D-085): 35 cases (31 and 4) have
  new expected results, 33 of them only for the version line. In the
  other two (`BUF.S3.SFNAME.N600` and `FIX6.ONE.N528`), a saved file
  name without its end mark runs on into the date of the copy, and the
  original crashes while it lists the copies. We ran the 627 recorded
  cases and the 22 in the second set whose command line has `-r` on an
  earlier build of the changed C editor, which differs from the final
  one only in the version line: none of the others changes with D-085.
  The full run of 1.0.7 below has no other new difference either. No
  recorded case reaches the `[Dated:` line of `ex -r file` with such a
  date. In a test of our own (not a recorded case), on a copy whose time
  we set to 0x0202020202020202, the recovery program of the 1.0.6 C
  editor crashed (run alone on the copy, it ended with SIGSEGV) and the
  editor reported `"edit.txt" 0 lines, 0 characters`; the changed C
  editor and 1.0.7 both printed `[Dated: ??? ??? ?? ??:??:??] [Lost
  line(s): 1]` and wrote the same three recovered lines. With a valid
  time, all three gave the same result.
* The memory check at start-up (D-086): read in the code and not tested.
  No test makes the editor's first request for memory fail.

With the test disk attached, 1.0.7 passed 44,611 of 44,679 recorded cases
and all 2,357 in the second set. 669 passes (647 and 22) were compared
with a changed C editor. The other 68 cases are those of 1.0.6 that wait
for a crash that no longer happens. A first full run, started before the
changed C editor's version line said 1.0.7 and before the two cases of
D-085 were recorded, differed from this one only in those 35 cases. We did
not repeat the check of 1.0.6 that added a save and quit to the 68.

We repeated the paging tests of 1.0.3. In the 660 tests with counts, 1.0.7
gave the same results as 1.0.6 and wrote no damaged file, and neither did
the changed C editor; in the same tests the original had written 76
(measured for 1.0.6). In 4,000 random paging tests without edits, 1.0.7
matched 1.0.6 in all 3,977 trials where both wrote a file, and it wrote no
changed file. On the Linux release, all 36 sessions in
`SRC/packaging/macos/sessions.py` matched the recordings. The repository's
own checks passed: `SRC/scripts/proofs-check.sh` (401 theorems),
`SRC/scripts/check_generated.sh`, the specs table and challenge checks,
the spec graph, and `implequiv` (6,849,410 comparisons, no difference).

We did not repeat the terminal tests, the recovery tests, the terminal
closure tests, the 24 boundary cases, the separate scenarios for 1.0.2,
the 427 further comparisons of 1.0.4 or any other tests already listed as
not run again.

## The changes of 1.0.6: what was measured

On 18 December 2026 we built 1.0.6 twice in Debian 12 on one Ubuntu 24.04
machine, with the same recipe as for 1.0.5. The two Linux archives were
identical byte for byte. The table above gives the SHA-256 values. Both
helpers are identical to those of 1.0.5.

As for the earlier versions, we made each deliberate change of 1.0.6 also
in the original C program. Where lean-vi differs on purpose, that changed C
editor gave the expected results (decisions D-082 to D-084 of the evidence
repository).

* The twelve crash situations and the version line (D-082): 150 cases
  (146 and 4) have new expected results, 33 of them only for the version
  line. In 41 more recorded cases the original crashes on a terminal and
  the test waits for that crash, so they cannot have expected results.
* No `:w!` over an incomplete file (D-083): no recorded case changed. Of
  the 312 recorded cases whose original output mentions an interrupt,
  "Line too long", "Input/output error" or "Tmp file too large", the 299
  that ran passed with and without the change. On a file of 33,759,000
  bytes, where the read stops with "Tmp file too large", the release
  build and the changed C editor gave the same results. `:w`, `:w!`,
  `:w! ./edit.txt`, `:x`, and `:e! edit.txt` then `:w!` each said
  "Buffer incomplete - write it to another file" and left the file as it
  was. `:w>>` appended. `:f other.txt` then `:w`, and `:w! other.txt`,
  wrote the other file. The original's `:w!` cut the file to 33,509,389
  bytes.
* No text left over from earlier lines (D-084): we ran all 44,679
  recorded cases and the 2,357 in the second set on the changed C
  editor. We ran the 739 that differed from the original's recordings
  again on the same editor without this change. 401 of them (391 and 10)
  passed there, so this change alone makes them differ: 381 through the
  joining routine, 19 through the end of the range and one through both.
  In the ones we looked at, bytes left over from earlier text, or keys
  that the original ran from them, are gone. In three of the 381
  (`RV06.L.DOT.REPLAY_MAPPED`, `Q38.MAP409.TWO_SLOTS_MACRO` and
  `Q38.MAP449.DOT_REPLAY_MAPPED`, all with keys that a mapping, `.` or `@`
  puts back) the only differences are a flash of the screen (the
  editor's bell) and, in one of them, the cursor one column further left
  after `@a`. We did not trace these three further.

With the test disk attached, 1.0.6 passed 44,611 of 44,679 recorded cases
and all 2,357 in the second set. 667 passes (645 and 22) were compared with
the changed C editor. The other 68 cases wait for a crash that no longer
happens: the 27 of 1.0.4 and the 41 above. With a save and quit added to
those 68, lean-vi and the changed C editor agreed in all 68, the screen
included. The original stopped early in all 68. In one of them
(`FIX10.TTY.VISUAL.FAULT`) the added keys are ex commands but the editor is
in visual mode, so neither lean-vi nor the changed C editor ended before the
time limit; their screens and files agreed. One case first failed
because scratch files from our own earlier tests were left in `/tmp`. It
passed on lean-vi and on the original once we moved them away.

We repeated the paging tests of 1.0.3. In 660 tests with counts, 1.0.6
wrote no damaged file, and neither did 1.0.4 or the changed C editor. The
original wrote 76. In 4,000 random paging tests without edits, 1.0.6
matched 1.0.4 in all 3,977 trials where both wrote a file, and it wrote no
changed file. The original wrote a changed file in 8. We also repeated the
427 further comparisons of 1.0.4. lean-vi agreed with the changed C editor
in all 427 and with the original in 380. On the Linux release, all 36
sessions in `SRC/packaging/macos/sessions.py` matched the recordings. The
repository's own checks passed: `SRC/scripts/proofs-check.sh` (365
theorems), `SRC/scripts/check_generated.sh`, the specs table and challenge
checks, and `implequiv` (6,849,410 comparisons, no difference).

We did not repeat the terminal tests, the recovery tests, the terminal
closure tests, the 24 boundary cases, the separate scenarios for 1.0.2 or
any other tests already listed as not run again.

## The change of 1.0.5: what was measured

On 18 December 2026 we built 1.0.5 twice in Debian 12 on one Ubuntu 24.04
machine. We used the same recipe as for 1.0.4, with
`SOURCE_DATE_EPOCH=1796742526`. The two Linux archives were identical
byte for byte. The table above gives the SHA-256 values.

Both helpers were identical to those of 1.0.4. The two versions of `bin/ex`
had the same size and differed in one byte, the last digit of the version
number. With the new lakefile and the version left at 1.0.4, we got all
three programs and the archive of 1.0.4 byte for byte.

We also ran `lake build ex exrecover expreserve` in two containers on that
machine. Both used gcc 16.2.1 and the Ubuntu machine's Lean 4.36.0 toolchain.
The build succeeded in both. On Arch Linux (`archlinux:latest` of 14 December
2026) it linked `/usr/lib/libtinfo.so.6`. On Fedora 45 it linked
`/usr/lib64/libtinfo.so.6`. In each, `ex --version` printed 1.0.5 and `ex -s`
wrote a file. We tested nothing else there. We did not try the new lakefile
on macOS.

With the test disk attached, 1.0.5 passed 44,652 of 44,679 recorded cases
and all 2,357 in the second set. As for 1.0.4, we compared the cases that
show deliberate differences with the C editor with the same changes.
That accounts for 149 passes (137 and 12), as in 1.0.4. For the 33 cases
(29 and 4) that show the version line, that C editor now says 1.0.5
(decision D-081). The other 27 cases are the same ones as in 1.0.4.
They wait for a crash that no longer happens. We ran the comparison with
a save and quit added to those 27 cases only on 1.0.4.

On the Linux release, all 36 sessions in `SRC/packaging/macos/sessions.py`
matched the recordings.

We did not repeat the paging tests, the 427 further comparisons, the
terminal tests, the recovery tests or the terminal closure tests on 1.0.5.
We also did not repeat the 24 boundary cases, the separate scenarios for
1.0.2 or any other tests already listed as not run again.

## The changes of 1.0.4: what was measured

**Four of the ten deliberate differences date from 1.0.4.**

**Reusing a pattern.**

If you use `\/` or `\?` as a pattern before your first search, or `\&` before your
first substitution, the original crashes and you lose your unsaved changes.
lean-vi reports which pattern is missing. For `\/` and `\?` it says "No previous
scanning regular expression" ("No previous scan re" in terse mode). For `\&` it
says "No previous substitute regular expression" ("No previous substitute re" in
terse mode).

**A shift width of zero.**

If you enter `:set ai sw=0` and press Ctrl-D or Ctrl-T while inserting text at
the end of an automatic indent, the original crashes and you lose your unsaved
changes. lean-vi leaves the indent alone for both Ctrl-D and Ctrl-T.

**Long mappings and abbreviations.**

If you give `:map` or `:ab` too much text on the right side, the original crashes
and you lose your unsaved changes. lean-vi says "Too much macro text" and stores
no new mapping or abbreviation. In the terminal tests the original accepted 104
characters on the right of `:map` and crashed with 105.

**Scrolling and paging with large counts.**

If you type `2147483647` before Ctrl-D, Ctrl-U, Ctrl-E or Ctrl-Y in a file of
100 lines, the original can crash. It can also crash with `100000000` before
Ctrl-F or Ctrl-B. This depends on the count and where the cursor is. If the
editor crashes, you lose your unsaved changes. lean-vi scrolls as far as it can
or beeps and stays on the current line.

### Terminal tests on 17 December 2026

On one Ubuntu 24.04 machine, lean-vi 1.0.4 and the C editor with the same
changes each saved the text and exited normally in all 19 cases. The original
saved it in 8 and crashed before saving in 11.

* Four crashes involved missing patterns. After a search, `:s\/X/` worked.
* With automatic indentation and a shift width of zero, the original crashed
  on Ctrl-D and in the test with Ctrl-T followed by Ctrl-D.
  We also tested Ctrl-T alone. It crashed the original too.
* It crashed with 105 or 120 characters on the right of `:map` and 120 on the
  right of `:ab`. It saved with 104 on the right of `:map`, 120 on the left
  of `:map` and 250 on the left of `:unmap`.
* With a count of 2147483647 it crashed on Ctrl-D and Ctrl-U but saved on
  Ctrl-F and Ctrl-B. With 1000000 it saved on both Ctrl-D and Ctrl-U.

A separate test tried 7 counts for each of 38 keys in a file of 100 lines.
Neither lean-vi nor the changed C editor quit or hung in any of the 266 trials
per editor. This test did not compare the resulting text or screen.

### Recorded cases on 17 December 2026

The first run used the original results, including changes through 1.0.3
where lean-vi differs on purpose.

| Set | Matched | Differed |
|---|---:|---:|
| Recorded | 44,590 of 44,679 | 89 |
| Second | 2,351 of 2,357 | 6 |

Of the 95 differences, 63 showed deliberate changes in 1.0.4. In 33 cases,
only the version line changed. The changed C editor supplied new expected
results for these 63 cases (D-080). lean-vi matched all 63.

In the first set, 29 showed the new version
line, 21 used a missing pattern and 7 had long mappings or abbreviations.
In the second set, 4 showed the version line and 2 had a long mapping or
abbreviation.

Five block device cases failed because the small test disk they need was
still detached after a server restart. It was attached during the first run.
With the disk attached, all five matched the original expected results.

**The other 27 cases cannot pass as recorded.** They wait for the editor to
exit where the original crashed. Versions 1.0.0 through 1.0.3 of lean-vi
also crashed in these four situations. The recorded cases with those crashes
passed on 1.0.3. In 1.0.4 the editor keeps running.

We ran each case again on lean-vi and the changed C editor. We left insert
mode if needed, saved under another name and quit. Both editors saved the
text and exited normally in all 27 cases. They agreed on everything the
harness compares (screen, files, output, exit status and terminal state).

* Mappings and abbreviations (1)
  - `RV12.L.LX011.RHS-105-TTY`
* Missing pattern (5)
  - `MISC.FAULT.NULLRE.EXTTY`
  - `MISC.FAULT.NULLRE.OPEN`
  - `MISC.FAULT.NULLRE.VI`
  - `MISC.FAULT.NULLRE.VI.AMP`
  - `MISC.FAULT.NULLRE.VI.EDITED`
* Scrolling and paging (20)
  - `FIX19.LONG.CB.N`
  - `FIX19.LONG.CD.MAX`
  - `FIX19.LONG.CE.2147483626`
  - `FIX19.LONG.CE.MAX`
  - `FIX19.LONG.CF.N`
  - `FIX19.LONG.CU.MAX`
  - `FIX19.LONG.CY.2147483638`
  - `FIX19.LONG.CY.MAX`
  - `FIX19.LONG.MIDCE.MAX`
  - `FIX19.LONG.MIDCY.MAX`
  - `FIX19.LVMIN.LONG.CE.MAX`
  - `FIX19.LVMIN.LONG.MIDCY.MAX`
  - `FIX19.V.CD.MAX`
  - `FIX19.V.CF.N`
  - `FIX19.V.CU.MAX`
  - `FIX19.VT100.LONG.CE.MAX`
  - `FIX19.VT100.LONG.MIDCY.MAX`
  - `GENREG.CNT.V.CTRLD.MAX`
  - `GENREG.CNT.V.CTRLF.W1`
  - `GENREG.CNT.V.CTRLU.MAX`
* Zero shift width (1)
  - `MISC.SW.CTRLD.ZERO`

### 427 more comparisons on 17 December 2026

On the same machine with the same builds, we compared lean-vi, the changed
C editor and the unchanged original. We compared the screen, files, output,
exit status and terminal state.

| Tests | Inputs | Original crashed |
|---:|---|---:|
| 330 | Counts from 2 to 4,294,967,290 before Ctrl-D, Ctrl-U, Ctrl-E, Ctrl-Y, Ctrl-F and Ctrl-B in files of 5 and 100 lines | 25 |
| 55 | `:map`, `:map!`, `:ab`, `:unmap` and `:unab` with texts of 1 to 300 characters | 12 |
| 42 | Ctrl-D and Ctrl-T with shift widths of 0, 3 and 8 | 10 |

Four tests used `:map!` or `:ab` with `q` on the left and 99 or 104 characters
on the right. None finished in any editor on the first run because the mapping
changed the typed `:q!`, but all three editors finished and agreed when we
repeated the four tests with `ZZ` instead.

lean-vi agreed with the changed C editor in all 427 tests. The original
crashed in 47. In the other 380, all three editors agreed.

### Earlier tests repeated on 1.0.4 on 17 December 2026

* In all 660 paging tests with counts, 1.0.4 and 1.0.3 gave the same file,
  beeps and cursor line. Version 1.0.4 damaged no files. The original damaged
  76, as before.
* In 4,000 random paging trials, 1.0.4 and 1.0.3 wrote no file in 23 trials
  each. In the 3,977 trials where they wrote a file, the file, beeps and
  cursor line matched. Neither version damaged a file. The original damaged
  files in 8 trials.
* On the Linux release, all 36 sessions in `SRC/packaging/macos/sessions.py`
  matched the recordings.

We did not repeat the recovery tests. Both recovery helpers are identical
byte for byte to those in 1.0.3. We also did not repeat the terminal closure
tests, the 24 boundary cases from 1.0.1 or the other tests from 1.0.0 and
1.0.1 already listed as not run again.

## The changes of 1.0.3: what was measured

**Four of the ten deliberate differences date from 1.0.3.** They concern recovery, paging
in visual mode, the version line and a move from line 0. The version line and the move were
changed last. Except where a date of 17 December is given, the measurements below are from the
build before that (`bin/ex` SHA-256
`024c5c2a4ab9db216777fe6d38bc103c224b48cee77cde8fa782c28803b4b14a`, the same two helpers).
Only `exrecover` changed for recovery and only `ex` for paging. The hash of `expreserve`
is the same as in 1.0.2. The recovery, paging and terminal closure tests ran on
15 December 2026.

### Lines reported lost in a complete copy

*Recovery, read in the code.* The function `scrapbad` in the original's `exrecover.c` and in
`SRC/LEAN/CODE/Vi/Exrecover.lean` searches backwards for the last zero byte in the copy. It uses
that position to decide which lines to report as lost. A block holds 2,048 bytes. The storage
number of a line gives its block and the position where it starts in that block. Lines start
only at even positions from 0 to 1,022.

* The original divides the file size in bytes by 1,024 and keeps only the low 15 bits of the
  result for the first block to search. At a scratch file size of 33,554,432 bytes (32 MiB)
  the block number goes back to zero. The search can then miss most or all of the text.
  Version 1.0.3 caps the starting block number at 32,767. The check added in 1.0.1 applies
  to a different quantity, the storage number used to write a line or a block of the line table.
* The last zero byte in a block can be at any position from 0 to 2,047. The original combines
  the block number and position with a bitwise "or", `(block << 10) | position`. In a block
  with an odd number this loses bit 10 of the position. A position of 1,024 or more then
  reads as 1,024 less. This can make the program report lines in that block as lost. In this
  case 1.0.3 accepts every line start in the block, since all come before the zero byte.

*Tests on complete copies.* After a change or a series of changes, the tests saved a copy with
`:preserve` and recovered it with `ex -r`. They compared the text recovered with the text the
editor held. The numbers in the first table count files that were not fully recovered.

| files | original | 1.0.2 | 1.0.3 |
|---|---|---|---|
| 88 small files, third line of 100 to 100,000 bytes | 32 | 26 | 0 |
| 400 random files, lines of up to 30,000 bytes | 127 | 30 | 0 |
| of those 400, the 204 with every line shorter than 1,000 bytes | 0 | 0 | 0 |
| 1,000 more random files, lines of up to 20,000 bytes | not run | not run | 0 |
| 600 random files, lines of at most 1,020 bytes | not run | 0 | not run |
| 600 random files, lines of up to 2,600 bytes | not run | 47 | not run |

In the 88 small files, two short lines came before the long one and 0, 1, 2 or 30 after it.
Line 1 was changed.
The 400 random files had 3 to 1,500 lines and 1 to 30 random changes each. The next 1,000
files were generated with different random seeds.

In the 47 files that 1.0.2 did not fully recover in the last row, the longest line was always
at least 1,097 bytes. In one file it was exactly 1,097 bytes. One of the 88 small files has three
lines, the third of 4,000 bytes. After a change to line 1, the original and 1.0.2 reported line 1
as lost and gave back an empty line in its place.

The same two repairs were also made independently in the original C code (see "How the random test
found the gap" below). On 1,000 random files with lines of up to 3,900 bytes, the original did not
fully recover 75; the changed original and 1.0.3 recovered all.

The next tests used lines of 80 bytes. One line was changed except in the last row.
The sizes in MB are examples of input files. A scratch file can grow as the editor stores
successive changes to the same lines.

| file | original | 1.0.2 | 1.0.3 |
|---|---|---|---|
| 204,540 lines (scratch file of 33,552,384 bytes) | complete | complete | complete |
| 204,560 lines (scratch file of 33,556,480 bytes) | no line | no line | complete |
| 212,500 lines (17 MB) | 196,219 lines lost | 196,219 lines lost | complete |
| 250,000 lines (20 MB) | 156,842 lines lost | 156,842 lines lost | complete |
| 312,500 lines (25 MB) | 91,214 lines lost | 91,214 lines lost | complete |
| 20,000 lines, each changed 14 times | no line | no line | complete |

With a hangup in place of `:preserve` on the 20 MB file, the original and 1.0.2 again lost
156,842 lines and 1.0.3 recovered the whole text. In the largest test, 1.0.3 recovered all
400,000 lines of 80 bytes after a change to one line. The scratch file was 65.6 MB.

In another test the second of three lines had 30,000,000 bytes. The original recovered 0 bytes.
Version 1.0.2 lost lines 1 and 3. Version 1.0.3 recovered the whole text. The original's
recovery program has a separate fault when it reads a line of 4,096 bytes or more. It writes
past the space for the line (read in the code, [`helpers-port.md`](notes/helpers-port.md), UB-4).

*Copies cut short.* The cuts came after the list of lines. With a scratch file below 33,554,432
bytes, 1.0.3 gave the same result as the original. Above that size, 1.0.3 gave back the lines
before the cut and the original gave back nothing. If the cut falls inside a block, all three
versions can stop up to a few dozen lines before it with an error and "[Incomplete last line]".

### A page move can change the text saved by `:w`

*Read in the code.* In visual mode, Ctrl-F with a count can take the editor exactly to the
last line and Ctrl-B with a count to the first. The original changes the line number first.
The routine that redraws the screen (`vzop`) then beeps and returns without loading that line.
The next `:w` can overwrite that line with the text of the line you came from. In this state
a hangup can make 1.0.2 store the wrong text and make a copy even if the user made no edit.
The original makes no copy in that case.

Ctrl-B can also do this without a count, even with short lines. When the cursor is on the
second line of the window, the window can move back while the cursor stays on the same line.
The original then moves up one line and tries again. By the time it finds that no line
remains above the window and beeps, it has already changed the line number.

Version 1.0.3 checks before moving. For the counted moves above it beeps and keeps the
current line. It also checks before each retry of Ctrl-B and stays on the current line if
there is no line above the window. Open mode is unchanged. See `vmPageFwd`, `vmPageBack`,
`vmPageBackLoop` and `vzop` in `SRC/LEAN/CODE/Vi/ExVmain.lean`.

*Two recorded cases without a count.* In a file of 100 short lines, `22z<Enter>` put line
22 at the top of the window and `j` moved the cursor to line 23. After Ctrl-B, `x` and
`:wq`, the original wrote line 23's text minus its first letter over line 22. Starting
with `3z<Enter>` instead, it wrote line 4's text minus its first letter over line 3.
In both cases 1.0.3 deleted the letter on the intended line, left the preceding line
intact and gave one fewer beep.

*The first 660 tests.* The terminal was a 24-line vt100. Files had 22 to 91 lines. Each test
used Ctrl-F or Ctrl-B with a count of 2 to 4, then `:w`. Some tests included an edit first.
Twenty used open mode. The original and 1.0.2 agreed in all 660 tests. Both wrote a damaged
file in 76.

Version 1.0.3 wrote no damaged file. It differed from the original in just those 76 cases. It
beeped once and the cursor stayed on the same line. In the other 584 the file, cursor line and
number of beeps matched the original.
The results were the same on the build before the Ctrl-B retry check, on the build before the last
change and on the final build.

*How the random test found the gap.* Another AI model (Codex) made the same repairs
independently in the original C code. It worked from a description of the intended behaviour
without seeing the Lean code. The C version checked each retry of Ctrl-B. That check was
missing in Lean. A random paging test exposed the fault with Ctrl-B without a count.
The editor was rebuilt with the check.

*Random paging test.* Each of 4,000 trials used a file of 1 to 60 lines. Some lines were
up to 999 bytes long. The five terminal sizes ranged from 8×20 to 24×80. Each trial used
one to four commands, with or without counts, chosen from Ctrl-F, Ctrl-B, Ctrl-D, Ctrl-U,
Ctrl-E, Ctrl-Y, the `z` commands, `G`, `j`, `k`, `H`, `L`, `M`, `]]` and `[[`.
There was no edit. The test asked the editor to write a separate file with `:w! w` and
compared it with the input.

| Editor | Trials | Wrote a file different from the input |
|---|---|---|
| Original | 4,000 | 5 |
| Original with the independent C changes | 4,000 | 0 |
| Final build of 1.0.3 | 4,000 | 0 |

The original wrote no file in 65 trials. In 34 of them it crashed (signal 11; why was not
examined). In the other 31 it was still running, but the test's `:w! w` did not write the file. The
changed original did the same in these 65 trials. Version 1.0.3 did not crash in any of them; it
wrote a correct file in 40 and, like the original, none in 25.

In the 3,935 trials in which both 1.0.3 and the changed original wrote a file, the two files always
matched. The number of beeps and the cursor line agreed in 3,924 of them. In one, after `30` Ctrl-D
and `2` Ctrl-F with many long lines, they differed (1.0.2 differs there too), and in ten the cursor
line of the changed original could not be read afterwards. In all 11 the original uses
entries past the end of its table of screen lines: a build of it that reports this showed, for
example, entry 28 of a table of 26. lean-vi uses zero for entries that do not exist (read in the code). The
comparison makes no claim about the screen or the cursor in such a case.

### Closing the terminal

If the terminal read fails first, a hangup signal can interrupt the editor as it stores the
line (read in the code). The section on 1.0.2 below describes this gap. It remains in 1.0.3.
The tests closed the terminal 600 times. All 300 runs in which the editor had handled the keys
kept the change. Closing the terminal immediately after sending the keys lost all or part of the
change in 23 of 300 runs (39 of 300 on the build before the last change; the number may depend on
the moment at which the terminal closes). The editor may not have read all the keys yet. Neither
test reproduced the gap.

### Recorded cases and earlier tests

On 17 December 2026 the final build of 1.0.3 passed 44,667 of 44,679 recorded cases and
all 2,357 cases of the second set. Three groups of cases were compared with a changed original:

* the 75 cases affected by the hangup change (D-076; 69 in the first set, six in the second),
  with the original C program that has the same change;
* the seven cases that recorded the paging fault, with the original C program that has the
  independent paging fix (D-077): `V13.CF.COUNT_TO_DOL_STALE`, `V13.CF.COUNT_TO_DOL_MACRO`,
  `V13.CB.ONE_EDGE`, `VIO.CF.DEFECT_LAST_LINE`, `VIO.CB.DEFECT_LINE1`, `Z02.CB.SECOND_LINE.TOP22`
  and `Z02.CB.SECOND_LINE.TOP3`. Each was recorded twice with the changed original (`ex` SHA-256
  `0a93fd96726a16d9910589789a79474a618bf09c6d79857b0fd454e3b0086319`), and the two recordings
  agreed. Version 1.0.2 fails all seven, and 1.0.3 differs on purpose from what the unchanged
  original does in them;
* the 37 cases that show the version line (29 in the first set, four in the second) or the crash on
  a move from line 0 (four), with the original C program that also has these two changes (D-078;
  `ex` SHA-256 `4fba3b659d702d0d714ac7b8c43799a3e62878cf900d55991564b4d171c5daa2`).
  Each was recorded twice, and the two recordings agreed. No recorded case uses `--version`.

The other 12 cases were all in the first set.

* Six needed a block device and could not run on the test machine.
* Three failed there with the original too. Two needed the terminal description `tty33`.
  One depended on the order in which the system listed a directory.
* Three ran out of time on the busy machine (`Q32.SUB022.TERSE_LOOP`, `Q32.SUB022.GROWN_LBSIZE`,
  `Q32.SUB022.OFFER_4097_ACCEPTED`). Each passed all five times when repeated with few other
  programs running, as did the original.

*The move from line 0.* On 17 December 2026 the commands `0,$m0`, `0,.m$` and `0,$m1` were given to
both editors after unsaved changes, with the last line current. The original died from SIGSEGV each
time and the changes were lost. lean-vi gave "Nonzero address required on this command", and `w`
then wrote the changes.

*Earlier builds.* On 15 December 2026 the build before the final one passed 44,663 of the 44,679
cases and all 2,357. Of the other 16, nine were the six and three named above, and seven did not
finish in time or were looked at too early on the busy machine, and then passed all five times. The
last change to the editor's code before that build moved the calculations for storing a line and for
the table steps of Delete and Undo into functions of their own, so that they could be proved
([`PROOFS.md`](PROOFS.md)). It was not meant to change what the editor does. The build before it
(`bin/ex` SHA-256 `3994750edad181d432327cb97bb4f8db564170034a11a25b640cdf778afd1256`, the same two
helpers) passed 44,660 of the 44,679 cases and all 2,357. The tests in this section, the recovery,
paging and terminal closure tests of 1.0.3 above and the 24 boundary cases were then run again on
the build of 15 December. On the final build the recorded cases and the 36 sessions of
`SRC/packaging/macos/sessions.py` were run, with the expected result in all 36. Reading a file of 28
MB, changing 300,000 lines, and 300 pairs of delete and undo took no more than about 1 percent
longer than on the build before.

The recovery fix changed no recorded result. Version 1.0.3 passed all 13 cases in which
the original reports lost lines or a read fails.

The 24 boundary cases of 1.0.1 (see "The change of 1.0.1" below) were run again on 1.0.3. The
output, the exit status and the files written by the editor were the same as on 1.0.1 in all of them.
Six of the cases also try `ex -r`. In three, 1.0.3 gave back the whole text the editor held, where
1.0.1 did not: the case with lines of 30,000,000 and 3,000,000 bytes and 1,200 short ones, and the two
files of three lines. In the other three no copy exists, because `:preserve` or the hangup could not
place a block of the table of lines, as on 1.0.1.

The benchmark was last run on 1.0.1. The generated command sequences, the mutation measure and
the trial on a freshly installed system were last run on 1.0.0. The separate scenarios for the
change of 1.0.2 were not run again on 1.0.3.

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

*How it was tested.* The initial recordings hold what the original does, so they cannot confirm the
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
  nothing. Why the original gives back nothing was not examined in those runs. With a full
  scratch file the changed original, which does not have the check of 1.0.1, stores over other data.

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

*The fault with `^F` and `^B`* (README, "Deliberate differences from the original") was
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
belong to 1.0.0. These boundary cases were not run again on 1.0.2, which does not change this code;
on 1.0.3 they were (above).
A review on 11 December 2026 found the fault, by asking whether storage numbers stay in the range
that the proved facts about them assume.
