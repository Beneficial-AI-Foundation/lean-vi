# lean-vi

lean-vi is the classic `vi` and `ex` text editor for the terminal, written again in Lean 4. It
follows the Heirloom ex/vi editor (the descendant of the original Berkeley vi) function by
function and aims to behave exactly like it: the same commands, the same screen, the same
files. That it does is tested, not proved, and where the original itself misbehaves, lean-vi
does not always do the same (see "What is only tested"). It differs on purpose in twenty-seven places.
Most are situations where the original crashes.
One change dates from 1.0.1, one from 1.0.2, four each from 1.0.3 and 1.0.4, sixteen from 1.0.6 and one from 1.0.7.
See "Deliberate differences from the original" below.

* Since version 1.0.1, lean-vi stops with "Tmp file too large" when a long line would make
  the scratch file overflow. This file holds your text while you edit. The original can
  write over other data in it without a message.
* Since version 1.0.2, when the connection to your terminal is lost while `vi` waits for a command
  or for text you are typing, it first stores the line you are changing, if it can, so that the
  recovery copy has it. The original's copy has that line only as it was last stored, or is not made
  at all.
* Since version 1.0.3, recovery (`vi -r`, `ex -r`) gives back lines that the original reports as
  lost although the recovery copy contains them. One line of about 1,100 bytes or more in the file
  can be enough for that, and so can a file of about 17 MB.
* Since version 1.0.3, paging with Ctrl-F or Ctrl-B near the end or the start of the file no longer
  makes `vi` write one line over another. In the original this can happen with a count (`2` Ctrl-F)
  and with Ctrl-B alone.
* Since version 1.0.3, `:version` prints the original's version line followed by lean-vi's release,
  as in `Version 4.1.3 (gritter) 11/14/16 (lean-vi 1.0.7)`. The original refuses `--version`
  as an illegal option. In lean-vi, `ex --version` prints the same line as `:version`.
* Since version 1.0.3, a move from line 0 through the current line gives an error and leaves
  the text unchanged. The original can crash here and lose your unsaved changes.
* If you use `\/` or `\?` as a pattern before your first search, or `\&` before
  your first substitution, the original crashes and you lose your unsaved changes.
  Since 1.0.4, lean-vi reports which pattern is missing.
* If you enter `:set ai sw=0` and press Ctrl-D or Ctrl-T while inserting text at
  the end of an automatic indent, the original crashes and you lose your unsaved
  changes. Since 1.0.4, lean-vi leaves the indent alone for both Ctrl-D and
  Ctrl-T.
* If you give `:map` or `:ab` too much text on the right side, the original
  crashes and you lose your unsaved changes. Since 1.0.4, lean-vi says "Too much
  macro text" and stores no new mapping or abbreviation.
* If you type `2147483647` before Ctrl-D, Ctrl-U, Ctrl-E or Ctrl-Y in a file of
  100 lines, the original can crash. It can also crash with `100000000` before
  Ctrl-F or Ctrl-B. This depends on the count and where the cursor is. If the
  editor crashes, you lose your unsaved changes. Since 1.0.4, lean-vi scrolls as
  far as it can or beeps and stays on the current line.
* Since 1.0.6, if input is a terminal and you give neither `-s` nor `-`, the editor
  warns once at start-up for each helper it cannot run in `/opt/lean-vi/libexec`.
* Since 1.0.6, lean-vi gives an error or carries on in twelve more situations
  where the original crashes. See "Twelve more situations where the original
  crashes" below.
* Since 1.0.6, if an error stops the reading of a file before its end, lean-vi refuses
  to write over that file, even with `:w!`.
* Since 1.0.6, lean-vi no longer adds bytes left over from earlier text in two places
  where the original can: when it joins two pieces of text, and when a delete or change
  across lines ends beyond the end of a line. See "No text left over from earlier lines"
  below.
* Since 1.0.7, `vi -r` and `ex -r` show question marks in place of a date that the system cannot
  convert, which only a damaged or deliberately changed recovery copy holds. The original's recovery program crashes
  there. See "Since 1.0.7: a damaged date in a recovery copy" below.

It is one program installed under five names (`ex`, `vi`, `view`, `edit`, `vedit`) and two
helpers that recover your text after a crash (`exrecover`, `expreserve`).

It builds for Linux x86-64 and for macOS 14 or later on Apple silicon. Everything below about
tests and hashes is about the Linux executables, unless it says macOS; see
[Platforms](#platforms).

## What is proved

**Lean checks 43 statements. All are about some of lean-vi's internal routines (pieces of the
program) that the editor or its recovery programs run; none covers a whole editing command.** They
include the arithmetic the editor uses to find each line's text in its scratch file.
[`specs.csv`](specs.csv) gives each in plain words, `SRC/LEAN/SPEC/Challenge/` repeats them as the
claims a certificate is about (the proofs are in `SRC/LEAN/PROOF/`), and the files under
`SRC/LEAN/SPEC/ViSpec/SPECS_FOR_HUMANS/` give the exact statements. All are about computations
that use no files, no terminal and no operating system.

New in 1.0.3, in the editor itself and not only in the statements:

* *Storing a line.* The routine that gives the editor a place to write a line's text takes only a
  storage number that has passed the check added in 1.0.1 (it is below 33,554,432); Lean does not
  accept the program otherwise. Proved as well: as the editor works out the places, no accepted line
  or block of its table of lines overlaps an earlier accepted one.
* *Delete and Undo.* The steps with which these commands change the editor's table of lines are
  functions of their own now. Proved: the steps of Delete remove exactly the chosen lines, and the
  steps of Undo, right after them, give back exactly the table from before (as it is once the lines
  saved for an earlier Undo are cleared). The statements name the conditions; the commands as a
  whole are not proved.

New in 1.0.7: for fifteen of lean-vi's fixes of bugs of the original, the decision the fix makes
is now a routine of its own (in `SRC/LEAN/CODE/Vi/Core/Fixes.lean` and, for joining text,
`SRC/LEAN/CODE/Vi/Core/Bytes.lean`), which the editor calls, and one statement is about each (the
group "Fixes of inherited bugs" below).

Thirteen of the 43 statements also use definitions written only for the proofs. Three use rules for
putting a line's storage number together or finding its place in the file. One uses the rule for the
place in the file and a model of a sequence of lines and table blocks to be stored. Three describe
the editor's table of lines as a simplified list of numbers. Of the fifteen statements of 1.0.7, two
use a model of a command, three compare with the routine as lean-vi ran it before the fix (a copy of
the original's), and one uses the list of bytes the recovery program reads for a line. The editor and its recovery programs do not run
these definitions.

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

**Correctness (42)**

* *Line list editing (5) and Marks (2).* Two statements are about the steps with which Delete and
  Undo change the editor's table of lines (its list of where each line's text is kept), for one or
  more consecutive lines, with saving for Undo on and an entry for every line. Delete's steps remove
  exactly the chosen lines, keep the others in order, put the entries of the removed lines behind
  them and lower the last line number by the number removed; all other entries stay. Undo's steps
  give back exactly the table and the last line number from before, if no line was added and the
  table and the remembered positions are unchanged; the first removed line becomes the current line.
  "Before" is the table after an earlier Undo save was cleared. Two statements say where each entry
  goes when the editor's routines swap two runs or open a place. Opening a place, writing a number
  there and copying the later entries back restores the table's size and the entries before the
  chosen end position. The last two say where a search for a mark (a bookmark) finds it, or when it
  finds nothing, after a run is set aside, two runs are exchanged or a line is inserted.
* *Text buffers (2):* two routines, not the editing commands that use them: storing a text into
  the memory holding the line being edited, and cutting a piece out of a line's bytes, give
  exactly the bytes their descriptions name.
* *Recovery file (8):* from the information block that the editor builds at the start of its scratch
  file, the time, the user's ID number, the number of lines, the file's name and the list of block
  numbers read back as they were put in, each within the range its description names (for example, a
  user's ID from 0 to 4,294,967,295, and a name shorter than 256 bytes, read up to its first byte of
  value zero). Two more: a run of entries of the editor's table of lines, laid out as bytes for the
  scratch file, reads back entry by entry with the routine the recovery program uses; and finding
  the end marker (a byte of value zero) behind a line's text. Not proved: the writing of the file,
  and that recovering your text with `ex -r` works.
* *Temp file addresses (5):* a storage number (where a line's text is kept) below 33,554,432, taken
  apart and put together again by a rule written for the proofs, comes back the same; the flag the
  `:g` command sets on lines does not change where a line's text is found; at even storage numbers
  below 33,554,432 and for lines shorter than 2,147,483,646 bytes, a line or a new block of the
  table of lines stored after a line starts after that line's text (for a block, the number one
  block further on must be below the limit too); a long line continues at the start of the next
  block, if that block's number is below 32,768; and from any even starting number, however many
  lines and table blocks are placed one after another, each accepted one starts after the end of
  every earlier accepted one (accepted: its storage number and block numbers pass the editor's
  checks). From the editor's own starting number these places leave free the first 8,192 bytes of
  the file. This is about the calculation; the writing itself is not proved.
* *Line table storage (4):* the editor's compact table of lines (its list of where each line's
  text is kept) holds numbers from 0 to 4,294,967,295, and the routines the descriptions name
  give the same results as the same steps on the simplified list (adding at the end: only for
  tables built by the table's own routines, and a larger number added is moved into that
  range). This shows only that the two agree, not that either is right. Storing a number in
  four bytes of memory and reading them back gives the number, moved into that range, when
  the bytes lie inside the memory.
* *Fast routines (1):* for three jobs, a routine written to run faster gives the same result as
  the simple definition, for every input. This does not show that either is right.
* *Fixes of inherited bugs (15, new in 1.0.7):* each is about the routine that holds one of
  lean-vi's fixes of bugs of the original (all but one were first copied and fixed later): what
  the routine guarantees and, for several, that it gives the original's result where the bug
  does not show. They cover the
  check before a line is stored in the scratch file (it refuses exactly the storage numbers from
  33,554,432 on), the line stored at a hangup, the recovery program's reading of a long line and
  its search for the end of the text, the line marked after a move, the shift-width steps, the
  check of `:map` and `:ab` entries, scroll counts, joining two pieces of text, the rest of the
  last line in a change across lines, collecting a register for `@`, the keys read ahead for a
  mapping, and the decision to keep the window after a command. Two are about a model of a
  command whose decisions are made by the editor's own routines: paging with Ctrl-F and Ctrl-B in
  visual mode keeps the text of the current line in the editor's working copy (with the
  original's checks it can end with another line's text there), and a write other than an append
  is refused exactly when it would replace a file of which the buffer holds only part. Not
  proved: that the editor calls these routines with the right values and that the models follow
  the commands (both checked by reading the program). No statement covers the 1.0.4 fix for
  patterns used before the first search, the paging part of the 1.0.4 fix for large counts,
  nine of the twelve crash fixes of 1.0.6 (each a check of one condition, which the tests
  cover), and the 1.0.7 fixes of dates in recovery copies and of the memory check at start-up.

**Security (0) and Privacy (0):** nothing is proved.

What is not proved:

* Tested, not proved: that lean-vi behaves like the original editor (see "What is only
  tested").
* Not proved, only read in the code: which routines the commands call and which positions and other
  arguments they use. Nothing shows that the conditions always hold. Also left out are clearing an
  earlier Undo save, changes while saving for Undo is off, Undo after lines were added or moved, and
  Undo's final check of the current line. So it is not proved that Delete, Undo, Move or a jump to a
  mark works as a whole.
* Not proved: the actual writes to the scratch file. A line that is refused partway can already have
  been copied in part, and a block number refused for the table of lines can already be recorded and
  be used later, as in the original.
* Open: anything about files on disk, the terminal or the operating system; for example, that
  saving a file and reading it again gives back the text.
* Open: that the editor never hangs or never asks for more memory than there is. The editor can
  crash. Where the original, as measured, dies from a signal at a fixed point, lean-vi ends
  itself with the same signal. There are eighteen exceptions. See "Deliberate differences
  from the original" below. Two crashes of the original that ordinary keys can reach are still
  copied; see "Crashes of the original that lean-vi still copies" below.

The category READMEs in `SRC/LEAN/SPEC/ViSpec/SPECS_FOR_HUMANS/` say what is proved and what
is open. The Correctness README also lists what the proofs trust and leave out, including the
C adapter to the operating system. [`docs/PROOFS.md`](docs/PROOFS.md) gives the proofs in detail.

An AI system wrote the statements and their descriptions. AI reviewers checked each description
against its statement. On 14 December 2026 a second person reviewed all of the then 32 in the
wording before the last revision that day and proposed the changes that brought the count to 27
([`docs/notes/spec-review-decisions.md`](docs/notes/spec-review-decisions.md)).
Nine statements were written on 15 December 2026: the six on line list editing and marks, which
replace older ones, and the three on storing a line, Delete and Undo. One of the six is no longer
on the list. On 16 December another statement was taken off the list too, and the descriptions were
written again in shorter sentences; then the second person reviewed the other eight of the nine and
proposed new wording for four of them, which was applied
([`docs/notes/spec-review-2-decisions.md`](docs/notes/spec-review-2-decisions.md)). No statement
changed that day.
The fifteen statements of 1.0.7 were written on 19 December 2026. AI reviewers checked their
descriptions against the statements, for claims that say too much and for claims that say too
little; a second person has not reviewed them yet.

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

What 1.0.2 stores (read in the code: the routine for a hangup in `SRC/LEAN/CODE/Vi/ExSubr.lean`):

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

### Since 1.0.3: the version

**`:version` and `ex --version` show which release you are running.** The original's line
is followed by lean-vi's release, as in `Version 4.1.3 (gritter) 11/14/16 (lean-vi 1.0.7)`.
The original refuses `--version` as an illegal option and exits with status 1.
lean-vi prints the line and exits with status 0.

### Since 1.0.3: moving from line 0

**A move such as `0,.m$` can cost you all your unsaved changes in the original.**
The range starts at line 0 and ends at the current line. Before checking the range, the
original tries to mark the line before it. It can read before the start of the line table
and die from SIGSEGV. This can also happen with `0,$m0` or `0,$m1` when you are on the last line.

Earlier versions of lean-vi raised the same signal. Since 1.0.3, lean-vi skips that mark.
With text in the buffer it gives the usual message "Nonzero address required on this command".
Your text stays as it was and you can still write it with `w`.

### Since 1.0.4: reusing a pattern

If you use `\/` or `\?` as a pattern before your first search, or `\&` before
your first substitution, the original crashes and you lose your unsaved changes.
Earlier versions of lean-vi did the same. Since 1.0.4, lean-vi reports which
pattern is missing. For `\/` and `\?` it says "No previous scanning regular
expression" ("No previous scan re" in terse mode). For `\&` it says "No previous
substitute regular expression" ("No previous substitute re" in terse mode).

### Since 1.0.4: a shift width of zero

If you enter `:set ai sw=0` and press Ctrl-D or Ctrl-T while inserting text at
the end of an automatic indent, the original crashes and you lose your unsaved
changes. Earlier versions of lean-vi did the same. Since 1.0.4, lean-vi leaves
the indent alone for both Ctrl-D and Ctrl-T.

### Since 1.0.4: long mappings and abbreviations

If you give `:map` or `:ab` too much text on the right side, the original
crashes and you lose your unsaved changes. Earlier versions of lean-vi did the
same. Since 1.0.4, lean-vi says "Too much macro text" and stores no new mapping
or abbreviation. In the terminal tests the original accepted 104 characters on
the right of `:map` and crashed with 105. The original also crashes in the
recorded case `V29.LIMEX011.LHS_217`, with 217 characters on the left of `:map`.
Since 1.0.4, lean-vi gives the same error as for a long right side.

### Since 1.0.4: scrolling and paging with large counts

If you type `2147483647` before Ctrl-D, Ctrl-U, Ctrl-E or Ctrl-Y in a file of
100 lines, the original can crash. It can also crash with `100000000` before
Ctrl-F or Ctrl-B. This depends on the count and where the cursor is. If the
editor crashes, you lose your unsaved changes. Earlier versions of lean-vi could
also crash. Since 1.0.4, lean-vi scrolls as far as it can or beeps and stays on
the current line.

### Since 1.0.6: a warning about missing helpers

When input is a terminal and you give neither `-s` nor `-`, the editor checks both
helpers at start-up. It writes one warning to standard error for each helper it
cannot run at its compiled-in path, then continues.

```
ex: warning: cannot run /opt/lean-vi/libexec/expreserve: :preserve and the copy at a hangup will not work
ex: warning: cannot run /opt/lean-vi/libexec/exrecover: recovery (-r, :recover) will not work
```

The original says nothing until preservation or recovery fails. The `vi` screen
covers the warning at once. On terminals with an alternate screen it appears
again when `vi` exits.

### Since 1.0.6: twelve more situations where the original crashes

When the original crashes, you lose your unsaved changes. In these recorded
cases, lean-vi now gives an error or carries on.

1. **Nothing to undo.** Right after start-up or after `:e!`, `u!` skips the
   original's check and uses outdated undo information. The original crashes
   in 21 recorded cases. In others it empties the buffer after `2d`, `:e!`, `u!`,
   marks unchanged text as modified after `3y`, `u!`, or shows negative line
   numbers after `:e! new.txt`, `u!`. lean-vi says "Nothing to undo" and
   changes nothing.
2. **A long register run with `@`.** The original checks the text of each
   line but misses the byte at the end of each line. Many empty lines can
   take it past its 2,048-byte buffer. The original crashes in 13 recorded
   cases. In `ex` it runs the commands before it aborts. In two other cases
   it ran them and stopped with an error. lean-vi counts one byte for each
   line ending. It refuses registers longer than 2,056 bytes without running
   them. In `ex` it says "Register too long to fit in memory". In `vi` it
   says "Macro too long - maybe recursive?", as the original does.
3. **Typing a long mapping.** `:map` accepts up to 216 keys on the left.
   Typing the first 26 makes the original abort (3 recorded cases).
   lean-vi handles the keys as it does for a shorter mapping.
4. **A shell command after a failed `:open` or `:visual`.** The next
   `!command` runs, then the original crashes (7 recorded cases).
   lean-vi runs the command and carries on.
5. **A second `:` command in `vi`.** Try `:1l`, then type `:` and another
   command at the prompt after the printed line. The original redraws
   from an outdated position. When that position lies before the start of
   the buffer, it crashes (10 recorded cases). lean-vi then redraws around
   the current line. In the other cases it draws what the original draws.
6. **A wildcard and a non-ASCII character in a file name.** In a UTF-8
   locale, try `:e x中?` or `:n é*`. The original crashes as it reads the
   expanded names (6 recorded cases). lean-vi uses the names.
7. **Reusing a pattern after it failed to compile.** With `&r`, `~` or
   `s` with the `r` flag, the original crashes (4 recorded cases).
   lean-vi says "No previous regular expression". The 1.0.4 change covers
   reuse before the first search or substitution.
8. **Reporting lines put.** In one recorded sequence, `Ctrl-\`, `pu`,
   `vi`, `"1p`, the original crashes as it reports the lines it put.
   lean-vi puts them and reports "3 more lines".
9. **Open mode on a hardcopy terminal.** On a terminal that cannot move
   the cursor, type `x` then `A` on a line wider than the terminal.
   The original crashes (7 recorded cases). lean-vi carries on.
10. **Using the buffer during start-up.** Commands in `EXINIT` or `.exrc`
    run before the file is read. Commands such as `y`, `g/x/p`, `visual`
    and `w file` make the original crash (15 recorded cases). `w! file`
    first empties the file. lean-vi says "Can't use the buffer during start-up".
    It creates or empties no file and reads the file to edit as usual.
11. **A buffer that has never held a line.** On a new or empty file,
    `,w file`, `y a`, `d b` or putting such a register can crash the original
    (5 recorded cases). In lean-vi, `,w file` writes one empty line, `d b`
    says "No lines in the buffer" and `y a` then `pu a` puts one empty line.
12. **A long argument to `ex -t` or `ex -r`.** For a tag or file name of
    256 bytes or more, the original prints "argument to -t too long" or
    "Filename too long" and crashes (8 recorded cases). lean-vi prints
    the same message and exits with status 125.

### Since 1.0.6: no `:w!` over an incomplete file

If a read at start-up or with `:e` stops early with an error such as
"Tmp file too large", the buffer holds only part of the file. The original
refuses `:w`, but `:w!` and `:wq!` replace the file with that part. The rest
is lost. In one test a file of 33,759,000 bytes became 33,509,389 bytes.

lean-vi refuses `:w`, `:w!`, `:wq`, `:wq!` and `:x` with "Buffer incomplete - write it to another file".
This also applies if you use another name for the same file, such as
`./edit.txt` for `edit.txt`. You can write to another file with `:w! other.txt`
or `:f other.txt` then `:w`. You can still append with `:w>>`. Once `:e` reads
the whole file, you can write over it again.

### Since 1.0.6: no text left over from earlier lines

In two places the original can take bytes that earlier, longer text left
in its buffers. lean-vi does not.

1. **Joining two pieces of text.** The original's routine that adds one
   piece of text to another ends the result in the wrong place. The bytes
   in between are left over from earlier text, and the end mark can land
   beyond the buffer, over other data. The routine is used when `p` puts
   lines that start or end in the middle of a line, and when `vi` adds keys
   to run while others still wait: for example from a mapping, an
   abbreviation, `@`, or a line break that `wrapmargin` makes as you type.
   With the lines `hello`, `world` and `xy`, the keys `lld/ld`, Enter, `j0p`
   leave `woryd` as the last line in the original and `wory` in lean-vi.
   Left-over bytes among keys run as if you had typed them. In one recorded
   case, typing with `:set wm=60 ai` put a stray `a` into a word. lean-vi
   joins only the two pieces (382 recorded cases).
2. **A delete or change across lines.** When `dw` or `cw` with a count runs
   over several lines and stops at the end of a line, such as an empty line
   or a line of blanks, the original can end the range one byte beyond the
   end of that line. It then joins the first line with bytes left over
   there from earlier text. For example, `3dw` at the start of the lines
   `abcdef`, a tab and a space, a space, and `xyz` leaves `cdef` in the
   original. lean-vi takes nothing from beyond the end of the line. In this
   example it deletes the first three lines (20 recorded cases).

### Since 1.0.7: a damaged date in a recovery copy

`vi -r` and `ex -r` list the recovery copies with their dates, and `ex -r file` shows the date of
the copy it recovers. When the system cannot convert such a date (its year is too large), the
original's recovery program crashes. Only a damaged or deliberately changed copy leads there. In
the two recorded cases, the saved file name in the copy has no end mark, and the listing copies it
on into the place where it keeps the date. Since 1.0.7, lean-vi shows question marks
(`??? ??? ?? ??:??:?? ????`, or the part of it the listing shows) in place of such a date and
carries on. The other helper, `expreserve`, still copies the same crash; see "Crashes of the
original that lean-vi still copies" below.

Also in 1.0.7: since 1.0.6 the editor reserves room for the first lines of the buffer at start-up
(item 11 of "Twelve more situations where the original crashes"). If not even that memory can be
had, 1.0.7 prints the original's message "Out of memory - too many lines in file" and exits with
status 125, where 1.0.6 went on without the room and could crash as the original does. This was
read in the code and not tested.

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
or more, lean-vi stops, since 1.0.1, with the original's message "Tmp file too large". Proved: the
test it uses is true for every storage number from 33,554,432 on and for none below
(`Vi.pastTempEnd_iff`). Since 1.0.3 Lean also makes sure that the editor cannot ask for a place to
write a line's text without a number that passed this test (through a type of its own in
`SRC/LEAN/CODE/Vi/Core/StorePlace.lean`), and each block that the editor adds to its table of lines
when it writes the table to the scratch file gets its block number from a number that passed it. Read
in the code, not proved: a line's text reaches the scratch file only through such a place
(`SRC/LEAN/CODE/Vi/ExTemp.lean`). Measured after the message:

* While a file is read, the lines up to and including the long one are kept, an empty line
  stands in place of the next, and the rest is not read. `:w` refuses to write over the file.
  Since 1.0.6, `:w!` refuses too. In versions 1.0.1 to 1.0.5, `:w!` replaced the file,
  losing every line after the long one.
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

## Crashes of the original that lean-vi still copies

Where the original, as measured, dies from a signal, lean-vi ends itself with the same signal,
except in the places described above. On 19 December 2026 we read every such place in the 1.0.6
code and checked it against the recorded cases. 1.0.7 fixes one of them (the date in a recovery
copy), and 28 places remain. Of these:

* two can be reached with ordinary keys. In open mode on an `xterm`-like terminal, `db` that
  deletes back onto the line above the window, for example `ex file`, `o` Enter, `G`, `db`; and
  `2147483647~` in visual mode on a line with at least two characters from the cursor on. Both
  end lean-vi with SIGSEGV, as they usually end the original; the original's result varies from
  run to run, so these cases are outside the recorded corpus and no test run watches them. Left
  for now because of priorities;
* one needs a damaged or deliberately changed scratch file handed to `expreserve`: the same
  date as above, in the mail `expreserve` sends;
* five cannot be reached (read in the code): two because of checks the original makes
  elsewhere, two since the fix of 1.0.6 for long register runs and one since the start-up fix
  of 1.0.7;
* for the other 20, no input that reaches them is known since 1.0.6. Most need a last line
  below line 0, which the recorded cases reached only through `u!` with nothing to undo,
  refused since 1.0.6. This is not proved.

The list, with the place in the code and the evidence for each, is in the evidence repository
(`docs/notes/crashes-still-copied.md`, decision D-085).

## What is only tested

**That lean-vi behaves like the original editor is tested, not proved.** A separate evidence
repository (not shared yet) compares the two on recorded cases: what the original shows on the
screen, its output, the files it writes, its exit status and the state it leaves the terminal
in.

* On 19 December 2026, with the test disk attached, lean-vi 1.0.7 passed
  44,611 of 44,679 recorded cases and all 2,357 in the second set. For
  the date fix of 1.0.7, the C editor with the same change gave new
  expected results in 35 cases (31 and 4), 33 of them only for the
  version line. The other 68 cases are those of 1.0.6 that wait for a
  crash that no longer happens. In the paging tests, 1.0.7 wrote no
  damaged or changed file. On Linux all 36 sessions in
  `SRC/packaging/macos/sessions.py` matched the recordings. Compared
  with 1.0.6, `bin/ex` and `libexec/exrecover` changed. See [the
  measurements](docs/TESTING.md#the-changes-of-107-what-was-measured).
* On 18 December 2026, with the test disk attached, lean-vi 1.0.6 passed
  44,611 of 44,679 recorded cases and all 2,357 in the second set. For the
  deliberate changes of 1.0.6, the C editor with the same changes gave new
  expected results in 551 cases (537 and 14). The other 68 cases wait for a
  crash that no longer happens. With a save and quit added, lean-vi and that
  C editor agreed in all 68. In the paging tests, 1.0.6 wrote no damaged or changed file. On Linux all 36 sessions in
  `SRC/packaging/macos/sessions.py` matched the recordings. Compared with
  1.0.5, only `bin/ex` changed.
  See [the measurements](docs/TESTING.md#the-changes-of-106-what-was-measured).
* On 18 December 2026, with the test disk attached, lean-vi 1.0.5 passed
  44,652 of 44,679 recorded cases and all 2,357 in the second set.
  The same 27 cases as in 1.0.4 wait for a crash that no longer happens.
  As in 1.0.4, we compared 149 passes (137 and 12) with the C editor with
  the same deliberate changes. In the 33 cases (29 and 4) that show the
  version line, that editor now says 1.0.5 (decision D-081). On Linux all
  36 sessions in `SRC/packaging/macos/sessions.py` matched the recordings.
  Compared with 1.0.4, the three programs differ only in one byte of
  `bin/ex`, the last digit of the version number.
  See [the measurements](docs/TESTING.md#the-change-of-105-what-was-measured).
* On 17 December 2026, the first run of lean-vi 1.0.4 differed from the
  expected results in 89 of 44,679 recorded cases and 6 of 2,357 in the second
  set. Of these, 63 showed deliberate changes in 1.0.4. In 33, only the version
  line changed. The changed C editor supplied new expected results for all 63.
  lean-vi matched them all. Five cases passed once we attached the missing
  test disk. The other 27 wait for a crash that no longer happens. With a save
  and quit added, lean-vi and the changed C editor agreed in all 27. They also
  agreed in 427 more tests. The original crashed in 47 and agreed in the other 380.
  See [the results](docs/TESTING.md#recorded-cases-on-17-december-2026).
* On 17 December 2026, version 1.0.3 passed 44,667 of 44,679 recorded cases and all 2,357
  cases of the second set. For 119 of those passes (109 and 10), the tests used the original
  C program with the same change as lean-vi, because the two differ there on purpose: the hangup
  change of 1.0.2 (D-076: 69 and 6), the independent paging fix (D-077: 7), and the version line
  and the move from line 0 (D-078: 33 and 4). The separate scenarios for the hangup change were
  not run again.
  Of the other 12 cases, six needed a block device and could not run. Three failed on the test
  machine with the original too. Three did not finish in time while the machine was busy; each
  passed all five times when repeated.
  The recovery fix changed no recorded result.
* In 4,000 random paging tests without edits, the original wrote a changed file five times
  and version 1.0.3 never did. The original crashed in 34 trials before it wrote the file, and
  1.0.3 in none. In 660 tests with counts, the original and 1.0.2 each wrote 76 damaged files.
  Version 1.0.3 wrote none. When we repeated both paging tests on 1.0.4,
  it matched 1.0.3 wherever both wrote a file and wrote no damaged files.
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
signal at a fixed point, lean-vi ends itself with the same signal. The exceptions are the move
from line 0 through the current line (`0,.m$`), the four cases added in 1.0.4, the twelve
crash situations added in 1.0.6 and the damaged date in a recovery copy (1.0.7).
The recorded cases leave out behaviour
that the original's source or manuals describe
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
For a tag in another file (`-t tag`, `:tag`), a match is claimed only in the recorded cases, where the
original gave the same result each time. The original puts the end marker of the file's name three
bytes behind the name, in a buffer it never cleared (UB-CMDSUB-7 in
`SRC/LEAN/CODE/Vi/ExCmdsub.lean`), so the name can end in up to three stray bytes. lean-vi opens the
named file at the tag. On 17 December 2026 we ran one such tag 30 times with each of 11 file names.
The original opened the right file every time for six of them, such as `abc`, and never for the other
five, such as `base.txt`. lean-vi opened all 11.
[`docs/TESTING.md`](docs/TESTING.md) gives all of this in more detail.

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

The 1.0.3 archive was built by this repository's recipe in the same Debian 12 environment
as 1.0.2. The recorded cases ran on this final build, and that result covers a download only if all
three executables have the SHA-256 values below. The other tests of 1.0.3, dated 15 December, ran on
the build before it (`bin/ex` `024c5c2a…`, the same two helpers). Only the version line,
`--version` and the move from line 0 changed between those two 1.0.3 builds. The archive hash also depends on `SOURCE_DATE_EPOCH=1796742526`.

| 1.0.3 file | sha256 |
|---|---|
| `bin/ex` | `b7ff2406ac4c7b9bf69d100edf0fabda0fb06d28db8979a09378ec00c5f7a73c` |
| `libexec/exrecover` | `60106906fd438f031ecea4899219d0b9b1bb385f4da0c759722086572cca853a` |
| `libexec/expreserve` | `5f20ecb5d62e3a6f49926610d6ed9f03aae03bc342d55ff1f035a80a4b345e59` |
| `lean-vi-linux-x86_64.tar.gz` | `2e5acafd2942dcf046065a4acca151f08654bd4a4c892d2df826c55a38dd82b6` |

That environment is Debian 12.15 with gcc 12.2.0-14+deb12u1, binutils 2.40 and glibc
2.36-9+deb12u14. The 1.0.2 results ran on `bin/ex` sha256 `263bd844…`, `exrecover` `697ebf51…` and
the same `expreserve`; [`docs/TESTING.md`](docs/TESTING.md) has the full values. The 1.0.1 results were
measured on `bin/ex` sha256 `6c34bbb3…` and the 1.0.0 results on `9d2c4621…`, both with the
helpers `exrecover` `fb47b9b6…` and `expreserve` `61966c30…`. In 1.0.2 the helpers have new hashes
only because some notation of our own, which Lean uses while it compiles the source, moved to a file
of its own; the functions they run are the same (compared in the generated C
code and, where its text differs, in the machine code).

## Platforms

* **Linux x86-64**: the platform the tests above were made on.
* **macOS on Apple silicon**: the same Lean code with the same proofs. The adapter to the operating
  system is `SRC/NATIVE/lvplat_darwin.c`, which translates between the Linux numbers and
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

The Linux and macOS downloads are on the app's
[page on VeriApps](https://veriapps.org/apps/lean-vi). When this was written (18 December 2026),
VeriApps had approved 1.0.3 but had not published it yet. The downloads were still 1.0.2.
This text is for 1.0.7 (19 December 2026).

The installation paths are fixed and compiled into the programs.

On Linux, install either the VeriApps .deb package or the archive.
Both install into `/opt/lean-vi`. Installing the package replaces a copy
installed from the archive. Removing the package removes that copy.

For the Linux archive or either macOS format, first make the directory.

    sudo mkdir -p /opt/lean-vi

For the Linux archive built as described under "Build", run

    sudo tar -xzf lean-vi-linux-x86_64.tar.gz --strip-components=1 -C /opt/lean-vi

The VeriApps download for macOS is a disk image (.dmg). Open it and
copy the contents of the lean-vi folder. If the disk has another name,
replace the first lean-vi after `/Volumes/` with that name.

    sudo cp -R /Volumes/lean-vi/lean-vi/. /opt/lean-vi/

For the zip file built by `SRC/packaging/macos/build-release.sh`, use
this command instead.

    sudo tar -xf lean-vi-macos-arm64.zip --strip-components=1 -C /opt/lean-vi

After copying or unpacking the files, run

    sudo install -d -m 1777 /var/preserve
    PATH=/opt/lean-vi/bin:$PATH
    /opt/lean-vi/bin/vi file.txt

On macOS, lean-vi is a Terminal program, so run it from Terminal because Finder
does not open command-line programs.

Recovery requires an administrator to install lean-vi in `/opt/lean-vi`.
If you run it elsewhere without the helpers in `/opt/lean-vi/libexec`,
the only place the editor looks, `ex -r`, `vi -r`, `-L` and `:recover` cannot
list or recover files, and neither `:preserve` nor a hangup makes a copy.

On 18 December 2026 we unpacked 1.0.5 elsewhere with nothing in `/opt/lean-vi`.
`ex -r` printed `"/opt/lean-vi/libexec/exrecover" No such file or directory`
and `:preserve` printed `Preserve failed!`.

`/var/preserve` is where the editor puts a recovery copy of your text when a hangup or termination
signal ends it while the buffer has changes that were not written (`vi -r` lists the copies, `vi -r
file` recovers one; text that had no file name is listed as `LOST`). The package brings the
original's manual pages (`man -M /opt/lean-vi/share/man vi`). There is no page named `lean-vi`.
On Linux the editor needs glibc
(2.17 or later: the newest glibc symbol version the three programs use, by `objdump -T`, which
`SRC/packaging/linux/checks.sh` checks; a floor read off the programs, not a tested minimum),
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
example after `A`, Esc and then `j` or `:` with nothing typed.

Since 1.0.2 the editor also stores a change to the line the cursor is still on, if the signal
comes while `vi` waits for a command or for typed text; at other moments that change can be missing
(see "Deliberate differences from the original"). Moving to another line stores it (on the last line
`j` only beeps and stores nothing), and so does typing `:`; `:preserve` makes a copy at once. A
buffer with no lines is not written to the scratch file, so `:preserve` in `ex` on a new, empty
buffer answers "Preserve failed!".

## Build

You need the Lean toolchain named in `SRC/LEAN/lean-toolchain` (v4.36.0). On Linux you also
need a C compiler and `libtinfo.so.6`. The build looks in these places in order:

* `/lib/x86_64-linux-gnu/libtinfo.so.6` (Debian and Ubuntu)
* `/usr/lib/libtinfo.so.6` (Arch Linux)
* `/usr/lib64/libtinfo.so.6` (Fedora)

On 18 December 2026, `lake build ex exrecover expreserve` succeeded in Arch Linux
(`archlinux:latest` of 14 December 2026) and Fedora 45 containers with gcc 16.2.1
and the Ubuntu machine's Lean 4.36.0 toolchain, linking the libraries listed above
for each. We checked only that `ex --version` printed 1.0.5 and `ex -s` wrote a file
in each container, and did not try the new lakefile on macOS.

The Linux release is built on Debian 12. The release recipe also needs python3 and binutils.
On macOS you need the toolchain and Apple's Command Line Tools. There is no other dependency.

    cd SRC/LEAN
    lake build                          # the libraries CODE, SPEC, PROOF (every proof) and the editor
    lake build exrecover expreserve     # the two helpers

The release archive is built by one script, offline and reproducibly (this is what
`veriapps-build.toml` runs):

    SOURCE_DATE_EPOCH=<seconds> sh SRC/packaging/linux/build-release.sh <lean prefix> <out>/lean-vi-linux-x86_64.tar.gz
    SOURCE_DATE_EPOCH=<seconds> bash SRC/packaging/macos/build-release.sh <out>     # on macOS

VeriApps has certified version 1.0.2: commit `1e41ae4be46f83c71f81566c23692f4445388d02`, with 27
claims ([certificate 5530](https://verilib.org/cert/5530)).
VeriApps has also certified version 1.0.3, commit `8fadef3df0a942114fa94d76ff538dfd9ab7f419`,
with 28 of 28 claims ([certificate 5546](https://verilib.org/cert/5546), issued 17 December 2026).
When this was written (18 December 2026), versions 1.0.4 and 1.0.5 were not certified.
Each certificate will name its commit.
To get code that was certified, build from the certified commit, not from a later one.

The tests are about executables, not about a commit: a build is covered
by them only if the sha256 of its three executables are the ones listed under "What is only tested";
the script prints them at the end. A build with other tools than the Debian 12 environment named
there can give other executables (the C adapter is compiled by the system's `cc`).

## Layout

| path | content |
|---|---|
| `SRC/LEAN/CODE/` | the editor (modules `CODE.Vi.*`) |
| `SRC/LEAN/SPEC/` | the specs: `ViSpec/SPECS_FOR_HUMANS/<Category>/` (PRIMARY, with a README per category), `ViSpec/SECONDARY_SPECS/`, `ViSpec/Definitions/`, the dependency graph `DEPENDENCIES.md` |
| `SRC/LEAN/PROOF/` | the proofs |
| `SRC/NATIVE/` | the adapter to the operating system (terminal, signals, processes, files, locale): `lvplat.c`, on macOS through `lvplat_darwin.c` |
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
