# Stability

**Proved here:** three specs in two groups. They are facts about the results of pure functions
(bounds, and that a reported match carries its position), and they say only that.

| Group | Spec | What it says |
|---|---|---|
| Temp file bounds (`TempFileBounds.lean`) | `line_position_stays_in_block` | Whatever storage number a line has, the block number worked out from it is below 32,768 and the starting place inside the 2,048-byte block leaves at least 1,026 bytes before the block's end. |
| Search result bounds (`SearchResultBounds.lean`) | `search_match_stays_inside_text` | A match position that the pattern-search routine reports lies inside the buffer handed to the routine (in the editor, the stretch of memory that holds the line, which can be longer than the line, followed by zero bytes when a search begins behind the end of that memory), at or after the starting point, and every reported group position lies inside the whole match. Proved for every interrupt probe, so also for the call the editor really makes. |
| Search result bounds (`SearchResultBounds.lean`) | `search_success_reports_whole_match` | When the routine is asked for at least one position and reports a match, its answer has a first entry and that entry holds the position of the whole match (which may have length zero); the position lies inside the buffer handed to the routine, at or after the starting point. Proved for every interrupt probe. That the editor always asks for at least one position is read in the code. |

The search specs hold because the search routine checks each result before reporting it and
turns a result that fails the check into an error (`Vi.Regex.regexec`, `validMatch`). The check
is part of the running editor; the specs say what a *reported* match looks like, not that the
right text was matched. `search_success_reports_whole_match` also uses that the routine fills
its answer up to the number of positions it was asked for (`regexecCore`), so the first entry
exists and the check has looked at it.

## Open obligations (wanted, not proved)

- Open: *The editor never crashes.* Not proved, and not true: where the original Heirloom ex/vi,
  as measured, dies from a signal at a fixed point, lean-vi ends itself with the same signal
  (the reference-fault domains documented in the evidence repository, `compat/discrepancies/`;
  where the original's behaviour is undefined and not stable from run to run, lean-vi is not
  claimed to do what the original did). Reading the line table out of range prints a panic
  message and goes on with 0 (`Vi.LineTab.get!`), where the original reads memory outside its
  table.
- Open: *The editor never asks for more memory than is available.* Not provable in Lean's
  logic, which does not see memory allocation.
- Open: *The editor never hangs.* Not proved. 51 functions of the editor are `partial` (loops
  whose termination is not shown); the original can loop too, and the clone follows it.
- Open: *The storage numbers the editor uses are always in the ranges the Correctness specs
  assume.* Not proved, and not true. The two bounds of `line_position_stays_in_block` hold for
  every number; the range conditions of the "Temp file addresses" specs are not shown to hold
  in the running editor, and one case is known in which they do not hold. Read in the code:
  the editor's check of the block number (it stops with "Tmp file too large") fires only when
  a block numbered 32,760 to 32,767 is asked for, a window of 8,192 storage numbers; after a
  line is stored the next free storage
  number moves on by the line's length, so a long line can carry it from below that window to
  past 33,554,432 without a block in the window ever being asked for. The block number is
  worked out from the low bits of a storage number, so for a number that large it starts
  again from 0, and the next line is written over text stored earlier. Seen in a run (root
  README, "A fault copied from the original": the long second line came back cut after
  891,010 bytes and followed by the third line's text, which is where this arithmetic puts the
  third line: block 439, offset 136); the original does the same.
- Tested: how the editor ends on the recorded cases, including the cases where the original is
  killed by a signal or stopped by a resource limit, is compared with how the original ends (the
  differential test campaign of the evidence repository). This file reports no test result; see
  the README at the repository root, "What is only tested". A test covers the cases it runs and
  nothing else.

## Promoted specs

None in this category.

## What the proofs trust

See `../Correctness/README.md`, "What the proofs trust". Nothing more is assumed here; the three
proofs use no axiom beyond `propext`, `Classical.choice` and `Quot.sound`. The search routine of
`search_match_stays_inside_text` and `search_success_reports_whole_match` calls `partial`
functions (the matcher): both specs hold whatever they return, and say nothing about whether
the call returns.
