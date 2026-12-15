# Stability

**Proved here:** one spec in one group. It is a fact about the result of a pure function (the
bounds of a reported match, and that a reported match carries its position when at least one
position was asked for), and it says only that.

| Group | Spec | What it says |
|---|---|---|
| Search result bounds (`SearchResultBounds.lean`) | `search_match_stays_inside_text` | A match position that the pattern-search routine reports lies inside the buffer handed to the routine (in the editor, the stretch of memory that holds the line, which can be longer than the line, followed by zero bytes when a search begins behind the end of that memory), at or after the starting point, and every reported group position lies inside the whole match. When the routine is asked for at least one position and reports a match, its answer has a first entry and that entry holds the position of the whole match (which may have length zero). Proved for every interrupt probe, so also for the call the editor really makes. That the editor always asks for at least one position is read in the code. |

The spec holds because the search routine checks each result before reporting it and turns a
result that fails the check into an error (`Vi.Regex.regexec`, `validMatch`). The check is part
of the running editor; the spec says what a *reported* match looks like, not that the right
text was matched. Its third part also uses that the routine fills its answer up to the number
of positions it was asked for (`regexecCore`), so the first entry exists and the check has
looked at it. Until 14 December 2026 that part was a spec of its own
(`search_success_reports_whole_match`).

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
  assume.* Not proved. Two bounds hold for every storage number: the block number worked out
  from it is below 32,768, and the starting place inside the 2,048-byte block leaves at least
  1,026 bytes before the block's end (theorems `Vi.TempFile.lineBlock_lt` and
  `Vi.TempFile.nleft_bounds`; a spec, `line_position_stays_in_block`, until 14 December 2026,
  and no longer listed as one). The range conditions of the "Temp file addresses" specs are not
  shown to hold in the running editor. Read in the code: since 1.0.1 the editor checks, before it stores a line or places a
  block of the table of lines, that the storage number is below 33,554,432, and stops with "Tmp
  file too large" otherwise (`pastTempEnd` in `CODE/Vi/ExTemp.lean`, proved to be
  true exactly for the storage numbers of 33,554,432 and more: theorem `Vi.pastTempEnd_iff`, not
  listed as a spec; tested on boundary files:
  root README, "Deliberate differences from the original"). For a line this is the range
  condition of `line_address_ranges_do_not_overlap`; for a block of the table that spec asks for
  one block less, and the editor, like the original, can still place a block of the table at
  storage number 33,553,408 (block 32,767): the original's own check in `synctmp` refuses a block
  numbered above 32,760 only after recording it, so a later sync writes the block there. The
  other conditions of these specs (even numbers, the length of a line) are not checked by the
  editor. Version 1.0.0, like the original, did not check that a storage number is below
  33,554,432: the original's check of the block number fires only when a block numbered
  32,760 to 32,767 is asked for, a window of 8,192 storage numbers; after a line is stored the
  next free storage number moves on by the line's length, so a long line can carry it from below
  that window to past 33,554,432 without a block in the window ever being asked for. The block
  number is worked out from the low bits of a storage number, so for a number that large it
  starts again from 0, and the next line was written in a lower block. Seen in a run of 1.0.0 and of the original (`docs/TESTING.md`): the long second line came back cut after 891,010 bytes and
  followed by the third line's text, which is where this arithmetic puts the third line: block
  439, offset 136.
- Tested: how the editor ends on the recorded cases, including the cases where the original is
  killed by a signal or stopped by a resource limit, is compared with how the original ends (the
  differential test campaign of the evidence repository). This file reports no test result; see
  the README at the repository root, "What is only tested". A test covers the cases it runs and
  nothing else.

## Promoted specs

None in this category.

## What the proofs trust

See `../Correctness/README.md`, "What the proofs trust". Nothing more is assumed here; the
proof uses no axiom beyond `propext`, `Classical.choice` and `Quot.sound`. The search routine of
`search_match_stays_inside_text` calls `partial` functions (the matcher): the spec holds
whatever they return, and says nothing about whether the call returns.
