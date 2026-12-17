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
  as measured, dies from a signal at a fixed point, lean-vi usually ends itself with the same signal
  (the reference-fault domains documented in the evidence repository, `compat/discrepancies/`;
  where the original's behaviour is undefined and not stable from run to run, lean-vi is not
  claimed to do what the original did). Reading the line table out of range prints a panic
  message and goes on with 0 (`Vi.LineTab.get!`), where the original reads memory outside its
  table.
  The five exceptions are the move from line 0 through the current line and the four
  cases added in 1.0.4. See "Deliberate differences from the original" in the root README.
- Open: *The editor never asks for more memory than is available.* Not provable in Lean's
  logic, which does not see memory allocation.
- Open: *The editor never hangs.* Not proved. 51 functions of the editor are `partial` (loops
  whose termination is not shown); the original can loop too, and the clone follows it.
- Some bounds hold for every storage number. The computed
  block number is below 32,768. At least 1,026 bytes remain from the starting place to
  the end of a 2,048-byte block (`Vi.TempFile.lineBlock_lt` and `Vi.TempFile.nleft_bounds`).
  These bounds were a spec, `line_position_stays_in_block`, until 14 December 2026.

  Since 1.0.1 the editor reports "Tmp file too large" if `pastTempEnd` is true.
  `Vi.pastTempEnd_iff` proves that the test is true exactly for storage numbers of
  33,554,432 or more. In 1.0.3 `getblock` requires a `CheckedPlace` for every WRITE
  request by `putline`, including each continuation. The type requires proof that
  `pastTempEnd` is false for that number. Reads take a plain number. `fileinit` sets the
  numbers of the first two table blocks. For each additional table block, `synctmp`
  computes the block number from a checked storage number.

  In the model `storedPlaces`, starting at any even number keeps every accepted start
  even. The block checks through a line's end marker imply the length bound in
  `line_address_ranges_do_not_overlap`. For an accepted table block, even the number
  one block further on is below 33,554,432. See `Vi.storedPlaces_bounds`,
  `Vi.checked_line_length` and `Vi.checked_pointer_block`. The spec
  `stored_places_do_not_overlap` is in Correctness.

  We read in `CODE/Vi/ExTemp.lean` that stored line text enters a block only through a
  buffer from `getblock`. That routine refuses block numbers of 32,760 or more.
  `synctmp` records the number before refusing a block above 32,760. A later sync can
  still use that number, even 32,767 (storage number 33,553,408). The proof leaves
  this case open. It also leaves open whether commands always pass the right values
  and meet all the bounds.

  Version 1.0.0, like the original, did not check that a storage number is below
  33,554,432: the original's check of the block number fires only when a block numbered
  32,760 to 32,767 is asked for, a window of 8,192 storage numbers. For a line of `len` bytes
  with `len + 2 < 2^31`, the next free storage number advances by the length including the
  end marker, rounded up to an even number. Even an empty line advances it by two. A long
  line can carry it from below that window to past 33,554,432 without a block in the window
  ever being asked for. The block number is worked out from the low bits of a storage number,
  so for a number that large it starts again from 0, and the next line was written in a lower
  block. Seen in a run of 1.0.0 and of the original (`docs/TESTING.md`): the long second line
  came back cut after 891,010 bytes and followed by the third line's text, which is where
  this arithmetic puts the third line: block 439, offset 136.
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
