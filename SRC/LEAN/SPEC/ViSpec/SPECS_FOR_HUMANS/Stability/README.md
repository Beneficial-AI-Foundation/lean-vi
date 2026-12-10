# Stability

**Proved here:** two specs in two groups. They are bounds and ranges of pure functions, and
they say only that.

| Group | Spec | What it says |
|---|---|---|
| Temp file bounds (`TempFileBounds.lean`) | `line_position_stays_in_block` | Whatever storage number a line has, the block number worked out from it is below 32,768 and the starting place inside the 2,048-byte block leaves at least 1,026 bytes before the block's end. |
| Search result bounds (`SearchResultBounds.lean`) | `search_match_stays_inside_text` | A match position that the pattern-search routine reports lies inside the buffer handed to the routine (in the editor, the stretch of memory that holds the line, which can be longer than the line, followed by zero bytes when a search begins behind the end of that memory), at or after the starting point, and every reported group position lies inside the whole match. Proved for every interrupt probe, so also for the call the editor really makes. |

The search spec holds because the search routine checks each result before reporting it and
turns a result that fails the check into an error (`Vi.Regex.regexec`, `validMatch`). The check
is part of the running editor; the spec says what a *reported* match looks like, not that the
right text was matched.

## Open obligations (wanted, not proved)

- Open: *The editor never crashes.* Not proved, and not true: lean-vi reproduces the original
  Heirloom ex/vi also where the original crashes or has undefined behaviour (the reference-fault
  domains documented in the evidence repository, `compat/discrepancies/`). Reading the line table
  out of range prints a panic message and goes on with 0 (`Vi.LineTab.get!`), where the
  original reads memory outside its table.
- Open: *The editor never asks for more memory than is available.* Not provable in Lean's
  logic, which does not see memory allocation.
- Open: *The editor never hangs.* Not proved. 51 functions of the editor are `partial` (loops
  whose termination is not shown); the original can loop too, and the clone follows it.
- Open: *The storage numbers the editor uses are always in the ranges the Correctness specs
  assume.* The two bounds of `line_position_stays_in_block` hold for every number; the range
  conditions of the "Temp file addresses" specs are not shown to hold in the running editor.
- Tested: how the editor ends on the recorded cases, including the cases where the original is
  killed by a signal or stopped by a resource limit, is compared with how the original ends (the
  differential test campaign of the evidence repository). This file reports no test result; see
  the README at the repository root, "What is only tested". A test covers the cases it runs and
  nothing else.

## Promoted specs

None in this category.

## What the proofs trust

See `../Correctness/README.md`, "What the proofs trust". Nothing more is assumed here; the two
proofs use no axiom beyond `propext`, `Classical.choice` and `Quot.sound`. The search routine of
`search_match_stays_inside_text` calls `partial` functions (the matcher): the spec holds
whatever they return, and says nothing about whether the call returns.
