# Correctness

**All 29 PRIMARY specs in these seven groups concern routines the editor or its recovery programs run.**
They cover computations on byte buffers and the editor's table of lines (its list of where each
line's text is kept), and the arithmetic and format of the scratch file. The eight specs in
"Line list editing" and "Marks" state their guarantees directly on the compact table
(`Vi.LineTab`) the editor keeps in `fendcore`.

Eight statements also use definitions written only for the proofs.

- `recovery_header_roundtrip` uses the conditions on a complete information block and a
  reader that takes the whole block apart.
- `line_address_roundtrip` uses a rule for packing a storage number.
  `line_address_ranges_do_not_overlap` and `long_line_continues_in_next_block` use the file
  position of a storage number and equate the constants in that calculation with the editor's.
- `stored_places_do_not_overlap` uses `storedPlaces` to model requests for space and
  `fileOff` to locate the accepted ranges in bytes.
- `table_block_operations_match_model`, `table_searches_match_model` and
  `table_reads_and_appends_match_model` use `toArray`, a view of the table as a plain list of
  numbers. The first two also use operations on that list. The third describes which tables
  the append result applies to with `Reachable`.

| Group | Specs | What they say |
|---|---|---|
| Recovery file (`RecoveryFile.lean`) | `recovery_header_roundtrip`, six specs `recovery_header_…_read_back` (time, user ID, line count, block bits, block number, file name), `saved_line_table_reads_back`, `line_text_block_roundtrip` | The information block at the start of the recovery file loses nothing (for well-formed contents); each field is read as written by the routine a recovery program runs for it, under the condition its spec names (the user's ID modulo 2^32; the block numbers read with a sign, as `expreserve` reads them); a run of entries of the compact table, laid out as bytes by the editor's own routine, is read back entry by entry by the reader `exrecover` runs; and the text of a line stored in one block is read back as written. |
| Text buffers (`TextBuffers.lean`) | `stored_text_reads_back`, `cut_and_split_keep_text` | The editor's routines for storing a piece of text into a buffer and for cutting a stretch out of a buffer do what their descriptions say, byte by byte. |
| Line list editing (`LineListEditing.lean`) | `table_undo_of_delete_restores_lines_and_marks`, `table_insert_then_delete_restores`, `table_block_swap`, `table_open_slot`, `delete_steps_remove_exactly_the_lines`, `undo_steps_after_delete_restore` | Moving a run behind the other lines and back with two swaps restores the whole table and the result of a successful mark search. Opening a place, writing there and copying back restores every entry before the chosen end position. The swap and opening routines preserve the size and put each entry in the specified place. The last two specs cover the table steps of Delete and Undo under the conditions below. |
| Marks (`Marks.lean`) | `table_marks_after_delete`, `table_marks_follow_moved_and_inserted_lines` | Where the search routine finds a mark when a run is set aside, two runs are exchanged or a line is inserted. It finds nothing if the only match was set aside. For insertion, the new number must differ from the mark's number after storage in four bytes and removal of the flag used by `:g`. |
| Line table storage (`LineTableStorage.lean`) | `table_block_operations_match_model`, `table_searches_match_model`, `table_reads_and_appends_match_model`, `table_entry_store_and_read` | The specified operations on the compact table agree with the plain-list model under the stated conditions. The fourth spec covers storing and reading four bytes directly. |
| Temp file addresses (`TempFileAddresses.lean`) | `line_address_roundtrip`, `line_address_mark_bit_irrelevant`, `line_address_ranges_do_not_overlap`, `long_line_continues_in_next_block`, `stored_places_do_not_overlap` | The arithmetic packs and unpacks a line's storage number. The flag used by `:g` leaves the location unchanged. Under the stated bounds the next line or aligned block starts after the earlier line and its end marker. A continuation starts at the next block if its number is below 32,768. The last spec covers any sequence of requests for lines and new table blocks. |
| Fast routines (`FastRoutines.lean`) | `fast_routines_equal_simple_definitions` | Three fast routines the compiled editor runs are equal to their simple definitions. |

## Delete and Undo

Start with the table after the previous save is cleared, with an entry for every line and
saving for Undo on. Choose one or more consecutive lines from line 1 through the last.
Delete's table steps keep the remaining lines in order. The removed entries follow them
immediately in their original order. The last line number falls by the number removed.
The table keeps its size and every entry outside the rearranged range.

For Undo, keep the resulting table and saved positions unchanged. The saved lines end at
the old last line. The range of added lines is empty at the first chosen line. Undo's steps
restore the table byte for byte and give back the old last line number. The first restored
line is current before the command's final check.

## Space in the scratch file

In `storedPlaces`, "accepted" means that the starting storage number and the numbers of
all the blocks needed pass the editor's checks. The model leaves out the limit of 900
block numbers in the information block.

From any even starting number, every accepted range starts after the last byte of every
earlier accepted range. This holds for any mix of requests, even with refusals in between.
A line includes its end marker. All its blocks must be below block 32,760. A new table
block takes 2,048 bytes and may also use block 32,760. From the editor's starting number
of 4,096, all accepted ranges leave the first 8,192 bytes for the header and the first two
table blocks.

In 1.0.3 every WRITE request from `putline` to `getblock` needs a `CheckedPlace`.
This includes every continuation. The type requires proof that `pastTempEnd` is false
for that number, so it is below 33,554,432. `fileinit` sets the numbers of the first two
table blocks. For each additional table block, `synctmp` gets the number from a `CheckedPlace`.

## What is not proved (open obligations)

- Tested: **that lean-vi behaves like the original Heirloom ex/vi** (with four
  deliberate differences, one since 1.0.1, one since 1.0.2 and two since 1.0.3: root README,
  "Deliberate differences from the original"). This is the purpose of the program. No theorem states it. The differential test campaign of the evidence
  repository (its `harness/lv run`; results in its `reports/FINAL_REPORT.md`, items 3 to 6)
  compares the editor with the original on recorded cases (screen, output, files, exit status,
  terminal state) and on generated command sequences. This file reports no test result: which
  build the tests cover, and where their results are, is said in the README at the repository
  root ("What is only tested"). A test covers the cases it runs and nothing else.
- Open: *Saving a file and reading it again gives back the text.* Not proved. Reading and
  writing files goes through operating-system calls the logic does not see.
- We read in the code which routines commands call and which positions they pass.
  In `ExCmdsub.lean`, `squish` can overwrite entries after the last line. Clearing that
  earlier save is outside the proofs. So are changes to the numbers kept for marks,
  editing with Undo saving off, Undo after adding or moving lines and the final check
  of the current line. No proof covers Delete, Undo, Move, Append or a jump to a mark
  as a whole.
- We read in `ExTemp.lean` that stored line text enters a block only through a buffer
  from `getblock`. A line can fail after some bytes have been copied. `synctmp` records
  a block number before its second check, so a later sync can use a refused number.
  The proof of separate ranges leaves out these effects, changes to the free number
  during a request and the actual reads and writes.
- Open: *The conditions of the specs hold in the running editor.* Each spec names its
  conditions (index ranges, a storage number carried by one line only, a table built by the
  table's own operations, well-formed header contents). Nothing shows that the editor's state
  always meets them. One condition is not met (this is read from the code, not proved): the
  editor builds the information block from the file name as a full 256-byte field, which is
  outside the condition of `recovery_header_roundtrip`; `recovery_header_file_name_read_back` is
  the spec that applies to that block, when the name is shorter than 256 bytes.
- Open: *A line that runs over several blocks is read back as written.* `line_text_block_roundtrip`
  covers a line inside one block; `long_line_continues_in_next_block` gives the arithmetic of the
  continuation, not the round trip.
- Open: *The pattern engine finds the right match.* Proved is only that a reported match has a
  position, if one was asked for, and where it can lie (Stability). The engine's results are compared with the original's regular-expression
  library by tests (the regex differential test of the evidence repository).

## Promoted specs

SpecGraph reports 12 PRIMARY specs used in other spec proofs. Six are in "Recovery file".
"Line table storage", "Temp file addresses" and "Line list editing" have two each.

| Promoted spec | Used by | Why it stays PRIMARY |
|---|---|---|
| `recovery_header_time_read_back`, `recovery_header_user_id_read_back`, `recovery_header_line_count_read_back`, `recovery_header_block_number_read_back`, `recovery_header_file_name_read_back` | `recovery_header_roundtrip` | These five say what the readers return that the recovery programs really run (`exrecover` and `expreserve` read single fields of the block; the reader of the block numbers with a sign is run by `expreserve` only). The round trip that uses them is stated with a definition that takes the whole block apart, which no program runs. So the field specs are the statements about the programs, and each holds under a weaker condition than the round trip (only its own field has to fit; the spec about the user's ID has no condition and says what is read back for every number). |
| `recovery_header_block_bits_read_back` | `recovery_header_block_number_read_back` | `exrecover` reads the entries of the block list in this form (as numbers without a sign) and then keeps the low 15 bits; the spec holds for every content of the list, the signed form only for entries that fit in two bytes. |
| `table_block_operations_match_model` | `table_block_swap`, `table_open_slot`, `table_insert_then_delete_restores`, `table_marks_after_delete`, `table_marks_follow_moved_and_inserted_lines` | This covers all positions, including those outside the table. It also covers reversal, both directions of block copying and clearing flags, beyond the operations used by the five specs. |
| `table_searches_match_model` | `table_marks_after_delete`, `table_marks_follow_moved_and_inserted_lines` | This covers both search routines on arbitrary ranges, including a search for the flag used by `:g`. The two mark specs use only the search by number on ranges of lines inside the table. |
| `line_address_ranges_do_not_overlap` | `stored_places_do_not_overlap` | This shows why the next free number stays even. It gives the exact offset after an aligned block under the stated bounds. It applies without a sequence of accepted requests. |
| `long_line_continues_in_next_block` | `stored_places_do_not_overlap` | This locates the continuation within one line. It gives the exact byte where the next block starts. It also gives the block number and offset after any number of steps that stay below block 32,768. |
| `table_block_swap` | `delete_steps_remove_exactly_the_lines` | This locates every entry after a swap of any two adjacent runs in bounds. Either run can be empty. Delete uses only a chosen run and the lines after it. |
| `table_undo_of_delete_restores_lines_and_marks` | `undo_steps_after_delete_restore` | This covers two swaps on their own. It also says that a successful search for the same mark number finds the same line again. |

## Review and counts

Fifteen of the 30 PRIMARY specs join several claims at the top level. Two parts only
equate constants. The docstrings describe the parts. The proof wrappers in
`PROOF/ViProofs/Specs/` show how each is proved. For example, `stored_places_do_not_overlap`
uses both `Vi.storedPlaces_bounds` and `Vi.storedPlaces_reserved`.
The owner's earlier approval covered the grouping recorded in
`docs/veriapps/MERGE-TABLE.md` of the evidence repository.

An AI system wrote the statements and their descriptions. The owner reviewed the English
of the then 32 PRIMARY specs on 10 December 2026. On 11 December 2026 four of them changed:
`recovery_header_user_id_read_back` and `line_position_stays_in_block`, and
`line_address_ranges_do_not_overlap` and `long_line_continues_in_next_block`, which got one more
part each (the equality of the constants); on 13 December 2026 the description of every spec was
rewritten in plainer words, and on 14 December 2026 each PRIMARY spec got a new first paragraph
that gives the guarantee first (the text `specs.csv` and `SPEC/Challenge` show); the owner has not
yet read the new wording.

A review on 14 December 2026 by a second person went through the then 32 specs one by one
(`docs/notes/spec-review-decisions.md` at the repository root says what was decided for each).
It kept 24 as they were and changed the rest:

- `search_success_reports_whole_match` became the third part of `search_match_stays_inside_text`
  (Stability); nothing was dropped.
- `saved_line_table_reads_back` is new. Its proof uses `line_table_image_read_back` and
  `table_saved_image_matches_model`, which were PRIMARY and are SECONDARY now, with their
  statements unchanged.
- `recovery_header_size` is SECONDARY now (the proof of `recovery_header_file_name_read_back`
  uses it); its statement is unchanged.
- `cut_and_split_keep_text` lost its third part, a general fact about runs of bytes (splitting a
  run in two and joining the pieces gives the run back). The theorem is still proved
  (`Vi.extract_split`).
- `line_position_stays_in_block` (Stability) and `unsupported_pattern_options_rejected` are no
  longer specs. Their theorems are still proved (`Vi.TempFile.lineBlock_lt`,
  `Vi.TempFile.nleft_bounds`, `Vi.Regex.compile_unsupported`), but nothing is listed for them.

On 15 December 2026 the six statements in "Line list editing" and "Marks" were replaced by
statements on `Vi.LineTab`. Two more statements cover Delete's and Undo's table steps.
A third covers the places accepted in the scratch file calculation. Review of these nine
by the owner and the second reviewer is pending.

There are 47 specs (30 PRIMARY and 17 SECONDARY) and 368 theorems in all. The repository's
proof gate checks 366 of them (all but the two in the unit test). It finds no axiom beyond
Lean's three standard ones.

The definitions in `../../Definitions/` include the plain-list model of the table of lines,
the view of the compact table as a list (`LineTab.toArray`), the reader that takes the whole
recovery header apart (`Header.decode`), the packing rule of a storage number (`mkLine`), the
file position of a storage number (`fileOff`), the request model (`storedPlaces`) and a few
constants and predicates. The editor and its helpers do not run these definitions.
The unit test `implequiv` runs the list model,
the view and the layout of the list as bytes (`TempFile.ptrBytes` in
`CODE/Vi/Core/TempFile.lean`). The editor writes with `LineTab.ptrBytes`.

The 17 SECONDARY specs (`../../SECONDARY_SPECS/`) are helpers: how single entries of the compact
table and of the model are read and stored, how a number is stored in bytes, what the length
of a zero-terminated text is, the check the search routine applies to a result, the length of
the information block of the scratch file (2,072 bytes), and the two steps from which
`saved_line_table_reads_back` is proved (the layout of the plain-list model as bytes is read
back as the list's entries; the editor's own layout routine gives the same bytes).

## What the proofs trust

- **Lean.** The kernel, and the three standard axioms `propext`, `Classical.choice` and
  `Quot.sound`. No other axiom, no `sorry`, no `native_decide`. The repository gate
  (`SRC/scripts/proofs-check.sh`) checks the axioms of all 366 theorems in `PROOF` and the
  `CODE` modules listed in the script. `SRC/packaging/check_axioms.py` separately checks
  the PRIMARY proofs listed in `specs.csv`.
- **The compiler.** The theorems are about Lean definitions. That the Lean compiler, the C
  compiler and the Lean runtime turn them into a program that computes the same thing is
  trusted.
- **The runtime's start-up is altered.** `native/lvplat.c` defines three symbols of the Lean
  runtime itself (`initialize_libuv`, as a function that does nothing, `lean_setup_args` and
  `lean_libuv_version`), so the linker takes these instead of the runtime's own and the
  runtime's event loop (timers, sockets, its own signal handling) is never started. The reason
  is in the C file: the loop keeps eight file descriptors open that the original editor does
  not have. The editor's code imports nothing that uses the loop; this is read in the code and
  exercised by the tests, not proved.
- **`@[csimp]` replacements: proved, not trusted.** Four definitions are replaced in compiled
  code by faster ones (`cstrlenFrom`, `ccopyN`, `Header.encode`, `TempFile.ptrBytes`); each
  replacement is a proved equation in `CODE` (three of them are the three parts of the spec
  "Fast routines";
  the fourth, `ptrBytes`, is used only by a test).
- **`@[implemented_by]`:** none in the project.
- **`@[extern]`, `opaque`: the operating-system layer, not covered by any theorem.** 101
  declarations in `CODE/Vi/Sys.lean` (files, processes, signals, the terminal, terminfo, the
  locale) are implemented in C in `native/lvplat.c`; five declarations in `CODE/Vi/Basic.lean` implement the editor's global variables in C. The C
  adapter in turn calls the terminfo library `libtinfo.so.6` (ncurses), which every executable
  is linked with (`moreLinkArgs` in `SRC/LEAN/lakefile.lean`), to read the terminal's
  description (`tgetent`, `tgetstr` and others). The 471 functions of the editing engine are
  declared `opaque` and linked to their Lean implementations at build time (`forward_decl` /
  `forward_impl` in `CODE/Vi/Syntax.lean`), which keeps the engine's modules independent of each
  other; to the logic they are opaque. No spec mentions any of these, so no spec depends on an
  assumption about them, and no spec says anything about them either. (The English of
  `search_match_stays_inside_text` speaks of the editor's search routine; the editor's own
  searches hand that routine an interrupt probe implemented in C. The spec holds for every
  probe, that one included, and says nothing about what the probe does.)
- **`unsafe`:** none. **`partial`:** 51 functions of the engine and of the pattern engine. No
  spec states anything about a `partial` function itself. Two specs are about a routine whose
  definition calls `partial` functions (the matcher): `search_match_stays_inside_text`
  (Stability) and the SECONDARY `search_result_passes_check`. To the
  logic the result of a `partial` function is an unknown value of its type: these two specs
  hold whatever it is, so they say nothing about
  what the matcher computes, and nothing about whether the call returns.
- **The unit test `implequiv`** (`Tests/ImplEquiv.lean`, run by `SRC/scripts/proofs-check.sh`)
  compares the compiled table and string routines with their specifications on generated
  inputs. It is a test beside the proofs, not a premise of them.
