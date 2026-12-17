# Spec review: decisions

Result of a review of the 32 PRIMARY specs by a second person on 14 December 2026 (pull request 2
of this repository). **All its changes are applied in version 1.0.2**: specs, proof wrappers,
READMEs, `specs.csv`, the dependency graph.

The review read the specs in the wording of commit `e6478af`. The descriptions of all 32 were
reworded later that day (commit `9ae0715`, no statement changed), and that wording is kept:
"kept as it is" below is about the statement and about showing the spec. The first paragraphs of
the three changed or new specs were written again in the newer style.

"Demoted" for a spec that no other spec's proof uses means: it is no longer listed as a spec; its
theorem stays in PROOF. "Reworded" means the docstring changes and the statement does not.

## Demoted

- `line_position_stays_in_block` (unlisted; the group "Temp file bounds" goes)
- `unsupported_pattern_options_rejected` (unlisted; the group "Search patterns" goes)
- `recovery_header_size` (to `SECONDARY_SPECS`: the proof of
  `recovery_header_file_name_read_back` uses it; its promotion entry in the Correctness README
  goes)
- `line_table_image_read_back` and `table_saved_image_matches_model` (to `SECONDARY_SPECS`: the
  proof of the new spec below uses both; statements unchanged)

## New

- `saved_line_table_reads_back` (Recovery file):
  `∀ (t : LineTab) (a n k : Nat), k < n → ptrAt (LineTab.ptrBytes t a n) k = t.getD (a + k) 0`.
  The bytes the editor's own layout routine gives, read with the reader `exrecover` uses, are the
  table's entries. Proved from `ptrBytes_eq`, `ptrAt_ptrBytes`, `getD_toArray` and `getD_lt`.

## Statement changed

- `cut_and_split_keep_text`: part 3 is dropped (`b.extract 0 i ++ b.extract i b.size = b`, a
  general fact about byte arrays, not about the editor). Parts 1 and 2 are unchanged. The theorem
  `Vi.extract_split` stays in PROOF. The docstring loses the sentences about part 3; the README
  sentences about "a general fact about runs of bytes" go. The name is kept.

## Merged

- `search_match_stays_inside_text` + `search_success_reports_whole_match`
  → one spec `search_match_stays_inside_text`, the conjunction of the three existing parts
  (nothing dropped or weakened).

## Reworded

- `search_match_stays_inside_text` (the merged spec): one exported paragraph, one short paragraph
  of limits and code-reading notes, the technical list; the "This is about…" and "In more
  detail…" paragraphs are removed.
- The docstrings of 25 other PRIMARY specs got the same shape afterwards, on 15 December 2026 (not
  part of the review). Their first paragraph, the one `specs.csv` and the claims files show, did not
  change in this step; the second one now has only what the first leaves out: limits, what is read in
  the code, and a few details.

## Kept as it is

Statement unchanged; still PRIMARY.

- `recovery_header_roundtrip`
- `recovery_header_time_read_back`
- `recovery_header_user_id_read_back`
- `recovery_header_line_count_read_back`
- `recovery_header_block_bits_read_back`
- `recovery_header_block_number_read_back`
- `recovery_header_file_name_read_back`
- `line_text_block_roundtrip`
- `stored_text_reads_back`
- `model_undo_of_delete_restores_lines_and_marks`
- `model_insert_then_delete_restores`
- `model_block_swap`
- `model_open_slot`
- `model_marks_after_delete`
- `model_marks_follow_moved_and_inserted_lines`
- `table_block_operations_match_model`
- `table_searches_match_model`
- `table_reads_and_appends_match_model`
- `table_entry_store_and_read`
- `line_address_roundtrip`
- `line_address_mark_bit_irrelevant`
- `line_address_ranges_do_not_overlap`
- `long_line_continues_in_next_block`
- `fast_routines_equal_simple_definitions`

## Result

All 32 specs are decided. No name is changed. With the changes above applied:

- PRIMARY specs: 32 → 27 (two unlisted, three to SECONDARY, two merged into one, one new).
- SECONDARY specs: 14 → 17.
- Stability has one spec (`search_match_stays_inside_text`); Correctness has 26.
- Promoted specs: 7 → 6 (`recovery_header_size` leaves the list).

## Applied

- The two unlisted specs: their files `SPECS_FOR_HUMANS/Stability/TempFileBounds.lean` and
  `SPECS_FOR_HUMANS/Correctness/SearchPatterns.lean` and their wrappers in `PROOF/ViProofs/Specs/`
  are removed. The theorems stay (`Vi.TempFile.lineBlock_lt`, `Vi.TempFile.nleft_bounds`,
  `Vi.Regex.compile_unsupported`).
- The three specs that are SECONDARY now are in `SECONDARY_SPECS/RecoveryHeaderLayout.lean`
  (`recovery_header_size`) and `SECONDARY_SPECS/SavedLineTable.lean`
  (`line_table_image_read_back`, `table_saved_image_matches_model`). Their docstrings are the old
  ones without the first paragraph (the one `specs.csv` showed), as the other SECONDARY specs
  have none.
- `saved_line_table_reads_back` is proved as stated, by the new theorem
  `Vi.LineTab.ptrAt_ptrBytes_getD` (`PROOF/ViProofs/Lemmas/LineTab.lean`).
- These changes do not touch CODE.

## 15 December 2026

The six PRIMARY specs in "Line list editing" and "Marks" listed under "Kept as it is" above
now state their claims on `Vi.LineTab`. Their names start with `table_` in place of `model_`.
The two swaps restore the entire table. For insertion, the mark search compares the new
number as stored in four bytes, ignoring the flag used by `:g`. The model lemmas remain in
PROOF. The count stays at 27 PRIMARY and 17 SECONDARY, with eight PRIMARY now promoted.
The second reviewer went through them on 16 December: `spec-review-2-decisions.md`.

## 15 December 2026, three more PRIMARY specs in 1.0.3

Three Correctness specs were added after the six replacements.

- `stored_places_do_not_overlap` covers the calculation for any mix of lines and new
  table blocks. From any even start, each accepted range follows all earlier accepted
  ranges. From 4,096 they also leave the first 8,192 bytes free.
- `delete_steps_remove_exactly_the_lines` covers a nonempty run of lines with saving for
  Undo on and an entry for every line. After the previous save is cleared, Delete's
  steps keep the remaining lines in order. The removed entries follow them in order.
  The last line number falls by the number removed.
- `undo_steps_after_delete_restore` covers the same case with no lines added and the
  table and saved positions unchanged. Undo's steps restore the table as it stood just
  after the previous save was cleared. They also restore the old last line number.
  The first restored line is current before the final check.

The same version changed the editor for these proofs. The type of `getblock` requires a `CheckedPlace` on every WRITE request,
including continuations. `fileinit` sets the numbers of the first two table blocks.
For each additional table block, `synctmp` computes the block number from a checked
storage number.
Delete and Undo use the functions in `Vi.EditSteps`. We read in the code
that stored text enters a block only through `getblock` and which values the commands
supply. The proofs leave out actual writes, the clearing of the previous save and
the commands as a whole.

Four existing specs stay PRIMARY by promotion. The storage proof uses
`line_address_ranges_do_not_overlap` and `long_line_continues_in_next_block`.
The Delete proof uses `table_block_swap`. The Undo proof uses
`table_undo_of_delete_restores_lines_and_marks`. The Correctness README gives the reasons.

There are now 30 PRIMARY specs (Stability 1, Correctness 29), including 12 promoted,
and 17 SECONDARY specs. Review of all nine new or replaced statements is pending.

## 16 December 2026

The owner took `table_undo_of_delete_restores_lines_and_marks` off the list. It says nearly the same
as `undo_steps_after_delete_restore`, which is about the steps Undo takes, and the proof of that spec
uses it. So it is SECONDARY now (`SECONDARY_SPECS/SwapAndBack.lean`). Its name, statement and proof
did not change.

The owner also unlisted `recovery_header_roundtrip`, which the review of 14 December had kept. It
used a reader that takes the whole information block apart and that no program runs, and its
condition left out the block the running editor builds (it gives the name all 256 bytes). The six
specs about single fields are about the readers the recovery programs run, and stay. Five of them
are no longer promoted, because no other spec's proof uses them now. The theorem stays in PROOF
(`Vi.Header.decode_encode`).

There are now 28 PRIMARY specs (Stability 1, Correctness 27), including 6 promoted, and 18
SECONDARY specs. Review of the other eight new or replaced statements is pending
(the second reviewer did it later that day: `spec-review-2-decisions.md`).

The first paragraphs of 27 of the 28 PRIMARY specs (all but `table_open_slot`), the ones `specs.csv`
and the claims files show, were written again in shorter sentences: since 16 December the store asks
for one to three sentences that someone who has never programmed understands. No name, statement or
proof changed.
