# Spec review: decisions

Decisions of the owner's review of the PRIMARY specs (14 December 2026). **All are applied**, in
one change: specs, proof wrappers, READMEs, `specs.csv`, the dependency graph. What was checked
after the change is at the end.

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
  table's entries. Proof still to be written and compiled (expected from `ptrBytes_eq`,
  `ptrAt_ptrBytes`, `getD_toArray`, `getD_lt`).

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
  detail…" paragraphs are removed. (Not applied yet: it goes in with the merge.)

## Kept as it is

Statement and docstring unchanged; not demoted.

- `recovery_header_roundtrip`
- `recovery_header_time_read_back` (a rewording was approved and then withdrawn, so that the
  field specs of the information block read alike)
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
- Checked on macOS after the change: `lake build SPEC PROOF`; the dependency graph
  (`SpecGraph.lean` exits 0: 44 specs, 27 PRIMARY, 6 of them promoted, 17 SECONDARY);
  `make_specs_csv.py --check`; `check_axioms.py` (27 specs, standard axioms only); and, of
  `SRC/scripts/proofs-check.sh`, the check of forbidden constructs and the `#print axioms` stage
  (335 theorems, none with another axiom).
- Not run: the unit test `implequiv` and so the proof gate as a whole (the executables link on
  Linux only). CODE is unchanged, so the executables and the test evidence are not affected.
