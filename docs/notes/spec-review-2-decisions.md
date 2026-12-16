# Spec review of 16 December 2026: decisions

A second walk through eight PRIMARY specs of the group folder
`SRC/LEAN/SPEC/ViSpec/SPECS_FOR_HUMANS/Correctness/`: the five of `LineListEditing.lean`, the two
of `Marks.lean` and `stored_places_do_not_overlap` of `TempFileAddresses.lean`. **All are applied.**
"Reworded" means the docstring changes and the statement does not. No statement changed, no spec
was added, removed or moved, and `specs.csv` and `SPEC/Challenge` are regenerated.

## Reworded

- `delete_steps_remove_exactly_the_lines`: in the first paragraph, "one or more consecutive lines
  from line 1 through the last" becomes "one or more consecutive lines anywhere from line 1 through
  the last".
- `undo_steps_after_delete_restore`: the same word "anywhere" in the same phrase; and the last
  sentence of the first paragraph becomes two: "\"Before\" means after the lines saved for an
  earlier Undo were cleared. The command's final check of the current line is not included."
- `table_marks_follow_moved_and_inserted_lines`: in the first paragraph, "for runs from line 1
  through the last" becomes "for runs anywhere from line 1 through the last"; and "the new entry
  must differ from the mark's number, when first cut to its remainder on division by 4,294,967,296
  and then compared ignoring that flag" becomes "the entry stored for the new line must differ
  from the mark's number, again ignoring that flag".
- `table_marks_after_delete`: the first paragraph gets one more sentence after "which must have
  an entry for every line.": "This is how Delete sets lines aside when saving for Undo is on (read
  in the code, not proved here)."

## Kept as it is

- `table_block_swap`
- `table_open_slot`
- `table_insert_then_delete_restores`
- `stored_places_do_not_overlap`

## After the review

The store asks for one to three sentences in a description. To keep to that, the new sentences of
`undo_steps_after_delete_restore` and `table_marks_after_delete` are joined to the sentence before
them with a semicolon. No other word changed.
