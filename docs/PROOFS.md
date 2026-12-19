# Machine-checked proofs of lean-vi

Check with `SRC/scripts/proofs-check.sh`.  It
* builds the proof modules and the equivalence test `implequiv`;
* rejects `sorry`/`admit`/`axiom`/`native_decide` in the proof modules and
  `sorry`/`axiom`/`native_decide`/`unsafe`/`@[extern]` in the production modules
  inspected by the proof gate (`SRC/LEAN/CODE/Vi/CStr.lean`,
  `SRC/LEAN/CODE/Vi/Core/{Bytes,TempFile,StorePlace,LineTab,EditSteps}.lean`
  and `SRC/LEAN/CODE/Vi/ExTemp.lean`), and any
  `@[implemented_by]` there that is not in the allow-list
  `SRC/scripts/proofs-trusted.json` (empty);
* runs the equivalence test of the compiled code against the specifications
  (`SRC/LEAN/Tests/ImplEquiv.lean`: `LineTab` operations,
  `strlen`, `ccopyN`) and fails on a difference;
* runs `#print axioms` on every theorem in the proof modules and the production
  modules listed above. It accepts only `propext`, `Classical.choice` and `Quot.sound`.

Last run (version 1.0.3, Linux)

The gate reported `365 theorems checked (0 with forbidden axioms) / 72 functions
executed as proved (4 of them through a proved @[csimp] equation) / 0
functions executed through an unproved Lean implementation
(equivalence-tested) / 0 native` and `PROOFS OK`. The 365 comprise 274 lemmas,
46 spec proofs and 45 theorems in `CODE`. Two more theorems are in the unit test.
The gate counts definitions by name in the modules it checks. It counts names found
in the proof sources and definitions with a `@[csimp]` equation. It does not inspect
call sites. Only the unit test runs `TempFile.ptrBytes`.

## Specs

Every guarantee meant for readers is a *spec*: a
`def <name> : Prop` in `SRC/LEAN/SPEC/ViSpec/` with an English description,
proved in `SRC/LEAN/PROOF/ViProofs/Specs/`: by a wrapper of an existing
theorem, or, for a spec that states several facts about one subject, by the
tuple of the existing theorems, or, for the fifteen specs of 1.0.7, by proofs
written there. There are 43 PRIMARY specs (Stability 1, Correctness 42)
and 18 SECONDARY ones. All 43 PRIMARY specs concern routines the editor or its recovery
programs run. Thirteen also use definitions written only for the proofs. The Correctness
README lists those thirteen and explains the 6 promotions. The fifteen specs of the group
"Fixes of inherited bugs" (1.0.7) are proved in `SRC/LEAN/PROOF/ViProofs/Specs/FixesOfInheritedBugs.lean`
with lemmas in `SRC/LEAN/PROOF/ViProofs/Lemmas/Fix*.lean` and `Join.lean`; one of them
(`joined_text_has_no_left_over_bytes`) is a tuple of existing theorems.
`specs.csv` gives the English descriptions. `SRC/LEAN/SPEC/Challenge/` repeats the
PRIMARY claims without proofs. `SRC/LEAN/SPEC/DEPENDENCIES.md` gives the graph.
The category READMEs under `SRC/LEAN/SPEC/ViSpec/SPECS_FOR_HUMANS/` describe the open
obligations and what the proofs trust.
Security and Privacy have nothing proved.  The store's checks of the specs
are `SRC/packaging/check_axioms.py` and `SRC/TOOLS/SpecGraph.lean`.

## How each proved function reaches production

| route | functions | link between theorem and executed code |
| --- | --- | --- |
| **definition executed** | `pastTempEnd`, `CheckedPlace.block`, `TempFile.firstFree`, `TempFile.nextBlock` | `CODE/Vi/ExTemp.lean` uses the definitions in `CODE/Vi/Core/StorePlace.lean`. The proof of the check in a `CheckedPlace` is erased. |
| **definition executed** | `changeTail`, `scrapStartBlock`, `scrapMaxt`, `moveMarkTarget`, `backtabCol`, `ctrlTIndent`, `mapFrame`, `addCount`, `regbufStep`, `fixupRedraw`, `hupLine`, `partialWriteRefused`, `partReadStep`, `pageFwdRefused`, `pageBackRefused`, `vzopVisual`, `recoverLine`, `bset` (`CODE/Vi/Core/Fixes.lean`), `lcat`/`lcatRaw` (`CODE/Vi/Core/Bytes.lean`) | the `ViM` code of the editor and of `exrecover` calls these functions (since 1.0.7); the specs of the group "Fixes of inherited bugs" are about them. `pageFwdTarget`, `pageBackTarget` and `vzopCountAddr` are executed too but have no spec of their own. |
| **definition executed** | `EditSteps.deleteTable`, `deleteDol`, `deleteUnddel`, `deleteDot`, `undoAddedTable`, `undoAddedUnddel`, `undoAddedPos`, `undoSavedTable`, `undoSavedUndap1`, `undoSavedPos` | `CODE/Vi/ExCmdsub.lean` uses these functions from `CODE/Vi/Core/EditSteps.lean`. The proofs below cover particular combinations of the steps. |
| **definition executed** | `lineBlock`, `lineOff`, `blockStart`, `tlineNext`, `alignBlock`, `scanNul`, `scanEol(From)`, `leGet`, `lePut`, `sext`, `ptrAt`, `Header.timeOf/uidOf/flinesOf/savedfileOf/blockRawOf/blockOf`, `overlayCStr`, `padZero`, `cutOut`, `cget`, `cstrFrom`, `cstr`, the `Vi.LineTab` operations (`findLine` among them) | proof (the compiled code is the definition; Lean compiler trusted).  The line table the editor runs is `Vi.LineTab` (a `ByteArray` of 4-byte entries); the `Array Nat` definitions of `SPEC.ViSpec.Definitions.LineListModel` (namespace `Vi.LineTable`; the editor and its helpers do not run them) are its specification, and the link between the two is proved, one operation at a time, in `PROOF.ViProofs.Lemmas.LineTab` (report `docs/notes/worker-reports/s11-prf2.md` of the evidence repository) |
| **proved `@[csimp]` equation** | `TempFile.ptrBytes` (→ `ptrBytesImpl`, theorem `ptrBytes_eq_impl`; run only by the unit test `implequiv`: the editor writes pointer blocks with `Vi.LineTab.ptrBytes`, proved equal to it on the table's list view by `Vi.LineTab.ptrBytes_eq`, spec `table_saved_image_matches_model`), `Header.encode` (→ `encodeImpl`, theorem `encode_eq_impl`), `cstrlenFrom` (→ `cstrlenFromImpl`, 8 bytes per step, theorem `cstrlenFrom_eq_impl`), `ccopyN` (→ `ccopyNImpl`, block copy with `ByteArray.copySlice`, theorem `ccopyN_eq_impl`) | proof: the compiler substitutes the fast version only because the equation is a checked theorem |

No native code stands in for a proved definition (decision D-055 of the
evidence repository): the former C
replacements (`lv_lt_*`, `lv_cstrlen_from`) are deleted, `proofs-check.sh`
rejects any `@[extern]` in the listed production modules, and the allow-list of unproved
Lean implementations (`SRC/scripts/proofs-trusted.json`) is empty.  The two
`CODE/Vi/CStr.lean` equations stand in that module, right after their
definitions (the compiler applies a `@[csimp]` lemma to code compiled after
it, here and in every importing module).

## What is proved, and about what

The theorems below are about pure functions. The "covers" columns give context from
reading the code. The proofs do not establish which commands call these routines, what
arguments they pass or whether the hypotheses hold on each call. The table above records
which definitions have a proved `csimp` replacement. Some helper theorems and definitions
serve only the proofs or tests.

* **Line tables.** The editing and mark specs are stated directly on the editor's
  `Vi.LineTab` in `fendcore`. Their proofs can use the plain-list model
  (`Vi.LineTable` on `Array Nat`) through the equalities in
  `PROOF.ViProofs.Lemmas.LineTab`. The model also occurs in the storage specs
  and the unit test `implequiv`. The editor and recovery programs do not run it.
* **Some temp-file theorems are stated with definitions that no program
  runs** (`SRC/LEAN/SPEC/ViSpec/Definitions/`): `Header.decode` in
  `Header.decode_encode` (the helpers read single fields with `timeOf`,
  `uidOf`, …); `mkLine` in `mkLine_decode` and `decompose`; `fileOff` in
  `span_next`, `fileOff_mono`, `text_disjoint` and `ptrblock_disjoint` (the
  engine seeks to block `lineBlock p` and indexes it with `lineOff p`, in
  code that is not proved); and the constants `BUFSIZ` and `INCRMT` of
  `Definitions/TempFileModel.lean`.  These two are definitions of their own,
  not the editor's `Vi.BUFSIZ` and `Vi.INCRMT` (`CODE/Vi/G/Tune.lean`): the
  specs `line_address_ranges_do_not_overlap` and
  `long_line_continues_in_next_block` state as their first part that they are
  equal, and the theorem `nleft_bounds` is stated with the `BUFSIZ` of that file.  The
  functions these theorems are about (`Header.encode`, `lineBlock`,
  `lineOff`, `blockStart`, `tlineNext`, `alignBlock`) are run.
* **`Vi.TempFile.storedPlaces`** in `SPEC/ViSpec/Definitions/StoredPlaces.lean`
  models sequences of requests. It uses the editor's address calculations.
  No program runs the model.
* **`TempFile.ptrBytes`** (`ptrAt_ptrBytes`, `size_ptrBytes`) is a definition
  of `CODE/Vi/Core/TempFile.lean` that only the unit test `implequiv` runs.
  The editor writes pointer blocks with `Vi.LineTab.ptrBytes`, which is
  proved equal to it on the table's list view (`Vi.LineTab.ptrBytes_eq`, spec
  `table_saved_image_matches_model`); `exrecover` runs `ptrAt`.  The spec
  `saved_line_table_reads_back` (`Vi.LineTab.ptrAt_ptrBytes_getD`) puts the two
  together and is stated without `TempFile.ptrBytes`.
* **The wrapper `Regex.execute`** (`execute_matched_valid`) is a definition
  of `CODE/Vi/Core/Regex.lean` that no program calls.  The editor calls
  `Regex.regexec` with its own interrupt probe; the `_probe` theorems cover
  that call (section "Regex API").

The evidence repository describes the early extraction of pure functions from the
editor in `docs/notes/worker-reports/s2-proofs.md`. It reports comparisons on recorded
and random cases. The changes in 1.0.3 to storage and to Delete and Undo came later.
The proofs do not compare builds of the editor.

Proof modules (in `SRC/LEAN/PROOF/ViProofs/Lemmas/`): `Bytes.lean`,
`TempFile.lean`, `TempEnd.lean`, `LineTable.lean`, `Regex.lean`,
`LineTab.lean`, `EditSteps.lean` and `RegexProbe.lean`. The
`@[csimp]` equations of `CODE/Vi/CStr.lean` and their lemmas (namespace
`Vi.CStrImpl`) are in that production module itself.
The definitions that exist only to state theorems (`Vi.Header.WellFormed`,
`Vi.Header.decode`, `Vi.TempFile.mkLine`, `Vi.TempFile.fileOff`, the plain-list
model `Vi.LineTable.*` with `clr` and `Resolves`, `Vi.LineTab.toArray`,
`Vi.LineTab.Reachable`, `Vi.TempFile.StoreRequest` and `Vi.TempFile.storedPlaces`)
are in `SRC/LEAN/SPEC/ViSpec/Definitions/`.
Helper lemmas (list/array/bit arithmetic) are not listed individually.

### Recovery / temp-file codec (`CODE.Vi.Core.TempFile`)

| theorem | statement | hypotheses | covers |
| --- | --- | --- | --- |
| `Header.encode_size` | the header image has `sizeof(struct header)` = 2072 bytes | — | `synctmp` (ExTemp) writes `Header.encode` |
| `Header.timeOf_encode` | `H.Time` read back by the helpers equals the value written | `-2^63 ≤ Time < 2^63` | `synctmp`; `Exrecover.H_Time`, `Expreserve.H_Time` |
| `Header.uidOf_encode_mod` | `H.Uid` as the helpers read it is the value written modulo 2^32 | — (every integer) | `synctmp`; `H_Uid` (helpers' uid check); spec `recovery_header_user_id_read_back` |
| `Header.uidOf_encode` | `H.Uid` round trip | `0 ≤ Uid < 2^32` | same; used by `Header.decode_encode` |
| `Header.int32_toInt_emod`, `Header.uidOf_encode_int32` | a `Uid` written as a signed 32-bit number is read back as the same 32 bits without a sign | `Uid = u.toInt` for an `Int32` `u` | `synctmp` stores `(← Sys.getuid).toInt`; the helpers compare `H_Uid` with `(← Sys.getuid).toUInt32.toNat` (read in the code) |
| `Header.flinesOf_encode` | `H.Flines` round trip | `int` range | `synctmp`; `H_Flines` (listing, pointer count) |
| `Header.blockRawOf_encode`, `Header.blockOf_encode` | `H.Blocks[i]` round trip (bits / signed) | `i < 900`; `short` range for the signed form | `synctmp`; `Exrecover.blocksMasked`, `Expreserve.H_Blocks` |
| `Header.savedfileOf_encode` | `H.Savedfile` as the helpers read it (`strcmp`, `%s`) is the C string the editor stored | the 256-byte field contains a NUL (editor: names < `FNSIZE`) | `synctmp` (`savedfile_image`); `Exrecover.savedfile`, `Expreserve.H_Savedfile` |
| `Header.decode_encode` | `decode (encode h) = h` | `WellFormed h` (ranges of the C types, name < 256 bytes without NUL, 900 block entries in `short` range) | `synctmp` (`Header.encode`); no program runs `decode`, the helpers read single fields (rows above; field independence follows from the per-field theorems). The header `synctmp` encodes carries `Savedfile` as the raw 256-byte image, so it is not `WellFormed` |
| `ptrAt_ptrBytes`, `size_ptrBytes` | entry `k` of the pointer-block image `TempFile.ptrBytes ft a n` of a plain-list table reads back as the low 32 bits of table entry `a + k`; size `4n` | `k < n` | `Exrecover.lineAt` (`ptrAt`); `synctmp` writes `Vi.LineTab.ptrBytes`, equal to this image by `Vi.LineTab.ptrBytes_eq` |
| `leGet_lePut`, `size_lePut`, `cget_lePut_outside` | An in-bounds `n`-byte store reads back as `v` modulo `256^n`. The size and bytes outside the field are unchanged. | `off + n ≤ b.size` for `leGet_lePut` | `Exrecover.set_H_Flines`, `scrapbad` (lost-line pointers) |
| `lineBlock_eq`, `lineOff_eq` | arithmetic form of the address decomposition | — | `getblock`, `synctmp` |
| `lineBlock_lt`, `lineOff_lt`, `lineOff_even`, `nleft_bounds` | The block number is below 32,768. The offset is even and below 1,024. At least 1,026 bytes remain and `off + (BUFSIZ - off) = BUFSIZ`. | — | `getblock`, `getline`, `putline` |
| `mkLine_decode`, `decompose` | pointer codec: block / offset / mark bit are recovered; every address `< 2^25` is the encoding of its parts | block `< 32768`, offset even `< 1024`, bit `< 2` | `getblock` |
| `mark_bit_irrelevant` | setting/clearing the global-command bit never changes block or offset | `g < 2` | `getblock` on marked lines (`:g`) |
| `span_next`, `span_iter` | `blockStart p + k * INCRMT` gives block `lineBlock p + k` at offset 0. For one step the file offset is `fileOff p + (BUFSIZ - lineOff p)`. | `lineBlock p + k < 32768`, with `k = 1` for `span_next` | `getline`, `putline` |
| `tlineNext_eq`, `tlineNext_even` | `tlineNext` adds `len + 1` rounded up to even. An even starting number gives an even result. | `len + 2 < 2^31` | `putline` |
| `fileOff_mono` | The file offset grows by at least `q - p`. | even `p` and `q`, `p ≤ q < 2^25` | `putline`, `getblock` |
| `text_disjoint` | The `len + 1` bytes at `p` end before the first byte at `q`. | even `p` and `q`, `tlineNext p len ≤ q < 2^25` and `len + 2 < 2^31` | `putline`, `getblock` |
| `alignBlock_eq`, `ptrblock_disjoint` | The aligned block starts after the line at `p` and its end marker. The number one block further on points exactly 2,048 bytes later. | for the spacing, even `p` and `tl`, `len + 2 < 2^31`, `tlineNext p len ≤ tl` and `alignBlock tl + INCRMT < 2^25` | `synctmp` |
| `scanNul_spec`, `scanNul_eq` | the NUL scan of `getline` stops at the first NUL in `[i, lim)` (or `lim`) | `i ≤ lim` | `getline` |
| `scanEolFrom_spec` | the end-of-line scan stops at the first NUL/newline | — | `putline`, `YANKline` |
| `block_roundtrip` | Copying the line with `copySlice`, storing its NUL, then scanning with `scanNul` and extracting gives exactly the stored bytes, whatever the block held before. | the line fits the block (`len < nleft`), block buffer of size ≥ `off + nleft` | `putline` (`copySlice`, `set!`), `getline` (`scanNul`, `extract`) |

### The size check and accepted places (`CODE.Vi.Core.StorePlace`)

**What the type checks.** Version 1.0.1 added `Vi.pastTempEnd`. In 1.0.3 a `CheckedPlace`
is a storage number `p` with a proof of `pastTempEnd p = false`. The declaration in
`CODE/Vi/H/ExTemp.lean` requires this type for every WRITE request to `getblock`.
That includes the first block and every continuation in `putline`. A read takes a plain
natural number. `fileinit` sets the numbers of the first two table blocks. For each
additional table block, `synctmp` uses `CheckedPlace.block` to compute the block number
from the checked, aligned storage number.

**What the sequence proof covers.** The PRIMARY spec `stored_places_do_not_overlap`
uses `storedPlaces`. The model accepts a request if the starting storage number and the
numbers of all the blocks needed pass the editor's checks. It leaves out the limit of
900 block numbers in the information block.

From any even starting number, in any sequence of requests, each
accepted range starts after the last byte of every earlier accepted range. A refusal adds
no range. From `TempFile.firstFree` (4,096), all accepted ranges start at byte 8,192 or
later. The first 8,192 bytes remain reserved for the header and the first two table blocks.
In the table below, `p` is the free storage number before the request.

| Request | Space checks in the model | Accepted range and next number | Number after refusal |
| --- | --- | --- | --- |
| Line of `len` bytes | `p < 2^25`. Each block through the end marker must be below 32,760. | `len + 1` bytes at `fileOff p`. Continue at `tlineNext p len`. | `p` |
| New table block | `t = alignBlock p` must be below `2^25`. Its block number may be at most 32,760. | 2,048 bytes at `fileOff t`. Continue at `nextBlock t`. | `t` |

**What we read in the code.** In `CODE/Vi/ExTemp.lean` all stored line text enters a block
through a buffer from `getblock`. A failed request can have copied part of a line.
`synctmp` records the new block number before it checks whether it exceeds 32,760.
A later sync can use that number even after refusal. The proof leaves out these effects,
changes to the free number during a request and actual reads and writes. It does not show
that the running editor supplies the right numbers or follows the model.

The following lemmas are in `PROOF/ViProofs/Lemmas/TempEnd.lean`.

| theorem | statement | hypotheses | covers |
| --- | --- | --- | --- |
| `pastTempEnd_iff`, `pastTempEnd_eq`, `pastTempEnd_eq_false_iff` | the test is true exactly for the storage numbers `≥ 33554432` (2^25) | — | `putline`, `synctmp` |
| `pastTempEnd_iff_lineBlock_lt` | the test is true exactly when the block number worked out from the storage number is lower than the block the number stands for | — | same |
| `checked_line_address` | a number that passes is `< 2^25` and is the encoding of its parts, with nothing cut off; a line stored at it starts in the file at or after the end of a line stored earlier | for the last part: even addresses, `len + 2 < 2^31`, the number is at or after the next free place behind the earlier line | `putline` |
| `checked_continuation` | the blocks that continue a long line have the next block numbers without a wrap, and each starts where the bytes before it end | the line's number passes; the block and each continuation block is below `NMBLKS` | `putline` |
| `next_block_checked` | The next continuation passes `pastTempEnd`. Its block can still be 32,760, which `getblock` refuses. | The start passes and every block so far is below `NMBLKS`. | `putline` |
| `checked_line_length` | `len + 2 < 2^31`, the length bound for `tlineNext` | The start passes and every block through the end marker is below `NMBLKS`. | `putline` |
| `checked_pointer_block` | The aligned block starts after the line at `p` and its end marker. Its block number loses no bits. If the block number is at most `NMBLKS`, the number one block further on is below `2^25` and points exactly 2,048 bytes later. | `alignBlock tl` passes, `p` even, `len + 2 < 2^31` and `tlineNext p len ≤ tl` | `synctmp` |
| `checked_table_span` | Advancing past an aligned table block adds exactly 2,048 to the file offset. | The aligned start passes and its block number is at most `NMBLKS`. | `synctmp` |
| `storedPlaces_bounds` | Each accepted start is even, passes the check and is at least the initial number. For any two accepted ranges in order, the first offset plus its byte count is at most the second offset. | Even starting number | `stored_places_do_not_overlap`, first part |
| `storedPlaces_reserved` | Each accepted start lies beyond the reserved bytes. | Start at `firstFree`. | `stored_places_do_not_overlap`, second part |
| `lineBlock_blockStart`, `alignBlock_alignBlock` | rounding to a block boundary keeps the block, and rounding up twice is rounding up once | — | used above |

### Line table model (`SPEC.ViSpec.Definitions.LineListModel`)

The lemmas in `PROOF/ViProofs/Lemmas/LineTable.lean` describe operations on a plain list of
numbers in namespace `Vi.LineTable`. They remain available independently of the packed-table
proofs. The model's `clr` removes the flag used by `:g`, and `Resolves` means the first match
in lines 1 through `dol`.

| Model theorems | What they establish |
| --- | --- |
| `getD_reverseRange`, `size_reverseRange` | Reversal of a range ending at or before the table size. |
| `getD_rotate`, `rotate_eq`, `size_rotate` | The entry, concatenation and size laws for a swap of adjacent runs. |
| `rotate_rotate`, `rotate_involutive_step`, `undo_delete_table` | Swapping the exchanged runs back restores the list. A further swap gives the first result again. |
| `getD_openSlot`, `openSlot_eq`, `size_openSlot` | Opening a place inserts a zero and drops the entry at `top` when `rdot ≤ top < size`. |
| `getD_copyDown`, `size_copyDown` | For `p ≤ q < stop ≤ size` the run `q ..< stop` is copied to start at `p`, even when the runs overlap. |
| `delete_after_insert` | Opening a place, storing there and copying back restores the size and the entries strictly before `top`. |
| `getD_clearMarks`, `size_clearMarks` | Clearing the flag changes only the low bit in the selected range. |
| `findLine_eq_some`, `findLine_eq_none`, `findLine_of_resolves` | The first match gives the search result. With no match the search returns `none`. |
| `mark_survives_delete`, `mark_lost_delete`, `mark_restored_undo` | The search result for a first match outside the run set aside, a unique match inside it, and an original match after both swaps. |
| `mark_follows_move`, `mark_follows_append` | A unique match follows its entry through a swap or an insertion. For insertion the new number must differ after clearing the flag. |

### Compact line table (`CODE.Vi.Core.LineTab`, proofs in `PROOF/ViProofs/Lemmas/LineTab.lean`)

Five PRIMARY specs and one SECONDARY spec (the first in the table) describe individual
operations and combinations of operations on the editor's table of lines. Two more cover the steps in `Vi.EditSteps` below. The six use
theorems in `Vi.LineTab`. The search compares a fixed number
`v` to each entry rounded down to an even number, ignoring the flag used by `:g`.

| Spec | Theorems | Guarantee and conditions |
| --- | --- | --- |
| `table_undo_of_delete_restores_lines_and_marks` (SECONDARY) | `undo_of_delete_restores_table`, `mark_restored_undo` | For `1 ≤ a1 ≤ a2 ≤ dol < size`, moving the run behind the other lines and back restores the entire table. A search for `v` through `dol` that returned `some p` returns it again. |
| `table_block_swap` | `block_swap` | For `lo ≤ mid ≤ hi ≤ size`, exchanging the two adjacent runs preserves size, the order within each run and every outside entry. Either run may be empty. |
| `table_open_slot` | `open_slot` | For `rdot ≤ top < size`, the size stays fixed. A zero replaces entry `rdot`, the original entries from `rdot` up to but excluding `top` shift one place along and the old entry at `top` drops out. All other entries stay in place. |
| `table_insert_then_delete_restores` | `delete_after_insert` | For `rdot ≤ top < size`, opening a place at `rdot`, storing any number and copying back preserves size and restores all entries before `top`. When `rdot = top`, the copy still writes once at `top`. |
| `table_marks_follow_moved_and_inserted_lines` | `mark_follows_move`, `mark_follows_append` | A unique match in lines 1 through `dol` follows its line through a swap within those lines or an insertion at 1 through `dol + 1`. The table must contain these lines. Insertion also requires `dol < top < size` and a different new number after storage and removal of the flag. |
| `table_marks_after_delete` | `mark_survives_delete`, `mark_lost_delete` | For `1 ≤ a1 ≤ a2 ≤ dol < size`, move that run to the end and search only the rest. A first match before the run stays put and one after it moves down by its length. A unique match inside the run is lost. |

The proof of whole-table equality uses `cget_rotate` to track every byte, including any
trailing bytes too few for a complete entry. No alignment hypothesis is needed. The
entry proofs use the list view internally. For the first-match hypothesis,
`resolves_of_findLine` derives the model's `Resolves` from a successful packed search.
For insertion, `mark_follows_append_packed` accounts for the four-byte store. For example,
2 and 4,294,967,298 both store as 2, so comparing the incoming number before storage would
miss a possible match.

#### Delete and Undo steps (`CODE.Vi.Core.EditSteps`)

The two specs use the functions the editor calls. Their proofs are in
`PROOF/ViProofs/Lemmas/EditSteps.lean`. Both start with the table `t` left after clearing
the previous save, with saving for Undo on. Both require `1 ≤ a1 ≤ a2 ≤ dol < t.size`.
Here `dol` is the old last line. The chosen run has `n = a2 + 1 - a1` lines.

* `delete_steps_remove_exactly_the_lines` uses `Vi.EditSteps.delete_removes_range`.
  `deleteDol` gives `dol - n`. In `deleteTable` the lines before the run stay in place.
  The later lines move down by `n` positions. The removed entries follow them in order.
  The table keeps its size and the entries after the old last line. If `a2 = dol`,
  only the boundary changes.
* `undo_steps_after_delete_restore` uses `Vi.EditSteps.undo_restores_delete`.
  Take the unchanged table, last line, saved position and current line from the Delete
  steps. Set `unddol` to the old `dol`. Take `undap1 = undap2 = a1`, so there are no
  added lines. The steps for added lines and then saved lines restore `t` byte for byte.
  They give `saved.newdol = dol` and `saved.dot = a1`. The first restored line is current
  before the final check. The theorem says nothing about the values saved for another Undo.

We read in `CODE/Vi/ExCmds.lean` and `CODE/Vi/ExCmdsub.lean` how those inputs arise.
With `FIXUNDO` on, `squish` can overwrite entries after the last line and sets `unddol`
to the old `dol`. In `cmds_d`, `appendnone` follows `delete` and sets both ends of the
added range to `addr1`. The proofs assume the resulting inputs. They leave out `squish`,
the branch with saving off, Undo after added lines, moves, changes to mark numbers and
the command's final check of the current line.

#### Calls in the editor

The following calls on `fendcore` are read in `CODE/Vi/ExCmdsub.lean` and
`CODE/Vi/ExSubr.lean`. The table gives the arguments at the call sites. It leaves out
branch conditions and conversions of signed positions to natural numbers.

| Caller | Table routine and positions |
| --- | --- |
| `delete` | With saving on, `deleteTable` swaps at `a1`, `a2 + 1`, `dol + 1` if `a2 ≠ dol`. With saving off, `copyDown` copies from `addr2v + 1` to `addr1v` with stop `truedolN + 1`. |
| `undo` | For a non-move, `undoAddedTable` can swap at `undap1`, `undap2`, `tableDol + 1`. The restoring swap in `undoSavedTable` uses `unddel + 1`, `tableDol + 1`, `unddol + 1`. |
| `move1` | Depending on direction, `rotate` takes the local positions `adt ad1 ad2` or `ad1 ad2 adt` after the increments in that branch. |
| `append` | `openSlot` at `rdot` with the old `truedol + 1` as the end position, then `putmark rdot`. Its helper `putmk1` stores `n \|\|\| oldglobmk` at that position with `setIfInBounds`. |
| `squish` | `copyDown` from `unddol + 1` to `dol + 1` with stop `truedol + 1`. |
| `getmark` | `findLine` for the number read from `names`, from `one` through `dol`. |

The proofs leave open how commands choose these positions, whether separate calls use
corresponding bounds, how `putmk1` updates `names` and whether storage numbers are unique
in the running editor.

#### Storage, searches and the list view

The view `toArray` is defined in `SPEC/ViSpec/Definitions/LineTabView.lean`. The proofs
below connect the packed operations to the model and the recovery reader.

| theorem | statement | hypotheses | spec that wraps it |
| --- | --- | --- | --- |
| `ptrAt_ptrBytes_getD` | `ptrAt (LineTab.ptrBytes t a n) k = t.getD (a + k) 0`: the bytes `synctmp` lays out, read with the reader of `Exrecover.lineAt`, are the table's entries | `k < n` | `saved_line_table_reads_back` (PRIMARY) |
| `toArray_rotate`, `toArray_reverseRange`, `toArray_openSlot`, `toArray_copyDown`, `toArray_copyAsc`, `toArray_copyDesc`, `toArray_clearMarks` | each block operation gives, read with `toArray`, the same operation of the model: `(rotate t lo mid hi).toArray = LineTable.rotate t.toArray lo mid hi`, and likewise for the other six | — | `table_block_operations_match_model` (PRIMARY) |
| `findMarked_eq`, `findLine_eq` | the two searches return what the model's searches return on `t.toArray` | — | `table_searches_match_model` (PRIMARY) |
| `get!_eq`, `toArray_push_of_reachable`, `toArray_single`, `toArray_lt` | `t.get! i = t.toArray.getD i 0`; `(t.push v).toArray = t.toArray.push (v % 2^32)`; `(single v).toArray = #[v % 2^32]`; every entry of `t.toArray` is below `2^32` | for `push` only: `Reachable t` (built from `empty`/`single` by the table's operations; not proved for the editor's table) | `table_reads_and_appends_match_model` (PRIMARY) |
| `rd_wr_self`, `rd_wr_other` | a 4-byte store followed by a load gives `v % 2^32`; a store does not change an entry it does not overlap | the entries lie inside the byte array | `table_entry_store_and_read` (PRIMARY) |
| `ptrBytes_eq` | `LineTab.ptrBytes t a n = TempFile.ptrBytes t.toArray a n` | — | `table_saved_image_matches_model` (SECONDARY) |
| `getD_toArray` | `t.toArray.getD i d = t.getD i d` | — | `table_entry_read_matches_model` (SECONDARY) |
| `toArray_setIfInBounds`, `toArray_set!`, `toArray_modify` | At an existing index `i` of the model, `setIfInBounds` and `set!` store `v % 2^32` and `modify` applies `fun x => f x % 2^32`. An index outside the table leaves the table unchanged. | — | `table_set_if_in_bounds_matches_model`, `table_set_matches_model`, `table_modify_matches_model` (SECONDARY) |

### Byte buffers (`CODE.Vi.CStr`, `CODE.Vi.Core.Bytes`)

| theorem | statement | hypotheses | covers |
| --- | --- | --- | --- |
| `cstrlenFrom_eq`, `cstrlenFrom_spec`, `cstrlenFrom_le_size` | `strlen` stops at the first NUL (end of buffer counts as NUL) | `i ≤ b.size` for `cstrlenFrom_le_size` | `cstrlenFrom`, `cstrFrom`, `cstr`, `strend`, `lcpy`, `lcat` (everywhere) |
| `cstrlenFrom_eq_impl` (`@[csimp]`, in `CODE/Vi/CStr.lean`) | the word scan computes `strlen`: `@cstrlenFrom = @cstrlenFromImpl`; key lemmas `CStrImpl.word8_test` (SWAR test `== 0` ⇒ the eight bytes are non-NUL), `wordScan_eq`, `tailScan_eq`, `slowLen_eq` | — | every `cstrlenFrom` call (compiled code) |
| `ccopyN_eq_impl` (`@[csimp]`, in `CODE/Vi/CStr.lean`) | the block copy equals the byte loop: `@ccopyN = @ccopyNImpl`; key lemmas `CStrImpl.size_cset`/`cget_cset`, `size_ccopyN`/`cget_ccopyN`, `size_czeroFill`/`cget_czeroFill`, `size_copySlice`/`cget_copySlice` (any range starting inside the destination) | — | the copy loops of `dosub`/`place` (ex_re.c) |
| `cstrFrom_size`, `cstrFrom_getElem`, `cget_cstrFrom`, `cstr_of_no_nul` | the C string view of a buffer; `cstr` is the identity on NUL-free strings | `i ≤ size` | same |
| `cget_set!` | An in-bounds store sets that byte and leaves the others unchanged. An out-of-bounds store changes nothing. | — | all `set!` stores |
| `size_copySlice`, `cget_copySlice` | splice law of `copySlice`: inside the target range bytes come from the source, outside unchanged | ranges inside both buffers | `putline`, `blkio`, `readInto`, `YANKline`, `overlayCStr` … |
| `cget_extract`, `cget_append` | bytes of `extract` and `++` | `j ≤ size` for `extract` | everywhere |
| `size_overlayCStr`, `cget_overlayCStr` | a store into `linebuf` writes the string and its NUL from offset 0 and leaves every byte behind the terminator unchanged | — | `LineBuf.set/modify/swap` (G/Ex): the `linebuf` stores made through these three, maintaining `linebuf.mem`; the ragged put (`ExCmdsub.linebufSetMem`, in `pragged`) replaces the image itself and does not go through `overlayCStr` |
| `cstr_overlayCStr` | the C string of `linebuf.mem` after a store is the stored value | value without NUL | same |
| `size_padZero`, `cget_padZero` | growing the image adds only NUL bytes | — | `overlayCStr` |
| `size_cutOut`, `cget_cutOut` | `CP(linebuf+dst, linebuf+src)` keeps the first `dst` bytes and appends `src ..< e` | `dst ≤ size`, `src ≤ e ≤ size` | `ExVops.lbCP` |
| `extract_split` | split/concat: `b[0,i) ++ b[i,size) = b` | `i ≤ size` | specification lemma for the above |

### Regex API (`CODE.Vi.Core.Regex`)

`validMatch_whole`, `validMatch_group`, `regexec_matched_valid`,
`regexec_whole`, `regexec_group`, `execute_matched_valid`,
`compile_unsupported`: reported match spans lie inside the subject buffer
(at most `subject.size`; not necessarily inside the C string that starts at
`start`), are ordered, and group spans lie inside the whole match; unsupported flags are
rejected.  `regexec_matched_valid`, `regexec_whole` and `regexec_group` are
stated for `regexec` with its default interrupt probe, `execute_matched_valid`
for the wrapper `Regex.execute` (which also uses the default probe; no
program calls the wrapper).
`regexec_matched_valid_probe`, `regexec_whole_probe` and
`regexec_group_probe` (`PROOF/ViProofs/Lemmas/RegexProbe.lean`)
state the same for every interrupt probe, and so cover the editor's call
`Regex.regexec … Sys.sigPeek` in `CODE/Vi/ExRe.lean` (`execute_regexec`,
used by `ExRe.execute` → `loc1`, `loc2`, `braslist`, `braelist` indexing
`linebuf`).
`regexec_whole_present` (same file, with its helpers `size_fill_ge`,
`regexecCore_matched_size` and `regexec_matched_core`) adds that a match
reported to a caller that asked for at least one span (`0 < nmatch`) has its
whole-match span in slot 0: both success paths of `regexecCore` fill the
result up to `nmatch` entries, and `validMatch` rejects an empty first entry.
`ExRe.execute` asks for `nsub + 1` spans, so this is the fact behind its
"not reachable" branch for a match without a whole-match span; the link to
that call is read in the code, as for the other regex theorems.

## Trusted, not proved

* The Lean compiler, runtime and core library (including the compiled
  implementations of `Array`/`ByteArray` primitives, which must agree with
  their logical definitions), the C compiler.
* The native adapter `SRC/NATIVE/lvplat.c` (termios, signals,
  processes, files, locale, terminfo access) and the system libraries it
  uses (glibc, libtinfo), the OS, the filesystem, the terminal.
* All `partial`/`IO` engine code (`CODE/Vi/*.lean` outside `CODE/Vi/Core`): the command
  loops, the block cache of `getblock`/`blkio`, `getline`/`putline` across
  several blocks, the reads and writes of Undo's saved positions,
  `putmk1`'s update of `names[]` and the helpers' I/O. The differential
  corpus compares behaviour with the reference on recorded cases.
* The regex engines (`CODE/Vi/Core/Regex/{Nfa,Dfa,Parse,Bracket}.lean`, `partial`).

## Explicitly not proved

* No end-to-end equivalence between lean-vi and the reference
  (that would need a formal model of the C program and its environment and
  a refinement argument).  Compatibility evidence is the differential corpus.
* Which calls commands make, the positions they use and whether they always satisfy
  the hypotheses (for example, `1 ≤ a1 ≤ a2 ≤ dol < size`, unique line addresses
  or lines shorter than a block for `block_roundtrip`). No theorem covers Delete,
  Undo, Move or a jump to a mark as a whole.
* No claim that undo restores the whole editor state, that failed commands
  leave state unchanged, or that saving preserves every byte (`full-vi-lean-plan/PLAN.md` §4 of the evidence repository): the
  Undo steps restore the table and last line number under the conditions above.
  They also give the current line before the command's final check.
* The multi-block text round trip (`getline` of a line spanning several
  blocks): only its ingredients are proved (`span_next`/`span_iter`,
  `block_roundtrip`, `text_disjoint`).
* `Exrecover.getblock` (Int32 arithmetic) and the reads of `getline` and `scrapbad` are not
  proved. Since 1.0.7 `getline` copies the line with `recoverLine` and `scrapbad` computes its
  start block and `maxt` with `scrapStartBlock` and `scrapMaxt`, which the group "Fixes of
  inherited bugs" covers; that they are called with the right blocks and values is read in the
  code.
