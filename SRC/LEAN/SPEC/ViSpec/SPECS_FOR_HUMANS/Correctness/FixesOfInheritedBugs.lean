import CODE.Vi.Core.Bytes
import SPEC.ViSpec.Definitions.OriginalRoutines
import SPEC.ViSpec.Definitions.TempFileModel
import SPEC.ViSpec.Definitions.FixModels
import CODE.Vi.Core.Fixes
import CODE.Vi.Core.StorePlace

/-!
# Fixes of bugs inherited from the original

lean-vi does what the original editor does, bugs included, except where it differs on purpose.
Some of these differences fix bugs of the original. Each spec of this group is about the routine
that holds such a fix: what it guarantees, and where it still does what the original did. That the editor calls the routine with its current
values is read in the code, not proved.
-/

namespace ViSpec
open Vi

/-- PRIMARY SPEC
The check the editor makes before it stores a line in its scratch file (the file that holds
your text while you edit) refuses exactly the storage numbers of 33,554,432 and more; a line's
storage number gives its place in that file, and its block is that number divided by 1,024.
These are exactly the numbers for which the original's block formula, which lean-vi also uses and
which counts blocks only up to 32,767 and then starts again at 0, gives a smaller block than the
true one; the original then stored such a line over earlier text. This is about the check and the calculation; the
writing itself is not proved.

Fixed in lean-vi 1.0.1, decision D-075; README "Since 1.0.1: an overflowing scratch file stops with an error".

The statement is the conjunction of 2 parts:
1. `pastTempEnd p` is true exactly when `33554432 ≤ p`.
2. `pastTempEnd p` is true exactly when `lineBlock p < p / INCRMT`.
-/
def long_line_check_fires_exactly_past_the_end : Prop :=
  (∀ p : Nat, pastTempEnd p = true ↔ 33554432 ≤ p) ∧
  (∀ p : Nat, pastTempEnd p = true ↔ TempFile.lineBlock p < p / INCRMT)


/-- PRIMARY SPEC
In a model of the reads that fill the editor's buffer (the text you are editing) from a file,
whose decisions are made by the editor's own routines, a write other than an append is refused
exactly when it goes to the same file as the last read (the same device and the same file number on it) and
that read stopped with an error after the file was opened, so that the buffer holds only part of
the file; an append is never refused, and neither is any write when the last read went to the
end. The original let `:w!` replace such a file with the part it had read. That the model
follows the editor's steps is checked by reading the program, not proved.

Fixed in lean-vi 1.0.6, decision D-083; README "Since 1.0.6: no `:w!` over an incomplete file".

The statement: for every list of read outcomes `edits`, every write kind `c` and every target
`t` (none if the target does not exist), `partialWriteRefused c` applied to the value the steps
of `edits` leave in `partread` is `c != 2 && t.isSome && t == incompleteFile edits`.

`c = 2` is `:w>>`. That `rop` takes these steps, that no other code changes `partread`, and that
`wop` refuses with "Buffer incomplete" when `partialWriteRefused` is true is read in the code
(`CODE/Vi/ExIo.lean`), not proved.
-/
def no_write_over_a_partly_read_file : Prop :=
  ∀ (edits : List EditOutcome) (c : Int) (t : Option (Nat × Nat)),
    partialWriteRefused c ((edits.flatMap editEvents).foldl partReadStep none) t =
      (c != 2 && t.isSome && t == incompleteFile edits)


/-- PRIMARY SPEC
When the connection to the terminal is lost while you type in a line, the editor's routine that
chooses what to store is given the text before the cursor, what you typed and the rest of the
line (checked by reading the program, not proved). It picks all three if they fit in the given
space with 2 bytes to spare, otherwise the line without what you typed if that fits with the same
2 bytes to spare, otherwise nothing; whatever it picks leaves those 2 bytes. The original's recovery
copy had the line only as it was last stored.

Fixed in lean-vi 1.0.2, decision D-076; README "Since 1.0.2: the line you are changing is stored at a hangup".

The statement is the conjunction of 4 parts: a stored line leaves room for 2 bytes; the whole
line is stored when it fits; the line without the typed text when only that fits; nothing when
neither fits. That the three pieces are the ones on the screen is read in the code.
-/
def hangup_line_keeps_what_you_typed : Prop :=
  (∀ (pre typed tail : ByteArray) (n : Nat) (l : ByteArray),
     hupLine pre typed tail n = some l → l.size + 2 ≤ n) ∧
  (∀ (pre typed tail : ByteArray) (n : Nat), (pre ++ typed ++ tail).size + 2 ≤ n →
     hupLine pre typed tail n = some (pre ++ typed ++ tail)) ∧
  (∀ (pre typed tail : ByteArray) (n : Nat), n < (pre ++ typed ++ tail).size + 2 →
     (pre ++ tail).size + 2 ≤ n → hupLine pre typed tail n = some (pre ++ tail)) ∧
  (∀ (pre typed tail : ByteArray) (n : Nat), n < (pre ++ tail).size + 2 →
     hupLine pre typed tail n = none)


/-- PRIMARY SPEC
In a model of Ctrl-F (with more than 2 lines on the screen) and of the repeated tries of Ctrl-B in
visual mode, whose decisions are made by the editor's own routines, the editor's working copy of
a line still holds the current line after the command if it did before, whatever the lines,
screen row and number of tries. With the original's checks (none before a try of Ctrl-B), the
same model can end with the current line moved and the old line's text in the working copy; in a
test, the original's next change then saved that text over the new line. That the model follows
the editor's steps is checked by reading the program, not proved; open mode is not covered.

Fixed in lean-vi 1.0.3, decision D-077; README "Since 1.0.3: saving after paging in visual mode".

The statement is the conjunction of 4 parts:
1. For every state `s` with `s.held = s.dot`, `pageFwdModel pageFwdRefused` gives a state whose
   `held` equals its `dot`.
2. The same for `pageBackModel pageBackRefused`, for every list of rounds.
3. With the original's test `addr > dol`, some `s` with `s.held = s.dot` gives a state where they
   differ.
4. With no test, as in the original's Ctrl-B loop, the same.

The model (`ViSpec.pageFwdModel`, `ViSpec.pageBackModel`) takes every decision with the editor's
own routines; that it follows the steps of `vmPageFwd`, `vmPageBackLoop`, `vzop` and `vjumpto`
is read in the code, not proved. Open mode is not covered: there `vzop` always jumps.
-/
def paging_keeps_the_current_line_in_the_buffer : Prop :=
  (∀ (s : LineHeld) (addr : Int) (negative : Bool) (zero one dol : Int) (tildeRow : Bool)
     (landing : Int), s.held = s.dot →
     (pageFwdModel pageFwdRefused s addr negative zero one dol tildeRow landing).held =
       (pageFwdModel pageFwdRefused s addr negative zero one dol tildeRow landing).dot) ∧
  (∀ (s : LineHeld) (addr odot zero one dol : Int) (tildeRow : Bool) (rounds : List (Int × Int)),
     s.held = s.dot →
     (pageBackModel pageBackRefused s addr odot zero one dol tildeRow rounds).held =
       (pageBackModel pageBackRefused s addr odot zero one dol tildeRow rounds).dot) ∧
  (∃ (s : LineHeld) (addr : Int) (zero one dol : Int) (tildeRow : Bool) (landing : Int),
     s.held = s.dot ∧
     (pageFwdModel (fun a d _ => decide (a > d)) s addr false zero one dol tildeRow landing).held ≠
       (pageFwdModel (fun a d _ => decide (a > d)) s addr false zero one dol tildeRow landing).dot) ∧
  (∃ (s : LineHeld) (addr odot zero one dol : Int) (tildeRow : Bool) (rounds : List (Int × Int)),
     s.held = s.dot ∧
     (pageBackModel (fun _ _ _ _ => false) s addr odot zero one dol tildeRow rounds).held ≠
       (pageBackModel (fun _ _ _ _ => false) s addr odot zero one dol tildeRow rounds).dot)


/-- PRIMARY SPEC
The recovery program's routine that reads a line gives exactly the bytes from the line's start up
to its end mark (a zero byte), block after block (a block is 2,048 bytes of the file), however
long the line is, as far as the blocks it is given reach; the end of a block shorter than 2,048
bytes counts as the end mark. The original copied the line into a buffer of 4,096 bytes without a
check, so a longer line ran past it. That the program reads blocks until one holds the end mark
and passes them all is checked by reading the program, not proved.

Fixed in lean-vi 1.0.0 (never copied); helpers-port.md UB-4.

The statement: for every way `blockAt` of finding the blocks, line address `tl` and number of
blocks `fuel`, the bytes of `recoverLine blockAt tl fuel` are the bytes of
`recoveryBytes blockAt tl fuel` up to the first 0.

The recovery program reads blocks until one holds the line's end and passes their number as
`fuel` (read in the code: `getline` in `CODE/Vi/Exrecover.lean`).
-/
def recovered_line_is_complete : Prop :=
  ∀ (blockAt : Nat → ByteArray) (tl fuel : Nat),
    (recoverLine blockAt tl fuel).toList = (recoveryBytes blockAt tl fuel).takeWhile (· ≠ 0)


/-- PRIMARY SPEC
When the recovery program looks for the end of the text in a scratch file, its routines start at
or after the block that holds the file's last byte, never after block 32,767, and at 32,767 if
that block lies further on; for files under 33,554,432 bytes they start where the original's formula does, and for files of
33,554,432 bytes or more the original could start before the end of the text. From the block where the
search finds the last zero byte, and that byte's position, they work out the last valid storage
number (a line's place in the file) so that every line starting in that block at or before that
position counts as valid (lines start at even numbers, checked by reading the program). That number is never below what
the original's formula gives, and equals it in even-numbered blocks or when the position is below
1,024.

Fixed in lean-vi 1.0.3, decision D-077; README "Since 1.0.3: recovering lines reported as lost".

The statement is the conjunction of 6 parts, for a block number `bno ≤ BLKMSK` and a position
`cnt < BUFSIZ` in parts 4 to 6:
1. `scrapStartBlock size ≤ BLKMSK`.
2. For `size > 0`, `scrapStartBlock size` is at least `min ((size - 1) / BUFSIZ) BLKMSK`, the
   block of the last byte.
3. For `size < 33554432` it equals the original's `((size >>> SHFT ||| (BNDRY - 1)) >>> OFFBTS) &&& BLKMSK`.
4. Every even `p` with `p >>> OFFBTS = bno` and `lineOff p ≤ cnt` is at most `scrapMaxt bno cnt`.
5. The original's value `((bno <<< OFFBTS) ||| (cnt >>> SHFT)) &&& 0xFFFFFFFE` is at most `scrapMaxt bno cnt`.
6. If `cnt < 1024` or `bno` is even, the two are equal.

The search goes down from the start block to the last block with a zero byte (read in the code:
`scrapbad` in `CODE/Vi/Exrecover.lean`). Lines past the value of part 4 are reported as lost.
-/
def recovery_finds_the_end_of_the_text : Prop :=
  (∀ size : Nat, scrapStartBlock size ≤ TempFile.BLKMSK) ∧
  (∀ size : Nat, 0 < size → min ((size - 1) / BUFSIZ) TempFile.BLKMSK ≤ scrapStartBlock size) ∧
  (∀ size : Nat, size < 33554432 → scrapStartBlock size =
     (((size >>> TempFile.SHFT) ||| (TempFile.BNDRY - 1)) >>> TempFile.OFFBTS) &&& TempFile.BLKMSK) ∧
  (∀ bno cnt p : Nat, bno ≤ TempFile.BLKMSK → cnt < BUFSIZ → p % 2 = 0 →
     p >>> TempFile.OFFBTS = bno → TempFile.lineOff p ≤ cnt → p ≤ scrapMaxt bno cnt) ∧
  (∀ bno cnt : Nat, bno ≤ TempFile.BLKMSK → cnt < BUFSIZ →
     ((bno <<< TempFile.OFFBTS) ||| (cnt >>> TempFile.SHFT)) &&& 0xFFFFFFFE ≤ scrapMaxt bno cnt) ∧
  (∀ bno cnt : Nat, bno ≤ TempFile.BLKMSK → cnt < BUFSIZ → (cnt < 1024 ∨ bno % 2 = 0) →
     scrapMaxt bno cnt = ((bno <<< TempFile.OFFBTS) ||| (cnt >>> TempFile.SHFT)) &&& 0xFFFFFFFE)


/-- PRIMARY SPEC
When the editor moves a range of lines at or after line 0 (the place before the first line), the
line its routine picks to mark next to them is never before line 0, where the original could read
before the start of its table of lines. Every move other than the one from line 0 through the
current line gets a line to mark, the one the original's code picks: the line before the range if the
range ends at the current line, otherwise the line after it. The editor refuses the move from
line 0 through the current line (checked by reading the program).

Fixed in lean-vi 1.0.3, decision D-078; README "Since 1.0.3: moving from line 0".

The statement is the conjunction of 2 parts:
1. If `z ≤ a1`, `z ≤ a2` and `moveMarkTarget a1 a2 dot z = some x`, then `z ≤ x`.
2. Unless `a2 = dot` and `a1 = z`, the result is `some` of the original's `if a2 = dot then a1 - 1 else a2 + 1`.
-/
def move_marks_no_line_before_the_table : Prop :=
  (∀ a1 a2 dot z x : Nat, z ≤ a1 → z ≤ a2 → moveMarkTarget a1 a2 dot z = some x → z ≤ x) ∧
  (∀ a1 a2 dot z : Nat, ¬(a2 = dot ∧ a1 = z) →
     moveMarkTarget a1 a2 dot z = some (if a2 = dot then a1 - 1 else a2 + 1))


/-- PRIMARY SPEC
With a shift width above zero, the editor's routine for the backward step (used by Ctrl-D,
checked by reading the program) goes from a column above 0 to the last multiple of the width
before it, and from any other column to column 0; its routine for Ctrl-T goes from a column of 0
or more to the next multiple above it. With a width of zero, where the original divided by zero
and crashed, the Ctrl-T routine keeps the column, and the backward step keeps a column of 0 or
more and turns a negative one into 0. Negative widths are not covered.

Fixed in lean-vi 1.0.4; README "Since 1.0.4: a shift width of zero".

The statement is the conjunction of 5 parts, for whole numbers: `backtabCol sw i` is
`sw * ((i - 1) / sw)` for `sw > 0` and `i > 0`, and 0 for `sw > 0` and `i ≤ 0`;
`ctrlTIndent sw c` is `sw * (c / sw + 1)` for `sw > 0` and `c ≥ 0`; `backtabCol 0 i` is
`max 0 i`; `ctrlTIndent 0 c` is `c`.
-/
def shift_width_steps_to_the_tab_stops : Prop :=
  (∀ sw i : Int, 0 < sw → 0 < i → backtabCol sw i = sw * ((i - 1) / sw)) ∧
  (∀ sw i : Int, 0 < sw → i ≤ 0 → backtabCol sw i = 0) ∧
  (∀ sw c : Int, 0 < sw → 0 ≤ c → ctrlTIndent sw c = sw * (c / sw + 1)) ∧
  (∀ i : Int, backtabCol 0 i = max 0 i) ∧
  (∀ c : Int, ctrlTIndent 0 c = c)


/-- PRIMARY SPEC
The check the editor makes before it stores a `:map` or `:ab` entry passes exactly when the left
side (the keys to map) has at most 216 bytes and the right side (what they stand for), if there is
one, at most 104; when it fails, the editor refuses the entry with "Too much macro text" (checked
by reading the program). When it passes, storing the entry the way the original's code does (the left side from byte 0,
the right side from byte 112) in an area of 224 zero bytes needs no more room and leaves bytes
216 to 223 at zero; in the original, a check value lies there that stops the program when it
changes, as it did with longer entries (checked by reading the original's code).

Fixed in lean-vi 1.0.4; README "Since 1.0.4: long mappings and abbreviations".

The statement is the conjunction of 2 parts:
1. The flag of `mapFrame l r` is false exactly when `l.size ≤ 216` and every right side `x` has `x.size ≤ 104`.
2. Then the area `(mapFrame l r).1` has 224 bytes and bytes 216 to 223 are 0.

When the check fails, the editor refuses the entry with "Too much macro text" and keeps its
tables as they were (read in the code: `addmacChecked` in `CODE/Vi/ExCmdsub.lean`). In the
original's memory, byte 216 is the first byte of a check value that is zero, and bytes 217 to
223 are its other bytes (the frame as `mapcmd` lays it out, read in the code).
-/
def mapping_check_passes_exactly_for_short_sides : Prop :=
  (∀ (l : ByteArray) (r : Option ByteArray),
     (mapFrame l r).2 = false ↔ (l.size ≤ 216 ∧ ∀ x, r = some x → x.size ≤ 104)) ∧
  (∀ (l : ByteArray) (r : Option ByteArray), (mapFrame l r).2 = false →
     (mapFrame l r).1.size = 224 ∧ ∀ j : Nat, 216 ≤ j → j < 224 → (mapFrame l r).1[j]! = 0)


/-- PRIMARY SPEC
When the editor adds a count to a number of lines to scroll, its routine never gives more than 2,147,483,647, where the original's sum overflowed and became
negative. With a count and a number of lines of zero or more the result is never negative, and
when the sum is at most 2,147,483,647, the result is the sum.

Fixed in lean-vi 1.0.4; README "Since 1.0.4: scrolling and paging with large counts".

The statement is the conjunction of 3 parts: `addCount c l ≤ 2147483647`; `0 ≤ addCount c l`
for `0 ≤ c` and `0 ≤ l`; `addCount c l = c + l` when `c + l ≤ 2147483647`.
-/
def scroll_count_does_not_wrap : Prop :=
  (∀ c l : Int, addCount c l ≤ 2147483647) ∧
  (∀ c l : Int, 0 ≤ c → 0 ≤ l → 0 ≤ addCount c l) ∧
  (∀ c l : Int, c + l ≤ 2147483647 → addCount c l = c + l)


/-- PRIMARY SPEC
When the editor's routine adds a piece of text to the text in a buffer (a storage area) of a given
size, and that text ends inside the buffer, the result read up to its end mark (a zero byte) is
exactly the old text followed by as much of the new piece as fits, keeping one byte for the end
mark. In every case, nothing from the buffer's end on changes. If the buffer starts empty, the result is the same as that of a copy of the original routine; with other text, the original could put the end
mark too far, after bytes of earlier text.

Fixed in lean-vi 1.0.6, decision D-084; README "Since 1.0.6: no text left over from earlier lines", item 1.

The statement is the conjunction of 3 parts, in this order:
1. If `cstrlenFrom img 0 < n`, then `cstr (lcatRaw img src n)` is `cstr img` followed by the
   first `n - 1 - cstrlenFrom img 0` bytes of `cstr src` (all of them if it is shorter).
2. Byte `j` of `lcatRaw img src n` is byte `j` of `img` for every `j ≥ n`.
3. If `cstrlenFrom img 0 = 0`, then `lcatRawOriginal img src n = lcatRaw img src n`.
-/
def joined_text_has_no_left_over_bytes : Prop :=
  (∀ (img src : ByteArray) (n : Nat), cstrlenFrom img 0 < n →
     cstr (lcatRaw img src n) = cstr img ++ (cstr src).extract 0 (n - 1 - cstrlenFrom img 0)) ∧
  (∀ (img src : ByteArray) (n j : Nat), n ≤ j → cget (lcatRaw img src n) j = cget img j) ∧
  (∀ (img src : ByteArray) (n : Nat), cstrlenFrom img 0 = 0 →
     lcatRawOriginal img src n = lcatRaw img src n)


/-- PRIMARY SPEC
When the editor changes text across several lines, its routine that takes the rest of the last
line gives that line's text from the cursor on, and nothing if the cursor is past the line's end;
it never takes bytes from beyond the line's end mark (a zero byte), as the original could. While the cursor is at or before the end of the line, it gives what the original's code takes.

Fixed in lean-vi 1.0.6, decision D-084; README "Since 1.0.6: no text left over from earlier lines", item 2.

The statement is the conjunction of 2 parts:
1. `changeTail lb wc` is `(cstr lb).extract wc (cstrlenFrom lb 0)`.
2. If `wc ≤ cstrlenFrom lb 0`, it is `cstrFrom lb wc`, the original's tail.
-/
def change_keeps_only_the_rest_of_the_line : Prop :=
  (∀ (lb : ByteArray) (wc : Nat), changeTail lb wc = (cstr lb).extract wc (cstrlenFrom lb 0)) ∧
  (∀ (lb : ByteArray) (wc : Nat), wc ≤ cstrlenFrom lb 0 → changeTail lb wc = cstrFrom lb wc)


/-- PRIMARY SPEC
When the editor collects a register's lines to run them with `@`, each step of its routine either
refuses or keeps the collected text at 2,056 bytes or less, if it was so before and the room
allowed is at most 2,056 bytes (the editor allows 2,048 or 128, checked by reading the program).
The original added a line break after each line without a check and could go past that point.
While the collected text and the new line, without its line break, stay below 2,056 bytes, each step does exactly what a copy of the original's step does, refusals included.

Fixed in lean-vi 1.0.6, decision D-082; README "Since 1.0.6: twelve more situations where the original crashes", item 2.

The statement is the conjunction of 2 parts:
1. If `buflen ≤ 2056`, `st.1.size ≤ 2056` and `regbufStep buflen st lb = .ok st'`, then `st'.1.size ≤ 2056`.
2. If the collected text with the line's text is below 2,056 bytes (with the line break, at most 2,056), `regbufStep` gives the
   original's text with the same flag.
-/
def register_run_stays_within_2056_bytes : Prop :=
  (∀ (buflen : Nat) (st st' : ByteArray × Bool) (lb : ByteArray), buflen ≤ 2056 →
     st.1.size ≤ 2056 → regbufStep buflen st lb = .ok st' → st'.1.size ≤ 2056) ∧
  (∀ (buflen : Nat) (p lb : ByteArray) (t : Bool),
     (p ++ lb.extract 0 (cstrlenFrom lb 0)).size < 2056 →
     regbufStep buflen (p, t) lb = (regbufStepOriginal buflen p lb).map (fun q => (q, t)))


/-- PRIMARY SPEC
When the editor stores a key it reads ahead to match a long mapping, its routine grows the list of
keys, if needed, to exactly one more than the place written, puts the key there, keeps every other
key in its place and fills any new places in between with 0. The original's list had 26 places,
and a longer look-ahead stored past them, over memory behind it.

Fixed in lean-vi 1.0.6, decision D-082; README "Since 1.0.6: twelve more situations where the original crashes", item 3.

The statement is the conjunction of 4 parts, for `bset b i v`: its size is `max b.size (i + 1)`;
its element `i` is `v`; its element `j` is `b[j]!` for every other `j < b.size`; its element `j`
is 0 for `b.size ≤ j < i`.
-/
def mapping_lookahead_keeps_every_key : Prop :=
  ∀ (b : Array Int) (i : Nat) (v : Int),
    (bset b i v).size = max b.size (i + 1) ∧ (bset b i v)[i]! = v ∧
    (∀ j : Nat, j < b.size → j ≠ i → (bset b i v)[j]! = b[j]!) ∧
    (∀ j : Nat, b.size ≤ j → j < i → (bset b i v)[j]! = 0)


/-- PRIMARY SPEC
When the editor decides after a command in visual or open mode whether to keep the window or
redraw it, its routine keeps the window only if the current line's row is not above the top of
the screen and the window's first line is not before line 0 (the place before the first line).
Whenever that first line is not before line 0, the decision and the row are those of a copy of the
original's routine; the
original could keep the window also when that first line was before line 0, and could then crash
as it repainted it.

Fixed in lean-vi 1.0.6, decision D-082; README "Since 1.0.6: twelve more situations where the original crashes", item 5.

The statement is the conjunction of 2 parts:
1. If the redraw flag of `fixupRedraw` is false, its row `i` satisfies `0 ≤ i` and `zero ≤ dot - i`.
2. If `i ≤ dot - zero`, `fixupRedraw` gives the same row and flag as `fixupRedrawOriginal`.
-/
def kept_window_starts_inside_the_table : Prop :=
  (∀ (row dot addr zero vcnt : Int) (visual moved : Bool),
     (fixupRedraw row dot addr zero vcnt visual moved).2 = false →
     0 ≤ (fixupRedraw row dot addr zero vcnt visual moved).1 ∧
     zero ≤ dot - (fixupRedraw row dot addr zero vcnt visual moved).1) ∧
  (∀ (row dot addr zero vcnt : Int) (visual moved : Bool),
     (fixupRedraw row dot addr zero vcnt visual moved).1 ≤ dot - zero →
     fixupRedraw row dot addr zero vcnt visual moved =
       fixupRedrawOriginal row dot addr zero vcnt visual moved)

end ViSpec
