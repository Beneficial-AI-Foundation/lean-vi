import CODE.Vi.Core.LineTab
import SPEC.ViSpec.Definitions.LineListModel
import SPEC.ViSpec.Definitions.LineTabView
/-!
# Line table entries

Reading, setting and modifying a single entry of the packed line table agrees with the array
model, with stored values reduced modulo 2^32.
-/
namespace ViSpec
open Vi Vi.LineTab

/-- SECONDARY SPEC
This compares the editor's routine `getD` (it reads one entry of its compact table of lines straight
from the entry's four bytes, or gives a chosen fallback number when there is no such entry) with
reading the same position, with the same fallback, in the same table written as the simplified list
of lines used in the proofs. It shows only that the two agree; it does not show that either is
right. For every table, position and fallback, the two give the same number.

For every packed table `t` and all `i d`, entry `i` of the model (default `d`) is entry `i`
of the packed table (default `d`).
-/
def table_entry_read_matches_model : Prop :=
  ∀ (t : LineTab) (i d : Nat), t.toArray.getD i d = t.getD i d

/-- SECONDARY SPEC
This compares the editor's routine `setIfInBounds` (it sets one entry of its compact table of lines)
with the same step on the simplified list of lines used in the proofs. It shows only that the two
agree; it does not show that either is right. For every table, position and number, that position's
entry becomes the number, moved into the range 0 to 4,294,967,295 by subtracting a multiple of
4,294,967,296 (so 4,294,967,296 becomes 0). When the table has no entry at that position, the
routine changes nothing: the number is not stored and the list stays as it was.

For every packed table `t` and all `i v`, the model of `t.setIfInBounds i v` is the model of `t`
after `setIfInBounds i (v % 2^32)`: for `i` below the model's size, entry `i` becomes `v % 2^32`;
for any other `i`, the entries are unchanged.
-/
def table_set_if_in_bounds_matches_model : Prop :=
  ∀ (t : LineTab) (i v : Nat),
    (t.setIfInBounds i v).toArray = t.toArray.setIfInBounds i (v % 2 ^ 32)

/-- SECONDARY SPEC
This compares the editor's routine `set!` (it sets one entry of its compact table of lines) with the
same step on the simplified list of lines used in the proofs. It shows only that the two agree; it
does not show that either is right. For every table, position and number, that position's entry
becomes the number, moved into the range 0 to 4,294,967,295 by subtracting a multiple of
4,294,967,296 (so 4,294,967,296 becomes 0). When the table has no entry at that position, the
routine changes nothing: the number is not stored and the list stays as it was.

For every packed table `t` and all `i v`, the model of `t.set! i v` is the model of `t` after
`set! i (v % 2^32)`: for `i` below the model's size, entry `i` becomes `v % 2^32`; for any other
`i`, the entries are unchanged.
-/
def table_set_matches_model : Prop :=
  ∀ (t : LineTab) (i v : Nat),
    (t.set! i v).toArray = t.toArray.set! i (v % 2 ^ 32)

/-- SECONDARY SPEC
This compares the editor's routine `modify` (it applies a rule to one entry of its compact table of
lines) with the same step on the simplified list of lines used in the proofs. It shows only that the
two agree; it does not show that either is right. For every table, position and rule, that
position's entry becomes the rule's result for it, moved into the range 0 to 4,294,967,295 by
subtracting a multiple of 4,294,967,296 (so 4,294,967,296 becomes 0). When the table has no entry at
that position, the routine changes nothing: the rule is not applied and the list stays as it was.

For every packed table `t`, index `i` and function `f`, the model of `t.modify i f` is the model of
`t` after `modify i (fun x => f x % 2^32)`: for `i` below the model's size, entry `i` becomes `f` of
its old value, cut to 32 bits; for any other `i`, the entries are unchanged.
-/
def table_modify_matches_model : Prop :=
  ∀ (t : LineTab) (i : Nat) (f : Nat → Nat),
    (t.modify i f).toArray = t.toArray.modify i (fun x => f x % 2 ^ 32)

end ViSpec
