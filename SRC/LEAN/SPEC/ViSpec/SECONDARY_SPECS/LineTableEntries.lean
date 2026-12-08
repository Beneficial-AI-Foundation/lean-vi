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
For every packed table `t` and all `i d`, entry `i` of the model (default `d`) is entry `i`
of the packed table (default `d`).
-/
def table_entry_read_matches_model : Prop :=
  ∀ (t : LineTab) (i d : Nat), t.toArray.getD i d = t.getD i d

/-- SECONDARY SPEC
For every packed table `t` and all `i v`, `setIfInBounds` on the packed table stores
`v % 2^32` at `i` of the model.
-/
def table_set_if_in_bounds_matches_model : Prop :=
  ∀ (t : LineTab) (i v : Nat),
    (t.setIfInBounds i v).toArray = t.toArray.setIfInBounds i (v % 2 ^ 32)

/-- SECONDARY SPEC
For every packed table `t` and all `i v`, `set!` on the packed table stores `v % 2^32` at `i`
of the model.
-/
def table_set_matches_model : Prop :=
  ∀ (t : LineTab) (i v : Nat),
    (t.set! i v).toArray = t.toArray.set! i (v % 2 ^ 32)

/-- SECONDARY SPEC
For every packed table `t`, index `i` and function `f`, `modify` on the packed table applies
`fun x => f x % 2^32` at `i` of the model.
-/
def table_modify_matches_model : Prop :=
  ∀ (t : LineTab) (i : Nat) (f : Nat → Nat),
    (t.modify i f).toArray = t.toArray.modify i (fun x => f x % 2 ^ 32)

end ViSpec
