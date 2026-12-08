/-
Foundation of the Lean ex/vi engine: the editor monad, the non-local exits
that correspond to the reference's `longjmp` targets, and the "header"
mechanism (`forward_decl` / `forward_impl`) that lets modules call functions
implemented in modules compiled later (the reference's functions are mutually
recursive across files).
-/

namespace Vi

/-- Non-local exits of the engine.

* `reset`  — `reset()` in the reference: `LONGJMP(resetlab, 1)`; caught by the
  innermost `setexit()` (a `try … catch` at the same place in the port).
* `vreset` — `LONGJMP(vreslab, 1)`: an error caught by a visual-mode `CATCH`.
* `winch`  — `LONGJMP(venv, 1)` from the SIGWINCH handler `onwinch`: unwinds
  to the `SETJMP(venv)` sites in `oop`/`vop` (ex_v.c).  Every `.reset` /
  `.vreset` handler must let it pass (use `| e => throw e`).
* `exit c` — the process is terminating with status `c` (after the
  reference's `exitex` clean-up has already run). -/
inductive Unwind where
  | reset
  | vreset
  | winch
  | exit (code : UInt8)
  deriving Inhabited, Repr, BEq

/-- The editor monad.  All editor state lives in single-owner reference cells
(`IO.Ref`), mirroring the reference's global variables, so state changes made
before an `Unwind` is thrown persist — exactly like C globals across
`longjmp`. -/
abbrev ViM := EIO Unwind

/-- Run an `IO` action inside `ViM`.  The OS adapter never throws: failures
are returned as negative errno values, so an `IO` exception here is a
programming error and terminates the editor. -/
@[inline] def liftIO (x : IO α) : ViM α := do
  match ← x.toBaseIO with
  | .ok a => pure a
  | .error _ => throw (.exit 70)

instance : MonadLift IO ViM := ⟨liftIO⟩

/-! ### Global mutable variables

The reference's global and file-static variables are `Cell`s.  A `Cell` has
the interface of `IO.Ref` (`get`, `set`, `modify`, `modifyGet`, `swap`) but
its value lives in a plain table of the native adapter (`lv_cell_*`), not in
a Lean reference: an `IO.Ref` created by `initialize` is a persistent object
and the runtime marks everything stored in it as shared between threads, so
arrays and byte buffers held there are copied on every update.  Values held
in a `Cell` keep ordinary single-owner reference counts; `modify` moves the
value out, applies the function to the uniquely owned value and stores the
result, which makes array/byte-buffer updates in place.  All cells are
accessed from the single thread that runs the editor. -/

instance {α : Type} [Nonempty α] : Nonempty (BaseIO α) :=
  Nonempty.elim ‹Nonempty α› fun a => ⟨pure a⟩

@[extern "lv_cell_new"] private opaque cellNewRaw {α : Type} (v : α) : BaseIO USize
/- The cell primitives are expanded inline at every call site (`extern c
inline`; `#k` is the k-th parameter, erased ones included): a global access
is a load of the slot's boxed index and of the table entry, with no call.
Measured: the out-of-line `lv_cell_sindex`/`lv_cell_get` calls were ~20% of
the CPU time of visual-mode redraws.  `lv_cells` and `lv_cell_sindex` (the
slow path that allocates the entry on first use) are in `native/lvplat.c`. -/
@[extern c inline "({ extern lean_object **lv_cells; lean_object *lv_o_ = lv_cells[#3]; lean_inc(lv_o_); lv_o_; })"]
private opaque cellGetRaw {α : Type} [Nonempty α] (i : USize) : BaseIO α
@[extern c inline "({ extern lean_object **lv_cells; lean_object *lv_old_ = lv_cells[#2]; lv_cells[#2] = #3; lean_dec(lv_old_); lean_box(0); })"]
private opaque cellSetRaw {α : Type} (i : USize) (v : α) : BaseIO Unit
@[extern c inline "({ extern lean_object **lv_cells; lean_object *lv_o_ = lv_cells[#3]; lv_cells[#3] = lean_box(0); lv_o_; })"]
private opaque cellTakeRaw {α : Type} [Nonempty α] (i : USize) : BaseIO α
@[extern c inline "({ extern size_t lv_cell_sindex(lean_object *, lean_object *); size_t lv_i_ = lean_unbox_usize(lean_to_ref(#2)->m_value); lv_i_ ? lv_i_ : lv_cell_sindex(#2, #3); })"]
private opaque cellIndexRaw {α : Type} (slot : @& IO.Ref USize) (init : @& α) : BaseIO USize

/-- A global mutable variable of the engine (see the section comment).

`slot` holds the index of the variable's entry in the native table (0 until
the first access: `initialize` blocks also run inside the Lean compiler when a
module is imported, where the native table does not exist, so the entry is
allocated lazily at run time from `init`). -/
structure Cell (α : Type) where
  private mk ::
  private slot : IO.Ref USize
  private init : α

namespace Cell

/-- Declare a new cell with initial value `v`. -/
def new {α : Type} (v : α) : BaseIO (Cell α) := do
  return ⟨← IO.mkRef 0, v⟩

instance {α : Type} [Nonempty α] : Nonempty (Cell α) :=
  Nonempty.elim ‹Nonempty α› fun a =>
    Nonempty.elim (inferInstance : Nonempty (IO.Ref USize)) fun r => ⟨⟨r, a⟩⟩

/-- Index of the cell's table entry (entries are numbered from 1): the value
of `slot`, or, on first use, a new entry initialised with `init` whose index
is stored into `slot`.  Done natively (`lv_cell_sindex`): the slot is created
by `initialize`, so the runtime treats it as shared between threads and
`slot.get` costs two atomic exchanges and an atomic increment/decrement of the
boxed index on every access to any global — measured: 44% of the CPU time of
visual-mode redraws.  The engine uses cells from one thread only, so the
native side reads the slot with a plain load. -/
@[inline] private def index {α : Type} (c : Cell α) : BaseIO USize :=
  cellIndexRaw c.slot c.init

/-- Current value. -/
@[inline] def get {α : Type} {m : Type → Type} [MonadLiftT BaseIO m] (c : Cell α) : m α :=
  monadLift (do @cellGetRaw α ⟨c.init⟩ (← c.index) : BaseIO α)

/-- Replace the value. -/
@[inline] def set {α : Type} {m : Type → Type} [MonadLiftT BaseIO m] (c : Cell α) (v : α) : m Unit :=
  monadLift (do cellSetRaw (← c.index) v : BaseIO Unit)

/-- Update the value; `f` receives the value uniquely owned. -/
@[inline] def modify {α : Type} {m : Type → Type} [MonadLiftT BaseIO m] (c : Cell α) (f : α → α) :
    m Unit :=
  monadLift (do
    let i ← c.index
    let v ← @cellTakeRaw α ⟨c.init⟩ i
    cellSetRaw i (f v) : BaseIO Unit)

/-- Update the value and return a result computed from it. -/
@[inline] def modifyGet {α β : Type} {m : Type → Type} [MonadLiftT BaseIO m] (c : Cell α)
    (f : α → β × α) : m β :=
  monadLift (do
    let i ← c.index
    let v ← @cellTakeRaw α ⟨c.init⟩ i
    let (b, v') := f v
    cellSetRaw i v'
    return b : BaseIO β)

/-- Store `v` and return the previous value. -/
@[inline] def swap {α : Type} {m : Type → Type} [MonadLiftT BaseIO m] (c : Cell α) (v : α) : m α :=
  monadLift (do
    let i ← c.index
    let old ← @cellTakeRaw α ⟨c.init⟩ i
    cellSetRaw i v
    return old : BaseIO α)

end Cell

/-- `forward_decl f : T` declares `f` whose implementation is supplied by
`forward_impl f := body` in another (later) module.  The link between both is
the C symbol `lvf_<last component of f>`, so last components must be globally
unique (they are the reference's C function names). -/
syntax (name := fwdDecl) (docComment)? "forward_decl " ident " : " term : command
macro_rules
  | `($[$doc:docComment]? forward_decl $n:ident : $t:term) => do
    let base := match n.getId with | .str _ s => s | _ => "anon"
    let sym := "lvf_" ++ base
    `($[$doc:docComment]? @[extern $(Lean.Syntax.mkStrLit sym):str] opaque $n : $t)

/-- `forward_impl f := body` implements a `forward_decl`; `body` is checked
against the declared type of `f`. -/
syntax (name := fwdImpl) (docComment)? "forward_impl " ident " := " term : command
macro_rules
  | `($[$doc:docComment]? forward_impl $n:ident := $body:term) => do
    let base := match n.getId with | .str _ s => s | _ => "anon"
    let sym := Lean.mkIdent (Lean.Name.mkSimple ("lvf_" ++ base))
    let implName := Lean.mkIdent (Lean.Name.mkSimple (base ++ "_fwd_impl"))
    `($[$doc:docComment]? @[export $sym] def $implName : type_of% $n := $body)

/-- Placeholder bodies for forward declarations that are not ported yet
(generated into `CODE/Vi/Stubs.lean` by `SRC/scripts/gen_stubs.py`).  Reaching one
terminates the editor with status 99 and a diagnostic on stderr, so a missing
function can never be mistaken for working behaviour. -/
class Unimpl (α : Type) where
  stub : String → α

instance {α : Type} : Unimpl (ViM α) :=
  ⟨fun n => do
    discard <| (IO.eprintln s!"lean-vi: unimplemented function {n}").toBaseIO
    throw (.exit 99)⟩

instance {α β : Type} [Unimpl β] : Unimpl (α → β) := ⟨fun n _ => Unimpl.stub n⟩

instance (priority := low) {α : Type} [Inhabited α] : Unimpl α := ⟨fun _ => default⟩

end Vi
