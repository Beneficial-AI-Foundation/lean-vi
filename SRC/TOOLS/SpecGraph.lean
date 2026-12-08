import Lean
open Lean

/-!
# SpecGraph: the dependency graph of the specs

Run from `SRC/LEAN`, after `lake build`:

    lake env lean --run ../TOOLS/SpecGraph.lean

It reads the elaborated proofs (not the text of the files), writes `SPEC/dependencies.json` and
`SPEC/DEPENDENCIES.md`, and prints the classification. It exits with 1 when a spec has no proof or
two, or when a spec's `PRIMARY SPEC` / `SECONDARY SPEC` marker or folder disagrees with the graph.

* A spec is a `def <specNs>.<name> : Prop`; its proof is the theorem in `<proofNs>` whose type is
  that constant.
* A proof may wrap a theorem that already existed: `@Vi.x`, `And.intro @Vi.a @Vi.b` (a
  merged spec), or `by unfold ViSpec.x; intro a h; exact Vi.x h`. A wrapped theorem counts as
  the spec's proof too, because the other proofs use it and not the wrapper. (A wrapper passes its
  arguments through unchanged; `Vi.x 0` is a use of `Vi.x`, not a wrapper.)
* There is an edge A → B when the proof of A uses the proof of B, directly or through helper
  theorems that are not themselves a spec's proof. Only proof terms are followed: statements
  (types) and definitions are not, because mentioning a definition is not using a proof.
* A constant is ours when its module starts with one of `ourLibs`; Lean, Std, Mathlib and other
  Lake dependencies are never looked inside.
* PRIMARY: no other spec's proof uses it. SECONDARY: another spec's proof uses it. A used spec that
  is marked PRIMARY and sits in SPECS_FOR_HUMANS is reported as "promoted"; its category README
  must say why (VeriApps prompt, B.3).
-/

-- Adapt these four lines to the repository.
def proofRoot : Name := `PROOF.ViProofs             -- a module that imports every spec proof
def specNs : Name := `ViSpec                        -- the namespace of the spec defs
def proofNs : Name := `ViProofs                     -- the namespace of their proofs
def ourLibs : List Name := [`CODE, `SPEC, `PROOF]   -- module prefixes of this project's libraries

def moduleOf (env : Environment) (n : Name) : Option Name := do
  let i ← env.getModuleIdxFor? n
  env.header.moduleNames[i.toNat]?

def ours (env : Environment) (n : Name) : Bool :=
  match moduleOf env n with
  | some m => ourLibs.any (·.isPrefixOf m)
  | none => false

/-- The proof term of a theorem; `none` for anything else. -/
def proofTerm? (env : Environment) (n : Name) : Option Expr :=
  match env.find? n with
  | some (.thmInfo t) => some t.value
  | _ => none

/-- The theorems a wrapper proof stands for: under `fun`s, the casts that `unfold` and `show`
    leave (`id`, `Eq.mpr`), and `And.intro`, the head constant of each part, when it is applied
    to bound variables only. -/
partial def wrapped (e : Expr) : List Name :=
  match e.consumeMData with
  | .lam _ _ b _ => wrapped b
  | e =>
    let args := e.getAppArgs
    if e.isAppOfArity ``And.intro 4 then wrapped args[2]! ++ wrapped args[3]!
    else if e.isAppOfArity ``id 2 then wrapped args[1]!
    else if e.isAppOfArity ``Eq.mpr 4 || e.isAppOfArity ``Eq.mp 4 then wrapped args[3]!
    else match e.getAppFn.consumeMData with
      | .const c _ => if args.all (·.consumeMData.isBVar) then [c] else []
      | _ => []

/-- The specs other than `self` whose proofs the proof `p` of `self` uses. -/
def usedSpecs (env : Environment) (owner : Std.HashMap Name Name) (self p : Name) : Array Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut todo : List Name := ((proofTerm? env p).map (·.getUsedConstants.toList)).getD []
  let mut out : Array Name := #[]
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail!
    if seen.contains c || !ours env c then continue
    seen := seen.insert c
    match owner.get? c with
    | some s =>
      if s != self then
        unless out.contains s do out := out.push s    -- another spec's proof: an edge, stop here
        continue
    | none => pure ()
    if let some v := proofTerm? env c then          -- a helper theorem, or our own: look inside
      todo := v.getUsedConstants.toList ++ todo
  return out

def sortNames (xs : Array Name) : Array Name := xs.qsort (·.toString < ·.toString)

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := proofRoot }] {} 0
  let mut problems : Array String := #[]
  -- the specs, and their proofs (theorems in proofNs whose type is the spec constant)
  let mut specs : Array Name := #[]
  let mut proofOf : Std.HashMap Name Name := {}
  for (n, ci) in env.constants.toList do
    match ci with
    | .defnInfo d =>
      if specNs.isPrefixOf n && ours env n && d.type.isProp then specs := specs.push n
    | .thmInfo t =>
      if let .const s _ := t.type then
        if specNs.isPrefixOf s && proofNs.isPrefixOf n && ours env n then
          if let some q := proofOf.get? s then problems := problems.push s!"{s} has two proofs: {q} and {n}"
          proofOf := proofOf.insert s n
    | _ => pure ()
  specs := sortNames specs
  -- owner: each spec's proof, and the theorems it wraps, stand for the spec
  let mut owner : Std.HashMap Name Name := {}
  let mut wraps : Std.HashMap Name (Array Name) := {}
  for s in specs do
    match proofOf.get? s with
    | none => problems := problems.push s!"{s} has no proof (a theorem in {proofNs} of type {s})"
    | some p =>
      owner := owner.insert p s
      let ws := ((proofTerm? env p).map wrapped).getD [] |>.filter fun c =>
        c != p && ours env c && (proofTerm? env c).isSome
      for c in ws do
        if let some t := owner.get? c then
          if t != s then problems := problems.push s!"{c} is wrapped by the proofs of both {t} and {s}"
        owner := owner.insert c s
      wraps := wraps.insert s ws.toArray
  -- edges
  let mut uses : Std.HashMap Name (Array Name) := {}
  for s in specs do
    if let some p := proofOf.get? s then
      uses := uses.insert s (sortNames (usedSpecs env owner s p))
  let usedBy (s : Name) : Array Name := specs.filter fun a => (uses.getD a #[]).contains s
  let short (n : Name) : String := (n.replacePrefix specNs .anonymous).toString
  -- classify, and check each spec's docstring marker and folder against the graph
  let mut entries : List (String × Json) := []
  let mut rows : Array String := #[]
  let mut promoted : Array Name := #[]
  let mut nPrimary := 0
  for s in specs do
    let root := (usedBy s).isEmpty
    let doc := String.ofList ((((← findDocString? env s).getD "").toList).dropWhile Char.isWhitespace)
    let marker := if doc.startsWith "PRIMARY SPEC" then "PRIMARY"
      else if doc.startsWith "SECONDARY SPEC" then "SECONDARY" else "none"
    let m := ((moduleOf env s).map toString).getD "?"
    let folder := if (m.splitOn ".SPECS_FOR_HUMANS.").length > 1 then "PRIMARY"
      else if (m.splitOn ".SECONDARY_SPECS.").length > 1 then "SECONDARY" else "none"
    if marker == "none" then
      problems := problems.push s!"{s}: its docstring does not start with PRIMARY SPEC or SECONDARY SPEC"
    else if marker != folder then
      problems := problems.push s!"{s}: marked {marker} SPEC but in module {m}"
    else if root && marker == "SECONDARY" then
      problems := problems.push s!"{s}: no other spec uses it, so it is PRIMARY, but it is marked SECONDARY"
    let cls := if root || marker == "PRIMARY" then "PRIMARY" else "SECONDARY"
    if !root && marker == "PRIMARY" then promoted := promoted.push s
    if cls == "PRIMARY" then nPrimary := nPrimary + 1
    let names (xs : Array Name) (f : Name → String) : Json := Json.arr (xs.map (Json.str ∘ f))
    entries := entries ++ [(short s, Json.mkObj [
      ("class", Json.str cls), ("promoted", Json.bool (!root && cls == "PRIMARY")),
      ("module", Json.str m), ("proof", Json.str ((proofOf.get? s).map toString |>.getD "")),
      ("wraps", names (wraps.getD s #[]) toString),
      ("uses", names (uses.getD s #[]) short), ("used_by", names (usedBy s) short)])]
    let cell (xs : Array Name) (f : Name → String) : String :=
      if xs.isEmpty then "—" else ", ".intercalate (xs.toList.map fun x => s!"`{f x}`")
    rows := rows.push s!"| `{short s}` | {cls}{if !root && cls == "PRIMARY" then " (promoted)" else ""} | {cell (uses.getD s #[]) short} | {cell (usedBy s) short} | {cell (wraps.getD s #[]) toString} |"
  IO.FS.writeFile "SPEC/dependencies.json"
    ("{\n" ++ ",\n".intercalate (entries.map fun (k, v) => s!"  {(Json.str k).compress}: {v.compress}") ++ "\n}\n")
  let md := "# Spec dependencies\n\n" ++
    "Generated by `SRC/TOOLS/SpecGraph.lean` from the elaborated proofs (run it from `SRC/LEAN` with\n" ++
    "`lake env lean --run ../TOOLS/SpecGraph.lean`). A spec uses another when its proof uses the other's\n" ++
    "proof, directly or through helper theorems. PRIMARY: used by no other spec, or promoted (its\n" ++
    "category README says why). SECONDARY: used by another spec.\n\n" ++
    s!"{specs.size} specs: {nPrimary} PRIMARY ({promoted.size} promoted), {specs.size - nPrimary} SECONDARY.\n\n" ++
    "| Spec | Class | Uses | Used by | Wraps |\n|---|---|---|---|---|\n" ++ "\n".intercalate rows.toList ++ "\n"
  IO.FS.writeFile "SPEC/DEPENDENCIES.md" md
  IO.println s!"{specs.size} specs: {nPrimary} PRIMARY ({promoted.size} promoted), {specs.size - nPrimary} SECONDARY"
  for s in promoted do
    IO.println s!"  promoted: {short s}, used by {", ".intercalate ((usedBy s).toList.map short)}: its README must say why"
  if specs.size > 1 && specs.all (fun s => (uses.getD s #[]).isEmpty) then
    IO.eprintln "note: no spec uses another. If some proofs do build on others, the tool is not seeing them."
  for p in problems do IO.eprintln s!"problem: {p}"
  return if problems.isEmpty then 0 else 1
