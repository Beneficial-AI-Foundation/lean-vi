/-
The syntax of the port's own: the "header" mechanism (`forward_decl` /
`forward_impl`) that lets modules call functions implemented in modules
compiled later (the reference's functions are mutually recursive across
files), and the byte-string literal `b!"text"`.  It has a module of its own so
that the modules the proofs import (`Basic`, `CStr`, `Sys`, `G/Tune`, `Core/`)
use Lean's syntax only: the store's checker reads them with nothing else.
-/

namespace Vi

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

/-- `b!"text"` is the `ByteArray` of the (UTF-8/ASCII) literal. -/
macro:max "b!" s:str : term => `(String.toUTF8 $s)

end Vi
