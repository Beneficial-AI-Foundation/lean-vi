/-
Entry point of the `expreserve` helper executable (port of `expreserve.c`, see
`CODE/Vi/Expreserve.lean`).  The raw argument vector is fetched inside `run`.
-/
import CODE.Vi.Expreserve

def main (_args : List String) : IO UInt32 := do
  discard Vi.Sys.editorThreadInit
  Vi.Expreserve.run
