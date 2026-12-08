/-
Entry point of the `exrecover` helper executable (port of `exrecover.c`, see
`CODE/Vi/Exrecover.lean`).  The raw argument vector is fetched inside `run`.
-/
import CODE.Vi.Exrecover

def main (_args : List String) : IO UInt32 := do
  discard Vi.Sys.editorThreadInit
  Vi.Exrecover.run
