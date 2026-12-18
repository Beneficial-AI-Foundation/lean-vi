import CODE.Vi.All
import CODE.Vi.H.Ex

/-- Process entry point: runs the port of `ex.c:main` and is the only place
that catches `Unwind.exit` (the reference's `exit()` calls). -/
def main (_args : List String) : IO UInt32 := do
  discard Vi.Sys.editorThreadInit
  -- descriptors 0-2 that were closed when the program was started are closed
  -- again (the adapter parks them on /dev/null while the runtime starts), as
  -- the helpers do: the reference's first open (the temp file) then takes
  -- the lowest free one, e.g. fd 2, and the verbose echo write(2) of `-V`
  -- goes there (fix29c, suspect 11 of s5-fix29-static.md)
  discard Vi.Sys.restoreClosedStdio
  let argv ← Vi.Sys.argv
  match ← (Vi.main argv).toBaseIO with
  | .ok code => return code.toNat.toUInt32
  | .error (.exit code) => return code.toUInt32
  -- An unwind that leaves `Vi.main` was raised before the first `setexit()`
  -- (`safecp` of an over-long `-r`/`-t` operand): the reference `longjmp`s
  -- through a zeroed `resetlab` and dies from SIGSEGV after printing the
  -- message (D-008 class 1; REC.CMD.R_FILENAME_TOO_LONG).  lean-vi 1.0.6 (D-082):
  -- the line is ended and the program exits with status 0175, as `safecp` means to.
  | .error _ => do
    discard <| (Vi.putNFL).toBaseIO
    return 125
