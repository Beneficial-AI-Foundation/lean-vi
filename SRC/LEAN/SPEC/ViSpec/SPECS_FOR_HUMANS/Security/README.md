# Security

**Proved here:** nothing. This folder has no spec.

lean-vi is a text editor for the terminal, a re-implementation of the Heirloom ex/vi editor.
Like the original it starts other programs when asked to (`:!command`, filters, the shell named
in `SHELL`, the recovery helpers, the mail program that tells a user about a preserved file),
and it reads and writes whatever files the user names. Nothing about that is stated as a
theorem.

## Open obligations (wanted, not proved)

- Open: *The editor opens no network connection.* No theorem says so. Lean's logic cannot see
  what the operating-system calls do: every such call goes through the 101 `@[extern]`
  declarations of `CODE/Vi/Sys.lean` into the C adapter `SRC/NATIVE/lvplat.c`, and no theorem mentions
  them. What can be read off the code: the adapter calls no socket function, and the Lean code
  imports nothing but its own modules and `Std.Data.HashMap`. The Lean runtime that is linked
  into the executables contains a networking library (libuv); the editor's code does not call
  it. All of this is an observation about the source, not a proof and not a checked build
  step. Programs the user starts from the editor can do anything.
- Open: *Malformed input cannot make the editor misbehave.* Not proved. The editor follows the
  original also where the original misbehaves: where the original, as measured, dies from a
  signal at a fixed point, it usually ends itself with the same signal, and where the original's
  behaviour is undefined and not stable from run to run, nothing is claimed about what it
  does. The documented cases are the reference-fault domains of the evidence repository
  (`compat/discrepancies/`).
  The five exceptions are the move from line 0 through the current line and the four
  cases added in 1.0.4. See "Deliberate differences from the original" in the root README.
- Open: *Whether damaged recovery files are detected or refused.* The whole-header round trip
  (Correctness, "Recovery file") requires well-formed contents. Individual fields have weaker
  conditions.
- Tested: the editor's behaviour on the recorded cases, including the cases with hostile or
  damaged input that the corpus contains, is compared with the original's (the differential test
  campaign of the evidence repository). This file reports no test result; see the README at the
  repository root, "What is only tested". A test covers the cases it runs and nothing else.

## Not security

Bounds and ranges of pure functions are in Stability. They are not security properties, and
neither is memory safety: the Lean parts of lean-vi are memory-safe because Lean is, not because
of a theorem, and the C adapter is ordinary C.

## What the proofs trust

Nothing is proved here, so nothing is trusted here. The trusted base of the proofs that exist is
listed in `../Correctness/README.md`.
