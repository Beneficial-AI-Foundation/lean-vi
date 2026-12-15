# Privacy

**Proved here:** nothing. This folder has no spec.

## Why the usual privacy statement does not hold for vi

"The app writes nothing unless the user saves" is false for vi by design, for the original and
for lean-vi alike:

- while a file is edited, its text is kept in a scratch file. The scratch directory defaults
  to `/var/tmp`. The editor can also create a separate register file.
- when a hangup or termination signal ends the editor and the text has unwritten changes, or on
  `:preserve`, its helper tries to write a copy of that scratch file to the preserve directory
  `/var/preserve` so that the text can be recovered later (`vi -r file`), and to tell the user by
  mail on the same machine; since 1.0.2 the copy can hold text that was still being typed;
- `:w`, `:w >>file`, `:w !command` and filters write where the user says.

So no theorem of that form exists, and none is planned.

## Open obligations (wanted, not proved)

- Open: *Which files the editor writes.* A proof would need a model of the editor's file
  operations. These go through the `@[extern]` declarations of `CODE/Vi/Sys.lean`, which
  the logic cannot see.
- Open: *What recovery copies retain.* Recovery copies contain the header, line table and text.
  They can include stale bytes. No proof limits what other data is retained.
- Open: *Nothing is sent to another computer.* See `../Security/README.md`.
- Tested: the files the editor creates, changes and removes in the recorded cases (names, sizes,
  contents, modes) are compared with the original's (the differential test campaign of the
  evidence repository). This file reports no test result; see the README at the repository
  root, "What is only tested". A test covers the cases it runs and nothing else.

## What the proofs trust

Nothing is proved here, so nothing is trusted here. The trusted base of the proofs that exist is
listed in `../Correctness/README.md`.
