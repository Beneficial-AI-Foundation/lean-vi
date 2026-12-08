#!/bin/sh
# Fast, parallel-safe type-check of single implementation modules.
# Usage: SRC/scripts/check.sh CODE/Vi/ExSubr.lean [more files...]
# (paths relative to SRC/LEAN)
# Elaborates each file with `lean` directly against the already built
# header/global modules (it first makes sure those are built, under the build
# lock), writing no artefacts into the workspace.  Use this while iterating;
# use build.sh for real builds.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$HERE/../LEAN"
# the toolchain: `lake` from PATH if there is one (the release recipe puts it there), else elan's
command -v lake >/dev/null 2>&1 || PATH="${HOME:-/nonexistent}/.elan/bin:$PATH"
export PATH
sh "$HERE/build.sh" CODE.Vi.G CODE.Vi.Stubs >/dev/null 2>&1 || sh "$HERE/build.sh" CODE.Vi.G CODE.Vi.Stubs
rc=0
for f in "$@"; do
	out=$(mktemp -d)
	# at most 3 concurrent elaborations in one checkout (memory)
	slot=$(( $$ % 3 ))
	if flock ".lake/lean-vi-check.$slot.lock" env LEAN_PATH=.lake/build/lib/lean lean "$f" -o "$out/x.olean" -i "$out/x.ilean" -c "$out/x.c"; then
		echo "OK $f"
	else
		echo "FAILED $f"
		rc=1
	fi
	rm -rf "$out"
done
exit $rc
