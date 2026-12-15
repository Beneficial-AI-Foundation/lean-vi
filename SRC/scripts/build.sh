#!/bin/sh
# Serialised development build.  Usage: SRC/scripts/build.sh [lake targets...]
# (default: the default targets, i.e. the three libraries CODE, SPEC, PROOF and
# the editor `ex`).  Takes a lock so that concurrent callers never run two lake
# builds in this tree at once.  A plain `lake build` in SRC/LEAN does the same
# without the lock.
#
# First checks that the committed generated modules (CODE/Vi/Config.lean,
# Stubs.lean, All.lean) equal their generators' output.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
sh "$HERE/check_generated.sh" >/dev/null
cd "$HERE/../LEAN"
# the toolchain: `lake` from PATH if there is one (the release recipe puts it there), else elan's
command -v lake >/dev/null 2>&1 || PATH="${HOME:-/nonexistent}/.elan/bin:$PATH"
export PATH
# the lock lives in the build directory: one lock per checkout, nothing left in /tmp
mkdir -p .lake
if [ "$(uname -s)" = Darwin ]; then exec lockf -k .lake/lean-vi-build.lock lake build "$@"; fi
exec flock .lake/lean-vi-build.lock lake build "$@"
