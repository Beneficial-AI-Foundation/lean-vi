#!/bin/sh
# The generated Lean modules are committed (CODE/Vi/Config.lean, CODE/Vi/Stubs.lean,
# CODE/Vi/All.lean).  This check fails if a committed file differs from what its generator
# writes, or if a function is still a stub.  It writes nothing.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
python3 "$HERE/gen_config.py" --verify
python3 "$HERE/gen_stubs.py" --verify --check
echo "generated modules: committed files equal the generators' output; no stub"
