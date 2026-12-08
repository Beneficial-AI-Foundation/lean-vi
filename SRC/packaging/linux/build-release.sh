#!/bin/sh
# Builds, checks and packs the Linux release of lean-vi, offline and reproducibly.
#
#   SRC/packaging/linux/build-release.sh LEAN_PREFIX OUT_ARCHIVE
#
# LEAN_PREFIX is the directory of the Lean toolchain named in SRC/LEAN/lean-toolchain
# (LEAN_PREFIX/bin/lake).  OUT_ARCHIVE is the archive to write, e.g.
# /out/lean-vi-linux-x86_64.tar.gz.  SOURCE_DATE_EPOCH must be set.
#
# The tree this script stands in is the only input: no network, no git, no file outside
# the tree except the toolchain, the C compiler (`cc`), `strip`, python3 and the usual
# shell tools.  lean-vi has no Lake dependency, so nothing is unpacked from a sources
# directory.  Two runs on the same tree with the same tools give byte-identical archives.
#
# The archive holds one directory, `lean-vi/`, whose content belongs at the fixed prefix
# /opt/lean-vi (the paths of the helpers and of the preserve directory are compiled in,
# see SRC/scripts/gen_config.py):
#
#   mkdir -p /opt/lean-vi
#   tar -xzf lean-vi-linux-x86_64.tar.gz --strip-components=1 -C /opt/lean-vi
#   install -d -m 1777 /var/preserve
#
# Three programs are built and shipped: the editor `ex` (a default target of the lakefile;
# installed also as vi, view, edit, vedit) and the helpers `exrecover` and `expreserve`
# (built by name).
set -eu
[ $# -eq 2 ] || { echo "usage: $0 LEAN_PREFIX OUT_ARCHIVE" >&2; exit 2; }
lean=$1 out=$2
: "${SOURCE_DATE_EPOCH:?SOURCE_DATE_EPOCH must be set}"
export PATH="$lean/bin:$PATH" TZ=UTC LC_ALL=C.UTF-8
umask 022
root=$(cd "$(dirname "$0")/../../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

# 0. One exact Lean version: the toolchain given must be the one of SRC/LEAN/lean-toolchain.
want=$(sed 's/.*:v//' "$root/SRC/LEAN/lean-toolchain")
"$lean/bin/lean" --version | grep -q "version $want," ||
	{ echo "build-release.sh: $lean is not Lean $want" >&2; exit 1; }

# 1. Build the default targets (the libraries with every proof, and the editor), then the three
#    programs by name (the editor too, so that the recipe does not depend on its being a default
#    target).  Lean reports every sorry as a warning; Lean 4.36 writes it "declaration uses `sorry`"
#    (the store's sample script looks for 'sorry' in straight quotes, which this Lean never prints).
#    Fail on it in either spelling, in both builds.
cd "$root/SRC/LEAN"
lake build > "$work/build.log" 2>&1 || { cat "$work/build.log"; exit 1; }
cat "$work/build.log"
lake build ex exrecover expreserve > "$work/build2.log" 2>&1 || { cat "$work/build2.log"; exit 1; }
cat "$work/build2.log"
if grep -Eq 'declaration uses .?sorry' "$work/build.log" "$work/build2.log"; then echo "sorry in the build" >&2; exit 1; fi

# 2. Checks before packing (SRC/packaging/linux/checks.sh): the committed generated modules,
#    the versions, the repository's proof gate with the offline unit test, the axiom audit
#    of specs.csv.  The differential tests against the reference editor need the reference,
#    a sandbox and the recorded corpus; they are not part of this recipe (see README.md).
sh "$root/SRC/packaging/linux/checks.sh"

# 3. Stage: the installation tree with stripped executables.
sh "$root/SRC/packaging/linux/stage.sh" "$root/SRC/LEAN/.lake/build/bin" "$work/dist/lean-vi" --strip

# 4. Pack deterministically.
(cd "$work/dist" && tar --sort=name --format=gnu --mtime="@$SOURCE_DATE_EPOCH" --owner=0 --group=0 \
	--numeric-owner -cf - lean-vi) | gzip -n -9 > "$out"
echo "wrote $out"; sha256sum "$out"
(cd "$work/dist/lean-vi" && sha256sum bin/ex libexec/exrecover libexec/expreserve)
