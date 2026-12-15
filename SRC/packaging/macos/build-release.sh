#!/bin/bash
# Builds, checks and packs the macOS (Apple silicon) release of lean-vi, offline and
# reproducibly.
#
#   bash SRC/packaging/macos/build-release.sh OUT_DIR
#
# Writes OUT_DIR/lean-vi-macos-arm64.tar.gz.  Needs the Lean toolchain named in
# SRC/LEAN/lean-toolchain (elan's, or LEAN_TOOLCHAIN=<its directory>) and Apple's Command Line
# Tools; the rest (python3, ncurses) comes with them or with macOS.  SOURCE_DATE_EPOCH must be
# set outside a git checkout.
#
# The archive has the layout of the Linux release (SRC/packaging/linux/stage.sh) and the same
# fixed prefix /opt/lean-vi.  Differences: the executables are Mach-O files, signed ad hoc;
# README and NOTICE come from SRC/packaging/macos/files.
set -euo pipefail
[ $# -eq 1 ] || { echo "usage: $0 OUT_DIR" >&2; exit 2; }
root=$(cd "$(dirname "$0")/../../.." && pwd -P)
mkdir -p "$1"; out=$(cd "$1" && pwd -P)/lean-vi-macos-arm64.tar.gz
fail() { echo "build-release.sh: $*" >&2; exit 1; }
[ "$(uname -s)/$(uname -m)" = Darwin/arm64 ] || fail "macOS on Apple silicon required"
version=$(sed 's/.*:v//' "$root/SRC/LEAN/lean-toolchain")
lean=${LEAN_TOOLCHAIN:-$HOME/.elan/toolchains/leanprover--lean4---v$version}
"$lean/bin/lean" --version | grep -q "version $version," || fail "$lean is not Lean $version"
: "${SOURCE_DATE_EPOCH:=$(git -C "$root" log -1 --format=%ct)}"; export SOURCE_DATE_EPOCH

# A fixed environment: nothing from the user, the locale or Homebrew leaks in.
export PATH="$lean/bin:/usr/bin:/bin:/usr/sbin:/sbin" TZ=UTC LC_ALL=C PYTHONDONTWRITEBYTECODE=1
export MACOSX_DEPLOYMENT_TARGET=14.0 ZERO_AR_DATE=1
unset CFLAGS CPPFLAGS LDFLAGS CC LEAN_CC SDKROOT PYTHONPATH PYTHONHOME
umask 022
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT

# 1. Build the default targets (the libraries with every proof, and the editor), then the three
#    programs by name.  Fail on a sorry.
cd "$root/SRC/LEAN"
lake build > "$work/build.log" 2>&1 || { cat "$work/build.log"; exit 1; }
cat "$work/build.log"
lake build ex exrecover expreserve > "$work/build2.log" 2>&1 || { cat "$work/build2.log"; exit 1; }
cat "$work/build2.log"
if grep -Eq 'declaration uses .?sorry' "$work/build.log" "$work/build2.log"; then fail "sorry in the build"; fi

# 2. The checks of the Linux release.
sh "$root/SRC/packaging/linux/checks.sh"

# 3. Strip, sign ad hoc (VeriLib puts its own signature on the release), look at the result.
mkdir "$work/bin"
for e in ex exrecover expreserve; do
	b="$work/bin/$e"
	cp ".lake/build/bin/$e" "$b"
	strip "$b"
	codesign --force --sign - --identifier "lean-vi.$e" "$b"
	otool -l "$b" | grep -A3 LC_BUILD_VERSION | grep -q 'minos 14.0' || fail "$e does not target macOS 14.0"
	if otool -L "$b" | tail -n +2 | grep -Ev '^[[:space:]]+/usr/lib/'; then
		fail "$e needs a library that is not part of macOS"
	fi
done

# 4. Stage as for Linux, with this system's README and NOTICE, and run the editor's sessions.
dest="$work/dist/lean-vi"
sh "$root/SRC/packaging/linux/stage.sh" "$work/bin" "$dest"
cp "$root/SRC/packaging/macos/files/README" "$dest/README"
cp "$root/SRC/packaging/macos/files/NOTICE" "$dest/share/doc/lean-vi/NOTICE"
(cd "$dest" && find . -type f ! -name MANIFEST.sha256 | sed 's|^\./||' | sort | xargs shasum -a 256) > "$work/manifest"
cat "$work/manifest" > "$dest/MANIFEST.sha256"
python3 "$root/SRC/packaging/macos/sessions.py" "$dest/bin"

# 5. Pack deterministically.
python3 - "$dest" "$out" <<'PY'
import gzip, os, sys, tarfile
src, out = sys.argv[1:]
epoch = int(os.environ["SOURCE_DATE_EPOCH"])
def fixed(m):
    m.uid = m.gid = 0
    m.uname = m.gname = ""
    m.mtime = epoch
    if m.issym():
        m.mode = 0o777
    return m
names = ["lean-vi"]
for d, dirs, files in os.walk(src):
    names += [os.path.join("lean-vi", os.path.relpath(os.path.join(d, n), src)) for n in dirs + files]
with open(out, "wb") as f, gzip.GzipFile("", "wb", 9, f, mtime=0) as z, \
        tarfile.open(fileobj=z, mode="w", format=tarfile.GNU_FORMAT) as t:
    for n in sorted(names):
        t.add(os.path.join(os.path.dirname(src), n), n, recursive=False, filter=fixed)
PY
shasum -a 256 "$out"
(cd "$dest" && shasum -a 256 bin/ex libexec/exrecover libexec/expreserve)
