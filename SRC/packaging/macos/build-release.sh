#!/bin/bash
# Builds, checks and packs the macOS (Apple silicon) release of lean-vi, offline and
# reproducibly.
#
#   bash SRC/packaging/macos/build-release.sh OUT_DIR
#
# Writes OUT_DIR/lean-vi-macos-arm64.zip (a zip, because VeriLib signs the programs in it with
# its Apple Developer ID and has Apple notarize them, which needs one).  Needs the Lean toolchain named in
# SRC/LEAN/lean-toolchain (elan's, or LEAN_TOOLCHAIN=<its directory>) and Apple's Command Line
# Tools; the rest (python3, ncurses) comes with them or with macOS.  SOURCE_DATE_EPOCH must be
# set outside a git checkout.
#
# The archive has the layout of the Linux release (SRC/packaging/linux/stage.sh) and the same
# fixed prefix /opt/lean-vi.  Differences: the executables are Mach-O files, signed ad hoc, and
# are not in MANIFEST.sha256, because VeriLib's signature changes them; README and NOTICE come
# from SRC/packaging/macos/files.
set -euo pipefail
[ $# -eq 1 ] || { echo "usage: $0 OUT_DIR" >&2; exit 2; }
root=$(cd "$(dirname "$0")/../../.." && pwd -P)
mkdir -p "$1"; out=$(cd "$1" && pwd -P)/lean-vi-macos-arm64.zip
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
(cd "$dest" && find . -type f ! -name MANIFEST.sha256 ! -path ./bin/ex ! -path ./libexec/exrecover \
	! -path ./libexec/expreserve | sed 's|^\./||' | sort | xargs shasum -a 256) > "$work/manifest"
cat "$work/manifest" > "$dest/MANIFEST.sha256"
python3 "$root/SRC/packaging/macos/sessions.py" "$dest/bin"

# 5. Pack deterministically.
python3 - "$dest" "$out" <<'PY'
import os, stat, sys, time, zipfile
src, out = sys.argv[1:]
when = time.gmtime(int(os.environ["SOURCE_DATE_EPOCH"]))[:6]
names = ["lean-vi"]
for d, dirs, files in os.walk(src):
    names += [os.path.join("lean-vi", os.path.relpath(os.path.join(d, n), src)) for n in dirs + files]
with zipfile.ZipFile(out, "w", zipfile.ZIP_DEFLATED, compresslevel=9) as z:
    for n in sorted(names):
        path = os.path.join(os.path.dirname(src), n)
        mode = os.lstat(path).st_mode
        link, folder = stat.S_ISLNK(mode), stat.S_ISDIR(mode)
        if link:
            mode = stat.S_IFLNK | 0o777
        m = zipfile.ZipInfo(n + "/" if folder else n, when)
        m.create_system = 3
        m.external_attr = mode << 16 | (0x10 if folder else 0)
        m.compress_type = zipfile.ZIP_STORED if link or folder else zipfile.ZIP_DEFLATED
        if folder:
            data = b""
        elif link:
            data = os.readlink(path).encode()
        else:
            with open(path, "rb") as f:
                data = f.read()
        z.writestr(m, data)
PY
shasum -a 256 "$out"
(cd "$dest" && shasum -a 256 bin/ex libexec/exrecover libexec/expreserve)
