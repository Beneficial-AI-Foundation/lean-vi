#!/bin/sh
# Lay out the installation tree of lean-vi: the layout and modes of the reference's
# `make install`, plus the manual pages, the licences and a manifest.
#
#   SRC/packaging/linux/stage.sh BIN_DIR DEST [--strip]
#
# BIN_DIR holds the built executables ex, exrecover and expreserve (SRC/LEAN/.lake/build/bin).
# DEST is created and must not exist.  Its content is what belongs at the prefix /opt/lean-vi:
# the release archive packs it as the directory `lean-vi/`, and SRC/scripts/install.sh uses it
# for a development installation.  Everything else comes from SRC/packaging/files and the
# LICENSE at the root of the tree.  With --strip the executables are stripped (the release).
set -eu
[ $# -eq 2 ] || { [ $# -eq 3 ] && [ "$3" = --strip ]; } ||
	{ echo "usage: $0 BIN_DIR DEST [--strip]" >&2; exit 2; }
bin=$1 dest=$2 strip=${3:-}
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
files="$root/SRC/packaging/files"
prefix=$(python3 "$root/SRC/scripts/gen_config.py" --print prefix)
umask 022
[ ! -e "$dest" ] || { echo "stage.sh: $dest exists already" >&2; exit 1; }
mkdir -p "$dest/bin" "$dest/libexec" "$dest/share/man/man1" "$dest/share/doc/lean-vi"

cp "$bin/ex" "$dest/bin/ex"
cp "$bin/exrecover" "$bin/expreserve" "$dest/libexec/"
if [ "$strip" = --strip ]; then
	strip "$dest/bin/ex" "$dest/libexec/exrecover" "$dest/libexec/expreserve"
fi
chmod 1755 "$dest/bin/ex"
chmod 755 "$dest/libexec/exrecover" "$dest/libexec/expreserve"
for alias in edit vedit vi view; do ln -s ex "$dest/bin/$alias"; done
# wvi: the reference's xterm launcher, with BINDIR replaced by the installation's bin
# directory exactly as the reference's Makefile does.
sed 's"BINDIR"'"$prefix/bin"'"g' "$files/wvi" > "$dest/bin/wvi"
chmod 755 "$dest/bin/wvi"

for page in ex.1 vi.1 wvi.1; do cp "$files/man/$page" "$dest/share/man/man1/$page"; done
ln -s ex.1 "$dest/share/man/man1/edit.1"
ln -s vi.1 "$dest/share/man/man1/vedit.1"
ln -s vi.1 "$dest/share/man/man1/view.1"
cp "$files/NOTICE" "$files/licenses/LICENSE.heirloom-ex-vi" "$files/licenses/LICENSE.lean4" \
	"$files/licenses/LICENSES.lean4-bundled" "$files/licenses/LICENSE.libuv" \
	"$files/licenses/LICENSE-extra.libuv" "$files/licenses/LICENSE.mimalloc" \
	"$dest/share/doc/lean-vi/"
cp "$files/README" "$dest/README"
cp "$root/LICENSE" "$dest/LICENSE"
chmod 644 "$dest/README" "$dest/LICENSE" "$dest"/share/doc/lean-vi/* "$dest"/share/man/man1/ex.1 \
	"$dest"/share/man/man1/vi.1 "$dest"/share/man/man1/wvi.1
find "$dest" -type d -exec chmod 755 {} +

( cd "$dest" && find . -type f ! -name MANIFEST.sha256 | sed 's|^\./||' | LC_ALL=C sort |
	while IFS= read -r f; do sha256sum "$f"; done ) > "$dest/MANIFEST.sha256"
chmod 644 "$dest/MANIFEST.sha256"
