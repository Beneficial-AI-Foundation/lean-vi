#!/bin/sh
# Build the editor and its helpers and install them for development.
#
#   SRC/scripts/install.sh DESTDIR
#
# The installation prefix is fixed (/opt/lean-vi, compiled into the programs, see
# gen_config.py); the files are written to DESTDIR/opt/lean-vi, with the layout and modes
# of the reference's `make install` (SRC/packaging/linux/stage.sh):
#
#   bin/ex                   mode 1755 (sticky, like the reference)
#   bin/{vi,view,edit,vedit} -> ex   (argv[0] selects the personality)
#   bin/wvi                  mode 755 (shell script, BINDIR substituted)
#   libexec/exrecover        mode 755
#   libexec/expreserve       mode 755
#
# With DESTDIR=/ this is a real installation (needs write access to /opt); with another
# DESTDIR the tree is a stage that a sandbox or a package can place at /opt/lean-vi.  The
# preserve directory (/var/preserve, mode 1777) is not created.  The executables are not
# stripped; the release (SRC/packaging/linux/build-release.sh) strips them.
set -eu
[ $# -eq 1 ] || { echo "usage: $0 DESTDIR" >&2; exit 2; }
HERE=$(cd "$(dirname "$0")" && pwd)
PREFIX=$(python3 "$HERE/gen_config.py" --print prefix)
mkdir -p "$1"
DEST=$(cd "$1" && pwd)
sh "$HERE/build.sh" ex exrecover expreserve
TMP="$DEST$PREFIX.new.$$"
rm -rf "$TMP"
mkdir -p "$(dirname "$DEST$PREFIX")"
sh "$HERE/../packaging/linux/stage.sh" "$HERE/../LEAN/.lake/build/bin" "$TMP"
rm -rf "$DEST$PREFIX"
mv "$TMP" "$DEST$PREFIX"
ls -l "$DEST$PREFIX/bin" "$DEST$PREFIX/libexec"
