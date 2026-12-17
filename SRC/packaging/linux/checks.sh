#!/bin/sh
# The checks every release build makes before it packs (called by build-release.sh after
# `lake build`; can also be run alone from a built tree, with `lake` on PATH).
#
#   SRC/packaging/linux/checks.sh
#
# 1. The committed generated modules equal their generators' output, and no function of
#    the editor is still a stub.
# 2. One version everywhere: SRC/LEAN/lakefile.lean, `leanviVersion` in
#    SRC/LEAN/CODE/Vi/ExVersion.lean (what :version and --version print) and the package's
#    README and NOTICE name the same app version; veriapps-build.toml names the toolchain of
#    SRC/LEAN/lean-toolchain.
# 3. The repository's own proof gate (SRC/scripts/proofs-check.sh): no sorry, admit, axiom,
#    native_decide in the proof modules, no native code standing in for a proved definition,
#    the offline unit test `implequiv` (compiled line-table and string code against their
#    specifications), and `#print axioms` for every theorem.
# 4. One environment and layering: every module of the default targets loads into one Lean
#    environment (what the store's analysis does); CODE imports neither SPEC nor PROOF, SPEC
#    imports only CODE and SPEC and holds no theorem, and every file of SPEC and PROOF is
#    reached from its library's root module (the claims in SPEC/Challenge excepted).
# 5. The specs: specs.csv and SPEC/Challenge equal what SRC/TOOLS/make_specs_csv.py and
#    make_challenge.py generate from the PRIMARY SPEC docstrings; the proof of every spec named in specs.csv uses only the axioms propext,
#    Classical.choice and Quot.sound (SRC/packaging/check_axioms.py); the graph tool
#    SRC/TOOLS/SpecGraph.lean exits 0 (every spec has one proof, every PRIMARY/SECONDARY marker
#    and folder agrees with the dependency graph) and writes exactly the committed
#    SRC/LEAN/SPEC/dependencies.json and DEPENDENCIES.md.
# 6. No sorry: Lean reports a sorry as the warning "declaration uses `sorry`", and Lake repeats
#    the warnings of modules that are built already, so one more build (SRC/scripts/build.sh) of
#    the default targets and of the three programs lists every sorry in what the release ships.
# 7. One glibc minimum (Linux only, after the build of step 6): the packaged README and README.md
#    name the newest glibc symbol version the three built executables use (objdump -T, binutils).
#
# This script only reads the tree and the build; it changes nothing that goes into the
# archive.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)

echo "== generated modules"
sh "$root/SRC/scripts/check_generated.sh"

echo "== versions"
python3 - "$root" <<'PY'
import re, sys
root = sys.argv[1]
def read(p):
    return open(f"{root}/{p}", encoding="utf-8").read()
lake = re.search(r'version := v!"([^"]+)"', read("SRC/LEAN/lakefile.lean")).group(1)
toolchain = read("SRC/LEAN/lean-toolchain").strip()
problems = []
try:
    toml = read("veriapps-build.toml")
except FileNotFoundError:
    toml = None
    problems.append("veriapps-build.toml is missing")
if toml is not None:
    t = re.search(r'^lean_toolchain\s*=\s*"([^"]+)"', toml, re.M)
    if not t or t.group(1) != toolchain:
        problems.append(f"veriapps-build.toml lean_toolchain {t.group(1) if t else None} != {toolchain}")
ev = re.search(r'def leanviVersion : ByteArray := b!"([^"]+)"', read("SRC/LEAN/CODE/Vi/ExVersion.lean"))
if not ev or ev.group(1) != lake:
    problems.append(f"SRC/LEAN/CODE/Vi/ExVersion.lean leanviVersion {ev.group(1) if ev else None} != {lake}")
for p in ("SRC/packaging/files/README", "SRC/packaging/files/NOTICE",
          "SRC/packaging/macos/files/README", "SRC/packaging/macos/files/NOTICE"):
    if not read(p).startswith(f"lean-vi {lake} "):
        problems.append(f"{p} does not start with 'lean-vi {lake} '")
for p in ("SRC/packaging/files/NOTICE", "SRC/packaging/macos/files/NOTICE"):
    if toolchain not in read(p):
        problems.append(f"{p} does not name the toolchain")
for p in problems:
    print("FAILED:", p)
if problems:
    sys.exit(1)
print(f"ok: app version {lake}, toolchain {toolchain}")
PY

echo "== proof gate"
sh "$root/SRC/scripts/proofs-check.sh"

echo "== one environment"
# The store's analysis loads every module of the default targets into one Lean environment: no
# two of them may declare the same name, and there is one `main`.  (The other programs' roots
# have their own `main`; they are not default targets and are not loaded.  Nor are the claims in
# SPEC/Challenge: they declare the names of the proofs again and belong to no library.)
onedir=$(mktemp -d)
one=$onedir/one.lean
(cd "$root/SRC/LEAN" && { find CODE/Vi SPEC PROOF -name '*.lean' ! -path 'SPEC/Challenge*' | sed 's|/|.|g; s|\.lean$||' | LC_ALL=C sort | sed 's/^/import /'
  echo "import CODE.Main"; } >"$one"
 if lake env lean "$one" >"$one.log" 2>&1; then echo "ok: $(wc -l <"$one") modules load into one environment"
 else head -5 "$one.log"; echo "FAILED: the default-target modules do not load into one environment" >&2; rm -rf "$onedir"; exit 1; fi)
rm -rf "$onedir"

echo "== layering"
# CODE imports neither SPEC nor PROOF; SPEC imports only CODE and SPEC and holds no theorem; no
# PRIMARY spec file imports a SECONDARY one; every file of SPEC and PROOF is reached from its
# library's root module (a file the root does not reach is invisible to the graph tool and to
# the axiom audit).  SPEC/Challenge.lean and SPEC/Challenge/ are kept apart: they hold the claims
# of the certificate, theorems without proofs, import only specs and each other, and nothing
# imports them.
(cd "$root/SRC/LEAN" && python3 - <<'PY'
import os, re, sys
def code(f):
    s = open(f, encoding="utf-8").read()
    s = re.sub(r"/-.*?-/", "", s, flags=re.S)
    return re.sub(r"--[^\n]*", "", s)
def imports(f):
    return re.findall(r"^import\s+(\S+)", code(f), re.M)
def files(top):
    return sorted(os.path.join(d, f) for d, _, fs in os.walk(top) for f in fs if f.endswith(".lean"))
def is_claim(f):
    return f == "SPEC/Challenge.lean" or f.startswith("SPEC/Challenge/")
bad = []
claims = [f for f in files("SPEC") if is_claim(f)]
for f in claims:
    bad += [f"{f} imports {i}" for i in imports(f) if not i.startswith(("SPEC.ViSpec.", "Challenge."))]
for f in files("CODE") + files("PROOF") + [f for f in files("SPEC") if f not in claims]:
    bad += [f"{f} imports {i}" for i in imports(f) if i.split(".")[0] == "Challenge" or i.startswith("SPEC.Challenge")]
for f in files("CODE"):
    bad += [f"{f} imports {i}" for i in imports(f) if i.split(".")[0] in ("SPEC", "PROOF", "Tests")]
for f in files("SPEC"):
    if f in claims:
        continue
    bad += [f"{f} imports {i}" for i in imports(f) if i.split(".")[0] in ("PROOF", "Tests")]
    if re.search(r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\s", code(f), re.M):
        bad.append(f"{f} holds a theorem")
    if "/SPECS_FOR_HUMANS/" in f:
        bad += [f"{f} imports {i}" for i in imports(f) if ".SECONDARY_SPECS." in i]
for top, root in (("SPEC", "SPEC/ViSpec.lean"), ("PROOF", "PROOF/ViProofs.lean")):
    seen, todo = set(), [root]
    while todo:
        f = todo.pop()
        if f in seen or not os.path.exists(f):
            continue
        seen.add(f)
        todo += [i.replace(".", "/") + ".lean" for i in imports(f) if i.split(".")[0] == top]
    bad += [f"{f} is not reached from {root}" for f in files(top) if f not in seen and f not in claims]
for b in bad:
    print("FAILED:", b)
if bad:
    sys.exit(1)
print("ok: layering")
PY
)

echo "== specs"
python3 "$root/SRC/TOOLS/make_specs_csv.py" --check
python3 "$root/SRC/TOOLS/make_challenge.py" --check
(cd "$root/SRC/LEAN" && python3 ../packaging/check_axioms.py ../../specs.csv ViProofs PROOF.ViProofs)
tmp=$(mktemp -d)
cp "$root/SRC/LEAN/SPEC/dependencies.json" "$root/SRC/LEAN/SPEC/DEPENDENCIES.md" "$tmp/"
rc=0
(cd "$root/SRC/LEAN" && lake env lean --run ../TOOLS/SpecGraph.lean) || rc=$?
same=1
cmp -s "$tmp/dependencies.json" "$root/SRC/LEAN/SPEC/dependencies.json" || same=0
cmp -s "$tmp/DEPENDENCIES.md" "$root/SRC/LEAN/SPEC/DEPENDENCIES.md" || same=0
if [ "$same" = 0 ]; then
	# put the committed files back: a check does not change the tree
	cp "$tmp/dependencies.json" "$tmp/DEPENDENCIES.md" "$root/SRC/LEAN/SPEC/"
fi
rm -rf "$tmp"
[ "$rc" = 0 ] || { echo "FAILED: SpecGraph reports problems" >&2; exit 1; }
[ "$same" = 1 ] || { echo "FAILED: the committed spec graph differs from what SpecGraph writes" >&2; exit 1; }
echo "ok: spec graph unchanged"

echo "== no sorry"
# The grep of build-release.sh looks for 'sorry' in straight quotes, as the store's sample script
# does; Lean 4.36 writes the word in backquotes, so that grep never matches.  This one accepts
# either spelling and covers the three programs' root modules too.
slog=$(mktemp)
if ! sh "$root/SRC/scripts/build.sh" CODE SPEC PROOF ex exrecover expreserve >"$slog" 2>&1; then
	cat "$slog"; rm -f "$slog"; echo "FAILED: lake build" >&2; exit 1
fi
if grep -E 'declaration uses .?sorry' "$slog"; then
	rm -f "$slog"; echo "FAILED: sorry in the default targets or in a shipped program" >&2; exit 1
fi
rm -f "$slog"
echo "ok: no sorry in the default targets and the three programs"

# 7. One glibc minimum, Linux only (the macOS recipe runs this script too, and its programs have
#    no glibc symbols).  It reads the executables, so it comes after the build above.
if [ "$(uname -s)" = Linux ]; then
	echo "== glibc"
python3 - "$root" <<'PY'
import re, shutil, subprocess, sys
root = sys.argv[1]
if shutil.which("objdump") is None:
    print("FAILED: objdump (binutils) is not on PATH")
    sys.exit(1)
def version(v):
    return tuple(int(x) for x in v.split("."))
need = None
for exe in ("ex", "exrecover", "expreserve"):
    path = f"{root}/SRC/LEAN/.lake/build/bin/{exe}"
    out = subprocess.run(["objdump", "-T", path], capture_output=True, text=True)
    if out.returncode != 0:
        print(f"FAILED: objdump -T {exe}: {out.stderr.strip()}")
        sys.exit(1)
    for v in re.findall(r"GLIBC_([0-9]+(?:\.[0-9]+)+)", out.stdout):
        if need is None or version(v) > version(need):
            need = v
if need is None:
    print("FAILED: objdump -T shows no GLIBC_ symbol version in the three programs")
    sys.exit(1)
problems = []
pkg = re.search(r"glibc \(x86-64, >= ([0-9.]+)\)", open(f"{root}/SRC/packaging/files/README", encoding="utf-8").read())
if not pkg or pkg.group(1) != need:
    problems.append(f"SRC/packaging/files/README names glibc {pkg.group(1) if pkg else None}, the programs need {need}")
top = re.search(r"needs glibc\s+\(([0-9.]+) or later", open(f"{root}/README.md", encoding="utf-8").read())
if not top or top.group(1) != need:
    problems.append(f"README.md names glibc {top.group(1) if top else None}, the programs need {need}")
for p in problems:
    print("FAILED:", p)
if problems:
    sys.exit(1)
print(f"ok: the programs need glibc {need} or later, as both READMEs say")
PY
else
	echo "== glibc: not checked (not Linux)"
fi
