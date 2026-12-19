#!/bin/sh
# Check the machine-checked proofs of lean-vi.  This is the repository's own
# proof gate; it complements the store's checks (SRC/TOOLS/SpecGraph.lean,
# SRC/packaging/check_axioms.py), which look only at the specs.
#
#   SRC/scripts/proofs-check.sh
#
# 1. Builds the libraries (CODE, SPEC, PROOF) and the equivalence test
#    (implequiv) through build.sh, i.e. under the shared build lock.
# 2. Fails if a proof module contains `sorry`, `admit`, `axiom` or
#    `native_decide`; if a proved production module contains `sorry`,
#    `axiom`, `native_decide`, `unsafe` or any `@[extern]` (no native code
#    may stand in for a proved definition, D-055); or if it contains an
#    `implemented_by` that is not listed in proofs-trusted.json (Lean
#    implementations awaiting a proved `@[csimp]` equation).
# 3. Runs the equivalence test of the compiled code against the
#    specifications (Tests/ImplEquiv.lean: LineTab operations, strlen, ccopyN)
#    and fails on any difference or on a listed entry the test did not
#    exercise.
# 4. Runs `#print axioms` for every theorem of the PROOF library (lemmas and
#    spec proofs) and of the proved modules of CODE (the `@[csimp]` equations
#    and their lemmas) and fails if any of them
#    depends on an axiom other than `propext`, `Classical.choice`,
#    `Quot.sound`.
# Prints the counts "theorems checked / functions executed as proved /
# functions executed through an unproved Lean implementation / 0 native"; exit status 0 iff all checks pass.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$HERE/../LEAN"
# the toolchain: `lake` from PATH if there is one (the release recipe puts it there), else elan's
command -v lake >/dev/null 2>&1 || PATH="${HOME:-/nonexistent}/.elan/bin:$PATH"
export PATH

# every module of the PROOF library: the lemma modules and the spec proofs
PROOF_MODULES=$(find PROOF/ViProofs -name '*.lean' | LC_ALL=C sort | sed 's/\.lean$//; s|/|.|g' | tr '\n' ' ')
# the production code the theorems are about
PROVED_SOURCES="CODE/Vi/CStr.lean CODE/Vi/Core/Bytes.lean CODE/Vi/Core/Fixes.lean CODE/Vi/Core/TempFile.lean CODE/Vi/Core/StorePlace.lean CODE/Vi/Core/LineTab.lean CODE/Vi/Core/EditSteps.lean CODE/Vi/ExTemp.lean"
TRUSTED="$HERE/proofs-trusted.json"

rc=0
log=$(mktemp)
echo "== build"
# shellcheck disable=SC2086
if ! sh "$HERE/build.sh" CODE SPEC PROOF implequiv >"$log" 2>&1; then
	grep -E "error" "$log" | head -40
	rm -f "$log"
	echo "FAILED: proof modules / equivalence test do not build"
	exit 1
fi
echo "ok"

files=""
for m in $PROOF_MODULES; do
	files="$files $(echo "$m" | tr . /).lean"
done

echo "== forbidden constructs and allow-list"
python3 - "$TRUSTED" "$files" "$PROVED_SOURCES" <<'PY' || rc=1
import json, re, sys
trusted = json.load(open(sys.argv[1]))
proof_files = sys.argv[2].split()
sources = sys.argv[3].split()
def strip(f):
    s = open(f).read()
    s = re.sub(r"/-.*?-/", "", s, flags=re.S)
    return re.sub(r"--[^\n]*", "", s)
bad = 0
for f in proof_files:
    s = strip(f)
    for m in re.finditer(r"\b(sorry|admit|native_decide)\b|^\s*(private\s+)?axiom\b", s, re.M):
        print(f"FAILED: {f}: forbidden `{m.group(0).strip()}`"); bad += 1
allowed = {(e["module"], e["implemented_by"]): e for e in trusted["entries"]}
seen = set()
for f in sources:
    s = strip(f)
    for m in re.finditer(r"\b(sorry|native_decide|unsafe)\b|^\s*axiom\b", s, re.M):
        print(f"FAILED: {f}: forbidden `{m.group(0).strip()}`"); bad += 1
    if re.search(r"@\[extern", s):
        print(f"FAILED: {f}: @[extern] in a proved module (native code standing in for Lean, D-055)"); bad += 1
    defs = set(re.findall(r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+)?def\s+(\S+)", s, re.M))
    for impl, defn in re.findall(r"@\[implemented_by\s+(\S+)\]\s*(?:@\[[^\]]*\]\s*)*(?:private\s+)?def\s+(\S+)", s):
        e = allowed.get((f, impl))
        if e is None or not e["definition"].endswith("." + defn) or impl not in defs:
            print(f"FAILED: {f}: implemented_by {impl} on {defn} is not a listed Lean implementation in {sys.argv[1]}")
            bad += 1
        else:
            seen.add((f, impl))
    if len(re.findall(r"implemented_by", s)) != sum(1 for k in seen if k[0] == f):
        print(f"FAILED: {f}: implemented_by in an unexpected form"); bad += 1
for k in allowed:
    if k not in seen:
        print(f"FAILED: allow-list entry {k} not found in the sources"); bad += 1
if bad == 0:
    print("ok")
sys.exit(1 if bad else 0)
PY

echo "== equivalence test of the compiled code (Tests/ImplEquiv.lean)"
if out=$(.lake/build/bin/implequiv 2>/dev/null); then
	echo "$out"
	python3 - "$TRUSTED" "$out" <<'PY' || rc=1
import json, re, sys
trusted = json.load(open(sys.argv[1]))
out = sys.argv[2]
bad = 0
m = re.search(r"^impl-equiv: (\d+) comparisons, (\d+) differences", out, re.M)
if not m or int(m.group(1)) == 0 or int(m.group(2)) != 0:
    print("FAILED: impl-equiv summary line missing or differences reported"); bad += 1
for e in trusted["entries"]:
    name = e["test"].split(":")[1].strip()
    m = re.search(rf"^{re.escape(name)}: (\d+) comparisons, (\d+) differences", out, re.M)
    if not m or int(m.group(1)) == 0 or int(m.group(2)) != 0:
        print(f"FAILED: equivalence test of {e['definition']} missing or failing"); bad += 1
sys.exit(1 if bad else 0)
PY
else
	echo "$out" | grep -E "DIFFERENCE|impl-equiv" | head -20
	echo "FAILED: equivalence test"
	rc=1
fi

echo "== axioms"
tmp=$(mktemp -d)
python3 - "$tmp/Check.lean" "$tmp/classify.txt" "$TRUSTED" "$files" "$PROVED_SOURCES" <<'PY'
import json, re, sys
out, classify, trusted = sys.argv[1], sys.argv[2], json.load(open(sys.argv[3]))
proof_files, sources = sys.argv[4].split(), sys.argv[5].split()
def strip(f):
    s = open(f).read()
    s = re.sub(r"/-.*?-/", "", s, flags=re.S)
    return re.sub(r"--[^\n]*", "", s)
names, mods = [], []
for f in proof_files + sources:
    mods.append(f[:-5].replace("/", "."))
    ns = []
    for line in strip(f).splitlines():
        m = re.match(r"\s*namespace\s+(\S+)", line)
        if m:
            ns.append(m.group(1)); continue
        m = re.match(r"\s*end\s+(\S+)", line)
        if m and ns and ns[-1] == m.group(1):
            ns.pop(); continue
        m = re.match(r"\s*(?:@\[[^\]]*\]\s*)*(?:private\s+)?theorem\s+(\S+)", line)
        if m:
            names.append(".".join(ns + [m.group(1)]))
with open(out, "w") as fh:
    for m in mods:
        fh.write(f"import {m}\n")
    for n in names:
        fh.write(f"#print axioms {n}\n")
# classification of the functions the theorems are about
proofs = " ".join(strip(f) for f in proof_files)
# definitions that only state the specification; production does not run them
SPEC_ONLY = {"fileOff", "decode", "encodeList", "leBytes", "leBytesI"}
native = {e["definition"].split(".")[-1] for e in trusted["entries"]}
csimp = set()
direct = set()
for f in sources:
    s = strip(f)
    for a in re.findall(r"@\[csimp\]\s*theorem\s+\S+\s*:\s*@(\S+)\s*=", s):
        csimp.add(a.split(".")[-1])
    for d in re.findall(r"^\s*(?:@\[[^\]]*\]\s*)*def\s+(\S+)", s, re.M):
        base = d.split(".")[-1]
        if re.fullmatch(r"[A-Z0-9_]+", base) or base in SPEC_ONLY:
            continue
        if re.search(rf"\b{re.escape(base)}\b", proofs) and base not in native and base not in csimp:
            direct.add(base)
with open(classify, "w") as fh:
    fh.write(f"{len(direct)} {len(csimp)} {len(native)}\n")
    fh.write("direct: " + " ".join(sorted(direct)) + "\n")
    fh.write("csimp: " + " ".join(sorted(csimp)) + "\n")
    fh.write("native: " + " ".join(sorted(native)) + "\n")
PY
if ! LEAN_PATH=.lake/build/lib/lean lean "$tmp/Check.lean" >"$tmp/out.txt" 2>&1; then
	head -40 "$tmp/out.txt"
	echo "FAILED: #print axioms run"
	rm -rf "$tmp" "$log"
	exit 1
fi
nthm=$(python3 - "$tmp/out.txt" <<'PY'
import re, sys
ok = {"propext", "Classical.choice", "Quot.sound"}
text = open(sys.argv[1]).read()
bad = count = 0
for m in re.finditer(r"^'(.+)' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])", text, re.M):
    count += 1
    axs = [a.strip() for a in (m.group(3) or "").replace("\n", " ").split(",") if a.strip()]
    extra = [a for a in axs if a not in ok]
    print(f"  {m.group(1)}: {', '.join(axs) if axs else '(none)'}", file=sys.stderr)
    if extra:
        print(f"FAILED: {m.group(1)} depends on {extra}", file=sys.stderr)
        bad += 1
print(f"{count} {bad}")
PY
)
set -- $nthm
[ "$2" -eq 0 ] && [ "$1" -gt 0 ] || rc=1
read -r ndirect ncsimp nnative < "$tmp/classify.txt"
sed -n '2,4p' "$tmp/classify.txt" | sed 's/^/  /'
nproved=$((ndirect + ncsimp))
echo "$1 theorems checked ($2 with forbidden axioms) / $nproved functions executed as proved ($ncsimp of them through a proved @[csimp] equation) / $nnative functions executed through an unproved Lean implementation (equivalence-tested) / 0 native"
rm -rf "$tmp" "$log"
if [ $rc -eq 0 ]; then
	echo "PROOFS OK"
else
	echo "PROOFS FAILED"
fi
exit $rc
