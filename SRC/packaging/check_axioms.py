#!/usr/bin/env python3
"""Fail unless the proof of every spec in specs.csv (column D) exists and uses only the standard
axioms propext, Classical.choice and Quot.sound, or an axiom that allowed-axioms.txt lists for it.

    cd SRC/LEAN && python3 ../packaging/check_axioms.py ../../specs.csv ViProofs PROOF.ViProofs

Arguments: specs.csv, the proof namespace, then the modules to import (enough to reach every proof).
Run it from the Lake project folder: it calls `lake env lean`. A name in column D that contains a dot
is used as written (recommended: the full proof name, e.g. ViProofs.recovery_header_time_read_back); a
short name is looked up as <proof namespace>.<name>.

allowed-axioms.txt (optional, next to this script): one line per exception, "<full proof name>
<axiom pattern>", e.g. "ViProofs.some_spec *._native.bv_decide.ax_*". The pattern is matched
with fnmatch. Every listed exception must be disclosed in the spec's English, its category README
and the summary. Anything else (sorryAx, another axiom) fails."""
import csv, fnmatch, os, re, subprocess, sys, tempfile

STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
if len(sys.argv) < 4:
    sys.exit(__doc__)
specs_csv, ns, modules = sys.argv[1], sys.argv[2], sys.argv[3:]

allowed = {}                                    # proof name -> [axiom patterns]
allow_file = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'allowed-axioms.txt')
if os.path.exists(allow_file):
    for line in open(allow_file, encoding='utf-8'):
        parts = line.split('#', 1)[0].split()
        if len(parts) == 2:
            allowed.setdefault(parts[0], []).append(parts[1])
        elif parts:
            sys.exit(f'{allow_file}: expected "<proof name> <axiom pattern>": {line.strip()}')

rows = list(csv.reader(open(specs_csv, encoding='utf-8-sig')))[1:]
names, bad = [], []
for i, r in enumerate(rows, start=2):
    desc, name = (r[2].strip() if len(r) > 2 else ''), (r[3].strip() if len(r) > 3 else '')
    if name:
        names.append(name)
    elif desc:
        bad.append(f'row {i}: a description without a Lean name')
if bad:
    sys.exit('specs.csv:\n' + '\n'.join(bad))
if not names:
    sys.exit('no Lean names in specs.csv: nothing to certify (see Step 0 of the VeriApps prompt)')
full = [n if '.' in n else f'{ns}.{n}' for n in names]

src = ''.join(f'import {m}\n' for m in modules) + ''.join(f'#print axioms {n}\n' for n in full)
with tempfile.NamedTemporaryFile('w', suffix='.lean', delete=False, encoding='utf-8') as f:
    f.write(src)
try:
    r = subprocess.run(['lake', 'env', 'lean', f.name], capture_output=True, text=True)
finally:
    os.unlink(f.name)
out = r.stdout + r.stderr
if r.returncode != 0:
    sys.exit('lean failed (an unknown name? run from SRC/LEAN after lake build):\n' + out)
# One result per #print axioms, in order: "... depends on axioms: [a, b]" (the list may wrap)
# or "... does not depend on any axioms".
found = re.findall(r'depends on axioms: \[([^\]]*)\]|does not depend on any axioms', out)
if len(found) != len(full):
    sys.exit(f'expected {len(full)} results, got {len(found)}:\n' + out)
failed, trusted = [], []
for name, axioms in zip(full, found):
    used = {a.strip() for a in axioms.split(',') if a.strip()} - STANDARD
    ok = {a for a in used if any(fnmatch.fnmatchcase(a, p) for p in allowed.get(name, []))}
    if ok:
        trusted.append(f'{name}: {len(ok)} listed axiom(s), e.g. {sorted(ok)[0]}')
    if used - ok:
        failed.append(f'{name}: {sorted(used - ok)}')
for n in sorted(set(allowed) - set(full)):
    print(f'note: allowed-axioms.txt lists {n}, which is not in specs.csv')
if failed:
    sys.exit('non-standard axioms (sorryAx means a sorry):\n' + '\n'.join(failed))
for t in trusted:
    print('trusted (listed in allowed-axioms.txt):', t)
print(f'axioms ok: {len(full)} specs' + (f', {len(trusted)} with listed exceptions' if trusted else ''))
