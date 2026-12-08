#!/usr/bin/env python3
"""Generate specs.csv from the PRIMARY SPEC docstrings.

    python3 SRC/TOOLS/make_specs_csv.py            write specs.csv at the repository root
    python3 SRC/TOOLS/make_specs_csv.py --check    write nothing; exit 1 if specs.csv differs

Source: SRC/LEAN/SPEC/ViSpec/SPECS_FOR_HUMANS/<Category>/<Group>.lean.  Every spec there is

    /-- PRIMARY SPEC
    <plain description: the first paragraph>

    <optional further paragraphs: technical notes, not exported>
    -/
    def <name> : Prop :=

Output: four columns, read by position, with the header
`Folder,Topic,Specification description,Lean name`.

* a folder row fills only column A: Security, Privacy, Stability, Correctness, in this order,
  also when a category has no spec;
* a topic row fills only column B: the group's file name in plain English
  (`TempFileBounds` -> `Temp file bounds`);
* a spec row fills columns C and D: the first paragraph of the docstring, with line breaks
  turned into spaces, and the full name of the spec's proof, `ViProofs.<name>`.

Order: the groups of a category in the order in which SRC/LEAN/SPEC/ViSpec.lean imports them,
the specs of a group in file order.  The docstring is the only place the text is edited; this
script makes the CSV say the same thing.
"""
import csv
import io
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
SPEC = os.path.join(ROOT, "SRC", "LEAN", "SPEC")
HUMANS = os.path.join(SPEC, "ViSpec", "SPECS_FOR_HUMANS")
CATEGORIES = ("Security", "Privacy", "Stability", "Correctness")
PROOF_NS = "ViProofs"
SPEC_RE = re.compile(r"/--\s*PRIMARY SPEC[ \t]*\n(.*?)-/\s*\n\s*def\s+([A-Za-z_][A-Za-z0-9_']*)\s*:\s*Prop\s*:=",
                     re.S)


def topic(stem):
    words = re.findall(r"[A-Z]+(?![a-z])|[A-Z][a-z0-9]*|[a-z0-9]+", stem)
    out = [w if w.isupper() and len(w) > 1 else w.lower() for w in words]
    text = " ".join(out)
    return text[:1].upper() + text[1:]


def import_order():
    """Module names in the order the SPEC root imports them."""
    with open(os.path.join(SPEC, "ViSpec.lean"), encoding="utf-8") as f:
        return [m.group(1) for m in re.finditer(r"^import\s+(\S+)", f.read(), re.M)]


def generate():
    order = import_order()
    rows = [["Folder", "Topic", "Specification description", "Lean name"]]
    seen = set()
    for cat in CATEGORIES:
        rows.append([cat, "", "", ""])
        folder = os.path.join(HUMANS, cat)
        stems = sorted(f[:-5] for f in os.listdir(folder) if f.endswith(".lean")) if os.path.isdir(folder) else []
        prefix = f"SPEC.ViSpec.SPECS_FOR_HUMANS.{cat}."
        missing = [s for s in stems if prefix + s not in order]
        if missing:
            sys.exit(f"SPEC/ViSpec.lean does not import: {', '.join(prefix + s for s in missing)}")
        stems.sort(key=lambda s: order.index(prefix + s))
        for stem in stems:
            with open(os.path.join(folder, stem + ".lean"), encoding="utf-8") as f:
                text = f.read()
            specs = SPEC_RE.findall(text)
            if len(specs) != len(re.findall(r"PRIMARY SPEC", re.sub(r"/-!.*?-/", "", text, flags=re.S))):
                sys.exit(f"{cat}/{stem}.lean: a PRIMARY SPEC docstring is not followed by `def <name> : Prop :=`")
            if not specs:
                continue
            rows.append(["", topic(stem), "", ""])
            for doc, name in specs:
                first = re.split(r"\n\s*\n", doc.strip(), maxsplit=1)[0]
                desc = " ".join(first.split())
                if not desc:
                    sys.exit(f"{cat}/{stem}.lean: {name} has no description")
                if name in seen:
                    sys.exit(f"spec name {name} occurs twice")
                seen.add(name)
                rows.append(["", "", desc, f"{PROOF_NS}.{name}"])
    buf = io.StringIO()
    csv.writer(buf, lineterminator="\n").writerows(rows)
    return buf.getvalue()


def main():
    if sys.argv[1:] not in ([], ["--check"]):
        sys.exit(__doc__)
    text = generate()
    path = os.path.join(ROOT, "specs.csv")
    if "--check" in sys.argv:
        try:
            with open(path, encoding="utf-8", newline="") as f:
                same = f.read() == text
        except FileNotFoundError:
            same = False
        if not same:
            sys.exit("specs.csv differs from what SRC/TOOLS/make_specs_csv.py generates")
        print(f"specs.csv is up to date ({text.count(chr(10)) - 1} rows)")
        return
    with open(path, "w", encoding="utf-8", newline="") as f:
        f.write(text)
    print(f"wrote specs.csv ({sum(1 for l in text.splitlines() if l.startswith(',,'))} specs)")


if __name__ == "__main__":
    main()
