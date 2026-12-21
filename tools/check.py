"""Offline consistency checks for the preprint and repository links."""
import collections
import json
from pathlib import Path
import re
from urllib.parse import urlsplit

root = Path(__file__).resolve().parents[1]
tex = (root / "R3.tex").read_text(encoding="utf-8")


def check(ok, message):
    if not ok:
        raise SystemExit(message)


def declarations(kind):
    keys = re.findall(r"\\" + kind + r"\{([^}]+)\}", tex)
    repeated = [k for k, n in collections.Counter(keys).items() if n > 1]
    check(not repeated, f"Duplicate {kind}: {repeated}")
    return set(keys)


labels = declarations("label")
refs = set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", tex))
check(not refs - labels, f"Missing labels: {refs - labels}")
bib = declarations("bibitem")
cites = {key.strip() for group in re.findall(r"\\cite(?:\[[^]]*\])?\{([^}]+)\}", tex)
         for key in group.split(",")}
check(cites == bib, f"Missing or unused bibliography entries: {cites ^ bib}")
pdf = (root / "R3.pdf").read_bytes()
check(pdf.startswith(b"%PDF-") and pdf.strip().endswith(b"%%EOF"), "Incomplete PDF")
links = 0
for document in sorted(root.glob("*.md")):
    for target in re.findall(r"\[[^]]*\]\(([^)]+)\)", document.read_text(encoding="utf-8")):
        u = urlsplit(target)
        if u.scheme or not u.path:
            continue
        path = (root / u.path).resolve()
        check(path.is_relative_to(root) and path.is_file(), f"{document.name}: missing {target}")
        links += 1
lean = root / "lean"
manifest = json.loads((lean / "lake-manifest.json").read_text())
rev = next(pkg["rev"] for pkg in manifest["packages"] if pkg["name"] == "mathlib")
config = (lean / "lakefile.toml").read_text()
check(rev in config and rev in tex.replace(r"\allowbreak ", ""), "Mathlib revisions differ")
version = (lean / "lean-toolchain").read_text().strip().split(":v")[-1]
check(version in tex, "Toolchain mismatch")
source = (lean / "R3.lean").read_text(encoding="utf-8")
check("theorem target : target_prop" in source and "#print axioms Candidate.target" in source,
      "Check the Lean target and axioms command")
primary = (lean / "R3ThreeTenths.lean").read_text(encoding="utf-8")
check("namespace R3ThreeTenths" in primary and "theorem target : target_prop" in primary
      and "#print axioms R3ThreeTenths.target" in primary,
      "Check the primary Lean target for Theorem 1.1")
print(f"{len(bib)} cited references, {len(labels)} labels, {links} local links checked.")
print("Run make verify separately for kernel replay.")
