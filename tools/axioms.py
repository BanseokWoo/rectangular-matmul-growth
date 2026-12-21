"""Recheck the axiom dependencies of the proofs, including cached builds."""
from pathlib import Path
import re
import subprocess

expected = {"Classical.choice", "Quot.sound", "propext"}
targets = ("Candidate.target", "R3ThreeTenths.target")
sanity = (
    "Sanity.statement_eq", "Sanity.paper_constant",
    "Sanity.frob_basis", "Sanity.entry", "Sanity.residual_basis",
    "Sanity.classical_e", "Sanity.classical_g", "Sanity.missing_e",
    "Sanity.classical_assumptions", "Sanity.mutation_false",
    "Sanity.strassen_entry", "Sanity.strassen_e",
)
queries = "".join(f"#print axioms {name}\n" for name in targets + sanity)
result = subprocess.run(
    ["lake", "env", "lean", "--stdin"],
    cwd=Path(__file__).resolve().parents[1] / "lean",
    input="import Sanity\n" + queries,
    text=True, stdout=subprocess.PIPE, check=True,
)
print(result.stdout, end="")
for name in targets + sanity:
    reports = re.findall(
        rf"^'{re.escape(name)}' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)$",
        result.stdout, re.MULTILINE,
    )
    if len(reports) != 1:
        raise SystemExit(f"Missing or duplicate axiom report for {name}")
    used = {s.strip() for s in reports[0].split(",") if s.strip()}
    if not used <= expected or (name in targets and used != expected):
        raise SystemExit(f"Unexpected axiom report for {name}: {sorted(used)}")
