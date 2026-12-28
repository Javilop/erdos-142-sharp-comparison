"""Check the Lean declaration inventory and the standard axiom reports."""
from pathlib import Path
import re
import subprocess


def require(ok, message):
    if not ok:
        raise SystemExit(message)


expected = [
    "Sharp.cert108",
    "Sharp.weak_mesh",
    "Sharp.strong_lower",
    "Sharp.Sample.cap_mix",
    "Sharp.Sample.initial_up",
    "Sharp.Sample.nondec",
    "Sharp.Sample.sub_up",
    "Sharp.Sample.strong",
    "Sharp.Sample.lift_small",
    "Sharp.Sample.lift_tail",
    "Sharp.Sample.costs",
    "Sharp.normalize"
]
modules = ["Lower","RoundingSharp","Normalization","AuditProfile"]
require({p.stem for p in Path(".").glob("*.lean")} == set(modules), "Lean sources")
for module in modules:
    text = Path(module + ".lean").read_text()
    require(not re.search(r"(?m)\b(axiom|admit|sorry|unsafe|native_decide|run_tac|run_cmd)\b"
                          r"|^\s*(#eval|initialize|opaque)\b", text), module)
result = subprocess.run(["lean", "-j1", "-s65520", "-DwarningAsError=true",
                         "-E", "hasSorry", "AuditProfile.lean"],
                        text=True, stdout=subprocess.PIPE, check=True)
print(result.stdout, end="")
lines = result.stdout.splitlines()
require(len(lines) == len(expected), "Axiom count")
for decl, row in zip(expected, lines):
    if row == f"'{decl}' does not depend on any axioms":
        continue
    match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", row)
    require(match and match[1] == decl and set(match[2].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}, row)
print("PASS 12 reports, only standard Lean axioms")
