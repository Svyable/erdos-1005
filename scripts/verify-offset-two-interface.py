#!/usr/bin/env python3
"""Check the canonical interface after Lake builds both imports."""
import pathlib
import re
import subprocess

root = pathlib.Path(__file__).resolve().parents[1]
source = root / "Solution" / "OffsetTwo.lean"
text = source.read_text()
if re.search(r"\b(sorry|admit|native_decide)\b|^\s*(axiom|constant)\s", text, re.M):
    raise SystemExit("Forbidden proof escape")
print("SOURCE_HEAD=" + subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip(), flush=True)
run = subprocess.run(
    ["lake", "env", "lean", "-DwarningAsError=true", str(source)],
    cwd=root, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
print(run.stdout, flush=True)
(root / "offset-two-interface-audit.log").write_text(run.stdout)
if run.returncode:
    raise SystemExit(run.returncode)
for name in ["wxz_offset_two_lower", "wxz_offset_two_strict",
             "wxz_offset_two_not_minimizer", "wxz_offset_two_order_five"]:
    pattern = r"'Erdos1005\." + re.escape(name) + r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    reports = re.findall(pattern, run.stdout)
    if len(reports) != 1:
        raise SystemExit("Missing or duplicate axiom report: " + name)
    axioms = {a.strip() for a in reports[0].split(",") if a.strip()}
    if not axioms <= {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit("Unexpected axioms: " + name + " " + str(axioms))
print("4 exact canonical audits PASS; OFFSET_TWO_INTERFACE_EXIT=0")
