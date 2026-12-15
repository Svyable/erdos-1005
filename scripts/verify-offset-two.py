#!/usr/bin/env python3
"""Compile the exact source and reject nonstandard transitive proof axioms."""
import pathlib
import re
import subprocess
import sys

root = pathlib.Path(__file__).resolve().parents[1]
mathlib = pathlib.Path(sys.argv[1]).resolve()
pin = "0df444a360eaa60ab8c11dca51a86af692955474"
actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=mathlib, text=True).strip()
if actual != pin:
    raise SystemExit("Mathlib pin mismatch: " + actual)
version = subprocess.check_output(["lean", "--version"], cwd=mathlib, text=True)
if "version 4.33.1," not in version:
    raise SystemExit("Lean pin mismatch: " + version)
source = root / "Solution" / "OffsetTwoCore.lean"
source_text = source.read_text()
if re.search(r"\b(sorry|admit|native_decide)\b|^\s*(axiom|constant)\s", source_text, re.M):
    raise SystemExit("Forbidden proof escape")
print("SOURCE_HEAD=" + subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip(), flush=True)
print(version.strip(), flush=True)
run = subprocess.run(
    ["lake", "env", "lean", "-DwarningAsError=true", str(source)],
    cwd=mathlib, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
print(run.stdout, flush=True)
(root / "offset-two-audit.log").write_text(run.stdout)
if run.returncode:
    raise SystemExit(run.returncode)
names = [
    "lowRay_injective", "highRay_injOn", "pack_card", "packing_lower",
    "residue_lower", "reduced_offset_bound", "offset_two_lower", "bad_pair_lower",
    "order_five_control", "boundary_ray_is_endpoint", "reduced_coordinate_control",
]
for name in names:
    pattern = r"'WXZOffsetTwo\." + re.escape(name) + r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    reports = re.findall(pattern, run.stdout)
    if len(reports) != 1:
        raise SystemExit("Missing or duplicate axiom report: " + name)
    axioms = {a.strip() for a in reports[0].split(",") if a.strip()}
    if not axioms <= {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit("Unexpected axioms: " + name + " " + str(axioms))
print("11 exact named audits PASS; OFFSET_TWO_EXIT=0")
