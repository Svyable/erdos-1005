#!/usr/bin/env python3
"""Pinned, exact-source audit of the independent Farey upper witnesses."""
import os
import pathlib
import re
import subprocess
import sys
import tempfile

root = pathlib.Path(__file__).resolve().parents[1]
mathlib = pathlib.Path(sys.argv[1]).resolve()
pin = "0df444a360eaa60ab8c11dca51a86af692955474"
actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=mathlib, text=True).strip()
if actual != pin:
    raise SystemExit("Mathlib pin mismatch: " + actual)
version = subprocess.check_output(["lean", "--version"], cwd=mathlib, text=True)
if "version 4.33.1," not in version:
    raise SystemExit("Lean pin mismatch: " + version)
print(subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip(), flush=True)
print(version.strip(), flush=True)
basepath = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=mathlib, text=True).strip()
all_output = []
with tempfile.TemporaryDirectory(prefix="farey-upper-") as temporary:
    env = dict(os.environ, LEAN_PATH=temporary + os.pathsep + basepath)
    for module in ["ExactFarey", "ExactFareyUpper"]:
        source = root / "research" / (module + ".lean")
        source_text = source.read_text()
        if re.search(r"\b(sorry|admit|native_decide)\b|^\s*(axiom|constant)\s", source_text, re.M):
            raise SystemExit("Forbidden proof escape: " + module)
        run = subprocess.run(
            ["lean", "--root=" + str(source.parent), "-DwarningAsError=true", "-o", str(pathlib.Path(temporary) / (module + ".olean")), str(source)],
            cwd=mathlib, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        all_output.append(run.stdout)
        print(run.stdout, flush=True)
        (root / "farey-upper-audit.log").write_text("\n".join(all_output))
        if run.returncode:
            raise SystemExit(run.returncode)
output = "\n".join(all_output)
names = [
    "mem_fareyFinset", "countExec_eq", "mem_badCounts", "f_eq_exec", "exact_of_bounds",
    "finiteCertificate_sound", "certificates_four_to_nine", "exact_four_to_nine",
    "expected_boundary_controls", "strict_endpoint_control", "false_value_control",
    "exact_of_cutoff",
    "nonfour_two_integer_class", "nonfour_three_integer_class", "nonfour_endpoint_data",
    "nonfour_bad_pair", "reduced_excludes_even_corner", "between_nonfour_two_le",
    "between_nonfour_three_le", "f_nonfour_two_le", "f_nonfour_three_le",
    "f_nonfour_le_expected", "order_seven_interval_control",
]
for name in names:
    pattern = r"'Erdos1005Exact\." + re.escape(name) + r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    reports = re.findall(pattern, output)
    if len(reports) != 1:
        raise SystemExit("Missing or duplicate axiom report: " + name)
    axioms = {a.strip() for a in reports[0].split(",") if a.strip()}
    if not axioms <= {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit("Unexpected axioms: " + name + " " + str(axioms))
print(str(len(names)) + " exact named audits PASS; FAREY_UPPER_EXIT=0")
