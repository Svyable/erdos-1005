#!/usr/bin/env python3
"""Audit the exact imported Farey source and the rank certificates."""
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
exact = root / "research" / "ExactFarey.lean"
blob = subprocess.check_output(["git", "hash-object", str(exact)], cwd=root, text=True).strip()
if blob != "4867d30abe8110d7ebc08b08fba299908981b60a":
    raise SystemExit("The imported exact Farey source differs from verified parent PR #8")
modules = [
    ("ExactFarey", [
        "mem_fareyFinset", "countExec_eq", "mem_badCounts", "f_eq_exec", "exact_of_bounds",
        "finiteCertificate_sound", "certificates_four_to_nine", "exact_four_to_nine",
        "expected_boundary_controls", "strict_endpoint_control", "false_value_control",
        "exact_of_cutoff",
    ]),
    ("FareyRank", [
        "card_openInterval_add_rank", "countExec_eq_rank_sub", "betweenCount_eq_rank_sub",
        "mem_rankedFarey", "rankedBadCounts_eq", "rankedCertificate_iff",
        "rankedCertificate_sound",
    ]),
    ("FareyRank15", [
        "ranked_certificate_fifteen", "exact_fifteen",
        "rank_strict_endpoint_control", "false_value_fifteen_control",
    ]),
]
allowed = {"propext", "Classical.choice", "Quot.sound"}
head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
print("SOURCE_HEAD=" + head, flush=True)
print(version.strip(), flush=True)
print("MATHLIB_HEAD=" + actual, flush=True)
log = root / "farey-rank-audit.log"
log.write_text("SOURCE_HEAD=" + head + "\n" + version + "MATHLIB_HEAD=" + actual + "\n")
with tempfile.TemporaryDirectory(prefix="farey-rank-") as temp:
    build = pathlib.Path(temp)
    env = os.environ.copy()
    env["LEAN_PATH"] = str(build) + os.pathsep + env.get("LEAN_PATH", "")
    for module, names in modules:
        source = root / "research" / (module + ".lean")
        text = source.read_text()
        if re.search(r"\b(sorry|admit|native_decide)\b|^\s*(axiom|constant)\s", text, re.M):
            raise SystemExit("Forbidden proof escape in " + module)
        run = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true",
             "-R", str(root / "research"), "-o", str(build / (module + ".olean")), str(source)],
            cwd=mathlib, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(run.stdout, flush=True)
        with log.open("a") as handle:
            handle.write("\nMODULE=" + module + "\n" + run.stdout)
        if run.returncode:
            raise SystemExit(run.returncode)
        for name in names:
            pattern = r"'Erdos1005Exact\." + re.escape(name) + r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
            reports = re.findall(pattern, run.stdout)
            if len(reports) != 1:
                raise SystemExit("Missing or duplicate axiom report: " + name)
            axioms = {a.strip() for a in reports[0].split(",") if a.strip()}
            if not axioms <= allowed:
                raise SystemExit("Unexpected axioms: " + name + " " + str(axioms))
        marker = module.upper() + "_AUDIT_PASS=" + str(len(names))
        print(marker, flush=True)
        with log.open("a") as handle:
            handle.write(marker + "\n")
print("23 exact named audits PASS; FAREY_RANK_EXIT=0")
with log.open("a") as handle:
    handle.write("23 exact named audits PASS; FAREY_RANK_EXIT=0\n")
