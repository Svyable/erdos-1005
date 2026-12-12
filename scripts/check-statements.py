#!/usr/bin/env python3
"""Byte-check Challenge/Solution statements against fc 1005.lean.
Usage: python3 scripts/check-statements.py /path/to/1005.lean
Positive control: fc contains both statements. Negative: mutated
constant 1/5 must be rejected."""
import pathlib, re, sys
fc = pathlib.Path(sys.argv[1]).read_text()
root = pathlib.Path(__file__).resolve().parent.parent
thms = [r"theorem erdos_1005 :\n    ∃ c : ℝ, 0 < c ∧ Tendsto \(fun n : ℕ => \(f n : ℝ\) / n\) atTop \(𝓝 c\)",
        r"theorem erdos_1005\.variants\.constant :\n    Tendsto \(fun n : ℕ => \(f n : ℝ\) / n\) atTop \(𝓝 \(1 / 4\)\)"]
for thm in thms: assert re.search(thm, fc), thm
assert not re.search(thms[1].replace("1 / 4", "1 / 5"), fc)
ok = True
for name in ["Challenge.lean", "Solution.lean"]:
    t = (root / name).read_text()
    for thm in thms:
        hit = bool(re.search(thm, t)); print(name, thm[:40], hit); ok &= hit
sys.exit(0 if ok else 1)
