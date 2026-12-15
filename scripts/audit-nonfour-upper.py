#!/usr/bin/env python3
"""Require exact named theorem audits and reject admissions or native shortcuts."""
from pathlib import Path
import re

allowed = {"propext", "Classical.choice", "Quot.sound"}
groups = {
    "Erdos1005Upper": (
        "nonfour-core-axioms.txt",
        "two_integer_class three_integer_class twoCandidates_card threeCandidates_card "
        "mem_twoCandidates mem_threeCandidates between_two_le between_three_le "
        "endpoint_data endpoints_bad between_seven_le seven_endpoints_bad order_seven_falsifier"
    ),
    "Erdos1005": (
        "nonfour-upper-axioms.txt",
        "nonfour_badlyOrdered between_nonfour_two_le between_nonfour_three_le f_seven_le_four "
        "wxz_upper_all f_le_wxzUpper wxz_upper_from92 f_le_wxzValue_from92"
    ),
}
for source in ("Solution/NonFourUpperCore.lean", "Solution/NonFourUpper.lean"):
    text = Path(source).read_text()
    if re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*axiom\s", text, re.M):
        raise SystemExit("Forbidden proof shortcut in " + source)
for namespace, (filename, declarations) in groups.items():
    text = Path(filename).read_text()
    for declaration in declarations.split():
        name = namespace + "." + declaration
        pattern = re.escape("'" + name + "'") + r" depends on axioms: \[([^\]]*)\]"
        match = re.search(pattern, text)
        if match:
            axioms = {a.strip() for a in match.group(1).split(",") if a.strip()}
        elif "'" + name + "' does not depend on any axioms" in text:
            axioms = set()
        else:
            raise SystemExit("Missing named axiom report: " + name)
        if not axioms <= allowed:
            raise SystemExit("Nonstandard axioms: " + name + ": " + repr(axioms))
        print(name, sorted(axioms))
print("ALL_RESIDUE_AXIOMS=STANDARD")
