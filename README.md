# Erdős Problem 1005: similarly ordered Farey fractions, constant 1/4

**Label: unconditional classical formalization (port + corollary) — not
novel mathematics, not a novel resolution, not conditional, not a
reduction.** Registry-formalization rows only.

Let `f(n)` be the minimum, over badly ordered pairs of Farey fractions
of order `n`, of the number of Farey fractions strictly between them
(definitions and statements verbatim from google-deepmind/
formal-conjectures `FormalConjectures/ErdosProblems/1005.lean`, main
`9c07ad10`, fetched 2026-12-11). This package proves, in Lean 4 /
Mathlib `v4.33.0` (pinned to the source formalization's toolchain;
the port does not elaborate under v4.35.0-rc2 — see PORT-CHANGES.md):

| Theorem | Statement | Source |
|---|---|---|
| `Erdos1005.erdos_1005.variants.constant` | `f n / n → 1/4` | Cipollini + GPT-5.5; formalised by Cipollini, van Doorn and Aristotle |
| `Erdos1005.erdos_1005` | `∃ c > 0, f n / n → c` | corollary, `c = 1/4` (main theorem row) |

Background: Mayer [Ma42], Erdős [Er43], van Doorn [vD25b]
(arXiv:2509.00121) `(1/12 - o(1))n ≤ f(n) ≤ n/4 + O(1)` and the `1/4`
conjecture. A full Palomar registry scan 2026-12-11 (2,577 entries)
found no entry for problem 1005. In formal-conjectures, `constant` is
`formal_proof`-linked to the source formalization ported here and the
main theorem is an unlinked `sorry`.

## Provenance

`Solution/Port.lean` (5,325 lines) is the Cipollini–van Doorn–Aristotle
formalization from
[plby/lean-proofs `Erdos1005/Proof.lean`](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos1005/Proof.lean)
at commit `8822f7dd` (fetched 2026-12-11; combined source
Woett/Lean-files `ErdosProblem1005.lean`, original Lean v4.33.0),
copied with full attribution. That repository carries no top-level
license file (checked 2026-12-11); the original authors retain all
rights in the ported file. Port changes are listed in
`PORT-CHANGES.md`. `Solution.lean` adds the `f = fVal` wrapper from
plby `Erdos1005.lean` (attributed inline) and the main-theorem
corollary. Note the honest size: the fc-linked wrapper is 48 lines,
but the proof it imports is the 5,325-line file ported here.

## Verify

```bash
lake exe cache get
lake build
lake env lean Solution.lean   # prints the axiom audit for both theorems
```

CI builds both modules and requires both theorems to depend only on
`propext`, `Classical.choice`, `Quot.sound`, with no `sorry` in the
solution path (`Challenge.lean` carries the comparator `sorry`s by
design).

Submission to Palomar and any upstream formal-conjectures PR are
Sven's per-action decisions; nothing here has been submitted.

## Wang–Xie–Zhao exact formula: interface only, NOT proved here

Wang–Xie–Zhao (arXiv:2608.15681, Theorem 1.3) give the exact value
`f(n) = U(n) − 2` for n ∈ {15, 27}, `U(n) − 1` for
n ∈ {7, 9, 11, 15, 19, 23, 25, 27, 31, 35, 39, 49, 51, 63, 91} ∖ {15, 27},
and `U(n)` otherwise, where `U(4m) = m+1`, `U(4m+1) = U(4m+2) = m+2`,
`U(4m+3) = m+4`. `Solution.lean` pins this as `wxzValue` and proves
only the interface: `wxz_exact_iff` (the formula is equivalent to the
pair of all-n Farey bounds `wxz_lower`/`wxz_upper`, stated in the
blocking comment), `f_attained`, and the explicit bound
`f n ≤ n/4 + 6`. The all-n exact inequalities are **not** proved in
this package; finite verification through n = 160 (two independent
Farey generations) lives in Svyable/erdos-650 `research/f3/check_f3.py`
and is not an all-n certification. No Palomar duplicate clearance for
the exact formula is claimed. The license flag above is unchanged:
the ported `Solution/Port.lean` has no verified license, so this
package remains reference-only for submission purposes until that is
resolved.
