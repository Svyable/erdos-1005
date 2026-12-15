# Exact Farey upper witnesses

This extends the existing exact reduction and finite checker in PR #8. It formalizes the constructions in van Doorn, [arXiv:2509.00121, Theorem 1](https://arxiv.org/html/2509.00121v1#S2). These are known results, not a new resolution.

For L = 2m/(4m+1) and R = (2m+1)/(4m), the new declarations target:
- every order 4m+1 <= n <= 4m+2, m >= 1: the strict interval has at most m+2 Farey fractions;
- order 4m+3, m >= 2: the strict interval has at most m+4 Farey fractions;
- all m >= 1: f(4m+3) <= m+4, with order seven supplied by the already certified finite case;
- n >= 92 and n mod 4 nonzero: f(n) <= expected(n), the exact formula's upper inequality.

The proof classifies e = b-2a for a reduced fraction a/b. The e=-2 lattice corner has both numerator and denominator even and cannot be reduced. At cap 4m+3, the unique e=1 point and one additional e=-1 point explain the two-unit correction.

## Falsifier and boundary

The integer-strip theorem for cap 4m+3 needs m >= 2. For m=1 the interval (2/5,3/4) contains six Farey fractions of order seven, including 5/7. The displayed chain in the paper therefore needs this small-order qualification. The conclusion f(7) <= 5 remains true and follows from the exact finite theorem. A kernel decision control checks the interval count six.

## Certification

At the first upper-witness commit, these additions are Lean candidates pending the dedicated exact-head workflow. The pre-existing finite checker passed independently at e8f977688af273a9ca345e738168f68085666095; that result does not certify this extension.

Run python3 scripts/verify-farey-upper.py /path/to/pinned/mathlib with Lean 4.33.1. The script checks Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, compiles both modules with warnings fatal, rejects proof escapes, and audits 23 named declarations against propext, Classical.choice, Quot.sound.

## Remaining wall

The uniform exact lower bound, exceptional-order upper witnesses beyond the existing finite range, and effective analytic/finite lower verification remain separate obligations. The residue-zero upper construction is already present in main, but is not imported into this independent module. No all-order exact formula or novelty claim is made. No merge or registry submission is authorized by this note.
