# Known Farey upper witnesses in all four residue classes

## Scope and provenance

This is a formalization of the known upper bound from Wouter van Doorn,
[arXiv:2509.00121v1, Theorem 1](https://arxiv.org/html/2509.00121v1).
Wang, Xie and Zhao restate that upper bound as Theorem 1.1 of
[arXiv:2608.15681v1](https://arxiv.org/html/2608.15681v1), before their exact
formula with fifteen exceptional orders. No historical novelty is claimed.
This module contains a new Lean implementation of the mathematical
construction; no external verifier code is copied. The existing
Solution/Port.lean provenance and license flags remain inherited.

For n=4m+r, the known bound is U(n)=m+1 if r=0, m+2 if r=1 or 2,
and m+4 if r=3. The existing module covers r=0. For the remaining classes,
the endpoints are

  x = 2m/(4m+1), y = (2m+1)/(4m).

## Independent integer-layer proof

For an intermediate reduced fraction a/b, cross multiplication gives

  2m b < (4m+1)a,     4m a < (2m+1)b.

If m>=2 and b<=4m+3, the integer t=b-2a must be one of -2,-1,0,1.
The four cases have the following exact forms.

- t=0: the value is 1/2.
- t=-1: b=2a-1 with m+1<=a<=2m+2.
- t=-2: a=2m+2 and b=4m+2. Its reduced value duplicates
  (m+1)/(2m+1), already in the t=-1 family.
- t=1: a=2m+1 and b=4m+3.

Thus the base candidate set is 1/2 together with a/(2a-1) for
m+1<=a<=2m+1. It has at most m+2 elements. Only denominator 4m+3 can
add the two values (2m+1)/(4m+3) and (2m+2)/(4m+3). This proves the
residue upper bounds by finite cardinality, with no asymptotic input.

## Boundary control

The m>=2 premise matters. At m=1,n=7, the displayed shifted pair is
2/5 < 3/4, and it has six intermediate Farey fractions, including 5/7.
The generic m+4 candidate count would be five, so that construction
must not be used unchanged at this boundary. The already certified
finite theorem gives f(7)=4 and handles all orders 4 through 11.
A separate kernel control records this exact discrepancy.

## Consequence for the exact-formula gate

The new declarations target:

- f_le_wxzUpper: for every n>=4, f(n)<=U(n);
- wxz_upper_ge92: an actual badly ordered pair with interval count
  at most wxzValue(n) for every n>=92;
- wxz_exact_ge92_iff_lower: throughout n>=92, the exact formula is
  equivalent to the canonical lower inequality for every bad pair.

No lower inequality is supplied by this module. The unproved work is the
effective all-order lower bound and the finite exceptional improvements
outside the already certified 4--11 range. The known limit does not
discharge either obligation.

## Verification

Candidate until the dedicated exact-head Farey residue upper audit passes.
The gate compiles Solution/ResidueUpper.lean with fatal warnings, scans
admitted-proof tokens, and checks eleven named transitive axiom reports
against propext, Classical.choice, Quot.sound. It also builds the existing
canonical checker. No source declaration is allowed to inherit proof
status from the earlier checker-only CI.
