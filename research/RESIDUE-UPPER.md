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

The residue module passed its dedicated exact-head audit at
c63ec7e88dc3961a46467f9677040531510e9f32, run 48986524615,
job 150671167735: all eleven named declarations use standard axioms only,
fatal warnings and source-token gates passed. The exceptional extension
below requires its own new exact-head receipt.
The gate compiles Solution/ResidueUpper.lean with fatal warnings, scans
admitted-proof tokens, and checks eleven named transitive axiom reports
against propext, Classical.choice, Quot.sound. It also builds the existing
canonical checker. No source declaration is allowed to inherit proof
status from the earlier checker-only CI.


## Every exceptional upper value: clipped-grid certificates

Solution/ExceptionalUpper.lean supplies a general certificate theorem.
If x<q<y, q is Farey of order n, and y*n<K+1, then the reduced numerator
of q is at most K. Thus a finite grid with 0<=numerator<=K and
1<=denominator<=n covers every intermediate Farey fraction. The grid is
filtered by the strict interval before rational values are deduplicated;
this avoids counting or searching all badly ordered pairs.

The certificate checks three obligations: the proposed x,y are an actual
BadlyOrdered pair in the original definition; the cutoff inequality holds
at this same n; and the clipped interval has at most wxzValue(n) values.
All finite computations use decide +kernel.

| n | x | y | K | certified count target |
|---:|---:|---:|---:|---:|
| 15 | 2/15 | 3/14 | 3 | 5 |
| 19 | 5/18 | 6/17 | 6 | 7 |
| 23 | 7/22 | 8/21 | 8 | 8 |
| 25 | 4/25 | 5/24 | 5 | 7 |
| 27 | 8/27 | 9/26 | 9 | 8 |
| 31 | 6/31 | 7/30 | 7 | 10 |
| 35 | 4/35 | 5/34 | 5 | 11 |
| 39 | 5/36 | 6/35 | 6 | 12 |
| 49 | 6/49 | 7/48 | 7 | 13 |
| 51 | 6/49 | 7/48 | 7 | 15 |
| 63 | 20/63 | 21/62 | 21 | 18 |
| 91 | 6/91 | 7/90 | 7 | 25 |

The exceptions 7,9,11 use the existing exact finite theorem. The table was
found by independent exact integer enumeration; that enumeration is
discovery evidence, not the proof. The Lean certificates are the verifier.

The explicit cutoff cannot be deleted. The negative control chooses K=0
at n=4: the clipped count is zero while the canonical minimum is two,
and the required cutoff inequality is false.

Combining these certificates with the residue theorem gives
wxz_upper_all and wxz_witness_all for every n>=4. The companion theorem
wxz_exact_all_iff_lower states precisely that the full exact formula is
now equivalent to the universal lower inequality on all actual bad pairs.
No lower inequality is proved here. These nine additional declarations
remain candidates until the expanded dedicated audit passes.
