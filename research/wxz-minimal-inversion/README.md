# Atomic inversions and the two-corner chain reduction

Unconditional finite reduction of the lower-bound side of #1005, not
the full known exact Wang–Xie–Zhao formula. Pinned main
33d5884a7b8b414bfab6d1bc5b406cf2c9741a92: literal snapshots of
IsFarey, betweenCount, BadlyOrdered, fVal in Solution/Port.lean and
f in Solution.lean. The standalone namespace avoids changing those
definitions; f_eq_fVal proves their equivalence internally.

Atomic(n,x,y) means a bad Farey pair contains no proper bad subinterval.
Moving either endpoint inward strictly reduces the interior count,
since the moved Farey endpoint was counted in the original interior.
Thus every bad pair contains an atomic one and every minimizing pair
is atomic. For x=a/b<y=c/d, with a<c and d<b, each actual interior
z=e/f of an atomic interval lies in exactly one of
    e<=a and f<=d   (Low)
    c<=e and b<=f   (High).
Otherwise x,z or z,y is a smaller bad interval. Moreover, the actual
interior reduced-coordinate points are totally comparable in the
componentwise partial order: two incomparable points give an
inner bad pair. These conditions are also sufficient for atomicity.
No arbitrary integer lattice points substitute for reduced fractions.

Headline canonical_lower_iff_atomic: if n>=4, then t<=f(n) iff every
atomic pair contains at least t order-n Farey fractions. This is
an exact all-order reduction and a smaller geometric search problem.
The required lower bound for the resulting corner-chain intervals
remains open in the repository.

The replay computes Farey lists independently via exact Fraction,
checks the corner-chain equivalence and the minimal objective for
orders 4..30. Finite controls are not an asymptotic proof.

Standalone pin Lean 4.35.0-rc2, Mathlib
065356127b1dc0016f66b7283ce0ce2c4055aa55. Dedicated isolated CI, not
the root 4.33.0 project. No priority or external submission claim.

Actual replay: 71,718 bad pairs, 793 atomic pairs, identical normal
and optimized Python output. Corner-only falsifier at order 7:
x=1/4, y=2/3, all seven interior fractions lie in the two corners,
but (2/7,3/5) is a proper bad subinterval. This particular control is
computational; the characterization theorem is kernel checked.
