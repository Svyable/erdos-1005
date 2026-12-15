# Primitive rectangle: the exact arithmetic obstruction behind atomic inversions

**Unconditional finite Lean theorems**, not the uniform WXZ lower
bound. Stacked on #17 at 5d26b2b8c54fd984e53b0cbc3a99b8f197676d07.
CornerReduction.lean is unchanged. The new file imports it directly.

For an atomic badly ordered pair x=a/b<y=c/d, a<c and d<b, take
any integer e between a and c and natural f between d and b.
These coordinates are nonnegative, satisfy e<=f and 0<f<=n.
If gcd(e,f)=1, the actual reduced rational z=e/f is a Farey point
and x<=z<=y by cross multiplication. If z is an endpoint, it is a
corner. Otherwise the existing atomic two-corner theorem places it
in the low or high corner, which within this rectangle forces
(e,f)=(a,d) or (c,b). Hence

    gcd(e,f)=1 => (e=a or e=c) and (f=b or f=d).

This is a necessary arithmetic obstruction on all rectangle points,
including the boundaries, not a sufficient test for atomicity.

Consequences:
* Every integer strictly between b and d is noncoprime to BOTH
  endpoint numerators. Dually every strictly intermediate numerator
  is noncoprime to BOTH endpoint denominators.
* If a prime power p^k occurs in the open denominator gap, p divides
  both a and c. The symmetric numerator statement holds.
* If gcd(a,c)=1 (especially consecutive numerators), there are no
  prime powers anywhere in the open denominator gap.
* If either endpoint numerator is prime, the denominator gap is
  at most two: otherwise two consecutive integers in that gap would
  both be divisible by that prime, which is impossible.

The last hypothesis cannot simply be deleted. Direct exact Fraction
enumeration at n=200 exhibits the atom (14/191,15/188), with denominator
gap three and neither numerator prime. Its two intermediate denominators
189 and 190 are not prime powers. This is a computational falsifier,
not a universal prime-gap claim. Removing atomicity is also false:
at n=8, the bad interval (1/8,3/5) contains primitive noncorner 2/7.

The prior corner-chain definition is still exact; the rectangle
is only its arithmetic necessary consequence. A possible attack is
to classify primitive-free endpoint rectangles jointly with the chain
condition, or use the common-prime restrictions to sharpen a lower
bound on actual interior counts. No claim that the gaps are universally
bounded by two, that numerators are always consecutive, or that the
known WXZ formula follows.

Verification: Lean 4.35.0-rc2, Mathlib
065356127b1dc0016f66b7283ce0ce2c4055aa55. Parent and PrimitiveRectangle
compile locally with warnings fatal. Nine named axiom reports are
standard-only. Dedicated exact-head isolated CI builds both modules.
No root project build or historical priority claim.

Exact replay in normal and optimized Python: 15,780 atomic intervals,
64,670 lattice points, 775 gap positions, 9,884 prime-numerator caps.
No prime-power gap position occurred in these tested atoms; this is
not evidence that the common-prime branch is impossible in general.
Both falsifier controls passed.
