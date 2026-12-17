# The unchanged elementary lower bound fails on an infinite family

**Status: written proof.** The general family below is not a Lean theorem in this commit. The separate Lean declarations certify only the named finite counts and, after their CI passes, the order-seven falsifier. This derivation does not prove the exact all-order Farey formula.

The sufficient hypothesis in `wxz_of_elementary_and_witness` is stronger than the actual pairwise lower bound. It fails at arbitrarily large orders, so raising the cutoff cannot repair it.

## Exact statement

For every integer \(m\ge1\), put
\[
N=4m+3,\qquad x=\frac{2m+1}{4m+3},\qquad
r=\operatorname{elemR}(x)=\frac{m+1}{2m+1}.
\]
Then
\[
\#\bigl(\mathcal F_N\cap(x,r)\bigr)=m+2.
\]
Moreover, \(x\) admits the badly ordered Farey partner
\[
y=\frac{2m+3}{4m+2}.
\]
For \(m\ge23\), the proposed exact formula has
\(\operatorname{wxzValue}(N)=m+4\). Thus the stronger requirement
\[
\operatorname{wxzValue}(N)\le
\#\bigl(\mathcal F_N\cap(x,\operatorname{elemR}(x))\bigr)
\]
fails by two along an unbounded sequence of actual admissible left endpoints.

## Proof of the exact interval count

Let \(a/b\) be a reduced Farey fraction in the strict interval, with \(1\le b\le N\).

A fraction below \(1/2\) has \(b=2a+k\), \(k\ge1\). The strict lower inequality becomes
\[
(2m+1)(2a+k)<(4m+3)a,
\]
hence \(a>(2m+1)k\). Since the variables are integers,
\[
b=2a+k\ge(4m+3)k+2>N.
\]
Therefore no such fraction occurs.

The value \(1/2\) occurs once. A fraction above \(1/2\) has \(b=2a-k\), \(k\ge1\). The strict upper inequality gives
\[
(2m+1)a<(m+1)(2a-k),
\]
hence \(a>(m+1)k\). Therefore
\[
b=2a-k\ge(2m+1)k+2.
\]
For \(k\ge2\) this is at least \(4m+4>N\). Consequently \(k=1\), and the remaining inequalities are exactly
\[
m+2\le a\le2m+2,\qquad b=2a-1.
\]
Every fraction \(a/(2a-1)\) in this range is reduced, lies in the strict interval, and has denominator at most \(N\). Different values of \(a\) give different fractions. There are \(m+1\) of them, plus \(1/2\), giving \(m+2\).

## Proof that the left endpoint is admissible

The fraction \(x\) is reduced because
\(\gcd(2m+1,4m+3)=1\). The partner \(y\) is reduced because its numerator is odd and
\[
\gcd(2m+3,4m+2)=\gcd(2m+3,4)=1.
\]
Both fractions lie in \([0,1]\) and have denominators at most \(N\). The numerator of \(y\) is larger and its denominator smaller. Cross multiplication gives
\[
(2m+3)(4m+3)-(2m+1)(4m+2)=10m+7>0,
\]
so \(x<y\). Thus this is an actual badly ordered pair, not a relaxed interval profile.

For \(m\ge23\), \(N\ge95\), beyond all fifteen exceptional orders in the stated WXZ formula, so its value is \(m+4\).

## Consequence for the proof plan

The elementary monotonicity inequality remains valid:
\[
\operatorname{betweenCount}(N,x,\operatorname{elemR}(x))
\le \operatorname{betweenCount}(N,x,y).
\]
What fails is asking the smaller count alone to reach the exact WXZ value uniformly. A successful lower bound must retain the actual partner or supply a separate central-case correction. The existing half-case and mod-four results keep their own scopes and certificates.

The formula being formalized is known mathematics: Wang–Xie–Zhao, [Theorem 1.3 and Section 5, arXiv:2608.15681v1](https://arxiv.org/html/2608.15681v1#S5). No novelty claim or registry action follows from this obstruction.
