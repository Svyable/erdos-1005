# All-residue upper witnesses for the exact Farey formula

## Status

Lean candidate until the dedicated workflow succeeds at this branch's exact head.
The local execution environment went offline while the first replay was pending;
no local exit-zero or axiom claim is made.

This is a formalization of known mathematics: Wouter van Doorn,
[Theorem 1, arXiv:2509.00121v1](https://arxiv.org/html/2509.00121v1#S2).
The exact target is Wang–Xie–Zhao's
[Theorem 1.3, arXiv:2608.15681](https://arxiv.org/pdf/2608.15681).
No historical novelty, complete formula, or external submission is claimed.

## Precise increment

Main at 33d5884a7b8b414bfab6d1bc5b406cf2c9741a92 already proves the
residue-zero upper witness. This adds the remaining residues using

- x = 2m/(4m+1), y = (2m+1)/(4m);
- at most m+2 intervening Farey fractions if n <= 4m+2, for m >= 1;
- at most m+4 intervening Farey fractions if n <= 4m+3, for m >= 2.

The rational endpoints are certified reduced before comparing their actual
numerators and denominators. Candidate rays are indexed by natural ranges.

The wrapper uses the existing canonical IsFarey, betweenCount, BadlyOrdered
and f definitions. Its headline is f(n) <= U(n) for all n >= 4,
and hence f(n) <= wxzValue(n) for all n >= 92.

## Boundary falsifier

The generic residue-three witness cannot simply be asserted for m=1.
At n=7, 5/7 is a further interior Farey fraction between 2/5 and 3/4;
it is absent from the five-element generic candidate set. The source's displayed
sequence therefore needs a small-order repair at this boundary. The upper bound
itself remains true. A separate certified pair 1/6,2/5 has at most four intervening
fractions: 1/5,1/4,2/7,1/3.

The new source includes both the omitted-fraction control and that separate
order-seven proof.

## Exact remaining wall

The all-order lower inequality wxzValue(n) <= betweenCount(n,x,y) for every
badly ordered pair remains open here. For n < 92, the exceptional orders still
need their sharper upper witnesses or exact finite certificates; the order-seven
upper witness is included in this module. This branch does not certify a larger
finite checker or effective analytic tail.

## Provenance and licensing

No external proof code was copied into these new modules. The standalone core is
an independent Lean proof of the elementary arithmetic and counting argument.
Canonical wrappers import the existing Solution port, so the inherited missing
license flag documented in PORT-CHANGES.md remains.

AI-assisted. Isolated draft only; no merge or registry action.
