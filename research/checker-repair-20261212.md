# Exact Farey checker: generic value certificate and controls

This extends draft PR #3 on top of its concurrent repair at
207c4a5d20c682e83ce7e95c2e51a95f8ee066c9 and its integration of main
at 902ccb3441b899ea1de0414749a982c3df99bbdc. Those earlier changes
are preserved; the new delta is the arbitrary-value theorem and tests. The existing Nat-based
grid and pair destructuring repair are preserved and not claimed as
new work in this extension.

## Exact theorem

For every natural order n >= 4 and proposed natural value v,
gridCheckAt n v is equivalent to Erdos1005.f n = v. The finite grid
enumerates the same reduced rational values as the canonical
IsFarey definition, and gridBetween_card connects its count to
Set.ncard. All declarations use the existing definitions in
Solution.lean / Solution.Port; there are no shadow target definitions.

The extension certifies the known Wang--Xie--Zhao formula for
4 <= n <= 11. It adds named negative certificates: the uncorrected
upper expression at n=7 is rejected, reducing the correct answer
at n=4 by one is rejected, and gridValues 3 is empty. The empty
case explains why the generic completeness theorem includes n>=4.

## Validation and status

The finite proof terms use decide +kernel. No native_decide is used.
CI builds the exact branch, re-elaborates Solution.lean with warnings
as errors, and requires every named new theorem's transitive axioms
to be a subset of propext, Classical.choice, Quot.sound.
Missing reports or any other axiom fail the gate.

The local workspace went offline while dependencies were being
prepared, before this extension could be Lean-tested locally.
The exact-head GitHub Actions result is the certification record;
this note does not treat a prepared candidate or a different branch's
successful build as evidence for the current head.

## Exact wall

The all-n known formula remains unproved here. The generic cutoff
reduction still needs both a finite-range certificate and a uniform
tail theorem. In Wang--Xie--Zhao, arXiv:2608.15681v1, Section 5,
the explicit analytic tail begins at n=5,504,798; smaller intervals
require direct enumeration and refined discrepancy certificates.
Checking 4 through 11 does not replace any of those obligations.

Known classical formalization progress, not a new mathematical
resolution. The inherited unverified license on Solution/Port.lean
remains flagged in README and PORT-CHANGES. No Palomar or upstream
submission is performed.
