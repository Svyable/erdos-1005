# Exact Farey rank certificates

Status: candidate until the dedicated workflow succeeds at the exact source head.

This work is a child of PR #8, head e8f977688af273a9ca345e738168f68085666095,
on proof/wxz-kernel-replay-dec12-astra. The imported research/ExactFarey.lean
is unchanged; its Git blob is 4867d30abe8110d7ebc08b08fba299908981b60a.
It supplies the existing independently defined Farey set, strict interval
count, exact minimum f, and Wang–Xie–Zhao expected expression.

## Added mathematical bridge

For an endpoint x in any finite linearly ordered set and x < y, split the
points below y into the points below x, the singleton x, and the open
interval (x,y). Consequently

    betweenCount n x y = fareyRank n y - fareyRank n x - 1.

The lower endpoint membership is essential. The upper strict rank already
excludes y. The rank table stores each computed rank before candidate pairs
are formed. The all-order theorem rankedBadCounts_eq proves that the resulting
set of candidate interval counts is exactly the existing badCounts, and
rankedCertificate_sound connects acceptance to the same f. No second
definition of the target or weakening of the numerator/denominator inversion
condition is introduced.

The order-fifteen module targets f(15)=5, the first exceptional correction
minus two in the formula. It has a strict-endpoint control at order four
and a false-value control at order fifteen. Its status is independently
audited after the all-order rank bridge, so an incomplete finite calculation
cannot be mistaken for a completed formula proof.

## Replay and limits

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Run python3 scripts/verify-farey-rank.py /path/to/pinned/mathlib.
The script checks the parent source blob, compiles each module from source
with warnings fatal, and requires all 23 named axiom reports. It rejects
proof escapes and accepts only propext, Classical.choice, and Quot.sound.
The workflow checks out the PR head itself and saves the complete log.

The local executor disconnected before compilation. Only an observed
successful exact-head workflow promotes these candidates. The existing
4..9 theorem's earlier success is not evidence for these new source files.

The full exact formula still requires uniform lower bounds and witnesses
or a proven effective tail with exhaustive middle-range coverage.
The rank-table bridge removes repeated interval counting; it is not an
O(M log n) Fenwick implementation and no runtime bound has been formalized.
The n=15 assertion is one finite case, not an all-order result.

AI-assisted, independently authored additions. No historical novelty claim.
The legacy asymptotic port is not imported. Existing repository licensing
and attribution questions are unchanged. No merge, registry action, or outreach.
