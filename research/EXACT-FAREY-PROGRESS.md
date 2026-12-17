# Exact Farey finite checker integration

## Source revisions

- PR #3: `e1aa3cdc8fd3d43a474ae1591cf21bea44da4de3`, finite checker that failed on `Int.instConditionallyCompleteLinearOrder`.
- Concurrent PR #3 repair: `207c4a5d20c682e83ce7e95c2e51a95f8ee066c9`, merged into this branch; preserve its kernel decision mode and warning fixes.
- PR #4: `c39c86496fdbfaec8571f99826b73334499fa13c`, exact enumeration and minimum reduction.
- Wang–Xie–Zhao, [arXiv:2608.15681v1, Theorem 1.3](https://arxiv.org/html/2608.15681v1#S5): known mathematics, no novelty claim.

## Change

Use PR #4's natural-number, coprime, `mkRat` enumeration as the single source of Farey fractions for PR #3's executable grid. Keep strict inequalities on both interval boundaries. Repair the product-pattern proof and warning failures, and add the independent `Erdos1005Exact.exact_four_to_nine` kernel theorem with a named axiom gate.

The target definitions `Erdos1005.f`, `BadlyOrdered`, `betweenCount`, and the WXZ formula are unchanged. The asymptotic port is unchanged.

## Verification status at submission

Local compilation was interrupted by shared-environment disk and memory exhaustion, followed by an offline workspace. These changes are candidates until the Actions run for this exact head passes. Prior green evidence for PR #4 is not transferred to the integration.

CI explicitly checks out the pull request head, builds the project, then checks both `research/ExactFarey.lean` and `Solution.lean` with warnings as errors. Named transitive axiom sets must be subsets of `propext`, `Classical.choice`, `Quot.sound`; no `native_decide`, custom axiom, or admitted theorem is introduced.

## Exact remaining wall

Even after the finite kernel proof passes, the all-order WXZ formula still needs uniform lower and upper/witness bounds. The intervals through 5000, 5001–5,504,797, and the effective tail from 5,504,798 are not certified here. The two −2 exceptions (15,27), largest −1 exception 91, and transition 91/92 are not certified by the theorem for orders 4–9.

Reproduce with `lake build`, `lake env lean -DwarningAsError=true research/ExactFarey.lean`, and `lake env lean -DwarningAsError=true Solution.lean`.

No registry, upstream, or merge action is included.

## Additional concrete controls

Candidate theorem `wxz_elementary_uniform_lower_false` isolates a false sufficient hypothesis: at n=7, x=2/7 with actual badly ordered partner y=3/5 has only three fractions in the elementary interval (2/7,1/2), while the formula requires four. Therefore the all-order proof cannot use that stronger elementary lower bound unchanged.

Candidate upper witnesses at n=15 and n=27 use (2/15,3/14) and (8/27,9/26), with strict counts five and eight. These establish only upper bounds until lower bounds are supplied. Their computations are kernel reduction, not native_decide. Exact-head CI is required before certification.

## Main integration

Merged main `33d5884a7b8b414bfab6d1bc5b406cf2c9741a92` as a parent, preserving its separate half-case files and seven mod-four upper-bound declarations. These pre-existing results are not attributed to this change. This also removes merge conflicts that prevented Actions from starting.

The first integrated CI run, `48981536675` at `653935e6c2e5113703d233519b792218fe6a90aa`, failed because the source-assembly marker omitted the new declarations while retaining their audit names. The five donor reduction declarations reported only standard axioms. The next revision inserts the declarations at a checked marker; successful certification still requires its own run.

## Current main integration

The landing integration preserves main’s generic checker, exact orders four through eleven, and all existing negative controls. It also preserves the certified `research/ExactFarey.lean` blob `4867d30abe8110d7ebc08b08fba299908981b60a` used by the rank and residue audits. The six additional exception declarations and three canonical wrappers live in the separately built `research/ExactFareyExceptions.lean` bridge. This legacy-import bridge can import both the existing modular Solution and the pinned legacy ExactFarey source without modifying either. The wrappers use the existing exact count identity. No weaker checker replaces main’s implementation. Fresh exact-head CI must certify this combined source before landing.
