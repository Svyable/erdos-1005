# Exact Farey finite kernel replay

Status: candidate pending this branch's exact-head CI; no all-order formula or novelty claim.

This child of research/exact-farey-reduction at c39c86496fdbfaec8571f99826b73334499fa13c integrates the finite 4..9 goal of PR #3 with PR #4's independently derived reduced-fraction enumerator. It adds no second copy of the mathematical definitions or asymptotic port.

## What was repaired

The failed PR #3 run 48940734654 used an integer interval whose inferred order instance was noncomputable, followed by a failed bad-pair equivalence. Marking the checker noncomputable would defeat kernel computation. The existing PR #4 enumerator instead uses natural denominators, coprime natural numerators and mkRat. The new finiteCertificate is an executable exact lower-and-upper certificate, connected to precisely the same f by finiteCertificate_sound.

The exact_four_to_nine theorem targets every integer n with 4 ≤ n ≤ 9, including strict open endpoints. There is also a false-value control f(4) ≠ 1 and expected-formula controls at 15,27,91,92,5000,5001,5504797,5504798. The latter controls do not prove the value of f at those orders.

## Verification

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Run python3 scripts/verify-farey-kernel.py /path/to/pinned/mathlib with that compiler in PATH. The script compiles the whole independent module with warnings fatal and requires exactly 12 named standard-axiom reports. All numerical proofs use kernel reduction. The dedicated workflow checks the PR head itself, independently of the old asymptotic port.

The local executor went offline before corrected-source compilation. Only an observed successful exact-head Actions run can promote this candidate. No compiler result is inherited from PR #3 or #4.

## Exact remaining wall

The known Wang–Xie–Zhao formula (arXiv:2608.15681v1, Theorem 1.3 and §5) still needs exact lower/upper certificates from order 10 onward, including the middle interval verifier through 5,504,797 and the effective analytic theorem from 5,504,798. Theorem exact_of_cutoff states the remaining finite and tail obligations without assuming an unproved declaration. No all-n result follows from the six finite cases.

References: https://github.com/Svyable/erdos-1005/pull/3 ; https://github.com/Svyable/erdos-1005/pull/4 ; https://arxiv.org/html/2608.15681v1

AI-assisted. Original independently authored additions. Existing source/port attribution and licensing remain in the repository. No merge, upstream submission, or registry action.
