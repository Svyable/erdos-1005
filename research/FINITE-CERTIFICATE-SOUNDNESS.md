# All-order soundness of the existing Farey checker

## Exact advance

This append-only module extends the current PR #3 checker, including its
concurrent natural-range repair and generic value interface. It leaves all
existing definitions, small-order certificates, and merged #4/#5/#6 results
unchanged.

For every natural n and proposed value v:

- `gridCheckAt_sound`: an accepted certificate implies `f n = v`.
  The proof uses the finite witness to establish nonemptiness. It does not
  invoke the asymptotic theorem or the general `f_attained` theorem.
- `gridCheckAt_domain`: an accepted certificate implies `4 ≤ n`.
- `gridCheckAt_iff_domain_and_exact`: acceptance is exactly
  `4 ≤ n ∧ f n = v`.
- `gridCheckAt_three_falsifier`: `f 3 = 0` but the checker rejects value
  zero at order three. This catches the empty-infimum boundary, which a
  minimum-only interface could otherwise misstate.

The positive direction connects to the existing canonical `f` and
`betweenCount`; no shadow Farey definitions are introduced. The module
imports `Solution`, so the repository's existing provenance and license
flags remain. Avoiding use of an asymptotic theorem in this proof does not
create a license grant or remove imported source files.

## Verification

Lean and Mathlib remain pinned to v4.33.0. Reproduce:

```sh
lake exe cache get
lake build Solution
lake env lean -DwarningAsError=true Solution/FiniteKernelSoundness.lean
```

The dedicated workflow audits all five named declarations and accepts only
propext, Classical.choice, Quot.sound. Below-four empty cases use
`decide +kernel`; no native_decide or custom axiom is used.

The execution environment went offline during dependency preparation.
No local compilation receipt is claimed. Exact-head GitHub Actions is the
certifier; pending or failed CI is not a theorem receipt.

## Wall unchanged

This is a sound finite-certificate interface, not the all-order WXZ exact
formula. Certificates beyond the existing small range, the interval-error
verification through 5,504,797, and the effective tail from 5,504,798 remain
separate obligations. No novelty, Palomar submission, upstream change, or
merge is claimed.

Mathematical source: Wang–Xie–Zhao, Theorem 1.3 and Section 5,
https://arxiv.org/html/2608.15681v1 .
