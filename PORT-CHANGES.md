# Build changes made in the port

`Solution/Port.lean` is a copy of `ErdosProblems/Erdos1005/Proof.lean`
from plby/lean-proofs at commit
`8822f7ddef30fadbd92e1c6ab4ed897af356af5e` (fetched 2026-12-11;
formalization by Ricky Cipollini and Wouter van Doorn with Aristotle;
original Lean v4.33.0), with an attribution header added. To build
against Lean/Mathlib `v4.35.0-rc2`:

- `import Mathlib` became the module header
  `module` / `public import Mathlib` / `@[expose] public section`.
- The trailing `#print axioms source_limit` was removed (the axiom
  audit for the registered theorems lives at the end of
  `Solution.lean` and runs in CI).
- Any further line changes forced by the newer Mathlib are listed
  below as they are made; none may change a statement or a
  definition's meaning.

The source repository has no top-level license file (checked
2026-12-11); the original authors retain all rights in the ported
code.
- `grind +suggestions` (4 occurrences) -> `grind`: in rc2 the
  suggestion engine references a private Mathlib constant
  (`_private...SpectralSequence..._proof_27`) that no longer exists,
  failing elaboration (CI run 2026-12-12).
- One `between_mem_Tset` case: `ring_nf/norm_num/rw [mul_inv_cancel₀]`
  replaced by `simp [Tset]` (goal is `1/2 ∈ Tset m`, and `1/2` is an
  explicit member of `Tset`; rc2 `norm_num` normalizes the goal so
  the rewrite pattern no longer occurs).

## Toolchain pin (2026-12-12)
First tried against Lean/Mathlib v4.35.0-rc2: CI failed —
`grind +suggestions` references a private Mathlib constant that no
longer exists in rc2, plain `grind` does not close those goals, and
one `between_mem_Tset` rewrite pattern no longer occurs after rc2
`norm_num`. Rather than rewriting another author's proof blocks
blind, the package is pinned to the source toolchain
Lean/Mathlib v4.33.0; module headers reverted to plain `import`,
original tactic text restored. Bridge/corollary in Solution.lean
checked by the same CI at v4.33.0.
Correction: the plby file header records Lean/Mathlib v4.33.0 (the
v4.28.0 in the header is the original Woett source); at v4.28.0 CI
fails on unknown `backward.*` options. Final pin: v4.33.0, module
headers restored.
- `maxHeartbeats` raised 1000000 -> 8000000 on `right_count_main` /
  `right_count_upper`: `grind +suggestions` times out / fails at the
  original limit under CI at v4.33.0.
- The two reflected-count `grind +suggestions` goals (identity in
  `(1-w).den`, `(1-z).den`) replaced by deterministic
  `rw [one_sub_den, one_sub_den]; ring` after `ring_nf`: grind timed
  out at 1M heartbeats and failed at 8M under CI; the identity is a
  pure ring identity once `(1-q).den = q.den` is rewritten.
