/-
  Erdős Problem 1005 — Challenge (Palomar-style package).

  Definitions and theorem statements copied from
  `FormalConjectures/ErdosProblems/1005.lean`
  (google-deepmind/formal-conjectures, `main` 9c07ad10, fetched live
  2026-12-11; byte-identical to the Svyable fork), where both are still
  `sorry`. `erdos_1005.variants.constant` carries a `formal_proof`
  link there to plby/lean-proofs (the ported proof in
  `Solution/Port.lean`); the main theorem `erdos_1005` has no link.
  A full Palomar registry scan on 2026-12-11 (2,577 entries) found no
  entry for problem 1005.

  Classical results, formalized/ported — not new mathematics.
  `Solution.lean` proves the theorems; it does not import this file
  (Palomar convention: the comparator checks the two agree).
-/
module

public import Mathlib

@[expose] public section

open Filter
open scoped Topology

namespace Erdos1005

/-- A rational `q` is a Farey fraction of order `n` if it lies in `[0, 1]` and has denominator at
most `n`. (Every `q : ℚ` is stored in lowest terms, so `q.den` and `q.num` are the reduced
denominator and numerator.) -/
def IsFarey (n : ℕ) (q : ℚ) : Prop :=
  0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ n

/-- The number of Farey fractions of order `n` strictly between `x` and `y`. -/
noncomputable def betweenCount (n : ℕ) (x y : ℚ) : ℕ :=
  {q : ℚ | IsFarey n q ∧ x < q ∧ q < y}.ncard

/-- `f n` is the largest integer such that any two Farey fractions of order `n` whose indices
differ by at most `f n` are similarly ordered: it is the minimum, over all pairs `x < y` of Farey
fractions of order `n` with `(x.num - y.num) * (x.den - y.den) < 0`, of the number of Farey
fractions strictly between `x` and `y`. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {k | ∃ x y : ℚ, IsFarey n x ∧ IsFarey n y ∧ x < y ∧
    (x.num - y.num) * ((x.den : ℤ) - y.den) < 0 ∧ betweenCount n x y = k}

theorem erdos_1005 :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 c) := by
  sorry

theorem erdos_1005.variants.constant :
    Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 (1 / 4)) := by
  sorry

end Erdos1005
