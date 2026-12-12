/-
  Erdős Problem 1005 — Solution.

  Proves, with definitions and statements identical to `Challenge.lean`
  / formal-conjectures `FormalConjectures/ErdosProblems/1005.lean`
  (main 9c07ad10, fetched 2026-12-11):

  * `erdos_1005.variants.constant` — `f n / n → 1/4` (Cipollini and
    GPT-5.5; formalised by Cipollini, van Doorn and Aristotle — the
    ported proof in `Solution/Port.lean`, plus the `f = fVal` wrapper
    from plby/lean-proofs `Erdos1005.lean` at 8822f7dd, attributed
    below);
  * `erdos_1005` — `∃ c > 0, f n / n → c` (corollary with `c = 1/4`;
    the main theorem row, unlinked `sorry` in formal-conjectures).

  Background: Mayer [Ma42] `f(n) → ∞`, Erdős [Er43] `f(n) ≫ n`,
  van Doorn [vD25b] `(1/12 - o(1))n ≤ f(n) ≤ n/4 + O(1)`.

  Classical formalization/port plus corollary — not new mathematics,
  no novel resolution claimed. No Palomar entry for 1005 existed in the
  full registry scan of 2026-12-11 (2,577 entries).
-/
module

public import Solution.Port

@[expose] public section

open Filter
open scoped Topology

namespace Erdos1005

/-- `f n` is the largest integer such that any two Farey fractions of order `n` whose indices
differ by at most `f n` are similarly ordered: it is the minimum, over all pairs `x < y` of Farey
fractions of order `n` with `(x.num - y.num) * (x.den - y.den) < 0`, of the number of Farey
fractions strictly between `x` and `y`. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {k | ∃ x y : ℚ, IsFarey n x ∧ IsFarey n y ∧ x < y ∧
    (x.num - y.num) * ((x.den : ℤ) - y.den) < 0 ∧ betweenCount n x y = k}

/-- Wrapper lemma from plby/lean-proofs `Erdos1005.lean` (8822f7dd,
Cipollini–van Doorn–Aristotle): the fc product condition is the ported
`BadlyOrdered` condition. -/
theorem badlyOrdered_iff_product_neg {n : ℕ} {x y : ℚ} :
    BadlyOrdered n x y ↔ IsFarey n x ∧ IsFarey n y ∧ x < y ∧
      (x.num - y.num) * ((x.den : ℤ) - y.den) < 0 := by
  constructor
  · rintro ⟨hx, hy, hxy, hnum, hden⟩
    refine ⟨hx, hy, hxy, mul_neg_of_neg_of_pos (sub_neg.mpr hnum) ?_⟩
    exact sub_pos.mpr (by exact_mod_cast hden)
  · rintro ⟨hx, hy, hxy, hprod⟩
    rcases mul_neg_iff.mp hprod with ⟨hnum, hden⟩ | ⟨hnum, hden⟩
    · have hyNum : 0 ≤ y.num := Rat.num_nonneg.mpr hy.1
      have hyDen : (0 : ℤ) < y.den := by exact_mod_cast y.pos
      rw [Rat.lt_iff] at hxy
      exfalso
      nlinarith [mul_pos hnum hyDen, mul_nonneg hyNum (neg_nonneg.mpr hden.le)]
    · have hden' : (y.den : ℤ) < x.den := sub_pos.mp hden
      exact ⟨hx, hy, hxy, by omega, by exact_mod_cast hden'⟩

theorem f_eq_fVal (n : ℕ) : f n = fVal n := by
  unfold f fVal
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq, badlyOrdered_iff_product_neg, and_assoc]

theorem erdos_1005.variants.constant :
    Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 (1 / 4)) := by
  simpa only [f_eq_fVal] using source_limit

theorem erdos_1005 :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 c) :=
  ⟨1 / 4, by norm_num, erdos_1005.variants.constant⟩

end Erdos1005

#print axioms Erdos1005.erdos_1005.variants.constant
#print axioms Erdos1005.erdos_1005
