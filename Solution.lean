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
public import research.ExactFarey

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


namespace Erdos1005

/-- Wang–Xie–Zhao, arXiv:2608.15681, Theorem 1.3. -/
def wxzUpper (n : ℕ) : ℕ :=
  n/4 + if n%4 = 0 then 1 else if n%4 = 3 then 4 else 2

def wxzExceptions : Finset ℕ :=
  {7,9,11,15,19,23,25,27,31,35,39,49,51,63,91}

def wxzValue (n : ℕ) : ℕ :=
  wxzUpper n -
    (if n = 15 ∨ n = 27 then 2 else if n ∈ wxzExceptions then 1 else 0)

theorem wxz_exception_bound {n : ℕ} (hn : 92 ≤ n) :
    wxzValue n = wxzUpper n := by
  have h1 : ¬ (n = 15 ∨ n = 27) := by omega
  have h2 : n ∉ wxzExceptions := by
    simp [wxzExceptions]
    omega
  simp [wxzValue, h1, h2]

theorem f_attained {n : ℕ} (hn : 4 ≤ n) :
    ∃ x y : ℚ, BadlyOrdered n x y ∧ betweenCount n x y = f n := by
  rw [f_eq_fVal]
  let m := n/4
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hn' : 4*m ≤ n := by dsimp [m]; omega
  have hbad := badlyOrdered_construction n m hm hn'
  let S := {k : ℕ | ∃ x y : ℚ, BadlyOrdered n x y ∧ betweenCount n x y = k}
  have hne : S.Nonempty := ⟨betweenCount n (Lf m) (Rf m), Lf m, Rf m, hbad, rfl⟩
  exact Nat.sInf_mem hne

theorem f_le_explicit {n : ℕ} (hn : 4 ≤ n) : f n ≤ n/4+6 := by
  rw [f_eq_fVal]
  let m := n/4
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hn1 : 4*m ≤ n := by dsimp [m]; omega
  have hn2 : n ≤ 4*m+3 := by dsimp [m]; omega
  have hsub : {q : ℚ | IsFarey n q ∧ Lf m < q ∧ q < Rf m} ⊆ ↑(Tset m) := by
    rintro q ⟨hF,hL,hR⟩
    exact between_mem_Tset hm hn2 hF hL hR
  have hc : betweenCount n (Lf m) (Rf m) ≤ (Tset m).card := by
    unfold betweenCount
    rw [← Set.ncard_coe_finset (Tset m)]
    exact Set.ncard_le_ncard hsub (Tset m).finite_toSet
  exact (fVal_le_of_badlyOrdered (badlyOrdered_construction n m hm hn1)).trans
    (hc.trans (Tset_card_le m))

theorem wxz_exact_iff {n : ℕ} (hn : 4 ≤ n) :
    f n = wxzValue n ↔
      (∀ x y : ℚ, BadlyOrdered n x y → wxzValue n ≤ betweenCount n x y) ∧
      (∃ x y : ℚ, BadlyOrdered n x y ∧ betweenCount n x y ≤ wxzValue n) := by
  constructor
  · intro h
    constructor
    · intro x y hxy
      rw [← h, f_eq_fVal]
      exact fVal_le_of_badlyOrdered hxy
    · obtain ⟨x,y,hxy,he⟩ := f_attained hn
      exact ⟨x,y,hxy,by rw [he,h]⟩
  · rintro ⟨hl, x,y,hxy,hu⟩
    apply le_antisymm
    · rw [f_eq_fVal]
      exact (fVal_le_of_badlyOrdered hxy).trans hu
    · obtain ⟨a,b,hab,he⟩ := f_attained hn
      rw [← he]
      exact hl a b hab

theorem wxz_of_elementary_and_witness {n : ℕ} (hn : 4 ≤ n)
    (lower : ∀ x : ℚ, (∃ y, BadlyOrdered n x y) →
      wxzValue n ≤ betweenCount n x (elemR x))
    (upper : ∃ x y : ℚ, BadlyOrdered n x y ∧
      betweenCount n x y ≤ wxzValue n) :
    f n = wxzValue n := by
  apply (wxz_exact_iff hn).mpr
  refine ⟨?_,upper⟩
  intro x y h
  exact (lower x ⟨y,h⟩).trans (betweenCount_ge_elementary h)

/-
BLOCKED: exact all-order estimate, not the existing asymptotic bound.
Missing necessary and sufficient lemmas for the all-n theorem:
  wxz_lower :
    ∀ n ≥ 4, ∀ x y : ℚ, BadlyOrdered n x y →
      wxzValue n ≤ betweenCount n x y
  wxz_upper :
    ∀ n ≥ 4, ∃ x y : ℚ, BadlyOrdered n x y ∧
      betweenCount n x y ≤ wxzValue n
For the lower route through elemR, the stronger elementary bound
is sufficient but has not been established at every n.
-/

end Erdos1005

#print axioms Erdos1005.wxz_exception_bound
#print axioms Erdos1005.f_attained
#print axioms Erdos1005.f_le_explicit
#print axioms Erdos1005.wxz_exact_iff
#print axioms Erdos1005.wxz_of_elementary_and_witness


namespace Erdos1005

/-- Reuse the natural-number, reduced-fraction enumerator from the exact
reduction (PR #4). No `Int.Icc` order instance enters execution. -/
def fareyGrid (n : ℕ) : Finset ℚ :=
  Erdos1005Exact.fareyFinset n

theorem mem_fareyGrid {n : ℕ} {q : ℚ} :
    q ∈ fareyGrid n ↔ IsFarey n q :=
  Erdos1005Exact.mem_fareyFinset n q

def gridBetween (n : ℕ) (x y : ℚ) : Finset ℚ :=
  (fareyGrid n).filter (fun q => x < q ∧ q < y)

theorem gridBetween_card (n : ℕ) (x y : ℚ) :
    (gridBetween n x y).card = betweenCount n x y := by
  have he : (↑(gridBetween n x y) : Set ℚ) =
      {q : ℚ | IsFarey n q ∧ x < q ∧ q < y} := by
    ext q
    simp only [Finset.mem_coe, gridBetween, Finset.mem_filter,
      mem_fareyGrid, Set.mem_ofPred_eq]
  unfold betweenCount
  rw [← he, Set.ncard_coe_finset]

def gridBadPairs (n : ℕ) : Finset (ℚ × ℚ) :=
  ((fareyGrid n).product (fareyGrid n)).filter
    (fun p => p.1 < p.2 ∧ p.1.num < p.2.num ∧ p.2.den < p.1.den)

theorem mem_gridBadPairs {n : ℕ} {p : ℚ × ℚ} :
    p ∈ gridBadPairs n ↔ BadlyOrdered n p.1 p.2 := by
  rcases p with ⟨x, y⟩
  simp only [gridBadPairs, Finset.mem_filter, Finset.mem_product,
    mem_fareyGrid, BadlyOrdered, and_assoc]

def gridValues (n : ℕ) : Finset ℕ :=
  (gridBadPairs n).image (fun p => (gridBetween n p.1 p.2).card)

theorem mem_gridValues {n k : ℕ} :
    k ∈ gridValues n ↔
      ∃ x y : ℚ, BadlyOrdered n x y ∧ betweenCount n x y = k := by
  constructor
  · intro h
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp h
    exact ⟨p.1,p.2,mem_gridBadPairs.mp hp,
      (gridBetween_card n p.1 p.2).symm.trans he⟩
  · rintro ⟨x,y,hxy,he⟩
    exact Finset.mem_image.mpr ⟨(x,y),mem_gridBadPairs.mpr hxy,
      (gridBetween_card n x y).trans he⟩

/-- A finite executable certificate. Kernel reduction is sufficient for
small orders; this is not an assumption about the large-order tail. -/
def gridCheck (n : ℕ) : Prop :=
  wxzValue n ∈ gridValues n ∧
  ∀ k ∈ gridValues n, wxzValue n ≤ k

instance (n : ℕ) : Decidable (gridCheck n) := by
  unfold gridCheck
  infer_instance

theorem gridCheck_iff_exact {n : ℕ} (hn : 4 ≤ n) :
    gridCheck n ↔ f n = wxzValue n := by
  constructor
  · rintro ⟨hm,hl⟩
    apply (wxz_exact_iff hn).mpr
    constructor
    · intro x y hxy
      exact hl _ (mem_gridValues.mpr ⟨x,y,hxy,rfl⟩)
    · obtain ⟨x,y,hxy,he⟩ := mem_gridValues.mp hm
      exact ⟨x,y,hxy,he.le⟩
  · intro he
    obtain ⟨x,y,hxy,hcount⟩ := f_attained hn
    refine ⟨mem_gridValues.mpr ⟨x,y,hxy,hcount.trans he⟩,?_⟩
    intro k hk
    obtain ⟨u,v,huv,hkv⟩ := mem_gridValues.mp hk
    rw [← he,← hkv, f_eq_fVal]
    exact fVal_le_of_badlyOrdered huv

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wxz_exact_four_to_nine {n : ℕ} (h₁ : 4 ≤ n) (h₂ : n ≤ 9) :
    f n = wxzValue n := by
  apply (gridCheck_iff_exact h₁).mp
  interval_cases n <;> decide +kernel

/-
BLOCKED: remaining finite orders and the analytic tail.
For any explicit cutoff K ≥ 10 it suffices to prove:
  finite : ∀ n : ℕ, 10 ≤ n → n < K → gridCheck n
  tail : ∀ n : ℕ, K ≤ n → f n = wxzValue n
The latter requires the effective uniform lower bound, not asymptotics
alone. No axiom or unproved declaration introduced for either.
-/

theorem wxz_exact_of_cutoff (K : ℕ) (_hK : 10 ≤ K)
    (finite : ∀ n : ℕ, 10 ≤ n → n < K → gridCheck n)
    (tail : ∀ n : ℕ, K ≤ n → f n = wxzValue n) :
    ∀ n : ℕ, 4 ≤ n → f n = wxzValue n := by
  intro n hn
  by_cases hsmall : n ≤ 9
  · exact wxz_exact_four_to_nine hn hsmall
  · by_cases htail : K ≤ n
    · exact tail n htail
    · exact (gridCheck_iff_exact hn).mp (finite n (by omega) (by omega))

/-- The all-order elementary lower hypothesis suggested above is false.
At order 7, x=2/7 admits the badly ordered partner 3/5, but its elementary
interval (2/7,1/2) has only three fractions, whereas the WXZ value is four. -/
theorem wxz_elementary_uniform_lower_false :
    ¬ (∀ n : ℕ, 4 ≤ n → ∀ x : ℚ, (∃ y, BadlyOrdered n x y) →
      wxzValue n ≤ betweenCount n x (elemR x)) := by
  intro h
  have hbad : BadlyOrdered 7 (mkRat 2 7) (mkRat 3 5) := by
    unfold BadlyOrdered IsFarey
    decide +kernel
  have he : elemR (mkRat 2 7) = mkRat 1 2 := by
    norm_num [elemR, Rat.mkRat_eq_div]
  have hc : betweenCount 7 (mkRat 2 7) (elemR (mkRat 2 7)) = 3 := by
    rw [he, ← gridBetween_card]
    exact Erdos1005Exact.elementary_seven_count
  have hv : wxzValue 7 = 4 := by decide +kernel
  have hh := h 7 (by decide) (mkRat 2 7) ⟨mkRat 3 5, hbad⟩
  rw [hv, hc] at hh
  omega

theorem wxz_fifteen_exception_upper : f 15 ≤ 5 :=
  Erdos1005Exact.fifteen_exception_upper

theorem wxz_twentyseven_exception_upper : f 27 ≤ 8 :=
  Erdos1005Exact.twentyseven_exception_upper


end Erdos1005

#print axioms Erdos1005.mem_fareyGrid
#print axioms Erdos1005.gridBetween_card
#print axioms Erdos1005.mem_gridBadPairs
#print axioms Erdos1005.mem_gridValues
#print axioms Erdos1005.gridCheck_iff_exact
#print axioms Erdos1005.wxz_exact_four_to_nine
#print axioms Erdos1005.wxz_exact_of_cutoff

#print axioms Erdos1005.wxz_elementary_uniform_lower_false
#print axioms Erdos1005.wxz_fifteen_exception_upper
#print axioms Erdos1005.wxz_twentyseven_exception_upper
