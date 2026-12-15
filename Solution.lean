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
public import research.ExactFareyExceptions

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

/-- The exact upper-bound construction for n divisible by four.
See van Doorn, arXiv:2509.00121, Theorem 1. -/
theorem four_integer_class {m a b : ℤ}
    (hm : 1 ≤ m) (hb : b ≤ 4*m)
    (hl : (2*m-1)*b < 4*m*a)
    (hr : (4*m-1)*a < 2*m*b) :
    b=2*a ∨ (b=2*a+1 ∧ m≤a ∧ a≤2*m-1) := by
  have hu : b ≤ 2*a+1 := by
    by_contra! h
    have h1 : 0 ≤ m := by omega
    have h2 : 0 ≤ b-2*a-2 := by omega
    nlinarith [mul_nonneg h1 h2]
  have hlow : 2*a ≤ b := by
    by_contra! h
    have hm0 : 0 ≤ 4*m-1 := by omega
    have h2 : 0 ≤ 2*a-b-1 := by omega
    have hb' : 4*m ≤ b := by
      by_contra! hh
      nlinarith [mul_nonneg hm0 h2]
    have hh : 0 ≤ 2*a-b-2 := by omega
    nlinarith [mul_nonneg hm0 hh]
  rcases (show b=2*a ∨ b=2*a+1 by omega) with h | h
  · exact Or.inl h
  · right
    refine ⟨h,?_,by omega⟩
    rw [h] at hl
    nlinarith

noncomputable def fourCandidates (m : ℕ) : Finset ℚ :=
  insert (1/2) ((Finset.Icc (m : ℤ) (2*(m : ℤ)-1)).image
    (fun a : ℤ => (a : ℚ)/(2*(a : ℚ)+1)))

theorem fourCandidates_card (m : ℕ) :
    (fourCandidates m).card ≤ m+1 := by
  classical
  unfold fourCandidates
  apply (Finset.card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply Finset.card_image_le.trans
  rw [Int.card_Icc]
  have he : 2*(m : ℤ)-1+1-(m : ℤ) = (m : ℤ) := by omega
  rw [he]
  simp

theorem four_mem_candidates {m : ℕ} (hm : 1 ≤ m) {q : ℚ}
    (ha : 1 ≤ q.num) (hb : (q.den : ℤ) ≤ 4*(m : ℤ))
    (hl : (2*(m : ℤ)-1)*(q.den : ℤ) < 4*(m : ℤ)*q.num)
    (hr : (4*(m : ℤ)-1)*q.num < 2*(m : ℤ)*(q.den : ℤ)) :
    q ∈ fourCandidates m := by
  classical
  have hm' : (1:ℤ) ≤ m := by exact_mod_cast hm
  rcases four_integer_class hm' hb hl hr with h | ⟨h,hmin,hmax⟩
  · have hq : q = (1:ℚ)/2 := by
      rw [← Rat.num_div_den q]
      have hd : (q.den : ℚ) = 2*(q.num : ℚ) := by exact_mod_cast h
      rw [hd]
      have hpos : (0:ℚ) < q.num := by exact_mod_cast (show 0 < q.num by omega)
      field_simp
    rw [hq, fourCandidates]
    exact Finset.mem_insert_self _ _
  · apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr
    refine ⟨q.num,Finset.mem_Icc.mpr ⟨hmin,hmax⟩,?_⟩
    have hd : (q.den : ℚ) = 2*(q.num : ℚ)+1 := by exact_mod_cast h
    rw [← hd, Rat.num_div_den]

theorem between_four_le (m : ℕ) (hm : 1 ≤ m) :
    betweenCount (4*m) (Lf m) (Rf m) ≤ m+1 := by
  have hsub : {q : ℚ | IsFarey (4*m) q ∧ Lf m < q ∧ q < Rf m} ⊆ ↑(fourCandidates m) := by
    rintro q ⟨hF,hL,hR⟩
    obtain ⟨ha,_,hb,hl,hr⟩ := between_ineqs hm hF hL hR
    have hb' : (q.den : ℤ) ≤ 4*(m : ℤ) := by exact_mod_cast hb
    exact four_mem_candidates hm ha hb' hl hr
  have hc : betweenCount (4*m) (Lf m) (Rf m) ≤ (fourCandidates m).card := by
    unfold betweenCount
    rw [← Set.ncard_coe_finset (fourCandidates m)]
    exact Set.ncard_le_ncard hsub (fourCandidates m).finite_toSet
  exact hc.trans (fourCandidates_card m)

theorem wxz_four_value (m : ℕ) : wxzValue (4*m) = m+1 := by
  have hmod : (4*m)%4 = 0 := by omega
  have hd : (4*m)/4 = m := by omega
  have hnot : (4*m) ∉ wxzExceptions := by
    simp [wxzExceptions]
    omega
  have hnot' : ¬ (4*m = 15 ∨ 4*m = 27) := by omega
  simp [wxzValue,wxzUpper,hmod,hd,hnot,hnot']

theorem wxz_upper_four (m : ℕ) (hm : 1 ≤ m) :
    ∃ x y : ℚ, BadlyOrdered (4*m) x y ∧
      betweenCount (4*m) x y ≤ wxzValue (4*m) := by
  refine ⟨Lf m,Rf m,badlyOrdered_construction (4*m) m hm le_rfl,?_⟩
  rw [wxz_four_value]
  exact between_four_le m hm

theorem f_four_mul_le (m : ℕ) (hm : 1 ≤ m) : f (4*m) ≤ m+1 := by
  rw [f_eq_fVal]
  exact (fVal_le_of_badlyOrdered (badlyOrdered_construction (4*m) m hm le_rfl)).trans
    (between_four_le m hm)

/-
BLOCKED (not declarations):
  wxz_lower :
    ∀ n ≥ 4, ∀ x y : ℚ, BadlyOrdered n x y →
      wxzValue n ≤ betweenCount n x y
  wxz_upper_nonfour :
    ∀ n ≥ 4, n % 4 ≠ 0 →
      ∃ x y : ℚ, BadlyOrdered n x y ∧
        betweenCount n x y ≤ wxzValue n
-/

end Erdos1005

#print axioms Erdos1005.four_integer_class
#print axioms Erdos1005.fourCandidates_card
#print axioms Erdos1005.four_mem_candidates
#print axioms Erdos1005.between_four_le
#print axioms Erdos1005.wxz_four_value
#print axioms Erdos1005.wxz_upper_four
#print axioms Erdos1005.f_four_mul_le


namespace Erdos1005

/-- Computable enumeration of all reduced rational values, with duplicates
removed by Finset.image. No noncomputable choice in the checker. -/
def fareyGrid (n : ℕ) : Finset ℚ :=
  (((Finset.range (n + 1)).product (Finset.Icc (1 : ℕ) n)).image
    (fun p : ℕ × ℕ => (p.1 : ℚ) / (p.2 : ℚ))).filter
      (fun q => 0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ n)

theorem mem_fareyGrid {n : ℕ} {q : ℚ} :
    q ∈ fareyGrid n ↔ IsFarey n q := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    apply Finset.mem_filter.mpr
    refine ⟨?_, h⟩
    apply Finset.mem_image.mpr
    have hn0 : 0 ≤ q.num := Rat.num_nonneg.mpr h.1
    have hnd : q.num ≤ (q.den : ℤ) := by
      simpa [Rat.le_iff] using h.2.1
    have hnn : q.num ≤ (n : ℤ) :=
      hnd.trans (by exact_mod_cast h.2.2)
    refine ⟨(q.num.natAbs,q.den), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr ?_,
        Finset.mem_Icc.mpr ⟨q.pos,h.2.2⟩⟩,?_⟩
    · have hcast := Int.natAbs_of_nonneg hn0
      omega
    · rw [← Int.cast_natCast, Int.natAbs_of_nonneg hn0]
      exact q.num_div_den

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
  rcases p with ⟨x,y⟩
  simp only [gridBadPairs, Finset.mem_filter, Finset.product_eq_sprod,
    Finset.mem_product, mem_fareyGrid, BadlyOrdered, and_assoc]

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

/-- A finite certificate for an explicit proposed value. Membership
supplies a witness and the universal clause checks all badly ordered pairs. -/
def gridCheckAt (n value : ℕ) : Prop :=
  value ∈ gridValues n ∧ ∀ k ∈ gridValues n, value ≤ k

instance (n value : ℕ) : Decidable (gridCheckAt n value) := by
  unfold gridCheckAt
  infer_instance

/-- The exact Wang--Xie--Zhao value supplied to the generic checker. -/
def gridCheck (n : ℕ) : Prop := gridCheckAt n (wxzValue n)

instance (n : ℕ) : Decidable (gridCheck n) := by
  unfold gridCheck
  infer_instance

/-- Soundness and completeness for the canonical Farey minimum.
The nonempty-pair hypothesis is supplied by the explicit bound 4 ≤ n. -/
theorem gridCheckAt_iff_exact {n value : ℕ} (hn : 4 ≤ n) :
    gridCheckAt n value ↔ f n = value := by
  constructor
  · rintro ⟨hm,hl⟩
    apply le_antisymm
    · obtain ⟨x,y,hxy,he⟩ := mem_gridValues.mp hm
      rw [f_eq_fVal, ← he]
      exact fVal_le_of_badlyOrdered hxy
    · obtain ⟨x,y,hxy,he⟩ := f_attained hn
      rw [← he]
      exact hl _ (mem_gridValues.mpr ⟨x,y,hxy,rfl⟩)
  · intro he
    obtain ⟨x,y,hxy,hcount⟩ := f_attained hn
    refine ⟨mem_gridValues.mpr ⟨x,y,hxy,hcount.trans he⟩,?_⟩
    intro k hk
    obtain ⟨u,v,huv,hkv⟩ := mem_gridValues.mp hk
    rw [← he,← hkv, f_eq_fVal]
    exact fVal_le_of_badlyOrdered huv

theorem gridCheck_iff_exact {n : ℕ} (hn : 4 ≤ n) :
    gridCheck n ↔ f n = wxzValue n := gridCheckAt_iff_exact hn

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem wxz_exact_four_to_nine {n : ℕ} (h₁ : 4 ≤ n) (h₂ : n ≤ 9) :
    f n = wxzValue n := by
  apply (gridCheck_iff_exact h₁).mp
  interval_cases n <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- Extends the finite base cases through the next exceptional order. -/
theorem wxz_exact_four_to_eleven {n : ℕ} (h₁ : 4 ≤ n) (h₂ : n ≤ 11) :
    f n = wxzValue n := by
  by_cases hsmall : n ≤ 9
  · exact wxz_exact_four_to_nine h₁ hsmall
  · apply (gridCheck_iff_exact h₁).mp
    have hn : n = 10 ∨ n = 11 := by omega
    rcases hn with rfl | rfl <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- Negative control: deleting the exceptional correction at n=7 is rejected. -/
theorem grid_rejects_uncorrected_seven : ¬ gridCheckAt 7 (wxzUpper 7) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- Perturbation control: decreasing the correct answer at n=4 is rejected. -/
theorem grid_rejects_perturbed_four : ¬ gridCheckAt 4 (wxzValue 4 - 1) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- Boundary control: below n=4 the bad-pair set can be empty.
Thus witness-based completeness needs the stated 4 ≤ n hypothesis. -/
theorem grid_values_three_empty : gridValues 3 = ∅ := by
  decide +kernel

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

end Erdos1005

#print axioms Erdos1005.mem_fareyGrid
#print axioms Erdos1005.gridBetween_card
#print axioms Erdos1005.mem_gridBadPairs
#print axioms Erdos1005.mem_gridValues
#print axioms Erdos1005.gridCheck_iff_exact
#print axioms Erdos1005.wxz_exact_four_to_nine
#print axioms Erdos1005.wxz_exact_of_cutoff

#print axioms Erdos1005.gridCheckAt_iff_exact
#print axioms Erdos1005.wxz_exact_four_to_eleven
#print axioms Erdos1005.grid_rejects_uncorrected_seven
#print axioms Erdos1005.grid_rejects_perturbed_four
#print axioms Erdos1005.grid_values_three_empty


namespace Erdos1005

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
    rw [he]
    exact (Erdos1005Exact.countExec_eq 7 (mkRat 2 7) (mkRat 1 2)).symm.trans
      Erdos1005Exact.elementary_seven_count
  have hv : wxzValue 7 = 4 := by decide +kernel
  have hh := h 7 (by decide) (mkRat 2 7) ⟨mkRat 3 5, hbad⟩
  rw [hv, hc] at hh
  omega

theorem wxz_fifteen_exception_upper : f 15 ≤ 5 :=
  Erdos1005Exact.fifteen_exception_upper

theorem wxz_twentyseven_exception_upper : f 27 ≤ 8 :=
  Erdos1005Exact.twentyseven_exception_upper

end Erdos1005

#print axioms Erdos1005.wxz_elementary_uniform_lower_false
#print axioms Erdos1005.wxz_fifteen_exception_upper
#print axioms Erdos1005.wxz_twentyseven_exception_upper
