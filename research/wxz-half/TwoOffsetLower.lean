import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-!
Wang–Xie–Zhao, arXiv:2608.15681v1, Theorem 4.1: the b - 2a = 2 case.
This file formalizes the explicit lower-witness table in all four residue classes.
The interval is open at both ends. The theorem is uniform in every nested
interval I_t with 1 <= t <= m; no enumeration of orders is used.

The set in the conclusion unfolds to the canonical Farey betweenCount.
Other half-crossing cases and the non-half analytic bound remain separate.
This is known mathematics, not a new solution or an all-order exact formula.
-/
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace WXZTwoOffset

def left (m : ℕ) : ℚ := (2 * (m : ℚ) - 1) / (4 * (m : ℚ))
def right (m : ℕ) : ℚ := 2 * (m : ℚ) / (4 * (m : ℚ) - 1)
def ray (s : ℕ) : ℚ := (s : ℚ) / (2 * (s : ℚ) + 1)
def extra (m : ℕ) : ℚ := (2 * (m : ℚ) + 1) / (4 * (m : ℚ) + 1)

def fareyInterval (n : ℕ) (lo hi : ℚ) : Set ℚ :=
  {q | 0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ n ∧ lo < q ∧ q < hi}

private theorem den_le (a b : ℕ) (hb : 0 < b) :
    ((a : ℚ) / (b : ℚ)).den ≤ b := by
  have h := Rat.den_dvd (a : ℤ) (b : ℤ)
  have h' : (((a : ℚ) / (b : ℚ)).den : ℤ) ∣ (b : ℤ) := by
    simpa [Rat.divInt_eq_div] using h
  exact Nat.le_of_dvd hb (Int.ofNat_dvd.mp h')

theorem fareyInterval_finite (n : ℕ) (lo hi : ℚ) :
    (fareyInterval n lo hi).Finite := by
  have hs : fareyInterval n lo hi ⊆
      ↑((Finset.range (n + 1) ×ˢ Finset.Icc 1 n).image
        (fun z => (z.1 : ℚ) / (z.2 : ℚ))) := by
    intro q h
    obtain ⟨h0,h1,hd,_,_⟩ := h
    have hn := Rat.num_nonneg.mpr h0
    have hp : (0 : ℚ) < q.den := by exact_mod_cast q.pos
    rw [← Rat.num_div_den q] at h1
    have hnum : (q.num : ℚ) ≤ q.den := by
      simpa using (div_le_iff₀ hp).mp h1
    have hnum' : q.num ≤ (q.den : ℤ) := by exact_mod_cast hnum
    refine Finset.mem_image.mpr ⟨(q.num.toNat,q.den),?_,?_⟩
    · exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega),Finset.mem_Icc.mpr ⟨q.pos,hd⟩⟩
    · change (q.num.toNat : ℚ) / (q.den : ℚ) = q
      have he : (q.num.toNat : ℚ) = (q.num : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg hn
      rw [he,Rat.num_div_den]
  exact (Finset.finite_toSet _).subset hs

theorem interval_nested (m t : ℕ) (ht : 1 ≤ t) (htm : t ≤ m) :
    left t ≤ left m ∧ right m ≤ right t := by
  have htq : (1 : ℚ) ≤ t := by exact_mod_cast ht
  have htmq : (t : ℚ) ≤ m := by exact_mod_cast htm
  constructor
  · unfold left
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  · unfold right
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith

private theorem ray_props (n m s : ℕ) (hm : 1 ≤ m) (hms : m ≤ s)
    (hsn : 2*s+1 ≤ n) :
    ray s ∈ fareyInterval n (left m) (right m) ∧ ray s < 1/2 := by
  have hmq : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hmsq : (m : ℚ) ≤ s := by exact_mod_cast hms
  have hd : (ray s).den ≤ 2*s+1 := by
    have h := den_le s (2*s+1) (by omega)
    simpa [ray] using h
  refine ⟨⟨?_,?_,hd.trans hsn,?_,?_⟩,?_⟩
  · unfold ray; positivity
  · unfold ray; apply (div_le_one₀ (by positivity)).mpr; linarith
  · unfold left ray
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  · unfold right ray
    apply (div_lt_div_iff₀ (by positivity) (by linarith)).mpr
    nlinarith
  · unfold ray
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith

private theorem half_mem (n m : ℕ) (hm : 1 ≤ m) (hn : 2 ≤ n) :
    (1/2 : ℚ) ∈ fareyInterval n (left m) (right m) := by
  have hmq : (1 : ℚ) ≤ m := by exact_mod_cast hm
  refine ⟨by norm_num,by norm_num,?_,?_,?_⟩
  · simpa using hn
  · unfold left
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  · unfold right
    apply (lt_div_iff₀ (by linarith)).mpr
    linarith

private theorem extra_props (m : ℕ) (hm : 1 ≤ m) :
    extra m ∈ fareyInterval (4*m+3) (left m) (right m) ∧
      (1/2 : ℚ) < extra m := by
  have hmq : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hd : (extra m).den ≤ 4*m+1 := by
    have h := den_le (2*m+1) (4*m+1) (by omega)
    simpa [extra] using h
  have hh : (1/2 : ℚ) < extra m := by
    unfold extra
    apply (lt_div_iff₀ (by positivity)).mpr
    linarith
  refine ⟨⟨?_,?_,by omega,?_,?_⟩,hh⟩
  · unfold extra; positivity
  · unfold extra; apply (div_le_one₀ (by positivity)).mpr; linarith
  · exact (half_mem (4*m+3) m hm (by omega)).2.2.2.1.trans hh
  · unfold extra right
    apply (div_lt_div_iff₀ (by positivity) (by linarith)).mpr
    nlinarith

theorem ray_injective : Function.Injective ray := by
  intro a b he
  unfold ray at he
  have h := (div_eq_div_iff (by positivity : 2*(a : ℚ)+1 ≠ 0)
    (by positivity : 2*(b : ℚ)+1 ≠ 0)).mp he
  have hab : (a : ℚ) = b := by nlinarith
  exact_mod_cast hab

theorem ray_half_lower (n m k : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k+1)
    (hn : 2 ≤ n) (hkn : 2*k+1 ≤ n) :
    k+2-m ≤ (fareyInterval n (left m) (right m)).ncard := by
  classical
  let S := (Finset.Icc m k).image ray
  have hS : ∀ q ∈ S, q ∈ fareyInterval n (left m) (right m) ∧ q < 1/2 := by
    intro q hq
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hms,hsk⟩ := Finset.mem_Icc.mp hs
    exact ray_props n m s hm hms (by omega)
  have hhalf : (1/2 : ℚ) ∉ S := by
    intro h
    exact lt_irrefl _ (hS _ h).2
  have hcard : (insert (1/2 : ℚ) S).card = k+2-m := by
    rw [Finset.card_insert_of_notMem hhalf]
    dsimp [S]
    rw [Finset.card_image_of_injective _ ray_injective,Nat.card_Icc]
    omega
  have hsub : ↑(insert (1/2 : ℚ) S) ⊆ fareyInterval n (left m) (right m) := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|hq
    · exact half_mem n m hm hn
    · exact (hS q hq).1
  have h := Set.ncard_le_ncard hsub (fareyInterval_finite _ _ _)
  rwa [Set.ncard_coe_finset,hcard] at h

theorem three_residue_lower (m : ℕ) (hm : 1 ≤ m) :
    m+4 ≤ (fareyInterval (4*m+3) (left m) (right m)).ncard := by
  classical
  let S := (Finset.Icc m (2*m+1)).image ray
  have hS : ∀ q ∈ S, q ∈ fareyInterval (4*m+3) (left m) (right m) ∧ q < 1/2 := by
    intro q hq
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hms,hsk⟩ := Finset.mem_Icc.mp hs
    exact ray_props _ m s hm hms (by omega)
  have hhalf : (1/2 : ℚ) ∉ S := fun h => lt_irrefl _ (hS _ h).2
  have he := extra_props m hm
  have hextra : extra m ∉ insert (1/2 : ℚ) S := by
    intro h
    rcases Finset.mem_insert.mp h with h|h
    · exact (ne_of_gt he.2) h
    · exact (not_lt_of_ge he.2.le) (hS _ h).2
  let T := insert (extra m) (insert (1/2 : ℚ) S)
  have hcard : T.card = m+4 := by
    dsimp [T]
    rw [Finset.card_insert_of_notMem hextra,Finset.card_insert_of_notMem hhalf]
    dsimp [S]
    rw [Finset.card_image_of_injective _ ray_injective,Nat.card_Icc]
    omega
  have hsub : (T : Set ℚ) ⊆ fareyInterval (4*m+3) (left m) (right m) := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|hq
    · exact he.1
    rcases Finset.mem_insert.mp hq with rfl|hq
    · exact half_mem _ m hm (by omega)
    · exact (hS q hq).1
  have h := Set.ncard_le_ncard hsub (fareyInterval_finite _ _ _)
  rwa [Set.ncard_coe_finset,hcard] at h

/-- The complete first table of WXZ Theorem 4.1, uniformly over all nested I_t. -/
theorem two_offset_lower (m t r : ℕ) (hm : 1 ≤ m) (ht : 1 ≤ t)
    (htm : t ≤ m) (hr : r ≤ 3) :
    m + (if r = 0 then 1 else if r = 3 then 4 else 2) ≤
      (fareyInterval (4*m+r) (left t) (right t)).ncard := by
  have hbase : m + (if r = 0 then 1 else if r = 3 then 4 else 2) ≤
      (fareyInterval (4*m+r) (left m) (right m)).ncard := by
    by_cases h0 : r = 0
    · subst r
      have h := ray_half_lower (4*m) m (2*m-1) hm (by omega) (by omega) (by omega)
      simpa [show 2*m-1+2-m = m+1 by omega] using h
    · by_cases h3 : r = 3
      · subst r
        simpa using three_residue_lower m hm
      · have h := ray_half_lower (4*m+r) m (2*m) hm (by omega) (by omega) (by omega)
        simpa [h0,h3,show 2*m+2-m = m+2 by omega] using h
  apply hbase.trans
  apply Set.ncard_le_ncard _ (fareyInterval_finite _ _ _)
  intro q hq
  obtain ⟨hL,hR⟩ := interval_nested m t ht htm
  exact ⟨hq.1,hq.2.1,hq.2.2.1,hL.trans_lt hq.2.2.2.1,hq.2.2.2.2.trans_le hR⟩


/-- Express the table directly at each order n, with the actual denominator bound 4t <= n. -/
theorem two_offset_lower_for_n (n t : ℕ) (_hn : 4 ≤ n) (ht : 1 ≤ t)
    (htn : 4*t ≤ n) :
    n/4 + (if n%4 = 0 then 1 else if n%4 = 3 then 4 else 2) ≤
      (fareyInterval n (left t) (right t)).ncard := by
  have he : 4*(n/4)+n%4 = n := by omega
  have h := two_offset_lower (n/4) t (n%4) (by omega) ht (by omega) (by omega)
  simpa only [he] using h

/-- Reduced fractions with b = 2a+2 have exactly the parameters used by the table. -/
theorem reduced_two_offset_parameters (n a b : ℕ) (ha : 1 ≤ a)
    (hb : b = 2*a+2) (hc : Nat.Coprime a b) (hbn : b ≤ n) :
    ∃ t : ℕ, 1 ≤ t ∧ 4*t ≤ n ∧ a = 2*t-1 ∧ b = 4*t := by
  have hodd : a%2 = 1 := by
    by_contra h
    have he : a%2 = 0 := by omega
    have hda : 2 ∣ a := Nat.dvd_of_mod_eq_zero he
    have hdb : 2 ∣ b := ⟨a+1, by omega⟩
    have hd := Nat.dvd_gcd hda hdb
    rw [hc] at hd
    omega
  refine ⟨(a+1)/2,?_,?_,?_,?_⟩ <;> omega

/-- The b-2a=2 branch of WXZ Theorem 4.1, stated using the actual reduced pair. -/
theorem canonical_two_offset_lower (n a b : ℕ) (hn : 4 ≤ n) (ha : 1 ≤ a)
    (hb : b = 2*a+2) (hc : Nat.Coprime a b) (hbn : b ≤ n) :
    n/4 + (if n%4 = 0 then 1 else if n%4 = 3 then 4 else 2) ≤
      (fareyInterval n ((a : ℚ)/(b : ℚ))
        (((a : ℚ)+1)/((b : ℚ)-1))).ncard := by
  obtain ⟨t,ht,htn,hat,hbt⟩ := reduced_two_offset_parameters n a b ha hb hc hbn
  have haq : (a : ℚ) = 2*(t : ℚ)-1 := by
    exact_mod_cast (show (a : ℤ) = 2*(t : ℤ)-1 by omega)
  have hbq : (b : ℚ) = 4*(t : ℚ) := by exact_mod_cast hbt
  simpa [left,right,haq,hbq] using two_offset_lower_for_n n t hn ht htn

theorem strict_endpoint_control (n : ℕ) (lo hi : ℚ) :
    lo ∉ fareyInterval n lo hi ∧ hi ∉ fareyInterval n lo hi := by
  simp [fareyInterval]

theorem nesting_hypothesis_falsifier : ¬ (left 2 ≤ left 1) := by
  norm_num [left]

theorem lower_ray_cutoff_falsifier : ray 0 ∉ fareyInterval 4 (left 1) (right 1) := by
  norm_num [ray,left,right,fareyInterval]

end WXZTwoOffset

#print axioms WXZTwoOffset.interval_nested
#print axioms WXZTwoOffset.ray_injective
#print axioms WXZTwoOffset.ray_half_lower
#print axioms WXZTwoOffset.three_residue_lower
#print axioms WXZTwoOffset.two_offset_lower

#print axioms WXZTwoOffset.two_offset_lower_for_n
#print axioms WXZTwoOffset.reduced_two_offset_parameters
#print axioms WXZTwoOffset.canonical_two_offset_lower
#print axioms WXZTwoOffset.strict_endpoint_control
#print axioms WXZTwoOffset.nesting_hypothesis_falsifier
#print axioms WXZTwoOffset.lower_ray_cutoff_falsifier
