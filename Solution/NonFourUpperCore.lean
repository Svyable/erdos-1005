import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring

/-!
The remaining residue classes in van Doorn's Theorem 1 (arXiv:2509.00121).
These are classical upper witnesses for the exact Farey formula, not its lower bound.
The proofs use the actual reduced rational numerator and denominator. The generic
4m+3 witness requires m >= 2; the order-seven case is handled separately.
-/
set_option warningAsError true

namespace Erdos1005Upper

def left (m : ℕ) : ℚ := 2 * (m : ℚ) / (4 * (m : ℚ) + 1)
def right (m : ℕ) : ℚ := (2 * (m : ℚ) + 1) / (4 * (m : ℚ))

/-- Possible denominator offsets at orders 4m+1 and 4m+2. -/
theorem two_integer_class {m a b : ℤ} (hm : 1 ≤ m) (hb : b ≤ 4*m+2)
    (hl : 2*m*b < (4*m+1)*a) (hr : 4*m*a < (2*m+1)*b) :
    b = 2*a ∨
    (b = 2*a-1 ∧ m+1 ≤ a ∧ a ≤ 2*m+1) ∨
    (a = 2*m+2 ∧ b = 4*m+2) := by
  have hu : b ≤ 2*a := by
    by_contra! h
    have hh : 0 ≤ b-2*a-1 := by omega
    nlinarith [mul_nonneg (show 0 ≤ 2*m by omega) hh]
  have hd : 2*a-2 ≤ b := by
    by_contra! h
    have hh : 0 ≤ 2*a-b-3 := by omega
    nlinarith [mul_nonneg (show 0 ≤ 2*m by omega) hh]
  rcases (show b=2*a ∨ b=2*a-1 ∨ b=2*a-2 by omega) with h | h | h
  · exact Or.inl h
  · right; left
    refine ⟨h, ?_, by omega⟩
    rw [h] at hr
    nlinarith
  · right; right
    have ha : a = 2*m+2 := by
      rw [h] at hr
      nlinarith
    exact ⟨ha, by omega⟩

/-- At order 4m+3, exactly one additional lower-half candidate is needed. -/
theorem three_integer_class {m a b : ℤ} (hm : 2 ≤ m) (hb : b ≤ 4*m+3)
    (hl : 2*m*b < (4*m+1)*a) (hr : 4*m*a < (2*m+1)*b) :
    (a = 2*m+1 ∧ b = 4*m+3) ∨ b = 2*a ∨
    (b = 2*a-1 ∧ m+1 ≤ a ∧ a ≤ 2*m+2) ∨
    (a = 2*m+2 ∧ b = 4*m+2) := by
  have hu : b ≤ 2*a+1 := by
    by_contra! h
    have hh : 0 ≤ b-2*a-2 := by omega
    nlinarith [mul_nonneg (show 0 ≤ 2*m by omega) hh]
  have hd : 2*a-2 ≤ b := by
    by_contra! h
    have hh : 0 ≤ 2*a-b-3 := by omega
    nlinarith [mul_nonneg (show 0 ≤ 2*m by omega) hh]
  rcases (show b=2*a+1 ∨ b=2*a ∨ b=2*a-1 ∨ b=2*a-2 by omega) with h | h | h | h
  · left
    have ha : a = 2*m+1 := by
      rw [h] at hl
      nlinarith
    exact ⟨ha, by omega⟩
  · exact Or.inr (Or.inl h)
  · right; right; left
    refine ⟨h, ?_, by omega⟩
    rw [h] at hr
    nlinarith
  · right; right; right
    have ha : a = 2*m+2 := by
      rw [h] at hr
      nlinarith
    exact ⟨ha, by omega⟩

noncomputable def ray (m len : ℕ) : Finset ℚ :=
  (Finset.range len).image
    (fun j : ℕ => ((m+1+j : ℕ) : ℚ) / (2*((m+1+j : ℕ) : ℚ)-1))

noncomputable def twoCandidates (m : ℕ) : Finset ℚ :=
  insert (1/2) (ray m (m+1))

noncomputable def threeCandidates (m : ℕ) : Finset ℚ :=
  insert ((2*(m : ℚ)+1)/(4*(m : ℚ)+3))
    (insert (1/2) (ray m (m+2)))

theorem ray_card_le (m len : ℕ) : (ray m len).card ≤ len := by
  classical
  unfold ray
  exact Finset.card_image_le.trans_eq (Finset.card_range len)

theorem twoCandidates_card (m : ℕ) : (twoCandidates m).card ≤ m+2 := by
  classical
  unfold twoCandidates
  apply (Finset.card_insert_le _ _).trans
  have h := ray_card_le m (m+1)
  omega

theorem threeCandidates_card (m : ℕ) : (threeCandidates m).card ≤ m+4 := by
  classical
  unfold threeCandidates
  apply (Finset.card_insert_le _ _).trans
  apply (Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans
  have h := ray_card_le m (m+2)
  omega

theorem ray_mem {m len : ℕ} {a : ℤ}
    (ha : (m : ℤ)+1 ≤ a) (hb : a < (m : ℤ)+1+(len : ℤ)) :
    (a : ℚ)/(2*(a : ℚ)-1) ∈ ray m len := by
  classical
  let j := a.toNat-(m+1)
  have hj : j < len := by dsimp [j]; omega
  have he : ((m+1+j : ℕ) : ℤ) = a := by dsimp [j]; omega
  unfold ray
  refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, ?_⟩
  have he' : ((m+1+j : ℕ) : ℚ) = (a : ℚ) := by exact_mod_cast he
  rw [he']

theorem half_of_den_eq_twice {q : ℚ} (h : (q.den : ℤ) = 2*q.num) : q = 1/2 := by
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have he : (q.den : ℚ) = 2*(q.num : ℚ) := by exact_mod_cast h
  rw [← Rat.num_div_den q]
  apply (div_eq_iff hd).mpr
  rw [he]
  ring

/-- The possible offset-two fraction reduces to the first member of the ray. -/
theorem doubled_mem_ray {m len : ℕ} (hlen : 0 < len) {q : ℚ}
    (ha : q.num = 2*(m : ℤ)+2) (hb : (q.den : ℤ) = 4*(m : ℤ)+2) :
    q ∈ ray m len := by
  classical
  unfold ray
  refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hlen, ?_⟩
  have ha' : (q.num : ℚ) = 2*(m : ℚ)+2 := by exact_mod_cast ha
  have hb' : (q.den : ℚ) = 4*(m : ℚ)+2 := by exact_mod_cast hb
  rw [← Rat.num_div_den q, ha', hb']
  simp only [Nat.add_zero, Nat.cast_add, Nat.cast_one]
  have hm0 : (0 : ℚ) ≤ m := by positivity
  have h1 : (2*((m : ℚ)+1)-1) ≠ 0 := by linarith
  have h2 : (4*(m : ℚ)+2) ≠ 0 := by positivity
  exact (div_eq_div_iff h1 h2).mpr (by ring)

theorem mem_twoCandidates {m : ℕ} (hm : 1 ≤ m) {q : ℚ}
    (hb : (q.den : ℤ) ≤ 4*(m : ℤ)+2)
    (hl : 2*(m : ℤ)*(q.den : ℤ) < (4*(m : ℤ)+1)*q.num)
    (hr : 4*(m : ℤ)*q.num < (2*(m : ℤ)+1)*(q.den : ℤ)) :
    q ∈ twoCandidates m := by
  classical
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  rcases two_integer_class hm' hb hl hr with h | ⟨h, ha, hb⟩ | ⟨ha, hb⟩
  · rw [half_of_den_eq_twice h, twoCandidates]
    exact Finset.mem_insert_self _ _
  · apply Finset.mem_insert_of_mem
    have hd : (q.den : ℚ) = 2*(q.num : ℚ)-1 := by exact_mod_cast h
    rw [← Rat.num_div_den q, hd]
    exact ray_mem ha (by omega)
  · exact Finset.mem_insert_of_mem (doubled_mem_ray (by omega) ha hb)

theorem mem_threeCandidates {m : ℕ} (hm : 2 ≤ m) {q : ℚ}
    (hb : (q.den : ℤ) ≤ 4*(m : ℤ)+3)
    (hl : 2*(m : ℤ)*(q.den : ℤ) < (4*(m : ℤ)+1)*q.num)
    (hr : 4*(m : ℤ)*q.num < (2*(m : ℤ)+1)*(q.den : ℤ)) :
    q ∈ threeCandidates m := by
  classical
  have hm' : (2 : ℤ) ≤ m := by exact_mod_cast hm
  rcases three_integer_class hm' hb hl hr with ⟨ha, hb⟩ | h | ⟨h, ha, hb⟩ | ⟨ha, hb⟩
  · have hq : q = (2*(m : ℚ)+1)/(4*(m : ℚ)+3) := by
      rw [← Rat.num_div_den q]
      have ha' : (q.num : ℚ) = 2*(m : ℚ)+1 := by exact_mod_cast ha
      have hb' : (q.den : ℚ) = 4*(m : ℚ)+3 := by exact_mod_cast hb
      rw [ha', hb']
    rw [hq, threeCandidates]
    exact Finset.mem_insert_self _ _
  · apply Finset.mem_insert_of_mem
    rw [half_of_den_eq_twice h]
    exact Finset.mem_insert_self _ _
  · apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    have hd : (q.den : ℚ) = 2*(q.num : ℚ)-1 := by exact_mod_cast h
    rw [← Rat.num_div_den q, hd]
    exact ray_mem ha (by omega)
  · exact Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (doubled_mem_ray (by omega) ha hb))

theorem between_ineqs {m : ℕ} (hm : 1 ≤ m) {q : ℚ}
    (hl : left m < q) (hr : q < right m) :
    2*(m : ℤ)*(q.den : ℤ) < (4*(m : ℤ)+1)*q.num ∧
    4*(m : ℤ)*q.num < (2*(m : ℤ)+1)*(q.den : ℤ) := by
  have hm' : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  rw [left, ← Rat.num_div_den q] at hl
  rw [right, ← Rat.num_div_den q] at hr
  have hl' := (div_lt_div_iff₀ (show (0 : ℚ) < 4*m+1 by positivity) hd).mp hl
  have hr' := (div_lt_div_iff₀ hd (show (0 : ℚ) < 4*m by linarith)).mp hr
  constructor
  · have h : 2*(m : ℚ)*(q.den : ℚ) < (4*(m : ℚ)+1)*(q.num : ℚ) := by nlinarith [hl']
    exact_mod_cast h
  · have h : 4*(m : ℚ)*(q.num : ℚ) < (2*(m : ℚ)+1)*(q.den : ℚ) := by nlinarith [hr']
    exact_mod_cast h

/-- Uniform upper witness count in both residue classes 1 and 2. -/
theorem between_two_le {m n : ℕ} (hm : 1 ≤ m) (hn : n ≤ 4*m+2) :
    {q : ℚ | (0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ n) ∧ left m < q ∧ q < right m}.ncard ≤ m+2 := by
  have hsub : {q : ℚ | (0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ n) ∧ left m < q ∧ q < right m}
      ⊆ ↑(twoCandidates m) := by
    rintro q ⟨⟨_, _, hden⟩, hl, hr⟩
    obtain ⟨hl', hr'⟩ := between_ineqs hm hl hr
    apply mem_twoCandidates hm _ hl' hr'
    exact_mod_cast (hden.trans hn)
  exact (Set.ncard_le_ncard hsub (twoCandidates m).finite_toSet).trans
    (by simpa using twoCandidates_card m)

/-- Uniform upper witness count in residue class 3, with its needed boundary. -/
theorem between_three_le {m n : ℕ} (hm : 2 ≤ m) (hn : n ≤ 4*m+3) :
    {q : ℚ | (0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ n) ∧ left m < q ∧ q < right m}.ncard ≤ m+4 := by
  have hsub : {q : ℚ | (0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ n) ∧ left m < q ∧ q < right m}
      ⊆ ↑(threeCandidates m) := by
    rintro q ⟨⟨_, _, hden⟩, hl, hr⟩
    obtain ⟨hl', hr'⟩ := between_ineqs (by omega : 1 ≤ m) hl hr
    apply mem_threeCandidates hm _ hl' hr'
    exact_mod_cast (hden.trans hn)
  exact (Set.ncard_le_ncard hsub (threeCandidates m).finite_toSet).trans
    (by simpa using threeCandidates_card m)

/-- Both endpoints are reduced; their displayed numerators can be compared. -/
theorem endpoint_data {m : ℕ} (hm : 1 ≤ m) :
    (left m).num = 2*(m : ℤ) ∧ (left m).den = 4*m+1 ∧
    (right m).num = 2*(m : ℤ)+1 ∧ (right m).den = 4*m := by
  have hL : Nat.Coprime (2*m) (4*m+1) := by
    rw [show 4*m+1 = 1+2*(2*m) by omega]
    simp
  have hR : Nat.Coprime (2*m+1) (4*m) := by
    rw [show 4*m = 2*(2*m) by omega, Nat.coprime_mul_iff_right]
    constructor <;> simp
  have hLp : (0 : ℤ) < ((4*m+1 : ℕ) : ℤ) := by omega
  have hRp : (0 : ℤ) < ((4*m : ℕ) : ℤ) := by omega
  have hLn := Rat.num_div_eq_of_coprime (a := ((2*m : ℕ) : ℤ)) hLp
    (by simpa only [Int.natAbs_natCast] using hL)
  have hLd := Rat.den_div_eq_of_coprime (a := ((2*m : ℕ) : ℤ)) hLp
    (by simpa only [Int.natAbs_natCast] using hL)
  have hRn := Rat.num_div_eq_of_coprime (a := ((2*m+1 : ℕ) : ℤ)) hRp
    (by simpa only [Int.natAbs_natCast] using hR)
  have hRd := Rat.den_div_eq_of_coprime (a := ((2*m+1 : ℕ) : ℤ)) hRp
    (by simpa only [Int.natAbs_natCast] using hR)
  refine ⟨by simpa [left] using hLn, ?_, by simpa [right] using hRn, ?_⟩
  · have h : ((left m).den : ℤ) = ((4*m+1 : ℕ) : ℤ) := by
      simpa [left] using hLd
    exact_mod_cast h
  · have h : ((right m).den : ℤ) = ((4*m : ℕ) : ℤ) := by
      simpa [right] using hRd
    exact_mod_cast h

/-- Literal Farey membership and opposite ordering for the chosen endpoints. -/
theorem endpoints_bad {m n : ℕ} (hm : 1 ≤ m) (hn : 4*m+1 ≤ n) :
    (0 ≤ left m ∧ left m ≤ 1 ∧ (left m).den ≤ n) ∧
    (0 ≤ right m ∧ right m ≤ 1 ∧ (right m).den ≤ n) ∧
    left m < right m ∧ (left m).num < (right m).num ∧
    (right m).den < (left m).den := by
  obtain ⟨hLn, hLd, hRn, hRd⟩ := endpoint_data hm
  have hm' : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hLp : (0 : ℚ) < 4*m+1 := by positivity
  have hRp : (0 : ℚ) < 4*m := by linarith
  refine ⟨⟨?_, ?_, by omega⟩, ⟨?_, ?_, by omega⟩, ?_, by omega, by omega⟩
  · exact div_nonneg (by positivity) hLp.le
  · exact (div_le_iff₀ hLp).mpr (by linarith)
  · exact div_nonneg (by positivity) hRp.le
  · exact (div_le_iff₀ hRp).mpr (by linarith)
  · exact (div_lt_div_iff₀ hLp hRp).mpr (by nlinarith)

def sevenCandidates : Finset ℚ := {1/5, 1/4, 2/7, 1/3}

theorem seven_integer_mem {a : ℤ} {b : ℕ} (hb0 : 0 < b) (hb : b ≤ 7)
    (hl : (b : ℤ) < 6*a) (hr : 5*a < 2*(b : ℤ)) :
    (a : ℚ)/(b : ℚ) ∈ sevenCandidates := by
  have hcases : (a=1 ∧ b=3) ∨ (a=1 ∧ b=4) ∨ (a=1 ∧ b=5) ∨
      (a=2 ∧ b=6) ∨ (a=2 ∧ b=7) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num [sevenCandidates]

/-- Order seven uses 1/6 and 2/5, with at most four between terms. -/
theorem between_seven_le :
    {q : ℚ | (0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ 7) ∧ 1/6 < q ∧ q < 2/5}.ncard ≤ 4 := by
  have hsub : {q : ℚ | (0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ 7) ∧ 1/6 < q ∧ q < 2/5}
      ⊆ ↑sevenCandidates := by
    rintro q ⟨⟨_, _, hden⟩, hl, hr⟩
    have hd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
    rw [← Rat.num_div_den q] at hl hr
    have hl' := (div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 6) hd).mp hl
    have hr' := (div_lt_div_iff₀ hd (by norm_num : (0 : ℚ) < 5)).mp hr
    have hlI : (1 : ℤ)*(q.den : ℤ) < q.num*6 := by exact_mod_cast hl'
    have hrI : q.num*5 < (2 : ℤ)*(q.den : ℤ) := by exact_mod_cast hr'
    rw [← Rat.num_div_den q]
    exact seven_integer_mem q.den_pos hden (by omega) (by omega)
  exact (Set.ncard_le_ncard hsub sevenCandidates.finite_toSet).trans
    (by norm_num [sevenCandidates])

theorem seven_endpoints_bad :
    (0 ≤ (1/6 : ℚ) ∧ (1/6 : ℚ) ≤ 1 ∧ (1/6 : ℚ).den ≤ 7) ∧
    (0 ≤ (2/5 : ℚ) ∧ (2/5 : ℚ) ≤ 1 ∧ (2/5 : ℚ).den ≤ 7) ∧
    (1/6 : ℚ) < 2/5 ∧ (1/6 : ℚ).num < (2/5 : ℚ).num ∧
    (2/5 : ℚ).den < (1/6 : ℚ).den := by
  have hnL : (1/6 : ℚ).num = 1 :=
    Rat.num_div_eq_of_coprime (a := (1 : ℤ)) (b := (6 : ℤ)) (by decide) (by decide)
  have hdL : (1/6 : ℚ).den = 6 := by
    have h : ((((1/6 : ℚ).den) : ℕ) : ℤ) = 6 :=
      Rat.den_div_eq_of_coprime (a := (1 : ℤ)) (b := (6 : ℤ)) (by decide) (by decide)
    exact Int.natCast_inj.mp h
  have hnR : (2/5 : ℚ).num = 2 :=
    Rat.num_div_eq_of_coprime (a := (2 : ℤ)) (b := (5 : ℤ)) (by decide) (by decide)
  have hdR : (2/5 : ℚ).den = 5 := by
    have h : ((((2/5 : ℚ).den) : ℕ) : ℤ) = 5 :=
      Rat.den_div_eq_of_coprime (a := (2 : ℤ)) (b := (5 : ℤ)) (by decide) (by decide)
    exact Int.natCast_inj.mp h
  norm_num [hnL, hdL, hnR, hdR]

/-- The m>=2 premise in the generic 4m+3 classification cannot be dropped. -/
theorem order_seven_falsifier :
    left 1 < (5/7 : ℚ) ∧ (5/7 : ℚ) < right 1 ∧
    (5/7 : ℚ).den ≤ 7 ∧ (5/7 : ℚ) ∉ threeCandidates 1 := by
  have hd : (5/7 : ℚ).den = 7 := by
    have h : ((((5/7 : ℚ).den) : ℕ) : ℤ) = 7 :=
      Rat.den_div_eq_of_coprime (a := (5 : ℤ)) (b := (7 : ℤ)) (by decide) (by decide)
    exact Int.natCast_inj.mp h
  refine ⟨by norm_num [left], by norm_num [right], by omega, ?_⟩
  norm_num [threeCandidates, ray]
  intro j hj
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl | rfl | rfl <;> norm_num

#print axioms two_integer_class
#print axioms three_integer_class
#print axioms twoCandidates_card
#print axioms threeCandidates_card
#print axioms mem_twoCandidates
#print axioms mem_threeCandidates
#print axioms between_two_le
#print axioms between_three_le
#print axioms endpoint_data
#print axioms endpoints_bad
#print axioms between_seven_le
#print axioms seven_endpoints_bad
#print axioms order_seven_falsifier

end Erdos1005Upper
