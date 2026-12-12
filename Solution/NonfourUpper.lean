/-
  Exact middle intervals and lower witnesses in Erdős 1005.

  Mathematical source: Wouter van Doorn, arXiv:2509.00121v1, Theorem 1.
  This is a new formalization of known mathematics, not a new resolution.
  It completes the upper-bound construction for orders 4*m+1 and 4*m+2.
  The exact interval count transports to arbitrary badly ordered pairs on the
  even-numerator half-crossing ray (WXZ arXiv:2608.15681, Theorem 4.1).
  The remaining lower-bound families and corrected exceptions remain separate.
  The imported Solution/Port.lean retains its existing provenance/license flag.
-/
import Solution

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Erdos1005

/-- The only possible numerator/denominator shapes between the two witnesses.
The final, unreduced shape gives an already-present member of the same ray. -/
theorem middle_integer_class {m a b : ℤ}
    (hm : 1 ≤ m) (hb : b ≤ 4*m+2)
    (hl : 2*m*b < (4*m+1)*a)
    (hr : 4*m*a < (2*m+1)*b) :
    b = 2*a ∨ (b = 2*a-1 ∧ m+1 ≤ a ∧ a ≤ 2*m+1) ∨
      (a = 2*m+2 ∧ b = 4*m+2) := by
  have hlow : b ≤ 2*a := by
    by_contra! h
    have h0 : 0 ≤ m := by omega
    have h1 : 0 ≤ b-2*a-1 := by omega
    nlinarith [mul_nonneg h0 h1]
  have hupp : 2*a-2 ≤ b := by
    by_contra! h
    have h0 : 0 ≤ m := by omega
    have h1 : 0 ≤ 2*a-b-3 := by omega
    nlinarith [mul_nonneg h0 h1]
  rcases (show b=2*a ∨ b=2*a-1 ∨ b=2*a-2 by omega) with h | h | h
  · exact Or.inl h
  · apply Or.inr
    apply Or.inl
    refine ⟨h, ?_, by omega⟩
    rw [h] at hr
    nlinarith
  · apply Or.inr
    apply Or.inr
    have ha : a = 2*m+2 := by
      rw [h] at hr
      nlinarith
    exact ⟨ha, by omega⟩

/-- Coprimality from an explicit integral Bezout certificate. -/
private theorem middle_coprime {a b u v : ℤ} (h : u*a+v*b=1) :
    Nat.Coprime a.natAbs b.natAbs := by
  have hd : (Int.gcd a b : ℤ) ∣ 1 := by
    rw [← h]
    exact dvd_add
      (dvd_mul_of_dvd_right (Int.gcd_dvd_left a b) u)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_right a b) v)
  change Int.gcd a b = 1
  apply Nat.dvd_one.mp
  exact_mod_cast hd

def middleLeft (m : ℕ) : ℚ := 2*(m : ℚ)/(4*(m : ℚ)+1)
def middleRight (m : ℕ) : ℚ := (2*(m : ℚ)+1)/(4*(m : ℚ))

theorem middle_num_den (m : ℕ) (hm : 1 ≤ m) :
    (middleLeft m).num = 2*(m : ℤ) ∧
    (middleLeft m).den = 4*m+1 ∧
    (middleRight m).num = 2*(m : ℤ)+1 ∧
    (middleRight m).den = 4*m := by
  have hcL : Nat.Coprime (2*(m : ℤ)).natAbs (4*(m : ℤ)+1).natAbs :=
    middle_coprime (a := 2*(m : ℤ)) (b := 4*(m : ℤ)+1)
      (u := -2) (v := 1) (by ring)
  have hcR : Nat.Coprime (2*(m : ℤ)+1).natAbs (4*(m : ℤ)).natAbs :=
    middle_coprime (a := 2*(m : ℤ)+1) (b := 4*(m : ℤ))
      (u := 1-2*(m : ℤ)) (v := m) (by ring)
  have hpL : 0 < 4*(m : ℤ)+1 := by omega
  have hpR : 0 < 4*(m : ℤ) := by omega
  have hnL := Rat.num_div_eq_of_coprime hpL hcL
  have hdL := Rat.den_div_eq_of_coprime hpL hcL
  have hnR := Rat.num_div_eq_of_coprime hpR hcR
  have hdR := Rat.den_div_eq_of_coprime hpR hcR
  norm_num only [Int.cast_add, Int.cast_mul, Int.cast_natCast,
    Int.cast_ofNat, Int.cast_one] at hnL hdL hnR hdR
  refine ⟨hnL, ?_, hnR, ?_⟩
  · change (2*(m : ℚ)/(4*(m : ℚ)+1)).den = 4*m+1
    exact_mod_cast hdL
  · change ((2*(m : ℚ)+1)/(4*(m : ℚ))).den = 4*m
    exact_mod_cast hdR

theorem badlyOrdered_middle {n m : ℕ} (hm : 1 ≤ m) (hn : 4*m+1 ≤ n) :
    BadlyOrdered n (middleLeft m) (middleRight m) := by
  obtain ⟨hnL,hdL,hnR,hdR⟩ := middle_num_den m hm
  have hmq : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hpL : (0 : ℚ) < 4*(m : ℚ)+1 := by linarith
  have hpR : (0 : ℚ) < 4*(m : ℚ) := by linarith
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact div_nonneg (by positivity) hpL.le
  · exact (div_le_one hpL).mpr (by linarith)
  · rw [hdL]
    exact hn
  · exact div_nonneg (by positivity) hpR.le
  · exact (div_le_one hpR).mpr (by linarith)
  · rw [hdR]
    omega
  · unfold middleLeft middleRight
    apply (div_lt_div_iff₀ hpL hpR).mpr
    nlinarith
  · rw [hnL,hnR]
    omega
  · rw [hdL,hdR]
    omega

noncomputable def middleCandidates (m : ℕ) : Finset ℚ :=
  insert (1/2) ((Finset.Icc ((m : ℤ)+1) (2*(m : ℤ)+1)).image
    (fun a : ℤ => (a : ℚ)/(2*(a : ℚ)-1)))

theorem middleCandidates_card (m : ℕ) :
    (middleCandidates m).card ≤ m+2 := by
  classical
  unfold middleCandidates
  apply (Finset.card_insert_le _ _).trans
  apply (Nat.add_le_add_right (Finset.card_image_le) 1).trans
  rw [Int.card_Icc]
  have he : 2*(m : ℤ)+1+1-((m : ℤ)+1) = (m : ℤ)+1 := by omega
  rw [he]
  norm_num

theorem middle_mem_candidates {m : ℕ} (hm : 1 ≤ m) {q : ℚ}
    (hb : (q.den : ℤ) ≤ 4*(m : ℤ)+2)
    (hl : 2*(m : ℤ)*(q.den : ℤ) < (4*(m : ℤ)+1)*q.num)
    (hr : 4*(m : ℤ)*q.num < (2*(m : ℤ)+1)*(q.den : ℤ)) :
    q ∈ middleCandidates m := by
  classical
  have hmz : (1 : ℤ) ≤ m := by exact_mod_cast hm
  rcases middle_integer_class hmz hb hl hr with h | ⟨h,hmin,hmax⟩ | ⟨ha,hb⟩
  · have he : q = (1 : ℚ)/2 := by
      rw [← Rat.num_div_den q]
      apply (div_eq_div_iff (by exact_mod_cast q.den_nz) (by norm_num)).mpr
      exact_mod_cast (show q.num*2 = 1*(q.den : ℤ) by omega)
    rw [he]
    exact Finset.mem_insert_self _ _
  · apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr
    refine ⟨q.num, Finset.mem_Icc.mpr ⟨hmin,hmax⟩, ?_⟩
    have hd : (q.den : ℚ) = 2*(q.num : ℚ)-1 := by exact_mod_cast h
    rw [← hd, Rat.num_div_den]
  · apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr
    refine ⟨(m : ℤ)+1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
    rw [← Rat.num_div_den q]
    have ha' : (q.num : ℚ) = 2*(m : ℚ)+2 := by exact_mod_cast ha
    have hb' : (q.den : ℚ) = 4*(m : ℚ)+2 := by exact_mod_cast hb
    rw [ha',hb']
    push_cast
    have hmq : (1 : ℚ) ≤ m := by exact_mod_cast hm
    have hd1 : 2*((m : ℚ)+1)-1 ≠ 0 := by linarith
    have hd2 : 4*(m : ℚ)+2 ≠ 0 := by linarith
    apply (div_eq_div_iff hd1 hd2).mpr
    ring

theorem between_middle_le {n m : ℕ} (hm : 1 ≤ m) (hn : n ≤ 4*m+2) :
    betweenCount n (middleLeft m) (middleRight m) ≤ m+2 := by
  have hmq : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hpL : (0 : ℚ) < 4*(m : ℚ)+1 := by linarith
  have hpR : (0 : ℚ) < 4*(m : ℚ) := by linarith
  have hsub : {q : ℚ | IsFarey n q ∧ middleLeft m < q ∧ q < middleRight m}
      ⊆ ↑(middleCandidates m) := by
    rintro q ⟨hq,hL,hR⟩
    have hd : (0 : ℚ) < q.den := by exact_mod_cast q.pos
    have hL' : (2*(m : ℚ))*(q.den : ℚ) <
        (4*(m : ℚ)+1)*(q.num : ℚ) := by
      have hh := (div_lt_div_iff₀ hpL hd).mp
        (show 2*(m : ℚ)/(4*(m : ℚ)+1) < (q.num : ℚ)/(q.den : ℚ) by
          simpa only [middleLeft, Rat.num_div_den] using hL)
      nlinarith
    have hR' : (4*(m : ℚ))*(q.num : ℚ) <
        (2*(m : ℚ)+1)*(q.den : ℚ) := by
      have hh := (div_lt_div_iff₀ hd hpR).mp
        (show (q.num : ℚ)/(q.den : ℚ) < (2*(m : ℚ)+1)/(4*(m : ℚ)) by
          simpa only [middleRight, Rat.num_div_den] using hR)
      nlinarith
    apply middle_mem_candidates hm
    · exact_mod_cast hq.2.2.trans hn
    · exact_mod_cast hL'
    · exact_mod_cast hR'
  have hc : betweenCount n (middleLeft m) (middleRight m) ≤
      (middleCandidates m).card := by
    unfold betweenCount
    rw [← Set.ncard_coe_finset (middleCandidates m)]
    exact Set.ncard_le_ncard hsub (middleCandidates m).finite_toSet
  exact hc.trans (middleCandidates_card m)

theorem f_four_mul_add_one_le (m : ℕ) (hm : 1 ≤ m) :
    f (4*m+1) ≤ m+2 := by
  rw [f_eq_fVal]
  exact (fVal_le_of_badlyOrdered (badlyOrdered_middle hm le_rfl)).trans
    (between_middle_le hm (by omega))

theorem f_four_mul_add_two_le (m : ℕ) (hm : 1 ≤ m) :
    f (4*m+2) ≤ m+2 := by
  rw [f_eq_fVal]
  exact (fVal_le_of_badlyOrdered (badlyOrdered_middle hm (by omega))).trans
    (between_middle_le hm le_rfl)

theorem wxz_two_value (m : ℕ) : wxzValue (4*m+2) = m+2 := by
  have hmod : (4*m+2)%4 = 2 := by omega
  have hd : (4*m+2)/4 = m := by omega
  have hnot : (4*m+2) ∉ wxzExceptions := by
    simp [wxzExceptions]
    omega
  have hnot' : ¬(4*m+2=15 ∨ 4*m+2=27) := by omega
  unfold wxzValue
  rw [if_neg hnot', if_neg hnot]
  simp [wxzUpper,hmod,hd]

/-- An exact upper witness for the prescribed WXZ value at every order 4*m+2. -/
theorem wxz_upper_two (m : ℕ) (hm : 1 ≤ m) :
    ∃ x y : ℚ, BadlyOrdered (4*m+2) x y ∧
      betweenCount (4*m+2) x y ≤ wxzValue (4*m+2) := by
  refine ⟨middleLeft m,middleRight m,badlyOrdered_middle hm (by omega),?_⟩
  rw [wxz_two_value]
  exact between_middle_le hm le_rfl

/-- The same witness gives the prescribed value at nonexceptional orders 4*m+1.
The exception hypothesis is essential for this construction (n=9,25,49). -/
theorem wxz_upper_one {m : ℕ} (hm : 1 ≤ m)
    (hnot : (4*m+1) ∉ wxzExceptions) :
    ∃ x y : ℚ, BadlyOrdered (4*m+1) x y ∧
      betweenCount (4*m+1) x y ≤ wxzValue (4*m+1) := by
  have hmod : (4*m+1)%4 = 1 := by omega
  have hd : (4*m+1)/4 = m := by omega
  have hnot' : ¬(4*m+1=15 ∨ 4*m+1=27) := by omega
  have hv : wxzValue (4*m+1) = m+2 := by
    unfold wxzValue
    rw [if_neg hnot', if_neg hnot]
    simp [wxzUpper,hmod,hd]
  refine ⟨middleLeft m,middleRight m,badlyOrdered_middle hm le_rfl,?_⟩
  rw [hv]
  exact between_middle_le hm (by omega)

/-- Increasing the denominator budget by one admits a new shape: 3/7.
Thus the proved classification cannot be reused for residue three. -/
theorem middle_third_residue_falsifier :
    (2 : ℤ)*1*7 < (4*1+1)*3 ∧
    4*1*3 < (2*1+1)*7 ∧
    ¬(7 = 2*3 ∨ (7 = 2*3-1 ∧ 1+1 ≤ 3 ∧ 3 ≤ 2*1+1) ∨
      (3 = 2*1+2 ∧ 7 = 4*1+2)) := by norm_num


/-- The ray has exactly m+1 distinct members, and none is one half. -/
theorem middleCandidates_card_eq (m : ℕ) :
    (middleCandidates m).card = m+2 := by
  classical
  have hi : Set.InjOn (fun a : ℤ => (a : ℚ)/(2*(a : ℚ)-1))
      (Finset.Icc ((m : ℤ)+1) (2*(m : ℤ)+1) : Set ℤ) := by
    intro a _ha b _hb hab
    have hda : (2*(a : ℚ)-1) ≠ 0 := by
      exact_mod_cast (show (2*a-1 : ℤ) ≠ 0 by omega)
    have hdb : (2*(b : ℚ)-1) ≠ 0 := by
      exact_mod_cast (show (2*b-1 : ℤ) ≠ 0 by omega)
    have hh := (div_eq_div_iff hda hdb).mp hab
    have he : (a : ℚ) = b := by nlinarith
    exact_mod_cast he
  have hhalf : (1/2 : ℚ) ∉
      (Finset.Icc ((m : ℤ)+1) (2*(m : ℤ)+1)).image
        (fun a : ℤ => (a : ℚ)/(2*(a : ℚ)-1)) := by
    intro h
    obtain ⟨a,_ha,he⟩ := Finset.mem_image.mp h
    have hda : (2*(a : ℚ)-1) ≠ 0 := by
      exact_mod_cast (show (2*a-1 : ℤ) ≠ 0 by omega)
    have hh := (div_eq_div_iff hda (by norm_num : (2 : ℚ) ≠ 0)).mp he
    linarith
  unfold middleCandidates
  rw [Finset.card_insert_of_notMem hhalf, Finset.card_image_of_injOn hi, Int.card_Icc]
  have he : 2*(m : ℤ)+1+1-((m : ℤ)+1) = (m : ℤ)+1 := by omega
  rw [he]
  norm_num

/-- Every counted ray member is in the actual strict Farey interval. -/
theorem middleCandidates_mem_interval {n m : ℕ} (hm : 1 ≤ m) (hn : 4*m+1 ≤ n)
    {q : ℚ} (hq : q ∈ middleCandidates m) :
    IsFarey n q ∧ middleLeft m < q ∧ q < middleRight m := by
  classical
  have hmq : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hpL : (0 : ℚ) < 4*(m : ℚ)+1 := by linarith
  have hpR : (0 : ℚ) < 4*(m : ℚ) := by linarith
  unfold middleCandidates at hq
  rcases Finset.mem_insert.mp hq with rfl | hq
  · refine ⟨?_, ?_, ?_⟩
    · norm_num [IsFarey]
      omega
    · unfold middleLeft
      apply (div_lt_div_iff₀ hpL (by norm_num : (0 : ℚ) < 2)).mpr
      nlinarith
    · unfold middleRight
      apply (div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 2) hpR).mpr
      nlinarith
  · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hmin,hmax⟩ := Finset.mem_Icc.mp ha
    have ha1 : (1 : ℤ) ≤ a := by omega
    have haq : (1 : ℚ) ≤ a := by exact_mod_cast ha1
    have hminq : (m : ℚ)+1 ≤ a := by exact_mod_cast hmin
    have hp : (0 : ℚ) < 2*(a : ℚ)-1 := by linarith
    have hc : Nat.Coprime a.natAbs (2*a-1).natAbs :=
      middle_coprime (a := a) (b := 2*a-1) (u := 2) (v := -1) (by ring)
    have hd := Rat.den_div_eq_of_coprime
      (show (0 : ℤ) < 2*a-1 by omega) hc
    norm_num only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_one] at hd
    refine ⟨⟨div_nonneg (by linarith) hp.le,
      (div_le_one hp).mpr (by linarith), ?_⟩, ?_, ?_⟩
    · have hz : (((a : ℚ)/(2*(a : ℚ)-1)).den : ℤ) ≤ n := by
        rw [hd]
        omega
      exact_mod_cast hz
    · unfold middleLeft
      apply (div_lt_div_iff₀ hpL hp).mpr
      nlinarith
    · unfold middleRight
      apply (div_lt_div_iff₀ hp hpR).mpr
      nlinarith

theorem between_middle_ge {n m : ℕ} (hm : 1 ≤ m) (hn : 4*m+1 ≤ n) :
    m+2 ≤ betweenCount n (middleLeft m) (middleRight m) := by
  rw [← middleCandidates_card_eq m]
  unfold betweenCount
  rw [← Set.ncard_coe_finset (middleCandidates m)]
  apply Set.ncard_le_ncard _ (fareyBetween_finite n (middleLeft m) (middleRight m))
  intro q hq
  exact middleCandidates_mem_interval hm hn hq

/-- An exact interval count, not just an upper bound on the global minimum. -/
theorem between_middle_exact {n m : ℕ} (hm : 1 ≤ m)
    (hlo : 4*m+1 ≤ n) (hhi : n ≤ 4*m+2) :
    betweenCount n (middleLeft m) (middleRight m) = m+2 :=
  le_antisymm (between_middle_le hm hhi) (between_middle_ge hm hlo)

/-- Increasing the parameter shrinks the interval at both endpoints. -/
theorem middle_nested {t m : ℕ} (ht : 1 ≤ t) (htm : t ≤ m) :
    middleLeft t ≤ middleLeft m ∧ middleRight m ≤ middleRight t := by
  have htq : (1 : ℚ) ≤ t := by exact_mod_cast ht
  have htmq : (t : ℚ) ≤ m := by exact_mod_cast htm
  have hpt : (0 : ℚ) < 4*(t : ℚ) := by linarith
  have hpm : (0 : ℚ) < 4*(m : ℚ) := by linarith
  constructor
  · unfold middleLeft
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  · unfold middleRight
    apply (div_le_div_iff₀ hpm hpt).mpr
    nlinarith

theorem elemR_middle {t : ℕ} (ht : 1 ≤ t) :
    elemR (middleLeft t) = middleRight t := by
  obtain ⟨hn,hd,_hnR,_hdR⟩ := middle_num_den t ht
  unfold elemR
  rw [hn,hd]
  norm_num [middleRight]

/-- Any badly ordered pair whose left endpoint lies on the even-numerator
half-crossing ray contains the exact middle interval at the larger parameter. -/
theorem badlyOrdered_middle_lower {n m t : ℕ} (ht : 1 ≤ t) (htm : t ≤ m)
    (hn : 4*m+1 ≤ n) {y : ℚ} (hbad : BadlyOrdered n (middleLeft t) y) :
    m+2 ≤ betweenCount n (middleLeft t) y := by
  have hm : 1 ≤ m := ht.trans htm
  obtain ⟨hL,hR⟩ := middle_nested ht htm
  have hcount : betweenCount n (middleLeft m) (middleRight m) ≤
      betweenCount n (middleLeft t) (middleRight t) := by
    unfold betweenCount
    apply Set.ncard_le_ncard _ (fareyBetween_finite n (middleLeft t) (middleRight t))
    intro q hq
    exact ⟨hq.1, hL.trans_lt hq.2.1, hq.2.2.trans_le hR⟩
  have hlast : betweenCount n (middleLeft t) (middleRight t) ≤
      betweenCount n (middleLeft t) y := by
    simpa only [elemR_middle ht] using betweenCount_ge_elementary hbad
  exact (between_middle_ge hm hn).trans (hcount.trans hlast)

/-- Canonical reduced-coordinate transport for the second table of WXZ 4.1
in residue classes one and two. This applies to actual badly ordered pairs. -/
theorem even_half_crossing_lower_middle {n m : ℕ}
    (hlo : 4*m+1 ≤ n) (hhi : n ≤ 4*m+2)
    {x y : ℚ} (hbad : BadlyOrdered n x y)
    (heven : Even x.num) (hden : (x.den : ℤ) = 2*x.num+1) :
    m+2 ≤ betweenCount n x y := by
  have hxden : 2 ≤ x.den := by
    have hdy := y.pos
    have hlt := hbad.2.2.2.2
    omega
  obtain ⟨t,ht⟩ := heven
  have htpos : (1 : ℤ) ≤ t := by omega
  let k : ℕ := t.toNat
  have hkcast : (k : ℤ) = t := by
    dsimp [k]
    exact Int.toNat_of_nonneg (by omega)
  have hk : 1 ≤ k := by omega
  have hdn : 4*k+1 ≤ n := by
    have hxb := hbad.1.2.2
    omega
  have hkm : k ≤ m := by omega
  have hx : x = middleLeft k := by
    rw [← Rat.num_div_den x]
    have hnq : (x.num : ℚ) = 2*(k : ℚ) := by exact_mod_cast (show x.num=2*(k : ℤ) by omega)
    have hdq : (x.den : ℚ) = 4*(k : ℚ)+1 := by
      exact_mod_cast (show (x.den : ℤ)=4*(k : ℤ)+1 by omega)
    rw [hnq,hdq]
    rfl
  have hb : BadlyOrdered n (middleLeft k) y := by simpa only [hx] using hbad
  have hh := badlyOrdered_middle_lower hk hkm hlo hb
  simpa only [hx] using hh

/-- The interval nesting direction is essential. -/
theorem middle_nesting_falsifier : ¬middleLeft 2 ≤ middleLeft 1 := by
  norm_num [middleLeft]

end Erdos1005

#print axioms Erdos1005.middle_integer_class
#print axioms Erdos1005.middle_num_den
#print axioms Erdos1005.badlyOrdered_middle
#print axioms Erdos1005.middleCandidates_card
#print axioms Erdos1005.middle_mem_candidates
#print axioms Erdos1005.between_middle_le
#print axioms Erdos1005.f_four_mul_add_one_le
#print axioms Erdos1005.f_four_mul_add_two_le
#print axioms Erdos1005.wxz_two_value
#print axioms Erdos1005.wxz_upper_two
#print axioms Erdos1005.wxz_upper_one
#print axioms Erdos1005.middle_third_residue_falsifier

#print axioms Erdos1005.middleCandidates_card_eq
#print axioms Erdos1005.middleCandidates_mem_interval
#print axioms Erdos1005.between_middle_ge
#print axioms Erdos1005.between_middle_exact
#print axioms Erdos1005.middle_nested
#print axioms Erdos1005.elemR_middle
#print axioms Erdos1005.badlyOrdered_middle_lower
#print axioms Erdos1005.even_half_crossing_lower_middle
#print axioms Erdos1005.middle_nesting_falsifier
