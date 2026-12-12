import ExactFarey
import Mathlib.Data.Int.Interval

/-!
Exact residue-class upper witnesses for the Wang--Xie--Zhao formula.
The construction is van Doorn, arXiv:2509.00121, Theorem 1.
This file gives an independent proof from the integer strip inequalities.
It imports the existing exact Farey definitions and finite checker, with no
dependency on the asymptotic proof or its port.

The displayed chain for order seven needs a separate small-order treatment:
5/7 is also inside (2/5,3/4). The uniform three-residue interval lemma below
therefore assumes m >= 2; the bound at m = 1 uses the certified finite case.
-/
set_option warningAsError true
namespace Erdos1005Exact

/-- At denominator cap 4m+2, the only extra integer point outside the half
and the e=-1 ray has even numerator and denominator. -/
theorem nonfour_two_integer_class {m a b : ℤ}
    (hm : 1 ≤ m) (hb : b ≤ 4*m+2)
    (hl : 2*m*b < (4*m+1)*a)
    (hr : 4*m*a < (2*m+1)*b) :
    b = 2*a ∨
    (b = 2*a-1 ∧ m+1 ≤ a ∧ a ≤ 2*m+1) ∨
    (a = 2*m+2 ∧ b = 4*m+2) := by
  have hu : b ≤ 2*a := by
    by_contra! h
    have hprod := mul_nonneg (by omega : (0:ℤ) ≤ 2*m)
      (by omega : (0:ℤ) ≤ b-2*a-1)
    nlinarith
  have hd : 2*a-2 ≤ b := by
    by_contra! h
    have hprod := mul_nonneg (by omega : (0:ℤ) ≤ 2*m)
      (by omega : (0:ℤ) ≤ 2*a-b-3)
    nlinarith
  rcases (show b=2*a ∨ b=2*a-1 ∨ b=2*a-2 by omega) with h | h | h
  · exact Or.inl h
  · right
    left
    refine ⟨h, ?_, by omega⟩
    rw [h] at hr
    nlinarith
  · right
    right
    have ha : a = 2*m+2 := by
      rw [h] at hr
      nlinarith
    exact ⟨ha, by omega⟩

/-- At denominator cap 4m+3, the two additional boundary points are
the last e=-1 ray element and the unique e=1 point. -/
theorem nonfour_three_integer_class {m a b : ℤ}
    (hm : 2 ≤ m) (hb : b ≤ 4*m+3)
    (hl : 2*m*b < (4*m+1)*a)
    (hr : 4*m*a < (2*m+1)*b) :
    b = 2*a ∨
    (b = 2*a-1 ∧ m+1 ≤ a ∧ a ≤ 2*m+2) ∨
    (a = 2*m+1 ∧ b = 4*m+3) ∨
    (a = 2*m+2 ∧ b = 4*m+2) := by
  have hu : b ≤ 2*a+1 := by
    by_contra! h
    have hprod := mul_nonneg (by omega : (0:ℤ) ≤ 2*m)
      (by omega : (0:ℤ) ≤ b-2*a-2)
    nlinarith
  have hd : 2*a-2 ≤ b := by
    by_contra! h
    have hprod := mul_nonneg (by omega : (0:ℤ) ≤ 2*m)
      (by omega : (0:ℤ) ≤ 2*a-b-3)
    nlinarith
  rcases (show b=2*a ∨ b=2*a-1 ∨ b=2*a+1 ∨ b=2*a-2 by omega) with
    h | h | h | h
  · exact Or.inl h
  · right
    left
    refine ⟨h, ?_, by omega⟩
    rw [h] at hr
    nlinarith
  · right
    right
    left
    have ha : a = 2*m+1 := by
      rw [h] at hl
      nlinarith
    exact ⟨ha, by omega⟩
  · right
    right
    right
    have ha : a = 2*m+2 := by
      rw [h] at hr
      nlinarith
    exact ⟨ha, by omega⟩

def nonfourLeft (m : ℕ) : ℚ := 2*(m:ℚ)/(4*m+1)
def nonfourRight (m : ℕ) : ℚ := (2*(m:ℚ)+1)/(4*m)

theorem nat_fraction_data (a b : ℕ) (hb : 0 < b) (hc : a.Coprime b) :
    ((a:ℚ)/b).num = (a:ℤ) ∧ ((a:ℚ)/b).den = b := by
  have hn := Rat.num_div_eq_of_coprime (a := (a:ℤ)) (b := (b:ℤ))
    (by exact_mod_cast hb) (by simpa using hc)
  have hd := Rat.den_div_eq_of_coprime (a := (a:ℤ)) (b := (b:ℤ))
    (by exact_mod_cast hb) (by simpa using hc)
  push_cast at hn hd
  exact ⟨hn, Int.ofNat.inj hd⟩

theorem nonfour_endpoint_data {m : ℕ} (hm : 1 ≤ m) :
    (nonfourLeft m).num = 2*(m:ℤ) ∧
    (nonfourLeft m).den = 4*m+1 ∧
    (nonfourRight m).num = 2*(m:ℤ)+1 ∧
    (nonfourRight m).den = 4*m := by
  have hcL : Nat.Coprime (2*m) (4*m+1) := by
    rw [show 4*m+1 = 1+2*(2*m) by omega]
    simp
  have hcR : Nat.Coprime (2*m+1) (4*m) := by
    rw [show 4*m = 2*(2*m) by omega, Nat.coprime_mul_iff_right]
    constructor
    · simp [Nat.mul_comm, Nat.add_comm]
    · simp
  have hL := nat_fraction_data (2*m) (4*m+1) (by omega) hcL
  have hR := nat_fraction_data (2*m+1) (4*m) (by omega) hcR
  push_cast at hL hR
  exact ⟨hL.1, hL.2, hR.1, hR.2⟩

theorem nonfour_bad_pair {n m : ℕ} (hm : 1 ≤ m) (hn : 4*m+1 ≤ n) :
    IsFarey n (nonfourLeft m) ∧ IsFarey n (nonfourRight m) ∧
    badPair (nonfourLeft m) (nonfourRight m) := by
  obtain ⟨hlN, hlD, hrN, hrD⟩ := nonfour_endpoint_data hm
  have hmQ : (1:ℚ) ≤ m := by exact_mod_cast hm
  refine ⟨⟨?_, ?_, by rw [hlD]; exact hn⟩,
    ⟨?_, ?_, by rw [hrD]; omega⟩, ?_, ?_⟩
  · unfold nonfourLeft
    positivity
  · unfold nonfourLeft
    apply (div_le_one (by positivity)).mpr
    linarith
  · unfold nonfourRight
    positivity
  · unfold nonfourRight
    apply (div_le_one (by positivity)).mpr
    linarith
  · unfold nonfourLeft nonfourRight
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  · rw [hlN, hrN, hlD, hrD]
    push_cast
    nlinarith

theorem nonfour_between_ineqs {n m : ℕ} (hm : 1 ≤ m) {q : ℚ}
    (hq : IsFarey n q)
    (hl : nonfourLeft m < q) (hr : q < nonfourRight m) :
    (q.den:ℤ) ≤ n ∧
    2*(m:ℤ)*(q.den:ℤ) < (4*(m:ℤ)+1)*q.num ∧
    4*(m:ℤ)*q.num < (2*(m:ℤ)+1)*(q.den:ℤ) := by
  have hmQ : (1:ℚ) ≤ m := by exact_mod_cast hm
  have hdQ : (0:ℚ) < q.den := by exact_mod_cast q.pos
  have hlQ : 2*(m:ℚ)*q.den < (q.num:ℚ)*(4*m+1) := by
    apply (div_lt_div_iff₀ (by positivity) hdQ).mp
    rw [Rat.num_div_den]
    exact hl
  have hrQ : (q.num:ℚ)*(4*m) < (2*(m:ℚ)+1)*q.den := by
    apply (div_lt_div_iff₀ hdQ (by positivity)).mp
    rw [Rat.num_div_den]
    exact hr
  refine ⟨by exact_mod_cast hq.2.2, ?_, ?_⟩
  · exact_mod_cast (show 2*(m:ℚ)*q.den < (4*m+1)*(q.num:ℚ) by nlinarith)
  · exact_mod_cast (show 4*(m:ℚ)*(q.num:ℚ) < (2*m+1)*q.den by nlinarith)

theorem reduced_excludes_even_corner {m : ℕ} {q : ℚ}
    (ha : q.num = 2*(m:ℤ)+2) (hb : (q.den:ℤ) = 4*(m:ℤ)+2) : False := by
  have ha2 : (2:ℤ) ∣ q.num := ⟨(m:ℤ)+1, by omega⟩
  have hb2 : (2:ℤ) ∣ (q.den:ℤ) := ⟨2*(m:ℤ)+1, by omega⟩
  have had : 2 ∣ q.num.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr ha2
  have hbd : 2 ∣ q.den := by exact_mod_cast hb2
  have hh := Nat.dvd_gcd had hbd
  rw [q.reduced.gcd_eq_one] at hh
  norm_num at hh

theorem eq_half_of_den_eq_two_num {q : ℚ} (h : (q.den:ℤ) = 2*q.num) :
    q = (1:ℚ)/2 := by
  rw [← Rat.num_div_den q]
  apply (div_eq_div_iff (by exact_mod_cast q.pos.ne' : (q.den:ℚ) ≠ 0)
    (by norm_num : (2:ℚ) ≠ 0)).mpr
  exact_mod_cast (show q.num*2 = (1:ℤ)*(q.den:ℤ) by omega)

noncomputable def nonfourTwoCandidates (m : ℕ) : Finset ℚ :=
  insert (1/2) ((Finset.Icc ((m:ℤ)+1) (2*(m:ℤ)+1)).image
    (fun a : ℤ => (a:ℚ)/(2*(a:ℚ)-1)))

noncomputable def nonfourThreeCandidates (m : ℕ) : Finset ℚ :=
  insert ((2*(m:ℚ)+1)/(4*m+3))
    (insert (1/2) ((Finset.Icc ((m:ℤ)+1) (2*(m:ℤ)+2)).image
      (fun a : ℤ => (a:ℚ)/(2*(a:ℚ)-1))))

theorem nonfourTwoCandidates_card (m : ℕ) :
    (nonfourTwoCandidates m).card ≤ m+2 := by
  unfold nonfourTwoCandidates
  calc
    _ ≤ ((Finset.Icc ((m:ℤ)+1) (2*(m:ℤ)+1)).image
      (fun a : ℤ => (a:ℚ)/(2*(a:ℚ)-1))).card + 1 := Finset.card_insert_le _ _
    _ ≤ (Finset.Icc ((m:ℤ)+1) (2*(m:ℤ)+1)).card + 1 :=
      Nat.add_le_add_right Finset.card_image_le 1
    _ = m+2 := by rw [Int.card_Icc]; omega

theorem nonfourThreeCandidates_card (m : ℕ) :
    (nonfourThreeCandidates m).card ≤ m+4 := by
  unfold nonfourThreeCandidates
  calc
    _ ≤ (insert (1/2) ((Finset.Icc ((m:ℤ)+1) (2*(m:ℤ)+2)).image
      (fun a : ℤ => (a:ℚ)/(2*(a:ℚ)-1)))).card + 1 := Finset.card_insert_le _ _
    _ ≤ (((Finset.Icc ((m:ℤ)+1) (2*(m:ℤ)+2)).image
      (fun a : ℤ => (a:ℚ)/(2*(a:ℚ)-1))).card + 1) + 1 :=
      Nat.add_le_add_right (Finset.card_insert_le _ _) 1
    _ ≤ ((Finset.Icc ((m:ℤ)+1) (2*(m:ℤ)+2)).card + 1) + 1 :=
      Nat.add_le_add_right (Nat.add_le_add_right Finset.card_image_le 1) 1
    _ = m+4 := by rw [Int.card_Icc]; omega

theorem nonfour_two_mem {n m : ℕ} (hm : 1 ≤ m) (hn : n ≤ 4*m+2) {q : ℚ}
    (hq : IsFarey n q) (hl : nonfourLeft m < q) (hr : q < nonfourRight m) :
    q ∈ nonfourTwoCandidates m := by
  obtain ⟨_, hlZ, hrZ⟩ := nonfour_between_ineqs hm hq hl hr
  have hb' : (q.den:ℤ) ≤ 4*(m:ℤ)+2 := by exact_mod_cast hq.2.2.trans hn
  rcases nonfour_two_integer_class (by exact_mod_cast hm) hb' hlZ hrZ with
    h | ⟨h, hmin, hmax⟩ | ⟨ha, hb⟩
  · rw [eq_half_of_den_eq_two_num h, nonfourTwoCandidates]
    exact Finset.mem_insert_self _ _
  · apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr
    refine ⟨q.num, Finset.mem_Icc.mpr ⟨hmin,hmax⟩, ?_⟩
    have hcast : (q.den:ℚ) = 2*(q.num:ℚ)-1 := by exact_mod_cast h
    rw [← hcast, Rat.num_div_den]
  · exact (reduced_excludes_even_corner ha hb).elim

theorem nonfour_three_mem {m : ℕ} (hm : 2 ≤ m) {q : ℚ}
    (hq : IsFarey (4*m+3) q)
    (hl : nonfourLeft m < q) (hr : q < nonfourRight m) :
    q ∈ nonfourThreeCandidates m := by
  obtain ⟨_, hlZ, hrZ⟩ := nonfour_between_ineqs (by omega : 1 ≤ m) hq hl hr
  have hb' : (q.den:ℤ) ≤ 4*(m:ℤ)+3 := by exact_mod_cast hq.2.2
  rcases nonfour_three_integer_class (by exact_mod_cast hm) hb' hlZ hrZ with
    h | ⟨h, hmin, hmax⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
  · apply Finset.mem_insert_of_mem
    rw [eq_half_of_den_eq_two_num h]
    exact Finset.mem_insert_self _ _
  · apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr
    refine ⟨q.num, Finset.mem_Icc.mpr ⟨hmin,hmax⟩, ?_⟩
    have hcast : (q.den:ℚ) = 2*(q.num:ℚ)-1 := by exact_mod_cast h
    rw [← hcast, Rat.num_div_den]
  · have hq' : q = (2*(m:ℚ)+1)/(4*m+3) := by
      rw [← Rat.num_div_den q]
      have ha' : (q.num:ℚ) = 2*(m:ℚ)+1 := by exact_mod_cast ha
      have hb' : (q.den:ℚ) = 4*(m:ℚ)+3 := by exact_mod_cast hb
      rw [ha', hb']
    rw [hq', nonfourThreeCandidates]
    exact Finset.mem_insert_self _ _
  · exact (reduced_excludes_even_corner ha hb).elim

theorem between_nonfour_two_le {n m : ℕ} (hm : 1 ≤ m) (hn : n ≤ 4*m+2) :
    betweenCount n (nonfourLeft m) (nonfourRight m) ≤ m+2 := by
  have hsub : {q : ℚ | IsFarey n q ∧ nonfourLeft m < q ∧ q < nonfourRight m}
      ⊆ ↑(nonfourTwoCandidates m) := by
    rintro q ⟨hq,hl,hr⟩
    exact nonfour_two_mem hm hn hq hl hr
  have hcard : betweenCount n (nonfourLeft m) (nonfourRight m)
      ≤ (nonfourTwoCandidates m).card := by
    unfold betweenCount
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (nonfourTwoCandidates m).finite_toSet
  exact hcard.trans (nonfourTwoCandidates_card m)

theorem between_nonfour_three_le {m : ℕ} (hm : 2 ≤ m) :
    betweenCount (4*m+3) (nonfourLeft m) (nonfourRight m) ≤ m+4 := by
  have hsub : {q : ℚ | IsFarey (4*m+3) q ∧ nonfourLeft m < q ∧ q < nonfourRight m}
      ⊆ ↑(nonfourThreeCandidates m) := by
    rintro q ⟨hq,hl,hr⟩
    exact nonfour_three_mem hm hq hl hr
  have hcard : betweenCount (4*m+3) (nonfourLeft m) (nonfourRight m)
      ≤ (nonfourThreeCandidates m).card := by
    unfold betweenCount
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (nonfourThreeCandidates m).finite_toSet
  exact hcard.trans (nonfourThreeCandidates_card m)

theorem f_le_of_badPair {n : ℕ} {x y : ℚ}
    (hx : IsFarey n x) (hy : IsFarey n y) (hxy : badPair x y) :
    f n ≤ betweenCount n x y := by
  unfold f
  exact Nat.sInf_le ⟨x,y,hx,hy,hxy.1,hxy.2,rfl⟩

theorem f_nonfour_two_le {n m : ℕ} (hm : 1 ≤ m)
    (hlo : 4*m+1 ≤ n) (hhi : n ≤ 4*m+2) : f n ≤ m+2 := by
  obtain ⟨hx,hy,hxy⟩ := nonfour_bad_pair hm hlo
  exact (f_le_of_badPair hx hy hxy).trans (between_nonfour_two_le hm hhi)

theorem f_nonfour_three_le (m : ℕ) (hm : 1 ≤ m) : f (4*m+3) ≤ m+4 := by
  by_cases h : m = 1
  · subst m
    rw [exact_four_to_nine (by decide) (by decide)]
    decide
  · have hm2 : 2 ≤ m := by omega
    obtain ⟨hx,hy,hxy⟩ := nonfour_bad_pair hm (by omega : 4*m+1 ≤ 4*m+3)
    exact (f_le_of_badPair hx hy hxy).trans (between_nonfour_three_le hm2)

theorem expected_ge92 {n : ℕ} (hn : 92 ≤ n) :
    expected n = n/4 + (if n%4=0 then 1 else if n%4=3 then 4 else 2) := by
  have h1 : ¬ (n=15 ∨ n=27) := by omega
  have h2 : n ∉ ([7,9,11,15,19,23,25,27,31,35,39,49,51,63,91] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  simp [expected, h1, h2]

/-- The exact formula's upper inequality now holds uniformly in all three
nonzero residue classes beyond the finite exception range. -/
theorem f_nonfour_le_expected {n : ℕ} (hn : 92 ≤ n) (hmod : n%4 ≠ 0) :
    f n ≤ expected n := by
  rw [expected_ge92 hn]
  have hm : 1 ≤ n/4 := by omega
  by_cases h3 : n%4=3
  · simp only [h3, if_true]
    have he : n = 4*(n/4)+3 := by omega
    have hb := f_nonfour_three_le (n/4) hm
    rwa [← he] at hb
  · simp only [hmod, if_false, h3]
    exact f_nonfour_two_le hm (by omega) (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- A concrete falsifier to dropping m>=2 in the three-residue interval
bound: the same interval contains six fractions at order seven. -/
theorem order_seven_interval_control :
    countExec 7 (nonfourLeft 1) (nonfourRight 1) = 6 := by
  have hL : nonfourLeft 1 = mkRat 2 5 := by
    norm_num [nonfourLeft, Rat.mkRat_eq_div]
  have hR : nonfourRight 1 = mkRat 3 4 := by
    norm_num [nonfourRight, Rat.mkRat_eq_div]
  rw [hL, hR]
  decide

#print axioms nonfour_two_integer_class
#print axioms nonfour_three_integer_class
#print axioms nonfour_endpoint_data
#print axioms nonfour_bad_pair
#print axioms reduced_excludes_even_corner
#print axioms between_nonfour_two_le
#print axioms between_nonfour_three_le
#print axioms f_nonfour_two_le
#print axioms f_nonfour_three_le
#print axioms f_nonfour_le_expected
#print axioms order_seven_interval_control

end Erdos1005Exact
