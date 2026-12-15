/-
  Known residue-class upper witnesses for Erdős #1005.

  Mathematical construction: Wouter van Doorn, arXiv:2509.00121v1,
  Theorem 1 (also Wang--Xie--Zhao, arXiv:2608.15681v1, Theorem 1.1).
  New Lean implementation by integer-layer classification; no verifier
  code copied. This proves only the upper side, not the exact formula.
  The exceptional n=7 boundary is handled by the existing finite theorem.
-/
module

public import Solution

@[expose] public section

set_option warningAsError true
set_option maxHeartbeats 1000000

namespace Erdos1005

noncomputable def shiftedL (m : ℕ) : ℚ := 2*(m : ℚ)/(4*m+1)
noncomputable def shiftedR (m : ℕ) : ℚ := (2*(m : ℚ)+1)/(4*m)

theorem shifted_coprime (m : ℕ) :
    Nat.Coprime (2*m) (4*m+1) ∧ Nat.Coprime (2*m+1) (4*m) := by
  constructor
  · rw [show 4*m+1=(2*m)*2+1 by omega]
    simp
  · rw [show 4*m=(2*m)*2 by omega]
    apply Nat.Coprime.mul_right <;> simp

theorem shifted_num_den (m : ℕ) (hm : 1 ≤ m) :
    (shiftedL m).num=2*(m : ℤ) ∧ (shiftedL m).den=4*m+1 ∧
    (shiftedR m).num=2*(m : ℤ)+1 ∧ (shiftedR m).den=4*m := by
  have hLpos : (0 : ℤ) < ((4*m+1 : ℕ) : ℤ) := by omega
  have hRpos : (0 : ℤ) < ((4*m : ℕ) : ℤ) := by omega
  have hLc : Nat.Coprime (((2*m : ℕ) : ℤ).natAbs)
      (((4*m+1 : ℕ) : ℤ).natAbs) := by simpa only [Int.natAbs_natCast] using (shifted_coprime m).1
  have hRc : Nat.Coprime (((2*m+1 : ℕ) : ℤ).natAbs)
      (((4*m : ℕ) : ℤ).natAbs) := by simpa only [Int.natAbs_natCast] using (shifted_coprime m).2
  have hLn := Rat.num_div_eq_of_coprime hLpos hLc
  have hLd := Rat.den_div_eq_of_coprime hLpos hLc
  have hRn := Rat.num_div_eq_of_coprime hRpos hRc
  have hRd := Rat.den_div_eq_of_coprime hRpos hRc
  refine ⟨?_,?_,?_,?_⟩
  · simpa [shiftedL] using hLn
  · have hh : ((shiftedL m).den : ℤ) = ((4*m+1 : ℕ) : ℤ) := by
      simpa [shiftedL] using hLd
    exact_mod_cast hh
  · simpa [shiftedR] using hRn
  · have hh : ((shiftedR m).den : ℤ) = ((4*m : ℕ) : ℤ) := by
      simpa [shiftedR] using hRd
    exact_mod_cast hh

theorem badlyOrdered_shifted (n m : ℕ) (hm : 1 ≤ m) (hn : 4*m+1 ≤ n) :
    BadlyOrdered n (shiftedL m) (shiftedR m) := by
  obtain ⟨hLn,hLd,hRn,hRd⟩ := shifted_num_den m hm
  have hmQ : (1 : ℚ) ≤ m := by exact_mod_cast hm
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · unfold shiftedL
    positivity
  · unfold shiftedL
    rw [div_le_one (by positivity : (0 : ℚ) < 4*m+1)]
    linarith
  · rw [hLd]
    exact hn
  · unfold shiftedR
    positivity
  · unfold shiftedR
    rw [div_le_one (by positivity : (0 : ℚ) < 4*m)]
    linarith
  · rw [hRd]
    omega
  · unfold shiftedL shiftedR
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [hLn,hRn]
    omega
  · rw [hLd,hRd]
    omega

/-- Complete integer classification for the shifted interval, m >= 2.
The den-minus-twice-num layers are -2,-1,0,1. -/
theorem shifted_integer_class {m a b : ℤ}
    (hm : 2 ≤ m) (hb : b ≤ 4*m+3)
    (hl : 2*m*b < (4*m+1)*a)
    (hr : 4*m*a < (2*m+1)*b) :
    b=2*a ∨
    (b=2*a-1 ∧ m+1≤a ∧ a≤2*m+2) ∨
    (a=2*m+2 ∧ b=4*m+2) ∨
    (a=2*m+1 ∧ b=4*m+3) := by
  have hm0 : 0 ≤ 2*m := by omega
  have hlo : 2*a-2 ≤ b := by
    by_contra! hh
    have hz : 0 ≤ 2*a-b-3 := by omega
    nlinarith [mul_nonneg hm0 hz]
  have hhi : b ≤ 2*a+1 := by
    by_contra! hh
    have hz : 0 ≤ b-2*a-2 := by omega
    nlinarith [mul_nonneg hm0 hz]
  have ht : b=2*a-2 ∨ b=2*a-1 ∨ b=2*a ∨ b=2*a+1 := by omega
  rcases ht with ht | ht | ht | ht
  · right; right; left
    have ha : a=2*m+2 := by
      rw [ht] at hr
      nlinarith
    exact ⟨ha,by omega⟩
  · right; left
    refine ⟨ht,?_,by omega⟩
    rw [ht] at hr
    nlinarith
  · exact Or.inl ht
  · right; right; right
    have ha : a=2*m+1 := by
      rw [ht] at hl
      nlinarith
    exact ⟨ha,by omega⟩

noncomputable def shiftedSmall (m : ℕ) : Finset ℚ :=
  insert (1/2) ((Finset.Icc ((m : ℤ)+1) (2*(m : ℤ)+1)).image
    (fun a : ℤ => (a : ℚ)/(2*(a : ℚ)-1)))

noncomputable def shiftedExtra (m : ℕ) : Finset ℚ :=
  {(2*(m : ℚ)+1)/(4*m+3), (2*(m : ℚ)+2)/(4*m+3)}

theorem shiftedSmall_card (m : ℕ) : (shiftedSmall m).card ≤ m+2 := by
  classical
  have hi : (Finset.Icc ((m : ℤ)+1) (2*(m : ℤ)+1)).card = m+1 := by
    rw [Int.card_Icc]
    have he : 2*(m : ℤ)+1+1-((m : ℤ)+1)=(m : ℤ)+1 := by omega
    rw [he]
    simp
  unfold shiftedSmall
  calc
    _ ≤ (((Finset.Icc ((m : ℤ)+1) (2*(m : ℤ)+1)).image
        (fun a : ℤ => (a : ℚ)/(2*(a : ℚ)-1))).card)+1 :=
      Finset.card_insert_le _ _
    _ ≤ (Finset.Icc ((m : ℤ)+1) (2*(m : ℤ)+1)).card+1 :=
      Nat.add_le_add_right Finset.card_image_le _
    _ = m+2 := by omega

theorem shiftedLarge_card (m : ℕ) :
    (shiftedSmall m ∪ shiftedExtra m).card ≤ m+4 := by
  have hs := shiftedSmall_card m
  have he : (shiftedExtra m).card ≤ 2 := by
    unfold shiftedExtra
    calc
      _ ≤ ({(2*(m : ℚ)+2)/(4*m+3)} : Finset ℚ).card+1 :=
        Finset.card_insert_le _ _
      _ = 2 := by simp
  have hu := Finset.card_union_le (shiftedSmall m) (shiftedExtra m)
  omega

/-- Converting rational interval membership to the exact integer layers. -/
theorem shifted_between_ineqs {n m : ℕ} (hm : 1 ≤ m) {q : ℚ}
    (hF : IsFarey n q) (hL : shiftedL m < q) (hR : q < shiftedR m) :
    (q.den : ℤ) ≤ n ∧
      2*(m : ℤ)*(q.den : ℤ) < (4*(m : ℤ)+1)*q.num ∧
      4*(m : ℤ)*q.num < (2*(m : ℤ)+1)*(q.den : ℤ) := by
  have hmQ : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hd : (0 : ℚ) < q.den := by exact_mod_cast q.pos
  refine ⟨by exact_mod_cast hF.2.2,?_,?_⟩
  · rw [shiftedL,← Rat.num_div_den q] at hL
    have hcross := (div_lt_div_iff₀ (by positivity : (0 : ℚ) < 4*m+1) hd).mp hL
    have hh : 2*(m : ℚ)*(q.den : ℚ) < (4*(m : ℚ)+1)*(q.num : ℚ) := by
      nlinarith
    exact_mod_cast hh
  · rw [shiftedR,← Rat.num_div_den q] at hR
    have hcross := (div_lt_div_iff₀ hd (by positivity : (0 : ℚ) < 4*m)).mp hR
    have hh : 4*(m : ℚ)*(q.num : ℚ) < (2*(m : ℚ)+1)*(q.den : ℚ) := by
      nlinarith
    exact_mod_cast hh

/-- The two extra rational values can occur only at denominator 4m+3. -/
theorem shifted_mem_candidates {m : ℕ} (hm : 2 ≤ m) {q : ℚ}
    (hb : (q.den : ℤ) ≤ 4*(m : ℤ)+3)
    (hl : 2*(m : ℤ)*(q.den : ℤ) < (4*(m : ℤ)+1)*q.num)
    (hr : 4*(m : ℤ)*q.num < (2*(m : ℤ)+1)*(q.den : ℤ)) :
    q ∈ shiftedSmall m ∨ (q.den=4*m+3 ∧ q ∈ shiftedExtra m) := by
  classical
  have hm' : (2 : ℤ) ≤ m := by exact_mod_cast hm
  have hd : (0 : ℚ) < q.den := by exact_mod_cast q.pos
  rcases shifted_integer_class hm' hb hl hr with hh | ⟨hh,hmin,hmax⟩ | ⟨ha,hb'⟩ | ⟨ha,hb'⟩
  · left
    have hq : q=(1 : ℚ)/2 := by
      rw [← Rat.num_div_den q]
      apply (div_eq_iff hd.ne').mpr
      have hcast : (q.den : ℚ)=2*(q.num : ℚ) := by exact_mod_cast hh
      linarith
    rw [hq,shiftedSmall]
    exact Finset.mem_insert_self _ _
  · by_cases hshort : q.num ≤ 2*(m : ℤ)+1
    · left
      apply Finset.mem_insert_of_mem
      apply Finset.mem_image.mpr
      refine ⟨q.num,Finset.mem_Icc.mpr ⟨hmin,hshort⟩,?_⟩
      have hd' : (q.den : ℚ)=2*(q.num : ℚ)-1 := by exact_mod_cast hh
      rw [← hd',Rat.num_div_den]
    · right
      have ha : q.num=2*(m : ℤ)+2 := by omega
      have hb' : (q.den : ℤ)=4*(m : ℤ)+3 := by omega
      refine ⟨by exact_mod_cast hb',?_⟩
      have hq : q=(2*(m : ℚ)+2)/(4*m+3) := by
        rw [← Rat.num_div_den q]
        have hna : (q.num : ℚ)=2*(m : ℚ)+2 := by exact_mod_cast ha
        have hdb : (q.den : ℚ)=4*(m : ℚ)+3 := by exact_mod_cast hb'
        rw [hna,hdb]
      rw [hq,shiftedExtra]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · left
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr
    refine ⟨(m : ℤ)+1,Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩,?_⟩
    rw [← Rat.num_div_den q]
    have hna : (q.num : ℚ)=2*(m : ℚ)+2 := by exact_mod_cast ha
    have hdb : (q.den : ℚ)=4*(m : ℚ)+2 := by exact_mod_cast hb'
    rw [hna,hdb]
    push_cast
    rw [show 2*((m : ℚ)+1)-1=2*(m : ℚ)+1 by ring]
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    ring
  · right
    refine ⟨by exact_mod_cast hb',?_⟩
    have hq : q=(2*(m : ℚ)+1)/(4*m+3) := by
      rw [← Rat.num_div_den q]
      have hna : (q.num : ℚ)=2*(m : ℚ)+1 := by exact_mod_cast ha
      have hdb : (q.den : ℚ)=4*(m : ℚ)+3 := by exact_mod_cast hb'
      rw [hna,hdb]
    rw [hq,shiftedExtra]
    exact Finset.mem_insert_self _ _

theorem between_shifted_short_le {n m : ℕ} (hm : 2 ≤ m) (hn : n ≤ 4*m+2) :
    betweenCount n (shiftedL m) (shiftedR m) ≤ m+2 := by
  have hsub : {q : ℚ | IsFarey n q ∧ shiftedL m < q ∧ q < shiftedR m}
      ⊆ ↑(shiftedSmall m) := by
    rintro q ⟨hF,hL,hR⟩
    obtain ⟨hb,hl,hr⟩ := shifted_between_ineqs (by omega : 1 ≤ m) hF hL hR
    have hn' : (n : ℤ) ≤ 4*(m : ℤ)+2 := by exact_mod_cast hn
    rcases shifted_mem_candidates hm (by omega) hl hr with hh | ⟨hd,-⟩
    · exact hh
    · have hd' : (q.den : ℤ)=4*(m : ℤ)+3 := by exact_mod_cast hd
      omega
  have hc : betweenCount n (shiftedL m) (shiftedR m) ≤ (shiftedSmall m).card := by
    unfold betweenCount
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (shiftedSmall m).finite_toSet
  exact hc.trans (shiftedSmall_card m)

theorem between_shifted_long_le {n m : ℕ} (hm : 2 ≤ m) (hn : n ≤ 4*m+3) :
    betweenCount n (shiftedL m) (shiftedR m) ≤ m+4 := by
  have hsub : {q : ℚ | IsFarey n q ∧ shiftedL m < q ∧ q < shiftedR m}
      ⊆ ↑(shiftedSmall m ∪ shiftedExtra m) := by
    rintro q ⟨hF,hL,hR⟩
    obtain ⟨hb,hl,hr⟩ := shifted_between_ineqs (by omega : 1 ≤ m) hF hL hR
    have hn' : (n : ℤ) ≤ 4*(m : ℤ)+3 := by exact_mod_cast hn
    rcases shifted_mem_candidates hm (by omega) hl hr with hh | ⟨-,hh⟩
    · exact Finset.mem_union_left _ hh
    · exact Finset.mem_union_right _ hh
  have hc : betweenCount n (shiftedL m) (shiftedR m) ≤
      (shiftedSmall m ∪ shiftedExtra m).card := by
    unfold betweenCount
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (shiftedSmall m ∪ shiftedExtra m).finite_toSet
  exact hc.trans (shiftedLarge_card m)

/-- The known residue-class upper bound at EVERY order n >= 4.
The finite 4--11 theorem handles the m=1 boundary, including n=7. -/
theorem f_le_wxzUpper {n : ℕ} (hn : 4 ≤ n) : f n ≤ wxzUpper n := by
  by_cases hs : n ≤ 11
  · rw [wxz_exact_four_to_eleven hn hs]
    exact Nat.sub_le _ _
  let m := n/4
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hbase : 4*m ≤ n ∧ n ≤ 4*m+3 := by dsimp [m]; omega
  by_cases h0 : n%4=0
  · have he : n=4*m := by dsimp [m]; omega
    rw [he]
    have hv : wxzUpper (4*m)=m+1 := by simp [wxzUpper]
    rw [hv]
    exact f_four_mul_le m (by omega)
  · have hlo : 4*m+1 ≤ n := by dsimp [m] at *; omega
    have hb := badlyOrdered_shifted n m (by omega) hlo
    have hmin : f n ≤ betweenCount n (shiftedL m) (shiftedR m) := by
      rw [f_eq_fVal]
      exact fVal_le_of_badlyOrdered hb
    by_cases h3 : n%4=3
    · have hv : wxzUpper n=m+4 := by simp [wxzUpper,h3,m]
      rw [hv]
      exact hmin.trans (between_shifted_long_le hm hbase.2)
    · have hv : wxzUpper n=m+2 := by simp [wxzUpper,h0,h3,m]
      have hshort : n ≤ 4*m+2 := by dsimp [m] at *; omega
      rw [hv]
      exact hmin.trans (between_shifted_short_le hm hshort)

/-- The upper witness required by the exact formula is now available
throughout the infinite range n >= 92; all exceptions are below 92. -/
theorem wxz_upper_ge92 {n : ℕ} (hn : 92 ≤ n) :
    ∃ x y : ℚ, BadlyOrdered n x y ∧ betweenCount n x y ≤ wxzValue n := by
  obtain ⟨x,y,hxy,he⟩ := f_attained (by omega : 4 ≤ n)
  refine ⟨x,y,hxy,?_⟩
  rw [he,wxz_exception_bound hn]
  exact f_le_wxzUpper (by omega)

/-- For every n >= 92 only the canonical lower inequality remains.
No lower bound is assumed implicitly or derived from the limit theorem. -/
theorem wxz_exact_ge92_iff_lower {n : ℕ} (hn : 92 ≤ n) :
    f n=wxzValue n ↔
      ∀ x y : ℚ, BadlyOrdered n x y → wxzValue n ≤ betweenCount n x y := by
  constructor
  · intro he x y hxy
    rw [← he,f_eq_fVal]
    exact fVal_le_of_badlyOrdered hxy
  · intro hl
    exact (wxz_exact_iff (by omega : 4 ≤ n)).mpr ⟨hl,wxz_upper_ge92 hn⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- Boundary falsifier: the shifted construction has SIX intermediate
fractions at n=7. Its m>=2 classification must not be applied at m=1. -/
theorem shifted_seven_boundary :
    betweenCount 7 (shiftedL 1) (shiftedR 1)=6 ∧ wxzUpper 7=5 ∧ f 7=4 := by
  refine ⟨?_,by decide,?_⟩
  · rw [← gridBetween_card]
    decide +kernel
  · have h := wxz_exact_four_to_eleven (n := 7) (by decide) (by decide)
    simpa [wxzValue,wxzUpper,wxzExceptions] using h

#print axioms shifted_coprime
#print axioms shifted_num_den
#print axioms badlyOrdered_shifted
#print axioms shifted_integer_class
#print axioms shifted_mem_candidates
#print axioms between_shifted_short_le
#print axioms between_shifted_long_le
#print axioms f_le_wxzUpper
#print axioms wxz_upper_ge92
#print axioms wxz_exact_ge92_iff_lower
#print axioms shifted_seven_boundary

end Erdos1005
