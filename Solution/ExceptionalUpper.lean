/-
  Finite exceptional upper certificates for the known exact Farey formula.
  Each certificate supplies an actual badly ordered pair and checks only
  the intermediate fractions with a proved numerator cutoff.
  No search result is accepted as a theorem. No external verifier copied.
-/
module

public import Solution.ResidueUpper

@[expose] public section

set_option warningAsError true
set_option maxRecDepth 100000

namespace Erdos1005

/-- A deliberately small rational grid; the numerator bound is explicit. -/
def clippedGrid (n K : ℕ) : Finset ℚ :=
  (Finset.range (K+1) ×ˢ Finset.Icc 1 n).image
    (fun p : ℕ × ℕ => (p.1 : ℚ)/(p.2 : ℚ))

/-- Filter integer pairs before deduplicating rational values. This makes
a one-witness certificate small without changing the represented set. -/
def clippedBetween (n K : ℕ) (x y : ℚ) : Finset ℚ :=
  ((Finset.range (K+1) ×ˢ Finset.Icc 1 n).filter
    (fun p : ℕ × ℕ => x<(p.1 : ℚ)/(p.2 : ℚ) ∧ (p.1 : ℚ)/(p.2 : ℚ)<y)).image
    (fun p : ℕ × ℕ => (p.1 : ℚ)/(p.2 : ℚ))

theorem clippedBetween_eq_filter (n K : ℕ) (x y : ℚ) :
    clippedBetween n K x y=(clippedGrid n K).filter (fun q => x<q ∧ q<y) := by
  ext q
  simp only [clippedBetween,clippedGrid,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨p,⟨hp,hbound⟩,rfl⟩
    exact ⟨⟨p,hp,rfl⟩,hbound⟩
  · rintro ⟨⟨p,hp,rfl⟩,hbound⟩
    exact ⟨p,⟨hp,hbound⟩,rfl⟩

/-- The cutoff is proved from the actual right endpoint at the same n. -/
theorem farey_mem_clipped {n K : ℕ} {q y : ℚ}
    (hF : IsFarey n q) (hq : q<y) (hy : 0 ≤ y)
    (hcut : y*(n : ℚ)<(K : ℚ)+1) :
    q ∈ clippedGrid n K := by
  have hd : (0 : ℚ)<q.den := by exact_mod_cast q.pos
  have hnum : (q.num : ℚ)=q*(q.den : ℚ) :=
    (div_eq_iff hd.ne').mp (Rat.num_div_den q)
  have hnumlt : (q.num : ℚ)<(K : ℚ)+1 := calc
    (q.num : ℚ)=q*(q.den : ℚ) := hnum
    _ < y*(q.den : ℚ) := mul_lt_mul_of_pos_right hq hd
    _ ≤ y*(n : ℚ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hF.2.2) hy
    _ < (K : ℚ)+1 := hcut
  have hnumI : q.num<(K : ℤ)+1 := by exact_mod_cast hnumlt
  have hnum0 : 0 ≤ q.num := Rat.num_nonneg.mpr hF.1
  have hcast : (q.num.natAbs : ℤ)=q.num := Int.natAbs_of_nonneg hnum0
  apply Finset.mem_image.mpr
  refine ⟨(q.num.natAbs,q.den),Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩
  · exact Finset.mem_range.mpr (by omega)
  · exact Finset.mem_Icc.mpr ⟨q.pos,hF.2.2⟩
  · change (q.num.natAbs : ℚ)/(q.den : ℚ)=q
    have hc : (q.num.natAbs : ℚ)=(q.num : ℚ) := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ)) hcast
    rw [hc,Rat.num_div_den]

theorem between_le_clipped {n K : ℕ} {x y : ℚ} (hy : 0 ≤ y)
    (hcut : y*(n : ℚ)<(K : ℚ)+1) :
    betweenCount n x y ≤ (clippedBetween n K x y).card := by
  have hsub : {q : ℚ | IsFarey n q ∧ x<q ∧ q<y} ⊆
      ↑(clippedBetween n K x y) := by
    rintro q ⟨hF,hxq,hqy⟩
    rw [clippedBetween_eq_filter]
    exact Finset.mem_filter.mpr ⟨farey_mem_clipped hF hqy hy hcut,hxq,hqy⟩
  unfold betweenCount
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard hsub (clippedBetween n K x y).finite_toSet

/-- Sound for any proposed value: the actual bad pair supplies nonemptiness,
and the cutoff supplies coverage of every intermediate Farey fraction. -/
theorem clipped_upper_certificate {n K value : ℕ} {x y : ℚ}
    (hbad : BadlyOrdered n x y)
    (hcut : y*(n : ℚ)<(K : ℚ)+1)
    (hcount : (clippedBetween n K x y).card≤value) :
    f n≤value := by
  rw [f_eq_fVal]
  exact (fVal_le_of_badlyOrdered hbad).trans
    ((between_le_clipped hbad.2.1.1 hcut).trans hcount)

set_option maxHeartbeats 500000000 in
/-- All fifteen exceptional upper values. Three are already in the
certified 4--11 range; twelve use one explicit clipped-grid certificate. -/
theorem wxz_exception_upper {n : ℕ} (hn : n ∈ wxzExceptions) :
    f n≤wxzValue n := by
  simp only [wxzExceptions,Finset.mem_insert,Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (wxz_exact_four_to_eleven (by decide) (by decide)).le
  · exact (wxz_exact_four_to_eleven (by decide) (by decide)).le
  · exact (wxz_exact_four_to_eleven (by decide) (by decide)).le
  · apply clipped_upper_certificate (K := 3) (x := 2/15) (y := 3/14)
    · norm_num [BadlyOrdered,IsFarey]
    · norm_num
    · decide +kernel
  · apply clipped_upper_certificate (K := 6) (x := 5/18) (y := 6/17)
    · norm_num [BadlyOrdered,IsFarey]
    · norm_num
    · decide +kernel
  · apply clipped_upper_certificate (K := 8) (x := 7/22) (y := 8/21)
    · norm_num [BadlyOrdered,IsFarey]
    · norm_num
    · decide +kernel
  · apply clipped_upper_certificate (K := 5) (x := 4/25) (y := 5/24)
    · norm_num [BadlyOrdered,IsFarey]
    · norm_num
    · decide +kernel
  · apply clipped_upper_certificate (K := 9) (x := 8/27) (y := 9/26)
    · norm_num [BadlyOrdered,IsFarey]
    · norm_num
    · decide +kernel
  · apply clipped_upper_certificate (K := 7) (x := 6/31) (y := 7/30)
    · norm_num [BadlyOrdered,IsFarey]
    · norm_num
    · decide +kernel
  · apply clipped_upper_certificate (K := 5) (x := 4/35) (y := 5/34)
    · norm_num [BadlyOrdered,IsFarey]
    · norm_num
    · decide +kernel
  · apply clipped_upper_certificate (K := 6) (x := 5/36) (y := 6/35)
    · norm_num [BadlyOrdered,IsFarey]
    · norm_num
    · decide +kernel
  · apply clipped_upper_certificate (K := 7) (x := 6/49) (y := 7/48)
    · norm_num [BadlyOrdered,IsFarey]
    · norm_num
    · decide +kernel
  · apply clipped_upper_certificate (K := 7) (x := 6/49) (y := 7/48)
    · norm_num [BadlyOrdered,IsFarey]
    · norm_num
    · decide +kernel
  · apply clipped_upper_certificate (K := 21) (x := 20/63) (y := 21/62)
    · norm_num [BadlyOrdered,IsFarey]
    · norm_num
    · decide +kernel
  · apply clipped_upper_certificate (K := 7) (x := 6/91) (y := 7/90)
    · norm_num [BadlyOrdered,IsFarey]
    · norm_num
    · decide +kernel

/-- The upper half of the exact formula holds at every order n >= 4. -/
theorem wxz_upper_all {n : ℕ} (hn : 4 ≤ n) : f n≤wxzValue n := by
  by_cases hE : n ∈ wxzExceptions
  · exact wxz_exception_upper hE
  · have hnot : ¬(n=15 ∨ n=27) := by
      intro h
      apply hE
      rcases h with rfl | rfl <;> decide
    simpa [wxzValue,hnot,hE] using f_le_wxzUpper hn

theorem wxz_witness_all {n : ℕ} (hn : 4 ≤ n) :
    ∃ x y : ℚ, BadlyOrdered n x y ∧ betweenCount n x y≤wxzValue n := by
  obtain ⟨x,y,hxy,he⟩ := f_attained hn
  exact ⟨x,y,hxy,he.le.trans (wxz_upper_all hn)⟩

/-- Exact all-order reduction with the upper witness discharged.
The remaining hypothesis is precisely the canonical universal lower bound. -/
theorem wxz_exact_all_iff_lower {n : ℕ} (hn : 4 ≤ n) :
    f n=wxzValue n ↔
      ∀ x y : ℚ, BadlyOrdered n x y → wxzValue n≤betweenCount n x y := by
  constructor
  · intro he x y hxy
    rw [← he,f_eq_fVal]
    exact fVal_le_of_badlyOrdered hxy
  · intro hl
    exact (wxz_exact_iff hn).mpr ⟨hl,wxz_witness_all hn⟩

/-- Falsifier of dropping the proved numerator cutoff: an undersized grid
can report zero despite a positive canonical minimum. -/
theorem clipped_cut_falsifier :
    (clippedBetween 4 0 (1/4) (2/3)).card=0 ∧ f 4=2 ∧
      ¬((2/3 : ℚ)*4<(0 : ℚ)+1) := by
  refine ⟨by decide +kernel,?_,by norm_num⟩
  have h := wxz_exact_four_to_eleven (n := 4) (by decide) (by decide)
  simpa [wxzValue,wxzUpper,wxzExceptions] using h

#print axioms clippedBetween_eq_filter
#print axioms farey_mem_clipped
#print axioms between_le_clipped
#print axioms clipped_upper_certificate
#print axioms wxz_exception_upper
#print axioms wxz_upper_all
#print axioms wxz_witness_all
#print axioms wxz_exact_all_iff_lower
#print axioms clipped_cut_falsifier

end Erdos1005
