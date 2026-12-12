import Mathlib

namespace Erdos1005

def IsFarey (n : ℕ) (q : ℚ) : Prop :=
  0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ n

noncomputable def betweenCount (n : ℕ) (x y : ℚ) : ℕ :=
  {q : ℚ | IsFarey n q ∧ x < q ∧ q < y}.ncard

noncomputable def f (n : ℕ) : ℕ :=
  sInf {k | ∃ x y : ℚ, IsFarey n x ∧ IsFarey n y ∧ x < y ∧
    (x.num - y.num) * ((x.den : ℤ) - y.den) < 0 ∧ betweenCount n x y = k}

def fareyFinset (n : ℕ) : Finset ℚ :=
  (((Finset.Icc (0 : ℤ) (n : ℤ)) ×ˢ Finset.Icc 1 n).image
      (fun p : ℤ × ℕ => (p.1 : ℚ) / p.2)).filter
    (fun q => 0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ n)

theorem mem_fareyFinset (n : ℕ) (q : ℚ) :
    q ∈ fareyFinset n ↔ IsFarey n q := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    obtain ⟨h0,h1,hd⟩ := h
    have hnum0 := Rat.num_nonneg.mpr h0
    have hdpos : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
    have hh : (q.num : ℚ) / q.den ≤ 1 := by rwa [Rat.num_div_den]
    have hh' := (div_le_iff₀ hdpos).mp hh
    rw [one_mul] at hh'
    have hnum : q.num ≤ (q.den : ℤ) := by exact_mod_cast hh'
    apply Finset.mem_filter.mpr
    refine ⟨?_,h0,h1,hd⟩
    apply Finset.mem_image.mpr
    refine ⟨(q.num,q.den),?_,Rat.num_div_den q⟩
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨hnum0,?_⟩,
      Finset.mem_Icc.mpr ⟨q.den_pos,hd⟩⟩
    exact hnum.trans (by exact_mod_cast hd)

def count (n : ℕ) (x y : ℚ) : ℕ :=
  ((fareyFinset n).filter fun q => x < q ∧ q < y).card

theorem count_eq (n : ℕ) (x y : ℚ) :
    count n x y = betweenCount n x y := by
  have h : ({q : ℚ | IsFarey n q ∧ x < q ∧ q < y} : Set ℚ) =
      ↑((fareyFinset n).filter fun q => x < q ∧ q < y) := by
    ext q
    simp [mem_fareyFinset]
  unfold betweenCount count
  rw [h,Set.ncard_coe_finset]

def values (n : ℕ) : Finset ℕ :=
  (((fareyFinset n) ×ˢ (fareyFinset n)).filter
    (fun p => p.1 < p.2 ∧
      (p.1.num - p.2.num) * ((p.1.den : ℤ) - p.2.den) < 0)).image
    (fun p => count n p.1 p.2)

theorem mem_values (n k : ℕ) :
    k ∈ values n ↔ ∃ x y : ℚ, IsFarey n x ∧ IsFarey n y ∧ x < y ∧
      (x.num - y.num) * ((x.den : ℤ) - y.den) < 0 ∧
      betweenCount n x y = k := by
  unfold values
  constructor
  · intro h
    obtain ⟨⟨x,y⟩, hp, he⟩ := Finset.mem_image.mp h
    obtain ⟨hm,hxy,hbad⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hm
    exact ⟨x,y,(mem_fareyFinset n x).mp hx,(mem_fareyFinset n y).mp hy,
      hxy,hbad,(count_eq n x y).symm.trans he⟩
  · rintro ⟨x,y,hx,hy,hxy,hbad,hcount⟩
    exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨(mem_fareyFinset n x).mpr hx,
        (mem_fareyFinset n y).mpr hy⟩,hxy,hbad⟩,
      (count_eq n x y).trans hcount⟩

theorem f_eq_of_values (n v : ℕ) (hv : v ∈ values n)
    (hl : ∀ k ∈ values n, v ≤ k) : f n = v := by
  let s : Set ℕ := {k | ∃ x y : ℚ, IsFarey n x ∧ IsFarey n y ∧ x < y ∧
    (x.num - y.num) * ((x.den : ℤ) - y.den) < 0 ∧ betweenCount n x y = k}
  change sInf s = v
  have hmem : v ∈ s := (mem_values n v).mp hv
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · apply hl
    apply (mem_values n _).mpr
    exact Nat.sInf_mem (s := s) ⟨v,hmem⟩

def U (n : ℕ) : ℕ :=
  n / 4 + if n % 4 = 0 then 1 else if n % 4 = 3 then 4 else 2

def correction (n : ℕ) : ℕ :=
  if n ∈ ([15,27] : List ℕ) then 2
  else if n ∈ ([7,9,11,19,23,25,31,35,39,49,51,63,91] : List ℕ)
    then 1 else 0

def exactValue (n : ℕ) : ℕ := U n - correction n

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem exact_four : f 4 = exactValue 4 := by
  apply f_eq_of_values
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem exact_seven : f 7 = exactValue 7 := by
  apply f_eq_of_values
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem exact_through_eleven (n : ℕ) (hlo : 4 ≤ n) (hhi : n ≤ 11) :
    f n = exactValue n := by
  interval_cases n <;> apply f_eq_of_values <;> decide +kernel

#print axioms exact_through_eleven
#print axioms mem_fareyFinset
#print axioms count_eq
#print axioms mem_values
#print axioms f_eq_of_values
#print axioms exact_four
#print axioms exact_seven

end Erdos1005

/-
Lean 4.35.0-rc2, mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Strict standalone check exit 0; seven declarations, standard axioms only.
The finite tests use decide +kernel, not native_decide.
Exact FC definitions of IsFarey, betweenCount, f reproduced verbatim
up to formatting. IsFarey membership and Set.ncard transport certified.
Blocked all-n target: for every n >= 4, show exactValue n ∈ values n
and ∀ k ∈ values n, exactValue n ≤ k. The latter is the Wang–Xie–Zhao
uniform lower bound; finite evaluation does not imply it.
Repository toolchain build not performed. No external submission.
-/
