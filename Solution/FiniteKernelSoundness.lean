/- Exact finite-certificate soundness for FC Erdős #1005.
   This module extends the existing checker in PR #3 without changing its
   definitions, finite range, or reduction. The forward proof obtains
   nonemptiness from the certificate itself; no asymptotic theorem is used. -/
module

public import Solution

@[expose] public section

set_option warningAsError true

namespace Erdos1005

/-- For every order n, an accepted arbitrary-value certificate proves the
canonical Farey minimum. The certificate supplies an actual badly ordered
pair, so no separate 4 ≤ n or attainment hypothesis is needed. -/
theorem gridCheckAt_sound {n value : ℕ} (h : gridCheckAt n value) :
    f n = value := by
  obtain ⟨hm,hl⟩ := h
  obtain ⟨x,y,hxy,he⟩ := mem_gridValues.mp hm
  rw [f_eq_fVal]
  apply le_antisymm
  · exact (fVal_le_of_badlyOrdered hxy).trans he.le
  · have hne : {k : ℕ | ∃ u v : ℚ, BadlyOrdered n u v ∧
        betweenCount n u v = k}.Nonempty :=
      ⟨betweenCount n x y,x,y,hxy,rfl⟩
    have hmem := Nat.sInf_mem hne
    change ∃ u v : ℚ, BadlyOrdered n u v ∧
      betweenCount n u v = fVal n at hmem
    exact hl _ (mem_gridValues.mpr hmem)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- An accepted certificate itself enforces the nonempty-pair domain.
All orders below four are checked in the kernel, not assumed. -/
theorem gridCheckAt_domain {n value : ℕ} (h : gridCheckAt n value) :
    4 ≤ n := by
  by_contra hsmall
  have hlt : n < 4 := by omega
  have hempty : gridValues n = ∅ := by
    interval_cases n <;> decide +kernel
  have hmem := h.1
  rw [hempty] at hmem
  exact Finset.notMem_empty value hmem

/-- Full-domain specification: equality to the canonical minimum must be
paired with the nonempty-pair domain. In particular, the default infimum
of the empty set is not accepted as a witness-bearing certificate. -/
theorem gridCheckAt_iff_domain_and_exact {n value : ℕ} :
    gridCheckAt n value ↔ 4 ≤ n ∧ f n = value := by
  constructor
  · intro h
    exact ⟨gridCheckAt_domain h, gridCheckAt_sound h⟩
  · rintro ⟨hn,he⟩
    exact (gridCheckAt_iff_exact hn).mpr he

/-- The canonical empty-set default at order three is exactly zero. -/
theorem f_three_zero : f 3 = 0 := by
  have hzero (n : ℕ) (hgrid : gridValues n = ∅) : f n = 0 := by
    rw [f_eq_fVal]
    have hempty : {k : ℕ | ∃ x y : ℚ, BadlyOrdered n x y ∧
        betweenCount n x y = k} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro k hk
      have hmem : k ∈ gridValues n := (mem_gridValues (n := n) (k := k)).mpr hk
      rw [hgrid] at hmem
      exact Finset.notMem_empty k hmem
    simp only [fVal, hempty, Nat.sInf_empty]
  exact hzero 3 grid_values_three_empty

/-- Falsifier of the unrestricted equivalence "the minimum equals the
proposed value iff the checker accepts": at order three the minimum is
zero, but no actual bad pair witnesses that value. -/
theorem gridCheckAt_three_falsifier : f 3 = 0 ∧ ¬ gridCheckAt 3 0 := by
  refine ⟨f_three_zero, ?_⟩
  intro h
  have hd := gridCheckAt_domain h
  omega

end Erdos1005

#print axioms Erdos1005.gridCheckAt_sound
#print axioms Erdos1005.gridCheckAt_domain
#print axioms Erdos1005.gridCheckAt_iff_domain_and_exact
#print axioms Erdos1005.f_three_zero
#print axioms Erdos1005.gridCheckAt_three_falsifier
