import Solution
import research.ExactFarey

set_option warningAsError true
namespace Erdos1005Exact

/-- An executable count gives an upper bound at any actual bad pair. -/
theorem f_le_countExec (n : ℕ) (hn : 4 ≤ n) (x y : ℚ)
    (hx : IsFarey n x) (hy : IsFarey n y) (hbad : badPair x y) :
    f n ≤ countExec n x y := by
  rw [f_eq_exec n hn]
  unfold fExec
  exact Finset.min'_le _ _ ((mem_badCounts n _).mpr
    ⟨x, y, hx, hy, hbad.1, hbad.2, (countExec_eq n x y).symm⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Strict endpoints matter: the right endpoint 1/2 is excluded. -/
theorem elementary_seven_count :
    countExec 7 (mkRat 2 7) (mkRat 1 2) = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fifteen_witness_count :
    countExec 15 (mkRat 2 15) (mkRat 3 14) = 5 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem twentyseven_witness_count :
    countExec 27 (mkRat 8 27) (mkRat 9 26) = 8 := by
  decide +kernel

/-- Upper witness for the first minus-two exception; no lower bound asserted. -/
theorem fifteen_exception_upper : f 15 ≤ 5 := by
  have h := f_le_countExec 15 (by decide) (mkRat 2 15) (mkRat 3 14)
    (by unfold IsFarey; decide +kernel)
    (by unfold IsFarey; decide +kernel)
    (by unfold badPair; decide +kernel)
  simpa only [fifteen_witness_count] using h

/-- Upper witness for the second minus-two exception. -/
theorem twentyseven_exception_upper : f 27 ≤ 8 := by
  have h := f_le_countExec 27 (by decide) (mkRat 8 27) (mkRat 9 26)
    (by unfold IsFarey; decide +kernel)
    (by unfold IsFarey; decide +kernel)
    (by unfold badPair; decide +kernel)
  simpa only [twentyseven_witness_count] using h

#print axioms f_le_countExec
#print axioms elementary_seven_count
#print axioms fifteen_witness_count
#print axioms twentyseven_witness_count
#print axioms fifteen_exception_upper
#print axioms twentyseven_exception_upper

end Erdos1005Exact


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
