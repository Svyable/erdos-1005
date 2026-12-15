module

public import research.ExactFarey

@[expose] public section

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
