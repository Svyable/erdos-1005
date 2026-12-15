import Solution
import Solution.NonFourUpperCore

/-!
Canonical wrappers for the classical all-residue upper bound.
The same IsFarey, betweenCount, BadlyOrdered and f as Solution are used.
The exact lower bound and the sharper exceptional upper witnesses remain open.
-/
set_option warningAsError true

namespace Erdos1005

theorem nonfour_badlyOrdered {m n : ℕ} (hm : 1 ≤ m) (hn : 4*m+1 ≤ n) :
    BadlyOrdered n (Erdos1005Upper.left m) (Erdos1005Upper.right m) :=
  Erdos1005Upper.endpoints_bad hm hn

theorem between_nonfour_two_le {m n : ℕ} (hm : 1 ≤ m) (hn : n ≤ 4*m+2) :
    betweenCount n (Erdos1005Upper.left m) (Erdos1005Upper.right m) ≤ m+2 :=
  Erdos1005Upper.between_two_le hm hn

theorem between_nonfour_three_le {m n : ℕ} (hm : 2 ≤ m) (hn : n ≤ 4*m+3) :
    betweenCount n (Erdos1005Upper.left m) (Erdos1005Upper.right m) ≤ m+4 :=
  Erdos1005Upper.between_three_le hm hn

theorem f_seven_le_four : f 7 ≤ 4 := by
  rw [f_eq_fVal]
  exact (fVal_le_of_badlyOrdered Erdos1005Upper.seven_endpoints_bad).trans
    Erdos1005Upper.between_seven_le

/-- Van Doorn's exact all-order upper witness, with the order-seven edge repaired. -/
theorem wxz_upper_all {n : ℕ} (hn : 4 ≤ n) :
    ∃ x y : ℚ, BadlyOrdered n x y ∧ betweenCount n x y ≤ wxzUpper n := by
  let m := n/4
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hrep : n = 4*m+n%4 := by dsimp [m]; omega
  rcases (show n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 by omega) with hr | hr | hr | hr
  · have hn0 : n = 4*m := by omega
    have hU : wxzUpper n = m+1 := by simp [wxzUpper, hr, m]
    refine ⟨Lf m, Rf m, ?_, ?_⟩
    · rw [hn0]
      exact badlyOrdered_construction (4*m) m hm le_rfl
    · rw [hU, hn0]
      exact between_four_le m hm
  · have hU : wxzUpper n = m+2 := by simp [wxzUpper, hr, m]
    refine ⟨Erdos1005Upper.left m, Erdos1005Upper.right m,
      nonfour_badlyOrdered hm (by omega), ?_⟩
    rw [hU]
    exact between_nonfour_two_le hm (by omega)
  · have hU : wxzUpper n = m+2 := by simp [wxzUpper, hr, m]
    refine ⟨Erdos1005Upper.left m, Erdos1005Upper.right m,
      nonfour_badlyOrdered hm (by omega), ?_⟩
    rw [hU]
    exact between_nonfour_two_le hm (by omega)
  · by_cases hm2 : 2 ≤ m
    · have hU : wxzUpper n = m+4 := by simp [wxzUpper, hr, m]
      refine ⟨Erdos1005Upper.left m, Erdos1005Upper.right m,
        nonfour_badlyOrdered hm (by omega), ?_⟩
      rw [hU]
      exact between_nonfour_three_le hm2 (by omega)
    · have hn7 : n = 7 := by omega
      refine ⟨1/6, 2/5, ?_, ?_⟩
      · rw [hn7]
        exact Erdos1005Upper.seven_endpoints_bad
      · rw [hn7]
        have hc : betweenCount 7 (1/6) (2/5) ≤ 4 := Erdos1005Upper.between_seven_le
        have hU : wxzUpper 7 = 5 := by decide
        rw [hU]
        exact hc.trans (by decide)

/-- Uniform upper bound on the repository's actual minimization function. -/
theorem f_le_wxzUpper {n : ℕ} (hn : 4 ≤ n) : f n ≤ wxzUpper n := by
  obtain ⟨x, y, hbad, hc⟩ := wxz_upper_all hn
  rw [f_eq_fVal]
  exact (fVal_le_of_badlyOrdered hbad).trans hc

/-- The upper half of the exact target is closed for every n >= 92. -/
theorem wxz_upper_from92 {n : ℕ} (hn : 92 ≤ n) :
    ∃ x y : ℚ, BadlyOrdered n x y ∧ betweenCount n x y ≤ wxzValue n := by
  rw [wxz_exception_bound hn]
  exact wxz_upper_all (by omega)

theorem f_le_wxzValue_from92 {n : ℕ} (hn : 92 ≤ n) : f n ≤ wxzValue n := by
  rw [wxz_exception_bound hn]
  exact f_le_wxzUpper (by omega)

#print axioms nonfour_badlyOrdered
#print axioms between_nonfour_two_le
#print axioms between_nonfour_three_le
#print axioms f_seven_le_four
#print axioms wxz_upper_all
#print axioms f_le_wxzUpper
#print axioms wxz_upper_from92
#print axioms f_le_wxzValue_from92

end Erdos1005
