import FareyRank

set_option warningAsError true

namespace Erdos1005Exact

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ranked_certificate_fifteen : rankedCertificate 15 := by
  decide

/-- The first order with correction minus two in the exact formula. -/
theorem exact_fifteen : f 15 = 5 := by
  calc
    f 15 = expected 15 := rankedCertificate_sound 15 (by decide) ranked_certificate_fifteen
    _ = 5 := by decide

/-- Rank subtraction excludes both endpoints. -/
theorem rank_strict_endpoint_control :
    fareyRank 4 (mkRat 1 4) = 1 ∧
    fareyRank 4 (mkRat 2 3) = 4 ∧
    fareyRank 4 (mkRat 2 3) - fareyRank 4 (mkRat 1 4) - 1 = 2 := by
  decide

theorem false_value_fifteen_control : f 15 ≠ 6 := by
  rw [exact_fifteen]
  decide

#print axioms ranked_certificate_fifteen
#print axioms exact_fifteen
#print axioms rank_strict_endpoint_control
#print axioms false_value_fifteen_control

end Erdos1005Exact
