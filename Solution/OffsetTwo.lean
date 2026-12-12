module

public import Solution
public import Solution.OffsetTwoCore

@[expose] public section

namespace Erdos1005

/-- Transfer the independent finite packing to the canonical Farey count. -/
theorem wxz_offset_two_lower {n : ℕ} (hn : 4 ≤ n) {x y : ℚ}
    (hxy : BadlyOrdered n x y) (hoff : (x.den : ℤ) = 2 * x.num + 2) :
    n / 4 + 1 + 2 * ((n % 4 + 1) / 2) ≤ betweenCount n x y := by
  have hm : 1 ≤ n / 4 := by omega
  have hr : n % 4 ≤ 3 := by omega
  have he : 4 * (n / 4) + n % 4 = n := by omega
  have hx : WXZOffsetTwo.IsFarey (4 * (n / 4) + n % 4) x := by
    simpa only [he, WXZOffsetTwo.IsFarey, IsFarey] using hxy.1
  have hh := WXZOffsetTwo.bad_pair_lower hm hr hx hoff hxy.2.2.2.1 hxy.2.2.2.2
  simpa only [he, WXZOffsetTwo.betweenCount, WXZOffsetTwo.IsFarey,
    betweenCount, IsFarey] using hh

/-- An offset-two left endpoint costs an extra fraction in each nonzero residue class. -/
theorem wxz_offset_two_strict {n : ℕ} (hn : 4 ≤ n) {x y : ℚ}
    (hxy : BadlyOrdered n x y) (hoff : (x.den : ℤ) = 2 * x.num + 2)
    (hr : n % 4 ≠ 0) : wxzUpper n + 1 ≤ betweenCount n x y := by
  have hh := wxz_offset_two_lower hn hxy hoff
  have hmod : n % 4 < 4 := Nat.mod_lt _ (by omega)
  unfold wxzUpper
  split_ifs <;> omega

/-- The exact formula cannot be attained in this family once its upper witness is supplied. -/
theorem wxz_offset_two_not_minimizer {n : ℕ} (hn : 4 ≤ n) {x y : ℚ}
    (hxy : BadlyOrdered n x y) (hoff : (x.den : ℤ) = 2 * x.num + 2)
    (hr : n % 4 ≠ 0) (upper : f n ≤ wxzUpper n) :
    betweenCount n x y ≠ f n := by
  have hh := wxz_offset_two_strict hn hxy hoff hr
  omega

/-- Fixed-order control in the canonical definitions. -/
theorem wxz_offset_two_order_five :
    4 ≤ betweenCount 5 (1 / 4) (2 / 3) := by
  exact WXZOffsetTwo.order_five_control

end Erdos1005

#print axioms Erdos1005.wxz_offset_two_lower
#print axioms Erdos1005.wxz_offset_two_strict
#print axioms Erdos1005.wxz_offset_two_not_minimizer
#print axioms Erdos1005.wxz_offset_two_order_five
