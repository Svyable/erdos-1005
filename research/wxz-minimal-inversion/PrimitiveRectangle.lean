import CornerReduction
import Mathlib.Data.Nat.Prime.Basic

set_option warningAsError true
namespace Erdos1005Corner

/-- The closed rectangle between the actual reduced endpoints contains
only four possible primitive corners. This is a necessary condition
for atomicity, not a replacement of Farey membership by lattice points. -/
theorem primitive_rectangle {n : ℕ} {x y : ℚ} (h : Atomic n x y)
    {e : ℤ} {f : ℕ} (he : x.num≤e ∧ e≤y.num)
    (hf : y.den≤f ∧ f≤x.den) (hc : Nat.Coprime e.natAbs f) :
    (e=x.num ∨ e=y.num) ∧ (f=x.den ∨ f=y.den) := by
  obtain ⟨hx,hy,hxy,hnum,hden⟩ := h.1
  have he0 : 0≤e := (Rat.num_nonneg.mpr hx.1).trans he.1
  have hy0 : 0≤y.num := Rat.num_nonneg.mpr hy.1
  have hfp : 0<f := y.pos.trans_le hf.1
  have hybound : y.num≤(y.den:ℤ) := by simpa [Rat.le_iff] using hy.2.1
  let z : ℚ := Rat.mk' e f (by omega) hc
  have hznum : z.num=e := rfl
  have hzden : z.den=f := rfl
  have hzF : IsFarey n z := by
    refine ⟨Rat.num_nonneg.mp (by rwa [hznum]),?_,?_⟩
    · rw [Rat.le_iff]
      simp only [Rat.num_one, Rat.den_one, Int.natCast_one, mul_one, one_mul]
      rw [hznum,hzden]
      have hf' : (y.den:ℤ)≤f := by exact_mod_cast hf.1
      omega
    · rw [hzden]
      exact hf.2.trans hx.2.2
  have hzx : x≤z := by
    rw [Rat.le_iff,hznum,hzden]
    have hx0 := Rat.num_nonneg.mpr hx.1
    have hf' : (f:ℤ)≤x.den := by exact_mod_cast hf.2
    calc
      x.num*(f:ℤ) ≤ x.num*(x.den:ℤ) := mul_le_mul_of_nonneg_left hf' hx0
      _ ≤ e*(x.den:ℤ) := mul_le_mul_of_nonneg_right he.1 (by positivity)
  have hzy : z≤y := by
    rw [Rat.le_iff,hznum,hzden]
    have hf' : (y.den:ℤ)≤f := by exact_mod_cast hf.1
    calc
      e*(y.den:ℤ) ≤ y.num*(y.den:ℤ) := mul_le_mul_of_nonneg_right he.2 (by positivity)
      _ ≤ y.num*(f:ℤ) := mul_le_mul_of_nonneg_left hf' hy0
  by_cases hxz : x=z
  · have he' := congrArg Rat.num hxz
    have hf' := congrArg Rat.den hxz
    rw [hznum] at he'
    rw [hzden] at hf'
    exact ⟨Or.inl he'.symm,Or.inl hf'.symm⟩
  by_cases hzy' : z=y
  · have he' := congrArg Rat.num hzy'
    have hf' := congrArg Rat.den hzy'
    rw [hznum] at he'
    rw [hzden] at hf'
    exact ⟨Or.inr he',Or.inr hf'⟩
  have hzi : z∈Interior n x y := ⟨hzF,lt_of_le_of_ne hzx hxz,lt_of_le_of_ne hzy hzy'⟩
  rcases atomic_corners h hzi with hl|hh
  · unfold LowCorner at hl
    rw [hznum,hzden] at hl
    exact ⟨Or.inl (by omega),Or.inr (by omega)⟩
  · unfold HighCorner at hh
    rw [hznum,hzden] at hh
    exact ⟨Or.inr (by omega),Or.inl (by omega)⟩

/-- Every intermediate denominator is simultaneously noncoprime
to both endpoint numerators. -/
theorem denominator_gap_nonprimitive {n f : ℕ} {x y : ℚ}
    (h : Atomic n x y) (hf : y.den<f ∧ f<x.den) :
    ¬ Nat.Coprime x.num.natAbs f ∧ ¬ Nat.Coprime y.num.natAbs f := by
  have hnum := h.1.2.2.2.1
  constructor
  · intro hc
    have hr := primitive_rectangle h (e:=x.num) ⟨le_rfl,hnum.le⟩
      ⟨hf.1.le,hf.2.le⟩ hc
    omega
  · intro hc
    have hr := primitive_rectangle h (e:=y.num) ⟨hnum.le,le_rfl⟩
      ⟨hf.1.le,hf.2.le⟩ hc
    omega

/-- Every intermediate numerator is simultaneously noncoprime
to both endpoint denominators. -/
theorem numerator_gap_nonprimitive {n : ℕ} {x y : ℚ} {e : ℤ}
    (h : Atomic n x y) (he : x.num<e ∧ e<y.num) :
    ¬ Nat.Coprime e.natAbs x.den ∧ ¬ Nat.Coprime e.natAbs y.den := by
  have hden := h.1.2.2.2.2
  constructor
  · intro hc
    have hr := primitive_rectangle h ⟨he.1.le,he.2.le⟩
      (f:=x.den) ⟨hden.le,le_rfl⟩ hc
    omega
  · intro hc
    have hr := primitive_rectangle h ⟨he.1.le,he.2.le⟩
      (f:=y.den) ⟨le_rfl,hden.le⟩ hc
    omega

theorem prime_power_dvd_of_not_coprime {p k a : ℕ}
    (hp : p.Prime) (h : ¬Nat.Coprime a (p^k)) : p∣a := by
  by_contra! hn
  exact h (((hp.coprime_iff_not_dvd).mpr hn).symm.pow_right k)

/-- If an open denominator gap contains a prime power, its base prime
must divide BOTH reduced endpoint numerators. -/
theorem denominator_prime_power_common {n p k : ℕ} {x y : ℚ}
    (h : Atomic n x y) (hp : p.Prime) (hf : y.den<p^k ∧ p^k<x.den) :
    p∣x.num.natAbs ∧ p∣y.num.natAbs := by
  obtain ⟨hx,hy⟩ := denominator_gap_nonprimitive h hf
  exact ⟨prime_power_dvd_of_not_coprime hp hx,prime_power_dvd_of_not_coprime hp hy⟩

theorem numerator_prime_power_common {n p k : ℕ} {x y : ℚ}
    (h : Atomic n x y) (hp : p.Prime)
    (he : x.num<(p^k:ℕ) ∧ ((p^k:ℕ):ℤ)<y.num) :
    p∣x.den ∧ p∣y.den := by
  obtain ⟨hx,hy⟩ := numerator_gap_nonprimitive h (e:=((p^k:ℕ):ℤ)) he
  have hx' : ¬Nat.Coprime x.den (p^k) := fun hh => hx (by simpa using hh.symm)
  have hy' : ¬Nat.Coprime y.den (p^k) := fun hh => hy (by simpa using hh.symm)
  exact ⟨prime_power_dvd_of_not_coprime hp hx',prime_power_dvd_of_not_coprime hp hy'⟩

theorem no_denominator_prime_power {n p k : ℕ} {x y : ℚ}
    (h : Atomic n x y) (hp : p.Prime)
    (hc : Nat.Coprime x.num.natAbs y.num.natAbs) :
    ¬ (y.den<p^k ∧ p^k<x.den) := by
  intro hf
  obtain ⟨hx,hy⟩ := denominator_prime_power_common h hp hf
  have hd := Nat.dvd_gcd hx hy
  rw [hc.gcd_eq_one] at hd
  have he := Nat.dvd_one.mp hd
  have hpp := hp.two_le
  omega

theorem no_numerator_prime_power {n p k : ℕ} {x y : ℚ}
    (h : Atomic n x y) (hp : p.Prime) (hc : Nat.Coprime x.den y.den) :
    ¬ (x.num<((p^k:ℕ):ℤ) ∧ ((p^k:ℕ):ℤ)<y.num) := by
  intro he
  obtain ⟨hx,hy⟩ := numerator_prime_power_common h hp he
  have hd := Nat.dvd_gcd hx hy
  rw [hc.gcd_eq_one] at hd
  have he := Nat.dvd_one.mp hd
  have hpp := hp.two_le
  omega

/-- When endpoint numerators are consecutive, their coprimality is
automatic; the entire open denominator gap is prime-power-free. -/
theorem consecutive_numerators_gap {n p k : ℕ} {x y : ℚ}
    (h : Atomic n x y) (hp : p.Prime) (he : y.num=x.num+1) :
    ¬ (y.den<p^k ∧ p^k<x.den) := by
  have hx0 := Rat.num_nonneg.mpr h.1.1.1
  have hy0 := Rat.num_nonneg.mpr h.1.2.1.1
  have hnat : y.num.natAbs=x.num.natAbs+1 := by
    have h1 := Int.natAbs_of_nonneg hx0
    have h2 := Int.natAbs_of_nonneg hy0
    omega
  intro hf
  obtain ⟨h1,h2⟩ := denominator_prime_power_common h hp hf
  have hd := Nat.dvd_sub h2 h1
  rw [hnat,Nat.add_sub_cancel_left] at hd
  have he' := Nat.dvd_one.mp hd
  have hpp := hp.two_le
  omega

/-- A prime endpoint numerator caps the denominator gap by two.
The same argument works for either endpoint. -/
theorem prime_numerator_gap_le_two {n : ℕ} {x y : ℚ}
    (h : Atomic n x y) (hp : x.num.natAbs.Prime ∨ y.num.natAbs.Prime) :
    x.den≤y.den+2 := by
  by_contra! hwide
  have h1 := denominator_gap_nonprimitive h (f:=y.den+1) (by omega)
  have h2 := denominator_gap_nonprimitive h (f:=y.den+2) (by omega)
  rcases hp with hp|hp
  · have hd1 : x.num.natAbs∣y.den+1 := hp.dvd_iff_not_coprime.mpr h1.1
    have hd2 : x.num.natAbs∣y.den+2 := hp.dvd_iff_not_coprime.mpr h2.1
    have hd := Nat.dvd_sub hd2 hd1
    have hd' : x.num.natAbs∣1 := by simpa using hd
    have he := Nat.dvd_one.mp hd'
    have := hp.two_le
    omega
  · have hd1 : y.num.natAbs∣y.den+1 := hp.dvd_iff_not_coprime.mpr h1.2
    have hd2 : y.num.natAbs∣y.den+2 := hp.dvd_iff_not_coprime.mpr h2.2
    have hd := Nat.dvd_sub hd2 hd1
    have hd' : y.num.natAbs∣1 := by simpa using hd
    have he := Nat.dvd_one.mp hd'
    have := hp.two_le
    omega

/-- Even without coprimality of the two endpoint numerators, an
intermediate prime power would force its base to divide two consecutive
numerators in the closed rectangle. -/
theorem atomic_no_denominator_prime_power {n p k : ℕ} {x y : ℚ}
    (h : Atomic n x y) (hp : p.Prime) :
    ¬ (y.den < p^k ∧ p^k < x.den) := by
  intro hf
  have hnum := h.1.2.2.2.1
  have hx0 := Rat.num_nonneg.mpr h.1.1.1
  have hnext : (x.num + 1).natAbs = x.num.natAbs + 1 := by
    have h1 := Int.natAbs_of_nonneg hx0
    have h2 := Int.natAbs_of_nonneg (show 0 ≤ x.num + 1 by omega)
    omega
  have hnc : ¬ Nat.Coprime (x.num + 1).natAbs (p^k) := by
    intro hc
    have hr := primitive_rectangle h (e := x.num + 1) (by omega)
      ⟨hf.1.le, hf.2.le⟩ hc
    omega
  have hd := Nat.dvd_sub (prime_power_dvd_of_not_coprime hp hnc)
    (denominator_prime_power_common h hp hf).1
  rw [hnext, Nat.add_sub_cancel_left] at hd
  have he := Nat.dvd_one.mp hd
  have hpp := hp.two_le
  omega

/-- The same two consecutive positions on the denominator axis
exclude a prime power anywhere inside the numerator gap. -/
theorem atomic_no_numerator_prime_power {n p k : ℕ} {x y : ℚ}
    (h : Atomic n x y) (hp : p.Prime) :
    ¬ (x.num < ((p^k : ℕ) : ℤ) ∧ ((p^k : ℕ) : ℤ) < y.num) := by
  intro he
  have hden := h.1.2.2.2.2
  have hnc : ¬ Nat.Coprime (y.den + 1) (p^k) := by
    intro hc
    have hr := primitive_rectangle h (e := ((p^k : ℕ) : ℤ))
      ⟨he.1.le, he.2.le⟩ (f := y.den + 1) (by omega) (by simpa using hc.symm)
    omega
  have hd := Nat.dvd_sub (prime_power_dvd_of_not_coprime hp hnc)
    (numerator_prime_power_common h hp he).2
  rw [Nat.add_sub_cancel_left] at hd
  have he' := Nat.dvd_one.mp hd
  have hpp := hp.two_le
  omega

#print axioms atomic_no_denominator_prime_power
#print axioms atomic_no_numerator_prime_power
#print axioms primitive_rectangle
#print axioms denominator_gap_nonprimitive
#print axioms numerator_gap_nonprimitive
#print axioms denominator_prime_power_common
#print axioms numerator_prime_power_common
#print axioms no_denominator_prime_power
#print axioms no_numerator_prime_power
#print axioms consecutive_numerators_gap
#print axioms prime_numerator_gap_le_two
end Erdos1005Corner
