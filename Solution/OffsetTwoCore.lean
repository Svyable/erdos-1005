module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
Exact two-sided Farey packing for denominator offset two.

Independent formalization of the first case of Theorem 4.1 in
Wang--Xie--Zhao, arXiv:2608.15681v1. Both rays around 1/2 are counted,
giving one extra fraction beyond U(n) when n is not divisible by four.
This concerns actual finite Farey intervals, with strict endpoints.
The remaining cases of the exact formula are separate obligations.
-/

set_option warningAsError true

@[expose] public section

namespace WXZOffsetTwo

def IsFarey (n : ℕ) (q : ℚ) : Prop := 0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ n

noncomputable def betweenCount (n : ℕ) (x y : ℚ) : ℕ :=
  {q : ℚ | IsFarey n q ∧ x < q ∧ q < y}.ncard

def left (a : ℕ) : ℚ := (a : ℚ) / (2 * (a : ℚ) + 2)
def right (a : ℕ) : ℚ := ((a : ℚ) + 1) / (2 * (a : ℚ) + 1)
def lowRay (s : ℕ) : ℚ := (s : ℚ) / (2 * (s : ℚ) + 1)
def highRay (s : ℕ) : ℚ := (s : ℚ) / (2 * (s : ℚ) - 1)
def elementary (x : ℚ) : ℚ := ((x.num : ℚ) + 1) / ((x.den : ℚ) - 1)

private theorem den_le (a b : ℕ) (hb : 0 < b) :
    ((a : ℚ) / (b : ℚ)).den ≤ b := by
  have h := Rat.den_dvd (a : ℤ) (b : ℤ)
  have hd : (((a : ℚ) / (b : ℚ)).den : ℤ) ∣ (b : ℤ) := by
    simpa [Rat.divInt_eq_div] using h
  exact Nat.le_of_dvd hb (Int.ofNat_dvd.mp hd)

theorem lowRay_lt_half (s : ℕ) : lowRay s < (1 / 2 : ℚ) := by
  unfold lowRay
  apply (div_lt_iff₀ (by positivity : (0 : ℚ) < 2 * s + 1)).mpr
  linarith

theorem half_lt_highRay {s : ℕ} (hs : 1 ≤ s) : (1 / 2 : ℚ) < highRay s := by
  have hs' : (1 : ℚ) ≤ s := by exact_mod_cast hs
  unfold highRay
  apply (lt_div_iff₀ (by linarith : (0 : ℚ) < 2 * s - 1)).mpr
  linarith

theorem lowRay_injective : Function.Injective lowRay := by
  intro s t h
  unfold lowRay at h
  have hs : (0 : ℚ) < 2 * s + 1 := by positivity
  have ht : (0 : ℚ) < 2 * t + 1 := by positivity
  have he := (div_eq_div_iff hs.ne' ht.ne').mp h
  have hc : (s : ℚ) = t := by nlinarith
  exact_mod_cast hc

theorem highRay_injOn : Set.InjOn highRay {s : ℕ | 1 ≤ s} := by
  intro s hs t ht h
  have hs' : (1 : ℚ) ≤ s := by exact_mod_cast hs
  have ht' : (1 : ℚ) ≤ t := by exact_mod_cast ht
  unfold highRay at h
  have hsp : (0 : ℚ) < 2 * s - 1 := by linarith
  have htp : (0 : ℚ) < 2 * t - 1 := by linarith
  have he := (div_eq_div_iff hsp.ne' htp.ne').mp h
  have hc : (s : ℚ) = t := by nlinarith
  exact_mod_cast hc

private theorem farey_finite (n : ℕ) : {q : ℚ | IsFarey n q}.Finite := by
  have hsub : {q : ℚ | IsFarey n q} ⊆
      ↑((Finset.range (n + 1) ×ˢ Finset.Icc 1 n).image
        (fun p => (p.1 : ℚ) / (p.2 : ℚ))) := by
    intro q hq
    have hnum := Rat.num_nonneg.mpr hq.1
    have hle := hq.2.1
    rw [← Rat.num_div_den q] at hle
    have hp : (0 : ℚ) < q.den := by exact_mod_cast q.pos
    have hq' : (q.num : ℚ) ≤ q.den := by
      simpa using (div_le_iff₀ hp).mp hle
    have hq'' : q.num ≤ (q.den : ℤ) := by exact_mod_cast hq'
    have hdn := hq.2.2
    apply Finset.mem_image.mpr
    refine ⟨(q.num.toNat, q.den), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_Icc.mpr ⟨q.pos, hq.2.2⟩⟩, ?_⟩
    have hc : (q.num.toNat : ℚ) = (q.num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum
    change (q.num.toNat : ℚ) / (q.den : ℚ) = q
    rw [hc, Rat.num_div_den]
  exact (Finset.finite_toSet _).subset hsub

private theorem half_mem {n a : ℕ} (hn : 2 ≤ n) :
    IsFarey n (1 / 2) ∧ left a < (1 / 2 : ℚ) ∧ (1 / 2 : ℚ) < right a := by
  have ha : (0 : ℚ) ≤ a := by positivity
  have hhalf : (1 / 2 : ℚ).den ≤ 2 := by exact den_le 1 2 (by omega)
  refine ⟨⟨by norm_num, by norm_num, hhalf.trans hn⟩, ?_, ?_⟩
  · unfold left
    apply (div_lt_iff₀ (by positivity : (0 : ℚ) < 2 * a + 2)).mpr
    linarith
  · unfold right
    apply (lt_div_iff₀ (by positivity : (0 : ℚ) < 2 * a + 1)).mpr
    linarith

private theorem lowRay_mem {m k a n s : ℕ} (_hm : 1 ≤ m)
    (ha : a < 2 * m) (hsm : m ≤ s) (hsk : s ≤ k) (hkn : 2 * k + 1 ≤ n) :
    IsFarey n (lowRay s) ∧ left a < lowRay s ∧ lowRay s < right a := by
  have hsa : (a : ℚ) < 2 * s := by exact_mod_cast (show a < 2 * s by omega)
  have hden : (lowRay s).den ≤ 2 * s + 1 := by
    simpa [lowRay] using den_le s (2 * s + 1) (by omega)
  refine ⟨⟨?_, ?_, by omega⟩, ?_, ?_⟩
  · unfold lowRay; positivity
  · exact (lowRay_lt_half s).le.trans (by norm_num)
  · unfold left lowRay
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  · exact (lowRay_lt_half s).trans (half_mem (a := a) (by omega : 2 ≤ n)).2.2

private theorem highRay_mem {m j a n s : ℕ} (_hm : 1 ≤ m)
    (ha : a < 2 * m) (hsm : 2 * m + 1 ≤ s) (hsj : s ≤ j)
    (hjn : 2 * j - 1 ≤ n) :
    IsFarey n (highRay s) ∧ left a < highRay s ∧ highRay s < right a := by
  have hs : 1 ≤ s := by omega
  have hsr : (1 : ℚ) ≤ s := by exact_mod_cast hs
  have hsa : (a : ℚ) + 1 < s := by exact_mod_cast (show a + 1 < s by omega)
  have hp : (0 : ℚ) < 2 * s - 1 := by linarith
  have hc : ((2 * s - 1 : ℕ) : ℚ) = 2 * (s : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * s)]; norm_num
  have hden : (highRay s).den ≤ 2 * s - 1 := by
    unfold highRay
    rw [← hc]
    exact den_le s (2 * s - 1) (by omega)
  refine ⟨⟨?_, ?_, by omega⟩, ?_, ?_⟩
  · unfold highRay; exact div_nonneg (by positivity) hp.le
  · unfold highRay
    apply (div_le_one₀ hp).mpr
    linarith
  · exact (half_mem (a := a) (by omega : 2 ≤ n)).2.1.trans (half_lt_highRay hs)
  · unfold highRay right
    apply (div_lt_div_iff₀ hp (by positivity)).mpr
    nlinarith

noncomputable def pack (m k j : ℕ) : Finset ℚ :=
  insert (1 / 2) ((Finset.Icc m k).image lowRay ∪
    (Finset.Icc (2 * m + 1) j).image highRay)

theorem pack_card (m k j : ℕ) :
    (pack m k j).card = (k + 1 - m) + (j + 1 - (2 * m + 1)) + 1 := by
  classical
  have hd : Disjoint ((Finset.Icc m k).image lowRay)
      ((Finset.Icc (2 * m + 1) j).image highRay) := by
    apply Finset.disjoint_left.mpr
    intro q hq hq'
    rcases Finset.mem_image.mp hq with ⟨s, _hs, rfl⟩
    rcases Finset.mem_image.mp hq' with ⟨t, ht, he⟩
    have ht' : 1 ≤ t := by have := (Finset.mem_Icc.mp ht).1; omega
    have hh := half_lt_highRay ht'
    rw [he] at hh
    exact (not_lt_of_ge (lowRay_lt_half s).le) hh
  have hn : (1 / 2 : ℚ) ∉ (Finset.Icc m k).image lowRay ∪
      (Finset.Icc (2 * m + 1) j).image highRay := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_image.mp h with ⟨s, _hs, he⟩
      exact (lowRay_lt_half s).ne he
    · rcases Finset.mem_image.mp h with ⟨s, hs, he⟩
      have hs' : 1 ≤ s := by have := (Finset.mem_Icc.mp hs).1; omega
      exact (half_lt_highRay hs').ne he.symm
  have hhi : Set.InjOn highRay ↑(Finset.Icc (2 * m + 1) j) := by
    intro s hs t ht he
    have hs1 : 1 ≤ s := by have := (Finset.mem_Icc.mp hs).1; omega
    have ht1 : 1 ≤ t := by have := (Finset.mem_Icc.mp ht).1; omega
    exact highRay_injOn hs1 ht1 he
  rw [pack, Finset.card_insert_of_notMem hn, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ lowRay_injective, Finset.card_image_iff.mpr hhi,
    Nat.card_Icc, Nat.card_Icc]

theorem packing_lower {m k j a n : ℕ} (hm : 1 ≤ m) (ha : a < 2 * m)
    (hmk : m ≤ k) (hjn : 2 * j - 1 ≤ n) (hkn : 2 * k + 1 ≤ n) :
    (k + 1 - m) + (j + 1 - (2 * m + 1)) + 1 ≤
      betweenCount n (left a) (right a) := by
  classical
  have hsub : ↑(pack m k j) ⊆
      {q : ℚ | IsFarey n q ∧ left a < q ∧ q < right a} := by
    intro q hq
    rcases Finset.mem_insert.mp hq with hq | hq
    · subst q
      exact half_mem (by omega)
    · rcases Finset.mem_union.mp hq with hq | hq
      · rcases Finset.mem_image.mp hq with ⟨s, hs, rfl⟩
        exact lowRay_mem hm ha (Finset.mem_Icc.mp hs).1 (Finset.mem_Icc.mp hs).2 hkn
      · rcases Finset.mem_image.mp hq with ⟨s, hs, rfl⟩
        exact highRay_mem hm ha (Finset.mem_Icc.mp hs).1 (Finset.mem_Icc.mp hs).2 hjn
  have hf : {q : ℚ | IsFarey n q ∧ left a < q ∧ q < right a}.Finite :=
    (farey_finite n).subset (by intro q hq; exact hq.1)
  have hh := Set.ncard_le_ncard hsub hf
  rw [Set.ncard_coe_finset, pack_card] at hh
  exact hh

theorem residue_lower {m r a : ℕ} (hm : 1 ≤ m) (hr : r ≤ 3) (ha : a < 2 * m) :
    m + 1 + 2 * ((r + 1) / 2) ≤ betweenCount (4 * m + r) (left a) (right a) := by
  have hh := packing_lower (m := m) (k := 2 * m - 1 + (r + 1) / 2)
    (j := 2 * m + (r + 1) / 2) (a := a) (n := 4 * m + r)
    hm ha (by omega) (by omega) (by omega)
  omega

/-- Reducedness eliminates the sole raw-coordinate boundary a = 2m. -/
theorem reduced_offset_bound {m r : ℕ} {x : ℚ} (hr : r ≤ 3)
    (hx : IsFarey (4 * m + r) x) (hoff : (x.den : ℤ) = 2 * x.num + 2) :
    x.num.toNat < 2 * m := by
  have hn := Rat.num_nonneg.mpr hx.1
  have hd : (x.den : ℤ) ≤ 4 * (m : ℤ) + r := by exact_mod_cast hx.2.2
  have hna : (x.num.toNat : ℤ) = x.num := Int.toNat_of_nonneg hn
  have hb : x.num ≤ 2 * (m : ℤ) := by omega
  by_contra h
  have he : x.num = 2 * (m : ℤ) := by omega
  have hde : x.den = 4 * m + 2 := by omega
  have habs : x.num.natAbs = 2 * m := by omega
  have hc : Nat.Coprime (2 * m) (4 * m + 2) := by
    simpa only [habs, hde] using x.reduced
  have hdiv : 2 ∣ Nat.gcd (2 * m) (4 * m + 2) :=
    Nat.dvd_gcd ⟨m, by omega⟩ ⟨2 * m + 1, by omega⟩
  rw [hc.gcd_eq_one] at hdiv
  omega

theorem offset_two_lower {m r : ℕ} {x : ℚ} (hm : 1 ≤ m) (hr : r ≤ 3)
    (hx : IsFarey (4 * m + r) x) (hoff : (x.den : ℤ) = 2 * x.num + 2) :
    m + 1 + 2 * ((r + 1) / 2) ≤ betweenCount (4 * m + r) x (elementary x) := by
  have hn := Rat.num_nonneg.mpr hx.1
  have ha := reduced_offset_bound hr hx hoff
  have hcast : (x.num.toNat : ℚ) = (x.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hn
  have hd : (x.den : ℚ) = 2 * (x.num.toNat : ℚ) + 2 := by
    rw [hcast]
    exact_mod_cast hoff
  have hx' : x = left x.num.toNat := by
    calc
      x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
      _ = left x.num.toNat := by
        unfold left
        rw [hcast]
        congr 1
        simpa only [hcast] using hd
  have he : elementary x = right x.num.toNat := by
    unfold elementary right
    rw [← hcast, hd]
    congr 1
    ring
  simpa only [← hx', ← he] using (residue_lower hm hr ha)

theorem bad_pair_lower {m r : ℕ} {x y : ℚ} (hm : 1 ≤ m) (hr : r ≤ 3)
    (hx : IsFarey (4 * m + r) x) (hoff : (x.den : ℤ) = 2 * x.num + 2)
    (hnum : x.num < y.num) (hden : y.den < x.den) :
    m + 1 + 2 * ((r + 1) / 2) ≤ betweenCount (4 * m + r) x y := by
  have hn := Rat.num_nonneg.mpr hx.1
  have hxd : 1 < x.den := by omega
  have hxp : (0 : ℚ) < (x.den : ℚ) - 1 := by exact_mod_cast (show (0 : ℤ) < (x.den : ℤ) - 1 by omega)
  have hyp : (0 : ℚ) < y.den := by exact_mod_cast y.pos
  have hnr : (x.num : ℚ) + 1 ≤ (y.num : ℚ) := by
    exact_mod_cast (show x.num + 1 ≤ y.num by omega)
  have hdr : (y.den : ℚ) ≤ (x.den : ℚ) - 1 := by
    exact_mod_cast (show (y.den : ℤ) ≤ (x.den : ℤ) - 1 by omega)
  have hyn : (0 : ℚ) ≤ y.num := by exact_mod_cast (show (0 : ℤ) ≤ y.num by omega)
  have he : elementary x ≤ y := by
    unfold elementary
    rw [← Rat.num_div_den y]
    apply (div_le_div_iff₀ hxp hyp).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hnr) hyp.le,
      mul_nonneg hyn (sub_nonneg.mpr hdr)]
  apply (offset_two_lower hm hr hx hoff).trans
  unfold betweenCount
  apply Set.ncard_le_ncard
  · intro q hq
    exact ⟨hq.1, hq.2.1, hq.2.2.trans_le he⟩
  · exact (farey_finite _).subset (by intro q hq; exact hq.1)

/-- Positive control: the denominator-offset-two interval at order five has at least four terms. -/
theorem order_five_control : 4 ≤ betweenCount 5 (1 / 4) (2 / 3) := by
  have h := residue_lower (m := 1) (r := 1) (a := 1)
    (by omega) (by omega) (by omega)
  norm_num [left, right] at h
  exact h

/-- The strict numerator hypothesis cannot be weakened before reducedness is used. -/
theorem boundary_ray_is_endpoint (m : ℕ) : left (2 * m) = lowRay m := by
  unfold left lowRay
  push_cast
  field_simp

/-- Raw coordinates (2,6) are not the reduced coordinates used by the theorem. -/
theorem reduced_coordinate_control :
    ((((2 : ℚ) / 6).den : ℤ) - 2 * ((2 : ℚ) / 6).num) = 1 := by
  have he : (2 : ℚ) / 6 = (1 : ℚ) / 3 := by norm_num
  rw [he]
  have hn : ((1 : ℚ) / 3).num = 1 := by
    exact (Rat.num_div_eq_of_coprime (a := 1) (b := 3) (by norm_num) (by decide))
  have hd : (((1 : ℚ) / 3).den : ℤ) = 3 := by
    exact (Rat.den_div_eq_of_coprime (a := 1) (b := 3) (by norm_num) (by decide))
  rw [hn, hd]
  norm_num

end WXZOffsetTwo

#print axioms WXZOffsetTwo.lowRay_injective
#print axioms WXZOffsetTwo.highRay_injOn
#print axioms WXZOffsetTwo.pack_card
#print axioms WXZOffsetTwo.packing_lower
#print axioms WXZOffsetTwo.residue_lower
#print axioms WXZOffsetTwo.reduced_offset_bound
#print axioms WXZOffsetTwo.offset_two_lower
#print axioms WXZOffsetTwo.bad_pair_lower
#print axioms WXZOffsetTwo.order_five_control
#print axioms WXZOffsetTwo.boundary_ray_is_endpoint
#print axioms WXZOffsetTwo.reduced_coordinate_control
