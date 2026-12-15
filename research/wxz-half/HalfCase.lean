import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic
set_option warningAsError true
/-
Wang–Xie–Zhao, arXiv:2608.15681v1, Section 4, final exceptional case.
https://arxiv.org/html/2608.15681v1#S4
Definition bodies agree with FC #1005; this standalone file does not import
Solution.Port. The lower bound covers every m ≥ 1 and every right endpoint
with larger reduced numerator and smaller reduced denominator. It is not
the full exact-value theorem. Other half-crossing cases, non-half estimates,
and the finite certification of the effective range remain separate.
-/
namespace WXZHalf

def IsFarey (n : ℕ) (q : ℚ) : Prop := 0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ n
noncomputable def betweenCount (n : ℕ) (x y : ℚ) : ℕ :=
  {q : ℚ | IsFarey n q ∧ x < q ∧ q < y}.ncard

def left (m : ℕ) : ℚ := (2*(m:ℚ)+1)/(4*(m:ℚ)+3)
def cap (m : ℕ) : ℚ := (2*(m:ℚ)+1)/(4*(m:ℚ))
def ray (s : ℕ) : ℚ := (s:ℚ)/(2*(s:ℚ)-1)

private theorem den_le (a b : ℕ) (hb : 0 < b) : ((a:ℚ)/(b:ℚ)).den ≤ b := by
  have h := Rat.den_dvd (a:ℤ) (b:ℤ)
  have h' : (((a:ℚ)/(b:ℚ)).den:ℤ) ∣ (b:ℤ) := by
    simpa [Rat.divInt_eq_div] using h
  exact Nat.le_of_dvd hb (Int.ofNat_dvd.mp h')

private theorem left_num_den (m : ℕ) : (left m).num = (2*(m:ℤ)+1) ∧ (left m).den = 4*m+3 := by
  have hc : Nat.Coprime (2*m+1) (4*m+3) := by
    unfold Nat.Coprime
    have h := Nat.gcd_dvd_left (2*m+1) (4*m+3)
    have h' := Nat.gcd_dvd_right (2*m+1) (4*m+3)
    have hd := Nat.dvd_sub h' (Nat.dvd_mul_left_of_dvd h 2)
    have he : 4*m+3-2*(2*m+1)=1 := by omega
    rw [he] at hd
    exact Nat.dvd_one.mp hd
  have hb : 0 < (4*m+3:ℕ) := by omega
  have h0 : (0:ℤ) < ((4*m+3:ℕ):ℤ) := by exact_mod_cast hb
  have hn := Rat.num_div_eq_of_coprime (a := ((2*m+1:ℕ):ℤ)) (b := ((4*m+3:ℕ):ℤ)) h0 (by simpa only [Int.natAbs_natCast] using hc)
  have hd := Rat.den_div_eq_of_coprime (a := ((2*m+1:ℕ):ℤ)) (b := ((4*m+3:ℕ):ℤ)) h0 (by simpa only [Int.natAbs_natCast] using hc)
  constructor
  · simpa [left] using hn
  · have he : ((left m).den : ℤ) = ((4*m+3:ℕ):ℤ) := by simpa [left] using hd
    exact_mod_cast he

private theorem right_gt_cap (m : ℕ) (hm : 1 ≤ m) (y : ℚ)
    (hy : IsFarey (4*m+3) y) (hnum : (left m).num < y.num)
    (hden : y.den < (left m).den) : cap m < y := by
  obtain ⟨hlNum,hlDen⟩ := left_num_den m
  rw [hlNum] at hnum
  rw [hlDen] at hden
  have hnum0 : 0 ≤ y.num := Rat.num_nonneg.mpr hy.1
  have hne : ¬ (y.num = 2*(m:ℤ)+2 ∧ y.den = 4*m+2) := by
    rintro ⟨hn,hd⟩
    have hc := y.reduced
    rw [hn,hd] at hc
    have hcast : (2*(m:ℤ)+2).natAbs = 2*m+2 := by omega
    rw [hcast] at hc
    have hdiv : 2 ∣ Nat.gcd (2*m+2) (4*m+2) := Nat.dvd_gcd ⟨m+1,by omega⟩ ⟨2*m+1,by omega⟩
    rw [hc] at hdiv
    omega
  have hN : (2*(m:ℤ)+2 ≤ y.num) := by omega
  have hD : y.den ≤ 4*m+2 := by omega
  have hcases : 2*(m:ℤ)+3 ≤ y.num ∨ y.den ≤ 4*m+1 := by omega
  have hyPos : (0:ℚ)<y.den := by exact_mod_cast y.pos
  have hmPos : (0:ℚ)<(m:ℚ) := by exact_mod_cast (show 0<m by omega)
  have hNr : (2*(m:ℚ)+2)≤(y.num:ℚ) := by exact_mod_cast hN
  have hDr : (y.den:ℚ)≤4*(m:ℚ)+2 := by exact_mod_cast hD
  unfold cap
  rw [← Rat.num_div_den y]
  apply (div_lt_div_iff₀ (by positivity) hyPos).mpr
  have hm1 : (1:ℚ)≤m := by exact_mod_cast hm
  rcases hcases with hn|hd
  · have hr : (2*(m:ℚ)+3)≤(y.num:ℚ) := by exact_mod_cast hn
    nlinarith [mul_nonneg (show 0≤2*(m:ℚ)+1 by positivity) (sub_nonneg.mpr hDr), mul_nonneg hmPos.le (sub_nonneg.mpr hr)]
  · have hr : (y.den:ℚ)≤4*(m:ℚ)+1 := by exact_mod_cast hd
    nlinarith [mul_nonneg (show 0≤2*(m:ℚ)+1 by positivity) (sub_nonneg.mpr hr), mul_nonneg hmPos.le (sub_nonneg.mpr hNr)]

private theorem farey_finite (n : ℕ) : {q : ℚ | IsFarey n q}.Finite := by
  have hs : {q : ℚ | IsFarey n q} ⊆ ↑((Finset.range (n+1) ×ˢ Finset.Icc 1 n).image (fun z => (z.1:ℚ)/(z.2:ℚ))) := by
    intro q h
    change IsFarey n q at h
    have hn := Rat.num_nonneg.mpr h.1
    have hle := h.2.1
    rw [← Rat.num_div_den q] at hle
    have hp : (0:ℚ)<q.den := by exact_mod_cast q.pos
    have hq : (q.num:ℚ)≤q.den := by simpa using (div_le_iff₀ hp).mp hle
    have hq' : q.num≤(q.den:ℤ) := by exact_mod_cast hq
    have hdn := h.2.2
    apply Finset.mem_image.mpr
    refine ⟨(q.num.toNat,q.den),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_Icc.mpr ⟨q.pos,h.2.2⟩⟩,?_⟩
    change (q.num.toNat:ℚ)/(q.den:ℚ)=q
    have hcast : (q.num.toNat:ℚ)=(q.num:ℚ) := by exact_mod_cast Int.toNat_of_nonneg hn
    rw [hcast,Rat.num_div_den]
  exact (Finset.finite_toSet _).subset hs

private theorem ray_props (m s : ℕ) (hm : 1≤m) (hs : m+1≤s) (hs' : s≤2*m+2) :
    IsFarey (4*m+3) (ray s) ∧ left m < ray s ∧ (1/2:ℚ)<ray s ∧ ray s < cap m := by
  have hmr : (1:ℚ)≤m := by exact_mod_cast hm
  have hsr : (m:ℚ)+1≤s := by exact_mod_cast hs
  have hsr' : (s:ℚ)≤2*(m:ℚ)+2 := by exact_mod_cast hs'
  have hp : (0:ℚ)<2*(s:ℚ)-1 := by linarith
  have hn : 0<2*s-1 := by omega
  have hc : ((2*s-1:ℕ):ℚ)=2*(s:ℚ)-1 := by rw [Nat.cast_sub (by omega : 1≤2*s)]; push_cast; ring
  have hden : (ray s).den≤2*s-1 := by unfold ray; rw [← hc]; exact den_le s _ hn
  refine ⟨⟨?_,?_,by omega⟩,?_,?_,?_⟩
  · unfold ray; positivity
  · unfold ray; apply (div_le_one₀ hp).mpr; linarith
  · unfold left ray; apply (div_lt_div_iff₀ (by positivity) hp).mpr; nlinarith
  · unfold ray; apply (lt_div_iff₀ hp).mpr; linarith
  · unfold ray cap; apply (div_lt_div_iff₀ hp (by positivity)).mpr; nlinarith

theorem exceptional_half_lower (m : ℕ) (hm : 1≤m) (y : ℚ)
    (hy : IsFarey (4*m+3) y) (hnum : (left m).num < y.num)
    (hden : y.den < (left m).den) : m+4 ≤ betweenCount (4*m+3) (left m) y := by
  classical
  have hcap := right_gt_cap m hm y hy hnum hden
  have hmR : (1:ℚ)≤m := by exact_mod_cast hm
  have hhalf : left m < (1/2:ℚ) := by
    unfold left
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have hhalfCap : (1/2:ℚ)<cap m := by
    unfold cap
    apply (lt_div_iff₀ (by positivity)).mpr
    linarith
  have hhalfF : IsFarey (4*m+3) (1/2) := by
    refine ⟨by norm_num,by norm_num,?_⟩
    have he : (1/2:ℚ).den ≤ 2 := by simp
    omega
  have hcapF : IsFarey (4*m+3) (cap m) := by
    have hd : (cap m).den≤4*m := by
      unfold cap
      have hh := den_le (2*m+1) (4*m) (by omega)
      push_cast at hh
      exact hh
    refine ⟨?_,?_,by omega⟩
    · unfold cap; positivity
    · unfold cap; apply (div_le_one₀ (by positivity)).mpr; linarith
  let S := (Finset.Icc (m+1) (2*m+2)).image ray
  have hS (q : ℚ) (hq : q∈S) : IsFarey (4*m+3) q ∧ left m<q ∧ (1/2:ℚ)<q ∧ q<cap m := by
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hs,hs'⟩ := Finset.mem_Icc.mp hs
    exact ray_props m s hm hs hs'
  have hcard : S.card=m+2 := by
    unfold S
    rw [Finset.card_image_of_injOn]
    · rw [Nat.card_Icc]; omega
    · intro a ha b hb he
      have ha' := (Finset.mem_Icc.mp ha).1
      have hb' := (Finset.mem_Icc.mp hb).1
      have haR : (m:ℚ)+1≤a := by exact_mod_cast ha'
      have hbR : (m:ℚ)+1≤b := by exact_mod_cast hb'
      unfold ray at he
      have hcross := (div_eq_div_iff (by linarith : 2*(a:ℚ)-1≠0) (by linarith : 2*(b:ℚ)-1≠0)).mp he
      have hab : (a:ℚ)=(b:ℚ) := by nlinarith
      exact_mod_cast hab
  have hcapNot : cap m∉S := fun h => (lt_irrefl _ (hS _ h).2.2.2)
  have hhalfNot : (1/2:ℚ)∉insert (cap m) S := by
    intro h
    rcases Finset.mem_insert.mp h with h|h
    · exact (ne_of_lt hhalfCap) h
    · exact lt_irrefl _ (hS _ h).2.2.1
  let T := insert (1/2:ℚ) (insert (cap m) S)
  have hTcard : T.card=m+4 := by
    unfold T
    rw [Finset.card_insert_of_notMem hhalfNot,Finset.card_insert_of_notMem hcapNot,hcard]
  have hsub : (T:Set ℚ) ⊆ {q : ℚ | IsFarey (4*m+3) q ∧ left m<q ∧ q<y} := by
    intro q hq
    change q∈T at hq
    rcases Finset.mem_insert.mp hq with rfl|hq
    · exact ⟨hhalfF,hhalf,hhalfCap.trans hcap⟩
    rcases Finset.mem_insert.mp hq with rfl|hq
    · exact ⟨hcapF,hhalf.trans hhalfCap,hcap⟩
    have hh := hS q hq
    exact ⟨hh.1,hh.2.1,hh.2.2.2.trans hcap⟩
  have hfinite : {q : ℚ | IsFarey (4*m+3) q ∧ left m<q ∧ q<y}.Finite :=
    (farey_finite _).subset (fun _ h => h.1)
  have h := Set.ncard_le_ncard hsub hfinite
  rw [Set.ncard_coe_finset,hTcard] at h
  exact h

end WXZHalf
#print axioms WXZHalf.exceptional_half_lower
#print axioms WXZHalf.right_gt_cap
#print axioms WXZHalf.ray_props
