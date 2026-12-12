import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Set.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos1005Exact

open Finset

def IsFarey (n : ℕ) (q : ℚ) : Prop :=
  0≤q ∧ q≤1 ∧ q.den≤n

noncomputable def betweenCount (n : ℕ) (x y : ℚ) : ℕ :=
  {q : ℚ | IsFarey n q ∧ x<q ∧ q<y}.ncard

noncomputable def f (n : ℕ) : ℕ :=
  sInf {k | ∃ x y : ℚ, IsFarey n x ∧ IsFarey n y ∧ x<y ∧
    (x.num-y.num)*((x.den:ℤ)-y.den)<0 ∧ betweenCount n x y=k}

def U (n : ℕ) : ℕ :=
  n/4 + (if n%4=0 then 1 else if n%4=3 then 4 else 2)

def formula (n : ℕ) : ℕ :=
  U n - (if n=15 ∨ n=27 then 2
    else if n∈([7,9,11,15,19,23,25,27,31,35,39,49,51,63,91]:List ℕ)
    then 1 else 0)

def frac (a b : ℕ) : ℚ := (a:ℚ)/b

theorem frac_fields {a b : ℕ} (hb : 0<b) (hc : Nat.Coprime a b) :
    (frac a b).num=(a:ℤ) ∧ (frac a b).den=b := by
  have hbi : (0:ℤ)<(b:ℤ) := by exact_mod_cast hb
  have hci : (a:ℤ).natAbs.Coprime (b:ℤ).natAbs := by simpa using hc
  have hn := Rat.num_div_eq_of_coprime hbi hci
  have hd := Rat.den_div_eq_of_coprime hbi hci
  constructor
  · simpa [frac] using hn
  · exact_mod_cast (show ((frac a b).den:ℤ)=(b:ℤ) by simpa [frac] using hd)

theorem frac_farey {a b n : ℕ} (hb : 0<b) (hab : a≤b) (hbn : b≤n)
    (hc : Nat.Coprime a b) : IsFarey n (frac a b) := by
  obtain ⟨hn,hd⟩ := frac_fields hb hc
  refine ⟨?_,?_,by omega⟩
  · rw [← Rat.num_nonneg,hn]
    exact_mod_cast Nat.zero_le a
  · rw [Rat.le_iff,hn,hd,Rat.den_one,Rat.num_one]
    simpa using (show (a:ℤ)≤(b:ℤ) by exact_mod_cast hab)

theorem farey_pair {n : ℕ} {q : ℚ} (hq : IsFarey n q) :
    ∃ a b : ℕ, 0<b ∧ a≤b ∧ b≤n ∧ Nat.Coprime a b ∧
      q.num=(a:ℤ) ∧ q.den=b ∧ q=frac a b := by
  have hnum : 0≤q.num := Rat.num_nonneg.mpr hq.1
  have hn : q.num=(q.num.toNat:ℤ) := (Int.toNat_of_nonneg hnum).symm
  have hle := (Rat.le_iff q 1).mp hq.2.1
  rw [Rat.den_one,Rat.num_one,hn] at hle
  have hab : q.num.toNat≤q.den := by simpa using hle
  have hc : Nat.Coprime q.num.toNat q.den := by
    have hh := q.reduced
    rw [hn] at hh
    exact hh
  refine ⟨q.num.toNat,q.den,q.den_pos,hab,hq.2.2,hc,hn,rfl,?_⟩
  have hf := q.num_div_den
  have hcast : (q.num:ℚ)=(q.num.toNat:ℚ) := by exact_mod_cast hn
  rw [hcast] at hf
  exact hf.symm

theorem coprime_linear_one {a b : ℕ}
    (h : b=2*a+1 ∨ 2*a=b+1) : Nat.Coprime a b := by
  let g := Nat.gcd a b
  have h1 : g∣a := Nat.gcd_dvd_left _ _
  have h2 : g∣b := Nat.gcd_dvd_right _ _
  have h3 : g∣2*a := Nat.dvd_trans h1 (Nat.dvd_mul_left _ _)
  have h4 : g∣1 := by
    rcases h with h|h
    · have hh := Nat.dvd_sub h2 h3
      rwa [show b-2*a=1 by omega] at hh
    · have hh := Nat.dvd_sub h3 h2
      rwa [show 2*a-b=1 by omega] at hh
  exact Nat.dvd_one.mp h4

theorem coprime_linear_two {a b : ℕ} (ha : a%2=1)
    (h : b=2*a+2 ∨ 2*a=b+2) : Nat.Coprime a b := by
  let g := Nat.gcd a b
  have h1 : g∣a := Nat.gcd_dvd_left _ _
  have h2 : g∣b := Nat.gcd_dvd_right _ _
  have h3 : g∣2*a := Nat.dvd_trans h1 (Nat.dvd_mul_left _ _)
  have h4 : g∣2 := by
    rcases h with h|h
    · have hh := Nat.dvd_sub h2 h3
      rwa [show b-2*a=2 by omega] at hh
    · have hh := Nat.dvd_sub h3 h2
      rwa [show 2*a-b=2 by omega] at hh
  have hp : 0<g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hle := Nat.le_of_dvd (by decide : 0<2) h4
  by_cases hg : g=1
  · exact hg
  · have hg2 : g=2 := by omega
    rw [hg2] at h1
    have := Nat.mod_eq_zero_of_dvd h1
    omega

theorem reduced_half {u v : ℕ} (_hv : 0<v) (hc : Nat.Coprime u v)
    (he : v=2*u) : u=1 ∧ v=2 := by
  have hg : u∣v := by rw [he]; exact Nat.dvd_mul_left _ _
  have hh : u∣Nat.gcd u v := Nat.dvd_gcd (Nat.dvd_refl _) hg
  rw [hc.gcd_eq_one] at hh
  have := Nat.dvd_one.mp hh
  omega

/-- Integer classification inside the explicit 4m witness interval. -/
theorem interval4m_pairs {m u v : ℕ} (hm : 0<m) (hv : 0<v)
    (hvn : v≤4*m) (hc : Nat.Coprime u v)
    (hl : (2*m-1)*v<u*(4*m)) (hr : u*(4*m-1)<2*m*v) :
    (u=1 ∧ v=2) ∨ (m≤u ∧ u≤2*m-1 ∧ v=2*u+1) := by
  have hml : 1≤2*m := by omega
  have hml' : 1≤4*m := by omega

  by_cases h : v=2*u
  · exact Or.inl (reduced_half hv hc h)
  by_cases hlow : 2*u<v
  · right
    have hl' : 2*m*v<u*(4*m)+v := by
      have hle := Nat.mul_le_mul_right v hml
      rw [Nat.one_mul] at hle
      rw [Nat.mul_sub_right_distrib,Nat.one_mul] at hl
      omega
    have he : (2*m)*(2*u)=u*(4*m) := by ring
    have hgap : 2*m*(v-2*u)<v := by
      rw [Nat.mul_sub_left_distrib,he]
      omega
    have hv1 : v-2*u=1 := by
      by_contra hn
      have hmul := Nat.mul_le_mul_left (2*m) (show 2≤v-2*u by omega)
      have he : 2*m*2=4*m := by ring
      rw [he] at hmul
      omega
    rw [hv1,Nat.mul_one] at hgap
    omega
  · exfalso
    have hh := Nat.mul_lt_mul_of_pos_left hr (by decide : 0<2)
    have he1 : (4*m-1)*(2*u)=2*(u*(4*m-1)) := by ac_rfl
    have he2 : 2*(2*m*v)=4*m*v := by ring
    have he3 : (4*m-1)*v+v=4*m*v := by
      calc
        (4*m-1)*v+v = ((4*m-1)+1)*v := by rw [Nat.add_mul,Nat.one_mul]
        _ = 4*m*v := by rw [show 4*m-1+1=4*m by omega]
    rw [←he1,he2] at hh
    have hgap : (4*m-1)*(2*u-v)<v := by
      rw [Nat.mul_sub_left_distrib]
      omega
    have h1 : 1≤2*u-v := by omega
    have hlower := Nat.mul_le_mul_left (4*m-1) h1
    rw [Nat.mul_one] at hlower
    have hv4 : v=4*m := by omega
    have h2 : 2*u-v=1 := by
      by_contra hh
      have hmul := Nat.mul_le_mul_left (4*m-1) (show 2≤2*u-v by omega)
      have he : (4*m-1)*2=2*(4*m-1) := Nat.mul_comm _ _
      rw [he] at hmul
      omega
    omega

theorem between_4m_le (m : ℕ) (hm : 0<m) :
    betweenCount (4*m) (frac (2*m-1) (4*m)) (frac (2*m) (4*m-1))≤m+1 := by
  have hL := frac_fields (a:=2*m-1) (b:=4*m) (by omega)
    (coprime_linear_two (by omega) (Or.inl (by omega)))
  have hR := frac_fields (a:=2*m) (b:=4*m-1) (by omega)
    (coprime_linear_one (Or.inr (by omega)))
  let C := ((Icc m (2*m-1)).image (fun u => frac u (2*u+1))) ∪ {frac 1 2}
  have hsub : {q : ℚ | IsFarey (4*m) q ∧ frac (2*m-1) (4*m)<q ∧
      q<frac (2*m) (4*m-1)} ⊆ (C:Set ℚ) := by
    intro q hq
    obtain ⟨u,v,hv,hu,hvn,hc,hnum,hden,heq⟩ := farey_pair hq.1
    have hlow := (Rat.lt_iff _ _).mp hq.2.1
    have hhigh := (Rat.lt_iff _ _).mp hq.2.2
    rw [hL.1,hL.2,hnum,hden] at hlow
    rw [hR.1,hR.2,hnum,hden] at hhigh
    have hl : (2*m-1)*v<u*(4*m) := by exact_mod_cast hlow
    have hr : u*(4*m-1)<2*m*v := by exact_mod_cast hhigh
    change q∈C
    rcases interval4m_pairs hm hv hvn hc hl hr with ⟨h1,h2⟩|⟨h1,h2,h3⟩
    · rw [heq,h1,h2]
      exact mem_union.mpr (Or.inr (mem_singleton_self _))
    · apply mem_union.mpr
      left
      exact mem_image.mpr ⟨u,mem_Icc.mpr ⟨h1,h2⟩,by rw [heq,h3]⟩
  have hcard := Set.ncard_le_ncard hsub
  rw [Set.ncard_coe_finset] at hcard
  have h1 := Finset.card_union_le ((Icc m (2*m-1)).image (fun u => frac u (2*u+1))) {frac 1 2}
  have h2 := Finset.card_image_le (s:=Icc m (2*m-1)) (f:=fun u => frac u (2*u+1))
  rw [Nat.card_Icc] at h2
  have h3 : C.card≤m+1 := by simp [C] at *; omega
  exact hcard.trans h3

theorem f_4m_upper (m : ℕ) (hm : 0<m) : f (4*m)≤m+1 := by
  let x := frac (2*m-1) (4*m)
  let y := frac (2*m) (4*m-1)
  have hx := frac_farey (a:=2*m-1) (b:=4*m) (n:=4*m) (by omega)
    (by omega) (by omega) (coprime_linear_two (by omega) (Or.inl (by omega)))
  have hy := frac_farey (a:=2*m) (b:=4*m-1) (n:=4*m) (by omega)
    (by omega) (by omega) (coprime_linear_one (Or.inr (by omega)))
  have hL := frac_fields (a:=2*m-1) (b:=4*m) (by omega)
    (coprime_linear_two (by omega) (Or.inl (by omega)))
  have hR := frac_fields (a:=2*m) (b:=4*m-1) (by omega)
    (coprime_linear_one (Or.inr (by omega)))
  have hxy : x<y := by
    rw [Rat.lt_iff]
    change (frac (2*m-1) (4*m)).num * ↑(frac (2*m) (4*m-1)).den <
      (frac (2*m) (4*m-1)).num * ↑(frac (2*m-1) (4*m)).den
    rw [hL.1,hL.2,hR.1,hR.2]
    have h1 : ((2*m-1:ℕ):ℤ)=2*(m:ℤ)-1 := by omega
    have h2 : ((4*m-1:ℕ):ℤ)=4*(m:ℤ)-1 := by omega
    rw [h1,h2]
    push_cast
    nlinarith
  have hb : (x.num-y.num)*((x.den:ℤ)-y.den)<0 := by
    change ((frac (2*m-1) (4*m)).num-(frac (2*m) (4*m-1)).num)*
      (((frac (2*m-1) (4*m)).den:ℤ)-(frac (2*m) (4*m-1)).den)<0
    rw [hL.1,hL.2,hR.1,hR.2]
    apply mul_neg_of_neg_of_pos <;> omega
  have hset : betweenCount (4*m) x y ∈
    {k | ∃ x y : ℚ, IsFarey (4*m) x ∧ IsFarey (4*m) y ∧ x<y ∧
      (x.num-y.num)*((x.den:ℤ)-y.den)<0 ∧ betweenCount (4*m) x y=k} :=
    ⟨x,y,hx,hy,hxy,hb,rfl⟩
  exact (csInf_le ⟨0,by intro k hk; omega⟩ hset).trans (between_4m_le m hm)

#print axioms frac_fields
#print axioms farey_pair
#print axioms coprime_linear_one
#print axioms coprime_linear_two
#print axioms reduced_half
#print axioms interval4m_pairs
#print axioms between_4m_le
#print axioms f_4m_upper

end Erdos1005Exact
