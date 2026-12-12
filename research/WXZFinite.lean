import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

namespace Erdos1005

def IsFarey (n : ℕ) (q : ℚ) : Prop :=
  0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ n

instance (n : ℕ) (q : ℚ) : Decidable (IsFarey n q) := by
  unfold IsFarey
  infer_instance

noncomputable def betweenCount (n : ℕ) (x y : ℚ) : ℕ :=
  {q : ℚ | IsFarey n q ∧ x < q ∧ q < y}.ncard

noncomputable def f (n : ℕ) : ℕ :=
  sInf {k | ∃ x y : ℚ, IsFarey n x ∧ IsFarey n y ∧ x < y ∧
    (x.num-y.num)*((x.den:ℤ)-y.den)<0 ∧ betweenCount n x y=k}

def exceptional : Finset ℕ :=
  {7,9,11,15,19,23,25,27,31,35,39,49,51,63,91}

def U (n : ℕ) : ℕ :=
  n/4 + (if n%4=0 then 1 else if n%4=3 then 4 else 2)

def wxz (n : ℕ) : ℕ :=
  U n - (if n=15 ∨ n=27 then 2 else if n∈exceptional then 1 else 0)

def FareyFinset (n : ℕ) : Finset ℚ :=
  (((Finset.Icc (-(n:ℤ)) (n:ℤ)) ×ˢ (Finset.Icc 1 n)).image
    (fun p : ℤ×ℕ => (p.1:ℚ)/p.2)).filter (IsFarey n)

theorem mem_fareyFinset (n : ℕ) (q : ℚ) :
    q∈FareyFinset n ↔ IsFarey n q := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    have hnum : q.num ≤ (q.den:ℤ) := by
      simpa [Rat.le_iff] using h.2.1
    have hpos : 0≤q.num := Rat.num_nonneg.mpr h.1
    have hden : (q.den:ℤ)≤n := by exact_mod_cast h.2.2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨(q.num,q.den),?_,q.num_div_den⟩,h⟩
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
      Finset.mem_Icc.mpr ⟨q.pos,h.2.2⟩⟩

def finiteCount (n : ℕ) (x y : ℚ) : ℕ :=
  ((FareyFinset n).filter (fun q=>x<q ∧ q<y)).card

theorem finiteCount_eq (n : ℕ) (x y : ℚ) :
    finiteCount n x y = betweenCount n x y := by
  unfold finiteCount betweenCount
  rw [← Set.ncard_coe_finset]
  congr 1
  ext q
  simp only [Finset.mem_coe,Finset.mem_filter,mem_fareyFinset,Set.mem_ofPred_eq]

def values (n : ℕ) : Finset ℕ :=
  (((FareyFinset n) ×ˢ (FareyFinset n)).filter (fun p =>
      p.1<p.2 ∧ (p.1.num-p.2.num)*((p.1.den:ℤ)-p.2.den)<0)).image
    (fun p => finiteCount n p.1 p.2)

theorem mem_values (n k : ℕ) :
    k∈values n ↔ ∃ x y : ℚ, IsFarey n x ∧ IsFarey n y ∧ x<y ∧
      (x.num-y.num)*((x.den:ℤ)-y.den)<0 ∧ betweenCount n x y=k := by
  unfold values
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hp,he⟩ := Finset.mem_image.mp h
    obtain ⟨hxy,hbad⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    exact ⟨x,y,(mem_fareyFinset _ _).mp hx,(mem_fareyFinset _ _).mp hy,
      hbad.1,hbad.2,(finiteCount_eq _ _ _).symm.trans he⟩
  · rintro ⟨x,y,hx,hy,hxy,hbad,hc⟩
    exact Finset.mem_image.mpr ⟨(x,y),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(mem_fareyFinset _ _).mpr hx,(mem_fareyFinset _ _).mpr hy⟩,hxy,hbad⟩,
      (finiteCount_eq _ _ _).trans hc⟩

theorem f_eq_sInf_values (n : ℕ) : f n=sInf (values n : Set ℕ) := by
  unfold f
  congr 1
  ext k
  exact (mem_values n k).symm

theorem f_of_certificate (n k : ℕ) (hk : k∈values n)
    (hl : ∀ j∈values n,k≤j) : f n=k := by
  rw [f_eq_sInf_values]
  apply le_antisymm
  · exact csInf_le (OrderBot.bddBelow _) hk
  · exact le_csInf ⟨k,hk⟩ (fun j hj=>hl j hj)

theorem wxz_exact_of_certificates
    (h : ∀ n : ℕ, 4 ≤ n →
      wxz n ∈ values n ∧ ∀ j ∈ values n, wxz n ≤ j) :
    ∀ n : ℕ, 4 ≤ n → f n = wxz n := by
  intro n hn
  exact f_of_certificate n (wxz n) (h n hn).1 (h n hn).2

/-
BLOCKED: the all-n certificate is not proved.
Exact remaining lemma:
  ∀ n : ℕ, 4 ≤ n →
    wxz n ∈ values n ∧ ∀ j ∈ values n, wxz n ≤ j
The target follows by f_of_certificate. The finite enumeration uses
the exact reduced rational Farey definition, not an approximate model.
Reference for the claimed formula: Wang–Xie–Zhao, arXiv:2608.15681,
Theorem 1.3. No analytic lower bound or full finite cutoff certificate
from that paper is imported or assumed.
-/

#print axioms mem_fareyFinset
#print axioms finiteCount_eq
#print axioms mem_values
#print axioms f_of_certificate
#print axioms wxz_exact_of_certificates
end Erdos1005


namespace Erdos1005

def reducedFrac (a b : ℕ) (hb : 0 < b) (hc : Nat.Coprime a b) : ℚ :=
  Rat.mk' (a : ℤ) b (by omega) (by simpa using hc)

@[simp] theorem reducedFrac_num (a b : ℕ) (hb : 0 < b) (hc : Nat.Coprime a b) :
    (reducedFrac a b hb hc).num = a := rfl

@[simp] theorem reducedFrac_den (a b : ℕ) (hb : 0 < b) (hc : Nat.Coprime a b) :
    (reducedFrac a b hb hc).den = b := rfl

theorem coprime_double_plus (a : ℕ) : Nat.Coprime a (2*a+1) := by
  apply Nat.dvd_one.mp
  have h := Nat.dvd_sub (Nat.gcd_dvd_right a (2*a+1))
    (Nat.dvd_trans (Nat.gcd_dvd_left a (2*a+1)) (Nat.dvd_mul_left a 2))
  simpa only [Nat.add_sub_cancel_left] using h

theorem coprime_double_minus {a : ℕ} (ha : 0<a) : Nat.Coprime a (2*a-1) := by
  apply Nat.dvd_one.mp
  have h := Nat.dvd_sub
    (Nat.dvd_trans (Nat.gcd_dvd_left a (2*a-1)) (Nat.dvd_mul_left a 2))
    (Nat.gcd_dvd_right a (2*a-1))
  rwa [show 2*a-(2*a-1)=1 by omega] at h

theorem coprime_odd_double {a : ℕ} (ha : a%2=1) :
    Nat.Coprime a (2*a+2) := by
  have h := Nat.dvd_sub (Nat.gcd_dvd_right a (2*a+2))
    (Nat.dvd_trans (Nat.gcd_dvd_left a (2*a+2)) (Nat.dvd_mul_left a 2))
  have h2 : a.gcd (2*a+2) ∣ 2 := by simpa using h
  have hg : a.gcd (2*a+2) ≤ 2 := Nat.le_of_dvd (by decide) h2
  have hpos : 0 < a.gcd (2*a+2) := Nat.gcd_pos_of_pos_right _ (by omega)
  have hcases : a.gcd (2*a+2) = 1 ∨ a.gcd (2*a+2) = 2 := by omega
  rcases hcases with h1 | h2
  · exact h1
  · have hd := Nat.gcd_dvd_left a (2*a+2)
    rw [h2] at hd
    omega

theorem coprime_odd_double_sub {a : ℕ} (ha : a%2=1) :
    Nat.Coprime a (2*a-2) := by
  have h := Nat.dvd_sub
    (Nat.dvd_trans (Nat.gcd_dvd_left a (2*a-2)) (Nat.dvd_mul_left a 2))
    (Nat.gcd_dvd_right a (2*a-2))
  have h2 : a.gcd (2*a-2) ∣ 2 := by rwa [show 2*a-(2*a-2)=2 by omega] at h
  have hg : a.gcd (2*a-2) ≤ 2 := Nat.le_of_dvd (by decide) h2
  have hpos : 0 < a.gcd (2*a-2) := Nat.gcd_pos_of_pos_left _ (by omega)
  have hcases : a.gcd (2*a-2) = 1 ∨ a.gcd (2*a-2) = 2 := by omega
  rcases hcases with h1 | h2
  · exact h1
  · have hd := Nat.gcd_dvd_left a (2*a-2)
    rw [h2] at hd
    omega

def halfL (m : ℕ) (hm : 1≤m) : ℚ :=
  reducedFrac (2*m-1) (4*m) (by omega)
    (by convert coprime_odd_double (a:=2*m-1) (by omega) using 1; omega)
def halfR (m : ℕ) (hm : 1≤m) : ℚ :=
  reducedFrac (2*m) (4*m-1) (by omega)
    (by convert coprime_double_minus (a:=2*m) (by omega) using 1; omega)
def oddL (m : ℕ) (hm : 1≤m) : ℚ :=
  reducedFrac (2*m) (4*m+1) (by omega)
    (by convert coprime_double_plus (2*m) using 1; omega)
def oddR (m : ℕ) (hm : 1≤m) : ℚ :=
  reducedFrac (2*m+1) (4*m) (by omega)
    (by convert coprime_odd_double_sub (a:=2*m+1) (by omega) using 1; omega)

theorem nonnegative_num {q : ℚ} (hq : 0≤q) :
    (q.num.natAbs : ℤ) = q.num :=
  Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)

theorem reduced_half_den {q : ℚ} (hq : 0≤q) (he : (q.den:ℤ)=2*q.num) :
    q.den=2 := by
  have hn := nonnegative_num hq
  have hd : q.den=2*q.num.natAbs := by omega
  have hdiv : q.num.natAbs ∣ q.den := by
    rw [hd]
    exact Nat.dvd_mul_left _ _
  have hg := Nat.dvd_gcd (Nat.dvd_refl q.num.natAbs) hdiv
  rw [q.reduced.gcd_eq_one] at hg
  have h := Nat.dvd_one.mp hg
  omega

theorem no_even_pair {q : ℚ} (ha : q.num.natAbs%2=0) (hb : q.den%2=0) :
    False := by
  have hg := Nat.dvd_gcd (show 2 ∣ q.num.natAbs by omega) (show 2 ∣ q.den by omega)
  rw [q.reduced.gcd_eq_one] at hg
  omega

theorem exact_coords {q p : ℚ} (hn : q.num=p.num) (hd : q.den=p.den) : q=p := by
  rw [← Rat.num_div_den q, ← Rat.num_div_den p, hn,hd]

/-- Every intervening fraction at order 4m is either 1/2 or
has odd denominator in [2m+1,4m-1] and denominator minus twice
numerator equal to one. -/
theorem half_even_class {m : ℕ} (hm : 1≤m) {q : ℚ}
    (hf : IsFarey (4*m) q) (hl : halfL m hm < q) (hr : q < halfR m hm) :
    ((q.den:ℤ)=2*q.num ∧ q.den=2) ∨
      ((q.den:ℤ)=2*q.num+1 ∧ 2*m+1≤q.den ∧ q.den≤4*m-1 ∧ q.den%2=1) := by
  have hden := q.den_pos
  have hd : (q.den:ℤ) ≤ 4*(m:ℤ) := by exact_mod_cast hf.2.2
  have hmZ : (1:ℤ)≤m := by exact_mod_cast hm
  rw [Rat.lt_iff] at hl hr
  simp only [halfL,halfR,reducedFrac_num,reducedFrac_den,Nat.cast_sub (show 1≤2*m by omega),
    Nat.cast_sub (show 1≤4*m by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at hl hr
  let h : ℤ := (q.den:ℤ)-2*q.num
  have h1 : 2*(m:ℤ)*h < q.den := by dsimp [h]; nlinarith
  have h2 : (4*(m:ℤ)-1)*(-h) < q.den := by dsimp [h]; nlinarith
  have hu : h≤1 := by
    by_contra! hc
    have hp := Int.mul_le_mul_of_nonneg_left (show 2≤h by omega) (show 0≤2*(m:ℤ) by omega)
    omega
  have hlo : -1≤h := by
    by_contra! hc
    have hp := Int.mul_le_mul_of_nonneg_left (show 2≤-h by omega) (show 0≤4*(m:ℤ)-1 by omega)
    omega
  have hcases : h= -1 ∨ h=0 ∨ h=1 := by omega
  rcases hcases with he | he | he
  · rw [he] at h2
    simp at h2
    dsimp [h] at he
    omega
  · left
    have he' : (q.den:ℤ)=2*q.num := by dsimp [h] at he; omega
    exact ⟨he',reduced_half_den hf.1 he'⟩
  · right
    rw [he] at h1
    dsimp [h] at he
    omega

/-- For orders 4m+r, r=1,2,3, the other standard construction
has the two one-off-half families and the central fraction. -/
theorem half_odd_class {m r : ℕ} (hm : 2≤m) (hr1 : 1≤r) (hr3 : r≤3)
    {q : ℚ} (hf : IsFarey (4*m+r) q)
    (hl : oddL m (by omega) < q) (hr : q < oddR m (by omega)) :
    ((q.den:ℤ)=2*q.num ∧ q.den=2) ∨
    ((q.den:ℤ)=2*q.num+1 ∧ r=3 ∧ q.den=4*m+3) ∨
    ((q.den:ℤ)+1=2*q.num ∧ 2*m+1≤q.den ∧ q.den≤4*m+r ∧ q.den%2=1) := by
  have hd : (q.den:ℤ)≤4*(m:ℤ)+(r:ℤ) := by exact_mod_cast hf.2.2
  have hmZ : (2:ℤ)≤m := by exact_mod_cast hm
  have hrZ : (r:ℤ)≤3 := by exact_mod_cast hr3
  have hrZ1 : (1:ℤ)≤r := by exact_mod_cast hr1
  rw [Rat.lt_iff] at hl hr
  simp only [oddL,oddR,reducedFrac_num,reducedFrac_den,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_one] at hl hr
  let h : ℤ := (q.den:ℤ)-2*q.num
  have h1 : (4*(m:ℤ)+1)*h < q.den := by dsimp [h]; nlinarith
  have h2 : 2*(m:ℤ)*(-h)<q.den := by dsimp [h]; nlinarith
  have hu : h≤1 := by
    by_contra! hc
    have hp := Int.mul_le_mul_of_nonneg_left (show 2≤h by omega) (show 0≤4*(m:ℤ)+1 by omega)
    omega
  have hlo : -2≤h := by
    by_contra! hc
    have hp := Int.mul_le_mul_of_nonneg_left (show 3≤-h by omega) (show 0≤2*(m:ℤ) by omega)
    omega
  have hcases : h= -2 ∨ h= -1 ∨ h=0 ∨ h=1 := by omega
  rcases hcases with he | he | he | he
  · rw [he] at h2
    simp at h2
    dsimp [h] at he
    have ha := nonnegative_num hf.1
    exact False.elim (no_even_pair (q:=q) (by omega) (by omega))
  · right; right
    rw [he] at h2
    simp at h2
    dsimp [h] at he
    omega
  · left
    have he' : (q.den:ℤ)=2*q.num := by dsimp [h] at he; omega
    exact ⟨he',reduced_half_den hf.1 he'⟩
  · right; left
    rw [he] at h1
    simp at h1
    dsimp [h] at he
    omega

#print axioms half_even_class
#print axioms half_odd_class

end Erdos1005

namespace Erdos1005

def evenCode (m : ℕ) (q : ℚ) : ℕ :=
  if q.den=2 then 0 else q.den/2-m+1

def oddCode (m _r : ℕ) (q : ℚ) : ℕ :=
  if q.den=2 then 0 else
    if (q.den:ℤ)=2*q.num+1 then m+3 else q.den/2-m+1

theorem half_even_count {m : ℕ} (hm : 1≤m) :
    betweenCount (4*m) (halfL m hm) (halfR m hm) ≤ m+1 := by
  rw [← finiteCount_eq]
  unfold finiteCount
  let S := (FareyFinset (4*m)).filter (fun q => halfL m hm < q ∧ q < halfR m hm)
  have cl {q : ℚ} (hq : q ∈ S) :=
    half_even_class hm ((mem_fareyFinset _ _).mp (Finset.mem_filter.mp hq).1)
      (Finset.mem_filter.mp hq).2.1 (Finset.mem_filter.mp hq).2.2
  have hmap : Set.MapsTo (evenCode m) (↑S) (↑(Finset.range (m+1))) := by
    intro q hq
    change q ∈ S at hq
    change evenCode m q ∈ Finset.range (m+1)
    rw [Finset.mem_range]
    rcases cl hq with h | h
    · simp [evenCode,h.2]
    · have hne : q.den ≠ 2 := by omega
      simp [evenCode,hne]
      omega
  have hinj : Set.InjOn (evenCode m) (↑S) := by
    intro q hq p hp he
    change q ∈ S at hq
    change p ∈ S at hp
    rcases cl hq with hq' | hq' <;> rcases cl hp with hp' | hp'
    · exact exact_coords (by omega) (by omega)
    · have hn : p.den ≠ 2 := by omega
      simp [evenCode,hq'.2,hn] at he
    · have hn : q.den ≠ 2 := by omega
      simp [evenCode,hp'.2,hn] at he
    · have hnq : q.den ≠ 2 := by omega
      have hnp : p.den ≠ 2 := by omega
      simp [evenCode,hnq,hnp] at he
      exact exact_coords (by omega) (by omega)
  have hc := Finset.card_le_card_of_injOn (evenCode m) hmap hinj
  simpa [S] using hc

theorem half_odd_count {m r : ℕ} (hm : 2≤m) (hr1 : 1≤r) (hr3 : r≤3) :
    betweenCount (4*m+r) (oddL m (by omega)) (oddR m (by omega)) ≤
      m+(if r=3 then 4 else 2) := by
  rw [← finiteCount_eq]
  unfold finiteCount
  let S := (FareyFinset (4*m+r)).filter
    (fun q => oddL m (by omega) < q ∧ q < oddR m (by omega))
  let K := m+(if r=3 then 4 else 2)
  have cl {q : ℚ} (hq : q∈S) :=
    half_odd_class hm hr1 hr3 ((mem_fareyFinset _ _).mp (Finset.mem_filter.mp hq).1)
      (Finset.mem_filter.mp hq).2.1 (Finset.mem_filter.mp hq).2.2
  have tag {q : ℚ} (hq : q∈S) :
      (q.den=2 ∧ (q.den:ℤ)=2*q.num ∧ oddCode m r q=0) ∨
      (q.den=4*m+3 ∧ r=3 ∧ (q.den:ℤ)=2*q.num+1 ∧ oddCode m r q=m+3) ∨
      ((q.den:ℤ)+1=2*q.num ∧ 2*m+1≤q.den ∧ q.den≤4*m+r ∧ q.den%2=1 ∧
        oddCode m r q=q.den/2-m+1) := by
    rcases cl hq with h | h | h
    · left
      exact ⟨h.2,h.1,by simp [oddCode,h.2]⟩
    · right; left
      have hne : q.den ≠ 2 := by omega
      exact ⟨h.2.2,h.2.1,h.1,by simp [oddCode,hne,h.1]⟩
    · right; right
      have hne : q.den ≠ 2 := by omega
      have hne' : (q.den:ℤ) ≠ 2*q.num+1 := by omega
      exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,by simp [oddCode,hne,hne']⟩
  have hmap : Set.MapsTo (oddCode m r) (↑S) (↑(Finset.range K)) := by
    intro q hq
    change q∈S at hq
    change oddCode m r q∈Finset.range K
    rw [Finset.mem_range]
    dsimp [K]
    rcases tag hq with h | h | h <;> split_ifs <;> omega
  have hinj : Set.InjOn (oddCode m r) (↑S) := by
    intro q hq p hp he
    change q∈S at hq
    change p∈S at hp
    rcases tag hq with h | h | h <;> rcases tag hp with h' | h' | h'
    all_goals try { exact exact_coords (by omega) (by omega) }
  have hc := Finset.card_le_card_of_injOn (oddCode m r) hmap hinj
  simpa [S,K] using hc

theorem reducedFrac_farey {n a b : ℕ} (hb : 0<b) (hc : Nat.Coprime a b)
    (hab : a≤b) (hbn : b≤n) : IsFarey n (reducedFrac a b hb hc) := by
  refine ⟨?_,?_,by simpa using hbn⟩
  · rw [← Rat.num_nonneg]
    simp
  · rw [Rat.le_iff]
    simp
    exact_mod_cast hab

theorem f_le_pair {n : ℕ} {x y : ℚ} (hx : IsFarey n x) (hy : IsFarey n y)
    (hxy : x<y) (hbad : (x.num-y.num)*((x.den:ℤ)-y.den)<0) :
    f n ≤ betweenCount n x y := by
  rw [f_eq_sInf_values]
  exact csInf_le (OrderBot.bddBelow _) ((mem_values _ _).2 ⟨x,y,hx,hy,hxy,hbad,rfl⟩)

theorem half_even_upper {m : ℕ} (hm : 1≤m) : f (4*m)≤m+1 := by
  apply le_trans (f_le_pair (x:=halfL m hm) (y:=halfR m hm) ?_ ?_ ?_ ?_) (half_even_count hm)
  · unfold halfL
    apply reducedFrac_farey <;> omega
  · unfold halfR
    apply reducedFrac_farey <;> omega
  · rw [Rat.lt_iff]
    simp only [halfL,halfR,reducedFrac_num,reducedFrac_den,Nat.cast_sub (show 1≤2*m by omega),
      Nat.cast_sub (show 1≤4*m by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    have hmZ : (1:ℤ)≤m := by exact_mod_cast hm
    nlinarith
  · simp only [halfL,halfR,reducedFrac_num,reducedFrac_den,Nat.cast_sub (show 1≤2*m by omega),
      Nat.cast_sub (show 1≤4*m by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    ring_nf
    decide

theorem half_odd_upper {m r : ℕ} (hm : 2≤m) (hr1 : 1≤r) (hr3 : r≤3) :
    f (4*m+r) ≤ m+(if r=3 then 4 else 2) := by
  apply le_trans (f_le_pair (x:=oddL m (by omega)) (y:=oddR m (by omega)) ?_ ?_ ?_ ?_)
    (half_odd_count hm hr1 hr3)
  · unfold oddL
    apply reducedFrac_farey <;> omega
  · unfold oddR
    apply reducedFrac_farey <;> omega
  · rw [Rat.lt_iff]
    simp only [oddL,oddR,reducedFrac_num,reducedFrac_den,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat,Nat.cast_one]
    have hmZ : (2:ℤ)≤m := by exact_mod_cast hm
    nlinarith
  · simp only [oddL,oddR,reducedFrac_num,reducedFrac_den,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat,Nat.cast_one]
    ring_nf
    decide

#print axioms half_even_count
#print axioms half_odd_count
#print axioms half_even_upper
#print axioms half_odd_upper

end Erdos1005
namespace Erdos1005

theorem f_le_U_of_mem {n : ℕ} {k : ℕ} (h : k ∈ values n) (hk : k ≤ U n) :
    f n ≤ U n := by
  rw [f_eq_sInf_values]
  exact (csInf_le (OrderBot.bddBelow _) h).trans hk

theorem f_le_U_large {n : ℕ} (hn : 8 ≤ n) : f n ≤ U n := by
  let m := n/4
  let r := n%4
  have h : n=4*m+r := by dsimp [m,r]; omega
  have hm : 2≤m := by dsimp [m]; omega
  have hr : r≤3 := by dsimp [r]; omega
  by_cases hz : r=0
  · have hbound := half_even_upper (m:=m) (by omega)
    have he : n=4*m := by omega
    unfold U
    change f n ≤ m+(if r=0 then 1 else if r=3 then 4 else 2)
    rw [ite_eq_left hz,he]
    exact hbound
  · have hbound := half_odd_upper (m:=m) (r:=r) hm (by omega) hr
    unfold U
    change f n ≤ m+(if r=0 then 1 else if r=3 then 4 else 2)
    rw [ite_eq_right hz,h]
    exact hbound

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem f_le_U_small {n : ℕ} (hlo : 4≤n) (hhi : n≤7) : f n≤U n := by
  have h : n=4 ∨ n=5 ∨ n=6 ∨ n=7 := by omega
  rcases h with rfl|rfl|rfl|rfl
  · exact f_le_U_of_mem (k:=2) (by decide +kernel) (by decide)
  · exact f_le_U_of_mem (k:=3) (by decide +kernel) (by decide)
  · exact f_le_U_of_mem (k:=3) (by decide +kernel) (by decide)
  · exact f_le_U_of_mem (k:=4) (by decide +kernel) (by decide)

theorem f_le_U {n : ℕ} (hn : 4≤n) : f n≤U n := by
  by_cases h : 8≤n
  · exact f_le_U_large h
  · exact f_le_U_small hn (by omega)

#print axioms f_le_U_large
#print axioms f_le_U_small
#print axioms f_le_U

/-
Theorem 1.1 of Wang--Xie--Zhao (van Doorn upper bound) is certified.
The remaining all-n theorem still requires the exceptional upper
witnesses and the uniform lower bound; no lower estimate is assumed.
-/

end Erdos1005
