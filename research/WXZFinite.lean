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
