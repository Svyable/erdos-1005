import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option warningAsError true
namespace Erdos1005Corner

-- Literal snapshots of Solution/Port.lean and its minimum, at 33d5884.
def IsFarey (n : ℕ) (q : ℚ) : Prop :=
  0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ n

noncomputable def betweenCount (n : ℕ) (x y : ℚ) : ℕ :=
  {q : ℚ | IsFarey n q ∧ x < q ∧ q < y}.ncard

def BadlyOrdered (n : ℕ) (x y : ℚ) : Prop :=
  IsFarey n x ∧ IsFarey n y ∧ x < y ∧ x.num < y.num ∧ y.den < x.den

noncomputable def fVal (n : ℕ) : ℕ :=
  sInf {k | ∃ x y, BadlyOrdered n x y ∧ betweenCount n x y = k}

def Interior (n : ℕ) (x y : ℚ) : Set ℚ :=
  {q | IsFarey n q ∧ x < q ∧ q < y}

theorem farey_finite (n : ℕ) : {q : ℚ | IsFarey n q}.Finite := by
  classical
  let G := (((Finset.Icc (-(n:ℤ)) (n:ℤ)) ×ˢ Finset.Icc 1 n).image
    (fun p : ℤ×ℕ => (p.1:ℚ)/p.2))
  apply G.finite_toSet.subset
  intro q hq
  change IsFarey n q at hq
  have hnum : q.num ≤ (q.den:ℤ) := by simpa [Rat.le_iff] using hq.2.1
  have hpos : 0≤q.num := Rat.num_nonneg.mpr hq.1
  have hd : (q.den:ℤ)≤n := by exact_mod_cast hq.2.2
  change q ∈ G
  refine Finset.mem_image.mpr ⟨(q.num,q.den),?_,q.num_div_den⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
    Finset.mem_Icc.mpr ⟨q.pos,hq.2.2⟩⟩

theorem interior_finite (n : ℕ) (x y : ℚ) : (Interior n x y).Finite :=
  (farey_finite n).subset (fun _ hq => hq.1)

/-- A proper bad subinterval has strictly smaller actual count: a moved
endpoint is itself an interior Farey fraction excluded by the subinterval. -/
theorem strict_shrink {n : ℕ} {x y u v : ℚ}
    (huv : BadlyOrdered n u v) (hxu : x≤u) (hvy : v≤y)
    (hproper : x<u ∨ v<y) :
    betweenCount n u v < betweenCount n x y := by
  change (Interior n u v).ncard < (Interior n x y).ncard
  apply Set.ncard_lt_ncard _ (interior_finite n x y)
  apply Set.ssubset_iff_subset_ne.mpr
  refine ⟨?_,?_⟩
  · intro q hq
    exact ⟨hq.1,hxu.trans_lt hq.2.1,hq.2.2.trans_le hvy⟩
  · intro he
    rcases hproper with h|h
    · have hm : u∈Interior n x y := ⟨huv.1,h,huv.2.2.1.trans_le hvy⟩
      rw [← he] at hm
      exact (lt_irrefl u) hm.2.1
    · have hm : v∈Interior n x y := ⟨huv.2.1,hxu.trans_lt huv.2.2.1,h⟩
      rw [← he] at hm
      exact (lt_irrefl v) hm.2.2

/-- Inclusion-minimal inversion, with both endpoints included in the test. -/
def Atomic (n : ℕ) (x y : ℚ) : Prop :=
  BadlyOrdered n x y ∧
  ∀ u v, BadlyOrdered n u v → x≤u → v≤y → x<u ∨ v<y → False

theorem every_bad_contains_atomic {n : ℕ} {x y : ℚ}
    (h : BadlyOrdered n x y) :
    ∃ u v, Atomic n u v ∧ x≤u ∧ v≤y ∧ betweenCount n u v≤betweenCount n x y := by
  classical
  generalize he : betweenCount n x y = k
  induction k using Nat.strongRecOn generalizing x y with
  | ind k ih =>
    by_cases ha : Atomic n x y
    · exact ⟨x,y,ha,le_rfl,le_rfl,by omega⟩
    · have hex : ∃ u v, BadlyOrdered n u v ∧ x≤u ∧ v≤y ∧ (x<u ∨ v<y) := by
        by_contra! hn
        apply ha
        refine ⟨h,?_⟩
        intro u v huv hxu hvy hp
        obtain ⟨hu,hv⟩ := hn u v huv hxu hvy
        exact hp.elim (fun h => (not_lt_of_ge hu) h) (fun h => (not_lt_of_ge hv) h)
      obtain ⟨u,v,huv,hxu,hvy,hp⟩ := hex
      have hs := strict_shrink huv hxu hvy hp
      obtain ⟨s,t,hst,hus,htv,hcount⟩ := ih (betweenCount n u v) (by omega) huv rfl
      exact ⟨s,t,hst,hxu.trans hus,htv.trans hvy,by omega⟩

def LowCorner (x y z : ℚ) : Prop := z.num≤x.num ∧ z.den≤y.den
def HighCorner (x y z : ℚ) : Prop := y.num≤z.num ∧ x.den≤z.den

theorem atomic_corners {n : ℕ} {x y z : ℚ}
    (ha : Atomic n x y) (hz : z∈Interior n x y) :
    LowCorner x y z ∨ HighCorner x y z := by
  obtain ⟨⟨hx,hy,hxy,hn,hd⟩,hmin⟩ := ha
  obtain ⟨hf,hxz,hzy⟩ := hz
  have hleft : ¬ (x.num<z.num ∧ z.den<x.den) := by
    intro hh
    exact hmin x z ⟨hx,hf,hxz,hh⟩ le_rfl hzy.le (Or.inr hzy)
  have hright : ¬ (z.num<y.num ∧ y.den<z.den) := by
    intro hh
    exact hmin z y ⟨hf,hy,hzy,hh⟩ hxz.le le_rfl (Or.inl hxz)
  unfold LowCorner HighCorner
  omega

theorem corners_disjoint {n : ℕ} {x y z : ℚ} (h : BadlyOrdered n x y) :
    ¬ (LowCorner x y z ∧ HighCorner x y z) := by
  have hn := h.2.2.2.1
  unfold LowCorner HighCorner
  omega

/-- All distinct interior points are comparable in the product order on
the reduced coordinate plane. This is stronger than a two-corner cover. -/
theorem atomic_chain {n : ℕ} {x y u v : ℚ} (ha : Atomic n x y)
    (hu : u∈Interior n x y) (hv : v∈Interior n x y) :
    (u.num≤v.num ∧ u.den≤v.den) ∨ (v.num≤u.num ∧ v.den≤u.den) := by
  obtain ⟨huF,hxu,huy⟩ := hu
  obtain ⟨hvF,hxv,hvy⟩ := hv
  have hu0 := Rat.num_nonneg.mpr huF.1
  have hv0 := Rat.num_nonneg.mpr hvF.1
  by_cases h : u.num<v.num ∧ v.den<u.den
  · have hvd : (0:ℤ)<v.den := by exact_mod_cast v.pos
    have hud : (0:ℤ)<u.den := by exact_mod_cast u.pos
    have hd : (v.den:ℤ)<u.den := by exact_mod_cast h.2
    have hlt : u<v := by
      rw [Rat.lt_iff]
      nlinarith [mul_pos (show 0<v.num-u.num by omega) hud,
        mul_nonneg hu0 (show 0≤(u.den:ℤ)-v.den by omega)]
    exact False.elim (ha.2 u v ⟨huF,hvF,hlt,h⟩ hxu.le hvy.le (Or.inl hxu))
  · by_cases hh : v.num<u.num ∧ u.den<v.den
    · have hud : (0:ℤ)<u.den := by exact_mod_cast u.pos
      have hvd : (0:ℤ)<v.den := by exact_mod_cast v.pos
      have hd : (u.den:ℤ)<v.den := by exact_mod_cast hh.2
      have hlt : v<u := by
        rw [Rat.lt_iff]
        nlinarith [mul_pos (show 0<u.num-v.num by omega) hvd,
          mul_nonneg hv0 (show 0≤(v.den:ℤ)-u.den by omega)]
      exact False.elim (ha.2 v u ⟨hvF,huF,hlt,hh⟩ hxv.le huy.le (Or.inl hxv))
    · omega

theorem lower_bound_iff_atomic (n t : ℕ) :
    (∀ x y, BadlyOrdered n x y → t≤betweenCount n x y) ↔
    (∀ x y, Atomic n x y → t≤betweenCount n x y) := by
  constructor
  · intro h x y ha
    exact h x y ha.1
  · intro h x y hb
    obtain ⟨u,v,ha,_,_,hc⟩ := every_bad_contains_atomic hb
    exact (h u v ha).trans hc

theorem minimizing_atomic {n : ℕ} {x y : ℚ}
    (h : BadlyOrdered n x y) (hmin : betweenCount n x y=fVal n) :
    Atomic n x y := by
  refine ⟨h,?_⟩
  intro u v huv hxu hvy hp
  have hs := strict_shrink huv hxu hvy hp
  have hle : fVal n≤betweenCount n u v :=
    Nat.sInf_le ⟨u,v,huv,rfl⟩
  omega

theorem attained_atomic {n : ℕ} (hne : ∃ x y, BadlyOrdered n x y) :
    ∃ x y, Atomic n x y ∧ betweenCount n x y=fVal n := by
  have hset : ({k | ∃ x y, BadlyOrdered n x y ∧ betweenCount n x y=k} : Set ℕ).Nonempty := by
    obtain ⟨x,y,h⟩ := hne
    exact ⟨betweenCount n x y,x,y,h,rfl⟩
  obtain ⟨x,y,hxy,hc⟩ := Nat.sInf_mem hset
  exact ⟨x,y,minimizing_atomic hxy hc,hc⟩

#print axioms strict_shrink
#print axioms every_bad_contains_atomic
#print axioms atomic_corners
#print axioms corners_disjoint
#print axioms atomic_chain
#print axioms lower_bound_iff_atomic
#print axioms minimizing_atomic
#print axioms attained_atomic
end Erdos1005Corner

namespace Erdos1005Corner

/-- Two-corner coverage plus the actual coordinate-chain condition is
    also sufficient. Neither condition may manufacture a Farey point. -/
theorem atomic_iff_corner_chain {n : ℕ} {x y : ℚ} :
    Atomic n x y ↔ BadlyOrdered n x y ∧
      (∀ z∈Interior n x y,LowCorner x y z ∨ HighCorner x y z) ∧
      (∀ u∈Interior n x y, ∀ v∈Interior n x y,
        (u.num≤v.num ∧ u.den≤v.den) ∨ (v.num≤u.num ∧ v.den≤u.den)) := by
  constructor
  · intro h
    exact ⟨h.1,fun z hz => atomic_corners h hz,
      fun u hu v hv => atomic_chain h hu hv⟩
  · rintro ⟨hb,hcorn,hchain⟩
    refine ⟨hb,?_⟩
    intro u v huv hxu hvy hp
    have huvlt := huv.2.2.1
    have hn := huv.2.2.2.1
    have hd := huv.2.2.2.2
    by_cases hu : u=x
    · subst u
      have hvlt : v<y := hp.resolve_left (lt_irrefl x)
      have hv : v∈Interior n x y := ⟨huv.2.1,huvlt,hvlt⟩
      rcases hcorn v hv with h|h
      · exact (not_lt_of_ge h.1) hn
      · exact (not_lt_of_ge h.2) hd
    · have hxu' : x<u := lt_of_le_of_ne hxu (Ne.symm hu)
      have hui : u∈Interior n x y := ⟨huv.1,hxu',huvlt.trans_le hvy⟩
      by_cases hv : v=y
      · subst v
        rcases hcorn u hui with h|h
        · exact (not_lt_of_ge h.2) hd
        · exact (not_lt_of_ge h.1) hn
      · have hvi : v∈Interior n x y := ⟨huv.2.1,hxu'.trans huvlt,lt_of_le_of_ne hvy hv⟩
        rcases hchain u hui v hvi with h|h
        · exact (not_lt_of_ge h.2) hd
        · exact (not_lt_of_ge h.1) hn

-- Literal product-condition definition from canonical Solution.lean.
noncomputable def f (n : ℕ) : ℕ :=
  sInf {k | ∃ x y : ℚ, IsFarey n x ∧ IsFarey n y ∧ x < y ∧
    (x.num - y.num) * ((x.den : ℤ) - y.den) < 0 ∧ betweenCount n x y = k}

theorem badlyOrdered_iff_product_neg {n : ℕ} {x y : ℚ} :
    BadlyOrdered n x y ↔ IsFarey n x ∧ IsFarey n y ∧ x<y ∧
      (x.num-y.num)*((x.den:ℤ)-y.den)<0 := by
  constructor
  · rintro ⟨hx,hy,hxy,hn,hd⟩
    refine ⟨hx,hy,hxy,mul_neg_of_neg_of_pos (sub_neg.mpr hn) ?_⟩
    exact sub_pos.mpr (by exact_mod_cast hd)
  · rintro ⟨hx,hy,hxy,hprod⟩
    rcases mul_neg_iff.mp hprod with ⟨hn,hd⟩ | ⟨hn,hd⟩
    · have hy0 := Rat.num_nonneg.mpr hy.1
      have hypos : (0:ℤ)<y.den := by exact_mod_cast y.pos
      rw [Rat.lt_iff] at hxy
      exfalso
      nlinarith [mul_pos hn hypos,mul_nonneg hy0 (neg_nonneg.mpr hd.le)]
    · have hd' : (y.den:ℤ)<x.den := sub_pos.mp hd
      exact ⟨hx,hy,hxy,by omega,by exact_mod_cast hd'⟩

theorem f_eq_fVal (n : ℕ) : f n=fVal n := by
  unfold f fVal
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq,badlyOrdered_iff_product_neg,and_assoc]

theorem bad_exists {n : ℕ} (hn : 4≤n) : ∃ x y, BadlyOrdered n x y := by
  let x : ℚ := Rat.mk' 1 4 (by decide) (by decide)
  let y : ℚ := Rat.mk' 2 3 (by decide) (by decide)
  refine ⟨x,y,⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,?_,?_⟩⟩
  · rw [← Rat.num_nonneg]
    change (0:ℤ)≤1
    decide
  · rw [Rat.le_iff]
    change (1:ℤ)*1≤1*4
    decide
  · exact hn
  · rw [← Rat.num_nonneg]
    change (0:ℤ)≤2
    decide
  · rw [Rat.le_iff]
    change (2:ℤ)*1≤1*3
    decide
  · exact (by omega : 3≤n)
  · rw [Rat.lt_iff]
    change (1:ℤ)*3<2*4
    decide
  · change (1:ℤ)<2
    decide
  · change (3:ℕ)<4
    decide

theorem canonical_lower_iff_atomic {n t : ℕ} (hn : 4≤n) :
    t≤f n ↔ ∀ x y, Atomic n x y → t≤betweenCount n x y := by
  rw [f_eq_fVal]
  constructor
  · intro h x y ha
    exact h.trans (Nat.sInf_le ⟨x,y,ha.1,rfl⟩)
  · intro h
    obtain ⟨x,y,ha,he⟩ := attained_atomic (bad_exists hn)
    rw [← he]
    exact h x y ha

#print axioms atomic_iff_corner_chain
#print axioms f_eq_fVal
#print axioms bad_exists
#print axioms canonical_lower_iff_atomic
end Erdos1005Corner
