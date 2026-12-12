import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Set.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.List.Dedup
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

namespace Erdos1005

def IsFarey (n : ℕ) (q : ℚ) : Prop :=
  0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ n

noncomputable def betweenCount (n : ℕ) (x y : ℚ) : ℕ :=
  {q : ℚ | IsFarey n q ∧ x < q ∧ q < y}.ncard

noncomputable def f (n : ℕ) : ℕ :=
  sInf {k | ∃ x y : ℚ, IsFarey n x ∧ IsFarey n y ∧ x < y ∧
    (x.num - y.num) * ((x.den : ℤ) - y.den) < 0 ∧ betweenCount n x y = k}

def upper (n : ℕ) : ℕ :=
  n/4 + if n%4=0 then 1 else if n%4=3 then 4 else 2

def exceptions : List ℕ := [7,9,11,15,19,23,25,27,31,35,39,49,51,63,91]

def wxz (n : ℕ) : ℕ :=
  upper n - if n=15 ∨ n=27 then 2 else if n ∈ exceptions then 1 else 0

def pairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n+1)) ×ˢ Finset.Icc 1 n).filter
    (fun p => p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2)

def fractions (n : ℕ) : Finset ℚ :=
  (pairs n).image fun p => (p.1 : ℚ)/p.2

theorem mem_fractions {n : ℕ} {q : ℚ} :
    q ∈ fractions n ↔ IsFarey n q := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hm,hab,hcop⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hm
    have hb' := Finset.mem_Icc.mp hb
    have hbpos : 0 < b := by omega
    have hden : (((a : ℚ)/b)).den = b := by
      simpa using Rat.den_div_eq_of_coprime (a := (a : ℤ)) (b := (b : ℤ))
        (by exact_mod_cast hbpos) (by simpa using hcop)
    refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      (div_le_one₀ (by exact_mod_cast hbpos)).mpr (by exact_mod_cast hab),?_⟩
    rw [hden]
    exact hb'.2
  · rintro ⟨hq0,hq1,hqn⟩
    have hn : 0 ≤ q.num := Rat.num_nonneg.mpr hq0
    have hnum : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hn
    have hle : q.num.natAbs ≤ q.den := by
      have hh : q.num ≤ (q.den : ℤ) := by
        simpa [Rat.le_iff] using hq1
      omega
    apply Finset.mem_image.mpr
    refine ⟨(q.num.natAbs,q.den), Finset.mem_filter.mpr ⟨?_,hle,q.reduced⟩,?_⟩
    · exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_Icc.mpr ⟨q.pos,hqn⟩⟩
    · have he : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
        simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ)) hnum
      simp only
      rw [he, Rat.num_div_den]

def count (n : ℕ) (x y : ℚ) : ℕ :=
  ((fractions n).filter fun q => x < q ∧ q < y).card

theorem count_eq (n : ℕ) (x y : ℚ) : count n x y = betweenCount n x y := by
  have he : {q : ℚ | IsFarey n q ∧ x < q ∧ q < y} =
      ↑((fractions n).filter fun q => x < q ∧ q < y) := by
    ext q
    simp [mem_fractions]
  unfold count betweenCount
  rw [he, Set.ncard_coe_finset]

def badPairs (n : ℕ) : Finset (ℚ × ℚ) :=
  (fractions n ×ˢ fractions n).filter fun p =>
    p.1 < p.2 ∧ (p.1.num-p.2.num)*((p.1.den : ℤ)-p.2.den) < 0

def candidates (n : ℕ) : Finset ℕ :=
  (badPairs n).image fun p => count n p.1 p.2

theorem mem_candidates (n k : ℕ) :
    k ∈ candidates n ↔ ∃ x y : ℚ, IsFarey n x ∧ IsFarey n y ∧ x < y ∧
    (x.num-y.num)*((x.den : ℤ)-y.den) < 0 ∧ betweenCount n x y = k := by
  constructor
  · intro hk
    obtain ⟨⟨x,y⟩,hp,hk⟩ := Finset.mem_image.mp hk
    obtain ⟨hm,hxy,hbad⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hm
    exact ⟨x,y,mem_fractions.mp hx,mem_fractions.mp hy,hxy,hbad,by
      simpa only [count_eq] using hk⟩
  · rintro ⟨x,y,hx,hy,hxy,hbad,hk⟩
    exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨mem_fractions.mpr hx,mem_fractions.mpr hy⟩,
        hxy,hbad⟩,by simpa only [count_eq]⟩

def Check (n : ℕ) : Prop :=
  wxz n ∈ candidates n ∧ ∀ k ∈ candidates n, wxz n ≤ k

instance (n : ℕ) : Decidable (Check n) := by unfold Check; infer_instance

theorem wxz_of_check (n : ℕ) (h : Check n) : f n = wxz n := by
  unfold f
  apply le_antisymm
  · exact Nat.sInf_le ((mem_candidates n (wxz n)).mp h.1)
  · apply le_csInf
    · exact ⟨wxz n,(mem_candidates n (wxz n)).mp h.1⟩
    · intro k hk
      exact h.2 k ((mem_candidates n k).mpr hk)

def fractionList (n : ℕ) : List ℚ :=
  (((List.range (n+1)).flatMap fun a =>
    (List.range n).map fun b => (a,b+1)).filter
      (fun p => decide (p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2))).map
        (fun p => (p.1 : ℚ)/p.2) |>.dedup

theorem fractionList_toFinset (n : ℕ) :
    (fractionList n).toFinset = fractions n := by
  ext q
  simp only [fractionList, List.mem_toFinset, List.mem_dedup, List.mem_map,
    List.mem_filter, List.mem_flatMap, List.mem_range, decide_eq_true_eq,
    fractions, pairs, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨a,b⟩,⟨⟨c,hc,d,hd,he⟩,hab,hcop⟩,rfl⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    exact ⟨(c,d+1),⟨⟨hc,by omega,by omega⟩,hab,hcop⟩,rfl⟩
  · rintro ⟨⟨a,b⟩,⟨⟨ha,hb1,hbn⟩,hab,hcop⟩,rfl⟩
    exact ⟨(a,b),⟨⟨a,ha,b-1,by omega,by simp [show b-1+1=b by omega]⟩,
      hab,hcop⟩,rfl⟩

def listCount (n : ℕ) (x y : ℚ) : ℕ :=
  ((fractionList n).filter fun q => decide (x < q ∧ q < y)).length

theorem listCount_eq (n : ℕ) (x y : ℚ) : listCount n x y = count n x y := by
  have hn : ((fractionList n).filter fun q => decide (x < q ∧ q < y)).Nodup :=
    (List.nodup_dedup _).filter _
  rw [listCount, ← List.toFinset_card_of_nodup hn, count]
  congr 1
  ext q
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter]
  rw [← fractionList_toFinset, List.mem_toFinset]

def candidateList (n : ℕ) : List ℕ :=
  (fractionList n).flatMap fun x =>
    ((fractionList n).filter fun y =>
      decide (x < y ∧ (x.num-y.num)*((x.den : ℤ)-y.den) < 0)).map
        (fun y => listCount n x y)

theorem candidateList_toFinset (n : ℕ) :
    (candidateList n).toFinset = candidates n := by
  ext k
  simp only [candidateList, List.mem_toFinset, List.mem_flatMap, List.mem_map,
    List.mem_filter, decide_eq_true_eq, candidates, badPairs, Finset.mem_image,
    Finset.mem_filter, Finset.mem_product, listCount_eq]
  constructor
  · rintro ⟨x,hx,y,⟨hy,hbad⟩,he⟩
    exact ⟨(x,y),⟨⟨by rw [← fractionList_toFinset, List.mem_toFinset]; exact hx,
      by rw [← fractionList_toFinset, List.mem_toFinset]; exact hy⟩,hbad⟩,he⟩
  · rintro ⟨⟨x,y⟩,⟨⟨hx,hy⟩,hbad⟩,he⟩
    exact ⟨x,by rw [← List.mem_toFinset, fractionList_toFinset]; exact hx,
      y,⟨by rw [← List.mem_toFinset, fractionList_toFinset]; exact hy,hbad⟩,he⟩

def checkList (n : ℕ) : Bool :=
  (candidateList n).contains (wxz n) &&
    (candidateList n).all (fun k => decide (wxz n ≤ k))

theorem checkList_sound (n : ℕ) (h : checkList n = true) : Check n := by
  unfold checkList at h
  have he : (candidateList n).contains (wxz n) = true ∧
      (candidateList n).all (fun k => decide (wxz n ≤ k)) = true := by simpa only [Bool.and_eq_true_iff] using h
  have hm : wxz n ∈ candidateList n := List.contains_iff_mem.mp he.1
  have hl := List.all_eq_true.mp he.2
  refine ⟨?_,?_⟩
  · rw [← candidateList_toFinset, List.mem_toFinset]
    exact hm
  · intro k hk
    rw [← candidateList_toFinset, List.mem_toFinset] at hk
    exact of_decide_eq_true (hl k hk)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem wxz_small (n : ℕ) (hn : 4 ≤ n) (hn' : n ≤ 15) : f n = wxz n := by
  apply wxz_of_check
  apply checkList_sound
  interval_cases n <;> decide +kernel

/-
Remaining finite certificate and analytic tail (Wang–Xie–Zhao,
arXiv:2608.15681). Neither is assumed globally or discharged here.
-/
theorem wxz_all_of_remaining
    (hFinite : ∀ n : ℕ, 16 ≤ n → n < 5504798 → checkList n = true)
    (hTail : ∀ n : ℕ, 5504798 ≤ n → Check n) :
    ∀ n : ℕ, 4 ≤ n → f n = wxz n := by
  intro n hn
  by_cases hs : n ≤ 15
  · exact wxz_small n hn hs
  · apply wxz_of_check
    by_cases ht : n < 5504798
    · exact checkList_sound n (hFinite n (by omega) ht)
    · exact hTail n (by omega)

#print axioms wxz_all_of_remaining

#print axioms mem_fractions
#print axioms count_eq
#print axioms mem_candidates
#print axioms wxz_of_check
#print axioms checkList_sound
#print axioms wxz_small

end Erdos1005
