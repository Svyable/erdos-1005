import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max

set_option warningAsError true
namespace Erdos1005Exact

def IsFarey (n : ℕ) (q : ℚ) : Prop :=
  0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ n

noncomputable def betweenCount (n : ℕ) (x y : ℚ) : ℕ :=
  {q : ℚ | IsFarey n q ∧ x < q ∧ q < y}.ncard

noncomputable def f (n : ℕ) : ℕ :=
  sInf {k | ∃ x y : ℚ, IsFarey n x ∧ IsFarey n y ∧ x < y ∧
    (x.num - y.num) * ((x.den : ℤ) - y.den) < 0 ∧ betweenCount n x y = k}

def expected (n : ℕ) : ℕ :=
  n / 4 + (if n % 4 = 0 then 1 else if n % 4 = 3 then 4 else 2) -
    (if n = 15 ∨ n = 27 then 2
     else if n ∈ ([7,9,11,15,19,23,25,27,31,35,39,49,51,63,91] : List ℕ)
       then 1 else 0)

def fareyFinset (n : ℕ) : Finset ℚ :=
  ((Finset.Icc 1 n).sigma (fun b =>
    (Finset.range (b+1)).filter (fun a => Nat.Coprime a b))).image
      (fun p => mkRat (p.2 : ℤ) p.1)

theorem mem_fareyFinset (n : ℕ) (q : ℚ) :
    q ∈ fareyFinset n ↔ IsFarey n q := by
  constructor
  · intro h
    obtain ⟨⟨b,a⟩,hab,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hb,ha⟩ := Finset.mem_sigma.mp hab
    dsimp at hb ha
    obtain ⟨hb1,hbn⟩ := Finset.mem_Icc.mp hb
    obtain ⟨ha1,hcop⟩ := Finset.mem_filter.mp ha
    have hab' : a ≤ b := by
      have := Finset.mem_range.mp ha1
      omega
    have hb0 : (0:ℚ) < b := by exact_mod_cast (show 0<b by omega)
    have hden : ((a:ℚ)/(b:ℚ)).den = b := by
      have hh := Rat.den_div_eq_of_coprime
        (a := (a:ℤ)) (b := (b:ℤ)) (by exact_mod_cast (show 0<b by omega))
        (by simpa using hcop)
      push_cast at hh
      exact Int.ofNat.inj hh
    change IsFarey n (mkRat (a:ℤ) b)
    rw [Rat.mkRat_eq_div]
    push_cast
    exact ⟨by positivity, (div_le_one hb0).mpr (by exact_mod_cast hab'), by simpa only [hden] using hbn⟩
  · rintro ⟨h0,h1,hn⟩
    have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr h0
    have hd := q.pos
    have hnumden : q.num ≤ (q.den:ℤ) := by
      have hh := (Rat.le_iff q 1).mp h1
      simpa using hh
    refine Finset.mem_image.mpr ⟨⟨q.den,q.num.natAbs⟩,?_,?_⟩
    · apply Finset.mem_sigma.mpr
      dsimp
      refine ⟨Finset.mem_Icc.mpr ⟨by omega,hn⟩,Finset.mem_filter.mpr ⟨?_,?_⟩⟩
      · apply Finset.mem_range.mpr
        have hcast := Int.natAbs_of_nonneg hnum
        omega
      · exact q.reduced
    · change mkRat (q.num.natAbs:ℤ) q.den = q
      rw [Int.natAbs_of_nonneg hnum, Rat.mkRat_eq_div]
      exact Rat.num_div_den q

def badPair (x y : ℚ) : Prop :=
  x < y ∧ (x.num - y.num) * ((x.den : ℤ) - y.den) < 0

instance (x y : ℚ) : Decidable (badPair x y) := by
  unfold badPair
  infer_instance

def countExec (n : ℕ) (x y : ℚ) : ℕ :=
  ((fareyFinset n).filter (fun q => x < q ∧ q < y)).card

theorem countExec_eq (n : ℕ) (x y : ℚ) :
    countExec n x y = betweenCount n x y := by
  unfold countExec betweenCount
  rw [← Set.ncard_coe_finset]
  congr 1
  ext q
  simp [mem_fareyFinset]

def badCounts (n : ℕ) : Finset ℕ :=
  ((fareyFinset n ×ˢ fareyFinset n).filter
    (fun p => badPair p.1 p.2)).image (fun p => countExec n p.1 p.2)

theorem mem_badCounts (n k : ℕ) :
    k ∈ badCounts n ↔
    ∃ x y : ℚ, IsFarey n x ∧ IsFarey n y ∧ x < y ∧
      (x.num - y.num) * ((x.den : ℤ) - y.den) < 0 ∧
      betweenCount n x y = k := by
  constructor
  · intro hk
    obtain ⟨⟨x,y⟩,hp,he⟩ := Finset.mem_image.mp hk
    obtain ⟨hxy,hbad⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    exact ⟨x,y,(mem_fareyFinset n x).mp hx,(mem_fareyFinset n y).mp hy,
      hbad.1,hbad.2,(countExec_eq n x y).symm.trans he⟩
  · rintro ⟨x,y,hx,hy,hxy,hbad,he⟩
    exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨(mem_fareyFinset n x).mpr hx,
        (mem_fareyFinset n y).mpr hy⟩,⟨hxy,hbad⟩⟩,
      (countExec_eq n x y).trans he⟩

theorem badCounts_nonempty (n : ℕ) (hn : 4 ≤ n) :
    (badCounts n).Nonempty := by
  refine ⟨betweenCount n (Rat.mk' 1 4) (Rat.mk' 2 3), (mem_badCounts n _).mpr ?_⟩
  refine ⟨Rat.mk' 1 4,Rat.mk' 2 3,?_,?_,?_,?_,rfl⟩
  · unfold IsFarey
    exact ⟨by decide,by decide,by change 4 ≤ n; omega⟩
  · unfold IsFarey
    exact ⟨by decide,by decide,by change 3 ≤ n; omega⟩
  · decide
  · decide

def fExec (n : ℕ) (hn : 4 ≤ n) : ℕ :=
  (badCounts n).min' (badCounts_nonempty n hn)

theorem f_eq_exec (n : ℕ) (hn : 4 ≤ n) : f n = fExec n hn := by
  unfold f fExec
  have he : {k | ∃ x y : ℚ, IsFarey n x ∧ IsFarey n y ∧ x < y ∧
      (x.num - y.num) * ((x.den : ℤ) - y.den) < 0 ∧ betweenCount n x y = k}
      = (badCounts n : Set ℕ) := by
    ext k
    exact (mem_badCounts n k).symm
  rw [he]
  apply le_antisymm
  · apply csInf_le (OrderBot.bddBelow _)
    exact Finset.min'_mem _ _
  · apply le_csInf
    · obtain ⟨k,hk⟩ := badCounts_nonempty n hn
      exact ⟨k,hk⟩
    · intro k hk
      exact Finset.min'_le _ _ hk

theorem exact_of_bounds (n : ℕ) (hn : 4 ≤ n)
    (lower : ∀ k ∈ badCounts n, expected n ≤ k)
    (upper : expected n ∈ badCounts n) :
    f n = expected n := by
  rw [f_eq_exec n hn]
  unfold fExec
  apply le_antisymm
  · exact Finset.min'_le _ _ upper
  · exact lower _ (Finset.min'_mem _ _)

-- BLOCKED: the following two uniform lemmas are not yet proved.
-- theorem wxz_lower (n : ℕ) (hn : 4 ≤ n) :
--     ∀ k ∈ badCounts n, expected n ≤ k
-- theorem wxz_witness (n : ℕ) (hn : 4 ≤ n) :
--     expected n ∈ badCounts n
-- Together exact_of_bounds gives the all-n result.

#print axioms mem_fareyFinset
#print axioms countExec_eq
#print axioms mem_badCounts
#print axioms f_eq_exec
#print axioms exact_of_bounds


/-- Exact kernel-reducible certificate, using the natural-denominator
enumerator above. Its witnesses count strictly intervening fractions. -/
def finiteCertificate (n : ℕ) : Prop :=
  (∀ k ∈ badCounts n, expected n ≤ k) ∧ expected n ∈ badCounts n

instance (n : ℕ) : Decidable (finiteCertificate n) := by
  unfold finiteCertificate
  infer_instance

theorem finiteCertificate_sound (n : ℕ) (hn : 4 ≤ n)
    (h : finiteCertificate n) : f n = expected n :=
  exact_of_bounds n hn h.1 h.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certificates_four_to_nine :
    ∀ n ∈ ([4, 5, 6, 7, 8, 9] : List ℕ), finiteCertificate n := by
  decide

/-- Repairs the formerly failing finite lane without importing the
unrelated asymptotic formalization. This theorem covers exactly 4..9. -/
theorem exact_four_to_nine {n : ℕ} (h₄ : 4 ≤ n) (h₉ : n ≤ 9) :
    f n = expected n := by
  apply finiteCertificate_sound n h₄
  apply certificates_four_to_nine n
  simp only [List.mem_cons, List.mem_singleton]
  omega

/-- Formula-table controls. These certify the stated expected values,
not the unproved Farey lower bounds at the large cutoff points. -/
theorem expected_boundary_controls :
    expected 4 = 2 ∧ expected 9 = 3 ∧
    expected 15 = 5 ∧ expected 27 = 8 ∧
    expected 91 = 25 ∧ expected 92 = 24 ∧
    expected 5000 = 1251 ∧ expected 5001 = 1252 ∧
    expected 5504797 = 1376201 ∧ expected 5504798 = 1376201 := by
  decide

/-- Endpoints do not count as strictly intervening Farey fractions. -/
theorem strict_endpoint_control :
    countExec 4 (mkRat 1 4) (mkRat 2 3) = 2 := by
  decide

/-- The proposed value one at order four fails the certified minimum. -/
theorem false_value_control : f 4 ≠ 1 := by
  rw [exact_four_to_nine (by decide) (by decide)]
  decide

/-- Exact remaining obligations are explicit, with no unproved declaration
introduced. A finite upper/lower certificate and a tail theorem suffice. -/
theorem exact_of_cutoff (K : ℕ)
    (finite : ∀ n : ℕ, 10 ≤ n → n < K → finiteCertificate n)
    (tail : ∀ n : ℕ, 4 ≤ n → K ≤ n → f n = expected n) :
    ∀ n : ℕ, 4 ≤ n → f n = expected n := by
  intro n hn
  by_cases hsmall : n ≤ 9
  · exact exact_four_to_nine hn hsmall
  · by_cases hlarge : K ≤ n
    · exact tail n hn hlarge
    · exact finiteCertificate_sound n hn (finite n (by omega) (by omega))

#print axioms finiteCertificate_sound
#print axioms certificates_four_to_nine
#print axioms exact_four_to_nine
#print axioms expected_boundary_controls
#print axioms strict_endpoint_control
#print axioms false_value_control
#print axioms exact_of_cutoff

end Erdos1005Exact
