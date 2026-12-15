import ExactFarey

set_option warningAsError true

namespace Erdos1005Exact

/-- The number of Farey fractions strictly before an endpoint. -/
def fareyRank (n : ℕ) (x : ℚ) : ℕ :=
  ((fareyFinset n).filter (fun q => q < x)).card

/-- A finite ordered set splits below y into the points below x,
the endpoint x, and the points strictly between x and y. -/
theorem card_openInterval_add_rank {α : Type*} [LinearOrder α]
    (s : Finset α) {x y : α} (hx : x ∈ s) (hxy : x < y) :
    (s.filter (fun z => x < z ∧ z < y)).card +
      (s.filter (fun z => z < x)).card + 1 =
      (s.filter (fun z => z < y)).card := by
  classical
  have hsplit : s.filter (fun z => z < y) =
      insert x ((s.filter (fun z => z < x)) ∪
        (s.filter (fun z => x < z ∧ z < y))) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨hz, hzy⟩
      by_cases he : z = x
      · exact Or.inl he
      · right
        by_cases hzx : z < x
        · exact Or.inl ⟨hz, hzx⟩
        · exact Or.inr ⟨hz, lt_of_le_of_ne (le_of_not_gt hzx) (Ne.symm he), hzy⟩
    · rintro (rfl | h | h)
      · exact ⟨hx, hxy⟩
      · exact ⟨h.1, lt_trans h.2 hxy⟩
      · exact ⟨h.1, h.2.2⟩
  have hdisj : Disjoint (s.filter (fun z => z < x))
      (s.filter (fun z => x < z ∧ z < y)) := by
    apply Finset.disjoint_left.mpr
    intro z hz₁ hz₂
    exact lt_asymm (Finset.mem_filter.mp hz₁).2 (Finset.mem_filter.mp hz₂).2.1
  have hxnot : x ∉ (s.filter (fun z => z < x)) ∪
      (s.filter (fun z => x < z ∧ z < y)) := by
    simp
  rw [hsplit, Finset.card_insert_of_notMem hxnot, Finset.card_union_of_disjoint hdisj]
  omega

/-- The open interval count is a difference of cached ranks. The final
subtraction removes x; the strict upper rank already excludes y. -/
theorem countExec_eq_rank_sub (n : ℕ) {x y : ℚ}
    (hx : x ∈ fareyFinset n) (hxy : x < y) :
    countExec n x y = fareyRank n y - fareyRank n x - 1 := by
  have h := card_openInterval_add_rank (fareyFinset n) hx hxy
  unfold countExec fareyRank
  omega

theorem betweenCount_eq_rank_sub (n : ℕ) {x y : ℚ}
    (hx : IsFarey n x) (hxy : x < y) :
    betweenCount n x y = fareyRank n y - fareyRank n x - 1 := by
  rw [← countExec_eq]
  exact countExec_eq_rank_sub n ((mem_fareyFinset n x).mpr hx) hxy

/-- Store each rank once, before considering pairs of endpoints. -/
def rankedFarey (n : ℕ) : Finset (ℚ × ℕ) :=
  (fareyFinset n).image (fun q => (q, fareyRank n q))

theorem mem_rankedFarey (n : ℕ) (p : ℚ × ℕ) :
    p ∈ rankedFarey n ↔ p.1 ∈ fareyFinset n ∧ p.2 = fareyRank n p.1 := by
  rcases p with ⟨q, r⟩
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp h
    have heq : a = q := congrArg Prod.fst he
    subst a
    exact ⟨ha, (congrArg Prod.snd he).symm⟩
  · rintro ⟨hq, hr⟩
    exact Finset.mem_image.mpr ⟨q, hq, Prod.ext rfl hr.symm⟩

/-- Exact candidate counts using cached ranks. Both endpoint comparisons
in badPair are kept unchanged from the independent exact reduction. -/
def rankedBadCounts (n : ℕ) : Finset ℕ :=
  ((rankedFarey n ×ˢ rankedFarey n).filter
    (fun p => badPair p.1.1 p.2.1)).image
      (fun p => p.2.2 - p.1.2 - 1)

theorem rankedBadCounts_eq (n : ℕ) : rankedBadCounts n = badCounts n := by
  ext k
  constructor
  · intro hk
    obtain ⟨⟨⟨x, i⟩, ⟨y, j⟩⟩, hp, he⟩ := Finset.mem_image.mp hk
    obtain ⟨hmem, hbad⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hmem
    obtain ⟨hx, hi⟩ := (mem_rankedFarey n (x, i)).mp hx
    obtain ⟨hy, hj⟩ := (mem_rankedFarey n (y, j)).mp hy
    dsimp only at hi hj he
    rw [hi, hj] at he
    apply Finset.mem_image.mpr
    refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hbad⟩, ?_⟩
    exact (countExec_eq_rank_sub n hx hbad.1).trans he
  · intro hk
    obtain ⟨⟨x, y⟩, hp, he⟩ := Finset.mem_image.mp hk
    obtain ⟨hmem, hbad⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hmem
    apply Finset.mem_image.mpr
    refine ⟨((x, fareyRank n x), (y, fareyRank n y)), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(mem_rankedFarey n _).mpr ⟨hx, rfl⟩,
          (mem_rankedFarey n _).mpr ⟨hy, rfl⟩⟩, hbad⟩
    · exact (countExec_eq_rank_sub n hx hbad.1).symm.trans he

def rankedCertificate (n : ℕ) : Prop :=
  (∀ k ∈ rankedBadCounts n, expected n ≤ k) ∧ expected n ∈ rankedBadCounts n

instance (n : ℕ) : Decidable (rankedCertificate n) := by
  unfold rankedCertificate
  infer_instance

theorem rankedCertificate_iff (n : ℕ) : rankedCertificate n ↔ finiteCertificate n := by
  simp only [rankedCertificate, finiteCertificate, rankedBadCounts_eq]

theorem rankedCertificate_sound (n : ℕ) (hn : 4 ≤ n)
    (h : rankedCertificate n) : f n = expected n :=
  finiteCertificate_sound n hn ((rankedCertificate_iff n).mp h)

#print axioms card_openInterval_add_rank
#print axioms countExec_eq_rank_sub
#print axioms betweenCount_eq_rank_sub
#print axioms mem_rankedFarey
#print axioms rankedBadCounts_eq
#print axioms rankedCertificate_iff
#print axioms rankedCertificate_sound

end Erdos1005Exact
