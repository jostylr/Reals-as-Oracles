import MedianConvex.Bracketing

/-!
# Lines and products (Proposition 3.1 and Section 5 of `median-convex.tex`)
-/

namespace MedianConvex

open Set

/-! ### Lines -/

section Line

variable {Q : Type*} [LinearOrder Q]

/-- The median of a linear order: the middle of three points. -/
def lineMed (a b c : Q) : Q := max (min a b) (min (max a b) c)

/-- A linear order is a median algebra. -/
@[reducible] def lineMedianAlgebra (Q : Type*) [LinearOrder Q] : MedianAlgebra Q where
  med := lineMed
  med_self a b := by unfold lineMed; grind
  med_comm12 a b c := by unfold lineMed; grind
  med_comm23 a b c := by unfold lineMed; grind
  med_dist a b c d e := by unfold lineMed; grind

attribute [local instance] lineMedianAlgebra

theorem line_med_def (a b c : Q) : med a b c = lineMed a b c := rfl

/-- In a line, the interval `a ∣ b` is the inclusive interval between `a` and `b`. -/
theorem line_seg (a b : Q) : seg a b = uIcc a b := by
  ext c
  rw [mem_seg, line_med_def, mem_uIcc]
  unfold lineMed
  grind

/-- The key step of Proposition 3.1: in a line, the projection of an interval `G` onto `c ∣ d`
is all of `c ∣ d` exactly when `G` contains both `c` and `d`. -/
theorem line_image_eq_seg_iff {G : Set Q} (hG : IsSeg G) {c d : Q} (hcd : c ≠ d) :
    med c d '' G = seg c d ↔ c ∈ G ∧ d ∈ G := by
  constructor
  · intro h
    have hc : c ∈ med c d '' G := h ▸ left_mem_seg c d
    have hd : d ∈ med c d '' G := h ▸ right_mem_seg c d
    obtain ⟨t, ht, htc⟩ := hc
    obtain ⟨t', ht', htd⟩ := hd
    obtain ⟨u, v, rfl⟩ := hG
    rw [line_seg, mem_uIcc] at ht ht'
    rw [line_seg, mem_uIcc, mem_uIcc]
    rw [line_med_def] at htc htd
    unfold lineMed at htc htd
    clear h
    grind
  · rintro ⟨hc, hd⟩
    exact image_eq_seg hG ⟨c, hc, by simp⟩ ⟨d, hd, by simp⟩

/-- Proposition 3.1: in a line, the bracketing families of this paper are those of the
relations paper: nonempty families of pairwise intersecting intervals such that no two
distinct points lie in every member. -/
theorem line_isBracketing_iff {F : Set (Set Q)} :
    IsBracketing F ↔ F.Nonempty ∧ (∀ I ∈ F, IsSeg I) ∧ PairwiseMeet F ∧
      ∀ c d : Q, c ≠ d → ∃ G ∈ F, ¬ (c ∈ G ∧ d ∈ G) := by
  constructor
  · intro h
    refine ⟨h.nonempty, h.isSeg, h.meet, fun c d hcd => ?_⟩
    obtain ⟨G, hG, hne⟩ := h.narrow c d hcd
    exact ⟨G, hG, fun hcd' => hne ((line_image_eq_seg_iff (h.isSeg G hG) hcd).2 hcd')⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, fun c d hcd => ?_⟩
    obtain ⟨G, hG, hne⟩ := h4 c d hcd
    exact ⟨G, hG, fun h => hne ((line_image_eq_seg_iff (h2 G hG) hcd).1 h)⟩

end Line

/-! ### Products -/

section Product

variable {M N : Type*} [MedianAlgebra M] [MedianAlgebra N]

/-- The product of two median algebras, with the median taken in each coordinate. -/
instance : MedianAlgebra (M × N) where
  med a b c := (med a.1 b.1 c.1, med a.2 b.2 c.2)
  med_self a b := by simp
  med_comm12 a b c := by rw [med_comm12 a.1, med_comm12 a.2]
  med_comm23 a b c := by rw [med_comm23 a.1, med_comm23 a.2]
  med_dist a b c d e := by
    simp only [MedianAlgebra.med_dist]

theorem prod_med (a b c : M × N) : med a b c = (med a.1 b.1 c.1, med a.2 b.2 c.2) := rfl

/-- An interval of a product is the product of the intervals. -/
theorem prod_seg (a b : M × N) : seg a b = seg a.1 b.1 ×ˢ seg a.2 b.2 := by
  ext c
  simp only [mem_seg, prod_med, mem_prod, Prod.ext_iff]

theorem isSeg_prod {I : Set M} {J : Set N} (hI : IsSeg I) (hJ : IsSeg J) : IsSeg (I ×ˢ J) := by
  obtain ⟨a, b, rfl⟩ := hI
  obtain ⟨c, d, rfl⟩ := hJ
  exact ⟨(a, c), (b, d), (prod_seg (a, c) (b, d)).symm⟩

theorem exists_factors {K : Set (M × N)} (hK : IsSeg K) :
    ∃ I J, IsSeg I ∧ IsSeg J ∧ K = I ×ˢ J := by
  obtain ⟨a, b, rfl⟩ := hK
  exact ⟨_, _, isSeg_seg _ _, isSeg_seg _ _, prod_seg a b⟩

/-- The projection of a product is the product of the projections. -/
theorem prod_image (c d : M × N) (I : Set M) (J : Set N) :
    med c d '' (I ×ˢ J) = (med c.1 d.1 '' I) ×ˢ (med c.2 d.2 '' J) := by
  ext ⟨u, v⟩
  constructor
  · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, h⟩
    rw [prod_med, Prod.ext_iff] at h
    exact ⟨⟨s, hs, h.1⟩, ⟨t, ht, h.2⟩⟩
  · rintro ⟨⟨s, hs, rfl⟩, ⟨t, ht, rfl⟩⟩
    exact ⟨(s, t), ⟨hs, ht⟩, rfl⟩

omit [MedianAlgebra M] [MedianAlgebra N] in
theorem prod_inter_nonempty {I I' : Set M} {J J' : Set N} :
    ((I ×ˢ J) ∩ (I' ×ˢ J')).Nonempty ↔ (I ∩ I').Nonempty ∧ (J ∩ J').Nonempty := by
  rw [prod_inter_prod, prod_nonempty_iff]

/-- `x₁ × x₂`: the products of an `x₁`-interval and an `x₂`-interval. -/
def prodRel (x : Set (Set M)) (y : Set (Set N)) : Set (Set (M × N)) :=
  {K | ∃ I ∈ x, ∃ J ∈ y, K = I ×ˢ J}

theorem prodRel_isBracketing {x : Set (Set M)} {y : Set (Set N)} (hx : IsBracketing x)
    (hy : IsBracketing y) : IsBracketing (prodRel x y) where
  nonempty := by
    obtain ⟨I, hI⟩ := hx.nonempty
    obtain ⟨J, hJ⟩ := hy.nonempty
    exact ⟨_, I, hI, J, hJ, rfl⟩
  isSeg := by
    rintro _ ⟨I, hI, J, hJ, rfl⟩
    exact isSeg_prod (hx.isSeg I hI) (hy.isSeg J hJ)
  meet := by
    rintro _ ⟨I, hI, J, hJ, rfl⟩ _ ⟨I', hI', J', hJ', rfl⟩
    exact prod_inter_nonempty.2 ⟨hx.meet I hI I' hI', hy.meet J hJ J' hJ'⟩
  narrow := by
    intro c d hcd
    obtain ⟨I₀, hI₀⟩ := hx.nonempty
    obtain ⟨J₀, hJ₀⟩ := hy.nonempty
    have hne : ∀ (I : Set M) (J : Set N), I ∈ x → J ∈ y →
        (med c d '' (I ×ˢ J)).Nonempty := fun I J hI hJ =>
      ((hx.isSeg I hI).nonempty.prod (hy.isSeg J hJ).nonempty).image _
    by_cases h1 : c.1 = d.1
    · have h2 : c.2 ≠ d.2 := fun h2 => hcd (Prod.ext h1 h2)
      obtain ⟨J, hJ, hJne⟩ := hy.narrow _ _ h2
      refine ⟨_, ⟨I₀, hI₀, J, hJ, rfl⟩, fun h => hJne ?_⟩
      have hn := hne I₀ J hI₀ hJ
      rw [prod_image, prod_seg] at h
      rw [prod_image] at hn
      exact ((prod_eq_prod_iff_of_nonempty hn).1 h).2
    · obtain ⟨I, hI, hIne⟩ := hx.narrow _ _ h1
      refine ⟨_, ⟨I, hI, J₀, hJ₀, rfl⟩, fun h => hIne ?_⟩
      have hn := hne I J₀ hI hJ₀
      rw [prod_image, prod_seg] at h
      rw [prod_image] at hn
      exact ((prod_eq_prod_iff_of_nonempty hn).1 h).1

/-- Theorem 2 (Products), first half: a product of relations is a relation. -/
theorem prodRel_isRelation {x : Set (Set M)} {y : Set (Set N)} (hx : IsRelation x)
    (hy : IsRelation y) : IsRelation (prodRel x y) := by
  have hb := prodRel_isBracketing hx.1 hy.1
  have : gen (prodRel x y) = prodRel x y := by
    apply Subset.antisymm _ (subset_gen hb)
    rintro K ⟨hK, hmeet⟩
    obtain ⟨I, J, hI, hJ, rfl⟩ := exists_factors hK
    obtain ⟨I₀, hI₀⟩ := hx.1.nonempty
    obtain ⟨J₀, hJ₀⟩ := hy.1.nonempty
    refine ⟨I, hx.mem_iff.2 ⟨hI, fun I' hI' => ?_⟩, J, hy.mem_iff.2 ⟨hJ, fun J' hJ' => ?_⟩, rfl⟩
    · exact (prod_inter_nonempty.1 (hmeet _ ⟨I', hI', J₀, hJ₀, rfl⟩)).1
    · exact (prod_inter_nonempty.1 (hmeet _ ⟨I₀, hI₀, J', hJ', rfl⟩)).2
  rw [← this]
  exact gen_isRelation hb

/-- Theorem 2 (Products), second half: every relation of a product is a product of
relations. -/
theorem exists_prodRel {z : Set (Set (M × N))} (hz : IsRelation z) :
    ∃ x y, IsRelation x ∧ IsRelation y ∧ z = prodRel x y := by
  let F₁ : Set (Set M) := {I | IsSeg I ∧ ∃ J, IsSeg J ∧ I ×ˢ J ∈ z}
  let F₂ : Set (Set N) := {J | IsSeg J ∧ ∃ I, IsSeg I ∧ I ×ˢ J ∈ z}
  obtain ⟨K₀, hK₀⟩ := hz.1.nonempty
  obtain ⟨I₀, J₀, hI₀, hJ₀, rfl⟩ := exists_factors (hz.1.isSeg _ hK₀)
  obtain ⟨p₁, -⟩ := hI₀.nonempty
  obtain ⟨p₂, -⟩ := hJ₀.nonempty
  have hF₁ : IsBracketing F₁ :=
    { nonempty := ⟨I₀, hI₀, J₀, hJ₀, hK₀⟩
      isSeg := fun I hI => hI.1
      meet := by
        rintro I ⟨_, J, _, hIJ⟩ I' ⟨_, J', _, hIJ'⟩
        exact (prod_inter_nonempty.1 (hz.1.meet _ hIJ _ hIJ')).1
      narrow := by
        intro c d hcd
        obtain ⟨K, hK, hKne⟩ := hz.1.narrow (c, p₂) (d, p₂) (fun h => hcd (Prod.ext_iff.1 h).1)
        obtain ⟨I, J, hI, hJ, rfl⟩ := exists_factors (hz.1.isSeg _ hK)
        refine ⟨I, ⟨hI, J, hJ, hK⟩, fun h => hKne ?_⟩
        rw [prod_image, prod_seg, h]
        simp only [seg_self]
        congr 1
        ext q
        simp only [mem_image, mem_singleton_iff, med_self]
        exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨_, hJ.nonempty.some_mem, h.symm⟩⟩ }
  have hF₂ : IsBracketing F₂ :=
    { nonempty := ⟨J₀, hJ₀, I₀, hI₀, hK₀⟩
      isSeg := fun J hJ => hJ.1
      meet := by
        rintro J ⟨_, I, _, hIJ⟩ J' ⟨_, I', _, hIJ'⟩
        exact (prod_inter_nonempty.1 (hz.1.meet _ hIJ _ hIJ')).2
      narrow := by
        intro c d hcd
        obtain ⟨K, hK, hKne⟩ := hz.1.narrow (p₁, c) (p₁, d) (fun h => hcd (Prod.ext_iff.1 h).2)
        obtain ⟨I, J, hI, hJ, rfl⟩ := exists_factors (hz.1.isSeg _ hK)
        refine ⟨J, ⟨hJ, I, hI, hK⟩, fun h => hKne ?_⟩
        rw [prod_image, prod_seg, h]
        simp only [seg_self]
        congr 1
        ext q
        simp only [mem_image, mem_singleton_iff, med_self]
        exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨_, hI.nonempty.some_mem, h.symm⟩⟩ }
  refine ⟨gen F₁, gen F₂, gen_isRelation hF₁, gen_isRelation hF₂, ?_⟩
  have hsub : z ⊆ prodRel (gen F₁) (gen F₂) := by
    intro K hK
    obtain ⟨I, J, hI, hJ, rfl⟩ := exists_factors (hz.1.isSeg _ hK)
    exact ⟨I, subset_gen hF₁ ⟨hI, J, hJ, hK⟩, J, subset_gen hF₂ ⟨hJ, I, hI, hK⟩, rfl⟩
  exact Subset.antisymm hsub
    (hz.2 _ (prodRel_isBracketing (gen_isBracketing hF₁) (gen_isBracketing hF₂)) hsub)

/-- Theorem 2 (Products): the factors are determined by the product. -/
theorem prodRel_injective {x x' : Set (Set M)} {y y' : Set (Set N)} (hx : IsRelation x)
    (hy : IsRelation y) (hx' : IsRelation x') (hy' : IsRelation y')
    (h : prodRel x y = prodRel x' y') : x = x' ∧ y = y' := by
  have key : ∀ {x x' : Set (Set M)} {y y' : Set (Set N)}, IsRelation x → IsRelation y →
      prodRel x y ⊆ prodRel x' y' → x ⊆ x' ∧ y ⊆ y' := by
    intro x x' y y' hx hy h
    obtain ⟨I₀, hI₀⟩ := hx.1.nonempty
    obtain ⟨J₀, hJ₀⟩ := hy.1.nonempty
    constructor
    · intro I hI
      obtain ⟨I', hI', J', hJ', heq⟩ := h ⟨I, hI, J₀, hJ₀, rfl⟩
      have hn := (hx.1.isSeg I hI).nonempty.prod (hy.1.isSeg J₀ hJ₀).nonempty
      rw [((prod_eq_prod_iff_of_nonempty hn).1 heq).1]
      exact hI'
    · intro J hJ
      obtain ⟨I', hI', J', hJ', heq⟩ := h ⟨I₀, hI₀, J, hJ, rfl⟩
      have hn := (hx.1.isSeg I₀ hI₀).nonempty.prod (hy.1.isSeg J hJ).nonempty
      rw [((prod_eq_prod_iff_of_nonempty hn).1 heq).2]
      exact hJ'
  have h1 := key hx hy h.subset
  have h2 := key hx' hy' h.symm.subset
  exact ⟨Subset.antisymm h1.1 h2.1, Subset.antisymm h1.2 h2.2⟩

/-- Theorem 2 (Products): the product of `p̂` and `q̂` is the relation of `(p, q)`. -/
theorem prodRel_point (p : M) (q : N) : prodRel (point p) (point q) = point (p, q) := by
  ext K
  constructor
  · rintro ⟨I, ⟨hI, hp⟩, J, ⟨hJ, hq⟩, rfl⟩
    exact ⟨isSeg_prod hI hJ, hp, hq⟩
  · rintro ⟨hK, hpq⟩
    obtain ⟨I, J, hI, hJ, rfl⟩ := exists_factors hK
    exact ⟨I, ⟨hI, hpq.1⟩, J, ⟨hJ, hpq.2⟩, rfl⟩

/-- The example of Section 2: in `ℚ²` the median of three points need not be one of them. -/
example : (lineMed (0 : ℚ) 1 2, lineMed (0 : ℚ) 2 1) = ((1 : ℚ), (1 : ℚ)) := by
  simp [lineMed]

end Product

end MedianConvex
