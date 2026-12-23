import MedianConvex.Products
import MedianConvex.Polytopes

/-!
# Products of any number of factors, boxes and polytopes
(Theorem 2, Corollary 5.1 and the comparison of the two completions of `ℚⁿ`)
-/

namespace MedianConvex

open Set

/-! ### Theorem 2 for a family of factors -/

section Pi

variable {ι : Type*} {M : ι → Type*} [∀ i, MedianAlgebra (M i)]

/-- The product of median algebras, with the median taken in each coordinate. -/
instance piMedianAlgebra : MedianAlgebra (∀ i, M i) where
  med a b c := fun i => med (a i) (b i) (c i)
  med_self a b := by funext i; simp
  med_comm12 a b c := by funext i; exact med_comm12 _ _ _
  med_comm23 a b c := by funext i; exact med_comm23 _ _ _
  med_dist a b c d e := by funext i; exact MedianAlgebra.med_dist _ _ _ _ _

theorem pi_med (a b c : ∀ i, M i) (i : ι) : med a b c i = med (a i) (b i) (c i) := rfl

theorem pi_seg (a b : ∀ i, M i) : seg a b = univ.pi fun i => seg (a i) (b i) := by
  ext c
  simp only [mem_seg, mem_univ_pi, funext_iff, pi_med]

theorem isSeg_pi {I : ∀ i, Set (M i)} (h : ∀ i, IsSeg (I i)) : IsSeg (univ.pi I) := by
  choose a b hab using h
  exact ⟨a, b, by rw [pi_seg]; congr 1; funext i; exact hab i⟩

theorem exists_pi_factors {K : Set (∀ i, M i)} (hK : IsSeg K) :
    ∃ I : ∀ i, Set (M i), (∀ i, IsSeg (I i)) ∧ K = univ.pi I := by
  obtain ⟨a, b, rfl⟩ := hK
  exact ⟨_, fun i => isSeg_seg _ _, pi_seg a b⟩

theorem pi_image (c d : ∀ i, M i) (I : ∀ i, Set (M i)) :
    med c d '' univ.pi I = univ.pi fun i => med (c i) (d i) '' I i := by
  ext u
  constructor
  · rintro ⟨s, hs, rfl⟩ i _; exact ⟨s i, hs i (mem_univ i), rfl⟩
  · intro hu
    choose s hs h using fun i => hu i (mem_univ i)
    exact ⟨s, fun i _ => hs i, funext h⟩

omit [∀ i, MedianAlgebra (M i)] in
theorem pi_inter_nonempty {I J : ∀ i, Set (M i)} :
    (univ.pi I ∩ univ.pi J).Nonempty ↔ ∀ i, (I i ∩ J i).Nonempty := by
  rw [← pi_inter_distrib, univ_pi_nonempty_iff]

omit [∀ i, MedianAlgebra (M i)] in
theorem pi_factor_eq {I J : ∀ i, Set (M i)} (hn : (univ.pi I).Nonempty) (h : univ.pi I = univ.pi J)
    (i : ι) : I i = J i := by
  rw [← eval_image_univ_pi hn, h, eval_image_univ_pi (h ▸ hn)]

/-- The products of members of the `x i`. -/
def piRel (x : ∀ i, Set (Set (M i))) : Set (Set (∀ i, M i)) :=
  {K | ∃ I : ∀ i, Set (M i), (∀ i, I i ∈ x i) ∧ K = univ.pi I}

theorem piRel_isBracketing {x : ∀ i, Set (Set (M i))} (hx : ∀ i, IsBracketing (x i)) :
    IsBracketing (piRel x) where
  nonempty := by
    choose I hI using fun i => (hx i).nonempty
    exact ⟨_, I, hI, rfl⟩
  isSeg := by rintro _ ⟨I, hI, rfl⟩; exact isSeg_pi fun i => (hx i).isSeg _ (hI i)
  meet := by
    rintro _ ⟨I, hI, rfl⟩ _ ⟨J, hJ, rfl⟩
    exact pi_inter_nonempty.2 fun i => (hx i).meet _ (hI i) _ (hJ i)
  narrow := by
    classical
    intro c d hcd
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hcd
    obtain ⟨G, hG, hne⟩ := (hx i).narrow _ _ hi
    choose I hI using fun i => (hx i).nonempty
    have hmem : ∀ j, Function.update I i G j ∈ x j := fun j => by
      by_cases h : j = i
      · subst h; simpa using hG
      · simpa [Function.update_of_ne h] using hI j
    refine ⟨_, ⟨_, hmem, rfl⟩, fun h => hne ?_⟩
    rw [pi_image, pi_seg] at h
    have := pi_factor_eq (univ_pi_nonempty_iff.2 fun j => ((hx j).isSeg _ (hmem j)).nonempty.image _) h i
    simpa using this

/-- Theorem 2 (Products), any number of factors: a product of relations is a relation. -/
theorem piRel_isRelation {x : ∀ i, Set (Set (M i))} (hx : ∀ i, IsRelation (x i)) :
    IsRelation (piRel x) := by
  classical
  have hb := piRel_isBracketing fun i => (hx i).1
  have : gen (piRel x) = piRel x := by
    apply Subset.antisymm _ (subset_gen hb)
    rintro K ⟨hK, hmeet⟩
    obtain ⟨J, hJ, rfl⟩ := exists_pi_factors hK
    choose I hI using fun i => (hx i).1.nonempty
    refine ⟨J, fun i => (hx i).mem_iff.2 ⟨hJ i, fun G hG => ?_⟩, rfl⟩
    have hmem : ∀ j, Function.update I i G j ∈ x j := fun j => by
      by_cases h : j = i
      · subst h; simpa using hG
      · simpa [Function.update_of_ne h] using hI j
    simpa using pi_inter_nonempty.1 (hmeet _ ⟨_, hmem, rfl⟩) i
  rw [← this]
  exact gen_isRelation hb

/-- Theorem 2 (Products): every relation of a product is a product of relations. -/
theorem exists_piRel {z : Set (Set (∀ i, M i))} (hz : IsRelation z) :
    ∃ x : ∀ i, Set (Set (M i)), (∀ i, IsRelation (x i)) ∧ z = piRel x := by
  classical
  let F : ∀ i, Set (Set (M i)) := fun i =>
    {G | ∃ I : ∀ j, Set (M j), (∀ j, IsSeg (I j)) ∧ univ.pi I ∈ z ∧ G = I i}
  have hfac : ∀ K ∈ z, ∃ I : ∀ j, Set (M j), (∀ j, IsSeg (I j)) ∧ K = univ.pi I := fun K hK =>
    exists_pi_factors (hz.1.isSeg K hK)
  obtain ⟨K₀, hK₀⟩ := hz.1.nonempty
  obtain ⟨I₀, hI₀, rfl⟩ := hfac K₀ hK₀
  choose p hp using fun i => (hI₀ i).nonempty
  have hF : ∀ i, IsBracketing (F i) := fun i =>
    { nonempty := ⟨_, I₀, hI₀, hK₀, rfl⟩
      isSeg := by rintro _ ⟨I, hI, _, rfl⟩; exact hI i
      meet := by
        rintro _ ⟨I, _, hI, rfl⟩ _ ⟨J, _, hJ, rfl⟩
        exact pi_inter_nonempty.1 (hz.1.meet _ hI _ hJ) i
      narrow := by
        intro c d hcd
        obtain ⟨K, hK, hne⟩ := hz.1.narrow (Function.update p i c) (Function.update p i d)
          fun h => hcd (by simpa using congrFun h i)
        obtain ⟨I, hI, rfl⟩ := hfac K hK
        refine ⟨I i, ⟨I, hI, hK, rfl⟩, fun h => hne ?_⟩
        rw [pi_image, pi_seg]
        congr 1
        funext j
        by_cases hj : j = i
        · subst hj; simpa using h
        · simp only [Function.update_of_ne hj, seg_self]
          ext q
          simp only [mem_image, mem_singleton_iff, med_self]
          exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨_, (hI j).nonempty.some_mem, h.symm⟩⟩ }
  refine ⟨fun i => gen (F i), fun i => gen_isRelation (hF i), ?_⟩
  have hsub : z ⊆ piRel fun i => gen (F i) := by
    intro K hK
    obtain ⟨I, hI, rfl⟩ := hfac K hK
    exact ⟨I, fun i => subset_gen (hF i) ⟨I, hI, hK, rfl⟩, rfl⟩
  exact Subset.antisymm hsub (hz.2 _ (piRel_isBracketing fun i => gen_isBracketing (hF i)) hsub)

/-- Theorem 2 (Products): the factors are determined by the product. -/
theorem piRel_injective {x y : ∀ i, Set (Set (M i))} (hx : ∀ i, IsRelation (x i))
    (hy : ∀ i, IsRelation (y i)) (h : piRel x = piRel y) : x = y := by
  classical
  have key : ∀ {x y : ∀ i, Set (Set (M i))}, (∀ i, IsRelation (x i)) → piRel x ⊆ piRel y →
      ∀ i, x i ⊆ y i := by
    intro x y hx h i G hG
    choose I hI using fun i => (hx i).1.nonempty
    have hmem : ∀ j, Function.update I i G j ∈ x j := fun j => by
      by_cases h : j = i
      · subst h; simpa using hG
      · simpa [Function.update_of_ne h] using hI j
    obtain ⟨J, hJ, e⟩ := h ⟨_, hmem, rfl⟩
    have := pi_factor_eq (univ_pi_nonempty_iff.2 fun j => ((hx j).1.isSeg _ (hmem j)).nonempty) e i
    rw [Function.update_self] at this
    exact this ▸ hJ i
  funext i
  exact Subset.antisymm (key hx h.subset i) (key hy h.symm.subset i)

/-- Theorem 2 (Products): the product of the `p̂ᵢ` is `p̂`. -/
theorem piRel_point (p : ∀ i, M i) : piRel (fun i => point (p i)) = point p := by
  ext K
  constructor
  · rintro ⟨I, hI, rfl⟩
    exact ⟨isSeg_pi fun i => (hI i).1, fun i _ => (hI i).2⟩
  · rintro ⟨hK, hp⟩
    obtain ⟨I, hI, rfl⟩ := exists_pi_factors hK
    exact ⟨I, fun i => ⟨hI i, hp i (mem_univ i)⟩, rfl⟩

end Pi

/-! ### Corollary 5.1: complete lines -/

section Complete

/-- On a line with the least upper bound property every relation is rooted. -/
theorem line_rooted {Q : Type*} [ConditionallyCompleteLinearOrder Q] :
    letI := lineMedianAlgebra Q
    ∀ x : Set (Set Q), IsRelation x → ∃ p, x = point p := by
  let _ := lineMedianAlgebra Q
  intro x hx
  have hform : ∀ I ∈ x, ∃ l r, l ≤ r ∧ I = Icc l r := fun I hI => by
    obtain ⟨a, b, rfl⟩ := hx.1.isSeg I hI
    exact ⟨_, _, inf_le_sup, line_seg a b⟩
  let A : Set Q := {l | ∃ r, l ≤ r ∧ Icc l r ∈ x}
  have hAB : ∀ l ∈ A, ∀ l' r', Icc l' r' ∈ x → l ≤ r' := by
    rintro l ⟨r, _, h⟩ l' r' h'
    obtain ⟨p, hp, hp'⟩ := hx.1.meet _ h _ h'
    exact hp.1.trans hp'.2
  obtain ⟨I₀, hI₀⟩ := hx.1.nonempty
  obtain ⟨l₀, r₀, h₀, rfl⟩ := hform I₀ hI₀
  refine ⟨sSup A, hx.singleton_mem_iff.1 (hx.singleton_mem_iff_forall.2 fun I hI => ?_)⟩
  obtain ⟨l, r, hlr, rfl⟩ := hform I hI
  exact ⟨le_csSup ⟨r₀, fun l hl => hAB l hl _ _ hI₀⟩ ⟨r, hlr, hI⟩,
    csSup_le ⟨l₀, r₀, h₀, hI₀⟩ fun l' hl' => hAB l' hl' _ _ hI⟩

/-- Corollary 5.1, last part: a product of lines with the least upper bound property is complete:
all of its relations are rooted. -/
theorem product_complete {ι : Type*} {Q : ι → Type*} [∀ i, ConditionallyCompleteLinearOrder (Q i)] :
    letI := fun i => lineMedianAlgebra (Q i)
    ∀ x : Set (Set (∀ i, Q i)), IsRelation x → ∃ p, x = point p := by
  let _ := fun i => lineMedianAlgebra (Q i)
  intro x hx
  obtain ⟨y, hy, rfl⟩ := exists_piRel hx
  choose p hp using fun i => line_rooted (y i) (hy i)
  exact ⟨p, by rw [← piRel_point]; congr 1; funext i; exact hp i⟩

end Complete

/-! ### Corollary 5.1: the boxes of `ℚⁿ` -/

section Boxes

variable {ι : Type*} [Fintype ι]

local instance ratMedian : MedianAlgebra ℚ := lineMedianAlgebra ℚ

omit [Fintype ι] in
theorem isSeg_box_iff {A : Set (ι → ℚ)} : IsSeg A ↔ ∃ l r, l ≤ r ∧ A = Icc l r := by
  constructor
  · rintro ⟨a, b, rfl⟩
    refine ⟨a ⊓ b, a ⊔ b, inf_le_sup, ?_⟩
    rw [pi_seg, ← pi_univ_Icc]
    congr 1
    funext i
    exact line_seg _ _
  · rintro ⟨l, r, h, rfl⟩
    refine ⟨l, r, ?_⟩
    rw [pi_seg, ← pi_univ_Icc]
    congr 1
    funext i
    rw [line_seg, uIcc_of_le (h i)]

/-- The boxes among the polytopes at `u` are the boxes of the relation of `u`. -/
theorem polysAt_boxes (u : ι → ℝ) : {A ∈ polysAt u | IsSeg A} = boxesAt u := by
  ext A
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨l, r, h, rfl⟩ := isSeg_box_iff.1 h2
    exact ⟨l, r, rfl, (box_mem_iff h).1 h1⟩
  · intro h
    refine ⟨boxesAt_subset u h, ?_⟩
    obtain ⟨l, r, rfl, h⟩ := h
    exact isSeg_box_iff.2 ⟨l, r, fun i => by exact_mod_cast (h i).1.trans (h i).2, rfl⟩

/-- The intervals of `ℚ` around a real number. -/
def lineAt (t : ℝ) : Set (Set ℚ) := {I | ∃ l r : ℚ, I = Icc l r ∧ (l : ℝ) ≤ t ∧ t ≤ r}

theorem isSeg_line_iff {I : Set ℚ} : IsSeg I ↔ ∃ l r, l ≤ r ∧ I = Icc l r := by
  constructor
  · rintro ⟨a, b, rfl⟩; exact ⟨_, _, inf_le_sup, line_seg a b⟩
  · rintro ⟨l, r, h, rfl⟩; exact ⟨l, r, by rw [line_seg, uIcc_of_le h]⟩

/-- Some interval around `t` avoids a given rational other than `t`. -/
theorem lineAt_avoid {t : ℝ} {p : ℚ} (hp : (p : ℝ) ≠ t) : ∃ I ∈ lineAt t, p ∉ I := by
  rcases lt_or_gt_of_ne hp with h | h
  · obtain ⟨l, h1, h2⟩ := exists_rat_btwn h
    obtain ⟨r, h3⟩ := exists_rat_gt t
    exact ⟨_, ⟨l, r, rfl, h2.le, h3.le⟩, fun h => (by exact_mod_cast h1 : p < l).not_ge h.1⟩
  · obtain ⟨r, h1, h2⟩ := exists_rat_btwn h
    obtain ⟨l, h3⟩ := exists_rat_lt t
    exact ⟨_, ⟨l, r, rfl, h3.le, h1.le⟩, fun h => (by exact_mod_cast h2 : r < p).not_ge h.2⟩

theorem isBracketing_lineAt (t : ℝ) : IsBracketing (lineAt t) := by
  refine line_isBracketing_iff.2 ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨l, h1⟩ := exists_rat_lt t
    obtain ⟨r, h2⟩ := exists_rat_gt t
    exact ⟨_, l, r, rfl, h1.le, h2.le⟩
  · rintro _ ⟨l, r, rfl, h1, h2⟩
    exact isSeg_line_iff.2 ⟨l, r, by exact_mod_cast h1.trans h2, rfl⟩
  · rintro _ ⟨l, r, rfl, h1, h2⟩ _ ⟨l', r', rfl, h3, h4⟩
    have e1 : l ≤ r := by exact_mod_cast h1.trans h2
    have e2 : l' ≤ r := by exact_mod_cast h3.trans h2
    have e3 : l ≤ r' := by exact_mod_cast h1.trans h4
    have e4 : l' ≤ r' := by exact_mod_cast h3.trans h4
    exact ⟨max l l', ⟨le_max_left _ _, max_le e1 e2⟩, ⟨le_max_right _ _, max_le e3 e4⟩⟩
  · intro c d hcd
    by_cases h : (c : ℝ) = t
    · obtain ⟨I, hI, h1⟩ := lineAt_avoid (t := t) (p := d) fun h' => hcd (by exact_mod_cast h.trans h'.symm)
      exact ⟨I, hI, fun h => h1 h.2⟩
    · obtain ⟨I, hI, h1⟩ := lineAt_avoid h
      exact ⟨I, hI, fun h => h1 h.1⟩

theorem isRelation_lineAt (t : ℝ) : IsRelation (lineAt t) := by
  refine ⟨isBracketing_lineAt t, fun G hG h I hI => ?_⟩
  obtain ⟨l, r, _, rfl⟩ := isSeg_line_iff.1 (hG.isSeg I hI)
  refine ⟨l, r, rfl, ?_, ?_⟩
  · by_contra hc
    obtain ⟨r', h1, h2⟩ := exists_rat_btwn (not_le.1 hc)
    obtain ⟨l', h3⟩ := exists_rat_lt t
    obtain ⟨p, hp, hp'⟩ := hG.meet _ hI _ (h ⟨l', r', rfl, h3.le, h1.le⟩)
    exact (by exact_mod_cast h2 : r' < l).not_ge (hp.1.trans hp'.2)
  · by_contra hc
    obtain ⟨l', h1, h2⟩ := exists_rat_btwn (not_le.1 hc)
    obtain ⟨r', h3⟩ := exists_rat_gt t
    obtain ⟨p, hp, hp'⟩ := hG.meet _ hI _ (h ⟨l', r', rfl, h2.le, h3.le⟩)
    exact (by exact_mod_cast h1 : r < l').not_ge (hp'.1.trans hp.2)

theorem exists_lineAt {x : Set (Set ℚ)} (hx : IsRelation x) : ∃ t, x = lineAt t := by
  let A : Set ℝ := {a | ∃ l r : ℚ, a = l ∧ l ≤ r ∧ Icc l r ∈ x}
  have hAB : ∀ a ∈ A, ∀ l' r' : ℚ, Icc l' r' ∈ x → a ≤ r' := by
    rintro _ ⟨l, r, rfl, _, h⟩ l' r' h'
    obtain ⟨p, hp, hp'⟩ := hx.1.meet _ h _ h'
    exact_mod_cast hp.1.trans hp'.2
  obtain ⟨I₀, hI₀⟩ := hx.1.nonempty
  obtain ⟨l₀, r₀, h₀, rfl⟩ := isSeg_line_iff.1 (hx.1.isSeg _ hI₀)
  have hsub : x ⊆ lineAt (sSup A) := by
    intro I hI
    obtain ⟨l, r, hlr, rfl⟩ := isSeg_line_iff.1 (hx.1.isSeg _ hI)
    exact ⟨l, r, rfl, le_csSup ⟨r₀, fun a ha => hAB a ha _ _ hI₀⟩ ⟨l, r, rfl, hlr, hI⟩,
      csSup_le ⟨_, l₀, r₀, rfl, h₀, hI₀⟩ fun a ha => hAB a ha _ _ hI⟩
  exact ⟨_, hsub.antisymm (hx.2 _ (isBracketing_lineAt _) hsub)⟩

theorem lineAt_injective : Function.Injective lineAt := by
  have key : ∀ t t' : ℝ, lineAt t = lineAt t' → ¬ t < t' := by
    intro t t' h hlt
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt
    obtain ⟨l, h3⟩ := exists_rat_lt t
    have hlq : l ≤ q := by exact_mod_cast (h3.trans h1).le
    obtain ⟨l', r', e, _, h4⟩ : Icc l q ∈ lineAt t' := h ▸ ⟨l, q, rfl, h3.le, h1.le⟩
    rw [((Icc_eq_Icc_iff hlq).1 e).2] at h2
    exact h2.not_ge h4
  intro t t' h
  exact le_antisymm (not_lt.1 (key _ _ h.symm)) (not_lt.1 (key _ _ h))

omit [Fintype ι] in
/-- The boxes at `u` are the products of intervals around the coordinates of `u`. -/
theorem boxesAt_eq_piRel (u : ι → ℝ) : boxesAt u = piRel fun i => lineAt (u i) := by
  ext A
  constructor
  · rintro ⟨l, r, rfl, h⟩
    exact ⟨fun i => Icc (l i) (r i), fun i => ⟨l i, r i, rfl, h i⟩, (pi_univ_Icc l r).symm⟩
  · rintro ⟨I, hI, rfl⟩
    choose l r e h using hI
    refine ⟨l, r, ?_, h⟩
    rw [← pi_univ_Icc]; congr 1; funext i; exact e i

omit [Fintype ι] in
/-- Corollary 5.1: the relations of `ℚⁿ` with the coordinatewise median correspond to the points
of `ℝⁿ`, the relation of `u` being the set of boxes around `u`. -/
theorem box_relation_iff (x : Set (Set (ι → ℚ))) : IsRelation x ↔ ∃! u : ι → ℝ, x = boxesAt u := by
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := exists_piRel hx
    choose u hu using fun i => exists_lineAt (hy i)
    refine ⟨u, (by rw [boxesAt_eq_piRel]; congr 1; funext i; exact hu i : piRel y = boxesAt u), fun v hv => ?_⟩
    dsimp only at hv
    rw [boxesAt_eq_piRel] at hv
    have := piRel_injective hy (fun i => isRelation_lineAt (v i)) hv
    funext i
    exact lineAt_injective ((congrFun this i).symm.trans (hu i))
  · rintro ⟨u, rfl, _⟩
    rw [boxesAt_eq_piRel]
    exact piRel_isRelation fun i => isRelation_lineAt (u i)

/-- The comparison of the two completions of `ℚⁿ`: a relation of `ℚⁿ` as an affine space contains
exactly one relation of `ℚⁿ` as a median algebra, namely the set of its boxes. -/
theorem unique_box_relation {x : Set (Set (ι → ℚ))} (hx : (ratSpace ι).IsRelation x) :
    ∀ y : Set (Set (ι → ℚ)), (IsRelation y ∧ y ⊆ x) ↔ y = {A ∈ x | IsSeg A} := by
  obtain ⟨u, rfl, _⟩ := (isRelation_iff x).1 hx
  rw [polysAt_boxes]
  have hu : IsRelation (boxesAt u) := by
    rw [boxesAt_eq_piRel]; exact piRel_isRelation fun i => isRelation_lineAt (u i)
  intro y
  constructor
  · rintro ⟨hy, h⟩
    have hsub : y ⊆ boxesAt u := fun A hA => polysAt_boxes u ▸ ⟨h hA, hy.1.isSeg A hA⟩
    exact hsub.antisymm (hy.2 _ hu.1 hsub)
  · rintro rfl; exact ⟨hu, boxesAt_subset u⟩

/-- Taking the set of boxes is a bijection between the two completions. -/
theorem boxes_bijOn : BijOn (fun x : Set (Set (ι → ℚ)) => {A ∈ x | IsSeg A})
    {x | (ratSpace ι).IsRelation x} {y | IsRelation y} := by
  refine ⟨fun x hx => (((unique_box_relation hx) _).2 rfl).1, ?_, ?_⟩
  · intro x hx x' hx' h
    obtain ⟨u, rfl, _⟩ := (isRelation_iff x).1 hx
    obtain ⟨v, rfl, _⟩ := (isRelation_iff x').1 hx'
    dsimp only at h
    rw [polysAt_boxes, polysAt_boxes, boxesAt_eq_piRel, boxesAt_eq_piRel] at h
    have := piRel_injective (fun i => isRelation_lineAt (u i)) (fun i => isRelation_lineAt (v i)) h
    rw [show u = v from funext fun i => lineAt_injective (congrFun this i)]
  · intro y hy
    obtain ⟨u, rfl, _⟩ := (box_relation_iff y).1 hy
    exact ⟨polysAt u, isRelation_polysAt u, polysAt_boxes u⟩

end Boxes

end MedianConvex
