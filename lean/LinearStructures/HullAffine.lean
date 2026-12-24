import LinearStructures.Hulls
import LinearStructures.Carriers

/-!
# Hulls in rational affine space (Section 6 of `linear-structures.tex`)

Part (b) of Theorem 2 and Propositions 6.5 and 6.6.  The points are the members of a set `S` of
rational points, and the lines are the rational straight lines traced on `S`.
-/

namespace LinearStructures

open Set Topology Walls

variable {ι : Type*} [Fintype ι]

open Classical in
/-- The point of `S` with parameter `t` on a line, if there is one. -/
noncomputable def ptOf (S : Set (ι → ℚ)) [Nonempty S] (ℓ : FullLine ι) (t : ℝ) : S :=
  if h : ∃ p : S, rat p.1 = ℓ.γ t then h.choose else Classical.arbitrary _

omit [Fintype ι] in
theorem ptOf_spec {S : Set (ι → ℚ)} [Nonempty S] {ℓ : FullLine ι} {t : ℝ}
    (h : ∃ p : S, rat p.1 = ℓ.γ t) : rat (ptOf S ℓ t).1 = ℓ.γ t := by
  rw [ptOf, dite_eq_left h]; exact h.choose_spec

/-- The rational straight lines on a set `S` of rational points, as carriers. -/
noncomputable def affC (S : Set (ι → ℚ)) [Nonempty S] : Carriers S (FullLine ι) where
  T := fun ℓ => {t | ∃ p : S, rat p.1 = ℓ.γ t}
  γ := ptOf S
  inj := by
    intro ℓ s hs t ht h
    exact ℓ.injective ((ptOf_spec hs).symm.trans ((congrArg (fun p : S => rat p.1) h).trans
      (ptOf_spec ht)))
  meet := by
    rintro ℓ ℓ' h _ ⟨⟨s, hs, rfl⟩, ⟨s', hs', e⟩⟩ _ ⟨⟨t, ht, rfl⟩, ⟨t', ht', e'⟩⟩
    refine Subtype.ext (rat_injective (FullLine.meet h ⟨⟨s, (ptOf_spec hs).symm⟩, ⟨s', ?_⟩⟩
      ⟨⟨t, (ptOf_spec ht).symm⟩, ⟨t', ?_⟩⟩))
    · rw [← ptOf_spec hs', e]
    · rw [← ptOf_spec ht', e']

variable {S : Set (ι → ℚ)} [Nonempty S]

theorem affC_spec {ℓ : FullLine ι} {t : ℝ} (h : t ∈ (affC S).T ℓ) :
    rat ((affC S).γ ℓ t).1 = ℓ.γ t := ptOf_spec h

theorem affC_eq {ℓ : FullLine ι} {t : ℝ} {p : S} (h : rat p.1 = ℓ.γ t) :
    t ∈ (affC S).T ℓ ∧ (affC S).γ ℓ t = p :=
  ⟨⟨p, h⟩, Subtype.ext (rat_injective ((affC_spec ⟨p, h⟩).trans h.symm))⟩

/-- The rational straight lines on `S`. -/
noncomputable def affLines (S : Set (ι → ℚ)) [Nonempty S] : Set (Set S) := (affC S).lines

theorem FullLine.segment {ℓ : FullLine ι} {s t : ℝ} (h : s ≤ t) (r : ℝ) :
    ℓ.γ r ∈ segment ℝ (ℓ.γ s) (ℓ.γ t) ↔ r ∈ Icc s t := by
  have e : ℓ.γ = AffineMap.lineMap (rat ℓ.q) (rat ℓ.q + rat ℓ.d) := by
    ext x : 1
    simp [FullLine.γ, AffineMap.lineMap_apply, add_comm]
  rw [e, ← image_segment ℝ (AffineMap.lineMap (rat ℓ.q) (rat ℓ.q + rat ℓ.d) : ℝ →ᵃ[ℝ] (ι → ℝ)),
    ← e, ℓ.injective.mem_set_image, segment_eq_Icc h]

/-- The closed line between two points of `S` is the trace of the segment. -/
theorem joins_aff_iff {r : Set S} {a b : S} (hab : a ≠ b) :
    Joins (affLines S) r a b ↔ r = {p | rat p.1 ∈ segment ℝ (rat a.1) (rat b.1)} := by
  have hd : b.1 - a.1 ≠ 0 := sub_ne_zero.2 fun h => hab (Subtype.ext h.symm)
  have key : ∀ {r : Set S} {a b : S}, Joins (affLines S) r a b →
      r = {p | rat p.1 ∈ segment ℝ (rat a.1) (rat b.1)} := by
    rintro r a b ⟨⟨ℓ, M, hM, rfl⟩, ⟨s, hs, rfl⟩, ⟨t, ht, rfl⟩, hne, h⟩
    wlog hst : s < t generalizing s t
    · have hts : t < s := lt_of_le_of_ne (not_lt.1 hst) fun e => hne (by rw [e])
      rw [segment_symm]
      exact this t ht s hs hne.symm (by rw [between_comm]; exact h) hts
    have h' := h.trans (Carriers.between_eq hM hs ht hst)
    ext p
    rw [mem_ofPred_eq, affC_spec (hM.sub hs), affC_spec (hM.sub ht), h']
    constructor
    · rintro ⟨r, ⟨hr, hrM⟩, rfl⟩
      rw [mem_ofPred_eq, affC_spec (hM.sub hrM)]; exact (FullLine.segment hst.le r).2 hr
    · intro hp
      have : rat p.1 ∈ range ℓ.γ := by
        rw [← ℓ.eq_range]
        obtain ⟨q, d, _, e⟩ := ℓ.2
        have e' := ℓ.eq_range
        rw [e']
        obtain ⟨x, y, hx, hy, hxy, h⟩ := hp
        refine ⟨x * s + y * t, ?_⟩
        rw [← h]
        ext i
        simp only [FullLine.γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (-(rat ℓ.q i)) * hxy
      obtain ⟨r, hr⟩ := this
      rw [mem_ofPred_eq, ← hr] at hp
      have hr' := (FullLine.segment hst.le r).1 hp
      obtain ⟨h1, h2⟩ := affC_eq hr.symm
      exact ⟨r, ⟨hr', hM.conv s hs t ht r h1 hr'.1 hr'.2⟩, h2⟩
  refine ⟨key, ?_⟩
  rintro rfl
  let ℓ : FullLine ι := ⟨_, a.1, b.1 - a.1, hd, rfl⟩
  have hma : rat a.1 ∈ range ℓ.γ := by rw [← ℓ.eq_range]; exact ⟨0, by simp⟩
  have hmb : rat b.1 ∈ range ℓ.γ := by
    rw [← ℓ.eq_range]; exact ⟨1, by ext i; simp [rat]⟩
  obtain ⟨s, hs⟩ := hma
  obtain ⟨t, ht⟩ := hmb
  obtain ⟨h1, h2⟩ := affC_eq hs.symm
  obtain ⟨h3, h4⟩ := affC_eq ht.symm
  have hL : (affC S).IsPiece ℓ ((affC S).T ℓ) :=
    ⟨Subset.rfl, ⟨s, h1, t, h3, fun e => hab (by rw [← h2, ← h4, e])⟩, fun _ _ _ _ _ h _ _ => h⟩
  have := Carriers.isLineSystem.joins_between (Λ := affLines S) ⟨ℓ, _, hL, rfl⟩ (a := a) (b := b)
    ⟨s, h1, h2⟩ ⟨t, h3, h4⟩ hab
  rw [← key this]; exact this

/-- The rational straight lines form a straight line system. -/
theorem straight_aff : Straight (affLines S) := fun _ _ _ _ h h' => by
  rw [(joins_aff_iff h.2.2.2.1).1 h, (joins_aff_iff h.2.2.2.1).1 h']

/-- The real points of a set of points of `S`. -/
def re (H : Set S) : Set (ι → ℝ) := (fun p : S => rat p.1) '' H

/-- The real polytope of a set of points. -/
def pol (H : Set S) : Set (ι → ℝ) := convexHull ℝ (re H)

theorem hconvex_trace {C : Set (ι → ℝ)} (hC : Convex ℝ C) :
    HConvex (affLines S) {p : S | rat p.1 ∈ C} := by
  intro r a b hr ha hb
  rw [(joins_aff_iff hr.2.2.2.1).1 hr]
  exact fun p hp => hC.segment_subset ha hb hp

/-- `A ⊆ h(A) ⊆ P_A`, so the polytope of a hull is that of any generating set. -/
theorem pol_hull (A : Set S) : pol (hull (affLines S) A) = pol A := by
  refine Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
    (convexHull_mono (image_mono (subset_hull A)))
  rintro _ ⟨p, hp, rfl⟩
  exact hull_min (hconvex_trace (convex_convexHull ℝ (re A)))
    (fun a ha => subset_convexHull ℝ _ ⟨a, ha, rfl⟩) hp

theorem IsHull.isCompact_pol {H : Set S} (h : IsHull (affLines S) H) : IsCompact (pol H) := by
  obtain ⟨A, hf, _, rfl⟩ := h
  rw [pol_hull]; exact (hf.image _).isCompact_convexHull (𝕜 := ℝ)

theorem convex_half (a : ι → ℚ) (s : ℝ) : Convex ℝ {z | lin a z ≤ s} := by
  convert convex_le (-a) (-s) using 1
  ext z; simp [lin_neg_left]

/-- Finitely many closed rational half-spaces, each containing one of the hulls, have a common
rational point in the unpunctured space.  For a finite set this is the paper's "meet"; for an
infinite set it says that any finitely many meet. -/
def Meets (F : Set (Set S)) : Prop :=
  ∀ L : List ((ι → ℚ) × ℚ), (∀ c ∈ L, ∃ H ∈ F, ∀ p ∈ H, lin c.1 (rat p.1) ≤ c.2) →
    ∃ w : ι → ℚ, rat w ∈ poly L

omit [Nonempty S] in
theorem meets_iff_finite (F : Set (Set S)) : Meets F ↔ ∀ G ⊆ F, G.Finite → Meets G := by
  constructor
  · intro h G hG _ L hL
    exact h L fun c hc => let ⟨H, h1, h2⟩ := hL c hc; ⟨H, hG h1, h2⟩
  · intro h L hL
    choose! f hf hf' using hL
    refine h (f '' {c | c ∈ L}) ?_ (L.finite_toSet.image f) L fun c hc => ⟨f c, ⟨c, hc, rfl⟩, hf' c hc⟩
    rintro _ ⟨c, hc, rfl⟩; exact hf c hc

/-- A rational cube as a polyhedron. -/
theorem exists_cube (R : ℝ) : ∃ L : List ((ι → ℚ) × ℚ), IsCompact (poly L) ∧
    ∀ c ∈ L, ∀ z : ι → ℝ, ‖z‖ ≤ R → lin c.1 z ≤ c.2 := by
  classical
  obtain ⟨n, hn⟩ := exists_nat_ge (max R 0)
  let L : List ((ι → ℚ) × ℚ) := (Finset.univ : Finset ι).toList.flatMap fun i =>
    [(Pi.single i 1, (n : ℚ)), (Pi.single i (-1), (n : ℚ))]
  have hL : ∀ z, z ∈ poly L ↔ ∀ i, z i ≤ n ∧ -z i ≤ n := by
    intro z
    constructor
    · intro h i
      have h1 := h (Pi.single i 1, (n : ℚ)) (by
        simp only [L, List.mem_flatMap, Finset.mem_toList]; exact ⟨i, Finset.mem_univ i, by simp⟩)
      have h2 := h (Pi.single i (-1), (n : ℚ)) (by
        simp only [L, List.mem_flatMap, Finset.mem_toList]; exact ⟨i, Finset.mem_univ i, by simp⟩)
      simp only [lin_single] at h1 h2
      constructor
      · simpa using h1
      · simpa using h2
    · intro h c hc
      simp only [L, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
        List.mem_cons, List.not_mem_nil, or_false] at hc
      obtain ⟨i, rfl | rfl⟩ := hc
      · simpa [lin_single] using (h i).1
      · simpa [lin_single] using (h i).2
  refine ⟨L, Metric.isCompact_of_isClosed_isBounded (isClosed_poly L)
    ((Metric.isBounded_closedBall (x := (0 : ι → ℝ)) (r := n)).subset fun z hz => ?_), ?_⟩
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)]
    intro i
    have := (hL z).1 hz i
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  · intro c hc z hz
    refine ((hL z).2 fun i => ?_) c hc
    have := (abs_le.1 ((Real.norm_eq_abs _ ▸ norm_le_pi_norm z i).trans
      (hz.trans ((le_max_left _ _).trans hn))))
    constructor <;> linarith

/-- Proposition 6.6, the finite test: hulls meet exactly when their polytopes have a common
point. -/
theorem meets_iff {F : Set (Set S)} (hF : ∀ H ∈ F, IsHull (affLines S) H) :
    Meets F ↔ ∃ u, ∀ H ∈ F, u ∈ pol H := by
  constructor
  · intro h
    rcases F.eq_empty_or_nonempty with rfl | ⟨H₀, h₀⟩
    · exact ⟨0, by simp⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨R, hR⟩ := (hF H₀ h₀).isCompact_pol.isBounded.exists_norm_le
    obtain ⟨L₀, hL₀, hL₀'⟩ := exists_cube (ι := ι) R
    have hsep : ∀ u : ι → ℝ, ∃ c : (ι → ℚ) × ℚ, (c.2 : ℝ) < lin c.1 u ∧
        ∃ H ∈ F, ∀ p ∈ H, lin c.1 (rat p.1) ≤ c.2 := by
      intro u
      obtain ⟨H, hH, hu⟩ := hcon u
      have hK := (hF H hH).isCompact_pol
      obtain ⟨a, _, s, t, hst, h1, h2⟩ := exists_rat_separation (A := re H)
        (hK.isBounded.subset (subset_convexHull ℝ _)) ((hF H hH).nonempty.image _)
        (u := u) (by change u ∉ closure (pol H); rwa [hK.isClosed.closure_eq])
      refine ⟨(-a, -t), ?_, H, hH, fun p hp => ?_⟩
      · have : (s : ℝ) < t := by exact_mod_cast hst
        simp only [lin_neg_left]; push_cast; linarith
      · have := h2 _ ⟨p, hp, rfl⟩
        simp only [lin_neg_left]; push_cast; linarith
    choose c hc hc' using hsep
    obtain ⟨t, _, ht⟩ := hL₀.elim_nhds_subcover (fun u => {z | ((c u).2 : ℝ) < lin (c u).1 z})
      fun u _ => (isOpen_lt continuous_const (continuous_lin _)).mem_nhds (hc u)
    obtain ⟨w, hw⟩ := h (L₀ ++ t.toList.map c) (by
      intro d hd
      rcases List.mem_append.1 hd with hd | hd
      · exact ⟨H₀, h₀, fun p hp => hL₀' d hd _ (hR _ (subset_convexHull ℝ _ ⟨p, hp, rfl⟩))⟩
      · obtain ⟨u, _, rfl⟩ := List.mem_map.1 hd
        exact hc' u)
    have h1 : rat w ∈ poly L₀ := fun d hd => hw d (List.mem_append_left _ hd)
    obtain ⟨u, hu, h2⟩ := mem_iUnion₂.1 (ht h1)
    exact (hw (c u) (List.mem_append_right _ (List.mem_map.2 ⟨u, by simpa using hu, rfl⟩))).not_gt h2
  · rintro ⟨u, hu⟩ L hL
    obtain ⟨w, _, hw⟩ := poly_dense (P := L) (u := u) (fun c hc => by
      obtain ⟨H, hH, h⟩ := hL c hc
      exact convexHull_min (by rintro _ ⟨p, hp, rfl⟩; exact h p hp) (convex_half _ _) (hu H hH))
      Filter.univ_mem
    exact ⟨w, hw⟩

/-- A point lies in small polytopes with vertices in a dense set. -/
theorem exists_small (hS : Dense (rat '' S)) (u : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ H, IsHull (affLines S) H ∧ u ∈ pol H ∧ pol H ⊆ Metric.ball u ε := by
  let D := Metric.ball u ε ∩ rat '' S
  have hD : Metric.ball u ε ⊆ closure D := hS.open_subset_closure_inter Metric.isOpen_ball
  have hcl : Metric.ball u ε ⊆ closure (convexHull ℝ D) :=
    hD.trans (closure_mono (subset_convexHull ℝ _))
  have hint : (interior (convexHull ℝ D)).Nonempty := by
    rw [interior_convexHull_nonempty_iff_affineSpan_eq_top]
    refine top_unique ?_
    rw [← Metric.isOpen_ball.affineSpan_eq_top ⟨u, Metric.mem_ball_self hε⟩]
    refine affineSpan_le.2 (hD.trans (closure_minimal (subset_affineSpan ℝ _) ?_))
    exact (affineSpan ℝ D).isClosed_of_finiteDimensional
  have hu : u ∈ convexHull ℝ D := by
    have h1 : u ∈ interior (closure (convexHull ℝ D)) :=
      mem_interior.2 ⟨_, hcl, Metric.isOpen_ball, Metric.mem_ball_self hε⟩
    rw [(convex_convexHull ℝ D).interior_closure_eq_interior_of_nonempty_interior hint] at h1
    exact interior_subset h1
  rw [convexHull_eq_union_convexHull_finite_subsets] at hu
  obtain ⟨t, ht, hut⟩ := mem_iUnion₂.1 hu
  let A : Set S := {p | rat p.1 ∈ t}
  have e : re A = t := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩; exact hp
    · intro hz
      obtain ⟨q, hq, rfl⟩ := (ht hz).2
      exact ⟨⟨q, hq⟩, hz, rfl⟩
  have hA : A.Finite := t.finite_toSet.preimage
    (Function.Injective.injOn fun p q h => Subtype.ext (rat_injective h))
  have hne : A.Nonempty := by
    rw [← image_nonempty (f := fun p : S => rat p.1)]
    change (re A).Nonempty
    rw [e, ← convexHull_nonempty_iff (𝕜 := ℝ)]; exact ⟨u, hut⟩
  refine ⟨_, ⟨A, hA, hne, rfl⟩, ?_, ?_⟩
  · rw [pol_hull, pol, e]; exact hut
  · rw [pol_hull, pol, e]
    exact convexHull_min (fun z hz => (ht hz).1) (convex_ball u ε)

/-- The hulls whose polytope contains `u`. -/
def hullsAt (S : Set (ι → ℚ)) [Nonempty S] (u : ι → ℝ) : Set (Set S) :=
  {H | IsHull (affLines S) H ∧ u ∈ pol H}

/-- Proposition 6.6: the maximal families any finitely many of which meet are those of the points
of `ℝⁿ`. -/
theorem maximal_meets_iff (hS : Dense (rat '' S)) (F : Set (Set S)) :
    Maximal (fun F => (∀ H ∈ F, IsHull (affLines S) H) ∧ Meets F) F ↔ ∃ u, F = hullsAt S u := by
  have hat : ∀ u, (∀ H ∈ hullsAt S u, IsHull (affLines S) H) ∧ Meets (hullsAt S u) := fun u =>
    ⟨fun _ h => h.1, (meets_iff fun _ (h : _ ∈ hullsAt S u) => h.1).2 ⟨u, fun _ (h : _ ∈ hullsAt S u) => h.2⟩⟩
  constructor
  · intro h
    obtain ⟨u, hu⟩ := (meets_iff h.prop.1).1 h.prop.2
    have h1 : F ⊆ hullsAt S u := fun H hH => ⟨h.prop.1 H hH, hu H hH⟩
    exact ⟨u, h1.antisymm (h.le_of_ge (hat u) h1)⟩
  · rintro ⟨u, rfl⟩
    refine ⟨hat u, fun F hF h H hH => ⟨hF.1 H hH, ?_⟩⟩
    obtain ⟨v, hv⟩ := (meets_iff hF.1).1 hF.2
    have : v = u := by
      by_contra hne
      obtain ⟨K, h1, h2, h3⟩ := exists_small hS u (dist_pos.2 hne)
      exact (Metric.mem_ball.1 (h3 (hv K (h ⟨h1, h2⟩)))).false
    exact this ▸ hv H hH

theorem hullsAt_injective (hS : Dense (rat '' S)) : Function.Injective (hullsAt S) := by
  intro u v h
  by_contra hne
  obtain ⟨K, h1, h2, h3⟩ := exists_small hS u (dist_pos.2 (Ne.symm hne))
  have : K ∈ hullsAt S v := h ▸ ⟨h1, h2⟩
  exact (Metric.mem_ball.1 (h3 this.2)).false

theorem dense_rat_all : Dense (rat '' (univ : Set (ι → ℚ))) := by
  refine Metric.dense_iff.2 fun u ε hε => ?_
  obtain ⟨w, hw, _⟩ := exists_rat_aff u (Metric.ball_mem_nhds u hε)
  exact ⟨rat w, hw, w, mem_univ _, rfl⟩

/-- The rational points other than the origin are dense in dimension at least one. -/
theorem dense_punctured [Nonempty ι] : Dense (rat '' ({0}ᶜ : Set (ι → ℚ))) := by
  have h := (dense_rat_all (ι := ι)).sdiff_singleton (rat 0)
  refine h.mono ?_
  rintro _ ⟨⟨q, _, rfl⟩, h⟩
  exact ⟨q, fun e => h (by rw [mem_singleton_iff.1 e]; rfl), rfl⟩

/-! ### Theorem 2 (b) -/

/-- If finitely many rational polytopes have a common real point, they have a common rational
point which is a rational convex combination of the vertices of each. -/
theorem exists_rat_common {J : Type*} [Fintype J] (A : J → Finset (ι → ℚ)) {u : ι → ℝ}
    (hu : ∀ j, u ∈ convexHull ℝ (rat '' (A j : Set (ι → ℚ)))) :
    ∃ w : ι → ℚ, ∀ j, w ∈ convexHull ℚ (A j : Set (ι → ℚ)) := by
  classical
  have h1 : ∀ j, ∃ c : (ι → ℚ) → ℝ, (∀ y ∈ A j, 0 ≤ c y) ∧ ∑ y ∈ A j, c y = 1 ∧
      ∑ y ∈ A j, c y • rat y = u := by
    intro j
    have := hu j
    rw [← Finset.coe_image, Finset.mem_convexHull'] at this
    obtain ⟨c, h1, h2, h3⟩ := this
    rw [Finset.sum_image fun _ _ _ _ h => rat_injective h] at h2 h3
    exact ⟨fun y => c (rat y), fun y hy => h1 _ (Finset.mem_image_of_mem _ hy), h2, h3⟩
  choose c hc0 hc1 hcu using h1
  let K := Σ j, A j
  let v : K → ℝ := fun k => c k.1 k.2.1
  have hO : {z : K → ℝ | ∀ k, 0 < v k → 0 < z k} ∈ 𝓝 v := by
    rw [ofPred_forall]
    refine Filter.iInter_mem.2 fun k => ?_
    by_cases h : 0 < v k
    · simp only [h, forall_const]
      exact (isOpen_lt continuous_const (continuous_apply k)).mem_nhds h
    · simp [h]
  obtain ⟨w, hw, hw'⟩ := exists_rat_aff v hO
  have hw0 : ∀ k, 0 ≤ w k := by
    intro k
    rcases (hc0 k.1 k.2.1 k.2.2).lt_or_eq with h | h
    · have := hw k h
      exact_mod_cast (show (0 : ℝ) ≤ w k from le_of_lt this)
    · have := hw' (Pi.single k 1) 0 (by
        rw [lin_single]; change _ * c k.1 k.2.1 = _; rw [← h]; simp)
      simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true] at this
      exact this.ge
  have hsum : ∀ (g : ∀ j, A j → ℚ) (s : ℚ), ∑ j, ∑ y : A j, (g j y : ℝ) * c j y.1 = s →
      ∑ j, ∑ y : A j, g j y * w ⟨j, y⟩ = s := by
    intro g s h
    have := hw' (fun k => g k.1 k.2) s (by
      rw [lin, Fintype.sum_sigma]; exact h)
    rwa [Fintype.sum_sigma] at this
  have hw1 : ∀ j, ∑ y : A j, w ⟨j, y⟩ = 1 := by
    intro j
    have := hsum (fun j' _ => if j' = j then 1 else 0) 1 (by
      rw [Finset.sum_eq_single j (fun j' _ h => by simp [h]) (by simp)]
      have := hc1 j
      rw [← Finset.sum_coe_sort] at this
      simpa using this)
    rw [Finset.sum_eq_single j (fun j' _ h => by simp [h]) (by simp)] at this
    simpa using this
  have hpt : ∀ j i, ∑ y : A j, (y.1 i : ℝ) * c j y.1 = u i := by
    intro j i
    have := congrFun (hcu j) i
    rw [Finset.sum_apply, ← Finset.sum_coe_sort] at this
    rw [← this]
    exact Finset.sum_congr rfl fun y _ => by simp [rat, mul_comm]
  have heq : ∀ j j' i, ∑ y : A j, y.1 i * w ⟨j, y⟩ = ∑ y : A j', y.1 i * w ⟨j', y⟩ := by
    intro j j' i
    by_cases e : j = j'
    · subst e; rfl
    have := hsum (fun k y => (if k = j then y.1 i else 0) - if k = j' then y.1 i else 0) 0 (by
      simp only [Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single j (fun j' _ h => by simp [h]) (by simp),
        Finset.sum_eq_single j' (fun j' _ h => by simp [h]) (by simp)]
      simp only [ite_true, hpt, sub_self, Rat.cast_zero])
    simp only [sub_mul, Finset.sum_sub_distrib] at this
    rw [Finset.sum_eq_single j (fun j' _ h => by simp [h]) (by simp),
      Finset.sum_eq_single j' (fun j' _ h => by simp [h]) (by simp)] at this
    simpa using sub_eq_zero.1 this
  rcases isEmpty_or_nonempty J with hJ | ⟨⟨j₀⟩⟩
  · exact ⟨0, fun j => (hJ.false j).elim⟩
  refine ⟨fun i => ∑ y : A j₀, y.1 i * w ⟨j₀, y⟩, fun j => ?_⟩
  refine mem_convexHull_of_exists_fintype (fun y : A j => w ⟨j, y⟩) (fun y => y.1)
    (fun y => hw0 _) (hw1 j) (fun y => y.2) ?_
  ext i
  rw [heq j₀ j i, Finset.sum_apply]
  exact Finset.sum_congr rfl fun y _ => by simp [mul_comm]

omit [Fintype ι] in
theorem rat_segment {x y z : ι → ℚ} (h : z ∈ segment ℚ x y) :
    rat z ∈ segment ℝ (rat x) (rat y) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  refine ⟨a, b, by exact_mod_cast ha, by exact_mod_cast hb, by exact_mod_cast hab, ?_⟩
  ext i; simp [rat]

instance : Nonempty (univ : Set (ι → ℚ)) := ⟨⟨0, mem_univ _⟩⟩

/-- In the full rational space the hull of `A` contains the rational convex hull of `A`. -/
theorem hull_univ (A : Set (univ : Set (ι → ℚ))) {w : ι → ℚ}
    (hw : w ∈ convexHull ℚ (Subtype.val '' A)) :
    (⟨w, mem_univ w⟩ : (univ : Set (ι → ℚ))) ∈ hull (affLines univ) A := by
  have h : Convex ℚ {q : ι → ℚ | (⟨q, mem_univ q⟩ : (univ : Set (ι → ℚ))) ∈
      hull (affLines univ) A} := by
    refine convex_iff_segment_subset.2 fun x hx y hy z hz => ?_
    by_cases hxy : x = y
    · subst hxy
      rw [segment_same] at hz
      rwa [mem_singleton_iff.1 hz]
    · exact hconvex_hull A _ ⟨x, mem_univ x⟩ ⟨y, mem_univ y⟩
        ((joins_aff_iff fun e => hxy (congrArg Subtype.val e)).2 rfl) hx hy (rat_segment hz)
  refine convexHull_min ?_ h hw
  rintro _ ⟨a, ha, rfl⟩
  exact subset_hull A ha

/-- In the full rational space, hulls have a common point exactly when their polytopes do. -/
theorem centered_iff_meets {F : Set (Set (univ : Set (ι → ℚ)))}
    (hF : ∀ H ∈ F, IsHull (affLines univ) H) : Centered F ↔ Meets F := by
  constructor
  · intro h
    rw [meets_iff_finite]
    intro G hG hf L hL
    obtain ⟨p, hp⟩ := h G hG hf
    refine ⟨p.1, fun c hc => ?_⟩
    obtain ⟨H, hH, h1⟩ := hL c hc
    exact h1 p (hp H hH)
  · intro h G hG hf
    obtain ⟨u, hu⟩ := (meets_iff hF).1 h
    have := hf.fintype
    choose A hA hA' hA'' using fun H : G => hF H.1 (hG H.2)
    obtain ⟨w, hw⟩ := exists_rat_common (fun H : G => ((hA H).image Subtype.val).toFinset)
      (u := u) fun H => by
        have := hu H.1 (hG H.2)
        rw [hA'' H, pol_hull] at this
        rw [Finite.coe_toFinset, image_image]; exact this
    refine ⟨⟨w, mem_univ w⟩, fun H hH => ?_⟩
    have := hw ⟨H, hH⟩
    rw [Finite.coe_toFinset] at this
    rw [show H = _ from hA'' ⟨H, hH⟩]
    exact hull_univ _ this

/-- Theorem 2 (b): the hull relations of `ℚⁿ` with the rational straight lines are given by the
points of `ℝⁿ`, one for each. -/
theorem hullRel_rat_iff (x : Set (Set (univ : Set (ι → ℚ)))) :
    HullRel (affLines univ) x ↔ ∃! u : ι → ℝ, x = hullsAt univ u := by
  have h : HullRel (affLines univ) x ↔
      Maximal (fun F => (∀ H ∈ F, IsHull (affLines (univ : Set (ι → ℚ))) H) ∧ Meets F) x := by
    rw [HullRel]
    have : (fun F : Set (Set (univ : Set (ι → ℚ))) =>
        (∀ H ∈ F, IsHull (affLines univ) H) ∧ Centered F) =
        fun F => (∀ H ∈ F, IsHull (affLines univ) H) ∧ Meets F :=
      funext fun F => propext (and_congr_right fun hF => centered_iff_meets hF)
    rw [this]
  rw [h, maximal_meets_iff dense_rat_all]
  exact ⟨fun ⟨u, hu⟩ => ⟨u, hu, fun v hv => hullsAt_injective dense_rat_all (hv.symm.trans hu)⟩,
    fun ⟨u, hu, _⟩ => ⟨u, hu⟩⟩

/-! ### Proposition 6.5 -/

theorem HConvex.seg {C : Set S} (hC : HConvex (affLines S) C) {a b p : S} (ha : a ∈ C)
    (hb : b ∈ C) (hab : a ≠ b) (t : ℚ) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hp : p.1 = (1 - t) • a.1 + t • b.1) : p ∈ C := by
  refine hC _ a b ((joins_aff_iff hab).2 rfl) ha hb ?_
  change rat p.1 ∈ segment ℝ (rat a.1) (rat b.1)
  rw [hp]
  exact rat_segment (x := a.1) (y := b.1) ⟨1 - t, t, by linarith, h0, by ring, rfl⟩

/-- The punctured rational plane. -/
abbrev PP : Set (Fin 2 → ℚ) := {0}ᶜ

/-- A point of the punctured plane. -/
def mk (x y : ℚ) (h : x ≠ 0 ∨ y ≠ 0) : PP := ⟨![x, y], fun e => by
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  simp at e0 e1
  exact h.elim (· e0) (· e1)⟩

instance : Nonempty PP := ⟨mk 1 0 (by simp)⟩

theorem mk_ne {x y x' y' : ℚ} {h h'} (hn : x ≠ x' ∨ y ≠ y') : mk x y h ≠ mk x' y' h' := by
  intro e
  have e := congrArg Subtype.val e
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  simp [mk] at e0 e1
  exact hn.elim (· e0) (· e1)

/-- Proposition 6.5: no half-space separates short pieces of the two punctured axes. -/
theorem inseparable {ε : ℚ} (hε : 0 < ε) {C : Set PP} (hC : HConvex (affLines PP) C)
    (hC' : HConvex (affLines PP) Cᶜ) (h1 : mk ε 0 (Or.inl hε.ne') ∈ C)
    (h2 : mk (-ε) 0 (Or.inl (by linarith)) ∈ C) (h3 : mk 0 ε (Or.inr hε.ne') ∈ Cᶜ)
    (h4 : mk 0 (-ε) (Or.inr (by linarith)) ∈ Cᶜ) : False := by
  have a1 : mk (ε / 2) 0 (Or.inl (by linarith)) ∈ C :=
    hC.seg h1 h2 (mk_ne (Or.inl (by linarith))) (1 / 4) (by norm_num) (by norm_num) (by
      ext i; fin_cases i <;> simp [mk]; ring)
  have a2 : mk 0 (ε / 2) (Or.inr (by linarith)) ∈ Cᶜ :=
    hC'.seg h3 h4 (mk_ne (Or.inr (by linarith))) (1 / 4) (by norm_num) (by norm_num) (by
      ext i; fin_cases i <;> simp [mk]; ring)
  by_cases h : mk ε ε (Or.inl hε.ne') ∈ C
  · exact a2 (hC.seg h h2 (mk_ne (Or.inl (by linarith))) (1 / 2) (by norm_num) (by norm_num) (by
      ext i; fin_cases i <;> simp [mk] <;> ring))
  · exact hC'.seg h h4 (mk_ne (Or.inl hε.ne')) (1 / 2) (by norm_num) (by norm_num) (by
      ext i; fin_cases i <;> simp [mk] <;> ring) a1

/-- The two punctured axes agree at the origin: every hull of the axis pieces about the missing
origin has the origin in its polytope. -/
theorem maximal_punctured (F : Set (Set PP)) :
    Maximal (fun F => (∀ H ∈ F, IsHull (affLines PP) H) ∧ Meets F) F ↔
      ∃! u : Fin 2 → ℝ, F = hullsAt PP u := by
  rw [maximal_meets_iff dense_punctured]
  exact ⟨fun ⟨u, hu⟩ => ⟨u, hu, fun v hv => hullsAt_injective dense_punctured (hv.symm.trans hu)⟩,
    fun ⟨u, hu, _⟩ => ⟨u, hu⟩⟩

end LinearStructures
