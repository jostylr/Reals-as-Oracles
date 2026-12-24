import MedianConvex.Flats

/-!
# What a function can know from polytopes (Section 9.1 of `median-convex.tex`)

`Tests ι` lists the facts about accepted containers that the arguments use, so that one proof
serves for polytopes and for boxes.  `F u` is the real affine span of the smallest flat of `u`
(polytopes), or the set of points with the same rational coordinates as `u` (boxes).
-/

namespace MedianConvex

open Set Topology Filter LinearStructures LinearStructures.Walls

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### The abstract tests -/

/-- Accepted containers at each real point, with the flat on which they give a neighborhood. -/
structure Tests (ι : Type*) [Fintype ι] where
  T : (ι → ℝ) → Set (Set (ι → ℚ))
  F : (ι → ℝ) → AffineSubspace ℝ (ι → ℝ)
  mem : ∀ u, u ∈ F u
  near : ∀ u, ∀ P ∈ T u, ∀ᶠ v in 𝓝[F u] u, P ∈ T v
  small : ∀ u, ∀ O ∈ 𝓝 u, ∃ P ∈ T u, ∀ p ∈ P, rat p ∈ O ∧ rat p ∈ F u
  nonempty : ∀ u, ∀ P ∈ T u, P.Nonempty
  inter : ∀ u, ∀ P ∈ T u, ∀ Q ∈ T u, P ∩ Q ∈ T u
  single : ∀ q, {q} ∈ T (rat q)
  walls : ∀ u, ∃ W : Finset (Set (ι → ℝ)), (F u : Set (ι → ℝ)) = ⋂ H ∈ W, H ∧
    ∀ H ∈ W, IsClosed H ∧ ∀ v ∈ H, (F v : Set (ι → ℝ)) ⊆ H

namespace Tests

variable (𝒯 : Tests ι)

theorem meet (u : ι → ℝ) {P Q : Set (ι → ℚ)} (hP : P ∈ 𝒯.T u) (hQ : Q ∈ 𝒯.T u) :
    (P ∩ Q).Nonempty := 𝒯.nonempty u _ (𝒯.inter u P hP Q hQ)

/-- `f` is compatible at `u`: accepted containers have images in rational intervals of every
width. -/
def CompatAt (f : (ι → ℚ) → ℚ) (u : ι → ℝ) : Prop :=
  ∀ ε > 0, ∃ P ∈ 𝒯.T u, ∃ l r : ℚ, ((r : ℝ) - l < ε) ∧ ∀ p ∈ P, f p ∈ Icc l r

/-- `b` is the value of the extension at `u`: `f` is compatible at `u`, and `b` lies in every
rational interval that contains the image of an accepted container. -/
def IsExt (f : (ι → ℚ) → ℚ) (u : ι → ℝ) (b : ℝ) : Prop :=
  𝒯.CompatAt f u ∧ ∀ P ∈ 𝒯.T u, ∀ l r : ℚ, (∀ p ∈ P, f p ∈ Icc l r) → b ∈ Icc (l : ℝ) r

/-- A compatible function has exactly one extended value. -/
theorem existsUnique_ext {f : (ι → ℚ) → ℚ} {u : ι → ℝ} (h : 𝒯.CompatAt f u) :
    ∃! b, 𝒯.IsExt f u b := by
  let A : Set ℝ := {x | ∃ P ∈ 𝒯.T u, ∃ l r : ℚ, (∀ p ∈ P, f p ∈ Icc l r) ∧ x = l}
  have hup : ∀ P ∈ 𝒯.T u, ∀ l r : ℚ, (∀ p ∈ P, f p ∈ Icc l r) → (r : ℝ) ∈ upperBounds A := by
    rintro P hP l r h1 _ ⟨Q, hQ, l', r', h2, rfl⟩
    obtain ⟨p, hp, hp'⟩ := 𝒯.meet u hP hQ
    exact_mod_cast (h2 p hp').1.trans (h1 p hp).2
  obtain ⟨P₀, hP₀, l₀, r₀, -, h₀⟩ := h 1 one_pos
  refine ⟨sSup A, ⟨h, fun P hP l r h1 => ⟨le_csSup ⟨_, hup P₀ hP₀ l₀ r₀ h₀⟩ ⟨P, hP, l, r, h1, rfl⟩,
    csSup_le ⟨_, P₀, hP₀, l₀, r₀, h₀, rfl⟩ (hup P hP l r h1)⟩⟩, fun b hb => ?_⟩
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨P, hP, l, r, hlr, h1⟩ := h ε hε
  have h2 := hb.2 P hP l r h1
  have h3 : sSup A ∈ Icc (l : ℝ) r := ⟨le_csSup ⟨_, hup P₀ hP₀ l₀ r₀ h₀⟩ ⟨P, hP, l, r, h1, rfl⟩,
    csSup_le ⟨_, P₀, hP₀, l₀, r₀, h₀, rfl⟩ (hup P hP l r h1)⟩
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

/-- The two conditions on a real function. -/
structure Good (g : (ι → ℝ) → ℝ) : Prop where
  rational : ∀ q : ι → ℚ, ∃ r : ℚ, g (rat q) = r
  cont : ∀ u, ContinuousWithinAt g (𝒯.F u) u

theorem ext_rat {f : (ι → ℚ) → ℚ} {q : ι → ℚ} {b : ℝ} (h : 𝒯.IsExt f (rat q) b) : b = f q := by
  have := h.2 _ (𝒯.single q) (f q) (f q) (by rintro p rfl; exact ⟨le_rfl, le_rfl⟩)
  exact le_antisymm this.2 this.1

/-- **Continuity on the smallest flat.**  A real function is the everywhere defined extension of
a compatible rational function exactly when it takes rational points to rational values and is
continuous at each `u` along the flat of `u`. -/
theorem isExt_iff (g : (ι → ℝ) → ℝ) : (∃ f, ∀ u, 𝒯.IsExt f u (g u)) ↔ 𝒯.Good g := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun q => ⟨f q, 𝒯.ext_rat (hf _)⟩, fun u => ?_⟩
    refine Metric.continuousWithinAt_iff'.2 fun ε hε => ?_
    obtain ⟨P, hP, l, r, hlr, h1⟩ := (hf u).1 ε hε
    filter_upwards [𝒯.near u P hP] with v hv
    have h2 := (hf v).2 P hv l r h1
    have h3 := (hf u).2 P hP l r h1
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  · rintro ⟨h1, h2⟩
    choose f hf using h1
    have key : ∀ u, ∀ l r : ℚ, (l : ℝ) < g u → g u < r →
        ∃ P ∈ 𝒯.T u, ∀ p ∈ P, f p ∈ Icc l r := by
      intro u l r hl hr
      obtain ⟨O, hO, h3⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (h2 u (Ioo_mem_nhds hl hr))
      obtain ⟨P, hP, h4⟩ := 𝒯.small u O hO
      refine ⟨P, hP, fun p hp => ?_⟩
      have h5 : g (rat p) ∈ Ioo (l : ℝ) r := h3 (h4 p hp)
      rw [hf] at h5
      exact ⟨by exact_mod_cast h5.1.le, by exact_mod_cast h5.2.le⟩
    refine ⟨f, fun u => ⟨fun ε hε => ?_, fun P hP l r h => ?_⟩⟩
    · obtain ⟨l, hl, hl'⟩ := exists_rat_btwn (show g u - ε / 2 < g u by linarith)
      obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (show g u < g u + ε / 2 by linarith)
      obtain ⟨P, hP, h⟩ := key u l r hl' hr
      exact ⟨P, hP, l, r, by linarith, h⟩
    · constructor
      · by_contra hc
        obtain ⟨r', h3, h4⟩ := exists_rat_btwn (not_le.1 hc)
        obtain ⟨l', -, h5⟩ := exists_rat_btwn (sub_one_lt (g u))
        obtain ⟨Q, hQ, h6⟩ := key u l' r' h5 h3
        obtain ⟨p, hp, hp'⟩ := 𝒯.meet u hP hQ
        have h7 : l ≤ r' := (h p hp).1.trans (h6 p hp').2
        exact absurd h4 (not_lt.2 (by exact_mod_cast h7))
      · by_contra hc
        obtain ⟨l', h3, h4⟩ := exists_rat_btwn (not_le.1 hc)
        obtain ⟨r', h5, -⟩ := exists_rat_btwn (lt_add_one (g u))
        obtain ⟨Q, hQ, h6⟩ := key u l' r' h4 h5
        obtain ⟨p, hp, hp'⟩ := 𝒯.meet u hP hQ
        have h7 : l' ≤ r := (h6 p hp').1.trans (h p hp).2
        exact absurd h3 (not_lt.2 (by exact_mod_cast h7))

/-! ### Composition -/

open Classical in
/-- The indicator of a wall satisfies both conditions. -/
theorem good_indicator {H : Set (ι → ℝ)} (hH : IsClosed H) (hF : ∀ v ∈ H, (𝒯.F v : Set (ι → ℝ)) ⊆ H) :
    𝒯.Good fun v => if v ∈ H then 1 else 0 := by
  refine ⟨fun q => ?_, fun u => ?_⟩
  · by_cases h : rat q ∈ H
    · exact ⟨1, by simp [h]⟩
    · exact ⟨0, by simp [h]⟩
  · by_cases h : u ∈ H
    · refine (continuousWithinAt_const (b := (1 : ℝ))).congr (fun v hv => ?_) ?_
      · simp [hF u h hv]
      · simp [h]
    · refine ContinuousAt.continuousWithinAt ?_
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hH.isOpen_compl.mem_nhds h] with v hv
      have : v ∉ H := hv
      simp [this]

/-- **Preserving all compatible tests.**  Composition with `g` keeps every compatible extension
compatible exactly when `g` maps a neighborhood of each `u` in its flat into the flat of `g u`. -/
theorem compose_iff (𝒮 : Tests κ) {g : (ι → ℝ) → κ → ℝ} (hg : ∀ k, 𝒯.Good fun u => g u k) :
    (∀ h, 𝒮.Good h → 𝒯.Good (h ∘ g)) ↔ ∀ u, ∀ᶠ v in 𝓝[𝒯.F u] u, g v ∈ 𝒮.F (g u) := by
  classical
  constructor
  · intro H u
    obtain ⟨W, hW, h1⟩ := 𝒮.walls (g u)
    have hu : ∀ H ∈ W, g u ∈ H := by
      have : g u ∈ (𝒮.F (g u) : Set (κ → ℝ)) := 𝒮.mem (g u)
      rw [hW] at this
      simpa using this
    simp only [← SetLike.mem_coe, hW, mem_iInter]
    refine (Finset.eventually_all W).2 fun K hK => ?_
    have h2 := (H _ (𝒮.good_indicator (h1 K hK).1 (h1 K hK).2)).cont u
    have h3 : (fun v => if v ∈ K then (1 : ℝ) else 0) (g u) = 1 := by simp [hu K hK]
    have h4 := h2.eventually (lt_mem_nhds (show (0 : ℝ) < _ by
      simp only [Function.comp] at h3 ⊢; rw [h3]; exact one_pos))
    filter_upwards [h4] with v hv
    by_contra hc
    simp [hc] at hv
  · intro H h hh
    refine ⟨fun q => ?_, fun u => ?_⟩
    · choose r hr using fun k => (hg k).rational q
      have : g (rat q) = rat r := funext hr
      simp only [Function.comp, this]
      exact hh.rational r
    · have h1 : ContinuousWithinAt g (𝒯.F u) u := continuousWithinAt_pi.2 fun k => (hg k).cont u
      exact (hh.cont (g u)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, H u⟩)

/-! ### First order information -/

/-- The test for a derivative `A` along the flat, on accepted containers in the flat. -/
def DerivTest (f : (ι → ℚ) → ℚ) (u : ι → ℝ) (b : ℝ) (A : (ι → ℝ) →L[ℝ] ℝ) : Prop :=
  ∀ ε > 0, ∃ P ∈ 𝒯.T u, (∀ p ∈ P, rat p ∈ 𝒯.F u) ∧
    ∀ q ∈ P, |(f q : ℝ) - b - A (rat q - u)| ≤ ε * ‖rat q - u‖

/-- An estimate at old points near `v` passes to `v`. -/
theorem estimate_limit {f : (ι → ℚ) → ℚ} {g : (ι → ℝ) → ℝ} (hf : ∀ u, 𝒯.IsExt f u (g u))
    {u v : ι → ℝ} {b ε : ℝ} {A : (ι → ℝ) →L[ℝ] ℝ} {P : Set (ι → ℚ)} (hP : P ∈ 𝒯.T v)
    (h : ∀ q ∈ P, |(f q : ℝ) - b - A (rat q - u)| ≤ ε * ‖rat q - u‖) :
    |g v - b - A (v - u)| ≤ ε * ‖v - u‖ := by
  have hc : Continuous fun z : (ι → ℝ) × ℝ => |z.2 - b - A (z.1 - u)| - ε * ‖z.1 - u‖ := by fun_prop
  by_contra hlt
  have h1 : ∀ᶠ z in 𝓝 (v, g v), 0 < |z.2 - b - A (z.1 - u)| - ε * ‖z.1 - u‖ :=
    hc.continuousAt.eventually (lt_mem_nhds (sub_pos.2 (not_le.1 hlt)))
  obtain ⟨O, hO, B, hB, h2⟩ := mem_nhds_prod_iff.1 h1
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hB
  obtain ⟨Q, hQ, l, r, hlr, h3⟩ := (hf v).1 δ hδ
  have h4 := (hf v).2 Q hQ l r h3
  obtain ⟨R, hR, h5⟩ := 𝒯.small v O hO
  obtain ⟨q, hqP, hqO, hqf⟩ : ∃ q ∈ P, rat q ∈ O ∧ ((f q : ℚ) : ℝ) ∈ Icc (l : ℝ) (r : ℝ) := by
    obtain ⟨q, ⟨h6, h7⟩, h8⟩ := 𝒯.meet v (𝒯.inter v P hP Q hQ) hR
    exact ⟨q, h6, (h5 q h8).1, by exact_mod_cast (h3 q h7).1, by exact_mod_cast (h3 q h7).2⟩
  have h6 := h2 (mk_mem_prod hqO (hball (show ((f q : ℚ) : ℝ) ∈ Metric.ball (g v) δ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [h4.1, h4.2, hqf.1, hqf.2])))
  have h7 := h q hqP
  have h8 : 0 < |(f q : ℝ) - b - A (rat q - u)| - ε * ‖rat q - u‖ := h6
  linarith

/-- **First order information.**  The test on accepted containers holds exactly when `g` is
differentiable at `u` along the flat of `u`, with derivative `A`.  Only the values of `A` on the
directions of the flat enter either side. -/
theorem derivTest_iff {f : (ι → ℚ) → ℚ} {g : (ι → ℝ) → ℝ} (hf : ∀ u, 𝒯.IsExt f u (g u))
    (u : ι → ℝ) (A : (ι → ℝ) →L[ℝ] ℝ) :
    𝒯.DerivTest f u (g u) A ↔ HasFDerivWithinAt g A (𝒯.F u) u := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  constructor
  · intro H ε hε
    obtain ⟨P, hP, -, h⟩ := H ε hε
    filter_upwards [𝒯.near u P hP] with v hv
    exact 𝒯.estimate_limit hf hv h
  · intro H ε hε
    obtain ⟨O, hO, h⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (H hε)
    obtain ⟨P, hP, h1⟩ := 𝒯.small u O hO
    refine ⟨P, hP, fun p hp => (h1 p hp).2, fun q hq => ?_⟩
    have h2 := h ⟨(h1 q hq).1, (h1 q hq).2⟩
    rw [mem_ofPred_eq, 𝒯.ext_rat (hf (rat q))] at h2
    exact h2

/-- The containers in the test can also be required to be as small as we please. -/
theorem derivTest_small {f : (ι → ℚ) → ℚ} {u : ι → ℝ} {b : ℝ} {A : (ι → ℝ) →L[ℝ] ℝ}
    (h : 𝒯.DerivTest f u b A) {O : Set (ι → ℝ)} (hO : O ∈ 𝓝 u) {ε : ℝ} (hε : 0 < ε) :
    ∃ P ∈ 𝒯.T u, (∀ p ∈ P, rat p ∈ O ∧ rat p ∈ 𝒯.F u) ∧
      ∀ q ∈ P, |(f q : ℝ) - b - A (rat q - u)| ≤ ε * ‖rat q - u‖ := by
  obtain ⟨P, hP, -, h1⟩ := h ε hε
  obtain ⟨Q, hQ, h2⟩ := 𝒯.small u O hO
  exact ⟨P ∩ Q, 𝒯.inter u P hP Q hQ, fun p hp => h2 p hp.2, fun q hq => h1 q hq.1⟩

/-- Using all old points of a ball instead tests ordinary differentiability. -/
theorem ballTest_iff {f : (ι → ℚ) → ℚ} {g : (ι → ℝ) → ℝ} (hf : ∀ u, 𝒯.IsExt f u (g u))
    (u : ι → ℝ) (A : (ι → ℝ) →L[ℝ] ℝ) :
    (∀ ε > 0, ∃ δ > 0, ∀ q : ι → ℚ, rat q ∈ Metric.ball u δ →
      |(f q : ℝ) - g u - A (rat q - u)| ≤ ε * ‖rat q - u‖) ↔ HasFDerivAt g A u := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  constructor
  · intro H ε hε
    obtain ⟨δ, hδ, h⟩ := H ε hε
    filter_upwards [Metric.ball_mem_nhds u hδ] with v hv
    obtain ⟨P, hP, h1⟩ := 𝒯.small v _ (Metric.isOpen_ball.mem_nhds hv)
    exact 𝒯.estimate_limit hf hP fun q hq => h q (h1 q hq).1
  · intro H ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 (H hε)
    refine ⟨δ, hδ, fun q hq => ?_⟩
    have h2 := h _ hq
    rw [𝒯.ext_rat (hf (rat q))] at h2
    exact h2

/-- At an old point the flat is a point. -/
theorem F_rat (q : ι → ℚ) : (𝒯.F (rat q) : Set (ι → ℝ)) = {rat q} := by
  refine Subset.antisymm (fun v hv => ?_) (singleton_subset_iff.2 (𝒯.mem _))
  by_contra hne
  have hne' : v - rat q ≠ 0 := sub_ne_zero.2 hne
  -- points of the flat near `rat q` are accepted by the singleton, so they equal `rat q`
  have h1 : ∀ᶠ w in 𝓝[𝒯.F (rat q)] (rat q), w = rat q := by
    filter_upwards [𝒯.near _ _ (𝒯.single q)] with w hw
    by_contra hw'
    obtain ⟨P, hP, h2⟩ := 𝒯.small w {rat q}ᶜ (isOpen_compl_singleton.mem_nhds hw')
    obtain ⟨p, rfl, hp⟩ := 𝒯.meet w hw hP
    exact (h2 p hp).1 rfl
  have h3 : Tendsto (fun t : ℝ => AffineMap.lineMap (rat q) v t) (𝓝[≠] 0)
      (𝓝[𝒯.F (rat q)] (rat q)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t =>
      AffineMap.lineMap_mem t (𝒯.mem _) hv⟩
    have : Continuous fun t : ℝ => (AffineMap.lineMap (rat q) v t : ι → ℝ) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := ((h3.eventually h1).and self_mem_nhdsWithin).exists
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_eq_right, smul_eq_zero] at ht
  exact ht.elim ht0 hne'

/-- At an old point there are no directions, so the test says nothing about slopes. -/
theorem direction_rat (q : ι → ℚ) : (𝒯.F (rat q)).direction = ⊥ := by
  rw [eq_bot_iff]
  intro w hw
  have h := AffineSubspace.vadd_mem_of_mem_direction hw (𝒯.mem (rat q))
  have h1 : w +ᵥ rat q ∈ (𝒯.F (rat q) : Set (ι → ℝ)) := h
  rw [𝒯.F_rat, mem_singleton_iff, vadd_eq_add, add_eq_right] at h1
  exact h1

/-- Every linear map passes the test at an old point. -/
theorem derivTest_rat {f : (ι → ℚ) → ℚ} {g : (ι → ℝ) → ℝ} (hf : ∀ u, 𝒯.IsExt f u (g u))
    (q : ι → ℚ) (A : (ι → ℝ) →L[ℝ] ℝ) : 𝒯.DerivTest f (rat q) (g (rat q)) A := by
  rw [𝒯.derivTest_iff hf, 𝒯.F_rat]
  exact .of_subsingleton subsingleton_singleton

/-- Under the composition condition the derivative along the flat of `u` maps directions of that
flat to directions of the flat of `g u`. -/
theorem deriv_maps (𝒮 : Tests κ) {g : (ι → ℝ) → κ → ℝ} {u : ι → ℝ} {A : (ι → ℝ) →L[ℝ] κ → ℝ}
    (hg : HasFDerivWithinAt g A (𝒯.F u) u) (h : ∀ᶠ v in 𝓝[𝒯.F u] u, g v ∈ 𝒮.F (g u))
    {w : ι → ℝ} (hw : w ∈ (𝒯.F u).direction) : A w ∈ (𝒮.F (g u)).direction := by
  have hd : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • w) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const w
  have hs : ∀ n : ℕ, u + (1 / ((n : ℝ) + 1)) • w ∈ 𝒯.F u := fun n => by
    have := AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.smul_mem _ (1 / ((n : ℝ) + 1)) hw) (𝒯.mem u)
    rwa [vadd_eq_add, add_comm] at this
  have h1 := hg.lim (c := fun n : ℕ => (n : ℝ) + 1) hd (Eventually.of_forall hs)
    (v := w) (tendsto_const_nhds.congr fun n => by
      rw [smul_smul, mul_one_div_cancel (by positivity), one_smul])
  have h2 : Tendsto (fun n : ℕ => u + (1 / ((n : ℝ) + 1)) • w) atTop (𝓝[𝒯.F u] u) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_const_nhds.add hd, Eventually.of_forall hs⟩
  refine (Submodule.isClosed_of_finiteDimensional _).mem_of_tendsto h1 ?_
  filter_upwards [h2.eventually h] with n hn
  exact Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hn (𝒮.mem _))

/-- The chain rule on the two flats. -/
theorem chain (𝒮 : Tests κ) {g : (ι → ℝ) → κ → ℝ} {h : (κ → ℝ) → ℝ} {u : ι → ℝ}
    {A : (ι → ℝ) →L[ℝ] κ → ℝ} {B : (κ → ℝ) →L[ℝ] ℝ} (hg : HasFDerivWithinAt g A (𝒯.F u) u)
    (hh : HasFDerivWithinAt h B (𝒮.F (g u)) (g u)) (H : ∀ᶠ v in 𝓝[𝒯.F u] u, g v ∈ 𝒮.F (g u)) :
    HasFDerivWithinAt (h ∘ g) (B.comp A) (𝒯.F u) u :=
  hh.comp_of_tendsto _ hg (tendsto_nhdsWithin_iff.2 ⟨hg.continuousWithinAt, H⟩)

open Classical in
/-- The indicator of a wall through `u` has derivative zero along the flat of `u`. -/
theorem indicator_deriv {H : Set (ι → ℝ)} (hF : ∀ v ∈ H, (𝒯.F v : Set (ι → ℝ)) ⊆ H) {u : ι → ℝ}
    (hu : u ∈ H) :
    HasFDerivWithinAt (fun v => if v ∈ H then (1 : ℝ) else 0) (0 : (ι → ℝ) →L[ℝ] ℝ) (𝒯.F u) u :=
  (hasFDerivWithinAt_const (1 : ℝ) u _).congr (fun v hv => by simp [hF u hu hv]) (by simp [hu])

end Tests

/-! ### Polytopes -/

/-- A real vector killed by every rational form that kills `W` is a real combination of members of
`W`: rational elimination, done with a basis of `ℝ` over `ℚ`. -/
theorem mem_span_rat (W : Submodule ℚ (ι → ℚ)) (v : ι → ℝ)
    (h : ∀ a, (∀ d ∈ W, dot a d = 0) → lin a v = 0) : v ∈ Submodule.span ℝ (rat '' (W : Set (ι → ℚ))) := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  let T := Finset.univ.biUnion fun i => (b.repr (v i)).support
  have hv : v = ∑ j ∈ T, b j • rat (fun i => b.repr (v i) j) := by
    ext i
    have h1 : v i = ∑ j ∈ (b.repr (v i)).support, b.repr (v i) j • b j := by
      conv_lhs => rw [← b.linearCombination_repr (v i), Finsupp.linearCombination_apply]
      rfl
    have h2 : ∑ j ∈ (b.repr (v i)).support, b.repr (v i) j • b j = ∑ j ∈ T, b.repr (v i) j • b j :=
      Finset.sum_subset (Finset.subset_biUnion_of_mem (fun i => (b.repr (v i)).support)
        (Finset.mem_univ i)) fun j _ hj => by rw [Finsupp.notMem_support_iff.1 hj, zero_smul]
    rw [h1.trans h2, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [rat, Rat.smul_def, mul_comm]
  rw [hv]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).1 fun φ hφ => ?_
  have hdot : ∀ p, dot (fun i => φ (Pi.single i 1)) p = φ p := fun p => by
    have h : p = ∑ i, p i • Pi.single (M := fun _ => ℚ) i 1 := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [h, map_sum]
    simp only [dot, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h3 := h (fun i => φ (Pi.single i 1)) fun d hd => by
    rw [hdot]; exact (Submodule.mem_dualAnnihilator φ).1 hφ d hd
  rw [← hdot]
  have h4 := congrArg (fun x => b.repr x j) h3
  have h5 : lin (fun i => φ (Pi.single i 1)) v = ∑ i, φ (Pi.single i 1) • v i := by
    simp [lin, Rat.smul_def]
  simp only [h5, map_sum, map_smul, map_zero, FunLike.coe_sum, Finset.sum_apply,
    smul_apply, FunLike.coe_zero, Pi.zero_apply, smul_eq_mul] at h4
  exact h4

/-- The points satisfying every rational affine equation that `u` satisfies. -/
def realFlat (u : ι → ℝ) : AffineSubspace ℝ (ι → ℝ) where
  carrier := {v | ∀ c ∈ LinearMap.ker (eqns u), lin c.1 v = c.2}
  smul_vsub_vadd_mem' r p q w hp hq hw c hc := by
    have e : r • (p -ᵥ q) +ᵥ w = r • p + ((-r) • q + w) := by
      simp only [vsub_eq_sub, vadd_eq_add]; module
    rw [e, lin_add, lin_add, lin_smul, lin_smul, hp c hc, hq c hc, hw c hc]
    ring

theorem mem_realFlat {u v : ι → ℝ} : v ∈ realFlat u ↔
    ∀ (a : ι → ℚ) (s : ℚ), lin a u = s → lin a v = s :=
  ⟨fun h a s hs => h (a, s) (mem_eqns.2 hs), fun h c hc => h c.1 c.2 (mem_eqns.1 hc)⟩

theorem rat_mem_realFlat {u : ι → ℝ} {p : ι → ℚ} : rat p ∈ realFlat u ↔ p ∈ flatOf u := by
  rw [mem_flatOf]
  refine forall₂_congr fun c _ => ?_
  rw [lin_rat']; norm_cast

/-- Rational points of `flat`, and the flat they span: `F_u` is the real affine span of `L_u`. -/
theorem realFlat_eq_span (u : ι → ℝ) :
    realFlat u = affineSpan ℝ (rat '' (flatOf u : Set (ι → ℚ))) := by
  apply le_antisymm
  · intro v hv
    obtain ⟨A, hA, hAL⟩ := liesOn_flatOf u
    obtain ⟨p, hp⟩ := hA.1.nonempty
    have hpL := hAL hp
    have h1 : v - rat p ∈ Submodule.span ℝ (rat '' ((flatOf u).direction : Set (ι → ℚ))) := by
      refine mem_span_rat _ _ fun a ha => ?_
      have h2 : lin a u = dot a p := by
        refine liesOn_hyperplane.1 ⟨A, hA, fun q hq => ?_⟩
        have := ha (q - p) (AffineSubspace.vsub_mem_direction (hAL hq) hpL)
        rw [sub_eq_add_neg, dot_add, show -p = (-1 : ℚ) • p by simp, dot_smul] at this
        linarith
      rw [sub_eq_add_neg, lin_add, show -rat p = (-1 : ℝ) • rat p by simp, lin_smul,
        mem_realFlat.1 hv a _ h2, lin_rat']
      ring
    have h3 : Submodule.span ℝ (rat '' ((flatOf u).direction : Set (ι → ℚ))) ≤
        (affineSpan ℝ (rat '' (flatOf u : Set (ι → ℚ)))).direction := by
      rw [Submodule.span_le]
      rintro _ ⟨d, hd, rfl⟩
      have h4 : d + p ∈ flatOf u := AffineSubspace.vadd_mem_of_mem_direction hd hpL
      have h5 := AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ _ (mem_image_of_mem rat h4)) (subset_affineSpan ℝ _ (mem_image_of_mem rat hpL))
      have h6 : rat (d + p) -ᵥ rat p = rat d := by ext i; simp [rat]
      rwa [h6] at h5
    have := AffineSubspace.vadd_mem_of_mem_direction (h3 h1)
      (subset_affineSpan ℝ _ (mem_image_of_mem rat hpL))
    simpa using this
  · rw [affineSpan_le]
    rintro _ ⟨p, hp, rfl⟩
    exact rat_mem_realFlat.2 hp

/-- Every accepted polytope contains a relative neighborhood of `u` in its flat. -/
theorem real_near {u : ι → ℝ} {P : Set (ι → ℚ)} (hP : u ∈ real P) :
    ∀ᶠ v in 𝓝[realFlat u] u, v ∈ real P := by
  classical
  obtain ⟨κ, _, z, w, hz, hind, hw, hw1, hwu⟩ := eq_pos_convex_span_of_mem_convexHull hP
  choose p hp hpz using fun i => hz (mem_range_self i)
  -- the barycentric coordinates are given by a continuous map
  let Φ : (κ → ℝ) →ₗ[ℝ] (ι → ℝ) × ℝ :=
    { toFun := fun c => (∑ i, c i • z i, ∑ i, c i)
      map_add' := fun c d => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [mul_smul, Finset.smul_sum, Finset.mul_sum] }
  have hΦ : LinearMap.ker Φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have h1 : ∑ i, c i • z i = 0 := congrArg Prod.fst hc
    have h2 : ∑ i, c i = 0 := congrArg Prod.snd hc
    funext i
    exact (affineIndependent_iff.1 hind) Finset.univ c h2 h1 i (Finset.mem_univ i)
  obtain ⟨Ψ, hΨ⟩ := Φ.exists_leftInverse_of_injective hΦ
  have hΨc : Continuous fun v : ι → ℝ => Ψ (v, 1) :=
    (LinearMap.continuous_of_finiteDimensional Ψ).comp (by fun_prop)
  have hΨ' : ∀ c, Ψ (Φ c) = c := fun c => LinearMap.congr_fun hΨ c
  have hu : Ψ (u, 1) = w := by rw [← hΨ' w]; congr 1; exact Prod.ext hwu.symm hw1.symm
  have hpos : ∀ᶠ v in 𝓝[realFlat u] u, ∀ i, 0 < Ψ (v, 1) i := by
    refine eventually_all.2 fun i => ?_
    refine ((continuous_apply i).comp hΨc).continuousAt.continuousWithinAt.eventually
      (lt_mem_nhds ?_)
    simp only [Function.comp]; rw [hu]; exact hw i
  filter_upwards [hpos, self_mem_nhdsWithin] with v hv hvF
  have hne : Nonempty κ := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hw1
  obtain ⟨i₀⟩ := hne
  -- `v` is in the affine span of the points `z i`
  have hspan : v ∈ affineSpan ℝ (range z) := by
    let W : Submodule ℚ (ι → ℚ) := Submodule.span ℚ (range fun i => p i - p i₀)
    have h1 : v - rat (p i₀) ∈ Submodule.span ℝ (rat '' (W : Set (ι → ℚ))) := by
      refine mem_span_rat _ _ fun a ha => ?_
      have h2 : ∀ i, lin a (z i) = dot a (p i₀) := fun i => by
        have : dot a (p i - p i₀) = 0 := ha _ (Submodule.subset_span ⟨i, rfl⟩)
        rw [sub_eq_add_neg, dot_add, show -p i₀ = (-1 : ℚ) • p i₀ by simp, dot_smul] at this
        rw [← hpz i, lin_rat']; exact_mod_cast (by linarith : dot a (p i) = dot a (p i₀))
      have h3 : lin a u = dot a (p i₀) := by
        have h4 : lin a u = ∑ i, w i * lin a (z i) := by
          rw [← hwu]; simp only [lin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [h4]; simp only [h2]; rw [← Finset.sum_mul, hw1, one_mul]
      rw [sub_eq_add_neg, lin_add, show -rat (p i₀) = (-1 : ℝ) • rat (p i₀) by simp, lin_smul,
        mem_realFlat.1 hvF a _ h3, lin_rat']
      ring
    have hz0 : z i₀ ∈ affineSpan ℝ (range z) := subset_affineSpan ℝ _ (mem_range_self i₀)
    have h5 : Submodule.span ℝ (rat '' (W : Set (ι → ℚ))) ≤ (affineSpan ℝ (range z)).direction := by
      rw [Submodule.span_le]
      rintro _ ⟨d, hd, rfl⟩
      change rat d ∈ (affineSpan ℝ (range z)).direction
      induction hd using Submodule.span_induction with
      | mem d hd =>
        obtain ⟨i, rfl⟩ := hd
        have := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (mem_range_self i)) hz0
        rw [← hpz i, ← hpz i₀] at this
        convert this using 1
        ext j; simp [rat]
      | zero => convert Submodule.zero_mem _; ext j; simp [rat]
      | add d e _ _ h1 h2 => convert Submodule.add_mem _ h1 h2 using 1; ext j; simp [rat]
      | smul r d _ h1 => convert Submodule.smul_mem _ (r : ℝ) h1 using 1; ext j; simp [rat]
    have := AffineSubspace.vadd_mem_of_mem_direction (h5 h1) hz0
    rw [← hpz i₀] at this
    simpa using this
  obtain ⟨c, hc1, hcv⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hspan
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hc1] at hcv
  have hc : Ψ (v, 1) = c := by rw [← hΨ' c]; congr 1; exact Prod.ext hcv hc1.symm
  rw [hc] at hv
  rw [hcv]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => (hv i).le) hc1
    fun i _ => subset_convexHull ℝ _ (hz (mem_range_self i))

/-- The hyperplane of a rational affine equation. -/
def hyper (a : ι → ℚ) (s : ℚ) : Set (ι → ℝ) := {v | lin a v = s}

theorem isClosed_hyper (a : ι → ℚ) (s : ℚ) : IsClosed (hyper a s) :=
  isClosed_eq (by unfold lin; fun_prop) continuous_const

theorem realFlat_subset_hyper {a : ι → ℚ} {s : ℚ} {v : ι → ℝ} (hv : v ∈ hyper a s) :
    (realFlat v : Set (ι → ℝ)) ⊆ hyper a s := fun _ hw => mem_realFlat.1 hw a s hv

/-- The flat of `u` is cut out by finitely many rational hyperplanes. -/
theorem realFlat_finite (u : ι → ℝ) : ∃ S : Finset ((ι → ℚ) × ℚ),
    (∀ c ∈ S, u ∈ hyper c.1 c.2) ∧ (realFlat u : Set (ι → ℝ)) = ⋂ c ∈ S, hyper c.1 c.2 := by
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian (LinearMap.ker (eqns u)))
  have hS' : ∀ c ∈ S, u ∈ hyper c.1 c.2 := fun c hc => mem_eqns.1 (hS ▸ Submodule.subset_span hc)
  refine ⟨S, hS', Subset.antisymm (fun v hv => ?_) fun v hv c hc => ?_⟩
  · simp only [mem_iInter]
    exact fun c hc => mem_realFlat.1 hv _ _ (hS' c hc)
  · simp only [mem_iInter] at hv
    rw [← hS] at hc
    induction hc using Submodule.span_induction with
    | mem c hc => exact hv c hc
    | zero => simp [lin]
    | add c d _ _ h1 h2 =>
      simp only [Prod.fst_add, Prod.snd_add, Rat.cast_add, ← h1, ← h2]
      simp [lin, add_mul, Finset.sum_add_distrib]
    | smul r c _ h1 =>
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Rat.cast_mul, ← h1]
      simp [lin, mul_assoc, Finset.mul_sum]

/-- The tests by rational polytopes. -/
def polyTests (ι : Type*) [Fintype ι] : Tests ι where
  T := polysAt
  F := realFlat
  mem u := mem_realFlat.2 fun _ _ h => h
  near u P hP := (real_near hP.2).mono fun _ hv => ⟨hP.1, hv⟩
  small u O hO := by
    obtain ⟨A, hA, h1⟩ := exists_box u hO
    obtain ⟨B, hB, h2⟩ := liesOn_flatOf u
    exact ⟨A ∩ B, (isRelation_polysAt u).inter (boxesAt_subset u hA) hB, fun p hp =>
      ⟨h1 p hp.1, rat_mem_realFlat.2 (h2 hp.2)⟩⟩
  nonempty _ _ hP := hP.1.nonempty
  inter u _ hP _ hQ := (isRelation_polysAt u).inter hP hQ
  single _ := singleton_mem_iff.2 rfl
  walls u := by
    classical
    obtain ⟨S, -, h⟩ := realFlat_finite u
    refine ⟨S.image fun c => hyper c.1 c.2, by rw [h, Finset.set_biInter_finset_image], ?_⟩
    intro H hH
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hH
    exact ⟨isClosed_hyper _ _, fun v hv => realFlat_subset_hyper hv⟩

/-! ### Boxes -/

/-- The points with the same rational coordinates as `u`. -/
def boxFlat (u : ι → ℝ) : AffineSubspace ℝ (ι → ℝ) where
  carrier := {v | ∀ i, ∀ q : ℚ, u i = q → v i = q}
  smul_vsub_vadd_mem' r p q w hp hq hw i s hs := by
    simp [hp i s hs, hq i s hs, hw i s hs]

omit [Fintype ι] in
theorem mem_boxFlat {u v : ι → ℝ} : v ∈ boxFlat u ↔ ∀ i, ∀ q : ℚ, u i = q → v i = q := Iff.rfl

/-- The tests by rational boxes: this is the interval test in each coordinate. -/
def boxTests (ι : Type*) [Fintype ι] : Tests ι where
  T := boxesAt
  F := boxFlat
  mem _ _ _ h := h
  near := by
    rintro u _ ⟨l, r, rfl, h⟩
    have h1 : ∀ i, ∀ᶠ v : ι → ℝ in 𝓝[boxFlat u] u, (l i : ℝ) ≤ v i ∧ v i ≤ (r i : ℝ) := by
      intro i
      have hc : Tendsto (fun v : ι → ℝ => v i) (𝓝[boxFlat u] u) (𝓝 (u i)) :=
        (continuous_apply i).continuousAt.continuousWithinAt
      have hl : ∀ᶠ v : ι → ℝ in 𝓝[boxFlat u] u, (l i : ℝ) ≤ v i := by
        rcases (h i).1.eq_or_lt with e | e
        · filter_upwards [self_mem_nhdsWithin] with v hv
          exact (hv i _ e.symm).ge
        · exact (hc.eventually (lt_mem_nhds e)).mono fun _ => le_of_lt
      have hr : ∀ᶠ v : ι → ℝ in 𝓝[boxFlat u] u, v i ≤ (r i : ℝ) := by
        rcases (h i).2.eq_or_lt with e | e
        · filter_upwards [self_mem_nhdsWithin] with v hv
          exact (hv i _ e).le
        · exact (hc.eventually (gt_mem_nhds e)).mono fun _ => le_of_lt
      exact hl.and hr
    exact (eventually_all.2 h1).mono fun v hv => ⟨l, r, rfl, hv⟩
  small u O hO := by
    classical
    obtain ⟨_, ⟨l, r, rfl, h⟩, h1⟩ := exists_box u hO
    have key : ∀ i, ∃ l' r' : ℚ, (l' : ℝ) ≤ u i ∧ u i ≤ r' ∧ l i ≤ l' ∧ r' ≤ r i ∧
        ∀ q : ℚ, u i = q → l' = q ∧ r' = q := by
      intro i
      by_cases hq : ∃ q : ℚ, u i = q
      · obtain ⟨q, hq⟩ := hq
        have h2 := h i
        rw [hq] at h2
        exact ⟨q, q, hq.ge, hq.le, by exact_mod_cast h2.1, by exact_mod_cast h2.2, fun s hs => by
          have : q = s := by exact_mod_cast hq.symm.trans hs
          exact ⟨this, this⟩⟩
      · exact ⟨l i, r i, (h i).1, (h i).2, le_rfl, le_rfl, fun q h => absurd ⟨q, h⟩ hq⟩
    choose l' r' h2 h3 h4 h5 h6 using key
    refine ⟨Icc l' r', ⟨l', r', rfl, fun i => ⟨h2 i, h3 i⟩⟩, fun p hp => ⟨h1 p
      ⟨fun i => (h4 i).trans (hp.1 i), fun i => (hp.2 i).trans (h5 i)⟩, fun i q hq => ?_⟩⟩
    have := h6 i q hq
    exact congrArg _ (le_antisymm (this.2 ▸ hp.2 i) (this.1 ▸ hp.1 i))
  nonempty _ _ hP := (boxesAt_subset _ hP).1.nonempty
  inter := by
    rintro u _ ⟨l, r, rfl, h⟩ _ ⟨l', r', rfl, h'⟩
    refine ⟨l ⊔ l', r ⊓ r', Icc_inter_Icc, fun i => ⟨?_, ?_⟩⟩
    · simp only [Pi.sup_apply, Rat.cast_max]; exact max_le (h i).1 (h' i).1
    · simp only [Pi.inf_apply, Rat.cast_min]; exact le_min (h i).2 (h' i).2
  single q := ⟨q, q, (Icc_self q).symm, fun _ => ⟨le_rfl, le_rfl⟩⟩
  walls u := by
    classical
    let S : Finset ι := {i | ∃ q : ℚ, u i = q}
    refine ⟨S.image fun i => {v | v i = u i}, ?_, ?_⟩
    · rw [Finset.set_biInter_finset_image]
      ext v
      simp only [SetLike.mem_coe, mem_boxFlat, mem_iInter, S, Finset.mem_filter, Finset.mem_univ,
        true_and, mem_ofPred_eq]
      exact ⟨fun h i ⟨q, hq⟩ => (h i q hq).trans hq.symm, fun h i q hq => (h i ⟨q, hq⟩).trans hq⟩
    · intro H hH
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hH
      obtain ⟨q, hq⟩ := (Finset.mem_filter.1 hi).2
      refine ⟨isClosed_eq (continuous_apply i) continuous_const, fun v hv w hw => ?_⟩
      have hv' : v i = u i := hv
      exact (hw i q (hv'.trans hq)).trans hq.symm

theorem realFlat_le_boxFlat (u : ι → ℝ) : realFlat u ≤ boxFlat u := by
  classical
  intro v hv i q hq
  have h : ∀ w : ι → ℝ, lin (Pi.single i 1) w = w i := fun w => by
    rw [lin, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]; simp
  have := mem_realFlat.1 hv (Pi.single i 1) q (by rw [h, hq])
  rwa [h] at this

/-- What passes the interval test passes the polytope test. -/
theorem good_of_box {g : (ι → ℝ) → ℝ} (h : (boxTests ι).Good g) : (polyTests ι).Good g :=
  ⟨h.rational, fun u => (h.cont u).mono (realFlat_le_boxFlat u)⟩

/-! ### Discontinuities and integrals -/

/-- `u` is on no rational hyperplane. -/
def Generic (u : ι → ℝ) : Prop := ∀ (a : ι → ℚ) (s : ℚ), a ≠ 0 → lin a u ≠ s

theorem realFlat_generic {u : ι → ℝ} (h : Generic u) : (realFlat u : Set (ι → ℝ)) = univ := by
  refine eq_univ_of_forall fun v => mem_realFlat.2 fun a s hs => ?_
  by_cases ha : a = 0
  · subst ha; simpa [lin] using hs
  · exact absurd hs (h a s ha)

/-- At points on no rational hyperplane the test is ordinary continuity. -/
theorem continuousAt_of_generic {g : (ι → ℝ) → ℝ} (hg : (polyTests ι).Good g) {u : ι → ℝ}
    (h : Generic u) : ContinuousAt g u := by
  have : ContinuousWithinAt g (realFlat u : Set (ι → ℝ)) u := hg.cont u
  rwa [realFlat_generic h, continuousWithinAt_univ] at this

/-- The discontinuities lie in a countable union of rational hyperplanes. -/
theorem discontinuities_subset {g : (ι → ℝ) → ℝ} (hg : (polyTests ι).Good g) :
    {u | ¬ ContinuousAt g u} ⊆ ⋃ c : {a : ι → ℚ // a ≠ 0} × ℚ, hyper c.1.1 c.2 := by
  intro u hu
  by_contra h
  refine hu (continuousAt_of_generic hg fun a s ha hs => h ?_)
  exact mem_iUnion.2 ⟨(⟨a, ha⟩, s), hs⟩

/-- No accepted polytope certifies avoidance of the entire union. -/
theorem no_certificate [Nonempty ι] {u : ι → ℝ} {P : Set (ι → ℚ)} (hP : P ∈ polysAt u) :
    ∃ p ∈ P, ∃ (a : ι → ℚ) (s : ℚ), a ≠ 0 ∧ rat p ∈ hyper a s := by
  obtain ⟨p, hp⟩ := hP.1.nonempty
  exact ⟨p, hp, 1, dot 1 p, one_ne_zero, lin_rat' _ _⟩

open MeasureTheory

theorem volume_hyper {a : ι → ℚ} (ha : a ≠ 0) (s : ℚ) : volume (hyper a s) = 0 := by
  classical
  let H : AffineSubspace ℝ (ι → ℝ) :=
    { carrier := hyper a s
      smul_vsub_vadd_mem' := fun r p q w hp hq hw => by
        have e : r • (p -ᵥ q) +ᵥ w = r • p + ((-r) • q + w) := by
          simp only [vsub_eq_sub, vadd_eq_add]; module
        change lin a _ = _
        rw [e, lin_add, lin_add, lin_smul, lin_smul, show lin a p = s from hp,
          show lin a q = s from hq, show lin a w = s from hw]
        ring }
  refine Measure.addHaar_affineSubspace volume H fun h => ?_
  have h1 : ∀ v, lin a v = s := fun v => (h ▸ AffineSubspace.mem_top ℝ _ v : v ∈ H)
  refine ha (funext fun i => ?_)
  have h2 := h1 0
  have h3 := h1 (Pi.single i 1)
  simp [lin, Pi.single_apply] at h2 h3
  rw [Pi.zero_apply, h3]
  exact_mod_cast h2.symm

theorem ae_generic : ∀ᵐ u : ι → ℝ, Generic u := by
  have : ∀ᵐ u : ι → ℝ, ∀ c : {a : ι → ℚ // a ≠ 0} × ℚ, u ∉ hyper c.1.1 c.2 :=
    ae_all_iff.2 fun c => measure_eq_zero_iff_ae_notMem.1 (volume_hyper c.1.2 c.2)
  filter_upwards [this] with u hu a s ha hs
  exact hu (⟨a, ha⟩, s) hs

/-- On a rectangle where it is bounded, an extension is Riemann integrable, and the value is its
Lebesgue integral. -/
theorem riemann {g : (ι → ℝ) → ℝ} (hg : (polyTests ι).Good g) (I : BoxIntegral.Box ι)
    (hb : ∃ C : ℝ, ∀ x ∈ BoxIntegral.Box.Icc I, ‖g x‖ ≤ C) :
    BoxIntegral.HasIntegral I BoxIntegral.IntegrationParams.Riemann g
      volume.toBoxAdditive.toSMul (∫ x in I, g x) :=
  AEContinuous.hasBoxIntegral (E := ℝ) (I := I) (f := g) volume hb
    (ae_generic.mono fun _ h => continuousAt_of_generic hg h) BoxIntegral.IntegrationParams.Riemann

open Classical in
theorem good_hyper (a : ι → ℚ) (s : ℚ) :
    (polyTests ι).Good fun v => if v ∈ hyper a s then 1 else 0 :=
  (polyTests ι).good_indicator (isClosed_hyper a s) fun _ hv => realFlat_subset_hyper hv

open Classical in
/-- The indicator of a rational hyperplane has Riemann integral zero over every rectangle. -/
theorem riemann_hyper {a : ι → ℚ} (ha : a ≠ 0) (s : ℚ) (I : BoxIntegral.Box ι) :
    BoxIntegral.HasIntegral I BoxIntegral.IntegrationParams.Riemann
      (fun v => if v ∈ hyper a s then (1 : ℝ) else 0) volume.toBoxAdditive.toSMul 0 := by
  have h := riemann (good_hyper a s) I ⟨1, fun x _ => by split_ifs <;> simp⟩
  have h0 : ∫ x in (I : Set (ι → ℝ)), (if x ∈ hyper a s then (1 : ℝ) else 0) = 0 := by
    refine integral_eq_zero_of_ae (ae_restrict_of_ae ?_)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (volume_hyper ha s)] with x hx
    simp [hx]
  rwa [h0] at h

open Classical in
/-- The indicator of a rational hyperplane is not continuous at any of its points. -/
theorem hyper_not_continuousAt {a : ι → ℚ} (ha : a ≠ 0) {s : ℚ} {u : ι → ℝ} (hu : u ∈ hyper a s) :
    ¬ ContinuousAt (fun v => if v ∈ hyper a s then (1 : ℝ) else 0) u := by
  intro hc
  have h1 : ∀ᶠ v in 𝓝 u, v ∈ hyper a s := by
    have := hc.eventually (lt_mem_nhds (show (0 : ℝ) < _ by simp only [hu, ite_true]; exact one_pos))
    filter_upwards [this] with v hv
    by_contra h; simp [h] at hv
  have h2 := Measure.measure_pos_of_mem_nhds volume h1
  exact h2.ne' (volume_hyper ha s)

/-- The diagonal of the plane. -/
theorem mem_diagonal {v : Fin 2 → ℝ} : v ∈ hyper ![1, -1] 0 ↔ v 0 = v 1 := by
  simp [hyper, lin, Fin.sum_univ_two, add_neg_eq_zero]

open Classical in
/-- The indicator of the diagonal passes the polytope test everywhere and fails the box test at
`(√2, √2)`. -/
theorem diagonal : (polyTests (Fin 2)).Good (fun v => if v 0 = v 1 then 1 else 0) ∧
    ¬ ContinuousWithinAt (fun v : Fin 2 → ℝ => if v 0 = v 1 then (1 : ℝ) else 0)
      ((boxTests (Fin 2)).F fun _ => √2) fun _ => √2 := by
  have ha : (![1, -1] : Fin 2 → ℚ) ≠ 0 := fun h => by simpa using congrFun h 0
  constructor
  · have := good_hyper (![1, -1] : Fin 2 → ℚ) 0
    simpa only [mem_diagonal] using this
  · have hF : (((boxTests (Fin 2)).F fun _ => √2 : AffineSubspace ℝ (Fin 2 → ℝ)) :
        Set (Fin 2 → ℝ)) = univ :=
      eq_univ_of_forall fun v i q hq => absurd ⟨q, hq.symm⟩ irrational_sqrt_two
    rw [hF, continuousWithinAt_univ]
    have := hyper_not_continuousAt ha (s := 0) (u := fun _ => √2) (mem_diagonal.2 rfl)
    simpa only [mem_diagonal] using this

/-! ### Changing the frame -/

/-- Relative continuity in every translated rational frame is ordinary continuity. -/
theorem all_frames {g : (ι → ℝ) → ℝ} :
    (∀ t u : ι → ℝ, ContinuousWithinAt g ((fun v => v - t) ⁻¹' (realFlat (u - t))) u) ↔
      Continuous g := by
  refine ⟨fun h => continuous_iff_continuousAt.2 fun u => ?_, fun h t u =>
    h.continuousAt.continuousWithinAt⟩
  obtain ⟨w, hw⟩ := (ae_generic (ι := ι)).exists
  have h1 := h (u - w) u
  rwa [sub_sub_cancel, realFlat_generic hw, preimage_univ, continuousWithinAt_univ] at h1

/-! ### Maps that preserve all tests -/

/-- A rational affine map. -/
def affMap (M : κ → ι → ℚ) (c : κ → ℚ) (v : ι → ℝ) : κ → ℝ := fun k => lin (M k) v + c k

/-- Rational affine maps satisfy the composition condition, on the whole flat. -/
theorem affMap_maps (M : κ → ι → ℚ) (c : κ → ℚ) {u v : ι → ℝ} (hv : v ∈ realFlat u) :
    affMap M c v ∈ realFlat (affMap M c u) := by
  have key : ∀ (a : κ → ℚ) (w : ι → ℝ), lin a (affMap M c w) = lin (∑ k, a k • M k) w + dot a c := by
    intro a w
    simp only [lin, affMap, dot, mul_add, Finset.sum_add_distrib, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  refine mem_realFlat.2 fun a s hs => ?_
  rw [key] at hs ⊢
  rw [mem_realFlat.1 hv _ (s - dot a c) (by push_cast; linarith)]
  push_cast; ring

omit [Fintype κ] in
theorem affMap_good (M : κ → ι → ℚ) (c : κ → ℚ) (k : κ) :
    (polyTests ι).Good fun u => affMap M c u k :=
  ⟨fun q => ⟨dot (M k) q + c k, by simp [affMap, lin_rat']⟩, fun u =>
    (by unfold affMap lin; fun_prop : Continuous fun u => affMap M c u k).continuousAt.continuousWithinAt⟩

/-- In one dimension the composition condition says that `g` is locally constant at irrational
inputs with rational output. -/
theorem compose_one (g : ℝ → ℝ) :
    (∀ u : Unit → ℝ, ∀ᶠ v in 𝓝[(boxTests Unit).F u] u,
      (fun _ : Unit => g (v ())) ∈ (boxTests Unit).F fun _ => g (u ())) ↔
    ∀ x, Irrational x → ¬ Irrational (g x) → ∀ᶠ y in 𝓝 x, g y = g x := by
  have hc : Continuous fun y : ℝ => (fun _ : Unit => y) := by fun_prop
  constructor
  · intro H x hx hg
    obtain ⟨q, hq⟩ := not_not.1 hg
    have h1 := H fun _ => x
    have hF : (((boxTests Unit).F fun _ => x : AffineSubspace ℝ (Unit → ℝ)) : Set (Unit → ℝ)) = univ :=
      eq_univ_of_forall fun v i q hq => absurd ⟨q, hq.symm⟩ hx
    rw [hF, nhdsWithin_univ] at h1
    filter_upwards [hc.continuousAt.eventually h1] with y hy
    exact (hy () q hq.symm).trans hq
  · intro H u
    by_cases hu : Irrational (u ())
    · by_cases hg : Irrational (g (u ()))
      · exact Eventually.of_forall fun v i q hq => absurd ⟨q, hq.symm⟩ hg
      · refine Eventually.filter_mono nhdsWithin_le_nhds ?_
        filter_upwards [(continuous_apply ()).continuousAt.eventually (H _ hu hg)] with v hv i q hq
        exact hv.trans hq
    · obtain ⟨q, hq⟩ := not_not.1 hu
      filter_upwards [self_mem_nhdsWithin] with v hv i s hs
      have : v () = u () := (hv () q hq.symm).trans hq
      simpa only [this] using hs

/-! ### Descending through hyperplanes (Section 10) -/

/-- Any rational flat properly containing `L(x_u)` is cut by a rational hyperplane through `u` that
contains `L(x_u)`, and the cut has dimension one less.  So the number of successive proper hyperplane
descents through `x_u` is `n - dim L(x_u)`. -/
theorem descend {u : ι → ℝ} {G : AffineSubspace ℚ (ι → ℚ)} (hG : flatOf u < G) :
    ∃ (a : ι → ℚ) (s : ℚ) (G' : AffineSubspace ℚ (ι → ℚ)), lin a u = s ∧
      (∀ p, p ∈ G' ↔ p ∈ G ∧ dot a p = s) ∧ flatOf u ≤ G' ∧
      Module.finrank ℚ G'.direction + 1 = Module.finrank ℚ G.direction := by
  classical
  obtain ⟨hle, w, hwG, hwL⟩ := lt_iff_le_and_exists_mem_notMem.1 hG
  rw [mem_flatOf] at hwL
  push Not at hwL
  obtain ⟨⟨a, s⟩, hc, hne⟩ := hwL
  obtain ⟨A, hA, hAL⟩ := liesOn_flatOf u
  obtain ⟨p₀, hp₀⟩ := hA.1.nonempty
  have hp₀L := hAL hp₀
  have hp₀s : dot a p₀ = s := (mem_flatOf.1 hp₀L) (a, s) hc
  let φ : (ι → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := dot a, map_add' := dot_add a, map_smul' := dot_smul a }
  let G' : AffineSubspace ℚ (ι → ℚ) := AffineSubspace.mk' p₀ (G.direction ⊓ LinearMap.ker φ)
  have hsub : ∀ p, dot a (p - p₀) = dot a p - s := fun p => by
    have := φ.map_sub p p₀
    change dot a (p - p₀) = dot a p - dot a p₀ at this
    rw [this, hp₀s]
  have hmem : ∀ p, p ∈ G' ↔ p ∈ G ∧ dot a p = s := by
    intro p
    rw [AffineSubspace.mem_mk', Submodule.mem_inf, vsub_eq_sub, LinearMap.mem_ker]
    refine and_congr ?_ ?_
    · rw [← vsub_eq_sub, AffineSubspace.vsub_right_mem_direction_iff_mem (hle hp₀L)]
    · change dot a (p - p₀) = 0 ↔ _
      rw [hsub, sub_eq_zero]
  refine ⟨a, s, G', mem_eqns.1 hc, hmem, fun p hp => (hmem p).2 ⟨hle hp, hp (a, s) hc⟩, ?_⟩
  rw [AffineSubspace.direction_mk']
  have hψ : LinearMap.range (φ.domRestrict G.direction) = ⊤ := by
    refine LinearMap.range_eq_top.2 (LinearMap.surjective fun h => ?_)
    have h1 := LinearMap.congr_fun h ⟨w - p₀, AffineSubspace.vsub_mem_direction hwG (hle hp₀L)⟩
    change dot a (w - p₀) = 0 at h1
    rw [hsub, sub_eq_zero] at h1
    exact hne h1
  have h1 := (φ.domRestrict G.direction).finrank_range_add_finrank_ker
  rw [hψ, finrank_top, Module.finrank_self] at h1
  have h2 : Module.finrank ℚ (LinearMap.ker (φ.domRestrict G.direction)) =
      Module.finrank ℚ ↥(G.direction ⊓ LinearMap.ker φ) := by
    rw [LinearMap.ker_domRestrict]
    exact (Submodule.submoduleOfEquivInf _ _).finrank_eq
  omega

end MedianConvex
