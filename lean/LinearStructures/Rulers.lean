import Mathlib

/-!
# A differentiable structure from ruled chains (Section 5 of `spacetime.tex`)

`Passes A e f x` is the test of the paper: near `x`, differences of `f` between old points are,
to within any `ε`, a linear function of the differences of the coordinates `e`.  For a
continuous `f` it holds throughout an open set exactly when `f` is a continuously differentiable
function of the coordinates there.  A family of functions that passes the test against
coordinates taken from the family gives a `C¹` manifold, and only one.
-/

namespace LinearStructures.Rulers

open Set Topology Filter
open scoped Manifold ContDiff

section Test

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The test on old points. -/
def Passes {X : Type*} [TopologicalSpace X] (A : Set X) (e : X → E) (f : X → F) (x : X) : Prop :=
  ∀ ε > 0, ∃ N ∈ 𝓝 x, ∃ L : E →L[ℝ] F, ∀ p ∈ A, p ∈ N → ∀ q ∈ A, q ∈ N →
    ‖f p - f q - L (e p - e q)‖ ≤ ε * ‖e p - e q‖

/-- The test on a dense set gives the test for all points. -/
theorem Passes.all {X : Type*} [TopologicalSpace X] {A V : Set X} (hA : Dense A) (hV : IsOpen V)
    {e : X → E} {f : X → F} (he : ContinuousOn e V) (hf : ContinuousOn f V) {x : X} (hx : x ∈ V)
    (h : Passes A e f x) : ∀ ε > 0, ∃ N ∈ 𝓝 x, ∃ L : E →L[ℝ] F, ∀ p ∈ N, ∀ q ∈ N,
      ‖f p - f q - L (e p - e q)‖ ≤ ε * ‖e p - e q‖ := by
  intro ε hε
  obtain ⟨N, hN, L, h1⟩ := h ε hε
  obtain ⟨O, hO, hOo, hxO⟩ := mem_nhds_iff.1 (inter_mem hN (hV.mem_nhds hx))
  refine ⟨O, hOo.mem_nhds hxO, L, fun p hp q hq => ?_⟩
  have hd : (p, q) ∈ closure ((O ×ˢ O) ∩ (A ×ˢ A)) :=
    (hA.prod hA).open_subset_closure_inter (hOo.prod hOo) ⟨hp, hq⟩
  have hc : ContinuousOn (fun z : X × X => (‖f z.1 - f z.2 - L (e z.1 - e z.2)‖,
      ε * ‖e z.1 - e z.2‖)) (O ×ˢ O) := by
    have e1 : ContinuousOn (fun z : X × X => e z.1) (O ×ˢ O) :=
      he.comp continuousOn_fst fun z hz => (hO hz.1).2
    have e2 : ContinuousOn (fun z : X × X => e z.2) (O ×ˢ O) :=
      he.comp continuousOn_snd fun z hz => (hO hz.2).2
    have f1 : ContinuousOn (fun z : X × X => f z.1) (O ×ˢ O) :=
      hf.comp continuousOn_fst fun z hz => (hO hz.1).2
    have f2 : ContinuousOn (fun z : X × X => f z.2) (O ×ˢ O) :=
      hf.comp continuousOn_snd fun z hz => (hO hz.2).2
    exact ((f1.sub f2).sub (L.continuous.comp_continuousOn (e1.sub e2))).norm.prodMk
      (continuousOn_const.mul (e1.sub e2).norm)
  have hc' := (hc (p, q) ⟨hp, hq⟩).mono_left
    (nhdsWithin_mono (p, q) (inter_subset_left : (O ×ˢ O) ∩ (A ×ˢ A) ⊆ O ×ˢ O))
  have := mem_closure_iff_nhdsWithin_neBot.1 hd
  exact isClosed_le_prod.mem_of_tendsto hc' (eventually_mem_nhdsWithin.mono fun z hz =>
    h1 _ hz.2.1 (hO hz.1.1).1 _ hz.2.2 (hO hz.1.2).1)

variable {g : E → F} {U : Set E}

theorem opNorm_le_of_near {L : E →L[ℝ] F} {C : ℝ} (hC : 0 ≤ C) {x : E} {N : Set E} (hN : N ∈ 𝓝 x)
    (h : ∀ p ∈ N, ‖L (p - x)‖ ≤ C * ‖p - x‖) : ‖L‖ ≤ C := by
  refine L.opNorm_le_of_nhds_zero hC ?_
  have : Tendsto (fun v : E => x + v) (𝓝 0) (𝓝 x) := by
    have h1 : Continuous fun v : E => x + v := by fun_prop
    simpa using h1.tendsto 0
  filter_upwards [this hN] with v hv
  simpa using h _ hv

/-- Linear approximation of differences to within every `ε` gives a strict derivative. -/
theorem exists_strict [CompleteSpace F] {x : E}
    (h : ∀ ε > 0, ∃ N ∈ 𝓝 x, ∃ L : E →L[ℝ] F, ∀ p ∈ N, ∀ q ∈ N,
      ‖g p - g q - L (p - q)‖ ≤ ε * ‖p - q‖) : ∃ L : E →L[ℝ] F, HasStrictFDerivAt g L x := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := fun n => Nat.one_div_pos_of_nat
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose N hN L hL using fun n => h (ε n) (hε n)
  have hdist : ∀ m n, ‖L m - L n‖ ≤ ε m + ε n := by
    intro m n
    refine opNorm_le_of_near (add_nonneg (hε m).le (hε n).le) (inter_mem (hN m) (hN n))
      fun p hp => ?_
    have h1 := hL m p hp.1 x (mem_of_mem_nhds (hN m))
    have h2 := hL n p hp.2 x (mem_of_mem_nhds (hN n))
    have : (L m - L n) (p - x) = (g p - g x - L n (p - x)) - (g p - g x - L m (p - x)) := by
      simp
    rw [this, add_mul, add_comm]
    exact (norm_sub_le _ _).trans (add_le_add h2 h1)
  have hcau : CauchySeq L := by
    refine Metric.cauchySeq_iff'.2 fun δ hδ => ?_
    obtain ⟨M, hM⟩ := (hε0.eventually (gt_mem_nhds (half_pos hδ))).exists_forall_of_atTop
    refine ⟨M, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have := hM n hn; have := hM M le_rfl
    exact (hdist n M).trans_lt (by linarith)
  obtain ⟨L₀, hL₀⟩ := cauchySeq_tendsto_of_complete hcau
  have hlim : ∀ n, ‖L n - L₀‖ ≤ ε n := fun n => by
    have h1 : Tendsto (fun m => ‖L n - L m‖) atTop (𝓝 ‖L n - L₀‖) :=
      (tendsto_const_nhds.sub hL₀).norm
    have h2 : Tendsto (fun m => ε n + ε m) atTop (𝓝 (ε n)) := by
      simpa using tendsto_const_nhds.add hε0
    exact le_of_tendsto_of_tendsto' h1 h2 fun m => hdist n m
  refine ⟨L₀, .of_isLittleO (Asymptotics.isLittleO_iff.2 fun δ hδ => ?_)⟩
  obtain ⟨n, hn⟩ := (hε0.eventually (gt_mem_nhds (half_pos hδ))).exists
  filter_upwards [prod_mem_nhds (hN n) (hN n)] with z hz
  have h1 := hL n z.1 hz.1 z.2 hz.2
  have h2 : ‖(L n - L₀) (z.1 - z.2)‖ ≤ ε n * ‖z.1 - z.2‖ :=
    ((L n - L₀).le_opNorm _).trans (by gcongr; exact hlim n)
  have h3 : g z.1 - g z.2 - L₀ (z.1 - z.2) =
      (g z.1 - g z.2 - L n (z.1 - z.2)) + (L n - L₀) (z.1 - z.2) := by simp
  rw [h3]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  rw [← add_mul]
  gcongr
  linarith

/-- A function with a strict derivative at every point of an open set is `C¹` there. -/
theorem contDiffOn_of_strict (hU : IsOpen U) (h : ∀ x ∈ U, ∃ L : E →L[ℝ] F, HasStrictFDerivAt g L x) :
    ContDiffOn ℝ 1 g U := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp, contDiffOn_succ_iff_fderiv_of_isOpen hU,
    contDiffOn_zero]
  refine ⟨fun x hx => ?_, by simp, fun x hx => ContinuousAt.continuousWithinAt ?_⟩
  · obtain ⟨L, hL⟩ := h x hx
    exact hL.hasFDerivAt.differentiableAt.differentiableWithinAt
  obtain ⟨L, hL⟩ := h x hx
  rw [ContinuousAt, hL.hasFDerivAt.fderiv, Metric.tendsto_nhds]
  intro δ hδ
  have h1 := Asymptotics.isLittleO_iff.1 hL.isLittleO (half_pos hδ)
  obtain ⟨N, hN, M, hM, h2⟩ := mem_nhds_prod_iff.1 h1
  obtain ⟨O, hO, hOo, hxO⟩ := mem_nhds_iff.1 (inter_mem (inter_mem hN hM) (hU.mem_nhds hx))
  filter_upwards [hOo.mem_nhds hxO] with y hy
  obtain ⟨L', hL'⟩ := h y (hO hy).2
  rw [hL'.hasFDerivAt.fderiv, dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self hδ)
  refine (hL'.hasFDerivAt.sub L.hasFDerivAt).le_of_lip' (half_pos hδ).le ?_
  filter_upwards [hOo.mem_nhds hy] with z hz
  have := h2 (mk_mem_prod (hO hz).1.1 (hO hy).1.2)
  simp only [mem_ofPred_eq] at this
  convert this using 2
  simp only [Pi.sub_apply, map_sub]; abel

variable {X : Type*} [TopologicalSpace X]

/-- The test theorem: on an open set inside the coordinates `e`, a continuous function passes the
test on old points exactly when it is a `C¹` function of the coordinates. -/
theorem passes_iff [CompleteSpace F] {A V : Set X} (hA : Dense A) (e : OpenPartialHomeomorph X E) (hV : IsOpen V)
    (hVe : V ⊆ e.source) {f : X → F} (hf : ContinuousOn f V) :
    (∀ x ∈ V, Passes A e f x) ↔ ContDiffOn ℝ 1 (f ∘ e.symm) (e '' V) := by
  have hO : IsOpen (e '' V) := e.isOpen_image_of_subset_source hV hVe
  constructor
  · intro h
    refine contDiffOn_of_strict hO ?_
    rintro _ ⟨x, hx, rfl⟩
    refine exists_strict fun ε hε => ?_
    obtain ⟨N, hN, L, h1⟩ := (h x hx).all hA hV (e.continuousOn.mono hVe) hf hx ε hε
    refine ⟨e '' (N ∩ V), e.image_mem_nhds (hVe hx) (inter_mem hN (hV.mem_nhds hx)), L, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    simpa [e.left_inv (hVe hp.2), e.left_inv (hVe hq.2)] using h1 p hp.1 q hq.1
  · intro h x hx ε hε
    have h1 := (h.contDiffAt (hO.mem_nhds ⟨x, hx, rfl⟩)).hasStrictFDerivAt_fderiv one_ne_zero
    obtain ⟨N, hN, M, hM, h2⟩ := mem_nhds_prod_iff.1 (Asymptotics.isLittleO_iff.1 h1.isLittleO hε)
    refine ⟨e ⁻¹' (N ∩ M) ∩ V, inter_mem ((e.continuousAt (hVe hx)) (inter_mem hN hM))
      (hV.mem_nhds hx), fderiv ℝ (f ∘ e.symm) (e x), fun p _ hp q _ hq => ?_⟩
    have := h2 (mk_mem_prod hp.1.1 hq.1.2)
    simpa [e.left_inv (hVe hp.2), e.left_inv (hVe hq.2)] using this

end Test

/-! ### Compatible charts -/

section Atlas

variable {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] {G : StructureGroupoid H}

open OpenPartialHomeomorph in
/-- Compatibility can be checked through any family of charts that covers the space. -/
theorem compat_of_cover {𝒜 : Set (OpenPartialHomeomorph X H)} (hc : ∀ x, ∃ e ∈ 𝒜, x ∈ e.source)
    {φ ψ : OpenPartialHomeomorph X H} (h1 : ∀ e ∈ 𝒜, φ.symm ≫ₕ e ∈ G)
    (h2 : ∀ e ∈ 𝒜, e.symm ≫ₕ ψ ∈ G) : φ.symm ≫ₕ ψ ∈ G := by
  refine G.locality fun x hx => ?_
  obtain ⟨f, hf𝒜, hxf⟩ := hc (φ.symm x)
  let s := φ.target ∩ φ.symm ⁻¹' f.source
  have hs : IsOpen s := φ.symm.continuousOn_toFun.isOpen_inter_preimage φ.open_target f.open_source
  have xs : x ∈ s := by
    simp only [s, mem_inter_iff, mem_preimage, hxf, and_true]
    exact ((mem_inter_iff _ _ _).1 hx).1
  refine ⟨s, hs, xs, ?_⟩
  have A := G.trans (h1 f hf𝒜) (h2 f hf𝒜)
  have D : (φ.symm ≫ₕ f) ≫ₕ f.symm ≫ₕ ψ ≈ (φ.symm ≫ₕ ψ).restr s := calc
    (φ.symm ≫ₕ f) ≫ₕ f.symm ≫ₕ ψ = φ.symm ≫ₕ (f ≫ₕ f.symm) ≫ₕ ψ := by simp only [trans_assoc]
    _ ≈ φ.symm ≫ₕ ofSet f.source f.open_source ≫ₕ ψ :=
      EqOnSource.trans' (refl _) (EqOnSource.trans' (self_trans_symm _) (refl _))
    _ ≈ (φ.symm ≫ₕ ofSet f.source f.open_source) ≫ₕ ψ := by rw [trans_assoc]
    _ ≈ φ.symm.restr s ≫ₕ ψ := by rw [trans_of_set']; apply refl
    _ ≈ (φ.symm ≫ₕ ψ).restr s := by rw [restr_trans]
  exact G.mem_of_eqOnSource A (Setoid.symm D)

end Atlas

/-! ### The manifold given by a family of ruled chains -/

/-- Continuous functions, each on an open part of the space: the level functions of chains that
carry numbers. -/
structure Ruled (X κ : Type*) [TopologicalSpace X] where
  dom : κ → Set X
  f : κ → X → ℝ
  isOpen : ∀ k, IsOpen (dom k)
  cont : ∀ k, ContinuousOn (f k) (dom k)

variable {X κ ι : Type*} [TopologicalSpace X] [Fintype ι]

/-- The coordinates of `e` belong to the family. -/
def Ruled.Coord (R : Ruled X κ) (e : OpenPartialHomeomorph X (ι → ℝ)) : Prop :=
  ∀ i, ∃ k, e.source ⊆ R.dom k ∧ ∀ x ∈ e.source, e x i = R.f k x

/-- A smooth grid: coordinates from the family against which all of the family passes the test. -/
structure Ruled.SmoothGrid (R : Ruled X κ) (A : Set X) (e : OpenPartialHomeomorph X (ι → ℝ)) :
    Prop where
  coord : R.Coord e
  passes : ∀ k, ∀ x ∈ e.source ∩ R.dom k, Passes A e (R.f k) x

variable {R : Ruled X κ} {A : Set X}

theorem mem_groupoid {φ : OpenPartialHomeomorph (ι → ℝ) (ι → ℝ)} (h1 : ContDiffOn ℝ 1 φ φ.source)
    (h2 : ContDiffOn ℝ 1 φ.symm φ.target) : φ ∈ contDiffGroupoid 1 𝓘(ℝ, ι → ℝ) := by
  refine mem_groupoid_of_pregroupoid.2 ⟨?_, ?_⟩
  · simpa [contDiffPregroupoid] using h1
  · simpa [contDiffPregroupoid] using h2

theorem contDiffOn_change (hA : Dense A) {e e' : OpenPartialHomeomorph X (ι → ℝ)}
    (h : R.SmoothGrid A e) (h' : R.Coord e') :
    ContDiffOn ℝ 1 (e.symm ≫ₕ e') (e.symm ≫ₕ e').source := by
  have hs : (e.symm ≫ₕ e').source = e '' (e.source ∩ e'.source) := by
    rw [e.image_source_inter_eq']; simp
  rw [hs, contDiffOn_pi]
  intro i
  obtain ⟨k, hk, he⟩ := h' i
  have hV := e.open_source.inter e'.open_source
  have := (passes_iff hA e hV inter_subset_left ((R.cont k).mono fun x hx => hk hx.2)).1
    fun x hx => h.passes k x ⟨hx.1, hk hx.2⟩
  refine this.congr ?_
  rintro _ ⟨x, hx, rfl⟩
  simp [e.left_inv hx.1, he x hx.2]

/-- Any two smooth grids are compatible. -/
theorem compat (hA : Dense A) {e e' : OpenPartialHomeomorph X (ι → ℝ)}
    (h : R.SmoothGrid A e) (h' : R.SmoothGrid A e') :
    e.symm ≫ₕ e' ∈ contDiffGroupoid 1 𝓘(ℝ, ι → ℝ) := by
  refine mem_groupoid (contDiffOn_change hA h h'.coord) ?_
  have : (e.symm ≫ₕ e').symm = e'.symm ≫ₕ e := by
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
  rw [← OpenPartialHomeomorph.symm_source, this]
  exact contDiffOn_change hA h' h.coord

/-- The smooth grids as an atlas. -/
@[reducible] noncomputable def chartedSpace
    (hc : ∀ x, ∃ e : OpenPartialHomeomorph X (ι → ℝ), R.SmoothGrid A e ∧ x ∈ e.source) :
    ChartedSpace (ι → ℝ) X where
  atlas := {e | R.SmoothGrid A e}
  chartAt x := (hc x).choose
  mem_chart_source x := (hc x).choose_spec.2
  chart_mem_atlas x := (hc x).choose_spec.1

section Structure

variable [ChartedSpace (ι → ℝ) X] [IsManifold 𝓘(ℝ, ι → ℝ) 1 X]

omit [IsManifold 𝓘(ℝ, ι → ℝ) 1 X] in
/-- In a `C¹` structure for which the family is `C¹`, coordinates from the family are smooth
grids. -/
theorem smoothGrid_of_mem (hA : Dense A)
    (hR : ∀ k, ContMDiffOn 𝓘(ℝ, ι → ℝ) 𝓘(ℝ) 1 (R.f k) (R.dom k))
    {e : OpenPartialHomeomorph X (ι → ℝ)} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ι → ℝ) 1 X)
    (hc : R.Coord e) : R.SmoothGrid A e := by
  refine ⟨hc, fun k => ?_⟩
  have hV := e.open_source.inter (R.isOpen k)
  refine (passes_iff hA e hV inter_subset_left ((R.cont k).mono inter_subset_right)).2 ?_
  rw [← contMDiffOn_iff_contDiffOn]
  refine (hR k).comp ((contMDiffOn_symm_of_mem_maximalAtlas he).mono ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩; exact e.map_source hx.1
  · rintro _ ⟨x, hx, rfl⟩; simpa [e.left_inv hx.1] using hx.2

/-- A family with enough coordinates determines the `C¹` structure: its charts are the maps
compatible with the smooth grids, and these are defined from the family alone. -/
theorem maximalAtlas_eq (hA : Dense A)
    (hR : ∀ k, ContMDiffOn 𝓘(ℝ, ι → ℝ) 𝓘(ℝ) 1 (R.f k) (R.dom k))
    (hc : ∀ x, ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ι → ℝ) 1 X, R.Coord e ∧ x ∈ e.source) :
    IsManifold.maximalAtlas 𝓘(ℝ, ι → ℝ) 1 X = {φ | ∀ e, R.SmoothGrid A e →
      φ.symm ≫ₕ e ∈ contDiffGroupoid 1 𝓘(ℝ, ι → ℝ) ∧
      e.symm ≫ₕ φ ∈ contDiffGroupoid 1 𝓘(ℝ, ι → ℝ)} := by
  have hG : HasGroupoid X (contDiffGroupoid 1 𝓘(ℝ, ι → ℝ)) := inferInstance
  have hcov : ∀ x, ∃ e ∈ {e | e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ι → ℝ) 1 X ∧ R.SmoothGrid A e},
      x ∈ e.source := fun x => by
    obtain ⟨e, h1, h2, h3⟩ := hc x
    exact ⟨e, ⟨h1, smoothGrid_of_mem hA hR h1 h2⟩, h3⟩
  have key : ∀ φ : OpenPartialHomeomorph X (ι → ℝ), (∀ e, R.SmoothGrid A e →
      φ.symm ≫ₕ e ∈ contDiffGroupoid 1 𝓘(ℝ, ι → ℝ) ∧
      e.symm ≫ₕ φ ∈ contDiffGroupoid 1 𝓘(ℝ, ι → ℝ)) →
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ι → ℝ) 1 X := by
    intro φ h
    refine mem_maximalAtlas_iff.2 fun e' he' => ?_
    have he' := StructureGroupoid.subset_maximalAtlas (contDiffGroupoid 1 𝓘(ℝ, ι → ℝ)) he'
    exact ⟨compat_of_cover hcov (fun e he => (h e he.2).1)
        fun e he => StructureGroupoid.compatible_of_mem_maximalAtlas he.1 he',
      compat_of_cover hcov (fun e he => StructureGroupoid.compatible_of_mem_maximalAtlas he' he.1)
        fun e he => (h e he.2).2⟩
  refine Subset.antisymm (fun φ hφ e he => ?_) key
  have := key e fun e' he' => ⟨compat hA he he', compat hA he' he⟩
  exact ⟨StructureGroupoid.compatible_of_mem_maximalAtlas hφ this,
    StructureGroupoid.compatible_of_mem_maximalAtlas this hφ⟩

end Structure

/-- **Theorem.**  If near each point some of the functions are coordinates against which all of
the family passes the test, the smooth grids are the charts of a `C¹` manifold, and all functions
of the family are `C¹`. -/
theorem ruled_manifold (hA : Dense A)
    (hc : ∀ x, ∃ e : OpenPartialHomeomorph X (ι → ℝ), R.SmoothGrid A e ∧ x ∈ e.source) :
    let _ := chartedSpace hc
    IsManifold 𝓘(ℝ, ι → ℝ) 1 X ∧
      ∀ k, ContMDiffOn 𝓘(ℝ, ι → ℝ) 𝓘(ℝ) 1 (R.f k) (R.dom k) := by
  intro inst
  have hG : HasGroupoid X (contDiffGroupoid 1 𝓘(ℝ, ι → ℝ)) :=
    ⟨fun {e e'} he he' => compat hA he he'⟩
  have hM : IsManifold 𝓘(ℝ, ι → ℝ) 1 X := { hG with }
  refine ⟨hM, fun k x hx => ?_⟩
  obtain ⟨e, he, hxe⟩ := hc x
  have hmax : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ι → ℝ) 1 X :=
    StructureGroupoid.subset_maximalAtlas _ he
  have hV := e.open_source.inter (R.isOpen k)
  have h1 := (passes_iff hA e hV inter_subset_left ((R.cont k).mono inter_subset_right)).1
    (he.passes k)
  have h2 : ContMDiffOn 𝓘(ℝ, ι → ℝ) 𝓘(ℝ) 1 ((R.f k ∘ e.symm) ∘ e) (e.source ∩ R.dom k) :=
    (contMDiffOn_iff_contDiffOn.2 h1).comp
      ((contMDiffOn_of_mem_maximalAtlas hmax).mono inter_subset_left) fun y hy => ⟨y, hy, rfl⟩
  have h3 := (h2 x ⟨hxe, hx⟩).contMDiffAt (hV.mem_nhds ⟨hxe, hx⟩)
  refine (h3.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [e.open_source.mem_nhds hxe] with y hy
  simp [e.left_inv hy]

end LinearStructures.Rulers
