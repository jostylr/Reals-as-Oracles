import LinearStructures.Observers

/-!
# Numbers from agreement (Section 8 of `spacetime.tex`)

Given `n + 1` chains of which any `n` are coordinates, a numbering of the chains is acceptable if
each level function passes the test against the other `n`.  For `n ≥ 2` two acceptable numberings
differ by continuously differentiable changes of labels.  So the walls alone determine the
differentiable structure, as soon as they have an acceptable numbering.
-/

namespace LinearStructures.Rulers

open Set Topology Filter

/-! ### One variable -/

theorem differentiableAt_of_comp_right {χ g : ℝ → ℝ} {x g' : ℝ} (hg : HasStrictDerivAt g g' x)
    (h0 : g' ≠ 0) (h : DifferentiableAt ℝ (fun t => χ (g t)) x) : DifferentiableAt ℝ χ (g x) := by
  have h1 := hg.to_localInverse h0
  have h2 : hg.localInverse g g' x h0 (g x) = x :=
    (hg.hasStrictFDerivAt_equiv h0).localInverse_apply_image
  have h3 : DifferentiableAt ℝ ((fun t => χ (g t)) ∘ hg.localInverse g g' x h0) (g x) :=
    DifferentiableAt.comp _ (by rwa [h2]) h1.hasDerivAt.differentiableAt
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [(hg.hasStrictFDerivAt_equiv h0).eventually_right_inverse] with y hy
  exact congrArg χ hy.symm

theorem differentiableAt_of_comp_left {φ g : ℝ → ℝ} {x g' : ℝ} (hg : HasStrictDerivAt g g' (φ x))
    (h0 : g' ≠ 0) (hφ : ContinuousAt φ x) (h : DifferentiableAt ℝ (fun t => g (φ t)) x) :
    DifferentiableAt ℝ φ x := by
  have h1 := hg.to_localInverse h0
  have h3 : DifferentiableAt ℝ (hg.localInverse g g' (φ x) h0 ∘ fun t => g (φ t)) x :=
    DifferentiableAt.comp _ h1.hasDerivAt.differentiableAt h
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [hφ.eventually (hg.hasStrictFDerivAt_equiv h0).eventually_left_inverse] with y hy
  exact hy.symm

/-! ### Two variables -/

/-- Strictly differentiable with continuous derivative and both partial derivatives nonzero. -/
def Good (G : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : Prop :=
  HasStrictFDerivAt G (fderiv ℝ G z) z ∧ ContinuousAt (fderiv ℝ G) z ∧
    fderiv ℝ G z (1, 0) ≠ 0 ∧ fderiv ℝ G z (0, 1) ≠ 0

theorem eventually_good {G : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (h : ContDiffAt ℝ 1 G z)
    (h1 : fderiv ℝ G z (1, 0) ≠ 0) (h2 : fderiv ℝ G z (0, 1) ≠ 0) : ∀ᶠ w in 𝓝 z, Good G w := by
  have hc : ContinuousAt (fderiv ℝ G) z := (h.fderiv_right (m := 0) (by simp)).continuousAt
  have e1 : ∀ᶠ w in 𝓝 z, fderiv ℝ G w (1, 0) ≠ 0 :=
    (hc.clm_apply continuousAt_const).eventually_ne h1
  have e2 : ∀ᶠ w in 𝓝 z, fderiv ℝ G w (0, 1) ≠ 0 :=
    (hc.clm_apply continuousAt_const).eventually_ne h2
  filter_upwards [h.eventually (by simp), e1, e2] with w hw h3 h4
  exact ⟨hw.hasStrictFDerivAt_fderiv one_ne_zero,
    (hw.fderiv_right (m := 0) (by simp)).continuousAt, h3, h4⟩

theorem Good.left {G : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (h : Good G z) :
    HasStrictDerivAt (fun t => G (t, z.2)) (fderiv ℝ G z (1, 0)) z.1 :=
  HasStrictFDerivAt.comp_hasStrictDerivAt z.1 (f := fun t => (t, z.2)) h.1
    ((hasStrictDerivAt_id z.1).prodMk (hasStrictDerivAt_const z.1 z.2))

theorem Good.right {G : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (h : Good G z) :
    HasStrictDerivAt (fun t => G (z.1, t)) (fderiv ℝ G z (0, 1)) z.2 :=
  HasStrictFDerivAt.comp_hasStrictDerivAt z.2 (f := fun t => (z.1, t)) h.1
    ((hasStrictDerivAt_const z.2 z.1).prodMk (hasStrictDerivAt_id z.2))

/-- Near `(a, G (a, b))` every pair is `(x, G (x, y))` with `(x, y)` near `(a, b)`. -/
theorem Good.solve {G : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (h : Good G z) {N : Set (ℝ × ℝ)} (hN : N ∈ 𝓝 z) :
    ∀ᶠ p in 𝓝 (z.1, G z), ∃ w ∈ N, w.1 = p.1 ∧ G w = p.2 := by
  have h1 : HasStrictFDerivAt (fun w : ℝ × ℝ => (w.1, G w))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ G z)) z := hasStrictFDerivAt_fst.prodMk h.1
  have h2 := h1.map_nhds_eq_of_surj (by
    refine LinearMap.range_eq_top.2 fun p => ?_
    refine ⟨(p.1, (p.2 - p.1 * fderiv ℝ G z (1, 0)) / fderiv ℝ G z (0, 1)), ?_⟩
    have h3 : ∀ s t : ℝ, fderiv ℝ G z (s, t) =
        s * fderiv ℝ G z (1, 0) + t * fderiv ℝ G z (0, 1) := fun s t => by
      have h4 : ((s, t) : ℝ × ℝ) = s • (1, 0) + t • (0, 1) := by ext <;> simp
      rw [h4, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    refine Prod.ext rfl ?_
    · simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply]
      rw [h3, div_mul_cancel₀ _ h.2.2.2]; ring)
  have h4 : (fun w : ℝ × ℝ => (w.1, G w)) '' N ∈ 𝓝 (z.1, G z) := h2 ▸ image_mem_map hN
  filter_upwards [h4] with p ⟨w, hw, he⟩
  exact ⟨w, hw, (Prod.ext_iff.1 he).1, (Prod.ext_iff.1 he).2⟩

/-- **The main step.**  If `χ (G (x, y)) = H (φ x, ψ y)` with `G`, `H` continuously differentiable
and all partial derivatives nonzero, an increasing change of labels `φ` is `C¹`. -/
theorem relabel_two (φ ψ χ : ℝ ≃o ℝ) {G H : ℝ × ℝ → ℝ} {a b : ℝ}
    (hG : ∀ᶠ z in 𝓝 (a, b), Good G z) (hH : ∀ᶠ z in 𝓝 (φ a, ψ b), Good H z)
    (h : ∀ᶠ z in 𝓝 (a, b), χ (G z) = H (φ z.1, ψ z.2)) :
    ContDiffAt ℝ 1 φ a ∧ deriv φ a ≠ 0 := by
  have hH' : ∀ᶠ z : ℝ × ℝ in 𝓝 (a, b), Good H (φ z.1, ψ z.2) :=
    ((φ.continuous.comp continuous_fst).prodMk (ψ.continuous.comp continuous_snd)).continuousAt
      |>.eventually hH
  obtain ⟨N, hN, hNo, habN⟩ := mem_nhds_iff.1 (hG.and (hH'.and h))
  have G0 : ∀ z ∈ N, Good G z := fun z hz => (hN hz).1
  have H0 : ∀ z ∈ N, Good H (φ z.1, ψ z.2) := fun z hz => (hN hz).2.1
  have E0 : ∀ z ∈ N, χ (G z) = H (φ z.1, ψ z.2) := fun z hz => (hN hz).2.2
  have sl : ∀ z ∈ N, ∀ᶠ t in 𝓝 z.1, (t, z.2) ∈ N := fun z hz =>
    (Continuous.prodMk_left z.2).continuousAt.eventually (hNo.mem_nhds hz)
  have sr : ∀ z ∈ N, ∀ᶠ t in 𝓝 z.2, (z.1, t) ∈ N := fun z hz =>
    (Continuous.prodMk_right z.1).continuousAt.eventually (hNo.mem_nhds hz)
  -- differentiability passes from `φ` to `χ` and back, and from `χ` to `ψ`
  have up : ∀ z ∈ N, DifferentiableAt ℝ φ z.1 → DifferentiableAt ℝ χ (G z) := fun z hz hd => by
    refine differentiableAt_of_comp_right (G0 z hz).left (G0 z hz).2.2.1 ?_
    have h1 : DifferentiableAt ℝ (fun t => H (φ t, ψ z.2)) z.1 :=
      DifferentiableAt.comp z.1 (g := fun s => H (s, ψ z.2)) (H0 z hz).left.hasDerivAt.differentiableAt hd
    exact h1.congr_of_eventuallyEq ((sl z hz).mono fun t ht => E0 _ ht)
  have dn : ∀ z ∈ N, DifferentiableAt ℝ χ (G z) → DifferentiableAt ℝ φ z.1 := fun z hz hd => by
    refine differentiableAt_of_comp_left (H0 z hz).left (H0 z hz).2.2.1 φ.continuous.continuousAt ?_
    have h1 : DifferentiableAt ℝ (fun t => χ (G (t, z.2))) z.1 :=
      DifferentiableAt.comp z.1 (g := χ) hd (G0 z hz).left.hasDerivAt.differentiableAt
    exact h1.congr_of_eventuallyEq ((sl z hz).mono fun t ht => (E0 _ ht).symm)
  have dn' : ∀ z ∈ N, DifferentiableAt ℝ χ (G z) → DifferentiableAt ℝ ψ z.2 := fun z hz hd => by
    refine differentiableAt_of_comp_left (H0 z hz).right (H0 z hz).2.2.2 ψ.continuous.continuousAt ?_
    have h1 : DifferentiableAt ℝ (fun t => χ (G (z.1, t))) z.2 :=
      DifferentiableAt.comp z.2 (g := χ) hd (G0 z hz).right.hasDerivAt.differentiableAt
    exact h1.congr_of_eventuallyEq ((sr z hz).mono fun t ht => (E0 _ ht).symm)
  -- a neighborhood of `a` in which one good point is enough
  have hsol := (G0 _ habN).solve (hNo.mem_nhds habN)
  have hcont : ContinuousAt (fun p : ℝ × ℝ => (p.1, G (p.2, b))) (a, a) :=
    continuousAt_fst.prodMk (ContinuousAt.comp (f := fun p : ℝ × ℝ => p.2) (g := fun t => G (t, b))
      (G0 _ habN).left.hasDerivAt.continuousAt continuousAt_snd)
  have hsol' := hcont.eventually hsol
  rw [nhds_prod_eq, eventually_prod_self_iff'] at hsol'
  obtain ⟨W, hW, hWs⟩ := hsol'
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 (inter_mem hW (sl _ habN))
  have hdense : Dense {x | DifferentiableAt ℝ φ x} :=
    MeasureTheory.Measure.dense_of_ae φ.monotone.ae_differentiableAt
  obtain ⟨x₀, hx₀, hd₀⟩ := hdense.exists_mem_open Metric.isOpen_ball
    ⟨a, Metric.mem_ball_self (x := a) hr⟩
  have hN' : ∀ x ∈ Metric.ball a r, (x, b) ∈ N := fun x hx => (hrW hx).2
  have hχ : ∀ x ∈ Metric.ball a r, DifferentiableAt ℝ χ (G (x, b)) := fun x hx => by
    obtain ⟨w, hw, h1, h2⟩ := hWs x₀ (hrW hd₀).1 x (hrW hx).1
    simp only at h1 h2
    exact h2 ▸ up w hw (h1 ▸ hx₀)
  have hφ : ∀ x ∈ Metric.ball a r, DifferentiableAt ℝ φ x := fun x hx => dn _ (hN' x hx) (hχ x hx)
  have hψ : DifferentiableAt ℝ ψ b := dn' _ habN (hχ a (Metric.mem_ball_self hr))
  -- the formula for the derivative
  let R : ℝ → ℝ := fun x => fderiv ℝ H (φ x, ψ b) (0, 1) * deriv ψ b * fderiv ℝ G (x, b) (1, 0) /
    (fderiv ℝ G (x, b) (0, 1) * fderiv ℝ H (φ x, ψ b) (1, 0))
  have hR : ∀ x ∈ Metric.ball a r, HasDerivAt φ (R x) x := fun x hx => by
    have hz := hN' x hx
    have g1 := (G0 _ hz).left.hasDerivAt
    have g2 := (G0 _ hz).right.hasDerivAt
    have k1 := (H0 _ hz).left.hasDerivAt
    have k2 := (H0 _ hz).right.hasDerivAt
    have c := (hχ x hx).hasDerivAt
    have e1 := (HasDerivAt.comp x (h₂ := χ) c g1).congr_of_eventuallyEq
      ((sl _ hz).mono fun t ht => (E0 _ ht).symm)
    have e2 := (HasDerivAt.comp b (h₂ := χ) c g2).congr_of_eventuallyEq
      ((sr _ hz).mono fun t ht => (E0 _ ht).symm)
    have e3 := e1.unique (HasDerivAt.comp x (h₂ := fun s => H (s, ψ b)) k1 (hφ x hx).hasDerivAt)
    have e4 := e2.unique (HasDerivAt.comp b (h₂ := fun s => H (φ x, s)) k2 hψ.hasDerivAt)
    have : deriv φ x = R x := by
      have n1 := (G0 _ hz).2.2.2
      have n2 := (H0 _ hz).2.2.1
      simp only at e3 e4 n1 n2
      rw [eq_div_iff (mul_ne_zero n1 n2), ← e4]
      linear_combination (-fderiv ℝ G (x, b) (0, 1)) * e3
    exact this ▸ (hφ x hx).hasDerivAt
  have hRc : ContinuousOn R (Metric.ball a r) := fun x hx => by
    have hz := hN' x hx
    have c1 : ContinuousAt (fun t => fderiv ℝ G (t, b)) x :=
      ContinuousAt.comp (f := fun t => (t, b)) (G0 _ hz).2.1 (by fun_prop)
    have c2 : ContinuousAt (fun t => fderiv ℝ H (φ t, ψ b)) x :=
      ContinuousAt.comp (f := fun t => (φ t, ψ b)) (H0 _ hz).2.1
        (φ.continuous.continuousAt.prodMk continuousAt_const)
    exact (((c2.clm_apply continuousAt_const).mul continuousAt_const).mul
      (c1.clm_apply continuousAt_const)).div ((c1.clm_apply continuousAt_const).mul
        (c2.clm_apply continuousAt_const))
        (mul_ne_zero (G0 _ hz).2.2.2 (H0 _ hz).2.2.1) |>.continuousWithinAt
  have hψ0 : deriv ψ b ≠ 0 := fun h0 => by
    have h1 : ∀ x ∈ Metric.ball a r, HasDerivAt φ 0 x := fun x hx => by
      have := hR x hx
      simpa [R, h0] using this
    have h2 := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball a r).isPreconnected
      (fun x hx => (h1 x hx).differentiableAt.differentiableWithinAt) (fun x hx => (h1 x hx).deriv)
      (Metric.mem_ball_self hr) (y := a + r / 2)
      (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]; linarith)
    have := φ.injective h2
    linarith
  have ha := Metric.mem_ball_self (x := a) hr
  refine ⟨?_, ?_⟩
  · refine contDiffAt_one_iff.2 ⟨fun x => ContinuousLinearMap.toSpanSingleton ℝ (R x),
      Metric.ball a r, Metric.ball_mem_nhds a hr, ?_, fun x hx => (hR x hx).hasFDerivAt⟩
    exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp_continuousOn hRc
  · rw [(hR a ha).deriv]
    have hz := hN' a ha
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (H0 _ hz).2.2.2 hψ0) (G0 _ hz).2.2.1)
      (mul_ne_zero (G0 _ hz).2.2.2 (H0 _ hz).2.2.1)

/-! ### Chains -/

section Chains

variable {X : Type*} [TopologicalSpace X] {n : ℕ} {A : Set X}

/-- `n + 1` functions are in general position at `x` if any `n` of them are coordinates near `x`
against which the remaining one passes the test on old points. -/
def General (A : Set X) (l : Fin (n + 1) → X → ℝ) (x : X) : Prop :=
  ∀ k, ∃ e : OpenPartialHomeomorph X (Fin n → ℝ), x ∈ e.source ∧
    (∀ y ∈ e.source, ∀ j, e y j = l (k.succAbove j) y) ∧ ContinuousOn (l k) e.source ∧
    ∀ y ∈ e.source, Passes A e (l k) y

theorem contDiffAt_level (hA : Dense A) {e : OpenPartialHomeomorph X (Fin n → ℝ)} {f : X → ℝ}
    {x : X} (hx : x ∈ e.source) (hc : ContinuousOn f e.source)
    (hp : ∀ y ∈ e.source, Passes A e f y) : ContDiffAt ℝ 1 (f ∘ e.symm) (e x) := by
  have := (passes_iff hA e e.open_source Subset.rfl hc).1 hp
  rw [e.image_source_eq_target] at this
  exact this.contDiffAt (e.open_target.mem_nhds (e.map_source hx))

/-- In general position each function depends on each of the others: no partial derivative
vanishes. -/
theorem partial_ne (hA : Dense A) {l : Fin (n + 1) → X → ℝ} {x : X} (h : General A l x)
    {k : Fin (n + 1)} {e : OpenPartialHomeomorph X (Fin n → ℝ)} (hx : x ∈ e.source)
    (he : ∀ y ∈ e.source, ∀ j, e y j = l (k.succAbove j) y) (hc : ContinuousOn (l k) e.source)
    (hp : ∀ y ∈ e.source, Passes A e (l k) y) (i : Fin n) :
    fderiv ℝ (l k ∘ e.symm) (e x) (Pi.single i 1) ≠ 0 := by
  intro h0
  obtain ⟨e', hx', he', hc', hp'⟩ := h (k.succAbove i)
  -- move the coordinate `i` alone
  let c : ℝ → Fin n → ℝ := fun s => Function.update (e x) i s
  have c0 : c (e x i) = e x := Function.update_eq_self i (e x)
  have hcd : HasDerivAt c (Pi.single i 1) (e x i) := hasDerivAt_update (e x) i (e x i)
  let y : ℝ → X := fun s => e.symm (c s)
  have y0 : y (e x i) = x := by simp only [y, c0, e.left_inv hx]
  have hyc : ContinuousAt y (e x i) := by
    refine ContinuousAt.comp (g := e.symm) ?_ hcd.continuousAt
    rw [c0]; exact e.continuousAt_symm (e.map_source hx)
  have ht : ∀ᶠ s in 𝓝 (e x i), c s ∈ e.target := hcd.continuousAt.eventually
    (by rw [c0]; exact e.open_target.mem_nhds (e.map_source hx))
  have hy' : ∀ᶠ s in 𝓝 (e x i), y s ∈ e'.source := hyc.eventually
    (by rw [y0]; exact e'.open_source.mem_nhds hx')
  have hl : ∀ᶠ s in 𝓝 (e x i), ∀ j, l (k.succAbove j) (y s) = c s j := ht.mono fun s hs j => by
    rw [← he _ (e.map_target hs), e.right_inv hs]
  -- in the other coordinates the curve has derivative zero
  have hz : HasDerivAt (fun s => e' (y s)) 0 (e x i) := by
    rw [hasDerivAt_pi]
    intro m
    have h1 : HasDerivAt (fun s => l ((k.succAbove i).succAbove m) (y s)) 0 (e x i) := by
      by_cases hm : (k.succAbove i).succAbove m = k
      · rw [hm]
        have h2 : HasFDerivAt (l k ∘ e.symm) (fderiv ℝ (l k ∘ e.symm) (e x)) (c (e x i)) := by
          rw [c0]
          exact ((contDiffAt_level hA hx hc hp).differentiableAt one_ne_zero).hasFDerivAt
        have h3 := h2.comp_hasDerivAt (e x i) hcd
        rwa [h0] at h3
      · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hm
        have hji : j ≠ i := fun h' => Fin.succAbove_ne (k.succAbove i) m (by rw [← hj, h'])
        refine (hasDerivAt_const (e x i) (e x j)).congr_of_eventuallyEq ?_
        filter_upwards [hl] with s hs
        rw [← hj, hs j]
        exact Function.update_of_ne hji _ _
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hy'] with s hs using he' _ hs m
  have h1 : HasFDerivAt (l (k.succAbove i) ∘ e'.symm)
      (fderiv ℝ (l (k.succAbove i) ∘ e'.symm) (e' x)) (e' (y (e x i))) := by
    rw [y0]
    exact ((contDiffAt_level hA hx' hc' hp').differentiableAt one_ne_zero).hasFDerivAt
  have h2 := h1.comp_hasDerivAt (e x i) hz
  rw [map_zero] at h2
  have h3 : HasDerivAt (fun s : ℝ => s) 0 (e x i) := by
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hl, hy'] with s hs hs'
    simp only [Function.comp_apply, e'.left_inv hs', hs i]
    simp [c]
  exact zero_ne_one (h3.unique (hasDerivAt_id _))

/-- The plane through `c` in the directions `i` and `j`. -/
def plane (c : Fin n → ℝ) (i j : Fin n) (z : ℝ × ℝ) : Fin n → ℝ :=
  c + (z.1 - c i) • Pi.single i 1 + (z.2 - c j) • Pi.single j 1

theorem plane_self (c : Fin n → ℝ) (i j : Fin n) : plane c i j (c i, c j) = c := by simp [plane]

theorem hasFDerivAt_plane (c : Fin n → ℝ) (i j : Fin n) (z : ℝ × ℝ) :
    HasFDerivAt (plane c i j) (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Pi.single i 1)) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Pi.single j 1 : Fin n → ℝ)) z :=
  (((hasFDerivAt_fst.sub_const (c i)).smul_const _).const_add c).add
    ((hasFDerivAt_snd.sub_const (c j)).smul_const _)

theorem contDiff_plane (c : Fin n → ℝ) (i j : Fin n) : ContDiff ℝ 1 (plane c i j) := by
  unfold plane; fun_prop

theorem plane_apply {c : Fin n → ℝ} {i j : Fin n} (hij : i ≠ j) (z : ℝ × ℝ) (m : Fin n) :
    plane c i j z m = if m = i then z.1 else if m = j then z.2 else c m := by
  by_cases h1 : m = i
  · subst h1; simp [plane, hij]
  · by_cases h2 : m = j
    · subst h2; simp [plane, h1]
    · simp [plane, h1, h2]

theorem good_plane {F : (Fin n → ℝ) → ℝ} {c : Fin n → ℝ} (i j : Fin n) (hF : ContDiffAt ℝ 1 F c)
    (h : ∀ m, fderiv ℝ F c (Pi.single m 1) ≠ 0) :
    ∀ᶠ z in 𝓝 (c i, c j), Good (fun z => F (plane c i j z)) z := by
  have hF' : ContDiffAt ℝ 1 F (plane c i j (c i, c j)) := by rwa [plane_self]
  have hd : HasFDerivAt (fun z => F (plane c i j z)) _ (c i, c j) :=
    HasFDerivAt.comp (c i, c j) (hF'.differentiableAt one_ne_zero).hasFDerivAt
      (hasFDerivAt_plane c i j (c i, c j))
  refine eventually_good (hF'.comp _ (contDiff_plane c i j).contDiffAt) ?_ ?_
  · rw [hd.fderiv, plane_self]; simpa using h i
  · rw [hd.fderiv, plane_self]; simpa using h j

/-- **Proposition (numbers from agreement).**  Let `n + 1` functions, `n ≥ 2`, be in general
position at `x`, and let them still be so after increasing changes of labels.  Then the changes
of labels are continuously differentiable with nonzero derivative. -/
theorem relabel (hn : 2 ≤ n) (hA : Dense A) {l : Fin (n + 1) → X → ℝ} {x : X} (h : General A l x)
    (φ : Fin (n + 1) → ℝ ≃o ℝ) (h' : General A (fun i y => φ i (l i y)) x) (i : Fin (n + 1)) :
    ContDiffAt ℝ 1 (φ i) (l i x) ∧ deriv (φ i) (l i x) ≠ 0 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨k, hk⟩ := exists_ne i
  obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hk.symm
  obtain ⟨j', hj⟩ := exists_ne i'
  obtain ⟨e, hx, he, hc, hp⟩ := h k
  obtain ⟨d, hxd, hd, hcd, hpd⟩ := h' k
  have hG := good_plane i' j' (contDiffAt_level hA hx hc hp) (partial_ne hA h hx he hc hp)
  have hH := good_plane i' j' (contDiffAt_level hA hxd hcd hpd) (partial_ne hA h' hxd hd hcd hpd)
  rw [he x hx i', he x hx j'] at hG
  rw [hd x hxd i', hd x hxd j'] at hH
  refine relabel_two (φ (k.succAbove i')) (φ (k.succAbove j')) (φ k) hG hH ?_
  have hpc : ContinuousAt (plane (e x) i' j') (l (k.succAbove i') x, l (k.succAbove j') x) :=
    (contDiff_plane _ _ _).continuous.continuousAt
  have hp0 : plane (e x) i' j' (l (k.succAbove i') x, l (k.succAbove j') x) = e x := by
    rw [← he x hx, ← he x hx, plane_self]
  have ht : ∀ᶠ z in 𝓝 (l (k.succAbove i') x, l (k.succAbove j') x),
      plane (e x) i' j' z ∈ e.target := hpc.eventually (by rw [hp0]; exact e.open_target.mem_nhds (e.map_source hx))
  have hs : ContinuousAt (fun z => e.symm (plane (e x) i' j' z))
      (l (k.succAbove i') x, l (k.succAbove j') x) := by
    refine ContinuousAt.comp (g := e.symm) ?_ hpc
    rw [hp0]; exact e.continuousAt_symm (e.map_source hx)
  have hs0 : (fun z => e.symm (plane (e x) i' j' z))
      (l (k.succAbove i') x, l (k.succAbove j') x) = x := by
    simp only [hp0, e.left_inv hx]
  have hs' : ∀ᶠ z in 𝓝 (l (k.succAbove i') x, l (k.succAbove j') x),
      e.symm (plane (e x) i' j' z) ∈ d.source :=
    hs.eventually (by rw [hs0]; exact d.open_source.mem_nhds hxd)
  filter_upwards [ht, hs'] with z hz hz'
  simp only [Function.comp_apply]
  have key : plane (d x) i' j' (φ (k.succAbove i') z.1, φ (k.succAbove j') z.2) =
      d (e.symm (plane (e x) i' j' z)) := by
    ext m
    rw [hd _ hz']
    simp only
    rw [← he _ (e.map_target hz), e.right_inv hz, plane_apply hj.symm, plane_apply hj.symm]
    split_ifs with h1 h2
    · rw [h1]
    · rw [h2]
    · rw [hd _ hxd, he _ hx]
  rw [key, d.left_inv hz']

end Chains

/-! ### Four clocks -/

/-- Four clocks whose light arrives from four different directions are in general position. -/
theorem clocks_general {A : Set (ℝ × Pl)} (hA : Dense A) {a : Fin 4 → Pl} {u : ℝ × Pl}
    (hu : ∀ i, u.2 ≠ a i) (hd : Function.Injective fun i => dir (a i) u.2) :
    General A (fun i => clock (a i)) u := by
  intro k
  obtain ⟨e, h1, h2, h3⟩ := clocks_grid hA (Q := {z | z = a k ∨ ∃ i, z = a i})
    (a := fun j => a (k.succAbove j)) (fun j => Or.inr ⟨_, rfl⟩) (fun j => hu _)
    (hd.comp Fin.succAbove_right_injective)
  have hW : IsOpen {w : ℝ × Pl | w.2 ≠ a k} := isOpen_ne_fun continuous_snd continuous_const
  refine ⟨e.restrOpen _ hW, ⟨h2, hu k⟩, fun y _ j => h3 y j, ?_, fun y hy => ?_⟩
  · unfold clock; fun_prop
  · exact h1.passes ⟨a k, Or.inl rfl⟩ y hy

/-- The clocks at rest in the plane can be numbered in only one way, up to continuously
differentiable changes of the labels, if their readings are to pass the test. -/
theorem clocks_relabel {A : Set (ℝ × Pl)} (hA : Dense A) {a : Fin 4 → Pl} {u : ℝ × Pl}
    (hu : ∀ i, u.2 ≠ a i) (hd : Function.Injective fun i => dir (a i) u.2)
    (φ : Fin 4 → ℝ ≃o ℝ) (h : General A (fun i w => φ i (clock (a i) w)) u) (i : Fin 4) :
    ContDiffAt ℝ 1 (φ i) (clock (a i) u) ∧ deriv (φ i) (clock (a i) u) ≠ 0 :=
  relabel (by norm_num) hA (clocks_general hA hu hd) φ h i

/-- With one dimension of space nothing is gained from more observers: on one side of two
observers their readings differ by a constant, whatever the event. -/
theorem same_side {τ z a b : ℝ} (ha : a ≤ z) (hb : b ≤ z) :
    τ - |z - a| = τ - |z - b| + (a - b) := by
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring

end LinearStructures.Rulers
