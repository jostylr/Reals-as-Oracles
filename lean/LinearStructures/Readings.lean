import LinearStructures.Rulers

/-!
# Readings on the old sample and velocities (Sections 6.1 and 6.2 of `spacetime.tex`)

A function known only at old points extends to a `C¹` function exactly when it passes the
two-sample test at every point, old or new.  Velocities are limits of difference quotients taken
along old points; every vector occurs, and the rate of a ruler is its derivative.
-/

namespace LinearStructures.Rulers

open Set Topology Filter Asymptotics

section Extend

variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace X] {A V : Set X}

/-- Old values that pass the test at `x` have a limit there. -/
theorem Passes.exists_limit [CompleteSpace F] (hA : Dense A) {e : X → E} {f : X → F} {x : X}
    (he : ContinuousAt e x) (h : Passes A e f x) : ∃ y, Tendsto f (𝓝[A] x) (𝓝 y) := by
  have : (𝓝[A] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hA x)
  obtain ⟨N, hN, L, hL⟩ := h 1 one_pos
  refine CompleteSpace.complete (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
  set C := ‖L‖ + 1
  have hC : 0 < C := by positivity
  have h1 : e ⁻¹' Metric.ball (e x) (ε / (2 * C)) ∈ 𝓝 x :=
    he (Metric.ball_mem_nhds _ (by positivity))
  refine ⟨f '' (A ∩ (N ∩ e ⁻¹' Metric.ball (e x) (ε / (2 * C)))), image_mem_map
    (inter_mem_nhdsWithin A (inter_mem hN h1)), ?_⟩
  rintro _ ⟨p, ⟨hpA, hpN, hp⟩, rfl⟩ _ ⟨q, ⟨hqA, hqN, hq⟩, rfl⟩
  have h2 : ‖e p - e q‖ < ε / C := by
    rw [← dist_eq_norm]
    have := dist_triangle_right (e p) (e q) (e x)
    have h3 : ε / C = ε / (2 * C) + ε / (2 * C) := by field_simp; norm_num
    rw [mem_preimage, Metric.mem_ball] at hp hq
    linarith
  rw [lt_div_iff₀ hC] at h2
  have h3 := hL p hpA hpN q hqA hqN
  have h4 := L.le_opNorm (e p - e q)
  have h5 := norm_le_insert' (f p - f q) (L (e p - e q))
  rw [dist_eq_norm]
  have : ‖e p - e q‖ * C = ‖L‖ * ‖e p - e q‖ + 1 * ‖e p - e q‖ := by ring
  linarith

/-- The value at an old point is the limit of the nearby old values. -/
theorem Passes.tendsto {e : X → E} {f : X → F} {x : X} (hx : x ∈ A) (he : ContinuousAt e x)
    (h : Passes A e f x) : Tendsto f (𝓝[A] x) (𝓝 (f x)) := by
  obtain ⟨N, hN, L, hL⟩ := h 1 one_pos
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun p => (‖L‖ + 1) * ‖e p - e x‖) (𝓝[A] x) (𝓝 0) := by
    have : Tendsto (fun p => ‖e p - e x‖) (𝓝[A] x) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 (he.tendsto.mono_left nhdsWithin_le_nhds)
    simpa using this.const_mul (‖L‖ + 1)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hN] with p hp hpN
  have h3 := hL p hp hpN x hx (mem_of_mem_nhds hN)
  have h4 := L.le_opNorm (e p - e x)
  have h5 := norm_le_insert' (f p - f x) (L (e p - e x))
  linarith

/-- **Proposition 6.1.**  A function on the old points of `V` has a `C¹` extension to `V` exactly
when it passes the test at every point of `V`.  Only the values of `f` on `A ∩ V` matter. -/
theorem extend_readings [CompleteSpace F] (hA : Dense A) (e : OpenPartialHomeomorph X E)
    (hV : IsOpen V) (hVe : V ⊆ e.source) (f : X → F) :
    (∀ x ∈ V, Passes A e f x) ↔
      ∃ g : X → F, ContDiffOn ℝ 1 (g ∘ e.symm) (e '' V) ∧ EqOn g f (A ∩ V) := by
  have transfer : ∀ {f g : X → F}, EqOn g f (A ∩ V) → (∀ x ∈ V, Passes A e f x) →
      ∀ x ∈ V, Passes A e g x := by
    intro f g hfg h x hx ε hε
    obtain ⟨N, hN, L, hL⟩ := h x hx ε hε
    refine ⟨N ∩ V, inter_mem hN (hV.mem_nhds hx), L, fun p hp hpN q hq hqN => ?_⟩
    rw [hfg ⟨hp, hpN.2⟩, hfg ⟨hq, hqN.2⟩]
    exact hL p hp hpN.1 q hq hqN.1
  constructor
  · intro h
    have hg : ContinuousOn (extendFrom A f) V := continuousOn_extendFrom
      (fun x _ => hA x) fun x hx => (h x hx).exists_limit hA (e.continuousAt (hVe hx))
    have heq : EqOn (extendFrom A f) f (A ∩ V) := fun x hx =>
      extendFrom_eq (hA x) ((h x hx.2).tendsto hx.1 (e.continuousAt (hVe hx.2)))
    exact ⟨_, (passes_iff hA e hV hVe hg).1 (transfer heq h), heq⟩
  · rintro ⟨g, hg, heq⟩
    have hc : ContinuousOn g V := by
      have := hg.continuousOn.comp (e.continuousOn.mono hVe) (mapsTo_image e V)
      exact this.congr fun x hx => by simp [e.left_inv (hVe hx)]
    exact transfer heq.symm ((passes_iff hA e hV hVe hc).2 hg)

omit [NormedSpace ℝ F] in
/-- The extension is unique, even among continuous ones. -/
theorem extension_unique (hA : Dense A) (hV : IsOpen V) {f g g' : X → F} (hg : ContinuousOn g V)
    (hg' : ContinuousOn g' V) (h : EqOn g f (A ∩ V)) (h' : EqOn g' f (A ∩ V)) : EqOn g g' V := by
  intro x hx
  have hne : (𝓝[A ∩ V] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1
    ((hA.open_subset_closure_inter hV) hx |> fun h => by rwa [inter_comm] at h)
  have h1 := (hg x hx).mono_left (nhdsWithin_mono x (inter_subset_right : A ∩ V ⊆ V))
  have h2 := (hg' x hx).mono_left (nhdsWithin_mono x (inter_subset_right : A ∩ V ⊆ V))
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [h hp, h' hp]

/-! ### The centers of the tests matter -/

/-- The rational points of the line. -/
def oldLine : Set ℝ := range ((↑) : ℚ → ℝ)

theorem passes_of_strict {f : ℝ → ℝ} {f' x : ℝ} (h : HasStrictDerivAt f f' x) (A : Set ℝ) :
    Passes A id f x := by
  intro ε hε
  have h1 := h.hasStrictFDerivAt.isLittleO
  obtain ⟨N, hN, M, hM, h2⟩ := mem_nhds_prod_iff.1 (isLittleO_iff.1 h1 hε)
  exact ⟨N ∩ M, inter_mem hN hM, _, fun p _ hp q _ hq => h2 (mk_mem_prod hp.1 hq.2)⟩

/-- `|p² - 2|` passes at every old center. -/
theorem abs_passes_old (r : ℚ) : Passes oldLine id (fun p : ℝ => |p ^ 2 - 2|) r := by
  have hne : (r : ℝ) ^ 2 - 2 ≠ 0 := by
    intro h
    have : Irrational √2 := irrational_sqrt_two
    have h2 : √2 = |(r : ℝ)| := by rw [← Real.sqrt_sq_eq_abs]; congr 1; linarith
    exact this ⟨|r|, by push_cast; exact h2.symm⟩
  have h1 : HasStrictDerivAt (fun p : ℝ => p ^ 2 - 2) (2 * (r : ℝ)) (r : ℝ) := by
    have h2 : HasStrictDerivAt (fun p : ℝ => p ^ 2) (2 * (r : ℝ)) (r : ℝ) :=
      (hasStrictDerivAt_pow 2 (r : ℝ)).congr_deriv (by simp)
    exact h2.sub_const 2
  have h3 := HasStrictDerivAt.comp (r : ℝ) (h₂ := fun y : ℝ => |y|) (hasStrictDerivAt_abs hne) h1
  exact passes_of_strict h3 _

/-- It fails at the missing root. -/
theorem abs_fails_new : ¬ Passes oldLine id (fun p : ℝ => |p ^ 2 - 2|) √2 := by
  intro h
  have hd : Dense oldLine := Rat.denseRange_cast
  obtain ⟨L, hL⟩ := exists_strict (h.all hd isOpen_univ continuousOn_id
    (by fun_prop) (mem_univ _))
  have h1 : HasFDerivAt (fun p : ℝ => |p ^ 2 - 2|) L √(2 + 0) := by simpa using hL.hasFDerivAt
  have h2 : DifferentiableAt ℝ (fun y : ℝ => √(2 + y)) 0 :=
    ((differentiableAt_id.const_add 2)).sqrt (by simp)
  have h3 := h1.differentiableAt.comp (0 : ℝ) h2
  refine not_differentiableAt_abs_zero (h3.congr_of_eventuallyEq ?_)
  filter_upwards [Ioi_mem_nhds (show (-2 : ℝ) < 0 by norm_num)] with y hy
  simp only [mem_Ioi] at hy
  simp [Function.comp, Real.sq_sqrt (show (0 : ℝ) ≤ 2 + y by linarith)]

/-- The step at zero fails even at the old center zero. -/
theorem step_fails : ¬ Passes oldLine id (fun p : ℝ => if 0 ≤ p then (1 : ℝ) else 0) 0 := by
  intro h
  have := h.tendsto (A := oldLine) ⟨0, by simp⟩ continuousAt_id
  have hd : (𝓝[oldLine ∩ Iio 0] (0 : ℝ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    have : Iio (0 : ℝ) ⊆ closure (oldLine ∩ Iio 0) := by
      have := (Rat.denseRange_cast (𝕜 := ℝ)).open_subset_closure_inter (isOpen_Iio (a := (0 : ℝ)))
      rwa [inter_comm] at this
    exact closure_minimal this isClosed_closure (by simp)
  have h1 := this.mono_left (nhdsWithin_mono 0 (inter_subset_left : oldLine ∩ Iio 0 ⊆ oldLine))
  have h2 : Tendsto (fun p : ℝ => if 0 ≤ p then (1 : ℝ) else 0) (𝓝[oldLine ∩ Iio 0] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    rw [ite_eq_right (not_le.2 (show p < 0 from hp.2))]
  have := tendsto_nhds_unique h1 h2
  simp at this

end Extend

/-! ### Velocities -/

section Velocity

variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The reading `f` has rate `v` along the points `p j` approaching `x` at the times `t j`. -/
def Rate (f : X → F) (t : ℕ → ℝ) (p : ℕ → X) (x : X) (v : F) : Prop :=
  Tendsto (fun j => (t j)⁻¹ • (f (p j) - f x)) atTop (𝓝 v)

theorem Rate.unique {f : X → F} {t : ℕ → ℝ} {p : ℕ → X} {x : X} {v w : F} (h : Rate f t p x v)
    (h' : Rate f t p x w) : v = w := tendsto_nhds_unique h h'

variable {t : ℕ → ℝ} {p : ℕ → X} {x : X}

/-- The chain rule for difference quotients along a sequence. -/
theorem quotient_deriv {t : ℕ → ℝ} (ht : ∀ j, 0 < t j) (ht0 : Tendsto t atTop (𝓝 0)) {y : ℕ → E}
    {x v : E} (h : Tendsto (fun j => (t j)⁻¹ • (y j - x)) atTop (𝓝 v)) {g : E → F} {L : E →L[ℝ] F}
    (hg : HasFDerivAt g L x) : Tendsto (fun j => (t j)⁻¹ • (g (y j) - g x)) atTop (𝓝 (L v)) := by
  have h0 : Tendsto (fun j => y j - x) atTop (𝓝 0) := by
    have := ht0.smul h
    rw [zero_smul] at this
    exact this.congr fun j => smul_inv_smul₀ (ht j).ne' _
  have := (hg.hasFDerivWithinAt (s := univ)).lim h0 (by simp) h
  simpa using this

variable [TopologicalSpace X] {A : Set X}

/-- **Proposition 6.2**, rates: a function `C¹` in the coordinates has the rate `D(f ∘ e⁻¹) v`. -/
theorem Rate.deriv {e : OpenPartialHomeomorph X E} (hx : x ∈ e.source)
    (ht : ∀ j, 0 < t j) (ht0 : Tendsto t atTop (𝓝 0)) (hp : Tendsto p atTop (𝓝 x)) {v : E}
    (h : Rate e t p x v) {f : X → F} {L : E →L[ℝ] F} (hf : HasFDerivAt (f ∘ e.symm) L (e x)) :
    Rate f t p x (L v) := by
  refine (quotient_deriv ht ht0 h hf).congr' ?_
  filter_upwards [hp (e.open_source.mem_nhds hx)] with j hj
  simp [e.left_inv hx, e.left_inv hj]

/-- **Proposition 6.2**: a ruler which passes the test has a rate along every regular approach,
the derivative of the ruler applied to the velocity. -/
theorem rate_ruler [CompleteSpace F] (hA : Dense A) {e : OpenPartialHomeomorph X E} {V : Set X}
    (hV : IsOpen V) (hVe : V ⊆ e.source) (hx : x ∈ V) (ht : ∀ j, 0 < t j)
    (ht0 : Tendsto t atTop (𝓝 0)) (hp : Tendsto p atTop (𝓝 x)) {v : E} (h : Rate e t p x v)
    {f : X → F} (hf : ContinuousOn f V) (hpass : ∀ y ∈ V, Passes A e f y) :
    Rate f t p x (fderiv ℝ (f ∘ e.symm) (e x) v) := by
  refine h.deriv (hVe hx) ht ht0 hp ?_
  have h1 := (passes_iff hA e hV hVe hf).1 hpass
  exact ((h1.contDiffAt ((e.isOpen_image_of_subset_source hV hVe).mem_nhds ⟨x, hx, rfl⟩)).differentiableAt
    one_ne_zero).hasFDerivAt

/-- **Proposition 6.2**: regularity is independent of the smooth grid, and the velocities in two
grids correspond under the derivative of the transition, an invertible linear map. -/
theorem regular_iff {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {e : OpenPartialHomeomorph X E} {e' : OpenPartialHomeomorph X E'} (hx : x ∈ e.source)
    (hx' : x ∈ e'.source) (ht : ∀ j, 0 < t j) (ht0 : Tendsto t atTop (𝓝 0))
    (hp : Tendsto p atTop (𝓝 x)) {L : E →L[ℝ] E'} {L' : E' →L[ℝ] E}
    (h1 : HasFDerivAt (e' ∘ e.symm) L (e x)) (h2 : HasFDerivAt (e ∘ e'.symm) L' (e' x)) :
    (∀ v, Rate e t p x v → Rate e' t p x (L v)) ∧ (∀ v, Rate e' t p x v → Rate e t p x (L' v)) ∧
      ((∃ v, Rate e t p x v) ↔ ∃ v, Rate e' t p x v) := by
  have a := fun v (h : Rate e t p x v) => h.deriv hx ht ht0 hp h1
  have b := fun v (h : Rate e' t p x v) => h.deriv hx' ht ht0 hp h2
  exact ⟨a, b, fun ⟨v, h⟩ => ⟨_, a v h⟩, fun ⟨v, h⟩ => ⟨_, b v h⟩⟩

/-- **Proposition 6.2**: every vector is the velocity of old points, along any prescribed positive
times tending to zero. -/
theorem exists_rate (hA : Dense A) {e : OpenPartialHomeomorph X E} (hx : x ∈ e.source)
    (ht : ∀ j, 0 < t j) (ht0 : Tendsto t atTop (𝓝 0)) (v : E) :
    ∃ p : ℕ → X, (∀ j, p j ∈ A) ∧ Tendsto p atTop (𝓝 x) ∧ Rate e t p x v := by
  have hy : Tendsto (fun j => e x + t j • v) atTop (𝓝 (e x)) := by
    simpa using tendsto_const_nhds.add (ht0.smul_const v)
  have key : ∀ j, ∃ q ∈ A, e x + t j • v ∈ e.target →
      q ∈ e.source ∧ ‖e q - (e x + t j • v)‖ < t j ^ 2 := by
    intro j
    by_cases hj : e x + t j • v ∈ e.target
    · have ho : IsOpen (e.source ∩ e ⁻¹' Metric.ball (e x + t j • v) (t j ^ 2)) :=
        e.isOpen_inter_preimage Metric.isOpen_ball
      obtain ⟨q, hq, hqA⟩ := hA.inter_open_nonempty _ ho ⟨e.symm (e x + t j • v), e.map_target hj, by
        rw [mem_preimage, e.right_inv hj]; exact Metric.mem_ball_self (pow_pos (ht j) 2)⟩
      exact ⟨q, hqA, fun _ => ⟨hq.1, by simpa [dist_eq_norm] using hq.2⟩⟩
    · obtain ⟨q, hq⟩ : A.Nonempty := by
        have : Nonempty X := ⟨x⟩
        exact hA.nonempty
      exact ⟨q, hq, fun h => absurd h hj⟩
  choose q hqA hq using key
  have hev : ∀ᶠ j in atTop, e x + t j • v ∈ e.target :=
    hy (e.open_target.mem_nhds (e.map_source hx))
  have hsmall : Tendsto (fun j => (t j)⁻¹ • (e (q j) - (e x + t j • v))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ht0
    filter_upwards [hev] with j hj
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (ht j).le, inv_mul_le_iff₀ (ht j), ← sq]
    exact (hq j hj).2.le
  have hrate : Rate e t q x v := by
    have := hsmall.add_const v
    rw [zero_add] at this
    refine this.congr fun j => ?_
    rw [← sub_sub, smul_sub _ (_ - _), inv_smul_smul₀ (ht j).ne', sub_add_cancel]
  refine ⟨q, hqA, ?_, hrate⟩
  have h1 : Tendsto (fun j => e (q j)) atTop (𝓝 (e x)) := by
    have := (ht0.smul hrate).add_const (e x)
    rw [zero_smul, zero_add] at this
    refine this.congr fun j => ?_
    simp [smul_inv_smul₀ (ht j).ne']
  have h2 := ((e.continuousAt_symm (e.map_source hx)).tendsto.comp h1)
  rw [e.left_inv hx] at h2
  refine h2.congr' ?_
  filter_upwards [hev] with j hj
  exact e.left_inv (hq j hj).1

/-- **Proposition 6.2**: two regular approaches have the same velocity exactly when every ruler
has the same rate along both.  Together with `exists_rate` this identifies the classes of regular
approaches with the vectors.  The two approaches may use different times. -/
theorem same_velocity_iff {ι : Type*} [Fintype ι] {e : OpenPartialHomeomorph X (ι → ℝ)}
    (hx : x ∈ e.source) {t' : ℕ → ℝ} {p' : ℕ → X} (ht : ∀ j, 0 < t j)
    (ht0 : Tendsto t atTop (𝓝 0)) (hp : Tendsto p atTop (𝓝 x)) (ht' : ∀ j, 0 < t' j)
    (ht0' : Tendsto t' atTop (𝓝 0)) (hp' : Tendsto p' atTop (𝓝 x)) {v v' : ι → ℝ}
    (h : Rate e t p x v) (h' : Rate e t' p' x v') :
    v = v' ↔ ∀ f : X → ℝ, DifferentiableAt ℝ (f ∘ e.symm) (e x) →
      ∀ r r', Rate f t p x r → Rate f t' p' x r' → r = r' := by
  constructor
  · rintro rfl f hf r r' hr hr'
    rw [hr.unique (h.deriv hx ht ht0 hp hf.hasFDerivAt),
      hr'.unique (h'.deriv hx ht' ht0' hp' hf.hasFDerivAt)]
  · intro H
    funext i
    refine H (fun y => e y i) ?_ (v i) (v' i) ?_ ?_
    · have h1 : DifferentiableAt ℝ (fun y : ι → ℝ => y i) (e x) := differentiableAt_apply i _
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with y hy
      simp [e.right_inv hy]
    · exact ((continuous_apply i).tendsto v).comp h
    · exact ((continuous_apply i).tendsto v').comp h'

/-- A nearby starting point `q j`, for instance an old one, changes no rate if its coordinates
are within `o(t j)` of those of `x`. -/
theorem rate_from_base {e : OpenPartialHomeomorph X E} (hx : x ∈ e.source)
    (ht : ∀ j, 0 < t j) (ht0 : Tendsto t atTop (𝓝 0)) (hp : Tendsto p atTop (𝓝 x)) {q : ℕ → X}
    (hq : Tendsto q atTop (𝓝 x)) (hq0 : Rate e t q x 0) {v : E} (h : Rate e t p x v)
    {f : X → F} {L : E →L[ℝ] F} (hf : HasFDerivAt (f ∘ e.symm) L (e x)) :
    Tendsto (fun j => (t j)⁻¹ • (f (p j) - f (q j))) atTop (𝓝 (L v)) := by
  have h1 := (h.deriv hx ht ht0 hp hf).sub (hq0.deriv hx ht ht0 hq hf)
  rw [map_zero, sub_zero] at h1
  refine h1.congr fun j => ?_
  rw [← smul_sub]; congr 1; abel

end Velocity

/-! ### The tangent of a curve -/

section Tangent

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {γ σ : ℝ → E} {v w : E}

/-- A curve and a rescaled path agree to first order exactly when their velocities do. -/
theorem tangent_iff (hγ : HasDerivAt γ v 0) (hσ : HasDerivAt σ w 0) (h0 : γ 0 = σ 0) (c : ℝ) :
    (fun t => γ t - σ (c * t)) =o[𝓝 0] (fun t => t) ↔ v = c • w := by
  have h1 : HasDerivAt (fun t => σ (c * t)) (c • w) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => c * t) c 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
    exact HasDerivAt.scomp (0 : ℝ) (by simpa using hσ) h2
  have h3 := hγ.sub h1
  constructor
  · intro h
    have h4 : HasDerivAt (fun t => γ t - σ (c * t)) 0 0 := by
      rw [hasDerivAt_iff_isLittleO]; simpa [h0] using h
    exact sub_eq_zero.1 (h3.unique h4)
  · intro h
    rw [h, sub_self] at h3
    have := hasDerivAt_iff_isLittleO.1 h3
    simpa [h0] using this

/-- The criterion in one grid gives it for every ruler, and for all other grids. -/
theorem tangent_ruler (hγ : HasDerivAt γ v 0) (hσ : HasDerivAt σ w 0) (h0 : γ 0 = σ 0) {c : ℝ}
    (h : v = c • w) {g : E → F} {L : E →L[ℝ] F} (hg : HasFDerivAt g L (γ 0)) :
    (fun t => g (γ t) - g (σ (c * t))) =o[𝓝 0] (fun t => t) := by
  refine (tangent_iff (γ := g ∘ γ) (σ := g ∘ σ) (hg.comp_hasDerivAt 0 hγ)
    ((h0 ▸ hg).comp_hasDerivAt 0 hσ) (by simp [h0]) c).2 ?_
  rw [h, map_smul]

/-- An affine change of coordinates takes lines to lines, with the image direction. -/
theorem affine_line (L : E →L[ℝ] F) (b : F) (x v : E) (t : ℝ) :
    L (x + t • v) + b = (L x + b) + t • L v := by
  rw [map_add, map_smul]; abel

/-- The second grid `(y₁, y₂ + y₁²)` of the plane. -/
def bent (y : ℝ × ℝ) : ℝ × ℝ := (y.1, y.2 + y.1 ^ 2)

/-- Its first derivative at the origin is that of the first grid. -/
theorem bent_deriv : HasFDerivAt bent (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 := by
  have h1 : HasFDerivAt (fun y : ℝ × ℝ => y.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun y : ℝ × ℝ => y.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 := hasFDerivAt_snd
  have := h1.prodMk (h2.add (h1.pow 2))
  refine this.congr_fderiv ?_
  ext <;> simp

/-- The horizontal line of the second grid is the parabola, not the horizontal line of the
first. -/
theorem bent_line (y : ℝ × ℝ) : (bent y).2 = 0 ↔ y.2 = -y.1 ^ 2 := by
  simp only [bent]; constructor <;> intro h <;> linarith

/-- No line of the rational plane has the direction of slope `√2`. -/
theorem no_rational_carrier (a b : ℚ) (h : (a, b) ≠ 0) (c : ℝ) :
    ((a : ℝ), (b : ℝ)) ≠ c • ((1 : ℝ), √2) := by
  intro e
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk.injEq] at e
  obtain ⟨e1, e2⟩ := e
  subst e1
  have ha : (a : ℝ) ≠ 0 := by
    intro ha
    rw [ha, zero_mul] at e2
    exact h (Prod.ext (by exact_mod_cast ha) (by exact_mod_cast e2))
  exact irrational_sqrt_two ⟨b / a, by push_cast; rw [e2]; field_simp⟩

/-- The two slope charts of the directions of the plane: each covers the vectors with one
coordinate nonzero, together they cover all nonzero vectors, in each the slope tells the
directions apart, and on the overlap the slopes are reciprocal. -/
theorem slope_charts (v w : ℝ × ℝ) :
    (v ≠ 0 → v.1 ≠ 0 ∨ v.2 ≠ 0) ∧
    (v.1 ≠ 0 → w.1 ≠ 0 → ((∃ c : ℝ, c ≠ 0 ∧ w = c • v) ↔ v.2 / v.1 = w.2 / w.1)) ∧
    (v.2 ≠ 0 → w.2 ≠ 0 → ((∃ c : ℝ, c ≠ 0 ∧ w = c • v) ↔ v.1 / v.2 = w.1 / w.2)) ∧
    v.1 / v.2 = (v.2 / v.1)⁻¹ := by
  refine ⟨fun h => ?_, fun hv hw => ⟨?_, fun h => ⟨w.1 / v.1, div_ne_zero hw hv, ?_⟩⟩,
    fun hv hw => ⟨?_, fun h => ⟨w.2 / v.2, div_ne_zero hw hv, ?_⟩⟩, (inv_div _ _).symm⟩
  · by_contra h1
    push Not at h1
    exact h (Prod.ext h1.1 h1.2)
  · rintro ⟨c, hc, rfl⟩
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; field_simp
  · rw [div_eq_div_iff hv hw] at h
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp
    linarith
  · rintro ⟨c, hc, rfl⟩
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; field_simp
  · rw [div_eq_div_iff hv hw] at h
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp
    linarith

end Tangent

end LinearStructures.Rulers
