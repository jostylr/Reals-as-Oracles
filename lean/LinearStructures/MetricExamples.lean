import Mathlib

/-!
# Metrics with other completions (Examples 10.1 to 10.3 of `linear-structures.tex`)

Each metric is given by an isometry onto a set in a complete space, so its completion is the
closure of that set.
-/

namespace LinearStructures.MetricExamples

open Set Filter Topology

/-- Example 10.1: the distance as an integral. -/
theorem arctan_integral (p q : ℝ) :
    |Real.arctan p - Real.arctan q| = ∫ t in min p q..max p q, 1 / (1 + t ^ 2) := by
  have h : ∫ t in min p q..max p q, 1 / (1 + t ^ 2) = Real.arctan (max p q) - Real.arctan (min p q) :=
    integral_one_div_one_add_sq
  rw [h]
  rcases le_total p q with h1 | h1
  · rw [max_eq_right h1, min_eq_left h1, abs_sub_comm, abs_of_nonneg]
    exact sub_nonneg.2 (Real.arctan_strictMono.monotone h1)
  · rw [max_eq_left h1, min_eq_right h1, abs_of_nonneg]
    exact sub_nonneg.2 (Real.arctan_strictMono.monotone h1)

/-- Example 10.1: the completion adds both ends, `closure (arctan ℚ) = [-π/2, π/2]`. -/
theorem closure_arctan :
    closure (range fun q : ℚ => Real.arctan q) = Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  have h1 : range (fun q : ℚ => Real.arctan q) = Real.arctan '' range ((↑) : ℚ → ℝ) := by
    rw [← range_comp]; rfl
  rw [h1]
  apply Subset.antisymm
  · refine closure_minimal ?_ isClosed_Icc
    rintro _ ⟨x, _, rfl⟩
    exact ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩
  · have h2 : range Real.arctan ⊆ closure (Real.arctan '' range ((↑) : ℚ → ℝ)) := by
      rw [← image_univ, ← Rat.isDenseEmbedding_coe_real.dense.closure_eq]
      exact image_closure_subset_closure_image Real.continuous_arctan
    rw [Real.range_arctan] at h2
    have h3 := closure_minimal h2 isClosed_closure
    rwa [closure_Ioo (by linarith [Real.pi_pos])] at h3

/-- Example 10.1: the integers `1, 2, 3, …` are Cauchy for this distance and tend to the new end,
so they have no tail in a bounded set. -/
theorem arctan_nat_tendsto : Tendsto (fun n : ℕ => Real.arctan n) atTop (𝓝 (Real.pi / 2)) :=
  (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp tendsto_natCast_atTop_atTop

section Atom

variable (α w : ℝ)

open Classical in
/-- Example 10.2: the isometry `p ↦ p + w · 1_{p > α}`. -/
noncomputable def jump (p : ℝ) : ℝ := p + if α < p then w else 0

variable {α w}

/-- Example 10.2: the distance is the usual one with the jump `w` added across `α`; so `jump` is an
isometry for it, and it is additive along the order. -/
theorem jump_dist (hw : 0 < w) (p q : ℝ) : |jump α w p - jump α w q| =
    |p - q| + w * |(if α < p then 1 else 0 : ℝ) - if α < q then 1 else 0| := by
  classical
  unfold jump
  wlog h : p ≤ q generalizing p q
  · rw [abs_sub_comm, this q p (le_of_not_ge h), abs_sub_comm q p,
      abs_sub_comm (if α < q then (1 : ℝ) else 0)]
  by_cases h1 : α < p
  · have h2 := h1.trans_le h
    simp [h1, h2]
  · by_cases h2 : α < q
    · simp only [h1, h2, ite_false, ite_true, add_zero]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      norm_num; ring
    · simp [h1, h2]

theorem jump_strictMono (hw : 0 < w) : StrictMono (jump α w) := by
  classical
  intro p q h
  unfold jump
  by_cases h1 : α < p
  · simp [h1, h1.trans h, h]
  · by_cases h2 : α < q <;> simp [h1, h2] <;> linarith

/-- Example 10.2: the completion is `(-∞, α] ∪ [α + w, ∞)`: the two approaches give two points at
distance `w` with nothing between them. -/
theorem closure_jump (_hα : Irrational α) (_hw : 0 < w) :
    closure (range fun q : ℚ => jump α w q) = Iic α ∪ Ici (α + w) := by
  classical
  apply Subset.antisymm
  · refine closure_minimal ?_ (isClosed_Iic.union isClosed_Ici)
    rintro _ ⟨q, rfl⟩
    unfold jump
    by_cases h : α < q
    · right; simp only [h, ite_true, mem_Ici]; linarith
    · left; simp only [h, ite_false, add_zero, mem_Iic]; exact not_lt.1 h
  · rintro x (hx | hx)
    · refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show x - ε < x by linarith)
      refine ⟨_, ⟨q, rfl⟩, ?_⟩
      have h3 : ¬ α < q := not_lt.2 (h2.le.trans hx)
      simp only [jump, h3, ite_false, add_zero]
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    · refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show x - w < x - w + ε by linarith)
      refine ⟨_, ⟨q, rfl⟩, ?_⟩
      have hx' : α + w ≤ x := hx
      have h3 : α < q := by linarith
      simp only [jump, h3, ite_true]
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Example 10.2: Resolution fails around `α`.  Whatever finitely many rational cuts are given,
two rationals around `α` lie on the same side of all of them at distance at least `w`. -/
theorem jump_no_resolution (hα : Irrational α) (hw : 0 < w) (G : Finset ℚ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p q : ℚ, (p : ℝ) < α ∧ α < q ∧ α - ε < p ∧ q < α + ε ∧ (∀ g ∈ G, g < p ∧ g < q ∨ p < g ∧ q < g) ∧
      w ≤ |jump α w p - jump α w q| := by
  classical
  have : ∃ δ > 0, δ ≤ ε ∧ ∀ g ∈ G, δ ≤ |(g : ℝ) - α| := by
    induction G using Finset.induction_on with
    | empty => exact ⟨ε, hε, le_rfl, by simp⟩
    | insert g G _ ih =>
      obtain ⟨δ, h1, h2, h3⟩ := ih
      have h4 : 0 < |(g : ℝ) - α| := abs_pos.2 (sub_ne_zero.2 fun e => hα ⟨g, e⟩)
      refine ⟨min δ |(g : ℝ) - α|, lt_min h1 h4, (min_le_left _ _).trans h2, fun g' hg' => ?_⟩
      rcases Finset.mem_insert.1 hg' with rfl | hg'
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h3 g' hg')
  obtain ⟨δ, h1, h2, h3⟩ := this
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show α - δ < α by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show α < α + δ by linarith)
  refine ⟨p, q, hp2, hq1, by linarith, by linarith, fun g hg => ?_, ?_⟩
  · have h4 := h3 g hg
    rcases le_total (g : ℝ) α with h5 | h5
    · rw [abs_of_nonpos (by linarith)] at h4
      left
      constructor
      · exact_mod_cast (show (g : ℝ) < p by linarith)
      · exact_mod_cast (show (g : ℝ) < q by linarith)
    · rw [abs_of_nonneg (by linarith)] at h4
      right
      constructor
      · exact_mod_cast (show (p : ℝ) < g by linarith)
      · exact_mod_cast (show (q : ℝ) < g by linarith)
  · have h4 : ¬ α < p := not_lt.2 hp2.le
    simp only [jump, h4, hq1, ite_true, ite_false, add_zero]
    rw [abs_of_nonpos (by linarith)]
    linarith

end Atom

/-! ### Directions at a puncture (Example 10.3) -/

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A dense set of old points, such as the rational points without the origin, with its directions:
the closure of the graph of `p ↦ p/‖p‖` is the graph over the nonzero points together with
`{0} × S¹`. -/
theorem closure_directions {S : Set Plane} (hS : Dense S) :
    closure ((fun p : Plane => (p, ‖p‖⁻¹ • p)) '' (S \ {0})) =
      (fun p : Plane => (p, ‖p‖⁻¹ • p)) '' {0}ᶜ ∪ {0} ×ˢ Metric.sphere 0 1 := by
  have hcont : ∀ x : Plane, x ≠ 0 → ContinuousAt (fun p : Plane => (p, ‖p‖⁻¹ • p)) x := fun x hx =>
    continuousAt_id.prodMk ((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.2 hx)).smul continuousAt_id)
  have hS' : Dense (S \ {0}) := hS.sdiff_singleton 0
  -- nonzero points are limits of their graph points
  have h1 : (fun p : Plane => (p, ‖p‖⁻¹ • p)) '' {0}ᶜ ⊆
      closure ((fun p : Plane => (p, ‖p‖⁻¹ • p)) '' (S \ {0})) := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_closure_image (hcont x hx) (hS' x)
  apply Subset.antisymm
  · intro z hz
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hz
    choose p hp hpu using hu
    have e : ∀ n, u n = (p n, ‖p n‖⁻¹ • p n) := fun n => (hpu n).symm
    have l1 : Tendsto p atTop (𝓝 z.1) := by
      have := (continuous_fst.tendsto z).comp hlim
      exact this.congr fun n => by simp [e n]
    have l2 : Tendsto (fun n => ‖p n‖⁻¹ • p n) atTop (𝓝 z.2) := by
      have := (continuous_snd.tendsto z).comp hlim
      exact this.congr fun n => by simp [e n]
    by_cases h0 : z.1 = 0
    · right
      refine ⟨h0, ?_⟩
      have h3 : ∀ n, ‖(‖p n‖⁻¹ • p n)‖ = 1 := fun n => by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hp n).2)]
      have h4 := l2.norm
      simp only [h3] at h4
      rw [mem_sphere_zero_iff_norm]
      exact tendsto_nhds_unique h4 tendsto_const_nhds |>.symm ▸ rfl
    · left
      refine ⟨z.1, h0, Prod.ext rfl ?_⟩
      exact tendsto_nhds_unique (((hcont z.1 h0).snd.tendsto).comp l1) l2
  · refine union_subset h1 ?_
    rintro ⟨x, v⟩ ⟨hx, hv⟩
    obtain rfl : x = 0 := hx
    have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv
    have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by rw [hv1]; exact one_ne_zero)
    rw [← closure_closure]
    refine closure_mono h1 (mem_closure_iff_seq_limit.2
      ⟨fun n : ℕ => ((1 / ((n : ℝ) + 1)) • v, v), fun n => ?_, ?_⟩)
    · have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      refine ⟨(1 / ((n : ℝ) + 1)) • v, smul_ne_zero hn.ne' hv0, Prod.ext rfl ?_⟩
      change ‖(1 / ((n : ℝ) + 1)) • v‖⁻¹ • (1 / ((n : ℝ) + 1)) • v = v
      rw [norm_smul, hv1, mul_one, Real.norm_of_nonneg hn.le, smul_smul,
        inv_mul_cancel₀ hn.ne', one_smul]
    · refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v
      rwa [zero_smul] at this

/-- Example 10.3: opposite approaches on a line through the origin end at distance two. -/
theorem opposite_directions {v : Plane} (hv : ‖v‖ = 1) : dist v (-v) = 2 := by
  rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ v, norm_smul, hv]; norm_num

end LinearStructures.MetricExamples
