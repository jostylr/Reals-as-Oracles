import Mathlib

/-!
# The measure on great circles (Example 7.1 of `spacetime.tex`)

A great circle is given by a normal vector `u`, and the invariant measure on great circles is
obtained by drawing `u` uniformly from the unit ball.  The measure of the great circles that
separate two unit vectors is the angle between them divided by `π`.  Nothing here needs dimension
three.
-/

namespace LinearStructures.GreatCircles

open Set MeasureTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The normals in the unit ball of the great circles that separate `p` from `q`. -/
def sep (p q : E) : Set E := {u | ‖u‖ ≤ 1 ∧ ⟪u, p⟫ * ⟪u, q⟫ < 0}

theorem sep_neg (p : E) : sep p (-p) = {u | ‖u‖ ≤ 1 ∧ ⟪u, p⟫ ≠ 0} := by
  ext u; simp [sep, inner_neg_right]

variable [FiniteDimensional ℝ E]

/-- Two orthonormal pairs are related by a motion. -/
theorem exists_motion {e f e' f' : E} (h : Orthonormal ℝ ![e, f]) (h' : Orthonormal ℝ ![e', f']) :
    ∃ U : E ≃ₗᵢ[ℝ] E, U e = e' ∧ U f = f' := by
  have h2 : 2 ≤ Module.finrank ℝ E := by
    simpa using h.linearIndependent.fintype_card_le_finrank
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h2
  have key : ∀ {e f : E}, Orthonormal ℝ ![e, f] →
      ∃ b : OrthonormalBasis (Fin 2 ⊕ Fin n) ℝ E, b (.inl 0) = e ∧ b (.inl 1) = f := by
    intro e f h
    have h1 : Orthonormal ℝ ((range (Sum.inl : Fin 2 → Fin 2 ⊕ Fin n)).domRestrict
        (Sum.elim ![e, f] fun _ => 0)) := by
      have := h.comp (fun x : range (Sum.inl : Fin 2 → Fin 2 ⊕ Fin n) => x.2.choose) fun x y hxy =>
        Subtype.ext (by rw [← x.2.choose_spec, ← y.2.choose_spec]; exact congrArg _ hxy)
      refine (Eq.subst (motive := Orthonormal ℝ) ?_ this)
      funext x
      conv_rhs => rw [domRestrict_apply, ← x.2.choose_spec]
      rfl
    obtain ⟨b, hb⟩ := h1.exists_orthonormalBasis_extension_of_card_eq (by simp [hn])
    exact ⟨b, by simpa using hb (.inl 0) ⟨0, rfl⟩, by simpa using hb (.inl 1) ⟨1, rfl⟩⟩
  obtain ⟨b, h1, h3⟩ := key h
  obtain ⟨b', h1', h3'⟩ := key h'
  refine ⟨b.equiv b' (Equiv.refl _), ?_, ?_⟩
  · rw [← h1, OrthonormalBasis.equiv_apply_basis, ← h1']; rfl
  · rw [← h3, OrthonormalBasis.equiv_apply_basis, ← h3']; rfl

variable [MeasurableSpace E] [BorelSpace E]

/-- The part of all great circles that separate `p` from `q`. -/
noncomputable def m (p q : E) : ℝ :=
  (volume (sep p q)).toReal / (volume (Metric.closedBall (0 : E) 1)).toReal

theorem ball_pos : 0 < (volume (Metric.closedBall (0 : E) 1)).toReal :=
  ENNReal.toReal_pos (Metric.measure_closedBall_pos _ _ one_pos).ne' measure_closedBall_lt_top.ne

theorem sep_ne_top (p q : E) : volume (sep p q) ≠ ⊤ :=
  ne_top_of_le_ne_top (measure_closedBall_lt_top (x := (0 : E)) (r := 1)).ne
    (measure_mono fun u hu => by simpa using hu.1)

omit [FiniteDimensional ℝ E] in
theorem measurableSet_sep (p q : E) : MeasurableSet (sep p q) := by
  refine (isClosed_le (f := fun u : E => ‖u‖) (by fun_prop) continuous_const).measurableSet.inter
    (isOpen_lt (f := fun u : E => ⟪u, p⟫ * ⟪u, q⟫) (by fun_prop) continuous_const).measurableSet

theorem null_plane {p : E} (hp : p ≠ 0) : volume {u : E | ⟪u, p⟫ = 0} = 0 := by
  have : {u : E | ⟪u, p⟫ = 0} = ((ℝ ∙ p)ᗮ : Submodule ℝ E) := by
    ext u
    rw [mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
  rw [this]
  refine Measure.addHaar_submodule _ _ fun h => hp ?_
  have : p ∈ (ℝ ∙ p)ᗮ := h ▸ Submodule.mem_top
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at this
  exact inner_self_eq_zero.1 this

/-- The measure does not change under motions. -/
theorem m_motion (U : E ≃ₗᵢ[ℝ] E) (p q : E) : m (U p) (U q) = m p q := by
  have : U ⁻¹' sep (U p) (U q) = sep p q := by
    ext u; simp [sep]
  rw [m, m, ← this, U.measurePreserving.measure_preimage (measurableSet_sep _ _).nullMeasurableSet]

theorem m_self (p : E) : m p p = 0 := by
  have : sep p p = ∅ := by
    ext u; simp only [sep, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
    exact fun _ => mul_self_nonneg _
  simp [m, this]

/-- Almost every great circle separates opposite points. -/
theorem m_neg {p : E} (hp : p ≠ 0) : m p (-p) = 1 := by
  have : volume (sep p (-p)) = volume (Metric.closedBall (0 : E) 1) := by
    refine measure_congr ?_
    have h : ∀ᵐ u : E, ⟪u, p⟫ ≠ 0 := by
      rw [ae_iff]; simpa using null_plane hp
    filter_upwards [h] with u hu
    rw [sep_neg]; simp [hu]
  rw [m, this, div_self ball_pos.ne']

/-- The point at angle `θ` from `e` on the great circle of `e` and `f`. -/
noncomputable def pt (e f : E) (θ : ℝ) : E := Real.cos θ • e + Real.sin θ • f

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem orthonormal_pt {e f : E} (h : Orthonormal ℝ ![e, f]) (s : ℝ) :
    Orthonormal ℝ ![pt e f s, pt e f (s + Real.pi / 2)] ∧
      ∀ t, pt (pt e f s) (pt e f (s + Real.pi / 2)) t = pt e f (s + t) := by
  have h1 : ⟪e, e⟫ = 1 := by have := h.1 0; simp at this; simp [this]
  have h2 : ⟪f, f⟫ = 1 := by have := h.1 1; simp at this; simp [this]
  have h3 : ⟪e, f⟫ = 0 := by simpa using h.2 (show (0 : Fin 2) ≠ 1 by decide)
  have h4 : ⟪f, e⟫ = 0 := by rw [real_inner_comm]; exact h3
  have hn : ∀ s, ‖pt e f s‖ = 1 := fun s => by
    have : ⟪pt e f s, pt e f s⟫ = 1 := by
      simp only [pt, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        h1, h2, h3, h4]
      nlinarith [Real.sin_sq_add_cos_sq s]
    rw [real_inner_self_eq_norm_sq] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  have ho : ⟪pt e f s, pt e f (s + Real.pi / 2)⟫ = 0 := by
    simp only [pt, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      h1, h2, h3, h4, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    ring
  refine ⟨⟨fun i => by fin_cases i <;> simp [hn], fun i j hij => ?_⟩, fun t => ?_⟩
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ho
    · change ⟪pt e f (s + Real.pi / 2), pt e f s⟫ = 0
      rw [real_inner_comm]; exact ho
    · exact absurd rfl hij
  · have e1 : Real.cos (s + Real.pi / 2) = -Real.sin s := Real.cos_add_pi_div_two s
    have e2 : Real.sin (s + Real.pi / 2) = Real.cos s := Real.sin_add_pi_div_two s
    rw [pt, pt, pt, pt, e1, e2, Real.cos_add, Real.sin_add]
    module

/-- Along a half circle the measure is additive. -/
theorem m_add {e f : E} (h : Orthonormal ℝ ![e, f]) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t ≤ Real.pi) : m e (pt e f (s + t)) = m e (pt e f s) + m e (pt e f t) := by
  have hp0 : pt e f 0 = e := by simp [pt]
  rcases hs.eq_or_lt with rfl | hs
  · simp [hp0, m_self]
  rcases ht.eq_or_lt with rfl | ht
  · simp [hp0, m_self]
  obtain ⟨h', hpt⟩ := orthonormal_pt h s
  obtain ⟨U, hU1, hU2⟩ := exists_motion h h'
  have hrot : m e (pt e f t) = m (pt e f s) (pt e f (s + t)) := by
    rw [← m_motion U, hU1, ← hpt t]
    congr 1
    simp only [pt, map_add, map_smul, hU1, hU2]
  have hne : ∀ {v w : E}, Orthonormal ℝ ![v, w] → v ≠ 0 := fun h h0 => by
    have := h.1 0; simp [h0] at this
  have hae : ∀ᵐ u : E, ⟪u, e⟫ ≠ 0 ∧ ⟪u, pt e f s⟫ ≠ 0 := by
    have a : ∀ᵐ u : E, ⟪u, e⟫ ≠ 0 := by rw [ae_iff]; simpa using null_plane (hne h)
    have b : ∀ᵐ u : E, ⟪u, pt e f s⟫ ≠ 0 := by rw [ae_iff]; simpa using null_plane (hne h')
    exact a.and b
  have hrel : ∀ u : E, Real.sin (s + t) * ⟪u, pt e f s⟫ =
      Real.sin t * ⟪u, e⟫ + Real.sin s * ⟪u, pt e f (s + t)⟫ := fun u => by
    simp only [pt, inner_add_right, real_inner_smul_right, Real.sin_add, Real.cos_add]
    linear_combination (Real.sin t * ⟪u, e⟫) * (Real.sin_sq_add_cos_sq s)
  have ss : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs (by linarith)
  have st : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht (by linarith)
  have key : ∀ x y z : ℝ, x ≠ 0 → y ≠ 0 → Real.sin (s + t) * y = Real.sin t * x + Real.sin s * z →
      ((x * z < 0) ↔ (x * y < 0 ∨ y * z < 0)) ∧ ¬ (x * y < 0 ∧ y * z < 0) := by
    intro x y z hx hy hr
    have sst : 0 ≤ Real.sin (s + t) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hst
    rcases lt_or_gt_of_ne hx with hx | hx <;> rcases lt_or_gt_of_ne hy with hy | hy
    · have a : z < 0 ∨ 0 < z ∨ z = 0 := by grind
      constructor
      · constructor
        · intro h1; right; exact mul_neg_of_neg_of_pos hy (pos_of_mul_neg_right h1 hx.le)
        · rintro (h1 | h1)
          · exact absurd h1 (mul_pos_of_neg_of_neg hx hy).not_gt
          · exact mul_neg_of_neg_of_pos hx (pos_of_mul_neg_right h1 hy.le)
      · exact fun h1 => absurd h1.1 (mul_pos_of_neg_of_neg hx hy).not_gt
    · have hz : 0 < z := by
        by_contra hz
        push Not at hz
        have := mul_nonneg sst hy.le
        nlinarith [mul_neg_of_pos_of_neg st hx, mul_nonpos_of_nonneg_of_nonpos ss.le hz]
      refine ⟨⟨fun _ => .inl (mul_neg_of_neg_of_pos hx hy), fun _ => mul_neg_of_neg_of_pos hx hz⟩,
        fun h1 => absurd h1.2 (mul_pos hy hz).not_gt⟩
    · have hz : z < 0 := by
        by_contra hz
        push Not at hz
        have := mul_nonpos_of_nonneg_of_nonpos sst hy.le
        nlinarith [mul_pos st hx, mul_nonneg ss.le hz]
      refine ⟨⟨fun _ => .inl (mul_neg_of_pos_of_neg hx hy), fun _ => mul_neg_of_pos_of_neg hx hz⟩,
        fun h1 => absurd h1.2 (mul_pos_of_neg_of_neg hy hz).not_gt⟩
    · constructor
      · constructor
        · intro h1; right; exact mul_neg_of_pos_of_neg hy (neg_of_mul_neg_right h1 hx.le)
        · rintro (h1 | h1)
          · exact absurd h1 (mul_pos hx hy).not_gt
          · exact mul_neg_of_pos_of_neg hx (neg_of_mul_neg_right h1 hy.le)
      · exact fun h1 => absurd h1.1 (mul_pos hx hy).not_gt
  have h1 : volume (sep e (pt e f (s + t))) =
      volume (sep e (pt e f s)) + volume (sep (pt e f s) (pt e f (s + t))) := by
    rw [← measure_union₀ (measurableSet_sep _ _).nullMeasurableSet]
    · refine measure_congr ?_
      filter_upwards [hae] with u hu
      simp only [sep, mem_union, mem_ofPred_eq, ← and_or_left]
      rw [(key _ _ _ hu.1 hu.2 (hrel u)).1]
    · change volume _ = 0
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae] with u hu
      exact fun h1 => (key _ _ _ hu.1 hu.2 (hrel u)).2 ⟨h1.1.2, h1.2.2⟩
  rw [hrot, m, m, m, h1, ENNReal.toReal_add (sep_ne_top _ _) (sep_ne_top _ _), add_div]

/-- A nonnegative additive function on `[0, π]` with value `1` at `π` is `θ / π`. -/
theorem eq_div_pi {φ : ℝ → ℝ} (h0 : ∀ t, 0 ≤ φ t)
    (hadd : ∀ s t, 0 ≤ s → 0 ≤ t → s + t ≤ Real.pi → φ (s + t) = φ s + φ t) (h1 : φ Real.pi = 1)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ Real.pi) : φ θ = θ / Real.pi := by
  have hpi := Real.pi_pos
  have hφ0 : φ 0 = 0 := by have := hadd 0 0 le_rfl le_rfl (by linarith); simp at this; exact this
  have low : ∀ n : ℕ, 0 < n → ∀ θ, 0 ≤ θ → θ ≤ Real.pi → θ / Real.pi - 1 / n ≤ φ θ := by
    intro n hn θ hθ hθ'
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have mul : ∀ j : ℕ, j ≤ n → φ (j * (Real.pi / n)) = j * φ (Real.pi / n) := by
      intro j hj
      induction j with
      | zero => simp [hφ0]
      | succ j ih =>
        have hj' : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
        have := hadd (j * (Real.pi / n)) (Real.pi / n) (by positivity) (by positivity) (by
          rw [← add_one_mul, ← mul_div_assoc, div_le_iff₀ hn']; nlinarith)
        push_cast
        rw [add_one_mul, this, ih (by omega)]; ring
    have hunit : φ (Real.pi / n) = 1 / n := by
      have := mul n le_rfl
      rw [mul_div_cancel₀ _ hn'.ne', h1] at this
      field_simp; linarith
    set j := ⌊θ / Real.pi * n⌋₊
    have hx : 0 ≤ θ / Real.pi * n := by positivity
    have j1 : (j : ℝ) ≤ θ / Real.pi * n := Nat.floor_le hx
    have j2 : θ / Real.pi * n < j + 1 := Nat.lt_floor_add_one _
    have hle : θ / Real.pi ≤ 1 := (div_le_one hpi).2 hθ'
    have jn : j ≤ n := by
      have : (j : ℝ) ≤ n := j1.trans (by nlinarith)
      exact_mod_cast this
    have j3 : (j : ℝ) * (Real.pi / n) ≤ θ := by
      rw [← mul_div_assoc, div_le_iff₀ hn']
      calc (j : ℝ) * Real.pi ≤ θ / Real.pi * n * Real.pi := by gcongr
        _ = θ * n := by field_simp
    have h3 := hadd (j * (Real.pi / n)) (θ - j * (Real.pi / n)) (by positivity) (by linarith)
      (by linarith)
    rw [add_sub_cancel, mul j jn, hunit] at h3
    have h4 := h0 (θ - j * (Real.pi / n))
    have h5 : θ / Real.pi - 1 / n ≤ j * (1 / n) := by
      rw [mul_one_div, div_sub_div _ _ hpi.ne' hn'.ne', div_le_div_iff₀ (by positivity) hn']
      have : θ * n < (j + 1) * Real.pi := by
        calc θ * n = θ / Real.pi * n * Real.pi := by field_simp
          _ < _ := by gcongr
      nlinarith
    linarith
  have lim : ∀ x y : ℝ, (∀ n : ℕ, 0 < n → x - 1 / n ≤ y) → x ≤ y := fun x y h => by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have := h (n + 1) (Nat.succ_pos n)
    push_cast at this; linarith
  refine le_antisymm ?_ (lim _ _ fun n hn => low n hn θ hθ hθ')
  have h2 := lim _ _ fun n hn => low n hn (Real.pi - θ) (by linarith) (by linarith)
  have h3 := hadd θ (Real.pi - θ) hθ (by linarith) (by linarith)
  rw [add_sub_cancel, h1] at h3
  rw [sub_div, div_self hpi.ne'] at h2
  linarith

/-- **Example 7.1.**  The great circles that separate two points of the unit sphere have measure
the angle between the points divided by `π`. -/
theorem great_circles (h2 : 2 ≤ Module.finrank ℝ E) {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    m p q = InnerProductGeometry.angle p q / Real.pi := by
  obtain ⟨f, hf, hqf⟩ : ∃ f, Orthonormal ℝ ![p, f] ∧
      q = pt p f (InnerProductGeometry.angle p q) := by
    have mk : ∀ f : E, ‖f‖ = 1 → ⟪p, f⟫ = 0 → Orthonormal ℝ ![p, f] := fun f h1 h2 => by
      refine ⟨fun i => by fin_cases i <;> simp [hp, h1], fun i j hij => ?_⟩
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact h2
      · change ⟪f, p⟫ = 0
        rw [real_inner_comm]; exact h2
      · exact absurd rfl hij
    have hcos : Real.cos (InnerProductGeometry.angle p q) = ⟪p, q⟫ := by
      rw [InnerProductGeometry.cos_angle, hp, hq]; simp
    have hsin0 := InnerProductGeometry.sin_angle_nonneg p q
    set w := q - ⟪p, q⟫ • p with hw
    have hpw : ⟪p, w⟫ = 0 := by
      rw [hw, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hp]; ring
    have hww : ‖w‖ = Real.sin (InnerProductGeometry.angle p q) := by
      have h3 : ‖w‖ ^ 2 = Real.sin (InnerProductGeometry.angle p q) ^ 2 := by
        have e1 : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
        have e2 : ⟪q, q⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hq, one_pow]
        rw [Real.sin_sq, hcos, ← real_inner_self_eq_norm_sq, hw]
        simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
          e1, e2, real_inner_comm p q]
        ring
      exact (sq_eq_sq₀ (norm_nonneg _) hsin0).1 h3
    rcases eq_or_ne w 0 with h0 | h0
    · obtain ⟨f, hf1, hf2⟩ : ∃ f : E, ‖f‖ = 1 ∧ ⟪p, f⟫ = 0 := by
        have hfr : 0 < Module.finrank ℝ ((ℝ ∙ p)ᗮ : Submodule ℝ E) := by
          have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ p)
          have h3 := finrank_span_singleton (K := ℝ) (show p ≠ 0 by rintro rfl; simp at hp)
          omega
        have := Module.nontrivial_of_finrank_pos hfr
        obtain ⟨g, hg⟩ := exists_norm_eq ((ℝ ∙ p)ᗮ : Submodule ℝ E) zero_le_one
        exact ⟨g, by simpa using hg, Submodule.mem_orthogonal_singleton_iff_inner_right.1 g.2⟩
      refine ⟨f, mk f hf1 hf2, ?_⟩
      rw [pt, hcos, ← hww, h0, norm_zero, zero_smul, add_zero]
      exact sub_eq_zero.1 (hw.symm.trans h0)
    · have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 h0
      refine ⟨‖w‖⁻¹ • w, mk _ (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
        (by rw [real_inner_smul_right, hpw, mul_zero]), ?_⟩
      rw [pt, hcos, ← hww, smul_inv_smul₀ hn, hw]; abel
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have := eq_div_pi (φ := fun θ => m p (pt p f θ)) (fun t => by unfold m; positivity)
    (fun s t hs ht hst => m_add hf hs ht hst) (by
      have : pt p f Real.pi = -p := by simp [pt]
      simp only [this]; exact m_neg hp0)
    (InnerProductGeometry.angle_nonneg p q) (InnerProductGeometry.angle_le_pi p q)
  rwa [← hqf] at this

end LinearStructures.GreatCircles
