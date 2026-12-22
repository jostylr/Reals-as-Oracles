import MetricBalls.Completion

/-!
# Maps, uniqueness, contractions, covering (Sections 7 to 9 of `metric.tex`)
-/

namespace MetricBalls

open Set Ball Filter Topology LocatingFamily
open scoped NNReal

variable {E : Type*} [MetricSpace E] {M : Type*} [MetricSpace M]

/-! ### Extension of Lipschitz maps (Section 7) -/

/-- The image under a `K`-Lipschitz map `f` of a fine family: the balls `f(c)[K r]`. -/
def FineFamily.map (F : FineFamily E) {K : ℝ≥0} {f : E → M} (hf : LipschitzWith K f) :
    FineFamily M where
  balls := {B | ∃ A ∈ F.balls, B = (f A.1, K * A.2)}
  nonneg := by
    rintro _ ⟨A, hA, rfl⟩
    exact mul_nonneg K.coe_nonneg (F.nonneg A hA)
  meeting := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    have h1 := F.meeting A hA B hB
    have h2 := hf.dist_le_mul A.1 B.1
    unfold Meets at *
    simp only
    have : (K : ℝ) * dist A.1 B.1 ≤ K * (A.2 + B.2) :=
      mul_le_mul_of_nonneg_left h1 K.coe_nonneg
    linarith
  fine ε hε := by
    have hK : (0 : ℝ) < K + 1 := by positivity
    obtain ⟨A, hA, hAr⟩ := F.fine (ε / (K + 1)) (by positivity)
    refine ⟨_, ⟨A, hA, rfl⟩, ?_⟩
    simp only
    have h0 := F.nonneg A hA
    have h1 : (K : ℝ) * A.2 ≤ (K + 1) * A.2 := by nlinarith
    have h2 : ((K : ℝ) + 1) * A.2 < (K + 1) * (ε / (K + 1)) :=
      mul_lt_mul_of_pos_left hAr hK
    have h3 : ((K : ℝ) + 1) * (ε / (K + 1)) = ε := by field_simp
    linarith

/-- The extension `f̄` of a Lipschitz map to the completions. -/
def extend {K : ℝ≥0} {f : E → M} (hf : LipschitzWith K f) (x : LocatingFamily E) :
    LocatingFamily M := (x.toFine.map hf).gen

theorem map_mem_extend {K : ℝ≥0} {f : E → M} (hf : LipschitzWith K f) {x : LocatingFamily E}
    {A : Ball E} (hA : A ∈ x) : ((f A.1, K * A.2) : Ball M) ∈ extend hf x :=
  (x.toFine.map hf).subset_gen ⟨A, hA, rfl⟩

/-- Theorem 6 (c): the image of any fine family generating `x` generates `f̄(x)`. -/
theorem gen_map {K : ℝ≥0} {f : E → M} (hf : LipschitzWith K f) (F : FineFamily E) :
    (F.map hf).gen = extend hf F.gen := by
  symm
  apply FineFamily.gen_unique
  rintro _ ⟨A, hA, rfl⟩
  exact map_mem_extend hf (F.subset_gen hA)

/-- Theorem 6 (a): `f̄(p̂)` is the family of `f(p)`. -/
theorem extend_point {K : ℝ≥0} {f : E → M} (hf : LipschitzWith K f) (p : E) :
    extend hf (point p) = point (f p) := by
  rw [← FineFamily.gen_single, ← gen_map, FineFamily.gen_eq_point_iff]
  rintro _ ⟨A, rfl, rfl⟩
  simp [Has]

/-- Theorem 6 (b): `f̄` is Lipschitz with the same constant. -/
theorem lipschitz_extend {K : ℝ≥0} {f : E → M} (hf : LipschitzWith K f) :
    LipschitzWith K (extend hf) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply le_of_forall_pos_lt_add
  intro ε hε
  have hK : (0 : ℝ) < K + 1 := by positivity
  obtain ⟨A, hA, B, hB, hlt⟩ := exists_span_lt x y (ε := ε / (K + 1)) (by positivity)
  have h1 := dist_le_span (map_mem_extend hf hA) (map_mem_extend hf hB)
  have h2 := hf.dist_le_mul A.1 B.1
  have h3 : span ((f A.1, K * A.2) : Ball M) (f B.1, K * B.2) ≤ K * span A B := by
    unfold span
    simp only
    linarith
  have h4 : (K : ℝ) * span A B ≤ K * (cd x y + ε / (K + 1)) :=
    mul_le_mul_of_nonneg_left hlt.le K.coe_nonneg
  have h5 : (K : ℝ) * (ε / (K + 1)) < ε := by
    have : (K : ℝ) * (ε / (K + 1)) < (K + 1) * (ε / (K + 1)) :=
      mul_lt_mul_of_pos_right (by linarith) (by positivity)
    have h6 : ((K : ℝ) + 1) * (ε / (K + 1)) = ε := by field_simp
    linarith
  rw [dist_def x y]
  linarith

/-- Theorem 6 (b): `f̄` is the only continuous map that agrees with `f` on `E`. -/
theorem extend_unique {K : ℝ≥0} {f : E → M} (hf : LipschitzWith K f)
    {g : LocatingFamily E → LocatingFamily M} (hg : Continuous g)
    (h : ∀ p, g (point p) = point (f p)) : g = extend hf :=
  denseRange_point.equalizer hg (lipschitz_extend hf).continuous
    (funext fun p => by simp [h, extend_point])

/-- Theorem 6 (d): the extension of an isometry is an isometry. -/
theorem isometry_extend {f : E → M} (hf : Isometry f) : Isometry (extend hf.lipschitzWith) := by
  apply Isometry.of_dist_eq
  intro x y
  apply le_antisymm
  · have := (lipschitz_extend hf.lipschitzWith).dist_le_mul x y
    simpa using this
  · apply (isLUB_gap x y).2
    rintro _ ⟨A, hA, B, hB, rfl⟩
    have := gap_le_dist (map_mem_extend hf.lipschitzWith hA) (map_mem_extend hf.lipschitzWith hB)
    unfold gap at *
    simpa [hf.dist_eq] using this

/-! ### Uniqueness of the completion -/

/-- The root of a locating family of a complete space. -/
noncomputable def Complete.root (hM : Complete M) (x : LocatingFamily M) : M :=
  Classical.choose (hM x)

theorem Complete.point_root (hM : Complete M) (x : LocatingFamily M) : point (hM.root x) = x :=
  (rootedAt_iff_eq.1 (Classical.choose_spec (hM x))).symm

theorem Complete.root_point (hM : Complete M) (p : M) : hM.root (point p) = p :=
  point_injective (hM.point_root _)

/-- Theorem 7 (Uniqueness of the completion): a complete space containing `E` isometrically
and densely is isometric to the space of locating families, by a unique isometry that
extends the inclusion of `E`. -/
theorem completion_unique (hM : Complete M) {i : E → M} (hi : Isometry i) (hd : DenseRange i) :
    ∃! j : LocatingFamily E → M,
      Isometry j ∧ Function.Surjective j ∧ ∀ p, j (point p) = i p := by
  let j : LocatingFamily E → M := fun x => hM.root (extend hi.lipschitzWith x)
  have hj : Isometry j := by
    apply Isometry.of_dist_eq
    intro x y
    rw [← dist_point, hM.point_root, hM.point_root, (isometry_extend hi).dist_eq]
  have hjp : ∀ p, j (point p) = i p := by
    intro p
    simp only [j]
    rw [extend_point, hM.root_point]
  refine ⟨j, ⟨hj, ?_, hjp⟩, ?_⟩
  · intro u
    let F : FineFamily E :=
      { balls := {A | dist (i A.1) u ≤ A.2}
        nonneg := fun A hA => le_trans dist_nonneg hA
        meeting := fun A hA B hB => by
          unfold Meets
          rw [← hi.dist_eq]
          have := dist_triangle (i A.1) u (i B.1)
          rw [dist_comm u (i B.1)] at this
          simp only [mem_ofPred_eq] at hA hB
          linarith
        fine := fun ε hε => by
          obtain ⟨c, hc⟩ := Metric.denseRange_iff.1 hd u (ε / 2) (by linarith)
          refine ⟨(c, ε / 2), ?_, by simp only; linarith⟩
          simp only [mem_ofPred_eq]
          rw [dist_comm]
          exact hc.le }
    refine ⟨F.gen, ?_⟩
    have : extend hi.lipschitzWith F.gen = point u := by
      rw [← gen_map, FineFamily.gen_eq_point_iff]
      rintro _ ⟨A, hA, rfl⟩
      have hA' : dist (i A.1) u ≤ A.2 := hA
      simpa [Has] using hA'
    simp only [j]
    rw [this, hM.root_point]
  · rintro j' ⟨hj', -, hj'p⟩
    exact denseRange_point.equalizer hj'.continuous hj.continuous
      (funext fun p => by simp [hj'p, hjp])

/-! ### The contraction mapping theorem (Section 8) -/

section Contraction

variable {k : ℝ≥0} {f : E → E}

theorem dist_iterate_le (hf : LipschitzWith k f) (p : E) (n : ℕ) :
    dist (f^[n] p) (f (f^[n] p)) ≤ (k : ℝ) ^ n * dist p (f p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    have := hf.dist_le_mul (f^[n] p) (f (f^[n] p))
    have h2 : (k : ℝ) * dist (f^[n] p) (f (f^[n] p)) ≤ k * (k ^ n * dist p (f p)) :=
      mul_le_mul_of_nonneg_left ih k.coe_nonneg
    linarith

/-- The family `𝓕_f` of balls `p[m_p / (1 - k)]`, where `m_p = d(p, f(p))`. -/
noncomputable def contractionFamily [Nonempty E] (hk : k < 1) (hf : LipschitzWith k f) :
    FineFamily E where
  balls := range fun p => (p, dist p (f p) / (1 - (k : ℝ)))
  nonneg := by
    rintro _ ⟨p, rfl⟩
    have : (0 : ℝ) < 1 - k := by have : (k : ℝ) < 1 := hk; linarith
    simp only
    positivity
  meeting := by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    have hk' : (0 : ℝ) < 1 - k := by have : (k : ℝ) < 1 := hk; linarith
    unfold Meets
    simp only
    rw [← add_div, le_div_iff₀ hk']
    have h1 := dist_triangle p (f p) q
    have h2 := dist_triangle (f p) (f q) q
    have h3 := hf.dist_le_mul p q
    rw [dist_comm (f q) q] at h2
    linarith
  fine ε hε := by
    obtain ⟨p⟩ := ‹Nonempty E›
    have hk1 : (k : ℝ) < 1 := hk
    have hk' : (0 : ℝ) < 1 - k := by linarith
    have hlim : Tendsto (fun n : ℕ => (k : ℝ) ^ n * (dist p (f p) / (1 - k))) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one k.coe_nonneg hk1).mul_const
        (dist p (f p) / (1 - (k : ℝ)))
      simpa using this
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
    refine ⟨_, ⟨f^[n] p, rfl⟩, lt_of_le_of_lt ?_ hn⟩
    simp only
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (dist_iterate_le hf p n) hk'.le

variable [Nonempty E]

/-- The locating family generated by `𝓕_f`. -/
noncomputable def fixedFamily (hk : k < 1) (hf : LipschitzWith k f) : LocatingFamily E :=
  (contractionFamily hk hf).gen

/-- Theorem 8 (Contraction mapping): the generated family is a fixed point of `f̄`. -/
theorem extend_fixedFamily (hk : k < 1) (hf : LipschitzWith k f) :
    extend hf (fixedFamily hk hf) = fixedFamily hk hf := by
  unfold extend fixedFamily
  rw [FineFamily.gen_eq_iff]
  rintro _ ⟨A, hA, rfl⟩ _ ⟨p, rfl⟩
  have hk1 : (k : ℝ) < 1 := hk
  have hk' : (0 : ℝ) < 1 - k := by linarith
  have hmeet := hA _ ⟨p, rfl⟩
  unfold Meets at *
  simp only at *
  have h1 := dist_triangle (f A.1) (f p) p
  have h2 := hf.dist_le_mul A.1 p
  have h3 : (k : ℝ) * dist A.1 p ≤ k * (A.2 + dist p (f p) / (1 - k)) :=
    mul_le_mul_of_nonneg_left hmeet k.coe_nonneg
  have h4 : (k : ℝ) * (dist p (f p) / (1 - k)) + dist p (f p) = dist p (f p) / (1 - k) := by
    field_simp; ring
  rw [dist_comm (f p) p] at h1
  linarith

/-- Theorem 8: the fixed point of `f̄` is unique. -/
theorem fixedFamily_unique (hk : k < 1) (hf : LipschitzWith k f) {y : LocatingFamily E}
    (hy : extend hf y = y) : y = fixedFamily hk hf := by
  have h := (lipschitz_extend hf).dist_le_mul y (fixedFamily hk hf)
  rw [hy, extend_fixedFamily] at h
  have hk1 : (k : ℝ) < 1 := hk
  have h0 := dist_nonneg (x := y) (y := fixedFamily hk hf)
  apply dist_le_zero.1
  nlinarith

/-- Theorem 8: the a priori estimate for the iterates. -/
theorem dist_iterate_fixedFamily (hk : k < 1) (hf : LipschitzWith k f) (p : E) (n : ℕ) :
    dist (point (f^[n] p)) (fixedFamily hk hf) ≤ (k : ℝ) ^ n / (1 - k) * dist p (f p) := by
  have hk1 : (k : ℝ) < 1 := hk
  have hk' : (0 : ℝ) < 1 - k := by linarith
  apply mem_iff_dist.1
  have hmem : (f^[n] p, dist (f^[n] p) (f (f^[n] p)) / (1 - (k : ℝ))) ∈ fixedFamily hk hf :=
    (contractionFamily hk hf).subset_gen ⟨f^[n] p, rfl⟩
  apply LocatingFamily.mono hmem
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (dist_iterate_le hf p n) hk'.le

/-- Theorem 8: in a complete space the root is the unique fixed point of `f`. -/
theorem exists_unique_fixed (hE : Complete E) (hk : k < 1) (hf : LipschitzWith k f) :
    ∃! u, f u = u := by
  refine ⟨hE.root (fixedFamily hk hf), ?_, ?_⟩
  · apply point_injective
    rw [← extend_point hf, hE.point_root, extend_fixedFamily]
  · intro v hv
    apply point_injective
    rw [hE.point_root]
    apply fixedFamily_unique
    rw [extend_point, hv]

end Contraction

/-! ### Covering and queries (Section 9) -/

/-- The finite set `s` is an `ε`-net for the ball `A`. -/
def IsNet (s : Finset E) (ε : ℝ) (A : Ball E) : Prop := ∀ q, A.Has q → ∃ a ∈ s, dist a q ≤ ε

omit [MetricSpace E] in
private theorem exists_margin (s : Finset E) (g : E → ℝ) (ε : ℝ) (h : ∀ a ∈ s, ε < g a) :
    ∃ δ > 0, ∀ a ∈ s, ε + δ ≤ g a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s _ ih =>
    obtain ⟨δ, hδ, hs⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    have ha := h a (Finset.mem_insert_self a s)
    refine ⟨min δ (g a - ε), lt_min hδ (by linarith), ?_⟩
    intro b hb
    rcases Finset.mem_insert.1 hb with rfl | hb
    · have := min_le_right δ (g b - ε); linarith
    · have := min_le_left δ (g a - ε); have := hs b hb; linarith

/-- Proposition 9.1 (Covering). -/
theorem covering {x : LocatingFamily E} {c : E} {r s' ε : ℝ} (hcr : (c, r) ∈ x) (hs : r < s')
    {s : Finset E} (hnet : IsNet s ε (c, s')) : ∃ a ∈ s, (a, ε) ∈ x := by
  by_contra hcon
  push Not at hcon
  have hgt : ∀ a ∈ s, ε < x.rad a := fun a ha => not_le.1 fun h => hcon a ha (mem_iff_rad.2 h)
  obtain ⟨δ, hδ, hδs⟩ := exists_margin s x.rad ε hgt
  obtain ⟨B, hB, hBr⟩ := x.fine (min δ (s' - r)) (lt_min hδ (by linarith))
  have hmeet := x.meeting _ hcr B hB
  have hB0 := x.nonneg B hB
  have h1 := min_le_left δ (s' - r)
  have h2 := min_le_right δ (s' - r)
  obtain ⟨a, ha, hda⟩ := hnet B.1 (by unfold Meets at hmeet; unfold Has; simp only at *; linarith)
  have hmem : (a, ε + B.2) ∈ x := x.consistency _ B hB (by unfold Encloses; simp only; linarith)
  have := mem_iff_rad.1 hmem
  have := hδs a ha
  linarith

/-- Every ball has an `ε`-net for every `ε > 0`. -/
def FinitelyCoveredBalls (E : Type*) [MetricSpace E] : Prop :=
  ∀ A : Ball E, ∀ ε > 0, ∃ s : Finset E, IsNet s ε A

/-- Corollary 9.1: in a space with finitely covered balls, the Covering property gives Fine. -/
theorem fine_of_covering (hE : FinitelyCoveredBalls E) (S : Set (Ball E)) (hne : S.Nonempty)
    (hcov : ∀ c r s' ε, (c, r) ∈ S → r < s' → ∀ s : Finset E, IsNet s ε (c, s') →
      ∃ a ∈ s, (a, ε) ∈ S) :
    ∀ ε > 0, ∃ A ∈ S, A.2 < ε := by
  intro ε hε
  obtain ⟨⟨c, r⟩, hcr⟩ := hne
  obtain ⟨s, hs⟩ := hE (c, r + 1) (ε / 2) (by linarith)
  obtain ⟨a, _, ha⟩ := hcov c r (r + 1) (ε / 2) hcr (by linarith) s hs
  exact ⟨(a, ε / 2), ha, by simp only; linarith⟩

/-- An oracle for `x`: answer `true` means `c[r + δ]` is an `x`-ball, answer `false` means
`c[r]` is not. -/
def IsOracle (R : Ball E → ℝ → Bool) (x : LocatingFamily E) : Prop :=
  ∀ A : Ball E, ∀ δ > 0, (R A δ = true → (A.1, A.2 + δ) ∈ x) ∧ (R A δ = false → A ∉ x)

/-- For every input at least one of the two answers is allowed. -/
theorem oracle_answer_allowed (x : LocatingFamily E) (A : Ball E) {δ : ℝ} (hδ : 0 < δ) :
    (A.1, A.2 + δ) ∈ x ∨ A ∉ x := by
  by_cases h : A ∈ x
  · exact Or.inl (LocatingFamily.mono (c := A.1) (r := A.2) h (by linarith))
  · exact Or.inr h

/-- Proposition 9.2: searching a net with an oracle. -/
theorem oracle_search {R : Ball E → ℝ → Bool} {x : LocatingFamily E} (hR : IsOracle R x)
    {c : E} {r s' ε : ℝ} (hε : 0 < ε) (hcr : (c, r) ∈ x) (hs : r < s') {s : Finset E}
    (hnet : IsNet s ε (c, s')) :
    (∃ a ∈ s, R (a, ε) ε = true) ∧ ∀ a, R (a, ε) ε = true → (a, 2 * ε) ∈ x := by
  constructor
  · obtain ⟨a, ha, hax⟩ := covering hcr hs hnet
    refine ⟨a, ha, ?_⟩
    by_contra hne
    exact (hR (a, ε) ε hε).2 (by simpa using hne) hax
  · intro a ha
    have := (hR (a, ε) ε hε).1 ha
    simpa [two_mul] using this

end MetricBalls
