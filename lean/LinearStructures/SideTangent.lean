import LinearStructures.ConeExamples

/-!
# Tangent rays from sides alone (Section 6.3 of `spacetime.tex`)

A path tends to a point `x` without staying there.  `secant γ x t` is the direction from `x` to
`γ t`.  The tests are readings `f k` differentiable at `x`, with differentials `L k`; for straight
walls the reading is itself linear.  The only facts used are the sides on which the path
eventually stays.  The path is taken along any filter, so `t ↓ 0` and sequences are both covered.
-/

namespace LinearStructures.Sides

open Set Topology Filter
open scoped RealInnerProductSpace Pointwise

section General

variable {E T κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The direction of the secant from `x` to `γ t`. -/
noncomputable def secant (γ : T → E) (x : E) (t : T) : E := ‖γ t - x‖⁻¹ • (γ t - x)

theorem norm_secant {γ : T → E} {x : E} {t : T} (h : γ t ≠ x) : ‖secant γ x t‖ = 1 := by
  rw [secant, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 h))]

/-- A linear functional has the same sign on the secant and on the displacement. -/
theorem secant_pos {γ : T → E} {x : E} {t : T} (h : γ t ≠ x) (L : E →L[ℝ] ℝ) :
    0 < L (secant γ x t) ↔ 0 < L (γ t) - L x := by
  have : 0 < ‖γ t - x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (sub_ne_zero.2 h))
  rw [secant, map_smul, smul_eq_mul, mul_pos_iff_of_pos_left this, map_sub]

/-- Strict signs of the differential on the limit direction persist for the reading. -/
theorem eventually_pos {γ : T → E} {x w : E} {l : Filter T} (hγ : Tendsto γ l (𝓝 x))
    (hne : ∀ᶠ t in l, γ t ≠ x) (hw : Tendsto (secant γ x) l (𝓝 w)) {f : E → ℝ} {L : E →L[ℝ] ℝ}
    (hf : HasFDerivAt f L x) (hpos : 0 < L w) : ∀ᶠ t in l, f x < f (γ t) := by
  have h1 := (Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO.1 hf)) (half_pos hpos)
  have h2 := ((L.continuous.tendsto w).comp hw).eventually (lt_mem_nhds (half_lt_self hpos))
  filter_upwards [hγ h1, h2, hne] with t a b c
  have hn : 0 < ‖γ t - x‖ := norm_pos_iff.2 (sub_ne_zero.2 c)
  simp only [mem_preimage, mem_ofPred_eq, Real.norm_eq_abs] at a
  simp only [Function.comp, secant, map_smul, smul_eq_mul] at b
  rw [lt_inv_mul_iff₀ hn] at b
  have := (abs_le.1 a).1
  linarith

theorem eventually_neg {γ : T → E} {x w : E} {l : Filter T} (hγ : Tendsto γ l (𝓝 x))
    (hne : ∀ᶠ t in l, γ t ≠ x) (hw : Tendsto (secant γ x) l (𝓝 w)) {f : E → ℝ} {L : E →L[ℝ] ℝ}
    (hf : HasFDerivAt f L x) (hneg : L w < 0) : ∀ᶠ t in l, f (γ t) < f x := by
  have := eventually_pos hγ hne hw hf.neg (by simpa using hneg)
  filter_upwards [this] with t ht
  simpa using ht

/-- The differentials separate directions by opposite strict signs. -/
def Separating (L : κ → E →L[ℝ] ℝ) : Prop :=
  ∀ v w : E, ‖v‖ = 1 → ‖w‖ = 1 → v ≠ w → ∃ k, (0 < L k v ∧ L k w < 0) ∨ (L k v < 0 ∧ 0 < L k w)

variable {γ : T → E} {x : E} {l : Filter T} {f : κ → E → ℝ} {L : κ → E →L[ℝ] ℝ}

/-- Every ultrafilter picks a direction. -/
theorem exists_cluster [FiniteDimensional ℝ E] (hne : ∀ᶠ t in l, γ t ≠ x) (U : Ultrafilter T)
    (hU : ↑U ≤ l) : ∃ w, ‖w‖ = 1 ∧ Tendsto (secant γ x) U (𝓝 w) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have h1 : ∀ᶠ t in (U : Filter T), secant γ x t ∈ Metric.sphere (0 : E) 1 :=
    Filter.Eventually.mono (Filter.Eventually.filter_mono hU hne) fun t ht => by
      simpa using norm_secant ht
  obtain ⟨w, hw, h2⟩ := (isCompact_sphere (0 : E) 1).ultrafilter_le_nhds (U.map (secant γ x))
    (le_principal_iff.2 h1)
  exact ⟨w, by simpa using hw, h2⟩

/-- **Proposition 6.3**, for regular level hypersurfaces: the secants tend to `v` exactly when for
each test transverse to `v` the path eventually stays strictly on the side of `v`. -/
theorem side_tangent [FiniteDimensional ℝ E] (hγ : Tendsto γ l (𝓝 x)) (hne : ∀ᶠ t in l, γ t ≠ x)
    (hf : ∀ k, HasFDerivAt (f k) (L k) x) (hL : Separating L) {v : E} (hv : ‖v‖ = 1) :
    Tendsto (secant γ x) l (𝓝 v) ↔ ∀ k, (0 < L k v → ∀ᶠ t in l, f k x < f k (γ t)) ∧
      (L k v < 0 → ∀ᶠ t in l, f k (γ t) < f k x) := by
  refine ⟨fun h k => ⟨eventually_pos hγ hne h (hf k), eventually_neg hγ hne h (hf k)⟩, fun h => ?_⟩
  rw [tendsto_iff_ultrafilter]
  intro U hU
  obtain ⟨w, hw1, hw⟩ := exists_cluster hne U hU
  by_cases hvw : v = w
  · rwa [hvw]
  obtain ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hL v w hv hw1 hvw
  · have a := eventually_neg (hγ.mono_left hU) (hU hne) hw (hf k) h2
    obtain ⟨t, h3, h4⟩ := (a.and (hU ((h k).1 h1))).exists
    exact absurd h3 h4.not_gt
  · have a := eventually_pos (hγ.mono_left hU) (hU hne) hw (hf k) h2
    obtain ⟨t, h3, h4⟩ := (a.and (hU ((h k).2 h1))).exists
    exact absurd h3 h4.not_gt

/-- Finitely many tests suffice to force a direction into a given neighborhood of `v`. -/
theorem finitely_many_tests [FiniteDimensional ℝ E] (hL : Separating L) {v : E} (hv : ‖v‖ = 1)
    {U : Set E} (hU : U ∈ 𝓝 v) : ∃ F : Finset κ, ∀ s, ‖s‖ = 1 →
      (∀ k ∈ F, (0 < L k v → 0 < L k s) ∧ (L k v < 0 → L k s < 0)) → s ∈ U := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨O, hOU, hO, hvO⟩ := mem_nhds_iff.1 hU
  obtain ⟨F, hF⟩ := ((isCompact_sphere (0 : E) 1).diff hO).elim_finite_subcover
    (fun k => {s | (0 < L k v ∧ L k s < 0) ∨ (L k v < 0 ∧ 0 < L k s)}) (fun k => by
      refine IsOpen.union (isOpen_const.and (isOpen_lt (L k).continuous continuous_const))
        (isOpen_const.and (isOpen_lt continuous_const (L k).continuous)))
    fun s hs => mem_iUnion.2 (hL v s hv (by simpa using hs.1) fun h => hs.2 (h ▸ hvO))
  refine ⟨F, fun s hs h => by_contra fun hsU => ?_⟩
  obtain ⟨k, hk, h1⟩ := mem_iUnion₂.1 (hF ⟨by simpa using hs, fun h => hsU (hOU h)⟩)
  rcases h1 with ⟨a, b⟩ | ⟨a, b⟩
  · exact absurd b ((h k hk).1 a).not_gt
  · exact absurd b ((h k hk).2 a).not_gt

/-! ### The record of eventual sides -/

/-- The directions in every closed hemisphere of a set of functionals. -/
def Common (R : Set (E →L[ℝ] ℝ)) : Set E := {s | ‖s‖ = 1 ∧ ∀ M ∈ R, 0 ≤ M s}

/-- The record of a path: the differentials, with the sign of the side on which the path
eventually stays.  A test without an eventual strict side contributes nothing. -/
def record (γ : T → E) (x : E) (l : Filter T) (f : κ → E → ℝ) (L : κ → E →L[ℝ] ℝ) :
    Set (E →L[ℝ] ℝ) :=
  {M | ∃ k, (M = L k ∧ ∀ᶠ t in l, f k x < f k (γ t)) ∨ (M = -L k ∧ ∀ᶠ t in l, f k (γ t) < f k x)}

/-- Every cluster direction lies in every recorded hemisphere. -/
theorem cluster_mem (hγ : Tendsto γ l (𝓝 x)) (hne : ∀ᶠ t in l, γ t ≠ x)
    (hf : ∀ k, HasFDerivAt (f k) (L k) x) {l' : Filter T} [l'.NeBot] (hl : l' ≤ l) {w : E}
    (hw1 : ‖w‖ = 1) (hw : Tendsto (secant γ x) l' (𝓝 w)) : w ∈ Common (record γ x l f L) := by
  refine ⟨hw1, ?_⟩
  rintro M ⟨k, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
  · by_contra hc
    obtain ⟨t, h3, h4⟩ := ((eventually_neg (hγ.mono_left hl) (hl hne) hw (hf k)
      (not_le.1 hc)).and (hl h)).exists
    exact absurd h3 h4.not_gt
  · by_contra hc
    obtain ⟨t, h3, h4⟩ := ((eventually_pos (hγ.mono_left hl) (hl hne) hw (hf k)
      (by simpa using hc)).and (hl h)).exists
    exact absurd h3 h4.not_gt

theorem common_nonempty [FiniteDimensional ℝ E] [l.NeBot] (hγ : Tendsto γ l (𝓝 x))
    (hne : ∀ᶠ t in l, γ t ≠ x) (hf : ∀ k, HasFDerivAt (f k) (L k) x) :
    (Common (record γ x l f L)).Nonempty := by
  obtain ⟨w, hw1, hw⟩ := exists_cluster hne (Ultrafilter.of l) (Ultrafilter.of_le l)
  exact ⟨w, cluster_mem hγ hne hf (Ultrafilter.of_le l) hw1 hw⟩

/-- **Proposition 6.4**: the path has the outgoing tangent ray `v` exactly when `v` is the only
direction common to the recorded hemispheres. -/
theorem record_iff [FiniteDimensional ℝ E] [l.NeBot] (hγ : Tendsto γ l (𝓝 x))
    (hne : ∀ᶠ t in l, γ t ≠ x) (hf : ∀ k, HasFDerivAt (f k) (L k) x) (hL : Separating L) {v : E}
    (hv : ‖v‖ = 1) : Tendsto (secant γ x) l (𝓝 v) ↔ Common (record γ x l f L) = {v} := by
  constructor
  · intro h
    refine Subset.antisymm (fun w hw => ?_) (singleton_subset_iff.2 (cluster_mem hγ hne hf le_rfl hv h))
    by_contra hvw
    have key := (side_tangent hγ hne hf hL hv).1 h
    obtain ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hL v w hv hw.1 (Ne.symm hvw)
    · exact absurd h2 (hw.2 _ ⟨k, .inl ⟨rfl, (key k).1 h1⟩⟩).not_gt
    · have := hw.2 _ ⟨k, .inr ⟨rfl, (key k).2 h1⟩⟩
      rw [show (-L k) w = -(L k w) from rfl] at this
      linarith
  · intro h
    rw [tendsto_iff_ultrafilter]
    intro U hU
    obtain ⟨w, hw1, hw⟩ := exists_cluster hne U hU
    have := cluster_mem hγ hne hf hU hw1 hw
    rw [h, mem_singleton_iff] at this
    rwa [← this]

theorem isCompact_common [FiniteDimensional ℝ E] (R : Set (E →L[ℝ] ℝ)) : IsCompact (Common R) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : Common R = Metric.sphere (0 : E) 1 ∩ ⋂ M ∈ R, {s | 0 ≤ M s} := by
    ext s; simp [Common]
  rw [this]
  exact (isCompact_sphere _ _).inter_right (isClosed_biInter fun M _ =>
    isClosed_le continuous_const M.continuous)

/-- Compactness: if the directions common to `R` lie in an open set, so do those common to some
finite part of `R`. -/
theorem finite_part [FiniteDimensional ℝ E] {R : Set (E →L[ℝ] ℝ)} {O : Set E} (hO : IsOpen O)
    (h : Common R ⊆ O) : ∃ F : Finset (E →L[ℝ] ℝ), ↑F ⊆ R ∧ Common (F : Set (E →L[ℝ] ℝ)) ⊆ O := by
  classical
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨F, hF⟩ := ((isCompact_sphere (0 : E) 1).diff hO).elim_finite_subcover
    (fun M : R => {s | (M : E →L[ℝ] ℝ) s < 0}) (fun M => isOpen_lt M.1.continuous continuous_const)
    (fun s hs => by
      by_contra hc
      simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at hc
      exact hs.2 (h ⟨by simpa using hs.1, fun M hM => hc ⟨M, hM⟩⟩))
  refine ⟨F.image Subtype.val, fun M hM => by
    obtain ⟨M, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hM); exact M.2, fun s hs => by_contra fun hsO => ?_⟩
  obtain ⟨M, hM, h1⟩ := mem_iUnion₂.1 (hF ⟨by simpa using hs.1, hsO⟩)
  exact absurd h1 (hs.2 M (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hM))).not_gt

theorem common_anti {R R' : Set (E →L[ℝ] ℝ)} (h : R ⊆ R') : Common R' ⊆ Common R :=
  fun _ hs => ⟨hs.1, fun M hM => hs.2 M (h hM)⟩

/-- **Proposition 6.4**, second form: the path has an outgoing tangent ray exactly when finite
parts of the record have arbitrarily small intersections. -/
theorem record_narrows [FiniteDimensional ℝ E] [l.NeBot] (hγ : Tendsto γ l (𝓝 x))
    (hne : ∀ᶠ t in l, γ t ≠ x) (hf : ∀ k, HasFDerivAt (f k) (L k) x) (hL : Separating L) :
    (∃ v, ‖v‖ = 1 ∧ Tendsto (secant γ x) l (𝓝 v)) ↔
      ∀ ε > 0, ∃ F : Finset (E →L[ℝ] ℝ), ↑F ⊆ record γ x l f L ∧
        ∀ s ∈ Common (F : Set (E →L[ℝ] ℝ)), ∀ s' ∈ Common (F : Set (E →L[ℝ] ℝ)), dist s s' < ε := by
  constructor
  · rintro ⟨v, hv, h⟩ ε hε
    have h1 := (record_iff hγ hne hf hL hv).1 h
    obtain ⟨F, hF, h2⟩ := finite_part (O := Metric.ball v (ε / 2)) Metric.isOpen_ball
      (by rw [h1]; simpa using hε)
    refine ⟨F, hF, fun s hs s' hs' => ?_⟩
    have a := Metric.mem_ball.1 (h2 hs); have b := Metric.mem_ball.1 (h2 hs')
    linarith [dist_triangle_right s s' v]
  · intro h
    obtain ⟨v, hv⟩ := common_nonempty hγ hne hf (f := f) (L := L)
    refine ⟨v, hv.1, (record_iff hγ hne hf hL hv.1).2 ?_⟩
    refine Subset.antisymm (fun w hw => ?_) (singleton_subset_iff.2 hv)
    refine dist_le_zero.1 (le_of_forall_pos_lt_add fun ε hε => ?_)
    obtain ⟨F, hF, h1⟩ := h ε hε
    simpa using h1 w (common_anti hF hw) v (common_anti hF hv)

/-- Two narrowing records give the same ray exactly when every finite part of the combined record
has a common direction. -/
theorem same_ray_iff [FiniteDimensional ℝ E] {R R' : Set (E →L[ℝ] ℝ)} {v v' : E}
    (h : Common R = {v}) (h' : Common R' = {v'}) :
    v = v' ↔ ∀ F : Finset (E →L[ℝ] ℝ), ↑F ⊆ R ∪ R' → (Common (F : Set (E →L[ℝ] ℝ))).Nonempty := by
  have hv : v ∈ Common R := h ▸ rfl
  have hv' : v' ∈ Common R' := h' ▸ rfl
  constructor
  · rintro rfl F hF
    exact ⟨v, hv.1, fun M hM => (hF hM).elim (hv.2 M) (hv'.2 M)⟩
  · intro H
    by_contra hne
    have he : Common (R ∪ R') ⊆ ∅ := fun s hs => hne <| by
      have h1 : s ∈ Common R := common_anti subset_union_left hs
      have h2 : s ∈ Common R' := common_anti subset_union_right hs
      rw [h] at h1; rw [h'] at h2
      exact h1.symm.trans h2
    obtain ⟨F, hF, h1⟩ := finite_part isOpen_empty he
    obtain ⟨s, hs⟩ := H F hF
    exact h1 hs

/-- Reversing all sides of a record reverses the common directions. -/
theorem common_neg (R : Set (E →L[ℝ] ℝ)) : Common (Neg.neg '' R) = Neg.neg '' Common R := by
  ext s
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨-s, ⟨by simpa using h1, fun M hM => by simpa using h2 (-M) ⟨M, hM, rfl⟩⟩, by simp⟩
  · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
    refine ⟨by simpa using h1, ?_⟩
    rintro _ ⟨M, hM, rfl⟩
    simpa using h2 M hM

/-- Unoriented lines agree exactly when one of the two trials succeeds: the second record as it
stands, or with all its sides reversed. -/
theorem same_line_iff [FiniteDimensional ℝ E] {R R' : Set (E →L[ℝ] ℝ)} {v v' : E}
    (h : Common R = {v}) (h' : Common R' = {v'}) : (v = v' ∨ v = -v') ↔
      (∀ F : Finset (E →L[ℝ] ℝ), ↑F ⊆ R ∪ R' → (Common (F : Set (E →L[ℝ] ℝ))).Nonempty) ∨
      ∀ F : Finset (E →L[ℝ] ℝ), ↑F ⊆ R ∪ Neg.neg '' R' →
        (Common (F : Set (E →L[ℝ] ℝ))).Nonempty := by
  rw [same_ray_iff h h', same_ray_iff h (R' := Neg.neg '' R') (v' := -v')
    (by rw [common_neg, h', image_singleton])]

/-- In dimension at least two, finitely many tests give the same strict sides to two different
rays. -/
theorem finite_not_separating (h2 : ∀ v : E, ∃ u : E, ∀ c : ℝ, u ≠ c • v)
    (F : Finset (E →L[ℝ] ℝ)) (hF : ∀ M ∈ F, M ≠ 0) :
    ∃ v w : E, ¬ SameRay ℝ v w ∧ ∀ M ∈ F, 0 < M v * M w := by
  classical
  obtain ⟨u₀, hu₀⟩ := h2 0
  have hu0 : u₀ ≠ 0 := by simpa using hu₀ 0
  obtain ⟨v, hv0, hv⟩ : ∃ v : E, v ≠ 0 ∧ ∀ M ∈ F, M v ≠ 0 := by
    have h := Subspace.biUnion_ne_univ_of_top_notMem (k := ℝ) (E := E)
      (s := insert ⊥ (F.image fun M : E →L[ℝ] ℝ => LinearMap.ker (M : E →ₗ[ℝ] ℝ))) (by
        intro h
        rcases Finset.mem_insert.1 h with h | h
        · have : u₀ ∈ (⊥ : Submodule ℝ E) := h ▸ Submodule.mem_top
          exact hu0 (by simpa using this)
        · obtain ⟨M, hM, h1⟩ := Finset.mem_image.1 h
          refine hF M hM (ContinuousLinearMap.ext fun z => ?_)
          have : z ∈ LinearMap.ker (M : E →ₗ[ℝ] ℝ) := h1 ▸ Submodule.mem_top
          simpa using this)
    obtain ⟨v, hv⟩ := (ne_univ_iff_exists_notMem _).1 h
    simp only [mem_iUnion, not_exists] at hv
    refine ⟨v, fun h => hv ⊥ (Finset.mem_insert_self _ _) (by simp [h]), fun M hM h => ?_⟩
    exact hv _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hM)) (by simpa using h)
  obtain ⟨u, hu⟩ := h2 v
  have hc : ∀ M ∈ F, ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < M v * M (v + δ • u) := fun M hM => by
    have : Continuous fun δ : ℝ => M v * M (v + δ • u) := by fun_prop
    refine nhdsWithin_le_nhds (this.continuousAt.eventually (lt_mem_nhds ?_))
    simpa using mul_self_pos.2 (hv M hM)
  obtain ⟨δ, h1, hδ⟩ := (((Finset.eventually_all F).2 hc).and self_mem_nhdsWithin).exists
  refine ⟨v, v + δ • u, fun h => ?_, h1⟩
  have hδ : 0 < δ := hδ
  obtain ⟨r, -, h3⟩ := h.exists_nonneg_left hv0
  refine hu (δ⁻¹ * (r - 1)) ?_
  rw [mul_smul, sub_smul, one_smul, h3, add_sub_cancel_left, inv_smul_smul₀ hδ.ne']

end General

/-! ### Straight walls with dense normal directions -/

section Inner

variable {E T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Normals dense up to sign separate directions. -/
theorem separating_of_dense {D : Set E} (hD : ∀ u : E, ‖u‖ = 1 → u ∈ closure (D ∪ -D)) :
    Separating fun n : D => innerSL ℝ (n : E) := by
  intro v w hv hw hvw
  have hne : v - w ≠ 0 := sub_ne_zero.2 hvw
  have hlt : ⟪v, w⟫ < 1 := by
    refine lt_of_le_of_ne ((real_inner_le_norm v w).trans (by rw [hv, hw, one_mul])) fun h => hvw ?_
    exact (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) hv hw).1 h
  have hO : IsOpen {n : E | 0 < ⟪n, v⟫ ∧ ⟪n, w⟫ < 0} :=
    (isOpen_lt continuous_const (by fun_prop)).and (isOpen_lt (by fun_prop) continuous_const)
  have hr : 0 < ‖v - w‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hne)
  obtain ⟨n, ⟨h1, h2⟩, hn⟩ := mem_closure_iff.1 (hD (‖v - w‖⁻¹ • (v - w)) (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)])) _ hO (by
    simp only [mem_ofPred_eq, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, hv,
      hw, real_inner_comm v w]
    exact ⟨mul_pos hr (by linarith), mul_neg_of_pos_of_neg hr (by linarith)⟩)
  rcases hn with hn | hn
  · exact ⟨⟨n, hn⟩, .inl ⟨h1, h2⟩⟩
  · refine ⟨⟨-n, hn⟩, .inr ?_⟩
    simpa [inner_neg_left] using ⟨h1, h2⟩

/-- **Proposition 6.3.**  The secants from `x` tend to the ray of `v` exactly when, for each wall
through `x` transverse to it, the path eventually stays strictly on the side of `v`. -/
theorem side_tangent_walls [FiniteDimensional ℝ E] {D : Set E}
    (hD : ∀ u : E, ‖u‖ = 1 → u ∈ closure (D ∪ -D)) {γ : T → E} {x : E} {l : Filter T}
    (hγ : Tendsto γ l (𝓝 x)) (hne : ∀ᶠ t in l, γ t ≠ x) {v : E} (hv : ‖v‖ = 1) :
    Tendsto (secant γ x) l (𝓝 v) ↔ ∀ n ∈ D, (0 < ⟪n, v⟫ → ∀ᶠ t in l, ⟪n, x⟫ < ⟪n, γ t⟫) ∧
      (⟪n, v⟫ < 0 → ∀ᶠ t in l, ⟪n, γ t⟫ < ⟪n, x⟫) := by
  have := side_tangent hγ hne (f := fun (n : D) z => ⟪(n : E), z⟫)
    (fun n => (innerSL ℝ (n : E)).hasFDerivAt) (separating_of_dense hD) hv
  simpa using this

/-- A test between two directions fails for one of them if the wall leaves them on opposite
sides: the emission clocks never do this to future timelike rays, since their differentials are
positive on all of them. -/
theorem clock_positive {u z : E} {τ : ℝ} (hu : ‖u‖ ≤ 1) (hz : ‖z‖ < τ) : 0 < τ - ⟪u, z⟫ := by
  have h1 := real_inner_le_norm u z
  have h2 := mul_le_mul_of_nonneg_right hu (norm_nonneg z)
  linarith

/-- The rates of the clocks do tell velocities apart (for three clocks see
`dclock_injective_iff`). -/
theorem clock_rates {u : E} {z z' : E} {τ τ' : ℝ} (h : ∀ u : E, ‖u‖ = 1 → τ - ⟪u, z⟫ = τ' - ⟪u, z'⟫)
    (hu : ‖u‖ = 1) : τ = τ' ∧ z = z' := by
  have h1 := h u hu
  have h2 := h (-u) (by rwa [norm_neg])
  simp only [inner_neg_left] at h2
  have h3 : τ = τ' := by linarith
  refine ⟨h3, by_contra fun hne => ?_⟩
  have hne : z - z' ≠ 0 := sub_ne_zero.2 hne
  have h4 := h (‖z - z'‖⁻¹ • (z - z')) (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)])
  rw [h3, real_inner_smul_left, real_inner_smul_left] at h4
  have h5 : ‖z - z'‖⁻¹ * ⟪z - z', z - z'⟫ = 0 := by rw [inner_sub_right]; linarith
  rw [mul_eq_zero, inv_eq_zero, norm_eq_zero, inner_self_eq_zero] at h5
  exact hne (h5.elim id id)

end Inner

/-! ### Examples in the plane -/

/-- The test succeeds for `(t³, t⁶)` in spite of its zero velocity at `t = 0`: every wall
transverse to the horizontal ray has the path on the side of the ray. -/
theorem cubic_sides {a b : ℝ} (ha : a ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < a * (a * t ^ 3 + b * t ^ 6) := by
  have h1 : Continuous fun t : ℝ => a * (a + b * t ^ 3) := by fun_prop
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < a * (a + b * t ^ 3) :=
    nhdsWithin_le_nhds (h1.continuousAt.eventually (lt_mem_nhds (by simpa using mul_self_pos.2 ha)))
  filter_upwards [h2, self_mem_nhdsWithin] with t ht h0
  have : 0 < t ^ 3 := pow_pos h0 3
  nlinarith [mul_pos ht this]

/-- The parabolas `(t, t²)` and `(t, -t²)` agree on every transverse wall and give opposite answers
at the horizontal wall. -/
theorem parabolas {a b : ℝ} (ha : a ≠ 0) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < a * (a * t + b * t ^ 2)) ∧
    (∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < a * (a * t + b * -t ^ 2)) ∧
    ∀ t > (0 : ℝ), 0 < t ^ 2 ∧ -t ^ 2 < 0 := by
  have key : ∀ b : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < a * (a * t + b * t ^ 2) := fun b => by
    have h1 : Continuous fun t : ℝ => a * (a + b * t) := by fun_prop
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < a * (a + b * t) :=
      nhdsWithin_le_nhds (h1.continuousAt.eventually (lt_mem_nhds (by simpa using mul_self_pos.2 ha)))
    filter_upwards [h2, self_mem_nhdsWithin] with t ht h0
    nlinarith [mul_pos ht (show (0 : ℝ) < t from h0)]
  refine ⟨key b, (key (-b)).mono fun t ht => ?_, fun t ht => ⟨by positivity, by simp; positivity⟩⟩
  rwa [show b * -t ^ 2 = -b * t ^ 2 by ring]

/-- In the rational plane, the test for slope `α` in the right half-plane is the interval
description of `α`: the slopes `y / x` tend to `α` exactly when the path eventually lies between
the lines of slopes `r` and `s`, for all rational `r < α < s`. -/
theorem slope_test {T : Type*} {l : Filter T} {X Y : T → ℝ} (hX : ∀ᶠ t in l, 0 < X t) (α : ℝ) :
    Tendsto (fun t => Y t / X t) l (𝓝 α) ↔
      ∀ r s : ℚ, (r : ℝ) < α → α < s → ∀ᶠ t in l, r * X t < Y t ∧ Y t < s * X t := by
  constructor
  · intro h r s hr hs
    filter_upwards [h (Ioo_mem_nhds hr hs), hX] with t ht hx
    exact ⟨(lt_div_iff₀ hx).1 ht.1, (div_lt_iff₀ hx).1 ht.2⟩
  · intro h
    rw [tendsto_order]
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨r, h1, h2⟩ := exists_rat_btwn ha
      obtain ⟨s, h3, -⟩ := exists_rat_btwn (lt_add_one α)
      filter_upwards [h r s h2 h3, hX] with t ht hx
      exact h1.trans ((lt_div_iff₀ hx).2 ht.1)
    · obtain ⟨s, h1, h2⟩ := exists_rat_btwn ha
      obtain ⟨r, -, h3⟩ := exists_rat_btwn (sub_one_lt α)
      filter_upwards [h r s h3 h1, hX] with t ht hx
      exact ((div_lt_iff₀ hx).2 ht.2).trans h2

/-! ### Null segments from the causal order -/

open Guarded in
/-- In flat space-time of positive spatial dimension, the causal interval of `p < q` is totally
ordered exactly when the separation is null. -/
theorem null_iff_chain {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    [Nontrivial E] {p q : ℝ × E} (h : (flat E).le p q) :
    ‖q.2 - p.2‖ = q.1 - p.1 ↔ ∀ z z', (flat E).le p z → (flat E).le z q → (flat E).le p z' →
      (flat E).le z' q → (flat E).le z z' ∨ (flat E).le z' z := by
  simp only [flat] at h ⊢
  constructor
  · intro hn
    have seg : ∀ z : ℝ × E, ‖z.2 - p.2‖ ≤ z.1 - p.1 → ‖q.2 - z.2‖ ≤ q.1 - z.1 →
        ∃ s : ℝ, z.2 - p.2 = s • (q.2 - p.2) ∧ z.1 - p.1 = s * (q.1 - p.1) := by
      intro z h1 h2
      have h3 := norm_add_le (z.2 - p.2) (q.2 - z.2)
      rw [show z.2 - p.2 + (q.2 - z.2) = q.2 - p.2 by abel] at h3
      have h4 : dist p.2 z.2 + dist z.2 q.2 = dist p.2 q.2 := by
        rw [dist_eq_norm', dist_eq_norm', dist_eq_norm']
        linarith
      obtain ⟨s, hs, h5⟩ := dist_add_dist_eq_iff.1 h4
      have h6 : z.2 - p.2 = s • (q.2 - p.2) := by
        rw [← h5, AffineMap.lineMap_apply]; simp
      refine ⟨s, h6, ?_⟩
      have h7 : ‖z.2 - p.2‖ = s * ‖q.2 - p.2‖ := by
        rw [h6, norm_smul, Real.norm_of_nonneg hs.1]
      rw [← hn, ← h7]; linarith
    intro z z' h1 h2 h3 h4
    obtain ⟨s, a1, a2⟩ := seg z h1 h2
    obtain ⟨s', b1, b2⟩ := seg z' h3 h4
    have key : ∀ {z z' : ℝ × E} {s s' : ℝ}, z.2 - p.2 = s • (q.2 - p.2) →
        z.1 - p.1 = s * (q.1 - p.1) → z'.2 - p.2 = s' • (q.2 - p.2) →
        z'.1 - p.1 = s' * (q.1 - p.1) → s ≤ s' → ‖z'.2 - z.2‖ ≤ z'.1 - z.1 := by
      intro z z' s s' a1 a2 b1 b2 hs
      have : z'.2 - z.2 = (s' - s) • (q.2 - p.2) := by
        rw [sub_smul, ← a1, ← b1]; abel
      rw [this, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hs), hn]
      linarith
    exact (le_total s s').imp (key a1 a2 b1 b2) (key b1 b2 a1 a2)
  · intro hc
    by_contra hn
    have hlt := lt_of_le_of_ne h hn
    set r := (q.1 - p.1 - ‖q.2 - p.2‖) / 2 with hr
    have hr0 : 0 < r := by rw [hr]; linarith
    obtain ⟨u, hu⟩ := exists_norm_eq E hr0.le
    have mid : ∀ u : E, ‖u‖ = r →
        ‖(p.2 + (1 / 2 : ℝ) • (q.2 - p.2) + u) - p.2‖ ≤ (p.1 + q.1) / 2 - p.1 ∧
        ‖q.2 - (p.2 + (1 / 2 : ℝ) • (q.2 - p.2) + u)‖ ≤ q.1 - (p.1 + q.1) / 2 := by
      intro u hu
      have e1 : (p.2 + (1 / 2 : ℝ) • (q.2 - p.2) + u) - p.2 = (1 / 2 : ℝ) • (q.2 - p.2) + u := by abel
      have e2 : q.2 - (p.2 + (1 / 2 : ℝ) • (q.2 - p.2) + u) = (1 / 2 : ℝ) • (q.2 - p.2) + -u := by
        module
      have e3 : ‖(1 / 2 : ℝ) • (q.2 - p.2)‖ = ‖q.2 - p.2‖ / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
      have h1 := norm_add_le ((1 / 2 : ℝ) • (q.2 - p.2)) u
      have h2 := norm_add_le ((1 / 2 : ℝ) • (q.2 - p.2)) (-u)
      rw [norm_neg] at h2
      rw [e1, e2]
      constructor <;> linarith
    obtain ⟨a1, a2⟩ := mid u hu
    obtain ⟨b1, b2⟩ := mid (-u) (by rwa [norm_neg])
    have hu0 : u ≠ 0 := norm_pos_iff.1 (hu ▸ hr0)
    have h5 := hc (_, _) (_, _) a1 a2 b1 b2
    simp only [sub_self, norm_le_zero_iff, sub_eq_zero, add_right_inj] at h5
    have h6 : u = -u := h5.elim Eq.symm id
    have h7 : (2 : ℝ) • u = 0 := by
      rw [two_smul]; nth_rw 2 [h6]; exact add_neg_cancel u
    exact hu0 ((smul_eq_zero.1 h7).resolve_left two_ne_zero)

end LinearStructures.Sides
