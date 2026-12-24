import LinearStructures.Counts

/-!
# Counting boxes and fixing the scale (Section 6.5 of `spacetime.tex`)

The density of a grid is Lebesgue measure in its coordinates.  This file has the limit of the
number of mesh cubes in a rectangle, the change of density on overlaps, the error bound for sums
over sampled cells, and the factor that a volume fixes in a conformal class.
-/

namespace LinearStructures.Volume

open Set MeasureTheory Filter Topology

variable {ι : Type*} [Fintype ι]

/-! ### Counting cubes -/

/-- The indices of the mesh intervals `[k h, (k + 1) h]` inside `[a, b]`. -/
noncomputable def cells (h a b : ℝ) : Finset ℤ := Finset.Icc ⌈a / h⌉ (⌊b / h⌋ - 1)

theorem mem_cells {h a b : ℝ} (hh : 0 < h) (k : ℤ) :
    k ∈ cells h a b ↔ a ≤ k * h ∧ (k + 1) * h ≤ b := by
  rw [cells, Finset.mem_Icc, Int.ceil_le, div_le_iff₀ hh, le_sub_iff_add_le, Int.le_floor,
    le_div_iff₀ hh]
  push_cast; rfl

/-- In each coordinate the count misses the length by at most two meshes. -/
theorem abs_cells_sub_le {h a b : ℝ} (hh : 0 < h) (hab : a ≤ b) :
    |h * (cells h a b).card - (b - a)| ≤ 2 * h := by
  have a1 := Int.ceil_lt_add_one (a / h)
  have a2 := Int.le_ceil (a / h)
  have b1 := Int.floor_le (b / h)
  have b2 := Int.lt_floor_add_one (b / h)
  have a3 : (⌈a / h⌉ : ℝ) * h < a + h := by
    have := mul_lt_mul_of_pos_right a1 hh
    rwa [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at this
  rw [div_le_iff₀ hh] at a2
  rw [le_div_iff₀ hh] at b1
  rw [div_lt_iff₀ hh] at b2
  rw [cells, Int.card_Icc, sub_add_cancel]
  rcases le_total ⌈a / h⌉ ⌊b / h⌋ with hle | hle
  · have : (((⌊b / h⌋ - ⌈a / h⌉).toNat : ℕ) : ℝ) = ⌊b / h⌋ - ⌈a / h⌉ := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by linarith)]; push_cast; rfl
    rw [this, abs_le]
    constructor <;> nlinarith
  · have h1 : (⌊b / h⌋ : ℝ) ≤ ⌈a / h⌉ := by exact_mod_cast hle
    rw [Int.toNat_of_nonpos (by linarith)]
    simp only [Nat.cast_zero, mul_zero, zero_sub, abs_neg]
    rw [abs_of_nonneg (by linarith)]
    nlinarith

/-- The cubes of the mesh inside a rectangle. -/
noncomputable def cubes [DecidableEq ι] (h : ℝ) (a b : ι → ℝ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun i => cells h (a i) (b i)

theorem mem_cubes [DecidableEq ι] {h : ℝ} (hh : 0 < h) (a b : ι → ℝ) (k : ι → ℤ) :
    k ∈ cubes h a b ↔ Icc (fun i => (k i : ℝ) * h) (fun i => ((k i : ℝ) + 1) * h) ⊆ Icc a b := by
  simp only [cubes, Fintype.mem_piFinset, mem_cells hh]
  rw [Icc_subset_Icc_iff (fun i => by nlinarith)]
  exact ⟨fun H => ⟨fun i => (H i).1, fun i => (H i).2⟩, fun H i => ⟨H.1 i, H.2 i⟩⟩

/-- The mass of a coordinate rectangle, the product of the increments of the readings, is the
limit of `hⁿ` times the number of mesh cubes inside it. -/
theorem count_cubes [DecidableEq ι] {a b : ι → ℝ} (hab : a ≤ b) :
    Tendsto (fun h : ℝ => h ^ Fintype.card ι * ((cubes h a b).card : ℝ)) (𝓝[>] 0)
      (𝓝 (volume (Icc a b)).toReal) := by
  rw [Real.volume_Icc_pi_toReal hab]
  have h1 : ∀ i, Tendsto (fun h : ℝ => h * ((cells h (a i) (b i)).card : ℝ)) (𝓝[>] 0)
      (𝓝 (b i - a i)) := fun i => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (g := fun h => 2 * h) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact abs_cells_sub_le hh (hab i)
    · have : Continuous fun h : ℝ => 2 * h := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine (tendsto_finsetProd Finset.univ fun i _ => h1 i).congr fun h => ?_
  rw [cubes, Fintype.card_piFinset, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  push_cast; rfl

/-! ### Densities on overlaps -/

/-- Continuous densities with the same mass on every small coordinate rectangle are equal. -/
theorem eq_of_boxes {U : Set (ι → ℝ)} (hU : IsOpen U) {f g : (ι → ℝ) → ℝ} (hf : ContinuousOn f U)
    (hg : ContinuousOn g U)
    (h : ∀ a b : ι → ℝ, (∀ i, a i < b i) → Icc a b ⊆ U → ∫ x in Icc a b, f x = ∫ x in Icc a b, g x) :
    EqOn f g U := by
  have key : ∀ {f g : (ι → ℝ) → ℝ}, ContinuousOn f U → ContinuousOn g U →
      (∀ a b : ι → ℝ, (∀ i, a i < b i) → Icc a b ⊆ U →
        ∫ x in Icc a b, f x = ∫ x in Icc a b, g x) → ∀ x ∈ U, f x ≤ g x := by
    intro f g hf hg h x hx
    by_contra hlt
    push Not at hlt
    set c := (f x - g x) / 2 with hc
    have hc0 : 0 < c := by rw [hc]; linarith
    have h1 : ∀ᶠ y in 𝓝 x, y ∈ U ∧ c < f y - g y :=
      Filter.Eventually.and (hU.mem_nhds hx) (((hf.continuousAt (hU.mem_nhds hx)).sub (hg.continuousAt (hU.mem_nhds hx))).eventually
        (lt_mem_nhds (show c < f x - g x by rw [hc]; linarith)))
    obtain ⟨r, hr, h2⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
    have hbox : Icc (fun i => x i - r) (fun i => x i + r) ⊆ {y | y ∈ U ∧ c < f y - g y} := by
      refine Subset.trans (fun y hy => ?_) h2
      rw [mem_closedBall_iff_norm, pi_norm_le_iff_of_nonneg hr.le]
      intro i
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hy.1 i, hy.2 i]
    have hlt' : ∀ i, x i - r < x i + r := fun i => by linarith
    have hUb : Icc (fun i => x i - r) (fun i => x i + r) ⊆ U := fun y hy => (hbox hy).1
    have hfi := (hf.mono hUb).integrableOn_compact (μ := volume) isCompact_Icc
    have hgi := (hg.mono hUb).integrableOn_compact (μ := volume) isCompact_Icc
    have h3 := h _ _ hlt' hUb
    have h4 : ∫ _ in Icc (fun i => x i - r) (fun i => x i + r), c ≤
        ∫ y in Icc (fun i => x i - r) (fun i => x i + r), (f y - g y) :=
      setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_lt_top.ne) (hfi.sub hgi)
        measurableSet_Icc fun y hy => (hbox hy).2.le
    rw [integral_sub hfi hgi, h3, sub_self, setIntegral_const, smul_eq_mul, measureReal_def,
      Real.volume_Icc_pi_toReal fun i => (hlt' i).le] at h4
    have : 0 < ∏ i, (x i + r - (x i - r)) := Finset.prod_pos fun i _ => by linarith
    nlinarith [mul_pos this hc0]
  exact fun x hx => le_antisymm (key hf hg h x hx) (key hg hf (fun a b hab hs => (h a b hab hs).symm) x hx)

/-- The transition rule, and when weighted counts agree on an overlap.  `T` is the transition
between two grids, with weights `w` and `w'`.  The masses agree on every coordinate rectangle of
the overlap exactly when the weighted densities agree. -/
theorem weights_agree {U : Set (ι → ℝ)} (hU : IsOpen U) {T : (ι → ℝ) → ι → ℝ}
    {T' : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ} (hT : ∀ x ∈ U, HasFDerivAt T (T' x) x)
    (hT' : ContinuousOn T' U) (hinj : InjOn T U) {w w' : (ι → ℝ) → ℝ} (hw : ContinuousOn w U)
    (hw' : ContinuousOn w' (T '' U)) :
    (∀ a b : ι → ℝ, (∀ i, a i < b i) → Icc a b ⊆ U →
      ∫ y in T '' Icc a b, w' y = ∫ x in Icc a b, w x) ↔
      ∀ x ∈ U, |(T' x).det| * w' (T x) = w x := by
  have hcv : ∀ a b : ι → ℝ, Icc a b ⊆ U →
      ∫ y in T '' Icc a b, w' y = ∫ x in Icc a b, |(T' x).det| * w' (T x) := fun a b hs => by
    have := integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_Icc (a := a) (b := b))
      (fun x hx => (hT x (hs hx)).hasFDerivWithinAt) (hinj.mono hs) w'
    simpa only [smul_eq_mul] using this
  constructor
  · intro h
    refine eq_of_boxes hU ?_ hw fun a b hab hs => by rw [← hcv a b hs, h a b hab hs]
    have hTc : ContinuousOn T U := fun x hx => (hT x hx).continuousAt.continuousWithinAt
    refine ContinuousOn.mul ?_ (hw'.comp hTc (mapsTo_image T U))
    exact (ContinuousLinearMap.continuous_det.comp_continuousOn hT').abs
  · intro h a b _ hs
    rw [hcv a b hs]
    exact setIntegral_congr_fun measurableSet_Icc fun x hx => h x (hs hx)

/-- Unweighted counts agree on an overlap exactly when the transition determinants are `±1`. -/
theorem counts_agree {U : Set (ι → ℝ)} (hU : IsOpen U) {T : (ι → ℝ) → ι → ℝ}
    {T' : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ} (hT : ∀ x ∈ U, HasFDerivAt T (T' x) x)
    (hT' : ContinuousOn T' U) (hinj : InjOn T U) :
    (∀ a b : ι → ℝ, (∀ i, a i < b i) → Icc a b ⊆ U →
      (volume (T '' Icc a b)).toReal = (volume (Icc a b)).toReal) ↔
      ∀ x ∈ U, |(T' x).det| = 1 := by
  have := weights_agree hU hT hT' hinj (w := fun _ => 1) (w' := fun _ => 1) continuousOn_const
    continuousOn_const
  simpa only [setIntegral_const, smul_eq_mul, mul_one, measureReal_def] using this

/-! ### Sampling one old point in each cell -/

/-- The error of a weighted sum over sampled cells.  `osc` bounds the oscillation of `f` on each
cell, for instance `ρ(δ)` for a modulus of continuity `ρ` and cells of diameter at most `δ`; `η`
bounds the error of the recorded values `r B`. -/
theorem sample_error {X β : Type*} [MeasurableSpace X] {μ : Measure X} {E : Set X} (F : Finset β)
    {B : β → Set X} (hB : ∀ k ∈ F, MeasurableSet (B k))
    (hd : (F : Set β).Pairwise (Function.onFun (AEDisjoint μ) B)) (hE : E = ⋃ k ∈ F, B k)
    (hμ : μ E ≠ ⊤) {f : X → ℝ} (hf : IntegrableOn f E μ) {p : β → X} {r : β → ℝ} {osc η : ℝ}
    (hp : ∀ k ∈ F, ∀ x ∈ B k, |f x - f (p k)| ≤ osc) (hr : ∀ k ∈ F, |f (p k) - r k| ≤ η) :
    |(∫ x in E, f x ∂μ) - ∑ k ∈ F, r k * (μ (B k)).toReal| ≤ (osc + η) * (μ E).toReal := by
  have hsub : ∀ k ∈ F, B k ⊆ E := fun k hk => hE ▸ subset_biUnion_of_mem (u := B) hk
  have hfin : ∀ k ∈ F, μ (B k) ≠ ⊤ := fun k hk => ne_top_of_le_ne_top hμ (measure_mono (hsub k hk))
  have h1 : ∫ x in E, f x ∂μ = ∑ k ∈ F, ∫ x in B k, f x ∂μ := by
    have e : ⋃ k ∈ F, B k = ⋃ k : F, B k := biUnion_eq_iUnion _ _
    rw [hE, e, integral_iUnion_ae (ι := F) (s := fun k => B k) (fun k => (hB k k.2).nullMeasurableSet)
      (fun j k hjk => hd j.2 k.2 (Subtype.coe_injective.ne hjk)) (by rw [← e, ← hE]; exact hf),
      tsum_fintype, Finset.univ_eq_attach, Finset.sum_attach F fun k => ∫ x in B k, f x ∂μ]
  have h2 : (μ E).toReal = ∑ k ∈ F, (μ (B k)).toReal := by
    rw [hE, measure_biUnion_finset₀ hd fun k hk => (hB k hk).nullMeasurableSet,
      ENNReal.toReal_sum hfin]
  rw [h1, h2, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have h3 : (∫ x in B k, f x ∂μ) - r k * (μ (B k)).toReal = ∫ x in B k, (f x - r k) ∂μ := by
    rw [integral_sub (hf.mono_set (hsub k hk)) (integrableOn_const (hfin k hk)), setIntegral_const,
      smul_eq_mul, measureReal_def, mul_comm]
  rw [h3, ← measureReal_def, ← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const (hfin k hk).lt_top fun x hx => ?_
  have := abs_sub_le (f x) (f (p k)) (r k)
  rw [Real.norm_eq_abs]
  linarith [hp k hk x hx, hr k hk]

/-- The bound of the paper: a continuous scalar on a coordinate rectangle, with modulus `ρ`, cells
of diameter at most `δ`, and one point in each cell. -/
theorem sample_rectangle {β : Type*} {a b : ι → ℝ} (F : Finset β) {lo hi : β → ι → ℝ}
    (hd : (F : Set β).Pairwise (Function.onFun (AEDisjoint volume) fun k => Icc (lo k) (hi k)))
    (hE : Icc a b = ⋃ k ∈ F, Icc (lo k) (hi k)) {f : (ι → ℝ) → ℝ} (hf : ContinuousOn f (Icc a b))
    {ρ : ℝ → ℝ} {δ : ℝ} (hρ : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, dist x y ≤ δ → |f x - f y| ≤ ρ δ)
    (hδ : ∀ k ∈ F, ∀ x ∈ Icc (lo k) (hi k), ∀ y ∈ Icc (lo k) (hi k), dist x y ≤ δ)
    {p : β → ι → ℝ} (hp : ∀ k ∈ F, p k ∈ Icc (lo k) (hi k)) {r : β → ℝ} {η : ℝ}
    (hr : ∀ k ∈ F, |f (p k) - r k| ≤ η) :
    |(∫ x in Icc a b, f x) - ∑ k ∈ F, r k * ∏ i, (hi k i - lo k i)| ≤
      (ρ δ + η) * (volume (Icc a b)).toReal := by
  have hsub : ∀ k ∈ F, Icc (lo k) (hi k) ⊆ Icc a b := fun k hk =>
    hE ▸ subset_biUnion_of_mem (u := fun k => Icc (lo k) (hi k)) hk
  have := sample_error F (fun k _ => measurableSet_Icc) hd hE isCompact_Icc.measure_lt_top.ne
    (hf.integrableOn_compact isCompact_Icc)
    (fun k hk x hx => hρ x (hsub k hk hx) _ (hsub k hk (hp k hk)) (hδ k hk x hx _ (hp k hk))) hr
  rwa [Finset.sum_congr rfl fun k hk => by
    rw [Real.volume_Icc_pi_toReal ((hp k hk).1.trans (hp k hk).2)]] at this

/-- An old point can be chosen in the interior of every cell of positive side lengths. -/
theorem exists_sample {S : Set (ι → ℝ)} (hS : Dense S) {lo hi : ι → ℝ} (h : ∀ i, lo i < hi i) :
    ∃ p ∈ S, ∀ i, lo i < p i ∧ p i < hi i := by
  have ho : IsOpen (univ.pi fun i => Ioo (lo i) (hi i)) := isOpen_set_pi finite_univ fun i _ => isOpen_Ioo
  obtain ⟨p, hp, hpS⟩ := hS.inter_open_nonempty _ ho
    (univ_pi_nonempty_iff.2 fun i => nonempty_Ioo.2 (h i))
  exact ⟨p, hpS, fun i => hp i (mem_univ i)⟩

/-! ### Volume and the conformal factor -/

/-- The volume density of `Ω² g` in dimension `n` is `Ωⁿ` times that of `g`. -/
theorem conformal_density {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) {Ω : ℝ} (hΩ : 0 < Ω) :
    √|(Ω ^ 2 • g).det| = Ω ^ n * √|g.det| := by
  rw [Matrix.det_smul, Fintype.card_fin, abs_mul, Real.sqrt_mul (abs_nonneg _),
    abs_of_pos (by positivity), ← pow_mul, mul_comm 2 n, pow_mul, Real.sqrt_sq (by positivity)]

/-- A positive density `ν` picks out exactly one positive factor. -/
theorem conformal_factor {n : ℕ} (hn : n ≠ 0) {v ν Ω : ℝ} (hv : 0 < v) (hν : 0 < ν) (hΩ : 0 < Ω) :
    Ω ^ n * v = ν ↔ Ω = (ν / v) ^ (1 / (n : ℝ)) := by
  rw [one_div, ← eq_div_iff hv.ne']
  constructor
  · intro h; rw [← h, Real.pow_rpow_inv_natCast hΩ.le hn]
  · intro h; rw [h, Real.rpow_inv_natCast_pow (by positivity) hn]

/-- The ratio of the two volumes of a box lies between bounds for `Ωⁿ` on the box. -/
theorem ratio_between {X : Type*} [MeasurableSpace X] {μ : Measure X} {B : Set X}
    (hB : MeasurableSet B) {v φ : X → ℝ} {m M : ℝ} (hv : ∀ x ∈ B, 0 ≤ v x)
    (hvi : IntegrableOn v B μ) (hφ : IntegrableOn (fun x => φ x * v x) B μ)
    (hpos : 0 < ∫ x in B, v x ∂μ) (hm : ∀ x ∈ B, m ≤ φ x) (hM : ∀ x ∈ B, φ x ≤ M) :
    m ≤ (∫ x in B, φ x * v x ∂μ) / ∫ x in B, v x ∂μ ∧
      (∫ x in B, φ x * v x ∂μ) / ∫ x in B, v x ∂μ ≤ M := by
  rw [le_div_iff₀ hpos, div_le_iff₀ hpos, ← integral_const_mul, ← integral_const_mul]
  exact ⟨setIntegral_mono_on (hvi.const_mul m) hφ hB fun x hx =>
      mul_le_mul_of_nonneg_right (hm x hx) (hv x hx),
    setIntegral_mono_on hφ (hvi.const_mul M) hB fun x hx =>
      mul_le_mul_of_nonneg_right (hM x hx) (hv x hx)⟩

/-- So the volumes of boxes shrinking to an event determine the factor there. -/
theorem ratio_tendsto {X T : Type*} [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X}
    {l : Filter T} {B : T → Set X} (hB : ∀ t, MeasurableSet (B t)) {x₀ : X}
    (hs : ∀ N ∈ 𝓝 x₀, ∀ᶠ t in l, B t ⊆ N) {v φ : X → ℝ} (hc : ContinuousAt φ x₀)
    (hv : ∀ x, 0 ≤ v x) (hvi : ∀ t, IntegrableOn v (B t) μ)
    (hφ : ∀ t, IntegrableOn (fun x => φ x * v x) (B t) μ) (hpos : ∀ t, 0 < ∫ x in B t, v x ∂μ) :
    Tendsto (fun t => (∫ x in B t, φ x * v x ∂μ) / ∫ x in B t, v x ∂μ) l (𝓝 (φ x₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hs _ (hc (Metric.closedBall_mem_nhds (φ x₀) (half_pos hε)))] with t ht
  have h1 : ∀ x ∈ B t, |φ x - φ x₀| ≤ ε / 2 := fun x hx => by
    simpa [Real.dist_eq] using ht hx
  obtain ⟨a, b⟩ := ratio_between (hB t) (fun x _ => hv x) (hvi t) (hφ t) (hpos t)
    (m := φ x₀ - ε / 2) (M := φ x₀ + ε / 2) (fun x hx => by linarith [(abs_le.1 (h1 x hx)).1])
    fun x hx => by linarith [(abs_le.1 (h1 x hx)).2]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end LinearStructures.Volume
