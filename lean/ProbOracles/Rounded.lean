import ProbOracles.Noise
import ProbOracles.Basic

/-!
# A uniform sampling budget for rounded Gaussian readings (Section 8.2 of
`probabilistic-oracles.tex`)

Readings are `x + e` rounded to the nearest multiple of `h`, with independent centered Gaussian
errors of known variance `v > 0`.  They give a confident generator for `x` of resolution zero, and
the number of readings is fixed before any data is seen, independently of `x`.
-/

namespace ProbOracles

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-! ### Rounding -/

/-- The index of the nearest grid point (ties go up). -/
noncomputable def rnd (h y : ℝ) : ℤ := ⌊y / h + 1 / 2⌋

theorem rnd_le_iff {h : ℝ} (hh : 0 < h) (y : ℝ) (j : ℤ) : rnd h y ≤ j ↔ y < (j + 1 / 2) * h := by
  unfold rnd
  rw [← Int.lt_add_one_iff, Int.floor_lt]
  push_cast
  rw [← div_lt_iff₀ hh]
  constructor <;> intro H <;> linarith

theorem rnd_near {h : ℝ} (hh : 0 < h) (y : ℝ) : |rnd h y * h - y| ≤ h / 2 := by
  have h1 := Int.floor_le (y / h + 1 / 2)
  have h2 := Int.lt_floor_add_one (y / h + 1 / 2)
  have e : y = y / h * h := by field_simp
  have h3 : (rnd h y : ℝ) * h ≤ (y / h + 1 / 2) * h := mul_le_mul_of_nonneg_right h1 hh.le
  have h4 : (y / h + 1 / 2) * h < ((rnd h y : ℝ) + 1) * h := mul_lt_mul_of_pos_right h2 hh
  rw [abs_le]
  constructor <;> nlinarith

theorem measurable_rnd (h : ℝ) : Measurable (rnd h) := by
  unfold rnd; exact Int.measurable_floor.comp (by fun_prop)

/-! ### The Gaussian distribution function -/

/-- `Φ(z/σ)` for `v = σ²`. -/
noncomputable def cdfG (v : ℝ≥0) (z : ℝ) : ℝ := (gaussianReal 0 v).real (Iio z)

theorem cdfG_sub {v : ℝ≥0} {a b : ℝ} (hab : a ≤ b) :
    cdfG v b - cdfG v a = (gaussianReal 0 v).real (Ico a b) := by
  have h : Iio b = Iio a ∪ Ico a b := (Iio_union_Ico_eq_Iio hab).symm
  unfold cdfG
  rw [h, measureReal_union _ measurableSet_Ico]
  · ring
  · exact Set.disjoint_left.2 fun x h1 h2 => (not_lt.2 h2.1) h1

theorem pdf_le {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) : gaussianPDFReal 0 v x ≤ 1 / √v := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have h1 : (√(2 * Real.pi * v))⁻¹ ≤ (√v)⁻¹ := by
    refine inv_anti₀ (Real.sqrt_pos.2 hv') (Real.sqrt_le_sqrt ?_)
    nlinarith [Real.pi_gt_three]
  rw [gaussianPDFReal, one_div]
  calc _ ≤ (√(2 * Real.pi * v))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (by
          rw [neg_div]; exact neg_nonpos.2 (by positivity))) (by positivity)
    _ ≤ _ := by rw [mul_one]; exact h1

theorem pdf_ge {v : ℝ≥0} {x B : ℝ} (h : |x| ≤ B) :
    gaussianPDFReal 0 v B ≤ gaussianPDFReal 0 v x := by
  rw [gaussianPDFReal, gaussianPDFReal]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have : x ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) h 2
  rw [sub_zero, sub_zero]
  exact div_le_div_of_nonneg_right (neg_le_neg this) (by positivity)

/-- The upper bound `1/σ` for the slope of the distribution function. -/
theorem cdfG_sub_le {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    cdfG v b - cdfG v a ≤ 1 / √v * (b - a) := by
  rw [cdfG_sub hab, measureReal_def, gaussianReal_apply 0 hv]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by positivity) (by linarith)) ?_
  calc ∫⁻ x in Ico a b, gaussianPDF 0 v x ≤ ∫⁻ _ in Ico a b, ENNReal.ofReal (1 / √v) :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (pdf_le hv x)
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Ico, ← ENNReal.ofReal_mul (by positivity)]

/-- The lower bound for the slope on a bounded interval. -/
theorem le_cdfG_sub {v : ℝ≥0} (hv : v ≠ 0) {a b B : ℝ} (hab : a ≤ b) (ha : -B ≤ a) (hb : b ≤ B) :
    gaussianPDFReal 0 v B * (b - a) ≤ cdfG v b - cdfG v a := by
  rw [cdfG_sub hab, measureReal_def, gaussianReal_apply 0 hv,
    ← ENNReal.ofReal_le_iff_le_toReal]
  · calc ENNReal.ofReal (gaussianPDFReal 0 v B * (b - a))
        = ∫⁻ _ in Ico a b, ENNReal.ofReal (gaussianPDFReal 0 v B) := by
          rw [setLIntegral_const, Real.volume_Ico, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
      _ ≤ _ := setLIntegral_mono (measurable_gaussianPDF 0 v) fun x hx =>
          ENNReal.ofReal_le_ofReal (pdf_ge (abs_le.2 ⟨ha.trans hx.1, hx.2.le.trans hb⟩))
  · rw [← gaussianReal_apply 0 hv]; exact measure_ne_top _ _

/-! ### The finite last step -/

/-- The finite last step.  `q` is a decreasing function on `[l, r]` with slope between `m` and `M`;
`Z` is a mesh of spacing at most `d/M`, `c` approximates `q` on the mesh within `d`, and `z` is a
mesh point whose computed value is closest to the observed value `f`.  If `f` is within `d` of
`q x`, then `z` is within `5d/m` of `x`. -/
theorem mesh_choice {q c : ℝ → ℝ} {l r m M d f x : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hlo : ∀ a ∈ Icc l r, ∀ b ∈ Icc l r, m * |a - b| ≤ |q a - q b|)
    (hup : ∀ a ∈ Icc l r, ∀ b ∈ Icc l r, |q a - q b| ≤ M * |a - b|)
    {Z : Set ℝ} (hZ : Z ⊆ Icc l r) (hx : x ∈ Icc l r) (hmesh : ∃ z ∈ Z, |z - x| ≤ d / M)
    (hc : ∀ z ∈ Z, |c z - q z| ≤ d) (hf : |f - q x| ≤ d) {z : ℝ} (hz : z ∈ Z)
    (hmin : ∀ z' ∈ Z, |c z - f| ≤ |c z' - f|) : |z - x| ≤ 5 * d / m := by
  obtain ⟨z', hz', h1⟩ := hmesh
  have h2 : |q z' - q x| ≤ d := (hup z' (hZ hz') x hx).trans (by
    rw [le_div_iff₀ hM] at h1; linarith)
  have h3 : |c z' - f| ≤ 3 * d := by
    have a1 := hc z' hz'
    rw [abs_le] at *
    constructor <;> linarith [a1.1, a1.2, h2.1, h2.2, hf.1, hf.2]
  have h4 := (hmin z' hz').trans h3
  have h5 : |q z - q x| ≤ 5 * d := by
    have a1 := hc z hz
    rw [abs_le] at a1 h4 hf ⊢
    constructor <;> linarith [a1.1, a1.2, h4.1, h4.2, hf.1, hf.2]
  rw [le_div_iff₀ hm, mul_comm]
  exact (hlo z (hZ hz) x hx).trans h5

/-- Rational meshes. -/
theorem exists_mesh {l r : ℚ} (hlr : l < r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Z : Finset ℚ, Z.Nonempty ∧ (∀ z ∈ Z, l ≤ z ∧ z ≤ r) ∧
      ∀ x : ℝ, (l : ℝ) ≤ x → x ≤ r → ∃ z ∈ Z, |(z : ℝ) - x| ≤ δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (((r : ℝ) - l) / δ)
  have hlr' : (0 : ℝ) < r - l := by
    have : (l : ℝ) < r := by exact_mod_cast hlr
    linarith
  have hN0 : (0 : ℝ) < N := lt_trans (div_pos hlr' hδ) hN
  have hN0' : (0 : ℚ) < N := by exact_mod_cast hN0
  let w : ℚ := (r - l) / N
  have hw : 0 < w := div_pos (by linarith) hN0'
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hwN : w * N = r - l := by simp only [w]; field_simp
  have hwδ : (w : ℝ) ≤ δ := by
    have : (w : ℝ) = (r - l) / N := by simp [w]
    rw [this, div_le_iff₀ hN0]
    rw [div_lt_iff₀ hδ] at hN; linarith
  refine ⟨(Finset.range (N + 1)).image fun i : ℕ => l + i * w, ⟨l, Finset.mem_image.2 ⟨0, by simp, by simp⟩⟩, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
    have hi' : (i : ℚ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h0 : (0 : ℚ) ≤ i := Nat.cast_nonneg i
    constructor <;> nlinarith
  · intro x h1 h2
    have h0 : 0 ≤ (x - l) / w := div_nonneg (by linarith) hw'.le
    refine ⟨l + (⌊(x - l) / w⌋₊ : ℕ) * w, Finset.mem_image.2 ⟨_, ?_, rfl⟩, ?_⟩
    · rw [Finset.mem_range, Nat.lt_succ_iff]
      refine Nat.floor_le_of_le ?_
      rw [div_le_iff₀ hw']
      have : (w : ℝ) * N = r - l := by exact_mod_cast hwN
      linarith
    · have a1 := Nat.floor_le h0
      have a2 := Nat.lt_floor_add_one ((x - l) / w)
      rw [le_div_iff₀ hw'] at a1
      rw [div_lt_iff₀ hw'] at a2
      push_cast
      rw [abs_le]; constructor <;> nlinarith

/-! ### Conditioning on the first reading -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- If `Y` is independent of `X` and for each fixed `a` the event `(a, Y) ∈ B` has probability at
most `c`, then so has the event `(X, Y) ∈ B`. -/
theorem fresh_bound [IsProbabilityMeasure μ] {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y μ)
    {B : Set (α × β)} (hB : MeasurableSet B) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a, μ.real {ω | (a, Y ω) ∈ B} ≤ c) : μ.real {ω | (X ω, Y ω) ∈ B} ≤ c := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hX.aemeasurable).2 inferInstance
  have e := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 hind
  have h1 : μ {ω | (X ω, Y ω) ∈ B} = ∫⁻ a, μ {ω | (a, Y ω) ∈ B} ∂(μ.map X) := by
    have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hY.aemeasurable).2 inferInstance
    change μ ((fun ω => (X ω, Y ω)) ⁻¹' B) = _
    rw [← Measure.map_apply (hX.prodMk hY) hB, e, Measure.prod_apply hB]
    refine lintegral_congr fun a => ?_
    rw [Measure.map_apply hY (measurable_prodMk_left hB)]
    rfl
  rw [measureReal_def, h1]
  refine ENNReal.toReal_le_of_le_ofReal hc ?_
  calc ∫⁻ a, μ {ω | (a, Y ω) ∈ B} ∂(μ.map X) ≤ ∫⁻ _, ENNReal.ofReal c ∂(μ.map X) :=
        lintegral_mono fun a => by
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ {ω | (a, Y ω) ∈ B})]
          exact ENNReal.ofReal_le_ofReal (h a)
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

/-! ### The theorem -/

/-- The fraction of the entries at most `j`. -/
noncomputable def frac {k : ℕ} (j : ℤ) (y : Fin k → ℤ) : ℝ := (∑ i, if y i ≤ j then (1 : ℝ) else 0) / k

theorem prob_rnd_le {e : Ω → ℝ} {v : ℝ≥0} (hlaw : HasLaw e (gaussianReal 0 v) μ) (hm : Measurable e)
    {h : ℝ} (hh : 0 < h) (x : ℝ) (j : ℤ) :
    μ.real {ω | rnd h (x + e ω) ≤ j} = cdfG v ((j + 1 / 2) * h - x) := by
  have : {ω | rnd h (x + e ω) ≤ j} = e ⁻¹' Iio ((j + 1 / 2) * h - x) := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, mem_Iio, rnd_le_iff hh]
    constructor <;> intro H <;> linarith
  rw [this, cdfG, ← hlaw.map_eq, measureReal_def, measureReal_def, Measure.map_apply hm measurableSet_Iio]

/-- Rounded Gaussian readings determine `x` to any precision with any confidence, with a number
`k + 1` of readings and an estimator that depend only on `h`, `v`, `ε`, `p`, not on `x`. -/
theorem rounded_budget {h : ℚ} (hh : 0 < h) {v : ℝ≥0} (hv : v ≠ 0) {ε : ℚ} (hε : 0 < ε) {p : ℝ}
    (hp : 0 < p) : ∃ k : ℕ, ∃ est : ℤ → (Fin k → ℤ) → ℚ,
      ∀ (x : ℝ) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (e : Fin (k + 1) → Ω → ℝ), (∀ i, Measurable (e i)) → iIndepFun e μ →
        (∀ i, HasLaw (e i) (gaussianReal 0 v) μ) →
        μ.real {ω | ¬ |(est (rnd h (x + e 0 ω)) (fun i => rnd h (x + e i.succ ω)) : ℝ) - x| < ε / 3} ≤ p := by
  classical
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have hv' : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  -- the radius for the first reading
  obtain ⟨R, hR1, hR2⟩ : ∃ R : ℚ, (h : ℝ) / 2 < R ∧
      2 * Real.exp (-((R : ℝ) - h / 2) ^ 2 / (2 * v)) ≤ p / 2 := by
    have h1 : Filter.Tendsto (fun s : ℝ => 2 * Real.exp (-(s ^ 2 / (2 * v)))) Filter.atTop (nhds (2 * 0)) :=
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((Filter.tendsto_pow_atTop two_ne_zero).atTop_div_const (by positivity))).const_mul 2)
    rw [mul_zero] at h1
    obtain ⟨s, hs⟩ := Filter.eventually_atTop.1 (h1.eventually (gt_mem_nhds (half_pos hp)))
    obtain ⟨R, hR⟩ := exists_rat_gt (max s 1 + h / 2)
    have h2 := le_max_left s 1; have h3 := le_max_right s 1
    refine ⟨R, by linarith, ?_⟩
    have := hs (R - h / 2) (by linarith)
    rw [neg_div]; exact this.le
  have hR0 : (0 : ℝ) < R := by linarith
  have hR0' : 0 < R := by exact_mod_cast hR0
  set m : ℝ := gaussianPDFReal 0 v (R + h / 2) with hmdef
  have hm : 0 < m := gaussianPDFReal_pos 0 v _ hv
  have hM : 0 < 1 / √(v : ℝ) := by positivity
  set d : ℝ := m * ε / 16 with hd
  have hd0 : 0 < d := by positivity
  have hdm : 5 * d / m < ε / 3 := by rw [hd]; field_simp; norm_num
  -- the number of further readings
  obtain ⟨k, hk0, hk⟩ : ∃ k : ℕ, 0 < k ∧ 2 * Real.exp (-2 * k * d ^ 2 / (1 - 0) ^ 2) ≤ p / 2 := by
    obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (Real.log (4 / p) / (2 * d ^ 2)))
    have h1 := (le_max_left _ _).trans_lt hk
    have h2 := (le_max_right _ _).trans_lt hk
    refine ⟨k, by exact_mod_cast h1, ?_⟩
    rw [div_lt_iff₀ (by positivity)] at h2
    have h3 : Real.exp (-2 * k * d ^ 2 / (1 - 0) ^ 2) ≤ Real.exp (-Real.log (4 / p)) :=
      Real.exp_le_exp.2 (by norm_num; linarith)
    rw [Real.exp_neg, Real.exp_log (by positivity)] at h3
    calc _ ≤ 2 * (4 / p)⁻¹ := by linarith
      _ = p / 2 := by field_simp; norm_num
  -- the value `q` for each threshold, and the mesh with computed values
  let q : ℤ → ℝ → ℝ := fun j z => cdfG v ((j + 1 / 2) * h - z)
  have mesh : ∀ j : ℤ, ∃ Z : Finset ℚ, Z.Nonempty ∧ (∀ z ∈ Z, j * h - R ≤ z ∧ z ≤ j * h + R) ∧
      ∀ x : ℝ, ((j * h - R : ℚ) : ℝ) ≤ x → x ≤ (j * h + R : ℚ) → ∃ z ∈ Z, |(z : ℝ) - x| ≤ d / (1 / √(v : ℝ)) :=
    fun j => exists_mesh (by linarith) (by positivity)
  choose Z hZne hZ hZm using mesh
  have comp : ∀ (j : ℤ) (z : ℝ), ∃ c : ℚ, |(c : ℝ) - q j z| ≤ d := fun j z => by
    obtain ⟨c, h1, h2⟩ := exists_rat_btwn (show q j z - d < q j z by linarith)
    exact ⟨c, by rw [abs_le]; constructor <;> linarith⟩
  choose c hc using comp
  have best : ∀ (j : ℤ) (f : ℝ), ∃ z ∈ Z j, ∀ z' ∈ Z j, |(c j z : ℝ) - f| ≤ |(c j z' : ℝ) - f| :=
    fun j f => (Z j).exists_min_image _ (hZne j)
  choose z hzZ hzmin using best
  refine ⟨k, fun j y => z j (frac j y), fun x Ω _ μ _ e hme hind hlaw => ?_⟩
  -- the deterministic conclusion
  have key : ∀ (j : ℤ) (f : ℝ), |x - j * h| ≤ R → |f - q j x| ≤ d → |(z j f : ℝ) - x| < ε / 3 := by
    intro j f h1 h2
    have hx := abs_le.1 h1
    have lev : ∀ a ∈ Icc ((j : ℝ) * h - R) (j * h + R),
        -(R + (h : ℝ) / 2) ≤ (j + 1 / 2) * h - a ∧ (j + 1 / 2) * h - a ≤ R + h / 2 := fun a ha => by
      constructor <;> linarith [ha.1, ha.2]
    have slope : ∀ a ∈ Icc ((j : ℝ) * h - R) (j * h + R), ∀ b ∈ Icc ((j : ℝ) * h - R) (j * h + R),
        m * |a - b| ≤ |q j a - q j b| ∧ |q j a - q j b| ≤ 1 / √(v : ℝ) * |a - b| := by
      intro a ha b hb
      wlog hab : a ≤ b generalizing a b
      · have := this b hb a ha (le_of_not_ge hab)
        rwa [abs_sub_comm b a, abs_sub_comm (q j b)] at this
      have g1 := le_cdfG_sub hv (a := (j + 1 / 2) * h - b) (b := (j + 1 / 2) * h - a)
        (by linarith) (lev b hb).1 (lev a ha).2
      have g2 := cdfG_sub_le hv (a := (j + 1 / 2) * h - b) (b := (j + 1 / 2) * h - a) (by linarith)
      have g3 : (j + 1 / 2) * (h : ℝ) - a - ((j + 1 / 2) * h - b) = b - a := by ring
      rw [g3] at g1 g2
      have g4 : 0 ≤ q j a - q j b := le_trans (mul_nonneg hm.le (by linarith)) g1
      rw [abs_of_nonneg g4, abs_sub_comm, abs_of_nonneg (by linarith)]
      exact ⟨g1, g2⟩
    refine lt_of_le_of_lt (mesh_choice (q := q j) (c := fun t => c j t) (f := f) (x := x)
      (Z := (fun t : ℚ => (t : ℝ)) '' (Z j : Set ℚ)) hm hM (fun a ha b hb => (slope a ha b hb).1)
      (fun a ha b hb => (slope a ha b hb).2) ?_ ⟨by linarith, by linarith⟩ ?_
      (fun t _ => hc j t) h2 ⟨_, hzZ j f, rfl⟩ ?_) hdm
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨t1, t2⟩ := hZ j t ht
      constructor
      · have : ((j * h - R : ℚ) : ℝ) ≤ t := by exact_mod_cast t1
        push_cast at this; exact this
      · have : (t : ℝ) ≤ (j * h + R : ℚ) := by exact_mod_cast t2
        push_cast at this; exact this
    · obtain ⟨t, ht, h3⟩ := hZm j x (by push_cast; linarith) (by push_cast; linarith)
      exact ⟨t, ⟨t, ht, rfl⟩, h3⟩
    · rintro _ ⟨t, ht, rfl⟩; exact hzmin j f t ht
  -- the two failure events
  let X : Ω → ℤ := fun ω => rnd h (x + e 0 ω)
  let Y : Ω → Fin k → ℤ := fun ω i => rnd h (x + e i.succ ω)
  have hmr : ∀ i, Measurable fun ω => rnd h (x + e i ω) := fun i =>
    (measurable_rnd h).comp ((hme i).const_add x)
  have hXm : Measurable X := hmr 0
  have hYm : Measurable Y := measurable_pi_iff.2 fun i => hmr i.succ
  have hrind : iIndepFun (fun i ω => rnd h (x + e i ω)) μ :=
    hind.comp (fun _ t => rnd h (x + t)) fun _ => (measurable_rnd h).comp (measurable_id.const_add x)
  have hXY : IndepFun X Y μ := by
    have h1 := hrind.indepFun_finset {0} (Finset.univ.image Fin.succ) (by
      rw [Finset.disjoint_left]
      intro a ha hb
      obtain ⟨b, _, hb⟩ := Finset.mem_image.1 hb
      exact Fin.succ_ne_zero b (hb.trans (Finset.mem_singleton.1 ha))) hmr
    let S : Finset (Fin (k + 1)) := Finset.univ.image Fin.succ
    have hS : ∀ i : Fin k, i.succ ∈ S := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
    exact h1.comp (φ := fun g : ({0} : Finset (Fin (k + 1))) → ℤ => g ⟨0, Finset.mem_singleton_self 0⟩)
      (ψ := fun g : S → ℤ => fun i : Fin k => g ⟨i.succ, hS i⟩)
      (measurable_pi_apply _) (measurable_pi_iff.2 fun i => measurable_pi_apply _)
  let B : Set (ℤ × (Fin k → ℤ)) := {t | d ≤ |frac t.1 t.2 - q t.1 x|}
  have hBm : MeasurableSet B := B.to_countable.measurableSet
  have b1 : μ.real {ω | (X ω, Y ω) ∈ B} ≤ p / 2 := by
    refine fresh_bound hXm hYm hXY hBm (by linarith) fun j => ?_
    have hH := hoeffding_average (μ := μ) (X := fun i ω => if Y ω i ≤ j then (1 : ℝ) else 0)
      (a := 0) (b := 1) (t := d) (m := q j x) one_pos hk0
      (fun i => (measurable_of_countable fun t : ℤ => if t ≤ j then (1 : ℝ) else 0).comp (hmr i.succ))
      ((hrind.precomp (Fin.succ_injective k)).comp (fun _ t => if t ≤ j then (1 : ℝ) else 0)
        fun _ => measurable_of_countable _)
      (fun i ω => by split_ifs <;> simp) hd0.le (fun i => ?_)
    · exact hH.trans hk
    · have h1 : (fun ω => if Y ω i ≤ j then (1 : ℝ) else 0) =
          {ω | rnd h (x + e i.succ ω) ≤ j}.indicator 1 := by
        ext ω; simp [Y, indicator_apply]
      have h2 : MeasurableSet {ω | rnd h (x + e i.succ ω) ≤ j} := hmr i.succ (measurableSet_Iic (a := j))
      rw [h1, integral_indicator_one h2]
      exact prob_rnd_le (hlaw _) (hme _) hh' x j
  have b2 : μ.real {ω | (R : ℝ) - h / 2 ≤ |e 0 ω|} ≤ p / 2 := by
    have := gaussian_sum_tail (μ := μ) (k := 1) one_pos (e := fun _ => e 0) hv
      (iIndepFun.of_subsingleton) (fun _ => hlaw 0) (s := R - h / 2) (by linarith)
    simp only [Finset.univ_unique, Finset.sum_singleton, Nat.cast_one, one_mul] at this
    refine this.trans (le_trans (le_of_eq ?_) hR2)
    congr 2; ring
  have hincl : {ω | ¬ |(z (X ω) (frac (X ω) (Y ω)) : ℝ) - x| < ε / 3} ⊆
      {ω | (R : ℝ) - h / 2 ≤ |e 0 ω|} ∪ {ω | (X ω, Y ω) ∈ B} := by
    intro ω hω
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_le, B] at hcon
    refine hω (key _ _ ?_ hcon.2.le)
    have h1 := rnd_near hh' (x + e 0 ω)
    have h2 := hcon.1
    change |x - (rnd h (x + e 0 ω) : ℝ) * h| ≤ R
    rw [abs_le] at h1 ⊢
    rw [abs_lt] at h2
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  calc _ ≤ _ := measureReal_mono hincl
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith

/-- The displayed claim: rounded Gaussian readings give a confident generator of resolution zero.
`e 0, e 1, …` is an infinite supply of independent errors; at failure rate `p` and width `ε` the
generator uses finitely many readings, a number that does not depend on `x`, and it always respects
the width. -/
theorem rounded_generator {h : ℚ} (hh : 0 < h) {v : ℝ≥0} (hv : v ≠ 0) :
    ∃ (N : ℝ → ℚ → ℕ) (est : ℝ → ℚ → (ℕ → ℤ) → RI),
      (∀ p ε r r', (∀ i < N p ε, r i = r' i) → est p ε r = est p ε r') ∧
      ∀ (x : ℝ) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (e : ℕ → Ω → ℝ), (∀ i, Measurable (e i)) → iIndepFun e μ →
        (∀ i, HasLaw (e i) (gaussianReal 0 v) μ) →
        IsConfidentGen μ (fun p ε ω => est p ε fun i => rnd h (x + e i ω)) x := by
  classical
  have H : ∀ (p : ℝ) (ε : ℚ), ∃ k : ℕ, ∃ est : ℤ → (Fin k → ℤ) → ℚ, 0 < ε → 0 < p →
      ∀ (x : ℝ) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (e : Fin (k + 1) → Ω → ℝ), (∀ i, Measurable (e i)) → iIndepFun e μ →
        (∀ i, HasLaw (e i) (gaussianReal 0 v) μ) →
        μ.real {ω | ¬ |(est (rnd h (x + e 0 ω)) (fun i => rnd h (x + e i.succ ω)) : ℝ) - x| < ε / 3} ≤ p := by
    intro p ε
    by_cases hc : 0 < ε ∧ 0 < p
    · obtain ⟨k, est, h1⟩ := rounded_budget hh hv hc.1 hc.2
      exact ⟨k, est, fun _ _ => h1⟩
    · exact ⟨0, fun _ _ => 0, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
  choose k est hest using H
  let c : ℝ → ℚ → (ℕ → ℤ) → ℚ := fun p ε r => est p ε (r 0) fun i => r (i + 1)
  refine ⟨fun p ε => k p ε + 1, fun p ε r => ⟨c p ε r - |ε| / 3, c p ε r + |ε| / 3, by
    linarith [abs_nonneg ε]⟩, ?_, ?_⟩
  · intro p ε r r' hr
    have : c p ε r = c p ε r' := by
      simp only [c]
      rw [hr 0 (Nat.succ_pos _)]
      congr 1
      ext i
      exact hr _ (Nat.succ_lt_succ i.2)
    simp only [this]
  · intro x Ω _ μ _ e hm hind hlaw p hp _
    constructor
    · intro ε hε _ ω
      simp only [RI.len, abs_of_pos hε]; linarith
    · intro ε hε _
      refine le_trans (measureReal_mono ?_) (hest p ε hε hp x μ (fun i => e i) (fun i => hm i)
        (hind.precomp Fin.val_injective) fun i => hlaw i)
      intro ω hω hlt
      apply hω
      simp only [Fin.val_zero, Fin.val_succ] at hlt
      rw [abs_lt] at hlt
      simp only [RI.Has, abs_of_pos hε, c]
      push_cast
      constructor <;> linarith [hlt.1, hlt.2]

end ProbOracles
