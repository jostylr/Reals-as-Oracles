import ProbOracles.Hoeffding

/-!
# Measurement with Gaussian and with Cauchy noise
(Sections 8.2 and 8.3 of `probabilistic-oracles.tex`)
-/

namespace ProbOracles

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-! ### Gaussian noise -/

/-- A centered Gaussian variable of variance `v` is sub-Gaussian with constant `v`. -/
theorem hasSubgaussianMGF_of_gaussian [IsProbabilityMeasure μ] {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) μ) : HasSubgaussianMGF X v μ where
  integrable_exp_mul t := by
    have h := integrable_exp_mul_gaussianReal (μ := 0) (v := v) t
    rw [← hX.map_eq] at h
    exact (integrable_map_measure (by fun_prop) hX.aemeasurable).1 h
  mgf_le t := by rw [mgf_gaussianReal hX t]; simp

/-- The sum of `k` independent centered Gaussian errors of variance `v` exceeds `k s` in absolute
value with probability at most `2 exp(-k s² / (2 v))`. -/
theorem gaussian_sum_tail [IsProbabilityMeasure μ] {k : ℕ} (hk : 0 < k) {e : Fin k → Ω → ℝ}
    {v : ℝ≥0} (hv : v ≠ 0) (hind : iIndepFun e μ) (hlaw : ∀ j, HasLaw (e j) (gaussianReal 0 v) μ)
    {s : ℝ} (hs : 0 ≤ s) :
    μ.real {ω | k * s ≤ |∑ j, e j ω|} ≤ 2 * Real.exp (-k * s ^ 2 / (2 * v)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have hsub : ∀ j ∈ (Finset.univ : Finset (Fin k)), HasSubgaussianMGF (e j) v μ := fun j _ =>
    hasSubgaussianMGF_of_gaussian (hlaw j)
  have hsubn : ∀ j ∈ (Finset.univ : Finset (Fin k)), HasSubgaussianMGF (fun ω => -e j ω) v μ :=
    fun j _ => (hasSubgaussianMGF_of_gaussian (hlaw j)).neg
  have hindn : iIndepFun (fun j ω => -e j ω) μ := hind.comp (fun _ t => -t) fun _ => measurable_neg
  have hU := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind hsub (mul_nonneg hk'.le hs)
  have hLo := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindn hsubn (mul_nonneg hk'.le hs)
  have hexp : -(k * s) ^ 2 / (2 * ∑ _j : Fin k, (v : ℝ)) = -k * s ^ 2 / (2 * v) := by
    simp; field_simp
  push_cast at hU hLo
  rw [hexp] at hU hLo
  have hincl : {ω | k * s ≤ |∑ j, e j ω|} ⊆
      {ω | k * s ≤ ∑ j, e j ω} ∪ {ω | k * s ≤ ∑ j, -e j ω} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union, Finset.sum_neg_distrib] at hω ⊢
    exact le_abs.1 hω
  calc _ ≤ _ := measureReal_mono hincl
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith

/-- Section 8.2.  Readings `r j` are `x + e j` rounded to within `h/2`, with independent centered
Gaussian errors of variance `v = σ²`.  The average of `k` readings is within `s + h/2` of `x`,
except with probability at most `2 exp(-k s² / (2 σ²))`. -/
theorem gaussian_readings [IsProbabilityMeasure μ] {k : ℕ} (hk : 0 < k) {e r : Fin k → Ω → ℝ}
    {v : ℝ≥0} (hv : v ≠ 0) (hind : iIndepFun e μ) (hlaw : ∀ j, HasLaw (e j) (gaussianReal 0 v) μ)
    {x h s : ℝ} (hs : 0 ≤ s) (hround : ∀ j ω, |r j ω - (x + e j ω)| ≤ h / 2) :
    μ.real {ω | ¬ |(∑ j, r j ω) / k - x| < s + h / 2} ≤ 2 * Real.exp (-k * s ^ 2 / (2 * v)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine le_trans (measureReal_mono ?_) (gaussian_sum_tail hk hv hind hlaw hs)
  intro ω hω
  simp only [mem_ofPred_eq, not_lt] at hω ⊢
  by_contra hcon
  push Not at hcon
  apply absurd hω
  push Not
  have hdecomp : (∑ j, r j ω) / k - x = (∑ j, (r j ω - (x + e j ω))) / k + (∑ j, e j ω) / k := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  have h1 : |(∑ j, (r j ω - (x + e j ω))) / k| ≤ h / 2 := by
    rw [abs_div, abs_of_pos hk', div_le_iff₀ hk']
    calc |∑ j, (r j ω - (x + e j ω))| ≤ ∑ j, |r j ω - (x + e j ω)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin k, h / 2 := Finset.sum_le_sum fun j _ => hround j ω
      _ = h / 2 * k := by simp; ring
  have h2 : |(∑ j, e j ω) / k| < s := by
    rw [abs_div, abs_of_pos hk', div_lt_iff₀ hk']; linarith
  rw [hdecomp]
  exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)

/-! ### Cauchy noise: counting readings and the median -/

/-- If each of `k` independent readings lies in `A` with probability at most `a ≤ 1/2`, then at
least half of them lie in `A` with probability at most `exp(-2 k (1/2 - a)²)`. -/
theorem count_tail [IsProbabilityMeasure μ] {k : ℕ} (hk : 0 < k) {r : Fin k → Ω → ℝ}
    (hr : ∀ j, Measurable (r j)) (hind : iIndepFun r μ) {A : Set ℝ} [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    {a : ℝ} (ha : a ≤ 1 / 2) (hprob : ∀ j, μ.real (r j ⁻¹' A) ≤ a) :
    μ.real {ω | k ≤ 2 * (Finset.univ.filter fun j => r j ω ∈ A).card} ≤
      Real.exp (-2 * k * (1 / 2 - a) ^ 2) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let ind : ℝ → ℝ := A.indicator fun _ => 1
  have hindm : Measurable ind := measurable_const.indicator hA
  have hH := hoeffding_upper (μ := μ) (X := fun j ω => ind (r j ω)) (a := 0) (b := 1)
    (s := k * (1 / 2 - a)) one_pos hk (fun j => hindm.comp (hr j))
    (hind.comp (fun _ => ind) fun _ => hindm)
    (fun j ω => by by_cases h : r j ω ∈ A <;> simp [ind, h]) (mul_nonneg hk'.le (by linarith))
  have hmean : ∀ j, ∫ ω, ind (r j ω) ∂μ = μ.real (r j ⁻¹' A) := fun j => by
    have : (fun ω => ind (r j ω)) = (r j ⁻¹' A).indicator 1 := by
      ext ω; by_cases h : r j ω ∈ A <;> simp [ind, h]
    rw [this, integral_indicator_one (hr j hA)]
  have hexp : -2 * (k * (1 / 2 - a)) ^ 2 / (k * (1 - 0) ^ 2) = -2 * k * (1 / 2 - a) ^ 2 := by
    field_simp; ring
  rw [hexp] at hH
  refine le_trans (measureReal_mono ?_) hH
  intro ω hω
  simp only [mem_ofPred_eq] at hω ⊢
  have hsum : ∑ j, ind (r j ω) = ((Finset.univ.filter fun j => r j ω ∈ A).card : ℝ) := by
    have h1 : ∀ j, ind (r j ω) = if r j ω ∈ A then 1 else 0 := fun j => by
      by_cases h : r j ω ∈ A <;> simp [ind, h]
    simp_rw [h1]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hmeans : ∑ j, ∫ ω', ind (r j ω') ∂μ ≤ k * a := by
    calc ∑ j, ∫ ω', ind (r j ω') ∂μ ≤ ∑ _j : Fin k, a :=
          Finset.sum_le_sum fun j _ => by rw [hmean]; exact hprob j
      _ = k * a := by simp
  rw [Finset.sum_sub_distrib, hsum]
  have : (k : ℝ) ≤ 2 * ((Finset.univ.filter fun j => r j ω ∈ A).card : ℝ) := by exact_mod_cast hω
  linarith

/-- Section 8.3, the median.  Let `M` be a median of `k` independent readings: at least half
are `≥ M` and at least half are `≤ M`.  If each reading lies above `x + s` with probability at
most `(1 - q)/2`, and below `x - s` likewise, then `M` is within `s` of `x` except with
probability at most `2 exp(-k q² / 2)`. -/
theorem median_bound [IsProbabilityMeasure μ] {k : ℕ} (hk : 0 < k) {r : Fin k → Ω → ℝ}
    (hr : ∀ j, Measurable (r j)) (hind : iIndepFun r μ) {M : Ω → ℝ} {x s q : ℝ} (hq : 0 ≤ q)
    (hup : ∀ j, μ.real (r j ⁻¹' Ioi (x + s)) ≤ (1 - q) / 2)
    (hlo : ∀ j, μ.real (r j ⁻¹' Iio (x - s)) ≤ (1 - q) / 2)
    (hmedU : ∀ ω, k ≤ 2 * (Finset.univ.filter fun j => M ω ≤ r j ω).card)
    (hmedL : ∀ ω, k ≤ 2 * (Finset.univ.filter fun j => r j ω ≤ M ω).card) :
    μ.real {ω | ¬ |M ω - x| ≤ s} ≤ 2 * Real.exp (-k * q ^ 2 / 2) := by
  classical
  have hU := count_tail hk hr hind (measurableSet_Ioi (a := x + s)) (by linarith) hup
  have hL := count_tail hk hr hind (measurableSet_Iio (a := x - s)) (by linarith) hlo
  have hexp : -2 * (k : ℝ) * (1 / 2 - (1 - q) / 2) ^ 2 = -k * q ^ 2 / 2 := by ring
  rw [hexp] at hU hL
  have hincl : {ω | ¬ |M ω - x| ≤ s} ⊆
      {ω | k ≤ 2 * (Finset.univ.filter fun j => r j ω ∈ Ioi (x + s)).card} ∪
      {ω | k ≤ 2 * (Finset.univ.filter fun j => r j ω ∈ Iio (x - s)).card} := by
    intro ω hω
    simp only [mem_ofPred_eq, not_le, mem_union] at hω ⊢
    rcases lt_abs.1 hω with h | h
    · left
      refine (hmedU ω).trans (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_))
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_Ioi] at hj ⊢
      linarith
    · right
      refine (hmedL ω).trans (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_))
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_Iio] at hj ⊢
      linarith
  calc _ ≤ _ := measureReal_mono hincl
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith

/-! ### The Cauchy distribution -/

open Real in
/-- The probability of a measurable set under the Cauchy distribution is the integral of the
density. -/
theorem cauchy_real_eq {γ : ℝ≥0} (hγ : γ ≠ 0) {S : Set ℝ} (hS : MeasurableSet S) :
    (cauchyMeasure 0 γ).real S = ∫ x in S, cauchyPDFReal 0 γ x := by
  rw [measureReal_def, cauchyMeasure_of_scale_ne_zero 0 hγ, withDensity_apply _ hS]
  simp only [cauchyPDF_def]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_cauchyPDFReal 0).integrableOn
    (ae_of_all _ fun x => (cauchyPDF_pos 0 hγ x).le),
    ENNReal.toReal_ofReal (integral_nonneg fun x => (cauchyPDF_pos 0 hγ x).le)]

/-- An antiderivative of the Cauchy density. -/
theorem cauchy_hasDerivAt {γ : ℝ≥0} (hγ : γ ≠ 0) (x : ℝ) :
    HasDerivAt (fun x => Real.pi⁻¹ * Real.arctan (x / γ)) (cauchyPDFReal 0 γ x) x := by
  have hγ' : (γ : ℝ) ≠ 0 := by exact_mod_cast hγ
  have h := (((hasDerivAt_id x).div_const (γ : ℝ)).arctan).const_mul Real.pi⁻¹
  simp only [id] at h
  refine h.congr_deriv ?_
  rw [cauchyPDFReal_def']
  simp only [sub_zero, NNReal.coe_inv]
  field_simp

/-- `P(e > s) = 1/2 - arctan(s/c)/π` for a Cauchy error of scale `c`. -/
theorem cauchy_Ioi {γ : ℝ≥0} (hγ : γ ≠ 0) (s : ℝ) :
    (cauchyMeasure 0 γ).real (Ioi s) = 1 / 2 - Real.arctan (s / γ) / Real.pi := by
  have hγ' : (0 : ℝ) < γ := by exact_mod_cast pos_iff_ne_zero.2 hγ
  rw [cauchy_real_eq hγ measurableSet_Ioi]
  have hlim : Filter.Tendsto (fun x : ℝ => Real.pi⁻¹ * Real.arctan (x / γ)) Filter.atTop
      (nhds (Real.pi⁻¹ * (Real.pi / 2))) :=
    ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (Filter.tendsto_id.atTop_div_const hγ')).const_mul _
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => cauchy_hasDerivAt hγ x)
    (integrable_cauchyPDFReal 0).integrableOn hlim]
  have := Real.pi_pos
  field_simp

/-- `P(e ≤ -s) = 1/2 - arctan(s/c)/π`. -/
theorem cauchy_Iic_neg {γ : ℝ≥0} (hγ : γ ≠ 0) (s : ℝ) :
    (cauchyMeasure 0 γ).real (Iic (-s)) = 1 / 2 - Real.arctan (s / γ) / Real.pi := by
  have hγ' : (0 : ℝ) < γ := by exact_mod_cast pos_iff_ne_zero.2 hγ
  rw [cauchy_real_eq hγ measurableSet_Iic]
  have hlim : Filter.Tendsto (fun x : ℝ => Real.pi⁻¹ * Real.arctan (x / γ)) Filter.atBot
      (nhds (Real.pi⁻¹ * (-(Real.pi / 2)))) :=
    ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
      (Filter.tendsto_id.atBot_div_const hγ')).const_mul _
  rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ => cauchy_hasDerivAt hγ x)
    (integrable_cauchyPDFReal 0).integrableOn hlim, neg_div, Real.arctan_neg]
  have := Real.pi_pos
  field_simp
  ring

/-- `P(|e| ≤ s) = (2/π) arctan(s/c)`, the formula of Section 8.3. -/
theorem cauchy_Icc {γ : ℝ≥0} (hγ : γ ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    (cauchyMeasure 0 γ).real (Icc (-s) s) = 2 / Real.pi * Real.arctan (s / γ) := by
  have hac : cauchyMeasure 0 γ ≪ volume := by
    rw [cauchyMeasure_of_scale_ne_zero 0 hγ]; exact withDensity_absolutelyContinuous _ _
  have hcompl : (Icc (-s) s)ᶜ ⊆ Iic (-s) ∪ Ioi s := fun x hx => by
    simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hx
    rcases hx with h | h
    · exact Or.inl h.le
    · exact Or.inr h
  have hsub : Iic (-s) ∪ Ioi s ⊆ (Icc (-s) s)ᶜ ∪ {-s} := fun x hx => by
    rcases hx with h | h
    · rcases (mem_Iic.1 h).eq_or_lt with h' | h'
      · exact Or.inr h'
      · exact Or.inl fun hc => absurd hc.1 (not_le.2 h')
    · exact Or.inl fun hc => absurd hc.2 (not_le.2 h)
  have hpt : (cauchyMeasure 0 γ).real {-s} = 0 := by
    rw [measureReal_def, hac (Real.volume_singleton)]; rfl
  have hdisj : Disjoint (Iic (-s)) (Ioi s) :=
    Set.disjoint_left.2 fun x h1 h2 => by
      have := mem_Iic.1 h1; have := mem_Ioi.1 h2; linarith
  have hU : (cauchyMeasure 0 γ).real (Iic (-s) ∪ Ioi s) =
      2 * (1 / 2 - Real.arctan (s / γ) / Real.pi) := by
    rw [measureReal_union hdisj measurableSet_Ioi, cauchy_Iic_neg hγ, cauchy_Ioi hγ]; ring
  have h1 : (cauchyMeasure 0 γ).real (Icc (-s) s)ᶜ ≤ (cauchyMeasure 0 γ).real (Iic (-s) ∪ Ioi s) :=
    measureReal_mono hcompl
  have h2 : (cauchyMeasure 0 γ).real (Iic (-s) ∪ Ioi s) ≤
      (cauchyMeasure 0 γ).real (Icc (-s) s)ᶜ + (cauchyMeasure 0 γ).real {-s} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have h3 := probReal_compl_eq_one_sub (μ := cauchyMeasure 0 γ) (measurableSet_Icc (a := -s) (b := s))
  have hpi := Real.pi_pos
  have : (cauchyMeasure 0 γ).real (Icc (-s) s) = 2 * (Real.arctan (s / γ) / Real.pi) := by linarith
  rw [this]; field_simp

/-- Section 8.3 for Cauchy errors.  Readings are `x + e j` with independent Cauchy errors of
scale `c`, and `M` is a median of the `k` readings.  With `q = (2/π) arctan(s/c)`, the median is
within `s` of `x` except with probability at most `2 exp(-k q² / 2)`. -/
theorem cauchy_median [IsProbabilityMeasure μ] {k : ℕ} (hk : 0 < k) {e : Fin k → Ω → ℝ}
    (he : ∀ j, Measurable (e j)) (hind : iIndepFun e μ) {γ : ℝ≥0} (hγ : γ ≠ 0)
    (hlaw : ∀ j, HasLaw (e j) (cauchyMeasure 0 γ) μ) {M : Ω → ℝ} {x s : ℝ} (hs : 0 ≤ s)
    (hmedU : ∀ ω, k ≤ 2 * (Finset.univ.filter fun j => M ω ≤ x + e j ω).card)
    (hmedL : ∀ ω, k ≤ 2 * (Finset.univ.filter fun j => x + e j ω ≤ M ω).card) :
    μ.real {ω | ¬ |M ω - x| ≤ s} ≤
      2 * Real.exp (-k * (2 / Real.pi * Real.arctan (s / γ)) ^ 2 / 2) := by
  have hγ' : (0 : ℝ) < γ := by exact_mod_cast pos_iff_ne_zero.2 hγ
  have hq : 0 ≤ 2 / Real.pi * Real.arctan (s / γ) :=
    mul_nonneg (by positivity) (Real.arctan_nonneg.2 (by positivity))
  have hval : 1 / 2 - Real.arctan (s / γ) / Real.pi = (1 - 2 / Real.pi * Real.arctan (s / γ)) / 2 := by
    have := Real.pi_pos; field_simp
  refine median_bound hk (r := fun j ω => x + e j ω) (fun j => measurable_const.add (he j))
    (hind.comp (fun _ t => x + t) fun _ => measurable_const.add measurable_id) hq ?_ ?_ hmedU hmedL
  · intro j
    have : (fun ω => x + e j ω) ⁻¹' Ioi (x + s) = e j ⁻¹' Ioi s := by ext ω; simp
    rw [this, ← map_measureReal_apply (he j) measurableSet_Ioi, (hlaw j).map_eq, cauchy_Ioi hγ, hval]
  · intro j
    have hsub : (fun ω => x + e j ω) ⁻¹' Iio (x - s) ⊆ e j ⁻¹' Iic (-s) := fun ω hω => by
      simp only [mem_preimage, mem_Iio, mem_Iic] at hω ⊢; linarith
    refine (measureReal_mono hsub).trans ?_
    rw [← map_measureReal_apply (he j) measurableSet_Iic, (hlaw j).map_eq, cauchy_Iic_neg hγ, hval]

end ProbOracles
