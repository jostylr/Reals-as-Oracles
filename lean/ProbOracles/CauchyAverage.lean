import ProbOracles.Noise
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# The average of Cauchy errors (Section 8.3 of `probabilistic_oracles.tex`)

The average of `k` independent Cauchy errors of scale `c` has the same distribution as one of
them.  The proof computes the characteristic function `exp (-c |t|)` by Fourier inversion.
-/

namespace ProbOracles

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal FourierTransform

/-- The function whose Fourier transform is the Cauchy density. -/
noncomputable def twoSided (c : ℝ) (t : ℝ) : ℂ := Complex.exp (-(2 * π * c * |t| : ℝ))

theorem twoSided_split {c : ℝ} (hc : 0 < c) (w : ℝ) :
    Integrable (fun t : ℝ => Complex.exp (↑(-2 * π * t * w) * Complex.I) • twoSided c t) ∧
      ∫ t : ℝ, Complex.exp (↑(-2 * π * t * w) * Complex.I) • twoSided c t =
        (π⁻¹ * c * (w ^ 2 + c ^ 2)⁻¹ : ℝ) := by
  have hπ := Real.pi_pos
  let a : ℂ := ⟨2 * π * c, -(2 * π * w)⟩
  let b : ℂ := ⟨-(2 * π * c), -(2 * π * w)⟩
  have ha : 0 < a.re := by change 0 < 2 * π * c; positivity
  have hb : b.re < 0 := by change -(2 * π * c) < 0; have : 0 < 2 * π * c := by positivity
                           linarith
  have h1 : EqOn (fun t : ℝ => Complex.exp (↑(-2 * π * t * w) * Complex.I) • twoSided c t)
      (fun t => Complex.exp (a * t)) (Iic 0) := fun t ht => by
    simp only [twoSided, smul_eq_mul, ← Complex.exp_add, abs_of_nonpos (show t ≤ 0 from ht)]
    congr 1
    apply Complex.ext <;> simp [a]; ring
  have h2 : EqOn (fun t : ℝ => Complex.exp (↑(-2 * π * t * w) * Complex.I) • twoSided c t)
      (fun t => Complex.exp (b * t)) (Ioi 0) := fun t ht => by
    simp only [twoSided, smul_eq_mul, ← Complex.exp_add, abs_of_pos (show 0 < t from ht)]
    congr 1
    apply Complex.ext <;> simp [b]; ring
  have i1 := (integrableOn_exp_mul_complex_Iic ha 0).congr_fun h1.symm measurableSet_Iic
  have i2 := (integrableOn_exp_mul_complex_Ioi hb 0).congr_fun h2.symm measurableSet_Ioi
  refine ⟨?_, ?_⟩
  · rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]; exact i1.union i2
  · rw [← intervalIntegral.integral_Iic_add_Ioi i1 i2, setIntegral_congr_fun measurableSet_Iic h1,
      setIntegral_congr_fun measurableSet_Ioi h2, integral_exp_mul_complex_Iic ha,
      integral_exp_mul_complex_Ioi hb]
    have hw : (0 : ℝ) < w ^ 2 + c ^ 2 := by positivity
    have ha0 : a ≠ 0 := fun h => by rw [h] at ha; exact lt_irrefl _ ha
    have hb0 : b ≠ 0 := fun h => by rw [h] at hb; exact lt_irrefl _ hb
    have hab : a * b = ((-(4 * π ^ 2 * (w ^ 2 + c ^ 2)) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [a, b, -Complex.ofReal_neg, -Complex.ofReal_mul] <;> ring
    have hba : b - a = ((-(4 * π * c) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [a, b, -Complex.ofReal_neg, -Complex.ofReal_mul]; ring
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [div_add_div _ _ ha0 hb0, hab, show 1 * b + a * -1 = b - a by ring, hba, ← Complex.ofReal_div]
    congr 1
    field_simp

/-- The Fourier transform of `exp (-2πc |t|)` is the Cauchy density of scale `c`. -/
theorem fourier_twoSided {c : ℝ≥0} (hc : c ≠ 0) :
    𝓕 (twoSided c) = fun w => (cauchyPDFReal 0 c w : ℂ) := by
  funext w
  have hc' : (0 : ℝ) < c := by exact_mod_cast pos_iff_ne_zero.2 hc
  rw [Real.fourier_real_eq_integral_exp_smul, (twoSided_split hc' w).2, cauchyPDFReal_def, sub_zero]

/-- The characteristic function of the Cauchy distribution of scale `c`. -/
theorem charFun_cauchy {c : ℝ≥0} (hc : c ≠ 0) (t : ℝ) :
    charFun (cauchyMeasure 0 c) t = Complex.exp (-(c * |t| : ℝ)) := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast pos_iff_ne_zero.2 hc
  have hπ := Real.pi_pos
  have hcont : Continuous (twoSided c) := by unfold twoSided; fun_prop
  have hint : Integrable (twoSided c) := by simpa using (twoSided_split hc' 0).1
  have hint' : Integrable (𝓕 (twoSided c)) := by
    rw [fourier_twoSided hc]; exact (integrable_cauchyPDFReal 0).ofReal
  have h := congrFun (hcont.fourierInv_fourier_eq hint hint') (t / (2 * π))
  rw [fourier_twoSided hc, Real.fourierInv_eq'] at h
  have e : twoSided c (t / (2 * π)) = Complex.exp (-(c * |t| : ℝ)) := by
    rw [twoSided, abs_div, abs_of_pos (show 0 < 2 * π by positivity)]
    congr 3; field_simp
  rw [← e, ← h, charFun_apply_real, cauchyMeasure_of_scale_ne_zero 0 hc,
    integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF 0 c)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [cauchyPDF_def, ENNReal.toReal_ofReal (cauchyPDF_pos 0 hc x).le, Complex.real_smul,
    smul_eq_mul]
  rw [mul_comm]
  congr 3
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  field_simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The average of `k` independent Cauchy errors of scale `c` is a Cauchy error of scale `c`. -/
theorem cauchy_average [IsProbabilityMeasure μ] {k : ℕ} (hk : 0 < k) {c : ℝ≥0} (hc : c ≠ 0)
    {e : Fin k → Ω → ℝ} (hlaw : ∀ j, HasLaw (e j) (cauchyMeasure 0 c) μ) (hind : iIndepFun e μ) :
    HasLaw (fun ω => (∑ j, e j ω) / k) (cauchyMeasure 0 c) μ := by
  have hm : AEMeasurable (fun ω => ∑ j, e j ω) μ :=
    Finset.aemeasurable_fun_sum _ fun j _ => (hlaw j).aemeasurable
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨hm.div_const _, ?_⟩
  have := (Measure.isProbabilityMeasure_map_iff (hm.div_const (k : ℝ))).2 ‹_›
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have e1 : (fun ω => (∑ j, e j ω) / k) = fun ω => (k : ℝ)⁻¹ * ∑ j, e j ω := by
    funext ω; rw [div_eq_inv_mul]
  have e2 : μ.map (fun ω => (k : ℝ)⁻¹ * ∑ j, e j ω) =
      (μ.map fun ω => ∑ j, e j ω).map fun y => (k : ℝ)⁻¹ * y :=
    (AEMeasurable.map_map_of_aemeasurable (by fun_prop) hm).symm
  rw [e1, e2, charFun_map_mul,
    hind.charFun_map_fun_sum_eq_prod (fun j => (hlaw j).aemeasurable), Finset.prod_apply]
  simp only [(hlaw _).map_eq, charFun_cauchy hc, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← Complex.exp_natCast_mul]
  congr 1
  rw [abs_mul, abs_of_pos (inv_pos.2 hk')]
  push_cast
  have : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

/-- Averaging `k` readings gives no more than one reading: an interval of fixed half-width `s`
about the average is right with the same probability as one about a single reading. -/
theorem cauchy_average_reading [IsProbabilityMeasure μ] {k : ℕ} (hk : 0 < k) {c : ℝ≥0} (hc : c ≠ 0)
    {e : Fin k → Ω → ℝ} (hlaw : ∀ j, HasLaw (e j) (cauchyMeasure 0 c) μ) (hind : iIndepFun e μ)
    (x : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    μ.real {ω | |(∑ j, (x + e j ω)) / k - x| ≤ s} = 2 / π * arctan (s / c) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have h := cauchy_average hk hc hlaw hind
  rw [← cauchy_Icc hc hs, ← h.map_eq, map_measureReal_apply_of_aemeasurable h.aemeasurable
    measurableSet_Icc]
  congr 1
  ext ω
  simp only [mem_ofPred_eq, mem_preimage, mem_Icc, ← abs_le, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_div,
    mul_div_cancel_left₀ _ hk', add_sub_cancel_left]

end ProbOracles
