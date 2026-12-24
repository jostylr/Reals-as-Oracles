import ProbOracles.More
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The Kalman update as a posterior (Section 9.3 of `probabilistic-oracles.tex`)

The state has law `N(m, P)`, it moves by an independent `N(0, q)` step, and is read with an
independent `N(0, ρ)` error.  Given the reading `r`, the state has law
`N(kalmanMean m S ρ r, kalman q ρ P)` with `S = P + q`.
-/

namespace ProbOracles

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- The mean of the state given the reading `r`, for predicted mean `m` and variance `S`. -/
noncomputable def kalmanMean (m : ℝ) (S ρ : ℝ≥0) (r : ℝ) : ℝ := (ρ * m + S * r) / (S + ρ)

/-- The variance of the state given a reading. -/
noncomputable def kalmanVar (S ρ : ℝ≥0) : ℝ≥0 := S * ρ / (S + ρ)

theorem kalmanVar_eq (P q ρ : ℝ≥0) : (kalmanVar (P + q) ρ : ℝ) = kalman q ρ P := by
  simp [kalmanVar, kalman]

/-- The two ways to write the joint density of the state and the reading. -/
theorem pdf_mul {S ρ : ℝ≥0} (hS : S ≠ 0) (hρ : ρ ≠ 0) (m x r : ℝ) :
    gaussianPDFReal m S x * gaussianPDFReal x ρ r =
      gaussianPDFReal m (S + ρ) r * gaussianPDFReal (kalmanMean m S ρ r) (kalmanVar S ρ) x := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast pos_iff_ne_zero.2 hS
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast pos_iff_ne_zero.2 hρ
  have hπ := Real.pi_pos
  simp only [gaussianPDFReal, kalmanMean, kalmanVar]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (√(2 * Real.pi * ((S + ρ : ℝ≥0) : ℝ)))⁻¹, ← Real.exp_add,
    ← Real.exp_add, ← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_mul (by positivity)]
  push_cast
  congr 1
  · congr 2; field_simp
  · congr 1; field_simp; ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The prediction step adds the variance of the drift. -/
theorem kalman_predict {X V : Ω → ℝ} {m : ℝ} {P q : ℝ≥0} (hX : HasLaw X (gaussianReal m P) μ)
    (hV : HasLaw V (gaussianReal 0 q) μ) (hind : IndepFun X V μ) :
    HasLaw (X + V) (gaussianReal m (P + q)) μ := by
  have h := gaussianReal_add_gaussianReal_of_indepFun hind hX hV
  rw [add_zero] at h
  exact ⟨hX.aemeasurable.add hV.aemeasurable, h⟩

/-- The update step: the state `Y ~ N(m, S)` is read as `R = Y + E`.  The probability that `Y ∈ A`
and `R ∈ B` is the integral over the law `N(m, S + ρ)` of `R` in `B` of the probability of `A` under
`N(kalmanMean m S ρ r, S ρ / (S + ρ))`.  So this normal law is the posterior of `Y` given `r`. -/
theorem kalman_update [IsProbabilityMeasure μ] {Y E : Ω → ℝ} {m : ℝ} {S ρ : ℝ≥0} (hS : S ≠ 0)
    (hρ : ρ ≠ 0) (hY : HasLaw Y (gaussianReal m S) μ) (hE : HasLaw E (gaussianReal 0 ρ) μ)
    (hind : IndepFun Y E μ) {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ {ω | Y ω ∈ A ∧ Y ω + E ω ∈ B} =
      ∫⁻ r in B, gaussianReal (kalmanMean m S ρ r) (kalmanVar S ρ) A ∂gaussianReal m (S + ρ) := by
  have hSρ : S + ρ ≠ 0 := fun h => hS (add_eq_zero.1 h).1
  have hK : kalmanVar S ρ ≠ 0 := div_ne_zero (mul_ne_zero hS hρ) hSρ
  have hdens : ∀ x r, gaussianPDF m S x * gaussianPDF x ρ r =
      gaussianPDF m (S + ρ) r * gaussianPDF (kalmanMean m S ρ r) (kalmanVar S ρ) x := fun x r => by
    simp only [gaussianPDF]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), pdf_mul hS hρ,
      ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  -- the joint density
  have hmeas : Measurable fun z : ℝ × ℝ => gaussianPDF m S z.1 * gaussianPDF z.1 ρ z.2 := by
    unfold gaussianPDF gaussianPDFReal; fun_prop
  have hleft : μ {ω | Y ω ∈ A ∧ Y ω + E ω ∈ B} =
      ∫⁻ x in A, gaussianPDF m S x * gaussianReal x ρ B := by
    let D : Set (ℝ × ℝ) := {z | z.1 ∈ A ∧ z.1 + z.2 ∈ B}
    have hD : MeasurableSet D := (measurable_fst hA).inter
      ((measurable_fst.add measurable_snd) hB)
    have h1 : μ {ω | Y ω ∈ A ∧ Y ω + E ω ∈ B} = (μ.map fun ω => (Y ω, E ω)) D := by
      rw [Measure.map_apply_of_aemeasurable (hY.aemeasurable.prodMk hE.aemeasurable) hD]; rfl
    rw [h1, (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hE.aemeasurable).1 hind,
      hY.map_eq, hE.map_eq, Measure.prod_apply hD, gaussianReal_of_var_ne_zero m hS,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF m S)
        (measurable_measure_prodMk_left hD), ← lintegral_indicator hA]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ A
    · have h2 : Prod.mk x ⁻¹' D = (fun y => x + y) ⁻¹' B := by ext y; simp [D, hx]
      rw [indicator_of_mem hx, Pi.mul_apply, h2, ← Measure.map_apply (measurable_const_add x) hB,
        gaussianReal_map_const_add, zero_add]
    · have h2 : Prod.mk x ⁻¹' D = ∅ := by ext y; simp [D, hx]
      rw [indicator_of_notMem hx, Pi.mul_apply, h2, measure_empty, mul_zero]
  rw [hleft, gaussianReal_of_var_ne_zero m hSρ,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_gaussianPDF _ _) ?_ hB]
  · calc ∫⁻ x in A, gaussianPDF m S x * gaussianReal x ρ B
        = ∫⁻ x in A, ∫⁻ r in B, gaussianPDF m S x * gaussianPDF x ρ r := by
          refine lintegral_congr fun x => ?_
          rw [gaussianReal_apply _ hρ, lintegral_const_mul _ (measurable_gaussianPDF _ _)]
      _ = ∫⁻ r in B, ∫⁻ x in A, gaussianPDF m S x * gaussianPDF x ρ r :=
          lintegral_lintegral_swap hmeas.aemeasurable
      _ = _ := by
          refine lintegral_congr fun r => ?_
          simp only [hdens]
          rw [lintegral_const_mul _ (measurable_gaussianPDF _ _), Pi.mul_apply,
            gaussianReal_apply _ hK]
  · simp only [gaussianReal_apply _ hK]
    refine Measurable.lintegral_prod_right' (f := fun z : ℝ × ℝ =>
      gaussianPDF (kalmanMean m S ρ z.1) (kalmanVar S ρ) z.2) ?_
    unfold gaussianPDF gaussianPDFReal kalmanMean; fun_prop

/-- The central interval of posterior mass `1 - p` has half-width proportional to the square root
of the posterior variance: the mass within `z √P` of the mean is that of `N(0,1)` within `z`. -/
theorem central_mass (m : ℝ) {P : ℝ≥0} (hP : P ≠ 0) (z : ℝ) :
    gaussianReal m P (Icc (m - z * √P) (m + z * √P)) = gaussianReal 0 1 (Icc (-z) z) := by
  have hP' : (0 : ℝ) < √P := Real.sqrt_pos.2 (by exact_mod_cast pos_iff_ne_zero.2 hP)
  have h1 : gaussianReal m P = (gaussianReal 0 1).map fun y => m + √P * y := by
    have h2 := gaussianReal_map_const_mul (μ := 0) (v := 1) (√(P : ℝ))
    have h3 : (gaussianReal 0 1).map (fun y => m + √P * y) =
        ((gaussianReal 0 1).map fun y => √P * y).map fun y => m + y :=
      (Measure.map_map (measurable_const_add m) (measurable_const_mul _)).symm
    rw [h3, h2, gaussianReal_map_const_add]
    congr 1
    · simp
    · ext; simp
  rw [h1, Measure.map_apply (by fun_prop) measurableSet_Icc]
  congr 1
  ext y
  simp only [mem_preimage, mem_Icc]
  constructor
  · rintro ⟨h2, h3⟩; constructor <;> nlinarith
  · rintro ⟨h2, h3⟩; constructor <;> nlinarith

end ProbOracles
