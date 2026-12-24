import Mathlib

/-!
# Hoeffding's inequality in the form quoted in Section 2.2 of `probabilistic-oracles.tex`

If `S` is the sum of `k` independent random variables with values in an interval of length
`b - a`, then `P(S - E S ≥ s) ≤ exp(-2 s² / (k (b - a)²))`, and the same for the lower tail.
Both are derived from Mathlib's sub-Gaussian form of the inequality.
-/

namespace ProbOracles

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Hoeffding, upper tail. -/
theorem hoeffding_upper [IsProbabilityMeasure μ] {k : ℕ} {X : Fin k → Ω → ℝ} {a b s : ℝ}
    (hab : a < b) (hk : 0 < k) (hm : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (hbd : ∀ j ω, X j ω ∈ Icc a b) (hs : 0 ≤ s) :
    μ.real {ω | s ≤ ∑ j, (X j ω - ∫ ω', X j ω' ∂μ)} ≤
      Real.exp (-2 * s ^ 2 / (k * (b - a) ^ 2)) := by
  let Y : Fin k → Ω → ℝ := fun j ω => X j ω - ∫ ω', X j ω' ∂μ
  have hYind : iIndepFun Y μ :=
    hind.comp (fun j t => t - ∫ ω', X j ω' ∂μ) fun j => measurable_id.sub_const _
  have hsub : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      HasSubgaussianMGF (Y j) ((‖b - a‖₊ / 2) ^ 2) μ := fun j _ =>
    hasSubgaussianMGF_of_mem_Icc (hm j).aemeasurable (Filter.Eventually.of_forall (hbd j))
  have hH := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hYind hsub hs
  refine hH.trans_eq ?_
  congr 1
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have habs : |b - a| = b - a := abs_of_pos (sub_pos.2 hab)
  simp [habs]
  field_simp

/-- Hoeffding, lower tail. -/
theorem hoeffding_lower [IsProbabilityMeasure μ] {k : ℕ} {X : Fin k → Ω → ℝ} {a b s : ℝ}
    (hab : a < b) (hk : 0 < k) (hm : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (hbd : ∀ j ω, X j ω ∈ Icc a b) (hs : 0 ≤ s) :
    μ.real {ω | ∑ j, (X j ω - ∫ ω', X j ω' ∂μ) ≤ -s} ≤
      Real.exp (-2 * s ^ 2 / (k * (b - a) ^ 2)) := by
  have h := hoeffding_upper (μ := μ) (X := fun j ω => -X j ω) (a := -b) (b := -a) (s := s)
    (by linarith) hk (fun j => (hm j).neg) (hind.comp (fun _ t => -t) fun _ => measurable_neg)
    (fun j ω => ⟨by linarith [(hbd j ω).2], by linarith [(hbd j ω).1]⟩) hs
  have e : (-a - -b) = b - a := by ring
  rw [e] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  ext ω
  simp only [mem_ofPred_eq, integral_neg]
  have : ∑ j, (-X j ω - -∫ ω', X j ω' ∂μ) = -∑ j, (X j ω - ∫ ω', X j ω' ∂μ) := by
    rw [← Finset.sum_neg_distrib]; congr 1; ext j; ring
  rw [this]
  constructor <;> intro h <;> linarith

/-- Hoeffding, both tails, for the average. -/
theorem hoeffding_average [IsProbabilityMeasure μ] {k : ℕ} {X : Fin k → Ω → ℝ} {a b t m : ℝ}
    (hab : a < b) (hk : 0 < k) (hm : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (hbd : ∀ j ω, X j ω ∈ Icc a b) (ht : 0 ≤ t) (hmean : ∀ j, ∫ ω, X j ω ∂μ = m) :
    μ.real {ω | t ≤ |(∑ j, X j ω) / k - m|} ≤
      2 * Real.exp (-2 * k * t ^ 2 / (b - a) ^ 2) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have hU := hoeffding_upper hab hk hm hind hbd (mul_nonneg hk'.le ht)
  have hL := hoeffding_lower hab hk hm hind hbd (mul_nonneg hk'.le ht)
  have hexp : -2 * (k * t) ^ 2 / (k * (b - a) ^ 2) = -2 * k * t ^ 2 / (b - a) ^ 2 := by
    field_simp
  rw [hexp] at hU hL
  have hsum : ∀ ω, ∑ j, (X j ω - ∫ ω', X j ω' ∂μ) = (∑ j, X j ω) - k * m := by
    intro ω
    simp [Finset.sum_sub_distrib, hmean]
  have hincl : {ω | t ≤ |(∑ j, X j ω) / k - m|} ⊆
      {ω | k * t ≤ ∑ j, (X j ω - ∫ ω', X j ω' ∂μ)} ∪
      {ω | ∑ j, (X j ω - ∫ ω', X j ω' ∂μ) ≤ -(k * t)} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union, hsum] at hω ⊢
    have e : (∑ j, X j ω) / k - m = ((∑ j, X j ω) - k * m) / k := by field_simp
    rw [e, abs_div, abs_of_pos hk', le_div_iff₀ hk'] at hω
    rcases le_abs.1 hω with h | h
    · left; linarith
    · right; linarith
  calc μ.real {ω | t ≤ |(∑ j, X j ω) / k - m|} ≤ _ := measureReal_mono hincl
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith

end ProbOracles
