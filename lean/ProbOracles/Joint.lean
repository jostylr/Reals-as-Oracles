import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Combining beliefs beyond the union bound (Section 9.2)

A joint posterior can locate a sum much better than the separate posteriors locate the terms.
-/

namespace ProbOracles

open MeasureTheory

/-- The joint posterior with mass one half at each of `(1, -1)` and `(-1, 1)`. -/
noncomputable def opposite : Measure (ℝ × ℝ) :=
  (2⁻¹ : ENNReal) • Measure.dirac (1, -1) + (2⁻¹ : ENNReal) • Measure.dirac (-1, 1)

instance : IsProbabilityMeasure opposite := ⟨by simp [opposite, ENNReal.inv_two_add_inv_two]⟩

/-- **Negatively correlated errors.**  Every interval of posterior weight above one half for either
quantity has length at least `2`, so the sum of two of them has length at least `4`, while the joint
posterior puts the whole weight for the sum on the single value `0`. -/
theorem joint_sum : opposite.real {z | z.1 + z.2 = 0} = 1 ∧
    (∀ l r : ℝ, 1 / 2 < opposite.real {z | z.1 ∈ Set.Icc l r} → 2 ≤ r - l) ∧
    ∀ l r : ℝ, 1 / 2 < opposite.real {z | z.2 ∈ Set.Icc l r} → 2 ≤ r - l := by
  classical
  have hv : ∀ S : Set (ℝ × ℝ), MeasurableSet S → opposite.real S =
      (if ((1, -1) : ℝ × ℝ) ∈ S then 1 / 2 else 0) + (if ((-1, 1) : ℝ × ℝ) ∈ S then 1 / 2 else 0) := by
    intro S hS
    simp only [opposite, Measure.real, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hS, Set.indicator_apply, Pi.one_apply]
    (split_ifs <;> simp [ENNReal.inv_two_add_inv_two]); norm_num
  refine ⟨?_, fun l r h => ?_, fun l r h => ?_⟩
  · rw [hv _ (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
    norm_num
  · rw [hv _ (show MeasurableSet {z : ℝ × ℝ | z.1 ∈ Set.Icc l r} from
      measurable_fst measurableSet_Icc)] at h
    simp only [Set.mem_ofPred_eq, Set.mem_Icc] at h
    split_ifs at h with h1 h2 h2
    · linarith
    all_goals norm_num at h
  · rw [hv _ (show MeasurableSet {z : ℝ × ℝ | z.2 ∈ Set.Icc l r} from
      measurable_snd measurableSet_Icc)] at h
    simp only [Set.mem_ofPred_eq, Set.mem_Icc] at h
    split_ifs at h with h1 h2 h2
    · linarith
    all_goals norm_num at h

end ProbOracles
