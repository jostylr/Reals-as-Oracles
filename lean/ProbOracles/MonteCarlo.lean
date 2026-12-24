import ProbOracles.Hoeffding
import ProbOracles.Bayes

/-!
# Monte Carlo integration (Section 8.1 of `probabilistic-oracles.tex`)

The Lipschitz bound for the midpoint sum, and the Hoeffding bound for the average of the values
at `k` independent uniformly chosen cells.  The function is taken on the real line with a global
Lipschitz bound, and the number `n` of cells is arbitrary (the paper takes `n = 2^N`).
-/

namespace ProbOracles

open MeasureTheory ProbabilityTheory Set intervalIntegral

/-- On one cell, the integral differs from the midpoint value times the length by at most
`L (b - a)² / 4`. -/
theorem cell_bound {f : ℝ → ℝ} {L a b : ℝ} (hab : a ≤ b)
    (hL : ∀ u v, |f u - f v| ≤ L * |u - v|) :
    |(∫ u in a..b, f u) - (b - a) * f ((a + b) / 2)| ≤ L * (b - a) ^ 2 / 4 := by
  set c := (a + b) / 2 with hc
  have hL0 : 0 ≤ L := by
    have := hL 0 1; simp at this; linarith [abs_nonneg (f 0 - f 1)]
  have hcont : Continuous f := by
    have : LipschitzWith ⟨L, hL0⟩ f := LipschitzWith.of_dist_le_mul fun u v => by
      rw [Real.dist_eq, Real.dist_eq]; exact hL u v
    exact this.continuous
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun u => f u - f c) volume a b := fun a b =>
    (hcont.sub continuous_const).intervalIntegrable a b
  have habs : ∀ a b : ℝ, IntervalIntegrable (fun u => L * |u - c|) volume a b := fun a b =>
    (continuous_const.mul (continuous_id.sub continuous_const).abs).intervalIntegrable a b
  have e1 : (∫ u in a..b, f u) - (b - a) * f c = ∫ u in a..b, (f u - f c) := by
    rw [integral_sub (hcont.intervalIntegrable a b) (intervalIntegrable_const), intervalIntegral.integral_const,
      smul_eq_mul]
  have e2 : ∫ u in a..b, L * |u - c| = L * (b - a) ^ 2 / 4 := by
    have hca : Continuous fun u : ℝ => |u - c| := by fun_prop
    rw [intervalIntegral.integral_const_mul, ← integral_add_adjacent_intervals
      (hca.intervalIntegrable a c) (hca.intervalIntegrable c b)]
    have h1 : ∫ u in a..c, |u - c| = ∫ u in a..c, (c - u) := by
      apply integral_congr
      intro u hu
      rw [uIcc_of_le (by linarith)] at hu
      simp only
      rw [abs_of_nonpos (sub_nonpos.2 hu.2)]; ring
    have h2 : ∫ u in c..b, |u - c| = ∫ u in c..b, (u - c) := by
      apply integral_congr
      intro u hu
      rw [uIcc_of_le (by linarith)] at hu
      simp only
      rw [abs_of_nonneg (sub_nonneg.2 hu.1)]
    have hid : ∀ a b : ℝ, IntervalIntegrable (fun u : ℝ => u) volume a b := fun a b =>
      continuous_id'.intervalIntegrable a b
    have i1 : ∫ u in a..c, (c - u) = (c - a) ^ 2 / 2 := by
      rw [integral_sub intervalIntegrable_const (hid a c), intervalIntegral.integral_const,
        integral_id, smul_eq_mul]
      ring
    have i2 : ∫ u in c..b, (u - c) = (b - c) ^ 2 / 2 := by
      rw [integral_sub (hid c b) intervalIntegrable_const, intervalIntegral.integral_const,
        integral_id, smul_eq_mul]
      ring
    rw [h1, h2, i1, i2, hc]; ring
  rw [e1, ← e2]
  calc |∫ u in a..b, (f u - f c)| ≤ ∫ u in a..b, |f u - f c| := abs_integral_le_integral_abs hab
    _ ≤ ∫ u in a..b, L * |u - c| :=
      integral_mono_on hab (hint a b).abs (habs a b) fun u _ => hL u c

/-- The Lipschitz bound of Section 8.1: the midpoint sum over `n` cells is within `L h / 4` of
the integral, where `h = 1/n`. -/
theorem midpoint_bound {f : ℝ → ℝ} {L : ℝ} (hL : ∀ u v, |f u - f v| ≤ L * |u - v|) {n : ℕ}
    (hn : 0 < n) :
    |(∫ u in (0 : ℝ)..1, f u) - (∑ j : Fin n, f ((j + 1 / 2) / n)) / n| ≤ L / (4 * n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL0 : 0 ≤ L := by
    have := hL 0 1; simp at this; linarith [abs_nonneg (f 0 - f 1)]
  have hcont : Continuous f := by
    have : LipschitzWith ⟨L, hL0⟩ f := LipschitzWith.of_dist_le_mul fun u v => by
      rw [Real.dist_eq, Real.dist_eq]; exact hL u v
    exact this.continuous
  have hsum := sum_integral_adjacent_intervals (f := f) (μ := volume) (a := fun j : ℕ => (j : ℝ) / n)
    (n := n) fun j _ => hcont.intervalIntegrable _ _
  simp only [Nat.cast_zero, zero_div, div_self hn'.ne'] at hsum
  rw [← hsum, Fin.sum_univ_eq_sum_range (fun j : ℕ => f ((j + 1 / 2) / n)) n, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  calc |∑ j ∈ Finset.range n, ((∫ u in (j : ℝ) / n..((j + 1 : ℕ) : ℝ) / n, f u) - f ((j + 1 / 2) / n) / n)|
      ≤ ∑ j ∈ Finset.range n, |(∫ u in (j : ℝ) / n..((j + 1 : ℕ) : ℝ) / n, f u) - f ((j + 1 / 2) / n) / n| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range n, L * (1 / n) ^ 2 / 4 := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hle : (j : ℝ) / n ≤ ((j + 1 : ℕ) : ℝ) / n := by
          push_cast; gcongr; linarith
        have h := cell_bound hle hL
        have e1 : ((j + 1 : ℕ) : ℝ) / n - (j : ℝ) / n = 1 / n := by push_cast; field_simp; ring
        have e2 : ((j : ℝ) / n + ((j + 1 : ℕ) : ℝ) / n) / 2 = (j + 1 / 2) / n := by
          push_cast; field_simp; ring
        rw [e1, e2] at h
        have e3 : f ((j + 1 / 2) / n) / n = 1 / n * f ((j + 1 / 2) / n) := by ring
        rw [e3]; exact h
    _ = L / (4 * n) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Monte Carlo integration.  Let `f` have values in `0 ∣ 1` and Lipschitz constant `L`, and let
`c 0, …, c (k-1)` be independent cells, each uniform among `n`.  Then the average `f̄` of `f` at
the midpoints of the chosen cells is within `t + L/(4n)` of the integral, except with
probability at most `2 exp(-2 k t²)`. -/
theorem monteCarlo [IsProbabilityMeasure μ] {f : ℝ → ℝ} {L : ℝ}
    (hL : ∀ u v, |f u - f v| ≤ L * |u - v|) (h01 : ∀ u, f u ∈ Icc (0 : ℝ) 1) {n k : ℕ}
    (hn : 0 < n) (hk : 0 < k) (c : Fin k → Ω → Fin n) (hc : ∀ t, Measurable (c t))
    (hind : iIndepFun c μ) (hunif : ∀ t e, μ.real (c t ⁻¹' {e}) = 1 / n) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ¬ |(∑ j, f (((c j ω : ℕ) + 1 / 2) / n)) / k - ∫ u in (0 : ℝ)..1, f u| <
        t + L / (4 * n)} ≤ 2 * Real.exp (-2 * k * t ^ 2) := by
  set g : Fin n → ℝ := fun e => f (((e : ℕ) + 1 / 2) / n) with hg
  set mN : ℝ := (∑ e : Fin n, g e) / n with hmN
  have hmean : ∀ j, ∫ ω, g (c j ω) ∂μ = mN := fun j => by
    rw [integral_obs (hc j) (hunif j) g, hmN, Finset.sum_div]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hH := hoeffding_average (μ := μ) (X := fun j ω => g (c j ω)) (a := 0) (b := 1) (t := t)
    (m := mN) one_pos hk (fun j => (measurable_of_finite g).comp (hc j))
    (hind.comp (fun _ => g) fun _ => measurable_of_finite g) (fun j ω => h01 _) ht hmean
  have hbias := midpoint_bound hL hn
  refine le_trans (measureReal_mono ?_) (hH.trans_eq (by simp))
  intro ω hω
  simp only [mem_ofPred_eq, not_lt] at hω ⊢
  by_contra hcon
  push Not at hcon
  have := abs_sub_le ((∑ j, g (c j ω)) / k) mN (∫ u in (0 : ℝ)..1, f u)
  rw [abs_sub_comm mN] at this
  simp only [hg, hmN] at this hcon hω
  linarith

end ProbOracles
