import Mathlib

/-!
# Signed and unsigned counts of crossings (Section 6.4 of `spacetime.tex`)

`count h α β` is the signed number of levels `k h` met in going from the reading `α` to the
reading `β`, with the larger end included.  A partition of `[a, b]` with `m` cells is a monotone
sequence `t` with `t 0 = a` and `t m = b`.  A piecewise `C¹` reading `u` along a path enters only
through `u r - u s = ∫ v` for an integrable `v`; `rate_of_piecewise` supplies this.
-/

namespace LinearStructures.Counts

open Set MeasureTheory intervalIntegral Finset

/-- The signed count of levels between two readings. -/
noncomputable def count (h α β : ℝ) : ℤ := ⌊β / h⌋ - ⌊α / h⌋

theorem count_self (h α : ℝ) : count h α α = 0 := by simp [count]

theorem count_swap (h α β : ℝ) : count h β α = -count h α β := by simp [count]

theorem count_add (h α β γ : ℝ) : count h α β + count h β γ = count h α γ := by
  simp only [count]; ring

/-- The levels counted: those above the smaller end, up to and including the larger one. -/
theorem level_iff {h : ℝ} (hh : 0 < h) (α β : ℝ) (k : ℤ) :
    (α < k * h ∧ k * h ≤ β) ↔ k ∈ Finset.Ioc ⌊α / h⌋ ⌊β / h⌋ := by
  rw [Finset.mem_Ioc, Int.floor_lt, Int.le_floor, div_lt_iff₀ hh, le_div_iff₀ hh]

theorem count_eq_card {h α β : ℝ} (hh : 0 < h) (hab : α ≤ β) :
    count h α β = (Finset.Ioc ⌊α / h⌋ ⌊β / h⌋).card := by
  have : ⌊α / h⌋ ≤ ⌊β / h⌋ := Int.floor_mono (by gcongr)
  rw [Int.card_Ioc, Int.toNat_of_nonneg (by linarith)]; rfl

/-- The rounding error of a reading. -/
noncomputable def err (h x : ℝ) : ℝ := h * ⌊x / h⌋ - x

theorem abs_err_le {h : ℝ} (hh : 0 < h) (x : ℝ) : |err h x| ≤ h := by
  have h1 := Int.floor_le (x / h)
  have h2 := Int.lt_floor_add_one (x / h)
  rw [le_div_iff₀ hh] at h1
  rw [div_lt_iff₀ hh] at h2
  rw [err, abs_le]; constructor <;> nlinarith

theorem count_sub (h α β : ℝ) : h * count h α β - (β - α) = err h β - err h α := by
  simp only [count, err]; push_cast; ring

/-- One count is within `h` of the change of the reading. -/
theorem abs_count_sub_le {h : ℝ} (hh : 0 < h) (α β : ℝ) : |h * count h α β - (β - α)| ≤ h := by
  have a1 := Int.floor_le (α / h)
  have a2 := Int.lt_floor_add_one (α / h)
  have b1 := Int.floor_le (β / h)
  have b2 := Int.lt_floor_add_one (β / h)
  rw [le_div_iff₀ hh] at a1 b1
  rw [div_lt_iff₀ hh] at a2 b2
  simp only [count]; push_cast
  rw [abs_le]; constructor <;> nlinarith

/-- Signed counts telescope. -/
theorem sum_count (h : ℝ) (u : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ range m, count h (u j) (u (j + 1)) = count h (u 0) (u m) := by
  simp only [count]
  exact Finset.sum_range_sub (fun j => ⌊u j / h⌋) m

/-- Proposition 6.5, signed counts: along any partition the error is at most `h`. -/
theorem signed_counts {h : ℝ} (hh : 0 < h) (u : ℕ → ℝ) (m : ℕ) :
    |h * ∑ j ∈ range m, (count h (u j) (u (j + 1)) : ℝ) - (u m - u 0)| ≤ h := by
  have := sum_count h u m
  rw [← Int.cast_sum, this]
  exact abs_count_sub_le hh _ _

/-- A closed path has zero net count. -/
theorem closed_path (h : ℝ) (u : ℕ → ℝ) {m : ℕ} (hu : u m = u 0) :
    ∑ j ∈ range m, count h (u j) (u (j + 1)) = 0 := by
  rw [sum_count, hu, count_self]

/-- Further samples cannot lower the sum of unsigned counts. -/
theorem abs_count_le (h α β γ : ℝ) : |count h α γ| ≤ |count h α β| + |count h β γ| := by
  rw [← count_add h α β γ]; exact abs_add_le _ _

/-! ### Rates -/

/-- A continuous function with a derivative off a countable set, integrable, is the integral of
its derivative.  This covers piecewise `C¹` functions. -/
theorem rate_of_piecewise {a b : ℝ} {u v : ℝ → ℝ} {s : Set ℝ} (hs : s.Countable)
    (hu : ContinuousOn u (Icc a b)) (hd : ∀ x ∈ Ioo a b \ s, HasDerivAt u (v x) x)
    (hv : IntervalIntegrable v volume a b) :
    ∀ p ∈ Icc a b, ∀ q ∈ Icc a b, p ≤ q → u q - u p = ∫ x in p..q, v x := by
  intro p hp q hq hpq
  refine (integral_eq_of_hasDerivAt_off_countable_of_le u v hpq hs
    (hu.mono (Icc_subset_Icc hp.1 hq.2))
    (fun x hx => hd x ⟨⟨hp.1.trans_lt hx.1.1, hx.1.2.trans_le hq.2⟩, hx.2⟩) ?_).symm
  exact hv.mono_set (by
    rw [uIcc_of_le hpq, uIcc_of_le (hp.1.trans hp.2)]; exact Icc_subset_Icc hp.1 hq.2)

/-- A partition of `[a, b]` into `m` cells. -/
structure Part (a b : ℝ) (m : ℕ) (t : ℕ → ℝ) : Prop where
  mono : Monotone t
  left : t 0 = a
  right : t m = b

variable {a b : ℝ} {m : ℕ} {t : ℕ → ℝ} {v : ℝ → ℝ}

theorem Part.le (hp : Part a b m t) : a ≤ b := hp.left ▸ hp.right ▸ hp.mono (Nat.zero_le m)

theorem Part.mem (hp : Part a b m t) {j : ℕ} (hj : j ≤ m) : t j ∈ Icc a b :=
  ⟨hp.left ▸ hp.mono (Nat.zero_le j), hp.right ▸ hp.mono hj⟩

theorem Part.integrable (hp : Part a b m t) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
    {j : ℕ} (hj : j < m) : IntervalIntegrable f volume (t j) (t (j + 1)) := by
  refine hf.mono_set ?_
  rw [uIcc_of_le (hp.mono j.le_succ), uIcc_of_le hp.le]
  exact Icc_subset_Icc (hp.mem hj.le).1 (hp.mem hj).2

theorem Part.sum_integral (hp : Part a b m t) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b) :
    ∑ j ∈ range m, ∫ x in (t j)..(t (j + 1)), f x = ∫ x in a..b, f x := by
  have := sum_integral_adjacent_intervals (μ := volume) (a := t) (n := m) (f := f)
    fun j hj => hp.integrable hf hj
  rw [this, hp.left, hp.right]

theorem Part.sum_length (hp : Part a b m t) : ∑ j ∈ range m, (t (j + 1) - t j) = b - a := by
  rw [Finset.sum_range_sub, hp.left, hp.right]

/-- Integrals over short cells are uniformly small. -/
theorem small_cells (hab : a ≤ b) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ p ∈ Icc a b, ∀ q ∈ Icc a b, p ≤ q → q - p < δ →
      |∫ x in p..q, f x| < ε := by
  have hc : ContinuousOn (fun y => ∫ x in a..y, f x) (Icc a b) := by
    have := continuousOn_primitive_interval' hf (left_mem_uIcc)
    rwa [uIcc_of_le hab] at this
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous hc
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
  refine ⟨δ, hδ, fun p hp q hq hpq hd => ?_⟩
  have := h q hq p hp (by rwa [Real.dist_eq, abs_of_nonneg (by linarith)])
  rw [Real.dist_eq, integral_interval_sub_left] at this
  · exact this
  · exact hf.mono_set (by rw [uIcc_of_le hq.1, uIcc_of_le hab]; exact Icc_subset_Icc le_rfl hq.2)
  · exact hf.mono_set (by rw [uIcc_of_le hp.1, uIcc_of_le hab]; exact Icc_subset_Icc le_rfl hp.2)

/-- The absolute increments sum to the total variation in the limit. -/
theorem abs_increments (hab : a ≤ b) (hv : IntervalIntegrable v volume a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (m : ℕ) (t : ℕ → ℝ), Part a b m t → (∀ j < m, t (j + 1) - t j < δ) →
      ∑ j ∈ range m, |∫ x in (t j)..(t (j + 1)), v x| ≤ ∫ x in a..b, |v x| ∧
      (∫ x in a..b, |v x|) - ε ≤ ∑ j ∈ range m, |∫ x in (t j)..(t (j + 1)), v x| := by
  obtain ⟨g, hg, hgi⟩ := (hv.1).exists_boundedContinuous_integral_sub_le (ε := ε / 4) (by positivity)
  have hgi' : IntervalIntegrable g volume a b := g.continuous.intervalIntegrable _ _
  have hu := (isCompact_Icc (a := a) (b := b)).uniformContinuousOn_of_continuous g.continuous.continuousOn
  set η := ε / (4 * (b - a + 1)) with hη
  have hη0 : 0 < η := by have : 0 < b - a + 1 := by linarith
                         positivity
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hu η hη0
  refine ⟨δ, hδ, fun m t hp hm => ⟨?_, ?_⟩⟩
  · rw [← hp.sum_integral hv.abs]
    exact Finset.sum_le_sum fun j _ => abs_integral_le_integral_abs (hp.mono j.le_succ)
  have hdi : IntervalIntegrable (fun x => |v x - g x|) volume a b := (hv.sub hgi').abs
  have key : ∀ j ∈ range m, ∫ x in (t j)..(t (j + 1)), |v x| ≤
      |∫ x in (t j)..(t (j + 1)), v x| + (2 * (∫ x in (t j)..(t (j + 1)), |v x - g x|)
        + 2 * η * (t (j + 1) - t j)) := by
    intro j hj
    have hj := Finset.mem_range.1 hj
    have hle := hp.mono j.le_succ
    have i1 := hp.integrable hv hj
    have i2 := hp.integrable hgi' hj
    have i3 := hp.integrable hdi hj
    have near : ∀ x ∈ Icc (t j) (t (j + 1)), |g x - g (t j)| ≤ η := fun x hx => by
      have := h x ⟨(hp.mem hj.le).1.trans hx.1, hx.2.trans (hp.mem hj).2⟩ (t j) (hp.mem hj.le) (by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]
        have := hm j hj; linarith [hx.2])
      rw [Real.dist_eq] at this; exact this.le
    have e1 : ∫ x in (t j)..(t (j + 1)), |v x| ≤
        ∫ x in (t j)..(t (j + 1)), (|v x - g x| + (|g (t j)| + η)) := by
      refine integral_mono_on hle i1.abs (i3.add intervalIntegrable_const) fun x hx => ?_
      have := near x hx
      have a1 := abs_add_le (v x - g x) (g x)
      have a2 := abs_add_le (g x - g (t j)) (g (t j))
      simp only [sub_add_cancel] at a1 a2
      linarith
    rw [integral_add i3 intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at e1
    have e2 : |(∫ x in (t j)..(t (j + 1)), v x) - (t (j + 1) - t j) * g (t j)| ≤
        ∫ x in (t j)..(t (j + 1)), (|v x - g x| + η) := by
      have : (∫ x in (t j)..(t (j + 1)), v x) - (t (j + 1) - t j) * g (t j) =
          ∫ x in (t j)..(t (j + 1)), (v x - g (t j)) := by
        rw [integral_sub i1 intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
      rw [this]
      refine (abs_integral_le_integral_abs hle).trans ?_
      refine integral_mono_on hle (i1.sub intervalIntegrable_const).abs
        (i3.add intervalIntegrable_const) fun x hx => ?_
      have := near x hx
      have a1 := abs_add_le (v x - g x) (g x - g (t j))
      rw [sub_add_sub_cancel] at a1
      linarith
    rw [integral_add i3 intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at e2
    have e3 := abs_sub_abs_le_abs_sub ((t (j + 1) - t j) * g (t j)) (∫ x in (t j)..(t (j + 1)), v x)
    rw [abs_sub_comm, abs_mul, abs_of_nonneg (by linarith : 0 ≤ t (j + 1) - t j)] at e3
    linarith
  have hs := Finset.sum_le_sum key
  rw [hp.sum_integral hv.abs, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hp.sum_integral hdi, hp.sum_length] at hs
  have h1 : ∫ x in a..b, |v x - g x| ≤ ε / 4 := by
    rw [integral_of_le hab]; simpa [Real.norm_eq_abs] using hg
  have h2 : 2 * η * (b - a) ≤ ε / 2 := by
    have : 0 < b - a + 1 := by linarith
    rw [hη, show 2 * (ε / (4 * (b - a + 1))) * (b - a) = ε / 2 * ((b - a) / (b - a + 1)) by
      field_simp; ring]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one this).2 (by linarith))
  linarith

/-- Scaled unsigned counts are within `m h` of the absolute increments. -/
theorem abs_counts_sub {h : ℝ} (hh : 0 < h) (u : ℕ → ℝ) (m : ℕ) :
    |h * ∑ j ∈ range m, |(count h (u j) (u (j + 1)) : ℝ)| - (∑ j ∈ range m, |u (j + 1) - u j|)| ≤
      m * h := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ j ∈ range m, |h * |(count h (u j) (u (j + 1)) : ℝ)| - (|u (j + 1) - u j|)| ≤ h := by
    intro j _
    rw [show h * |(count h (u j) (u (j + 1)) : ℝ)| = |h * count h (u j) (u (j + 1))| by
      rw [abs_mul, abs_of_pos hh]]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans (abs_count_sub_le hh _ _)
  simpa using Finset.sum_le_sum this

/-- **Proposition 6.5**, unsigned counts: they converge to the total variation when the mesh of
the partition and `m h` tend to zero. -/
theorem unsigned_counts (hab : a ≤ b) {u : ℝ → ℝ} (hv : IntervalIntegrable v volume a b)
    (hu : ∀ p ∈ Icc a b, ∀ q ∈ Icc a b, p ≤ q → u q - u p = ∫ x in p..q, v x) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ (m : ℕ) (t : ℕ → ℝ), Part a b m t →
      (∀ j < m, t (j + 1) - t j < δ) → ∀ h > 0, m * h < δ →
      |h * ∑ j ∈ range m, |(count h (u (t j)) (u (t (j + 1))) : ℝ)| - (∫ x in a..b, |v x|)| < ε := by
  obtain ⟨δ, hδ, H⟩ := abs_increments hab hv (half_pos hε)
  refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), fun m t hp hm h hh hmh => ?_⟩
  obtain ⟨h1, h2⟩ := H m t hp fun j hj => (hm j hj).trans_le (min_le_left _ _)
  have h3 := abs_counts_sub hh (fun j => u (t j)) m
  have h4 : ∑ j ∈ range m, |u (t (j + 1)) - u (t j)| =
      ∑ j ∈ range m, |∫ x in (t j)..(t (j + 1)), v x| := Finset.sum_congr rfl fun j hj => by
    rw [hu _ (hp.mem (Finset.mem_range.1 hj).le) _ (hp.mem (Finset.mem_range.1 hj))
      (hp.mono j.le_succ)]
  rw [h4] at h3
  have h5 := hmh.trans_le (min_le_right _ _)
  rw [abs_lt]; rw [abs_le] at h3
  constructor <;> linarith

/-- A weighted cell. -/
theorem weighted_cell {p q : ℝ} (hpq : p ≤ q) {A : ℝ → ℝ} (hv : IntervalIntegrable v volume p q)
    (hAv : IntervalIntegrable (fun x => A x * v x) volume p q) {c : ℝ}
    (hc : ∀ x ∈ Icc p q, |A x - A p| ≤ c) :
    |A p * (∫ x in p..q, v x) - (∫ x in p..q, A x * v x)| ≤ c * ∫ x in p..q, |v x| := by
  rw [← intervalIntegral.integral_const_mul, ← integral_sub (hv.const_mul _) hAv,
    ← intervalIntegral.integral_const_mul]
  refine (abs_integral_le_integral_abs hpq).trans ?_
  refine integral_mono_on hpq ((hv.const_mul _).sub hAv).abs (hv.abs.const_mul _) fun x hx => ?_
  rw [← sub_mul, abs_mul, abs_sub_comm]
  exact mul_le_mul_of_nonneg_right (hc x hx) (abs_nonneg _)

/-- Weighted increments with a continuous weight converge to the integral. -/
theorem weighted_increments (hab : a ≤ b) {A : ℝ → ℝ} (hA : ContinuousOn A (Icc a b))
    (hv : IntervalIntegrable v volume a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (m : ℕ) (t : ℕ → ℝ), Part a b m t → (∀ j < m, t (j + 1) - t j < δ) →
      |∑ j ∈ range m, A (t j) * (∫ x in (t j)..(t (j + 1)), v x) - (∫ x in a..b, A x * v x)| < ε := by
  have hI : 0 ≤ ∫ x in a..b, |v x| := integral_nonneg hab fun _ _ => abs_nonneg _
  have hAv : IntervalIntegrable (fun x => A x * v x) volume a b := by
    rw [← uIcc_of_le hab] at hA; exact hv.continuousOn_mul hA
  set η := ε / (2 * ((∫ x in a..b, |v x|) + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hA) η hη0
  refine ⟨δ, hδ, fun m t hp hm => ?_⟩
  rw [← hp.sum_integral hAv, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  have key : ∀ j ∈ range m, |A (t j) * (∫ x in (t j)..(t (j + 1)), v x)
      - (∫ x in (t j)..(t (j + 1)), A x * v x)| ≤ η * ∫ x in (t j)..(t (j + 1)), |v x| := by
    intro j hj
    have hj := Finset.mem_range.1 hj
    refine weighted_cell (hp.mono j.le_succ) (hp.integrable hv hj) (hp.integrable hAv hj)
      fun x hx => ?_
    have := h x ⟨(hp.mem hj.le).1.trans hx.1, hx.2.trans (hp.mem hj).2⟩ (t j) (hp.mem hj.le) (by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]
      have := hm j hj; linarith [hx.2])
    rw [Real.dist_eq] at this; exact this.le
  refine (Finset.sum_le_sum key).trans_lt ?_
  rw [← Finset.mul_sum, hp.sum_integral hv.abs, hη, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

/-- Counts in place of increments, with a bounded weight. -/
theorem weighted_counts_sub {h C : ℝ} (hh : 0 < h) (u A : ℕ → ℝ) (m : ℕ)
    (hC : ∀ j < m, |A j| ≤ C) :
    |∑ j ∈ range m, A j * (h * count h (u j) (u (j + 1))) - ∑ j ∈ range m, A j * (u (j + 1) - u j)|
      ≤ m * h * C := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ j ∈ range m, |A j * (h * count h (u j) (u (j + 1))) - A j * (u (j + 1) - u j)| ≤ C * h := by
    intro j hj
    rw [← mul_sub, abs_mul]
    exact mul_le_mul (hC j (Finset.mem_range.1 hj)) (abs_count_sub_le hh _ _) (abs_nonneg _)
      ((abs_nonneg _).trans (hC j (Finset.mem_range.1 hj)))
  have := Finset.sum_le_sum this
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  linarith

/-- **Proposition 6.5**, weighted counts with a continuous weight along the path. -/
theorem weighted_counts (hab : a ≤ b) {u A : ℝ → ℝ} (hA : ContinuousOn A (Icc a b))
    (hv : IntervalIntegrable v volume a b)
    (hu : ∀ p ∈ Icc a b, ∀ q ∈ Icc a b, p ≤ q → u q - u p = ∫ x in p..q, v x) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ (m : ℕ) (t : ℕ → ℝ), Part a b m t →
      (∀ j < m, t (j + 1) - t j < δ) → ∀ h > 0, m * h < δ →
      |∑ j ∈ range m, A (t j) * (h * count h (u (t j)) (u (t (j + 1)))) - (∫ x in a..b, A x * v x)|
        < ε := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC a (left_mem_Icc.2 hab))
  obtain ⟨δ, hδ, H⟩ := weighted_increments hab hA hv (half_pos hε)
  refine ⟨min δ (ε / (2 * (C + 1))), lt_min hδ (by positivity), fun m t hp hm h hh hmh => ?_⟩
  have h1 := H m t hp fun j hj => (hm j hj).trans_le (min_le_left _ _)
  have h3 := weighted_counts_sub hh (fun j => u (t j)) (fun j => A (t j)) m
    fun j hj => hC _ (hp.mem hj.le)
  have h4 : ∑ j ∈ range m, A (t j) * (u (t (j + 1)) - u (t j)) =
      ∑ j ∈ range m, A (t j) * ∫ x in (t j)..(t (j + 1)), v x := Finset.sum_congr rfl fun j hj => by
    rw [hu _ (hp.mem (Finset.mem_range.1 hj).le) _ (hp.mem (Finset.mem_range.1 hj))
      (hp.mono j.le_succ)]
  rw [h4] at h3
  have h5 := hmh.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at h5
  have h6 : (m : ℝ) * h * C ≤ m * h * (C + 1) := by gcongr; linarith
  rw [abs_lt] at *; rw [abs_le] at h3
  constructor <;> linarith

/-! ### Weights of bounded variation -/

/-- Proposition 6.6, the error for a finite sequence of samples. -/
theorem bv_error {h C : ℝ} (hh : 0 < h) (u A : ℕ → ℝ) (m : ℕ) (hC : ∀ j ≤ m, |A j| ≤ C) :
    |∑ j ∈ range m, A j * (h * count h (u j) (u (j + 1))) - ∑ j ∈ range m, A j * (u (j + 1) - u j)|
      ≤ h * (2 * C + ∑ j ∈ range m, |A (j + 1) - A j|) := by
  have key : ∀ m, ∑ j ∈ range m, A j * (h * count h (u j) (u (j + 1)))
      - ∑ j ∈ range m, A j * (u (j + 1) - u j) = A m * err h (u m) - A 0 * err h (u 0)
        - ∑ j ∈ range m, (A (j + 1) - A j) * err h (u (j + 1)) := by
    intro m
    induction m with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        add_sub_add_comm, ih, ← mul_sub, count_sub]
      ring
  rw [key]
  have h1 : |A m * err h (u m)| ≤ C * h := by
    rw [abs_mul]; exact mul_le_mul (hC m le_rfl) (abs_err_le hh _) (abs_nonneg _)
      ((abs_nonneg _).trans (hC m le_rfl))
  have h2 : |A 0 * err h (u 0)| ≤ C * h := by
    rw [abs_mul]; exact mul_le_mul (hC 0 (Nat.zero_le _)) (abs_err_le hh _) (abs_nonneg _)
      ((abs_nonneg _).trans (hC m le_rfl))
  have h3 : |∑ j ∈ range m, (A (j + 1) - A j) * err h (u (j + 1))| ≤
      (∑ j ∈ range m, |A (j + 1) - A j|) * h := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]; gcongr; exact abs_err_le hh _
  rw [abs_le] at *
  constructor <;> linarith

theorem Part.sum_var_le (hp : Part a b m t) {A : ℝ → ℝ} (hA : BoundedVariationOn A (Icc a b)) :
    ∑ j ∈ range m, (eVariationOn A (Icc (t j) (t (j + 1)))).toReal ≤
      (eVariationOn A (Icc a b)).toReal := by
  have hfin : ∀ j ∈ range m, eVariationOn A (Icc (t j) (t (j + 1))) ≠ ⊤ := fun j hj =>
    ne_top_of_le_ne_top hA (eVariationOn.mono A (Icc_subset_Icc
      (hp.mem (Finset.mem_range.1 hj).le).1 (hp.mem (Finset.mem_range.1 hj)).2))
  rw [← ENNReal.toReal_sum hfin, eVariationOn.sum' A hp.mono, hp.left, hp.right]

/-- **Proposition 6.6**: the bound with the variation of the weight along the path. -/
theorem bv_counts {h C : ℝ} (hh : 0 < h) (hp : Part a b m t) {A : ℝ → ℝ} (u : ℝ → ℝ)
    (hA : BoundedVariationOn A (Icc a b)) (hC : ∀ x ∈ Icc a b, |A x| ≤ C) :
    |∑ j ∈ range m, A (t j) * (h * count h (u (t j)) (u (t (j + 1))))
      - ∑ j ∈ range m, A (t j) * (u (t (j + 1)) - u (t j))|
      ≤ h * (2 * C + (eVariationOn A (Icc a b)).toReal) := by
  refine (bv_error hh (fun j => u (t j)) (fun j => A (t j)) m fun j hj => hC _ (hp.mem hj)).trans ?_
  gcongr
  refine (Finset.sum_le_sum fun j hj => ?_).trans (hp.sum_var_le hA)
  have hj := Finset.mem_range.1 hj
  have hle := hp.mono j.le_succ
  have := (hA.mono (Icc_subset_Icc (hp.mem hj.le).1 (hp.mem hj).2)).dist_le
    (right_mem_Icc.2 hle) (left_mem_Icc.2 hle)
  rwa [Real.dist_eq] at this

theorem bv_integrable (hab : a ≤ b) {A : ℝ → ℝ} (hA : BoundedVariationOn A (Icc a b))
    (hv : IntervalIntegrable v volume a b) :
    IntervalIntegrable (fun x => A x * v x) volume a b := by
  obtain ⟨p, q, hp, hq, rfl⟩ := hA.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab] at *
  have hmeas : ∀ {f : ℝ → ℝ}, MonotoneOn f (Icc a b) →
      IntegrableOn (fun x => f x * v x) (Icc a b) := fun {f} hf => by
    refine Integrable.bdd_mul (c := max |f a| |f b|) hv
      (hf.integrableOn_isCompact isCompact_Icc).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun x hx => ?_)
    exact abs_le_max_abs_abs (hf (left_mem_Icc.2 hab) hx hx.1) (hf hx (right_mem_Icc.2 hab) hx.2)
  refine ((hmeas hp).sub (hmeas hq)).congr (Filter.Eventually.of_forall fun x => ?_)
  simp [sub_mul]

/-- **Proposition 6.6**: with a weight of bounded variation the mesh of the walls and the mesh of
the partition can tend to zero independently. -/
theorem bv_counts_tendsto (hab : a ≤ b) {u A : ℝ → ℝ} (hA : BoundedVariationOn A (Icc a b))
    (hv : IntervalIntegrable v volume a b)
    (hu : ∀ p ∈ Icc a b, ∀ q ∈ Icc a b, p ≤ q → u q - u p = ∫ x in p..q, v x) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ (m : ℕ) (t : ℕ → ℝ), Part a b m t →
      (∀ j < m, t (j + 1) - t j < δ) → ∀ h > 0, h < δ →
      |∑ j ∈ range m, A (t j) * (h * count h (u (t j)) (u (t (j + 1)))) - (∫ x in a..b, A x * v x)|
        < ε := by
  set V := (eVariationOn A (Icc a b)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  set C := |A a| + V with hCdef
  have hC : ∀ x ∈ Icc a b, |A x| ≤ C := fun x hx => by
    have := hA.dist_le hx (left_mem_Icc.2 hab)
    rw [Real.dist_eq] at this
    have h2 := abs_add_le (A x - A a) (A a)
    rw [sub_add_cancel] at h2; linarith
  have hC0 : 0 ≤ C := by positivity
  have hAv := bv_integrable hab hA hv
  obtain ⟨δ, hδ, H⟩ := small_cells hab hv.abs (show 0 < ε / (2 * (V + 1)) by positivity)
  refine ⟨min δ (ε / (2 * (2 * C + V + 1))), lt_min hδ (by positivity), fun m t hp hm h hh hhδ => ?_⟩
  have h3 := bv_counts hh hp u hA hC
  have h4 : ∑ j ∈ range m, A (t j) * (u (t (j + 1)) - u (t j)) =
      ∑ j ∈ range m, A (t j) * ∫ x in (t j)..(t (j + 1)), v x := Finset.sum_congr rfl fun j hj => by
    rw [hu _ (hp.mem (Finset.mem_range.1 hj).le) _ (hp.mem (Finset.mem_range.1 hj))
      (hp.mono j.le_succ)]
  rw [h4] at h3
  have h5 := hhδ.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at h5
  have h1 : |∑ j ∈ range m, A (t j) * (∫ x in (t j)..(t (j + 1)), v x) - (∫ x in a..b, A x * v x)|
      ≤ V * (ε / (2 * (V + 1))) := by
    rw [← hp.sum_integral hAv, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun j => (eVariationOn A (Icc (t j) (t (j + 1)))).toReal *
      (ε / (2 * (V + 1)))) fun j hj => ?_).trans ?_
    · have hj := Finset.mem_range.1 hj
      have hle := hp.mono j.le_succ
      have hbv := hA.mono (Icc_subset_Icc (hp.mem hj.le).1 (hp.mem hj).2)
      refine (weighted_cell hle (hp.integrable hv hj) (hp.integrable hAv hj)
        (c := (eVariationOn A (Icc (t j) (t (j + 1)))).toReal) fun x hx => ?_).trans ?_
      · have := hbv.dist_le hx (left_mem_Icc.2 hle)
        rwa [Real.dist_eq] at this
      · gcongr
        exact (le_abs_self _).trans (H _ (hp.mem hj.le) _ (hp.mem hj) hle
          ((hm j hj).trans_le (min_le_left _ _))).le
    · rw [← Finset.sum_mul]
      gcongr
      exact hp.sum_var_le hA
  have h6 : V * (ε / (2 * (V + 1))) ≤ ε / 2 := by
    rw [show V * (ε / (2 * (V + 1))) = ε / 2 * (V / (V + 1)) by field_simp]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have h7 : h * (2 * C + V) < ε / 2 := by nlinarith
  rw [abs_lt]; rw [abs_le] at h1 h3
  constructor <;> linarith

/-! ### Old points in place of the samples -/

/-- Readings and weights taken at nearby points change the sum by little. -/
theorem nearby_samples {h C η α : ℝ} (hh : 0 < h) (u u' A A' : ℕ → ℝ) (m : ℕ)
    (hu : ∀ j ≤ m, |u' j - u j| ≤ η) (hA : ∀ j < m, |A' j - A j| ≤ α) (hC : ∀ j < m, |A' j| ≤ C) :
    |∑ j ∈ range m, A' j * (h * count h (u' j) (u' (j + 1))) - ∑ j ∈ range m, A j * (u (j + 1) - u j)|
      ≤ m * h * C + 2 * (m * η) * C + α * ∑ j ∈ range m, |u (j + 1) - u j| := by
  have h1 := weighted_counts_sub hh u' A' m hC
  have h2 : |∑ j ∈ range m, A' j * (u' (j + 1) - u' j) - ∑ j ∈ range m, A j * (u (j + 1) - u j)| ≤
      2 * (m * η) * C + α * ∑ j ∈ range m, |u (j + 1) - u j| := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ j ∈ range m, |A' j * (u' (j + 1) - u' j) - A j * (u (j + 1) - u j)| ≤
        2 * η * C + α * |u (j + 1) - u j| := by
      intro j hj
      have hj := Finset.mem_range.1 hj
      have e : A' j * (u' (j + 1) - u' j) - A j * (u (j + 1) - u j) =
        A' j * ((u' (j + 1) - u (j + 1)) - (u' j - u j)) + (A' j - A j) * (u (j + 1) - u j) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        have a1 := hu (j + 1) hj
        have a2 := hu j hj.le
        have a3 := abs_sub (u' (j + 1) - u (j + 1)) (u' j - u j)
        have a4 := hC j hj
        have a5 := abs_nonneg (A' j)
        calc _ ≤ C * (2 * η) := mul_le_mul a4 (by linarith) (abs_nonneg _) (a5.trans a4)
          _ = _ := by ring
      · rw [abs_mul]; gcongr; exact hA j hj
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum]; ring
  have := abs_sub_le (∑ j ∈ range m, A' j * (h * count h (u' j) (u' (j + 1))))
    (∑ j ∈ range m, A' j * (u' (j + 1) - u' j)) (∑ j ∈ range m, A j * (u (j + 1) - u j))
  linarith

/-! ### Too many samples -/

/-- The reading of Example 6.1. -/
noncomputable def wiggle (t : ℝ) : ℝ := t ^ 3 * Real.sin (1 / t)

/-- Its samples. -/
noncomputable def sample (k : ℕ) : ℝ := 1 / ((k + 1 / 2) * Real.pi)

theorem wiggle_sample (k : ℕ) : wiggle (sample k) = sample k ^ 3 * (-1) ^ k := by
  have : 1 / sample k = Real.pi / 2 + k * Real.pi := by simp only [sample, one_div, inv_inv]; ring
  rw [wiggle, this, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one]

theorem sample_pos (k : ℕ) : 0 < sample k := by unfold sample; positivity

theorem count_ne_zero {h x y : ℝ} (hh : 0 < h) (hx : x < 0) (hy : 0 < y) : 1 ≤ count h x y := by
  have h1 : ⌊x / h⌋ < 0 := Int.floor_lt.2 (by simpa using div_neg_of_neg_of_pos hx hh)
  have h2 : 0 ≤ ⌊y / h⌋ := Int.floor_nonneg.2 (by positivity)
  simp only [count]; omega

/-- Example 6.1: every step between successive samples changes side, for every mesh of the walls. -/
theorem wiggle_count {h : ℝ} (hh : 0 < h) (k : ℕ) :
    1 ≤ |count h (wiggle (sample (k + 1))) (wiggle (sample k))| := by
  have h1 := pow_pos (sample_pos k) 3
  have h2 := pow_pos (sample_pos (k + 1)) 3
  rw [wiggle_sample, wiggle_sample]
  rcases Nat.even_or_odd k with e | e
  · rw [e.neg_one_pow, (e.add_one).neg_one_pow]
    exact (count_ne_zero hh (by linarith) (by linarith)).trans (le_abs_self _)
  · rw [e.neg_one_pow, (e.add_one).neg_one_pow, count_swap, abs_neg]
    exact (count_ne_zero hh (by linarith) (by linarith)).trans (le_abs_self _)

/-- Example 6.1: with `K ≥ h⁻² + 1` samples the scaled unsigned count is at least `h⁻¹`. -/
theorem wiggle_unbounded {h : ℝ} (hh : 0 < h) {K : ℕ} (hK : h⁻¹ ^ 2 ≤ K) :
    h⁻¹ ≤ h * ∑ k ∈ range K, (|count h (wiggle (sample (k + 1))) (wiggle (sample k))| : ℝ) := by
  have h1 : (K : ℝ) ≤ ∑ k ∈ range K, (|count h (wiggle (sample (k + 1))) (wiggle (sample k))| : ℝ) := by
    have := Finset.sum_le_sum fun k (_ : k ∈ range K) =>
      (show (1 : ℝ) ≤ |(count h (wiggle (sample (k + 1))) (wiggle (sample k)) : ℝ)| by
        exact_mod_cast wiggle_count hh k)
    simpa using this
  calc h⁻¹ = h * h⁻¹ ^ 2 := by field_simp
    _ ≤ _ := by gcongr; exact hK.trans h1

/-- The reading of Example 6.1 is `C¹`. -/
theorem wiggle_contDiff : ContDiff ℝ 1 wiggle := by
  let d : ℝ → ℝ := fun t => 3 * t ^ 2 * Real.sin (1 / t) - t * Real.cos (1 / t)
  have hd : ∀ t, HasDerivAt wiggle (d t) t := by
    intro t
    rcases eq_or_ne t 0 with rfl | ht
    · have : d 0 = 0 := by simp [d]
      rw [this, hasDerivAt_iff_isLittleO]
      simp only [wiggle, sub_zero, smul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul]
      have h1 : (fun t : ℝ => t ^ 3 * Real.sin (1 / t)) =O[nhds 0] fun t => t ^ 3 := by
        refine Asymptotics.isBigO_of_le _ fun x => ?_
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)
      refine h1.trans_isLittleO ?_
      simpa using Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (m := 1) (n := 3) (by norm_num)
    · have h1 : HasDerivAt (fun t : ℝ => 1 / t) (-(1 / t ^ 2)) t := by
        simpa [one_div] using hasDerivAt_inv ht
      have := (hasDerivAt_pow 3 t).mul h1.sin
      refine this.congr_deriv ?_
      simp only [d]; field_simp; ring
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hd t).differentiableAt, ?_⟩
  rw [show deriv wiggle = d from funext fun t => (hd t).deriv]
  refine continuous_iff_continuousAt.2 fun t => ?_
  rcases eq_or_ne t 0 with rfl | ht
  · have hb : ∀ t, |d t| ≤ 3 * t ^ 2 + |t| := fun t => by
      have e1 : |3 * t ^ 2 * Real.sin (1 / t)| ≤ 3 * t ^ 2 := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * t ^ 2)]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
      have e2 : |t * Real.cos (1 / t)| ≤ |t| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      exact (abs_sub _ _).trans (add_le_add e1 e2)
    have h0 : d 0 = 0 := by simp [d]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm hb ?_
    have : Continuous fun t : ℝ => 3 * t ^ 2 + |t| := by fun_prop
    simpa using this.tendsto 0
  · have : ContinuousAt (fun t : ℝ => 1 / t) t := by
      simpa [one_div] using continuousAt_inv₀ ht
    fun_prop

/-! ### Area from weighted crossings -/

/-- The boundary of the rectangle `[a₁, b₁] × [a₂, b₂]`, counted with the weight `y₁`: only the
two vertical edges contribute, each cut into any number of cells. -/
theorem rectangle (h a₁ b₁ : ℝ) (p q : ℕ → ℝ) {m n : ℕ} {a₂ b₂ : ℝ} (hp0 : p 0 = a₂)
    (hpm : p m = b₂) (hq0 : q 0 = b₂) (hqn : q n = a₂) :
    ∑ j ∈ range m, b₁ * (h * count h (p j) (p (j + 1)))
      + ∑ j ∈ range n, a₁ * (h * count h (q j) (q (j + 1))) = (b₁ - a₁) * (h * count h a₂ b₂) := by
  have h1 := congrArg (Int.cast (R := ℝ)) (sum_count h p m)
  have h2 := congrArg (Int.cast (R := ℝ)) (sum_count h q n)
  push_cast at h1 h2
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2, hp0, hpm,
    hq0, hqn, count_swap h a₂ b₂]
  push_cast; ring

end LinearStructures.Counts
