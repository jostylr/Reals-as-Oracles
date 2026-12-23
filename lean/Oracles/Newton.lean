import Mathlib

/-!
# Newton's method and the series for `e` (Section 4.4 of `oracles_short.tex`)

`x` is the root `ⁿ√q` as a real number and `q = xⁿ`; the iterates are rational when the start
and `q` are.
-/

namespace Oracles.Newton

open Filter Topology

/-- The partner `b = q / aⁿ⁻¹` of `a`, with `q = xⁿ` and `n = m + 1`. -/
noncomputable def partner (x : ℝ) (m : ℕ) (a : ℝ) : ℝ := x ^ (m + 1) / a ^ m

/-- The step `a ↦ a + (b - a)/n`. -/
noncomputable def step (x : ℝ) (m : ℕ) (a : ℝ) : ℝ := a + (partner x m a - a) / (m + 1)

variable {x : ℝ} {m : ℕ}

/-- The root lies between `a` and its partner. -/
theorem root_between (hx : 0 < x) {a : ℝ} (ha : 0 < a) :
    (a ≤ x ∧ x ≤ partner x m a) ∨ (partner x m a ≤ x ∧ x ≤ a) := by
  have hp : 0 < a ^ m := pow_pos ha m
  rcases le_total a x with h | h
  · refine Or.inl ⟨h, ?_⟩
    rw [partner, le_div_iff₀ hp, pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le h m) hx.le
  · refine Or.inr ⟨?_, h⟩
    rw [partner, div_le_iff₀ hp, pow_succ, mul_comm x]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le h m) hx.le

theorem step_eq (a : ℝ) : step x m a = (m * a + partner x m a) / (m + 1) := by
  unfold step; field_simp; ring

/-- After one step the iterate is at least the root (Bernoulli's inequality). -/
theorem root_le_step (hx : 0 < x) {a : ℝ} (ha : 0 < a) : x ≤ step x m a := by
  have hm : (0 : ℝ) < m + 1 := by positivity
  have hp : 0 < a ^ m := pow_pos ha m
  -- Bernoulli for `x / a`
  have hb := one_add_mul_sub_le_pow (a := x / a) (by have := div_pos hx ha; linarith) (m + 1)
  rw [div_pow] at hb
  push_cast at hb
  have e : partner x m a = a * (x ^ (m + 1) / a ^ (m + 1)) := by
    unfold partner; rw [pow_succ a]; field_simp
  rw [step_eq, le_div_iff₀ hm, e]
  have h2 := mul_le_mul_of_nonneg_left hb ha.le
  have h3 : a * (1 + ((m : ℝ) + 1) * (x / a - 1)) = a + (m + 1) * (x - a) := by field_simp
  rw [h3] at h2
  linarith

/-- From a point above the root the error shrinks by the factor `m/(m+1)`. -/
theorem step_sub_le (hx : 0 < x) {a : ℝ} (h : x ≤ a) :
    step x m a - x ≤ m / (m + 1) * (a - x) := by
  have ha := hx.trans_le h
  have hb : partner x m a ≤ x := by
    rcases root_between (m := m) hx ha with h' | h'
    · have : a = x := le_antisymm h'.1 h
      subst this
      unfold partner; rw [pow_succ, mul_div_assoc, mul_comm, div_mul_cancel₀ _ (pow_pos ha m).ne']
    · exact h'.1
  rw [step_eq, div_mul_eq_mul_div, div_sub' (by positivity), div_le_div_iff_of_pos_right (by positivity)]
  linarith

/-- The iterates from a positive start stay positive, tend to the root, and the lengths of the
enclosing intervals `a_k ∣ b_k` tend to `0`. -/
theorem newton (hx : 0 < x) {a₀ : ℝ} (h0 : 0 < a₀) :
    (∀ k, 0 < (step x m)^[k] a₀) ∧ Tendsto (fun k => (step x m)^[k] a₀) atTop (𝓝 x) ∧
      Tendsto (fun k => |(step x m)^[k] a₀ - partner x m ((step x m)^[k] a₀)|) atTop (𝓝 0) := by
  have hge : ∀ k, x ≤ (step x m)^[k + 1] a₀ := by
    intro k
    induction k with
    | zero => exact root_le_step hx h0
    | succ k ih => rw [Function.iterate_succ_apply']; exact root_le_step hx (hx.trans_le ih)
  have hpos : ∀ k, 0 < (step x m)^[k] a₀ := by
    rintro (_ | k)
    · exact h0
    · exact hx.trans_le (hge k)
  have hr0 : (0 : ℝ) ≤ m / (m + 1) := by positivity
  have hr1 : (m : ℝ) / (m + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hle : ∀ k, (step x m)^[k + 1] a₀ - x ≤ (m / (m + 1)) ^ k * (step x m a₀ - x) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine (step_sub_le hx (hge k)).trans ?_
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left ih hr0
  have hlim : Tendsto (fun k => (step x m)^[k] a₀) atTop (𝓝 x) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (step x m a₀ - x)
    rw [zero_mul] at h1
    have h2 := squeeze_zero (fun k => sub_nonneg.2 (hge k)) hle h1
    simpa using h2.add_const x
  refine ⟨hpos, hlim, ?_⟩
  have hc : ContinuousAt (fun a => |a - partner x m a|) x := by
    unfold partner
    exact (continuousAt_id.sub (continuousAt_const.div (continuousAt_id.pow m)
      (pow_pos hx m).ne')).abs
  have h3 := hc.tendsto.comp hlim
  have h4 : |x - partner x m x| = 0 := by
    have : partner x m x = x := by
      unfold partner; rw [pow_succ, mul_div_assoc, mul_comm, div_mul_cancel₀ _ (pow_pos hx m).ne']
    rw [this]; simp
  rw [h4] at h3
  exact h3

/-! ### The series for `e` -/

/-- The partial sums `s_N = ∑_{k ≤ N} 1/k!`. -/
noncomputable def eSum (N : ℕ) : ℝ := ∑ k ∈ Finset.range (N + 1), 1 / (k.factorial : ℝ)

/-- `e` lies strictly inside the interval `s_N ∣ s_N + 1/(N!·N)`. -/
theorem e_mem {N : ℕ} (hN : 1 ≤ N) :
    eSum N < Real.exp 1 ∧ Real.exp 1 < eSum N + 1 / (N.factorial * N) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have hf' : (0 : ℝ) < (N + 1).factorial := by exact_mod_cast (N + 1).factorial_pos
  constructor
  · have h := Real.sum_le_exp_of_nonneg (zero_le_one (α := ℝ)) (N + 2)
    simp only [one_pow] at h
    rw [Finset.sum_range_succ] at h
    have : 0 < 1 / ((N + 1).factorial : ℝ) := by positivity
    unfold eSum
    linarith
  · have h := Real.exp_bound' (zero_le_one (α := ℝ)) le_rfl (n := N + 1) N.succ_pos
    simp only [one_pow, one_mul] at h
    refine h.trans_lt ?_
    unfold eSum
    refine add_lt_add_right ?_ _
    rw [Nat.factorial_succ]
    push_cast
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- The intervals become as short as one likes. -/
theorem e_width : Tendsto (fun N : ℕ => 1 / ((N.factorial : ℝ) * N)) atTop (𝓝 0) := by
  refine squeeze_zero (fun N => by positivity) (fun N => ?_) tendsto_one_div_atTop_nhds_zero_nat
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  · have h1 : (1 : ℝ) ≤ N.factorial := by exact_mod_cast N.factorial_pos
    have h2 : (0 : ℝ) < N := by exact_mod_cast hN
    exact one_div_le_one_div_of_le h2 (by nlinarith)

end Oracles.Newton
