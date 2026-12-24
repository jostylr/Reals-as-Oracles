import ProbOracles.Combine
import ProbOracles.MonteCarlo
import ProbOracles.More

/-!
# Smaller claims added to `probabilistic-oracles.tex` in the December revision

* Section 5: the union bound is attained; the independent product differs from it only in
  second order.
* Section 4: two mixtures have the same possible finite records, and freshness matters.
* Section 8.1: the allocation near the bias-limited width.
* Section 9: the Kalman update is a contraction with the stated derivative bound, and its fixed
  point is asymptotic to `√(qρ)`.
-/

namespace ProbOracles

open MeasureTheory ProbabilityTheory Set Filter Topology

/-- The union bound is attained.  For rational rates `a/N`, `b/N` with `a + b ≤ N`, one uniform
number `u < N` drives two generators, the first failing exactly when `u < a` and the second exactly
when `a ≤ u < a + b`.  The probability that one of them fails is exactly `a/N + b/N`. -/
theorem union_attained {N a b : ℕ} (_hN : 0 < N) (hab : a + b ≤ N) :
    (((Finset.range N).filter fun u => u < a).card : ℚ) / N = a / N ∧
    (((Finset.range N).filter fun u => a ≤ u ∧ u < a + b).card : ℚ) / N = b / N ∧
    (((Finset.range N).filter fun u => u < a ∨ (a ≤ u ∧ u < a + b)).card : ℚ) / N = a / N + b / N := by
  have e1 : (Finset.range N).filter (fun u => u < a) = Finset.range a := by
    ext u; simp; omega
  have e2 : (Finset.range N).filter (fun u => a ≤ u ∧ u < a + b) = Finset.Ico a (a + b) := by
    ext u; simp; omega
  have e3 : (Finset.range N).filter (fun u => u < a ∨ (a ≤ u ∧ u < a + b)) = Finset.range (a + b) := by
    ext u; simp; omega
  rw [e1, e2, e3]
  refine ⟨by simp, by simp, ?_⟩
  simp only [Finset.card_range]; push_cast; ring

/-- For arbitrary rates: consecutive subintervals of a uniform draw on `[0, 1]`.  If each failure
moves the output by a nonzero amount, the sum of the two outputs is wrong exactly on the union. -/
theorem union_attained_real {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    volume.real (Ico 0 p) = p ∧ volume.real (Ico p (p + q)) = q ∧
      volume.real {t | (Ico 0 p).indicator (1 : ℝ → ℝ) t + (Ico p (p + q)).indicator 1 t ≠ 0} = p + q := by
  have e : {t | (Ico 0 p).indicator (1 : ℝ → ℝ) t + (Ico p (p + q)).indicator 1 t ≠ 0} = Ico 0 (p + q) := by
    ext t
    by_cases h1 : t ∈ Ico 0 p <;> by_cases h2 : t ∈ Ico p (p + q) <;>
      simp only [mem_ofPred_eq, indicator_of_mem, indicator_of_notMem, h1, h2, not_false_eq_true, Pi.one_apply] <;>
      simp only [mem_Ico, not_and, not_lt] at h1 h2 ⊢ <;> norm_num <;> grind
  rw [e]
  refine ⟨?_, ?_, ?_⟩ <;> rw [Real.volume_real_Ico_of_le (by linarith)] <;> ring

/-- `1 - ∏ (1 - pᵢ)` lies between `∑ pᵢ - ∑_{i<j} pᵢ pⱼ` and `∑ pᵢ`. -/
theorem independent_product (n : ℕ) (p : ℕ → ℝ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) :
    ∑ i ∈ Finset.range n, p i - ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, p i * p j ≤
      1 - ∏ i ∈ Finset.range n, (1 - p i) ∧
    1 - ∏ i ∈ Finset.range n, (1 - p i) ≤ ∑ i ∈ Finset.range n, p i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.prod_range_succ, ← Finset.sum_mul]
    have hP : 0 ≤ ∏ i ∈ Finset.range n, (1 - p i) := Finset.prod_nonneg fun i _ => by linarith [h1 i]
    have hP1 : ∏ i ∈ Finset.range n, (1 - p i) ≤ 1 := by
      have hS : 0 ≤ ∑ i ∈ Finset.range n, p i := Finset.sum_nonneg fun i _ => h0 i
      clear ih hP hS
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.prod_range_succ]
        have : 0 ≤ ∏ i ∈ Finset.range n, (1 - p i) := Finset.prod_nonneg fun i _ => by linarith [h1 i]
        nlinarith [h0 n]
    have a := mul_le_mul_of_nonneg_right ih.2 (h0 n)
    have b := mul_le_mul_of_nonneg_right hP1 (h0 n)
    constructor <;> nlinarith [ih.1, ih.2, h0 n]

/-- Two mixtures with rates `1 - p, p` and `p, 1 - p` of the same two output laws `a`, `b` give
positive mass to the same finite records, when each run draws its mixture coin afresh. -/
theorem mixture_records {O : Type*} (a b : O → ℝ) (ha : ∀ o, 0 ≤ a o) (hb : ∀ o, 0 ≤ b o) {p : ℝ}
    (h0 : 0 < p) (h1 : p < 1) (r : List O) :
    0 < (r.map fun o => (1 - p) * a o + p * b o).prod ↔ 0 < (r.map fun o => p * a o + (1 - p) * b o).prod := by
  have key : ∀ s t : ℝ, 0 < s → 0 < t → ∀ o, 0 < s * a o + t * b o ↔ (0 < a o ∨ 0 < b o) := by
    intro s t hs ht o
    constructor
    · intro h
      by_contra hc
      push Not at hc
      nlinarith [ha o, hb o]
    · rintro (h | h)
      · have := mul_pos hs h; have := mul_nonneg ht.le (hb o); linarith
      · have := mul_pos ht h; have := mul_nonneg hs.le (ha o); linarith
  have prod : ∀ s t : ℝ, 0 < s → 0 < t → ∀ r : List O,
      (0 < (r.map fun o => s * a o + t * b o).prod ↔ ∀ o ∈ r, 0 < a o ∨ 0 < b o) := by
    intro s t hs ht r
    have hn : ∀ o, 0 ≤ s * a o + t * b o := fun o =>
      add_nonneg (mul_nonneg hs.le (ha o)) (mul_nonneg ht.le (hb o))
    induction r with
    | nil => simp
    | cons o r ih =>
      have hr : 0 ≤ (r.map fun o => s * a o + t * b o).prod :=
        List.prod_nonneg fun x hx => by
          obtain ⟨o, _, rfl⟩ := List.mem_map.1 hx; exact hn o
      simp only [List.map_cons, List.prod_cons, List.mem_cons, forall_eq_or_imp]
      refine Iff.trans ?_ (and_congr (key s t hs ht o) ih)
      constructor
      · intro h
        have h2 := (hn o).lt_of_ne fun e => by rw [← e, zero_mul] at h; exact lt_irrefl _ h
        exact ⟨h2, (pos_iff_pos_of_mul_pos h).1 h2⟩
      · exact fun h => mul_pos h.1 h.2
  rw [prod (1 - p) p (by linarith) h0 r, prod p (1 - p) h0 (by linarith) r]

/-- Freshness matters: if the coin is drawn once and reused, a record showing both outputs of two
distinguishable deterministic procedures has probability zero, while with fresh coins it has
probability `p (1 - p) > 0`. -/
theorem reused_coin {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    let coin : Bool → ℝ := fun c => bif c then 1 - p else p
    let out : Bool → Bool := id
    (∑ c, if out c = true ∧ out c = false then coin c else 0) = 0 ∧
    0 < ∑ c, ∑ c', if out c = true ∧ out c' = false then coin c * coin c' else 0 := by
  simp only [Fintype.sum_bool, id]
  constructor
  · simp
  · simp; exact mul_pos (by linarith) h0

/-- Section 8.1, near the bias-limited width: with `0 < t < (ε - Lh/2)/2` the interval of radius
`t + Lh/4` is shorter than `ε`, and `k ≥ ln(2/p)/(2t²)` samples give failure rate at most `p`. -/
theorem near_bias_allocation {L h ε t p : ℝ} {k : ℕ} (ht : 0 < t) (ht2 : t < (ε - L * h / 2) / 2)
    (hp : 0 < p) (hk : Real.log (2 / p) / (2 * t ^ 2) ≤ k) :
    2 * (t + L * h / 4) < ε ∧ 2 * Real.exp (-2 * k * t ^ 2) ≤ p := by
  refine ⟨by linarith, ?_⟩
  rw [div_le_iff₀ (by positivity)] at hk
  have h1 : Real.exp (-2 * k * t ^ 2) ≤ Real.exp (-Real.log (2 / p)) :=
    Real.exp_le_exp.2 (by linarith)
  rw [Real.exp_neg, Real.exp_log (by positivity)] at h1
  calc _ ≤ 2 * (2 / p)⁻¹ := by linarith
    _ = p := by field_simp

/-- Section 8.1: on a `d`-cube of side `h` the Euclidean distance to the midpoint is at most
`√d h / 2`. -/
theorem cube_midpoint {d : ℕ} {h : ℝ} (hh : 0 ≤ h) (z c : EuclideanSpace ℝ (Fin d))
    (hz : ∀ i, |z i - c i| ≤ h / 2) : ‖z - c‖ ≤ √d * h / 2 := by
  rw [EuclideanSpace.norm_eq]
  have : √d * h / 2 = √(d * (h / 2) ^ 2) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by linarith)]; ring
  rw [this]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, ‖(z - c) i‖ ^ 2 ≤ ∑ _i : Fin d, (h / 2) ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (by
          rw [Real.norm_eq_abs]; exact hz i) 2
    _ = _ := by simp

/-- The derivative of the Kalman update is `ρ²/(P + q + ρ)²`, at most `ρ²/(q + ρ)² < 1` for
`P ≥ 0`. -/
theorem kalman_deriv {q ρ P : ℝ} (hq : 0 < q) (hρ : 0 < ρ) (hP : 0 ≤ P) :
    HasDerivAt (kalman q ρ) (ρ ^ 2 / (P + q + ρ) ^ 2) P ∧
      ρ ^ 2 / (P + q + ρ) ^ 2 ≤ ρ ^ 2 / (q + ρ) ^ 2 ∧ ρ ^ 2 / (q + ρ) ^ 2 < 1 := by
  have hs : 0 < P + q + ρ := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun P => (P + q) * ρ) ρ P := by
      simpa using ((hasDerivAt_id P).add_const q).mul_const ρ
    have h2 : HasDerivAt (fun P => P + q + ρ) 1 P := ((hasDerivAt_id P).add_const q).add_const ρ
    have := h1.div h2 hs.ne'
    convert this using 1
    congr 1; ring
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by linarith) (by linarith) 2)
  · rw [div_lt_one (by positivity)]; exact pow_lt_pow_left₀ (by linarith) hρ.le two_ne_zero

/-- The limiting variance is asymptotic to `√(qρ)` as `q/ρ → 0`: with `s = √(q/ρ)` the quotient is
`√(1 + s²/4) - s/2`. -/
theorem kalman_asymptotic {q ρ : ℝ} (hq : 0 < q) (hρ : 0 < ρ) :
    (-q + √(q ^ 2 + 4 * q * ρ)) / 2 / √(q * ρ) = √(1 + √(q / ρ) ^ 2 / 4) - √(q / ρ) / 2 ∧
    Tendsto (fun s : ℝ => √(1 + s ^ 2 / 4) - s / 2) (𝓝 0) (𝓝 1) := by
  constructor
  · obtain ⟨a, ha, rfl⟩ : ∃ a : ℝ, 0 < a ∧ q = a ^ 2 := ⟨√q, Real.sqrt_pos.2 hq, (Real.sq_sqrt hq.le).symm⟩
    obtain ⟨b, hb, rfl⟩ : ∃ b : ℝ, 0 < b ∧ ρ = b ^ 2 := ⟨√ρ, Real.sqrt_pos.2 hρ, (Real.sq_sqrt hρ.le).symm⟩
    have e1 : √(a ^ 2 / b ^ 2) = a / b := by rw [← div_pow, Real.sqrt_sq (by positivity)]
    have e2 : √(a ^ 2 * b ^ 2) = a * b := by rw [← mul_pow, Real.sqrt_sq (by positivity)]
    have e3 : (a ^ 2) ^ 2 + 4 * a ^ 2 * b ^ 2 = (2 * a * b) ^ 2 * (1 + (a / b) ^ 2 / 4) := by field_simp; ring
    rw [e1, e2, e3, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    field_simp
    ring
  · have : ContinuousAt (fun s : ℝ => √(1 + s ^ 2 / 4) - s / 2) 0 := by fun_prop
    have h := this.tendsto
    simpa using h

end ProbOracles
