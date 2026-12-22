import ProbOracles.Combine
import ProbOracles.Majority

/-!
# Sharpness, bisection, no certification, and the computations of Sections 8 and 9
(`probabilistic_oracles.tex`)
-/

namespace ProbOracles

open MeasureTheory Set RI

set_option linter.unusedSectionVars false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-! ### Sharpness of the threshold (Theorem 4.1) -/

/-- The two-point generator: return `0 ∣ 0` on the event `A` and `1 ∣ 1` otherwise. -/
noncomputable def twoPoint (A : Set Ω) (_ε : ℚ) (ω : Ω) : RI :=
  open Classical in if ω ∈ A then RI.pt 0 else RI.pt 1

/-- Theorem 4.1, sharpness: with a fair coin `A`, the two-point generator is a `1/2`-generator
for both `0` and `1`. -/
theorem twoPoint_isGen [IsFiniteMeasure μ] {A : Set Ω} (hA : μ.real A ≤ 1 / 2) (hA' : μ.real Aᶜ ≤ 1 / 2) :
    IsGen μ (twoPoint A) 0 0 (1 / 2) ∧ IsGen μ (twoPoint A) 1 0 (1 / 2) := by
  have hshort : ∀ ε : ℚ, 0 < ε → ∀ ω, (twoPoint A ε ω).len < ε := by
    intro ε hε ω
    unfold twoPoint
    split_ifs <;> simpa [RI.pt, RI.len] using hε
  refine ⟨⟨fun ε hε _ => hshort ε hε, fun ε _ _ => ?_⟩, ⟨fun ε hε _ => hshort ε hε, fun ε _ _ => ?_⟩⟩
  · refine le_trans (measureReal_mono (fun ω hω => ?_)) hA'
    intro hmem
    apply hω
    simp [twoPoint, hmem, RI.pt, RI.Has]
  · refine le_trans (measureReal_mono (fun ω hω => ?_)) hA
    by_contra hmem
    apply hω
    simp [twoPoint, hmem, RI.pt, RI.Has]

/-! ### Oracle to generator (Theorem 3.6): one step, and the budget -/

/-- The lower half of an interval. -/
def RI.left (P : RI) : RI := ⟨P.lo, (P.lo + P.hi) / 2, by linarith [P.le]⟩

/-- The upper half of an interval. -/
def RI.right (P : RI) : RI := ⟨(P.lo + P.hi) / 2, P.hi, by linarith [P.le]⟩

/-- One step of the bisection of Theorem 3.6: the prophecy of a Yes answer if there is one,
and the lower half otherwise. -/
def bisectStep (P : RI) : Ans → Ans → RI
  | .yes J, _ => J
  | .no _, .yes J => J
  | .fail, .yes J => J
  | _, _ => P.left

/-- Theorem 3.6, the length: `ℓ_{i+1} ≤ 2 ℓ_i / 3` on every run, by the Range property alone. -/
theorem bisectStep_len {P : RI} {aL aR : Ans} (hL : aL.Range P.left (P.len / 12))
    (hR : aR.Range P.right (P.len / 12)) : (bisectStep P aL aR).len ≤ 2 * P.len / 3 := by
  have hP := P.len_nonneg
  have key : ∀ J : RI, (J.InHalo P.left (P.len / 12) ∨ J.InHalo P.right (P.len / 12)) →
      J.len ≤ 2 * P.len / 3 := by
    rintro J (h | h) <;>
    · unfold RI.InHalo RI.left RI.right RI.len at *
      simp only at h
      linarith [h.1, h.2]
  have hleft : P.left.len ≤ 2 * P.len / 3 := by
    unfold RI.left RI.len at *; simp only; linarith
  cases aL <;> cases aR <;> simp only [bisectStep] <;>
    first
      | exact key _ (Or.inl hL.2)
      | exact key _ (Or.inr hR.2)
      | exact hleft

/-- Theorem 3.6, the induction step: if `P` is an `x`-interval and both runs are good, the next
interval is an `x`-interval. -/
theorem bisectStep_has {P : RI} {x : ℝ} {aL aR : Ans} {δ : ℚ} (hP : P.Has x)
    (hL : aL.Good x P.left δ) (hR : aR.Good x P.right δ) : (bisectStep P aL aR).Has x := by
  have hsplit : P.left.Has x ∨ P.right.Has x := by
    unfold RI.Has RI.left RI.right at *
    simp only
    rcases le_total x (((P.lo + P.hi) / 2 : ℚ) : ℝ) with h | h
    · exact Or.inl ⟨hP.1, h⟩
    · exact Or.inr ⟨h, hP.2⟩
  cases aL with
  | yes J => exact hL.1 J (Or.inl rfl)
  | no J =>
    have hr : P.right.Has x := hsplit.resolve_left fun h => by
      obtain ⟨J', hJ'⟩ := hL.2.1 h; cases hJ'
    obtain ⟨J', rfl⟩ := hR.2.1 hr
    exact hR.1 J' (Or.inl rfl)
  | fail =>
    have hr : P.right.Has x := hsplit.resolve_left fun h => by
      obtain ⟨J', hJ'⟩ := hL.2.1 h; cases hJ'
    obtain ⟨J', rfl⟩ := hR.2.1 hr
    exact hR.1 J' (Or.inl rfl)

/-- Theorem 3.6, the budget.  Let `P 0, P 1, …` be the intervals of a run and `Bad i` the event
that a run made at step `i` is bad.  If `P 0` is always an `x`-interval, good runs at step `i`
carry `x`-intervals to `x`-intervals, and the event `Bad i` has probability at most
`p / 2^(i+1)`, then with probability at least `1 - p` all of `P 0, …, P n` are `x`-intervals.

The hypothesis on `Bad i` is about the runs actually made at step `i`, whose input depends on
the earlier runs; see the README for why this is more than the definition of a confident
oracle gives. -/
theorem bisection_budget [IsFiniteMeasure μ] {P : ℕ → Ω → RI} {Bad : ℕ → Set Ω} {x p : ℝ}
    (hp : 0 ≤ p) (h0 : ∀ ω, (P 0 ω).Has x)
    (hstep : ∀ i ω, ω ∉ Bad i → (P i ω).Has x → (P (i + 1) ω).Has x)
    (hbad : ∀ i, μ.real (Bad i) ≤ p / 2 ^ (i + 1)) (n : ℕ) :
    μ.real {ω | ∃ i ≤ n, ¬ (P i ω).Has x} ≤ p := by
  have hsub : {ω | ∃ i ≤ n, ¬ (P i ω).Has x} ⊆ ⋃ i ∈ Finset.range n, Bad i := by
    intro ω hω
    by_contra hcon
    simp only [mem_iUnion, Finset.mem_range, not_exists] at hcon
    have hall : ∀ i ≤ n, (P i ω).Has x := by
      intro i
      induction i with
      | zero => exact fun _ => h0 ω
      | succ i ih => exact fun hi => hstep i ω (fun hb => hcon i (by omega) hb) (ih (by omega))
    obtain ⟨i, hi, hne⟩ := hω
    exact hne (hall i hi)
  have hgeom : ∀ n : ℕ, ∑ i ∈ Finset.range n, p / 2 ^ (i + 1) = p * (1 - 1 / 2 ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; field_simp; ring
  calc μ.real {ω | ∃ i ≤ n, ¬ (P i ω).Has x}
      ≤ μ.real (⋃ i ∈ Finset.range n, Bad i) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ i ∈ Finset.range n, μ.real (Bad i) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ Finset.range n, p / 2 ^ (i + 1) := Finset.sum_le_sum fun i _ => hbad i
    _ = p * (1 - 1 / 2 ^ n) := hgeom n
    _ ≤ p := by
      have : (0 : ℝ) ≤ 1 / 2 ^ n := by positivity
      nlinarith

/-! ### No certification (Proposition 7.1) -/

/-- Run `A` on the event `C` and `B` otherwise. -/
noncomputable def mix (C : Set Ω) (A B : ℚ → Ω → RI) (ε : ℚ) (ω : Ω) : RI :=
  open Classical in if ω ∈ C then A ε ω else B ε ω

/-- Proposition 7.1: if every run of `A` is good for `x`, and `A` is run except on an event of
probability at most `p`, the mixture is a `p`-generator for `x`.  Every possible output of the
mixture is a possible output of `A` or of `B`, whichever target the mixture is for. -/
theorem mix_isGen [IsFiniteMeasure μ] {C : Set Ω} {A B : ℚ → Ω → RI} {x p : ℝ}
    (hA : ∀ ε : ℚ, 0 < ε → ∀ ω, (A ε ω).len < ε ∧ (A ε ω).Has x)
    (hB : ∀ ε : ℚ, 0 < ε → ∀ ω, (B ε ω).len < ε) (hC : μ.real Cᶜ ≤ p) :
    IsGen μ (mix C A B) x 0 p := by
  constructor
  · intro ε hε _ ω
    unfold mix
    split_ifs
    · exact (hA ε hε ω).1
    · exact hB ε hε ω
  · intro ε hε _
    refine le_trans (measureReal_mono fun ω hω => ?_) hC
    intro hmem
    apply hω
    simp only [mix, hmem, ite_true]
    exact (hA ε hε ω).2

/-! ### Section 8: the computations in the examples -/

/-- Monte Carlo integration: with `t = ε/8` and `k ≥ 32 ln(2/p)/ε²` samples, the Hoeffding
bound `2 exp(-2kt²)` is at most `p`. -/
theorem monteCarlo_samples {ε p k : ℝ} (hε : 0 < ε) (hp : 0 < p)
    (hk : 32 * Real.log (2 / p) / ε ^ 2 ≤ k) : 2 * Real.exp (-2 * k * (ε / 8) ^ 2) ≤ p := by
  have h1 : Real.log (2 / p) ≤ k * ε ^ 2 / 32 := by
    rw [div_le_iff₀ (by positivity)] at hk
    linarith
  have h2 : Real.exp (-2 * k * (ε / 8) ^ 2) ≤ Real.exp (-Real.log (2 / p)) := by
    apply Real.exp_le_exp.2
    nlinarith
  rw [Real.exp_neg, Real.exp_log (by positivity)] at h2
  have h3 : (2 / p)⁻¹ = p / 2 := by field_simp
  rw [h3] at h2
  linarith

/-- Monte Carlo integration: the interval of half-width `t + Lh/4` with `t = ε/8` and
`Lh/4 < ε/8` is shorter than `ε/2`. -/
theorem monteCarlo_length {ε b : ℝ} (hb : b < ε / 8) : 2 * (ε / 8 + b) < ε / 2 := by linarith

/-- Monte Carlo for `π`: `1/(1+u²)` has values in `[1/2, 1]` on `[0, 1]`. -/
theorem arctan_integrand_range {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    1 / 2 ≤ 1 / (1 + u ^ 2) ∧ 1 / (1 + u ^ 2) ≤ 1 := by
  have hpos : 0 < 1 + u ^ 2 := by positivity
  constructor
  · rw [div_le_div_iff₀ (by norm_num) hpos]; nlinarith
  · rw [div_le_one hpos]; nlinarith

/-- Monte Carlo for `π`: `1/(1+u²)` is Lipschitz with constant `1` on `u ≥ 0`. -/
theorem arctan_integrand_lipschitz {u v : ℝ} (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) : |1 / (1 + u ^ 2) - 1 / (1 + v ^ 2)| ≤ |u - v| := by
  have hu : 0 < 1 + u ^ 2 := by positivity
  have hv : 0 < 1 + v ^ 2 := by positivity
  have heq : 1 / (1 + u ^ 2) - 1 / (1 + v ^ 2) = (v - u) * ((u + v) / ((1 + u ^ 2) * (1 + v ^ 2))) := by
    field_simp; ring
  rw [heq, abs_mul, abs_sub_comm v u]
  have hfac : |(u + v) / ((1 + u ^ 2) * (1 + v ^ 2))| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
    nlinarith [sq_nonneg (u - 1), sq_nonneg (v - 1), mul_nonneg (sq_nonneg u) (sq_nonneg v),
      sq_nonneg (u - 1 / 2), sq_nonneg (v - 1 / 2)]
  calc |u - v| * |(u + v) / ((1 + u ^ 2) * (1 + v ^ 2))| ≤ |u - v| * 1 :=
        mul_le_mul_of_nonneg_left hfac (abs_nonneg _)
    _ = |u - v| := mul_one _

/-- Gaussian noise: with `s = σ √(2 ln(2/p)/k)`, the tail bound `2 exp(-k s²/(2σ²))` is `p`. -/
theorem gaussian_halfwidth {σ p k : ℝ} (hσ : 0 < σ) (hp : 0 < p) (hp2 : p ≤ 2) (hk : 0 < k) :
    2 * Real.exp (-k * (σ * Real.sqrt (2 * Real.log (2 / p) / k)) ^ 2 / (2 * σ ^ 2)) = p := by
  have hlog : 0 ≤ Real.log (2 / p) := Real.log_nonneg (by rw [le_div_iff₀ hp]; linarith)
  have hsq : Real.sqrt (2 * Real.log (2 / p) / k) ^ 2 = 2 * Real.log (2 / p) / k :=
    Real.sq_sqrt (by positivity)
  have : -k * (σ * Real.sqrt (2 * Real.log (2 / p) / k)) ^ 2 / (2 * σ ^ 2) = -Real.log (2 / p) := by
    rw [mul_pow, hsq]; field_simp
  rw [this, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp

/-- Cauchy noise, and Theorem 6.3: the Hoeffding exponent for a count of `k` indicators exceeding
its mean by `k q / 2` is `-k q² / 2`. -/
theorem cauchy_exponent {k q : ℝ} (hk : k ≠ 0) : -2 * (k * q / 2) ^ 2 / k = -k * q ^ 2 / 2 := by
  field_simp

/-! ### Section 9: the Bayesian reading -/

/-- Proposition 9.2 (Calibration on average).  Cells `i` have prior weights `w i` and data `d`
have likelihoods `L i d`.  If for every `d` the chosen set `S d` of cells has posterior weight
at least `1 - p`, then the probability that the cell drawn from the prior lies in `S d` is at
least `1 - p`. -/
theorem calibration {m : ℕ} {D : Type*} [Fintype D] (w : Fin m → ℝ) (L : Fin m → D → ℝ)
    (S : D → Finset (Fin m)) {p : ℝ} (hw : ∑ i, w i = 1) (hL : ∀ i, ∑ d, L i d = 1)
    (hS : ∀ d, (1 - p) * ∑ i, w i * L i d ≤ ∑ i ∈ S d, w i * L i d) :
    1 - p ≤ ∑ d, ∑ i ∈ S d, w i * L i d := by
  have htot : ∑ d, ∑ i, w i * L i d = 1 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hL, mul_one]
    exact hw
  calc 1 - p = (1 - p) * ∑ d, ∑ i, w i * L i d := by rw [htot, mul_one]
    _ = ∑ d, (1 - p) * ∑ i, w i * L i d := Finset.mul_sum _ _ _
    _ ≤ ∑ d, ∑ i ∈ S d, w i * L i d := Finset.sum_le_sum fun d _ => hS d

/-- After Proposition 9.2: with prior weights `0.99` and `0.01` and uninformative data, the
first cell alone has posterior weight at least `0.95`, so the credible interval is always the
first cell. -/
theorem uninformative_example {l : ℝ} (hl : 0 ≤ l) :
    (1 - 0.05) * (0.99 * l + 0.01 * l) ≤ 0.99 * l := by nlinarith

/-- Theorem 9.3 (Data overwhelm the prior), the deterministic step: if every other cell has
posterior weight less than `p/m` times that of cell `i`, then cell `i` has posterior weight
more than `1 - p`. -/
theorem posterior_weight {m : ℕ} (W : Fin m → ℝ) (i : Fin m) {p : ℝ} (hp : 0 < p)
    (hW0 : ∀ j, 0 ≤ W j) (hW : ∑ j, W j = 1) (hO : ∀ j, j ≠ i → W j < p / m * W i) :
    1 - p < W i := by
  classical
  have hm : (0 : ℝ) < m := by exact_mod_cast Fin.pos i
  have hWi : W i ≤ 1 := by
    rw [← hW]; exact Finset.single_le_sum (fun j _ => hW0 j) (Finset.mem_univ i)
  have hsplit : ∑ j, W j = W i + ∑ j ∈ Finset.univ.erase i, W j := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i, W j ≤ ∑ _j ∈ Finset.univ.erase i, p / m * W i :=
    Finset.sum_le_sum fun j hj => (hO j (Finset.ne_of_mem_erase hj)).le
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hrest
  have hcard : ((m - 1 : ℕ) : ℝ) < m := by
    have : m - 1 < m := Nat.sub_lt (Fin.pos i) one_pos
    exact_mod_cast this
  have hW0i : 0 < W i := by
    by_contra h
    have h0 : W i = 0 := le_antisymm (not_lt.1 h) (hW0 i)
    rw [h0] at hrest
    have : ∑ j ∈ Finset.univ.erase i, W j ≤ 0 := by simpa using hrest
    linarith
  have hbound : ((m - 1 : ℕ) : ℝ) * (p / m * W i) < p := by
    have h1 : ((m - 1 : ℕ) : ℝ) * (p / m * W i) = ((m - 1 : ℕ) : ℝ) / m * (p * W i) := by
      field_simp
    rw [h1]
    have h2 : ((m - 1 : ℕ) : ℝ) / m < 1 := (div_lt_one hm).2 hcard
    have h3 : p * W i ≤ p := by nlinarith
    have h4 : 0 < p * W i := mul_pos hp hW0i
    nlinarith
  linarith

/-- Theorem 9.3: the Hoeffding exponent in the proof. -/
theorem bvm_exponent {k κ B : ℝ} (hk : k ≠ 0) (hB : B ≠ 0) :
    -2 * (k * κ / 2) ^ 2 / (k * (2 * B) ^ 2) = -k * κ ^ 2 / (8 * B ^ 2) := by
  field_simp; ring

/-- Bounded drift: an `x_s`-interval widened by `d |t - s|` is an `x_t`-interval. -/
theorem bounded_drift {lo hi xs xt d : ℝ} {n : ℕ} (h : lo ≤ xs ∧ xs ≤ hi)
    (hd : |xt - xs| ≤ d * n) : lo - d * n ≤ xt ∧ xt ≤ hi + d * n := by
  have := abs_le.1 hd
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- The Kalman variance update. -/
noncomputable def kalman (q ρ P : ℝ) : ℝ := (P + q) * ρ / (P + q + ρ)

/-- Random drift: `P* = (-q + √(q² + 4qρ))/2` is a fixed point of the variance update. -/
theorem kalman_fixed {q ρ : ℝ} (hq : 0 < q) (hρ : 0 < ρ) :
    kalman q ρ ((-q + Real.sqrt (q ^ 2 + 4 * q * ρ)) / 2) =
      (-q + Real.sqrt (q ^ 2 + 4 * q * ρ)) / 2 := by
  set s := Real.sqrt (q ^ 2 + 4 * q * ρ) with hs
  have hs2 : s ^ 2 = q ^ 2 + 4 * q * ρ := Real.sq_sqrt (by positivity)
  have hsq : q < s := by
    rw [hs]; apply Real.lt_sqrt_of_sq_lt; nlinarith [mul_pos hq hρ]
  unfold kalman
  rw [div_eq_iff (by linarith)]
  nlinarith

/-- Random drift: the fixed point is positive when `q > 0`. -/
theorem kalman_fixed_pos {q ρ : ℝ} (hq : 0 < q) (hρ : 0 < ρ) :
    0 < (-q + Real.sqrt (q ^ 2 + 4 * q * ρ)) / 2 := by
  have : q < Real.sqrt (q ^ 2 + 4 * q * ρ) := by
    apply Real.lt_sqrt_of_sq_lt; nlinarith [mul_pos hq hρ]
  linarith

/-- Random drift with `q = 0`: `P_t = ρ P₀ / (ρ + t P₀)`. -/
theorem kalman_fixed_quantity {ρ P₀ : ℝ} (hρ : 0 < ρ) (hP : 0 ≤ P₀) (t : ℕ) :
    (kalman 0 ρ)^[t] P₀ = ρ * P₀ / (ρ + t * P₀) := by
  induction t with
  | zero => simp; field_simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold kalman
    have h1 : 0 < ρ + t * P₀ := by positivity
    have h2 : 0 < ρ + (t + 1 : ℕ) * P₀ := by positivity
    push_cast
    push_cast at h2
    field_simp
    ring

end ProbOracles
