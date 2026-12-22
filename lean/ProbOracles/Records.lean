import ProbOracles.More

/-!
# The step bound of Theorem 3.6 and the records of Proposition 7.1
(`probabilistic_oracles.tex`)
-/

namespace ProbOracles

/-- Theorem 3.6, the number of steps.  If each step shrinks the length to at most two thirds,
then after `n ≥ 2 ℓ₀ / ε` steps the length is below `ε`.  So the bisection stops after at most
`2 ℓ₀ / ε + 1` steps. -/
theorem bisection_steps {ℓ : ℕ → ℚ} (hstep : ∀ i, ℓ (i + 1) ≤ 2 / 3 * ℓ i)
    {ε : ℚ} (hε : 0 < ε) {n : ℕ} (hn : 2 * ℓ 0 / ε ≤ n) : ℓ n < ε := by
  have hpow : ∀ i, ℓ i ≤ (2 / 3) ^ i * ℓ 0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      calc ℓ (i + 1) ≤ 2 / 3 * ℓ i := hstep i
        _ ≤ 2 / 3 * ((2 / 3) ^ i * ℓ 0) := by gcongr
        _ = (2 / 3) ^ (i + 1) * ℓ 0 := by ring
  have hbern : (1 : ℚ) + n * (1 / 2) ≤ (3 / 2) ^ n := by
    have := one_add_mul_le_pow (R := ℚ) (a := 1 / 2) (by norm_num) n
    norm_num at this ⊢
    linarith
  have h32 : (0 : ℚ) < (3 / 2) ^ n := by positivity
  have hinv : ((2 : ℚ) / 3) ^ n = ((3 / 2) ^ n)⁻¹ := by
    rw [← inv_pow]; norm_num
  have hl : ℓ 0 ≤ n * ε / 2 := by
    rw [div_le_iff₀ hε] at hn; linarith
  refine lt_of_le_of_lt (hpow n) ?_
  rw [hinv, inv_mul_lt_iff₀ h32]
  nlinarith

/-- Proposition 7.1, the records.  Let `a ε J` and `b ε J` be the probabilities that the
generators `A` and `B` return `J` on input `ε`, and let `G_x` and `G_y` be the mixtures with
weights `1 - p, p` and `p, 1 - p`.  A finite record of runs, with inputs `ε t` and outputs
`J t`, has positive probability under `G_x` exactly when it has positive probability under
`G_y`.  The probability of a record of runs with fresh randomness is the product over the runs,
also when each input is chosen depending on the earlier outputs. -/
theorem records_iff {ι O : Type*} {n : ℕ} (a b : ι → O → ℝ) (ha : ∀ ε J, 0 ≤ a ε J)
    (hb : ∀ ε J, 0 ≤ b ε J) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ε : Fin n → ι) (J : Fin n → O) :
    0 < ∏ t, ((1 - p) * a (ε t) (J t) + p * b (ε t) (J t)) ↔
      0 < ∏ t, (p * a (ε t) (J t) + (1 - p) * b (ε t) (J t)) := by
  have hq : 0 < 1 - p := by linarith
  have key : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → ∀ c d : ℝ, 0 < c → 0 < d → (0 < c * u + d * v ↔ 0 < u ∨ 0 < v) := by
    intro u v hu hv c d hc hd
    constructor
    · intro h
      by_contra hcon
      push Not at hcon
      have hu0 : u = 0 := le_antisymm hcon.1 hu
      have hv0 : v = 0 := le_antisymm hcon.2 hv
      simp [hu0, hv0] at h
    · rintro (h | h)
      · have := mul_pos hc h; have := mul_nonneg hd.le hv; linarith
      · have := mul_pos hd h; have := mul_nonneg hc.le hu; linarith
  have hnn1 : ∀ t, 0 ≤ (1 - p) * a (ε t) (J t) + p * b (ε t) (J t) := fun t =>
    add_nonneg (mul_nonneg hq.le (ha _ _)) (mul_nonneg hp0.le (hb _ _))
  have hnn2 : ∀ t, 0 ≤ p * a (ε t) (J t) + (1 - p) * b (ε t) (J t) := fun t =>
    add_nonneg (mul_nonneg hp0.le (ha _ _)) (mul_nonneg hq.le (hb _ _))
  have pos_iff : ∀ f : Fin n → ℝ, (∀ t, 0 ≤ f t) → (0 < ∏ t, f t ↔ ∀ t, 0 < f t) := by
    intro f hf
    constructor
    · intro h t
      refine lt_of_le_of_ne (hf t) fun h0 => ?_
      rw [Finset.prod_eq_zero (Finset.mem_univ t) h0.symm] at h
      exact lt_irrefl _ h
    · exact fun h => Finset.prod_pos fun t _ => h t
  rw [pos_iff _ hnn1, pos_iff _ hnn2]
  refine forall_congr' fun t => ?_
  rw [key _ _ (ha _ _) (hb _ _) _ _ hq hp0, key _ _ (ha _ _) (hb _ _) _ _ hp0 hq]

end ProbOracles
