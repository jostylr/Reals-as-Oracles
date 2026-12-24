import ProbOracles.Hoeffding
import ProbOracles.More

/-!
# Theorem 9.3 (Data overwhelm the prior) in full, and the convergence of the Kalman variance
(Section 9 of `probabilistic-oracles.tex`)

A grid model has cells `Fin m` with prior weights `w`, a finite set `D` of data and likelihoods
`L j d`.  The observations are random variables `d 0, …, d (k-1)` on a probability space, independent,
each with the distribution `L i` of the true cell `i`.
-/

namespace ProbOracles

open MeasureTheory ProbabilityTheory Set

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

section Grid

variable {m k : ℕ} {D : Type*} [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]

/-- The unnormalized posterior weight of cell `j` after the observations `e`. -/
def unnorm (w : Fin m → ℝ) (L : Fin m → D → ℝ) (e : Fin k → D) (j : Fin m) : ℝ :=
  w j * ∏ t, L j (e t)

/-- The posterior weight of cell `j` after the observations `e`. -/
noncomputable def posterior (w : Fin m → ℝ) (L : Fin m → D → ℝ) (e : Fin k → D) (j : Fin m) : ℝ :=
  unnorm w L e j / ∑ l, unnorm w L e l

/-- The log-likelihood ratio of one observation, cell `i` against cell `j`. -/
noncomputable def llr (L : Fin m → D → ℝ) (i j : Fin m) (e : D) : ℝ := Real.log (L i e / L j e)

/-- The Kullback-Leibler divergence `κ_j = D(L i ‖ L j)`. -/
noncomputable def kl (L : Fin m → D → ℝ) (i j : Fin m) : ℝ := ∑ e, L i e * llr L i j e

omit [MeasurableSpace D] [MeasurableSingletonClass D] [Fintype D] in
/-- The likelihood of the observations under `j` is that under `i` times `exp(-S_j)`. -/
theorem prod_eq_exp (L : Fin m → D → ℝ) (hL : ∀ j e, 0 < L j e) (i j : Fin m) (e : Fin k → D) :
    ∏ t, L j (e t) = (∏ t, L i (e t)) * Real.exp (-∑ t, llr L i j (e t)) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  unfold llr
  rw [← Real.log_inv, Real.exp_log (inv_pos.2 (div_pos (hL i _) (hL j _)))]
  have := (hL i (e t)).ne'
  field_simp

omit [MeasurableSpace D] [MeasurableSingletonClass D] [Fintype D] in
/-- The deterministic step of Theorem 9.3: if for every other cell `j` of positive prior weight
the sum `S_j` of log-likelihood ratios exceeds `ln(m w_j / (p w_i))`, then cell `i` has
posterior weight more than `1 - p`. -/
theorem posterior_gt (w : Fin m → ℝ) (L : Fin m → D → ℝ) (hw0 : ∀ j, 0 ≤ w j)
    (hL : ∀ j e, 0 < L j e) (i : Fin m) (hwi : 0 < w i) {p : ℝ} (hp : 0 < p) (e : Fin k → D)
    (hS : ∀ j, j ≠ i → 0 < w j → Real.log (m * w j / (p * w i)) < ∑ t, llr L i j (e t)) :
    1 - p < posterior w L e i := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Fin.pos i
  have hU0 : ∀ j, 0 ≤ unnorm w L e j := fun j =>
    mul_nonneg (hw0 j) (Finset.prod_nonneg fun t _ => (hL j _).le)
  have hUi : 0 < unnorm w L e i := mul_pos hwi (Finset.prod_pos fun t _ => hL i _)
  have htot : 0 < ∑ l, unnorm w L e l :=
    lt_of_lt_of_le hUi (Finset.single_le_sum (fun j _ => hU0 j) (Finset.mem_univ i))
  apply posterior_weight (fun j => posterior w L e j) i hp
  · exact fun j => div_nonneg (hU0 j) htot.le
  · unfold posterior; rw [← Finset.sum_div, div_self htot.ne']
  · intro j hj
    unfold posterior
    rw [← mul_div_assoc, div_lt_div_iff_of_pos_right htot]
    rcases (hw0 j).eq_or_lt with h0 | hpos
    · have : unnorm w L e j = 0 := by simp [unnorm, ← h0]
      rw [this]; positivity
    · have hlog := hS j hj hpos
      have harg : 0 < m * w j / (p * w i) := by positivity
      have hexp : Real.exp (-∑ t, llr L i j (e t)) < p * w i / (m * w j) := by
        have := Real.exp_lt_exp.2 (neg_lt_neg hlog)
        rwa [Real.exp_neg (Real.log _), Real.exp_log harg, inv_div] at this
      have hPi : 0 < ∏ t, L i (e t) := Finset.prod_pos fun t _ => hL i _
      unfold unnorm
      rw [prod_eq_exp L hL i j e]
      calc w j * ((∏ t, L i (e t)) * Real.exp (-∑ t, llr L i j (e t)))
          < w j * ((∏ t, L i (e t)) * (p * w i / (m * w j))) := by gcongr
        _ = p / m * (w i * ∏ t, L i (e t)) := by field_simp

omit [MeasurableSpace D] [MeasurableSingletonClass D] [Fintype D] in
/-- The credible interval contains the true cell: if cell `i` has posterior weight more than
`1 - p` with `p ≤ 1/2`, every set of cells of posterior weight at least `1 - p` contains `i`.
In particular the shortest run of consecutive cells of weight at least `1 - p` does. -/
theorem mem_of_weight {W : Fin m → ℝ} (hW0 : ∀ j, 0 ≤ W j) (hW : ∑ j, W j = 1) {i : Fin m}
    {p : ℝ} (hp : p ≤ 1 / 2) (hi : 1 - p < W i) {S : Finset (Fin m)}
    (hS : 1 - p ≤ ∑ j ∈ S, W j) : i ∈ S := by
  classical
  by_contra hiS
  have h1 : ∑ j ∈ insert i S, W j ≤ ∑ j, W j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hW0 j
  rw [Finset.sum_insert hiS] at h1
  linarith

/-- The mean of a function of an observation with distribution `L i`. -/
theorem integral_obs [IsProbabilityMeasure μ] {X : Ω → D} (hX : Measurable X) {q : D → ℝ}
    (hlaw : ∀ e, μ.real (X ⁻¹' {e}) = q e) (g : D → ℝ) :
    ∫ ω, g (X ω) ∂μ = ∑ e, q e * g e := by
  have hg : AEStronglyMeasurable g (μ.map X) := (measurable_of_finite g).aestronglyMeasurable
  rw [← integral_map hX.aemeasurable hg, integral_fintype (Integrable.of_finite)]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_measureReal_apply hX (measurableSet_singleton e), hlaw, smul_eq_mul]

/-- Theorem 9.3 (Data overwhelm the prior).  The observations `d t` are independent with the
distribution `L i` of the true cell `i`, which has positive prior weight.  All likelihoods are
positive, `B` bounds the log-likelihood ratios, the divergences `κ_j` are positive, and
`k κ_j ≥ 2 ln(m w_j / (p w_i))` for every other cell of positive prior weight.  Then the
posterior weight of cell `i` exceeds `1 - p`, except with probability at most
`∑_{j ≠ i} exp(-k κ_j² / (8 B²))`. -/
theorem data_overwhelm_prior [IsProbabilityMeasure μ] (hk : 0 < k) (w : Fin m → ℝ)
    (L : Fin m → D → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hL : ∀ j e, 0 < L j e) (i : Fin m)
    (hwi : 0 < w i) {p B : ℝ} (hp : 0 < p) (hB : 0 < B)
    (hBd : ∀ j e, |llr L i j e| ≤ B)
    (hκ : ∀ j, j ≠ i → 0 < kl L i j)
    (hkκ : ∀ j, j ≠ i → 0 < w j → 2 * Real.log (m * w j / (p * w i)) ≤ k * kl L i j)
    (d : Fin k → Ω → D) (hd : ∀ t, Measurable (d t)) (hind : iIndepFun d μ)
    (hlaw : ∀ t e, μ.real (d t ⁻¹' {e}) = L i e) :
    μ.real {ω | ¬ (1 - p < posterior w L (fun t => d t ω) i)} ≤
      ∑ j ∈ Finset.univ.erase i, Real.exp (-k * kl L i j ^ 2 / (8 * B ^ 2)) := by
  classical
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  -- the bad event for cell `j`
  let Bad : Fin m → Set Ω := fun j => {ω | ∑ t, (llr L i j (d t ω) - kl L i j) ≤ -(k * kl L i j / 2)}
  have hmean : ∀ j t, ∫ ω, llr L i j (d t ω) ∂μ = kl L i j := fun j t =>
    integral_obs (hd t) (hlaw t) _
  have hbad : ∀ j, j ≠ i → μ.real (Bad j) ≤ Real.exp (-k * kl L i j ^ 2 / (8 * B ^ 2)) := by
    intro j hj
    have h := hoeffding_lower (μ := μ) (X := fun t ω => llr L i j (d t ω)) (a := -B) (b := B)
      (s := k * kl L i j / 2) (by linarith) hk
      (fun t => (measurable_of_finite (llr L i j)).comp (hd t))
      (hind.comp (fun _ => llr L i j) fun _ => measurable_of_finite _)
      (fun t ω => abs_le.1 (hBd j (d t ω))) (by have := hκ j hj; positivity)
    simp only [hmean] at h
    refine h.trans_eq ?_
    congr 1
    have e : B - -B = 2 * B := by ring
    rw [e, bvm_exponent hk'.ne' hB.ne']
  have hincl : {ω | ¬ (1 - p < posterior w L (fun t => d t ω) i)} ⊆
      ⋃ j ∈ Finset.univ.erase i, Bad j := by
    intro ω hω
    by_contra hnot
    apply hω
    apply posterior_gt w L hw0 hL i hwi hp
    intro j hj hwj
    have hnb : ω ∉ Bad j := fun h => hnot (mem_biUnion (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩) h)
    simp only [Bad, mem_ofPred_eq, not_le, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hnb
    have := hkκ j hj hwj
    linarith
  calc μ.real {ω | ¬ (1 - p < posterior w L (fun t => d t ω) i)}
      ≤ μ.real (⋃ j ∈ Finset.univ.erase i, Bad j) := measureReal_mono hincl (measure_ne_top _ _)
    _ ≤ ∑ j ∈ Finset.univ.erase i, μ.real (Bad j) := measureReal_biUnion_finset_le _ _
    _ ≤ _ := Finset.sum_le_sum fun j hj => hbad j (Finset.ne_of_mem_erase hj)

end Grid

/-! ### The Kalman variance converges to its fixed point -/

/-- The positive fixed point `P*`. -/
noncomputable def kalmanFix (q ρ : ℝ) : ℝ := (-q + Real.sqrt (q ^ 2 + 4 * q * ρ)) / 2

/-- One step of the recursion moves the variance closer to `P*` by the factor
`(ρ / (q + ρ))²` at least. -/
theorem kalman_contract {q ρ P : ℝ} (hq : 0 < q) (hρ : 0 < ρ) (hP : 0 ≤ P) :
    |kalman q ρ P - kalmanFix q ρ| ≤ (ρ / (q + ρ)) ^ 2 * |P - kalmanFix q ρ| := by
  have hfix : kalman q ρ (kalmanFix q ρ) = kalmanFix q ρ := kalman_fixed hq hρ
  have hpos : 0 < kalmanFix q ρ := kalman_fixed_pos hq hρ
  set s := kalmanFix q ρ with hs
  have hdiff : kalman q ρ P - kalman q ρ s = ρ ^ 2 * (P - s) / ((P + q + ρ) * (s + q + ρ)) := by
    unfold kalman
    have h1 : P + q + ρ ≠ 0 := by positivity
    have h2 : s + q + ρ ≠ 0 := by positivity
    field_simp
    ring
  rw [← hfix, hdiff, hfix, abs_div, abs_mul, abs_of_pos (by positivity : 0 < ρ ^ 2),
    abs_of_pos (by positivity : 0 < (P + q + ρ) * (s + q + ρ)), div_pow, mul_div_assoc,
    div_mul_eq_mul_div, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
  nlinarith

/-- When `q > 0`, the variances `P_t` converge to `P*`, from any starting value `P₀ ≥ 0`. -/
theorem kalman_tendsto {q ρ P₀ : ℝ} (hq : 0 < q) (hρ : 0 < ρ) (hP : 0 ≤ P₀) :
    Filter.Tendsto (fun t : ℕ => (kalman q ρ)^[t] P₀) Filter.atTop (nhds (kalmanFix q ρ)) := by
  set c := (ρ / (q + ρ)) ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c < 1 := by
    have : ρ / (q + ρ) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    have h0 : 0 ≤ ρ / (q + ρ) := by positivity
    rw [hc]; nlinarith
  have hnn : ∀ t : ℕ, 0 ≤ (kalman q ρ)^[t] P₀ := by
    intro t
    induction t with
    | zero => simpa
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      generalize (kalman q ρ)^[n] P₀ = P at ih
      unfold kalman
      exact div_nonneg (mul_nonneg (by linarith) hρ.le) (by linarith)
  have hbound : ∀ t : ℕ, |(kalman q ρ)^[t] P₀ - kalmanFix q ρ| ≤ c ^ t * |P₀ - kalmanFix q ρ| := by
    intro t
    induction t with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ]
      calc _ ≤ c * |(kalman q ρ)^[n] P₀ - kalmanFix q ρ| := kalman_contract hq hρ (hnn n)
        _ ≤ c * (c ^ n * |P₀ - kalmanFix q ρ|) := mul_le_mul_of_nonneg_left ih hc0
        _ = _ := by ring
  rw [tendsto_iff_dist_tendsto_zero]
  have hlim : Filter.Tendsto (fun t : ℕ => c ^ t * |P₀ - kalmanFix q ρ|) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const _
  exact squeeze_zero (fun t => dist_nonneg) (fun t => by rw [Real.dist_eq]; exact hbound t) hlim

end ProbOracles
