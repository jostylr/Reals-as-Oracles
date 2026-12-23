# Lean check of `probabilistic_oracles.tex`

The library `ProbOracles` checks *probabilistic_oracles.tex*. It uses Mathlib, including
its measure theory and its Hoeffding inequality, and, for Proposition 3.4 only, the library
`Oracles`. See the project README for build and verification instructions.

In the built PDF, definitions, propositions, lemmas, theorems and remarks share one counter
within each section.

## What was found

One theorem needed an extra hypothesis, and one a small restriction. Both changes have been
made in the `.tex`.

1. **Theorem 3.6 (Oracle to generator), "no matter how the runs depend on each other".** The
   union bound needs no independence, but the bound on each run does. The interval asked
   about at step `i` depends on the outcomes of the earlier runs. The definition of a
   confident oracle bounds the failure rate of a run of `R(I, δ; p)` for each fixed `I`. If
   runs may share randomness, as Section 2.2 allows, that does not bound the failure rate of
   the run on the interval that the earlier runs happened to select.

   A counterexample to the statement as it was: let step 0 always succeed and return one of
   `K` different `x`-intervals `I_1, …, I_K`, each with probability `1/K`, with `K ≥ 8/p`. For
   each `k`, let the run on the lower half of `I_k` be bad exactly on the event that
   step 0 returned `I_k`. Choose the lower halves distinct. Each fixed input has failure
   probability `1/K ≤ p/8`. The selected run fails with probability one.

   What is true, and proved: Range alone gives `ℓ_{i+1} ≤ 2ℓ_i/3` on every run
   (`bisectStep_len`); if `P_i` is an `x`-interval and both runs at step `i` are good, so is
   `P_{i+1}` (`bisectStep_has`); and if the event that a run made at step `i` is bad has
   probability at most `p/2^{i+1}`, then all of `P_0, …, P_n` are `x`-intervals with
   probability at least `1 - p` (`bisection_budget`). That last hypothesis holds when each
   run uses fresh randomness, since then its failure rate holds given the earlier outcomes.
   The theorem now asks for fresh randomness, and the proof says where it is used.

   The other results combine runs on inputs fixed in advance (Theorems 5.1 and 6.3,
   Propositions 3.5 and 5.2), so they are not affected.
2. **Theorem 9.3, the condition `kκ_j ≥ 2 ln(m w_j / (p w_i))`.** For a cell with `w_j = 0` the
   logarithm is not defined. Such a cell has posterior weight `0` and needs no condition. The
   statement now asks the condition for `j` with `w_j > 0`.

Smaller remarks, none of which affects a result:

- After Theorem 6.3, "166 runs" is exact: the bound is below `10⁻⁹` for `k = 166`
  (`runs_for_billionth`) and above it for `k = 165` (`runs_for_billionth_sharp`).
- `1/(1 + u²)` is Lipschitz with constant `1` on all of `u ≥ 0`, not only on `[0, 1]`
  (`arctan_integrand_lipschitz`).
- Amplification uses independence only of the events "run `j` is bad".
- The second round of checking (Proposition 3.4, the Section 8 probability bounds, Theorem 9.3
  in full, the Kalman limit) found nothing to correct.
- The median bound of Section 8.3 holds for any value with at least half of the readings on
  each side, so `k` need not be odd (`median_bound`).

## How the paper is encoded

- A real number is an element of Mathlib's `ℝ`. By fact (F5), a rational interval `a ∣ b` is
  an `x`-interval exactly when `a ≤ x ≤ b`, and that is the definition used (`RI.Has`). The
  facts (F1) to (F4) are then immediate, and the companion Lean libraries are not imported.
- A random procedure is a function of a sample point `ω` of a probability space `(Ω, μ)`.
  Runs considered together are functions on the same `Ω`, so nothing is assumed about their
  joint distribution. Independence is Mathlib's `iIndepSet`.
- "A run is good with probability at least `1 - p`" is stated as "the bad runs have
  probability at most `p`" (`μ.real {ω | ¬ …} ≤ p`). No measurability is needed for this,
  except in Amplification, where the bad events are assumed measurable.
- Theorem 5.1 is stated for one `ε` and one admissible `t`: the modulus enters as the
  hypothesis that `F` returns intervals shorter than `ε` on inputs shorter than `t`.
- The majority hull is characterised (`IsMajHull`: ends in `M`, contains `M`), shown to exist
  when `M` is not empty, and then chosen (`majHull`).
- Proposition 3.4 is the exception to the first two points: it is stated with the definitions
  of the library `Oracles`, where `x` is a relation over an ordered field and an oracle-type
  gives the set of its possible outputs.
- Hoeffding's inequality is derived in the form of Section 2.2 from Mathlib's sub-Gaussian
  version (`hoeffding_upper`, `hoeffding_lower`, `hoeffding_average`).
- In Section 8.1 the function is defined on the real line with a global Lipschitz bound, the
  number of cells is any `n ≥ 1`, and the integral is Mathlib's. In Sections 8.2 and 8.3 the
  errors have Mathlib's `gaussianReal` and `cauchyMeasure` laws.
- In Theorem 9.3 the observations are independent random variables with values in a finite
  type. The conclusion is that the true cell has posterior weight above `1 - p`; that the
  credible interval then contains the cell is `mem_of_weight`, for any set of cells of
  weight at least `1 - p`.
- In Proposition 7.1 a record of runs with fresh randomness has as probability the product of
  the probabilities of its outputs, which also covers inputs chosen from earlier outputs.
- Sharpness and No certification are stated for an event of the right probability in any
  probability space, in place of a constructed coin.

## Where each result is

| Paper | Lean |
| --- | --- |
| (F1), (F2), distance | `Basic.lean`: `RI.Has.meets`, `RI.Has.mono`, `RI.dist_le_len`, `RI.dist_le_abs` |
| Section 2.2, Hoeffding | `Hoeffding.lean`: `hoeffding_upper`, `hoeffding_lower`, `hoeffding_average` |
| Definitions 3.1, 3.2 | `IsGen`, `IsConfidentGen`, `Ans.Range`, `Ans.Good`, `Farther`, `IsOracle` |
| Proposition 3.4 | `Certain.lean`: `GoodOut`, `pro_rel`, `isComplete_of_good`, `rel_of_good` |
| Proposition 3.5 | `ofGen_range`, `ofGen_good`, `IsGen.isOracle_ofGen` |
| Theorem 3.6 | `More.lean`: `bisectStep_len`, `bisectStep_has`, `bisection_budget`; number of steps: `Records.lean`: `bisection_steps` |
| Theorem 4.1 (a), (b), (c) | `IsGen.exists_both`, `IsGen.dist_lt`, `IsGen.abs_sub_le`, `IsGen.unique`, `IsConfidentGen.unique`, `IsOracle.not_far`, `IsOracle.abs_sub_le`, `IsOracle.unique` |
| Theorem 4.1, sharpness | `twoPoint_isGen` |
| Theorem 5.1 (Union bound) | `Combine.lean`: `unionOut_short`, `union_bound`; sums: `IsGen.add` |
| Section 5.2, inclusion and exclusion | `independent_product_two`, `independent_product_three` |
| Proposition 5.2 | `probable_comparison` |
| Lemma 6.2 | `Majority.lean`: `IsMajHull.len_le`, `IsMajHull.has`, `exists_isMajHull`, `majHull_len_lt`, `majHull_has` |
| Theorem 6.3 (Amplification) | `amplification`, `runs_for_billionth`, `runs_for_billionth_sharp` |
| Proposition 7.1 | `mix_isGen`; records: `Records.lean`: `records_iff` |
| Section 8.1 (Monte Carlo) | `MonteCarlo.lean`: `cell_bound`, `midpoint_bound`, `monteCarlo` |
| Section 8.2 (Gaussian noise) | `Noise.lean`: `hasSubgaussianMGF_of_gaussian`, `gaussian_sum_tail`, `gaussian_readings` |
| Section 8.3 (Cauchy noise) | `Noise.lean`: `cauchy_Ioi`, `cauchy_Iic_neg`, `cauchy_Icc`, `count_tail`, `median_bound`, `cauchy_median` |
| Section 8, the computations | `monteCarlo_samples`, `monteCarlo_length`, `arctan_integrand_range`, `arctan_integrand_lipschitz`, `gaussian_halfwidth`, `cauchy_exponent` |
| Proposition 9.2 and the example after it | `calibration`, `uninformative_example` |
| Theorem 9.3 | `Bayes.lean`: `posterior`, `llr`, `kl`, `posterior_gt`, `integral_obs`, `data_overwhelm_prior`, `mem_of_weight`; also `posterior_weight`, `bvm_exponent` |
| Section 8.2 (rounded Gaussian readings) | `Rounded.lean`: `rounded_budget`, `rounded_generator` |
| Claims added in December 2026 | `Revision.lean`: `union_attained`, `independent_product` (Section 5); `mixture_records`, `reused_coin` (Section 4); `near_bias_allocation`, `cube_midpoint` (Section 8.1); `kalman_deriv`, `kalman_asymptotic` (Section 9) |
| Section 9.3 | `bounded_drift`, `kalman_fixed`, `kalman_fixed_pos`, `kalman_fixed_quantity`; `Bayes.lean`: `kalman_contract`, `kalman_tendsto` |

## Not formalized

- The discussion of trajectory assumptions.
- Theorem 3.6 as one statement about a constructed random procedure. Its three ingredients
  and the number of steps are checked separately, as listed above.
- Products, reciprocals and functions as instances of Theorem 5.1 (sums are done). The
  interval soundness they rest on, fact (F6), is checked in the library `Oracles`
  (`rel_add`, `rel_mul`, `rel_inv` in `Oracles/Arith.lean`).
- In Section 8.1, the passage from the integral to the relation generated by the Riemann
  bounds of a function on the rationals, and the final scaling by `4` for `π`.
- In Section 8.3, the statement that the average of `k` Cauchy errors is again Cauchy. It is
  a classical fact, used only as motivation, and Mathlib does not have it.
- In Section 9, the remarks on refining grids and on combining beliefs, and the Kalman
  variance formula itself as a statement about Gaussian posteriors (the recursion, its fixed
  point and its limit are checked as real-number facts).
