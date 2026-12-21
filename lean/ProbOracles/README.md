# Lean check of `probabilistic_oracles.tex`

The library `ProbOracles` checks *probabilistic_oracles.tex*. It uses only Mathlib, including
its measure theory and its Hoeffding inequality. Everything compiles with no `sorry` and no
added axioms (only Lean's standard `propext`, `Classical.choice`, `Quot.sound`).

In the built PDF, definitions, propositions, lemmas, theorems and remarks share one counter
within each section.

## What was found

One theorem needed an extra hypothesis, and one a small restriction. Both changes have been
made in the `.tex` in this pull request.

1. **Theorem 3.6 (Oracle to generator), "no matter how the runs depend on each other".** The
   union bound needs no independence, but the bound on each run does. The interval asked
   about at step `i` depends on the outcomes of the earlier runs. The definition of a
   confident oracle bounds the failure rate of a run of `R(I, δ; p)` for each fixed `I`. If
   runs may share randomness, as Section 2.2 allows, that does not bound the failure rate of
   the run on the interval that the earlier runs happened to select.

   A counterexample to the statement as it was: let step 0 always succeed and return one of
   `K` different `x`-intervals `I_1, …, I_K`, each with probability `1/K`, with `K ≥ 8/p`. For
   each `k`, let the run on the lower half of `I_k` be bad exactly on a part, of probability
   `p/8`, of the event that step 0 returned `I_k`. Each run is then bad with probability
   `p/8`, within its budget, and the run actually made at step 1 is bad with probability
   `K · p/8 ≥ 1`.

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
- Sharpness and No certification are stated for an event of the right probability in any
  probability space, in place of a constructed coin.

## Where each result is

| Paper | Lean |
| --- | --- |
| (F1), (F2), distance | `Basic.lean`: `RI.Has.meets`, `RI.Has.mono`, `RI.dist_le_len`, `RI.dist_le_abs` |
| Definitions 3.1, 3.2 | `IsGen`, `IsConfidentGen`, `Ans.Range`, `Ans.Good`, `Farther`, `IsOracle` |
| Proposition 3.5 | `ofGen_range`, `ofGen_good`, `IsGen.isOracle_ofGen` |
| Theorem 3.6 | `More.lean`: `bisectStep_len`, `bisectStep_has`, `bisection_budget` |
| Theorem 4.1 (a), (b), (c) | `IsGen.exists_both`, `IsGen.dist_lt`, `IsGen.abs_sub_le`, `IsGen.unique`, `IsConfidentGen.unique`, `IsOracle.not_far`, `IsOracle.abs_sub_le`, `IsOracle.unique` |
| Theorem 4.1, sharpness | `twoPoint_isGen` |
| Theorem 5.1 (Union bound) | `Combine.lean`: `unionOut_short`, `union_bound`; sums: `IsGen.add` |
| Section 5.2, inclusion and exclusion | `independent_product_two`, `independent_product_three` |
| Proposition 5.2 | `probable_comparison` |
| Lemma 6.2 | `Majority.lean`: `IsMajHull.len_le`, `IsMajHull.has`, `exists_isMajHull`, `majHull_len_lt`, `majHull_has` |
| Theorem 6.3 (Amplification) | `amplification`, `runs_for_billionth`, `runs_for_billionth_sharp` |
| Proposition 7.1 | `mix_isGen` |
| Section 8, the computations | `monteCarlo_samples`, `monteCarlo_length`, `arctan_integrand_range`, `arctan_integrand_lipschitz`, `gaussian_halfwidth`, `cauchy_exponent` |
| Proposition 9.2 and the example after it | `calibration`, `uninformative_example` |
| Theorem 9.3, the deterministic step and the exponent | `posterior_weight`, `bvm_exponent` |
| Section 9.3 | `bounded_drift`, `kalman_fixed`, `kalman_fixed_pos`, `kalman_fixed_quantity` |

## Not formalized

- Proposition 3.4 (a `(0, 0)`-oracle is a complete oracle), which needs the definitions of the
  oracles paper, and the bound `2ℓ_0/ε + 1` on the number of steps in Theorem 3.6.
- Products, reciprocals and functions as instances of Theorem 5.1 (sums are done).
- Proposition 7.1, the statement that the two mixtures have the same possible records.
- Section 8 as probability: the Lipschitz bound for the midpoint sum, and the Hoeffding,
  Gaussian and Cauchy tail bounds. Only the arithmetic that turns those bounds into the
  stated numbers of samples and half-widths is checked.
- Theorem 9.3 as a whole (the probabilistic step is Hoeffding applied to the log-likelihood
  ratios), the convergence of the Kalman variance to its fixed point, and the remarks on
  refining grids.
