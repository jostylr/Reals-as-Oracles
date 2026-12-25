# Lean check of `oracles.tex`

The library `Oracles` states and proves the results of *oracles.tex* (complete, proto,
coarse, graded and guarded oracles). It builds on the library `DedekindRelations` in this same
project, which is the Lean version of the relations paper, and uses its results wherever the
oracles paper quotes that paper. See the project README for build and verification instructions.

Build as described in `lean/README.md`; `lake build` builds both libraries.

Statement numbers below are those of the built PDF: theorems, propositions, lemmas and
corollaries each have their own counter within a section.

## What was found

The mathematics holds up. Two statements needed a change of wording. Both changes have been
made in the `.tex` in this pull request; they are described here as they were found.

1. **Proposition 11.1(a), "with the same prophecies".** `R'(I, δ) = R(I, I_{δ/2})` only runs `R`
   with guards that are symmetric halos, and `R` may answer differently for other guards. So the
   prophecies of `R'` are prophecies of `R`, but not conversely. `lopsided` is a guarded
   proto-oracle of `0` that returns `0 ∣ 0` for symmetric guards and a longer interval
   otherwise; `0 ∣ 1` is one of its prophecies, while the only prophecy of its `R'` is `0 ∣ 0`
   (`lopsided_counterexample`). What is true, and proved: every prophecy of `R'` is a prophecy
   of `R` (`haloOracle_pro`), `R'` is a proto-oracle with the same relation
   (`IsProto.haloOracle`, `haloOracle_rel`), and `R'` is complete if `R` is
   (`IsComplete.haloOracle`). The statement now says "with the same relation", and the proof
   notes that the converse inclusion can fail.
2. **Section 10, "the results hold with the same proofs ... with one adjustment".** Coarse
   Bisection (Proposition 5.3) needs an adjustment too. Its formula
   `|P_n| < |P_0|/2^n + 4η` uses exact midpoints, which need not lie in `D`. Splitting anywhere
   in the middle third, as Section 10 prescribes for the Bisection Algorithm, gives
   `|P_{n+1}| < 2|P_n|/3 + 2η` and so only the bound `6η` in the limit. The conclusion
   "prophecies shorter than `4η + ε`" does hold over every base, by splitting at an element of
   `D` within `ε/8` of the midpoint (`OracleType.Coarse.exists_short`). The formula itself is
   proved under the assumption that the midpoints lie in `D` (`OracleType.Coarse.bisection`),
   which covers `D = ℚ`. Section 10 now describes the split near the midpoint, with the bound
   `|P_n| < |P_0|/2^n + 4η + 2s` for splits within `s` of it (`OracleType.Coarse.exists_shorter`
   is one step).

Smaller remarks, none of which affects a result:

- In the proofs of Propositions 3.2 and 5.3, the strict inequalities `ℓ_n < (2/3)^n ℓ_0` and
  `|P_n| < |P_0|/2^n + 4η(1 - 2^{-n})` are equalities at `n = 0`. The Lean statements use `≤`
  for the first and the stated bound `+ 4η` for the second.
- Proposition 7.2, Theorem 7.1 and Theorem 7.2(a) hold for every oracle-type; coarseness is not
  used, only the definition of `𝒞_η`.
- In the budget example of Section 9, `|J_η| < η` is enough for the grades to be `η`-coarse.
- Theorem 11.1 and Proposition 11.1 treat an interval as unordered. A procedure on pairs of ends
  could answer differently for `(a, b)` and `(b, a)`. Theorem 11.1 holds for every such
  procedure once Closed is asked for the root at either end. Proposition 11.1(a) is proved
  for procedures that do not depend on the order of the two ends of the input, which is what
  the text means.

## How the paper is encoded

- The base is any ordered field `F`, Archimedean where lengths are made small. The paper's `ℚ`
  is one instance. An interval `Ivl F` is recorded by its ends in increasing order.
- A procedure is a function from inputs to the *set* of its possible outputs, so different runs
  may differ. `R(I, δ) ≡ 1` says every possible output is a Yes; `R(I, δ) = 0` says some
  possible output is a No. Separation is the run-wise form (`Proc.sepAt_iff_runs`).
- Everything is stated over a base `D` of Section 10 from the start (`OracleType D`). Taking
  `D` to be the whole field gives Sections 3 to 9.
- The oracle properties are stated for a procedure at one tolerance with a reference set of
  prophecies (`Proc.SepAt`, `Proc.DisjAt`, ...). Proto-oracles ask them for every `δ > 0`, coarse
  oracles for every `δ ≥ η`, graded oracles with the prophecies of all grades.
- A fine generator (`FineGen`) gives for each `ε` the set of its possible outputs.
- The precision `ρ(R)` is not defined; statements about it are given in the "for every `ε`"
  form.
- For Section 7.4, `f` is a total function and the interval extension is asked only for
  intervals inside `U`.
- Guarded oracles (Section 11) live over any linear dense unblocked betweenness space, with
  intervals as pairs of ends, as in `DedekindRelations`.
- As in `DedekindRelations`, **proofs use the order freely** (through the tactic `ivl`, which
  unfolds interval notions to statements about ends). They show the results are true; they do
  not follow the paper's arguments step by step.

## Where each result is

| Paper | Lean |
| --- | --- |
| (D1) to (D7), quoted results | `Intervals.lean`: `rel_meets`, `rel_inter`, `root_mem`, `exists_rel_not_mem`, `rel_iff_forall_meets`, `exists_rel_not_meets`, `exists_rel_disjoint`, `gen_rel`, `mem_gen`, `gen_unique`, `gen_eq_of_meets`, `exists_rel_short`, `rel_iff`, `lt_iff_exists_rel` |
| Lemma 2.1 | `exists_rel_strictIn` |
| (H1), (H2) | `Ivl.inHalo_of_meets`, `Ivl.len_lt_of_inHalo` |
| Section 3.1, 3.2 definitions | `Oracle.lean`: `Out`, `Proc`, `OracleType`, `Existence` ... `Closed`, `IsProto`, `IsComplete`, `IsYesIvl`, `IsNoIvl` |
| Proposition 3.1 Prophetic Intersection | `OracleType.IsProto.pmeet` |
| Proposition 3.2 Bisection Algorithm | `IsProto.exists_short` and the geometric length bound `bisection_count`. The paper derives logarithmic counts from this bound. Lean also proves the sufficient linear counts `bisection_count_mid` (midpoints, `n ≥ 2ℓ/ε`), `bisection_count_third` (middle third, `n ≥ 5ℓ/ε`, Section 10) |
| Corollary 3.1 | `IsProto.fine`, `OracleType.rel`, `rel_iff`, `pro_rel`, `rel_unique` |
| Lemma 3.1 | `not_rel_of_someNo`, `rel_of_pro_subset` |
| Theorem 3.1 | `IsComplete.isYesIvl_iff`, `IsComplete.isNoIvl_iff`, `IsComplete.yes_or_no`, `isRoot_iff`, `equiv_iff`, `equiv_iff_yes` |
| Proposition 3.3 Reflexive oracle | `reflexive`, `reflexive_isComplete`, `reflexive_rel`, `reflexive_isYesIvl`, `exists_complete_oracle` |
| Theorem 3.2 Certification | `certification`, `certification_pt`, `rel_of_pro_strictIn`, `not_rel_of_pro_not_meets` |
| Section 3.5, Goldbach constant | `Examples.lean`: `gJ_fine`, `gConst`, `gConst_isRoot_zero`, `gConst_search`, `goldbach_iff` |
| Theorem 4.1 Completion | `FineGen.oracle`, `oracle_pro`, `oracle_isComplete`, `oracle_rel`, `exists_completion`, `completion_equiv`, `exists_complete_of_fine` |
| Section 4.2, the exact test | `exactTest_isProto`, `exactTest_consistency`, `exactTest_closed`, `exactTest_not_certainty` |
| Proposition 4.1 Order | `lt_iff_pro`, `eps_trichotomy`, `fuzzy_compare` |
| Proposition 4.2 Arithmetic | `Arith.lean`: `FineGen.add_rel`, `neg_rel`, `mul_rel`, `inv_rel` |
| Section 4.4 examples | `singular`, `haloGen`, `randomHalo`, `rational_examples`, `randomHalo_yes_and_no`, `haloGen_not_end`; testing oracles `testOracle_isComplete`, `testHyp_of_strictMono`, `testHyp_root`, `testOracle_root_rel` |
| Section 5.2 definitions | `Coarse.lean`: `Coarse`, `Certain`, `Coherent` |
| Proposition 5.1 Levels | `Coarse.mono`, `Certain.mono`, `isProto_iff_coarse`, `isComplete_iff_coarse` |
| Proposition 5.2 Near Intersection | `Coarse.dist_le`; the two-reading device `twoReading_coarse`, `twoReading_not_coherent`, `twoReading_not_isProto` |
| Proposition 5.3 Coarse Bisection | `Coarse.bisection`, `Coarse.exists_short` |
| Theorem 6.1 Compatibility | `Coarse.comp`, `Coarse.common`, `mem_comp_iff`, `common_subset_comp` |
| Proposition 6.1 Coherent coarse oracles | `Coarse.bracketing_iff`, `common_eq_gen`, `Coarse.coarseFam_of_not_bracketing`, `exists_common_points` |
| Corollary 6.1 | `IsProto.common`, `IsProto.comp`, `IsProto.iInter_comp` |
| Proposition 7.1 | `CoarseWork.lean`: `single`, `single_pro`, `single_coarse`, `single_certain`, `single_coherent`, `single_common` |
| Proposition 7.2 Coarse comparison | `compare_cases`, `compare_lt`, `compare_close`, `compare_close_bisection` |
| Lemma 7.1 Interval soundness | `Arith.lean`: `rel_add`, `rel_neg`, `rel_mul`, `rel_inv`, `ne_zero_of_rel` |
| Theorem 7.1 Coarse arithmetic | `evalI_sound`, `coarse_arith`, `coarse_arith_single`, `coarse_arith_common`, `pad_add_len` |
| Lemma 7.2 | `lipschitz_intervalExt`, `compatAt_of_intervalExt`, `fbar_rel_of_intervalExt` |
| Theorem 7.2 Coarse functions | `coarse_fn`, `coarse_fn_single`, `fnGen`, `fnGen_rel` |
| Section 7.4, an integral from enclosures | `Integral.lean`: `integral_enclosure`, `integral_fine`, `integral_enclosure_coarse`, `coarse_sharp`, `exists_extOn`, `ext_continuousOn` |
| Theorem 8.1 Graded oracles | `Graded.lean`: `GradedOracle.pmeet`, `grade_coarse`, `grade_coherent`, `diag_isProto`, `diag_rel`, `rel_mem_common`, `iInter_comp`, `ofProto_diag` |
| Section 9 examples | `twoReading_*`, `budgetGraded`, `budgetGraded_rel`, `measurement` |
| Section 10, rounding and arithmetic over `D` | `exists_round`, `FineGen.round`, `coarse_arith_round` |
| Proposition 10.1 | `Bases.lean`: `OracleType.certification_base`, `search_stops_of_not_mem`, `search_stalls_of_mem` |
| Section 10, example bases | `isBase_baseFractions`, `isBase_dyadics`, `tenth_not_dyadic`, `search_stops_third`, `search_stops_tenth`, `search_stops_avoid` |
| (G1), (G2) | `Guarded.lean`: `exists_guard`, `exists_guard_sub`, `exists_guard_disjoint` |
| Theorem 11.1 Guarded oracles | `IsProto.pairwiseMeet`, `IsProto.isBracketing`, `GuardedType.rel`, `IsComplete.isYesIvl_iff`, `IsProto.isRoot_iff` |
| Proposition 11.1 | `GuardHalo.lean`: (a) `haloOracle`, `IsProto.haloOracle`, `IsComplete.haloOracle`, `haloOracle_rel`, `lopsided_counterexample`; (b) `FineGen.guarded`, `guarded_isComplete`, `guarded_rel`, `OracleType.exists_guarded` |

Remarks: Newton's method and the series for `e` are in `Newton.lean`; the measuring device, the
Collatz upper bounds and the other claims added in December 2026 are in `Revision.lean`.
`Leftovers.lean` has interval libraries, with `π` as the instance (`libraryGen`,
`realIso_piLibrary`), the floor near an integer (`floor_coarse`), a complete guarded oracle for
every relation over any linear dense unblocked space (`knowing_isComplete`, `knowing_rel`), and
one over a non-Archimedean field without any short prophecy (`exists_guarded_without_short`).

## Not formalized

- Prose: Sections 1, 12, 13, 14, and the discussion paragraphs.
