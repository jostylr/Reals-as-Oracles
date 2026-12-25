# Lean proofs for the seven papers

## Notable results

- **A complete ordered field from intervals.** Start with any Archimedean ordered field
  `F`, for example ℚ. The relations over `F` form a complete ordered field containing
  a dense copy of `F`. The construction proves the field laws and least upper bounds
  before identifying the result with Mathlib’s ℝ.
- **One proof transfers arithmetic identities.** For two expressions in the field
  operations, choose one common base point for every occurrence of each input on
  both sides. Equality in `F` then forces the two answers to agree to arbitrary
  precision. [Theorem 8](DedekindRelations/Arithmetic.lean) implements this as
  `Expr.identity`, including the nonzero conditions for reciprocals.
- **Roots directly from the five rules.** [Proposition 11.5](DedekindRelations/DirectRoots.lean)
  constructs the nonnegative root for every positive integer degree and nonnegative
  radicand in `F`. A rational power in any proposed gap proves the power identity.
  The [comparison over ℚ](DedekindRelations/FunctionExamples.lean) comes afterward.
  The [book’s argument](../measure/ch09-comparing.tex) begins with a false claim about a cube.
- **Each rule matters.** [Five counterexamples](DedekindRelations/Examples.lean)
  show that each rule can fail while the other four hold. In particular, Separation
  does not imply Inward.

**Verification record for the direct roots revision** (Lean and Mathlib v4.37.1).
All six libraries built. [Audit.lean](Audit.lean) checked 5,802 theorems and found
only `propext`, `Classical.choice` and `Quot.sound`. A separate dependency check
walks the direct root proofs and rejects any use of `Real`, `Relation.realIso` or
the earlier `nthRoot`. The axiom list alone cannot establish that independence.
The [build commands](#building) reproduce both checks and report the current count.

## How the construction works

The first library implements [Real Numbers as Betweenness Relations](../papers/betweenness-relations.tex).
The [statement index](#where-each-result-is) gives the individual declarations.
Here is a reading order for following the construction through the source.

| Step | How Lean proves it |
| --- | --- |
| Specify a point | [Relations](DedekindRelations/Relations.lean) packages a symmetric predicate on endpoint pairs with the five rules. [Generation](DedekindRelations/Generation.lean) proves that a bracketing family determines exactly one relation. |
| Obtain completeness | [TightBlock](DedekindRelations/TightBlock.lean) establishes the tight block property. [Order](DedekindRelations/Order.lean) uses it to obtain a least upper bound for every nonempty set bounded above. |
| Define the operations | [Compatible](DedekindRelations/Compatible.lean) extends functions from base points. [Arithmetic](DedekindRelations/Arithmetic.lean) verifies the estimates for the field operations. [IntervalArithmetic](DedekindRelations/IntervalArithmetic.lean) shows that the paper’s interval formulas generate those same operations. |
| Prove the field laws | [RelationField](DedekindRelations/RelationField.lean) applies the identities theorem, embeds the base field and proves compatibility with order using separated intervals and positive products. |
| Compare constructions | [RudinCuts](DedekindRelations/RudinCuts.lean) checks the lower-cut formulas for sums, negatives and positive products. [Isomorphism](DedekindRelations/Isomorphism.lean) proves that the order identification fixing a common dense subfield preserves arithmetic. |

**Scope.** Many betweenness proofs choose an orientation internally, even when
the statement is order-free. The [encoding notes](#how-the-paper-is-encoded)
explain that choice. Some later results use Mathlib’s ℝ explicitly, including the
[limit characterization](DedekindRelations/Limits.lean). The book has no separate
chapter-by-chapter formalization.

## The other six papers

Each linked guide lists the statements verified, their hypotheses and the parts
left outside the formalization.

| Library | What it checks and how |
| --- | --- |
| [Oracles](Oracles/README.md) | Models a procedure by its possible outputs on each input. Checks refinement, error bounds, arithmetic and integral enclosures. |
| [ProbOracles](ProbOracles/README.md) | Models runs on a common probability space. Bounds the probability of a bad run and states independence where needed. The targets are Mathlib real numbers. |
| [MetricBalls](MetricBalls/README.md) | Builds a metric on locating families of balls and verifies completion and extension criteria. |
| [MedianConvex](MedianConvex/README.md) | Uses maximal bracketing families for median intervals and tests rational polytopes using linear forms. |
| [LinearStructures](LinearStructures/README.md) | Covers both lines and walls and the [spacetime paper](LinearStructures/README.md#from-walls-to-manifolds-and-spacetime). Uses finite intersections of closed sides and guards for refinement. The guide identifies the external geometric recognition results. |

## Building

    cd lean
    lake exe cache get   # downloads prebuilt Mathlib, about 5 minutes
    lake build
    lake env lean Audit.lean   # checks the axioms and independence of the direct root proofs

Lean `v4.37.1` and Mathlib `v4.37.1` are pinned in `lean-toolchain` and `lake-manifest.json`.
Mathlib is fetched into `lean/.lake/`, which is ignored by git. Nothing external is committed.

## When verification runs

[Verify Lean proofs](../.github/workflows/lean.yml) runs on pushes to `main` and pull
requests targeting `main` when Lean sources, the toolchain, Lake configuration,
the dependency manifest or the workflow itself change. Edits only to manuscripts,
the book or documentation skip verification. The PDF release workflow runs
separately on request or on a `papers-*` tag.

For a manual check, open **Actions → Verify Lean proofs → Run workflow** and
choose the branch to check. The workflow builds all six libraries, then runs
`Audit.lean` to check the axioms and the independence of the direct root proofs.

## What was found

The original formalization led to four changes of wording. These notes record the issues before correction.

1. **Dependence on the base, definition of "continuous at x" (Section 10.3).** As written, the
   `x`-interval `I` may be the singleton at a root of `x`. Then the condition holds at every
   rooted relation, part (c) says nothing, and part (b) is false: over the base `ℚ ∖ {0}`, the
   step at `0` satisfies the hypotheses of (b) but is not knowable from that base. Requiring
   the ends of `I` not to be roots of `x` repairs it, and (a), (b), (c) are proved in that
   form (`BaseDependence.lean`). In the proof of (b), the appeal to the first step of the
   Change of base theorem goes the wrong way: that step enlarges an interval, and the proof
   needs a smaller one with ends in `D`. A smaller one exists because the ends are not roots
   (`IsBase.exists_rel_subinterval`).
2. **Independence examples, Consistency (Section 3).** The condition `a ∣ c ∣ d ∣ b` is not
   symmetric in `c` and `d`. The symmetric form "`c` and `d` in `a ∣ b`" works. Consistency
   fails only if some point lies outside `a ∣ b`; if `Q` is `a ∣ b`, the restriction is `x`.
3. **Independence examples, Inward (Section 3).** The condition `q ∤ {v, b}` is asked of `b`
   only, so the relation is not symmetric (`inward_literal_not_symm`). Asking it of either end
   works.
4. **Lemma 6.2 (line up).** The hypothesis that `I` and `K` are disjoint is not needed. A
   sentence after the proof now says so.

## How the paper is encoded

- A linear betweenness space is a type with a middle function on triples, constrained only on
  distinct triples, a pair of distinct points, and the Four-point property. Density and
  Unblocked are separate classes.
- Statements are order-free wherever the paper's are. **Proofs are not**: nearly every proof
  begins by choosing an orientation (`exists_oriented`, proved once from the Four-point
  property) and then argues with `≤`. This is a proof device inside Lean only. It says the
  results are true; it does not check the paper's own order-free arguments step by step.
- A strict chain is a duplicate-free list in which every triple in list order satisfies
  betweenness.
- Intervals are given by their ends, and a family of intervals is a set of pairs of ends.
- In Section 10 the image family uses boxes indexed by any type, with a space for each index.
- The operations of Section 11 are defined as extensions in the sense of Section 10. The
  paper's interval formulas are then shown to give fine families generating the same
  relations.
- From Section 9 on the base is any ordered field, Archimedean from Section 11 on.

## Where each result is

| Paper | Lean |
| --- | --- |
| Lemma 2.1 Transitive | `bet_trans₁`, `bet_trans₂` |
| Prop 2.2 Finite chains | `exists_strictBetChain`, `StrictBetChain.unique` |
| Lemma 2.3 | `interval_subset_interval` |
| Hulls, extremes, tight blocks | `exists_hull_of_finite`, `IsTightBlock.unique` |
| Section 3, IVT example | `ivtRel_isBetRel` |
| Section 3, root interval test | `DirectRoots.isBetRel`, `directNthRoot_rel` (see Proposition 11.5) |
| Section 3, independence | `existence_independent`, `separation_independent`, `consistency_independent`, `singular_independent`, `inward_independent` |
| Lemma 4.1 | `Relation.exists_rel_from` |
| Lemma 4.2 Touching | `Relation.touching` |
| Prop 4.3 Intersection | `Relation.intersection`, `Relation.intersection_cross` |
| Cor 4.4 | `Relation.root_mem`, `Relation.not_rel_of_disjoint` |
| Prop 4.5 Closed | `Relation.closed`, `Rel.closed_iff_inward` |
| Lemmas 4.6, 4.7 | `Relation.exists_disjoint_of_not_rel` |
| Props 4.8, 4.9 | `Relation.rel_iff_forall_inter`, `Relation.exists_disjoint_of_ne` |
| Prop 5.1 | `Relation.isBracketing_family` |
| Theorem 1 Generation | `genRel_isBetRel`, `generate_unique` |
| Section 5, families | `isBracketing_lopsided`, `not_isFineFamily_lopsided`, `generate_lopsided`, `isCoarse_superFamily`, `genRel_superFamily` |
| Cor 5.2 | `Relation.family_maximal`, `exists_relation_of_maximal`, `generate_eq_of_meet` |
| Section 5, after Cor 5.2 | `rooted_generate_of_finite`, `isFineFamily_tailFamily`, `tailFamily_limit`, `isFineFamily_ivtFamily` |
| Lemma 6.1 | `Relation.exists_pairwise_disjoint` |
| Lemma 6.2 | `line_up` |
| Theorem 2 | `Relation.instLinearBetweenness`, `Relation.bet_ofPoint_iff`, `Relation.rel_iff_bet`, `Relation.exists_ofPoint_sbet`, `Relation.bet_iff_of_disjoint` |
| Lemma 6.3 | `setBet_ySide`, `Relation.exists_ofPoint_mem_ySide`, `exists_bet_of_not_mem_ySide` |
| Theorem 3 Tight Block | `Relation.tightBlockProperty` |
| Lemma 7.1, Prop 7.2 | `IsSymCut.convex`, `cutRel_isBetRel` |
| Lemma 7.3, Prop 7.4 | `Relation.exists_isCutOf`, `Relation.IsCutOf.isSymCut` |
| Theorem 4 | `Relation.IsCutOf.cutRelation_eq`, `IsSymCut.isCutOf`, `Relation.isCutOf_ofPoint` |
| Prop 8.1 Orientation | `PLt.trans`, `PLt.trichotomy`, `bet_iff_ple`, `plt_of_plt`, `plt_swap`, `orientation_eq_or` |
| Theorem 5 Least upper bound | `isLUB_of_isTightBlock` |
| Prop 8.2, Cor 8.3 | `Relation.plt_ofPoint`, `Relation.rel_iff_ple`, `Relation.plt_iff_exists`, `Relation.plt_of_disjoint`, `Relation.exists_ofPoint_plt` |
| Prop 9.1 Bisection | `Rel.bisection`, `Relation.bisection` |
| Prop 9.2 | `archimedean_iff_forall_isFine` |
| Prop 9.3 | `isFineFamily_interFamily` |
| Theorem 6 Extension | `pairwiseMeet_imageFamily`, `compatible_iff`, `compatible_of_subset`, `ext_eq_generate`, `ext_rootedAt`, `exists_box_of_ext_rel`, `exists_box_forall_ext_rel` |
| Prop 10.1 | `ext_unique` |
| Section 10.1, criterion | `compatible_iff_approx` |
| Section 10.1, examples | `ext_thomae`, `compatible_thomae`, `compatible_step`, `compatible_inv`, `not_compatible_jump` |
| Composition of extensions | `compatible_comp`, `composition_counterexample` |
| Theorem 7 Change of base | `IsBase.changeBase`, `IsBase.restrict_rel`, `IsBase.restrict_bet` |
| Section 10.2, decimals | `isBase_decimals`, `third_unrooted`, `IsBase.restrict_ofPoint_rooted_iff` |
| Prop 10.2 | `continuousAt_of_knowableFrom`, `knowableFrom_of_continuousAt`, `continuousAt_of_forall_knowableFrom` |
| Section 10.3, floor | `compatible_floor`, `isBase_nonIntegers`, `not_compatible_floor_nonIntegers` |
| Lemma 11.1 | `compatible_add` and the like, `Relation.ofPoint_add` and the like, `isFineFamily_addFam`, `generate_addFam` and the like |
| Theorem 8 Identities | `Expr.identity` |
| Cor 11.2 | `Relation.instField`, `Relation.ofPointHom` |
| Prop 11.3 | `Relation.instIsStrictOrderedRing`, `Relation.instArchimedean`, `Relation.exists_isLUB_of_bddAbove` |
| Prop 11.4 Reciprocals by multiplication | `Relation.inv_rel_iff`, and `Relation.inv_rel_iff_base` over a base `D` |
| Prop 11.5 The power of the root relation | `directNthRoot_zero`, `directNthRoot_nonneg`, `directNthRoot_pow`, `directNthRoot_unique`, `directNthRoot_of_pow` |
| Comparison over ℚ | `nthRoot_rel`, `nthRoot_pow`, `directNthRoot_eq_nthRoot` |
| Section 3, other ways to divide the rules; the remark on mixed tuples after Theorem 6 | `Variants.lean` |
| Section 11, decimal `1/3` | `third_rel_iff` |
| Section 11, Archimedean needed | `isCoarse_add_gapRelation`, `not_compatible_add_gapRelation` |
| Lemma 12.1 | `IsOrdCut.disjoint`, `IsOrdCut.mem_lt_of_lt`, `IsOrdCut.mem_gt_of_lt`, `IsOrdCut.mem_le_of_le`, `IsOrdCut.mem_ge_of_le`, `IsOrdCut.eq_of_subset`, `IsOrdCut.isLowerCut`, `IsLowerCut.compl_eq_upperBounds`, `IsLowerCut.compl_upward`, `IsLowerCut.compl_infinite` |
| Prop 12.2 | `IsLowerCut.existsUnique_isOrdCut` |
| Section 12.1 bijection | `Relation.lowerCutEquiv`, `Relation.rel_iff_sets`, `IsOrdCut.sets_cutRelation` |
| Theorem 9 | `Relation.lt_iff_ltSet_ssubset`, `Relation.ltSet_of_isLUB` |
| Section 12.3, Rudin's operations | `Relation.ltSet_add`, `Relation.ltSet_neg`, `Relation.ltSet_mul_of_pos`, `Relation.ltSet_ofPoint` |
| Theorem 10 | `orderRingIsoOfDense`, `Relation.orderRingIso` |
| not in the paper | `Relation.realIso : Relation F ≃+*o ℝ` |

## Notes on a few entries

- The statement numbers are those of the built PDF, where lemmas, propositions and corollaries
  share one counter in each section.
- **Rudin's field of cuts.** The field of cuts is not rebuilt. Instead the bijection
  `Relation.lowerCutEquiv` is shown to carry the arithmetic of relations to Rudin's
  operations on lower cuts: the sum, the negative, and the product of positive cuts
  (`RudinCuts.lean`). Theorem 10 is proved for any ordered field that contains the base as a
  dense subfield, and `Relation.realIso` gives the isomorphism with Mathlib's `ℝ`.
- **Proposition 11.4 over a base.** `Relation.inv_rel_iff_base` needs only that `D` is a base.
  That `D` contains `1` and is closed under multiplication is not used.
- **The `n`-th root.** For a positive degree and positive radicand `q`, test whether
  `q` lies between the powers of the endpoints clipped at zero. For Inward,
  choose a positive base point whose power is strictly between the clipped endpoint's
  power and `q` (`exists_pow_btwn`). The opposite endpoint may already be a root.
  For zero use the point relation, since the clipped test accepts negative singletons.
  In any Archimedean ordered base field, the resulting nonnegative relation `x`
  has `x ^ n = Relation.ofPoint q`. Otherwise a positive rational power would fit
  strictly in the gap (`exists_rat_pow_btwn`). Testing that rational as an endpoint
  contradicts the assumed gap by monotonicity. Both power-density lemmas
  use ordered-field estimates. `Audit.lean` checks the proof dependencies for use of ℝ.
  Over ℚ, `directNthRoot_eq_nthRoot` then identifies this root with the one
  transported through `realIso` in `FunctionExamples.lean`.
- **The non-Archimedean example.** It is stated for a field with an element above every
  natural number (the paper's `ε` is `1`). The negative of the relation is built from the
  intervals `-I` (`negRelation`), since the operations of Section 11 are only defined for an
  Archimedean base.
- **The Intermediate Value family.** `isFineFamily_ivtFamily` takes `f` from an Archimedean
  ordered field to itself, strictly increasing or strictly decreasing on `a ∣ b`.

## Section 10, inner functions and integrals

`DedekindRelations/InnerFunctions.lean` has the paragraphs added in December 2026: which inner
functions preserve all compatible tests (`inner_iff`), the integral of a compatible function
(`riemann_of_knowable`, `integral_congr_off`, `reciprocal_unbounded`), the limit on algorithms that
use evaluations only (`fool`, `no_algorithm`), and, for Section 12, the intervals of a power
(`pow_width`, `pow_rel`, `pow_short`, `pow_generated`). An algorithm is modelled by what the argument
uses: its output on the zero function depends on finitely many values.

## Not formalized

- Prose remarks that are not stated as results, the comparison table of Section 13, and
  Sections 1, 13 and 14.

The classical reading in Section 10.1 ("`f(q)` has a limit as `q` tends to each irrational") is
`compatible_everywhere_iff_limits` in `DedekindRelations/Limits.lean`, and the extension is that
limit (`realIso_ext_unrooted`).
