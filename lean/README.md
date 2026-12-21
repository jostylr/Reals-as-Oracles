# Lean check of `dedekind-relations.tex`

This folder is a Lean 4 project that states and proves the results of
*dedekind-relations.tex*. Everything in it compiles with no `sorry` and no added axioms
(only Lean's standard `propext`, `Classical.choice`, `Quot.sound`).

## Building

    cd lean
    lake exe cache get   # downloads prebuilt Mathlib, about 5 minutes
    lake build

Lean `v4.37.1` and Mathlib `v4.37.1` are pinned in `lean-toolchain` and `lake-manifest.json`.
Mathlib is fetched into `lean/.lake/`, which is ignored by git. Nothing external is committed.

## What was found

The mathematics holds up. Four places need a change of wording.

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
4. **Lemma 6.2 (line up).** The hypothesis that `I` and `K` are disjoint is not needed.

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
| Prop 2.1 Finite chains | `exists_strictBetChain`, `StrictBetChain.unique` |
| Lemma 2.2 | `interval_subset_interval` |
| Hulls, extremes, tight blocks | `exists_hull_of_finite`, `IsTightBlock.unique` |
| Section 3, IVT example | `ivtRel_isBetRel` |
| Section 3, independence | `existence_independent`, `separation_independent`, `consistency_independent`, `singular_independent`, `inward_independent` |
| Lemma 4.1 | `Relation.exists_rel_from` |
| Lemma 4.2 Touching | `Relation.touching` |
| Prop 4.1 Intersection | `Relation.intersection`, `Relation.intersection_cross` |
| Cor 4.1 | `Relation.root_mem`, `Relation.not_rel_of_disjoint` |
| Prop 4.2 Closed | `Relation.closed`, `Rel.closed_iff_inward` |
| Lemmas 4.3, 4.4 | `Relation.exists_disjoint_of_not_rel` |
| Props 4.3, 4.4 | `Relation.rel_iff_forall_inter`, `Relation.exists_disjoint_of_ne` |
| Prop 5.1 | `Relation.isBracketing_family` |
| Theorem 1 Generation | `genRel_isBetRel`, `generate_unique` |
| Cor 5.1 | `Relation.family_maximal`, `exists_relation_of_maximal`, `generate_eq_of_meet` |
| Lemma 6.1 | `Relation.exists_pairwise_disjoint` |
| Lemma 6.2 | `line_up` |
| Theorem 2 | `Relation.instLinearBetweenness`, `Relation.bet_ofPoint_iff`, `Relation.rel_iff_bet`, `Relation.exists_ofPoint_sbet`, `Relation.bet_iff_of_disjoint` |
| Lemma 6.3 | `setBet_ySide`, `Relation.exists_ofPoint_mem_ySide`, `exists_bet_of_not_mem_ySide` |
| Theorem 3 Tight Block | `Relation.tightBlockProperty` |
| Lemma 7.1, Prop 7.1 | `IsSymCut.convex`, `cutRel_isBetRel` |
| Lemma 7.2, Prop 7.2 | `Relation.exists_isCutOf`, `Relation.IsCutOf.isSymCut` |
| Theorem 4 | `Relation.IsCutOf.cutRelation_eq`, `IsSymCut.isCutOf`, `Relation.isCutOf_ofPoint` |
| Prop 8.1 Orientation | `PLt.trans`, `PLt.trichotomy`, `bet_iff_ple`, `plt_of_plt`, `plt_swap`, `orientation_eq_or` |
| Theorem 5 Least upper bound | `isLUB_of_isTightBlock` |
| Prop 8.2, Cor 8.1 | `Relation.plt_ofPoint`, `Relation.rel_iff_ple`, `Relation.plt_iff_exists`, `Relation.plt_of_disjoint`, `Relation.exists_ofPoint_plt` |
| Prop 9.1 Bisection | `Rel.bisection`, `Relation.bisection` |
| Prop 9.2 | `archimedean_iff_forall_isFine` |
| Prop 9.3 | `isFineFamily_interFamily` |
| Theorem 6 Extension | `pairwiseMeet_imageFamily`, `compatible_iff`, `compatible_of_subset`, `ext_eq_generate`, `ext_rootedAt`, `exists_box_of_ext_rel`, `exists_box_forall_ext_rel` |
| Prop 10.1 | `ext_unique` |
| Composition of extensions | `compatible_comp` |
| Theorem 7 Change of base | `IsBase.changeBase`, `IsBase.restrict_rel`, `IsBase.restrict_bet` |
| Prop 10.2 | `continuousAt_of_knowableFrom`, `knowableFrom_of_continuousAt`, `continuousAt_of_forall_knowableFrom` |
| Lemma 11.1 | `compatible_add` and the like, `Relation.ofPoint_add` and the like, `isFineFamily_addFam`, `generate_addFam` and the like |
| Theorem 8 Identities | `Expr.identity` |
| Cor 11.1 | `Relation.instField`, `Relation.ofPointHom` |
| Prop 11.1 | `Relation.inv_rel_iff` (first statement) |
| Prop 11.2 | `Relation.instIsStrictOrderedRing`, `Relation.instArchimedean`, `Relation.exists_isLUB_of_bddAbove` |
| Lemma 12.1 | `IsOrdCut.disjoint`, `IsOrdCut.mem_lt_of_lt`, `IsOrdCut.mem_gt_of_lt`, `IsOrdCut.mem_le_of_le`, `IsOrdCut.mem_ge_of_le`, `IsOrdCut.eq_of_subset`, `IsOrdCut.isLowerCut`, `IsLowerCut.compl_eq_upperBounds`, `IsLowerCut.compl_upward`, `IsLowerCut.compl_infinite` |
| Prop 12.1 | `IsLowerCut.existsUnique_isOrdCut` |
| Section 12.1 bijection | `Relation.lowerCutEquiv`, `Relation.rel_iff_sets`, `IsOrdCut.sets_cutRelation` |
| Theorem 9 | `Relation.lt_iff_ltSet_ssubset`, `Relation.ltSet_of_isLUB` |
| Theorem 10 | `orderRingIsoOfDense`, `Relation.orderRingIso` |
| not in the paper | `Relation.realIso : Relation F ≃+*o ℝ` |

## Not formalized

- The field of Dedekind cuts itself. The paper takes it from Rudin. Theorem 10 is proved in
  the form: any order isomorphism from the relations to an ordered field containing the base
  as a dense subfield, fixing the base, is an isomorphism of ordered fields. As a check that
  the construction is the real numbers, `Relation.realIso` gives the isomorphism with
  Mathlib's `ℝ`.
- The second statement of Proposition 11.1 (reciprocals over a base `D`).
- Worked examples: the `n`-th root and Cauchy sequence relations, the bracketing family
  examples of Section 5, Thomae's function, the step function, the jump at `√2`, the
  decimal and floor examples, and the non-Archimedean family at the end of Section 11.
- Prose remarks that are not stated as results, and Sections 1, 13 and 14.
