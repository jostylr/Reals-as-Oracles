# Lean check of `median-convex.tex`

The library covers Part I, the abstract container arguments of Part II, and Part II for the
polytopes of `ℚⁿ`. The subsection on functions gives written proofs of relative continuity
on the smallest flat, integrability, preservation under composition and the derivative
test. These arguments are outside the Lean library.

Statement numbers are those of the built PDF: theorems are numbered 1 to 6 through the paper;
propositions, lemmas and corollaries each have their own counter within a section.

## What was found

Part I is formalized, including the facts
(F1) to (F6) that the paper quotes from the literature: here they are derived from (M1), (M2),
(M3). In Part II the Generation Theorem, the properties of relations, and the first two
paragraphs of Hyperplane Separation are proved from the quoted facts (P1), (P2), (P3) alone.

Remarks, none of which affects a result:

- Theorem 2 (Products) does not need the factors to have at least two points.
- Fact (F2) is said to be (M3). It follows from (M3) in two steps: (M3) projects two of the
  three arguments, and applying it again to the result, with the idempotence of the
  projection, gives all three (`med_hom`).
- The proofs of Theorem 3, of properties (a), (b), (c), (e), and of the first two paragraphs
  of Theorem 5 never use `ℚⁿ`, vertices or Helly's theorem (P4). They hold for any family of
  nonempty sets closed under nonempty intersection with strict separation by a family of
  "forms" (`ContainerSpace`). This is a partial answer to the second question of Section 10:
  Part II already has a proof at that level of generality. Part I uses the gate argument
  instead and is not an instance of it as it stands.

## How the paper is encoded

- A median algebra is a class with (M1), (M2) as two generating swaps, and (M3). An interval
  is the set `seg a b`; a family of intervals is a set of sets, each required to be an
  interval. This matches the paper, where an interval does not determine its ends.
- A relation is a maximal bracketing family, as in the paper.
- Products are done for two factors (`Products.lean`) and for any family of factors
  (`Boxes.lean`).
- For Proposition 3.1 a line is a linear order with the middle of three points as median.
  The comparison is with the definition of a bracketing family of the relations paper
  (pairwise intersecting, no two distinct points in every member), stated directly.
- For Part II, `ContainerSpace P L V` has a set of polytopes, a family of forms with values in
  a dense linear order `V`, and the facts (P1) (for two polytopes and for a polytope and a
  closed side), (P2), (P3) as assumptions. `ratLine` shows the intervals of `ℚ` satisfy them.

## Where each result is

| Paper | Lean |
| --- | --- |
| (F1) to (F6) | `Median.lean`: `med_mem_seg`, `seg_eq_range`, `gate_congr`; `med_hom`; `seg_convex`; `gate_between`, `gate_unique`; `between_trans`; `med_mem_of_convex`, `helly_three` |
| Lemmas 2.1, 2.2, 2.3 | `image_seg`, `seg_inter_seg`, `exists_mutual_gates` |
| Proposition 3.1 | `Products.lean`: `lineMedianAlgebra`, `line_seg`, `line_image_eq_seg_iff`, `line_isBracketing_iff` |
| Theorem 1 (Generation) | `Bracketing.lean`: `subset_gen`, `subset_gen_of_pairwiseMeet`, `gen_pairwiseMeet`, `gen_isBracketing`, `gen_isRelation`, `IsRelation.eq_gen` |
| Proposition 4.1 (a) to (f) | `IsRelation.mem_iff`, `consistency`, `inter`, `separation`, `separation_both`; `isRelation_point`, `singleton_mem_iff`, `singleton_mem_iff_forall`, `singleton_unique`; `gen_eq_of_meet` |
| Theorem 2 (Products) | `prodRel_isRelation`, `exists_prodRel`, `prodRel_injective`, `prodRel_point` |
| Section 2 example in `ℚ²` | the `example` at the end of `Products.lean` |
| Theorem 3 (Generation, polytopes) | `Containers.lean`: `subset_gen`, `subset_gen_of_centered`, `gen_inter`, `gen_isBracketing`, `gen_isRelation`, `IsRelation.eq_gen` |
| Properties (a) to (e) after Theorem 3 | `IsRelation.mem_iff`, `consistency`, `inter`, `isRelation_point`, `gen_eq_iff` |
| Proposition 7.1 | `ContainerSpace.gen_eq_iff_cross` (P1–P3 and densely ordered levels) |
| Theorem 5 (Hyperplane Separation), first two paragraphs | `IsRelation.side_mem`, `both_sides_iff`, `lower_indep`, `upper_indep` |

| Theorem 2, any number of factors | `Boxes.lean`: `piRel_isRelation`, `exists_piRel`, `piRel_injective`, `piRel_point` |
| Corollary 5.1 | `box_relation_iff`, `boxesAt_eq_piRel`, `line_rooted`, `product_complete` |
| (P1) to (P4) for `ℚⁿ` | `Polytopes.lean`: `ratSpace`, `exists_common` |
| Theorem 4 | `isRelation_polysAt`, `polysAt_eq_gen`, `isRelation_iff` |
| Corollary 8.1 (the two completions of `ℚⁿ`) | `boxesAt_eq`; `Boxes.lean`: `unique_box_relation`, `boxes_bijOn` |
| Theorem 5, last paragraph | `Flats.lean`: `IsRelation.restrict` |
| Theorem 6 (the flat of a relation) | `flat_isLeast`, `finrank_flat`, `finrank_eq_zero_iff`, `finrank_eq_card_iff` |
| Side assignments (wall labels) | `labels_iff` |
| The triangle after Proposition 7.1 | `triangle` |

| Proposition 9.1 (continuity on the smallest flat) | `FlatFunctions.lean`: `Tests.isExt_iff` with `polyTests`, and with `boxTests` for the box version; `realFlat_eq_span`, `real_near` for the flat |
| Section 9.1, discontinuities and integrals | `continuousAt_of_generic`, `discontinuities_subset`, `no_certificate`, `riemann`, `riemann_hyper`; `diagonal` for the example; `all_frames` for translated frames |
| Proposition 9.2 (preserving all compatible tests) | `Tests.compose_iff`; `affMap_maps`, `compose_one` for the remarks after it |
| Proposition 9.3 (first order information) | `Tests.derivTest_iff`, `derivTest_small`, `ballTest_iff`; `direction_rat`, `derivTest_rat`, `indicator_deriv`, `hyper_not_continuousAt`, `deriv_maps`, `chain` for the paragraphs after it |
| Section 10, descending through hyperplanes | `descend` |

Section 9.1 is proved once for a structure `Tests`, which lists the facts about accepted containers
that the arguments use, and polytopes and boxes are two instances. In Proposition 9.3 the linear map
is defined on all of `ℝⁿ`, and only its values on the directions of the flat enter either side.

Examples: `Examples.lean` has distributive lattices (`latticeMedianAlgebra`), the median on
`Bool`, and the rank: a product of `n` lines has rank `n` (`hasRank_pi`). `Trees.lean` has the
median of a tree (`treeMedianAlgebra`, `tree_med_iff`) and its rank (`hasRank_tree`).

## Not formalized

- The open questions of Sections 5 and 10, and the comparison of notions of dimension.
