# Lean check of `linear_structures.tex`

This library covers the one-line theory, completion along lines (Theorem 1), and nearly all of
Sections 8 to 10 on walls: Theorems 3 to 12 are all checked. The last section lists what is
not covered.

Statement numbers are those of the built PDF: theorems are numbered through the paper, and
lemmas, propositions and corollaries share one counter within a section.

## What was found

- **Lemma 4.3, second statement.** "Every point of the completed set is in the image of
  `ι_ρ` for some closed line `ρ`" needs every point of `S` to be on some line, and (L1), (L2)
  do not say that. The statement now reads "every gap of the system, and every point of `S`
  that is on some line". Nothing else used the stronger form. In Lean this is the hypothesis
  `hon` of `exists_inc_closed`.
- **Density is used less than the section says.** Section 4 assumes a dense line system
  throughout. Parts (a), (d), the point bijection of (e) of Theorem 1 and the rooted half of (b) are proved for every
  line system. The proof of line membership in (e) uses (c) on the completed system and hence density, as does the dense half of (b). Lemmas 4.1 to 4.4
  do not use it either.
- **Sections 8 to 10.** No error was found in Theorems 3 to 12 or in the results leading to
  them. Three remarks. In Lemma 10.2 the counts are within `2^-j` of the reading, slightly
  better than stated. The proof of Theorem 6 does not need the compactness of the doubled
  order, only that of the closed box. Corollary 9.6 on the two limits holds for every cut of
  the old points of a line into a lower and an upper part, a gap or not.

## How the paper is encoded

- **Section 3** (`OneLine.lean`). A line is taken with one of its two orders, so it is a
  linear order, and an interval is a set `Icc a b` with `a ≤ b`. A discrete line is one in
  which every `Icc a b` is finite.
- **Relations without an order** (`Restriction.lean`). A relation is a set of "intervals" for
  an interval predicate `P` (`RelP P x`): nonempty, made of intervals, with pairwise
  intersecting members, and containing every interval that meets all its members. `Bet x y z`
  is the paper's betweenness of relations: every interval of both `x` and `z` is an interval
  of `y`. Lemma 4.1 is proved from five facts about `P` (`IvSys`), with no order.
- **Line systems** (`Systems.lean`). `IsLineSystem Λ` is (L1) and (L2), with (L2) stated by a
  linear order on each line (reflexive, transitive, antisymmetric, total on the line). The
  interval `between Λ l a b` is the intersection of the segments of `l` through `a` and `b`,
  so it is read off from `Λ` alone, which is the content of Lemma 2.1.
- **The completed set** (`Gaps.lean`). `Comp Λ` is the sum of `S` and the quotient of pointed
  segments. The map `ι_λ` is the relation `Inc Λ x p`, with `inc_exists` and `inc_unique`
  saying it is a function on the relations of a line.
- **The completed lines** (`Completion.lean`). `CLines Λ` is the set of images `ι_λ(J)` of
  convex sets `J` of relations on a line `λ` with at least two members.

- **Carriers** (`Carriers.lean`). A carrier is a set of real parameters with an injective map to
  the space. If two carriers share at most one point, their convex pieces form a line system.
  This gives Examples 2.2 to 2.4 and the completed lines of Theorem 9.
- **Walls** (`Walls.lean`, `WallSpace.lean`). A `Cut` is a pair of closed sides that together are
  the whole space. A `Space` is a set of cuts closed under reversal with a predicate for the
  bounded sets that passes to subsets. A box is a nonempty bounded finite intersection of
  closed sides. `Loc` is a locating family with any finite number of guards in Refinement,
  and `OneGuard` is the version with a single guard. The lines enter only where a statement
  speaks of them: through `Btw` ("each strict side and its complement are convex on the old
  lines") for distances, and through `ConvexIn` for Lemma 8.1 and Theorem 6.
- **The space of families** (`WallCompact.lean`). `Good` collects the hypotheses of Section 8.4,
  `Fam` is the space with its topology, `hat K` is the set of families containing `K`.
- **Affine walls** (`WallAffine.lean`, `WallDensity.lean`). The points are `ι → ℝ` for a finite type
  `ι` with at least two elements, `S` is a set of rational points, and `Tails S` says that `S`
  has a far tail on both ends of every rational line. Bounded means bounded in the usual
  sense; `Tails.lineBdd_iff` proves that for these sets it is the paper's definition by lines.
  `F S u` is the set of boxes whose closure contains `u`.

## Where each result is

| Paper | Lean |
| --- | --- |
| Lemma 2.1 (the betweenness is unique and restricts) | `OrdLine.between_eq`, `OrdLine.ivl_eq`, `IsLineSystem.between_sub`, `IsLineSystem.ivl_sub` |
| A closed line is an interval with distinct ends | `IsLineSystem.closedLine_of_ivl`, `IsLineSystem.ivl_of_closedLine` |
| Example 2.1 | `isLineSystem_convexLines`, `isDense_convexLines` |
| Section 3: three pairwise intersecting intervals | `helly_three` |
| Proposition 3.1 | `IsRel.isPrime` |
| Proposition 3.2 | `IsPrime.point_or_link`, `isPrime_linkFilter`, `not_closed_linkFilter`, `IsRel.rooted_of_discrete` |
| Proposition 3.4 | `isPrime_upperSide`, `isPrime_lowerSide`, `not_closed_upperSide`, `not_closed_lowerSide`, `IsPrime.no_two`, `IsPrime.isRel_gen`, `IsPrime.rel_or_side` |
| Facts recalled at the start of Section 4 | `bet_iff`, `rlt_pt_iff`, `mem_iff_between`, `exists_pt_between`, `exists_between_sets` |
| Lemma 4.1 (restriction to a segment) | `restr_isRel`, `restr_gen`, `gen_restr`, `restr_injective`, `bet_restr_iff`, `root_restr_iff` |
| Lemma 4.2 | `IsLineSystem.pEq_equivalence` |
| Lemma 4.3 | `IsLineSystem.inc_injective`, `IsLineSystem.exists_inc_closed` |
| Lemma 4.4 (common segment) | `IsLineSystem.common_segment`, `IsLineSystem.inc_transfer` |
| Theorem 1 (a) | `IsLineSystem.isLineSystem_cLines`, `IsLineSystem.exists_ord_img`, `IsLineSystem.sub_convex` |
| Theorem 1 (b) | `IsLineSystem.isDense_cLines`, `IsLineSystem.complete_cLines` |
| Theorem 1 (c) | `IsLineSystem.inl_preimage_mem`, `IsLineSystem.line_arises`, `IsLineSystem.dense_cLines` |
| Theorem 1 (d) | `IsLineSystem.same_point_iff` |
| Theorem 1 (e) | `IsLineSystem.no_gaps`, `IsLineSystem.inl_bijective`, `IsLineSystem.cLines_twice_iff` |
| Examples 2.2, 2.3, 2.4 | `Walls.straight_dense`, `examples_dense` |
| Lemma 8.1 | `Walls.ConvexWall.line_convex`, `ConvexWall.middle_between` |
| Proposition 8.2 | `Walls.Locating.separation`, `witness`, `excludes` |
| Lemma 8.3, successive cuts and exclusivity | `Walls.Locating.successive`, `exclusive`, `cuts`, `inter_roomy`, `inter_roomys` |
| Proposition 8.4 | `Walls.Locating.finite_decision` |
| Theorem 3 (closure and distinction by walls) | `Walls.Locating.mem_iff_tests`, `separated`, `ne_of_separated`, `locating_of_tests` |
| Proposition 8.5 | `Walls.pointFam_loc`, `pointFam_lies_on`, `pointFam_oneGuard` |
| Lemma 8.6 | `Walls.lineRefinement_iff`, `step_iff` |
| Theorem 4 (one line) | `Walls.line_locating_iff` |
| Proposition 8.7 (independence of the rules) | `Walls.loc_iff_rules`, `independent_existence`, `independent_singular`, `independent_consistency`, `independent_refinement` |
| Theorem 5 (compact closures) | `Walls.Good.t2`, `isCompact_hat`, `closure_old`, `denseRange_old`, `isEmbedding_old`, `locallyCompact`, `all_old_iff` |
| Proposition 8.8 (two limits) | `Walls.SegIn.exists_limits`, `limits_ne_iff` |
| Theorem 6 (closure of a segment) | `Walls.closure_of_segment` |
| Proposition 8.11 (no convex walls) | `Walls.no_lattice_wall`, `no_arc_wall` |
| Proposition 8.12 (lattice by shortest paths) | `Walls.lat_oneGuard`, `lattice_points` |
| Theorem 7 (completion by affine walls) | `Walls.Tails.F_loc`, `F_refines`, `F_onWall`, `eq_F`, `F_injective`, `F_old`, `Tails.equiv` |
| Corollary 9.1 (topology and iteration) | `Walls.Tails.homeo`, `iterate` |
| Proposition 9.2 (when one guard suffices) | `Walls.Tails.oneGuard_iff` |
| Corollary 9.3 (deleted points) | `Walls.punctured` |
| Theorem 8 (round holes) | `Walls.round_hole` |
| Proposition 9.4 (sharp bound) | `Walls.sharp_bound` |
| Proposition 9.5 | `Walls.roomy_iff`, `reaches_iff` |
| Theorem 9 (lines after completion) | `Walls.lines_after_completion`, `Carriers.isLineSystem`, `Carriers.gapFree`, `Carriers.trace_iff`, `Carriers.isDense_iff` |
| Corollary 9.6 (two approaches to a gap) | `Walls.two_approaches`, `new_point_arises` |
| Section 9.3, failure of descent | `Walls.descent_fails` |
| Proposition 10.1 | `Walls.Good.converges_iff`, `same_limit_iff` |
| Lemma 10.2 (a scale from a guard) | `Walls.Good.continuous_scale`, `scale_eq_zero`, `scale_eq_one`, `scale_between`, `count_approx`, `count_symmDiff` |
| Theorem 10 (a proper metric) | `Walls.Good.exists_metric` |
| Corollary 10.3 | `Walls.completion_isometric`, `dist_formulas`, `rad_eq` |
| Theorem 11 (compatibility) | `Walls.Good.compatible_tfae`, `compatible_unique` |
| Theorem 12 (extending a map) | `Walls.extends_iff`, `extension_unique` |
| Corollary 10.5 (comparing wall systems) | `Walls.homeo_iff`, `forget_walls` |

## Not formalized

- Example 2.5, the axioms (L3) and (L4), and neighborhoods in Section 2.
- Proposition 3.3 (subdivision of a discrete line and the dense limit).
- The two examples after Theorem 1 (a single line, and the line cut at the square root of 2).
- Propositions 4.5 and 4.6 on (L3) and (L4).
- Sections 5 to 7 on crossings, hulls, point extensions and sets between points.
- Corollaries 8.9 and 8.10, and in Proposition 8.12 the count of steps to a lattice point.
- Example 9.1 (turning the cut), Corollary 10.4, the examples of Section 10, and the remarks on `ω₁`.
