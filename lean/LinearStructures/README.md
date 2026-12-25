# Lean correspondence for the two geometry papers

One library serves [the mathematics paper](../../papers/linear-structures.tex) and [the spacetime paper](../../papers/spacetime.tex). The tables use their separate numbering. Theorems 14 through 20 of the former combined manuscript now appear as Theorems 1 through 7 in the spacetime paper. The statements below vary in scope. In particular the curvature result uses external recognition theorems.

Everything in the two papers that is stated as a result is proved, apart from the external theorems and the geometry listed under "Not formalized".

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
- **Corollary 8.10, the traces.** The corollary said that the completed lines recover exactly the
  old lines by their traces. That needs one more hypothesis: each carrier contains every old point
  in the closure of one of its closed intervals. Take the horizontal axis without the origin as a
  carrier in the rational plane. The closure of its segment from `-1` to `1` contains the origin,
  an old point that is not on the carrier, so the trace is too large (`trace_fails`). The paper now
  states the hypothesis. Theorem 9 is not affected, since its carriers hold all the surviving
  points of a line.
- **Proposition 6.3** does not need density.
- **Spacetime, Sections 2 and 3.** The first draft assumed that the space-time is Hausdorff, which
  follows from (C1) and (C3). Identifying points that are surrounded by the same sets replaced a longer
  definition and proof in the gluing theorem.
- **Sections 8 to 10.** No other error was found. Three remarks. In Lemma 10.2 the counts are within `2^-j` of the reading, slightly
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
- **Light cones** (`Cones.lean`). `Causal M` is a topological space with two relations and the
  facts (C1) to (C4). A cone wall is labelled by an event and a direction of time. That `M` is Hausdorff
  is proved (`Causal.t2`).
- **Gluing** (`Gluing.lean`). `Patches S I` is a cover of `S` by walled spaces. `tr i x` is the filter
  of subsets of `S` that surround `x`, and the glued space is the set of these filters.
- **Grids** (`Grids.lean`). A `Chain` has a dense set of real labels. `Bounding`, `Resolving` and
  `Filled` are (G1) to (G3), with "every box lies between two levels" (`Spans`) included in the first.
- **Rulers** (`Rulers.lean`). `Ruled X κ` is a family of continuous functions on open parts of a
  space, which stands for the level functions. `Passes A e f x` is the test at `x` for pairs from
  the dense set `A`. `SmoothGrid` is a smooth grid, and the manifold is Mathlib's `IsManifold`.
- **Flat metrics** (`FlatMetric.lean`). `A` is a dense subset of a metric space with compact closed
  balls. `Midpoints`, `Extends` and `FourFlat` are (M1), (M2) and the four-point condition.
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
| Proposition 9.7, failure of descent | `Walls.descent_fails` |
| Proposition 10.1 | `Walls.Good.converges_iff`, `same_limit_iff` |
| Lemma 10.2 (a scale from a guard) | `Walls.continuous_scale`, `scale_eq_zero`, `scale_eq_one`, `scale_between`, `count_approx`, `count_symmDiff` |
| Theorem 10 (a proper metric) | `Walls.Good.exists_metric` |
| Corollary 10.3 | `Walls.Good.completion_isometric`, `dist_formulas`, `rad_eq` |
| Theorem 11 (compatibility) | `Walls.compatible_tfae`, `compatible_unique` |
| Theorem 12 (extending a map) | `Walls.extends_iff`, `extension_unique` |
| Corollary 10.6 (comparing wall systems) | `Walls.homeo_iff`, `forget_walls` |

| Example 2.1, (L3) and (L4); Example 2.4 | `L3_L4_line`, `cut_example` |
| Example 2.2, (L3) fails for `n ≥ 2` | `not_L3_straight` |
| Example 2.3 and Section 5.2 (the crossings are not determined by the lines) | `isLineSystem_curveLines`, `crossings_undetermined` |
| Example 2.5 | `isLineSystem_pathLines` |
| The two examples after Theorem 1 | `completion_line`, `completion_cut` |
| Proposition 3.3 (subdivision and the dense limit) | `Iter.dense_union`, `Iter.exists_union` |
| Proposition 4.5 (the rational circle) | `completion_circle`, `arcs_L3`, `arcs_L4`, `not_L3_circle`, `not_L4_circle`; `real_circle` for the remark after Proposition 4.6 |
| Proposition 4.6 (adding the required lines) | `exists_enlargement`, `complete_L4`, `Joint.fits` |
| Proposition 5.1 (straight lines) | `completion_straight`; `sqrt_two_three_not_on_line` |
| Proposition 5.2 (gaps are joined pairs of ends) | `gaps_are_joined_pairs`, `sides_eq_of_inc`, `common_of_rayEq` |
| Lemma 6.1, Proposition 6.2 | `IsLineSystem.closed_convex`, `between_eq_of_straight`; `HullRel.mem_iff`, `superset`, `hpt_hullRel`, `eq_hpt_iff`, `unique_point`, `exists_hullRel` |
| Theorem 2 (hull relations) | `hullRel_line_iff`, `hullRel_rat_iff` |
| Proposition 6.3 (sharing a side) | `IsLineSystem.gap_centered`, `share_side_iff` |
| Proposition 6.4 (point extensions) | `IsLineSystem.point_extension_iff` |
| Propositions 6.5, 6.6 | `inseparable`, `meets_iff`, `maximal_meets_iff` |
| Proposition 7.1 (sets between points) | `dimOne_rat`, `dimOne_lattice` |
| Corollary 8.9 (comparing the two completions) | `Walls.exists_compare_iff`, `IsCompare.unique`, `IsCompare.eq_iff`, `IsCompare.range_eq` |
| Corollary 8.10 (completed lines) | `Walls.abstract_lines`, `abstract_traces`; `trace_fails` for the hypothesis added |
| Proposition 8.12, the count of steps | `Walls.lattice_steps` |
| Example 9.1 (turning the cut) | `Walls.turning_triangle`, `turning_quadrilateral` |
| Corollary 10.4 (lengths of split gaps) | `Walls.gap_lengths` |
| Examples 10.1, 10.2, 10.3 | `closure_arctan`, `arctan_nat_tendsto`; `jump_dist`, `closure_jump`, `jump_no_resolution`; `opposite_directions` |
| Examples 10.4, 10.5 | `Walls.coordinate_guards`, `two_lines` |
| Proposition 10.5 (uniqueness from a single box) | `SingleBox.lean`: `Walls.single_box_tfae`, `exists_possible`; `puncture_ambiguous` for the example; the test by neighborhoods: `Good.nhdTest_iff`, `Good.nhdTest_all` |
| The uncountable set of walls, end of Section 10 | `Walls.no_compatible_metric` |

### Section 11

| Statement | Lean |
|---|---|
| Proposition 11.1 (locations on a line) | `Locations.discrete`, `dense`, `dense_cases`, `exists_location`; `rays` for the remark after it |
| Example 11.1 (two missing origins again) | `Locations.origin_not_location`, `axis_location`, `no_location`, `affine_wallLocation` |
| Proposition 11.2 (locations tested by walls) | `Locations.WallLocation.existsUnique`, `exists_wallLocation`, `exists_wallLocation_of_countable` |
| No three lattice points mutually adjacent | `Locations.no_triangle` |
| Proposition 11.3 (cells), Theorem 13 (from the lattice to `R^k`) | `cells`, `cellEquiv`, `cell_old`, `cell_sides`; `dyadic_union`, `dyadic_completion` |

### From Walls to Manifolds and Spacetime

| Statement | Lean |
|---|---|
| Specified guards | `Guarded.Space`, `Guarded.Space.loc_ofWalls`; the results of Sections 8.2 to 8.4 again in `Guarded.lean` |
| Cones are walls | `Guarded.Causal.convex` |
| Theorem 1 (completion by light cones) | `Guarded.Causal.completion`; `F_rejects` for the two guards, `F_mem_U` for the open sets |
| Proposition 2.1 (order formulas) | [`Guarded.Causal.chronology_iff`](Cones.lean), `le_iff_old` |
| Section 2, transport of a sample | `Transport.lean`: `Guarded.Causal.transport` |
| Section 2, a countable set of boxes suffices | `Guarded.countable_base_iff` |
| Flat space-time satisfies (C1) to (C4) | `Guarded.flat`, `flat_completion` |
| Example 2.1 (why the guards are specified) | `Guarded.cylinder_cover`, `cylinder_guard` |
| Boxes for one dimension of space | `Guarded.bounded_of_lines` |
| Example 2.2 (bounded on every line) | `Guarded.NullInfinity.pt_mem`, `not_bounded`, `bounded_on_lines` |
| A circle has no walls | `Guarded.circle_convex`, `no_wall_on_circle` |
| Theorem 2 (gluing) | `Guarded.Patches.Agree.isOpenEmbedding_ι`, `old_injective`, `denseRange_old`, `locallyCompact`, `locallyHausdorff`, `t2_iff` |
| Proposition 3.1 (when patches come from a space) | `Guarded.Patches.Inside.agree`, `Inside.homeo` |
| Corollary 3.2 (local light cones) | `Guarded.local_cones`; `Causal.good` for the hypotheses of Section 8.4 of the mathematics paper |
| Example 3.1 (a line that forks) | `Guarded.Fork.agree`, `origins_ne`, `not_t2` |
| Theorem 3 (coordinates from a grid) | `Guarded.grid_iff`, `gridHomeo`, `levels_closedEmbedding`; `Chain.Spans.continuous` for the levels |
| Corollary 4.1 (manifolds) | `Guarded.Patches.Agree.locally_euclidean`, `manifold_from_grids`; `gridSpace_homeo` for one patch |
| Corollary 4.1, a dense sample meeting each line of the grid at most once | `Guarded.sparse_grid` |
| Example 4.1 (lines that cross) | `Guarded.crossing_not_filled`, `crossing_not_resolved`; the completions are `two_lines` |
| Example 4.2 (what observers can locate) | `Guarded.observers_grid` for the grid in the diamond; `Guarded.observer`, `observer_level`, `two_observers`, `two_observers_outside` |
| Theorem 4 (the test on old points) | `Rulers.passes_iff` |
| Theorem 5 (a manifold from rulers) | `Rulers.compat`, `ruled_manifold`, `smoothGrid_of_mem`, `maximalAtlas_eq` |
| Example 5.1 (two rulers on one line) | `Rulers.cube_passes`, `not_passes_cube`, `not_passes_kink` |
| Example 5.2 (clocks) | `Rulers.dclock_injective_iff`, `clocks_grid`, `clocks_manifold`; `clocks_usual` for the usual structure |
| Section 5, a dense sample with no two events at one place | `Guarded.sparse_events` |
| Proposition 6.1 (extending readings) | `Readings.lean`: `Rulers.extend_readings`, `extension_unique`; the examples `abs_passes_old`, `abs_fails_new`, `step_fails` |
| Proposition 6.2 (velocities) | `Rulers.rate_ruler`, `regular_iff`, `exists_rate`, `same_velocity_iff`; `tangent_iff`, `tangent_ruler` and `rate_from_base` for the paragraphs around it |
| When the tangent has a straight representative | `Rulers.affine_line`, `bent_deriv`, `bent_line`, `no_rational_carrier`, `slope_charts` |
| Proposition 6.3 (a test by sides) | `SideTangent.lean`: `Sides.side_tangent`, `side_tangent_walls`, `finitely_many_tests`, `finite_not_separating`, `separating_of_dense`; the examples `cubic_sides`, `parabolas`, `slope_test` |
| Proposition 6.4 (the ray from the record) | `Sides.record_iff`, `record_narrows`, `same_ray_iff`, `same_line_iff`; `clock_positive`, `clock_rates`, `null_iff_chain` for clocks and light |
| Proposition 6.5 (counts) | `Counts.lean`: `Counts.signed_counts`, `closed_path`, `unsigned_counts`, `weighted_counts`, `count_eq_card`; `rate_of_piecewise` |
| Example 6.1 (too many samples) | `Counts.wiggle_count`, `wiggle_unbounded`, `wiggle_contDiff` |
| Proposition 6.6 (weights of bounded variation) | `Counts.bv_counts`, `bv_integrable`, `bv_counts_tendsto`; `nearby_samples` when old points replace the samples; `rectangle` |
| The metric and its infinitesimal form | `Lengths.lean`: `Counts.length_formula`, `form_norm_iff`, `ball_polyhedral`, `form_not_quadratic`, `rules_differ` |
| Counting boxes | `Volume.lean`: `Volume.count_cubes`, `weights_agree`, `counts_agree`, `sample_error`, `sample_rectangle`, `exists_sample` |
| Proposition 6.7 (volume from signed counts) | `Counts.det_counts`, `det_parallel`, `cauchy_binet`, `density_eq`, `tensor_eq` |
| Volume fixes the conformal factor | `Volume.conformal_density`, `conformal_factor`, `ratio_between`, `ratio_tendsto` |
| Theorem 6 (flat spaces) | `FlatMetric.flat_space`, `flat_space_converse`; `Mid.exists_embedding` for the Hilbert space |
| Theorem 7, passage to the completion | `FlatMetric.Midpoints.exists_mid`, `closed_condition_on`, `exists_ext_on` |
| Four corners of a square in the sum metric are not flat | `FlatMetric.sum_distance_square` |
| Proposition 7.1 (counting lines) | `FlatMetric.crofton` for the integral; `line_count`, `crofton_counts`, `exists_integer_direction` for the counts |
| Shortest paths in the sum metric | `FlatMetric.corner_paths` |
| Example 7.1 (great circles) | `GreatCircles.great_circles` |
| Section 8, `≤` read off from `≪` on old events | `Causal.le_iff_old` |
| Proposition 8.1 (numbers from agreement) | `Rulers.relabel`; `relabel_two` for the functional equation, `partial_ne` for the partial derivatives |
| Example 8.1 (clocks without numbers) | `Rulers.clocks_general`, `clocks_relabel`; `same_side` for one dimension of space |

`Recognize.lean` (`Completes`) is not in the paper. It is a list of conditions under which a given
line system is the completion along lines of a smaller one. Propositions 4.5 and 5.1 and
the examples after Theorem 1 use it.

## Not formalized

`Topology.lean` has the
neighborhoods and open sets of Section 2: they form a topology (`lineTopology`), which is the
order topology on a dense line (`isLineOpen_iff_isOpen`), an open set of a discrete space is
closed under adjacency (`IsLineOpen.mem_of_links`), and unique convergence implies unique point
extendibility (`uniquelyPointExtendible`, Section 6.4). The following arguments are outside the formalization.

- The remarks comparing the paper with Maudlin's book.
- The remarks on rank, dimension and "ends that are not gaps", and the open questions.
- Comparisons with the other papers that are stated in passing. The statements they rest on are
  in the other libraries.
- In Section 2 of the spacetime paper, that a globally hyperbolic space-time satisfies the facts (C1) to (C4), and that
  every event of a space-time has a globally hyperbolic neighborhood. Mathlib has no
  Lorentzian geometry, so these are the hypotheses `Causal`. They are proved for flat space-time over
  any finite-dimensional space, and for the flat cylinder.
- The remarks on de Sitter space, periodic time, Misner's space-time and the deleted segment.
- In Section 4 of that paper, invariance of domain.
- In Section 5, the theorem of Whitney that a `C^1` structure contains a smooth one, and the
  manifolds without a differentiable structure.
- In Section 7, the theorem of Berestovskii and Nikolaev, on which Theorem 7 rests, and the
  step from the four-point conditions to its hypotheses. Mathlib has no curvature bounds for metric
  spaces.
- In Section 8, the paragraph on clocks in curved space-time and the results cited there on what the
  time order determines.
