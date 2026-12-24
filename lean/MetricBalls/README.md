# Lean check of `metric.tex`

The library `MetricBalls` states and proves the results of *metric.tex* (Completing Metric
Spaces with Families of Balls). It uses only Mathlib. See the project README for build and verification instructions.

Statement numbers are those of the built PDF: theorems are numbered 1 to 8 through the paper;
propositions, lemmas and corollaries each have their own counter within a section.

The local test allowing exceptions at selected roots is a written argument.

## What was found

The mathematics holds up. One statement needed a change of wording, made in the `.tex` in this
pull request.

1. **Section 3.2, independence of the five properties.** In the first version of the paper the
   fourth property was Fine (there is an `x`-ball of radius less than any `ε > 0`), and
   Existence was not independent of it (`existence_of_fine`, `not_fine_empty`). The paper now
   lists Shrinking in its place: there is a factor `0 < s < 1` such that every `x`-ball of
   radius `r` has a companion `x`-ball of radius at most `s r`. Lemma 3.1 of the paper, that
   Existence and Shrinking together are the same as Fine, is `fine_iff_existence_shrinking`,
   so the structure `LocatingFamily`, whose field is `fine`, is the paper's locating family
   and every result below applies unchanged. With Shrinking the five properties are
   independent (`independence_existence`, `independence_consistency_shrinking`,
   `independence_meeting_shrinking`, `independence_shrinking`,
   `independence_closed_shrinking`), the midpoint example stands (`midpoint_example`), and
   the example showing that the factor cannot be dropped is `strictly_smaller_example`.

Smaller remarks, none of which affects a result:

- Corollary 9.1 uses only Existence and the Covering property to get Fine
  (`fine_of_covering`). Consistency, Meeting and Closed are not needed for that direction.
- In the proof of Theorem 4 the case `t = 0` does not have to be treated separately: choosing
  `c` within `ε/4` of `x` works for every `t`.
- Proposition 6.1 and Theorem 5 show that completeness in the sense of the paper is the same
  as Mathlib's `CompleteSpace` (`complete_iff_completeSpace`).

## How the paper is encoded

- `E` is any Mathlib `MetricSpace`. A ball is a pair `(c, r)` of a point and a real number;
  each family of balls carries the requirement that its radii are nonnegative.
- A locating family is a structure with Existence, Consistency, Meeting, Fine and Closed,
  where Fine stands for Existence and Shrinking together (`fine_iff_existence_shrinking`).
  Closed is stated for every real
  `r`; for `r < 0` its hypothesis cannot hold, so this is the paper's property.
- A fine family does not carry "nonempty" as a separate field, since it follows from the
  radius condition.
- The locating families of `E` are given Mathlib's `MetricSpace` structure with the distance
  `d̄`, so Mathlib's `Isometry`, `DenseRange`, `LipschitzWith` and `Continuous` apply to them.
- Suprema and infima are stated with `IsLUB` and `IsGLB`.
- A net is a `Finset`; an oracle is a function to `Bool`.

## Where each result is

| Paper | Lean |
| --- | --- |
| Section 2: span, gap, enclosing, meeting | `Basic.lean`: `Ball.gap_le_dist`, `Ball.dist_le_span`, `Ball.Encloses.trans`, `Ball.Encloses.meets`, `Ball.meets_point` |
| Section 3: `p̂` is a locating family | `LocatingFamily.point` |
| Proposition 3.1 | `rootedAt_iff_eq`, `rootedAt_iff_forall`, `root_unique`, `exists_not_has` |
| Lemma 3.1 (Fine) | `Shrinking.lean`: `fine_iff_existence_shrinking`, `shrinking_half` |
| Lemma 3.2 | `mem_iff_rad`, `rad_le_dist_add`, `dist_le_rad_add`, `exists_rad_lt`, `rootedAt_iff_rad`, `rad_eq_dist` |
| Proposition 3.2 | `ofRadius`, `rad_ofRadius`, `ofRadius_rad` |
| Section 3.2 | `Shrinking.lean`, `Independence.lean` |
| Theorem 1 (Generation) | `FineFamily.gen`, `subset_gen`, `gen_unique`, `isLUB_rad_gen`, `isGLB_rad_gen` |
| Corollary 4.1 (a) to (e) | `mem_iff_meets`, `exists_separated`; `maximal`, `eq_gen_of_maximal`; `gen_eq_iff`; `eq_iff_meets`, `exists_separated_of_ne`; `gen_eq_point_iff` |
| Section 4: nested balls | `FineFamily.ofNested` |
| Lemma 5.1 | `Completion.lean`: `gap_le_span`, `isLUB_gap`, `gap_le_dist`, `dist_le_span` |
| Theorem 2 | the `MetricSpace (LocatingFamily E)` instance, `isometry_point`, `denseRange_point` |
| Theorem 3 and the two formulas after it | `dist_point_eq_rad`, `mem_iff_dist`, `isGLB_rad_add`, `isLUB_abs_rad_sub` |
| Proposition 6.1 | `complete_iff_fine`, `FineFamily.common_unique` |
| Theorem 4 (Completeness) | `complete_locatingFamily` |
| Theorem 5 | `Complete.cauchySeq_tendsto`, `complete_of_cauchySeq_tendsto`, `complete_iff_completeSpace` |
| Theorem 6 (Extension) | `Maps.lean`: `extend_point`, `lipschitz_extend`, `extend_unique`, `gen_map`, `isometry_extend` |
| Section 7, a local test with exceptions | `LocalTest.lean`: `extension_iff`, `extension_unique`, `continuous_extension_iff`, `localTest_sq` |
| Theorem 7 (Uniqueness) | `completion_unique` |
| Theorem 8 (Contraction mapping) | `contractionFamily`, `extend_fixedFamily`, `fixedFamily_unique`, `dist_iterate_fixedFamily`, `exists_unique_fixed` |
| Proposition 9.1 (Covering) | `covering` |
| Corollary 9.1 | `fine_of_covering` |
| Section 9.1, Proposition 9.2 | `IsOracle`, `oracle_answer_allowed`, `oracle_search` |
| The example after Corollary 9.1 (a net for the trace is not enough) | `Rational.lean`: `trace_net_example` |
| Spaces with and without finitely covered balls | `finitelyCovered_of_proper`, `not_finitelyCovered` |
| Section 10, Relations: `E = ℚ` | `exists_relation`, `exists_locatingFamily` |
| Section 10, Cauchy sequences | `isometric_completion` |

## Not formalized

`Uniform.lean` has the remark on uniformly continuous maps after Theorem 6 (`extendU`,
`uniformContinuous_extendU`, `extendU_unique`) and the comparisons with formal balls
(`formal_balls`) and with minimal Cauchy filters (`completion_filters`). The other comparisons of
Section 10 are prose.
