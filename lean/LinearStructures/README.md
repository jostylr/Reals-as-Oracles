# Lean check of `linear_structures.tex`

The library `LinearStructures` checks Sections 2, 3 and 4 of *linear_structures.tex*: line
systems, what Separation finds on one line, and the theorem on completion along lines with
the four lemmas before it. It uses only Mathlib. Everything compiles with no `sorry` and no
added axioms (only Lean's standard `propext`, `Classical.choice`, `Quot.sound`).

Statement numbers are those of the built PDF: theorems are numbered through the paper, and
lemmas and propositions are numbered within a section.

## What was found

- **Lemma 4.3, second statement.** "Every point of the completed set is in the image of
  `ι_ρ` for some closed line `ρ`" needs every point of `S` to be on some line, and (L1), (L2)
  do not say that. The statement now reads "every gap of the system, and every point of `S`
  that is on some line". Nothing else used the stronger form. In Lean this is the hypothesis
  `hon` of `exists_inc_closed`.
- **Density is used less than the section says.** Section 4 assumes a dense line system
  throughout. Parts (a), (d), (e) of Theorem 1 and the rooted half of (b) are proved for every
  line system. Density is used only for the dense half of (b) and for (c). Lemmas 4.1 to 4.4
  do not use it either. This is a remark; the paper was not changed.
- Sections 2 and 3 and the rest of Section 4 hold as stated.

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
| Theorem 1 (e) | `IsLineSystem.no_gaps`, `IsLineSystem.inl_bijective` |

## Not formalized

- Examples 2.2 to 2.5, the axioms (L3) and (L4), and neighborhoods in Section 2.
- Proposition 3.3 (subdivision of a discrete line and the dense limit).
- The two examples after Theorem 1 (a single line, and the line cut at the square root of 2).
- Section 5 (Propositions 5.1 and 5.2 and the examples).
- Section 6 on hulls, including the subsection on point extensions.
- Section 7 (Proposition 7.1).

These parts were read by hand only. That is a reading and not a Lean check.
