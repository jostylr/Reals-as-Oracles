# Lean check of `linear_structures.tex`

The library `LinearStructures` checks Section 3 of *linear_structures.tex* (one line: what
Separation finds). It uses only Mathlib. Everything compiles with no `sorry` and no added
axioms (only Lean's standard `propext`, `Classical.choice`, `Quot.sound`).

In the built PDF, theorems are numbered through the paper; propositions, lemmas and examples
each have their own counter within a section.

## What was found

Nothing needed to change in Section 3. Propositions 3.1, 3.2 and 3.4 hold as stated.

## How the paper is encoded

- A line is taken with one of its two orders, so it is a linear order, and an interval is a
  set `Icc a b` with `a ≤ b`. Interval filters, prime, closed, point filters and link filters
  do not depend on which of the two orders is chosen; the two side filters of a point are
  exchanged.
- A discrete line is one in which every `Icc a b` is finite. Adjacent points are `a ⋖ b`.
- The side filter of `q` toward `e` is `upperSide q` if `q < e` and `lowerSide q` if `e < q`.

## Where each result is

| Paper | Lean (`OneLine.lean`) |
| --- | --- |
| Three pairwise intersecting intervals have a common point | `helly_three` |
| Point filters are relations; a relation with a singleton is a point filter | `isRel_pointFilter`, `IsFilter.eq_pointFilter` |
| A relation is a maximal bracketing family (one direction) | `IsRel.bracketing` |
| Proposition 3.1 | `IsRel.isPrime` |
| Proposition 3.2 | `IsPrime.point_or_link`, `isPrime_linkFilter`, `not_closed_linkFilter`, `IsRel.rooted_of_discrete` |
| Proposition 3.4 | `isPrime_upperSide`, `isPrime_lowerSide`, `not_closed_upperSide`, `not_closed_lowerSide`, `IsPrime.no_two`, `IsPrime.isRel_gen`, `IsPrime.rel_or_side` |

## Not formalized

Most of this paper is not formalized, and the unformalized part includes its main theorem.

- Section 2 (line systems, Lemma 2.1, Examples 2.1 to 2.5).
- Proposition 3.3 (subdivision of a discrete line and the dense limit).
- All of Section 4: Lemmas 4.1 to 4.4 and Theorem 1 (Completion along lines). This needs
  line systems, relations on each line, and the quotient of pointed segments; it is a larger
  job than the rest of this pull request together.
- Sections 5 and 6 (Propositions 5.1, 5.2, 6.1 and the examples).

These parts were read and checked by hand, and no error was found, but that is a reading and
not a Lean check.
