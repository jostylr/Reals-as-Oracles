# The seven papers: a neutral review

*Reviewer: Claude Opus 5.6, December 2026, reading the sources at commit `857da16`. This is the balanced review of three. The [positive](papers-positive-opus-5-6.md) and [negative](papers-negative-opus-5-6.md) reviews argue for one side.*

*Claude models helped write and check these papers, so this is not an independent review. I read all seven papers in full and built them. I checked selected arguments and numbers by hand, not every line. I did not rebuild the Lean proofs. Comments on missing literature come from general knowledge and are leads to check, not findings of priority.*

## Summary

| Order | Paper | Pages | Level | Interest | Main strength | Main thing to fix |
|---|---|---|---|---|---|---|
| 1 | Betweenness relations | 43 | Strong undergraduate, after analysis or algebra | High | Generation theorem and an order-free completion | Length; two treatments of cuts |
| 2 | Oracles | 28 | Advanced undergraduate | High | Locates undecidability at exact equality | Thin literature; leftover text |
| 3 | Probabilistic oracles | 18 | Undergraduate probability | Medium to high | Sharp one-half threshold | No related-work section |
| 4 | Metric spaces | 17 | Undergraduate, first metric spaces course | High for teaching | Clear, short, self-contained | Make plain what is new |
| 5 | Median and convex | 20 | Beginning graduate | Medium | Shows which facts about the line survive | Two halves barely meet |
| 6 | Linear structures | 52 | Graduate topology or geometry | High | Walls settle what lines cannot | Density; no figures; could be two papers |
| 7 | Spacetime | 29 | Graduate geometry or physics | High, for a narrower audience | Clear on what is determined and what is chosen | Breadth; dependence on paper 6 |

Papers 1, 2 and 3 form one sequence. Paper 4 can be read alone. Paper 5 is easier after paper 1. Paper 7 needs paper 6.

**Accuracy overall.** I found no false theorem. The slips listed below are textual. This is a statement about one reading, not a certificate.

**Style overall.** The prose is direct, and most definitions come with an example. The weakness is density. In the later papers a paragraph often holds a definition, a proof and a remark, and results that matter are not numbered. None of the seven papers has a figure, though all of them are about intervals, boxes, balls or lines.

## 1. Betweenness relations

**Content.** A real number is a set of rational pairs satisfying five properties. The paper builds the completion from betweenness, adds order, characterizes the Archimedean case, extends functions, develops arithmetic and proves agreement with Dedekind cuts.

**Interest.** The end result is the usual real line, so interest rests on the route. The route has something to offer: no direction is chosen until it is needed, and the Generation theorem is useful throughout the program.

**Accuracy.** Sound as far as I checked. One phrase in Section 13 is too loose: relations "can be generalized to other spaces using containers". Containers are not defined, and papers 4 to 7 now show what the generalization is. It should point to them.

**Redundancy.** Cuts appear in symmetric form in Section 7 and in ordered form in Section 12, and the match with ordinary arithmetic is argued more than once. Either would do in the main text, with the other in an appendix.

**Presentation.** The order of topics is sensible. Some proofs split into many cases of four points on a line, and a diagram or a single "line them up" lemma applied more aggressively would help. The intermediate value example in Section 3 is long for its position.

**Style.** Clear and personal. The remark that Cauchy sequences "have almost a misleading quality" will distract some readers.

**Small corrections.**
- After the definition of a root: "If relation has no root" needs an article.
- In the cuts section: "the least element of the $C$" should be "of $C$".
- The Separation independence example appeals to "Chaining", a name the paper does not define.
- "The paper is organized as follows" should start a new paragraph.

**Level.** A strong undergraduate can read it. It is long for self-study without a guide.

## 2. Oracles

**Content.** Relations become procedures with a tolerance. Part I treats oracles that reach every precision, Part II those with a fixed resolution, and Part III replaces distances by guard intervals.

**Interest.** High, for the account of which questions are decidable and for the model of limited resolution.

**Accuracy.** Sound as far as I checked. Two bounds are looser than they need to be. The Bisection Algorithm's step count is linear in $1/\varepsilon$ although the lengths shrink geometrically, so a logarithmic count is available from the same proof. The constant in Coarse Bisection is stated to be unoptimized.

**Redundancy.** Arithmetic, functions and comparison are each done at more than one level, with similar proofs. A general statement with the levels as special cases would shorten Parts II and III.

**Presentation.** The parts are well separated. The number of named properties and variants is large, and a one-page table of them would help. The paper itself observes that at a fixed resolution a coarse oracle conveys no more than an interval. That deserves to come early, with the reason to use oracles anyway, because it is the first objection a numerical analyst will raise.

**Literature.** Five works are cited. A reader will expect a comparison with computable analysis, where equality being undecidable and approximate comparison being decidable are standard, and with Bishop's constructive analysis. The paper should also say how its use of "oracle" differs from Turing's.

**Small corrections.**
- "Earlier drafts" is mentioned twice in the body, which means nothing to a new reader.
- Further Directions lists probabilistic oracles as future work, although that paper now exists.
- The `\authornote` macro in the preamble is unused.

**Level.** Advanced undergraduate with some analysis. Programming experience helps.

## 3. Probabilistic oracles

**Content.** A generator returns intervals that are correct with probability at least $p$. The paper covers the threshold at one half, combination by the union bound, amplification by majority, the impossibility of certification, examples and a Bayesian version.

**Interest.** Good for applied readers. The tools (union bound, Hoeffding, majority vote) are standard. The contribution is to fit them to the oracle framework and to say clearly what they cannot do.

**Accuracy.** The computations I repeated agree.

**Redundancy.** Low. The Bayesian and Kalman sections are loosely attached and could be examples.

**Presentation.** Good pace. The uniform sampling budget for Gaussian noise is one of the better results, and it sits under a paragraph heading. It should be a numbered proposition.

**Literature.** Four references, two of them to companion papers. A related-work section should mention median-of-means estimators, confidence sequences, dithering in signal processing and the Bernstein–von Mises theorem.

**Level.** An undergraduate with one probability course.

## 4. Completing metric spaces with families of balls

**Content.** Locating families of closed balls, the completion, completeness without sequences, extension of maps, the contraction theorem and a covering test.

**Interest.** High for teaching. As research the objects are known, and the paper says so. The new part is the axiom list and the short proofs it allows.

**Accuracy.** No error found. The paper assumes the real numbers, since distances are real, and says so in the introduction.

**Redundancy.** It follows the outline of paper 1 but stands alone.

**Presentation.** The clearest of the seven. The local test in Section 7 is dense, sits under a paragraph heading, and would benefit from being separated into a numbered statement and a proof.

**Style.** Economical. A model for the others.

**Level.** An undergraduate who has seen open and closed balls.

## 5. Median algebras and rational polytopes

**Content.** Two generalizations of betweenness: median algebras, with products, and rational polytopes, with hyperplane separation, flats, functions and dimension.

**Interest.** Medium at present. The recursive Separation property and the smallest rational flat are the ideas most worth developing. The first open question, whether the completion of a median algebra is itself median in general, is natural.

**Accuracy.** No error found.

**Redundancy.** A good deal of known polytope theory is recalled.

**Presentation.** The two parts share a motivation but not many results. The abstract is long. The paper ends on questions with no summary, so a reader has to assemble the main points alone.

**Style.** More compressed than papers 1 to 4.

**Level.** Beginning graduate, or an undergraduate with convexity and some algebra.

## 6. Linear structures

**Content.** Completion of line systems in Maudlin's sense, what such completions fail to identify, hulls, walls, holes in affine space, metrics, and locations and lattices.

**Interest.** High. The wall rules answer a question that the first half raises, and the affine results show they give the expected spaces.

**Accuracy.** No false statement found. The paper says the main statements are in Lean, which is reassuring given the number of cases. The comparisons with Maudlin lie outside that check.

**Redundancy.** Not repetitive, but broad. Sections 1 to 6 (lines and hulls), 7 to 9 (walls) and 10 to 11 (metrics, locations, lattices) could be two papers.

**Presentation.** The opening is excellent. From Section 8 on it becomes hard. Refinement is the key rule and is complicated, and the examples that explain its form come later than the rule. Pictures of a box, a wall, a guard and a round hole would save many readers. The discussions of what one accepted box tells you, and of why descent can fail, are important and should be numbered statements. There is no closing section.

**Style.** Precise and terse, sometimes too terse to follow without paper and pencil.

**A modelling point to state early.** Lines give one completion, walls another, and the choice of walls is extra data. The paper knows this. A reader should meet it in the introduction as a principle.

**Level.** Graduate. Sections 1 to 5 suit an advanced undergraduate.

## 7. From walls to manifolds and spacetime

**Content.** Light cones as walls, gluing, grids, rulers, velocities and crossings, volume, curvature, and a closing account of what the data determine.

**Interest.** High for readers in the foundations of space-time. Recovering a globally hyperbolic space-time from a dense set of events was known, and the paper says so. What it adds is a finite-looking set of rules, a gluing test on old points, and the ruler test.

**Accuracy.** No false statement found. The scope note is clear that the Lean library covers the order-theoretic core and not the calculus of Section 6 or the full curvature arguments.

**Redundancy.** Section 6 contains standard calculus in the language of crossings. The section on curvature relies mostly on theorems by others.

**Presentation.** Each section is reasonable, but seven topics in 29 pages leave little room. The paper uses results from paper 6 by number. Those numbers are typed by hand; I checked them against the current build and they are right, but they will break without warning if paper 6 is renumbered.

**Style.** Good examples in dense paragraphs.

**Level.** Graduate, with some relativity or Riemannian geometry.

## Recommendations across the set

1. Add figures, beginning with paper 6.
2. Write one page that lists the terms (relation, fine family, coarse family, oracle, prophecy, halo, guard, wall) and says where each is defined.
3. Expand the literature comparison in papers 2 and 3.
4. Turn important unnumbered paragraphs into numbered results in papers 3, 6 and 7.
5. Remove traces of earlier drafts, and make the papers cite one another as they now stand.
6. Have someone outside the project read papers 4 and 2 first. They are the best candidates for submission and the easiest to referee.
