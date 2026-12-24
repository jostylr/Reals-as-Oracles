# The seven papers: a critical review

*Reviewer: Claude Opus 5.6, December 2026, reading the sources at commit `857da16`. This is the unfavorable review of three. It makes the strongest case against the papers that I think is fair. The [positive](papers-positive-opus-5-6.md) and [neutral](papers-neutral-opus-5-6.md) reviews give the other sides.*

*Claude models helped write and check these papers, so this is not an independent review. I read all seven in full and checked selected arguments by hand. I did not find a false theorem, and nothing here should be read as claiming one. The objections concern value, novelty, length and exposition. Comments on missing literature come from general knowledge and should be checked before anyone acts on them.*

## The case against the program

**Familiar destinations.** The first paper ends at the real line. The metric paper ends at the usual completion. The polytope section ends at real affine space. The wall paper ends, in its main examples, at ordinary closure. The space-time paper ends at a recovery theorem that others had proved. New routes to known places need to be shorter, more general or more useful than the old ones. The papers rarely stop to argue which of these they claim.

**Too much vocabulary.** Relations, fine, coarse and bracketing families, oracles, proto-oracles, complete, coarse, graded and guarded oracles, prophecies, halos, generators, walls, guards. A reader has to learn a private language before reaching the first result that would be news to an expert.

**Finite questions, infinite tools.** The appeal of the program is that points are found by finite questions. The linear structures paper uses a well-ordering in one construction and the ultrafilter lemma in its compactness argument. That is legitimate mathematics, and the paper marks the second use, but it weakens the pitch. A reader is never told as a whole which results stay constructive.

**No figures.** There is not one figure in seven papers about intervals, balls, polytopes, lines and light cones. This is the easiest serious fault to repair.

**Thin placement in the literature.** Paper 2 cites five works and paper 3 cites four. A referee in either field will notice at once.

### Reading order and the level actually required

| Order | Paper | Pages | Realistic reader |
|---|---|---|---|
| 1 | Betweenness relations | 43 | A patient mathematics major, already comfortable with proof |
| 2 | Oracles | 28 | A senior or first-year graduate student |
| 3 | Probabilistic oracles | 18 | An undergraduate who knows Hoeffding's inequality, or will accept it |
| 4 | Metric spaces | 17 | An undergraduate in a metric spaces course |
| 5 | Median and convex | 20 | A graduate student |
| 6 | Linear structures | 52 | A specialist or a determined graduate student |
| 7 | Spacetime | 29 | A specialist who has already read paper 6 |

There is a cliff between paper 5 and paper 6.

## 1. Betweenness relations

**Interest.** Limited for a reader who accepts Dedekind cuts. The five properties are not simpler than the definition of a cut, and the paper needs 43 pages to reach arithmetic, functions and the isomorphism.

**Redundancy.** This is the main fault. Cuts are treated twice, first symmetric and then ordered, and the agreement of arithmetic is argued twice. The long intermediate value example in Section 3 is done by hand and then made unnecessary by later theorems.

**Accuracy.** The theorems appear sound. The claim that relations "can be generalized to other spaces using containers" refers to something never defined, and later papers did it differently.

**Presentation.** Many proofs are case checks on the order of four points. They are correct and dull. There is no diagram. The Generation theorem, which would interest a reader most, arrives in Section 5.

**Style.** Saying that Cauchy sequences "have almost a misleading quality" is an opinion presented without enough argument. It invites a fight the paper does not need. The missing article in "If relation has no root", the phrase "the least element of the $C$" and the undefined "Chaining" suggest a last proofread was skipped.

**What would change my mind.** A 25-page version that states the Generation theorem by page 5 and moves ordered cuts to an appendix.

## 2. Oracles

**Interest.** The central observation, that equality is undecidable while comparison up to a tolerance is not, is basic in computable analysis. The paper presents it well but never mentions that field.

**Redundancy.** Theorems on compatibility, arithmetic and functions come back at the exact, coarse and guarded levels with nearly the same proofs.

**Accuracy.** Sound as far as I checked, but some bounds are careless. The bisection count is given as at most $2|P_0|/\varepsilon + 1$ steps. The proof itself shows the length falls by a third each time, so the count is logarithmic. A reader who does numerical work will see a linear bound for bisection and doubt the rest.

**The awkward admission.** Section 7 says that "at a fixed resolution, a coarse oracle conveys no more than an interval". If so, much of Part II is interval arithmetic with a protocol attached. The paper's answer is that the protocol matters. That needs an example in which the oracle does something interval arithmetic does not.

**Presentation.** Too many variants with too little guidance on which to use. The body mentions "earlier drafts" twice, and Further Directions proposes probabilistic oracles as future work when that paper is next in the sequence.

**The name.** "Oracle" already has a meaning in computability, and "prophecy" adds color without precision.

**What would change my mind.** One general theorem in place of three parallel ones, and an honest section on computable analysis.

## 3. Probabilistic oracles

**Interest.** Modest. The union bound, Hoeffding's inequality and majority voting are textbook tools. The one-half threshold is what anyone who has amplified a randomized algorithm would expect.

**Redundancy.** Low inside the paper, high with respect to the literature.

**Accuracy.** The numbers I checked are right.

**Presentation.** The Bayesian section and the Kalman filter are attached rather than integrated. One of the most original results, the uniform sampling budget, is placed under a paragraph heading and is easy to miss.

**Literature.** Four references, two of them to companion papers, is not acceptable for a paper on repeated noisy measurement. There is no discussion of confidence sequences, median-of-means or dithering.

**What would change my mind.** A worked problem where the oracle view gives a better procedure than a standard confidence interval does.

## 4. Completing metric spaces with families of balls

**Interest.** This is the best of the seven, and the criticism is correspondingly narrow: it is a paper of new proofs. The points are Richman's locations, formal balls are well known, and the resulting completion is the usual one. The paper says so, which leaves the question of where it could be published. An expository journal is the natural answer, and it should be written openly for one.

**Accuracy.** No error found.

**Redundancy.** Its outline repeats paper 1 step by step. Anyone reading in sequence will feel it.

**Presentation.** The local test in Section 7 is the weak point. It has a dense proof under a paragraph heading and no number to cite.

**Style.** Good.

**What would change my mind.** Lead with the contraction theorem, which is the reason to care, and develop the axioms afterwards.

## 5. Median algebras and rational polytopes

**Interest.** Low to moderate as it stands. The paper calls itself exploratory, and it reads that way.

**Redundancy.** Large parts recall standard facts about median algebras and polytopes. The new statements are hard to pick out.

**Accuracy.** No error found. The central question of Part I, whether the completion is a median algebra in general, is left open, so Part I lacks its natural theorem.

**Presentation.** Two papers under one title. The abstract tries to list everything. There is no conclusion.

**Style.** Compressed, with much notation for its length.

**What would change my mind.** Split it. Part II with the smallest rational flat as its headline could stand by itself. Part I should wait until its question is answered.

## 6. Linear structures

**Interest.** The opening question is the best sentence in the set. The difficulty is what follows. The answer to "how many origins?" turns out to depend on whether you use lines or walls, and on which walls. A skeptic will say that the walls were chosen so that the ordinary plane comes out.

**Redundancy.** Not repetition but sprawl. Line systems, hulls, walls, holes, metrics, Maudlin's locations and lattices do not all belong in one paper. At 52 pages it will lose most readers and many referees.

**Accuracy.** No false statement found. Here the Lean check matters a great deal, because the prose proofs from Section 8 on are so compressed that few people will verify them by reading.

**Presentation.** The hardest of the seven. Refinement is a complicated rule, and it is stated before the examples that make sense of it. Notation such as $C^\circ$, $C^*$ and $\prec$ arrives with little motivation. Key facts, including what a single accepted box tells you and why descent can fail, are in unnumbered paragraphs. There is no conclusion.

**Style.** Telegraphic. Sentences that need a picture get a symbol.

**What would change my mind.** Two papers, ten figures, and a page before Refinement that shows a simpler rule failing.

## 7. From walls to manifolds and spacetime

**Interest.** The title promises a great deal. The main recovery theorem was already known for globally hyperbolic space-times, as the paper says. What is left is a rephrasing with some useful tests around it.

**Redundancy.** Section 6 spends pages on line integrals and determinants that any reader at this level knows, restated as counts of crossings. Section 7 rests mostly on cited theorems about curvature.

**Accuracy.** No false statement found. But the formal check covers the order-theoretic part, and the analytic Section 6 and most of the curvature argument are outside it. Those parts deserve an independent reader more than any other pages in the set.

**Presentation.** Seven subjects in 29 pages, with no figure, not even of a light cone. It is not self-contained: it cites results in paper 6 by hand-typed numbers. They are correct today and will silently go wrong if that paper changes.

**Style.** Too many ideas per paragraph.

**Physical relevance.** The data are an exact causal relation on a dense set of events. Nobody has that. The oracles paper was about limited resolution, and this paper would be the natural place to use it. It does not.

**What would change my mind.** A version of the light-cone theorem with finitely many events and coarse answers, even in flat space with one space dimension.

## If only three things are done

1. Cut papers 1 and 6, and split 6.
2. Draw pictures.
3. Compare papers 2 and 3 with the fields they belong to.
