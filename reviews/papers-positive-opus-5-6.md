# The seven papers: a favorable review

*Reviewer: Claude Opus 5.6, December 2026, reading the sources at commit `857da16`. This is one of three reviews of the same papers. Here the reviewer reads as an advocate and makes the best honest case. The [neutral](papers-neutral-opus-5-6.md) and [negative](papers-negative-opus-5-6.md) reviews weigh the same material differently.*

*Claude models helped write and check these papers, so none of the three is an independent review. I read all seven papers in full and checked selected arguments by hand. I did not rebuild the Lean proofs. What I say about Lean coverage comes from the papers and the repository.*

## Overall

The program has one good idea and follows it a long way. A real number is identified by the rational intervals that contain it, and a short list of rules says when a set of intervals does that job. From that start the papers go in two directions. One asks what happens when the answers come from a real procedure with limited precision, limited time or some chance of error. The other asks how much of the idea survives when the line is replaced by a metric space, a median algebra, a system of lines or a space-time.

Three qualities run through all seven.

- **The definitions are tested.** Each list of axioms comes with examples that satisfy all the axioms but one, so a reader learns what each rule is for.
- **The limits are stated.** The papers say where the method fails and who got there first.
- **Existence is tied to finite evidence.** To show two points differ you exhibit two separated boxes. To show they are equal you have to finish an infinite task. That asymmetry explains a surprising amount.

### Reading order and level

| Order | Paper | Pages | Comfortable reader |
|---|---|---|---|
| 1 | Betweenness relations | 43 | Undergraduate who has had real analysis or abstract algebra |
| 2 | Oracles | 28 | Advanced undergraduate in mathematics, computer science or numerics |
| 3 | Probabilistic oracles | 18 | Undergraduate with a course in probability and some analysis |
| 4 | Metric spaces | 17 | Undergraduate who has just met metric spaces |
| 5 | Median and convex | 20 | Beginning graduate student |
| 6 | Linear structures | 52 | Graduate student in topology or geometry; Sections 1 to 5 are accessible earlier |
| 7 | Spacetime | 29 | Graduate student in geometry or mathematical physics |

The metric paper depends very little on the others. A reader who wants the quickest sample of the program could begin there.

## 1. Betweenness relations

**Interest.** High. Most constructions of the reals begin by choosing a direction: a lower set, or a sequence headed somewhere. This one begins with the symmetric statement "this interval contains it" and adds order afterwards. The completion is built from betweenness alone, and Section 8 then shows that an order can be chosen and carried across. That is a new perspective on a familiar object.

**What is best.** The Generation theorem (Theorem 1) is the engine. It says when a loose collection of intervals pins down exactly one relation, and it lets later proofs name a few convenient intervals instead of describing all of them. Two other results deserve to be better known. The Archimedean property is equivalent to every relation having intervals as short as you like. And the Identities theorem gets the field laws by finding one shared rational witness, which removes much of the usual drudgery.

**Accuracy.** I found no mathematical error. The independence examples for the five properties are a real strength.

**Redundancy.** The treatment of ordered Dedekind cuts near the end revisits earlier ground, but it does so to prove that the new objects match the standard ones, which skeptical readers will want.

**Presentation and style.** The paper is patient. Properties have memorable names, and the proofs use those names. The related-work section compares constructions fairly and includes less familiar ones.

**Who should read it.** A student who has seen Dedekind cuts and felt that something was arbitrary about them.

## 2. Oracles

**Interest.** High, and perhaps the widest of the seven. It turns the first paper into something that can run. An oracle is asked about an interval and a tolerance, and may answer Yes, No or "cannot tell".

**What is best.** The table in "Where Undecidability Lives" is the clearest contribution. It separates the questions a finite computation can always settle from those it cannot, and it places the trouble at exact equality with an endpoint. The Goldbach and Collatz examples make this vivid: a number can be known to twenty digits while the question of whether it equals zero is an open problem. The coarse oracle in Part II is a good model of an instrument with a fixed resolution, and the compatibility theorem shows that its answers cannot wander far from one another.

**Accuracy.** The hypotheses are careful. The measurement example warns that enlarging the tolerance does not repair a device whose readings drift, and gives a counterexample.

**Redundancy.** The exact, coarse and guarded versions have proofs of a similar shape. The parallel is deliberate, and it makes the third version quick to read.

**Presentation and style.** The three-part structure works. The paper says which parts it regards as new.

**Who should read it.** Anyone who writes numerical code or teaches the reals to computer science students.

## 3. Probabilistic oracles

**Interest.** High for an applied reader. It asks what is left when every answer is only probably right.

**What is best.** The one-half threshold is satisfying because it is sharp: above one half, repeated runs can be combined into a dependable answer; at one half, they need not be. The section on the lack of certification is just as valuable. No number of runs turns a probable answer into a proof, and the paper says so directly. The example in which noise helps, by acting as dither against a coarse grid, is a small delight.

**Accuracy.** The bounds I recomputed, including the number of runs in the amplification example, agree.

**Redundancy.** Very little. It is short.

**Presentation and style.** The friendliest of the technical papers. The examples (Gaussian readings, a Cauchy median, Bayesian grids, Kalman filtering) are ones that working scientists know.

**Who should read it.** Undergraduates in statistics, engineering or physics. They can start here if they accept a page of definitions on trust.

## 4. Completing metric spaces with families of balls

**Interest.** High, and out of proportion to its length. The completion of a metric space is built from balls that locate a point, with no sequences and no equivalence classes.

**What is best.** The proof of the contraction mapping theorem. One family of balls, one for each point of the space, locates the fixed point directly. It could be shown in a lecture alongside the usual iteration argument.

**Accuracy.** I found no error. The five properties are again shown to be independent.

**Redundancy.** The outline follows the first paper, but the objects and most proofs are different.

**Presentation and style.** The best written paper in the set. It is self-contained, it is the right length, and it says plainly that the points are the same as Richman's locations and that formal balls have a long history.

**Who should read it.** A student in the second week of metric spaces, or an instructor looking for a different proof to show.

## 5. Median algebras and rational polytopes

**Interest.** Good. It asks what "between" should mean off the line and gives two answers. In a median algebra any three points have a middle. In rational affine space intervals become polytopes.

**What is best.** Organizing the paper around the two facts that make the line work lets the reader see which one each setting keeps. The recursive Separation property for hyperplanes is attractive: either the point is on one side, or it lies in the hyperplane and the question drops a dimension. The "smallest rational flat" through a point then measures how rational the point is.

**Accuracy.** No error found. Open questions are marked as open.

**Redundancy.** Some standard facts on polytopes are restated, which helps a reader who is new to them.

**Presentation and style.** It calls itself exploratory, and it is honest about what remains unsettled. Ending with questions suits it.

**Who should read it.** A beginning graduate student looking for problems that can be stated in a paragraph.

## 6. Linear structures

**Interest.** Very high for a geometer. The opening question is excellent: how many origins are missing from the punctured rational plane? Completing along lines gives one for every rational direction. Completing with walls gives one.

**What is best.** The change from lines to walls, and the Refinement rule that makes walls work. The paper first shows what lines alone cannot decide, with small examples such as the Y and the three branches. It then introduces walls to repair exactly that failure. The payoffs are strong: ordinary closure is recovered after any bounded deletion from the rational affine plane, a round hole costs only one guard, a compatible metric is built by counting cuts, and the integer lattice is taken to real space by subdivision.

**Accuracy.** I found no false statement. The introduction says the main statements are proved in the accompanying Lean library.

**Redundancy.** Little within the paper. Its length comes from its reach.

**Presentation and style.** The examples carry it. The circle, the arctangent, the puncture whose missing points form a circle of directions, and the non-metrizable space built from ω₁ each show why a hypothesis is there.

**Who should read it.** Graduate students in topology or geometry, and readers of Maudlin who want his line systems completed.

## 7. From walls to manifolds and spacetime

**Interest.** Very high. It asks what a scatter of events and the question "could this one influence that one?" can determine. Under global hyperbolicity the answer is every event, the topology and the chronology.

**What is best.** Three things. Light cones serve as walls, so the whole earlier apparatus has a physical reading. The gluing theorem uses old points only and keeps the Hausdorff test separate, which shows exactly where it can fail. And the last section, on what is determined and what is chosen, shows that enough overlapping clocks can fix the differentiable structure even after their numbers are erased.

**Accuracy.** I found no false statement. The paper separates what is checked in Lean from what is proved by hand, and names the earlier theorems it overlaps.

**Redundancy.** Each section adds a new kind of data (cones, patches, grids, rulers, crossings, curvature), so it builds rather than repeats.

**Presentation and style.** The physical examples, such as the satellite clocks, the cylinder and the event at null infinity, are well chosen.

**Who should read it.** Graduate students in relativity or geometry, after the first eight sections of the linear structures paper.

## Closing

The most publishable pieces in their present form seem to me to be the metric paper, for its economy, and the oracles paper, for its account of where undecidability enters. The most ambitious is the pair on walls and space-time. Together they make a case that "which finite regions contain it?" is a productive question to ask about points of any kind.
