# Reals-as-Oracles
This is a project exploring a new definition of real numbers, namely, viewing a real number as an oracle that affirms when a rational interval contains the real number. While that was the initial purpose and remains the primary one, explorations into its generalizations are also being housed in this project. 

## Current papers

These are the active drafts. The title links to the PDF in the latest [release](https://github.com/jostylr/Reals-as-Oracles/releases/latest); the LaTeX source, which may be newer, is linked beside it.

* [Real Numbers as Betweenness Relations](https://github.com/jostylr/Reals-as-Oracles/releases/latest/download/dedekind-relations.pdf) ([source](papers/dedekind-relations.tex)) is the foundation. A real number is defined by which pairs of rationals it lies between. The paper develops the completion using betweenness rather than order, then adds order, functions, and arithmetic, and shows that the result matches Dedekind cuts.
* [Real Numbers from Oracles](https://github.com/jostylr/Reals-as-Oracles/releases/latest/download/oracles_short.pdf) ([source](papers/oracles_short.tex)) builds on the first paper. It is about the procedures, called oracles, that produce intervals for a real number, organized by how much they promise. Most of it is about coarse oracles, which work down to a fixed resolution, as actual computations do.
* [Probabilistic Oracles for Real Numbers](https://github.com/jostylr/Reals-as-Oracles/releases/latest/download/probabilistic_oracles.pdf) ([source](papers/probabilistic_oracles.tex)) treats procedures that are right only with high probability, such as Monte Carlo estimates and measurements.

Four papers take the ideas beyond the number line.

* [Completing Metric Spaces with Families of Balls](https://github.com/jostylr/Reals-as-Oracles/releases/latest/download/metric.pdf) ([source](papers/metric.tex)) uses balls in place of intervals, with no Cauchy sequences.
* [Betweenness Completions in Higher Dimensions: Median Algebras and Convex Sets](https://github.com/jostylr/Reals-as-Oracles/releases/latest/download/median_convex.pdf) ([source](papers/median_convex.tex)) uses boxes and convex polytopes in place of intervals. The smallest rational flat through a point determines which continuity and derivative tests can be made with accepted polytopes.
* [Completing Linear Structures by Lines and by Walls](https://github.com/jostylr/Reals-as-Oracles/releases/latest/download/linear_structures.pdf) ([source](papers/linear_structures.tex)) applies the completion to Tim Maudlin's Theory of Linear Structures, in which lines carry the geometry. It compares completing gaps on individual lines with locating points by finite cuts of boxes. The wall construction recovers one point at a puncture and two approaches across a deleted chord. Sections 8 and 9 develop the abstract and rational affine cases. Section 10 constructs a proper metric from countably many interpolating walls under the compact-box hypotheses and gives criteria for comparing metrics and wall systems. Section 11 compares locating families with Maudlin's locations and studies successive subdivision of a lattice.
* [From Walls to Manifolds and Spacetime](papers/spacetime.tex) recovers events and chronology from dense samples, glues patches, and develops coordinates from chains of walls. Section 6 compares tangent lines by eventual sides of walls, integrates one-forms by weighted crossings and recovers oriented volume from a determinant of signed counts. Sections 7 and 8 ask what metric comparisons and agreement among clocks determine. The source links to the new draft. Earlier releases combined the papers.

## Book

[Taking the Measure of Real Numbers](https://github.com/jostylr/Reals-as-Oracles/releases/latest/download/taking-the-measure.pdf) ([source](measure/)) is a self-study course for high school through early college, with a separate [solutions manual](https://github.com/jostylr/Reals-as-Oracles/releases/latest/download/taking-the-measure-solutions.pdf). The book and manual share 520 exercises. The [chapter review](measure/REVIEW.md) describes the revisions and numerical checks.

## Lean check

Six [Lean libraries](lean/README.md) cover results from the seven manuscripts. LinearStructures serves both geometry papers. The per-library notes identify theorem statements, hypotheses and omissions. The new compatibility and calculus arguments are written proofs. The verification workflow builds the libraries and runs the axiom audit on the revision being tested.

## Earlier versions

These PDFs are kept for reference. Their definitions and terms differ from those in the current papers.

Replaced by the current papers:

* [Rational Betweenness Relations From Dedekind Cuts](articles/rational-betweenness-relations-dedekind-cuts.pdf) (February 2025), now the relations paper.
* [Real Numbers As Rational Betweenness Relations](articles/rational-betweenness-relations-oracles.pdf) (August 2025), now the oracles paper.
* [Topological Completions with Oracles](articles/reals-as-oracles-metric.pdf) (August 2023), now the metric spaces paper. The old one also touches on more general topological spaces.
* [Linear Structures and Oracles](articles/reals-as-oracles-linear.pdf) (August 2023), now the linear structures paper.

The original papers, from 2023. The arXiv versions are a little older than the PDFs here.

* [Rationally Querying the Reals](articles/reals-as-oracles-teaser.pdf), a very short teaser. [arXiv](https://arxiv.org/abs/2305.00981)
* [Defining Real Numbers as Oracles, an Overview](articles/reals-as-oracles-overview.pdf). [arXiv](https://arxiv.org/abs/2305.04935v1)
* [Defining Real Numbers as Oracles](articles/reals-as-oracles-main.pdf), the long paper with full proofs. It also covers mediants and continued fractions as a way to get better interval approximations. [arXiv](https://arxiv.org/abs/2305.04935)
* [Defining Real Numbers as Oracles, v2 alpha](articles/Reals_as_Oracles_v2_alpha.pdf) (March 2024), a revision of the long paper. A third version, [Defining Real Numbers With Rational Intervals](drafts/main.tex), is an unfinished draft.
* [Introduction to Oracles](articles/reals-as-oracles-slides-intro.pdf), slides.

Earlier exploratory drafts

* [Elementary Analysis with Function Oracles](articles/reals-as-oracles-functions.pdf) applies oracles to functions, using rational rectangles that bound the function over an interval. The resulting functions are continuous on the irrationals and may be discontinuous on the rationals. There is a later [source](drafts/funora.tex).
* [Rational Mathematics Education](articles/reals-as-oracles-education.pdf) is a proposal for teaching real numbers from this point of view.

## Folders

* `papers/` has the current papers, with the shared bibliography and style files.
* `measure/` is the book.
* `lean/` is the Lean check.
* `drafts/` has unfinished and exploratory work.
* `articles/` has the PDFs of the earlier versions.
* `archive/` has the sources of earlier papers, the slides, and an early start on a book.

## Building the PDFs

PDFs of the current papers and the book are attached to releases rather than kept in the repository. A new release is made only on request, by running the "Release PDFs" workflow from the Actions page or by pushing a tag that starts with `papers-`.

To build them on your own computer, with a TeX distribution that includes `latexmk` and `biber`, run `./build-pdfs.sh`, which puts them in `pdfs/`. With Docker instead of a TeX distribution, this does the same:

    docker run --rm -v "$PWD:/work" -w /work texlive/texlive:latest ./build-pdfs.sh

For a single paper:

    cd papers
    latexmk -pdf dedekind-relations.tex

## Why

The currently used definitions of real numbers have difficulties, many of which are not needed. For example, defining a real number as a Cauchy sequence introduces non-uniqueness which leads to defining it as an equivalence class of Cauchy sequences, but this is just a mind-numbingly large and irrelevant object for a real number. 

Infinite decimals are popular conceptions, but it feels as if one ought to write it all out, which is impossible, and doing arithmetic is potentially impossible. As a quick example, try multiplying 1/9 with itself by using the decimal form. Do it out to about 20 places and appreciate what will be happening at the trillionth place. The finite approximations are also unclear as arithmetic approximations tend to lead to larger uncertainties but the typical presentation obscures this. 

Dedekind cuts are not too bad, but there is something abstract and off-putting about them. They also feel less than useful. 

It is hoped that oracles feel less abstract and more to the point. 

## Definition

This is a summary; the papers have the precise versions.

We consider rational intervals whose endpoints are included and write a:b for the interval bounded by a and b, in either order. A singleton a:a is allowed.

### Relations

The real number itself is defined as a rational betweenness relation (RBR). This is a symmetric relation on the rational numbers, where a and b are related when the real number ought to be between them, inclusively. In what follows, x represents the relation. We write a:x:b to say that a and b are x-related, and then a:b is an x-interval.

An RBR must satisfy the following properties:

1. Existence. There is an x-interval.
2. Separation. If a:x:b and c is strictly between a and b, then exactly one of the following holds: 1) a:x:c and not c:x:b; 2) c:x:b and not a:x:c; 3) c:x:c.
3. Consistency. If a:b contains an x-interval, then a:b is an x-interval.
4. Singular. If c:x:c and d:x:d, then c = d.
5. Inward. If a:x:b but not a:x:a, then there is a c between a and b, different from a, such that c:x:b.

These relations form the real number field.

### Oracles

It is difficult to be precise with real numbers in practice, so the working notion is that of an oracle. This is a procedure that takes in a rational interval and a rational tolerance delta > 0 and is asked whether the real number is in that interval, more or less, with delta being the slack. It answers Yes or No, usually backed by an interval of its own, called a prophecy, that is supposed to contain the real number. It may also decline to answer. The same question can get different answers on different runs.

Three properties are central:

1. Existence. Some question gets a Yes.
2. Separation. If a prophecy a:b is split at a point m in it, then asking about a:m and m:b with the same tolerance gives at least one Yes.
3. Disjointness. An interval disjoint from a prophecy gets a No once the tolerance is less than the distance between them.

Oracles come in levels, according to what they promise:

* A coarse oracle has a fixed resolution and satisfies Separation and Disjointness for tolerances at or above it. Measurements and fixed precision arithmetic are like this.
* A proto-oracle satisfies them for every tolerance, but may decline to answer some questions.
* A complete oracle is a proto-oracle that always answers, and answers consistently.

Every proto-oracle determines exactly one RBR, and many oracles can represent the same one. A proto-oracle can be turned into a complete oracle by an explicit construction. Going from a complete oracle to its relation is a different matter: it comes down to deciding whether the real number equals a given rational, which no finite search can always settle.

## Future directions

In addition to the papers, I am also working on a site for [Rational Mathematics](https://ratmath.com/) and probably companion libraries in JavaScript. That's a stretch goal. 


