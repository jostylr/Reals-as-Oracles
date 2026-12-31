# Reals as Oracles

A real number can be described by which pairs of rational numbers it lies between. How much of that information can a calculation supply? What replaces an interval when we move from the number line to a plane, a metric space or spacetime?

The [project site](docs/index.html) includes an interactive ruler, [an essay for each paper](docs/papers), a [chapter guide](docs/book.html) and [Measure Lab](docs/measure-lab.html). Serve `docs/` over HTTP or use the [offline reader build](measure/lab/README.md#publish-the-lab-with-the-project-site) to run the calculators locally.

Two short essays introduce the construction.

* [Let the ruler ask the first question](why-betweenness.md) starts with measurement and makes the case for teaching real numbers through intervals.
* [A field from intervals that fail distributivity](why-betweenness-for-mathematicians.md) explains how the Identities Theorem transfers arithmetic identities from the rationals.

## Current papers

Each title opens the LaTeX source. The PDF links download the papers from the [latest release](https://github.com/jostylr/Reals-as-Oracles/releases/latest). You can also [build the PDFs locally](#building-the-pdfs).

### Real numbers and computation

* [Real Numbers as Betweenness Relations](papers/betweenness-relations.tex) ([PDF](https://github.com/jostylr/Reals-as-Oracles/releases/latest/download/betweenness-relations.pdf)) develops the real line from rational intervals, constructs arithmetic and proves the correspondence with Dedekind cuts. It characterizes the functions recoverable from rational data and explains when their extensions compose.
* [Real Numbers from Oracles](papers/oracles.tex) ([PDF](https://github.com/jostylr/Reals-as-Oracles/releases/latest/download/oracles.pdf)) studies procedures that answer interval questions with a tolerance. It compares coarse, proto- and complete oracles, and shows how to bound the error in an integral using interval enclosures.
* [Probabilistic Oracles for Real Numbers](papers/probabilistic-oracles.tex) ([PDF](https://github.com/jostylr/Reals-as-Oracles/releases/latest/download/probabilistic-oracles.pdf)) asks how much confidence to place in an answer when the evidence comes from noisy measurements or Monte Carlo estimates.

### Geometry and spacetime

* [Completing Metric Spaces with Rulers and Compasses](papers/metric.tex) ([PDF](https://github.com/jostylr/Reals-as-Oracles/releases/latest/download/metric.pdf)) characterizes points by the sweeps that reach them, completes the space before measuring lengths, and gives exact tests for when different measurements yield the same completion.
* [Betweenness Completions in Higher Dimensions: Median Algebras and Convex Sets](papers/median-convex.tex) ([PDF](https://github.com/jostylr/Reals-as-Oracles/releases/latest/download/median-convex.pdf)) compares boxes with convex polytopes. The smallest rational flat through a point determines which continuity and derivative tests can be made using accepted polytopes.
* [Completing Linear Structures by Lines and by Walls](papers/linear-structures.tex) ([PDF](https://github.com/jostylr/Reals-as-Oracles/releases/latest/download/linear-structures.pdf)) starts with Tim Maudlin’s theory of linear structures. Completing lines separately gives a missing origin for each direction. Walls recover a single origin while distinguishing the two ends of a deleted chord. The paper also constructs metrics from walls and compares locating families with Maudlin’s locations.
* [From Walls to Manifolds and Spacetime](papers/spacetime.tex) ([PDF](https://github.com/jostylr/Reals-as-Oracles/releases/latest/download/spacetime.pdf)) recovers events and chronology from a dense sample, glues patches and develops coordinates from chains of walls. Section 6 compares tangents by the sides a curve eventually occupies, integrates one-forms by weighted crossings and recovers oriented volume from a determinant of signed counts. Sections 7 and 8 examine what distances and agreement among clocks determine.

## Book

[Taking the Measure of Real Numbers](measure/README.md) is a self-study course for high school through early college. The [book](measure/measure.tex) ([PDF](https://github.com/jostylr/Reals-as-Oracles/releases/latest/download/taking-the-measure.pdf)) and [solutions manual](measure/solutions.tex) ([PDF](https://github.com/jostylr/Reals-as-Oracles/releases/latest/download/taking-the-measure-solutions.pdf)) share 674 exercises. Chapters 15–18 build calculus from interval bounds and recover the series for $e$ by Picard iteration. The [chapter review](measure/REVIEW.md) describes the revisions and numerical checks.

## Where the terms are defined

In [Chapter 7](measure/ch07-oracle.tex), an **oracle** gives exact Yes or No answers. A rule that passes all five tests describes a real number. The papers call that pattern of answers a **relation** and ask how much of it a procedure can supply.

| Term | Meaning | First place to look |
|---|---|---|
| Relation | The pairs of endpoints between which a number lies, including equality at either end. | [Betweenness](papers/betweenness-relations.tex) §3 |
| Bracketing family | A nonempty family of pairwise intersecting intervals in which no two distinct points belong to every interval. | [Betweenness](papers/betweenness-relations.tex) §5 |
| Fine family | Pairwise intersecting intervals with arbitrarily short members. | [Betweenness](papers/betweenness-relations.tex) §5 |
| Coarse family | A nonempty family of intervals with at least two points common to them all. | [Betweenness](papers/betweenness-relations.tex) §5 |
| Halo | The points at distance less than a given tolerance from an interval. The inclusive halo also contains the boundary. | [Oracles](papers/oracles.tex) §2.2 |
| Oracle | A procedure that takes an interval question and a tolerance. The kind of oracle determines what its answers guarantee. | [Oracles](papers/oracles.tex) §3.1 |
| Prophecy | An interval the procedure returns as an enclosure of the number. Even a No can come with a prophecy disjoint from the queried interval. | [Oracles](papers/oracles.tex) §3.1 |
| Wall | A division into two nonempty sides and a possibly empty middle. Each part is convex, as is either side joined to the middle. | [Linear structures](papers/linear-structures.tex) §8.1 |
| Guard | A closed side of one wall lies entirely on one side of another wall, clear of its middle. | [Linear structures](papers/linear-structures.tex) §8.2 |

## Lean proofs

[Six Lean libraries](lean/README.md) cover results from the seven manuscripts. The [LinearStructures correspondence](lean/LinearStructures/README.md) maps the two geometry papers to a single library. Each library lists what it leaves out. The [Lean workflow](.github/workflows/lean.yml) builds all six libraries and runs the [axiom audit](lean/Audit.lean).

## Earlier versions

These PDFs are kept for reference. Their definitions and terms differ from those in the current papers.

Replaced by the current papers:

* [Rational Betweenness Relations From Dedekind Cuts](articles/rational-betweenness-relations-dedekind-cuts.pdf) (February 2025), now [the betweenness paper](papers/betweenness-relations.tex).
* [Real Numbers As Rational Betweenness Relations](articles/rational-betweenness-relations-oracles.pdf) (August 2025), now [the oracles paper](papers/oracles.tex).
* [Topological Completions with Oracles](articles/reals-as-oracles-metric.pdf) (August 2023), now the metric spaces paper. The old one also touches on more general topological spaces.
* [Linear Structures and Oracles](articles/reals-as-oracles-linear.pdf) (August 2023), now developed in [the lines and walls paper](papers/linear-structures.tex) and [the spacetime paper](papers/spacetime.tex).

The original papers, from 2023. The arXiv versions are a little older than the PDFs here.

* [Rationally Querying the Reals](articles/reals-as-oracles-teaser.pdf), a very short teaser. [arXiv](https://arxiv.org/abs/2305.00981)
* [Defining Real Numbers as Oracles, an Overview](articles/reals-as-oracles-overview.pdf). [arXiv](https://arxiv.org/abs/2305.04935v1)
* [Defining Real Numbers as Oracles](articles/reals-as-oracles-main.pdf), the long paper with full proofs. It also covers mediants and continued fractions as a way to get better interval approximations. [arXiv](https://arxiv.org/abs/2305.04935)
* [Defining Real Numbers as Oracles, v2 alpha](articles/Reals-as-Oracles-v2-alpha.pdf) (March 2024), a revision of the long paper. A third version, [Defining Real Numbers With Rational Intervals](drafts/main.tex), is an unfinished draft.
* [Introduction to Oracles](articles/reals-as-oracles-slides-intro.pdf), slides.

Earlier exploratory drafts

* [Elementary Analysis with Function Oracles](articles/reals-as-oracles-functions.pdf) applies oracles to functions, using rational rectangles that bound the function over an interval. The resulting functions are continuous on the irrationals and may be discontinuous on the rationals. There is a later [source](drafts/funora.tex).
* [Rational Mathematics Education](articles/reals-as-oracles-education.pdf) is a proposal for teaching real numbers from this point of view.

## Folders

* `papers/` has the current papers, with the shared bibliography and style files.
* `measure/` is the book.
* `lean/` is the Lean check.
* `reviews/` has AI-written reviews of the papers and the book from several points of view.
* `drafts/` has unfinished and exploratory work.
* `articles/` has the PDFs of the earlier versions.
* `archive/` has the sources of earlier papers, the slides, and an early start on a book.

## Building the PDFs

PDFs of the current papers and the book are attached to releases rather than kept in the repository. A new release is made only on request, by running the "Release PDFs" workflow from the Actions page or by pushing a tag that starts with `papers-`.

To build them on your own computer, with a TeX distribution that includes `latexmk` and `biber`, run `./build-pdfs.sh`, which puts them in `pdfs/`. With Docker instead of a TeX distribution, this does the same:

    docker run --rm -v "$PWD:/work" -w /work texlive/texlive:latest ./build-pdfs.sh

The seven paper PDFs use the same names as their sources, with `.pdf` in place of `.tex`. The two book files are `taking-the-measure.pdf` and `taking-the-measure-solutions.pdf`.

To build just the first paper in its source directory, run

    cd papers
    latexmk -pdf betweenness-relations.tex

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

Every proto-oracle determines exactly one RBR, and many oracles can represent the same one. Given a starting prophecy, a proto-oracle can be turned into a complete oracle by bisection. Going from a complete oracle to its relation is a different matter: it comes down to deciding whether the real number equals a given rational, which no finite search can always settle.

## Related software

[RatMath](https://ratmath.com/) provides exact rational and interval arithmetic. The book’s [worked-example checks](measure/README.md#checking-the-worked-examples) replay its calculator examples with RatCalc.
