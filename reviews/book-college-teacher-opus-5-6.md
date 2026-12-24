# *Taking the Measure of Real Numbers*, from a college teacher's side

*Written by Claude Opus 5.6, December 2026, from the sources at commit `857da16`. No instructor was consulted and nothing here has been tried with a class. This imagines a professor who teaches calculus, introduction to proof, real analysis and courses for future teachers.*

*I read all fifteen chapters, both appendices and the problem statements. I read only part of the solutions manual. Claude helped write the book, so this is not an independent review.*

*Other views: [high school student](book-high-school-student-opus-5-6.md), [college student](book-college-student-opus-5-6.md), [high school teacher](book-high-school-teacher-opus-5-6.md).*

## My verdict

It is a good supplement and an unusually good text for one course: mathematics for prospective secondary teachers. It could also support a first-year seminar or a transition-to-proof course. It is not an analysis text, and it does not claim to be.

Its distinctive contribution is to keep three things apart that students run together: a number being defined, a number being approximated with a guarantee, and a question about a number being decidable. Standard texts leave the last one out.

## Where it fits

| Course | Chapters | Role |
|---|---|---|
| Capstone for future teachers | 1–11, 13, 14 | Main text, with a supplement on field and order axioms |
| Transition to proof | 2, 3, 5, 7–9 | Source of problems and a running example |
| First-year seminar | 1–4, 6, 9, 10 | Main text |
| Real analysis | 7, 9, 14 | One or two weeks of motivation |
| Numerical methods | 4, 6, 8, 10, 12, 13, 15, Appendix A | Supplement on guaranteed error |
| Calculus II | 12, 13 | Tail bounds beside the convergence tests |

**Level.** Chapters 1 to 6 need only algebra, though several challenge problems are at the level of elementary number theory. Chapters 7 to 9 need a willingness to prove things. Chapter 14 assumes that limits have been seen before. Chapter 15 and Appendix B need calculus to be appreciated.

## Interest

- **The definition is teachable.** Five rules for Yes and No answers are easier to motivate than an equivalence class of Cauchy sequences. The fake oracles, one for each rule, are a model of how to introduce axioms.
- **Three algorithms, one number.** Bisection, mediants and Newton are compared by the work they do and the kind of interval they give.
- **Quantitative convergence.** Series arrive with bounds on the tail. I wish every calculus text did this.
- **Honest computability.** The Goldbach number, and the comparison with a margin, bring undecidability into reach without Turing machines.
- **Chapter 15** collects exact polynomial tools (greatest common divisors, repeated roots, bounds, Descartes, Sturm) that have dropped out of the usual curriculum.

## Accuracy

I found no false mathematical statement in the text. I ran the repository's two checks: 652 numerical statements recompute correctly, and all 520 problems have matching solutions. I did not read every solution. Points to correct:

1. **Chapter 14.** The paragraph "Which jumps can an interval detect?" runs into a sentence about the derivative. A paragraph break is missing, and that sentence belongs with the material before the heading.
2. **Chapter 11.** "The full sign and square test of Chapter 4" is Problem 3.18. Chapter 7 cites it correctly.
3. **Chapter 7.** "For the table…" refers to Chapter 1 without saying so. In the Inward rule, "$c \ne a$ strictly between $a$ and $b$" says the same thing twice.
4. **Notation.** φ is Euler's function in Problem 2.24 and the golden ratio elsewhere.
5. **Preface.** It confines quoted theorems to the last chapter. The irrationality of π (Chapter 11) and Euler's value for the sum of reciprocal squares (Chapter 13) are also quoted.

## Rigor

The definitions are precise. The proofs are uneven, and an instructor has to know where.

- **Solid as written:** irrationality of roots, neighboring fractions, the partner rule, and the tail bounds.
- **Compressed or sketched, and in need of a lecture:** the overlap theorem in Chapter 7, the well-definedness of arithmetic and the laws of arithmetic in Chapter 8, and the detection of jumps in Chapter 14.
- **Left out of the main line:** a full verification that the oracles form an ordered field, and any mention of least upper bounds by name.

The laws of arithmetic deserve particular care. The argument picks a common fraction for each input from all the intervals used on both sides, and then evaluates both sides at those fractions. It is an elegant proof. The text gives it one paragraph, treats only the distributive law, and does not stop to say that the same argument gives every identity. The companion paper on betweenness relations states this as a theorem. The book should borrow that statement.

The solutions manual contains fuller proofs of nine selected facts. Margin references from the text would help students find them.

## Redundancy

Within the book, little. With respect to the companion papers, the overlap is appropriate for a different audience. The calculator sections could be combined into one appendix with a few substantial labs.

## The problems

The best are in Chapters 3, 5, 7, 9 and 14. Examples are 5.23 on best approximations, 7.25 on a failed replacement for Separation, 9.23 on deciding equality of computable irrationals, and 14.24 on computable increasing sequences. They are the reason I would assign the book.

The applications are weaker. Many are routine conversions with an interval added, and some models are thin, such as the bank rates in 9.25 and the orbit in 5.32. For a college course I would want perhaps eight longer projects. Natural topics are building an interval calculator, certifying a root of a polynomial with nearly equal roots, tracing one historical estimate of π with modern bounds, and comparing the four constructions of the reals.

## Presentation

The arc from measuring to roots to definition to limits is well judged. The slope is not. Chapters 1 to 6 are gentle, Chapter 7 is a step up, and Chapter 14 is another. The early prose is relaxed, and the later prose is written for someone who already knows the material. Chapter 12 on $e^x$ and Chapter 14 on functions would gain most from being expanded.

Four figures in fifteen chapters is too few. The book also lacks a bibliography aimed at students, chapter summaries and an index.

## Style

Plain and confident. It avoids both chattiness and formality for its own sake. The opening claim, that you already know what √2 is because you can answer questions about it, is a fine sentence to begin a course with. Instructors who prefer the axiomatic approach will want to say that this is one construction among several. Chapter 14 does so, but late.

## Compared with the usual path

| | Standard analysis text | This book |
|---|---|---|
| Real numbers | Axioms, or a construction in an appendix | A construction built over seven chapters |
| Approximation | Limits first, error bounds later or never | Error bounds first, limits last |
| Computation | Mostly absent | Central |
| Compactness, uniformity, integration | Core | Mostly absent |
| Proof training | Systematic | Occasional |

The two complement each other. I would not replace one with the other.

## Before I would adopt it

1. Complete proofs of the ordered field properties and of least upper bounds, in the text or an appendix.
2. A dependency chart with prerequisites for each chapter.
3. More room in Chapters 7, 8, 12 and 14.
4. Longer projects and more figures.
5. A trial in which students work through Chapters 7, 9 and 14 without the manual. The repository's own review notes ask for an independent reader, and I agree.
