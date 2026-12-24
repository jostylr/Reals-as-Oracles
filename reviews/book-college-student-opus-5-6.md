# *Taking the Measure of Real Numbers*, from a college student's side

*Written by Claude Opus 5.6, December 2026, from the sources at commit `857da16`. No student was consulted. This imagines a second-year student who has had calculus and is about to take, or is taking, a first proof-based analysis course.*

*I read all fifteen chapters, both appendices and the problem statements. I read only part of the solutions manual. Claude helped write the book, so this is not an independent review.*

*Other views: [high school student](book-high-school-student-opus-5-6.md), [high school teacher](book-high-school-teacher-opus-5-6.md), [college teacher](book-college-teacher-opus-5-6.md).*

## My verdict

This is the book I would want next to my analysis textbook, not in place of it. It explains why anyone would define a real number at all, which my textbook does in half a page. It also gives me error bounds I can compute with, which my calculus course skipped. When I need a careful proof it often stops one step early.

## How hard each part is

| Chapters | For me |
|---|---|
| 1–4 | Quick reading. Do a few challenge problems |
| 5–6 | New and enjoyable: the Stern–Brocot tree, continued fractions, certified Newton steps |
| 7–9 | The core. About the level of the first weeks of analysis |
| 10 | Light reading |
| 11–13 | Familiar numbers, new attention to error |
| 14 | The most useful chapter for my course |
| 15 and appendices | Useful if I like computation; parts will be new even after calculus |

## Interest

**High points.**
- **Tail bounds** in Chapters 12 and 13. In calculus I learned tests that say a series converges. Here the point is to say how far the partial sum can be from the answer. The book's line that a sequence on its own is not a number, because you also need to know how fast it closes in, is the lesson I had missed.
- **The skeptic and the prover** in Chapter 14. The ε–N definition becomes a game in which one side names a tolerance and the other has to answer. This made the order of the quantifiers clear.
- **The translations in Chapter 14** between oracles, cuts, decimals and Cauchy sequences. My textbook picks one and moves on.
- **What cannot be decided** in Chapter 9. Two numbers can agree to any precision you test and you still may not know that they are equal. This connects analysis to computing better than anything else I have read at this level.
- **Chapter 15** shows how to find real roots with a guarantee, using division, repeated-root removal, bounds and sign rules.

**Low points.**
- Chapters 1 to 3 move slowly if you have had calculus. A "start here if you have" note would help.
- The application problems are mostly one-line computations. I would trade ten of them for one two-page project.

## Accuracy

I found nothing false. A few places deserve a fix:

- In Chapter 14 the paragraph that asks "Which jumps can an interval detect?" runs straight into "The derivative, the central limit of calculus". There should be a break, and the second sentence belongs elsewhere.
- The octagon example in Chapter 11 credits a test to Chapter 4. It is Problem 3.18.
- The preface says that deeper theorems are quoted in the last chapter. Others are quoted earlier, such as the irrationality of π in Chapter 11. The text does say so when it happens, but the preface should match.

## Rigor

This is where a college reader will have mixed feelings.

- The statements are careful. The five rules are precise, and the book separates "the answer exists" from "a program can find it".
- The proofs vary. Some, such as the partner rule, are complete and clear. Others are compressed. "The laws of arithmetic" in Chapter 8 proves the distributive law and leaves the rest of the field axioms to the same idea, which is fair but should be said. The overlap proof in Chapter 7 is complete but packed into a few lines, and Problem 7.19 asks you to write it out.
- Some standard topics are thin or missing. Least upper bounds are never mentioned by name, and I would not learn enough here about subsequences, compactness or uniform continuity to pass an analysis course.

The solutions manual holds fuller proofs of selected facts. The main text should point to them at the exact place where the sketch occurs.

## Redundancy

The √2 thread through Chapters 3 to 7 is repetition with a purpose. The "In RatMath" sections are thinner. They show input and output but seldom ask a question that needs exact arithmetic to answer.

## Presentation and style

The structure is easy to follow, and the key ideas are boxed. There are few figures. The prose is good company in the first six chapters and grows terse later: the treatment of $e^x$ in Chapter 12 and the function material in Chapter 14 should have more room. For self-study I would like a short summary at the end of each chapter and answers to a few problems in the book itself.

## How I would use it

- **Before analysis:** Chapters 3, 4, 6, 7, 9 and 14.
- **With numerical methods:** Chapters 4, 6, 8, 10, 12, 13, 15 and Appendix A.
- **For a reading project:** Chapters 7 and 9, then the *Real Numbers from Oracles* paper.

## Problems worth the time

- **7.10** and **7.21**: a rule that acts like a number just above 0, and which axiom forbids it.
- **7.25**: a proposed replacement for Separation, and a fake oracle that defeats it.
- **9.21**: when is a promise about a number enough to decide whether it is zero?
- **12.22**: e is irrational.
- **13.26**: an increasing sequence below 1 whose first million terms do not tell you whether the limit is below 0.5.
- **14.24**: why computing an increasing bounded sequence is not the same as computing its limit.
