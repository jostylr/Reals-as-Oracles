# Taking the Measure of Real Numbers

A self-study course on real numbers for high school through early college, built on the idea that a real number is a rule that answers Yes or No when asked whether it lies in an interval with fraction endpoints.

- `measure.tex` builds the book; `solutions.tex` builds the solutions manual (which also holds full proofs).
- `measure.sty` is the shared style. Problems use the `problem`, `solution` and `fullproof` environments; the book hides solutions, the manual shows them.
- Each chapter has a text file `chNN-*.tex` and a problems file `chNN-problems.tex`. Problems come in groups: Warm-up, Practice, Challenge, Proofs (in theory order), Applications.

Build with `latexmk -pdf measure.tex` and `latexmk -pdf solutions.tex` (needs texlive-latex-extra and texlive-fonts-extra).

[Review notes](REVIEW.md) give the chapter-by-chapter findings of the content review of the first fifteen chapters (the polynomial chapter, then Chapter 15, is now Chapter 19). Chapters 15 (calculus proofs with intervals), 16 (slopes, derivatives and integrals), 17 (rulers, compasses and distances) and 18 (differential equations), Appendix C (fractions in pictures) and Appendix D (projects) were added later and have not had that review. The current draft has 597 problems and eleven extended proof boxes. The explorations at the ends of Chapters 14 and 19 connect exact intervals to compatibility, correlated coordinates, area by strips and crossings, and Sturm's rule.

## Checking the worked examples

Run `python3 measure/check-examples.py /path/to/rix` with Python 3.9+ and Bun
installed, where `/path/to/rix` is a checkout of https://github.com/ratmath/rix
(after `bun install` there). The script reads the typeset inputs and answers, checks
the polygon and factorial tables with rational bounds, and replays each "In RiX"
expression through RiX with `rix-replay.mjs`, comparing exact values.

Run `python3 measure/check-arithmetic.py` to recompute numerical statements recognized by the parser.
It skips unsupported notation and does not judge prose or proofs.

Run `python3 measure/check-book.py` to compare chapter order and titles, check for a nonempty
solution after each problem, and test selected answers with exact fractions. These include the
screen ratio, compound interest, exponential tails, series bounds, a loan rounding cell, polynomial evaluations and the Appendix B integral. These checks complement reading the explanations and exercise solutions.
