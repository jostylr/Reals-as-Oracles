# Taking the Measure of Real Numbers

A self-study course on real numbers for high school through early college, built on the idea that a real number is a rule that answers Yes or No when asked whether it lies in an interval with fraction endpoints.

- `measure.tex` builds the book; `solutions.tex` builds the solutions manual (which also holds full proofs).
- `measure.sty` is the shared style. Problems use the `problem`, `solution` and `fullproof` environments; the book hides solutions, the manual shows them.
- Each chapter has a text file `chNN-*.tex` and a problems file `chNN-problems.tex`. Problems come in groups: Warm-up, Practice, Challenge, Proofs (in theory order), Applications.

Build with `latexmk -pdf measure.tex` and `latexmk -pdf solutions.tex` (needs texlive-latex-extra and texlive-fonts-extra).

[Review notes](REVIEW.md) cover the original course and the later calculus review. The current draft has 674 problems and twelve extended proof boxes. Chapters 15–18 develop the integral, uniform derivatives, completion and differential equations. Chapter 18 recovers the series for $e$ by Picard iteration. Appendices C and D offer fraction diagrams and longer projects.

## Calculator companion

[Explore the RiX and JavaScript labs](lab/README.md) for all 19 chapters and four appendices. The companion includes a graph workshop, the eight projects, a cumulative plain RiX module, separate solutions and an offline edition you can build locally.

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
screen ratio, compound interest, exponential tails, series bounds, a loan rounding cell, polynomial evaluations, the calculus and ODE tables, the Picard bounds and the Appendix B integral. These checks complement reading the explanations and exercise solutions.
