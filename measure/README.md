# Taking the Measure of Real Numbers

A self-study course on real numbers for high school through early college, built on the idea that a real number is a rule that answers Yes or No when asked whether it lies in an interval with fraction endpoints.

- `measure.tex` builds the book; `solutions.tex` builds the solutions manual (which also holds full proofs).
- `measure.sty` is the shared style. Problems use the `problem`, `solution` and `fullproof` environments; the book hides solutions, the manual shows them.
- Each chapter has a text file `chNN-*.tex` and a problems file `chNN-problems.tex`.

Build with `latexmk -pdf measure.tex` and `latexmk -pdf solutions.tex` (needs texlive-latex-extra and texlive-fonts-extra).

[Review notes](REVIEW.md) give the chapter-by-chapter findings. The fifteen chapters, both appendices and the solutions have had a content review. The current draft has 520 problems and nine extended proof boxes. The new explorations at the ends of Chapters 14 and 15 connect exact intervals to compatibility, correlated coordinates, area by strips and crossings, and Sturm's rule.

## Checking the worked examples

Run `python3 measure/check_examples.py` from the paper repository with Python 3.9+
and Bun installed. The script reads the typeset inputs and answers, checks the
polygon and factorial tables with rational bounds, and replays each tagged expression
through the sibling RatCalc CLI. For a separate checkout, pass the path to
`apps/calc/index.js` as the first argument.

Run `python3 measure/check_arithmetic.py` to recompute numerical statements recognized by the parser.
It skips unsupported notation and does not judge prose or proofs.

Run `python3 measure/check_book.py` to compare chapter order and titles, check for a nonempty
solution after each problem, and test selected answers with exact fractions. These include the
screen ratio, compound interest, exponential tails, series bounds, a loan rounding cell, polynomial evaluations and the Appendix B integral. These checks complement reading the explanations and exercise solutions.
