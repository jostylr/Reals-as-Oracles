# Taking the Measure of Real Numbers

A self-study course on real numbers for high school through early college, built on the idea that a real number is a rule that answers Yes or No when asked whether it lies in an interval with fraction endpoints.

- `measure.tex` builds the book; `solutions.tex` builds the solutions manual (which also holds full proofs).
- `measure.sty` is the shared style. Problems use the `problem`, `solution` and `fullproof` environments; the book hides solutions, the manual shows them.
- Each chapter has a text file `chNN-*.tex` and a problems file `chNN-problems.tex`.

Build with `latexmk -pdf measure.tex` and `latexmk -pdf solutions.tex` (needs texlive-latex-extra and texlive-fonts-extra).

Status: Chapters 1 to 6 and Appendix A are drafted. Chapters 7 to 15 and Appendix B are placeholders.
