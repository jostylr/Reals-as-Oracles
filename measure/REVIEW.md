# Content review of Taking the Measure of Real Numbers

This pass covered the reading, problems, solutions, extended proofs and appendices. The table records representative changes. Problem counts include the new explorations at the ends of Chapters 14 and 15. Earlier exercise numbers are preserved.

| Chapter | Problems | Main points revised |
|---|---:|---|
| 1. Measuring | 34 | Separate a singleton from a bracket that can shrink. A finite number of binary answers cannot distinguish every possible length. Correct the speed bounds and explain why measuring a stack gives an average. |
| 2. Fractions | 35 | Use reduced fractions where required. Distinguish averaging two rates from pooling counts and explain the role of the chosen numerator and denominator in the mediant. |
| 3. The diagonal | 35 | Give the domain of the squaring test. A negative interval can have squared endpoints on opposite sides of two without containing the positive square root. |
| 4. Bisection | 35 | Distinguish a strict comparison from the closed endpoint test. Round the pendulum bounds outward and test the half-millimetre boundary in the A0 exercise. |
| 5. Mediants | 33 | Distinguish individual moves, runs and convergents. The gear cap restricts both entries. The screen cap restricts only the denominator. With at most 100 pixels on the short side the winner is 140/99. Its midpoint with 99/70 is just above the root. |
| 6. Newton | 35 | Keep the partner exact until the final rounding. Distinguish reaching a root from converging to it. Check the reciprocal iteration only on its domain of improvement. |
| 7. The oracle | 34 | Challenge the reader to catch five impostors before stating the rules. Distinguish exact membership, arbitrarily fine enclosures and comparisons with a margin. Include a singleton in the separation proof and check what happens to Inward on a discrete instrument grid. |
| 8. Arithmetic | 35 | Handle signs and zero before using monotonicity. A product width below 0.0005 still straddles 2.4495. Squaring that boundary settles the rounding of the square root of six. |
| 9. Comparison | 32 | Use a power in any gap to prove the root equation directly in Section 9.4. Supply the lower cutoff of four in the Goldbach questions. State the distribution behind a rounding probability. Restrict the nontermination claim to the particular refinement procedure. |
| 10. Measurement | 33 | Distinguish an instrument allowed to decline from the ideal three-answer rule. A fixed stored bracket for the square root of two cannot implement every prescribed answer. Compare rational thresholds exactly. |
| 11. Geometry | 34 | Prove contraction of the polygon gap and let computational error shrink too. Give a crossing pair of diagonals in the pentagon proof. Correct the volume enclosure for the cylindrical can. |
| 12. Growth | 36 | Justify the exponential expansion for rational arguments of either sign. Separate defining the logarithm from deciding a rational boundary. Carry the exponential series far enough to settle seven-place rounding. |
| 13. Sums | 37 | Round both ends of series enclosures outward. Supply the rearrangement identity and a contraction bound for the nested radical. Count reflected light separately from the direct view. |
| 14. Limits and functions | 37 | Supply the reverse cut translation, strict tolerance choices and a correct quotient bound. Show how the endpoint set affects jumps. Test separate brackets against a diagonal segment, then use strips and signed crossings to find area. |
| 15. Polynomials | 35 | Address zero in the root-bound proof. Certify both quartic roots by tighter sign tests. Keep the cubic quotient and remainder exact. Work a Sturm chain including the signs of its remainders. |

## Appendices

Appendix A now specifies the nonzero derivative and simple-root hypotheses for the local Newton estimate. Appendix B distinguishes the residual of a single exact synthetic division from the residual after approximating several factors. A new independent midpoint calculation encloses the integral of the reciprocal cubic on [3,4] strictly between 0.035113079 and 0.035113090. Both endpoints round to 0.0351131.

## Checks and remaining limits

The two compiled volumes contain the same 520 problem numbers. The manual has 520 solution headings and nine full proof boxes. All 48 tagged calculator examples were replayed. The numerical parser checked 655 statements. Separate exact checks cover 23 table rows and selected examples, including all 4,096 heights in the midpoint calculation. The [build and check instructions](README.md) describe how to repeat the checks.

The numerical parser only covers the notation it recognizes. Word problems require judgments about models, precision and the information available to the solver. The book uses several external results, including irrationality of π, transcendence of e and Sturm’s theorem. The exercises and arguments were reviewed by reading them. They have no book-wide Lean formalization. A useful next test is an independent reader solving Chapters 7, 9 and 14 without the manual, especially the questions where an exact endpoint changes the answer.
