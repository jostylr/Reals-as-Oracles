# Eight longer investigations · resolutions

## D1 · A recurrence that lies

Write xₙ = uₙ₊₁/uₙ. The linear recurrence has modes 5, 6 and 100. The exact start gives uₙ = 4·5ⁿ−3·6ⁿ, so the ratios tend to 6. Roundoff can introduce the faster mode, sending the floating run toward 100.

## D2 · Chaos and the cost of knowing

It gives [0.64,1.44]. Both endpoint values are 0.96 and the critical value is 1. The actual image is [0.96,1]. Rounding this image outward preserves containment. Iterating exact fractions can roughly double the number of digits per step.

## D3 · A sum that stops growing

Near 15 the spacing is 2⁻²⁰. At n = 2²¹ the term is half a spacing. The stored sum has an even last bit, so the tie rounds back to it. Starting with small terms reduces the early loss.

## D4 · Clock drift

No. The chopped model loses 1/10485760 second per tick, hence 5625/16384 second in 100 hours. Dividing the integer tick count by ten exactly has zero arithmetic drift. A display rounding occurs once.

## D5 · A mortgage under uncertainty

The payment is balance divided by the present value of the remaining unit payments. Each reset restores that identity. After h months the balance is p(1+r)ʰ−payment·((1+r)ʰ−1)/r for r ≠ 0. The last block cancels exactly. At 6% the regular payment rounds to 1798.65. Independent rate and payment intervals lose the cancellation.

## D6 · Measuring gravity

Their effects are comparable. The length has roughly 1% relative half-width, the period 0.5% with twice the first-order influence. The exact extremes use the shortest length with the longest period and conversely. Model error from a large swing is outside these bounds.

## D7 · Certifying digits of π

Use 15 and 5 for 20 places, then 37 and 11 for 50. The width bound is 16/(5²ⁿ⁺¹(2n+1)) + 4/(239²ᵐ⁺¹(2m+1)). The scaled floors must agree as well. A tiny width alone can straddle a decimal boundary.

## D8 · Your own oracle library

A disagreement on a tested rule can refute it. An untested interval can still hide a violation. Independent strict brackets for √2 multiply to brackets straddling 2 indefinitely. Use the power identity when available or report open.

