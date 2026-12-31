# Solutions and investigations

[Back to the experiments](lessons.md)

Each linked file contains the definitions added at that stage. Load the stages in order. The lines marked `##?` are runnable checks with their expected results.

## 01 · Measuring Is Trapping

[Stage 01](stages/01.rix)

The lower area stays at 2.64. Trimming the shorter side saves 2.5 × 0.05 = 0.125 square metres at the top. Trimming the longer one saves 1.2 × 0.05 = 0.06. Either saves 0.1 metre of fence uncertainty.

## 02 · Fractions and the Gaps Between Them

[Stage 02](stages/02.rix)

For p/q inside, both 7p−5q and 3q−4p are positive integers. Weight them by 4 and 7 and add. The result is q, so q ≥ 11. The mediant makes both differences one.

## 03 · The Diagonal of a Square

[Stage 03](stages/03.rix)

Only the last. The clipped upper ends are 0, 1 and 2. Their squares are 0, 1 and 4. Squaring the uncut first interval would accept a negative length.

## 04 · Direct Testing and Bisection

[Stage 04](stages/04.rix)

Eleven give 1/1024. A grid boundary can still cut the result. Test 1414² ≤ 2·1000² < 1415² separately to obtain the thousandths cell.

## 05 · Mediants and the Stern–Brocot Tree

[Stage 05](stages/05.rix)

Yes. After nine mediants the ends are 24/17 and 17/12. Average 3/2 and 4/3 to get 17/12, whose partner is 24/17. The tree also explains why the cross gap is one.

## 06 · Newton's Method for Roots

[Stage 06](stages/06.rix)

Writing y = (x+q/x)/2 gives y²−q = (x²−q)²/(4x²). A negative residual becomes nonnegative. The factor 1/(4x²) explains why a tiny starting guess can still be expensive.

## 07 · The Oracle

[Stage 07](stages/07.rix)

It accepts [0,1] and rejects both [0,1/2] and [1/2,1]. Splitting supplies a finite witness. Passing a finite battery cannot establish all five rules. A refiner that reports open has made no yes/no claim.

## 08 · Arithmetic with Oracles

[Stage 08](stages/08.rix)

Every positive strict bracket l < √2 < u gives l² < 2 < u². The product box straddles the left edge forever. The identity (√2)² = 2 certifies membership immediately. A zero multiplier still requires defined inputs.

## 09 · Comparing Numbers

[Stage 09](stages/09.rix)

Both 1 and 2 remain possible floors. A tolerance comparison can succeed while a floor request stays open. A rounding test has the same difficulty at half units.

## 10 · Measurement, Coarseness and Idealization

[Stage 10](stages/10.rix)

Only the mean is trapped. One sheet could be 0.2 mm and the other 99 each 0.1 mm. The total would be 10.1 mm. A statement about every sheet requires another assumption.

## 11 · Numbers from Geometry

[Stage 11](stages/11.rix)

The harmonic mean 2ab/(a+b) increases with a and b. Pushing a down can push the result below the true next outer perimeter. Carry both ends of both inputs. Denominators grow quickly, so round outward between steps for a long run.

## 12 · Numbers from Growth

[Stage 12](stages/12.rix)

The first missing term is 1/120. Each later ratio is at most 1/6, so the omitted sum is at most 1/100. This saves 1/2400. Chapter 18 gives the same lower polynomial a different upper edge.

## 13 · Numbers from Sums and Sequences

[Stage 13](stages/13.rix)

Its width is 1/n−1/(n+1) = 1/(n(n+1)). The harmonic series has small terms too, yet each block from 2ᵏ+1 through 2ᵏ⁺¹ contributes at least 1/2. A term bound alone supplies no tail bound.

## 14 · Other Definitions, and Limits, Seen as Oracles

[Stage 14](stages/14.rix)

The unchanged [0,1] leaves every point possible. Widths tending to zero force uniqueness. For |x−2| < δ we have |x+2| < 5, hence |x²−4| < 5δ ≤ ε. The formula supplies a rate for this second problem.

## 15 · Calculus Proofs with Intervals

[Stage 15](stages/15.rix)

Upper minus lower sums equal the common strip width times the sum of successive rises. The rises telescope to 1−0, leaving 1/n. For four pieces the enclosure is [7/32,15/32]. A maximum needs no strip-width factor.

## 16 · Slopes and Derivatives

[Stage 16](stages/16.rix)

Both inner values are 1. The outer slope there is 2 by the extended formula. The inner slope is −1+1 = 0. Their product is zero, exactly the observed change per unit, with no division by a vanishing inner increment.

## 17 · From Rulers and Compasses to Distances

[Stage 17](stages/17.rix)

For x,y in [3/2,2], the output difference is |x−y|/(xy) ≤ 4|x−y|/9. Images lie in [3/2,5/3]. Near zero the multiplier can be arbitrarily large. Summing the geometric tail gives radius 32/1215 after three steps.

## 18 · Differential Equations with Intervals

[Stage 18](stages/18.rix)

An initial difference d becomes at most td, then t²d/2. Two applications contract. The invariant starting gap 2t becomes 2tⁿ⁺¹/(n+1)! after n integrations. At time one, ten rounds leave 1/19958400. In the second problem every curve max(0,t−a)² for a ≥ 0 solves the same initial problem. A containing box alone cannot select one.

## 19 · Real Roots of Polynomials

[Stage 19](stages/19.rix)

The coefficients give u³+6u²+10u−1 at x = 2+u. The nonconstant terms strictly increase for u ≥ 0. At zero the value is negative and at one positive, so there is precisely one positive u. Repeated roots also make the derivative vanish.

## A · Calculus Behind the Methods

[Stage A](stages/A.rix)

No. On [0,1] take f(x)=x+1/10, x=1 and the valid but loose derivative range [1,2]. The correction leaves [0,9/20] after intersection, yet f stays positive. Every root must survive the cut. Existence needs its own argument.

## B · Partial Fractions with Approximate Factors

[Stage B](stages/B.rix)

Every rounded height lies below its target by less than 10⁻¹⁰. Averaging preserves this one-sided bound. The quadrature error acts both ways. For 4096 strips the result lies between 0.035113079 and 0.035113090. Both round to 0.0351131.

## C · Fractions in Pictures

[Stage C](stages/C.rix)

Three quarters cover nine twelfths and two thirds cover eight. One complete group fits with a twelfth left over. That remainder is an eighth of the group, giving 9/8.

## D · Projects: Intervals over the Long Haul

[Stage D](stages/D.rix)

All three require a statement of what information has survived. Exact starting data can cancel an unstable mode, a measurement can retain a nonzero width, and a query can remain undecided at every finite budget. Each calls for a different response. See the eight project resolutions below.

[Project resolutions](project-solutions.md)
