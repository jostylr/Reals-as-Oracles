# Taking the Measure • The calculator companion

[Start here](README.md) · [Function workshop](graphs.md) · [Solutions](solutions.md)

## 01 · Measuring Is Trapping

A gardener needs fence and seed. Measure two sides in metres, then predict which answer will have more uncertainty if you improve just the longer measurement.

### RiX

```rix
a:=2.4:2.5;
b:=1.1:1.2;
[2*(a+b),a*b,a.Width()]
```

Change one upper end to make an exact reading. A colon joins two possible extremes. The whole stretch counts.

### RatCalc JavaScript

```js
[R`2*(2.4:2.5 + 1.1:1.2)`, R`2.4:2.5 * 1.1:1.2`, R`2.4:2.5`.midpoint()]
```

The R tag reads the characters between backticks as exact arithmetic. For a width subtract the low end from the high end with `a.high.subtract(a.low)`.

### Build in plain RiX

Start with `Center(i) -> ...;`. Ask what `i.Low()` and `i.High()` contribute. Order two ends with `.Min` and `.Max`. Give Reading a centre and a nonnegative radius. Return both garden answers in a list.

### Investigate

You can trim 0.05 from one upper reading. Which choice saves more uncertainty in the area?

## 02 · Fractions and the Gaps Between Them

What makes 8/11 a particularly economical way to get between 5/7 and 3/4?

### RiX

```rix
.Plugin.Load("fraction");
.frac(5,7).Mediant(.frac(3,4))
```

Keep numerators and denominators visible. Compare with the ordinary average and with the repeating input `0.#142857`.

### RatCalc JavaScript

```js
new Fraction(5,7).mediant(new Fraction(3,4))
```

Try writing the left input as 10/14. Check whether your representation preserves those two counts before predicting a mediant.

### Build in plain RiX

Represent a written fraction by `[p,q]` with positive q. Index from 1. Compute a signed cross gap before dividing. Build the mediant by adding counts. For a repeating block store its digit count too.

### Investigate

Why can no fraction strictly inside this gap have denominator 10?

## 03 · The Diagonal of a Square

Can a ruler settle a question about the diagonal without ever displaying its length?

### RiX

```rix
i:=1.41:1.42;
[i.Low()^2<=2,2<=i.High()^2]
```

Try a bracket entirely to the left of zero. Squaring reverses order there. Decide which half-line the diagonal belongs to before testing.

### RatCalc JavaScript

```js
[R`1.41:1.42`.pow(2).containsValue(R`2`), A.sqrt(2)]
```

Contrast the exact yes/no test on positive inputs with the narrow enclosure from the analytic library.

### Build in plain RiX

Make `RootInside(q,n,i)` test a positive radicand and a positive integer degree. Clip each endpoint with `.Max(0,x)`. Combine inequalities with `&&`. Reuse it for a square of arbitrary positive side.

### Investigate

Which of [−2,−1], [−2,1] and [−2,2] contains the positive diagonal of a unit square?

## 04 · Direct Testing and Bisection

Cut the interval once. Which fact lets you throw half away?

### RiX

```rix
i:=1:2;
m:=(i.Low()+i.High())/2;
[m,m^2-2,m^2<2 ?: m:2 ?_ 1:m]
```

Retest the retained piece. If the difference vanishes keep a point. Try a cube root below one.

### RatCalc JavaScript

```js
(i=>[i.midpoint(),i.midpoint().pow(2).subtract(2)])(R`1:2`)
```

Replace 1:2 by 1:1.5 for the next step. The sign tells you which endpoint moves.

### Build in plain RiX

Use `box := ...` to introduce a name and `@box ~= ...` to replace the enclosing block’s value in a loop. Start at zero with upper end max(1,q). For DecimalCell search integer grid indices using `//` for floor division.

### Investigate

Starting at [0,2], how many halvings guarantee a width less than 1/1000? Does that settle the third decimal?

## 05 · Mediants and the Stern–Brocot Tree

Visit a fraction by turns of a tree, then by the runs of a continued fraction.

### RiX

```rix
.Plugin.Load("stern-brocot");
.Plugin.Load("continued-fraction");
[.sternBrocot.Path(.frac(3,5))[:directions],.cf.Finite([3,7,16]).Convergents()]
```

Trace each turn between 0/1 and 1/0. Compare the last convergent with the familiar approximation to π.

### RatCalc JavaScript

```js
[new Fraction(3,5).sternBrocotPath(),R`355/113`.toContinuedFraction()]
```

Change 355/113 to 22/7. Look for a shared beginning.

### Build in plain RiX

Reuse BetweenPair. Keep `[1,0]` as a marker. Compare `u^n` with `q*v^n` before turning the pair into a value. Fold a finite list back from `a[a.Len()]`.

### Investigate

Can the tree and Newton arrive at the very same bracket for √2?

## 06 · Newton's Method for Roots

Why is it safe to use a spectacularly bad positive guess?

### RiX

```rix
.Plugin.Load("oracle");
.oracle.Refine(.oracle.NthRoot(2,2),{= width=1/100,maxCalls=12 })[:interval]
```

Compare the returned endpoints with the two numbers obtained from a hand step. A work limit and a width request play different roles. Inspect the full record too.

### RatCalc JavaScript

```js
(x=>[x,R`2`.divide(x)])(R`(3/2+2/(3/2))/2`)
```

Replace the expression inside the tag by a poor guess. Watch which end is the partner.

### Build in plain RiX

Write Partner first. For degree n, weight the guess n−1 times and the partner once. Have NewtonBox return `Band(guess,other)` even at zero steps.

### Investigate

What happens to the residual after a square-root step?

## 07 · The Oracle

Ask a question whose answer is decidable from integer arithmetic. Then give a refiner the same job.

### RiX

```rix
.Plugin.Load("oracle");
.oracle.Ask(.oracle.NthRoot(2,2),1.41:1.42,1/10000)[:status]
```

Try an endpoint that is itself a rational root. Read the status before treating an enclosure as an answer.

### RatCalc JavaScript

```js
(i=>i.low.compareTo(0)>=0 && i.pow(2).containsValue(R`2`))(R`1.41:1.42`)
```

This short test assumes nonnegative endpoints. Extend it to signed inputs using Chapter 3. This is a function you supply in RatCalc.

### Build in plain RiX

Return a callable with `(i) -> ...`. A closure sees its maker’s q as `@q`. Pass it to TestBrackets and bind `QueryItem = ask` before calling it. Separately classify a box by disjointness, containment or overlap.

### Investigate

Can you expose an oracle which always says yes on intervals of width at least one and no on smaller ones?

## 08 · Arithmetic with Oracles

Multiply √2 by itself. What does the expression remember about its two inputs?

### RiX

```rix
.Plugin.Load("oracle");
a:=.oracle.NthRoot(2,2);
.oracle.Refine(.oracle.Multiply(a,a),{= width=1/100,maxCalls=20 })[:interval]
```

Compare the answer with the exact product 2. Also try subtracting a bracket from itself.

### RatCalc JavaScript

```js
(i=>[i.multiply(i),i.subtract(i)])(R`1.41:1.42`)
```

An interval operation permits the two arguments to vary independently. A shared variable is extra mathematical information.

### Build in plain RiX

Build TimesBox from ScaleBox and Cover. When a divisor meets zero, return `:domain` before evaluating a reciprocal. Parenthesize a compound condition before `?: ... ?_ ...`. Use RootBox twice to enclose a product.

### Investigate

Why can repeated refinement fail to tell us that the product belongs to [2,3]?

## 09 · Comparing Numbers

Which answers survive a slightly coarser measurement?

### RiX

```rix
.Plugin.Load("oracle");
a:=.oracle.NthRoot(2,2);
.oracle.CompareWithin(.oracle.Rational(1/3),a,1/100,{= maxCalls=40 })[:status]
```

Replace the first input with a. Ask what a tolerance result says about equality.

### RatCalc JavaScript

```js
((i,j)=>[i.high.compareTo(j.low),j.high.subtract(i.low)])(R`1.41:1.42`,R`1.415:1.425`)
```

For these ordered endpoints the second number is the span of their hull. For arbitrary order take the outermost endpoints first.

### Build in plain RiX

Give strict separation priority in CompareBands. Use `Span(Cover(i,j))` when they overlap. Let WholePart return `:open` when the endpoint floors differ.

### Investigate

If [1.999,2.001] is within 0.01 of 2, what is its whole part?

## 10 · Measurement, Coarseness and Idealization

Is a stack of sheets a better instrument than your ruler?

### RiX

```rix
.Plugin.Load("oracle");
.oracle.Refine(.oracle.Coarse(0.4:0.6,1/10),{= width=1/100,maxCalls=0 })[:status]
```

Read the resolution floor. Try a looser request. More calls cannot justify a measurement finer than the data allow.

### RatCalc JavaScript

```js
[R`9:11 / 100`,R`36000*100*(1/10-838860/8388608)`]
```

The first result is the mean thickness. The second accumulates the loss from chopping tenths of a second to 23 binary places.

### Build in plain RiX

Use `{= status=..., bounds=i }` to return a record and `[:status]` to read it. Distinguish a fixed observation from an improving refiner. Use integer division for a chopped tick.

### Investigate

If 100 sheets occupy 9 to 11 mm, must every sheet lie between 0.09 and 0.11 mm?

## 11 · Numbers from Geometry

Draw a regular hexagon inside a unit circle. What do half its perimeter and half the outside perimeter tell you?

### RiX

```rix
.Plugin.Load("numerics");
.numerics.Refine(.numerics.Pi(),{= absoluteWidth=1/1000 })[:interval]
```

This requests a numerical enclosure. We can check its scale by an independent polygon construction. Start with 3 and √12.

### RatCalc JavaScript

```js
[A.sqrt(12),A.pi,A.pi.multiply(R`2:2.1`.pow(2)),A.sqrt(5).add(1).divide(2)]
```

Change only the radius uncertainty. Also recognize the golden ratio and sketch the right triangle giving √5.

### Build in plain RiX

Keep two brackets in a list. Double the side count via the harmonic mean of the old half-perimeters, then the geometric mean of the old inner and new outer ones. Use RootBox on both ends of the radicand. Try `PiBox(2,20)` before using larger budgets.

### Investigate

Why can keeping just a low estimate of the inner polygon and a high estimate of the outer polygon spoil the next upper bound?

## 12 · Numbers from Growth

How much could be hiding past the last term of a sum for e?

### RiX

```rix
.Plugin.Load("numerics");
.numerics.Refine(.numerics.Exp(1),{= absoluteWidth=1/10000 })[:interval]
```

Compare against four compoundings and the first five terms including the constant. Use the entire returned interval.

### RatCalc JavaScript

```js
[A.e,A.exp(1),A.log(2),A.exp(-1)]
```

Read log(2) as a doubling time at unit rate. Multiply a time by a rate inside exp to change the population model.

### Build in plain RiX

In `FactLab(n)` choose a base case before recursing. Add one term per call to ExpSum. Majorize the omitted terms by a geometric series whose ratio is x/(n+2). Reject ratios at least one. Obtain decay by reciprocation.

### Investigate

After degree four at x = 1, which is tighter, the chapter’s 1/96 allowance or this ratio bound?

## 13 · Numbers from Sums and Sequences

When can you put a price on everything you have left out?

### RiX

```rix
.Plugin.Load("analysis");
.analysis.GeometricScalarSeries(1,1/2).Sum()
```

Replace 1/2 by a negative ratio of magnitude below one. Compare consecutive partial sums. What fails at ratio one?

### RatCalc JavaScript

```js
[R`(1-(1/2)^8)/(1-1/2)`,R`1+1/4+1/9+(1/4:1/3)`,R`1.~1~1~1~1`]
```

Read the second expression as a partial sum plus an integral tail bracket. The last is a finite continued fraction for the golden ratio.

### Build in plain RiX

Pass a term like `j->1/j^2` to Partial. Bind it to a callable name before the loop. Use consecutive sums in Alternating only after proving alternation and decrease to zero. Iterate `1+1/x` separately.

### Investigate

How fast does the Basel bracket shrink? What goes wrong if the terms merely get small?

## 14 · Other Definitions, and Limits, Seen as Oracles

How would you turn a promise about the future of a sequence into an answer today?

### RiX

```rix
.Plugin.Load("cauchy");
.numerics.Refine(.cauchy.Geometric(1,1/2),{= absoluteWidth=1/100,maxWork=20 })[:interval]
```

Change maxWork and inspect the whole result. Identify the sequence by its terms before predicting its limit.

### RatCalc JavaScript

```js
((term,after,k)=>[term(after(k)).subtract(R`1`.divide(k)),term(after(k)).add(R`1`.divide(k))])(n=>R`1`.divide(n),k=>k,10)
```

The supplied rate says that every term from index k onward lies within 1/k of the selected term. Try k = 100.

### Build in plain RiX

Build CauchyBox from two functions and Reading. Translate digits into PrefixBox, classify a rational relative to it with CutSide and intersect successive answers with Tighten. Return `:inconsistent` for disjoint claims.

### Investigate

Does a sequence of nested intervals determine just one number? What makes δ = min(1,ε/5) useful near 2?

## 15 · Calculus Proofs with Intervals

Where does x−x³ crest on [0,1]? Look at a graph first, then ask for a bound valid between samples.

### RiX

```rix
.plot.Function(x->x-x^3,[0,1],{= samples=41 })
```

Change the sample count and guess the height. Replace the graph by `i:=0.5:0.75; i-i^3` to see the cost of using x twice.

### RatCalc JavaScript

```js
[A.range(x=>x.subtract(x.pow(3)),R`0:1`),A.integral(x=>x.pow(2),0,1)]
```

The first brackets a range. The second traps an area. Change the integrand and predict whether the two requests could ever have the same meaning.

### Build in plain RiX

Define Pieces once. Use `.Map` with a valid interval extension on each piece. For area, reduce from `0:0` after weighting by widths. For the maximum take separate maxima of lower and upper ends. For a zero, require continuity and opposite endpoint signs.

### Investigate

Why do four strips give an area width of 1/4 for x²? What survives for n strips?

## 16 · Slopes and Derivatives

What should a two-point slope do when the two points meet?

### RiX

```rix
.Plugin.Load("calculus");
x:=.calculus.Variable(:x);
.calculus.Evaluate(.calculus.Differentiate(x^3-2*x,:x),{= x=2 })
```

The formal derivative gives a target. Factor the change of cubes and evaluate the resulting slope at equal inputs. Then account for the linear term.

### RatCalc JavaScript

```js
[A.model(x=>x.pow(3).subtract(x.multiply(2)),R`1:2`).derivative().at(2),A.atan(1).multiply(4)]
```

The first calculation differentiates a model. The second predicts the result of accumulating 4/(1+x²) on the unit interval.

### Build in plain RiX

Use `(x,y)->...` for a two-input function. Split a product difference by adding and subtracting a mixed product. Pass the two inner values to the outer slope in ChainSlope. Reuse AreaBox for QuarterPi.

### Investigate

If the inner function is x², what happens to the slope of its square between −1 and 1? Can the chain rule still work?

## 17 · From Rulers and Compasses to Distances

Which questions about distance can a compass answer before we have a number for distance?

### RiX

```rix
.Plugin.Load("geometry");
.geometry.Midpoint(.geometry.Point(0,0),.geometry.Point(1,1))[:coordinates]
```

Move the second point to (3,4). Compare the cost of a straight path, a grid walk and a king’s walk.

### RatCalc JavaScript

```js
[A.sqrt(3*3+4*4),R`3+4`,R`4`,R`(1/6)/(1-4/9)*(4/9)^3`]
```

The last number bounds the distance still to travel when repeatedly applying 1+1/x from 3/2. Use [3/2,2] as the working space.

### Build in plain RiX

Write Reach by comparing squared distances with `r^2` for nonnegative r. For DistanceBox widen the centre distance by both location radii and clip at zero. FixedBox needs a self-map, a complete domain and a proven contraction factor c below one.

### Investigate

Why is 4/9 a legitimate factor here? What would be wrong with starting this argument on all positive numbers?

## 18 · Differential Equations with Intervals

A curve starts at one and grows as fast as its height. Can the computer rediscover e without an exponential button?

### RiX

```rix
.Plugin.Load("ode");
y:=.calculus.Variable(:y);
sol:=.ode.IVP(y,0,1,0:1).ValidatedPicard({= steps=4 });
[sol[:status],sol[:finalState][1]]
```

Inspect the status and the endpoint. Four time steps and four integrations of a whole tube do different work. Compare the width with the chapter’s four-round result.

### RatCalc JavaScript

```js
analytic.ode.step({f:"y",y0:1,step:"1/4"}).model.at("1/4")
```

This evaluates one local model at a quarter. Compare with `A.exp(0.25)` at the same time. Check the model’s domain and error assumptions before extending it.

### Build in plain RiX

Represent a polynomial by coefficients starting at the constant. In PicardEdge prepend 1 and divide entry `a[j]` by j as you shift it. Iterate on both `[1]` and `[1,2]`. Evaluate the edges at t. Separately test whether a proposed step fits strictly inside a box.

### Investigate

Why does iteration work on the whole unit interval when the one-step Lipschitz estimate is 1? What fails for y′ = 2√y starting at zero?

## 19 · Real Roots of Polynomials

A polynomial changes sign between 2 and 3. How many roots did we catch?

### RiX

```rix
.Plugin.Load("algebraic-real");
.ar.RootCount([-5,-2,0,1],2:3)
```

The constant comes first in this plugin. Try coefficients [1,−2,1] across [0,2] to investigate a root that touches the axis.

### RatCalc JavaScript

```js
algebraic.realRoots([-5,-2,0,1])
```

Inspect multiplicities. Substitute the displayed decimal in the polynomial and compare its residual with that of a narrower bracket.

### Build in plain RiX

For hand division put the leading coefficient first. Start Horner with `.Reduce((s,c)->s*@x+c,0)`. Save intermediate carries for Synthetic. Divide the quotient again to recenter. Count changes of sign while skipping zeros. Bound roots using the largest ratio to the leading coefficient.

### Investigate

Recenter x³−2x−5 at 2. Why does this tell us there is only one root to the right?

## A · Calculus Behind the Methods

A tangent predicts a zero. How can we turn the prediction into a guarantee?

### RiX

```rix
.Plugin.Load("calculus");
x:=.calculus.Variable(:x);
d:=.calculus.Differentiate(x^2-2,:x);
.calculus.Evaluate(d,{= x=1:2 })
```

Compare the derivative range with the slope at 2. Divide the residual by the full range to trap the correction.

### RatCalc JavaScript

```js
[R`2-2/4`,R`2-2/(2:4)`]
```

The first value is a new guess. Intersect the second with the starting piece. Try a derivative range that meets zero and decide when to split instead.

### Build in plain RiX

Have TangentStep accept the value and a single slope. For IntervalNewton check the point lies in the piece, exclude zero from the slope range and call Tighten. Use `:domain` when division is unsafe.

### Investigate

Does a nonempty intersection certify that a root exists?

## B · Partial Fractions with Approximate Factors

A calculator supplies a rounded root for a partial fraction. How much of an integral can we trust?

### RiX

```rix
r:=2.094551;
a:=1/(3*r^2-2);
[a,-a,-2*a*r,r^3-2*r-5]
```

The first three entries are candidate coefficients. The last is the constant discarded in synthetic division. Check it before treating a factorization as exact.

### RatCalc JavaScript

```js
A.integral(x=>x.pow(3).subtract(x.multiply(2)).subtract(5).pow(-1),3,4)
```

Use the analytic result as an independent comparison. Move the left limit toward the pole and reconsider the lower bound on the denominator.

### Build in plain RiX

Obtain the remainder by Horner. Bound the reciprocal error using both denominator minima. In MidCertificate use scaled integer midpoints, `//` for downward rounding, one unit in the last place for the mean and 1/(12n²) for quadrature.

### Investigate

Why add the rounding unit only on the upper side? Does it get multiplied by 4096?

## C · Fractions in Pictures

What does changing the denominator do to a picture?

### RiX

```rix
.plot.Interval([[1,0:1/3],[2,0:1/4],[3,0:7/12]])
```

Read the three vertical bars on one scale. How many twelfths does each cover? Move an endpoint to show a different unit.

### RatCalc JavaScript

```js
[Array.from({length:12},(_,j)=>j<4?1:0),R`1/3+1/4`,R`(2/3)*(3/4)`,R`(3/4)/(2/3)`]
```

Replace 4 by 3 and compare the two rows. For multiplication picture a rectangle with 3 rows and 4 columns.

### Build in plain RiX

Make Bars return one mark per cell. Use `.Push` to append, retaining the returned list. SameUnit should retain both counts and the shared total. GridCount stores shaded cells and all cells. In Fits compare two counts of the same unit.

### Investigate

How can a quotient exceed one when both inputs are less than one?

## D · Projects: Intervals over the Long Haul

Keep a laboratory notebook for the eight projects. Record the initial uncertainty, the cost of each step and the first claim you can no longer defend.

### RiX

```rix
a:=2;
b:=-4;
[111-1130/b+3000/(a*b),4*(0.4:0.6)*(1-(0.4:0.6))]
```

Check the recurrence with exact values. Then inspect the logistic result. Can any true output exceed one on this input?

### RatCalc JavaScript

```js
[111-1130/(-4)+3000/(2*(-4)),Math.fround(15+2**(-21)),R`4*(0.4:0.6)*(1-(0.4:0.6))`]
```

Use ordinary numbers deliberately for floating-point experiments. Run an exact control beside each one. The project worksheets below give both starting points.

### Build in plain RiX

Build one step first, then a budgeted driver. Round outward with floor and negated floor. Carry related inputs together, including a rate and its payment. Record unresolved queries separately from failures.

### Investigate

What do the recurrence, a rounded instrument, and a yes/no query have in common? Work through the eight experiments before answering.

[Continue with the eight projects](projects.md)
