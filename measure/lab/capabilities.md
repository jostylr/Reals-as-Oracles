# What each calculator can do

These observations concern the local engines used by the two web applications. The installed Playground catalog and the loaded Shelf determine the available plugins. The experiments use the real calculators, including the exact JavaScript R tag. A formula written by a student is a distinct capability from a named plugin operation.

| Book | RiX route | JavaScript RatCalc route | Construction or limitation |
|---|---|---|---|
| 1 | Interval arithmetic, Width | Core intervals, midpoint, endpoint subtraction | Keep units and measurement assumptions with the data. |
| 2 | fraction, Mediant | Fraction.mediant | Keep unreduced written counts in pairs. |
| 3 | Rational powers and inequalities | containsValue, A.sqrt | Clip negatives for the positive-root test. |
| 4 | Exact scalar operations, loops | midpoint, pow, subtract | Maintain the bracket and stopping rule yourself. |
| 5 | stern-brocot, continued-fraction | sternBrocotPath, toContinuedFraction | Never evaluate the right sentinel as a fraction. |
| 6 | oracle.NthRoot and Refine | Exact partner arithmetic, A.sqrt | The lesson implements the specific Newton history. |
| 7 | oracle.Ask, exact root predicate | Predicate using Core | A budgeted answer has a third possibility. |
| 8 | oracle.Multiply and interval arithmetic | multiply, subtract | Preserve shared-input identities explicitly. |
| 9 | oracle.CompareWithin | compareTo on rational endpoints | A tolerance cannot decide equality. |
| 10 | oracle.Coarse and resolutionFloor | Store observed ends and a policy | More digits cannot remove observation uncertainty. |
| 11 | numerics.Pi | A.pi and A.sqrt | Polygon doubling supplies an independent derivation. |
| 12 | numerics.Exp | A.exp, A.log, A.e | Show the tail estimate alongside the series. |
| 13 | analysis.GeometricScalarSeries | R tag and exact finite sums | A proof of the tail remains an input. |
| 14 | cauchy.Geometric and numerics.Refine | Functions for terms and rates | A sequence alone need not give a usable rate. |
| 15 | plot.Function, interval rules | A.range, A.integral, graphics.graph | A sampled crest cannot certify an extremum. |
| 16 | calculus.Differentiate and Evaluate | A.model, derivative, A.atan | Supply the algebraic slope on the diagonal. |
| 17 | geometry.Point and Midpoint | Coordinates, A.sqrt, exact arithmetic | Supply the metric, complete domain and contraction argument. |
| 18 | ode.ValidatedPicard, plot.VectorField | analytic.ode.step, graphics.slopeField | A local model and a validated time march have different contracts. |
| 19 | algebraic-real, ar.RootCount | algebraic.realRoots | Both plugin examples use constant-first order. The synthetic division stage uses leading-first order. |
| A | calculus with interval input | R tag with interval divisor | A derivative range meeting zero needs a split or another argument. |
| B | Horner, scaled integer sums | A.integral | A small residual needs a lower bound away from the pole. |
| C | plot.Interval | Array.from and Core | Choose the same whole for all pictures. |
| D | float.Binary32, numerics.Atan, oracle, plot | Math.fround, chaos, finance, A.atan, Core | Record the precision policy and stop on unsafe divisions. |

## Findings for the codebase

- **Graph display.** The RiX Playground returns an SVG for a plot. The JavaScript Shelf can construct graphs and slope fields, and `graphics.sceneSVG` returns a string. The shared RatCalc session formats it as text. The companion displays that string as an image in an isolated output. A first-class scene result in the stock calculator would remove this extra step. Prefer a scene for multiple curves and fields. A bare field is a set of segments, not a sized SVG frame.
- **Poles.** Sampling `.plot.Function(x->1/x,[-2,2],{= samples=41 })` hits zero and raises a division error in the tested profile. Splitting the domain works. A plot mode showing a gap and identifying the unresolved cell would help. Skipping zero by choosing an even sample count could draw a false crossing.
- **Oracle parity.** The calculator exposes Core refinements and the Shelf. I found no parallel top-level JS calculator namespace for RiX’s Ask, CompareWithin and coarse resolution-floor records. The examples assemble predicates from intervals. This observation is limited to the calculator bindings. A shared set of cases for boundaries, exhausted budgets and domain errors would make future comparisons easier.
- **Parsing.** In the JavaScript R tag, `` R`1+1/4+1/9+1/4:1/3` `` gave [1/3,29/18]. Parenthesizing the last interval gives the intended [29/18,61/36]. In RiX, parenthesize a compound condition before the ternary operator. Otherwise a false left operand of `&&` can skip both branches. These are reasons to test values as well as checking that code runs.
- **Claims a calculator cannot make from the inputs alone.** No finite sample test certifies the five oracle axioms in general. No refinement budget decides every exact endpoint question. A plot cannot establish continuity. A containing ODE box does not prove uniqueness. The waiting-time solutions in Stage 18 illustrate the last point.

## Reproduction notes

The checked workspace used Bun 1.4.4, RiX `d344967`, RiX web `4784529`, Core `23ced40`, RatCalc `7f3d62b`, webcalc `ebccf62` and the Shelf aggregator `1efccc1`. These identify local checkouts, not production deployment versions. The RiX web checkout also had local package and Bun configuration changes. The lab reads the workspace and writes only to its own build directory. It changes no calculator source.

The book replays test exact numeric equality. Stage checks test specific answers and edge cases. The additional demonstrations are execution and output checks, including SVG generation. They do not certify all possible inputs, every claim in the text or every plugin.
