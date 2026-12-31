# Taking the Measure · The calculator companion

Can you decide whether a diagonal is between 1.41 and 1.42 before you know how to calculate a square root? Start with a question like that in each chapter. Try it with two calculators, build the part you understand, then look at one possible implementation.

1. [Chapters 1–19 and Appendices A–D](lessons.md) follow the book in order. Each begins with [RiX Playground](https://rix.ratmath.com/) and [RatCalc JavaScript](https://calc.ratmath.com/calc.html). Each ends with a construction and an investigation.
2. [All the worked calculator entries](worked.md) put the two inputs alongside the printed answers.
3. [Function workshop](graphs.md) covers evaluating a rule, finding a crest, handling a pole, integrating a tube and drawing a slope field. [Eight longer investigations](projects.md) extend Appendix D.
4. [What each calculator supplies](capabilities.md) distinguishes built-in operations, plugin calls, constructions and open issues.
5. When ready, open the [solutions and canonical stages](solutions.md), [graph resolutions](graph-solutions.md) and [project resolutions](project-solutions.md).

This is a companion to the book and its mathematical solutions. It covers the worked calculator tables, selected constructions and experiments in every chapter, and starting points for all eight projects. The 674 exercise solutions, extended proofs, physical measurements and full research reports remain separate.

## Your first experiment

In RiX enter `(1.41:1.42)^2`. In RatCalc enter `` R`(1.41:1.42)^2` ``. Both answers enclose 2. Change 1.42 to 1.414. Which end of the answer decides the question? Try a negative interval before deciding just what this test proves.

The RiX examples assume the Playground profile. Run each block together in a fresh session. On the JavaScript page wait for the Shelf to load. A bare JavaScript `1/3` rounds immediately. Inside the R tag the calculator reads exact fractions and intervals. With a stored value use methods like `x.multiply(x)`. In a graph formula string, `^` means power. In ordinary JavaScript it means bitwise XOR.

## A little RiX

| Form | What to try |
|---|---|
| `x := 3/2; x ~= 5/3;` | Introduce a value, then replace it. Separate statements with a semicolon. |
| `F(x) -> x^2; F(3)` | Give a callable an uppercase name. The final expression supplies the result. |
| `[1,2,3].Map(x->x^2)` | Apply an unnamed rule to each item. Index the first item with `[1]`. |
| `{; t := 2; t^3 }` | A block can introduce local names. Inside a nested function or loop, `@t` refers to the surrounding binding. |
| `(x>0 && x<1) ?: :inside ?_ :outside` | Parenthesize a combined test before branching. A leading colon makes a symbol. True often displays as 1 and false as an underscore. |
| `{= width=1/10, maxCalls=8 }` | Make an options record. Read a field of a result with `result[:status]`. |
| `{@ j=1; j<=@n; {; @total += j; }; j+=1 }` | Repeat a block with a local counter, a continuation test and an update. Initialize total and n outside it. |
| `##? Center(1:2) => 3/2` | A comment that the test runner reads as a contract. The slash display can show an integer as 1/1. |

Use ordinary positive integral counts for pieces and degrees, nonnegative integral budgets, and rational endpoints unless a stage says otherwise. Use small inputs first. These are teaching functions with stated preconditions. A supplied rate, derivative bound, contraction factor, interval extension or domain must be justified mathematically. An open result invites more work. A domain failure asks you to reformulate the question.

## Build your own module

Keep your definitions together in a plain RiX file. Extend it after each lesson. You need only the core language, exact rationals, closed intervals and collections. There is no temporary dependency to remove. The files in [stages](stages) contain just the additions at each step. Load every preceding file in order, or assemble a complete snapshot.

The repository tools run from this directory. For the calculator engines use a prepared [RatMath workspace](https://github.com/ratmath/ratmath) with its submodules, Bun dependencies and RiX web plugin catalog. Set RAT to its absolute root. The assembly step itself needs only Bun.

```sh
export RAT=/path/to/ratmath
bun tools/assemble.mjs 06
cat build/measure.rix
(cd build && bun "$RAT/rix/bin/rix.js" --no-config --plugins=measure demo.rix)
```

The last command calls `.measure.Center(2:5)`. Replace the last line of the demo with `.measure.NewtonBox(2,2,3/2,1);`. Stage 06 includes everything through Newton. Omit the stage argument to build through Appendix D. Each build replaces the generated snapshot and plugin. Keep your own work outside the build directory.

In Playground, paste the plain snapshot followed by a call without the namespace. The CLI can load the generated plugin from `build/plugins`. To assemble your own version, work in a copy of the stages directory and keep each exported definition on a line starting with `Name(args) ->`. The generator uses that convention to build the namespace.

## Reproduce the checks and offline edition

```sh
bun tools/stage-test.mjs
bun tools/check.mjs
bun tools/assemble.mjs
bun tools/build.mjs
node tools/offline-test.cjs
```

Open `build/Measure-Lab.html` in a browser. Both calculators and all stages are embedded. Each Run uses a fresh worker with a 30-second budget. The construction editor includes the preceding canonical stages. My work saves changed cells, notes and your last lesson in local storage. If storage is blocked or full, changes stay in memory and the status asks you to export. Use a JSON backup for transfer or recovery. Import validates the format and asks before replacing matching edits. Unrelated edits survive. Markdown export includes edited cells in lesson order, with prior stages supplied for constructions. RiX Notebook can execute the RiX singleton blocks. JavaScript remains available for RatCalc. Outputs are recalculated. Only run code you trust.

The stage test evaluates the cumulative definitions in plain RiX. The calculator check extracts inputs and expected values from the book and compares both engines against independently parsed rational endpoints. After changing the textbook tables, regenerate the index with `bun tools/check.mjs --write`. The offline test uses Node to exercise the actual worker from the generated HTML, including each first stage check and SVG output. It does not test browser layout. Build outputs stay out of Git.

## Publish the lab with the project site

From this directory run the following after updating lessons, code, or the calculator workspace.

```sh
bun tools/build.mjs --site
node tools/notebook-test.cjs
node tools/site-test.cjs
```

The site version loads its own JavaScript and uses a same-origin calculator worker on the first run. Commit the regenerated HTML, lab script and worker together. The edition in the build directory remains a self-contained file for offline use. Browsers can isolate storage by origin, profile or local file. Export a backup before switching between editions.

The other pages are ordinary HTML in the repository’s docs directory. To preview them, serve that directory over HTTP. The relative URLs work under a GitHub Pages project path. Set the publishing source to the main branch’s docs folder when ready. Paper links follow the latest PDF release, which may lag the current LaTeX on main.

To make a portable reading edition after the site build, run `bun tools/reader.mjs`. Open `build/Reals-as-Oracles.html` in a regular browser. The essays, chapter guide, ruler and both calculator engines are included. PDF and repository links still require a connection.
