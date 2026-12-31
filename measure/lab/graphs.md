# Function workshop

## G1 · From a rule to a graph

Try the same rule at a point, on a piece, then across a window. Look for the crest near x = 0.58.

### RiX

```rix
F(x) -> x-x^3;
.plot.Function(x->F(x),[0,1],{= samples=61 })
```

Replace the final line with `[F(1/2),F(1/2:3/4)]`. Hold the window fixed while changing the sample count.

### RatCalc JavaScript

```js
(v=>graphics.sceneSVG(v,[
  graphics.graph("x-x^3",{},v).exact()
],{axes:true}))(graphics.viewport({x:[0,1],y:[0,0.5],width:420,height:210}))
```

The formula in quotes uses ^ for powers. The window runs from 0 to 1 horizontally and 0 to 0.5 vertically. The companion displays the returned SVG. In the stock calculator it may appear as text.

### Build in plain RiX

Apply PeakBox to `x->x-x^3` on [0,1]. Double the piece count from 4 to 8 and compare both ends.

### Investigate

Can you name the exact height and check that your bracket contains it?

## G2 · A missing point

How can a graph suggest a zero that the function never reaches?

### RiX

```rix
.plot.Function(x->1/x,[1/4,2],{= samples=41 })
```

Use [−2,−1/4] for the left branch. Sampling at zero itself raises a division error. Keep the two domains separate.

### RatCalc JavaScript

```js
(v=>graphics.sceneSVG(v,[
  graphics.graph("1/x",{},v).exact()
],{axes:true}))(graphics.viewport({x:[-2,2],y:[-4,4],width:420,height:240}))
```

The visible pieces lie at upper right and lower left. The window clips the large values near zero. Switch to x^2−1 to get actual crossings.

### Build in plain RiX

Use DivideBox with numerator 1:1. Separate pieces that meet the forbidden point from pieces with finite images. Preserve the missing domain when simplifying expressions.

### Investigate

The signs at −1 and 1 disagree. Why must we refuse to use ZeroBox?

## G3 · A tube for growth

Look at the vertical gap between the first two Picard edges after one integration.

### RiX

```rix
.plot.Interval([[0,1:1],[1/4,1.25:1.3125],[1/2,1.5:1.75],[3/4,1.75:2.3125],[1,2:3]])
```

Each vertical segment is a time slice. At 1/2 the permitted values run from 1.5 to 1.75. Try the next pair of edges.

### RatCalc JavaScript

```js
(v=>graphics.sceneSVG(v,[
  graphics.graph("1+x",{},v).exact(),
  graphics.graph("1+x+x^2",{},v).exact()
],{axes:true}))(graphics.viewport({x:[0,1],y:[1,3],width:420,height:210}))
```

Both edges share a window. Try the next upper edge 1+x+x^2/2+x^3/3.

### Build in plain RiX

Use `PicardIterate(t,n)` to calculate the slice at each quarter point. Map the times to pairs before sending them to the plotting plugin.

### Investigate

Does halving the time halve the gap after one integration?

## G4 · When a field makes a funnel

Trace a curve whose slope is t−y. At the same time, try starting half a unit higher.

### RiX

```rix
.plot.VectorField((t,y)->[1,t-y],[0,3],[-1,2],{= grid=[9,9] })
```

A horizontal increment of 1 goes with a vertical increment of t−y. Change the grid density. The arrows show direction.

### RatCalc JavaScript

```js
(v=>graphics.sceneSVG(v,[
  graphics.slopeField("x-y",{},v),
  graphics.graph("x-1+1/2",{},v).exact(),
  graphics.graph("x-1-1/2",{},v).exact()
],{axes:true}))(graphics.viewport({x:[0,3],y:[-1,2],width:420,height:320}))
```

Here x stands for time. The two straight lines have slope one. Compare each line with the little strokes that meet it.

### Build in plain RiX

Test FieldMark from Stage 18 with a function of two variables. Calculate the rise for a short horizontal displacement on either side of the centre.

### Investigate

How can a field with positive slopes on both boundaries push inward at both?

[Resolutions](graph-solutions.md)
