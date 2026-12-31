# Eight longer investigations

## D1 · A recurrence that lies

Start at 2 and −4. Save the last two values before updating either one.

### RiX

```rix
a:=2; b:=-4;
{@ j=2; j<=30; {; c:=111-1130/@b+3000/(@a*@b); @a ~= @b; @b ~= c; }; j+=1 };
b
```

Inspect the exact ratio. Retest at indices 10 and 20. Widen the first input by one trillionth and stop before a divisor meets zero.

### RatCalc JavaScript

```js
(()=>{let a=2,b=-4; for(let j=2;j<=30;j++) [a,b]=[b,111-1130/b+3000/(a*b)]; return b})()
```

This run uses binary doubles on purpose. Compare with the exact expression entered in RiX.

### Build in plain RiX

Turn the recurrence into a two-argument step. Track the width of each new pair and the first division whose safety is undecided.

### Investigate

How can a third growth rate enter a recurrence with only two inputs?

## D2 · Chaos and the cost of knowing

One maximum makes all the difference to the range of 4x(1−x).

### RiX

```rix
.plot.Function(x->4*x*(1-x),[0,1],{= samples=51 })
```

Pick a bracket crossing 1/2 and one just to its right. Read off the location of each maximum.

### RatCalc JavaScript

```js
chaos.logistic(4).orbit("1/10",3)
```

Use the chaos library for short exact orbits. For longer comparisons try the same map’s `.compare("1/10",80).parted`.

### Build in plain RiX

Combine LogisticImage and Outward. Take a step, round at 20 or 50 places, and repeat. For a lower endpoint use floor, for an upper endpoint negate the floor of the negative.

### Investigate

How bad is ordinary interval substitution on [0.4,0.6]?

## D3 · A sum that stops growing

Find the first term that disappears when accumulated in binary32.

### RiX

```rix
.Plugin.Load("float");
.float.Binary32(15)+.float.Binary32(1/2^21)
```

Compare with exact addition. Test a slightly larger addend.

### RatCalc JavaScript

```js
(()=>{let s=0;for(let n=1;n<=3000000;n++){const t=Math.fround(s+Math.fround(1/n));if(s===t)return [n,s];s=t}})()
```

Round both the term and the running sum. Reverse the order for the same number of terms.

### Build in plain RiX

Use Harmonic for a short control run. For long bounds, sum integer floors of scale/j and add one unit per term for an upper estimate.

### Investigate

Why does the first stall occur at a power of two?

## D4 · Clock drift

A clock stores 0.1 seconds by chopping at 23 binary places.

### RiX

```rix
tick:=(2^23//10)/2^23;
[1,8,20,48,100].Map(h->36000*h*(1/10-@tick))
```

Count tenths in one hour before scaling. Check that the loss is positive.

### RatCalc JavaScript

```js
[1,8,20,48,100].map(h=>R`1/10-838860/8388608`.multiply(36000*h))
```

Double the number of stored fractional bits. Compute the chopped numerator afresh.

### Build in plain RiX

Reuse ClockLoss, then build a second clock storing an integer count and converting to seconds only on request.

### Investigate

When the count is exact, can one late conversion accumulate the same error?

## D5 · A mortgage under uncertainty

Distinguish an ideal level payment from a cent-rounded schedule.

### RiX

```rix
p:=300000; r:=0.06/12;
(100*p*r/(1-(1+r)^(-360))+1/2)//1
```

The answer is in cents. Try both endpoints of the yearly rate interval.

### RatCalc JavaScript

```js
["5.5%","6%","6.5%"].map(rate=>finance.show(finance.loan({principal:300000,rate,periods:360}).payment,2))
```

Inspect finalPayment separately. The schedule can adjust its last payment.

### Build in plain RiX

Implement Payment with a zero-rate branch. At a reset carry the current balance, the chosen rate and the number of months remaining. Recompute one payment and keep that rate with it for the whole block.

### Investigate

Why should the exact final balance be zero even when the rate resets?

## D6 · Measuring gravity

Use sample observations first, then substitute your own times for twenty swings.

### RiX

```rix
length:=0.99:1.01; period:=(39.8:40.2)/20;
4*(3.14159:3.14160)^2*length/period^2
```

Hold the length fixed and then the time fixed. Compare the two widths.

### RatCalc JavaScript

```js
A.pi.pow(2).multiply(4).multiply(R`0.99:1.01`).divide(R`(39.8:40.2)/20`.pow(2))
```

Tightening π barely affects these readings. Record whether the period is a full swing.

### Build in plain RiX

Have Gravity accept three intervals. Require a positive period and report the width after each replacement.

### Investigate

Which sample measurement limits this test?

## D7 · Certifying digits of π

Use two small arguments and keep track of which endpoint is subtracted.

### RiX

```rix
.Plugin.Load("numerics");
.numerics.Refine(.numerics.Atan(1/5),{= absoluteWidth=1/10000 })[:interval]
```

Repeat for 1/239. Multiply the first interval by 16 and subtract four times the second.

### RatCalc JavaScript

```js
A.atan(R`1/5`).multiply(16).subtract(A.atan(R`1/239`).multiply(4))
```

Request more digits only after checking that both ends fall in the same decimal cell.

### Build in plain RiX

Pass the odd alternating terms to Alternating. Compare the floors of both scaled ends of Machin(n,m). Increase the term count contributing the larger width.

### Investigate

What term counts suffice for 20 and 50 places after the decimal?

## D8 · Your own oracle library

Use a known boundary case before testing random queries.

### RiX

```rix
.Plugin.Load("oracle");
.oracle.Ask(.oracle.Rational(2),2:3,1/1000)[:status]
```

Compare the rational oracle with multiplication of two independently refined square roots from Chapter 8.

### RatCalc JavaScript

```js
(i=>i.low.compareTo(2)>0 || i.high.compareTo(2)<0 ? "no" : i.low.compareTo(2)===0 && i.high.compareTo(2)===0 ? "yes" : "open")(R`1.41:1.42`.pow(2))
```

Here the query asks whether an unknown value in the supplied enclosure is exactly 2. Contrast the result with an exact identity.

### Build in plain RiX

Give RootBox, TreeBox and NewtonBox the same step budget. Feed bounded outputs to FromBox. Test enlargement and splitting on a rational grid. Keep counters for contradictions and open cases separately.

### Investigate

Can a finite grid certify the five rules? Can more budget always force a decision?

[Resolutions](project-solutions.md)
