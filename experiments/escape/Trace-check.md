# Testing the first collision with a smaller start

The finite test in the [Lean module Trace](../../Collatz/Escape/Trace.lean) keeps $x$ through date $n$ when
its first $n+1$ states are distinct and none is visited through date $n$ by
any smaller positive start. Write $D(x)$ for the first date at which this
condition fails. Compare $E(x)$, the first date at which the path drops
below $x$ or repeats a state. The shortcut takes an even $z$ to $z/2$
and an odd $z$ to $(3z+1)/2$. Both dates are 2 for $x=1$, on $1,2,1$.

A descent to $z<x$ meets start $z$ at its date zero. A self-repeat already
fails the collision test. Hence $D(x)\le E(x)$. At a cutoff $B$ the first
empty list occurs at $D_{\max}=\max_{1\le x\le B}D(x)$.
By the Lean theorem **trace_iff**, a finite empty list certifies that all
starts through $B$ are bounded. This tests boundedness and does not distinguish
one eventual cycle from another.

## Reproducible comparison

Run [check_trace.py](check_trace.py) with Python 3.9 or later and assertions
enabled. The default run ends at $2^{20}$. The longer run below resolved
every start under both tests before the cap of 1024.

~~~sh
python3 check_trace.py --powers 8 12 14 16 20 21 22 23 --cap 1024
~~~

The two start columns give the least starts attaining the respective maxima.
The last column counts individual starts on which the collision test
fails strictly earlier.

| $B$ | $D_{\max}$ | Start | $E_{\max}$ | Start | $D<E$ |
|---:|---:|---:|---:|---:|---:|
| 256 | 59 | 27 | 59 | 27 | 59 |
| 4,096 | 81 | 703 | 81 | 703 | 946 |
| 16,384 | 81 | 703 | 105 | 10,087 | 3,789 |
| 65,536 | 135 | 35,655 | 135 | 35,655 | 15,126 |
| 1,048,576 | 183 | 1,027,431 | 183 | 1,027,431 | 242,023 |
| 2,097,152 | 210 | 1,394,431 | 224 | 1,126,015 | 484,130 |
| 4,194,304 | 210 | 1,394,431 | 224 | 1,126,015 | 968,213 |
| 8,388,608 | 246 | 8,088,063 | 246 | 8,088,063 | 1,936,323 |

Over **all** cutoffs through $2^{23}$, the first strict reduction in the
maximum is at $B=10087$, from 105 to 81. The largest reduction is 41 dates,
first at $B=1126015$, from 224 to 183. Three directly checked witnesses
illustrate why two different arrival dates help.

| $x$ | $i=D(x)$ | Smaller $y$ | $j$ | $T^i x=T^j y$ | $E(x)$ |
|---:|---:|---:|---:|---:|---:|
| 10,087 | 72 | 8,415 | 2 | 18,935 | 105 |
| 381,727 | 9 | 362,343 | 1 | 543,515 | 173 |
| 1,126,015 | 67 | 1,042,431 | 13 | 67,625,867 | 224 |

The collision scan used 26,052,538 shortcut steps through $2^{23}$.
The separate descent-or-repeat scan used 29,284,820 steps. These count
evaluations of $T$ in the two main scans only. The collision scan maintains
a shared table, so the comparison of step counts is not a timing comparison.

## Why the scan is exact

Fix a cap $L$ and process starts in increasing order. Before visiting a state
$z=T^i x$, let $d(z)$ be the earliest date at which any previously processed
start, or an earlier date of the current start, visited $z$. Only dates through
$L$ count. An absent entry means infinity. The earliest failure exposed at
this visit is $\max(i,d(z))$. Minimizing these values is exact because the
second witness in any forbidden pair is either a smaller start or an earlier
date of the same path.

At date zero, read the prior entry for $x$ before replacing it. All states
through $x$ then have earliest date zero and can be omitted from the table.
If $d(z)>i$, record $i$ and continue, even when the collision already gives
a finite bound on $D(x)$. The improvement to the table may matter later.

When $d(z)\le i$, stop the scan of this start. A failure at or before $i$
is already known, so later dates cannot improve it. This also preserves
the table for every future start. If a smaller start reached $z$ at date
$d(z)$ then determinism puts its continuation $r$ steps later at date
$d(z)+r\le i+r$. By induction on the starts, all such visits through the
cap are already represented at equally early or earlier dates. If the
witness is an earlier visit of the current path, the repeated segment
cycles, so its states are already represented. Without either stopping
event the scan continues through $L$. A date exceeding $L$ is reported as
unresolved. The same logic without a cap is exact whenever the scan stops,
but does not guarantee termination.

The independent small check directly compares every pair of dates through
40 for every $1\le y\le x\le64$. For each cap from 0 to 40 it then checks
both failure dates and the entire earliest-visit table after each start.
The arithmetic replay is separate from Lean’s proof of the criterion.
These finite results provide no upper bound on the necessary date at
arbitrary cutoffs.
