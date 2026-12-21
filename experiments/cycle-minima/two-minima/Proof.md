# No positive Collatz cycle has exactly two local minima

> **Packaging note (referee).** The author's proof text for the standalone Two-Minima package, unchanged except that links to Lean files point to the parent folder.

**Lean proof for independent review.** For every $x\in\mathbb N$, [`TwoRise.no_two`](../TwoMinima.lean) excludes `Collatz.IsMCycle 2 x`. The same file proves `Collatz.NoMCyclesUpTo 2`. Neither theorem assumes any previously verified range of convergence.

The orbit convention matters. The [project](../Collatz/Statements.lean) takes local minima on the shortcut map $S(2u)=u$, $S(2u+1)=3u+2$. It counts a minimum when $S^{i+1}x$ is smaller than both its neighbors, including across the end of a period. A primitive period lists distinct states. Two laps around $1\to2\to1$ have two rises but do not qualify. [The last step](../Counterexample.lean) returns to the ordinary Collatz rule $T$, with $T(x)=3x+1$ on odd inputs.

## 1. Why two unequal rises can be controlled

Start at the smaller minimum $m$, and let $n\ge m$ be the other one. An odd step increases a positive number and an even step decreases it. Between consecutive minima there must be a nonempty block of odd inputs followed by a nonempty block of even inputs. Another change from even to odd inside this interval would introduce a third minimum.

Write the two pairs of block lengths as $(a,b)$ and $(c,e)$, respectively. Let $K=a+c$ be the total number of odd inputs and $D=a+b+c+e$ the total length. No assumption about the ratio of the two rises is needed.

On the first rise, every step multiplies the current value plus one by $3/2$. The fall then divides the unshifted value by $2^b$. Hence
$$
   2^{a+b}n+2^a=3^a(m+1),\qquad 2^a\mid m+1.
$$
The second segment gives the same identities with $(m,n,a,b)$ exchanged for $(n,m,c,e)$. In particular $2^c\le n+1$. The first equation gives
$$
  2^a(n+1)\le 3^a(m+1)\le 4^a(m+1),
  \qquad n+1\le 2^a(m+1)\le(m+1)^2.
$$
Combining both segments yields the useful constraint
$$
 \boxed{2^K\le(m+1)(n+1)\le(m+1)^3,\qquad
                 2^{\lfloor K/3\rfloor}\le m+1.} \tag{1}
$$
This controls the smaller minimum even if nearly all odd inputs occur on the other rise. The argument is formalized in [Leg.lean](../Leg.lean) and [TwoBounds.lean](../TwoBounds.lean).

## 2. The gap forced by closure

The first equation also gives
$$
                    3^a m<2^{a+b}n<3^a(m+1).
$$
Multiply by the corresponding inequalities for the return from $n$ to $m$. Put $\Delta=2^D-3^K$. We obtain
$$
 3^Kmn<2^Dmn<3^K(m+1)(n+1),\qquad
 \Delta mn<3^K(m+n+1)\le 3\cdot3^K n.
$$
Consequently
$$
                  \boxed{\Delta>0,\qquad \Delta m<3\cdot3^K.} \tag{2}
$$
[SmallTwo.lean](../SmallTwo.lean) checks that every positive start below 80 is at 1 or 2 after 72 shortcut steps. A periodic orbit through such a start must be the usual loop, since a sufficiently large multiple of its period returns to the start. Its only odd minimum is 1.

We may therefore assume $m\ge80$. Equation (2) implies $\Delta<3^K$, hence $2^D<2\cdot 3^K\le2^{2K+1}$ and $K\le D\le2K$.

## 3. The complete finite range

For each $2\le K<4500$ take the unique $f$ with $2^f\le3^K<2^{f+1}$. Lean checks
$$
 (2^{f+1}-3^K)\max\{80,2^{\lfloor K/3\rfloor}-1\}>3\cdot3^K
 \tag{3}
$$
for all 4,498 indices. Since $D\ge f+1$, (1) and (3) contradict (2). This is a check over the number of odd steps, with the minimum and the lengths of both falls still unrestricted.

The [Lean certificate](../ShortTwo.lean) carries a candidate exponent between successive indices. Soundness uses the checked lower bracket and the strict inequality at the next power, so an incorrect candidate cannot cause a false proof. An [independent integer check](check_finite.py) uses binary length instead. The closest ratio of the left side to the right side in (3) occurs at $K=17$ and equals $406205200/387420489>1$.

## 4. All longer periods

For $K\ge4500$ put $j=\lfloor K/3\rfloor\ge1500$. By (2) and $\ln(1+u)\le u$,
$$
  0<D\ln 2-K\ln 3
   =\ln(1+\Delta/3^K)<3/m.
$$
The [explicit linear-form theorem](../RhinClosed.lean) applied to $(0,D,-K)$ has height $D$. Weakening the exponent from $13.3$ to $14$ and using $D\le2K$ gives
$$
 \frac{1}{2\cdot10^{306}(2K)^{14}}\le D\ln2-K\ln3 .
$$
Thus $m<6\cdot10^{306}(2K)^{14}$. On the other hand, Lean proves
$$
  6\cdot10^{306}(2K)^{14}
       \le6\cdot10^{306}(8j)^{14}<2^j-1\le m.
$$
The first inequality follows from $K\le3j+2$. The middle one holds by exact comparison at $j=1500$ and induction, since $((j+1)/j)^{14}\le(101/100)^{14}<2$. The last follows from (1). [LongTwo.lean](../LongTwo.lean) verifies the contradiction without floating-point arithmetic.

## 5. Matching the cycle definition

[MinExists.lean](../MinExists.lean) proves a positive periodic shortcut orbit has a strict minimum. [Between.lean](../Between.lean) derives the parity blocks from the strict inequalities at consecutive minima. [TwoMinima.lean](../TwoMinima.lean) orders the two minimum dates and handles the return from the last to the first across the period boundary. The previous steps force both minima to equal 1. Both would have predecessor 2, contradicting distinctness of the states at their two predecessor dates. A single minimum is handled by applying the same two-segment result to two laps.

## 6. A single start under the ordinary rule

Suppose a specific positive integer $x$ never reaches 1. Every shortcut visit occurs on its ordinary orbit. If a shortcut state repeats, [SinglePath.lean](../SinglePath.lean) uses the earliest repetition to extract a cycle with distinct states. Since this cycle misses 1 and 2, it has at least three local minima by the result above. If no state repeats, the shortcut orbit eventually leaves each finite set forever. Every skipped ordinary value is twice the next shortcut value, so the ordinary orbit also tends to infinity.

Thus [`TwoRise.permanent`](../Counterexample.lean) proves for this same $x$ that either $T^i x\to+\infty$ or an ordinary iterate belongs to a shortcut cycle with at least three minima. In particular, even infinitely many returns below a single fixed ceiling force the cycle alternative. This is a pointwise result. It leaves both alternatives open.

## Context

Exclusion of two-minimum cycles is a known mathematical result. See [Simons, Journal of Number Theory, 2007](https://doi.org/10.1016/j.jnt.2006.05.011). [Hercher, Journal of Integer Sequences, 2023](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf) reaches 91 local minima. This package supplies an independently checkable proof for the project's exact definitions through two minima. It makes no claim of extending the published numerical record.
