# A finite test for every number of Collatz minima

**Question.** Could a single positive integer avoid 1 permanently?

A repeated state would put the trajectory on a cycle. Without a repeated state, a positive integer trajectory eventually exceeds every fixed ceiling. The results below apply to one chosen starting value, even if it is the only exception under consideration.

* For each specified number $t$ of strict local minima there is a proved finite decision procedure for the existence of a nontrivial cycle.
* The estimates alone rule out all counts up to 13. At $t=14$ the estimates admit a concrete false positive.
* In either the cyclic or escaping case, every tail of a missed trajectory contains a value $m\ge36000$ with $m\equiv3\pmod 4$ and $3\nmid m$ that never subsequently goes below $m$.

The two unresolved issues are how to exclude a cycle with an unbounded number of minima and how to exclude escape. The final section gives a single descent question covering both.

## 1. What counts as one minimum

The ordinary map $T$ halves an even input and sends an odd input to $3x+1$. The [project definitions](Collatz/Statements.lean) count minima for the shortcut map $S$, written `T₁` in Lean. It halves an even input and sends an odd input to $(3x+1)/2$.

A strict local minimum is below both neighboring states. For a period of $D$ steps the project counts the indices $0\le i<D$ at which $S^{i+1}(x)$ is a strict minimum. This includes comparisons across the period boundary. It requires all $D$ states to be distinct. For instance, thirteen laps around $1\to2\to1$ do not qualify as a thirteen-minimum cycle.

On positive inputs, an odd step increases the value and an even step decreases it. An interval between successive minima therefore consists of $a\ge1$ odd inputs followed by $b\ge1$ even inputs. Any additional switch from even to odd would create an intervening minimum.

[ManyDates.lean](ManyDates.lean) chooses a least local minimum $m$ and shifts all earlier minimum positions forward by one period. This preserves their count. The resulting $t$ intervals form a [chain](ManyChain.lean) from $m$ back to $m$. Write $K$ for the total odd inputs and $D$ for all shortcut steps. Then $t\le K$ and $K+t\le D$. The construction works for repeated walks as well as primitive periods.

## 2. How much growth can $t$ rises support?

Let $x$ and $y$ be successive minima. Every odd step satisfies $2(S(v)+1)=3(v+1)$. Combining the $a$ odd steps and $b$ halvings gives the [exact identity](Leg.lean)

$$
2^{a+b}y+2^a=3^a(x+1).
$$

In particular $2^a\mid x+1$, so $2^a\le x+1$. Since $2^a(y+1)\le3^a(x+1)$ and $3^{41}<2^{65}$, taking 41st powers gives

$$
(y+1)^{41}\le (2^a)^{24}(x+1)^{41}\le(x+1)^{65}.
$$

This lets the proof use a growth factor of $65/41$ on the logarithm of the shifted minimum. To limit accumulated rounding error, [ManyHeight.lean](ManyHeight.lean) stores the exponent in thousandths. Define

$$
J_0=0,\qquad J_{t+1}=1000+\left\lceil\frac{65J_t}{41}\right\rceil,
\qquad H_t=\left\lceil\frac{J_t}{1000}\right\rceil .
$$

For any chain of $t$ intervals starting at $x$, induction gives $(2^K)^{1000}\le(x+1)^{J_t}$. Indeed, the first rise contributes at most $(x+1)^{1000}$, and the remaining intervals contribute at most $(y+1)^{J_{t-1}}$. Apply the preceding 41st-power estimate to the second factor. For the closed chain at $m$, this proves

$$
2^K\le(m+1)^{H_t},\qquad 2^{\lfloor K/H_t\rfloor}\le m+1,
\qquad 1\le H_t\le2^t-1.
\tag{1}
$$

The proof makes no assumption that the rises have comparable lengths.

## 3. Why closing the chain forces a small gap

The identity also yields $3^a x<2^{a+b}y<3^a(x+1)$. Taking logarithms,

$$
0<(a+b)\log 2-a\log 3+\log y-\log x
<\log(1+1/x)\le1/x\le1/m.
$$

The endpoint terms cancel when added around the cycle. Put $\Lambda=D\log 2-K\log 3$. Then

$$
0<\Lambda<t/m,\qquad
3^K<2^D,\qquad (2^D-3^K)m<t\,2^D.
\tag{2}
$$

The last inequality follows from $1-3^K/2^D\le\Lambda$. [ManyGap.lean](ManyGap.lean) proves these inequalities by induction on the chain.

[ManySmall.lean](ManySmall.lean) checks that each start from 2 through 36,001 reaches a smaller number in at most 135 shortcut steps. Strong induction proves that every positive start below 36,000 reaches 1. An odd minimum returning to itself in that range must be 1. A cycle containing a state above 2 cannot reach 1, so $m\ge36000$. For $m\ge4$, $\Lambda<t/m\le K/4\le K\log(4/3)$ gives $D<2K$.

## 4. An explicit finite bound for an arbitrary count

Since $K+t\le D<2K$ and $t>0$, we have $K\ge2$. The included [linear-form proof](RhinClosed.lean) gives

$$
\frac{1}{2\cdot 10^{306}(2K)^{14}}\le\Lambda.
$$

This is where the explicit estimate on logarithms enters. Combining with (2) yields

$$
m<2\cdot 10^{306}t(2K)^{14}.
\tag{3}
$$

Set $j=\lfloor K/H_t\rfloor$. From (1), $K\le2^t(j+1)$ and $2^j\le m+1$. Using $t\le2^t$ and integrality in (3) gives

$$
2^j\le m+1\le 2^{15t}\big[2\cdot10^{306}(2(j+1))^{14}\big].
$$

For $j\ge1175+16t$ the right side is strictly smaller than $2^j$. [ManyLong.lean](ManyLong.lean) checks the base $j=1175,t=0$ exactly. Increasing $j$ by at most 16 increases the polynomial by a factor at most $(65/64)^{14}<2$. This allows induction in $j$ at $t=0$, followed by induction in $t$ with a shift of 16 in $j$.

Define $C_t=(1175+16t)H_t$ and $M_t=2\cdot10^{306}t(2C_t)^{14}$. We have proved, for **every** nontrivial cycle,

$$
\boxed{K<C_t,\qquad D<2C_t,\qquad 36000\le m<M_t.}
$$

| Minima $t$ | $H_t$ | Strict upper bound $C_t$ for odd inputs |
|---:|---:|---:|
| 3 | 6 | 7,338 |
| 5 | 16 | 20,080 |
| 8 | 67 | 87,301 |
| 10 | 170 | 226,950 |
| 12 | 430 | 587,810 |
| 13 | 682 | 943,206 |
| 14 | 1,082 | 1,513,718 |

[ManyRotate.lean](ManyRotate.lean) proves that starting at $m$ preserves distinctness, return time and the count of minima. Thus searching $36000\le m<M_t$, $1\le D<2C_t$ and checking the actual primitive period and its count is **equivalent** to existence of the specified cycle. [ManyFinite.lean](ManyFinite.lean) implements this finite test and proves both directions. It also covers $t=0$, where the search is empty.

The general search is enormous. The bound grows with $t$, and there is no largest $t$ in this argument. The next step eliminates many counts without enumerating those orbits.

## 5. Excluding every count through 13

For $1\le t\le13$ we have $H_t\le682$ and $K<943206$.

**Shorter range.** For each $1\le K<20000$ let $d$ be the least integer with $2^d>3^K$. [ManyNear.lean](ManyNear.lean) verifies the bracket and all 19,999 inequalities

$$
13\cdot2^d\le(2^d-3^K)\max\{36000,2^{\lfloor K/682\rfloor}-1\}.
$$

The maximum is at most $m$. Increasing $2^d$ to $2^D$ preserves the inequality because $m\ge13$. This contradicts (2). The closest comparison occurred at $K=10281$, $d=16295$, where the right side divided by the left was approximately $1.01730456$.

**Longer range.** Take $p=301994$ and $q=190537$. [ManyFar.lean](ManyFar.lean) proves using two integer comparisons and $\log z\le z-1$ that

$$
\frac1{16000000}<\varepsilon=p\log2-q\log3<\frac1{15500000}.
$$

The identity $q\Lambda=(qD-pK)\log2+K\varepsilon$ separates three cases.

* A negative integer coefficient $qD-pK$ would give $q\Lambda<0$, since $\log2\ge1/2$ and $K\le7750000$.
* If it vanishes, coprimality gives $q\mid K$, hence $\Lambda\ge\varepsilon$.
* A positive coefficient gives $q\Lambda>\log2\ge1/2$.

Thus $\Lambda>1/16000000$ throughout the required range. But $K\ge20000$ implies $m\ge2^{29}-1>13\cdot16000000$. This contradicts (2) again. The conclusion is [`ManyRise.up_to_thirteen`](ManyThirteen.lean).

## 6. Why continuing the same numerical tests cannot finish the proof

[`ManyRise.boundary_example`](ManyTail.lean) certifies the following values at the next count.

| $t$ | Proposed least minimum $m$ | Odd inputs $K$ | Total shortcut steps $D$ |
|---:|---:|---:|---:|
| 14 | 36,007 | 10,281 | 16,295 |

All fourteen fields of [`Constraints`](ManyBounds.lean) hold, including the logarithmic inequalities. The proposed start also satisfies $m\equiv3\pmod4$ and $3\nmid m$. But $S^{39}(36007)=18500<36007$, and no earlier iterate is smaller than 36,007. It cannot be the least value of such a cycle. The **exact** finite test requires an actual period and rejects such false positives.

This limitation persists at arbitrarily large counts. [ManyObstruction.lean](ManyObstruction.lean) proves that for every $36000\le m\le t$, taking $K=2t$ and the least $D$ with $2^D>3^K$ satisfies all the numerical constraints. Indeed $0<\Lambda\le\log2<1\le t/m$, $H_t\ge t$ and $2^K=4^t\le(m+1)^{H_t}$. These conditions discard important information about the order of the steps.

Even adding a fixed initial check for descent cannot fix that loss. For any prescribed $B$, choose $a=\max(B,16)$ and set

$$
u=3^{\,2^a-a},\qquad m=2^a u-1,\qquad t=m.
$$

The first $a$ steps rise strictly and end at $3^{2^a}-1$. Repeated squaring gives $3^{2^a}\equiv1\pmod{2^{a+1}}$. The next $a$ steps halve, giving $S^{2a}(m)=(3^a u-1)/2^a<m$ since $3^a+1\le4^a$ and $u\ge2^a$. The numerical conditions still hold, and $m$ passes the residue restrictions. This is [`prefix_obstruction`](ManyTail.lean), using [ManyPrefix.lean](ManyPrefix.lean). It concerns a fixed number of initial steps. It leaves open tests whose length depends on the candidate or that exploit more of the actual orbit.

## 7. Returning to a single permanent counterexample

Fix a positive integer $x$. [`miss_iff`](ManyPath.lean) proves that $x$ misses 1 under the ordinary rule exactly when one of the following holds.

1. The ordinary trajectory tends to infinity. For every fixed ceiling, all sufficiently late values exceed it.
2. An ordinary iterate is a least minimum of a primitive shortcut cycle with $t\ge14$. Its actual period, chain and numerical restrictions are retained in the theorem.

To see the dichotomy, the first repeated shortcut state yields a period with distinct states. If none repeats, every finite set is eventually avoided. Every shortcut state is an ordinary iterate, and an ordinary value skipped by the shortcut rule equals twice the next shortcut value. Thus escape transfers to the ordinary rule. Conversely, reaching 1 precludes escape, and a nontrivial periodic shortcut orbit cannot reach 1. See [SinglePath.lean](SinglePath.lean) and [ManyPath.lean](ManyPath.lean).

[ManyWindow.lean](ManyWindow.lean) applies even to a nonprimitive repeat. Between any equal shortcut states at times $i<j$, at least 14 minimum positions occur in the range $i+1$ through $j$. Equal minima have equal predecessors because their predecessors are twice their values. Therefore **any fourteen consecutive minima must be pairwise distinct**. [FutureValley.lean](FutureValley.lean) guarantees arbitrarily late minima. An all-even tail would decrease forever, while an all-odd tail at $v$ would require every $2^k$ to divide $v+1$.

### A common descent target

After an odd input, the next shortcut state is nonzero modulo 3, and further steps preserve that property. On any tail of a missed trajectory, move past an odd input and choose the least value $m$ attained from then on. It satisfies $S^k(m)\ge m$ for every $k$. The verified small range gives $m\ge36000$. An even $m$ would drop in one step. If $m\equiv1\pmod4$, the second step gives $(3m+1)/4<m$. This leaves precisely the following sufficient target, which [`descent_iff`](ManyTail.lean) proves equivalent to the conjecture.

$$
\boxed{\quad
\forall m\ge36000,\quad
m\equiv3\pmod4,\quad 3\nmid m
\quad\Longrightarrow\quad
\exists k,\ S^k(m)<m .
\quad}
$$

The equivalence is proved. The universal descent statement itself remains open. It would cover a single exceptional trajectory whether it repeats or escapes.

## Context

[Simons and de Weger (2005)](https://www.impan.pl/shop/publication/transaction/download/product/82263?download.pdf=#page=1) established effective bounds for fixed counts of local minima. [Hercher (2023)](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html) excluded cycles through 91 minima. The present work supplies Lean proofs under the project's precise definitions, including the numerical checks used here. Thirteen is the extent of this formal exclusion, and no numerical record is claimed.
