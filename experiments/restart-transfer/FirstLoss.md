# One test for a permanent minimum, including a minimum on a cycle

**For independent review.** This continues [W2818, N5721](https://research-crafter.com/p/collatz/docs/W2818) and [W2835, N5738](https://research-crafter.com/p/collatz/docs/W2835). It uses the same least positive odd representatives. Compare [StrictCount](StrictCount.md) on strict leads. Here the criterion involves actual heights and actual spacings between successive odd integers. The reduction, the limiting interpretations and the explicit error bounds below need **no mixing, success density, cycle exclusion or distinct-path estimate**.

A cycle can make the product of the linear parts of the steps tend to zero. We keep the original reciprocal $1/x$ every time the same input occurs, and test the full integer height. As a result a minimum in **either** kind of failed component keeps its entire initial weight. Although these changes affect old entries, every **new** entry satisfies a tighter slope bound than the one used to count additions in W2818. The lower bound on accumulated losses needed for a contradiction remains open.

## 1. Two lists

Use $T(2u)=u$, $T(2u+1)=3u+2$. From an odd $x>1$ put $v_0=x$ and
$$
 a_i=\nu_2(3v_{i-1}+1),\qquad v_i=(3v_{i-1}+1)/2^{a_i},
 \qquad t_i=\sum_{h=1}^i a_h,\qquad t_0=0 .
$$
Thus $v_i=T^{t_i}x$. At depth $n$ take $x<2^{t_n+1}$. This is exactly the least positive representative condition for its word of $n$ gaps. Complete the two lists using the following tests.

* **Height.** Require $v_i\ge x$ for $1\le i\le n$. Equivalently $T^j x\ge x$ for $0\le j\le t_n$, since the final point of each gap is its lowest point after the odd departure.
* **Meeting.** Require that no $0<y<x$ and $0\le i,j\le t_n$ have $T^i x=T^j y$. Include even $y$, date zero and unequal dates. This implies the height test by taking $j=0$.

Use the following notation for **either list separately**. Let $A_n$ be its sum of $1/x$, $D_n$ the part of $A_n$ removed at depth $n+1$, and $B_{n+1}$ the sum for newly entering starts at that depth. Put $A_0=0$. Directly
$$
                       A_{n+1}=A_n-D_n+B_{n+1}.                    \tag{1}
$$
No start can reenter. Once it qualifies as a least representative it stays one, and failure of either path test persists. Section 3 gives a finite cutoff for enumerating each row.

Define $p_n=D_n/A_n$ if $A_n>0$ and $p_n=1$ on an empty list. For the height test the list always contains $2^{n+1}-1$ at depth $n\ge1$, by $n$ gaps one. The empty-list convention is convenient for the stricter test. Then for each of the two lists,
$$
 \boxed{\quad \text{every positive start reaches 1}
          \ \Longleftrightarrow\ A_n\to0
          \ \Longleftrightarrow\ \sum_{n\ge1}p_n=\infty.\quad}       \tag{2}
$$
The two limits, which need not agree by any assumption made here, have these exact meanings:
$$
\begin{aligned}
 A_\infty^{\rm height}
    &=\sum_{\substack{x>1\\ T^j x\ge x\text{ for all }j}}\frac1x,\\
 A_\infty^{\rm meeting}
    &=\sum_{\mathcal C\ne \mathcal C(1)}\frac{1}{\min\mathcal C}.
\end{aligned}                                                       \tag{3}
$$
Here components are for the positive integer graph $u\mapsto Tu$ with directions forgotten. Two starts belong to the same component iff their forward trajectories intersect, with arbitrary dates. This follows by transitivity of intersection for forward trajectories of a function. Each component has a least integer. It is odd, and when it is greater than one its component is missed permanently by the basin of 1. Conversely, any permanent failure belongs to such a component. This applies even if it eventually falls into an alternative cycle. We count its **component** minimum in (3), which could precede its cycle. Nothing requires that an arbitrary failed start be minimal.

## 2. Exactly which old entries leave?

For a height entry at $v=v_n$ put
$$
 b=\max\{j:2^j x\le3v+1\}.
$$
Count its full $1/x$ in $D_n$ precisely when
$$
                         2^{b+1}\mid 3v+1 .                         \tag{4}
$$
Indeed $v_{n+1}<x$ iff $a_{n+1}>b$. The threshold depends on the actual heights. In particular, repeatedly visiting an integer on a cycle does not lose the start merely because the product of its linear multipliers has become small.

For the meeting list advance the common horizon from $t_n$ through $t_{n+1}$. Assume that through $k$ there was no meeting with any smaller start. Loss at $k+1$ is equivalent to at least one of these events.

1. $T^{k+1}x<x$.
2. $T^{k+1}y=x$ for some $0<y<x$.
3. For some such $y$ and $\max(i,j)=k$ the pair $(T^ix,T^jy)$ in some order is $(u,3u+1)$ with $u$ odd.

To prove necessity take an intersection with later date $k+1$. If either date is zero use the first two cases. Otherwise the previous states are different by the test through $k$. Different integers with a common image under $T$ have the stated sibling form. Conversely any of the three supplies an intersection. Charge just once, at the first loss. This distinguishes a direct fall, a smaller path entering at the current start, and a merger through two distinct predecessors. Losing an entry to a smaller path says nothing by itself about whether that path succeeds.

[Lean](Relaunch/FirstLoss.lean) checks this equivalence including the two zero-date cases, the first-loss statement on an interval, (4), and both all-start reductions with unbounded horizons. The horizon in the meeting test must go to infinity on each fixed start, which is automatic since $t_n\ge n$.

## 3. The bit length determines the depth of first selection

Write $K_b(x)$ for the number of odd departures before shortcut time $b$, and take $b=\lfloor\log_2 x\rfloor$. The first possible selection depth is
$$
                r(x)=K_b(x),\qquad t_{r-1}+1\le b\le t_r .           \tag{5}
$$
In fact $x\ge2^{t_{r-1}+1}$ while $x<2^{t_r+1}$. The odd steps occur exactly at dates $0,t_1,t_2,\ldots$. To contribute any weight the start must pass the path test through $t_r$.

For $j\ge1$ define the integer
$$
 F_j=\left\lfloor\log_2\left(3^j+(3/2)^j-1\right)\right\rfloor.
$$
Then **every entering start** has
$$
                     t_j\le F_j\qquad(1\le j\le r).                 \tag{6}
$$
There is no such requirement after entry. In particular this statement is compatible with a periodic path of arbitrarily many periods.

Here are two ways to see the correction in (6). The gap calculation gives
$$
 2^{t_j}v_j=3^j x+\sum_{i=1}^j3^{j-i}2^{t_{i-1}}.
$$
By (5), $x\ge2^{t_{j-1}+1}$, so $2^{t_{i-1}}/x\le 2^{-(j-i+1)}$. Since $v_j\ge x$,
$$
              2^{t_j}\le 3^j+\sum_{d=0}^{j-1}3^d 2^{-d-1}
                        =3^j+(3/2)^j-1 .
$$
Alternatively at any shortcut date $p$ with $j=K_p$ one has
$$
             2^p 2^j(T^p x+1)\le3^j(2^j x+2^p).
$$
Induct on the last step. At an odd step $2(Tu+1)=3(u+1)$, and at an even step $2(Tu+1)=u+2$. Use $2^j\le3^j$ for the extra unit. Take $p=t_{j-1}+1$. Now $2^{t_j}v_j=2^p T^p x$ and $x\ge2^p$. The inequality rearranges to $2^j2^{t_j}+2^j\le 3^j(2^j+1)$. Lean checks the second proof with these integer hypotheses, and the octave and parity-count implications in (5).

In particular $F_j\le\lceil j\log_2 3\rceil$, since $3^j+(3/2)^j-1<2\cdot 3^j$. To list the entries through depth $N$ it suffices to take $x<2^{F_N+1}$. The bound follows from the first selection depth, so there is no need to impose it on the **current** gap total after a long wait.

### Counting with one unfinished gap

Let $c(j,t)$ count compositions of $t$ into $j$ positive gaps that meet all the upper bounds (6), with $c(0,0)=1$ and other entries zero at depth zero. Put
$$
 c(j,t)={\bf1}_{1\le t\le F_j}\sum_{0\le h<t}c(j-1,h),\qquad
 P_j=\sum_t 2^{-t}c(j,t).
$$
Then
$$
                        0\le B_j\le P_j .                           \tag{7}
$$
Indeed, at selection depth $j$ use only the first $b$ bits of the trajectory in (5). The final gap in this word is $b-t_{j-1}$, **possibly shorter** than the true gap. It is positive and all the upper bounds hold, including the final one. A parity word of $b$ bits determines one start in $[2^b,2^{b+1})$. To see this, appending a bit selects between lifts differing by $2^b$, since the resulting states at time $b$ differ by the odd number $3^{K_b}$. The assigned payment is at most $2^{-b}$. These are exactly the words counted in (7) before enforcing the remaining arithmetic checks. This proof of the bound works simultaneously for arbitrary additional filters at entry.

For comparison the height list has additions of the same order as the W2818 bound. For $l=j-1$ choose words with sum $t=\lfloor l\log_2 3\rfloor-1$ that stay at or under their chord. At least a fraction $1/l$ do so by cyclic rotation after a maximum relative to the chord. Each keeps every initial multiplier greater than one. The next gaps one and two preserve this because $t+2<j\log_2 3$. At most one of these children uses the unchanged least start. At least one is selected at depth $j$ with input $<2^{t+3}$ and hence pays $>2^{-t-3}$. Different words give different starts. With $h=H_2(1/\log_2 3)$ and $\lambda=(1-h)\log_2 3$, Stirling gives
$$
 B_j^{\rm height}\gg j^{-3/2}2^{-\lambda j}.
$$
For the matching upper use (7) and W2818 (6), or the gap counting estimate in [AgedLoss](AgedLoss.md) §2. Only the elementary summability bound below is needed for (2).

## 4. Limits and error budgets

For an elementary upper use the gap law $2\cdot 3^{-a}$ on positive integers as in W2818. Relative to this probability the contribution of one word to $P_j$ has ratio $(3/2)^{t_j}/2^j$. By $t_j<8j/5+1$, putting $q=(3/2)^8/32<1$ gives
$$
 P_j\le\tfrac32 q^{j/5},\qquad
               \sum_{j\ge5k}P_j\le\tfrac{15}2\frac{q^k}{1-q}.
$$
Consequently the sum of $1/x$ over **all distinct entries ever selected** is finite. For each fixed start membership eventually stabilizes to the indicator of the corresponding infinite test, since the representative cutoff eventually includes it. Summable domination proves (3) and the first equivalence in (2).

Let $E_N=\sum_{j>N}P_j$. Equation (1) gives, for $m\ge N$,
$$
 A_m\le A_N\prod_{n=N}^{m-1}(1-p_n)+E_N,\qquad
                       A_\infty\le A_N+E_N .                        \tag{8}
$$
The last upper is nonincreasing in $N$. Divergence in (2) makes each fixed product tend to zero. Then send $N$ to infinity. Conversely a positive limit implies summability of $p_n$ since $\sum D_n<\infty$ by (1). For the reverse direction when $\sum p_n<\infty$, choose $N$ with every later $p_n<1/2$ and $A_N>0$. Dropping the additions now gives $A_m\ge A_N\prod_{n=N}^{m-1}(1-p_n)$ with a strictly positive limiting product. This completes (2), including possible empty lists.

The [rational replay](check_first_loss.py) uses the recurrence through depth 1200 and the preceding tail bound at $k=240$. The resulting strict upper bounds for $E_N$ are

| $N$ | Upper for **all future additions** |
|---:|---:|
| 10 | 0.547583493 |
| 64 | 0.006050464 |
| 128 | 0.000080852 |
| 256 | 0.000000029266 |
| 512 | 0.000000000000008760 |

These are amounts in the $1/x$ normalization. They do **not** bound old weight. The same replay scans all starts below 65536, enough through depth 10 since $F_{10}=15$. It checks each new height list against independently inverted parity words, 789 divisibility tests on old entries, and the meeting test using earliest visits from smaller integers. At depth 10 there are 961 height entries and 290 meeting entries. These are finite observations. A single permanent minimum would survive either selection rule.

The tests concern integer $3x+1$ paths. The inequality on the number of odd steps alone cannot rule out a cycle. In particular a $3x-1$ cycle can pass related prefix tests. It would fail the positive-map equations used to identify the loss positions. Neither comparison to fake paths nor the numerical size of (7) proves divergence in (2).

## 5. Restricting the required losses

The argument of [W2835 §5](https://research-crafter.com/p/collatz/docs/W2835) works here **including a possible cycle**. Write $r$ for selection depth and fix $0\le a<1/2$. In $D_n$ retain only starts satisfying
$$
             (1+r)^a 2^{\lambda r}< 1/A_n .                         \tag{9}
$$
Since $x<2^{F_r+1}<4\cdot3^r$, the left side controls $(1+r)^a x^{1-h}$ up to a fixed factor. For nonempty lists the sum of the discarded ratios is at most
$$
             \sum_{r\ge1}(1+r)^a 2^{\lambda r}B_r<\infty ,
$$
by the bound after (7), since each individual entry is lost at most once. Retain the convention on empty lists. Thus divergence for the retained losses alone is again equivalent to the full assertion. With $a=0$ this bounds the sizes to check at depth $n$ by $4 A_n^{-1/(1-h)}$. No uniform decay rate for $A_n$ follows from the cutoff.

An important distinction is that the loss of many **different** starts at large depths may still come from initial selections that themselves tend to infinity. If one minimum persisted, $A_n$ would stay bounded below and the allowed $r$ in (9) would be bounded above. The needed conclusion is about the original starts.
