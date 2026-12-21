# How many starts can survive one depth?

**Partial answer for [N4364](https://research-crafter.com/p/collatz/map?step=N4364).** Use A on odd inputs, $x\mapsto(3x-1)/2$, and B on multiples of eight, $x\mapsto9x/8$. No other input can step. Count the $x\equiv9\pmod{18}$ in $(K,K^{8/5}]$ completing $n$ rows. Call this count $C(K,n)$.

The [written Fourier argument](Fourier.md) gives the following upper bound at a single depth for **every** large $K$. Write $X=\lceil K^{8/5}\rceil$, $\lambda>1$ for the root of $\lambda^3=\lambda^2+1$ and $\delta=\log_2\lambda$.
$$
 C(K,\lceil c_0\log_2 X\rceil)\ll K^{(8/5)(\delta-\epsilon)}
 \qquad(c_0>1,\quad\epsilon>0\ \text{absolute}).
$$
The elementary exponent of $K$ is $(8/5)\delta\approx0.88234$. Our improvement is too small to appear at this precision. The required bounded count at some depth for arbitrarily large $K$ is **still open**. These results concern the restricted shortcut blocks $1$ and $110$.

## Finite upper and lower bounds in Lean

Write $r$ for the number of initial candidates in the interval, before testing the map. For $K\ge1$ this is
$$
 r=\left\lfloor\frac{\lfloor K^{8/5}\rfloor+9}{18}\right\rfloor-
   \left\lfloor\frac{K+9}{18}\right\rfloor .
$$
Every candidate $9+18t$ has first row A and reaches $13+27t$. Hence we have $r$ consecutive terms of a progression of odd stride. From this point let $n$ count the **additional** rows.

For any odd stride $s$ and initial term $x$, on the indices $0\le i<r$ of $x+si$ the A choice costs one binary digit and restricts $i$ to one class modulo two. B costs three and restricts $i$ to one class modulo eight. The two new strides are $3s,9s$. [Counts.lean](Relaunch/Counts.lean) gives the exact finite split in `count_split` and these consequences.

* If $r\le2^d$ and $n\ge d$, then $C(K,n+1)\le U_d$, where $U_0=1$ and $U_{d+1}=U_d+U_{\max(0,d-2)}$. This is `return_upper`. The growth is $O(\lambda^d)$ by induction using the polynomial for $\lambda$.
* If $r\ge2^{n+2k}$, then $C(K,n+1)\ge G(n,k)$. Lean's `return_lower` uses $G(0,k)=4^k$, $G(n,0)=1$ and $G(n+1,k+1)=G(n,k+1)+G(n,k)$. On paper this is $\sum_{j=0}^{\min(k,n)}\binom nj4^{k-j}$ by Pascal's identity. Every $n$-row word with $j\le k$ letters B has exactly $4^{k-j}$ starts in a full block of size $2^{n+2k}$.
* In particular $C(K,n+1)\ge n+4$ whenever $r\ge2^{n+2}$, by `early_obstruction`. If $d=\lfloor\log_2 r\rfloor\ge2$, at least $d+2$ starts survive $d-1$ ordinary rows. So along any unbounded sequence of $K$ with a fixed upper bound at a chosen depth, that depth must eventually be at least $d$.

[Phases.lean](Relaunch/Phases.lean) verifies the integer reconstruction lemmas used for the strict improvement. The Fourier cancellation, entropy and asymptotic estimates are written proofs for review.

## Five finite intervals

For $K=2^{5j}$ the upper endpoint is exactly $2^{8j}$. [The count script](check_intervals.py) follows both subprogressions until each is empty or has one member, then follows that member directly. It also compares every depth to direct enumeration for $j\le3$. Depth zero counts all $r$ candidates. The last nonempty column is at one row before the first empty depth.

| $j$ | $r$ | $d$ | $C(K,d-1)$ | $C(K,d+2)$ | Last nonempty count | First empty depth |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 12 | 3 | 7 | 2 | 1 | 7 |
| 2 | 3,584 | 11 | 53 | 14 | 1 | 22 |
| 3 | 930,248 | 19 | 320 | 69 | 2 | 30 |
| 4 | 238,551,040 | 27 | 1,881 | 476 | 1 | 45 |
| 5 | 61,082,115,186 | 35 | 11,137 | 2,738 | 1 | 52 |

These are exact depth profiles in sample intervals inside the [previously tested range](Records.md). The last example illustrates why an estimate permitting just one input can miss the first empty depth. No extrapolation from this table is used.

## What a single counterexample would force

The [original interval argument](Bands.md) proves that a single permanent path would make $\inf_n C(K,n)\to\infty$. We can impose additional requirements on those witnesses.

1. **They have a long past.** The [reverse estimate](Reverse.md) bounds the number of possible points with such a past by $O(X^{\log_3\varphi-\epsilon_-})$, where $\varphi=(1+\sqrt5)/2$. It also explains why excluding almost every offset between the two tests still permits offset zero.
2. **They fit one short list.** By the [weighted test](Weights.md) there would be a last return $y$ in each interval. All earlier returns on this path are among $O((\log K)^2)$ candidates obtained by rounding $y(2/3)^a(8/9)^b$. [Lean](Relaunch/Anchor.lean) proves both rounding identities for any finite segment. Even after ignoring any interval $[R,RK^{3/320}]$, the number of witnesses on that list must tend to infinity.
3. **There are few scales with few returns.** The [quantitative argument](Quantitative.md) limits the number of separated scales with at most $D$ returns by an explicit exponential function of $D$, independent of the path. This permits a slowly growing upper bound if it holds on sufficiently many scales.

Thus one sufficient remaining task is to bound the number of live entries **per list** after the allowed deletion, uniformly in possible last returns, at one depth for each of arbitrarily large $K$. Neither of the power bounds controls this maximum by a constant.
