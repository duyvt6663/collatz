# Even the full intervals can pass a long finite test

**Conditional obstruction for independent review under [N5011](EndpointBoxes.md).** Use [N5012](EndpointDeadline.md) and its stated inputs, the [affine family estimate](AffineFamilies.md) and [N3330](https://research-crafter.com/p/collatz/map?step=N3330). No failure assumption is made.

Use the notation of N5012. The shortcut map is $T$, $\tau$ is the first time at one, $\alpha=\log_2 3$ and $\rho=1-\alpha/2$. On a whole N4953 level take
$$
 h=2\lfloor\beta j/2\rfloor,\quad p=\lfloor\nu\sqrt j\rfloor,
 \quad n=j-\rho h-p,\quad G=p+1.
$$
Use one ternary class $b_j$ per level, chosen arbitrarily. Thus $X$ is uniform on one progression of stride $3^{3h/2}$ across $[2^n,2^{n+1})$ up to bounded endpoint shifts. Put $Y=3^G X-1$. Let $m$ be dyadic with $m\le j<2m$, $r=\lfloor\delta\sqrt m\rfloor$. Take $\beta,\nu>0$ fixed and sufficiently small as in N5012, then $\delta>0$ sufficiently small. Define the two full sets
$$
 \mathcal L=\{3^i(X+e)+b\},\qquad
 \mathcal H=\{3^{G+i}(X+e)+b\},
 \quad 0\le i\le r,\quad |e|,|b|\le2^r,
$$
using all integers in the indicated ranges.

## Result

For every fixed $C>0$, the following event has probability $\gg_C1$ for all large levels, uniformly in $b_j$.

* **Every** member of $\mathcal L$ genuinely reaches one, all on the **same first date**, at most $n/\rho-C\sqrt n$.
* **Every** member of $\mathcal H$ stays above $2^{\sqrt n}$ through $n/\rho+C\sqrt n$. All these trajectories have already joined one another by a small fixed fraction of $n$.
* With $V_i=3^iX$, over $0\le i\le G+r$ the total number of changes between successive $V_i$ and disagreements between $V_i,V_i-1$ as in [PowerRuns](PowerRuns.md) is bounded by a fixed constant $K$. This holds for permanent labels and simultaneously for **every** common hitting-time deadline.

For every fixed $0<\xi\le1$, one can also take $C=c_\xi\sqrt{\log\log n}$, for sufficiently small fixed $c_\xi>0$, with lower bound $\gg_\xi (\log n)^{-\xi}$. Here logs without a base are natural. The choices of $\delta,K$ can be made **before** $C$ or $\xi$.

Thus replacing failure throughout the original integer boxes by survival through these dates does not yield a summable upper over the levels with weight $1/j$, even with the true early successes. This concerns the full integer sets, one common ternary class per level and the bounded change count. It does not assert the larger high-proportion condition on exponentially long shifts, a lower bound after different ternary selections in every tile, or permanent failure anywhere.

## 1. First synchronize each set internally

Use $s=\lfloor\sigma n\rfloor$ as in N5012 §3. Fix $0<\sigma_0<\sigma/4$ sufficiently small, with $s_0=\lfloor\sigma_0 n\rfloor$. Through $s$ the low bits of $X$ are uniform up to exponentially small error. Define
$$
     D_t=G+K_t(Y)-K_t(X),\qquad H_t=K_t(Y)+K_t(X)-t.
$$
These are martingales in the fair experiment. Each increment in either one has size at most one, by odd lifting. Since $G/\sqrt n$ tends to a strictly positive constant, take $\sigma_0$ small enough that
$$
             G/2\le D_{s_0}\le2G,\qquad |H_{s_0}|\le\sqrt n          \tag{1}
$$
except with probability at most $1/8$, by the second moment bound.

Use [AffineFamilies (1)](AffineFamilies.md) separately on the two sets at $s_0$. For the first use variable $X$, for the second $3^G X$, also uniform modulo $2^{s_0}$. Each family has exponent span $r$, size at most $(r+1)(2^{r+1}+1)^2$, and offsets with log size $O(G+r+1)$. Thus the probability of more than one distinct form on either side is
$$
               O\left(\frac{1+r+\sqrt{(G+r+1)(r+1)}}{\sqrt{s_0}}\right).
$$
For large $j$ this is below $1/8$ by taking $\delta$ sufficiently small after $\sigma_0$. The required time lower bound in that estimate holds since $G+r=O(\sqrt n)$. The two sets include $X$ and $Y$ respectively.

For each comparison $V_i,V_{i+1}$ or $V_i,V_i-1$, N3330 with gap and offset $(1,0)$ or $(0,-1)$ bounds the probability of no aligned meeting by $s_0$ by $O(1/\sqrt{s_0})$. Thus the expected number of unaligned comparisons by $s_0$ is $O((G+r+1)/\sqrt{s_0})=O(1)$. Choose $K$ sufficiently large so more than $K$ occur with probability at most $1/8$. All involved integers stay above $2^{\sqrt n}$ through $s_0$ even by the crude halving bound. Hence a comparison aligned by then has equal first-hit dates, including infinity.

All these tests use only the first $s_0$ bits, since at equal adjusted counts the dependence on the high quotient cancels. A fixed positive fraction of prefixes therefore meets all requirements, in advance of any rare clock event.

## 2. Use fresh signs after synchronization

Fix any retained prefix. From this point the two-stream argument of [N5012 §3](EndpointDeadline.md#3-force-opposite-count-deviations-before-using-the-two-marginal-bounds) applies with fresh bits. Here are details of the uniformity. The initial gap is now an integer $d=D_{s_0}\in[G/2,2G]$, the offset is arbitrary and the sum stream starts in $[-\sqrt n,\sqrt n]$. On parity disagreement $D$ moves by a fresh fair sign. On agreement $H$ moves by a fresh fair sign. These signs may be taken from two independent streams. While $D$ is positive, at least $v=\lfloor(s-s_0)/1000\rfloor$ difference moves occur outside probability $o(n^{-1/2})$. Indeed the [clock bound](LongSeparation.md#both-streams-are-used-at-a-linear-rate) is uniform in the offset and the starting point, using powers of two up to $d+8v=O(v)$ in the visit bound.

For $B$ sufficiently large and fixed, or $B=B_*+b\sqrt{\log\log n}$ with small $b>0$, have the difference walk stay positive through move $v$ and end in $[B+4,B+6]\sqrt n$. The reflection formula gives a probability at least $c_1\exp(-c_2(B+6)^2)$, uniformly in the retained prefix. At an admissible endpoint $z$ the reflected binomial mass divided by the direct one is at most $\exp(-c zd/v)$ by successive binomial ratios. The direct mass is at least a constant times $v^{-1/2}\exp(-c_2(B+6)^2)$ by Stirling, since $v\asymp n$ and the deviations are $o(v)$. Sum over the admissible endpoints. Require all changes afterwards up to move $s-s_0$ to have magnitude at most $3\sqrt n$ from that endpoint. Independently bound the entire sum stream's changes from its start by $3\sqrt n$. Both requirements cost only a constant factor by the maximal inequality. Remove the clock exceptions. This gives
$$
             D_s\in[B,B+10]\sqrt n,\qquad |H_s|\le4\sqrt n            \tag{2}
$$
at the same lower order. For the growing choice this is $\gg_\xi (\log n)^{-\xi}$ by taking $b$ sufficiently small.

## 3. One pair of marginal estimates suffices

Given the full prefix through $s$, use [N5012 §4](EndpointDeadline.md#4-one-arm-finishes-and-the-other-remains-high) on just $X,Y$. Indeed (2) gives the same two log scales as there, with the first centered deviation at most $-B/2+O(1)$ and the second at least $B/2-O(1)$. The bound four in place of three in the centered sum only changes the fixed constants. The retained words are selected without looking at the high quotient. Each arm separately has the requisite one-progression law. Thus for large fixed $B$ in terms of $C$, or for large $B_*$ and $c_\xi<\alpha b/(4\rho)$ in the growing case, conditional probability bounded below gives
$$
       \tau(X)\le n/\rho-C\sqrt n,\qquad
       T^t Y>2^{\sqrt n}\quad (0\le t\le n/\rho+C\sqrt n).
$$
Transfer to the two complete sets by the internal meetings at $s_0$. This proves the result without needing independence of the two trajectories.
