# One sparse row recovers the full limit at every sufficiently late scale

**Written argument for review.** The list in [Second suffix](Second-suffix.md) can be used to recover the full limiting mass with only scalar queries **at the final date**. There are no record weights or time averages in the resulting statistic. The key is to advance sampled targets to the same final date before evaluating the inverse maxima.

## 1. Terminal targets

Use $T$, $V_n$ and $Q_n=\sum_{y\le3^n}V_n(y)$ as in [Suffix records](Suffix-records.md). Let $C_n$ be either the original list there or the two-suffix list, using $\eta=10^{-7}$. At horizon $N$ let $L=\lceil\sqrt{N}\rceil$ and form the set

$$
 D_N=\{T^{N-n}y:L\le n\le N,\ y\in C_n,\ y>n\}.
$$

Use each terminal value once. Every target is at most $3^N$ since $T$ maps $[1,3^n]$ into $[1,3^{n+1}]$. For $Y\in D_N$ let $B_N(Y)$ be the maximum of the sampled $V_n(y)$ reaching $Y$ in this definition. Then

$$
 \boxed{\lim_{N\to\infty}\sum_{Y\in D_N}V_N(Y)
       =\lim_{N\to\infty}\sum_{Y\in D_N}B_N(Y)
       =\lim_{N\to\infty}Q_N.}
$$

The first sum needs no inverse queries before date $N$. The second needs only the scalar values of the samples. Both limits also hold with the retained rows of [N2795 §4](https://research-crafter.com/p/collatz/map?step=N2795), taking deleted entries to be zero and preserving all original comparisons.

With the two-suffix rule, generating $D_N$ takes $O(2^{0.1357N})$ bit operations since the polynomial cost of advancing and sorting is absorbed by the gap from $0.13569$ to $0.1357$. The cost of evaluating each inverse query is separate. This method now uses up to $N-L$ forward steps from a sampled target. The lower cutoff $y>n$ ensures those initial target values tend to infinity, though intermediary states may be smaller. Unrestricted forward sampling of small starts can use much shorter lists.

The exponent above describes this particular sampling rule. With nearly a full
horizon of forward steps allowed, use samples at dates between $\lceil\sqrt{M}\rceil$
and $M$ for any $M=M(N)\to\infty$ with $M\le N$, then advance them to $N$. The same
coverage argument gives $O(2^{0.1357M})$ final queries for the first sum.
This is a query count only. The forward work now depends on $N$. The two-suffix
bound in the earlier note is useful when forward propagation during list
construction must stay below $0.31n$.

## 2. Every escaping start contributes in every late window

Fix an escaping start $x$ and put $y_n=T^nx$. Write $M_n$ for the running maximum of $K_i(x)/i+\eta H_i$ over $1\le i\le n$, where $H_i=\sum_{s\le i}1/s$. We have

$$
 M_N-M_{L-1}\ge\eta(H_N-H_{L-1})-1\longrightarrow\infty.
$$

Each positive increment at $n>1$ is at most $(1+\eta)/n$, and every sufficiently late positive increment gives $y_n\in C_n$ by the record argument. Moreover

$$
 \sum_{\{n:y_n\le n\}}1/n\le\sum_{n\ge1}1/y_n<\infty
$$

by distinctness and the band count of [Escape mass, §5](Escape-mass.md#5-exactly-what-is-still-needed). Discarded dates therefore cannot account for the gain on $[L,N]$. For every sufficiently large $N$ at least one sample gives $Y=T^Nx$.

This observation already proves the first limit. In the [Lean verification](Verification.md),
`record_alignment` proves the general implication given the window gain and
eligibility hypotheses. The specific combinatorial construction of $C_n$ is a
written argument. Restrict the full row temporarily to targets reached from some $x\le X$. Every escaping start on this finite list eventually has its target included. Each bounded start has row weight tending to zero by [Suffix records, §3](Suffix-records.md#3-recovering-the-full-limit). The remaining targets have total mass tending uniformly to zero as $X\to\infty$ by [N2782 §3, (5)](https://research-crafter.com/p/collatz/map?step=N2782). The omitted retained mass obeys the same bound since it is a sub-sum.

For the second limit, the lower bound follows by the same finite-list argument. For each represented escaping class under equal-date meeting, the weight on its path converges, and sufficiently late samples have that same limit along the class. Different classes have distinct terminal keys. In the retained case use instead the component minima through a corrected-height cutoff as in N2795. Their selected paths are eventually retained, and the remaining mass is uniformly small by N2795 (5).

## 3. A finite upper bound for arbitrary samples

Write $A_t$ for either row on $[1,3^t]$, $Q_t^A$ for its total and $P$ for the operation of taking the maximum over parents in the previous box, with empty maximum zero. Define

$$
 E_t=\sum_{Y\le3^{t+1}}(A_{t+1}(Y)-(P A_t)(Y))_+.
$$

This quantity has a summable bound $E_t\le10\cdot2^{-t/36}$. Indeed every maximizing parent inside the previous box supplies a weight at least as large as its child's. For the retained row that parent also passes the previous date comparisons. Otherwise a competing history through date $2t$ could be extended by the same step and would beat or tie the retained child at a different date through $2(t+1)$. The only positive excess thus comes from parents outside the box. Their full weight is at most $5a_t\le10\cdot2^{-t/36}$ by [N2782 §2](https://research-crafter.com/p/collatz/map?step=N2782).

Begin $U_L=A_L$ and set $U_{t+1}=\max(A_{t+1},P U_t)$ pointwise. Each parent goes to only one child, so $\sum P U_t\le\sum U_t$. Since $U_t\ge A_t$, the new excess is at most $E_t$. Iterating gives

$$
 \sum_{Y\in D_N} B_N(Y)\le \sum_Y U_N(Y)
 \le Q_L^A + 10\frac{2^{-L/36}}{1-2^{-1/36}}.
$$

The inequality works for arbitrary sampled sets in the boxes and does not need record counts. Since $L\to\infty$, it supplies the remaining upper bound.

The unresolved step is to show that either sparse statistic tends to zero, even along a subsequence. The convergence proved here alone does not supply that step.
