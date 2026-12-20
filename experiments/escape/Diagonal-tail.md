# The critical moment at the binary cutoff

**Written argument for independent review.** The threshold for [N2795](https://research-crafter.com/p/collatz/map?step=N2795) at corrected height $2^n$ is $\beta=H_2(1/\log_2 3)=0.949955527\ldots$. This threshold is smaller than the one for the [full destination box](Filtered-row.md). We also obtain the sharp logarithm in the uniform error at the threshold. The proof uses the upper estimate of [N2723 (1)](https://research-crafter.com/p/collatz/map?step=N2723). Its constants and the onset of the estimates are ineffective.

## 1. Three finite lists

Use the positive shortcut map $T$, halving an even input and taking an odd input $x$ to $(3x+1)/2$. A path of length $n$ has multiplier $P_n(x)=3^{K_n(x)}/2^n$ with $K_n(x)$ odd inputs, and corrected height $H_n(x)=T^n x/P_n(x)$. Take $n\ge1$. Each list below has at most one entry at a given start $x$. Write $h$ for the height of an entry.

* **Corrected.** At each destination choose the smallest starting value maximizing the multiplier at date $n$. Require that multiplier to beat every path to that destination at any other date from 0 through $2n$. Use $h=H_n(x)$.
* **First arrival.** Require $x$ to be the least positive start reaching $T^n x$ through date $2n$, with its first visit at date $n$. Use $h=x$.
* **No earlier meeting.** Require no repetition through date $n$ and no meeting with any smaller positive start when both paths run through date $n$. Use $h=x$.

In all three cases retain only $h\le 2^n$. Put $Z_{n,p}=\sum h^{-p}$ for $p\ge0$. In the corrected case this is exactly $V_{n,p}(2^n)$ in N2795. Put $\delta=1-\beta$.

$$
\begin{aligned}
 0\le p<\beta:\quad&
 Z_{n,p}\asymp_p 2^{(\beta-p)n}(1+n)^{-3/2},\\
 p\ge\beta:\quad&
 Z_{n,p}\ \text{has finite total variation and converges}.
\end{aligned}
$$

The limit in the second line sums one term per escaping component, meaning paths that eventually meet, possibly at different dates. For the corrected list this term is $m_C^{-p}$ where $m_C=\min_{x\in C}\lim_j H_j(x)$. For the ordinary lists it is $a_C^{-p}$ where $a_C=\min C$.

For each of the three lists the reciprocal-power weight above a height threshold $X$ satisfies

$$
 \boxed{\displaystyle
 \sup_{n\ge1}\sum_{X<h\le2^n} h^{-p}
 \asymp_p X^{\beta-p}(1+\log X)^{-3/2}
 \qquad(p\ge\beta,\ X\to\infty).} \tag{1}
$$

At $p=\beta$ this improves the upper estimate $(1+\log X)^{-1/2}$ of N2795 (4) by a full logarithm. Here the error is for **one date at a time**, uniformly in that date. Section 4 explains why counting the union across dates gives a different answer.

## 2. An extra factor for old height bands

Each selected start $x$ has $x\le h$ and $T^i x>x$ for every $1\le i\le n$. For the corrected list, a prefix with multiplier below one could be deleted to improve the path at a shorter date. A positive-length prefix cannot have multiplier one. For the other lists, reaching a smaller integer or returning to the start contradicts the selection rule.

Write $N_{k,n}$ for the number of entries with $2^{k-1}<h\le2^k$, $0\le k\le n$. Use the [delayed ascent bound](Diagonal-input.md) in §1, equation (2), with the roles of date and interval exponent now played by $k$ and with delay $\min(n-k,\lfloor\rho k\rfloor)$. Longer survival implies survival through this earlier date. For some absolute $\lambda>0$,

$$
 N_{k,n}\ll 2^{\beta k}(1+k)^{-3/2} 2^{-\lambda\min(n-k,k)}. \tag{2}
$$

Indeed one may take $\lambda=(\delta/2)\min(1,\rho)$ and absorb rounding and bounded $k$ into the constant. This use of a delayed test is crucial at the critical power.

For a lower bound take $Y=2^n$ in [the simultaneous construction](Diagonal-input.md). For some constant $c>0$ we get
$\gg 2^{\beta n}(1+n)^{-3/2}$ distinct starts with $c2^n<x\le h\le 2^n$ in all three lists. To check the first-arrival condition, the construction excludes smaller starts through at least $2n$ and excludes repeats of the chosen path through $n$.

## 3. One date and the limit

For $p<\beta$, summing (2) with the last factor replaced by one gives the upper bound. The exponentially increasing factor $2^{(\beta-p)k}$ makes the last bands dominant, as follows by splitting at $n/2$. The simultaneous construction gives the lower bound.

For $p=\beta$ put $b=\lfloor\log_2 X\rfloor$. The left side of (1) at any given date is bounded by a constant times

$$
 \sum_{b<k\le n}(1+k)^{-3/2}2^{-\lambda\min(n-k,k)}
 \ll (1+b)^{-3/2}.
$$

The terms with $k\le n/2$ have a geometric factor in $k$, the others a geometric factor in $n-k$. For $p>\beta$ multiply this estimate by $X^{\beta-p}$. Conversely choose the first $n$ with $c2^n>X$ and use the lower bound of §2. Since $2^n\asymp X$, this proves (1).

At fixed cutoff $X$, the lists before imposing the binary cutoff decrease by inclusion. For the no-meeting test this is immediate. For first arrival, a smaller rival or earlier visit can be continued by one step to contradict selection at the next date. For the corrected test, continue a defeating competitor by the same step. The allowed duration increases by two, and the multiplier ratio at a common destination is unchanged. Ties at a fixed date keep the least start. The corrected height can only increase, so old entries only lose weight or disappear. These are precisely the mechanisms formalized for finite lists in [Trace](../../Collatz/Escape/Trace.lean), [Origin](../../Collatz/Escape/Origin.lean) and [Height](../../Collatz/Escape/Height.lean).

The ordinary lists at fixed $X$ stabilize to the ordinary minima of escaping components through $X$. Repetitions and meetings with smaller starts have finite witnesses. In the corrected case the permanent selected starts are the least minimizers of the limiting corrected height, one per escaping component by [Best](../../Collatz/Escape/Best.lean). Bounded paths have limiting score zero. On escaping paths the limiting score is positive, so the height limit is finite. At fixed $X$ a limiting height exactly $X$ is included. The uniform tail (1) now identifies all the stated limits by first fixing $X$ and then increasing it.

When the cutoff doubles at step $n$, a positive increment in the total mass can be no larger than the weight in the new band. This is $O_p(2^{(\beta-p)n}(1+n)^{-3/2})$ by (2). It is summable for $p\ge\beta$. Nonnegativity bounds cumulative decreases by cumulative increases plus the initial value. This proves finite total variation.

## 4. What changes if all dates are pooled?

For each list separately let $E$ be the set of starts selected at least once with the binary cutoff in place. Count a given start just once. Then

$$
 \sum_{\substack{x\in E\\x>X}}x^{-p}\asymp_p
 \begin{cases}
 X^{\beta-p}(1+\log X)^{-3/2},&p>\beta,\\
 (1+\log X)^{-1/2},&p=\beta .
 \end{cases} \tag{3}
$$

For $p<\beta$ the series diverges. Indeed any start in $(2^{k-1},2^k]$ appears only at dates $n\ge k$, so it ascends strictly through $k$. The [delayed ascent estimate](Diagonal-input.md), equation (2) at delay zero, applied to starts in $[1,2^k]$, bounds the number by $O(2^{\beta k}(1+k)^{-3/2})$. Sum over $k$. For the lower estimate take dates in an arithmetic progression of fixed gap $r$ with $c2^r>1$, starting at the first $n$ with $c2^n>X$. The intervals $(c2^n,2^n]$ are disjoint and each supplies the lower count in §2. Summing along that progression proves (3) and divergence below the threshold.

In particular an argument based only on the sum over all past and future selected starts loses a logarithm at $p=\beta$. The longer survival required of small starts at a single late date removes that loss in (1).

## 5. What this rules out

Even if no path escapes, testing the first $n$ steps from all starts through $2^n$ leaves order $2^{\beta n}(1+n)^{-3/2}$ candidates. The lower construction survives even when smaller rivals run through exponentially many dates. Any approach that relies on emptying this entire list must let the candidate paths themselves run longer. Neither (1) nor (3) decides the behavior of the remaining small starts over arbitrarily long times.
