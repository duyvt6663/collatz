# Summable parity frequencies on a much longer range

**Written proof for independent review.** At every sufficiently large length $n$ we give an upper for the **sum** of the errors up to frequency $2^L$. At the critical odd probability we allow $L=2^{c\log n/\log\log n}$, which eventually exceeds every fixed power of $\log n$. At the fair probability we can use $L=n^c$ by pairing near the beginning. Both estimates apply to the pair data and real factors of [N5944](PhaseChanges.md).

The proof uses [SignedEnergy](SignedEnergy.md), the finite comparison and scale count of [PhaseChanges §§2–3](PhaseChanges.md) and, in the first case, a two-factor estimate for 2-adic logarithms due to Yu. It does not use the Subspace Theorem. The bounds are asymptotic. We have made no attempt to optimize $c$ or to give a practical threshold for $n$.

## 1. The estimate

Use binary logs and put $\alpha=\log 3$. Fix
$$
 0<\tau<\sigma<1,\qquad 0<d<1/2,\qquad D\ge0 .
$$
Give the letters of a specified even-length segment independent Bernoulli law with mean $\rho\in[d,1-d]$. All exterior letters are fixed arbitrarily. The inverse input residue and the odd counts for $T(2x)=x$, $T(2x+1)=3x+2$ are
$$
 X=\left[-\sum_{i=0}^{n-1} w_i 2^i 3^{-K_i-1}\right]_{2^n},\qquad
                   K_i=\sum_{l<i}w_l.
$$
Reveal the counts in the consecutive disjoint pairs in the free segment and call the data $g$. Given $g$, allow a product $F$ of real factors bounded by one in absolute value on the remaining fair orientations. Two orientations are adjacent if some factor uses both. Require maximum degree at most $D$. The factors can be chosen after seeing $g$. For any positive odd $q\le2^{n^\tau}$ set
$$
 Y_q=[q^{-1}X]_{2^n}/2^n,\qquad
 R(v,q)=\sum_g\Pr(g)\sup_F
            |\mathbb E[F\exp(2\pi\mathrm i v Y_q)\mid g]|.
$$
Here square brackets use least nonnegative representatives. Consider two choices of the segment.

| Case | Free segment of even length $m\ge n^\sigma$ | $s=s(n)$ |
|---|---|---|
| A | final $m$ letters, any allowed $\rho$ | $\log n/\log\log n$ |
| B | first $m$ letters, $\alpha\rho\le1-\beta$ for fixed $\beta>0$ | $\log n$ |

There are constants $c_0,c_1>0$, depending only on the fixed parameters, such that **for every large length** in either case, with $L=\lfloor2^{c_0s}\rfloor$,
$$
 \boxed{\displaystyle
      \sum_{1\le v\le 2^L} R(v,q)
                       \le 2^{-c_1 s\log n}.}                         \tag{1}
$$
The modulus is fixed before the sum over $g$ and the bound is uniform in it. Choose $c_0<\tau/2$ throughout. We can also specify the total of the free segment at density $\rho$ with the uniform law. In that case pay at most $m+1$ to condition on a binomial mode, decreasing $c_1$. The total is already part of $g$.

## 2. The block requirements

Use the pair boundaries and centered representatives of PhaseChanges (3),
$$
 f=2v,\quad z_i\equiv f q^{-1}3^{-K_i-1}\pmod{2^{n-i}},\quad
 y_i=z_i/2^{n-i}\in[-1/2,1/2),\quad A_i=q3^{K_i+1}z_i.
$$
For any fixed word of pair counts, $y_i\bmod1$ is a linear circle coordinate of $v$. A change counts a transition $A_i\ne A_{i+2}$. We will use
$$
    3^{K_{i+2}-K_i}y_{i+2}-4y_i\in\mathbb Z.                           \tag{2}
$$
If both norms are smaller than $1/14$ the integer vanishes and the two lifts are equal. In particular a string of pair starts with no such large norm has a constant lift there.

By swapping mixed orientations as in [PhaseChanges §6](PhaseChanges.md), with $M_i$ indicating a mixed pair, for some $u=u(D)>0$,
$$
 \sup_F|\mathbb E[F\exp(2\pi\mathrm i vY_q)\mid g]|
          \le\exp\left(-u\sum_i M_i |y_i|^2\right).                    \tag{3}
$$
Indeed color the interaction graph greedily with $D+1$ colors, using the integer part of $D$ if necessary. A color class carries at least $1/(D+1)$ of the squared weight on mixed pairs. Condition on the other orientations. By the real two-point bound there, the absolute factor on a chosen orientation is at most $\cos(\pi |y_i|/2)$ because the doubled phase difference is $y_i\bmod1$. Use $\cos t\le\exp(-t^2/2)$ for $0\le t\le\pi/4$. The sum in (3) may be restricted to any subset of the pairs.

We give two constructions of $J_*\asymp s$ disjoint consecutive blocks in chronological order. Choose fixed $\tau<r_0<r_1<\sigma$. Each block has a scale $H$ between $n^{r_0}$ and $n^{r_1}$ and length comparable with $H$. It contains an initial buffer followed by a group and two end strips in that group. Buffer and end strips each have length at least $H^{9/10}$ for large $n$. All boundaries are between pairs. Use only **pair starts** in the strips. We need the following properties.

1. With an initial count condition before the first block and a local condition on each block, the probability that any condition fails is $O(\exp(-n^\zeta))$ for some fixed $\zeta>0$. A local condition uses just that block's counts and the incoming count. The initial condition uses only earlier letters.
2. Whenever the indicated initial and local conditions hold, **there is no agreement of lifts** between a start in the left strip and one in the right strip for any $0<|v|\le 2^L$. The assertion on each block uses only the initial condition, the incoming count and its own local condition. Consequently the coordinates at starts of that block separate **all** of $\{0,\ldots,2^L\}$ at distance $1/14$. Apply (2) to each nonzero difference.

We can reduce $c_0$ later without affecting either construction.

## 3. Producing the blocks

**A.** Let $R=\lceil(\log n)^2\rceil$. Use scales $2\lceil n^{r_0}\rceil R^j$, from $j=0$ through the last with scale at most $n^{r_1}$. Each adjacent pair $h,H=Rh$ gives the block $[n-H,n-h)$. Use them beginning with the largest $H$. There are $\asymp s$ blocks. Take the first $h$ letters of a block for its buffer, and the next and last $h$ letters for the two strips. Here $h\ge H^{9/10}$ eventually.

The free part before the first block has length at least $n^\sigma/2$ for large $n$. Require at least $d n^\sigma/4$ ones there. The lower tail has the required exponential bound. No further local condition is needed.

Suppose $A_l=A_r$ at starts in the two strips. By their positions,
$$
       2^{n-l}\mid 3^{K_r+1}qz_r-f,\qquad
       n-l\ge H-2h,\qquad |z_r|\le2^{2h}.                            \tag{4}
$$
If $z_r=0$ this is impossible by the size of $f$. Otherwise $3^{K_r+1}qz_r\ne f$ since $K_r\ge d n^\sigma/4$ and $\log|f|\le L+1$.

The following consequence of [Yu's estimate in Bugeaud, Theorem G](https://www.birs.ca/workshops/2012/12ss131/files/bugeaud_LFL.pdf#page=6) suffices for nonzero integers $U,f$, $1\le k\le n+1$, $3^k U\ne f$,
$$
       \nu_2(3^k U-f)
         \ll (1+\log\max(|U|,|f|))\log(2+n).                         \tag{5}
$$
Apply the theorem with rational numbers $3,U/f$, exponents $k,1$, prime two and degree one, adding $\nu_2(f)$ for the original difference. The logarithmic height of the second rational is at most $\log\max(|U|,|f|)$ in binary units. If $U/f=\pm3^j$ for integral $j$, including $U=f$, the same bound follows directly. For $k+j\ne0$ use $\nu_2(3^t\pm1)\le 2+\nu_2(t)$ for positive $t=|k+j|$ by factoring successive differences of squares, with odd denominator harmless. For $k+j=0$ only the nonzero difference is needed. One can also treat $k=1$ by size alone.

In (4), $\log\max(|qz_r|,|f|)\le 2h+n^\tau+1$. The upper (5) is $o(H)$ uniformly, since $H/h=R$ and $h\ge n^{r_0}$. This contradicts (4).

**B.** We can assume $0<\beta<1$. Use the same sequence of scales with a **fixed** large integer $R>32/\beta$. This time use blocks $[h,H)$ in increasing order. The first $h$ letters of each are the buffer, the next and last $h$ the two strips. Before the first block require at least $d h_{\min}/2$ ones, where $h_{\min}$ is the smallest scale. In each block require a count at most $(\rho+\beta/(4\alpha))(H-h)$. All failures cost $O(\exp(-n^\zeta))$ in total for some $\zeta>0$ by binomial tails.

At a left start $l<3h$, $K_l$ exceeds $\log|f|$ for large $n$. Hence $A_l\ne f$ by divisibility by $3^{K_l+1}$. Its congruence gives $|A_l|\ge 2^{n-3h}-|f|$. At a right start $r\ge H-h$ we have $K_r\le h+(\rho+\beta/(4\alpha))H$, so
$$
              |A_r|\le 2^{n-3\beta H/4+(1+\alpha)h+n^\tau+\alpha}.
$$
This is strictly smaller than the left lower for large $n$. This construction uses no logarithmic form estimate.

## 4. A bound at one frequency on the later blocks

Keep a final string of $J_2\ge J_*/2$ blocks. For any nonzero $|v|\le2^L$, uniformly in the earlier data satisfying the initial condition,
$$
       \mathbb E\left[{\bf1}_{\text{local conditions}}
            \exp\left(-u\sum_{\rm later} M_i |y_i|^2\right)
                        \,\middle|\,\text{earlier data}\right]
                           \ll 2^{-b J_2\log n}                      \tag{6}
$$
for some $b>0$. We give the details of the estimate with varying block sizes.

In one block call the group regular if every interval of pair boundaries of length at least $H^{1/20}$ in it has density of ones at least $d/2$. Also require the buffer count within $H^{2/3}$ of its mean. Failure costs $O(\exp(-H^{c'}))$ for some absolute $c'>0$, by binomial tails on at most $O(H^2)$ intervals. Call the group sparse when it has at most $\kappa\log H$ changes, for a sufficiently small $\kappa=\kappa(d)>0$.

On a fixed regular group the count in [PhaseChanges §3](PhaseChanges.md) gives $O(H^{1/4})$ possible earlier odd counts in the allowed range that make the group sparse **without agreement between strips**. To see the precise scale adjustment, use $H$ throughout that counting proof in the regularity threshold, the diameter $2H^{2/3}$, the bound on changes, and the first and last scale indices. The modulus in the lift is still $2^{n-i}$, since the two-change comparison (5) there depends only on differences of positions. A sparse path has a constant stretch of length $\gg H^{9/10}/(1+\log H)$ on pair starts in each strip. Its odd count increase exceeds $2H^{2/3}$ by regularity. Thus the common endpoints for the least earlier count transfer to all the others. The argument after that uses only the two-change comparison, the regularity and the diameter bound $H$ for the points (count, last date). It allows the group to end at its last pair start.

Condition on all the past before the buffer. Expose the group's internal counts first. The buffer is independent and its maximum count atom is $O(H^{-9/20})$ by its length and the binomial formula. Since agreement is excluded on the local condition, the conditional probability of **sparsity and the local condition** is therefore $O(H^{-1/5})$, including the regularity errors. We bound an intersection in the original law. There is no conditioning on any future local condition.

By successive conditioning and summing over at most $2^{J_2}$ subsets, the probability that all local conditions hold and at least half the later groups are sparse is at most $2^{-\Omega(J_2\log n)}$. Otherwise, on the local conditions, at least a constant times $J_2\log n$ changes occur between pair starts. By (2) each change has an incident start with $|y_i|\ge1/14$, and each start covers at most two changes. Thus $\sum_{\rm later}|y_i|^2\gg J_2\log n$. Use (5) of SignedEnergy with $p_0=2d(1-d)$ and Cauchy–Schwarz on this event as in its §2. This proves (6), with constants independent of the split into earlier and later blocks.

## 5. Summing the frequencies

Take $J_1=\lfloor\epsilon J_*\rfloor$ blocks first and $J_2=J_*-J_1$ after them, where $\epsilon>0$ is so small that $J_1\log(n+1)\le (b/2)J_2\log n$ for large $n$. Use (3) on these blocks. The initial and local failures cost at most $O(2^L\exp(-n^\zeta))$ after summing, negligible after decreasing $c_0$ so that $L=o(n^\zeta)$.

Given the entire history through the first $J_1$ blocks, (6) applies uniformly at each frequency to the rest. All the factors for the first blocks in the upper (3) are already determined. On those first blocks apply (4) of [SignedEnergy](SignedEnergy.md) with $\mathcal V=\{1,\ldots,2^L\}$ and $V=2^L$. Each incoming $K_i$ uses just the prescribed earlier totals and the data before the first block. Section 3 separated all the required differences on each good block. We can arrange $\log(2V+1)\le2^{cJ_1}$ since $J_1\gg s$, by decreasing $c_0$ once more. The estimate for the sum is then
$$
                \ll (n+1)^{J_1}2^{-bJ_2\log n}
                               +2^L\exp(-n^\zeta).
$$
This proves (1). Only the data at the start of the blocks have been fixed when using the sum estimate. The product upper (3) was taken **before** discarding any future pairs, so arbitrary dependence of the test on $g$ creates no independence assumption.

## 6. What (1) measures in an interval

For each allowed $q$ put $\mathcal D(g)=\sum_{1\le v\le 2^L}\sup_F|\mathbb E[F e(vY_q)\mid g]|$ where $e(t)=\exp(2\pi\mathrm i t)$. Its expectation is bounded by (1). For any event $E$ with allowed indicator and any circular interval $I$ of length at most $T$, where $2^{-L/4}\le T\le1$,
$$
 \left|\Pr(Y_q\in I,E\mid g)-|I|\Pr(E\mid g)\right|
                  \ll T(\mathcal D(g)+2^{-L/4}).                      \tag{7}
$$
In particular this is uniform in all subintervals, including the choice of endpoints, and can be used at a different permitted $T$ for each comparison. Allowing $q$ to depend arbitrarily on $g$ would require an extra estimate. The fixed $q$ can be as large as allowed in §1.

For detail take the nonnegative Fejér kernel of order $V=2^L$, mass one. Its mass at distance at least $V^{-1/2}$ from zero is $O(V^{-1/2})$ by the elementary $1/(4V\|t\|^2)$ bound. Convolve it with the indicator of the interval enlarged by $V^{-1/2}$ on both sides. Add $O(V^{-1/2})$ to majorize the indicator pointwise. Contract by the same amount, taking the empty interval when necessary, and subtract $O(V^{-1/2})$ to minorize. In the full-circle case use a constant. Both polynomials have constant term within $O(V^{-1/2})$ of $|I|$. Their nonconstant coefficients are bounded by $T+2V^{-1/2}\ll T$, and their degrees are below $V$. Integrate against the conditional subprobability restricted by $E$, and use $V^{-1/2}\le T2^{-L/4}$. This proves (7) for atoms as well.

The argument also permits real signed products $F$ as in §1 on the left of (7), replacing probabilities by integrals against $F$. Use the same two bounding polynomials. The error between the indicator and their average is bounded by half their difference, whose integral is bounded using the unrestricted test $1$. This permits signed weights even though the original measure comparison used nonnegativity.

### A consequence for ordinary inputs

Fix $0\le u<w\le2^n$ and an odd $q$ as above. Require $T=(w-u)/(q2^n)\ge2^{-L/4}$. Choose an integer uniformly in $[u,w)$ in one fixed class $c\bmod q$, with integral endpoints. Compare with $n$ independent fair letters. In either case of §1 at fairness, the total variation distance between the two laws of the following data is at most $2^{-c_2s\log n}$ for some fixed $c_2>0$.

* All exterior letters and all the pair counts $g$.
* In addition, the answers to at most $\lfloor c_2s\log n\rfloor$ adaptive queries of individual letters. Choices may depend on all the preceding observations.

Indeed the exterior word was arbitrary, so it can be included in $g$ by averaging. The input condition is exactly a translated circular interval of length $T$ in $Y_q$ by [ParityComparison §5](ParityComparison.md). A transcript leaf fixes individual orientations, giving an allowed indicator. Sum (7) over these leaves and $g$ and divide by $T$. The actual normalizing probability differs from $T$ by at most $2^{-n}$ by counting residue representatives. Choose $c_2<c_1/3$ sufficiently small. The parity bijection gives the asserted comparison. In case B we can keep all but $O(n^\sigma)$ letters at the **end** of the word and take input bit length as small as $n-n^{c_0}/5$ for $q=1$ on whole octaves.

[OlderLoss](OlderLoss.md) uses the relative scale $T$ in (7) at a different bias. The comparison above is still far from $n\sim k/(1-\alpha/2)$ for an interval of $k$ input bits, as in [W2989](https://research-crafter.com/p/collatz/docs/W2989). The signed excess required there remains open.
