# A failure would force almost pure reversals in both directions inside the same blocks

**Conditional proof for review under [N5458](ReferenceFlow.md).** We use [N5401 §§2–5](ReferenceSign.md), [FirstTie §§3–4](FirstTie.md), [W1634 (2)](https://research-crafter.com/p/collatz/docs/W1634), [W2217 §§2–3](https://research-crafter.com/p/collatz/docs/W2217), [N3169](https://research-crafter.com/p/collatz/map?step=N3169) and their inputs. We have not excluded a failure.

## 1. A test with a fixed amount of slack

Keep the original N5458 block box $S$, the progression $a=6561z+5651$ and the date $5K+16$ on the original triple. Write $x_0=a$, $x_1=3a+2$, $k_i(x)$ for odd departures by date $i$, and $G_i=1+k_i(x_1)-k_i(x_0)$. Sample $a$ uniformly on the progression in $[2^K,2^{K+1})$.

Take $L=\lfloor K/1000\rfloor$ and use the cells
$$
             (I,\ a\bmod 2^L),
$$
where $I$ is the original block of length $2^{K-\lfloor K/2\rfloor}$. Call a cell good if $I$ is in $S$ and at least $90\%$ of **all** its progression members both keep $G_i>0$ through $K$ and give $101$. Let $M_K$ be the probability of the union of good cells. Then
$$
\begin{array}{ll}
 \text{every start reaches one} &\Longrightarrow\sqrt K M_K\to0,\\
 \text{at least one permanent failure} &\Longrightarrow\liminf_K\sqrt K M_K>0.
\end{array}                                                        \tag{1}
$$
The same holds with $010$, or any fixed fraction strictly between zero and one in place of $90\%$. The conclusion for a failure is stronger than a positive average on the whole selected population. It forces nearly unanimous responses after disclosing only part of the low word, with either sign available in the **same** high blocks. A bound $\liminf\sqrt K M_K=0$ for just one choice would suffice. This upper bound remains open.

For the first implication the union probability times the required fraction is bounded by the probability of strict $101$. When $p=0$ the scaled disagreement probability tends to zero. Indeed the permanent labels agree everywhere, and [OneOctave §5](OneOctave.md) controls the absolute difference between the finite and permanent signed tests. The fixed progression costs at most a constant.

## 2. What one low word determines

Write $\alpha=\log_2 3$, $\mu=1-\alpha/2$, $c(x)$ for permanent failure, $r=65536$ and $g(x)={\bf1}_{V(x)=r}$ in W2217. Use a small fixed $0<\delta<1/1000$, $l=\lfloor\delta K\rfloor$, and the two tags
$$
                  t_i=i+k_l(x_i)\qquad(i=0,1).
$$
For a technical convenience let $h_t(x)$ indicate that the first W2217 site **of value at most** $2^{K/3}$ on the trajectory is $r$ and occurs by $t-16$. Set the bit to zero on nonentry. Thus $h_t=1$ certifies success by $t$. On inputs above the cutoff, $h_t(x)=h_{t-1}(Tx)$. Use $c_t=c$ at every date.

For $F=c,h$ let $H_{I,F}(k)$ be the ordinary mean of $F_{5K-l}$ on the integers in $3^k2^{-l}I$. For every block, every $u\bmod 2^l$ and every $v\bmod 3^d$, $8\le d\le l$, we have
$$
 \mathbb E[F_{5K}(x_i)\mid a\in I,\ a\equiv u\ (2^l),\ a\equiv v\ (3^d)]
                       =H_{I,F}(t_i)+O(K^{-4}).                      \tag{2}
$$
Here sample on the full octave before imposing these congruences. The tags depend on $u$ alone. The $l$ steps give an arithmetic progression of stride $3^{d+t_i}$ on the stated image interval translated by at most $2^{2l+4}$. This follows by the affine recurrence, including the initial $+2$ on the right arm. Halving keeps the states above the cutoff. Apply the short-interval comparison of [FirstTie §2](FirstTie.md) on each arm separately. For detail, take $\lfloor\eta K\rfloor$ odd updates with $\eta$ small, then $\delta$ so small that $2l+1$ fits the N3169 seed allowance and $9\eta+(1+2\alpha)\delta<1/2$. The word, rounding and translation errors are exponentially small. The comparison retains the elapsed time, which permits the varying date in $h$. These choices work also on intervals of length at least $2^{0.4K}$ near height $2^{K+O(l+\sqrt K)}$ with stride three, by shrinking $\eta$ at the outset.

Uniformly for $0\le k\le l+1$,
$$
                |H_{I,F}(k+1)-H_{I,F}(k)|\le C/\sqrt K .             \tag{3}
$$
Indeed for the mean $A_t(J)$ of $F_t$ on $J$ the even and odd split gives
$$
 A_t(J)=\tfrac12[A_{t-1}(J/2)+A_{t-1}(3J/2)]+O(K^{-4}).
$$
The odd image has stride three and a bounded translation. Apply the preceding comparison. Iterate $\lfloor K/1000\rfloor$ times, keeping all intermediate lengths above $2^{0.4K}$ and heights above the cutoff. The resulting expressions at $k$ and $k+1$ are averages of the same bounded sequence against binomial weights shifted by one. Their absolute differences sum to twice the binomial peak. This proves (3) with a constant independent of the fixed shifts used below.

## 3. Rotating the observations to prescribe the tags

For an integer $j=\lfloor v\sqrt K\rfloor$ with fixed real $v$, put $D=\lfloor u+j\alpha\rfloor$ on a block, using $a=2^{K+u}$. Omit the at most one block on which the floor changes internally. The rotated interval $J=3^j2^{-D}I$ lies in the original octave. Crucially, expand **$l-D$** steps in the last recursion, starting with date $5K-D$. This is positive in length for large $K$ even for negative shifts. For $B_n$ a fair binomial,
$$
              A_{5K-D}(J)=\mathbb E H_{I,F}(j+B_{l-D})+O(K^{-3}).   \tag{4}
$$
The time, interval and ternary exponent all match exactly. Here $H$ is defined by the same formula for any indices in the sum. The binomial center is
$$
                  j+(l-D)/2=l/2+\mu v\sqrt K+O(1).
$$

Fix a small error $\varepsilon>0$. There is a $\rho>0$, independent of the fixed $v$, such that for sufficiently large $K$,
$$
 A_{5K-D}(J)>1-\rho\quad\Longrightarrow\quad
 H_{I,F}(k)>1-\varepsilon
 \quad\text{for every } |k-l/2-\mu v\sqrt K|<\sqrt K .                \tag{5}
$$
Otherwise (3) gives a deficit of at least $\varepsilon/2$ throughout a neighboring interval of radius $\varepsilon\sqrt K/(2C)$, reducing the radius if needed. The binomial in (4) puts mass bounded below there, uniformly by the central limit theorem since $(l-D)/K\to\delta>0$ and the distance to the center is at most $\sqrt K+O(1)$. Choose $\rho$ smaller than half the resulting deficit. The cutoff $K$ for (5) may depend on $v$.

For a uniform block the means on the left of (4), for any finite list of $v,F$, converge jointly with the two box statistics to
$$
       Z_f(2\mu^{3/2}v/\sqrt b),\qquad b=1/2,\quad
       f=c\text{ for }F=c,\quad f=g\text{ for }F=h,                  \tag{6}
$$
on the same labeled field as $(Z_g(0),X_g)$ of N5401. To see the replacement of $h$, W2217 §2 bounds the probability of $V>2^{K/3}$ exponentially on the octave. The ordinary-interval clock estimate W2217 §3 (4) and its tail bound give probability $o(1)$ of first entry later than $5K-O(\sqrt K)$ since $1/\mu<5$. The rotated density is bounded, so the replacement costs $o(1)$ in mean. For the remaining claim apply [N5401 §2 (4) and §3](ReferenceSign.md). In the block approximation apply the unscaled argument also to the profiles composed with the indicated rotations. Circular translation preserves the moving-mean norm and commutes with moving averages. The two-width projection inequalities of [PrefixCancellation §4](PrefixCancellation.md) thus give the same approximation error tending to zero as the two widths approach the same exponent, uniformly in the shifts. The within-block log density varies by a relative $O(2^{-\lfloor K/2\rfloor})$. This gives the ordinary means on $J$ and the joint convergence claimed in (6).

## 4. Opposite directions in one high block

Suppose a failure exists. Then $p=\nu(c)>0$ by [OneOctave §2](OneOctave.md), and $q=\nu(r)>0$. Choose any finite word in $g,c$, for instance $g,c,g$. There are fixed increasing $v_1,\ldots,v_m$, with $\mu(v_{i+1}-v_i)>3$, for which a fraction bounded below of the blocks lie in $S$ **and** satisfy (5)'s hypothesis simultaneously at every shift with its prescribed letter.

Indeed in the limit first prescribe the coloring near zero giving the interior point $(.5,.015)$ of the box as in [N5401 §5](ReferenceSign.md). Keep a sufficiently large compact interval there to control the Gaussian mass and first moment of the tails. Farther right put disjoint windows around the centers in (6), each wide enough to capture more than $1-\rho/2$ of its Gaussian. Prescribe the required letter on each. Leave small gaps between pieces requiring different colors. The finitely many boundary paths have positive probability to remain separated by following disjoint tubes. By order, conflicting pieces cannot share a terminal. There are almost surely finitely many terminals on the compact union. Assigning the required colors has positive conditional probability since both masses are positive and the colors are disjoint. This open event in the statistics gives the asserted lower bound by (6). Thus the selected blocks share **all** these instructions. Neither their fraction nor the shifts need be favorable numerically.

For each ordered pair of windows $i<j$ with opposite letters, choose the low words with $G_n>0$ through $l$, $t_0$ in the $i$th interval of (5) and $t_1$ in the $j$th. There are $\gg 2^l/\sqrt K$ such words. In fact the argument of [FirstTie §4 (5)](FirstTie.md) gives the joint limit as well. Restart [W1634 (2)](https://research-crafter.com/p/collatz/docs/W1634) at a fixed surviving prefix length, retaining the test on the centered sum. The stopped moment bound there removes later ties on every gap range bounded away from zero after division by $\sqrt l$. Letting the fixed length grow gives the positive-gap law with coefficient $2/\sqrt\pi$, Rayleigh gap tail $e^{-z^2}$ in $\sqrt l$ units and independent standard Gaussian sum in $\sqrt{l/2}$ units. Its density is positive throughout the strict half-plane in the two centered tags. The windows have positive limiting width and lie inside this half-plane.

On **each** such word, block and ternary refinement (2) and (5) give both prescribed arm events on at least $1-2\varepsilon-O(K^{-4})$ of the members by the union bound. The $h$ arm reaches one by $5K$ and the $c$ arm never does. On the original progression these give the exact $101$ for $g,c$ and $010$ for $c,g$ at $5K+16$ by [N5249 §1](SignedReversals.md).

Finally, genuine disagreements with first tie in $(l,K]$ have total probability at most $K^{-1+o(1)}$ by [FirstTie §3 (2)](FirstTie.md), as they require distinct states at $K$. The fixed progression costs only a constant. Replacing $h=1$ by the additional demand $V=r$ costs exponentially little globally by W2217 §2. Therefore cells losing more than $\varepsilon$ of their members to either exception have total probability $o(K^{-1/2})$. This last assertion is averaged over cells, including if refined by all $3^d$ classes. It makes no uniform assertion on rare exceptional refinements. Each surviving pair of windows supplied probability $\gg K^{-1/2}$ before these losses by elementary progression rounding. Even block by block one may discard $o(1)$ of the blocks so that at least half the promised words remain for each pair, by Markov's inequality and the finite number of pairs. Now refine each retained $l$-bit cell to depth $L$. The parent has at most $4\varepsilon$ exceptional members as a fraction of its population. By Markov's inequality at least $1-2\sqrt\varepsilon$ of its members lie in $L$-bit cells with exceptional fraction at most $2\sqrt\varepsilon$. This gives a single explicit test depth independent of the constants in N3169. Taking $\varepsilon$ sufficiently small proves (1) in both directions on the same blocks for $g,c,g$. These near-unanimous cells may occupy a very small constant fraction of all strict leads, consistent with N5458's aggregate cancellation.

The [finite check](check_alternating_tags.py) checks the exact date and interval matching, the residue lifts and the prescribed finite triple. It does not test the limiting law.
