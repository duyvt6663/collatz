# A power gain for neighboring landing values

**Written argument and finite certificates for independent review, following [N4735](https://research-crafter.com/p/collatz/map?step=N4735).** Use the shortcut $T$ and let $D(v)$ be the first time to one, possibly infinite. Fix $1/2<a<b\le1$. List the integers prime to three in $[aH,bH]$ in order. Adjacent members differ by one or two. Let $q$ tend to infinity through denominators of convergents of $\alpha=\log_2 3$, and put
$$
                 H=\lceil q^{200/89}\rceil .
$$

**If one positive integer permanently avoids one**, there exists an absolute $\eta>0$ such that on these original N4735 scales there are $\gg H^{0.445+\eta}$ adjacent pairs with the first successful and the second failed. The reverse orientation has the same lower bound.

**Finite form.** Choose any $A=A(H)\ge1$, and cap times at $M=\lceil (A+1) H^{0.555}\rceil$. The same lower bound holds for each of the two signs of
$$
               \min(D(w),M)-\min(D(v),M)
$$
with magnitude greater than $A$, over adjacent $v<w$. In particular even $O(H^{0.445})$ exceptions of just one sign along any subsequence would imply Collatz. We have no such upper estimate.

For an explicit exponent without the density theorem, take $\gamma=1/20000$, $H=\lceil q^{2/(0.89-\gamma)}\rceil$. The two lower bounds at these slightly shifted scales are $\gg H^{0.445025}$. With [Mazur's predecessor-density theorem as cited in N3190](https://research-crafter.com/p/collatz/map?step=N3190) and [local placement](Pruned.md) the permanent count in each orientation is $\gg H^{0.44505}$ on the original scales, and $\gg H^{0.500025}$ along $H=\lceil q^{2/(1-\gamma)}\rceil$.

The main gain comes from a restriction on how sharply a change of status can be concentrated. A hypothetical isolated step in the coloring encounters packets of exact, synchronous mergers across it. The packets disperse across many positions. This charges every surviving change to smaller runs that were removed. [The integer checker](check_smoothing.py) verifies the two small finite facts and numerical bounds below.

## 1. Same-time mergers on opposite sides of any cut

Write $R=2^l$ with $H^{0.40}\le R\le H^{0.44}$. Consider any cut $x$ in the band with $[x-R/2,x+R/2]$ still inside it. For all sufficiently large $H$ there are two probability distributions on listed integers, one in $(x-R/2,x)$ and one in $(x,x+R/2)$. **All** their points have the same $D$, including the possibility $\infty$. Either distribution assigns to any interval of length at most $r$, with $H^{0.40}\le r\le R$, at most
$$
                         16(r/R)^{1/8}. \tag{1}
$$

### Finding the merger

Let $L=2^{15}$. For any real $z\ge L$, either
* there are two positive integers prime to three in the same aligned block of length $L$ as $z$, with $y_1\le\lfloor z\rfloor-1$, $y_2\ge\lfloor z\rfloor+2$ and $T^{15}y_1=T^{15}y_2$, or
* the distance of $72z/L$ to the nearest integer is less than $2/25$.

This finite fact is the first check. For $0\le r<L$ compute the pair $(K_{15}(r),T^{15}r)$, where $K$ counts odd inputs. At $Lu+r$ the endpoint is $3^{K_{15}(r)}u+T^{15}r$, by induction. Equal pairs therefore merge. For each $u\bmod 3$, retain $3\nmid Lu+r$. For each possible floor residue $i$, take the maximum last occurrence of a retained pair whose first occurrence is at most $i-1$. Where this maximum is below $i+2$, the distance test passes even at both endpoints of the cell with the **same** nearest integer. The maximum scaled distance checked is $2232/L$.

Set $h=\lfloor l/80\rfloor$. For $h+1\le k\le l$ put
$$
 t_k=\lfloor k\alpha\rfloor+l-16,\qquad
 P_k=2^{t_k}/3^k,\qquad z_k=x/P_k .
$$
Thus $R/2^{17}<P_k\le R/2^{16}$. At least one $z_k$ has the merger. Otherwise take integers $n_k$ within $2/25$ of $72z_k/L$. Since $e=t_{k+1}-t_k\in\{1,2\}$ and $2^e z_{k+1}=3z_k$, the integer $2^e n_{k+1}-3n_k$ has size below $7\cdot2/25<1$. Iteration forces $2^{t_l-t_{h+1}}\mid n_{h+1}$. The latter is positive and $O(H/R)$. But
$$
 t_l-t_{h+1} \ge 1.58\cdot(79/80)l-O(1)
$$
and $1.58\cdot(79/80)\cdot0.40>0.60$. This is impossible for large $H$.

### Dispersing the inverse images

Fix this $k$, write $P=P_k$, and take either of the two $y$. An inverse edge of cost $j$ takes $v$ to $(2^j v-1)/3$, allowed when $2^jv\equiv4,7\pmod9$. The result is odd and prime to three. Its first $j$ steps back to $v$ consist of one odd update then $j-1$ halvings, including when $v$ is even.

1. For the first $h$ edges choose independently and uniformly between the two legal costs in $[3,8]$. They differ by at least two.
2. Next choose a legal cost in $[20,25]$.
3. For the remaining $k-h-1$ edges use blocks of ten, each of total cost in $[20,25]$, then fewer than ten legal costs at most four.

The second finite check verifies that ten edges of cost **at most** 25 in total always exist. For $i$ edges minimize $j$ plus the previous minimum at the resulting child, over legal $1\le j\le25$. The previous minimum depends only on the residue modulo $3^i$, so checking modulo $3^{i+1}$ suffices. The successive maxima are $4,7,10,12,14,17,19,21,23,25$. If a block costs less than 20, increase its final cost until it reaches at least 20, taking the next legal value. The gaps between legal costs are at most four. The next block can start from any resulting unit.

The total cost is at most $2.5k+5.5h+O(1)\le t_k$ for large $H$, since $(2.5-1.58)+5.5/80<1$. Complete the prescribed time by doubling at the end of the inverse construction. The resulting point is
$$
                P(y-E),\qquad
 E=\sum_{i=1}^k 3^{i-1}2^{-(j_1+\cdots+j_i)} .
$$
The correction for the part after the large edge is at most 100. Each block or final partial block contributes at most $\sum_{i=1}^{10}3^{i-1}/2^i$ on its own, and a full block scales the next contribution by at most $3^{10}/2^{20}\le1/16$. Reading back one edge acts on the correction by $E'\mapsto(1+3E')/2^j$. The large edge takes the bound 100 below $1/5$, which the initial edges preserve. Thus $0\le E\le1/5$. This keeps the two distributions strictly on opposite sides of $x$ and within $R/2$, since $LP\le R/2$ and the upper witness gives $z_k-y_1\le y_2-y_1-1\le L-2$, leaving room for the correction.

Every partial inverse value is at least $2^{-k}(y-1)$ by the same correction formula for the truncated path. This tends to infinity uniformly since $y\gg H/R$ and $R\le H^{0.44}$. The intermediate even states exceed the following value. The last 15 common-clock steps starting at each $y$ also stay above one. All points thus reach the same value after $t_k+15$ steps without any earlier hit of one.

If the two choices first differ at edge $i\le h$, their corrections at that edge are separated by at least $2^{-6}(1-1.6/4)>2^{-8}$. Every preceding edge multiplies separation by at least $2^{-8}$. Distinct prefixes of length $u\le h$ therefore give points separated by at least $P 2^{-8u}$. For an interval of length at most $r$ choose
$$
        u=\max(0,\lfloor(\log_2(R/r)-18)/8\rfloor).
$$
We have $u\le h$ since $0.9\cdot0.44<0.40$. If $u>0$, separation exceeds $r$. At most one prefix contributes, of mass $2^{-u}\le16(r/R)^{1/8}$. The same bound holds when $u=0$. This proves (1).

## 2. Removing short runs

First use any binary threshold of $D$ that is constant at equal times. Extend the list to a step function on $[aH,bH)$ by using the label immediately to the left, or the first label if necessary. Ignore any final zero-length cell. At each successive dyadic length $R=2^l$ from $H^{0.40}$ to $H^{0.44}$, erase runs of constant color shorter than $R$ one at a time by giving each the color of its neighbor. The two neighbors of an interior run agree. Every erasure costs at least one transition, and a single run covering the whole band is longer than $R$. Write $B_l$ for the number of transitions remaining, $B$ for the original count, and $l_0,l_1$ for the first and last levels. Use the initial count as $B_{l_0-1}$.

Every surviving cut at level $l$ has a constant run of length at least $R$ on each side. The two distributions of Section 1 carry a single original color. Consequently one entire distribution lies on positions whose colors have changed. Each such position was in at least one erased interval. By (1) an interval erased at level $i\le l$ accounts for at most $16\cdot2^{-(l-i)/8}$ of this mass. It can meet the windows of at most three surviving cuts, since it has length at most $R$ and they are spaced by at least $R$. Hence
$$
 B_l\le48 W_l,\qquad
 W_l=\sum_{i=l_0}^l \lambda^{l-i}(B_{i-1}-B_i),\quad \lambda=2^{-1/8}.
$$
For $l>l_0$ this gives
$$
 B_l+W_l=B_{l-1}+\lambda W_{l-1}
 \le (1-(1-\lambda)/49)(B_{l-1}+W_{l-1}).
$$
Initially $B_{l_0}+W_{l_0}=B$. As $1-(1-\lambda)/49<2^{-1/800}$ and $l_1-l_0\ge0.04\log_2 H-2$, we conclude
$$
 B_{l_1}\ll H^{-\gamma}B,\qquad \gamma=1/20000 .
$$
The set changed has length at most $H^{0.44}B$, since every erased interval has length at most $H^{0.44}$.

Now take $f$ on the list to be either failure status or $\min(D,M)/M$. Write $V=\sum |f(w)-f(v)|$ over neighboring $v<w$. In log coordinates $\theta\in I=[0,\ell)$, $\ell=\log_2(b/a)$, use $x=aH2^\theta$ and the same left extension. Apply the erasure separately to each threshold $\mathbf1_{f\ge u}$, $0<u\le1$, and average to get $g$. There are only finitely many distinct thresholds. Their integrated original transition count is at most $V$, since each pair contributes the length of the interval between its two values. Logarithmic length is bounded by a constant times ordinary length divided by $H$. Extending $f,g$ by zero off $I$ on the circle gives
$$
 \operatorname{Var}(g)\ll 1+H^{-\gamma}V,
 \qquad \|g-f\|_1\ll H^{0.44}V/H. \tag{2}
$$
Here $\operatorname{Var}$ denotes total variation, including the endpoints.

## 3. Applying the rotation

Let $R_\alpha$ be rotation by $\alpha$ modulo one. The first-return map $S$ to $I$ has bounded return gaps by compactness and irrationality. As in [the rotation proof](LandingPairs.md#a-rotation-within-the-band),
$$
      \int_I |f(S\theta)-f(\theta)|\,d\theta
                  \ll (V+1)/H + 1/M, \tag{3}
$$
omitting $1/M$ for permanent status. Indeed consecutive visits correspond to positions $x,x'=3^d x/2^j$ with $d,j$ bounded. Except in fixed-width endpoint strips take a nearby odd unit $y\ge x$ with $3^d(y+1)\equiv2^d\bmod2^j$. It reaches $w=(3^d(y+1)-2^d)/2^j$ in $j$ steps, with $w$ a unit near $x'$. No early hit of one is possible. The two labels differ by at most $j/M$ for capped times and agree for permanent status. Comparing each to the original sample costs the local variation over a bounded neighborhood. Each neighboring difference occurs only on a set of phases of measure $O(1/H)$, using preservation of length by each rotation and boundedly many choices of $d$. Endpoint strips cost $O(1/H)$.

Write $P_q h(\theta)=q^{-1}\sum_{i=0}^{q-1}h(R_\alpha^i\theta)$. Telescoping (3) over successive visits and using the measure preservation of rotations gives
$$
 \int_I |P_q f-f\cdot P_q\mathbf1_I|\ll q((V+1)/H+1/M). \tag{4}
$$
In detail, for each start in $I$ the difference costs at most the sum of the return errors at all visits among the first $q$ iterates, since each later visit is compared to the initial value. Integrate each of the $q$ terms separately.

The convergent grid estimate in [N4735](LandingPairs.md) gives
$$
 \|P_qg-\textstyle\int g\|_\infty\ll(1+H^{-\gamma}V)/q,
 \qquad \|P_q\mathbf1_I-\ell\|_\infty\ll1/q.
$$
Also $\|P_qf-P_qg\|_1\le\|f-g\|_1$. Suppose $I$ has two subsets of measure $\gg H^{\beta-1}$ on which respectively $f\le1/4$ and $f=1$. One entire subset has $|\ell f-\int g|\ge3\ell/8$. Unless $V\gg qH^\gamma$, the two uniform errors together are below $\ell/8$ for sufficiently large $q$. Integrating on that subset, (2) and (4) imply
$$
 H^{\beta-1}\ll H^{0.44}V/H+q((V+1)/H+1/M).
$$
Therefore, when $q\ge H^{0.44}$ and $H^\beta/q\to\infty$,
$$
            V+H/M\gg\min(qH^\gamma,H^\beta/q). \tag{5}
$$

## 4. Sources of the two populations

Strip factors of two from a failure and if necessary take one odd step and strip factors of two again, to get a fixed failed unit. By [the one-sided time estimate](LandingPower.md) applied to this unit, any one failure gives $\gg H^{0.89}$ failed labels in a fixed inner subinterval of the band, and target one gives the same number with $D=O(\log H)$. Each occupies phase length $\gg 1/H$. In fact here one may take $\beta=0.89+\xi$ for some absolute $\xi>0$. The local inequalities in that proof are strict with uniform margin after choosing the fixed time barrier. Thus every expansion multiplies the total child mass relative to the parent by at least $1+\varepsilon$ for an absolute $\varepsilon>0$. With fixed target and fixed-width relative interval every leaf has odd depth at least $(\log_2 H)/64-O(1)$, since each edge multiplies size by at most $2^{64}$. Expanding level by level up to this minimum depth improves the leaf count by $\gg H^{\log_2(1+\varepsilon)/64}$. One may decrease the gain to keep $\beta<1$. The same bounded-multiplicity placement and deadlines still apply.

For $H=\lceil q^{200/89}\rceil$, (5) now gives the asserted gain with $\eta=\min(\xi,\gamma)$ since $H/M\le H^{0.445}$. For the shifted scales take $\beta=0.89$ and balance the two terms of (5). For the optional permanent version, positive density for each fixed target and the [bounded placement](Local.md) give $\beta=1$, so the smaller term in (5) on the original scales is $qH^\gamma\asymp H^{0.44505}$.

Finally signed increments telescope, so positive and negative increments each have total magnitude at least $(V-1)/2$. In the finite case the increments of magnitude at most $A/M$ contribute at most $HA/M\le H^{0.445}$. Every normalized increment has magnitude at most one. This proves the bounds for both orientations separately. These are necessary conditions for a single failure. The missing upper estimate on either orientation remains open.

[Lean](Relaunch/Neighbors.lean) verifies the integer rounding implication, the divisibility induction, the contraction and its iteration, and the signed variation inequality. The construction of the distributions, the erasure bound and the asymptotic arguments are written proofs.
