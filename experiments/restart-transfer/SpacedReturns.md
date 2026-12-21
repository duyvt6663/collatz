# Many distinct reverse switches on both sides of a given switch

**Conditional written refinement of [the exact lag argument](EntryLag.md), for independent review under [N5091](OrderToFloor.md).** Use the same inputs, prefixes and sampling, including arbitrary ternary class selections per tile. Let $A=X$, $B=3^G X-1$, and call the edge at $X$ positive if $A$ succeeds and $B$ fails permanently. A reverse edge has the opposite labels.

Fix $\epsilon>0$ and write
$$
 D_*=\lceil(\log j)^{1+\epsilon}\rceil,\qquad
 c=\min(1/8,1/(4B_0)),\qquad 0<\theta<c,
$$
where $B_0\ge1$ is the [linear forms exponent](SmoothTripling.md) for $\alpha=\log_2 3$. Take $H=j^{-\theta}$. Outside a fraction
$$
                O\big((\log j)^{-2}+D_*^{-1}\big)                     \tag{1}
$$
of **all** starts, each positive edge has
$$
              \boxed{\displaystyle \gg\frac{\sqrt j\,H}{D_*^2}}
$$
distinct reverse starts $X'$ **on each side** of $X$ satisfying
$$
          H/2\le|\log_2(X'/X)|\le 3D_*H .
$$
They are in the original sample with $X'\equiv X\bmod 2^s$, $s=\lfloor\sigma j\rfloor$ as in [EntryLag](EntryLag.md). With a common ternary class per level they also agree modulo $3^{3h/2}$. The reverse edges satisfy the N5091 order for their two distinguished arms. One can include [the stronger lead](OrderedClocks.md) as in the last section of EntryLag. Each is connected to the positive edge by at most $D_*$ exact directed joins at the N5091 floor, forward on the right and backward on the left, with no intervening switches. Each chain uses one time lag and one odd-count shift, allowed to vary between chains.

More generally, for any one preselected $H=H_j$ with $j^{-\theta}\le H\le1/D_*$ the same estimates hold with that $H$. The loss in (1) is summable with weights $1/j$. Thus [N5011](EndpointBoxes.md) still forces divergence for full positive boxes satisfying N5091 and this additional restriction, conditional on its inputs and one failure. The additional starts have the two reverse labels. They need not have full boxes.

## Many choices of lag with uniform errors

For the exposed prefix let $g=G+K_s(B)-K_s(A)$, retaining $|g|\le\sqrt j\log j$ as in EntryLag. Write $\rho=1-\alpha/2$. Set
$$
                  P=\lfloor\sqrt j/D_*\rfloor .
$$
There are $\gg PH$ choices of integers $m,\ell$ with
$$
              |m-g/\rho|\le P,\qquad H\le\alpha m-\ell\le 2H.         \tag{2}
$$
Indeed take the convergent of denominator $q$ in EntryLag, with $j^c\ll q\le j^{1/4}$. Split the $m$ interval into complete blocks of $q$ consecutive integers, discarding a remainder. In each block the fractional parts of $\alpha m$ lie within $1/q$ of a translated permuted grid of spacing $1/q$. Count grid points in $[H+1/q,2H-1/q]$. There are $\gg qH$ because $qH$ tends to infinity. Also $P/q$ tends to infinity. This proves the lower bound uniformly in the prefix.

For each choice, the total variation in [EntryLag (2)](EntryLag.md) is
$$
       O\left(H+\frac{P+\sqrt{|\ell|}+1}{\sqrt j}+j^{-5}\right)
                           =O(D_*^{-1}).                             \tag{3}
$$
Indeed $|\ell|=O(\sqrt j\log j)$ and
$$
       |m-g-\ell/2|\le \rho P+H .
$$
Use the same binomial translation argument there with this last error in place of $O(j^{1/4})$. On a count match the octave scales differ by $\alpha m-\ell$, so the unrestricted comparison costs $O(H)$. All other comparisons and the time available before reaching the floor are unchanged. The larger range of $m$ is used only to get more returns. Restricting instead to $P=\lfloor j^{1/4}\rfloor$ gives the original $O(j^{1/4})$ approximation to the lags and still gives $\gg PH/D_*$ distinct reverse starts on each side by the proof below.

## Averaging without a factor for the number of lags

In each retained prefix take the same number $N=\lfloor c_0 PH\rfloor$ of choices in (2) with sufficiently small fixed $c_0>0$, in increasing order of $m$. For each index separately, apply [the short return argument](EntryLag.md#ordered-switches-alternate-within-short-chains-of-exact-joins) with that choice in every prefix and the bound (3). After averaging the prefixes it loses at most (1), including the excluded prefixes. A successful index gives a reverse edge within $D_*$ joins in **both** directions, with the stated ordering and intervening labels.

Require both arms on all edges of the two short segments to enter the N5091 floor
$$
                       Y=2^{3\lceil(\log j)^{10}\rceil}
$$
by time $Cj$ for a sufficiently large fixed $C$. This also costs at most (1). Indeed the [N5091 itinerary](OrderToFloor.md#2-an-itinerary-of-unrestricted-windows-for-one-arm) uses total time $O(j)$ by geometric decrease and guarantees such entries even without label conditions, except on mass $O((\log j)^{-2})$. Along each path or cycle in the short return proof, the portions from positive edges to their next reverse edges are disjoint, including endpoints. Hence a late entry costs at most its own weight summed over occurrences. The backward direction gives the same estimate. This uses only the averaged bound on late entries.

Average now over the $N$ indices. Markov's inequality excludes at most another constant times (1) to ensure each remaining positive edge has successful returns for at least half the indices. There is no simultaneous union bound over lags.

## What an exact join does to the starting height

Write $X_i,X_{i+1}$ for successive starts in the directed order of such a segment. At the common landing,
$$
 v_{B_i}=v_{A_{i+1}},\qquad
 t_{B_i}-t_{A_{i+1}}=\ell,\qquad
 G+k_{B_i}-k_{A_{i+1}}=m.
$$
Here $t,k,v$ denote the first date, odd count and value at entry into $[1,Y]$. Until the entry step, odd inputs $w$ exceed $Y$, so their factors $1+1/(3w)$ contribute $O(j/Y)$ in total to the base-two logarithm. The initial subtraction of one from $3^G X_i$ costs exponentially little in the logarithm. Taking logarithms at the common landing therefore gives
$$
              \log_2(X_{i+1}/X_i)=\alpha m-\ell+O(j/Y).              \tag{4}
$$
In particular these starts increase strictly along the directed chain. For a return at distance $1\le d\le D_*$ the absolute log distance from $X$ is $d(\alpha m-\ell)+O(dj/Y)$, proving the claimed range.

Fix one direction and $d$. Two different choices of lag cannot lead to the same reverse start. Otherwise subtract the two formulas and divide by $d$ to get
$$
          |\alpha(m-m')-(\ell-\ell')|\ll j/Y .
$$
The differences of the integer coordinates are $O(\sqrt j)$ and $m\ne m'$, so the linear forms bound gives a lower bound $\gg j^{-B_0/2}$, a contradiction for large $j$. A fixed reverse start can thus account for at most $D_*$ successful indices, one per possible distance. This proves the stated count. In fact keeping just the most frequent distance on each side gives the same lower order of starts with pairwise log spacing $\gg j^{-B_0/2}$ on that side.
