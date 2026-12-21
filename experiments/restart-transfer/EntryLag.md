# Matching a whole descent with one prescribed clock lag

**Conditional written proof for independent review under [N5091](OrderToFloor.md).** Use [N3169](https://research-crafter.com/p/collatz/map?step=N3169) and the [Baker–Wüstholz input of N4955](SmoothTripling.md). Compare [W2292](https://research-crafter.com/p/collatz/docs/W2292) on transfer with several offsets and [W2295](https://research-crafter.com/p/collatz/docs/W2295) on the order of siblings. Here **one** clock lag and **one** odd-count shift suffice per prefix, with a small error in total variation for the whole subsequent trajectory.

## Exact lag for the marginal laws

Take the sampling of [N5011](EndpointBoxes.md) with one arbitrary prescribed ternary class per tile. Use $A=X$ and $B=3^G X-1$ and put $\alpha=\log_2 3$, $\rho=1-\alpha/2$. Write $K_t$ for the number of odd inputs in $t$ shortcut steps. Fix $s=\lfloor\sigma j\rfloor$ for sufficiently small fixed $\sigma>0$, with $\beta$ also sufficiently small relative to the tile exponent. Condition on **any** prefix $X\bmod 2^s$ for which
$$
             g=G+K_s(B)-K_s(A),\qquad |g|\le\sqrt j\log j .
$$
The excluded prefixes have probability $O(j^{-4})$ by binomial tails, since before conditioning either start has nearly uniform low bits. The tile is still averaged, and no labels or later tests are conditioned on.

There is a constant $c>0$ and a pair of integers $\ell,m$ depending just on $j,g$ such that
$$
 |\ell-\alpha g/\rho|+|m-g/\rho|=O(j^{1/4}),\qquad
 |\ell-\alpha m|\ll j^{-c}.                                          \tag{1}
$$
Take any floor $1\le R\le 2^{j/3}$. For $w=A,B$ let $t_w$ be its first date at most $R$ in value, $v_w=T^{t_w}w$ its landing and $k_w=K_{t_w}(w)$. A nonentry is one symbol $*$ unaffected by shifts. Then
$$
 d_{\rm TV}\!\left(\mathcal L(t_A,k_A,v_A),\
       \mathcal L(t_B-\ell,k_B+G-m,v_B)\right)\ll j^{-c}.             \tag{2}
$$
In particular this applies to the N5091 floor. One may keep the entire future from the landing. The comparison works simultaneously for all these floors by using the same coupling. The total adjusted odd count shifts by $m$, and the raw count shifts by $m-G$. The shortcut clock shifts by $\ell$.

The two laws in (2) are **marginals**. Matching can use two distinct input pairs with the same exposed prefix, as opposed to the original two starts from a single pair. In particular an exact time lag for these laws does not imply that two paths with opposite outcomes actually meet.

## Proof

First choose a convergent $p/q$ of $\alpha$ with the largest denominator $q\le j^{1/4}$. For the next denominator $q'$ the lower bound $|q\alpha-p|\gg q^{-B_0}$ of N4955 and $|q\alpha-p|<1/q'$ imply $q\gg j^{1/(4B_0)}$. We may take $B_0\ge1$. On any $q$ consecutive integers, the multiples of $\alpha$ modulo one are within $1/q$ of a translated permuted grid of spacing $1/q$, by subtracting the first multiple and using $p/q$. Choose $m$ within $q+1$ of $g/\rho$ with $\|\alpha m\|\le2/q$ and let $\ell$ be the nearest integer to $\alpha m$. This proves (1), for example with $c=\min(1/8,1/(4B_0))$. In particular
$$
                       |m-g-\ell/2|\ll j^{1/4}.                      \tag{3}
$$

After the exposed prefix, use the first coupling of [N5091 §1](OrderToFloor.md#the-first-coupling-removes-the-tile-restriction) on each marginal. Given that prefix the number of terms of the progression in each tile is the same up to one, with exponentially many terms. Thus the tile index is uniform up to exponentially small error even on conditioning. Put $N=j-\rho h-p_{\rm lev}$ where $p_{\rm lev}=G-1$ is the N5011 level parameter. The two unrestricted octave draws have respective log scales
$$
                 D=N-s+\alpha K_s(A),\qquad D+\alpha g.
$$
By the coupling, trajectories agree with their unrestricted counterparts after at most $u=\lfloor M/4\rfloor$ further steps, where $2^M$ is the original tile length, except with probability $O(j^{-5})$. This agreement includes subsequent odd counts **since date $s$**, since at the matched odd output the same number of odd updates was used on both draws. Neither trajectory can enter the floor this early by halving.

For the unrestricted octave of log size $D$ expose $b=\lfloor\lambda j\rfloor$ steps, and for the other expose $b+\ell$ steps. Choose $\lambda>0$ sufficiently small for the next progression comparison. The two lengths are positive and comparable to $j$, since $|\ell|=O(\sqrt j\log j)$. The two odd counts can be coupled to satisfy
$$
                  K_{b+\ell}^{\rm high}-K_b^{\rm low}=m-g             \tag{4}
$$
at cost $O(j^{-1/4}\sqrt{\log j})$. Indeed each count has its fair binomial law up to exponentially small error. The longer fair count has the law of the shorter convolved with an independent binomial of length $|\ell|$. Translating a binomial of length comparable to $j$ by $d$ costs $O(|d|/\sqrt j)$ in total variation by unimodality and its maximum mass. Average this bound using (3) and the mean absolute centered deviation $O(\sqrt{|\ell|})$ of the extra count. This also handles negative $\ell$ by reversing the arms.

After matching counts, sample full prefixes with their correct conditional laws, and then couple the two remaining draws. Given the prefixes the images are uniform on single progressions of stride three to the power of the respective count, in octaves of log scales
$$
                  D-b+\alpha K_b^{\rm low},\qquad
                  D+\alpha g-b-\ell+\alpha K_{b+\ell}^{\rm high},
$$
up to exponentially negligible translations in relative length. The two scales differ by $\alpha m-\ell$ on (4). Use the [one-progression comparison](LongSeparation.md#forgetting-a-seed-after-half-a-block) to replace each by an unrestricted draw in its own octave, preserving the values and elapsed odd counts from half its log scale onward outside probability $O(j^{-5})$. The seed exponent allowance holds even for the largest possible count by the small choice of $\lambda$. Unrestricted draws on the two octaves can be made identical except with probability $O(j^{-c})$ by (1) and the relative size of the symmetric difference.

All couplings can be joined by conditioning on their common marginals. In particular the first pair of tile comparisons may be joined **after** constructing the unrestricted paths. No conditioning on earlier successful matches is required. The two final comparisons are synchronized at the larger of their two half-scale times rounded up. On the original clocks this is after both initial tile comparisons have taken effect since $u\le j/4$, and before any possible entry into $[1,2^{j/3}]$ by halving. Indeed for sufficiently small $\beta,\sigma,\lambda$, both original starts exceed $2^{0.96j}$ and both joining dates are below $0.6j$. Thereafter at dates differing by $\ell$ the values agree and the adjusted counts differ by $g+(m-g)=m$. This proves (2).

## Paths with exact joins and a cycle test with bounded loss

Work within one retained prefix. Regard each actual pair as an edge from its low record to its shifted high record in (2), with weight given by its sampling probability. The total positive imbalance of this directed graph is $O(j^{-c})$. This holds for every grouping of the records into vertices. The same conclusion holds for any test with more than one retained floor by the simultaneous coupling.

For the original N5091 floor keep all records exact. For every integer $L\ge1$, outside probability $O(Lj^{-c})$ an edge can be continued for $L$ edges in **both directions** with exact record joins. Indeed at each vertex match as much incoming and outgoing edge mass as possible, allowing splitting. In the forward direction use the matched fractions as transitions with unmatched mass killed. Starting with the original edge weights, the mass on every edge is bounded by its original weight after each step, so each step kills at most the original imbalance. Reverse the transitions for the other direction. For example, for $L=\lfloor j^{c/2}\rfloor$ the lost mass is summable with weight $1/j$. At every finite join from edge $i$ to edge $i+1$,
$$
 v_{B_i}=v_{A_{i+1}},\quad
 t_{B_i}=t_{A_{i+1}}+\ell,\quad
 k_{B_i}+G=k_{A_{i+1}}+m .
$$
In particular the permanent labels agree at the join. This argument alone does not give cycles on the original record set.

For cycles, choose $0<\delta<c/4$, take $R=\lfloor j^\delta\rfloor$ and retain the exact landing value at this smaller floor. Additionally keep the shifted time and count coordinates each modulo $q_*=\lfloor j^\delta\rfloor$, or each in any common partition of the integers into at most $q_*$ bins. Apply the shifts before the partitions. Keep $*$ as one additional vertex. It has the definite label of permanent failure, since an orbit reaching one must enter. This version uses the actual first entry with no artificial deadline.

The graph now has at most $1+R q_*^2$ vertices. Decompose its edge weights into directed simple cycles and a remainder with no directed cycle, by removing the smallest edge weight on each successive cycle. The total positive imbalance is unchanged. On the remainder put the vertices in topological order. Every edge increases the rank by at least one, so summing the rank increments times the weights bounds the total remaining weight by the number of vertices times the original positive imbalance. Thus outside mass
$$
                         O(j^{3\delta-c})                            \tag{5}
$$
every edge is supported on cycles with at most $1+R q_*^2$ edges. There is no dependence on the number of prefixes after averaging their conditional bounds. In particular a success-to-failure edge retained on a cycle requires an actual failure-to-success edge on that cycle, using the same prefix and the same lag. Only the original edge has to satisfy the full family conditions.

Consequently, in [N5011](EndpointBoxes.md) one can count only those separated families satisfying [N5091](OrderToFloor.md) whose distinguished edge is on such a cycle **and** extends to the indicated long paths with exact joins at the original floor. Both restrictions together discard a summable mass in the $1/j$ series. One may even count the cycle weight from the decomposition instead of the full weight of the edges on cycles. A summable upper bound for this restricted mass would rule out even one permanent failure, under N5011's inputs. The upper bound for cycles visiting both permanent labels remains open. The other edges in these paths and cycles need not satisfy N5091, and the argument never removes all edges touching a rare vertex without charging for the possible length of its cycles.

## Ordered switches alternate within short chains of exact joins

There is also a short return statement at the **original** floor, with no grouping of dates or counts. Fix $\epsilon>0$ and put $D_*=\lceil(\log j)^{1+\epsilon}\rceil$. After averaging over prefixes, except on mass
$$
              O\!\left((\log j)^{-2}+D_*^{-1}+j^{-c}\right),          \tag{6}
$$
each success-to-failure edge has a failure-to-success edge within $D_*$ exact directed joins forward, and another within $D_*$ joins backward. In each direction all intervening edges have equal permanent status at their ends. Both reverse edges may be required to satisfy the ordering of N5091 for their two distinguished arms, including the strict lead through the earlier entry and the date separation. The **high** arm of a reverse edge thus succeeds despite arriving at this floor later than the failed low arm.

Indeed, after extracting simple cycles in the exact graph, decompose the remaining directed acyclic flow into paths from surplus to deficit. Their total path weight is at most the positive imbalance, with no factor for the number of vertices. To see this, repeatedly send flow along an available source-to-sink path up to its smallest edge weight. Each removal reduces the total positive imbalance by the amount sent, and the last path exhausts it. The sum of lengths weighted by path or cycle weights, including all extracted cycles, is one.

Along a path or cycle the switches alternate because joined records have the same label. The last forward switch on an open path can lack a following reverse, costing at most the path weight. All gaps from forward switches to their following reverse switches are disjoint on each path or cycle, cyclically on a cycle. Hence weighted mass of forward switches with gap greater than $D_*$ is at most $1/D_*$. A following reverse that violates the ordering is charged at most once per path or cycle occurrence. Its weighted cost summed across prefixes is $O((\log j)^{-2})$ by [N5091](OrderToFloor.md) applied just to the two distinguished arms. Indeed its initial stopping argument uses only that the chosen pair cannot meet. The low-arm comparison, opponent test and first approach argument then apply to this pair alone, in either label orientation. Neither additional neighbors nor a family hypothesis is needed in that application. The same argument works backward. This proves (6).

By [the stronger clock bound](OrderedClocks.md) on the two distinguished arms, either reverse edge may even be required to keep the larger lead $\sqrt j/(\ln j)^A$ for sufficiently large fixed $A$. The same disjoint charge applies.

The paths can also be required to have finite joins throughout the short segments just used. The proof of [N5091 §2](OrderToFloor.md#2-an-itinerary-of-unrestricted-windows-for-one-arm) gives first entry at this floor for each distinguished arm even without a label hypothesis, outside $O((\log j)^{-2})$. The disjoint gaps argument charges an exceptional nonentry edge only once per direction. Thus a summable upper even after imposing both short returns with finite joins still suffices. The statement concerns ordering and **permanent** switches. Simply finding ordered trajectories with long finite delays does not establish any of those switches.
