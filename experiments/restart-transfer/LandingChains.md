# Long chains of exact first entries with alternating tripling switches

**Written argument for independent review under [N4847](OneResidue.md).** This uses [the two marginal estimates](TriplingBalance.md) with their stated inputs [N3169](https://research-crafter.com/p/collatz/map?step=N3169) and [N3330](https://research-crafter.com/p/collatz/map?step=N3330). The upper estimate here concerns switches outside the described chains. It does not bound the remaining switches.

Use the shortcut $T$, with $K_t(w)$ counting odd inputs in the first $t$ steps. Fix a large integer $j$, put $H=2^j$ and take odd $u\in[H,2H)$. The two arms are $u,3u$. A switch means exactly one arm reaches one. Put
$$
  s=\lfloor\eta j\rfloor,\quad
  G_t=1+K_t(3u)-K_t(u),\quad
  L=\left\lfloor\frac{\sqrt j}{(\log j)^{5/2}}\right\rfloor,
  \qquad B=(\log j)^2,
$$
with a sufficiently small fixed $\eta>0$ and natural logs unless indicated otherwise.

## Result

There is a single floor $Y=2^l$, $0.94j\le l\le0.95j$, chosen before knowing the permanent labels. All but
$$
                       O\left(\frac{H}{\sqrt j B}\right)             \tag{1}
$$
switches are the middle edge of a simple directed path of $2L+1$ tripling pairs. The path has these properties.

* The starting indices $u'$ are all distinct, odd, in this same octave and congruent to $u$ modulo $6^s$. The sign of $G_s$ is fixed and nonzero. Use the order $u',3u'$ on every edge for positive sign and $3u',u'$ for negative sign.
* The edge endpoints are their **actual first entries** into $[1,Y]$, reached by date $\lfloor j/2\rfloor$. The terminal entry of each edge equals the initial entry of the next. The $2L+2$ vertices lie in $(Y/2,Y]$ and are pairwise separated by at least
$$
                        Y\,2^{-O(j/(\log j)^2)}=Y^{1-o(1)} .
$$
* Every consecutive segment of the path containing the middle edge has at least its length divided by $B$ switches. In particular there are at least $(L+1)/B-1$ other switches on **each** side, and one of opposite orientation within $\lceil B\rceil$ edges on each side. The orientations of the switches alternate in path order, ignoring intervening nonswitches.

The path candidates can be constructed without the labels. Thus in the all-height criterion of N4847 one can count just switches with these properties. Indeed (1) is summable with the stated weight there. An upper $O(H/(\sqrt j(\log j)^{1+\epsilon}))$ on the remaining switches of even one specified orientation in every large octave would exclude a permanent failure, using the inputs of that criterion. We do not have this upper.

## 1. A nearly balanced graph on actual entries

Give each pair weight $1/u$. Work separately on the classes $P$ modulo $6^s$. At any floor $Y$ in the specified range put a vertex at each possible first entry, with an extra symbol for never entering. The edge joins the two entries. Direct the edge according to the sign of $G_s$, breaking zero ties uniformly within the class. This is a class choice because the low $s$ bits determine both counts. Use $\eta<0.04$ so neither arm reaches any of these floors by $s$.

By [TriplingBalance](TriplingBalance.md), (1)–(2) there with $c=0.95$, $r=d=s$ and sufficiently small $\eta$, the sum of absolute incoming minus outgoing weights over **all classes and vertices** is $O(1/j)$. Indeed any bounded vertex function pulled back by first entry is invariant above $Y$, in particular above $2^{0.95j}$. Choose the sign of the imbalance as that function separately in each class. Reversing a whole class preserves this bound.

Remove loops, which affect neither balance nor switches. Each nonloop must avoid an aligned meeting through $s$, since any such meeting is before either entry. Here an aligned meeting has equal values and $G_t=0$. Thus the total nonloop weight is $O(1/\sqrt j)$ by N3330 for initial gap one and offset zero. In the rest of the argument probability estimates may use a uniform $u\in[H,2H)$ before the odd restriction. Its $j$ low bits are uniform, and weighted mass in the octave is at most this probability.

## 2. Selecting the floor by averaging over ties

Write $J=\lfloor j/2\rfloor$. We can remove an exceptional set of total weight $O(j^{-4})$, common to all floors, so that both arms $w=u,3u$ have at every $t\le J$
$$
 |K_t(w)-t/2|\le 4\sqrt{j\log j},\qquad
 0\le E_t(w)=T^t w-3^{K_t(w)}2^{-t}w\le j^{10}.
$$
Each individual parity sequence is fair by odd lifting. Use a binomial tail and the square-root moment bound for $E_t$ in [AcrossScales](AcrossScales.md) with a union bound. Both arms then reach every proposed floor by $J$, since with $\alpha=\log_2 3$, $\rho=1-\alpha/2$ one has
$$
       \log_2 T^t w=j-\rho t+O(\sqrt{j\log j})\quad(t\le J),
                 \qquad 1-\rho/2<0.94 .
$$
For this formula the linear term alone is at least $2^{j-J}$.

For each floor let $q_l$ be the earlier of the two first-entry dates. Discard a remaining nonloop if $G_t=0$ at **any** $s\le t\le q_l$. We claim that the weight discarded this way, averaged over the proposed integers $l$, is
$$
                                O(\sqrt{\log j}/j).                  \tag{2}
$$

Let $\tau$ be the first aligned meeting and $\nu$ the first zero of $G_t$ at or after $s$, considering $\nu\le J$. A discarded nonloop must satisfy $\tau>s$ and
$$
                            \nu\le q_l<\tau .
$$
Indeed a meeting at or before $q_l$ gives identical entries. At $\nu$ the linear terms cancel exactly, so the two current values have a fixed difference of absolute value at most $2j^{10}$ on any relevant prefix. Check the offset bounds only through this stopping time when conditioning. The unused high bits are still uniform and either arm has odd slope in them. Hence N3330 at initial gap zero bounds the conditional probability of no alignment for another $h$ steps by $O(\sqrt{\log j/h})$ for $1\le h\le J-\nu$. The conditional expected number of dates from $\nu$ through $J$ strictly before alignment is at most
$$
                 1+O\left(\sum_{h=1}^{J}\sqrt{\log j/h}\right)
                          =O(\sqrt{j\log j}).
$$
This uses no conditioning on future count bounds or first-entry events.

For each fixed start, the dates $q_l$ are distinct. At the first entry by either arm the smaller of the two values belongs to $(2^{l-1},2^l]$, since crossing from above requires halving. Thus each date just counted can account for at most one discarded floor. Sum over the disjoint stopped prefixes, with $\Pr(\tau>s)\ll1/\sqrt j$, then divide by the $\asymp j$ floors. This proves (2).

Choose a floor with discarded weight at most the average. This choice uses only finite trajectories through $J$ after the common exceptions were removed. Deleting an edge of weight $w$ adds at most $2w$ to the absolute imbalance. The resulting graphs therefore have total absolute imbalance $O(\sqrt{\log j}/j)$ and total mass $O(1/\sqrt j)$. The discarded nonloop weight is itself within the budget (1) after conversion to counts.

## 3. Every short directed walk has widely separated vertices

Through $q_l$ from $s$ onward the gap has fixed nonzero sign, because it changes by at most one per step. At $q_l$ the arm with greater adjusted odd count is larger by a factor exceeding two. Indeed the ratio of the linear terms is at least three and the additive corrections are negligible compared with $2^{j-J}$. The smaller value has just crossed and is greater than $Y/2$, so the other arm is still above $Y$.

For an edge from $a$ to $b$ let $t_a<t_b$ be the two respective entry dates. Use the count at its own entry on each arm, adding one on the arm starting at $3u$. Write $g$ for the adjusted count at $b$ minus that at $a$ and $d=t_b-t_a$. Then $g\ge1$, since the greater count at $q_l=t_a$ cannot decrease. As both entries have log size $l+O(1)$, the formula in §2 gives $d=O(\sqrt{j\log j})$ and then $g=O(\sqrt{j\log j})$. The exact odd-step factors give
$$
                  \log_2(b/a)=\alpha g-d+O(j/Y).
$$
All states before each first entry exceed $Y$, so the logarithms of the correction factors $1+1/(3T^i w)$ sum to $O(j/Y)$.

For any directed walk of positive length at most $2L+1$ let $G,D$ be the sums of these gains and date differences. Both are positive integers of size $O(j/(\log j)^2)$. Its endpoint ratio equals
$$
                        3^G 2^{-D}(1+O(Lj/Y)).
$$
That ratio lies between $1/2$ and two, hence $3^G2^{-D}=O(1)$. Distinct integers $3^G$ and $2^D$ give $|3^G2^{-D}-1|\ge2^{-D}$. This dominates the error, proving the stated distance bound. Apply this to every nonempty subwalk. In particular no directed cycle has length at most $2L+1$.

## 4. Keeping switches on both sides of a central edge

In each finite weighted graph decompose the edge mass into directed paths from surplus to deficit and directed cycles, each with positive weight. For example, add a balancing vertex with edges of the required weights to make the graph balanced. Repeatedly take a simple directed cycle and subtract its minimum weight, then split at the added vertex and delete its incident edges. The sum of the path weights is half the total absolute imbalance, while the sum of all path and cycle lengths times their weights is exactly the original mass.

Exclude occurrences among the first and last $L$ edges of open paths. Their total weight is
$$
             O(L\sqrt{\log j}/j)=O(1/(\sqrt j B)).
$$
On cycles use wraparound. By §3 each remaining occurrence has a simple centered window of length $2L+1$, with the required vertex separation.

In a path or cycle mark a switch occurrence if it belongs to any interval of at most $2L+1$ consecutive edges with fewer than its length divided by $B$ switches. In a linear path of length $m$ these marked switches number at most $2m/B$. Indeed take an inclusion-minimal subfamily covering the union of the deficient intervals. No edge lies in three chosen intervals. Among three containing it, those with leftmost and rightmost endpoints already cover the third, contradicting minimality. Sum the switch bounds over the chosen intervals. On a cycle of length $m>2L+1$ double the edge list and apply the linear bound, at cost at most $4m/B$.

Thus the total weight of all marked switch occurrences is $O(1/(\sqrt j B))$. Every switch having no good occurrence in this decomposition contributes its full original weight to the exclusions. Since $1/u\ge1/(2H)$, converting the weight to counts proves (1). Every good occurrence has the asserted interval property. Consecutive switches along the path alternate because permanent labels are binary and consecutive entries coincide. In a single class the tripling order is fixed, so the same alternation holds in the original order $(u,3u)$.
