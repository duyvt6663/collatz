# Ordered sibling disagreements have many reverse comparisons with exact joins

**Conditional written proof for independent review under [Solver 4's N5107](https://research-crafter.com/p/collatz/map?step=N5107) and [N5091](OrderToFloor.md).** We use [W2305](https://research-crafter.com/p/collatz/docs/W2305) with its stated inputs including [W2277](https://research-crafter.com/p/collatz/docs/W2277), [the lead estimate](OrderedClocks.md), [the lag comparison](EntryLag.md) and [the spacing argument](SpacedReturns.md). We keep one genuine deadline throughout, including a possible permanent deadline. At a join the travel times differ. Monotonicity in that difference is essential.

## Claim

Take the groups of W2305, decreasing the fixed positive constants if necessary. At level $j$, two parents in a group have the same residue modulo $6^p$, $p=\lfloor\delta j\rfloor$, and lie in the same one of $\lceil j^\beta\rceil$ equal log bins of $[j,j+1)$. Use actual arms $Z,3Z+2$ for the integer parent $Z$. Let $\tau$ denote first visit to $\{1,2\}$, with infinity allowed, and use the miss indicator $F_t$ of W2305 at the common date $t$. In particular $F_\infty=1$ means permanent failure.

Orient each parent from the predicted earlier arm $A$ to the predicted later arm $B$ as in W2305. We call $(F_t(A),F_t(B))=(1,0)$ a **late leader**, and $(0,1)$ a reverse. Use
$$
 D=\lceil(\ln j)^2\rceil,\qquad
 h=j^{-\theta},\qquad 0<\beta<\theta<\min(1/8,1/(4B_0))
$$
where $B_0$ is the exponent in [SmoothTripling](SmoothTripling.md). Let $Y=2^{\lceil(\ln j)^8\rceil}$.

With raw weight $2^{-j}/\sqrt j$ per parent, outside total weight $O((\ln L)^{-1/2})$ over **all levels $j\ge L$**, each late leader has
$$
                       \gg \sqrt j\,h/D^2                         \tag{1}
$$
distinct reverses on **each side** within its group. This is for each $t$, uniformly in $t$. Their log distances from the parent are between $h/2$ and $3Dh$. They and the original late leader have the ordering of W2305 and the additional lower bound of [OrderedClocks](OrderedClocks.md) wherever applicable, with the same predicted leading arm.

On the right there is a path of at most $D$ directed joins to each such reverse. Every intervening parent has **both arms hitting by $t$**. On the left there is a path from the reverse to the current parent. Every intervening parent there has **both arms missing by $t$**. At each join the later arm of one parent and the earlier arm of the next have **the identical first entry integer** at or below $Y$. Along the path their entry dates differ by a single prescribed positive integer $\ell$, and adjusted odd counts by a single prescribed integer $m$. Different paths may use different lags. These are statements about actual pairs under the same deadline. The joined pairs use different parents.

## 1. Restricting the groups

Discard groups where the adjusted tags and values of the two arms have already matched at $p$. Neither arm can hit by then, so these groups have no disagreements. By N3330 the remaining groups have ordinary mass $O(j^{-1/2})$, since equality at equal tags is determined by the low $p$ bits. Put
$$
                g=|1+K_p(3Z+2)-K_p(Z)|.
$$
We may restrict to groups with
$$
         c_0\sqrt j/(\ln j)^{3/2}\le g\le\sqrt j\ln j               \tag{2}
$$
for a fixed $c_0>0$. The upper restriction costs a negligible amount by the fair binomial tails. For the lower use [W2295 (1)](https://research-crafter.com/p/collatz/docs/W2295) with its $B=\lfloor\epsilon j\rfloor$ for $0<\epsilon<\rho\delta/4$, $\rho=1-\tfrac12\log_2 3$, and $u=\sqrt j/(\ln j)^{3/2}$ rounded up. By the binomial tails and halving, date $p$ lies in its comparison interval except for exponentially small probability. The log ratio then has magnitude $\alpha g+o(1)$, $\alpha=\log_2 3$, proving (2) for disagreements outside the allowed loss. All restrictions so far are by groups, even when the cost is asserted only for disagreements.

Retain the **entire** probability space of each remaining group in constructing the joins. Its orientation and $g$ are fixed. At date $p$ the adjusted tag of $B$ exceeds that of $A$ by $g$. Here tags start at zero on $Z$ and one on $3Z+2$, regardless of orientation.

## 2. A positive lag on a narrow bin

Take $P=\lfloor\sqrt j/D\rfloor$. As in [SpacedReturns](SpacedReturns.md), in every group choose the same number $\gg Ph$ of pairs
$$
                  |m-g/\rho|\le P,\qquad h\le\alpha m-\ell\le2h .
$$
By (2), $g/P\to\infty$ uniformly. Thus $\ell>0$. Write $R(V)=(v,s,k)$ for the exact entry value, date and adjusted tag at $Y$, or a separate nonentry symbol. The two marginal laws in the group, $R(A)$ and $R(B)$ shifted by $(0,-\ell,-m)$, have total variation $O(1/D)$.

Here are details for the bin restriction. Given the group, at date $p$ each arm is uniform on a single progression of stride $3^{p+a+K_p}$, where $a$ is the initial tag, on the respective scaled bin up to a translation $O(2^{p+2})$. The two bin scales differ by $\alpha g$ and the log of either interval **length** is $j-O(p+\ln j)$ up to bounded factors in the error. The [one-progression comparison](LongSeparation.md#forgetting-a-seed-after-half-a-block) replaces each by an unrestricted draw on its bin, matching values and elapsed odd counts by date $p+\lfloor j/4\rfloor$ at cost $O(j^{-5})$. For this take $\lfloor j/40\rfloor$ odd updates and $\delta$ sufficiently small for the seed allowance, as in [N5091 §1](OrderToFloor.md#the-first-coupling-removes-the-tile-restriction).

Apply [EntryLag](EntryLag.md#proof) to these unrestricted draws. Its binomial comparison over $b'=\lfloor\lambda j\rfloor$ and $b'+\ell$ steps costs $O((P+\sqrt{|\ell|}+1)/\sqrt j)$ for count difference $m-g$. The new scales then differ by $\alpha m-\ell$. Replacing progressions by unrestricted draws works on these intervals as well, since their lengths still have log size comparable to $j$. Matching the unrestricted draws costs $O(j^\beta h)$ by relative symmetric difference of the two bins. The sum is $O(1/D)$ since $\beta<\theta$. With $\lambda,\delta$ small, the final common time after the two new prefixes may be taken as $\lceil .55j\rceil$ further steps. The first comparisons have taken effect and halving forbids entry at $Y$ before either joining date. This proves the asserted total variation, including the time and tag coordinates.

## 3. Direction at a fixed deadline

Use the graph from [EntryLag](EntryLag.md#paths-with-exact-joins-and-a-cycle-test-with-bounded-loss) in each group. An edge runs from $R(A)$ to $R(B)-(0,\ell,m)$. Each parent has its own edge with equal weight inside the group. Discard edges without two entries by $Cj$ for sufficiently large fixed $C$. By [Sections 1–3 of OrderedClocks](OrderedClocks.md) the unconditional cost on the surviving prefix population is $O(j^{-1/2}(\ln j)^{-2})$ per row before applying the row weight. Indeed the single-arm entry bounds use no disagreement after the short prefix. If needed the same proof uses $p$ as the short prefix, taking $\delta$ sufficiently small, and a lower target of log height $\lceil(\ln j)^2\rceil$ than the one used here. Removing an edge increases positive imbalance by at most its weight.

Join consecutive directed edges along paths and cycles by the decomposition of EntryLag. At a join from parent $i$ to parent $i+1$, the exact landing agrees and
$$
                   \tau(B_i)=\ell+\tau(A_{i+1})
$$
with the convention $\ell+\infty=\infty$. Every entry is above two. Thus
$$
                      F_t(B_i)\ge F_t(A_{i+1}).                      \tag{3}
$$
Even for a finite deadline, a late leader ends with a zero, so the next edge must begin with zero. Until encountering a reverse it must end with zero too. Backward, the current edge starts with one so its predecessor must end with one. Until a reverse, every such predecessor must start with one too. Consequently each forward segment to the next reverse has both arms successful in its interior and each backward segment has both missing. No claim that a hit travels both ways across a join is used.

In each direction these segments are disjoint by occurrences, including the reverse endpoints. An open path can lose at most one late leader at its end in the given direction. The total path weight is bounded by the positive imbalance. Segments longer than $D$ lose at most $1/D$ of the group's original mass by counting edges. A reverse endpoint violating the required order costs at most its own weight. This last cost and the cost of unordered late leaders use W2305 §1 and OrderedClocks (1). The predicted sign is common to both estimates because their order intervals overlap. Applied after averaging groups, (2), the imbalance and length errors, and the order exceptions together cost
$$
 \ll \sum_{j\ge L}\left(\frac1{j(\ln j)^{3/2}}+\frac1{jD}\right)
 \ll (\ln L)^{-1/2}.
$$
Here the groupwise $O(1/D)$ errors are multiplied by the surviving prefix mass $O(j^{-1/2})$ and then by the row factor $j^{-1/2}$.

## 4. Many different partners

Use the same number of lag choices per retained group at each level. For each index use the preceding argument. Averaging the **row** bounds over those indices and discarding late leaders losing more than half their choices costs only a constant factor. The starts along each good segment satisfy
$$
               \log_2(Z_{i+1}/Z_i)=\alpha m-\ell+O(j/Y)
$$
as in [SpacedReturns](SpacedReturns.md#what-an-exact-join-does-to-the-starting-height). The additive two in $3Z+2$ has exponentially small initial log effect regardless of which arm leads. In particular the parents increase along the directed path. Different $m$ give distinct terminal parents for a given segment length and direction by the same linear forms argument. There are only $D$ possible lengths. This proves (1).

Under either failure, use [W2305 §3](https://research-crafter.com/p/collatz/docs/W2305) for the lower bound on late leaders. The summable losses preserve that lower order. Its extra deletion of successes near a deadline may be imposed on the **central** parents, without requiring the deletion on every intermediate parent. A bound on late leaders with all these returns would suffice in that test. We do not prove that bound.

The [finite check](check_join_order.py) tests (3) and the two disjoint segment counts for a finite and a permanent interpretation of the bits. No permanent Collatz outcome is inferred from its examples.
