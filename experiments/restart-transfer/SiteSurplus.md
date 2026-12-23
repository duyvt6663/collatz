# Exact matching and the surplus inside the N5401 box

**Conditional proof under [N5401](ReferenceSign.md).** Use the inputs of that proof and [W2217 §§2–3](https://research-crafter.com/p/collatz/docs/W2217). One can remove matching terms before taking a limit, keeping the original prescribed progression. The remaining unsigned count separates other cycles from escape. A second construction keeps the matching within individual blocks, at the cost of cancellation only in aggregate.

## 1. The imbalance at every site at once

Use $b=1/2$, $d=\lfloor bK\rfloor$, $L=2^{K-d}$ and all blocks $I$ in N5401's box
$$
 S=(.49,.51)\times(.01,.02),\qquad
 (A_I/L,\sqrt K(A_I-H_I)/L)\in S.
$$
Write $r=65536$, $g={\bf1}_{V=r}$ for the W2217 first-site system with slope $.6309$, $q=\nu(r)$ and $\nu_*=\nu(\cdot\mid V\ne r)$, where the conditioning just removes the atom $r$ from the site law. Let
$$
 \lambda=\mathbb E[X_g\,{\bf1}_{(Z_g(0),X_g)\in S}]>0 .
$$
Use $P=\{a:a\equiv5651\pmod {6561}\}$. For each $a\in P$ in a retained block make one left entry $a$ and one right entry $3a+2$, retaining multiplicities. Set $M=2^K/(6561\sqrt K)$. Then in total variation on the countable site space,
$$
 \boxed{\quad
 \Delta_K=\frac1M\sum_{I}\sum_{a\in I\cap P}
 (\delta_{V(a)}-\delta_{V(3a+2)})
  \longrightarrow\lambda(\delta_r-\nu_*) .\quad}                       \tag{1}
$$
In particular every other fixed site of positive mass has **strictly more right entries** for all sufficiently large $K$. This also holds simultaneously in each of finitely many fixed subrectangles with nonempty interior inside the box.

**Proof.** Use N5401 (3) with the site bit $h_v={\bf1}_{V=v}$ in place of the failure bit. Its proof before the finite-date replacement works for every fixed site indicator. The [block estimate](PrefixCancellation.md) allows the normalized progression for the signed coordinate. In the coalescing limit, conditioned on the system and the reference marks, each nonreference terminal has site law $\nu_*$. The derivative of the constant function vanishes. Thus for $v\ne r$ the conditional mean of $X_{h_v}$ equals $-\nu_*(v)X_g$, and for $v=r$ the variable is $X_g$ itself. The box boundaries have zero limiting mass. Uniform integrability gives (1) at every fixed site.

For tightness discard original pairs with identical first records (date and site). For the rest use the early cut of W2217 §3. Early site entries are exponentially rare. Otherwise distinct records imply nonalignment at the cut. On this event W2217 (3) bounds the mass at a particular site $v$ on either arm by $O(1/(v\sqrt K))$ after a single discard $O(K^{-4})$. Restriction to the box and $P$ can only reduce counts. Consequently the total residual entry count on sites $v>R$, divided by $M$, is
$$
 O\left(\sum_{v>R,\ v\in\mathcal A}1/v\right)+o(1)=O(R^{-\gamma})+o(1),
 \qquad \gamma=1-H_2(.6309)>0 .
$$
This proves the total variation assertion. The same argument bounds the residual count with entry date outside $K/\mu\pm z\sqrt K$ by $M(O(e^{-c_1z^2})+o(1))$ for fixed $z>0$. Here $\mathcal A$ denotes the site set and $\mu=1-(\log_2 3)/2$.

## 2. Actual matched and unmatched starts

First remove original pairs with identical records as above. Now, at each site independently, pair as many remaining left and right entries as possible, breaking ties by any deterministic rule. These pairings use no remaining hitting times. By (1) the two unmatched site measures divided by $M$ converge respectively to $\lambda\delta_r$ and $\lambda\nu_*$, since taking the positive and negative parts is contractive in the sum of absolute atom differences. No right entry at $r$ survives for large $K$.

For any dates $(s-K/\mu)/\sqrt K\to+\infty$, in particular $s=5K$, write $f_s$ for the no-hit bit through $s$. All but $o(M)$ of the new matches have identical true outcomes at date $s$, uniformly over the tie rules. Indeed after restricting to a fixed finite set of sites and the central date range above, every successful site has enough time remaining for its fixed continuation, and every failed site has both bits one. Then enlarge the two cutoffs. Original equal-record pairs cancel exactly at every date. The unmatched left entries contribute $o(M)$ misses since $r$ reaches one.

Write $U_K$ for the unmatched right multiset. By the exact N5249 lift, with the original $B_I$ read at $s+16$,
$$
 -\frac{\sqrt K}{2^K}\sum_I B_I
     = \frac1M\sum_{y\in U_K} f_s(y)+o(1),\qquad |U_K|/M\to\lambda .   \tag{2}
$$
This replaces the signed sum by an unsigned count on the unmatched right entries alone. Among $U_K$, the fractions that (i) hit $\{1,2\}$ by $s$, (ii) miss and repeat by $s$, or (iii) miss and have no repeat through $s$, converge respectively to the $\nu_*$ masses of genuine successes, nontrivial cycles including their basins, and escapes. For any finite site set the additional time to the first repeat in a cyclic continuation is bounded, and an escaping path cannot repeat. Apply the same two cutoffs. Every failure has a failed unit in its component and hence a positive-mass failed site by [OneOctave §2](OneOctave.md#2-a-test-using-one-successful-reference-site).

One may even sort $U_K$ by site and then entry date and take the ranks $\lceil i|U_K|/N\rceil$, $1\le i\le N$, for any $N\to\infty$ with $N\le |U_K|$. The same three proportions hold on this sublist. Every fixed site and date interval has empirical discrepancy at most $2/N$ by the rank spacing. First restrict to finitely many sites and their central date intervals, then use the arbitrarily small omitted mass. This reduces the number of continuations to test after constructing the lists. It gives no time bound for the preparation.

## 3. A deterministic choice with exactly $A_I-H_I$ extra terms per block

Here use the full block, dropping the progression and its multiplier in the **aggregate signed count**. This costs $o(1)$ in (2) by the progression replacement of PrefixCancellation §§2–4, including the true late-date comparison. In block $I$ write $D_I=A_I-H_I>0$ and let $Q_I$ be the right entries having $V\ne r$. Then $|Q_I|=L-H_I\asymp L$. The following selection uses only first records.

Assign every member of $Q_I$ fractional weight $D_I/|Q_I|$. The total weight $W=\sum_I D_I$ satisfies $W\sqrt K/2^K\to\lambda$ by N5401 (3). The site's law under these normalized weights tends to $\nu_*$ in total variation. In fact, for $v\ne r$ the full right fraction of site $v$ in a block has joint limit $Z_{h_v}(0)$ with the box coordinates, as in N5401 (3). The limiting weighted contribution before division by $\lambda$ is
$$
 \mathbb E\left[{\bf1}_{(Z_g(0),X_g)\in S}\,
       X_g\frac{Z_{h_v}(0)}{1-Z_g(0)}\right]=\lambda\nu_*(v)
$$
by conditional expectation. The denominator is bounded away from zero on the box. Pointwise convergence to a probability law implies total variation convergence. The weighted entry dates are tight on the central scale since each weight is $O(K^{-1/2})$, $W\asymp2^K/\sqrt K$, and ordinary entry dates are tight by W2217.

Round to zero and one keeping every block total exact and each total for a record (site, date) between its floor and ceiling. This is ordinary integral bipartite flow. Send $D_I$ units into each block, give each member a capacity-one edge to its record, and impose the indicated integer lower and upper bounds from records to the sink. The fractional flow is feasible, so an integral flow exists. Use a fixed tie rule. At any finite set of sites the central range contains $O_z(\sqrt K)$ dates, so the total rounding error there is $o(W)$. This retains the limiting site law and date tightness, hence also the three limiting proportions of §2.

Leave exactly these $D_I$ right entries out, leave $D_I$ reference entries out on the left by the same rounding applied to the $A_I$ copies there, and match all remaining reference entries to reference entries. Pair the remaining nonreference entries within their own block. The net signed contribution from the matched entries is $o(2^K/\sqrt K)$, by (2) and the identical limiting proportions for the selected right entries. Left reference misses are negligible by the ordinary date tightness for the chosen left entries and the same floor and ceiling control. This within-block conclusion is aggregate cancellation. Individual matches need not have equal outcomes.

Neither construction proves that the unmatched miss proportion tends to zero.

The [finite replay](check_site_surplus.py) checks exact record and site matching on the prescribed progression across complete octaves. To exercise the flow with small tables it also tests all blocks with positive ordering, using both $65536$ and a toy threshold of $16$. It checks 58 such blocks with 546 selected entries per arm. These small examples do not test the asymptotic box law.
