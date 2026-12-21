# A larger minimum delay in Solver 4's adaptive first-fall test

**Conditional corollary for independent review under [N5115](https://research-crafter.com/p/collatz/map?step=N5115).** Assume [W2312](https://research-crafter.com/p/collatz/docs/W2312) with its inputs and [N5113](OrderedClocks.md). Keep the notation of W2312, including the particular auxiliary starts, the same adaptive choices of bands and the original Gaussian weights. Let $b_j=\lceil(\ln j)^8\rceil$. For sufficiently large fixed $A$ put
$$
          g_b^+=\max\left\{g_b,\left\lfloor\sqrt j/(\ln j)^A\right\rfloor\right\}.
$$
Use this larger required delay in W2312 (1) at **every** candidate level. Write $U_a^+(j)$ for the resulting (2). Thus $U_a^+(j)\le U_a(j)$.

* The upper bound W2312 (3) on the genuine disagreement score still holds with $U_a^+$, for the same finite deadlines or for the permanent score. The errors there are unchanged in order.
* The comparison from separated higher blocks in W2312 (5) still gives
$$
                A_a(j,k)\ll U_a^+(j)+(\ln j)^{-3/2}
$$
uniformly for $.41j\le k\le .43j$, for either direction and either permitted mark rule.

At small levels, for instance $b$ of order $(\ln j)^8$, the new delay grows faster than every power of $\ln j$. This tightens the test but retains the lower obstruction. There is no estimate here showing the new cost itself is small.

## Actual siblings

All the candidate thresholds $2^{b+1}$ have log heights between $b_j$ and $.30j$ eventually. Thus [N5113 (1)](OrderedClocks.md) adds the new delay simultaneously, with the same sign as W2305 by overlap. Its cost in the raw score above level $L$ is $O(1/\ln L)$. Keep the original delay too. On the retained disagreements W2312's covering proof works verbatim with the new threshold, since every retained pair in a good band is still covered. No new selection cost or use of artificial marks for the true score is needed.

## The two higher starts

This part needs a separate check because these are not siblings. Use the common absolute clock of W2312 §2. The marginal density at each launch is bounded by a constant times ordinary uniform on level $k$. This is enough for all single-trajectory exceptional sets in [N5113](OrderedClocks.md). Apply its proof with $H_0=k/3$, the same $q$ as there, $K=\lceil D_0\ln\ln j\rceil$ with $D_0$ sufficiently large, and bottom log height $b_j$. The smooth comparisons now have the same fixed ratios with respect to $k$. There is no prefix cost or $1/\sqrt j$ survival factor in this application.

On opposite marks the proof of W2312 Sections 3 and 4 already gives consistent order on the whole lower descent except at cost $O((\ln j)^{-3/2})$, including all the $H_i$ from $H_0$ through $H_K$. It covers the intervening running minima by the local bounds there, not just prescribed band levels. Use the delay given by its $R_H$ at and above $H_K$. In fact $H_K\asymp j/(\ln j)^{C_*}$ for fixed $C_*=D_0\ln(1/q)$. For $H_K\le b+1\le .30j$ the original $g_b$ alone dominates $\sqrt j/(\ln j)^A$ for $A>C_*/2+6$. On the site branch retain the exclusion of sites above $2^{b_j/4}$.

For clarity the local opponent test of N5113 §3 still applies. If the two launches are $(x_i,d_i,q_i)$, use tags $q_i+K_{t-d_i}(x_i)$ at the common absolute date $t$. Their initial linear parts have the same base $2^{j+s}$ by W2312 (4), and the launch errors are at most two. Both have launched by either first entry at $H_0$, by halving and the $O(\sqrt j)$ launch delay. At the earlier first entry at $H=H_i$, $i<K$, the ratio of the two states is $3^g(1+O(j2^{-H}))$ for their adjusted tag difference $g$, exactly as in N5113. Indeed the relative launch errors are $O(2^{-k})$, every earlier input exceeds $2^H$ on its own clock and the total duration is $O(j)$ outside the single-arm exceptions. First-entry delays are measured in absolute time. If the next delay is small and the durations typical, then $0\le g\ll\sqrt H$ and the later state is $3^g$ times the earlier plus an integer of log size $O(\sqrt H)$. The arms stay above $2^{b_j/4}$ for the next $\lfloor\lambda H\rfloor$ steps by halving. A meeting there contradicts opposite marks by W2312 §2.

Consequently the frequent large gaps of N5113 (3) and its weighted identity (4) apply. The launch offsets in the clocks cancel in differences of delays. They also cancel when measuring a trajectory's own deviation in N5113 (6). The extra exceptions therefore cost $O(e^{-cK}+b_j^{-4})=O((\ln j)^{-2})$, and the log lead from $H_K$ down through $b_j$ exceeds $1+\sqrt j/(\ln j)^A$. Halving converts this to the required delay for every remaining threshold. Strict first falls can be obtained directly with strict crossings in the proof, changing none of the crossing brackets except for a bounded endpoint slack.

Now W2312 §5 uses the same marginal prices and the same good levels. Each surviving pair is covered with the larger delay. This proves the second assertion, including the error uniform in $k$.
