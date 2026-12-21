# Simultaneous stability under exponentially large shifts

The restriction in [the runs proof](PowerRuns.md) can include exponentially large neighborhoods throughout **both** runs. Fix $0<\varepsilon<1$, take $\gamma>0$ sufficiently small and reduce $\zeta$ if necessary. For $j\in[m,2m)$ with $m$ dyadic put $L=2^{\lfloor\gamma m\rfloor}$. Additionally require the following for at least a $1-\varepsilon$ fraction in Lebesgue measure of $e\in[-L,L)$, simultaneously for each retained shift.

* For **every** $0\le i\le\lfloor\zeta G\rfloor$, $\lfloor3^i(X+e)\rfloor$ reaches one.
* For **every** $G\le i\le G+\lfloor\zeta G\rfloor$, $\lfloor3^i(X+e)\rfloor$ never reaches one.

The divergence (1) remains necessary. In particular every such $V_i$ has at least a $1-\varepsilon$ proportion of the same label among **all integers** in $[V_i-3^iL,V_i+3^iL)$. Indeed the floor of the shifted argument is uniform there for uniform $e$. The two runs refer to the same shifts.

## Two changes to the comparison bound

The comparison (5) in the runs proof works with either of these modifications. All offsets in a given comparison are fixed on the level and independent of the individual input.

1. Compare $V_i$ and $V_i+b$ for an integer $|b|\le2^w$, where $w\le 2\gamma m$. The bound acquires a factor $O(\sqrt{1+w})$. In fact N3330 at gap zero and offset $b$ now gives $\Pr(A_s)\ll\sqrt{1+w}/\sqrt s$. The case $b=0$ costs zero. The dyadic Cauchy–Schwarz estimate in (6) on each block becomes $O(\sqrt{1+w}(s/t)^{1/4})$. Both the total crossing weights and the central variance charge therefore acquire at most the same factor. If $b$ varies with the level, use a common envelope as justified below.
2. Compare $W=V_i+b$ and $3W+b'$ for any such $b$ and $b'\in\{0,1,2\}$. The bound acquires only a constant factor. The progression of $W$ has unchanged stride and the initial affine states $(1,b')$ belong to a fixed finite set. Sum the three corresponding envelopes if $b'$ varies.

In both cases the larger translation is harmless. At the image it adds at most $O(3^l 2^{-t}2^w)$ on the interval $2^{-t}3^l I$, exponentially smaller than its length for sufficiently small $\gamma$. No conditional uniformity of future labels is used.

For the first comparison one can allow varying $b$ by a direct envelope bound. On each dyadic block as in (6), the fourth moment of the centered increment $Z$ conditional on the initial digits is $O(s^2)$ by the fair marginal law. Thus
$$
 \mathbb E[\mathbf1_{A_t}|Z|^2]
    \le(\Pr(A_t)\mathbb E[\mathbf1_{A_s}Z^4])^{1/2}
    \ll\sqrt{1+w}\,s^{3/4}t^{-1/4}.
$$
Summing square roots of these bounds by the triangle inequality in $L^2$ gives
$$
       \mathbb E[\mathbf1_{A_t}|K_t-t/2|^2]\ll\sqrt{1+w}\sqrt t.
$$
Hence all crossing weights are dominated by a constant times
$$
        \frac{\sqrt{1+w}}{\sqrt t}
           \min\left(1,\frac{t}{1+(l-t/2)^2}\right).
$$
This has total mass $O(\sqrt{1+w})$. Outside the central range one can still use the unconditional exponential binomial tail. This supplies the common envelope before summing over levels, even for offsets varying with $j$.

## One shared shift

Fix a real $e\in[-L,L)$ and put $W_i=V_i+\lfloor3^i e\rfloor$. Charge the two anchor disagreements $c(V_0)\ne c(W_0)$ and $c(V_G)\ne c(W_G)$ by the first comparison with $w=\lceil\gamma m+\alpha(1+\nu\sqrt{2m})\rceil+2$, where $\alpha=\log_2 3$. This is at most $2\gamma m$ eventually. For subsequent powers in either run,
$$
                    W_{i+1}=3W_i+b'_i,\qquad b'_i\in\{0,1,2\}.
$$
Thus each step costs only the second comparison, with the same bound on the initial shift if $w$ is increased by $\lceil\alpha(1+\nu\sqrt{2m})\rceil$. The increased bound still satisfies $w\le2\gamma m$ for all large $m$.

Average over $e$ before making any selection by labels. On the events retaining the original runs, a violation of the additional requirement means more than an $\varepsilon$ fraction of shifts cause at least one of these disagreements. Charge the average divided by $\varepsilon$. After division by $G$ as in §3 of the runs proof, the resulting coefficient on the right side of (5) is
$$
     O\left(\frac{\sqrt{1+w}+1+\zeta\nu\sqrt m}
                    {\varepsilon\nu\sqrt m}\right)
       \ll \varepsilon^{-1}\left(\zeta+\sqrt\gamma/\nu+o(1)\right).
$$
Choose $\zeta$ and $\gamma$ small after fixing $\varepsilon,\nu$. This cost can be absorbed by (2) just as in (3), reserving a smaller fixed allowance for each discarded term. This proves the assertion.
