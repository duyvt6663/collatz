# Most dates in a nearly linear range suffice on one window

**Optional consequence of [DiagonalDates §§2–3](DiagonalDates.md).** Here the window parameter $K$ is arbitrary. Fix any $\sigma>0$, let $N=\lceil K(\ln K)^\sigma\rceil$, $H=4N$, and draw an integer $D$ uniformly from $[N,2N]$. Use the same adjacent observations at dates $D+j+26$, retaining just the single window $\lceil K^{.54}\rceil\le b\le 2K$. In particular the last date needed is at most $6N+26$.

Use the modified W2394 decoder and the individual site functionals $l_p$ of its §4 on this one window. For specificity take $R=\lceil A\log_2\ln K\rceil$ in its group construction, with any fixed $A>0$ and $\lambda$ sufficiently small that $2A\lambda<\sigma$. Use $M_K=(\ln K)^{D_0}$ with $D_0>2A+2$ and $D_0\gamma>2A\lambda+2$, as in W2394 §3. Then
$$
              \mathbb E_D\max_p
        |l_p(R_K\widehat a_K(D))-Q|^2\longrightarrow0 .
$$
This statement concerns the true finite answers. There is no claim about a terminal array for artificial labels in this version.

**Proof.** The terminal array at $H$ is exponentially small since $D\le H/2$. Indeed almost every start in octave $H$ has more than $H/3$ odd steps in its first $H$ updates, so it cannot hit by $D+H$. Apply Haar orthogonality after subtracting one. The progression error in DiagonalDates §2 contributes only an inverse power of $K$ to the input norm.

In DiagonalDates §3 average the arrival estimate in $D$. At each fixed level $l$ and site, the sum of its Gaussian kernel including the factor $l^{-1/2}$ over every integer $D$ is $O(1)$. The site weights are summable. Hence averaging and summing over the levels costs $O(K/N)$ in squared norm besides inverse powers of $K$. For each site the probability of switching over the synthesis window is $O(K/N)$, since crossing its finite threshold requires $D$ to belong to a specified interval of length $O(K)$. Thus the $L^2(D)$ triangle inequality gives
$$
                (\mathbb E_D E_K^2)^{1/2}
          \ll \sqrt{K/N}\sum_i(1+i)2^{-\gamma i/2}
          \ll \sqrt{K/N}.
$$
All other terms of the W2386 synthesis and W2394 deletion have the same bounds as before. For some fixed $\delta>0$ the expected squared decoder error is consequently
$O(K/N+K^{-\delta}+M_K^{-\gamma})$.
The squared operator norms of all $l_p$ are $O((\ln K)^{2A\lambda})$ by the same coefficient estimate as W2394, so the expected squared maximum error still tends to zero. Finally $D+K-\lfloor cK\rfloor$ exceeds $N/2$ eventually. The bounded-target argument in DiagonalDates §4 gives $l_p(g_K)\to Q$ uniformly in $p,D$ by summability of $v^{-2}$. This proves the claim.
