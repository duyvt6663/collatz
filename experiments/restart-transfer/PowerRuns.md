# Long runs of both labels among the exact endpoints of N4953

**Conditional written proof for independent review.** Use [N4953](TileChoice.md) and Solver 4's [N4463, §§1–2](https://research-crafter.com/p/collatz/map?step=N4463) on the permanent branch, including its comparison hypotheses and the estimates [N3169](https://research-crafter.com/p/collatz/map?step=N3169) and [N3330](https://research-crafter.com/p/collatz/map?step=N3330). We use the estimate for the cell variance in N4463 §2 as well as the sibling comparison. No numerical sizes are certified for the fixed constants here.

Let $c(w)$ be one if $w$ never reaches one under the shortcut, zero otherwise. Use the same levels, tiles, binary word and ternary restriction as in [N4953 (1)](TileChoice.md#a-single-prescribed-progression-per-level). Thus on $2^j\le u<2^{j+1}$ take
$$
 h=2\lfloor\beta j/2\rfloor,\quad p=\lfloor\nu\sqrt j\rfloor,
 \quad G=p+1,\quad u=1+2^h a,\quad
 X=(1+3^{h/2}a)/2^p\in\mathbb Z,\quad u\equiv b_C\pmod{3^h}.
$$
The class $b_C$ may be chosen separately on each tile $C$ to minimize the final count. The constants $\beta,\nu>0$ are sufficiently small and fixed. The endpoints at date $h+p$ are $X,3^G X-1$.

## Result

Put $V_i=3^i X$. For some fixed $0<\zeta<1/4$ and integer $K$, it suffices to count only starts with the following pattern.

* For **every** $0\le i\le\lfloor\zeta G\rfloor$, both $V_i$ and $V_i-1$ reach one.
* For **every** $G\le i\le G+\lfloor\zeta G\rfloor$, neither $V_i$ nor $V_i-1$ reaches one.
* In the entire array $0\le i\le G+\lfloor\zeta G\rfloor$, the number of changes of $c(V_i)$ between successive indices **plus** the number of indices where $c(V_i)\ne c(V_i-1)$ is at most $K$.

Write $P_j^*$ for the average over tiles of the fraction in the selected class satisfying all three conditions. Then
$$
          \text{one permanent failure}\quad\Longrightarrow\quad
                      \sum_{j\gg1} P_j^*/j=\infty .                    \tag{1}
$$
In particular a single failure would force such patterns with arbitrarily long runs, on one common integer $X$ for each pattern. Even with the smaller count, the required summable upper remains open. Each tile has the same class size up to exponentially small relative error, so the level fraction gives the same conclusion.

## 1. What has to be paid for

Use the N4463 permanent windows $B=\lceil b^{3/4}\rceil\le j<J$, $b\to\infty$, with $\lambda_j=\min(1,(j/b)^2)$. On level $j$ let $S_j$ be the fraction of parents $v$ with unequal labels on $2v,2v+1$. Set $Q_j$ to the average over aligned tiles $C$ of length $2^M$, $M=\lfloor\eta j/64\rfloor$, of the positive part of the mean of $c(2v+1)-c(2v)$ on $C$. Also let $R_j$ be the probability of unequal labels for two independent uniform inputs in a uniform aligned cell of length $2^{\lfloor\eta j\rfloor}$. Denote their window sums by
$$
 S=\sum_{j=B}^{J-1}\lambda_j S_j/\sqrt j,\qquad
 Q=\sum_{j=B}^{J-1}\lambda_j Q_j/\sqrt j,\qquad
 R=\sum_{j=B}^{J-1}\lambda_j R_j/j .
$$
For sufficiently small fixed $\eta$, N4463 §1 (1) and §2 (2) give
$$
 S+R\ll Q+o(1),\qquad \sum_{c(v)=1} v^{-2}\ll Q+o(1).                 \tag{2}
$$
The proof of [N4953, §3](TileChoice.md#3-charge-the-error-to-absolute-sibling-changes-on-smaller-levels), taking its small parameters sufficiently small, gives
$$
     Q\le\sum_{j=B}^{J-1}\frac{\lambda_j P_j}{G\sqrt j}+Q/4+o(1),    \tag{3}
$$
where $P_j$ counts only $c(X)=0,c(3^G X-1)=1$ with the same selection and averaging. The coefficient $1/4$ is permitted by reducing the error coefficient in that argument before fixing $\beta,\nu$.

To replace $P_j$ by $P_j^*$ we control two local comparisons at exponent $i$,
$$
       c(V_i)\ne c(3V_i),\qquad c(V_i)\ne c(V_i-1).                  \tag{4}
$$
The second at $i=G$ accounts for the minus one in the original endpoint. None of the comparisons is assumed independent.

## 2. A bound for either change on a prescribed progression

Fix a dyadic band $m\le j<2m$, restricted to the window. For an integer $0\le a\le 3\sqrt m$ use either $i=a$ throughout or $i=G+a$ throughout. Let $D_{j,i}$ be the sum of the two probabilities in (4), using the actual selected parents and averaging tiles. Uniformly in this choice and the ternary selections,
$$
 \sum_j \frac{\lambda_j}{\sqrt j} D_{j,i}
 \ll \sum_{m/2\le k<2m,\ k<J}\lambda_k
                  \left(\frac{S_k}{\sqrt k}+\frac{R_k}k\right)
                 +O(m^{-3}).                                         \tag{5}
$$
Here $\lambda_k$ is defined also below $B$. The sum on the left may be further restricted to any subset of the levels in this band.

### Progressions and an independent prediction

Write $W=V_i$ and $I=3^i 2^{-h-p}3^{h/2}C$, scaling the real interval before taking integers. As the selected parent varies, $W$ runs on one progression of stride $3^{3h/2+i}$ over $I$ with an endpoint translation of size $O(3^i)$. Indeed the start spacing is $2^{h+p}3^h$, and $X=2^{-h-p}3^{h/2}u+2^{-p}-2^{-h-p}3^{h/2}$. In particular the log length of $I$ is
$$
       M-\mu h-p+\alpha i,\qquad \alpha=\log_2 3,\quad\mu=1-\alpha/2 .
$$

Choose $t=\lfloor\kappa m\rfloor$ for sufficiently small fixed $\kappa$ compared with $\eta$ and the seed allowance. Take $\beta$ sufficiently small as well. Up to exponentially small total variation error the $t$ low bits of $W$ are uniform, by the odd stride and the tile length. For either pair $W,3W$ or $W,W-1$ let $A_t$ denote lack of an aligned meeting through $t$ steps. The odd counts are adjusted by adding one to the $3W$ arm only. Agreement of adjusted counts cancels slopes, so $A_t$ depends only on these bits. By N3330 for initial states $(1,0)$ and $(0,-1)$, in the ideal uniform experiment
$$
       \Pr(A_t)\ll 1/\sqrt t,\qquad
       \mathbb E[\mathbf1_{A_t}|K_t-t/2|]\ll 1                         \tag{6}
$$
for the count $K_t$ of either arm. For the second bound split the time indices into blocks $[s,\min(2s,t))$ with dyadic $s$, and the initial bit. For the centered increment $Z$ on such a block,
$$
 \mathbb E[\mathbf1_{A_t}|Z|]
 \le(\Pr(A_t)\,\mathbb E[\mathbf1_{A_s} Z^2])^{1/2}
 \ll(s/t)^{1/4}.
$$
Here each arm has conditionally fair future bits by its odd slope. Sum the geometric bound.

For each integer $l\in[0,t+1]$ let $p_l$ be the mean of $c$ on $2^{-t}3^l I$. Conditional on a word of $t$ low bits of $W$, the mean label on each arm equals $p_l+O(m^{-6})$ where $l$ is that arm's adjusted count. This is the same [one-progression comparison](TileChoice.md#1-two-kernels-on-the-same-tile) as N4953. The image stride is $3^{3h/2+i+l}$ on an interval of log length $M-\mu h-p+\alpha i-t+\alpha l$ with translation at most $O(2^{t+2}3^i)$. The lengths remain exponential in $m$, the translations cost exponentially little and $3h/2+i+l$ can be made a sufficiently small fraction of every log length for N3169 with this error power.

Set $l_*=\lfloor t/2\rfloor$. Independently predict both labels by the same Bernoulli bit of mean $p_{l_*}$. A mismatch in (4) requires $A_t$ and at least one prediction error. For a bit of mean $p_l$ its chance to differ from the independent bit is at most
$$
                  |p_l-p_{l_*}|+2p_{l_*}(1-p_{l_*}).
$$
After averaging on active words the variance term therefore costs $O(m^{-1/2})$ times $2p_{l_*}(1-p_{l_*})$. Telescoping the absolute differences over the intermediate exponents costs at most
$$
                \sum_{l=0}^t e(l)|p_{l+1}-p_l|,
$$
where $e(l)$ is the sum over the arms of the probabilities that $A_t$ holds and the path of consecutive integers from the adjusted count to $l_*$ crosses the edge $l,l+1$. In the ideal experiment these weights depend only on $t$ and the choice of comparison. By (6) their sum is $O(1)$ and their mass outside $|l-t/2|\le t/20$ is exponentially small by binomial tails.

### Charging the two costs

For central $l$, let
$$
           k=j+\lfloor -\mu h-p+\alpha i-t+\alpha l\rfloor.
$$
The real intervals $2^{-t}3^l I$ over tiles partition a scaled octave inside levels $k,k+1$ with $j/2<k<k+1<j$ for large $j$. The strict upper inequality follows from $(1/2+1/20)\alpha<1$ and $i=O(\sqrt m)$. As in N4953, $p_{l+1}-p_l$ equals the mean of $c(3v+2)-c(v)$ over the scaled interval up to $O(m^{-6})$ by N3169. Thus the tile average of its absolute value is $O(S_k+S_{k+1}+m^{-6})$.

For $l=l_*$ the scaled intervals have log lengths at most $M+O(\sqrt m)$, much smaller than $\lfloor\eta k\rfloor$ or $\lfloor\eta(k+1)\rfloor$. The tile average of $2p_{l_*}(1-p_{l_*})$ is $O(R_k+R_{k+1})$ up to exponentially small error. Indeed discard intervals crossing an aligned large cell boundary, a negligible proportion by the length ratio. Inside a cell the sum of the smaller interval variances weighted by their lengths is bounded by the full cell variance times its length by concavity, adding the unused part if necessary. Rounding the real intervals costs exponentially little.

For fixed band, $a,l$ and either rule for $i$, each $k$ occurs only a bounded number of times as $j$ varies. The expression before rounding is $(1-\mu\beta)j+b\sqrt j+\text{constant}+O(1)$ with bounded $b$, so its smooth part has derivative bounded below by $1/2$ for large $m$. Weights at the two scales are comparable. Sum for each $l$ first, then use $\sum_l e(l)\ll1$. This proves (5).

## 3. Imposing all nearby labels

Take $\nu<1/2$ and $0<\zeta<1/4$. Among original positive switches the failure of either specified run requires a comparison (4) to be unequal for some $i=a$ or $G+a$, $0\le a\le\lfloor\zeta G\rfloor$. If the change count exceeds $K$, charge at most $1/K$ times the sum of the indicators in (4) over $0\le i\le G+\lfloor\zeta G\rfloor$. In the bound for $P_j-P_j^*$ divide by $G\asymp\nu\sqrt m$. Summing (5) over at most $O(1+\zeta\nu\sqrt m)$ indices for the runs and $O(1+\nu\sqrt m)$ for the change count gives a coefficient
$$
                 O(\zeta+1/K+1/(\nu\sqrt m))
$$
on its right-hand sum. The enlarged dyadic ranges have bounded overlap. Terms below $B$ are $o(1)$ since $S_k\ll k^{-1/2}$ by N3330, $R_k\le1$ and the taper gives $O((B/b)^2)$ there. Consequently
$$
 \sum_{j=B}^{J-1}\frac{\lambda_j(P_j-P_j^*)}{G\sqrt j}
                \ll (\zeta+1/K+o(1))(S+R)+o(1).
$$
Choose $\zeta$ sufficiently small and $K$ sufficiently large, then take $b$ large. By (2) this is at most $Q/4+o(1)$. In (3) the resulting weighted sum for $P_j^*$ is at least $Q/2-o(1)$. Convergence of (1)'s series would make it tend to zero and exclude every failure by (2). This proves (1).
