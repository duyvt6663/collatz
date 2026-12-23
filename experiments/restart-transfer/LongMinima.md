# What a longer parity estimate buys for the full minimum record

**Conditional transfer for independent review.** This separates a computer-assisted input from the elementary estimates in [CriticalFloor](CriticalFloor.md) and [MinimumRecords](MinimumRecords.md). The proof extends the length of the cut in [W2614 §2](https://research-crafter.com/p/collatz/docs/W2614). It does not improve the long-path exponent or the true first-passage bound already in [W2555](https://research-crafter.com/p/collatz/docs/W2555). We retain finite deadlines, the launch range, the first occurrence of the minimum and its odd count.

## 1. A sufficient hypothesis

Use $T(2u)=u,T(2u+1)=3u+2$, $\alpha=\log_2 3$, $\rho=1/\alpha$, $D_i=i-\alpha K_i$ where $K_i$ counts odd departures. Write $t=.6309$, $h=H_2(t)$, all logs binary. Suppose $1-h<c<2(1-h)$, and assume there are fixed $L>2$ and $\lambda>0$ with
$$
 \#\{2^a\le w<2^{a+1}:D_i(w)\le\lambda a
                 \ \text{for }i\le\lfloor La\rfloor\}
                   \ll 2^{(1-c)a}.                                  \tag{H}
$$
This is only the first path estimate in W2555 §2 on a single octave, with the sign of the height reversed. For $c=.07348964$ it uses the first-row assumptions there, including the operator estimates. We have not independently certified them. No uses below of (H) are unconditional.

Use $E_b=\{2^b\le v<2^{b+1}:K_i(v)>ti\ (1\le i\le b)\}$, $0\le\omega(v)\le1/v$ and $X_N(v)=\min_{0\le i\le N}T^iv$. Then for some fixed $C$ and all integers $A,J\ge0$ and $N\ge C(1+A+J)$,
$$
 \sum_{b\ge A+J}\ \sum_{v\in E_b,\ X_N(v)\ge2^A}\omega(v)
                  \ll 2^{-cA}\frac{2^{-(1-h)J}}{\sqrt{1+J}}.          \tag{1}
$$
For separate horizons $N_b\ge C(1+b)$, form the record weights $W_{b,N_b}(x,d,k)$ in [MinimumRecords §1](MinimumRecords.md). Then for $1-c<\gamma\le1$,
$$
 \sum_b\sum_{x\ge2^A,d,k} W_{b,N_b}(x,d,k)^\gamma
                          \ll_\gamma 2^{-(\gamma-1+c)A}.              \tag{2}
$$
Infinite horizons are allowed in both results. For $\gamma=H_2(\rho)$ the exponent in (2) is greater than $.0234$ for the cited first row. Neither estimate imposes an upper bound on the time at which any permanent failure first visits its least integer.

## 2. Proof

Take rational $t<q<\rho$ so close to $\rho$ that $\delta=1-\alpha q$ has $\delta L<\lambda$. Take a fixed integer $H>L+4+4/\delta$. From $v\in E_b$ cut at the last minimum $l$ of $K_i-qi$ through $H(1+b)$, with $k'=K_l$, $w=T^lv$. If $w>2C_q$ in the notation of [CriticalFloor (3)](CriticalFloor.md), then
$$
 w\le v,\qquad a=\lfloor\log w\rfloor\le b,\qquad
 \delta l\le l-\alpha k'\le b-a+2 .
$$
All nonempty prefixes from $w$ through at least $\lfloor La\rfloor$ have odd fraction greater than $q$. Consequently $D_i(w)<\delta i\le\lambda a$ there. By (H) there are $O(2^{(1-c)a})$ possible $w$ in octave $a$, over all launch octaves at once.

For any observation time through or beyond the whole cut, $w$ and its continuation preserve the original minimum and exact first arrival parameters by the strict suffix inequality. At $b=a+j$ there are $O(1+j)$ choices of $(l,k')$ by the bounds on $l-\alpha k'$ and $l$. At fixed $w,b,l,k'$ all starts give a single record since $N_b-l$ is fixed. By the translated interval estimate of W2614 (8), also proved in [CriticalFloor §5](CriticalFloor.md) before summing over dates, their weight is
$$
                    \ll 2^{-a} 2^{-(1-h)j}(1+j)^{-3/2}.              \tag{3}
$$
For (2), raise this to $\gamma$ before summing over $l,k'$ and $j$. This costs $O_\gamma(2^{-\gamma a})$ per $w$. Since $w\ge x$, (H) and a geometric sum over $a\ge A$ give (2). For small $w$, $x$ is bounded and there are $O((1+b)^2)$ records by [MinimumRecords §4](MinimumRecords.md). Their mass is exponentially small in $b$ by eligibility. This also covers the small cuts for bounded $A$.

For (1), initially assume $2^A>2C_q$ and an available horizon of $H(1+b)$ at each $b$. Sum (3) over $l,k'$ and $j\ge(A+J-a)_+$, then use (H). After division by the right side of (1), the term for $a=A+i$ is bounded by $O(2^{-(c-(1-h))i}\sqrt{1+i})$. These terms sum since $c>1-h$. Bounded $A$ follow from the original $t$ count. For a common horizon, discard $b>2A+J$ by the $t$ count, using $2(1-h)>c$. For the remaining octaves $C=2H$ suffices.

In particular (1) holds on the site law of [W2369](https://research-crafter.com/p/collatz/docs/W2369) up to a constant by its atom bound and the finite small-site adjustment. For a nonempty set $S$ of true failing unit minima, $F=\min S$, we have $\nu(S)\gg1/F$ as in W2614 §4. Thus on those inputs
$$
 \nu\{v:X_\infty(v)\in S,\ v\ge2^J X_\infty(v)\}
                 \ll \nu(S)^c\,2^{-(1-h)J}(1+J)^{-1/2}.
$$

The [finite cut replay](check_minimum_records.py) tests the extension of the horizon, keeping the first date even on repeated trajectories. It does not verify (H).
