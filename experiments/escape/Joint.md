# A single rational variation test with a lag at most one quarter of the bit length

**Addendum to [Rotation](Rotation.md), written proof for review.** This strengthens its first absolute moment formula (1) to a single moving limit. The squared formula there still uses the stated order of limits. All definitions and the two alternative choices of row are as in §§1–2 of that note.

Let $q$ be a positive integer, $r=\lfloor q\log_3 2\rfloor$, $\delta=\{q\log_3 2\}$, and $\lambda=3^r/2^q$. As $M\to\infty$ allow $q$ to vary with $\delta\to0$ and $q/(M\delta^2)\to0$. For **every** block start $N\ge1$, uniformly,

$$
 \boxed{\frac{1}{2M(1-\lambda)}\sum_{t=N}^{N+M-1}|B_{t+q}-B_t|
       \longrightarrow \frac{2W}{\ln3}.} \tag{3}
$$

The expression on the left is rational. For an explicit schedule take $M\ge16$ and maximize $3^{\lfloor q\log_3 2\rfloor}/2^q$ over $1\le q\le\lfloor(\log_2 M)/4\rfloor$. Use integer powers and comparisons throughout. The irrational rotation gives $\delta\to0$, and $1-\lambda\ge2^{-q}\ge M^{-1/4}$ ensures the growth condition. In particular a zero lower limit of these unsigned differences divided by $M(1-\lambda)$ on **any** moving blocks would rule out escape. This has not been proved. The estimate does not by itself bound $W$ more closely than the full row.

## Proof

Choose a maximizing parent per row entry and follow only edges staying inside the previous row. Each child has at most one chosen parent, and a parent has at most one child since forward evolution is deterministic. This partitions the entries over time into finite or infinite chains. The sum of their initial weights is finite by §2, bounded by $Q_1+\sum e_t$. Along a chain write $v_t$ for the destination, $u_t=V_t(v_t)$ and $b_t=u_t 3^{x_t}$ with $x_t=\{\log_3v_t\}$. Extend $u_t,b_t$ by zero outside the chain. The weights $u_t$ are nonincreasing after the chain starts. Write $a$ for its initial weight. In particular $0\le b_t\le3a$ and $B_t$ is the sum of the $b_t$ over chains.

For one chain put $z_t=b_{t+q}-\lambda b_t$. When both dates belong to it,

$$
 x_{t+q}=x_t-\delta+\ell_t+E_t,\quad
 E_t=\log_3(u_t/u_{t+q})\ge0,\quad \ell_t\in\mathbb Z,\quad
 z_t=\lambda(3^{\ell_t}-1)b_t.
$$

These follow directly from the product formula and the phases. If $z_t<0$ then $\ell_t\le-1$, so $E_t>\delta$ and $u_{t+q}\le\lambda u_t$. The same weight inequality holds when the chain terminates before $t+q$. Thus, over the block, writing $s^+=\max(s,0)$ and $s^-=(-s)^+$,

$$
 \sum_t z_t^-\le\frac3{1-\lambda}\sum_t (u_t-u_{t+q})^+
 \le \frac{3qa}{1-\lambda},\qquad
 \sum_t z_t^+\ll a(M\delta+q/\delta). \tag{4}
$$

The positive decreases telescope separately on the $q$ residue classes after the chain starts. For the second bound sum $z_t=(1-\lambda)b_t+(b_{t+q}-b_t)$ and use the first bound. The boundary terms cost $O(qa)$.

Put $Z_t=B_{t+q}-\lambda B_t$ and $C_t=(1-\lambda)B_t$. Summing (4) over all chains gives $\sum Z_t^-=O(q/\delta)=o(M\delta)$. For the main point we claim

$$
 \sum_t\min(Z_t^+,C_t)=o(M\delta). \tag{5}
$$

Fix $\varepsilon>0$. Outside a finite list of chains the sum of initial weights can be made smaller than $\varepsilon$. By (4), this costs $O(\varepsilon(M\delta+q/\delta))$ in (5). In the finite list, chains whose weights tend to zero can be cut at fixed dates so the sum of their remaining starting weights is at most $\varepsilon$. Treat each cut as a decomposition of $b_t$ into two sequences with disjoint time supports, and use $(z+z')^+\le z^++(z')^+$. Their tails have the same small cost, and finite pieces affect only boundedly many positive differences, since a positive difference requires a nonzero entry at $t+q$.

It remains to handle a fixed chain whose weights tend to a positive number $a_\infty$. The number of dates with $z_t>0$ is at most $M\delta+O_{\rm chain}(q/\delta)$. Indeed ignore at most $q$ dates crossing its beginning. For the remaining consecutive dates on the chain, $\sum E_t\le q\log_3(a/a_\infty)$ by telescoping. Also $\sum\ell_t\le M\delta+q$ by the phase identity. Negative $\ell_t$ have $E_t>\delta$ and $|\ell_t|\le1+E_t$, so their combined magnitude is $O_{\rm chain}(q/\delta)$. This bounds the number of positive $\ell_t$ as claimed. Since $C_t=O(\delta)$ uniformly, that chain contributes at most $O_{\rm chain}(M\delta^2+q)=o(M\delta)$ to (5). First take the limit for the finite list and then decrease $\varepsilon$. This proves (5) with all bounds uniform in $N$.

Finally $\sum_t Z_t=\sum_t C_t+O(q)$ and

$$
 |B_{t+q}-B_t|=Z_t+C_t+2Z_t^- - 2\min(Z_t^+,C_t).
$$

Consequently the left side of (3) equals $M^{-1}\sum_{t=N}^{N+M-1}B_t+o(1)$. The uniform mean in §4 of [Rotation](Rotation.md) gives $\int_0^1 F_{g_B}=2W/\ln3$, proving (3).
