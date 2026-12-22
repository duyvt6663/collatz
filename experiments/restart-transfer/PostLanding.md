# The sharp size of later visits outside a sparse set

**Proof for independent review.** This addresses the tradeoff in [N3049 §5](https://research-crafter.com/p/collatz/map?step=N3049) for the original $.60$ landing. It keeps a power estimate on the discrepancy and takes the exceptional count below the critical entropy exponent. The same argument gives matching upper and lower bounds for the **short** landing, with the order of the logarithmic factor included.

The exceptional set is essential to the proof. It includes every sufficiently late visit from one fixed small seed. This is precisely where a single escaping ray could violate a conclusion about all targets.

## 1. Statement

Use the setup of [LandingWindow](LandingWindow.md), $q=3/5$, $M=4096$, $\alpha=\log_2 3$, $p=H_2(1/\alpha)$, $h=H_2(q)$ and $\delta=1-h=.02904940\ldots$. Write $I_Y=[Y,2Y)$, $J=H_1$ for the short landing (one bit length), $H$ for the original long landing, $\tau_v$ for first arrival, and
$$
             B_Y=Y^{-\delta}(1+\log Y)^{-3/2}.
$$
Use N2673 as in LandingWindow. For the exception count use [LinearRecords](LinearRecords.md) with N2710. With the elementary image estimate alone one may replace the exponent $\nu$ below by any number greater than $.95$.

For some $\nu<p$, there are sets $E_Y\subset I_Y$ of size $O(Y^\nu)$, containing all periodic vertices of the shell, such that
$$
   \boxed{\displaystyle
    \sup_{X\ge1}\ \sum_{v\in I_Y\setminus E_Y}
                   \Pr_X(J\le\tau_v<\infty)\ll B_Y .}                \tag{1}
$$
This includes the long test by $J\le H$. In fact for some $c>0$ the right side for $H$ can be replaced by $O(Y^{-\delta-c})$ using N2710.

For odd vertices put $G$ and $G_s$ equal to the pre-landing functions of [N3038 (1)](https://research-crafter.com/p/collatz/map?step=N3038) and [IncomingWords](IncomingWords.md) respectively, and let $\Phi$ be the stationary density of N566. With the first-hit identity of [N565 §5](https://research-crafter.com/p/collatz/map?step=N565),
$$
 \begin{aligned}
    \sum_{v\in I_Y\setminus E_Y,\ v\ {\rm odd}}(\Phi(v)-G(v))/v
               &\ll Y^{-\delta-c},\\
    \sum_{v\in I_Y\setminus E_Y,\ v\ {\rm odd}}(\Phi(v)-G_s(v))/v
               &\asymp B_Y,\\
    \sum_{v\in I_Y\setminus E_Y,\ v\ {\rm odd}}(G(v)-G_s(v))/v
               &\asymp B_Y.                                         \tag{2}
 \end{aligned}
$$
In particular the last two orders apply also to the corresponding shell **averages** without division by $v$. The lower bound in the second line persists if one additionally discards any $o(YB_Y)$ vertices. A positive contribution of this size is forced by ordinary short labels whether or not there are permanent failures.

## 2. Which targets to discard

Write $F$ for full forward closure. Use [LateImages §§2,5](LateImages.md) with some $\theta<p$ and $N=\lceil C_0(1+\log(2Y))\rceil$ for the improved large-multiple image bound. Take
$$
       E_Y=I_Y\cap\left(F([1,Y^{.973}])\ \cup\ F(T^N([1,2Y]))\right).
$$
The second set costs $O(Y^\theta\log Y)$. In the first apply LateImages (5) with $W=Y^{.973}$, using the improved closure estimate in place of the elementary one. Its other powers are $2(.973)-1=.946$ and $.973\cdot .9655<.94$. These are strictly below $p$. This proves the claimed size after absorbing logarithms. Any orbit has at most $N$ visits to the remaining shell, since no such visit is possible at least $N$ steps after its first visit. This also excludes periodic targets. Every ancestor of a remaining target exceeds $Y^{.973}$.

## 3. A weighted count for early visits

Let $b=\lfloor\log u\rfloor$. Above a fixed size, every short label $u$ in this octave has $K_j(u)>qj$ through $b$ by LandingWindow §3. Its probability as first short label is $O(1/u)$ uniformly in the initial cutoff. We count labelled orbits visiting $I_Y$ at dates $0\le i<b$.

We use the ballot argument also seen in [W3073 §4](https://research-crafter.com/p/collatz/docs/W3073) and retain a marked earlier multiplier. Under independent Bernoulli$(q)$ bits put $S_j=K_j-qj$ and $A_i=3^{K_i}/2^i$. For $\gamma=1/8$ we have
$$
     r=\mathbb E_q A_1^\gamma
       =(.4+.6\cdot3^{1/8})2^{-1/8}<1.
$$
For a length $b$ word, its reciprocal probability is $2^{hb}((1-q)/q)^{S_b}$. There exist constants $r_1<1$ and $C_1$ such that, for every $D>0$ and $0\le i\le b$,
$$
 \#\{S_j>0\ (1\le j\le b),\ A_i\ge D\}
 \le C_1\frac{2^{hb}}{(1+b)^{3/2}}
                      \min(1,r_1^i D^{-\gamma}).                     \tag{3}
$$

Here are details for the prefix factor. For $z,a\ge0$, the probability of staying nonnegative for $n$ steps from $z$ and ending at a specified $a$ is at most
$$
                   C(1+z)(1+a)(1+n)^{-3/2}.
$$
For one-sided survival alone use $O((1+z)/\sqrt{n+1})$ for the walk or its negative. Indeed for $z<\sqrt n$ stop at the first exit from $[0,\sqrt n)$ or at $n$. The stopped value $U$ is in $[-1,\sqrt n+1]$. For the bounded stopping time $\tau$, the first two martingale identities give $\mathbb E U=z$ and $\mathbb E U^2=z^2+q(1-q)\mathbb E\tau$. Bounding $U^2$ by $(\sqrt n+1)(U+1)+1$ shows that running for all $n$ steps costs $O((1+z)/\sqrt n)$ in probability. The same bound for reaching the upper barrier follows from the first moment of $U+1$. Larger $z$ require only the trivial bound. Apply survival to the first third from $z$ and the reversed last third from $a$ with negated increments. Given these two independent pieces, the middle third needs one binomial atom, costing $O((1+n)^{-1/2})$. This proves the claim.

Sum over $a$ with weight $((1-q)/q)^a$. This gives (3) with the first member of the minimum. For $i\le b/2$, condition on the first $i$ bits. The survival and terminal weight of the remaining part cost at most $C(1+i)(1+b)^{-3/2}$, since $0\le S_i\le i$ on the event. Apply $\Pr_q(A_i\ge D)\le r^i D^{-\gamma}$. For $i>b/2$ just drop survival and use the same probability, bounding the terminal weight by one on the original event. Both polynomial factors can be absorbed by choosing $r<r_1<1$. This proves (3).

For $b\le 1.01\log Y$, the additive part of $T^i u$ is at most $(3/2)^b=o(Y)$. A visit requires $A_i\ge Y/2^{b+2}$. The length-$b$ parity words correspond bijectively to the octave. By (3) and the $O(1/u)$ landing upper the total early cost per octave is at most
$$
 C\frac{2^{-\delta b}}{(1+b)^{3/2}}
      \sum_{i\ge0}\min(1,r_1^i (2^{b+2}/Y)^\gamma).
$$
Below $\log Y$ the sum is $O((2^b/Y)^\gamma)$, and above it is $O(1+b-\log Y)$. Since $\gamma>\delta$, summing over $.973\log Y-1\le b\le1.01\log Y$ gives $O(B_Y)$. Larger octaves cost $O((1+\log Y)Y^{-1.01\delta})=o(B_Y)$ even counting $N$ visits per label by the tail in LandingWindow (3).

## 4. Later visits and the long test

For visits at $i\ge b$ the value $T^b u$ has to exceed $Y^{.973}$, since smaller ancestors have been discarded. In the same range of $b$ this requires $K_b(u)>.605 b$.
Indeed
$$
          T^b u\le 2\cdot3^{K_b(u)}+(3/2)^b,\qquad
                       .605\alpha\cdot1.01<.973 .
$$
The binomial count gives total probability $O(2^{-.031 b})$ at each $b$, since $H_2(.605)<.969$. Multiplying by $N$ and summing costs $O((1+\log Y)Y^{-.973\cdot.031})=O(Y^{-\delta-c_1})$ for some $c_1>0$. This completes (1). The same calculation covers such visits measured from the long label.

To sharpen the estimate for $H$, use the argument of [LinearRecords §2](LinearRecords.md) with the tail $K_n>qn$ and $n=b+\lfloor\chi b\rfloor$ for sufficiently small fixed $\chi>0$. A long label passes through this date since $\Delta(1+\chi)<1$. By the N2710 fixed-count interval bound with loss $\delta/2$ the number of such labels is
$$
 \ll 2^{hn-(1-\delta/2)(n-b)}+2^{H_2(.9)n}
                  \ll 2^{(h-\eta)b}
$$
for some $\eta>0$. The second term is for $K_n>.9n$ and is absorbed for small $\chi$. Choose $\xi>0$ so small that $(1-\xi)(\delta+\eta)>\delta$. For $b\ge(1-\xi)\log Y$ count up to $N$ visits per long label with this improved estimate. For $b<(1-\xi)\log Y$ the early bound of §3 saves an extra power $\xi(\gamma-\delta)$ since long labels also pass the first $b$ tests. Together with the later bound this proves the claimed improvement with some $c>0$.

## 5. Why the short order is attained

For nonperiodic odd $v$, the weighted first-hit mean is $\Phi(v)/(\Delta_0 v)$ by N565, with $\Delta_0=\ln(4/3)/2$. Use logarithmic means, or ordinary means by LandingWindow §4. The nonnegative differences in the first two lines of (2) thus satisfy the corresponding upper bounds by (1) and §4. The third is the difference of the second and first. It remains to prove the lower for the second.

There are $\gg YB_Y$ **odd unit short labels** in every sufficiently large shell. Here is a construction that avoids any equidistribution assumption on high-score starts modulo three. Take
$$
       b=\lfloor\log(2Y/3-1)\rfloor,\quad n=b-1,\quad
       k=\lceil qn\rceil+3 .
$$
In $[(2Y-1)/3,(4Y-1)/3)$ choose $2^b$ consecutive integers $u$. Prescribe the first bit to be one and the next $n$ bits to have strictly positive prefix scores with total count $k$. At least $\binom nk/n$ such tails exist. A cyclic rotation after a last minimum of the score gives one good rotation of every word with this positive total, and each rotated word has at most $n$ originals. Stirling gives $\binom nk/n\gg 2^{hn}n^{-3/2}$.

The values $v=T u$ are distinct in $I_Y$, are $2\bmod3$, and are odd by the high test. They have positive prefix scores through $n$ and surplus at least three there. Since $\lfloor\log v\rfloor\le n+4$ and $4q<3$, they pass the remaining tests whatever the next bits. Thus $G_s(v)=0$. Their number has the claimed order, and deleting $E_Y$ or even $o(YB_Y)$ of them leaves a comparable lower bound. On every remaining unit $\Phi(v)$ is bounded below by a positive constant by N566. This proves the lower and all of (2).

[The replay](check_post_landing.py) checks the entropy and tilt margins by integers, the rotation lower and the constructed units in 14 translated shells. It does not test a limiting distribution or assume a permanent failure.
