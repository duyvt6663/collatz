# How much can reach one integer before the first strict landing?

**Proof for independent review.** A bound uniform over **all** destinations is useful here. Even a single periodic vertex or a point on an escaping ray could be systematically exceptional in a shell average. At slope $.60$ the part that can arrive before landing is $O(v^{-.12255})$ at **each** target $v$. The same power applies to $B(v)$ of [N3056 (2)](https://research-crafter.com/p/collatz/map?step=N3056). The cost of the part arriving *after* landing is a different question.

We use the representation upper in [N2673 §1](https://research-crafter.com/p/collatz/map?step=N2673), with its mixing input, as a hypothesis for the counting statements. Its required slope is $1/q$. The single-path estimates in §§1–2 are elementary. We use no universal passage estimate or conclusion about convergence.

## 1. The test and the target budget

Use the shortcut $T(2u)=u,\ T(2u+1)=3u+2$, binary logs, and write $K_i(x)$ for the odd departures among the first $i$ steps. Set
$$
 \alpha=\log 3,\quad 1/2<q<1/\alpha,\quad
 \Delta=1-\alpha q,\quad \delta_q=1-H_2(q),\quad
 \sigma=\frac{\Delta}{1-q},\quad R=\frac{\alpha-1}{1-q}.
$$
Here $H_2$ is binary entropy, $0<\sigma<1$ and $\sigma+qR=1$. Use a fixed positive integer floor $M$ large enough that
$$
 D_q=\frac1{3(2^{1/q-\alpha}-1)},\qquad M/2-D_q>1,\qquad
 q\log(3+1/M)<1.
$$
For example $M=4096$ works at $.60$ and $.63$.

As in [N2598 §1](https://research-crafter.com/p/collatz/map?step=N2598), let $\mathcal A_q$ contain $[1,M]$ and all $x>M$ with $K_i(x)>qi$ at every positive date through and including the first floor visit, or forever if there is none. Write $H(x)$ for first visit to $\mathcal A_q$. It is the **last** minimum of $K_i(x)-qi$ on that same date interval including zero. Every earlier date fails the test on the way to the minimum and the minimum passes. Even if the floor is never reached, the minimum exists since
$$
 K_i(x)-qi\ge (i-\log x)/\log(3+1/M)-qi
$$
up to floor entry, by multiplying the step upper bounds. In particular the test is decidable by a finite prefix.

For $x>M$, put $\ell=T^{H(x)}x$. Then $\ell>M/2$ and every suffix into $\ell$ up to this landing has at most fraction $q$ odd departures. In any such suffix of length $t$ and count $k$ with start $u$, expanding the affine map gives
$$
   2^{t-\alpha k}(\ell-D_q)\le u\le 2^{t-\alpha k}\ell .
$$
Indeed, the $j$th odd departure counted back contributes at most $2^{-(1/q-\alpha)j}/3$ to the final additive term. The partial geometric sum through $k$ is $D_q(1-2^{-(1/q-\alpha)k})$, so $u>\ell$ on every nonempty suffix. There can be no repeat before or through first landing. We have
$$
        H(x)\le (\log x)/\Delta,\qquad
        0\le d(x):=qH(x)-K_{H(x)}(x)\le q\log x.                       \tag{1}
$$
For the latter use $H-\alpha K_H\le\log x$ and $q\alpha<1$.

For any visit $T^j x=v$ with $j<H(x)$, append $h=H(v)=H(x)-j$ steps to the landing. A suffix of the first $j$ steps of length $t$ with $k$ odd and $s=t-k$ even departures satisfies
$$
         z=k-qt\le d(v),\qquad \alpha k-t=Rz-\sigma s .             \tag{2}
$$
The inequality uses $k+K_h(v)\le q(t+h)$. The identity is the key to summing over a variable length. For each $s$, raising $k$ by one raises $Rz$ by $\alpha-1$. Thus, for any real $d\ge0$ and $b>0$,
$$
             \sum_{k,s\ge0,\ (1-q)k-qs\le d}2^{Rz-bs}
                       \ll_{q,b} 2^{Rd}.                            \tag{3}
$$

## 2. All individual paths

Let $W_j(x)$ be the product of $3u/(3u+1)$ over the odd departures before $j$, so $W_j(x)=3^{K_j(x)}x/(2^j v)$. Expanding from the destination, the same indices as in (2), now for suffixes beginning with an odd departure, give
$$
 1-W_j(x)=\frac1{3v}\sum_{i<j,\ T^i x\ {\rm odd}} 3^{k_i}2^{-t_i}
      \ll_q 2^{R d(v)}/v\le v^{-\sigma}\cdot O_q(1),                \tag{4}
$$
where $t_i=j-i$, $k_i=K_j(x)-K_i(x)$. Distinct dates have distinct pairs $(k_i,s_i)$, so (3) applies with $b=\sigma$. The same bound holds starting at any earlier point along this segment. In particular for large $v$, each such origin $u$ satisfies
$$
     \tfrac12 v 2^{t-\alpha k}\le u\le v2^{t-\alpha k},\qquad
     u\ge \tfrac12 v^\sigma .                                        \tag{5}
$$
There is no assumption on the orbit beyond the defined test. This argument applies even when $v$ itself eventually returns to $v$.

## 3. Counting all earlier sources

Compare the reverse minimum on the exact time row in [W3061 §2](https://research-crafter.com/p/collatz/docs/W3061). Here there is no constraint on the final date or on reaching 4. Take a uniform positive start through an arbitrary integer $X\ge1$ and write $\tau_v$ for first arrival at $v$ (infinity on a miss). Put
$$
   P_X(v)=\Pr_X(\tau_v<H),\qquad
   \boxed{P_X(v)\ll_q v^{-1}2^{R d(v)}\le v^{-\sigma}\cdot O_q(1).} \tag{6}
$$
Constants may also depend on the fixed floor. We prove a finer bound. On an arrival at $j<H(x)$ take the last minimum $l$ of $K_i(x)-qi$ through $j$. Put $u=T^l x$, $t=j-l$, $k=K_t(u)$ and retain $(s,z)$ from (2). Let $P_{X;t,k}(v)$ be the part with these $t,k$. Every tested prefix of positive length up to $t$ from $u$ has positive score. In particular $z\ge0$, with equality possible for $t=0$. Then
$$
                 v P_{X;t,k}(v)\ll_q 2^{Rz-\delta_q\sigma s}.        \tag{7}
$$

First, for fixed $t,k,v$, every possible $u$ belongs to a **short interval**. With $K_i=K_i(u)$,
$$
  0\le 2^{t-\alpha k}v-u
        =\tfrac13\sum_{0\le i<t,\ T^iu\ {\rm odd}}2^{i-\alpha K_i}
          \ll_q 2^{\sigma s}.
$$
In fact $i-\alpha K_i=\sigma(i-K_i)-R(K_i-qi)$ and the second term is nonpositive. At fixed $i-K_i$ the summands decrease geometrically with ratio $2/3$, and $0\le i-K_i\le s$. In that interval test the first $\lfloor\sigma s\rfloor$ bits of $u$ by the positive prefix condition. Each parity word has boundedly many representatives since the interval has length $O_q(2^{\sigma s})$. The binomial tail bounds the number of $u$ by $O_q(2^{(1-\delta_q)\sigma s})$, also for $s=0$.

Second, all suffixes from $x$ into $u$ up to $l$ obey the low bound. N2673 counts at most $O_q(X/u)$ such representations, with initial halvings, regardless of the earlier length. By (5) the root $u$ is large for large $v$. Multiplying this upper by the number of choices and using (2) proves (7). Small $v$ in (6) are harmless. Summing (7) by (3) proves (6).

For any fixed $a\ge0$ inserting $W_{\tau_v}^a$ only decreases the count. Partial summation gives the same bounds on limiting logarithmic means. For $q=.60$, $\sigma=.12255624\ldots$. Thus, with $G$ as defined by [N3038 (1)](https://research-crafter.com/p/collatz/map?step=N3038) and $w(z)=3z/(3z+1)$,
$$
         G(z)/z\ll z^{-\sigma},\qquad
 B(v)=\sum_{j\ge0,\ z_j=(2^{j+1}v-1)/3\ {\rm integral}}
             w(z_j)G(z_j)/z_j\ll v^{-\sigma}.                         \tag{8}
$$
This follows by geometric summation, including for even or periodic $v$. It sharpens the error term in N3056 without using the optional singleton passage hypothesis there.

## 4. More than a first moment, without a quadratic input

For the shell $I_Y=[Y,2Y)$, uniformly in both $Y\ge1$ and $X$,
$$
 \boxed{\quad \frac1Y\sum_{v\in I_Y}(vP_X(v))^{1+\epsilon}\ll_{q,\epsilon}1
        \qquad\left(0<\epsilon<\frac{\delta_q\Delta}{q(\alpha-1)}\right).\quad}  \tag{9}
$$
At $q=.60$ this includes $\epsilon=1/256$. In particular $\#\{v:P_X(v)>\xi\}\ll 1/\xi$ for all $\xi>0$. The same conclusions hold for any pointwise limit, and marks as above.

Indeed $u$ in §3 has $H(u)=t+h$. The estimate at its eventual landing gives
$$
 \log u\ge H(u)-\alpha K_{H(u)}(u)
          \ge (\Delta/q)K_{H(u)}(u)\ge (\Delta/q)k .
$$
At fixed $t,k$ there are $O(1+t)$ possible octaves for $u$ by (5). In each, the parity bijection for the first $\lfloor \Delta k/q\rfloor$ dates fits both the octave and the tested prefix, since $\Delta/q<1$. It costs a fraction $O_q(2^{-\delta_q\Delta k/q})$. Every $u$ gives a single $v=T^t u$. Counting the previous representations into each $u$ as in §3 yields
$$
      \sum_{v\in I_Y}P_{X;t,k}(v)\ll_q(1+t)2^{-\delta_q\Delta k/q}.
$$
By (7) the maximum of $vP_{X;t,k}(v)$ is $O_q(2^{(\alpha-1)k})$. Bound its $\epsilon$ power by this maximum to obtain an exponentially decreasing $(1+\epsilon)$ moment in $k$, times $O_q(1+t)$. Sum the norms by the triangle inequality using $k\le t\le k/q$. This proves (9). For the global bound count the integers up to $1/\xi$ directly, then sum $O(Y(\xi Y)^{-1-\epsilon})$ over the higher doubling shells.

In particular (9) gives uniform integrability of $G^r$ on the odd shells for $0<r<1+1/256$. With the convergence in law of N3038 or [N3049](https://research-crafter.com/p/collatz/map?step=N3049), these moments converge to the corresponding moments of the stationary density $\Phi$ on additive Haar measure. The [shorter test](IncomingWords.md) below reaches every $r<2$ with an additional Haar tail input.

## 5. What would fail on a single escaping path?

For the **full** first-hit probability, a uniform bound like (9) for even one $\epsilon>0$ would exclude escape. To see this, start at one fixed odd unit $u$ on an escaping path. There is such a point since the first odd step reaches a unit modulo three and odd states recur. At this fixed $u$ the family of paths satisfying the low suffix test has positive lower density by N2673 (choose $u$ large). Every such start reaches every later point of this ray. For $v$ on the ray the full first-hit probability therefore has liminf at least a fixed positive constant. Even **one term** with $v\in I_Y$ then forces a normalized moment $\gg Y^\epsilon$. For marks $W^a$ the conclusion persists by the uniform positive product bound on distinct paths, obtained by summing [LateImages (3)](LateImages.md) on doubling shells for one seed. A fixed cycle does not supply an unbounded sequence of targets. The two failure mechanisms must still both be addressed.

[Lean](Relaunch/IncomingWindow.lean) checks the two-cut score inequalities and the integral multiplier identity for nonnegative scores. [The finite replay](check_incoming_window.py) includes the opposite sign map, which has actual cycles. The analytic estimates and their map inputs require independent review.
