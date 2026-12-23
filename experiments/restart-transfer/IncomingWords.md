# A quadratic tail before the one-bit-length landing

**Proof for independent review.** There is an upper on the incoming mass **at every threshold**, including thresholds where an exceptional set of size $Y^{.95}$ could overwhelm a tail estimate. The local test at the related slope $.6309$ also appears in [W3085](https://research-crafter.com/p/collatz/docs/W3085). We use the window $C=1$ in [LandingWindow](LandingWindow.md) and the shortcut notation of [EarlierVisits](EarlierVisits.md). This leaves a separate problem on the paths from the labels.

Write $J=H_1$ for this short landing, $\tau_v$ for the first hit, $P_X^s(v)=\Pr_{x\le X}(\tau_v<J)$ for uniform positive starts, and $I_Y=[Y,2Y)$. The superscript $s$ here means short. Set $\Delta_0=\ln(4/3)/2$ and
$$
      G_s(v)=\Delta_0 v\lim_{X\to\infty}
          \mathbb E_X[\mathbf1_{\tau_v<J}W_{\tau_v}].
$$
Use the following map inputs as hypotheses.

* [N2673 §§1–4](https://research-crafter.com/p/collatz/map?step=N2673) for inverse paths with suffix odd fraction at most $q$. This includes the uniform rate in its (1) and its mixing input.
* [N566](https://research-crafter.com/p/collatz/map?step=N566) for the stationary density $\Phi$ on the 3-adics with additive Haar probability $m$.
* Only for the quadratic upper and moment conclusions, use [W3050 (4)](https://research-crafter.com/p/collatz/docs/W3050) with $g(p,q)=p$, in the form $m\{\Phi>K\}\ll K^{-2}$. This uses the overlap bound there. No integer tail comparison from W3050 is required.

We obtain, uniformly for $X,Y,K\ge1$,
$$
 \boxed{\quad
   \#\{v\in I_Y:\ \sup_{X\ge1}vP_X^s(v)>K\}\ll Y/K^2 .
       \quad}                                                       \tag{1}
$$
The supremum is **inside** the test. This includes the nonunit starting points in finite counts and both even and odd targets. It implies (1) also for $G_s$ with a change of constant. Moreover, for a uniform integer $v$ in $I_Y$, or a uniform odd one there, $G_s(v)$ can be coupled to $\Phi(Z)$, $Z\sim m$, with
$$
        \mathbb E|G_s(v)-\Phi(Z)|\ll_D (1+\log Y)^{-D}
                   \qquad\text{for every fixed }D>0.                \tag{2}
$$
We give a proof of (2) that does not need the quadratic input. Thus all moments of $G_s$ of orders $0<r<2$ converge to the Haar moments with the quadratic input, by uniform integrability. In particular this applies to the unweighted normalized pre-hit probabilities $\Delta_0 v\lim_X P_X^s(v)$ as well, by [EarlierVisits (4)](EarlierVisits.md) and the first moment bound.

## 1. Separating a reverse word at its first maximum

A reverse word $P=(a_1,\ldots,a_k)$ consists of positive gaps with $t=\sum a_i$. Its successive operations are $v\mapsto(2^{a_i}v-1)/3$ in the given order, legal if divisible at every step. Write $u_P(v)$ for the final value and $m_P=3^k/2^t$. The empty word has coefficient one. On $\mathbb Z_3$ each word is legal on one cylinder modulo $3^k$, sending its conditional Haar measure to Haar measure.

Put $s_i=i-q\sum_{j\le i}a_j$ with $s_0=0$. Let $\mathcal H_k$ consist of words of length $k$ with $s_k>s_i$ for every $0\le i<k$. In forward order this tests positive scores from the origin through the target, including every shortcut step. Indeed the smallest score in a forward gap comes at its end when compared over its positive dates. A nonempty such word has $a_k=1$ since $q>1/2$.

Write $\rho_n$ for the sum of coefficients of all legal words of length $n$, $Z_n$ for the analogous sum restricted by $s_i\le0$ throughout, and $Z_0=\rho_0=1$. All sums below require legality, even where implicit. Split each full word at the **first** maximizing index of $s_i$. Exactly,
$$
       \rho_n(v)=\sum_{k=0}^n\sum_{P\in\mathcal H_k}
                           m_P Z_{n-k}(u_P(v)).                      \tag{3}
$$
This is the same cut as the last minimum in the forward clock. By N2673, $Z_n$ converges uniformly to a bounded function $Z_\infty$ with error $O_D((1+n)^{-D})$ for each $D$. It vanishes on multiples of three, is bounded below on units, and is a uniform limit of cylinder functions. In particular $Z_n$ is bounded below on the units uniformly for all sufficiently large $n$.

Letting $n$ grow at every fixed finite truncation on the right of (3), N566 gives
$$
          \sum_{k\ge0}\sum_{P\in\mathcal H_k}m_P Z_\infty(u_P(v))
                         \le\Phi(v).                               \tag{4}
$$
Equality holds Haar almost everywhere. Indeed the Haar integral of the sum of $m_P$ at fixed $k$ is the independent fair-gap probability of $\mathcal H_k$, bounded by $O(e^{-ck})$ since $\sum_{i\le k}a_i<k/q$ for $k>0$ whereas the mean gap is two. The uniform upper on $Z_n$ permits passage in $L^1$ in (3). The limit has integral one and (4) implies the assertion. Section 2 proves equality even on the integer trace.

## 2. Removing the unit restriction without losing a factor in depth

In a finite count the origin $u_P(v)$ can be divisible by three. It is unsafe to divide by $Z_\infty$ at that point. We claim on **every** 3-adic input
$$
       \sum_{k\ge1}\sum_{P\in\mathcal H_k}m_P\ll_q\Phi(v).            \tag{5}
$$
Delete the last gap, which is one. At the resulting endpoint the next old operation was legal, so the endpoint is a unit. Choose a new last gap $b\in[4,9]$ leading to a unit. There are two choices since $2$ generates the units modulo nine. Fix the smaller. Continue with arbitrary legal gaps whose scores from that new endpoint are nonpositive at all prefixes. Each replacement costs a bounded factor in $m_P$, and for continuation lengths sufficiently large the total continuation weight is bounded below by a positive constant by §1.

These modified families at any common final length are **disjoint**. For a modified word let $l=k-1$. From the strict inequalities of the old word,
$$
          s_l>s_i-(1-q)\quad (i<l).
$$
The new gap has $1-qb\le -(1-q)$, so $s_j\le s_l-(1-q)$ for all $j>l$. Two indices $l<l'$ satisfying the two tests would require both $s_{l'}>s_l-(1-q)$ and $s_{l'}\le s_l-(1-q)$. Once $l$ is known the old word is recovered by appending one to that prefix. Truncate first to $k\le d$, continue to a common $n$ with $n-d$ sufficiently large, and bound the resulting sum by $\rho_n(v)$. Let $n$ tend to infinity and then $d$ grow. This proves (5) even at discontinuities. In fact set $S_d$ equal to the left side of (5) through $k=d$ and $B_j$ equal to the left side of (4) through $k=j$, including the empty word there. In every modified word the first maximum is at or before $l$, since all later scores are strictly below $s_l$. Thus the very same proof may use only the summands with cut at most $d-1$ in (3) before taking $n$ to infinity. We obtain the stronger finite statement
$$
                     S_d(v)\ll_q B_{d-1}(v)\quad(d\ge1).            \tag{5a}
$$
In particular **(4) is equality at every point**, allowing infinity. Indeed if the right-hand series in (5a) stays bounded as $d$ grows, then $\sum m_P$ over all high words is finite there and the uniform bound on $Z_n$ permits dominated convergence in (3). If $B_j$ is unbounded, (4) already gives equality at infinity. This argument does not discard any Haar-null set.

[Lean](Relaunch/IncomingWindow.lean) verifies the replacement inequalities and uniqueness.

## 3. A finite count controlled by one cylinder

At a visit before $J$ use the pivot $u$ of [LandingWindow §1](LandingWindow.md), at the start of the current jump. With $t$ the distance to $v$ and $k$ the number of odd departures, one has
$$
              t\le\lfloor\log u\rfloor,\qquad
              v\ge 3^k u/2^t\ge3^k .
$$
The part from $u$ to $v$ is a word from $\mathcal H_k$ including the possibility $k=t=0$. All preceding suffixes into $u$ are low. N2673 gives at most $O(X/u)$ initial starts per word and [EarlierVisits (5)](EarlierVisits.md) gives $v/u\le 2m_P$ for large $v$. Therefore, with $d=\lfloor\log_3(2Y)\rfloor$ and any $v\in I_Y$,
$$
       \sup_X vP_X^s(v)\ \ll\ 1+S_d(v),\qquad
         S_d(v)=\sum_{1\le k\le d}\sum_{P\in\mathcal H_k}m_P .        \tag{6}
$$
Bounded targets are absorbed in the constant. $S_d$ is constant on residues modulo $3^d$ with $3^d\le2Y$. Each residue under the shell law has probability $O(3^{-d})$, also for the odd restriction on large shells. Hence the probability of a threshold event for $S_d$ is at most a constant times its Haar probability. Apply (5) and the Haar tail to get (1). No exceptional set was dropped.

## 4. The contribution lost to a previous short label

Compare [W3085 §2](https://research-crafter.com/p/collatz/docs/W3085), which already proves a pointwise power estimate at short triggers with $q=.6309$ for unmarked starts. We need an estimate for marked visits at arbitrary pivots, including nonlabels, with general $q$. Localizing the starting interval for an overlong jump gives a direct proof and an explicit exponent.

Let $u$ be large. All representations with low suffixes into $u$ have ordinary marked density
$$
                  Z_\infty(u)/(\Delta_0 u).
$$
Here include initial halvings and use the arrival product $W$. This is the fixed-root computation of [N3038 §1](https://research-crafter.com/p/collatz/map?step=N3038) with the N2673 slope $1/q$. It requires no future condition on $u$. Indeed the affine denominator $u-C_j$ of N2673 §4 is canceled by the mark $(u-C_j)/u$. One can first freeze a fixed reverse prefix and then increase its length, using the geometric correction remainder as in LandingWindow §4. No low representation repeats the root earlier since every earlier site exceeds $u$.

The part of that count passing an **earlier** short label is $O(u^{-1-\gamma})$ with $\gamma=\delta_q\Delta/(1-\Delta)>0$, uniformly also as an upper before taking the limit. To see this, take the first such label $w$, at distance $r$ with $i$ odds to $u$. Put $b=r-\alpha i\ge\Delta r$. By the suffix inequalities and the failed long test at $w$ witnessed at $u$,
$$
            2^b(u-D_q)\le w\le 2^b u,\qquad
            r>\log w\ge b+\log(u-D_q).
$$
The window at $w$ must have ended before $u$, since no floor occurs on this segment. At fixed $r,i$, the possible $w$ lie in an interval of length $D_q2^b$ and have high prefixes through $\lfloor b\rfloor$. Thus there are $O(2^{(1-\delta_q)b})$ choices by parity. Each costs $O(1/w)$ in source probability by LandingWindow (3). For each $r$ sum $2^{-\delta_q b}$ geometrically in $i$ to obtain $O(2^{-\delta_q\Delta r})$. Sum over $r>\log(u-D_q)/(1-\Delta)$. This proves the bound.

Now let $P\in\mathcal H_k$ end in reverse at a large positive integer $u=u_P(v)$. To contribute before $J$, $u$ must be a nonlabel. In that case its first low jump ends strictly after $t=\sum a_i$ by the high condition. Conversely every low representation into $u$ with no earlier short label then contributes. In fact the last minimum up to the visit to $v$ is at $u$, and the first jump from $u$ skips no label. For the part before $u$, taking first nonpositive jumps reaches $u$ exactly since each remaining suffix to $u$ has nonpositive score and every earlier state is a nonlabel. This gives both directions, including the empty word. As $W_t(u)=m_Pu/v$, the contribution to $G_s(v)$ of this pivot and a nonlabel $u$ is
$$
                   m_P\big(Z_\infty(u)+O(u^{-\gamma})\big).          \tag{7}
$$
The error here removes earlier short labels. Existence follows as in LandingWindow §4, with a prescribed last history, or by ignoring earlier labels above a growing cutoff using its (3). The latter leaves finitely many possible positions relative to $u$, by the lower bound $2^{\Delta r}(u-D_q)$ on their size.

## 5. Coupling with the Haar law

For large $Y$ put $d_0=\lfloor(\log_3 Y)/2\rfloor$ and $k_0=\lfloor d_0/2\rfloor$. Couple a uniform shell point $v$ to a Haar point $Z$ with the same residue modulo $3^{d_0}$ whenever possible. The relative errors of all the residue probabilities are $O(3^{d_0}/Y)$. By matching the common masses first and drawing independently within each selected residue on both sides, mismatch conditional on **either point** has probability $O(3^{d_0}/Y)$. This applies to the odd shell too. Both first moments are bounded, by (6) and the integrated gap estimate in §1 on the integer side, so the mismatch cost is power small. On both sides the expected contribution from $k>k_0$ is $O(e^{-c k_0})$, by the per-word bound behind (6), the same residue majorization and the geometric tail in §1.

On a match, all legal $P$ up to $k_0$ are common. Each integer endpoint $u$ is positive and $\gg Y^{1/2}$ since $t<k/q$ for nonempty words and
$$
                v\le (3/2)^t(u+1),\qquad
      t\le (\log Y)/(4\alpha q).
$$
The exponent $(\alpha-1)/(4\alpha q)$ is less than $1/2$. Endpoints on the two sides agree modulo $3^{d_0-k}$. Thus replacing the two $Z_\infty$ values by the same $Z_{d_0-k}$ costs $O_D((1+\log Y)^{-D})$ per unit coefficient, and the expectation of the coefficient sum is bounded. The errors from (7) are power small by the same estimate.

Finally words omitted because $u$ itself is a short label have power-small mean cost. Their coefficient satisfies $m_P\le v/u$. Each such $u$ determines at most one $v$ and one word for each $t=O(\log Y)$. Hence after division by the shell size the total cost is
$$
        O\left((1+\log Y)\sum_{u\in\mathcal L_1,\ u\gg Y^{1/2}}u^{-1}\right)
                     \ll(1+\log Y)Y^{-\delta_q/2}.
$$
Equations (4) with equality and (7) prove (2). By [LandingWindow (5)](LandingWindow.md), replacing $G_s$ by the long pre-landing function costs only a power in this **first** moment. This gives the corresponding coupling for $G$ using N2673 and N566. For higher moments of the long function we have only the smaller range in EarlierVisits (9) here.

[Finite checks](check_incoming_words.py) include 31,250 score partitions, 32,610 replacement cases, and endpoints divisible by three. The estimates do not bound the visits **after** $J$ on the exceptional orbits.
