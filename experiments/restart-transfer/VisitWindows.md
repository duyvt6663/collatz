# Which visits are really needed in the two-count test?

**Conditional written estimates for review, with separate finite Lean proofs.** We keep the two original unsigned counts of [N5588, W2703](https://research-crafter.com/p/collatz/docs/W2703), including repeated visits, and use the low continuations isolated in [N5582](RankFloor.md). See also [W2726](https://research-crafter.com/p/collatz/docs/W2726) for signed cancellation in a changed observation. The goal here is to bound the part paid by *larger launches* without discarding the visits after a descent. A fixed small launch can still escape or enter a cycle. No convergence claim follows without another bound.

## 1. Test at a smaller cutoff

Write $T(2x)=x,\ T(2x+1)=3x+2$, $k_j(v)$ for the odd departures before date $j$, $g_j(v)=3^{k_j(v)}/2^j$ and $z_j(v)=vg_j(v)$. Put
$$
 B=65536,\quad t=.6309,\quad \alpha=\log_2 3,\quad \mu=1-\alpha/2,\quad
 h=H_2(t),\quad \gamma=1-h .
$$
A site is a positive $v\le B$ or an integer with $k_i(v)>ti$ for all $1\le i\le\lfloor\log_2 v\rfloor$. Use $\mathcal V$ consisting of the sites $v>B/2$ prime to three. Take $n=2k\to\infty$, $U=3^s\to\infty$ with $U=o(\sqrt n)$ and $R=2^n/3^{k-s}$. As in W2703, $A_n,B_n$ count $x\in(2R,3R)$ with $k_n(x)=k,k-s$, respectively, divided by $R\,2^{-n}\binom nk$. The wide version of $A_n$ uses $[R,4R)$ with the same denominator. Use
$$
 J_n=\lceil\sqrt n\rceil\lceil\log_2 n\rceil,\qquad
 q_j=\frac{\binom n{k+\lfloor\mu j/\alpha\rfloor}}{\binom nk}
 \quad(0\le j\le J_n),
$$
and zero outside. These are nonincreasing on the nonnegative ages and sum to $O(\sqrt n)$ by the binomial theorem and the bounded multiplicity of the lower index.

At each $v$ put $b(v)=6500+\lfloor\sqrt v\rfloor$. Use the following intervals for $D=U,1$. Always impose $T^jv\ge6$ for $D=1$.
$$
\begin{array}{c|c}
 \text{inner} & 2D\le(v-6499)g_j(v),\quad vg_j(v)<3D\\
 \text{adjusted} & 2D\le vg_j(v),\quad (v-b(v))g_j(v)<3D\\
 \text{W2703 outer} & 2D\le vg_j(v)<4D
\end{array}
$$
Write $I_D(M),E_D(M),O_D(M)$ for the respective sums over $v\in\mathcal V$ with $v\le M$ and $0\le j\le J_n$, weighting by $q_j/v$. They are rational and require no search over histories. Since $4b(v)<v$ on this list, $I_D\le E_D\le O_D$. As $v$ grows, **both** of the first two intervals in $z_j$ approach $[2D,3D)$ after scaling by $D$.

Assume W2703 §§2–4 and the corresponding inputs for the comparisons with raw counts. For the improved powers use just the first path bound in [N5414, W2555 §2](https://research-crafter.com/p/collatz/docs/W2555) with its inputs, stated as (H) in [LongMinima](LongMinima.md). Write $c=.07348964$ for its first row. The arithmetic transfer in §§2–4 below is separate from the raw-count comparison. It even works with the elementary exponent specified in §5.

For **any** $M\to\infty$ with $M\le n^{10}$ there are uniform bounds
$$
\begin{aligned}
 c_1 I_U(M)-o(1)&\le A_n-1\le C_1 E_U(M)+O(\sqrt n\,M^{-c})+o(1),\\
 c_1 I_1(M)-o(1)&\le B_n\le C_1 E_1(M)+O(\sqrt n\,M^{-c})+o(1).
\end{aligned}                                                        \tag{1}
$$
Here $c_1,C_1$ are positive constants. For example **$M=n^{6.804}$** gives vanishing additive errors simultaneously, with cycles allowed and no change to the observation, interval or ages. The original $O_D(M)$ may replace $E_D(M)$ for the upper bounds. In the other direction W2703 continues to give $E_U(M)+E_1(M)\ll A_n^{\rm wide}-3+B_{2n}+o(1)$ by inclusion, with its convention on the doubled date.

In the absence of nontrivial cycles, the high error $O(\sqrt n\,M^{-c})$ may be replaced by **$O(U^{1-c}M^{-c})$**. In particular on the same exclusion inputs as W2703,
$$
 \boxed{\displaystyle
 \liminf_n\big(E_U(U^{12.608})+E_1(U^{12.608})\big)=0
 \quad\Longrightarrow\quad\text{every positive start reaches one}.}     \tag{2}
$$
On such a subsequence $A_n+B_n\to1$. The proof of this raw-count conclusion first excludes cycles by the low part. With the additional second-row assumptions in W2555 one can take $c=.07479224$, and respectively $6.686$ and $12.371$ in place of $6.804$ and $12.608$. All the powers here are rounded **up**.

The issue is the raw counts. The implication from a vanishing site test alone already allows arbitrarily slowly growing cutoffs by the direct argument at the end of W2703 §5. Even one escaping site crosses $2U$ for every large $U$. The new estimates control the contributions of the omitted sites to the two untrimmed counts, including those from paths that later succeed. There is no proof of the upper needed for the part retained in (2).

## 2. Keeping the original history through repeated transfers

Use $\epsilon_j(y)=T^j y-g_j(y)y\ge0$. The integer in [VisitCost](Relaunch/VisitCost.lean) is $2^j\epsilon_j(y)$. For any $j,l$ with $z=T^jy$,
$$
 \epsilon_{j+l}(y)=\epsilon_l(z)+g_l(z)\epsilon_j(y).                \tag{3}
$$
If every suffix of a word of length $l$ has odd fraction at most $t$, then
$$
                    \epsilon_l(z)\le6499,\qquad g_l(z)\le1.          \tag{4}
$$
Indeed each odd step contributes $1/3$ times the product of the suffix including itself. Count those suffixes from the right. For $m$ odd steps in a suffix its product is at most $(3\cdot6499/(3\cdot6499+1))^m$ since $(3\cdot6499+1)^{6309}<2^{10000}6499^{6309}$. Sum the geometric series for $m\ge1$. The Lean proof uses the corresponding finite sum including the final geometric remainder.

**The first site.** For a first site $v=T^r y$ all suffixes ending there satisfy (4). For $v>B$ this is the argument of [W2217 §2](https://research-crafter.com/p/collatz/docs/W2217). Here is the detail including a first arrival at or below $B$. Let $w$ be the integer at the last minimum of $k_i(y)-ti$ through $r$. If there are $l>0$ steps left then every nonempty prefix of these $l$ steps has positive score. This forces $w$ to be a site. For $w>B,\ v>B$, the tested prefixes of $v$ extend the test to all necessary lengths since $\lfloor\log_2 w\rfloor\le l+\lfloor\log_2 v\rfloor$ by halving. For $w>B,\ v\le B$, if $l\le\lfloor\log_2 w\rfloor$ then $3^{k_l(w)}\le v\le B$, so $k_l(w)\le10$, hence $l\le 15$ by positive score. But for $1\le l\le18$ already $3^{\lfloor tl\rfloor+1}\ge2^l$. This would force $v\ge w$. Therefore the whole test at $w$ has positive score. A prior site would contradict first entry. The last minimum must occur at $r$ and all suffixes have nonpositive score. This also proves a useful general fact. A last minimum through **any** endpoint which is itself a site is a site. See [VisitSites](Relaunch/VisitSites.lean).

Call a history from $y$ to a site $v=T^r y$ admissible if

* all earlier states exceed $B$, and any earlier site exceeds $v$,
* $\epsilon_r(y)\le b(v)$.

First arrivals qualify by (4). So does a zero-length history. Earlier states are distinct, since any repeat would give an earlier occurrence of $v$. The continuation after the site is unrestricted. Say age $j$ is marked at $v$ if **some** admissible history gives
$$
            2D\le y g_{r+j}(y)<3D,                                 \tag{5}
$$
including the endpoint condition when $D=1$. Define $F_v$ as the sum of $q_j$ over the marked ages, once per age, **without** a factor for the number of witnesses. This auxiliary sum need never be evaluated. For a prescribed arrival,
$$
                y g_{r+j}(y)=(v-\epsilon_r(y))g_j(v).
$$
Thus the inner test forces (5) for every first arrival, and any mark implies the adjusted test. These facts explain the directions of both bounds. In particular
$$
                       \sum_{v\le M}F_v/v\le E_D(M),                 \tag{6}
$$
where sums over launches are always restricted to $\mathcal V$.

Now suppose $v$ goes to another site $w=T^s v<v$ with all earlier states greater than both $w$ and $B$. If
$$
                  \epsilon_s(v)+g_s(v)b(v)\le b(w),                 \tag{7}
$$
every admissible history to $v$ extends to an admissible history to $w$, by (3). The mark at any age $s+j$ at $v$ moves to age $j$ at $w$ with the **same original product**, actual endpoint and threshold. Distinct ages stay distinct on each launch. Since $q$ is decreasing in the weak sense,
$$
                        F_v\le s+F_w.                               \tag{8}
$$
This avoids an enlargement of the window at each successive transfer. [VisitTransfer](Relaunch/VisitTransfer.lean) proves the implication, the bounds on the two tests and the finite weighted inequality with arbitrary nonincreasing natural weights. Multiply the binomial weights by their common denominator there. Neither (7) nor the interval comparison uses the distinct-product bound N3460.


## 3. Cutting and the total weight received at one integer

The construction adapts the first removal in [N5532, W2651 §§2–3](https://research-crafter.com/p/collatz/docs/W2651). We cut at a physical drop, retain the incoming correction in (7) and need a small total over *all* discarded launches that can charge a given receiver. We give the details because counting only the number of receivers would miss multiplicity.

Take $v\in[2^a,2^{a+1})$ in $\mathcal V$, with $a$ large. Put $D_i=i-\alpha k_i(v)$ and use (H) with length $L$ and margin $\lambda>0$. Reduce $\lambda$ if necessary so $\lambda<1/2$. Fix $0<\xi<\lambda$ and put $Y_a=2^{(1-\xi)a}$. Retain as exceptions the launches which do not reach $[1,Y_a]$ through $\lfloor La\rfloor$. There are
$$
                O(2^{(1-c)a})\quad\text{exceptions}.                 \tag{9}
$$
Indeed, if $D_i$ first exceeds $\lambda a$, every suffix to $i$ has product at most one. Thus $\epsilon_i(v)\le i$ by the odd-step sum, and $T^i v\le 2^{(1-\lambda)a+1}+La<Y_a$ eventually.

For any remaining launch use the first such visit $z=T^jv$. Then $Y_a/2<z\le Y_a$, and $z$ is a strict new minimum. All suffix products to $j$ are at most one by (3) and positivity. In particular
$$
 \epsilon_j(v)+g_j(v)b(v)
 \le j+(z/v)b(v)\le \lfloor\sqrt z\rfloor                           \tag{10}
$$
for sufficiently large $a$. The middle quantity divided by $\sqrt z$ is $O(a/\sqrt z+\sqrt{z/v})=o(1)$.

Set $\sigma=1-\alpha t>0$. From $z$ stop at the first table visit $\le B$ or at $\lceil(2+1/\sigma)(1+a)\rceil$ more steps, whichever is earlier. Use the **last minimum** of the score $k_i(z)-ti$ through that stop. Let $l$ be its date from $z$, $s=j+l$ and $w=T^l z$. Every suffix ending at $l$ has nonpositive score. Hence (4) holds there, $w>B/2$ by halving at the table, and
$$
                 w-6499\le g_l(z)z\le 2^{-\sigma l} z .
$$
Consequently $l\le a/\sigma$. When the stop was a table visit, $w$ is a site by §2. Otherwise there are more than $a$ remaining steps with all prefixes of positive score. Also $w\le z$ and $w$ is strictly below every previous value from $z$ through $l-1$. For a table landing at $l$ this is immediate. Above $B$, each nonempty suffix with $k$ odds and length $i$ has actual ratio at most $(3+1/B)^k 2^{-i}<1$, using $(3B+1)^{6309}<2^{10000}B^{6309}$. Thus in the remaining case the positive prefixes suffice to make $w$ a site. All states stay prime to three. This gives the required receiver $w\in\mathcal V$ after $s=O(a)$ steps.

For (7) use (3), (4), (10), $g_l(z)\le1$ and $w\ge g_l(z)z$. They give
$$
 \epsilon_s(v)+g_s(v)b(v)
 \le6499+g_l(z)\lfloor\sqrt z\rfloor
 \le6499+\sqrt w\le b(w).
$$
In particular both the move and its price work even when there is an alternative cycle. No estimate of its period occurs here.

**Weight received.** Fix $w$ and its octave $d=\lfloor\log_2 w\rfloor$. For fixed $a,s,k_s(v)$ write $m=s-\alpha k_s(v)$. Crucially, *the actual error* is at most $6499+j$ by (3)–(4). Using the looser budget $b(w)$ to count possible sources would lose a power of $w$. By (7), $4b(w)<w$ and the actual error bound,
$$
 v\in 2^m[w-6499-j,w],\qquad m=a-d+O(1),\qquad a-d\ge \xi a.
$$
One may replace $j$ by $\lfloor La\rfloor$ throughout this interval. An interval of length $V\ge1$ contains at most $O(V^h)$ sites of octave $a$. If $V<2^a$ use the first $\lfloor\log_2 V\rfloor$ parity bits, the parity permutation on each full period and the binomial tail. Otherwise use the whole octave. Each source pays $w/v\ll 2^{d-a}$ and there are $O(a^2)$ possibilities for time and count. Therefore for some $\kappa>0$, uniformly in $w$,
$$
 \sum_{\substack{v>M\\v\mapsto w}}\frac{w}{v}
 \ll\sum_{a\ge\lfloor\log_2 M\rfloor}
       (1+a)^{2+h} 2^{-\gamma\xi a}\ll M^{-\kappa}.                  \tag{11}
$$
No efficiency is asserted for $\kappa$ or the onset of (9)–(11).


## 4. Accounting for all visits

Suppose $F_v\le Z$ uniformly. We can take $Z=O(\sqrt n)$ initially. Applying (8) to the transferred launches, (9) to the rest above $M$, and (11) to each receiver gives the joint bound
$$
 \boxed{\displaystyle
 \sum_{v>M}\frac{F_v}{v}
 \ll ZM^{-c}+(1+\log M)M^{-\gamma}
       + M^{-\kappa} E_D(M).}                                      \tag{12}
$$
Indeed the discarded prefixes cost $O(\sum_{a\ge\lfloor\log M\rfloor}(1+a)2^{-\gamma a})$. The continuation cost is at most a constant times $M^{-\kappa}\sum_w F_w/w$. The part with $w>M$ is absorbed on the left for large $M$. The other part satisfies (6). All sums are finite or absolutely convergent by the reciprocal site tail. The finite form of this absorption, allowing any number of merges and any nonincreasing integer weights, is proved in [VisitCharge](Relaunch/VisitCharge.lean). For a finite list multiply the reciprocal weights by a common denominator. Launches kept as exceptions are included among the receivers. The two sides of the argument use the same weights even if a receiver later transfers again.

In [W2703 §3, (4)–(8)](https://research-crafter.com/p/collatz/docs/W2703) the narrow test after a first entry from $y$ at date $r$ is exactly (5). Each selected age can therefore cost at most a constant times $q_j/v$ after summing the incoming probabilities at $v$, and only marked ages can contribute. This uses the first-site upper there. On the lower side every inner hit works for **every** incoming first-site history, so the first-site lower there applies as well. The terminal restriction at $D=1$ is retained exactly. The ordinary pre-site contribution to $A_n$ is $1+o(1)$ by [W2693](https://research-crafter.com/p/collatz/docs/W2693), and the corresponding part of $B_n$ is zero on the cycle input of W2703. Keep the same $o(1)$ losses for very large labels, exceptional records and ages. Equations (6) and (12) now prove (1).

**After excluding nontrivial cycles.** Put $C_b$ equal to the number of states below $2^b$ in any finite segment of distinct states. Under (H),
$$
                              C_b\ll 2^{(1-c)b}.                     \tag{13}
$$
We include the proof to specify the precise path input used. Compare the earlier distinct-visit estimates [W868](https://research-crafter.com/p/collatz/docs/W868) and W2703 §5. In octave $a=b-1$, apart from the last $O(b)$ positions and the $O(2^{(1-c)a})$ exceptions in (9), each position maps within $O(b)$ steps to a state below $2^{(1-\xi)a}$. For each fixed offset those images are distinct. Thus
$$
 C_b\le C_{b-1}+O(2^{(1-c)(b-1)}+b)+O(b)C_{\lceil(1-\xi)(b-1)\rceil}.
$$
Use (9) for all integer starts of that octave, as its proof permits. Induct with a sufficiently large constant, since the two coefficients after normalization tend to $2^{-(1-c)}$ and zero. This gives (13) uniformly in the segment, hence also on infinite distinct paths by truncation.

On any such segment the product of the true odd-step correction factors $1+1/(3x)$ is bounded by an absolute constant by summing reciprocals using (13). This qualitative assertion needs only the elementary version of (13). In the absence of other cycles every high mark has distinct departures up to and including that state, since high $z_j$ is impossible after reaching 1 or 2. The adjusted test gives $z_j<4U$, so the actual states at all these visits are $O(U)$. Apply (13) once more to obtain $Z=O(U^{1-c})$ for $D=U$. This gives the stated improvement to (1).

**Cycle detection.** A nontrivial cycle contains a site by deterministic first entry. On the cycle that site $v$ is above $B/2$ on the size input of W2703, and is prime to three. Let $P,J$ be the period and odd count, so $d=P-\alpha J>0$. W2703 §4 gives $d<1/10$. At whole laps $z_{lP}=v2^{-ld}$, so some fixed age has $2\le z_{lP}<3$ and $T^{lP}v=v\ge6$. This is an adjusted hit, of limiting weight $1/v$ at that age alone. Thus the subsequence in (2) first excludes any nontrivial cycle. Apply (1) with the improved high error and $1-c-12.608c<0$. The low raw count is zero here by W2703. This proves (2) using the exclusion implication of [W2682](https://research-crafter.com/p/collatz/docs/W2682) with its inputs. Directly, on an escaping trajectory starting at any fixed eligible site, $z_j$ tends to infinity by the bounded product. Its first crossing of $2U$ lands below $3U$, giving an adjusted hit. Earlier states are distinct and $O(U)$, so the age is $O(U)=o(\sqrt n)$ and $q_j\to1$. This explains why the weight of even one fixed escaping site cannot be ignored.


## 5. What is elementary? What was checked?

For every fixed $0<c<1-H_2(1/\alpha)$, (H) follows just by using the first $a$ steps in octave $a$ and decreasing $\lambda$. Indeed $D_a\le\lambda a$ forces at least $(1-\lambda)a/\alpha$ odds, and the entropy bound for parity words gives the saving $c$. Thus (9)–(13) have this elementary version. It avoids the operator input but gives weaker powers. It does not make the original record comparison with $A_n,B_n$ elementary. For the sharper exponents we have not independently checked the operators in W2555.

The Lean files establish (3), (4), the first-site suffix property including the table, (7) from the displayed finite cost condition and suffix cut, transfer of marks with their original histories, the two interval comparisons, and finite sums with an assumed bound on incoming weight. They use the actual shortcut map on natural numbers. The asymptotic counting estimates, the project inputs and the exclusion implication are written arguments.

* [Interval replay](check_visit_sites.py) checks every first entry from $65537$ through $262143$ and repeats the W2703 example for $U=59049$ on $23260$ eligible sites in $(32768,131072)$. The original outer window had $44060$ visits. The adjusted window keeps $35948$, the narrow window from the site itself has $28714$, and the inner window has $18645$. These are unweighted visits.
* [Transfer replay](check_visit_charge.py) tries a separate finite cut on $3489$ higher eligible sites, with an actual earlier history for each. Of these $3485$ pass the finite cost condition, landing on $2962$ distinct receivers. The other four are kept in full. At $U=19683$, $9406$ selected visits on the passing launches survive the transfer, with the original count and the new weight bound. The four exceptions add four visits. The largest incoming total relative to a receiver's reciprocal weight is below $.037$ in this sample. These small parameters are a test of the inequalities, outside any claimed onset for the asymptotics.

The project's synthetic cycle control passes the product lower bound alone on all 16 rational examples. Requiring each actual positive integer step with the correct sign rejects these controls. Even an exact replay on those integer paths gives no general upper on the contribution from the retained small sites.
