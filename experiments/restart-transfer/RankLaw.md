# Recovering both strict-lead proportions by sorting one ordinary list

**Conditional written proof for independent review.** Assume [N5458](ReferenceFlow.md), including its cut and count comparisons, [N5401](ReferenceSign.md), [W2438 §§2–5](https://research-crafter.com/p/collatz/docs/W2438) for the clock, [W2217 §§2–3](https://research-crafter.com/p/collatz/docs/W2217) and their inputs. The assertion here is a block-averaged **absolute error** estimate for each orientation separately. A marginal limit of the signed average alone would be insufficient.

## 1. The two experiments

Write $T(2z)=z$, $T(2z+1)=3z+2$, $k_j(a)$ for the number of odd departures before date $j$, $\alpha=\log_2 3$, $\mu=1-\alpha/2$, $C=1/\mu$. Take $b=1/2$ and split $[2^K,2^{K+1})$ into $2^{\lfloor bK\rfloor}$ equal integer blocks $I$ of size $L$. Average over blocks uniformly.

* For the actual fractions $P_I,R_I$, keep $a=6561z+5651$ in $I$ with $1+k_j(3a+2)-k_j(a)>0$ for every $1\le j\le K$. Count respectively $101$ and $010$ at the original deadline $5K+16$, divided by the number retained, using zero when empty. By the [exact lift](SignedReversals.md), these are the ordered bits $(0,1)$ and $(1,0)$ on $a,3a+2$, where one means no visit to $\{1,2\}$ through $5K$.
* For the prediction, use **every** $a$ in $I$, only its own parity word through $5K$. Put $h=\lfloor K^{1/4}\rfloor$. Sort by increasing
$$
 j_K(a)=\min\{0\le j\le 5K:2^j\ge 2^{K-h}3^{k_j(a)}\},
 \qquad \min\varnothing=5K+1.
$$
Break ties by increasing $a$. Read off the bits $d(a)={\bf1}_{100 k_{5K}(a)>251K}$. One can also read the actual no-visit bits instead.

Write $\Phi,\varphi$ for the standard normal distribution and density. On the normal line let $d_I(x)$ be the bit at rank $\lceil L\Phi(x)\rceil$. With $U,V$ independent standard normals and $D=\sqrt{2\pi\mu}$, form
$$
 \widehat P_I=D\,\mathbb E[(V-U)_+(1-d_I(U))d_I(V)],\qquad
 \widehat R_I=D\,\mathbb E[(V-U)_+d_I(U)(1-d_I(V))].
$$
Then
$$
 \boxed{\displaystyle
 \mathbb E_I\big[|P_I-\widehat P_I|+|R_I-\widehat R_I|\big]\longrightarrow0 .}       \tag{1}
$$
In particular this holds inside the original positive-probability box, or with arbitrary block indicators multiplying the error. There is no uniform claim on exceptional blocks.

The sum over ranks is easy to evaluate. Write $w_i=\varphi(\Phi^{-1}((i-1)/L))-\varphi(\Phi^{-1}(i/L))$, taking density zero at infinite endpoints. An ordered pair of ranks $i<j$ of the required colors contributes $D(w_j-w_i)/L$. The signed prediction is $D\sum_i w_i d_i$ for the sorted bits $d_i$. All selectors and data for the prediction use integers. Normal integration supplies the weights.

## 2. The ordinary clock and the two bits

Let $s,V_*$ be the first date and site of W2217 and $c(v)$ the permanent no-visit bit. In probability over the ordinary octave,
$$
 j_K=s+o_{\Pr}(\sqrt K),\qquad
 d(a)=c(V_*)\quad\text{except with probability }o(1).               \tag{2}
$$
Indeed $s=CK+O_{\Pr}(\sqrt K)$, $V_*$ is tight, and $C<5$. The identity
$$
 \log_2 T^j a=\log_2 a+\alpha k_j(a)-j+
      \sum_{i<j,\ T^ia\ {\rm odd}}\log_2(1+1/(3T^ia))
$$
gives $j_K\le s$ when $s\le5K$ and $V_*\le2^h$. At or before $j_K$ the orbit must have visited $[1,2^{2h}]$ for large $K$. Otherwise the correction through that date is $O(K2^{-2h})$, giving log height at most $h+1+o(1)$, a contradiction. From that small visit the time to a site is $O(h+1)$ by the deterministic descent in W2217 §2. This proves the first assertion.

The second follows by the single-arm calculation in [LeadDates §2](LeadDates.md), now using ordinary tightness. Before entry there are no repeats. The odd count is $s/2+O_{\Pr}(\sqrt K)$. After entry each fixed successful site has eventual odd frequency $1/2$ with bounded discrepancy. For a failing site every odd state is at least three, so in $n$ steps it needs at least $(n-\log_2 V_*)/\log_2(10/3)$ odd departures. Thus the total divided by $K$ tends to $2.5$ on the successful part and is at least $2.5+(5-C)(1/\log_2(10/3)-1/2)-o_{\Pr}(1)>2.51$ on the failing part, in the sense of vanishing exceptions. Truncating to fixed sites and then enlarging the truncation also proves (2) for the no-visit bit.

## 3. Keeping arbitrary block weights through the pair comparison

Write $u=\log_2(a/2^K)$ using continuous inputs rounded down, with density $(\ln 2)2^u$. Let $W_K(u)$ be any block weights in $[-1,1]$. Use $b'=b+\epsilon$, $0<\epsilon<1/8$, and $H=\lfloor b'K+K^{1/4}\rfloor$. Set
$$
 s'=(1-b')/\mu,\quad a'=\sqrt{(1-b')/b'},\quad
 \sigma=1/(2\sqrt\mu),\quad Ru=\{u+\alpha\}.
$$
Take $t$ as in N5458 §2, a multiple of 66 within 66 of $(K-H)/\mu$. At the common lower height define
$$
 B_K(x,u)=c\!\left(V_*\!\left(\left\lfloor
   2^{H+R^{t/2+\operatorname{round}(x\sqrt{s'K}/(2\mu))}u}
                \right\rfloor\right)\right).
$$
Define $J_K(u)$ by the formula for $\widehat P_I$ with $d_I$ replaced by $B_K(\cdot,u)$ and $D$ by $\sqrt{\pi/s'}$. Then for fixed $\epsilon$,
$$
 \mathbb E_u W_K(u)(P_{I(u)}-J_K(u))\to0 .                          \tag{3}
$$
The same holds for the reverse formula. The weights in (3) must be constant on the **original** blocks.

Here are the details of this use of N5458.

1. If $N_I$ is the number retained, $6561\sqrt K\,N_I/L\to 2/\sqrt\pi$ in block $L^1$. In N5458 §7 use any block weights, in particular the signs of the discrepancies. All high-quotient boundary and conditional comparison costs there are uniform in those weights. Thus we may multiply the scaled numerator by $\sqrt\pi/2$. Replace its disagreement indicator by the fixed ordered test on the two permanent site bits. The absolute error is $o(1)$ by N5458 §4 since each orientation is a positive part of the signed difference.
2. In N5458 §§2,6 first keep the strict lead through a fixed prefix length. Freeze $W_K$ on full cells through each cut. The estimates up to its equation (4) use only boundedness and at most $2^{\lfloor bK\rfloor}+1$ boundaries. In the entrance law for this prefix the two coefficients are $U_j,1$. Use the killed convolution of §5 through the final cut. The test vanishes at equal sites. Extending the actual lead through $K$ has vanishing cost as the prefix length $j$ grows, uniformly by the absolute estimate of §6. Also $U_j\to1$. On converting positions to independent standard normal coordinates, the measure after normalization is therefore $\sqrt{\pi/s'}(V-U)_+$. No derivative or continuity of $W_K$ has been used.
3. The position $x\sqrt{s'K}/2$ in the last exponents becomes the rotation in $B_K$ by the short-height comparison of N5458 §3. This replacement is in integrated absolute error with bounded density. To spell out the passage from fixed meshes, for two index sequences differing by $o(\sqrt H)$ the mean difference of the corresponding bits tends to zero by W2438 (4), since their limiting positions agree. This gives a vanishing modulus as the scaled mesh shrinks, by taking subsequences on compact ranges. The same estimate holds for the two-factor test by the sum of the two errors. Hence the mesh law may be integrated against the continuous entrance density in (3), with tails removed by tightness. The bounded rounding in $t$ and the exponent scales has no effect.

The important remaining step is to identify $J_K$ against the actual sorted list. Replacing an arbitrary $W_K$ by a function of the limiting fields would not be justified.

## 4. Why sorting works, including ties

Normalize the time in (2) to $(j_K-CK)/(C\alpha\sqrt K)$. Let $M_I$ be the empirical probability measure of this time and the bit $d$ over all members of $I$. Take $\mathcal C$ to be the unit-time coalescing Brownian map with variance rate one as in [W2472 §2](https://research-crafter.com/p/collatz/docs/W2472). Give each distinct terminal an independent site label of law $\nu$. Write $c_*(x)$ for the permanent bit of the label at $\mathcal C(x)$ and $g_*(x)$ for its reference bit.

We claim that as $K\to\infty$ and **then** $\epsilon\downarrow0$, the pair $(M_{I(u)},J_K(u))$ converges jointly in law to
$$
 \left(
 \mathcal L_U\big(\sigma\sqrt b\,\mathcal C(U),c_*(U)\big),
 \quad D\,\mathbb E_{U,V}[(V-U)_+(1-c_*(U))c_*(V)]
 \right).                                                         \tag{4}
$$
The law and integral inside the display average only the independent normal arguments, keeping the labeled map fixed. The reverse prediction has the simultaneous limit with colors reversed. The two box coordinates converge jointly to
$$
 z=\mathbb E_U g_*(U),\qquad x=-2\sqrt{2\mu}\,\mathbb E_U[U g_*(U)].
$$

To prove this, test the measure with finitely many bounded Lipschitz functions of time and bit. By (2) their block averages change in mean by $o(1)$ if we use the normalized first-site time and its permanent bit. We next replace the block averages by circular forward averages at width $2^{-b'K}$, at a cost vanishing in the indicated order of limits. Here are details for these additional clock tests.

* Work first with uniform log measure. Let $F_K$ denote a test profile, $S_\rho$ forward averaging at width $2^{-\rho K}$ and $\Pi$ the orthogonal projection onto the original blocks. For $\rho>b$, $\|\Pi S_\rho F_K-\Pi F_K\|_2=o(1)$ by the two block endpoints. For $\rho<b$, $\|S_\rho(F_K-\Pi F_K)\|_2=o(1)$ by cancellation on complete blocks of a moving window. Thus $\|\Pi F_K\|_2^2$ is squeezed between the moving energies for exponents just below and just above $b$. These have continuous limits there by W2438 (2) including its mean term. Expanding the squared difference from $S_{b'}F_K$ now gives the asserted replacement. The actual density is bounded and varies by a relative $O(2^{-\lfloor bK\rfloor})$ inside each block. The reference value and scaled reference difference use N5401 §§2–3, with the latter replaced by a finite difference first and its increment then sent to zero.
* Use W2438 (3) with lower height $H$ for each forward average. Its telescoping error, overshoot bound and lower-height approximation apply unchanged for $H/K\to b'$, since both $H$ and $K-H$ are comparable to $K$. Its rotation comparisons also hold against bounded Lipschitz densities by their integrated alignment estimates and W2421. Its width $2^{-H+\lfloor K^{1/4}\rfloor}$ may differ by a bounded factor from the stated width. Both moving averages differ by $o(1)$ in $L^2$ since their Fourier multipliers agree up to $o(1)$ outside an arbitrarily thin strip about exponent $b'$ and the limiting energy there has no atom. Use independent stopped counts $N$ for different factors in a mixed moment. In $J_K$ use independent Gaussian arguments for each copy. Everything is bounded after integrating the Gaussian weights, so the forward replacement errors remain negligible.
* After removing the common rotation $t/2$, the scaled position of a forward probe is
$$
 x_K=\frac{\mu(N-t/2)}{\sigma\sqrt H}\ \Longrightarrow\ a'U
$$
by the stopped count law in [W2430 §3](https://research-crafter.com/p/collatz/docs/W2430). Each argument $y$ in $J_K$ similarly goes to $a'y$. The effect of a fixed extra rotation of order $\sqrt K$ on a reference probe is the deterministic shift of N5401 (4). W2438 (4) gives the same coalescing system for the whole finite list, including coincident positions. For a clock probe its lower normalized time tends to $\sigma(\mathcal C(a'U)-a'U)$. The elapsed term in W2438 (3) adds $\sigma\sqrt{b'}\,a'U$ after the lower time is multiplied by $\sqrt{b'}$. Thus the resulting clock is precisely $\sigma\sqrt{b'}\,\mathcal C(a'U)$. The ordering would be lost if one used the displacement alone.
* These finite-dimensional comparisons pass to independent random probe positions by truncation and subsequences of converging scaled indices. The rotated starting densities are compact in $L^1$ and may be approximated by bounded Lipschitz densities as in N5458 §3. Hence the moments give (4) at the finer resolution, with $b',a'$ in place of $b,1$ and coefficient $\sqrt{\pi/s'}$. Send the reference difference increment to zero as in N5401 and then $b'\downarrow b$. Gaussian integration gives continuity since the ordered map has only countably many discontinuities and its labels are piecewise constant on compacts by W2472 §2 (locally finitely many terminals). The empirical measures are tight in distribution by their tight averaged time marginal and Markov's inequality. A countable convergence-determining family of probes therefore gives the measure assertion. This argument uses vanishing approximation errors in the iterated limit. It does not require a limit for arbitrary fixed $\epsilon$ of the original mixed block observables.

Here is a deterministic continuity argument for the sorting step. Attach to each observation its uniform rank interval of length $1/L$ inside $(0,1)$. Along any sequence of empirical measures tending weakly to a measure in (4), these augmented laws are tight. In every limit the time and uniform rank are ordered, since the product of two copies puts zero mass on the open set of strict reversals. Thus the time equals its quantile at that rank almost surely, including constant intervals of the quantile. The limiting bit is a function of time almost surely because labels are shared at equal terminals. The entire augmented limit is therefore unique and at rank $\Phi(y)$ its bit is $c_*(y)$ almost everywhere. This uses no assumption that the original times have no atoms. Integrals against the two-rank kernel now converge by truncating the normal quantiles, using the uniform marginals for the tails. The same argument gives convergence of the fraction of bits disagreeing with any fixed rank cutoff.

Consequently $\mathbb E_u|J_K(u)-\widehat P_{I(u)}|$ goes to zero in the iterated limit by (4) and boundedness. In (3) use the block sign of $P_I-\widehat P_I$ and then send $\epsilon\downarrow0$. This proves (1) and the reverse assertion. In particular
$$
 (z_I,x_I,P_I,R_I)\ \Longrightarrow\
 (z,x,D\,\mathbb E[(V-U)_+(1-c_*(U))c_*(V)\mid\mathcal F],
       D\,\mathbb E[(V-U)_+c_*(U)(1-c_*(V))\mid\mathcal F]),         \tag{5}
$$
where $\mathcal F$ is the labeled map and $(z_I,x_I)$ are the original N5401 box coordinates. The sorted rank observables above converge jointly with (5).
## 5. A necessary pattern using no pairs in the test

In every ordinary block sort the parity bits as in §1. Compare the sorted list with zeros for the first three quarters and ones for the last quarter. Call the fraction of errors $e_I$. Then
$$
\begin{aligned}
 &\Pr_I\big((z_I,x_I)\in S,\ P_I-R_I>3/8,\ e_I\ge .05\big)\to0,\\
 &\text{one permanent failure}\quad\Longrightarrow\quad
                         \liminf_K\Pr_I(e_I<.05)>0 .                 \tag{6}
\end{aligned}
$$
Thus if along some unbounded sequence only a vanishing fraction of all blocks permit this **95 percent** prediction, every start reaches one. In this sufficient test one can drop the reference, all progression and lead conditions, and the second arm altogether. Conversely if every start succeeds, $e_I\to1/4$ in probability by (2). We have no proof of the needed rarity.

For the first line of (6) apply the deterministic estimates of [LeadExtremes §4](LeadExtremes.md) to the limiting field on the box. Write $Y=P-R$ and use $u,k,M,t_*$ there. Even allowing $Y=3/8$, the disagreement mass $a$ between $c_*(U)$ and $\mathbf1_{U>u}$ satisfies
$$
 \frac{D k a^2}{4\varphi(0)}
 \le D k\,\mathbb E\!\left[|U-u|\,\mathbf1_{\rm disagreement}\right]
 \le M-Y<.00029.
$$
Indeed mass within distance $w$ of the boundary is at most $2w\varphi(0)$, so integrate $(a-2w\varphi(0))_+$ over $w>0$. With $D>1.1$, $k>.51$, $\varphi(0)<.4$, this gives $a<.029$. Also $.255<t_*<.268$ by the brackets on $u$ in LeadExtremes §5 and the [rational check](check_rank_law.py). Changing the target to the last quarter costs less than $.018$. The total is below $.047$. Now use (5), joint rank continuity and the null box boundary. The second line follows from the positive lower frequency in LeadExtremes (1).

The replay checks exact finite rank sums, the parity barrier and the rounding bounds. It does not assess convergence. The rank law itself also applies with fixed artificial site labels if those bits are read explicitly. The identification of the two integer tests in (2) is where actual continuation enters this argument.
