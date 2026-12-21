# A positive share of switches has a direct reverse at one prescribed gap

**Conditional written argument for independent review under [N5116](SpacedReturns.md).** The extra input here is a two-point comparison at a short cut. Section 2 states it explicitly and §3 gives the permanent-label estimates needed to use the project's comparison argument. This is separate from the [short list of gaps](DirectReverses.md#3-one-failure-forces-the-one-join-test-on-a-short-list-of-gaps), which requires no Gaussian comparison.

**Follow-up.** [CutTransfer](CutTransfer.md) supplies (5) and the additional whole-band comparison on the local project inputs. The proof below keeps those dependencies separate so the calculation can be checked independently.

Credit to Solver 10 for the displacement curve and calibration in [W2229](https://research-crafter.com/p/collatz/docs/W2229), and the three-point question in [W2350](https://research-crafter.com/p/collatz/docs/W2350). Those drafts work at a common finite deadline. Here the labels are permanent throughout. We seek either orientation, with actual nearby starts and exact joins.

## 1. A consequence of the pair curve

Use $c(x)={\bf1}_{x\text{ never reaches one}}$, $\alpha=\log_2 3$, $\mu=1-\alpha/2$, $J=2^n$, $b=\lceil\log_2 J\rceil$, $Z=\lfloor2^y\rfloor$,
$$
 F(y)=c(Z),\qquad D(y)=c(3Z+2)-F(y),\qquad
 M=\int_b^J |D(y)|\,dy/\sqrt y .
$$
Under one failure we use $M\gg\ln\ln J$ from [W2076 §1 and §8](https://research-crafter.com/p/collatz/docs/W2076) with its inputs. Indeed §1 includes permanent labels, and one can sum its disjoint windows exactly as in §8. The same sibling comparison applies since $c(2Z)=c(Z)$ and $c(2Z+1)=c(3Z+2)$.

Fix **any** $\nu>0$. For $j=\lfloor y\rfloor$ let $G_j=\lfloor\nu\sqrt j\rfloor$. Use the test of [DirectReverses §1](DirectReverses.md#1-test-at-one-gap) with $G=G_j$. A positive edge has $c(X)=0,c(3^GX-1)=1$. Call it good if the simultaneous conclusions there hold and at least one direction supplies the reverse edge at every allowed lag and every common good translation index. This includes both physical sides, the neighborhoods and the exact joins. Use $dy/y$ on $[b,J)$ and $X=Z$ first.

Assume the permanent version of the pair curve, with $U=U(1,2)>0$ from [N3360](https://research-crafter.com/p/collatz/map?step=N3360),
$$
 H_n(v)=\frac1M\int_b^J
 |F(y+\alpha\lfloor v\sqrt y\rfloor)-F(y)|\,dy/y
 \longrightarrow H(v)=\frac1U\int_0^v e^{-\mu u^2}\,du .              \tag{1}
$$
Then
$$
 \boxed{\quad\liminf_{n\to\infty}
 \frac{\text{mass of good positives}}{\text{mass of positives}}
 \ \ge\ 1-\frac{H(2\nu)}{2H(\nu)}>0 .\quad}                            \tag{2}
$$
In the uniform tile then uniform member sample of DirectReverses, let $P_j$ be the fraction of **all** starts that are good positives. Even with arbitrary allowed class choices,
$$
                   \sum_{j=b}^{J-1}P_j/j\gg_\nu M\gg_\nu\ln\ln J .     \tag{3}
$$
The constants can depend on the failure. Thus an upper $o(\ln\ln J)$ on an unbounded sequence of these windows would suffice. This concerns the octaves of $X$ and sublinear prefixes in that test. [SynchronizedReturns](SynchronizedReturns.md) treats the linear prefix in the original sample.

**Proof.** Set $t_j=\alpha G_j$. Consider $F$ at $y,y+t_j,y+2t_j$. Replacing either exponent by $\lfloor i\nu\sqrt y\rfloor$, $i=1,2$, costs $O(1)$ integrated over the table. Indeed each difference is bounded, and [N3330](https://research-crafter.com/p/collatz/map?step=N3330) gives $O_\nu(j^{-1/2})$ per octave before weighting, by testing each bounded extra power and the bounded integer carry on the translated octave. We can extend a partial octave for this upper bound. Therefore the first and long edge disagreement masses are $M H(\nu)+o(M)$ and $M H(2\nu)+o(M)$.

Changing variables to $y+t_j$ preserves length on each octave. On a doubling band $[m,2m)$ the images are disjoint, with total omitted and excess length $O_\nu(\sqrt m)$ since $G_j$ is nondecreasing. The density changes by a relative $O_\nu(m^{-1/2})$. Recomputing the gap there changes the exponent by $O_\nu(1)$, with the same summable comparison cost as before. Hence the second edge has the same mass as the first up to $O_\nu(1)$. The integral of the signed first difference is $O_\nu(1)$ by the same change of variables. The two orientations each have mass $M H(\nu)/2+o(M)$.

For bits $a,b',d$, twice the indicator of $a=d\ne b'$ is
$|a-b'|+|b'-d|-|a-d|$. Thus the alternating mass is
$$
                  M\left(H(\nu)-H(2\nu)/2\right)+o(M).
$$
Charge $010$ to the first edge, $101$ to the second. Each positive can be charged at most twice, once at its own position and once from the preceding position. Translation in the second case and recomputation of its gap have the same bounded total cost, also for the exponent with negative sign. The four-bit comparison of [DirectReverses §3](DirectReverses.md#transferring-the-required-bits) and the simultaneous test cost $O(\sum_{j\ge b}1/(j(\ln j)^2))$ in total. Thus each charged edge outside these exceptions has the required reverse family. This proves (2) since the integrand in (1) decreases strictly on $(0,\infty)$. With selected classes we use the bounded density change in the four-bit comparison only to deduce (3).

## 2. Exact additional comparison needed for (1)

For clarity, we give sufficient hypotheses for (1). Use the bound
$$
 \sum_m m^{-1/2}\int_{m/2}^{3m}|F(y+\alpha)-F(y)|\,dy\ll M+1             \tag{4}
$$
over dyadic bands meeting $[b,J]$ with a bounded number of end bands added. Section 3 supplies this bound with project inputs.

The **additional conditional input** is the following permanent form of the two short-cut comparisons in W2229 (3), including the normalization. For small fixed $\delta>0$, $0<\xi<1/4$, let $8b\le q\le J/8$, $I_q=[q,(1+\xi)q]$, $K_\delta(x)=e^{-x^2/\delta}/\sqrt{\pi\delta}$ and
$$
\begin{aligned}
 A_q(h)&=\int_{I_q}|F(y+\alpha\lfloor h\sqrt q\rfloor)-F(y)|\,dy/q,\\
 B_q(u)&=\int_{I_q-\mu\delta q}|F(z+\alpha\lfloor u\sqrt q\rfloor)-F(z)|\,dz/q,\\
 C_q&=\int_{I_q}|D(y)|\,dy/\sqrt q.
\end{aligned}
$$
Assume for each fixed $h\ge0$
$$
\begin{aligned}
 A_q(h)&=\int_0^\infty[K_\delta(u-h)-K_\delta(u+h)]B_q(u)\,du+e_q(h),\\
 C_q&=(4U/\delta)\int_0^\infty u K_\delta(u) B_q(u)\,du+e'_q,\\
 \int_{8b}^{J/8}(|e_q(h)|+|e'_q|)\,dq/q&=o(M).
\end{aligned}                                                        \tag{5}
$$
No limit over increasing deadlines is implicit here. The price estimates below address the label part of this hypothesis. The distributional and calibration arguments of the project still require independent verification.

Here is the deduction following W2229 §2 through §4. Telescoping (4) gives $|H_n(h)-H_n(k)|\ll|h-k|+b^{-1/2}$ locally uniformly. Indeed the smaller shift translates each octave piece with density at most one by monotonicity and each subsequent fixed step preserves this. At most $O(|h-k|\sqrt m+1)$ steps are needed. The limiting Lipschitz bound is independent of the compact set. Take a locally uniformly convergent subsequence and extend the limit $H$ oddly, with $H(0)=0$.

Integrate (5) in $dq/q$ and divide by $M$. Put $x=y/q$ on the left and $x=z/q+\mu\delta$ on the right. Then $dy\,dq/q^2$ becomes $dx\,dy/y$ in absolute value, and likewise with $z$. For the calibration the measure becomes $dx\,dy/\sqrt{xy}$. End doublings cost $O(1)$ before normalization by boundedness for the displacements and N3330 for the calibration. For the Gaussian tails, writing $q=rm$, $1\le r<2$, the sum of $B_{rm}(u)$ over bands with $u\le c_1\sqrt{rm}$ is $O((1+u)(M+1))$ by (4) and telescoping, for small fixed $c_1$. The rest has exponentially small integrated cost per band. The substitutions preserve floors exactly, for example $u\sqrt q=(u/\sqrt{x-\mu\delta})\sqrt z$.

Thus the first identity averages $H(h/\sqrt x)$ over $[1,1+\xi]$ against the same average on the right with $B_q(u)/M$ after integration replaced by $H(u/\sqrt{x-\mu\delta})$. The calibration has $x^{-1/2}$ on the left. Dividing by $\xi$ and sending it to zero gives
$$
 H(h)=\int_{\mathbb R}K_\delta(u-h)H(u/\sqrt{1-\mu\delta})\,du,
 \qquad U H'(0)=1,
$$
where the derivative identity follows by differentiating the first identity at zero and using the calibration. Gaussian smoothing gives smoothness. Expansion at $\delta=0$ gives $H''/4+\mu h H'/2=0$ since the kernel has variance $\delta/2$. Linear growth controls the tails of the expansion. The unique solution is (1), hence every subsequence has the same limit.

## 3. Paying for labels at a short cut

We record the permanent counterparts of [W2026 §3](https://research-crafter.com/p/collatz/docs/W2026) (5),(6). Assume N3169, N3330 and [N4463](https://research-crafter.com/p/collatz/map?step=N4463) with their inputs. Let $S_k$ be the ordinary average of $|c(3v+2)-c(v)|$ on octave $k$ and $R_k$ the average of $2p(1-p)$ on its aligned cells of length $2^{\lfloor\eta k\rfloor}$ with $p$ the ordinary mean of $c$ in that cell. Use sufficiently small fixed $\eta$. For the bands of (4) put
$$
 Q_m=1+\sum_{m/3\le k\le4m}\left(S_k+R_k/\sqrt m\right).
$$
Here $Q_m$ denotes a price, distinct from the signed score of N4463. We have
$$
                        \sum_m Q_m/\sqrt m\ll M+1 .                    \tag{6}
$$
Indeed the sibling score with weights $1/\sqrt k$ on $[b,J)$ is comparable to $M$ by integration. Its tapered part below $b$ costs $O(1)$ by N3330, since $S_k\ll k^{-1/2}$. N4463 §2, in the notation of [PowerRuns §1](PowerRuns.md#1-what-has-to-be-paid-for), bounds the weighted sum of $R_k/k$ by the signed score plus an error, and the signed score is bounded by the sibling score. One may use a permitted grid cutoff $b'\asymp b$ there, for instance the integer log base two of the largest convergent denominator of $\alpha$ below $\sqrt J$, by the linear forms bound. Any extra end bands cost $O(1)$ directly using $R_k\le1$ and N3330. Bounded overlap gives (6).

At a cut $h\le\delta_0 m$ with small fixed $\delta_0$ take forms $Y_i=3^{a_i}z+c_i$ with $0\le a_i\le h$ and $|c_i|\le 2^{3h+3}$. For quotient octaves $2^{j-h}\le z<2^{j+1-h}$ with $m/2\le j\le 3m$, the total cost satisfies
$$
 \sum_z\frac{|c(Y_1)-c(Y_2)|}{mz}
 \ll (1+|a_1-a_2|/\sqrt m)Q_m/\sqrt m .                            \tag{7}
$$
To see this, partition each octave of $z$ into aligned blocks $B$ of length $2^{\lfloor\theta m\rfloor}$ with $\delta_0\ll\theta\ll\eta$, and write $p_a(B)$ for the mean of $c$ on **all** integers in the dilated interval $3^a B$. The mean of $c(3^az+c_i)$ over $B$ differs from $p_a(B)$ by $O(m^{-8})$. Use the [N3169 progression comparison](TriplingBalance.md) on the shifted interval, then discard the two end pieces due to $c_i$ at exponentially small cost. The comparison uses a small fixed fraction of $\theta m$ updates, much larger than the ternary exponent by choice of $\delta_0$. Invariance holds exactly.

With $p=p_{a_1}(B)$ and $q=p_{a_2}(B)$, the mean disagreement on this block is at most $4p(1-p)+|p-q|+O(m^{-8})$, by comparing both bits to the more common bit for $p$. Bound the weight from above by a constant times uniform octave weight divided by $m$. In the first term, the intervals $3^{a_1}B$ partition a dilated octave. They are exponentially shorter than the cells defining $R_k$. Discard intervals crossing cell boundaries at exponentially small relative cost. Concavity of $2p(1-p)$, adding the omitted pieces with nonnegative terms, bounds the remaining average by a constant times the corresponding coarse cell averages. At a fixed exponent each output octave occurs for at most two $j$.

Telescope the second term through consecutive powers. By the same progression comparison at stride three, $p_{a+1}(B)$ equals the mean of $c(3v+2)$ over integers $v\in3^a B$ to error $O(m^{-8})$. Each step thus costs the corresponding ordinary sibling averages. The same multiplicity bound applies at each fixed power. Summing gives $O((\sum R_k+|a_1-a_2|\sum S_k)/m+m^{-7})$, proving (7).

If $Y_2=3^dY_1+c_*$, put $D_*=1+d+\sqrt{\ln(2+|c_*|)}$. For cuts leaving room for another small linear cut, the cost improves to $O(D_* Q_m/m)$. Run $h'\asymp m$ further steps with $h+h'\le\delta_0 m$. For the forms at the later cut the exponent and intercept bounds still hold by direct iteration. N3330 gives nonalignment probability $O(D_*/\sqrt v)$ after $v$ steps on fair quotient bits. The adjusted gap is a martingale stopped at zero on alignment, with second moment at $h'$ at most $d^2+O(D_*\sqrt{h'})$. Cauchy on survival gives absolute first moment $O(D_*)$ for $D_*\le\sqrt{h'}$, and the second moment alone suffices otherwise. Average (7) over the surviving prefixes, using the ordinary uniform bits on each octave for the upper bound. This is the refinement in [W2189 §4](https://research-crafter.com/p/collatz/docs/W2189). At $h=0$ the comparison of $Z$ to $3Z+r$ for $r=0,1,2$ can start by exposing the extra cut directly. The all-odd exceptional tag $h'+1$ costs exponentially little. This proves (4) by (6).

**Scope of the comparison.** Equations (6),(7) and their refinement provide the fixed-word prices used for truncation, grid replacement and taking the two-copy limits of W2189 and [W2213](https://research-crafter.com/p/collatz/docs/W2213). At the cut $33\lfloor\delta q/33\rfloor$ the labels are invariant, so there is no deadline strip to estimate. Subject to the fair-word laws, tie bounds, moment controls and calibration in those arguments applying with these prices, the rescaling of W2229 §3 yields (5). We have isolated (5) as a hypothesis to keep that dependence explicit. For an additional whole-band hypothesis and a gap chosen after seeing each band, see [Adaptive](Adaptive.md).
