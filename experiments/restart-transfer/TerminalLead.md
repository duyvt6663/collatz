# The odd-count lead persists through the final bit

**Written proof for independent review, following [N4804](AcrossScales.md).** Use the shortcut $T(v)=v/2$ for even $v$, $(3v+1)/2$ for odd $v$. In a fixed band $[aH,bH]$, $1/2<a<b\le1$, take $x<y=x+e$ with $e=1$ or $2$. Put $n=\lfloor\log_2 H\rfloor$ and
$$
 G_t=K_t(y)-K_t(x),
$$
where $K_t$ counts odd inputs to the shortcut map through step $t$. In probability statements take $x$ uniform modulo $2^n$, without imposing band or coprimality conditions, using any positive representatives. Let $\tau$ be the first common date with equal values and equal counts. Whether $\tau\le t$ is determined by the first $t$ low bits of $x$ for $t\le n$, since equal counts give identical slopes in the remaining digits. If one start reaches one and the other never does, then $\tau>n$. This implication also holds for differing labels invariant under $T$.

There is an absolute $0<\kappa<1$ such that for $(\log n)^2\le h\le\sqrt n$,
$$
 \Pr\left(\tau>n,\ \min_{\lfloor n/2\rfloor\le t\le n}|G_t|\le h\right)
 \ll \frac1{\sqrt n}\left(\frac h{\sqrt n}\right)^\kappa . \tag{1}
$$
In particular a return to zero even on the last available bit costs a power of $n$. This improves the restriction in [AcrossScales](AcrossScales.md#a-further-restriction-to-one-sustained-lead), which allowed the lead to shrink or disappear near the end.

Put $m=\lceil(\log n)^{10}\rceil$. For some absolute $D$ the sufficient switch test there may be restricted to pairs satisfying
$$
   |G_t|\le 4\sqrt{t\log n},\qquad
   |G_t|>
   \begin{cases}
     \sqrt t/(\log n)^3 & m\le t<\lfloor n/2\rfloor,\\
     \sqrt n/(\log n)^D & \lfloor n/2\rfloor\le t\le n .
   \end{cases} \tag{2}
$$
Use the earlier first-half estimate, (1) with $h=\sqrt n/(\log n)^D$, $D\ge\max(3,2/\kappa)$, and the same martingale upper tail through $n$. All excluded switches in the fixed band total $O(H/(\sqrt n(\log n)^2))$ by bounded multiplicity of residues. Thus a single trajectory has the larger odd count and the larger value throughout this extended range. Indeed the ratio of the larger value to the smaller is at least $3^{|G_t|}/2$ for large $H$ by the multiplier estimate there. In particular the ratio diverges uniformly.

## Contraction at the remaining time scale

Use the [N3330 affine estimate](https://research-crafter.com/p/collatz/map?step=N3330) and prefix bounds of [AcrossScales](AcrossScales.md). Write $\mathcal F_t$ for the first $t$ low bits of $x$. Both current coordinates depend affinely on the unexposed high digits with odd slopes $3^{K_t(x)}$ and $3^{K_t(y)}$. Thus each next parity bit is conditionally fair, and $G_t$ is a martingale with increments bounded by one.

For $w=x,y$ put $\lambda_t(w)=3^{K_t(w)}2^{-t}$ and $E_t(w)=T^t w-\lambda_t(w)w$. Let $A_t$ mean $\tau>t$ and $\lambda_j(w),E_j(w)\le n^{10}$ for both trajectories through all dates $j\le t$. The discarded offset events have total probability $O(n^{-4})$ by the square-root moment bound in [AcrossScales](AcrossScales.md). These are prefix conditions. At a prefix in $A_t$ put $g=G_t$, $X=T^t x$, $Y=T^t y$. Then
$$
 3^{(-g)_+}Y=3^{g_+}X+c,\qquad |c|\le4\cdot3^{|g|}n^{10}
$$
by cancellation of the linear terms in $x$. The cited affine estimate bounds the probability of avoiding an aligned meeting over $s$ steps by $O((|g|+\sqrt{\log(2+|c|)})/\sqrt s)$ for uniform residues of $X$ modulo $2^s$, with the initial gap $g$ included in alignment. This uniformity holds conditionally by the odd slope. Hence for $1\le s\le n-t$,
$$
 \Pr(A_{t+s}\mid\mathcal F_t)\le
 \frac{C}{\sqrt s}\left(|G_t|+\sqrt{|G_t|+\log n}\right). \tag{3}
$$
The right side uses only data through the current prefix. We never condition on the offset bounds holding in the future.

Take $R$ the largest power of two at most $n/2$. At successive remaining times $r=R,R/2,\ldots$ give each surviving prefix at $t=n-r$ the weight (with $a_0>0$)
$$
      w_r(G_t)=\exp(-a_0|G_t|/\sqrt r).
$$
For $r\ge(\log n)^4$ the expected surviving weight contracts by a fixed factor $\rho<1$ on halving $r$.

* For $|G_t|\le M\sqrt r$ with a sufficiently small fixed $M>0$, (3) gives survival over $r/2$ bits at most $1/2$ for large $n$. The ratio to the old weight is at most $e^{a_0M}/2$.
* For $|G_t|>M\sqrt r$, take the sign of $G_t$ before exposing more bits. The conditional moment generating function over $r/2$ bits of the signed increment at parameter $\theta$ is at most $e^{r\theta^2/4}$ by the bounded increments. Taking $\theta=a_0\sqrt{2/r}$ gives a ratio at most
$$
 \exp\left(-a_0(\sqrt2-1)M+a_0^2/2\right).
$$
Here we used $|G_{t+r/2}|\ge\operatorname{sgn}(G_t)G_{t+r/2}$ and dropped all survival restrictions on the future.

Both ratios are strictly below one for sufficiently small fixed $a_0>0$. The initial mass is $O(1/\sqrt n)$ by N3330. For $0<\kappa<1$ sufficiently small that $\rho\le 2^{-\kappa/2}$,
$$
 \mathbb E[\mathbf 1_{A_{n-r}}w_r(G_{n-r})]
 \ll n^{-1/2}(r/n)^{\kappa/2}. \tag{4}
$$

### Approaching zero at any late date

When $h\le\sqrt r$, the chance from $g=G_{n-r}$ of reaching $[-h,h]$ within the next $r$ steps is $O(w_r(g))$. Indeed stop the exponential supermartingale for increments toward zero at the first hit, with parameter $a_0/\sqrt r$. Its bound is $e^{a_0+a_0^2/2}w_r(g)$.

If $h^2\ge R$ the original survival bound suffices. Otherwise stop halving at $r_*\in[h^2,2h^2)$. For the final $r_*$ dates the hit estimate and (4) already give (1). For each preceding group with remaining times from $r$ down to $r/2$, apply the hit estimate and restart at the first hit in the group. There are still at least $r/2$ bits so (3) costs a further $O(h/\sqrt r)$. The contributions
$$
 O\left(n^{-1/2}(r/n)^{\kappa/2}h/\sqrt r\right)
$$
sum geometrically to the asserted bound. Dates between $\lfloor n/2\rfloor$ and $n-R$ cost $O(n^{-1/2}h/\sqrt n)$ by the initial survival bound and the same restart. Adding the offset exceptions proves (1).

## A terminal interval predicted from any earlier prefix

In fact, take a deterministic interval of dates $s<v\le n$, $s\ge\lfloor n/4\rfloor$, and write $R_0=v-s$. Let $Z$ be **any** real number determined by the first $s$ bits. For $(\log n)^2\le h\le\sqrt{R_0}$ and a possibly smaller absolute $\kappa>0$,
$$
 \Pr(\tau>n,\ |G_v-Z|\le h)
 \ll n^{-1/2}(h/\sqrt{R_0})^\kappa . \tag{5}
$$
The underlying conditional bound is
$$
 \Pr(A_v,\ |G_v-Z|\le h\mid\mathcal F_s)
 \ll \mathbf1_{A_s}(h/\sqrt{R_0})^\kappa .
$$
The good-prefix event in this conditional statement is important. Integrating it, using $\Pr(A_s)\ll1/\sqrt n$ and adding the $O(n^{-4})$ offset exceptions, gives (5).

Thus one may also exclude switches satisfying **any** of at most $(\log n)^B$ tests
$$
  |G_v-Z|\le\sqrt{R_0}/(\log n)^D
$$
for predetermined date intervals with $R_0\ge(\log n)^{2D+4}$ and centers known by their respective start dates. Take $D\ge(B+2)/\kappa$ for fixed $B\ge0$. The total cost is still $O(H/(\sqrt n(\log n)^2))$. For example, use $v=n$, every dyadic suffix of admissible length at most $n/2$, and $Z=G_s$. The remaining switches satisfy $|G_n-G_s|>\sqrt{n-s}/(\log n)^D$ on all those suffixes while the sign remains fixed.

For (5) use weights centered at $Z$ and measure remaining time to $v$. Start with the largest power of two $R\le R_0$, at date $v-R\ge s$. The far-from-center exponential estimate is unchanged. Close to $Z$ the new issue is that (3) only gives a useful bound near zero. We give the needed dispersion estimate.

At a prefix in $A_{v-r}$ with dyadic $r\ge(\log n)^4$ bits left and $g=G_{v-r}$, either $|g|\le M\sqrt r$ so (3) applies, or
$$
 \Pr\big(|G_{v-r/2}-g|\ge c_0\sqrt r\mid\mathcal F_{v-r}\big)\ge p_0 \tag{6}
$$
for absolute $c_0,p_0>0$. To prove this in the second case, observe the gap only at moves, until first reaching zero. By [N3330, §2](https://research-crafter.com/p/collatz/map?step=N3330) the signs are fresh fair signs, and the expected time including the next move at nonzero gap $j$ is $O(1+\nu_2(|j|))$, uniformly in the offset. Independent fresh bits may be appended for this waiting-time estimate.

Stop at zero or after $b=\lfloor\epsilon r\rfloor$ moves, whichever occurs first. The expected elapsed time is $O(b+\sqrt b\log n)$. Indeed write $S_i$ for a simple symmetric walk, continuing its signs even after a stop. For the $i$-th visited state the contribution from divisibility by $2^l$ is bounded by
$$
 \Pr(2^l\mid g+S_i)\ll 2^{-l}+(i+1)^{-1/2}.
$$
This follows by grouping the unimodal binomial masses on their parity lattice by residue, bounding each sampled mass away from the mode by the average of the intervening block in the direction of the mode, with at most two peak terms left. Only $l\le\log_2(2n)$ matter before stopping, since the nonzero gap has size at most $2n$. Summation proves the expectation bound.

The probability of reaching zero in the first $b$ moves is at most $b/g^2$ by the maximal inequality. Choose $\epsilon$ sufficiently small in terms of $M$ and the absolute waiting-time constant. Markov's inequality for the elapsed time then shows that at least $b$ moves occur by date $v-r/2$ with probability at least $1/2$. For $\Delta=G_{v-r/2}-g$, martingale orthogonality gives $\mathbb E\Delta^2\ge b/2$ since squared increments count moves. The bounded-increment tail bound gives $\mathbb E\Delta^4\ll r^2$. Cauchy–Schwarz now yields (6).

Choose a small fixed $u>0$ and use the near-center case $|g-Z|\le u\sqrt r$. If (3) gives survival at most $1/2$, the weight ratio is at most $e^{a_0u}/2$. Otherwise (6) gives a ratio at most
$$
   e^{a_0u}\left(1-p_0+p_0 e^{-a_0\sqrt2(c_0-u)}\right).
$$
For $u$ sufficiently small its derivative in $a_0$ at zero is negative. Now choose $a_0>0$ small enough that both near-center bounds and the far-center estimate with threshold $u$ contract strictly. If $h^2\ge R$ the conditional assertion is immediate. Otherwise condition on $\mathcal F_s$, bound the initial expected weight by $\mathbf1_{A_s}$ and iterate the contraction down to $r_*\in[h^2,2h^2)$. The final hit bound with this center proves the conditional assertion, hence (5).

These estimates are for a restricted class of genuine switches. The required upper bound on the other switches remains open.

## An extra interval after the residue bits run out

The lead persists **beyond** $n$ with the same exception budget. Set
$$
 L=\sqrt n/(\log n)^D,\qquad r=\lfloor n/(\log n)^{2D+2}\rfloor,\qquad \alpha=\log_2 3.
$$
Use (1) to exclude a late lead of magnitude at most $2L$, with the same order of exceptions. Up through date $n+r$ the sign then stays fixed from $m$ onward and the magnitude exceeds $L$ throughout $[\lfloor n/2\rfloor,n+r]$, except for a further $O(H n^{-4})$ pairs. Moreover **every** left value and right value at any two dates of $[m,n+r]$, even different dates, have distance at least
$$
              H^{\alpha/2-o(1)}. \tag{7}
$$

Here is how to control additional bits without assuming joint uniformity. For either start $w$ in the band, exclude $O(H n^{-4})$ cases so that
$$
  |K_t(w)-t/2|\le 5\sqrt{n\log n}\quad(0\le t\le n),
  \qquad T^n w=\lambda w+E,\quad 0\le E\le n^{10},
  \quad \lambda=3^{K_n(w)}2^{-n}.
$$
Use the binomial tail and the offset estimate in [AcrossScales](AcrossScales.md). For fixed $K_n$ the possible images lie in $[1,2\lambda H]$, with $\lambda H=H^{\alpha/2+o(1)}$. Each image has at most $1+n^{10}/\lambda$ possible starts by the displayed affine approximation.

Among integers up to $2\lambda H$, all but $O(\lambda H n^{-30})$ have
$$
     |K_i-i/2|\le5\sqrt{r\log n}\qquad(0\le i\le r)
$$
by the binomial tail and a union bound on residues modulo $2^r$, since $2^r=o(\lambda H)$. Charging these exceptions with the multiplicity bound and summing over the at most $n+1$ choices of $K_n$ costs $O(H n^{-4})$. Apply this separately to the two trajectories. The gap therefore changes by at most $10\sqrt{r\log n}=o(L)$ after date $n$ through date $n+r$.

To see (7), set $V_t=T^t w$. The resulting count bounds give, uniformly for $0\le t\le n+r$,
$$
 \log_2 V_t=\log_2 w+\alpha K_t(w)-t+H^{-\alpha/2+o(1)}
                  \cdot O(1).
$$
Indeed the multiplicative lower bound first gives $V_t\ge H^{\alpha/2-o(1)}$, so $\sum_{j<t}1/V_j\le H^{-\alpha/2+o(1)}$ controls the logarithms of the odd-step correction factors.

If two compared values differ by more than a factor of two, (7) follows already. Otherwise the count bounds and nonzero drift $\alpha/2-1$ give $|t-i|=O(\sqrt{n\log n})$ for the two dates, hence $|K_t(x)-K_i(y)|=O(\sqrt{n\log n})$. Write these signed differences as $j,k$. They cannot both vanish because the same-date gap is nonzero. By integer separation of powers of two and three,
$$
   |k\alpha-j|\gg 2^{-O(\sqrt{n\log n})}=H^{-o(1)}.
$$
Indeed clear the negative powers in $3^k2^{-j}$ and use distinct integer numerator and denominator. This lower bound dominates the logarithmic correction errors and $|\log_2(x/y)|=O(1/H)$. The log ratio therefore has magnitude at least $H^{-o(1)}$, giving (7) by the lower bound on both values.

This removes the need to count any genuine switches with a close cross-date approach in that window. The upper bound for the remaining switches is open.
