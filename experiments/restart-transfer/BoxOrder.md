# A simultaneous upper bound on approaches between the two intervals

**Written proof for independent review under [N5011](EndpointBoxes.md).** This uses [N3330](https://research-crafter.com/p/collatz/map?step=N3330) and the [affine family bound](AffineFamilies.md). No density or joint seed input is needed for the upper bounds. Applying them to the divergence criterion retains the separate hypotheses of N5011.

Use the two sets from N5011,
$$
 \mathcal L=\{3^i(X+e)+b\},\qquad
 \mathcal H=\{3^{G+i}(X+e)+b\},
 \quad 0\le i\le r,\quad |e|,|b|\le2^r.
$$
Every parameter in the sets is integral. Say the two sets **separate** if each set has one permanent label and these labels are opposite. Either orientation is allowed.

Take $X$ uniform on the selected progression in one tile, or on the original whole-level progression with one common ternary class. Let $n$ be the floor of the base-two logarithm of the number of terms in this progression. We use only that the stride is odd, $n\asymp j$, the smallest $X$ is at least $2^n$, and $G\asymp\sqrt n$. These hold for the fixed sufficiently small positive parameters of N5011. In particular in a tile of length $2^M$ the number of terms is $2^{M-h-p}3^{-h}+O(1)$, and $X$ has order $2^{j-h-p}3^{h/2}$. Assume $1\le r\le G$.

## A loss at the width boundary

If $G\le 2r$, separation is impossible. For $r\le G\le 2r$ put $q=G-r$, choose $e$ so that $2^q\mid X+e$ with $|e|<2^q$, and take
$$
            3^r(X+e)-1,\qquad 3^G(X+e)-2^q.
$$
The first $q$ steps are odd on the first arm and even on the second. Their endpoints agree. If $G<r$ the two original sets already intersect.

For $G>2r$ there is the pointwise estimate
$$
                   \Pr(\text{separation})\ll\frac{G-2r}{\sqrt n}.       \tag{1}
$$
Take $e=-(X\bmod 2^r)$ and $z=3^{2r}\lfloor X/2^r\rfloor$. After $r$ steps from $3^r(X+e)-1$ and $3^G(X+e)$ we have $z-1$ and $3^{G-2r}z$. Given $X\bmod 2^r$, $z-1$ has an odd stride and at least $2^{n-r}$ terms. Apply N3330 with gap $D=G-2r\ge1$ and offset $3^D$, at cost $O((D+\sqrt D)/\sqrt{n-r})$. This proves (1). Thus widths within $O(\sqrt j/(\log j)^2)$ of $G/2$ already have a summable upper. N5011 uses a smaller width.

## All pairs have to keep the same order

For a member $w=3^a(X+e)+b$ write $L_t(w)=a+K_t(w)$ with $K_t$ the number of odd inputs in $t$ shortcut steps. Retain the given representation when taking extrema. Set
$$
              D_t=\min_{w\in\mathcal H} L_t(w)-
                          \max_{v\in\mathcal L}L_t(v).
$$
For $G>2r$, $1\le d<G-r$ integral and any fixed $0<\epsilon<1$,
$$
 \Pr\left(\text{separation},\ \min_{0\le t\le (1-\epsilon)n}D_t\le d\right)
          \ll_\epsilon d/\sqrt n+n^{-1/4}.                            \tag{2}
$$
For $r$ at most a sufficiently small constant times $G$, the right side improves to $O_\epsilon((d+\sqrt{\log n})/\sqrt n)$.

One can include the final available bit. For some absolute $\kappa>0$ and $(\log n)^2\le d<\min(G-r,\sqrt n)$,
$$
 \Pr\left(\text{separation},\ \min_{0\le t\le n} D_t\le d\right)
                    \ll (d/\sqrt n)^\kappa+n^{-1/4}.                 \tag{3}
$$
Thus take $d=\lfloor\sqrt n/(\log n)^C\rfloor$ for sufficiently large fixed $C$. Except on a fraction $O((\log j)^{-2})$ of the whole sample, separation forces **every** high-set trajectory to stay above **every** low-set trajectory through $n$. Even comparing a high-set value at one date with a low-set value at another, the ratio is at least $(3/2)^d$ whenever both dates are in $[0,n]$ and differ by at most $d$. If stopping at $(1-\epsilon)n$, one can take $C=2$.

These are upper bounds for the losses, uniform over the permitted classes. Imposing the full ordering therefore preserves the conditional divergence of N5011 since $\sum_j 1/(j(\log j)^2)<\infty$. The count of the still perfectly ordered separating sets is open.

## Proof of the upper bounds

Use uniform low $n$ bits of $X$ and at the end multiply probability bounds by two for the actual progression. Separation itself need not be determined by these bits. It requires that no cross pair ever has a meeting with equal adjusted counts. Such meetings through $n$ and the tests of adjusted counts are prefix events.

For each arm write
$$
               T^t w=3^{L_t(w)}2^{-t}X+E_t(w).
$$
The initial offset is $3^a e+b$, of size $2^{O(\sqrt n)}$. Each new bit $p$ updates $E$ to $(3^p E+p)/2$. The square-root moment therefore contracts by the factor $(1+\sqrt3)/(2\sqrt2)<1$ up to an additive constant. There are $2^{O(\sqrt n)}$ arms, so outside probability $2^{-\Omega(\sqrt n)}$ all offsets through $n$ are bounded by $2^{C_0\sqrt n}$ for sufficiently large fixed $C_0$, by Markov's inequality and a union bound.

Since $D_0=G-r$ and the difference of the two extrema changes by at most one per step, the first date with $D_t\le d$ has $D_t=d$. At that stopping time choose one pair attaining the extrema, using the prefix only. The two current values obey
$$
             V=3^d U+c,\qquad |c|\le(1+3^d)2^{C_0\sqrt n}
$$
under the offset bound checked through the stop. The remaining high quotient still gives uniform residues of $U$ by its odd slope. If the stop is by $(1-\epsilon)n$, N3330 over the remaining bits costs $O_\epsilon((d+n^{1/4})/\sqrt n)$. There is no sum over the original number of pairs. This proves (2).

### Improving the initial offset cost for small widths

When $r/G$ is sufficiently small we may first wait $t_*=O(G+r)$ steps for the offset contraction in [AffineFamilies §§1–2](AffineFamilies.md). In detail take the time $t_*$ of that proof for the union of the two sets, of log size $O(r+1)$ and initial log offset $O(G+r)$. At all later dates through $n$ the expected sum of square roots of the absolute offsets of distinct forms is $O(n)$. Indeed iterate its (4), bounding the span by $G+r+n$, and use its (2) for an incomplete final block. Thus all later offsets are at most $n^{12}$ except with probability $O(n^{-4})$.

If $d\le G/4$, reaching $D_t\le d$ by $t_*$ requires a centered count deviation of at least $G/4$ on some arm for $r\le G/4$. The fair binomial tails cost $O(t_* 2^{O(r)}\exp(-c G^2/t_*))$, exponentially small in $G$ for sufficiently small $r/G$. For $d>G/4$ the claimed improvement follows directly from (2). So the same stopping argument with polynomial offsets proves the improved bound.

### Late approaches

Use the polynomial offset bound from $t_*$ onward, which did not require small $r/G$. At $s=\lfloor n/2\rfloor$, keep one representative of each distinct form in each set. The expected total number is $O(1)$ by [AffineFamilies (1)](AffineFamilies.md), since its parameter $1+A+\sqrt{(D+R)R}$ is $O(\sqrt n)$ here. More than $M$ representatives cost $O(1/M)$.

For any fixed cross pair of these representatives given the prefix, the chance of avoiding aligned meeting through $n$ and approaching within $d$ in absolute adjusted gap at any date of $[s,n]$, while keeping the polynomial offset bounds, is
$$
                         O((d/\sqrt n)^{\kappa_0})                    \tag{4}
$$
for an absolute $0<\kappa_0<1$. This is the conditional contraction of [TerminalLead](TerminalLead.md#contraction-at-the-remaining-time-scale), without its initial survival factor. To spell out the uniformity, at any prefix with current signed gap $g$, the raw offset is at most $2\cdot3^{|g|}n^{12}$. By N3330, surviving a further $u$ bits costs at most
$$
                    C(|g|+\sqrt{|g|+\log n})/\sqrt u.
$$
Only bounds through the current prefix are imposed in applying this estimate. With $v$ bits left, weight a surviving pair by $\exp(-a|g|/\sqrt v)$. On halving $v$ for dyadic $v\ge d^2$, if $|g|\le c_1\sqrt v$ for small fixed $c_1$ then survival costs at most $1/2$. Otherwise the bounded martingale increments of the signed gap give a weight ratio at most $\exp(-a(\sqrt2-1)c_1+a^2/2)$ by the exponential moment inequality. Thus the expected surviving weight contracts by a fixed factor below one for small $a>0$.

Start with weight at most one at the largest dyadic remaining time $v\le n-s$. Hence the expected weight at dyadic $v\ge d^2$ is $O((v/n)^{\kappa_0/2})$ for sufficiently small $\kappa_0$. When $v\ge d^2$ the chance of hitting $[-d,d]$ in the remaining time is bounded by a constant times the current weight by the maximal martingale inequality. For a hit between $v$ and $v/2$ bits left, surviving from that hit costs another $O(d/\sqrt v)$ by the restart estimate. Sum the products down to $v\asymp d^2$ and use just the hit bound for the last group. The dates before the first dyadic remaining time cost $O(d/\sqrt n)$ by stopping and restarting. If $d^2$ exceeds that first dyadic time the claim is immediate. This proves (4).

Use (2) for the first half. If the first approach is later, at least one cross pair of the retained forms must approach within $d$ since common forms remain identical. Sum (4) over at most $M^2$ such pairs and add $O(1/M)$ and the offset exceptions. With $M=\lceil(\sqrt n/d)^{\kappa_0/3}\rceil$ this proves (3) for $\kappa=\kappa_0/3$.

Finally, except on probability $2^{-\Omega(\sqrt n)}$, every arm has $|K_t-t/2|\le C_2 n^{3/4}$ through $n$ for large enough fixed $C_2$, by binomial tails and a union bound. All linear terms in the affine formulas are then at least $2^{(\alpha/2)n-O(n^{3/4})}$ since $X\ge2^n$. The offset errors are negligible. At equal dates a gap greater than $d$ gives a ratio greater than $3^d$. Changing one date by at most $d$ costs a factor of at most $2^d$ in either direction. This proves the value assertions.
