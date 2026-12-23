# A stronger tail for full minimum records

**Written proof for independent review.** We combine [ParityExtension](ParityExtension.md) with [N5580](MinimumRecords.md). The gain is at the critical entropy itself. We can retain the minimum, the first date it occurs and the number of odd steps taken to get there, including for a path that never reaches 1. The proof uses no hypothesis about inverse densities or a distribution of terminal labels.

## 1. Full records

Use the notation of [MinimumRecords §1](MinimumRecords.md). In $I_b=[2^b,2^{b+1})\cap\mathbb Z$ take the starts $v$ with $K_i(v)>.6309i$ for $1\le i\le b$, and put any weight in $[0,1/v]$ at each. For a deadline $N$ common within this octave let $W_{b,N}(x,d,k)$ be the weight with minimum $x$ through $N$, first attained at $d$ after $k$ odd departures. Infinity is allowed. Put $p=H_2(1/\log_2 3)$ and
$$
 V_b=\sup_{N\ge C(1+b)\log_2(2+b)}
      (1+b)^{3/2}\sum_{x,d,k} W_{b,N}(x,d,k)^p .
$$
Take full weights in the supremum by monotonicity. For an absolute $C$, every $M>0$ and $\epsilon>0$, on every large dyadic block $B\le b<2B$,
$$
 \boxed{\displaystyle V_b\ll 1\ \text{everywhere},\qquad
          V_b\ll_{M,\epsilon} B^{-M}
          \ \text{outside }O_{M,\epsilon}(B^\epsilon)\text{ indices}.}             \tag{1}
$$
Thus for **all** choices of these deadlines, for $0<\epsilon<1$,
$$
 \begin{aligned}
   \sum_{b\ge B}\sum_{x,d,k} W_{b,N_b}(x,d,k)^p
           &\ll_\epsilon (1+B)^{-3/2+\epsilon},\\
   \sum_b(1+b)^a\sum_{x,d,k} W_{b,N_b}(x,d,k)^p
           &<\infty \qquad(0\le a<3/2).
 \end{aligned}                                                                     \tag{2}
$$
Indeed on one dyadic block we can take $M=2$ in (1), use the uniform bound on the exceptions and sum geometrically over larger blocks. In the second line choose $\epsilon<3/2-a$. The previous uniform estimate gave the first line with exponent $-1/2$.

The same tail bound applies when keeping all $x\ge 2^B$ for integral $B$, since $x\le v$. For example if $W(x)$ is the sum of the weights at a given true minimum, we have
$$
                     \sum_x (1+\log_2 x)^a W(x)^p<\infty
                              \qquad(0\le a<3/2).
$$
Use subadditivity of the power when merging and $\log_2 x<b+1$. These results allow every missed component. No finite horizon is claimed to find the true minimum of a particular start.

## 2. The stronger bound outside the exceptional lengths

Write $C_*$ for the absolute horizon constant in [MinimumRecords (1)](MinimumRecords.md), which gives the everywhere bound. We use **just the first cut** of its §§3–4 again. With its constants $C_0,d_0,H=4d_0$ fixed, take $C=C_*+H+1$. This leaves time for the same uniform bound starting at any point of octave $a\le b$ reached within $H(1+b)$ steps.

Here are the precise costs we need. Write $D_i=i-(\log_2 3)K_i$. Stop at the first $j\le 3d_0(1+b)$ with
$$
                   D_j> R+C_0\log_2(1+j) .                          \tag{3}
$$
For $R\ge2$ integral, $b>C_4(1+R)$, the contribution to $V_b$ from starts with such a $j$ is
$$
                    O(2^{-cR}+2^{-c b})                             \tag{4}
$$
for some absolute $c>0$. We recall the argument to specify the uniformity as $R$ grows.

* The overshoot at $j$ is at most one. From the affine correction in MinimumRecords §4 the point $z=T^jv$ is strictly smaller than all earlier points. Make the second cut there, at the last minimum $l$ of $K_i(z)-qi$ through $d_0(1+b)$ for the fixed $q$ of that proof. Put $w=T^l z$, $m=D_j(v)$ and $m'=D_l(z)\ge(1-q\log_2 3)l$.
* For $w\le2C_q$ there are $O((1+b)^2)$ possible records, since the true minimum of each of these finitely many $w$ is attained at a finite date. The total unpowered weight is $O(2^{-(1-h)b})$, $h=H_2(.6309)<1$. This gives the second term in (4) by concavity, decreasing $c$ to cover polynomial factors.
* Otherwise $w$ is strictly smaller than every proper earlier point of the recut and satisfies the required strict count test in its own octave $a\le b$. Within fixed $(j,K_j(v),l,K_l(z),a)$ the record at $w$ through $N-j-l$ restores the original record by adding the elapsed dates and odd counts. The normalized cost is at most
$$
       C'(1+j)^{ph}(1+m+m')^{3/2}2^{-p(1-h)(m+m')}.
$$
Indeed MinimumRecords §4 bounds the total of the original weights over a fixed $w$ by $C'(1+j)^h2^{-(1-h)(m+m')}/w$. Group all those $w$ with one record before raising to power $p$. Use the uniform record theorem there with the common remaining deadline. The normalization ratio is $O((1+m+m')^{3/2})$ since $a=b-m-m'+O(1)$.
* Absorb the polynomial by half the exponential. Sum over $l$ and at most $1+l$ odd counts by the linear lower on $m'$. At each $j$ there are boundedly many possible counts $K_j(v)$ and, given the parameters, boundedly many $a$. Sum over $j$ using $p(1-h)C_0/2>ph+4$. This gives the first term of (4), using subadditivity between groups.

Now choose $R=\lceil C_M\log_2 B\rceil$ with $c C_M>M+1$. The lower requirement on $b$ holds for large $B$. This already deals with every path breaching (3), including ones that breach long before $b$. For all the others, at $n=b+\lceil A\log_2 B\rceil$,
$$
                       D_n\le F\log_2 B
$$
with $F=C_M+2C_0+3$ for all sufficiently large $B$. This holds for each fixed $A$, since $n\le3d_0(1+b)$ and $1+n\le B^2$ eventually. Choose $A$ in [ParityExtension (1)](ParityExtension.md) large enough to give a count $O(2^{pb} B^{-M-2})$ outside $O(B^\epsilon)$ lengths. Use a smaller error exponent there if necessary. Count each such individual at cost at most $2^{-pb}$ by subadditivity and multiply by $(1+b)^{3/2}$. This proves (1). We used no second barrier on the nonbreaching group. The uniform bound from N5580, used on the exceptional group and after the cut, includes the earlier-minimum argument in that proof.

## 3. Delaying admission by a prescribed number of steps

There is a simpler application that avoids the record theorem entirely. Let $b=\lfloor\log_2 x\rfloor\ge1$, $m=\lfloor\log_2 b\rfloor$ and choose
$$
                           f(b)=b+64m.
$$
Use **all** integers $x>1$, with no initial parity restriction. Then
$$
 \boxed{\displaystyle
      \sum_{\substack{x>1\\T^i x\ge x,\ 0\le i\le f(b)}}
          \frac{(1+\log_2 x)^a}{x^p}<\infty
                     \qquad(0\le a<3/2).}                            \tag{5}
$$
In $B\le b<2B$, $B=2^m$, use the height part of ParityExtension (1) with $A=64$, $F=0$ and a sufficiently small $\epsilon>0$. This gives at most $O(2^{p b}B^{-64(\delta-\epsilon)})$ starts per good octave, with $\delta=1-p$. The block contribution from good octaves is $O(B^{1+a-64(\delta-\epsilon)})$, which is summable over dyadic $B$ since $64\delta>3$. On any exceptional octave each such start has $D_i\le b\log_2(1+1/(3x))\le1$ through $b$ by the actual height product. The barrier count of [TranslatedBarrier §1](TranslatedBarrier.md) gives $O(2^{p b} b^{-3/2})$. The exceptional contribution is $O(B^{a-3/2+\epsilon})$. Choose $\epsilon$ small enough for both estimates. This proves (5) including all exceptional starts.

For either the height or the meeting test of [FirstLoss](FirstLoss.md) use shortcut dates $j$ directly. Admit $x$ from $j=f(b)$ onward if it still passes the test through $j$. Retain the full $1/x$ until the first violation. These finite rows again give exactly the limits in FirstLoss (3), by (5) and eventual eligibility of each fixed $x$. They obey its recurrence and relative-loss criterion. If $A_j$ is the row weight, one may discard from the relative-loss series every departure with
$$
                  x^{1-p}(1+\log_2 x)^a\ge 1/A_j,\qquad a<3/2 .
$$
Each such discarded ratio $(1/x)/A_j$ is bounded by the summand of (5) and each start departs at most once. Use relative loss one on an empty row. The **sum of all discarded ratios is finite**. No assumption on convergence was used.

For the original, undelayed rows a different argument in [LossThreshold](LossThreshold.md) keeps the divergence test even at $a=3/2$ with a suitable constant. That argument does not assert summability of the discarded ratios. The main unresolved issue in both cases is to make the retained ratios sum to infinity.
