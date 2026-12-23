# Exactly how much a leading block reveals about the sign

**Conditional proof for review under [N5249](SignedReversals.md).** Assume the period-one law [W2430 (1)](https://research-crafter.com/p/collatz/docs/W2430), [W2217 §§2–3](https://research-crafter.com/p/collatz/docs/W2217), the [N3169](https://research-crafter.com/p/collatz/map?step=N3169) progression comparison, [N3330](https://research-crafter.com/p/collatz/map?step=N3330) and their inputs. The new step is a correction for wrapping at the ends of the octave. It permits a second-difference bound and hence a second moment limit. Weak convergence of the original spectrum alone would not justify that moment.

We get cancellation at the needed scale for **all subexponential partitions into intervals**, even chosen after seeing the answers. At any fixed positive fraction of the digits we get an exact obstruction. For the latter, one signed test uses just counts in ordinary integer blocks and one known successful site. No frequencies need to be selected or evaluated in the test.

## 1. The sum and the open bound

Let $T(2z)=z,\ T(2z+1)=3z+2$, $\alpha=\log_2 3$, $\mu=1-\alpha/2$. Use $f_s$ for no visit to $\{1,2\}$ by date $s$, $c=f_\infty$. Fix the slope $.6309$ and threshold $65536$ in W2217. Write $V$ for first site, $\nu$ for its limiting law in W2369, and
$$
 g(x)={\bf1}_{V(x)=65536},\qquad p=\nu(c),\qquad q=\nu(\{65536\})>0 .
$$
The two bits $c,g$ are disjoint. A failure implies $p>0$ by [OneOctave §2](OneOctave.md#2-a-test-using-one-successful-reference-site). The first-site calculation always terminates, regardless of Collatz.

On $0\le u<1$ put $a=\lfloor2^{K+u}\rfloor$. For $a=6561z+5651$, read the three bits at $x=65536z+56444,\ 9x+8,\ 81x+80$ at the common date $s+16$. Put $B=6561$ for $010$, $-6561$ for $101$ and zero otherwise, including off the class. By N5249 this equals
$$
 B(u)=6561\,{\bf1}_{a\equiv5651\ (6561)}(f_s(a)-f_s(3a+2)).
$$
Use any dates with $(s-K/\mu)/\sqrt K\to+\infty$, including infinity. This includes $s=5K$ and the actual $s=t+K-2b$ at every used octave $K$ of N5249 with $2b\le K\le J/2,\ t\ge\lfloor J/\mu\rfloor$. For the reference take $l=\lfloor(K-d)/1000\rfloor$ with $d$ the block depth below, and use
$$
 D_g(u)=g(T^l a)-g(T^l(3a+2)).
$$
The short delay keeps the weights bounded on every block. It requires no knowledge of true outcomes.

Split the octave of integers into $2^d$ equal blocks $I$ by their first $d$ bits after the initial one. Give $a$ weight $\log_2(1+1/a)$, the exact length in $u$. Write $m_I$ for the total weight in $I$, and bars for normalized weighted means there. Let $d/K\to\lambda\in[0,1)$. Then
$$
 \begin{aligned}
 K\sum_I m_I \overline B_I^2
       &\longrightarrow C_\lambda p(1-p),\\
 -K\sum_I m_I\overline B_I\,\overline{D_g}_I
       &\longrightarrow C_\lambda p q,\qquad
 C_\lambda=\frac{4\mu}{\pi}\sqrt{\frac{\lambda}{1-\lambda}} .
 \end{aligned}                                                        \tag{1}
$$
Thus the single bounded weight $w_I=-\sqrt K\,\overline{D_g}_I$ gives the following sufficient test. Fix $d=\lfloor K/2\rfloor$ and $s=5K$. Prove along any unbounded sequence that
$$
                  \sum_I m_I w_I \overline B_I=o(K^{-1/2}).            \tag{2}
$$
Even a nonpositive scaled lower limit would suffice. We only prove $O(K^{-1/2})$ here. For $d=o(K)$ the little-oh bound holds for **every** uniformly bounded weight per block. Those tests are insensitive to $p$.

## 2. Two differences with the wrap correction

First take an arbitrary fixed site indicator $f=h\circ V$ with mass $p_f=\nu(h)$. Put $F(u)=f(a)$ and $D_f^0(u)=f(a)-f(3a+2)$, initially on the line near the octave. We may instead multiply $D_f^0$ by the fixed normalized progression in §1. For every fixed $0<\eta<1$ take $w=2^{-\eta K}$ and use the forward mean $S_w$ over length $w$ in log coordinates. We will prove
$$
          K\|S_w D_f^0\|_2^2\longrightarrow C_\eta p_f(1-p_f)             \tag{3}
$$
on $[0,1)$. Both choices give the same smoothed signal up to exponentially small errors and $O(K^{-8})$ in $L^2$.

In proving (3) replace $f$ by the bit at the first site of value at most $2^{K/3}$, default zero. This label is invariant above the cutoff. By W2217 §2 the change costs exponentially little in $L^2$ on every **fixed** translate needed for the final comparisons, since a difference requires $V>2^{K/3}$. This applies to the two arms and the fixed class by bounded density. Work with this replacement throughout the following pointwise comparisons.

Put $H(y)$ equal to the forward mean of $f(\lfloor 2^y\rfloor)$ and $D(y)=H(y)-H(y+\alpha)$. By the proof of [OneOctave §1](OneOctave.md#1-a-formula-on-one-level),
$$
 \begin{split}
 S_w D_f^0(u)&=D(K+u)+O(K^{-8}),\\
 H(y+1)&=H(y)-D(y)/2+O(K^{-8}),\\
 D(y)&=O(K^{-1/2}),\qquad D(y+\alpha)-D(y)=O(K^{-1}).
 \end{split}                                                        \tag{4}
$$
Indeed use $L=(1-\eta)K$ in the short progression and binomial arguments there. Even on $|y-K|\le L/4$ the ordinary averaging intervals have length $\gg2^{3L/4}$. The $O(L)$ steps with the small constants there stay above $2^{K/3}$. Differences against strides one and three give the unrestricted comparison, and strides $6561,19683$ give the restricted one. Iterating the second line backwards $\lfloor L/100\rfloor$ times gives binomial smoothing. Its first and second differences have absolute sums $O(L^{-1/2})$ and $O(L^{-1})$. We only need the resulting derivative bounds for bounded translates of $K$.

Subtract the recursion at $y+\alpha$ from that at $y$ to get $D(y+1)=D(y)+O(K^{-1})$. Write $Ru=\{u+\alpha\}$, $d_u=\lfloor u+\alpha\rfloor$, $B_0(u)=D(K+u)$. Therefore $B_0(Ru)=B_0(u)+O(K^{-1})$. Moving forward $d_u$ ordinary steps from $K+Ru$ gives
$$
 H(K+u)-H(K+Ru)=(1-d_u/2)B_0(u)+O(K^{-1}).
$$
For $Uh=h\circ R$ and $G(u)=H(K+u)+uB_0(u)/2$ we obtain
$$
 \boxed{\quad (1-U)G=\mu B_0+O(K^{-1}),\qquad
                 (1-U)^2G=O(K^{-1}).\quad}                          \tag{5}
$$
Indeed $u-Ru=d_u-\alpha$. This cancels the jump of the coefficient at the wrap. The line averages in (4) precede passage to the circle.

## 3. Computing the limit

Use Fourier coefficients on the unit circle. Put $x_m=\sqrt K\,\langle m\alpha\rangle$ with centered fractional part and $y_m=\log_2|m|/K$ for $m\ne0$. Up to $o(1)$ in $L^2$, $G$ is the circular moving average of the original $F$. The correction is $O(K^{-1/2})$, the site truncation costs exponentially little, and the boundary strip costs $O(\sqrt w)$. By Parseval and Cauchy this changes the unscaled spectral masses in total variation by $o(1)$.

The moving average has squared multiplier $|\sin(\pi m w)/(\pi m w)|^2$. Uniformly below $\eta-\epsilon$ in $y_m$ this tends to one and above $\eta+\epsilon$ to zero. W2430 gives no mass to $y=\eta$, so the limiting nonzero spectrum of $G$ is
$$
 p_f(1-p_f)\,\frac{{\bf1}_{0<y<\eta}\,dy}{\pi\sqrt{y(1-y)}}\,
             \mathcal N\left(0,\frac{\mu^3}{2\pi^2(1-y)}\right)(dx).
$$
By (5),
$$
 K^2\sum_m |1-e^{2\pi i m\alpha}|^4|\widehat G(m)|^2=O(1).
$$
Since $|1-e^{2\pi i m\alpha}|\ge4|x_m|/\sqrt K$, the part of $K\|(1-U)G\|_2^2$ at $|x_m|>A$ costs $O(A^{-2})$. On compact sets the scaled squared multiplier converges uniformly to $4\pi^2 x^2$. Using (5) again and integrating the conditional variance proves (3), with constant
$$
 \frac{4\pi^2}{\mu^2}\int_0^\eta
  \frac{\mu^3}{2\pi^2(1-y)}\frac{dy}{\pi\sqrt{y(1-y)}}
   =\frac{4\mu}{\pi}\sqrt{\frac{\eta}{1-\eta}} .
$$

## 4. Blocks, polarization and real deadlines

Let $P$ take means on the integer blocks, now viewed as intervals of lengths $\asymp h=2^{-d}$ in $u$. For any bounded $B'$ as above and circular moving means we have
$$
 \|P B'\|_2\le\|S_{w_+} B'\|_2+O(w_+/h),\qquad
 \|S_{w_-} B'\|_2\le\|P B'\|_2+O(h/w_-).
$$
In the first bound shift each block by up to $w_+$, paying just the endpoints, then use contraction of $P$. In the second, $B'-PB'$ integrates to zero on whole blocks. For $0<\lambda<1$ use $w_\pm=2^{-(\lambda\pm\epsilon)K}$ with $0<\epsilon<\min(\lambda,1-\lambda)$. Both errors are exponentially small. Apply (3), which also holds for circular means by the end strip estimate, and let $\epsilon\downarrow0$. At $\lambda=0$ use just the upper bound. This proves (3) with $S_w$ replaced by $P$ and $\eta$ by $\lambda$. The same upper bound applied to the difference between the normalized class and the unrestricted version shows that their block responses differ by $o(K^{-1/2})$ in $L^2$.

Use this for $c,g,c+g$, initially unrestricted. The last is a site indicator because the two bits are disjoint. Subtraction gives the cross term, since $(p+q)(1-p-q)-p(1-p)-q(1-q)=-2pq$. Reinstate the progression for $c$ by Cauchy. This proves (1) at infinity before delaying the reference.

For every such block the two genuine arms have coincided by $l=\lfloor(K-d)/1000\rfloor$ steps except on a fraction $O_\lambda(K^{-1/2})$, by N3330 on the low bits. In detail the block contains whole low-bit periods, the harmonic weights are comparable to uniform, and the affine pair $a,3a+2$ has initial tags zero and one. The normalized fixed class costs a constant at most. This proves $\|PB\|_\infty=O_\lambda(K^{-1/2})$ uniformly for the true dates, since the target pair is closed. The same alignment gives $\|P D_g\|_\infty=O_\lambda(K^{-1/2})$ directly for the delayed reference. Its difference from the undelayed version costs exponentially little in $L^2$. Indeed either arm must have visited a site before date $l$ to change the reference. All such sites have levels between $K-l$ and $K+l+3$. By W2217 the number at level $j$ is $O(2^{(1-\gamma)j})$, $\gamma=1-H_2(.6309)>.04$. Each has at most $2^i$ ancestors at date $i<l$, so the union costs $O((l+1)^2 2^{l+(1-\gamma)(K+l+3)-K})$ in probability. Both starting arms are injective in $a$. This completes the reference change in (1).

By [OneOctave §5](OneOctave.md#5-one-prescribed-late-date-with-uniformly-bounded-weights) using W2217 (3), the finite $B$ differs from its permanent version by $o(K^{-1/2})$ in $L^1$. The block sup bound on both versions upgrades the block difference to $o(K^{-1/2})$ in $L^2$ by multiplying the two bounds. This proves (1) at the prescribed dates. All estimates are uniform once the standardized date margin tends to infinity.

## 5. Adaptive intervals

Let $M_K\ge1$ with $\log_2 M_K=o(K)$. For any weight $|w|\le1$ constant on at most $M_K$ intervals, choose $d=\lceil\log_2 M_K+3\log_2 K\rceil$. Ignore blocks meeting an internal boundary, of total mass $O(M_K2^{-d})=O(K^{-3})$. On the others use Cauchy and the first line of (1) with $\lambda=0$. Thus
$$
                \sqrt K\sup_w\left|\int_0^1 w B\,du\right|\to0 .
$$
For every fixed $\lambda>0$ below one, (1) gives a witness to the opposite conclusion under a failure, already with $2^{\lfloor\lambda K\rfloor}$ blocks and a bounded reference weight. Scaling by a fixed constant makes it admissible. This separation concerns cancellation on a single octave. It does not justify summing unspecified little-oh errors across the growing number of octaves in N5249.

The [finite check](check_prefix_cancellation.py) exercises the actual triples, block weights, cross term, clock and wrap algebra. It does not test the limiting law.
