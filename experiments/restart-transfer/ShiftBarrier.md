# A uniform obstruction to increasing the shared shifts

**Written proof for independent review, following [N5011](EndpointBoxes.md).** This uses [N3169](https://research-crafter.com/p/collatz/map?step=N3169) and the lattice lemma in [BoxBarrier](BoxBarrier.md). The weaker bound obtained by replacing $3r$ by $2r$ needs no lattice theorem. No density input, failure hypothesis or averaging over the center is needed.

Use the permanent label $c$ and let $s$ be a real shift uniform in $[-2^w,2^w)$ for an integer $w\to\infty$. Suppose $r,G$ are positive integers with $r\asymp\sqrt w$, $G=O(\sqrt w)$. Take any integer $X$ large enough that all the starts below are positive throughout this interval. Call the shift good when, simultaneously for all integers $0\le i\le r$ and $|e|,|b|\le2^r$,
$$
  c(\lfloor3^i(X+s+e)\rfloor+b)=0,\qquad
  c(\lfloor3^{G+i}(X+s+e)\rfloor+b)=1.
$$
Let $\Phi$ be the standard normal distribution function and $\mu=1-\tfrac12\log_2 3$. Uniformly in $X$,
$$
   \boxed{\displaystyle
      \Pr(s\text{ good})\le
       \Phi\!\left(\sqrt\mu\,\frac{(G-3r)_+}{\sqrt w}\right)+o(1).}  \tag{1}
$$
In particular if the proportion is at least $1-\varepsilon$ for a fixed $0<\varepsilon<1/2$, then necessarily
$$
              G\ge3r+\Phi^{-1}(1-\varepsilon)\sqrt{w/\mu}
                                      -o(\sqrt w).
$$
At any fixed ratios the bad fraction stays bounded away from zero. N5011 chooses its shift width **after** the allowed bad fraction, so the two results are compatible. A [meeting-time refinement](ShiftClock.md) sharpens the estimate.

## Prescribing the two parity words

When $G\le r$ the requirements overlap. Otherwise fix $0<\delta<1$ and use
$$
    t=\min(G-r,\lfloor(2-\delta)r\rfloor),\qquad g=G-r-t.
$$
Condition on the fractional part $v$ of $s$ and on $x=X+\lfloor s\rfloor$ modulo $2^t$. The integer $x$ is then uniform on that residue in the interval $I=[X-2^w,X+2^w)$. The lower family at $i=r$ permits
$$
 U=3^r x+\lfloor3^r v\rfloor+3^r e+b,
$$
and the upper family at $i=0$ has the same formula with exponent $G$ in place of $r$. By [the lattice lemma](BoxBarrier.md#prescribing-the-low-bits) we may choose $U\equiv-1\pmod{2^t}$ and an upper start $V\equiv0\pmod{2^t}$ independently with these data. For $t\le r$ varying $b$ alone suffices. This also proves the version with $2r$ in (1) throughout by taking $t=\min(G-r,r)$.

After $t$ odd steps on $U$ and $t$ even steps on $V$ the two outputs are uniform on progressions of strides $3^{r+t}$ and $3^G$ respectively, in the intervals
$$
           J=3^{r+t}2^{-t}I,\qquad 3^g J,
$$
up to translations $2^{O(\sqrt w)}$ of the endpoints. Both log lengths are $w+O(\sqrt w)$. Thus the conditional mean of $c(V)-c(U)$ equals
$$
                   M(3^g J)-M(J)+o(1),                              \tag{2}
$$
where $M(D)$ is the ordinary mean of $c$ over integers in a real interval $D$. Indeed the translations cost exponentially little. The stride exponents are $O(\sqrt w)$ and the [single-progression comparison](TriplingBalance.md#a-uniform-single-progression-estimate) from N3169 applies uniformly. Here use its ordinary counting argument with the log of the interval **length**, before partial summation. It uses only the length, since $c$ is invariant everywhere and no lower bound on the location is needed other than positivity. All interval endpoints used in the argument can be taken half open.

## Smoothing up to the contraction time of the interval length

For any positive interval $D$ with large log length $l=\log_2|D|$ the one-step relation is
$$
        M(D)=\tfrac12 M(D/2)+\tfrac12 M(3D/2)+O(l^{-4}).
$$
Split into even and odd inputs and use the same progression comparison on the odd image, which has spacing three and a bounded translation. Fix $0<\eta<1$ and set $n=\lfloor(1-\eta)w/\mu\rfloor$. Iterate at $J$ and $3^gJ$ with a common fair binomial walk $B_i$ started at zero. Up to time $n$ the log lengths are
$$
       w-\mu i+(\log_2 3)(B_i-i/2)+O(\sqrt w).
$$
Except for exponentially small probability they all exceed $\eta w/2$, by a union bound over the binomial tails. Stop any branch leaving this range. The accumulated mean error is $O_\eta(w^{-3})$ plus the exceptional mass. Equivalently, defining $f(k)=M(3^k2^{-n}J)$ with any value in $[0,1]$ for empty intervals, (2) becomes
$$
              \mathbb E[f(B_n+g)-f(B_n)]+o(1).
$$

Since $0\le f\le1$ this is at most the total variation distance between the two binomial laws. By unimodality and symmetry the distance equals the largest probability of an interval of $g$ consecutive integers under $B_n$. The normal approximation therefore gives $2\Phi(g/\sqrt n)-1+o(1)$ uniformly for $g=O(\sqrt n)$, including zero. Every good shift has $c(V)-c(U)=1$ and every other shift contributes at least $-1$. Thus the good proportion is at most $\Phi(g/\sqrt n)+o(1)$, first conditionally and then unconditionally. Since $g\le(G-3r)_++\delta r+1$, let $w\to\infty$ first and then $\delta,\eta\to0$. The bounded ratios and uniform continuity of $\Phi$ prove (1).
