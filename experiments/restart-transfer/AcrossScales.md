# How small could the number of genuine disagreements be across scales?

**Written proof for independent review, following [N4735](LandingPairs.md).** Use the shortcut $T$. Call a positive integer a unit here if it is prime to three. Let $c(x)$ be one if $x$ never reaches one and zero otherwise. This label satisfies $c(Tx)=c(x)$, including at one. For a unit $v$ let $v^+$ be the next unit, and put $b(v)=|c(v^+)-c(v)|$. Write $B(H)$ for the sum over pairs contained in one fixed band $[aH,bH]$, $1/2<a<b\le1$.

## Result

If **one** positive integer fails, then, discarding any fixed initial segment so all logs are positive,
$$
 \sum_{3\nmid v} b(v)\,
          \frac{\sqrt{\log\log\log v}}{v\sqrt{\log v}}=\infty. \tag{1}
$$
In particular, for any fixed $\epsilon>0$, an estimate
$$
 B(H)=O\left(\frac{H}{\sqrt{\log H}\,(\log\log H)^{1+\epsilon}}\right)
 \quad\text{for all large integer }H \tag{2}
$$
would prove Collatz. The same holds if counting either orientation alone. This trades the sparse scales of N4735 for a much less demanding exponent. No estimate (2) is established here.

For the implication, cover $[X,2X]$ by a fixed number of overlapping bands of this form, taking interiors with a positive margin on the rescaled interval $[1,2]$ and rounding the heights. Each pair starting in the shell is covered for large $X$. The two orientations differ in count by at most one on each band. With $X=2^j$, (2) bounds the shell contribution by
$$
             O\left(\frac{\sqrt{\log\log j}}{j(\log j)^{1+\epsilon}}\right),
$$
which is summable.

### Inputs and baseline

* [Mazur's predecessor-density theorem as cited in N3190](https://research-crafter.com/p/collatz/map?step=N3190) and [the placement argument](Pruned.md) imply that a single failure gives $\gg X$ units of **each** color in $[X,2X]$ for all large $X$. Use one as the successful target. For the other, strip powers of two from a failure and, if needed, take an odd step and strip powers of two again to obtain a failed odd unit. This is the only density input.
* We use the adjacent case of [N3330, equation (1)](https://research-crafter.com/p/collatz/map?step=N3330) as a separate input. Among the $2^r$ residues of $z$, all but $O(2^r/\sqrt r)$ force a meeting of $z,z+1$ by date $r$, with equal odd counts. Such a meeting guarantees equal labels for **every** positive representative. The uniformity follows from lifting the two affine formulas with identical slopes. Only a power saving in $r$ is needed in the proof below.

Applied directly at $r=\lfloor\log_2 H\rfloor$, the second input gives $B(H)=O(H/\sqrt{\log H})$, splitting each gap of two at its middle integer. The factor involving $\log\log H$ in (2) is additional. The proof of (1) uses the meeting estimate to control a rounding error. It does not assume independence between the two trajectories or between a parity count and a nearby change of label.

## Moving the scale

For $x\ge1$ let $U(x)$ be the largest unit at most $x$, and $F(x)=c(U(x))$. Set
$$
     X_s=(4/3)^s,\qquad f_s(\theta)=F(X_s 2^\theta)
                \quad (0\le\theta<1),\qquad
     J(V)=\frac1V\sum_{\substack{V/4\le v\le10V\\3\nmid v}} b(v).
$$
Integration in $\theta$ and in $u=2^\theta$ on $[1,2]$ differ by bounded density factors.

Two comparisons cost $O(J(V))$ for large $V$. For the first, integrate $|F(3Vu)-F(Vu)|$ over $u$. Take an odd unit $z$ within six of $Vu$. Then $3z+1$ is a unit with the same label, so only switches within a bounded distance of $Vu$ or $3Vu$ can contribute. Each is charged on a set of length $O(1/V)$. For the second, let $\rho$ be rotation by $\alpha=\log_2 3$ modulo one. The same argument gives
$$
          \|f_s\circ\rho-f_s\|_1\ll J(X_s). \tag{3}
$$
Indeed $2^{\rho\theta}=3u/2^j$ for $j=1$ or $2$. Choose a nearby $z\equiv1\bmod 12$ and use the unit $(3z+1)/2^j$.

Choose integers $s_i$ independently and uniformly from
$$
 [A_i,1.01 A_i],\qquad A_i=(11/10)^i,
$$
starting at a large index. Fix successive choices $n=s_i$, $m=s_{i-1}$, and put $d=n-m$, $t=2d$. Then $t\asymp n$, $t\le0.22 n$, $X_n/2^t\ge 2^{0.19n}$. We will show
$$
 \|f_n-f_m\|_1\ll n^{-1/4}+(i+1)^{-6}
        +\sum_{|j|\le W_i}J(3^j X_m),
 \qquad W_i=\lceil 2\sqrt{A_i\log(i+1)}\rceil . \tag{4}
$$
Here and in probability estimates $\log$ denotes the natural logarithm unless a base is indicated.

### A block of shortcut steps

Let $y=X_n u$ with $u$ uniform in $[1,2]$, and $z=U(y)$. With $p_l$ the input bit at date $l$ from $z$, $K=\sum_{l<t}p_l$, we have
$$
  T^t z=\lambda z+E,\qquad
  \lambda=3^K2^{-t},\qquad
  E=\tfrac12\sum_{l=0}^{t-1}p_l \prod_{l<h<t}\frac{3^{p_h}}{2}.
$$
Each word determines exactly one residue of $z$ modulo $2^t$ because the slope in the remaining high digits is odd. Each unit $z$ accounts for length at most two in $y$, so probabilities of word events are at most a constant times their probabilities under fair independent bits. The binomial tail bound gives
$$
 \Pr(|K-d|>W_i)\ll\exp(-2W_i^2/t)\ll(i+1)^{-6}.
$$
Also $\mathbb E\sqrt{E}+\mathbb E\sqrt{\lambda}=O(1)$ by subadditivity of the square root and a geometric series with ratio $(1+\sqrt3)/(2\sqrt2)<1$.

### Rounding after the block

Write $y=2^t h+s+\theta'$ with integer $0\le s<2^t$, $0\le\theta'<1$. Fix $s,\theta'$ and $h\bmod3$. Then $z=2^t h+s-e$ with fixed $e\in\{0,1\}$, so the bits and $\lambda,E$ are fixed. Both $T^t z$ and $U(\lambda y)$ are $3^K h$ plus fixed integer offsets. In particular the two progressions have common **odd** stride $3^{K+1}$ as $h$ increases by three. Their distance is an integer $D\le E+2\lambda+2$.

The conditional distribution of $h$ is uniform over a progression with $\gg2^{0.19n}$ terms. Each residue modulo $2^r$, $r=\lfloor n/10\rfloor$, of either endpoint or any fixed translate has probability $O(2^{-r})$. Splitting the distance $D$ into adjacent comparisons, the second input bounds the conditional probability of opposite labels by
$$
 \min(1,CD/\sqrt n)\ll n^{-1/4}\sqrt{E+2\lambda+2}.
$$
Averaging gives $O(n^{-1/4})$. This comparison is made before any restriction on $K$. It justifies replacing $c(T^t z)=F(y)$ by $F(\lambda y)$ in the integral.

### Returning to the earlier profile

The scale ratio is chosen so that
$$
              \lambda y=3^{K-d} X_m u .
$$
Outside the binomial tail, telescope from this point to $X_m u$ one factor of three at a time. Bound by the sum over **all** $|j|\le W_i$ of $|F(3^{j+1}X_m u)-F(3^j X_m u)|$. This removes the dependence of $K$ on $u$. The first local comparison proves (4).

## Charging all comparisons to the same switches

Suppose the series in (1) converges. For a fixed unit $v$ to appear in (4) we must have $v\asymp 3^j X_m$, so $\log v\asymp A_i$ since $W_i=o(A_i)$. There are boundedly many such $i$. For each $j$ there are boundedly many possible integers $m$, since successive $X_m$ have ratio $4/3$. Dividing by the $\gg A_i$ choices of $m$, the expected coefficient charged to $b(v)$ across all the sums is
$$
 \ll \frac{1+W_i}{v A_i}
 \ll \frac{\sqrt{\log\log\log v}}{v\sqrt{\log v}}.
$$
The $j=0$ term covers (3) at $m$ too. The other errors in (4) are summable. Thus some chain has both $\sum_i\|f_{s_i}-f_{s_{i-1}}\|_1$ and $\sum_i\|f_{s_i}\circ\rho-f_{s_i}\|_1$ finite.

These binary profiles converge in $L^1$ to a binary function, since a subsequence converges almost everywhere. Rotation preserves length, so the limit is invariant under $\rho$. It is constant almost everywhere by irrationality of $\log_2 3$ (every nonconstant Fourier coefficient must vanish). Yet each label has measure bounded below along the chain by the first input, since each interior unit represents at least one unit of ordinary length. This contradiction proves (1).

**Scope.** This argument concerns permanent status, with two cited inputs. Large differences of finite stopping times can occur [unconditionally](FiniteNeighbors.md). The proof gives no upper bound on permanent disagreements along just the convergent scales.

## A further restriction to one sustained lead

The switches needed in (2) can be restricted quite sharply using the **full** affine-state estimate of [N3330](https://research-crafter.com/p/collatz/map?step=N3330). This section uses that additional input explicitly. Put $n=\lfloor\log_2 H\rfloor$, $m=\lceil(\log n)^{10}\rceil$. For a listed pair $x<y$ let $K_t(x),K_t(y)$ be their counts of odd inputs through $t$ steps and let $G_t=K_t(y)-K_t(x)$.

It suffices in (2) to count only switches for which at **every** integer $m\le t\le n-m$,
$$
  \frac{\sqrt{\min(t,n-t)}}{(\log n)^3}< |G_t|\le4\sqrt{t\log n}. \tag{5}
$$
Either orientation of the **labels** still suffices, allowing both signs of $G_t$. In fact, the total number of switches excluded by (5) is
$$
               O\left(\frac{H}{\sqrt n(\log n)^2}\right). \tag{6}
$$
One can replace $\epsilon$ in (2) by $\min(\epsilon,1)$ to absorb (6). Since $G_t$ changes by at most one per step, its sign cannot change on this interval. The same trajectory is larger throughout, by a factor at least $3^{(\log n)^2}/2$ for large $n$. Indeed each trajectory from $w$ has value $w3^{K_t(w)}2^{-t}$ times a factor between one and $\exp(2^t/(3w))$, using $T^i w\ge w/2^i$. Thus the two values are far apart at each common date, even though the inputs differ by at most two.

### Proof of the exclusion bound

Fix $e=y-x$ equal to one or two. Work over all $2^n$ residues of $x$ with $y=x+e$. Each residue has bounded multiplicity in the band. The parity word of each trajectory separately consists of fair independent bits. In the joint filtration, the pair of next bits has fair marginals because both slopes in the remaining high digits are odd.

Write $\tau$ for the first date with both equal values and equal odd counts. This is determined up to date $t$ by the prefix of $t$ bits of $x$. A switch requires $\tau>n$. The full input says that, starting in
$$
       3^{(-a)_+}Y=3^{a_+}X+c,
$$
the chance of no such aligned meeting in $r$ fresh bits is at most $C(|a|+\sqrt{\log(2+|c|)})/\sqrt r$, with alignment measured from the initial gap $a$. In particular $\Pr(\tau>s)\ll 1/\sqrt s$ for our original pair. At any prefix stopping time $t$ we may restart with $a=G_t$, $X=T^t x$, $Y=T^t y$. Indeed for a fixed prefix the unexposed high digits make $X$ uniform modulo $2^{n-t}$ by its odd slope, and the offset $c$ is fixed.

Here is the offset control needed at such a restart. Write $E_t(w)=T^t w-3^{K_t(w)}2^{-t}w$. With probability $1-O(n^{-4})$, both $E_t(w)$ and $3^{K_t(w)}2^{-t}$ are at most $n^{10}$ simultaneously at all $0\le t\le n$, by the square-root moment estimate above, Markov's inequality and a union bound. When these bounds hold at the restart, cancellation of the linear terms gives
$$
  |c|\le 4\cdot 3^{|G_t|} n^{10}.
$$
In fact the main term remaining after the cancellation is $e\cdot 3^{(-G_t)_+}3^{K_t(y)}2^{-t}$. We check these bounds only up to the restart when applying the conditional estimate.

The upper inequality in (5) fails with probability $O(n^{-7})$ by the bounded-increment martingale inequality for $G_t$ and a union bound. For the lower inequality, partition the dates in the first half into dyadic groups $s\le t<2s$, and in the second half into groups $s\le n-t<2s$, truncating each to the stated date range. In either half $s\ge m/2$. Stop at the first violation in the group. At that time
$$
  |G_t|+\sqrt{\log(2+|c|)}\ll\sqrt s/(\log n)^3
$$
under the offset bounds. This follows from $|G_t|\le\sqrt{2s}/(\log n)^3$ and $s\ge m/2$.

* In the first half, a contributing prefix must survive to $s$, costing $O(1/\sqrt s)$. After stopping there are at least $n/2$ fresh bits, giving conditional cost $O(\sqrt{s/n}/(\log n)^3)$.
* In the second half it must survive to $\lfloor n/2\rfloor$, costing $O(1/\sqrt n)$. There are at least $s$ fresh bits, giving conditional cost $O(1/(\log n)^3)$.

The stopped prefixes in each group are disjoint. Summing their products over $O(\log n)$ groups and adding the exceptional probabilities proves (6). The estimate concerns unmerged residue classes, so it remains valid when restricted to genuinely opposite labels. Whether the switches still allowed by (5) satisfy (2) remains open.

## Connection to sibling comparisons

There is also an exact transfer of the permanent-label question between the two lists. Its only dynamical input is $c(Tx)=c(x)$. For either
$$
     w(v)=\frac1{v\sqrt{\log v}}\quad\text{or}\quad
     w(v)=\frac{\sqrt{\log\log\log v}}{v\sqrt{\log v}}
$$
and with any positive extension to small integers, the following three series converge or diverge together.
$$
 \begin{aligned}
 &\sum_{n\ge1} w(2n)|c(2n+1)-c(2n)|,\\
 &\sum_{3\nmid v}w(v)b(v),\\
 &\sum_{v\equiv2\bmod3}w(v)|c(v+2)-c(v)|.
 \end{aligned} \tag{7}
$$

**Only gaps of two.** Every gap of one between units starts at $v\equiv1\bmod3$. Doubling gives the gap $2v,2v+2$ in the third series with identical labels. Since weights at comparable heights are comparable, this identifies convergence of the last two series. In particular (2) needs only the gap-two count when imposed at **all** heights, even with the restriction (5) on these gap-two pairs by (6). On the sparse N4735 scales, using only gap-two counts by this argument requires testing **both** $H$ and $2H$.

**From units to all neighbors.** Write $d(x)=|c(x)-c(x+1)|$. If $3\mid x$, then
$$
 d(x)\le b(x+1)+|c(x)-c(x+2)|.
$$
For even $x$ the last term is $d(x/2)$, again starting at a multiple of three. For odd $x$ it is bounded by $b(z)+b(z+2)$ with $z=(3x+1)/2\equiv2\bmod3$, since the two images are $z,z+3$. Iterating accounts for all $d(x)$ at multiples of three with finite weighted sum whenever the second series converges. Indeed each charge at $x$ can reappear at $2^j x$, and $\sum_{j\ge0}w(2^j x)\ll w(x)$ for both weights. The odd-image maps have bounded multiplicity and comparable heights. For $x\equiv2\bmod3$ use $d(x)\le b(x)+d(x+1)$, and for $x\equiv1\bmod3$ use $d(x)=b(x)$. This covers all neighbors and hence the first series.

**From siblings back to units.** Conversely, $d(2n+1)\le d(2n)+d(n)$. Repeatedly halving the lower argument of an odd edge via $2n+1\mapsto n$ charges each even edge at most twice per generation, at heights comparable to $2^j$ times its own. The same geometric summation proves convergence for all $d(x)$ from convergence for the siblings. Splitting unit gaps of two finishes (7).

**Optional stronger input.** On the permanent-label branch of [Solver 4's conditional N4463, §1 (1)](https://research-crafter.com/p/collatz/map?step=N4463), subject to its comparison hypotheses and admissible windows, a failure forces divergence in (7) even with the **first** weight. Indeed the failed integer contributes a fixed positive term on the left of the second comparison there. Its score $Q$ is at most $S$, which is bounded up to a constant by the tail of the sibling series from level $\lceil b^{3/4}\rceil$, as the taper is at most one. The tail cannot tend to zero. Here $b$ denotes that draft's window parameter. This is a conditional shortcut to a stronger series criterion, relevant also to the sibling mass in [W2014](https://research-crafter.com/p/collatz/docs/W2014). The proof of (1) above uses neither the signed comparison nor that window machinery. The elementary transfer does not transfer signed cancellation on individual tiles or common finite deadlines.
