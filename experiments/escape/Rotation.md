# A ternary digit subtotal must rise and fall in every sufficiently late block if any start escapes

**Written argument for independent review.** This is an escape criterion for the inverse maxima of [N2782](https://research-crafter.com/p/collatz/map?step=N2782) and the cross-date comparison of [N2795](https://research-crafter.com/p/collatz/map?step=N2795). Each row has its own limiting mass. Both vanish if there are no escapes. The argument works for each separately. It needs no estimate of the density of predecessors, no statistical independence of actual parities and no bound on cycles.

[N2617](https://research-crafter.com/p/collatz/map?step=N2617) reads a ternary digit after a prescribed time on expanding boxes of starts, with additional passage inputs. [N2621](https://research-crafter.com/p/collatz/map?step=N2621) uses a fixed finite list. Here a row is indexed by destinations and retains the maximum weight at each one. The total weight $Q_n$ of each row has finite total variation in time. Restricting to one leading digit forces **both signs of change in every long enough block** if there is even one escape. A second sum uses an integer numerator and its changes recover the total surviving mass.

## 1. Two observations

Use the shortcut $T(x)=x/2$ on even inputs and $(3x+1)/2$ on odd inputs. Let $K_n(x)$ count odd inputs strictly before date $n$, and put

$$
 f_n(y)=\max_{T^n x=y}3^{K_n(x)}/2^n,
 \qquad V_n(y)=f_n(y)/y,\qquad \theta=\log_3 2.
$$

All integers here are positive. Always take $y\le 3^n$. Use either all these destinations or only those satisfying $f_n(y)>f_s(y)$ for every $0\le s\le 2n$ with $s\ne n$. Keep the same convention throughout. Write $Q_n=\sum V_n(y)$ and

$$
 A_n=\sum_{\operatorname{lead}_3 y=1}V_n(y),\qquad
 B_n=\sum_y \frac{f_n(y)}{3^{\lfloor\log_3 y\rfloor}}.
$$

The first digit is read from the integer itself. The second observation has a simple arithmetic form. If $c_n(y)$ is the maximum number of odd inputs in any $n$-step prehistory, then

$$
 6^n B_n=\sum_y 3^{n+c_n(y)-\lfloor\log_3 y\rfloor}\in\mathbb N.
$$

There is no division by the individual destinations in this numerator.

**Result.** In the presence of any escape there are $\eta>0$ and a finite integer $L$ such that, in every sufficiently late block of $L$ steps, some adjacent increase of $A$ exceeds $\eta$ and some adjacent decrease exceeds $\eta$. The same holds for $B$. Thus even arbitrarily long late blocks with all upward increments tending uniformly to zero would exclude escape. Conversely without escapes both sequences tend to zero. The tests concern escape only.

Here is a separate exact recovery formula. Set $W=\lim Q_n$ and use any positive integers $q$ for which $\delta=\{q\theta\}\to0^+$. Such integers exist since $\theta$ is irrational. For each fixed $q$ the inner limits are uniform over all block starts $N\ge1$.

$$
 \boxed{\lim_{\delta\to0^+}\frac1{4\delta}
 \lim_{M\to\infty}\frac1M\sum_{n=N}^{N+M-1}
      |B_{n+q}-B_n|=W.} \tag{1}
$$

With the difference squared in place of its absolute value the right side is the sum of the squared masses of the distinct limiting phases, defined below. The order of limits matters.

## 2. Row measures on the circle

Put $w(x)=1$ at even inputs and $3x/(3x+1)$ at odd inputs. A path of length $n$ to $y$ has weight

$$
 3^{K_n(x)}/(2^n y)=x^{-1}\prod_{i<n}w(T^ix).
$$

For an escaping start define $H(x)=x\prod_{i\ge0}w(T^ix)^{-1}$. We recall the needed convergence details so that the role of the inverse tests is explicit.

An escaping path never repeats. On its set of states each fixed iterate is injective. Below $2^b$, the states with $K_b\le3b/5$ therefore number at most $3^{3b/5}+(3/2)^b$, by the affine formula with additive part at most $(3/2)^b-1$. All remaining states number at most $(5/2)^b(3/2)^{-3b/5}$ by weighting each parity word by $(3/2)^{K_b}$. Each word occurs once modulo $2^b$, since changing the next unused binary digit preserves all earlier parities and changes the next one by an odd amount. Each exponential base in this count is strictly below two. Summing reciprocals by dyadic shells proves $H(x)<\infty$. On a bounded path the product of $w$ tends to zero, as some odd state recurs infinitely.

For the unfiltered row let $C$ run through escaping classes under meeting at **equal** dates. For the filtered row use escaping components under meeting at **any** dates. Write $m_C=\min_{x\in C}H(x)$, attained because $H(x)\ge x$. On $\mathbb R/\mathbb Z$ define

$$
 \mu_n=\sum_y V_n(y)\,\delta_{\{\log_3 y+n\theta\}},
 \qquad \mu=\sum_C m_C^{-1}\delta_{\{\log_3 m_C\}} .
$$

Coincident phases in $\mu$ are added together. We claim that $\mu_n$ converges weakly to this finite pure point measure and that $W=\mu(\mathbb R/\mathbb Z)$. The identity $\{\log_3 y+n\theta\}=\{\log_3(y/f_n(y))\}$ is exact.

For clarity, first choose the smallest maximizing start per destination. The reciprocal weight of all choices above a large starting cutoff $X$ is small uniformly in $n$. Indeed in a band $2^{b-1}\le x<2^b$ apply the preceding injectivity argument at $h=\min(b,n)$. The low-count image bound becomes $2^{b-h}3^{3h/5}+(3/2)^h$ and each high-count word can occur at most $2^{b-h}$ times. Thus the number in the band is $O(2^{b-\epsilon h})$ for some absolute $\epsilon>0$. No winner exceeds $6^n$, so $b\le1+n\log_2 6$ and the band contributes $O(2^{-\epsilon b/\log_2 6})$. This works on both rows.

For each fixed start all late destinations are inside the box since $T^n x+1\le(3/2)^n(x+1)$. If $T^n x=T^s u$ on an escaping component, then

$$
 (3^{K_n(x)}/2^n) H(x)=(3^{K_s(u)}/2^s) H(u).
$$

A minimizer beats all comparisons relevant to its row. A tie forces the same duration by unique factorization. All minimizers in a class therefore coincide after a fixed common time. A nonminimizer eventually loses to a fixed better meeting, with the other duration of the form $n+O(1)$ and hence permitted. For a finite cutoff on winning starts each class whose chosen minimizer is in the list contributes one limiting atom, using the smallest start in a tie. Bounded starts contribute zero. The uniform tail bound proves the weak convergence assertion on removing this cutoff.

It also follows that $Q_n$ has finite total variation, as in N2782 and N2795. Indeed a retained child has a maximizing parent that passes the previous row's comparisons, by extending any better competing path one more step. Parents of distinct children are distinct. Contributions from inside the previous box cannot increase the total. Outside parents entering at step $n+1$ are at most $6\cdot3^n$, and contribute at most $O(2^{-\epsilon' n})$ by the same band argument at duration $n$, since each of those parents has a distinct maximizing start above $3^n/(3/2)^n-1$ and at most $6^{n+1}$. The lower bound follows from the shifted height bound, and the upper bound from $T^n x\ge x/2^n$. This bounds the sum of the positive increments of $Q_n$ and hence both variations.

## 3. Uniform local oscillation

For a one-periodic bounded function $g$, write $F_g(t)=\int g(u+t)\,d\mu(u)$. Use

$$
 g_A(t)=\mathbf 1_{[0,\theta)}(\{t\}),\qquad g_B(t)=3^{\{t\}}.
$$

The actual $A_n,B_n$ equal $\int g(u-n\theta)\,d\mu_n(u)$ for their respective functions. Both $F_g$ are right-continuous functions of bounded variation, by finite total mass. For $B$ any atom $a$ of positive mass gives a downward jump of size $2\mu\{a\}$ at $t=-a$. For $A$ the signed jump there is $\mu\{a\}-\mu\{a+\theta\}$. If every such jump vanished, propagating a positive atom along the irrational rotation would give infinitely many atoms of equal positive mass. Thus both functions are nonconstant whenever $W>0$.

For either function choose two continuity points with distinct values, avoiding phases for which some atom is at a discontinuity of $g$. There are only countably many forbidden points and both sides of a nonzero jump supply separated values. Near these two points the actual observations are eventually separated by a fixed positive gap. To justify this uniformly, whenever $-n_j\theta$ tends on the circle to such a point $t$, the translates of $\mu_{n_j}$ converge weakly to the translate of $\mu$ by $t$. Thus the integrals converge since $g$ has zero discontinuity mass there. A contradiction by shrinking neighborhoods gives the stated separation for all sufficiently late visits to two fixed open arcs.

Each open arc is reached within a bounded number of steps from every starting phase by irrational rotation, by density and compactness. Visit the low arc, high arc and low arc in three consecutive blocks of a common sufficiently long length. Telescoping gives the two required adjacent jumps. This proves the first result.

## 4. Exact recovery by near returns

For either observable the difference between the actual reading and $F_g(-n\theta)$ has absolute mean tending to zero on long blocks, uniformly in the block start. Indeed, omit mass less than $\varepsilon$ outside finitely many atoms of $\mu$. Outside narrow arcs where one of those atoms is near a discontinuity, the discrepancy is eventually $O(\varepsilon)$ uniformly. This follows by applying weak convergence to a continuous interpolation of $g$ across those discontinuities, uniformly over its translates by compactness. The mass in the interpolation strips is bounded with a continuous majorant supported on slightly wider strips. The exceptional arcs can have total length below $\varepsilon$. Irrational rotation visits them with this same upper asymptotic frequency uniformly in the start, by uniform equidistribution of intervals. The sequences are bounded, so the same replacement works for first and second absolute differences at every fixed lag. Uniform equidistribution for the resulting Riemann integrable function gives the inner limit in (1) as

$$
 \int_0^1|F_{g_B}(t-\delta)-F_{g_B}(t)|\,dt.
$$

Write $F=F_{g_B}$. The signed difference inside satisfies

$$
 F(t-\delta)-F(t)=-(1-3^{-\delta})F(t)+J_\delta(t),\quad
 J_\delta(t)=2\cdot3^{-\delta}\int_{\{u+t\}<\delta} 3^{\{u+t\}}\,d\mu(u).
$$

Both nonnegative terms on the right before subtraction have integral $(1-3^{-\delta})\int F\sim2\delta W$, as $\int F=2W/\ln3$. The integral of their minimum is $o(\delta)$. For a finite set of atoms, $J_\delta$ is supported on a union of arcs of length $O(\delta)$ and the other term is uniformly $O(\delta)$. The omitted tail of atoms of total mass at most $\varepsilon$ costs $O(\varepsilon\delta)$ in the integral. Let $\varepsilon$ decrease to zero. This proves (1).

For the second moment the smooth term and its cross term cost $O(\delta^2)$. On a finite collection of distinct phases the arcs eventually become disjoint, giving $\int J_\delta^2/\delta\to4\sum_a\mu\{a\}^2$. The omitted tail costs $O(W\varepsilon)$ after division by $\delta$, since $J_\delta\le2W$ and its tail has integral $O(\varepsilon\delta)$. This proves the squared version. Coincident phases are grouped for the sum of squares. The original total still adds every mass.

No rate of disappearance of the observed jumps has been proved. Establishing the required arbitrarily long quiet blocks, or an equivalent vanishing estimate, remains the escape problem.

## 5. Finite inequalities behind the oscillation

These estimates can be checked before any limit. For either row convention write $e_t$ for the sum of weights of row $t+1$ children whose chosen maximizing parent is outside the old box $[1,3^t]$. Choose one such parent arbitrarily at each tie. A parent in the old box is retained under the same convention. By the proof of §2, $\sum e_t<\infty$.

Fix $q$ with $0<\delta=q\theta-r<1/3$ for integer $r$, put $K=\lceil1/\delta\rceil+1$, $L=2qK$, $N=n+L$, and set

$$
 D=Q_n-Q_N+2\sum_{t=n}^{N-1}e_t,\qquad
 D'=\left(1+\frac3{3^\delta-1}\right) D,
 \qquad a_N=\max_y V_N(y)
$$

with a zero maximum for an empty row, always over the selected destinations. For a signal $S$ put $M_\pm(S)=\max_{n\le t<N}(\pm(S_{t+1}-S_t))_+$. Then

$$
 a_N\le \frac{2Q_N}{K}+qD'+qL M_\pm(A),\qquad
 (3^{1-\delta}-1)a_N\le q M_+(B)+3(1-3^{-\delta})Q_N+3D'. \tag{2}
$$

The first inequality works separately for both signs. All displayed constants in (2) are rational since $3^\delta=2^q/3^r$. The integer $K$ can also be checked by integer powers.

**Trace the terminal weights back.** Follow chosen maximizing parents from the terminal row down to row $n$. Different paths remain distinct at each intervening date. Paths lost by crossing a box boundary have total terminal weight at most $\sum e_t$, by contraction along each edge. At every date $j$ the mass of its row left over after placing the terminal weights of all fully traced paths there is at most $D$, since $Q_j\le Q_n+\sum e_t$.

Along a fully traced path let $v_j$ be its state at row $j$ and put $E_j=\log_3(V_n(v_n)/V_j(v_j))$. This starts at zero and is nondecreasing. Remove paths with $E_N>\delta/2$. Their terminal weight totals at most $D/(3^{\delta/2}-1)$ by the excess of their initial weights. Thus at each row the retained terminal weights of good paths approximate the row from below with error at most $D'$, using $3^{\delta/2}+1\le3$. Call their sum $G$. If a heaviest terminal atom was removed then $a_N\le D'$ and both inequalities follow at once.

**Count boundary crossings.** Write $x_j=\{\log_3 v_j\}$. We have exactly

$$
 x_{j+1}=x_j-\theta+E_{j+1}-E_j+\mathbf 1_{x_j<\theta}.
$$

The correction $E_{j+1}-E_j$ is zero on even edges and $\log_3(1+1/(3v_j))$ on odd edges. It cannot push an integer below $2\cdot3^k$ across that threshold because $v_j+1/3<2\cdot3^k$ when $v_j<2\cdot3^k$. Nor can the corrected state after rescaling exceed the next power of 3.

Split the $L$ steps into $2K$ consecutive windows of length $q$. In every window the good path registers $r$ or $r+1$ leading ones. The extra one occurs precisely when a backward phase advance of $\delta-\Delta E$ wraps around zero, where $\Delta E$ is the increase of $E$ in that window. Each advance lies in $[\delta/2,\delta]$. In each group of $K$ windows the total advance lies strictly between one and two, since the total correction over all windows is at most $\delta/2$. Therefore each good path registers the extra one in at least one and at most two windows per group.

For each window its sum of $A$ readings is between $rG+u$ and $rG+u+qD'$, where $u$ is the total good terminal weight registering the extra one. Each group contains a window with $u\ge a_N$ and one with $u\le2Q_N/K$. Choose the small window first and the large window second, or reverse the order. The change in window sums in the selected direction is at most $qL M_\pm(A)$ by telescoping each summand. This proves the first bound.

On a window where the heaviest good path registers the extra one, its $3^{x_j}$ factor grows by at least $3^{1-\delta}$. The factors on every other path shrink by at most a fraction $1-3^{-\delta}$. Weight by terminal masses and compare the two $B$ readings, allowing at most $3D'$ error at the beginning. This proves the second bound.

For each fixed $q$, $D'\to0$ uniformly over all sufficiently late blocks. Formula (2) therefore gives a direct quantitative obstruction if $a_N$ stays positive. The script `rotation_checks.py` checks the finite bounds and the signed phase rule. It tests 200 blocks from actual rows truncated at the additional corrected height 2048. The proof of (2) still applies with a common height cutoff since parent heights never increase on tracing back. Of these blocks, 160 have a nonempty terminal row. The script also checks 1,758 blocks on lossless model measures with one or three atoms, where D is zero by design. These control measures are independent of any Collatz existence claim. The existence of late quiet blocks remains unproved.
