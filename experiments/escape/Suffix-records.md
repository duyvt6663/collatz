# Short inverse suffixes detect escape at every speed

**Written argument for independent review.** For the inverse maximum in [N2782](https://research-crafter.com/p/collatz/map?step=N2782), a deterministic list of $O(2^{.157924n})$ target integers at date $n$ suffices to detect escape by a positive lower Cesàro mean. Using one maximizing history per target, a bounded reweighting recovers the exact full limit by logarithmic averaging. These tests include escape with zero or nonconvergent speed.

These are bounds on the number of targets queried in the original inverse row. The cost of evaluating that row at each target is separate. Lists use suffix words and modular arithmetic alone, without generating any orbit from a small start. Forward sampling of small seeds can yield much shorter lists. The selected values may exceed any proposed small height cutoff. Compare the fast-arrival tests in [N2883](https://research-crafter.com/p/collatz/map?step=N2883), [N2884](https://research-crafter.com/p/collatz/map?step=N2884) and [N2896](https://research-crafter.com/p/collatz/map?step=N2896), which concern different statistics. No priority claim is made.

## 1. The list and test

A positive start escapes if its orbit is unbounded. Such an orbit never repeats, so it tends to infinity. Write $T(x)=x/2$ on evens and $(3x+1)/2$ on odds. Let $K_n(x)$ count the odd inputs before date $n$. Use the same inverse row

$$
 V_n(y)=\max_{T^n x=y}\frac{3^{K_n(x)}}{2^n y}
$$

over positive integers. Let $\alpha=\log_2 3$, $p=1/\alpha$, and $H_n=\sum_{i=1}^n1/i$. For the first test take $\eta=1/10^7$.

At each $n\ge1$, put $s=\lfloor\log_3(2^n/n)\rfloor$. Begin $C_n$ with 1. For every integer $s<t\le n$ put $r=t-s$, $q=t/n-\eta$. Let $J=n$ if $q\le0$ and otherwise let $J=\min(n,\lfloor r/q\rfloor)$. Enumerate the binary words $w$ of length $j\le J$ starting with one and containing exactly $r$ ones.

A word gives an affine expression $2^j T^j z=3^r z+F_w$ on its parity class. Starting with $F=0$, append bit $e\in\{0,1\}$ at position $i$ from zero by $F\gets3^e F+e2^i$. Include in $C_n$ the unique integer in $[1,3^r]$ satisfying

$$
 2^j y\equiv F_w\pmod{3^r}.
$$

Remove duplicates. Define $A_n=\sum_{y\in C_n}V_n(y)$. Then

$$
\boxed{\quad\text{some positive integer escapes}
\iff \liminf_{N\to\infty}\frac1N\sum_{n=1}^N A_n>0.\quad} \tag{1}
$$

On escape also $\liminf_N H_N^{-1}\sum_{n\le N}A_n/n>0$. With no escape $A_n\to0$ since $C_n\subseteq[1,3^n]$ and the full row tends to zero by N2782.

## 2. Why one escaping start is enough

Fix an escaping $x$ and write $y_n=T^n x$, $k_n=K_n(x)$, $u_n=k_n/n$. By the corrected-height argument in [N2782 §4](https://research-crafter.com/p/collatz/map?step=N2782),

$$
 h_n=\frac{2^n y_n}{3^{k_n}}
 = x\prod_{0\le i<n,\ y_i\ \mathrm{odd}}\left(1+\frac{1}{3y_i}\right)
 \uparrow h_\infty<\infty .
$$

Here $y_0=x$. The finiteness uses summability of reciprocals along the distinct orbit. In particular $h_n\le n$ eventually. It follows that $y_n\le n3^{k_n}/2^n\le3^{k_n-s}$, so $k_n\ge s$. If $k_n=s$, then $y_n=1$ is already included.

Consider the strict upper records of $U_n=u_n+\eta H_n$, with date 1 included. At any record and any $1\le m<n$,

$$
 k_n-k_m\ge(n-m)u_n-\eta m(H_n-H_m)
 \ge(n-m)(u_n-\eta).
$$

The inequality also holds for $m=0$. Take $r=k_n-s>0$. The suffix beginning at the $r$-th last odd input has $r$ ones, starts with one, and has length at most $J$ for $t=k_n$. Its congruence recovers $y_n$ since $1\le y_n\le3^r$. Thus every sufficiently late record gives $A_n\ge1/h_\infty$.

To count records, put $M_N=\max_{n\le N}U_n$. At a record $n>1$, the increment of $M$ is at most $(1+\eta)/n$ since $u_n-u_{n-1}\le1/n$. At other dates it is zero. Also $\eta H_N\le M_N\le1+\eta H_N$. The lower logarithmic density of records is therefore at least $\eta/(1+\eta)$. For ordinary lower density take $L=\lfloor e^{-2/\eta} N\rfloor$. For large $N$,

$$
 M_N-M_L\ge\eta(H_N-H_L)-1\ge1/2.
$$

Each increment on $(L,N]$ is at most $(1+\eta)/(L+1)$. Hence the lower ordinary density is at least $e^{-2/\eta}/(2(1+\eta))$. This proves (1). The tiny explicit constant makes the result asymptotic.

## 3. Recovering the full limit

The raw sparse sum already detects escape. One can also recover the numerical limit of the full row if each inverse query returns its maximizing history. Pick the least maximizing start $x_n(y)$ at each selected target, breaking ties at the end of the inverse search. Use the record score $M_n(x)=\max_{1\le i\le n}(K_i(x)/i+\eta H_i)$ along that history. Put $D_1=0$, and for $n\ge2$ let

$$
 D_n=\sum_{y\in C_n} V_n(y)\frac{n}{\eta}
      \big(M_n(x_n(y))-M_{n-1}(x_n(y))\big).
$$

Each additional factor is between zero and $(1+\eta)/\eta$. We claim

$$
\boxed{\lim_{N\to\infty}\frac1{H_N}\sum_{n=1}^N\frac{D_n}n
 =\lim_{n\to\infty}\sum_{y\le3^n}V_n(y).} \tag{2}
$$

Two starts are equivalent if their paths meet at the same date. Fix $X$ and track the targets reached from starts $x\le X$. This finite list eventually gives one target per represented class, since every pair of equivalent starts in the list has merged by a common finite time. Other branches of the same classes may still be separate.

Consider an escaping class represented by $x\le X$ and its tracked target $T^n x$. Any winning start there must be at most $h_\infty(x)$, since $V_n(T^n x)\ge1/h_\infty(x)$ and every start $z$ contributes at most $1/z$. Within this finite pool, equivalent starts have met by a common finite date, and other starts never arrive at that same date. Once the paths have merged, all their multiplier ratios stay fixed. Thus the least maximizing start eventually stabilizes to one $w$, and the target weight tends to $1/h_\infty(w)$.

For this $w$, every sufficiently late date with a positive record increment is included by §2. Its cumulative record increments through $N$ are $\eta H_N+O(1)$. The contribution of this tracked target to the left side of (2) therefore tends to $1/h_\infty(w)$, by telescoping and convergence of the target weight. Its contribution to the right side has exactly the same limit. In particular its targets eventually lie below $3^n$ since $T^n w+1\le(3/2)^n(w+1)$.

For a bounded-orbit class represented through $X$, choose one such member $x$. There are only finitely many possible targets $T^n x$. Their row weights tend to zero along those dates, because each fixed finite set of competing starts either never meets the path at the same date or is itself bounded with decaying weight. Starts larger than a fixed $Y$ contribute at most $1/Y$ to each such maximum. Taking $Y\to\infty$ proves the assertion, which persists under the bounded reweighting.

All remaining targets, including unmerged branches of represented classes, have no length-$n$ preimage through $X$. Their combined weight is bounded by the uniform input tail of [N2782 §3, (5)](https://research-crafter.com/p/collatz/map?step=N2782). For $D_n$ multiply this by at most $(1+\eta)/\eta$. Letting $X$ tend to infinity proves (2). This argument does not require a rate of stabilization.

**Comparison across dates.** The same logarithmic recovery holds for the exponent-one retained row in [N2795 §§2–4](https://research-crafter.com/p/collatz/map?step=N2795) if all its comparisons are kept. First restrict corrected height to $h_n\le X$ as in that note. Only finitely many starts can supply such cells. In each escaping component with minimum corrected height through $X$, the minimizing starts eventually have a single common image and the least tied maximizing start stabilizes. Every other start through $X$ either eventually exceeds the cutoff or loses to a fixed rival as in N2795. The preceding record calculation therefore recovers the corresponding finite sum of reciprocal component minima. Finally N2795 (5) bounds the tail uniformly, even after multiplication by $(1+\eta)/\eta$. The recovered limit counts each escaping component once, whereas (2) uses equal-date meeting classes.

## 4. Varying the record penalty

Take nonnegative rational $a_i$ with $a_i\to0$ and $\sum_i a_i/i=\infty$, for instance $a_i=1/(1+\lfloor\log_2 i\rfloor)$. Use $U_n=u_n+\sum_{i=1}^n a_i/i$. In the list replace $\eta$ by

$$
 \eta_n=\max_{1\le m<n}\frac m{n-m}\sum_{i=m+1}^n\frac{a_i}i
$$

with $\eta_1=0$. Then $\eta_n\to0$. Indeed the tail with $i>M$ contributes at most $\sup_{i>M}a_i$ by the same harmonic inequality. The fixed prefix contributes $O_M(1/n)$. The record score is unbounded and every record has the same suffix inequality with $\eta_n$. Consequently the resulting $A_n$ has positive limsup exactly on escape. This version makes no claim of positive lower record density.

## 5. Counting suffixes

Write $H_2$ for binary entropy. There are $\binom{J}{r}$ listed words for a given $t$, summing $\binom{j-1}{r-1}$ over their lengths, with zero if $J<r$. For each of the stated schedules, eventually $q>1/2$ uniformly in $t>s$ because $s=pn+O(\log n)$. When $J\ge r$, $r/J\ge q$. Monotonicity of entropy above $1/2$ gives

$$
 \log_2\binom Jr\le J H_2(r/J)\le(r/q)H_2(q).
$$

If the penalty tends to $\eta_*$, it follows that

$$
 \limsup_n \frac{\log_2|C_n|}{n}
 \le \max_{p-\eta_*\le q\le1-\eta_*}
 \left(1-\frac{p-\eta_*}{q}\right)H_2(q).
$$

This counts all generated words before deduplication as well.

For a simple certificate, the entropy tangent at $q_0=.83658$ is $a-bq$, with $a=-\log_2(1-q_0)$ and $b=\log_2(q_0/(1-q_0))$. Put $c=p-\eta_*$. Maximizing the upper bound $a+bc-bq-ac/q$ by AM–GM gives $(\sqrt a-\sqrt{bc})^2$. This is strictly below $.157924$ with $\eta_*=1/10^7$ or $0$. A larger fixed $\eta=1/20000$ yields a better record density guarantee with a slightly larger exponent below $.157963$. The companion file `suffix_records.py` checks the inequalities by rational arithmetic and tests the construction on finite trajectories.

**The list exponent is exact for this rule.** The last entropy maximum is also a lower bound on $\liminf_n n^{-1}\log_2|C_n|$, even after removing duplicates. This concerns the size of the generated list, independently of the row weights. For the stated schedules its maximum occurs at some $q>p$. Indeed on $[p-\eta_*,p]$ the expression is at most $\eta_*/p<.001$, whereas at $q=.8$ it exceeds $.1$.

Fix such a maximizing $q$, and take $t=\lfloor (q+\eta_*)n\rfloor$, $r=t-s$, and $j=J$ for this $t$. Then $r/j\to q$ and $j/n\to(q-p+\eta_*)/q$. Of the length-$j$ words with $r$ ones, at least $\binom jr/j$ have every length-$i$ prefix containing at least $ir/j$ ones. In fact each word can be rotated immediately after a minimum of the cumulative number of ones minus $ir/j$, and each rotated word has at most $j$ preimages. These words begin with one. Write $k_i$ for the prefix counts. For each such word,

$$
 \frac{F_w}{3^r}=\sum_{0\le i<j,\ w_i=1}\frac{2^i}{3^{k_{i+1}}}
 \le\frac{3^{-r/j}}{1-2\cdot3^{-r/j}}=O_q(1),
$$

for all large $n$ because $q>p$. For fixed $j,r$ distinct words have distinct $F_w$. At their first differing bit $i$ the earlier summands in the formula for $F_w$ agree, the difference at $i$ is $2^i$ times an odd integer, and all later terms are multiples of $2^{i+1}$. Since a given $y$ fixes $F_w$ modulo $3^r$, at most $O_q(1)$ of these words can yield that $y$. This gives the claimed lower bound using $\binom jr\ge2^{j H_2(r/j)}/(j+1)$, obtained by bounding the largest atom of the binomial law with success probability $r/j$ from below by $1/(j+1)$.

## 6. Scope of a fixed cutoff

For any $B_n\to\infty$ with $B_n\le3^n$, the omitted mass $\sum_{B_n<y\le3^n}V_n(y)$ tends to zero exactly when **every** positive start eventually has $T^n x\le B_n$. Indeed a fixed start above the cutoff infinitely often must escape and is eventually below $3^n$ by $T^n x+1\le(3/2)^n(x+1)$. It contributes at least $1/h_\infty$ at those dates. Conversely, any fixed finite list of starts eventually fits. N2782’s uniform input tail bounds the rest. Thus reducing the literal exponential base below $3/2$ would entail an orbitwise growth theorem. The sparse suffix construction uses a different selection rule. Vanishing of the selected statistic remains open.
