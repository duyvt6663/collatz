# An interval comparison for prescribed odd counts and initial parity history

**Written proof for independent review.** [ParityExtension](ParityExtension.md) gives a one-sided count from collisions of two frequencies. Here [ShiftedFractions](ShiftedFractions.md) handles a **single** frequency, including an arbitrary common shift. This gives two-sided estimates with arbitrarily small polynomial errors. The hypotheses allow all but logarithmically many initial bits of the parity word to be specified. The exception is in the length of the word.

## 1. A comparison before specifying the test

Fix $0<\rho<1$ and positive constants $A,D,M,\epsilon$. Use binary logs. Let $N\le n<2N$. Give parity letters independent Bernoulli law of mean $\rho$, and let $X\in[0,2^n)$ be their inverse input residue for the shortcut map. Let $K_i$ be the number of ones before position $i$, starting at zero.

Reveal a prefix of length $n-m$ and the counts $e_i$ in consecutive pairs $(i,i+1)$ of the remaining $m$ letters, with even $m=O(\log N)$ specified below. Call the data $g$ and use only
$$
               \mathcal G=\{g: |K_n-\rho n|\le D\log N\}.
$$
We allow the following choices, which may depend arbitrarily on $g$.

* A circular interval $I$ of the unit circle and an odd integer $1\le q\le N^A$. Write $Y_q=[q^{-1}X]_{2^n}/2^n$, using the least nonnegative residue.
* A set $E$ given by allowing any subset of the two orders at **each** remaining mixed pair and taking the product of these restrictions. The empty and unrestricted sets are allowed. The decisions can depend on all revealed data but do not couple different unrevealed choices.

There is an even $m=m(N)$ as above such that for **all but $O(N^\epsilon)$ lengths** $n$,
$$
 \boxed{\displaystyle
 \sum_{g\in\mathcal G}\Pr(g)
    \sup_{I,q,E}\left|
     \Pr(Y_q\in I,\ E\mid g)- |I|\Pr(E\mid g)
                \right|\ll N^{-M}.}                                \tag{1}
$$
Here $|I|$ is ordinary length on the unit circle. We do not condition the outside measure on $\mathcal G$. In particular an error at a single very rare $g$ need not be small compared with its mass. The assertion holds on any comparable range of $n$ by finitely many dyadic applications, or by adjusting fixed constants below.

All constraints on individual partial sums $K_i$ are allowed inside $E$. Once the data are revealed, each partial sum is either fixed or depends on just one still unordered pair. This includes barriers at every date, exact counts at specified dates and fixed letters. One can also require any further property of the entire initial prefix. The estimate applies to each choice, with **the same** exceptional set.

## 2. Cancellation from marked positions

Let $V=2^L$ with $L=\lceil C_1\log N\rceil$, $C_1$ a fixed number greater than $A+2M+6$. We will only need $1\le v\le V$ and $q$ as in §1. On each pair boundary $i$ in the suffix, including $n$, let
$$
 \begin{aligned}
    a_i&\equiv v q^{-1}3^{-(K_i+1)}\pmod{2^{n-i}},\\
    y_i&=a_i/2^{n-i}\in[-1/2,1/2).
 \end{aligned}
$$
Use $a_n=0$. Call $i$ marked when $|y_i|\ge1/16$ and put $U_{v,q}$ equal to the number of marks.

Given $g$, orientations of the mixed pairs are independent fair choices. Formula (4) of ParityExtension gives a conditional phase difference $\pm y_i$ in $vY_q$ on swapping that pair, independently of the other orders. Define
$$
      Z_{v,q}(g)=
             \prod_{i:e_i=1}\max\{1/2,|\cos(\pi y_i)|\}.
$$
Then
$$
       \sup_E\left|\mathbb E[{\bf1}_E
                      \exp(2\pi\mathrm i vY_q)\mid g]\right|
                         \le Z_{v,q}(g).                             \tag{2}
$$
Indeed for an unrestricted mixed pair the absolute factor is the cosine magnitude. Allowing only one order gives $1/2$ and forbidding both gives zero. Factoring is valid even with choices depending on the revealed counts.

Before revealing $e_i$, the position's mark is already known, and the conditional probability of a mixed pair is $2\rho(1-\rho)$. As in ParityExtension (6), with $\theta=1-2\rho(1-\rho)(1-\cos(\pi/16))<1$,
$$
                  \mathbb E[Z_{v,q}\theta^{-U_{v,q}}]\le1.           \tag{3}
$$
This expectation is unconditional. Fix $C_2$ so large that
$$
                  N^A V \theta^{C_2 L}\le N^{-M-2}
$$
for large $N$. It remains to prove that for all but the stated exceptional lengths, **every** $g\in\mathcal G$, every $q$ and every such $v$ have $U_{v,q}> C_2 L$.

## 3. Few marks force a shifted small fraction

As in ParityExtension (8) the defects
$$
   d_i=3^{e_i}y_{i+2}-4y_i
       =\frac{3^{e_i}a_{i+2}-a_i}{2^{n-i-2}}
$$
are integers of absolute value at most seven. At most $2U_{v,q}$ are nonzero. Use the blocks of pairs $n-H\le i<n-h$ with
$$
 h_0=0,\quad h_j=2L R^j\ (1\le j\le J),\qquad
             (h,H)=(h_{j-1},h_j),\qquad m=h_J.
$$
Choose $s\ge2$ with $1/s<\epsilon/4$. Choose the integer $R>1$ large enough in terms of $s,C_1$ that $H\ge D_s(1+L+h+\log N)$ in [ShiftedFractions (1)](ShiftedFractions.md) for each block. This is possible because $D_s$ does not depend on the upper constant for the sizes of $L,h$. The number of blocks $J$ will be a further fixed constant.

Telescope $a_i=3^{e_i}a_{i+2}-2^{n-i-2}d_i$ through one block. Put $k=K_{n-h}+1$. Multiplying by $q 3^{K_{n-H}+1}$ and reducing modulo $2^H$ gives
$$
  3^k q(a_{n-h}+T)\equiv v\pmod{2^H},\qquad
  T=-\sum_{i=n-H,n-H+2,\ldots,n-h-2}
         2^{n-i-2}d_i\,3^{-(K_{n-h}-K_i)}\pmod{2^H}.                 \tag{4}
$$
The denominator variable $z=a_{n-h}$ has $|z|\le2^h$. The key point is that the shift depends on a sparse set of defect positions, values and **relative** counts. Neither the absolute count $k$ nor the choices of $v,q$ need to be enumerated in describing the shift.

### How many shifts?

Take $w_j=c/(1+j)$ with $c\in(0,1)$ a fixed sufficiently small constant. If block $j$ has at most $w_j L$ nonzero defects, the number of possible $T$ in (4), over all paths and lengths, is at most
$$
        \sum_{a\le w_jL}\binom{H/2}{a}14^a\binom{H+a}{a}.            \tag{5}
$$
Indeed positions are specified by their distances to the end and the $a$ relative counts $K_{n-h}-K_i$ at these positions are weakly decreasing integers between zero and $H$. Allow repetitions and all impossible vectors for the upper. The monotone count is important because a separate unrestricted $H+1$ choices per position would cost too much.

For $a\ge1$ bound a term of (5) by $(C_3 H/a)^{2a}$ for an absolute $C_3\ge 4$. This increases up to $a=w_j L$ in the needed range. The log of (5) is at most
$$
        \log(1+L)+2Lw_j\log(2C_3 R^j/w_j).
$$
Choose $c$ to make this $\le(\epsilon/4)\log N$ for all $j$ and all sufficiently large $N$, since $L/\log N$ is bounded and $c\log(1/c)$ tends to zero. Now take $J$ large enough that $\sum_{j=1}^J w_j>2C_2$. If $U_{v,q}\le C_2 L$, one of the blocks must meet this sparse condition.

At each shift and block the number of possible $k$ in (4) is at most $N^{1/s+o(1)}$ by ShiftedFractions. We count only $0\le k\le4N$. Since $g\in\mathcal G$ implies $|k-\rho n|\le D\log N+h_J+1$, each $k$ rules out at most $O(\log N)$ lengths $n$. Taking the union over the shifts, the fixed number of blocks and these lengths discards $O(N^\epsilon)$ lengths in all. This proves the assertion after (3). In particular we did **not** pay for a separate exceptional set at each frequency or modulus.

## 4. Passing to intervals

For a nonnegative measure $\nu$ of mass at most one on the unit circle and $V\ge16$ we use
$$
 \sup_I|\nu(I)-|I|\nu(\mathbb T)|
      \ll V^{-1/2}+\sum_{v=1}^{V}|\widehat\nu(v)| .                  \tag{6}
$$
For clarity take the nonnegative kernel $V^{-1}|\sum_{a=0}^{V-1}\exp(2\pi\mathrm i a t)|^2$ of integral one. Outside distance $V^{-1/2}$ of zero its integral is $O(V^{-1/2})$ by the bound $1/(4V\|t\|^2)$. Enlarge $I$ by $V^{-1/2}$ on both sides and convolve its indicator with this kernel. On $I$ the result is at least $1-O(V^{-1/2})$. Its integral differs from $|I|$ by at most $2V^{-1/2}$, its coefficients are bounded by one and it has no frequencies of absolute value at least $V$. This gives the upper, and using the complement gives the lower, including endpoint atoms. Bounded $V$ can be covered by an absolute constant.

Apply (6) given $g$ to the subprobability of $Y_q$ restricted by $E$. Bound the Fourier terms by (2), sum over $q$ only for the Fourier terms and use (3). On each remaining length the left side of (1) is at most a constant times
$$
       V^{-1/2}+\sum_{q,v}\mathbb E[{\bf1}_{\mathcal G}Z_{v,q}]
       \le V^{-1/2}+N^A V\theta^{C_2 L}\ll N^{-M},
$$
as claimed.

## 5. Counts in actual intervals of integers

One direct form of (1) is useful for applications. Take a common final count $k$ with $|k-\rho n|\le D\log N$ and for each $g$ at that count impose the allowed test $E_g$. Write $\mathcal W_g$ for the resulting words and
$$
                P_k=\rho^k(1-\rho)^{n-k}.
$$
For arbitrary $0\le u\le w\le 2^n$, a residue $c\bmod q$ and $\mathcal W_g$ as above, let $B_g(u,w,c,q)$ count the words whose inverse residue $X$ belongs to $[u,w)$ and is $c\bmod q$. Then
$$
 \sum_{g:K_n=k}\sup_{u,w,c,q,E_g}
   \left|B_g(u,w,c,q)-\frac{w-u}{q\,2^n}\#\mathcal W_g\right|
                           \ll P_k^{-1} N^{-M}.                      \tag{7}
$$
Indeed $[q^{-1}(X-c)]_{2^n}$ must lie in the circular interval obtained by reducing $[(u-c)/q,(w-c)/q)$ modulo $2^n$. This is exact. A lifted integer $z$ in that interval gives $qz+c\in[u,w)$ congruent to $X\bmod 2^n$, hence equal to $X$. Translate the interval in $Y_q$ and use (1), since every word at count $k$ has probability $P_k$. Summing over $c$ costs at most another factor $q$. Grouping the histories according to any function of $g$ only reduces absolute errors. For $u>0$ a reciprocal weight $1/X$ replaces $w-u$ in the main term by $\ln(w/u)$, with a factor $O(1/u)$ on the error by partial summation over all subintervals with the same left endpoint.

### A single lower bound on the odd count

For example let $\rho>1/2$, $n=b+L'$ with $1\le L'\le A'\log N$, $I_b=[2^b,2^{b+1})$, $1\le q\le N^A$ odd, and $k_0=\lceil\rho n\rceil$. Given any fixed $P>0$, the same type of exception bound gives
$$
 \#\{x\in I_b:x\equiv c\bmod q,\ K_n(x)\ge k_0\}
    = \frac{2^{-L'}}q\left(\sum_{k\ge k_0}\binom nk\right)
                              \big(1+O(N^{-P})\big).                  \tag{8}
$$
All displayed choices are covered simultaneously for fixed $\rho,A,A',P,\epsilon$. For the equality version just use the term $k=k_0$. To see this put $p=H_2(\rho)$ and $\eta=\log_2(\rho/(1-\rho))>0$. The binomial atom at $k_0$ is $\asymp 2^{pn}n^{-1/2}$ in count. Beyond $k-\rho n>D\log N$ there are at most $2^{pn}N^{-\eta D}$ words even without any input test, by the auxiliary law. Take $D$ sufficiently large in terms of $\rho,A,A',P$. On the remaining counts use (7) with $P_k^{-1}\le2^{pn}$ and choose $M$ large. This proves (8).

At $\rho=3/5$ on dates divisible by ten the two counts have exactly the thresholds of [N5796](https://research-crafter.com/p/collatz/map?step=N5796). Their ratio on the intervals in (8) tends to $1/3$ by the successive binomial ratios, bounded by $2/3$ and tending to $2/3$ at each fixed offset. That question uses a much smaller cutoff, at most a fixed multiple of $2^{n/40}$ in terms of the number $n$ of shortcut steps. The present argument uses $2^{n-O(\log n)}$ and gives **no conclusion** about the required divergence there.

## 6. Staying above the starting integer

Use $\rho=1/\log_2 3$, $p=H_2(\rho)$ and put
$$
    W_n=\#\{w\in\{0,1\}^n: K_i(w)\ge \rho i,\ 1\le i\le n\}.
$$
For fixed $A',A,P,\epsilon>0$, apart from $O(N^\epsilon)$ lengths in $N\le n<2N$, for **every** $1\le L'\le A'\log N$, $b=n-L'$, $q\le N^A$ odd and every $c\bmod q$ we have
$$
 \boxed{\displaystyle
  \#\{x\in I_b:x\equiv c\bmod q,\ T^i x\ge x\ (0\le i\le n)\}
              =\frac{W_n}{q\,2^{L'}}(1+O(N^{-P})).}                  \tag{9}
$$
In particular $W_n\asymp 2^{pn}n^{-3/2}$. The upper is the critical ballot bound of [TranslatedBarrier §1](TranslatedBarrier.md). For the lower, among words ending at $\lceil\rho n\rceil$ at least one rotation in $n$ stays above the chord joining the endpoints. Rotate after a minimum of the displacement from the chord. Use Stirling on the binomial coefficient. Thus the proof of (8) applies with all the intermediate constraints, paying for $n^{-3/2}$ in place of $n^{-1/2}$.

Here is the passage from the linear conditions to actual heights. If $K_i\ge\rho i$, then $T^i x\ge x$ by positivity of the affine correction. For a path staying above $x$ through $i$ we have $2^i\le3^{K_i}(1+1/(3x))^i$ by the product of the exact multipliers. If the linear condition fails, this gives
$$
            0<2^i-3^{K_i}\ll N2^i/x .
$$
For $i\le b-2\log N$ this is impossible for large $N$. At the remaining dates it requires $\|\rho i\|_{\mathbb R/\mathbb Z}< 2^{-N/2}$. Two such indices have separation $\gg N$ because for positive $d$ the inequality $\|\rho d\|\gg2^{-d}$ follows by comparing $2^d$ to the distinct integer $3^{\operatorname{round}(\rho d)}$. There are only boundedly many such $i\le2N$. Each can affect at most $O_{A'}(\log N)$ lengths $n$ even after allowing all $L'$. Discard them. This proves (9) without an estimate for an individual logarithmic linear form beyond integer separation.

The formula has a direct interpretation. In $I_b$ staying above the start through $b$ dates costs order $2^{pb}b^{-3/2}$ in count. Each additional $L'$ dates, in the stated range and outside the exception set, multiply this order by $2^{-(1-p)L'}$. At every fixed multiple of $\log N$ the resulting main term still tends to infinity. The infinite intersection for a **fixed** start is outside the estimate.

## 7. Checks and scope

[Lean](Relaunch/LateEntries.lean) checks the telescoping equation behind (4) and the shifted congruence, given the initial residue, the pair defects and the modular adjustment. [The replay](check_shifted_fractions.py) tests 253,800 shift identities and 568,960 progression memberships exactly. It compares 39,200 conditional phase products with direct enumeration in floating point, including mixed pairs restricted to just one orientation. The interval and asymptotic estimates are written arguments.

[LongerAges](LongerAges.md) applies (7) with both pair constraints and reciprocal weights to keep the selection date and the initial odd-gap history.
