# Estimating the shortfall at 4 with fewer forward paths

**Written proof for review, using [StrictCount](StrictCount.md).** Let $n$ be the row index, $S_n$ the positive score including $1/n$, $D_n=\Delta-C_n$ the signed shortfall, and $Q_n$ its finite approximation. Fix $A>0$. There is a randomized algorithm which, for all sufficiently large $n$, with probability at least $1-n^{-A}$, gives simultaneous estimates
$$
 |\widehat S-S_n|\le (\log n)^{-A}S_n,\qquad
 |\widehat D-D_n|\le (\log n)^{-A}(1/n+|D_n|).                      \tag{1}
$$
The number of forward starts, counting repeats, is at most $n^{h+o(1)}$ and the total number of individual shortcut steps at most $n^{(1+h)/2+o(1)}$. Even with intermediate integer lengths included, the calculation can be made in $n^{(1+h)/2+o(1)}$ bit operations. Here $h=H_2(.6309)<.95$, so the two exponents are strictly below $.95$ and $.975$ respectively for sufficiently large $n$. The bounds concern growth in $n$, which may be exponentially large compared with its binary encoding. There is no small practical crossover claimed.

The estimate of $S_n$ and its work bound alone are unconditional. Estimating $D_n$ uses the analytic assumptions of StrictCount. Compare [W2777 §5](https://research-crafter.com/p/collatz/docs/W2777), where a regularized positive forward statistic is estimated to a factor of two using $4n$ samples and a deadline of order $\sqrt n$ per start. Here the samples come from a different distribution. The code below tests the arithmetic on small intervals. It does not give a numerical confidence certificate for the limiting success density.

## 1. The candidate words

Use $B,X,L,J_*$ from StrictCount. For each $b<B$ form a list $\mathcal B_b$ as follows, represented implicitly. For $b\le16$ use the whole octave. Otherwise take the words of length $b$ satisfying $10000k_j>6309j$ on every nonempty prefix, where $k_j$ counts its ones. Their number $a_b$ is $O(2^{hb})$ by the counting proof of StrictCount (3). This bound also covers the small octaves with an enlarged constant.

Each word specifies one integer $y\in[2^b,2^{b+1})$. After fixing $j$ bits of the starting integer, increasing it by $2^j$ increases its state at step $j$ by $3^{k_j}$ and preserves the word so far. Thus exactly one choice of the next bit gives the desired next parity. Finally add $2^b$. This gives the bijection used in StrictCount. All starts above 65536 needed there occur on the lists. For small octaves retain only integers $y>2$. One can leave the rest on the list with zero payment.

Count completions by the two possible next bits at each pair $(j,k_j)$, returning zero past a violated inequality and one on a completed admissible word. This takes polynomial work in $b$ with integers of $O(1+b)$ bits. It allows access by rank or uniform sampling using one random rank. In the small octaves use ordinary integer order.

At a sampled integer first do the membership and arrival check in StrictCount §2, including the unit condition. Write $w_y=w_n(y)$ and $q_y=q_n(y)$ on a retained label, zero elsewhere. The contribution at 4 is evaluated once deterministically and removed from the lists by assigning zero there. For the remaining labels
$$
      0\le w_y\le1,\qquad |q_y|\le C w_y,                            \tag{2}
$$
by StrictCount (9) and $w_y\ge 1/n$ when a retained label other than 4 hits. Use $S=S_n$, including the deterministic $1/n$. At every candidate the number of steps used is
$$
                  O\big((1+\log n)(1+\sqrt{n w_y})\big).           \tag{3}
$$
In fact a rejection by failing the prefix test occurs by the bound in StrictCount (2). A retained hit with $w_y<1$ takes exactly $\sqrt{n w_y}$ steps. All remaining runs are stopped by $J_*=O(\sqrt n\log n)$. Skipping duplicate work is optional.

## 2. Increase the sample only while the score is small

Take $H=1+\lceil\log_2 n\rceil$, $\eta=H^{-\lceil A\rceil-3}$, $M=H^{2\lceil A\rceil+10}$. Try $Y=2^j$ for $j=0,\ldots,\lceil\log_2 n\rceil$ in order. At a stage:

1. Evaluate all entries for $b\le j$ and include the deterministic terms.
2. For each $j<b<B$ with $a_b>0$, take
$$
                    r_b=\left\lceil M Y a_b/2^b\right\rceil
$$
independent uniform ranks with replacement. For each draw add $a_b w_y/(r_b y)$ and $a_b q_y/(r_b y)$ to the respective sums. Call the resulting totals $\widehat S_Y,\widehat Q_Y$.
3. Stop when $\widehat S_Y\ge1/(2Y)$ or at the last stage. Return the estimates at the stopping stage, using $\widehat Q_Y$ for $\widehat D$.

The stopping rule may use the rounded scores in §4. At a fixed stage both estimates before rounding are unbiased for their finite targets. Each random positive summand is at most $1/(MY)$ and the absolute signed summand at most $C/(MY)$ by (2). Thus in each sum the total variance is $O(S/(MY))$, by bounding second moments with the positive summands. Bernstein's inequality gives
$$
 \Pr\big(|\widehat S_Y-S|>\eta(S+1/Y)
       \ \text{or}\ |\widehat Q_Y-Q_n|>\eta(S+1/Y)\big)
             \le4\exp(-c\eta^2 M).                                  \tag{4}
$$
Indeed the variance plus the maximum centered bound times the desired deviation is $O((S+1/Y)/(MY))$. This proof uses an absolute constant for the signed statistic. Its value need not be known to the algorithm. Apply (4) to all stages before looking at the stopping decision, using a union bound. On the resulting event of probability $1-o(n^{-A})$ the following hold even after the rounding error in §4.

* At every executed stage $S\ll1/Y$. At the first stage use (3) of StrictCount. Later, the previous stage had estimate below $1/Y$.
* At the stopping stage $1/Y\ll S$. At the forced last stage this follows from $S\ge1/n$. At an earlier stop use (4) and $\eta=o(1)$.

The two errors at that stage are $O(\eta S)$. Apply StrictCount (1) with a larger fixed exponent to obtain (1). If only the positive statistic is desired, omit every signed calculation including the analytic estimates.

## 3. Total work, including the late paths

At stage $Y$ the number of visits to list entries, with multiplicity, is
$$
 N_Y\ll Y^h+B+MY\sum_{b>j}2^{-(1-h)b}\ll B+MY^h .
$$
The sum of the **unweighted** $w_y$ on those entries is only $O(M+B)$ on the same high-probability event. For $b\le j$ use $y<2Y$ and $2YS=O(1)$. On a sampled octave with $r_b\ge2$, the ratio of the unweighted term to its payment is at most
$$
              2^{b+1}r_b/a_b\le4MY .
$$
Sum using the positive estimate $\widehat S_Y=O(1/Y)$ over the entire stage. Octaves with $r_b=1$ add at most $B$.

Consequently (3) and Cauchy–Schwarz bound the total steps at this stage by
$$
          O\left(H\left(N_Y+\sqrt{n N_Y(M+B)}\right)\right).
$$
Summing over at most $H$ stages proves the stated step bound. This accounting is necessary because a count of samples alone could hide many long trajectories. Even if a persistent failure exists, no classification beyond the stated deadline is being used.

## 4. Accounting for integer sizes

A direct implementation of the shortcut on an integer of $t$ bits at each of $t$ dates need not take nearly linear time. The bit bound uses the following block evaluation. For a nonnegative start $z$ and word length $t$, take $u=z\bmod 2^t$. Compute the word, $K_t(u)$ and $T^t u$, then restore the state by adding $3^{K_t(u)}\lfloor z/2^t\rfloor$. The parity word is unchanged, by the same affine identity as in §1.

Compute the result on $u$ recursively. Split at $m=\lfloor t/2\rfloor$ and first evaluate $u\bmod 2^m$ for $m$ steps. Restore the omitted quotient as above. Now evaluate that restored state for $t-m$ steps by reducing it at the new length and restoring the new quotient. Concatenate the two words. At a node of length $t$ all operations on reduced arguments and intermediate states involve $O(t+1)$ bits, since $T x+1\le 3(x+1)/2$. Even recomputing powers by repeated squaring costs only $t\log^{O(1)}(2+t)$ bit operations using [Harvey and van der Hoeven's integer multiplication theorem](https://annals.math.princeton.edu/2021/193-2/p04). The two subproblems thus cost $O((t+1)\log^{O(1)}(2+t))$ in total after recursion, plus a possible $O(\log n)$-bit initial quotient with polylogarithmic overhead. Base cases are lengths zero and one.

Try doubling lengths from one, ending exactly at the cutoff. Inspect the word for prefix violations. From $y>2$ an endpoint in $\{1,2,4\}$ is equivalent to a hit on 4 by that date. On detecting a hit, binary search by the same evaluations for the first hit and test the word through that date only. On a violation without a hit discard the input. This keeps the bound (3) up to logarithms and costs $(1+t)n^{o(1)}$ bit operations at a start requiring $t$ steps.

For the signed calculation there are $2^{O(L)}=n^{o(1)}$ gap prefixes of total at most $L$. Their integers have $O(\log n+L)$ bits. All truncated $E_l(t)$ can therefore be obtained as exact rationals in $n^{o(1)}$ bit operations, even using products of denominators. Evaluate (4) of StrictCount by balanced product trees on $O(1+t+L)$ factors of $O(\log n)$ bits, at cost $(1+t)n^{o(1)}$ by fast multiplication. For sufficiently large $n$ all observed hits satisfy $t+L<n$. Combining all terms at this start still costs $(1+t)n^{o(1)}$, using a product of denominators of bit length $(1+t)n^{o(1)}$. Round the two final payments at this start to a multiple of $2^{-20H}$ before accumulating them. Comparisons after multiplication, or binary search for the rounded integer, suffice. For large $n$ the amounts are bounded by (2) and StrictCount (9). Total rounding per stage is $O(n^{-18})$, negligible in (4) even after allowing a factor two in the tolerance. Accumulated sums need only $O(H)$ bits.

Uniform ranks can be generated by drawing the required number of bits and rejecting out-of-range values. Cap this at $H^2$ attempts per draw. Since each attempt succeeds with probability at least $1/2$, the extra failure probability is $o(n^{-A})$ by the bound for $N_Y$. To impose worst-case work limits one may abort and report failure on exhausting the stated budgets, for example $n^{.95}$ starts or $n^{.975}$ bit operations with integer rounding. The strict inequalities on the exponents ensure that these caps are not reached on the good event for sufficiently large $n$. An abort counts against the failure probability.

The same work estimates apply to the single-layer version in StrictCount (10), using $2^{O(L)}$ words. The [small demonstration](strict_score.py) accepts reduced cutoffs. It implements the triangular calculation by default and exposes the alternative as `layer`. Exact fractions there make small checks reproducible. The implementation uses Python arithmetic and pseudorandom ranks. It does not realize a certified bit cost or confidence level for any of its displayed examples.

[The replay](check_strict_sampling.py) checks parity decoding, ranks, the block evaluation, exact probabilities and the unweighted accounting. It is a small arithmetic check. Timing that replay cannot certify the asymptotic bit bound.
