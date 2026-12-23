# Which selection ages supply the losses?

**Proof for independent review.** [W2835, N5738](https://research-crafter.com/p/collatz/docs/W2835) forces losses at **every** depth from 18 on among the last 17 selections of [W2818](https://research-crafter.com/p/collatz/docs/W2818). Here we allow exceptional depths and obtain a different assertion. On almost all depths the mass still present and the mass about to leave have explicit leading terms, separately at **every exact age up to a growing cutoff**. The estimates keep the entire initial gap history except for a logarithmic number of final gaps. They also keep the ordinary input modulo any sufficiently small odd modulus, with summed error over histories and residues.

We treat both W2818 and the actual height list of [FirstLoss](FirstLoss.md). The latter retains a minimum on any nontrivial cycle as well as one on an escaping orbit. We use W2835's congruence for extending a gap history and give the argument here. No mixing or density estimate for Collatz is assumed.

## 1. Main statement

Take a large dyadic integer $J=2^m$, $J\le j<2J$ and put
$$
 \alpha=\log_2 3,\quad h=H_2(1/\alpha),\quad \lambda=\alpha(1-h),\quad
 \sigma=\log_2(\alpha/(\alpha-1)),\quad U_j=j^{-3/2}2^{-\lambda j}.
$$
Write $L=\lfloor m/\alpha\rfloor$, $k=j-L$. Use the odd gaps, odd sites $v_i$, total dates $t_i$ and selection rule of FirstLoss §1. A selected start is the least positive odd representative $x<2^{t_j+1}$. The selection depth and its current **age** are
$$
        r=\min\{i:x<2^{t_i+1}\},\qquad e=j-r.
$$
Equivalently $r=K_b(x)$ for $b=\lfloor\log_2 x\rfloor$. Here $K_b$ counts odd departures in $b$ shortcut steps.

For either row below, use its indicated integer sequence $H_i$ to define a separate combinatorial list
$$
      \mathcal W_j=\{(a_1,\ldots,a_j):a_i\ge1,\quad t_i\le H_i
                                                     \ (1\le i\le j)\}.
$$

| Actual entries | Actual weight | Ceiling for the combinatorial list |
|---|---|---|
| W2818, $t_i\le\lceil\alpha i\rceil$ through $j$ | $3^j/(2^{t_j}v_j)$ | $H_i=\lceil\alpha i\rceil$ |
| FirstLoss height, $x>1$ and all $v_i\ge x$ through $j$ | $1/x$ | $H_i=\lfloor\alpha i\rfloor$ |

The second row is selected by actual heights. The floors apply to its **comparison words**. No floor condition is imposed on old entries of the height list.

For a length-$k$ prefix $P$ and $r=j-e$ define
$$
\begin{aligned}
 B_{j,e}(P)&=\frac{\ln2}{2}
       \sum_{\substack{w\in\mathcal W_j\\w|_k=P}} a_r(w)2^{-t_j(w)},\\
 C_{j,e}(P)&=\frac{\ln2}{2^{H_{j+1}+1}}
       \sum_{\substack{w\in\mathcal W_j\\w|_k=P}} a_r(w).
\end{aligned}                                                       \tag{1}
$$
Let $A_{j,e}(P,c)$ be the **actual** weight present at depth $j$ with that prefix, age $e$ and $x\equiv c\bmod q$. Let $D_{j,e}(P,c)$ be the part removed at the next extension, measured at its current weight. For W2818 this is precisely the dyadic loss and does not include the gradual reduction of weight on surviving entries. Use zero for absent groups.

Outside $O(J^{1-1/256})$ exceptional depths in $[J,2J)$, simultaneously for both rows, every integer $0\le e\le m/4$ and every odd $1\le q\le J^{1/512}$,
$$
 \boxed{\displaystyle
 \sum_{P,c}\left(
   |A_{j,e}(P,c)-B_{j,e}(P)/q|+
   |D_{j,e}(P,c)-C_{j,e}(P)/q|
    \right)\ll J^{-1/256}U_j .}                                    \tag{2}
$$
Both sums over $P$ in (1) are comparable to $U_j$ with absolute constants. Thus at each such age the **total** weight lost is at least a fixed positive fraction of the total present. In particular summing over these distinct ages gives
$$
           \sum_{0\le e\le m/4} D_{j,e}\asymp (1+\log j)\,U_j .      \tag{3}
$$
Here and below omitted labels are summed. The estimates are asymptotic, with no numerical onset asserted. The comparison is in summed absolute error. There is no relative assertion for an individual tiny prefix or residue class.

It is possible to keep still more ages with a smaller power saving. Section 6 gives the range of this argument and explains why even (3) cannot force loss of a fixed permanent entry.

## 2. Counts near the boundary

For $s\ge1$ write $c(s,t)$ for the number of words in $\mathcal W_s$ of total $t$ and $D=\alpha s-t\ge-1$. The estimates we need are
$$
 \begin{aligned}
 c(s,t)&\ll (2+D)s^{-3/2}2^{\alpha h s-\sigma D},\\
 c(s,\lfloor\alpha s\rfloor)&\gg s^{-3/2}2^{\alpha h s}.
 \end{aligned}                                                      \tag{4}
$$
For the lower, among the compositions of $\lfloor\alpha s\rfloor$ into $s$ positive parts at least one rotation out of $s$ stays at or under the chord. Rotate after a maximum of the partial sums minus their linear interpolation. Apply Stirling to the number of compositions.

For the upper we give the ballot argument, also used in W2818 §3. Under independent geometric parts of mean $\alpha$ on $1,2,\ldots$, one word of total $t$ has probability $2^{-\alpha hs+\sigma D}$. A centered walk with these increments minus $\alpha$, or with the opposite sign, stays above zero for $n$ steps from height $u\ge0$ with probability $O((1+u)/\sqrt n)$. To see this it suffices to start below $B=\sqrt n$. Stop on exiting $[0,B)$. At fixed $B$ the exit time has a geometric tail by a single sufficiently large increment. Overshoots on each exit side have uniformly bounded first and second moments conditional on the side, by bounded jumps one way and geometric tails with the memoryless property the other way. Optional stopping of the walk bounds the upper exit probability by $O((1+u)/B)$. Optional stopping of its square minus variance times time gives expected exit time $O(B(1+u))$. These stopping calculations follow by first truncating the time, since before exit the walk is bounded and the exit value has finite second moment. Markov's inequality now proves the assertion.

Apply the survival bound to the first third starting with allowance 1 and backwards to the last third starting with allowance $1+D$ and opposite sign. In the independent middle third one specified total has probability $O(s^{-1/2})$, by the negative binomial point masses and Stirling at their mode. This proves (4). In particular it applies also to any subset allowed by the ceiling row.

Removing $d-1$ units from the $r$th gap of a word with $a_r\ge d$ gives an injection for fixed $d$ into words of total smaller by $d-1$. Thus at total $t$ the number of such words is at most $c(j,t-d+1)$. Sum (4) over $d\ge1$ and then over totals. The geometric ratios are summable even with $2^{-t}$ since $\sigma>1$. The top floor total supplies the lower for both sums in (1). This gives
$$
          \sum_P B_{j,e}(P)\asymp\sum_P C_{j,e}(P)\asymp U_j .        \tag{5}
$$
It also gives $\sum_t2^{-t}c(j,t)\asymp U_j$ as used in FirstLoss. All these bounds are uniform in the chosen gap position.

## 3. Remove exceptional heights and pass to the correct ceiling

Use $r=j-e$ with $e\le m/4$. Every actual entry of this age has $t_{r-1}<b\le t_r$. In the two sums (1) expand $a_r$ by counting exactly those integers $b$. We discard terms with
$$
                   D_b=\alpha r-b>m/16 .
$$
The following bounds include all their residues together, regardless of the chosen modulus.

* On the actual side, FirstLoss §3 gives at most $c(r,b)$ starts per octave when using the **ceiling** count. Indeed the prefix stopped at $b$ may have an unfinished last gap, and (6) there gives the ceiling bound for the height row. Each payment is at most $2^{-b}$ since the W2818 weight is at most $1/x$.
* On the comparison side, fix the shortened word through $b$. Its last gap can still increase by $a\ge0$. Summing $2^{-a}$ over these possibilities and summing the fair weights of all subsequent gaps costs at most 2. Also $2^{-H_{j+1}}\le2^{-t_j}$. Thus the same bound up to an absolute constant holds for both comparison sums.

By (4) the total cost is at most
$$
 O\left((1+m) U_j\,2^{\lambda e-(\sigma-1)m/16}\right)
                        \ll J^{-1/256}U_j.                          \tag{6}
$$
Here $(\sigma-1)/16-\lambda/4>.0075$. In the remaining octaves $x\ge 2^{\alpha r-m/16}$. In the ceiling row every site before the last gap exceeds $x/2$ since its linear multiplier exceeds $1/2$. The product of $3v_i/(3v_i+1)$ for $i<j$ is $1+O(j/x)$. It is the ratio of the W2818 payment to $1/x$. Replacing this payment by $1/x$ is negligible in (2), using the same bound (4) on all the octaves of selection depth $r$.

For the actual height row the following elementary rounding check is needed. Except for $O(m)$ choices of $j$, at every retained start the tests through $j$ and the next loss agree exactly with the floor row. For $1\le i\le j+1$, if all previous odd sites are at least $x$ and also $v_i\ge x$, then
$$
               2^{t_i}\le 3^i(1+1/(3x))^i .
$$
Conversely $t_i\le\lfloor\alpha i\rfloor$ implies $v_i\ge x$ by the positive correction. Thus any first discrepancy needs
$$
     0<2^{\lfloor\alpha i\rfloor+1}-3^i\ll J3^i/x .
$$
For $i\le j-2m$ the right side is $o(1)$ by the retained lower on $x$ and $e\le m/4$. For larger $i$ the discrepancy would require $\|i\alpha\|_{\mathbb R/\mathbb Z}<2^{-J/2}$ for large $J$. There are $O(1)$ such $i$ between 1 and $2J+1$. Indeed $\|d\alpha\|_{\mathbb R/\mathbb Z}\gg3^{-d}$ for positive $d$ by comparing distinct integers $3^d$ and the nearest power of two in log scale. Any two of the exceptional indices are therefore separated by $\gg J$. Each affects only $O(m)$ choices of $j$. This proves the check. It uses the first discrepant comparison and hence applies to both membership and loss. It makes no claim about small starts.

Finally put $T=t_k$ and $D=\alpha k-T$. Discard $D>m^2$. With a prefix of total $T$, each retained octave has $b>T$ since $k<r$. Its starts lie in one class modulo $2^{T+1}$, hence have total weight $O(2^{-T})$. The analogous comparison contribution is $O(j2^{-T})$ by summing over unrestricted later gaps and bounding $a_r=O(j)$. By (4) the cost on both sides is
$O(j U_k\sum_{D>m^2}(2+D)2^{-(\sigma-1)D})$, smaller than $J^{-A} U_j$ for every fixed $A$. We now have $-1\le D\le m^2$ and
$$
              b-T\ge\alpha(L-e)-m/16-1>m/2                         \tag{7}
$$
for all sufficiently large $J$.

## 4. The suffix calculation, including arithmetic progressions

Fix $P$ of length $k$ and total $T$. Let $x_0<2^{T+1}$ be the least positive odd start with this prefix and $v_0'$ its odd endpoint. It exists and is unique by the parity bijection using the extra odd bit at date $T$. All lifts take the form $x=x_0+2^{T+1}z$ and have endpoint $v_0'+2\cdot3^k z$. Write
$$
       c_0=(3v_0'+1)/2,\qquad g=3^{k+1},\qquad d=b-T .
$$
At this octave $2^{d-1}\le z<2^d$. Take suffix totals $s_i=t_{k+i}-T$ for $1\le i\le L$, with $s_0=0$. Require
$$
 s_i\le H_{k+i}-T,\qquad s_{L-e-1}<d\le s_{L-e}.
$$
For the mass present, group by $s_L$ and put $Q=s_L$. For the loss put $Q=H_{j+1}-T$ and use all allowed totals. In either case $Q\ge s_L\ge d$. Use $M=2^Q$ and
$$
              E(s)=-\sum_{i=1}^L3^{-i}2^{s_i-1}\pmod M .
$$
The required congruence is exactly
$$
                       c_0+gz\equiv E(s)\pmod M .                    \tag{8}
$$
In fact at a gap $a$ the variable $c=(3v+1)/2$ changes to $c'$ with $2^a c'=3c+2^{a-1}$. Reducing (8) modulo $2^{s_1}$ gives the exact first valuation, and iteration gives the full word. The remaining condition is $2^{Q-s_L}\mid c_{\rm end}$, which is vacuous for presence and gives precisely $t_{j+1}>H_{j+1}$ for loss. This is W2835 (5). It also proves that different suffixes have different $E(s)$ at a fixed $Q$, even when their final totals vary. We count a set, not a multiset.

Let $\mathcal E$ be the set of residues for one such group, of size $N$. The crucial distinction is that it is independent of the prefix **except through** $T$ and the ceiling differences. All dependence on $x_0,v_0'$ can remain arbitrary.

### A discrepancy estimate for the actual powers

For $\kappa\bmod M$ consider the points $\kappa\mathcal E$. For any odd $q$, test them on any modular progression of step $q$ and length at most $M$. Let $\mathcal D_q(\kappa)$ be the largest absolute difference from the expected count $N$ times length divided by $M$. Count with multiplicity if $\kappa$ is even. For $\kappa$ uniform modulo $M$,
$$
          \mathbb E\,\mathcal D_q(\kappa)^2\ll (1+Q)^2 N.             \tag{9}
$$
Indeed set $S(a)=\sum_{u\in\mathcal E}\exp(2\pi i a u/M)$. At frequency $v\ne0\bmod M$ orthogonality gives
$$
               \mathbb E\,|S(v\kappa)|^2\le N\gcd(v,M),
$$
as each $u$ has at most $\gcd(v,M)$ possible partners. Fourier inversion and a geometric sum bound the discrepancy for **every** progression by the same sum of $|S(v\kappa)|/\min(w,M-w)$ over nonzero frequencies with $w=vq\bmod M$. Apply the triangle inequality in mean square and use
$$
        \sum_{w=1}^{M-1}\frac{\sqrt{\gcd(w,M)}}{\min(w,M-w)}\ll 1+Q,
$$
by grouping exact powers of two. This proves (9).

At date $j$ use **the actual** $\kappa=3^{-(k+1)}\bmod M$. For fixed $Q\ge3$ the powers of three have order $M/4$. This follows from $\nu_2(3^{2^u}-1)=u+2$ for $u\ge1$ by squaring, with order two modulo 8. Thus averaging on $J\le j<2J$ costs a factor $O(1+M/J)$ in (9), even for a period longer than the averaging interval. By Markov, outside $O(J^{1-1/128})$ dates for one fixed set, modulus and progression step,
$$
     \mathcal D_q(3^{-(k+1)})\ll (1+Q)J^{1/256}\sqrt{N(1+M/J)} .     \tag{10}
$$

There are only polynomially many possible $(Q,\mathcal E)$ in $m$. Indeed the ceiling differences through $L+1$ are the floors or ceilings of $\alpha i+D$ with one common $D\in[-1,m^2]$. This vector changes at polynomially many breakpoints, including their values. The additional parameters $e,d,s_L,Q$ have polynomial ranges, since $Q\le m+D+3$. Importantly this counts groups **before** testing the individual prefix shifts. We can use the estimate for every fixed set over all dates and then retain the dates on which that set is relevant. Union over these possibilities and $q\le J^{1/512}$ leaves $O(J^{1-1/256})$ exceptional dates. No random choice of a Collatz path is involved.

## 5. From discrepancy to reciprocal weights

For a specified $x\bmod q$ the variable $z$ lies in a progression of step $q$, since $2^{T+1}$ is invertible there. Solving (8) for $z$ translates the points in (10) by a common amount. All initial segments of our progression are covered by the same estimate. For convenience put
$$
           \mathcal D=(1+Q)J^{1/256} 2^{D/2}\sqrt N .
$$
This bounds (10) up to an absolute factor, since $Q\le m+D+3$ and $D\ge-1$. For an individual prefix, octave and group the total $1/x$ on the specified progression is
$$
   \frac{N}{M}\frac{\ln 2}{q\,2^{T+1}}
           + O\big(2^{-b}(\mathcal D+N/M)\big).                     \tag{11}
$$
For the discrepancy term use partial summation with decreasing $1/(x_0+2^{T+1}z)\le 2^{-b}$. For the mean, the unfiltered sum of those reciprocals on the progression is the integral on $[2^{d-1},2^d]$ divided by $q$, with error $O(2^{-b})$ by monotonicity. Replacing $x_0$ by zero inside the integral changes the result by $O(2^{-b})$ since $x_0<2^{T+1}$.

The main term pays $(\ln2)/(q\,2^{T+Q+1})$ per suffix. For presence $T+Q=t_j$ and for loss $T+Q=H_{j+1}$. Each word occurs once for every integer $b$ with $t_{r-1}<b\le t_r$, giving exactly (1) after restoring the small discarded ranges. If $N>0$, the $N/M$ error term is at most a constant times $\mathcal D$ by distinctness.

To sum the errors use the tilted geometric probabilities of §2. Since $s_L\le\alpha L+D+1$, in each group
$$
                       N\le 2^{\alpha hL+\sigma(D+1)} .
$$
There are $c(k,T)$ prefixes. For each $T$ use (4) and
$$
 2^{-b}\le 2^{-\alpha j+\alpha e+m/16}.
$$
Their combined error including the sum over residues and the at most polynomially many choices of the remaining parameters is bounded by
$$
 C(1+m)^C U_j\,q J^{1/256}
        2^{-\alpha hL/2+\alpha e+m/16}
        (2+D)2^{-(\sigma-1)D/2}.                                   \tag{12}
$$
The last exponential is essential. It absorbs the long periods in (10) after summation over $D$. Since $q\le J^{1/512}$, $e\le m/4$ and $\alpha L=m+O(1)$, the remaining power saving before polynomial factors is at least
$$
             h/2-\alpha/4-1/16-1/256-1/512 > .010 .
$$
This is more than $1/256$. Together with (6) and the rounding exceptions this proves (2). Neither taking absolute values across histories nor allowing a different choice of prefix group at each depth increases the error. Equations (3) and (5) follow as stated.

The two leading terms have a consistency check. At each prefix through $k$ held fixed on both dates, advancing from $j$ to $j+1$ at **fixed selection depth** $r$ removes exactly the leading loss in (1). Indeed, from total $t_j$ the sum of the new fair gap weights is $1-2^{t_j-H_{j+1}}$. The multiplicity $a_r$ stays fixed. Use the same prefix length on both sides even if the next statement of (2) uses a finer partition.

## 6. Range and obstruction

More generally take $e\le\gamma m$. For any fixed
$$
        \gamma < \frac{h}{2(\alpha+\lambda/(\sigma-1))}
                         \simeq .26895048
$$
one obtains (2) with some positive power savings and some positive exponent for $q$. Indeed take a cutoff $D_b\le c m$ with $\lambda\gamma/(\sigma-1)<c<h/2-\alpha\gamma$. These two strict inequalities give room in (6) and (12) respectively. The lower bound in (7) remains linear in $m$ since $\alpha\gamma+c<h/2<1/2$. Take the Markov and odd-modulus exponents sufficiently small in this room, with the latter smaller than the former.

This analysis distinguishes two questions.

* The mass of actual losses coming from each of these exact selection ages is comparable to $U_j$ at the good depths, with a leading count determined by compositions alone. The total proved at these ages is larger than the bounded-age order by a logarithmic factor. W2835's separate guarantee at **every** depth uses the ceiling convention and does not follow from an almost-all-depth statement.
* The selection depths of all these starts tend to infinity. Even on the exceptional depths the absolute contribution of this whole age range is summable over $j$, by the exponentially small additions at depths $r\ge j-O(\log j)$. If a single permanent minimum existed, the denominator of FirstLoss (2) would be bounded away from zero and these relative losses would still be summable. To exclude it one must force losses on earlier selections or give an upper bound tending to zero. This is **still open**.

For a concrete example of age, $x=27$ is selected at depth 3 and falls below itself on gap 37, at shortcut date 59. Its height weight is lost at $j=36$, age 33. This is an arithmetic example well outside the displayed age window. It makes no claim about the asymptotic onset.

## 7. Finite checks

[The replay](check_aged_loss.py) checks both rules through depths 5 to 10 on their latest four selection ages. It compares the word congruence with an independent forward iteration on 8,823 entries, of which 1,862 are lost, and tests the consistency relation for 1,000 prefix groups. It also checks 29,148 collision counts by frequency, 4,992 modular progression queries on 1,272,960 points, the example at 27, and the numerical margins in (6) and (12) with rational bounds for the logarithms. The small rows deliberately use a split four gaps from the end. They test the arithmetic, without assuming that any asymptotic exception bound is informative at these sizes.

Compare [W2853](https://research-crafter.com/p/collatz/docs/W2853) for a different prediction problem. Its recovery of continuation bits on the old part of the row does not depend on uniformity over progressions. Here all counts that contribute to the asymptotic main terms have selection depths close to $j$.
