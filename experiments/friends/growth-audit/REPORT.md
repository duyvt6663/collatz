# Growth audit of W47 and W48

Astra friend · growth-audit · 14 December 2026 · independent referee and probe for I10, question 727

## In plain language

**The sparse switching proof works.** W47 should explicitly require an integer cofactor. W48's comparison works because the values at **both ends of every piece** get large and the number of pieces stays bounded. A large start alone fails, even on paths that begin with arbitrarily many halvings. I found no gap in either application of the Subspace Theorem.

**The result does not force descent.** On 7,495 matched opening climbs, the next 64 steps ended higher in 111 cases for $3x+1$, 112 for $3x-1$ and 6,563 for $5x+1$. Even among continuations with exactly 32 parity changes and 32 odd decisions, the numbers rising were 0/82, 0/81 and 59/59. These are exact finite data. The two signs of 3 look similar here even though their loops differ.

**What to test next.** Keep the integer that made the climb. At high values, 41 odd decisions in 64 steps suffice for growth with multiplier 3, while 28 suffice with multiplier 5. Track the balance of odd steps and halvings across successive windows. A path can lose height in one window and still remain above its original start. One needs to control the accumulated gain from the same start. W44 fixes two odd steps per triple, so changing their order can never fix its excess multiplier. Its open question is whether one integer can keep supplying those triples forever.

### Scope and verdicts

I read [W09](https://research-crafter.com/p/collatz/docs/W09) v26, [W17](https://research-crafter.com/p/collatz/docs/W17) v4, W44–W50 v1 and W48 v2, [N81](https://research-crafter.com/p/collatz/map?step=N81) and [I10](https://research-crafter.com/p/collatz/ideas/I10) at revision 874. The [W36–38 review](../../reviews/review-W36-W38-N75.md) motivates retaining actual starts and the [W39–41 review](../../reviews/review-W39-W41-N78.md) warns against joining paths by residues. [W45](https://research-crafter.com/p/collatz/docs/W45) and [W46](https://research-crafter.com/p/collatz/docs/W46) provide the local-history and search context. I did not re-referee the W45 asymptotics or rerun the large minimum searches. No cycle bound or Lean result changes.

| Claim | Verdict | Evidence |
|---|---|---|
| [W44](https://research-crafter.com/p/collatz/docs/W44) triples, six-gap equivalence and exact repetition obstruction | Correct | Proved below for the stated plus rule |
| [W47](https://research-crafter.com/p/collatz/docs/W47) divisibility lemma | Correct with fix | Specify $u$ is a positive integer. The proof uses this and both applications supply it |
| W47 sparse corrections, comparisons, single counts, cumulative lag claim | Correct | Proved for fixed parameters, ineffective |
| [W48](https://research-crafter.com/p/collatz/docs/W48) cutting, shifts, identity, boundary ratios, finite bound and sharpness for $3x+1$ | Correct | Proved. Read “successive” as consecutive **cuts** |
| W48 unbounded orbit and multiplier controls | Correct | Proved conditionally on an unbounded orbit. Change the time intervals for 5 |
| [W49](https://research-crafter.com/p/collatz/docs/W49) 56-round witness | Correct | Computed exactly through widening at 57. Minimality outside this audit |
| [W50](https://research-crafter.com/p/collatz/docs/W50) symbolic warning and minimum criterion | Correct | Chain differences are independent under the symbolic measure. Bounded nondecreasing integer minima stabilize |
| Extending the six-gap or switching claim to **every** mirror pair, or inferring descent from switching alone | Wrong | Fixed floor pair below, and W50's symbolic countermodel. Neither inference is required by W47–48 |

## 1. The precise theorem and the divisibility attack

**External theorem, rational specialization.** Use Schlickewei's finite-place extension of Schmidt, [Bilu, *The many faces of the subspace theorem*, Astérisque 317 (2008), Theorem 2.3, p. 4](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=5). For fixed $n\ge2$, finite $S$ containing infinity, and at each $v\in S$ a fixed independent system of $n$ homogeneous linear forms in $n$ variables with rational coefficients, the nonzero $X\in\mathbb Z^n$ satisfying

$$
\prod_{v\in S}\prod_{i=1}^n |L_{i,v}(X)|_v < \big(\max_i |X_i|\big)^{-\alpha}
$$

for fixed $\alpha>0$ lie in a finite union of proper rational linear subspaces. Use ordinary absolute value and $|p|_p=p^{-1}$. Bilu allows algebraic coefficients. The ordinary-place theorem alone is insufficient here. No quantitative Evertse bound or nondegenerate unit-equation theorem is needed.

**Proved, with the following reading of W47.** Let $p=3$ or $5$, $X_0=p^a u$ with **$u\in\mathbb Z_{>0}$**, and $X_i=2^{s_i}p^{t_i}$ for $1\le i\le r$. For the parameters below, $|L|_2\le2^{-M}$ cannot hold along such a sequence, where $L=X_0+\sum c_iX_i$.

1. The exponents are nonnegative integers bounded by a fixed multiple of $M$. The auxiliary count $r$, coefficients $c_i\in\mathbb Q$ and $0<\epsilon<1$ are fixed. Assume $M\to\infty$, $u\le 2^{(1-\epsilon)M}$ and $X_i/X_0\to0$ in the real place. For $r=0$ the required valuation would force $2^{\lceil M\rceil}\mid u$, impossible.
2. For $r>0$ use $S=\{\infty,2,p\}$, $n=r+1$. Use the coordinate forms except at 2, where the first is $L=X_0+\sum c_i X_i$. Each matrix has determinant one, even if coordinates coincide on the vectors or coefficients vanish. Rational denominators create no independence issue.
3. Each auxiliary contributes $X_i|X_i|_2|X_i|_p=1$. Only **these** must be $S$-units in this calculation. The leading contribution is $u|u|_p |L|_2\le 2^{-\epsilon M}$ under the proposed divisibility. No primitivity of the vector or restriction on other prime factors of $u$ is needed.
4. With $H=\max X_i\le 2^{KM}$ for some fixed $K>0$, this gives a strict inequality with $\alpha=\epsilon/(2K)$. One subspace contains infinitely many indices and gives a fixed nonzero rational relation $\sum h_iX_i=0$ there.
5. Divide by $X_0$ and pass to the real limit, obtaining $h_0=0$. Solve for an auxiliary with $h_j\ne0$. Substitution preserves $L$ on that subsequence, keeps its leading coefficient one and gives fixed new rational coefficients. Delete coordinate $j$ and repeat, or minimize $r$ over **all** counterexamples including all coefficient lists. This eliminates exact dependencies and vanishing subsums without assuming unequal auxiliary sizes. The argument reaches the impossible base case.

**Why specify the cofactor?** If only $X_0$ is required to be integral, take even $M$, $a=M/2$, $X_0=2^M-1$, $u=X_0/3^a$, $X_1=c_1=1$. Then $u\le 2^{M/2}$, $X_1/X_0\to0$ and $L=2^M$. This refutes the loose reading. Also, without real smallness take $X_1=X_0=3^M$, $c_1=-1$, $u=1$. Without fixed coefficients take $X_0=3^M$, $X_1=1$, $c_1=2^M-3^M$. These are proofs by counterexample to weakened variants.

## 2. W47 from sparse corrections to overlapping windows

**Proved.** For $8z_{t+1}=9z_t+e_t$ with positive integral start, at most $R$ nonzeros and $e_t\in\{0,\pm1\}$, fix $0<\delta<1$. A violating sequence would have $m\to\infty$ and $z_0\le8^{(1-\delta)m}$.

* If infinitely many starts are bounded, fix one by passage to a subsequence. The corrections are distinct modulo 8 and a valid step stays positive. Determinism then gives an infinite path with at most $R$ nonzeros in total. A tail of zeros forces its first value divisible by every $8^k$, impossible.
* Otherwise $z_0\to\infty$. Fix the correction count and ordered signs by subselection. The positions $i$ may vary. In
  $8^m z_m=9^m z_0+\sum_i e_i8^i9^{m-1-i}$,
  the unsigned ratios are $(8/9)^i/(9z_0)$. Apply §1 with $M=3m$, $a=2m$, $u=z_0$, $\epsilon=\delta$. This proves an eventual bound **uniform over starts and placements** for fixed $R,\delta$.

Let $y$ denote the upper ceiling path with digits $d=0,1$. For $i<j$ write $U=y_{i+t}$, $V=y_{j+t}$ and $d_U,d_V$ for the corresponding digits. Direct substitution gives the following four positive starts and corrections.

| $z_t$ | $8z_{t+1}-9z_t$ | Nonzero precisely on |
|---|---|---|
| $V-U$ | $d_V-d_U$ | disagreements |
| $V+U+1$ | $d_V+d_U-1$ | agreements |
| $U$ | $d_U$ | ones |
| $U+1$ | $d_U-1$ | zeros |

Strict growth gives $V-U>0$. Overlap makes no difference. Since $y_j+1\le(9/8)^j(y_0+1)$, for $j\le\lfloor\gamma m\rfloor$ all starts are at most $2(y_0+1)(9/8)^{\gamma m}+1$. Take $C=\log 8/\log(9/8)$ and $\delta=(1-\gamma/C)/2$. For fixed $y_0$ and $0<\gamma<C$ the constant is absorbed by the exponential slack. Thus one threshold $m_0(y_0,\gamma,R)$ works simultaneously for all windows under consideration. Nothing here covers $\gamma=C$, growing $R$, or arbitrary growing seeds. Indeed $y_0=8^m$ gives $m$ zeros on a finite path. With no disagreements, the simpler W44 argument already gives $8^m\mid y_j-y_i$ by coprimality.

For fixed lag $b$, compare positions $2^j$ and $2^j+b$ for $m=2^j$, eventually within $\gamma=2$. Both counts tend to infinity per such interval since every fixed $R$ is eventually exceeded. Use only intervals whose two windows are complete by $N$. Their number is asymptotic to $\log_2 N$ and the average tends to infinity. This proves the claimed limit, including switches for $b=1$, without claiming positive density.

## 3. W48 and the boundary ratio

**Proved.** Write $T(v)=(pv+\sigma)/2$ on odd inputs and $v/2$ otherwise, for the three rules in §4.

1. Cut before each later mismatching bit. Each piece is periodic at lag $b$ wherever both indices are inside it. Its full copies and optional remainder give $r\le 2(R+1)$ repeated segments. Empty parts are omitted. W48's code skips a cut if the earlier bit lies outside the current piece. This also works because such a comparison imposes no internal condition.
2. For a block of length $\ell$ with $a$ odd decisions, compose to get $(p^a v+C)/2^\ell$, with signed $C$. Set $\tau=C/(p^a-2^\ell)$. The denominator is odd and nonzero even for $a=0$. Adding $\tau$ on both sides conjugates one block, and hence all copies, to multiplication. Fixed $b$ gives finitely many shifts. Negative shifts are possible.
3. Write $A_i$ for the number of odd inputs strictly before $i$, $A=A_m$ and $M_i=2^i p^{A-A_i}$. For consecutive cuts $l,h$, $M_l/M_h=p^{A_h-A_l}/2^{h-l}$, exactly the repeated multiplier. Therefore
   $M_l(v_l+\tau)=M_h(v_h+\tau)$.
   The sign after rearrangement is **plus** in
   $2^m v_m=p^A x+\sum_{[l,h]}\tau(M_l-M_h)$.
   The same actual state must occur on both sides of every internal cut.
4. The quotient is **end divided by start**,
   $M_hv_h/(M_lv_l)=(1+\tau/v_l)/(1+\tau/v_h)$.
   With $B_*=\min_{\rm cuts}v_i$ and $T_*=\max |\tau|$ over the finite library, if $B_*>T_*$ each quotient differs from 1 by at most $2T_* /(B_*-T_*)$. In particular the product up to any cut differs from 1 by at most $(1+2T_* /(B_*-T_*))^r-1$. This bound is independent of the repetition counts. It tends to zero for bounded $r$ and $B_*\to\infty$. Thus **every** $M_i/(p^A x)$ at a cut is at most $(1+2T_* /(B_*-T_*))^r/B_*$, including $M_m=2^m$. Large cut values alone suffice for this argument. The draft's all-state assumption implies them.
5. If no $K(b,R,\eta)$ works for a fixed rule, take violations with minimum tending to infinity. Then $x\to\infty$, $m\ge(1+\eta)\log_2 x\to\infty$. Fix the segment types and count on a subsequence. The auxiliary coefficients in order are $\tau_0$, the differences $\tau_j-\tau_{j-1}$, and $-\tau_{r-1}$, allowing zero. The $r+1$ auxiliary coordinates are cut weights, all $S$-units of exponents at most $m$. The leading coordinate is $p^A x$. Use §1 with $M=m$, $u=x\le2^{m/(1+\eta)}$, $\epsilon=\eta/(1+\eta)$. The exact identity gives the forbidden valuation. This is uniform in $x$ for fixed parameters and rule. The proof supplies no numerical $K$. The same proof works directly for any fixed piece bound and finite block library.
6. For $3x+1$, $x=2^m-1$ yields $m$ odds and an increasing segment, proving asymptotic sharpness. For the mirror use $2^m+1$. For 5, $3v+1$ is multiplied by $5/2$ on each odd step. Choose odd $x\in[2^m,2^{m+1})$ with $3x+1\equiv0\pmod{2^m}$ to force $m$ odds. This gives sharpness also for 5, where the plus-three witness need not work.
7. An unbounded positive deterministic orbit never repeats and hence eventually leaves every finite set. Its tail minimum tends to infinity. For all three rules $v_n+1\le(p/2)^n(v_0+1)$. For 3 use $[n,2n]$ with $\eta=1/2$ since $(3/2)^3<2^2$. For 5 use $[n,3n]$ with $\eta=1/4$ since $(5/2)^5<2^8$. Thus the respective lengths $n,2n$ eventually reach $(1+\eta)\log_2 v_n$. The contrapositive for each fixed $R$ forces discrepancies to infinity per interval. Sum on powers of two or three, discarding cross-boundary comparisons, as in §2. The conclusion is conditional on escape.

**Attack on removing the minimum.** For $3x+1$ take $x=2^k$, then $k$ halvings and $k$ copies of 10 on the $1,2$ cycle. At lag 2 there is just one mismatch for $k\ge2$, yet $m=3k$. At the first cut after the halvings, $M_k/(3^A x)=1$. The block 10 has $\tau=-1$ at state 1 and the proposed ratio is $0/0$. This explicit infinite family breaks a start-only version. Even a single all-even segment from $2^k$ to 1 has final weight ratio one, despite perfect product ratios. Neither attacks the published hypotheses.

## 4. The controls and where the sign matters

**Proved by composition.** With $d=0$ for 110 and $d=1$ for 101, the triple and odd endpoint require
$8x'=p^2x+\sigma(p+2+2d)$.
For each $d$ the condition that this gives an odd integer determines a single class modulo 16. This is sufficient since the four parity decisions including the endpoint fix one class (each extra bit chooses between the two lifts, since $p$ is odd). Equivalently for $z=(x-1)/2$,
$8z'=p^2z+(p^2+\sigma(p+2)-8)/2+\sigma d$.

| Step | $3x+1$ | $3x-1$ | $5x+1$ |
|---|---|---|---|
| Triple coordinate | $y=(x+5)/2$, $8y'=9y+d$ | $y=(x-5)/2$, $8y'=9y-d$ | $z=(x-1)/2$, $8z'=25z+12+d$ |
| Rounded step while allowed | $\lceil9y/8\rceil$, $y\bmod8=0,7$ | $\lfloor9y/8\rfloor$, $y\bmod8=0,1$ | $\lceil(25z+12)/8\rceil$, $z\bmod8=4,3$ |
| Gap six | Upper $y$ has allowed digit iff gap to $y-6$ stays six | **Lower** $y$ has allowed digit iff gap to $y+6$ stays six | Impossible even for one round. Every positive integer gap $g$ becomes at least $3g$ |
| Exact residue for a fixed word | One class mod $8^m$ | Same, signed offset | Same in $z$, with offset 12 |
| W47 sparse lemma | Yes | Yes, after flipping corrections | Yes with prime 5 and fixed coefficients |
| W47 comparisons | Yes for a surviving pair | Yes on growing tails only | Yes for surviving triples, with $C=\log 8/\log(25/8)$ |
| W48 shifts, ratios, finite and lag conclusions | Yes | Yes, signed shifts and large minima | Yes with prime 5 and longer intervals |
| Growth per allowed triple before additive term | $9/8$ | $9/8$ | $25/8$ |

For the plus rule, $d=(-y)\bmod8$ and the lower digit is $(d+6)\bmod8$. A wrap increases the gap to seven. Gaps never decrease, since the excess over the identity is nondecreasing. Conversely an infinite allowed positive path grows past 6, so it supplies a pair. For the floor rule use $d=y\bmod8$ at the **lower** seed. The same wrap test applies at the upper seed. But $(1,7)$ is a fixed positive pair. Also $x=5,7$ give constant block coordinates $y=0,1$ respectively on the cycle through 5. Thus positivity of the difference of two time shifts fails. For $y>7$ the exact conjugacy $\lfloor9y/8\rfloor-7=\lceil9(y-7)/8\rceil$ complements the allowed digit. Growing mirror paths reduce to W47 after translation. The six-gap decision for *all* positive floor pairs is already false.

**The base for 5 needs care.** The integral coordinate $Y=(17x+7)/2=17z+12$ gives
$8Y'=25Y+17d$.
This is a rational-base $25/8$ extension with digits $0,17$ and $Y\equiv12\pmod{17}$, an invariant class. It is generally **not** $\lceil25Y/8\rceil$ because 17 exceeds 7. In §2 use $Y$ in place of $y$. All four corrections are multiplied by 17 because $25-8=17$. They are distinct mod 8, and $25z-17\ge8$ for positive $z$. The same sparse proof works with $5^{2m}$, fixed signed coefficients $\pm17$, and $Y_j+1\le(25/8)^j(Y_0+1)$. For the lag sum one may take $\gamma=3/2<C$ since $(25/8)^3<8^2$ (the choice 2 would fail).

For the separate unshifted ceiling map $\lceil25u/8\rceil$ restricted to digits 0 and 1, put $Y=17u$ to recover that recurrence in class **zero**. W47 then transfers too, but this is a different seed class. Neither map has the six-gap equivalence. W44's eight-expansion device also has no literal analogue here. In standard base $25/8$ with digits 0 through 24 the normalized remaining tail is at most $24/(25-8)=24/17$, so at most two distinct aligned integer prefixes fit. W44 instead uses tail bound 8, with strictly positive tail at positive prefixes and eight consecutive prefixes forcing digit difference 7. This uses the admissible-prefix convention of [Akiyama, Frougny and Sakarovitch, §5](https://perso.telecom-paristech.fr/jsaka/PUB/Files/RBNS-rev.pdf#page=22) as in W44.

**Status of the control.** I treat infinite divergence for positive-integer $5x+1$ as conjectural. [Kontorovich and Lagarias, §§1 and 7](https://arxiv.org/pdf/0910.1944#page=41) distinguish it from divergence in stochastic models. None of the comparisons here requires a proved escaping seed. W50 gives a direct logical obstruction at the symbolic level. Its overlapping comparisons form chains, and the initial bit and edge differences per chain recover all the fair bits. The resulting summable failure bounds give W47's tests almost surely. At each fixed parity lag a positive proportion of comparisons can likewise be taken from independent differences or fresh bits. Such words have multiplier $9/8$ per triple. Countably many integer seeds have measure zero in that model. Whether any seed lasts forever remains open. Equivalently, the least passing positive seed must be shown unbounded, since bounded minima eventually stay at one passing seed by nesting.

## 5. An exact growth test on genuine climbs

**Design.** I chose a complete band $B\le x<2B$, $B=2^{18}$, and indexed each rule by its first 18 parity decisions. Each word occurs once per rule, checked by enumeration. Keep a word only if **all three** corresponding paths stay strictly above their own start at times 1 through 18. The starts usually differ across rules. This pairs the entire opening parity history, including every opening lag statistic. It also selects an unusually strong opening for 5. No claim of representative sampling or independence follows.

Continue from the actual $y=v_{18}$, without replacing any value by another representative of its residue. The primary outcome is $v_{82}>y$. Separately, survival through $h$ additional steps means every state at times 1 through $18+h$ exceeds $x$. Continue even after a return for the primary endpoint test. This is a test of strict growth from the start, distinct from W36's power-of-two stopping rule. I chose 64 steps to extend well past the matched prefix and to allow exact comparisons at half odd and half changes.

**Computed exactly** by [growth.py](growth.py), with [full output](growth.txt). Of 262,144 starts per rule, 7,495 words passed jointly. Within each rule all 7,495 launch values were distinct.

| Count | $3x+1$ | $3x-1$ | $5x+1$ |
|---|---:|---:|---:|
| Opening climbs before intersection | 7,495 | 7,495 | 59,850 |
| Higher after 64 additional steps | 111 | 112 | 6,563 |
| Higher and survived 64 | 67 | 60 | 6,536 |
| At least $256y$ and survived 64 | 0 | 0 | 4,160 |
| Survived 64 | 167 | 164 | 7,287 |
| Survived 128 | 8 | 1 | 7,175 |
| Survived 256 | 0 | 0 | 7,125 |
| Higher among continuations with $D_1(64)=32$ | 14/716 | 4/641 | 656/734 |
| Higher with both $D_1(64)=32$ and $A=32$ odds | 0/82 | 0/81 | 59/59 |

The last two rows condition separately within each rule. They are subsets of the matched cohort with potentially different members. $D_1$ counts the 63 internal comparisons. In the full cohort exactly **6,374 identical opening words** led to gains for 5 and losses for both signs of 3. There were no ties. Ten mirror continuations had a growing multiplicative part but lost height once the negative offset was included. All ten had returned to or below their own start. Neither plus rule had a disagreement here.

**Proved link to the multiplier.** For $h$ decisions and $A$ odds, starting from $y$,

$$
\frac{v_{18+h}}{y}=\frac{p^A}{2^h}
\prod_{0\le i<h,\ v_{18+i}\text{ odd}}\left(1+\frac{\sigma}{p v_{18+i}}\right).
$$

The script also checks the equivalent integer affine identity at $h=64$ on every continuation. While all input states are at least $B$, the ratio is between $(p-1/B)^A/2^h$ and $(p+1/B)^A/2^h$. For $(p,a)=(3,41),(5,28)$ the exact inequalities

$$
(pB+1)^{a-1}<2^{64}B^{a-1},\qquad (pB-1)^a>2^{64}B^a
$$

show that growth in such a window is equivalent to $A\ge a$. This high-state proof applies to the survivor rows. The other rows use direct iteration. In particular the last row's losses for 3 are measured after returns, not consequences of an assumed high minimum.

**Proved necessary condition, open target.** On any escape, the logarithm of the correction product divided by $h$ tends to zero by averaging terms tending to zero. Thus the lower limit of the cumulative odd fraction is at least $\log_p2$. A uniform strict deficit below this fraction along arbitrarily late prefixes on every putative escape would contradict growth. For a more precise test even at critical density, use the actual signed product above. On a tail above $B$ it suffices to find a prefix with $(p+1/B)^A\le2^h$ to force a return to or below the tail start. An escape has a last occurrence of its tail minimum, from which such a return is impossible. Establishing that condition on every sufficiently high last-minimum candidate is **open**. This is where information about the multiplier and the inherited path must enter. Switching estimates alone provide no such upper bound on $A$. No cycle conclusion follows.

## 6. Finite attempts to break the lemmas

**Computed exactly** by [audit.py](audit.py), with [full output](audit.txt). The finite exceptions are useful checks against overstating the quantifiers.

* **Divisibility.** For $M=4,8,12,16,20$, $p=3,5$, all exponents in $[0,M]$, $r=2$, $c=(1,-1)$, $u\le2^{3M/4}$ and $M\max(X_1,X_2)\le X_0$, solve for $u$ modulo $2^M$. There is at most one in range. At $M=20$ there are still 34,097 and 37,515 hits respectively. For example $4\cdot3^{19}+128-708588$ is divisible by $2^{20}$. No finite cutoff is justified by §1.
* **Sparse corrections.** Enumerate every signed support of size at most two. Invert the iterated recurrence modulo $8^m$, use the least positive representative (zero means $8^m$), and directly replay every step. For $m=4,8,16$ the minima are 56, 159744, 439134411328 at base $9/8$ and 64, 7680, 549755813888 at base $25/8$ with corrections $0,\pm17$. Both violate the putative all-length bound $z_0>8^{3m/4}$ at 4 and 8 and satisfy it at 16, 32 and 64. These are unrestricted auxiliary starts.
* **Triples and comparisons.** Check every odd $x<2^{16}$ per rule against raw decisions and endpoint parity. No discrepancy. For each plus rule lift all 4,096 length-12 words and check 147,456 pairs of length-four windows, including overlaps. No transform failed. Directly replay W49's upper seed 4152473656814142149205822564919416, its lower companion and the original $2y-5$. The gap stays six for 56 rounds and widens to seven on round 57.
* **Ratios.** For every start 1 through 8,192, 13 decisions and lags 1 through 6, all 8,192 words occur per rule. For each rule the 49,152 cases cover 311,920 segments. The periodic cuts, weight identity, telescoping sum and all defined ratios passed. Exactly 302, 1,126 and 13 segment occurrences respectively had both shifted endpoints zero. Dividing in these cases would be an error.
* **Finite bound.** For $b=1,R=2,\eta=1/4$ and $2\le x\le65536$, test $m=\lceil(5/4)\log_2 x\rceil$ using integer powers. Larger lengths cannot decrease discrepancies or increase the minimum. There were 161, 111 and 191 starts satisfying the discrepancy allowance. Their largest all-state minima were 65,535, 61,441 and 54,613 respectively, attained at those starts with $m=20$. For example 65,535 has 16 odds then four evens. These are **lower bounds** on the necessary $K$ for these parameters.

### Reproduction

Run from this directory with Python 3 and assertions enabled. Both scripts use the standard library and integer or rational arithmetic. The text files capture stdout. No external service or large dataset is needed.

```sh
python3 -B audit.py | diff -u audit.txt -
python3 -B growth.py | diff -u growth.txt -
```
