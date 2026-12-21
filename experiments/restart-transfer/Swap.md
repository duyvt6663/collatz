# Matching across an exchange or a replacement

The [union of copies](Copies.md) counts windows with a bounded number of unequal rows. Here the finite test reads the **order** of a single exchange. A separate asymptotic test charges a whole replacement by one integer, which may have small factors even when many rows change.

## An exact test at two sites

Write $x_i=F^i(u)$, indexing from $u$ as in [TwoDirections](Relaunch/TwoDirections.lean). Consider $a<b$. At these sites the pairs of rows are AB and BA in either order. Suppose the matching past immediately before the sites has scale divisible by $3^r$, and the matching future immediately after the pairs has width divisible by $2^h$. Either context can be empty. Then $x_b-x_a=3^r k$ for a **positive odd** integer $k$ and

$$
\begin{array}{ll}
3^{r+3}k\equiv-1\pmod{16\cdot 2^h} &\text{if AB comes first},\\
3^{r+3}k\equiv+1\pmod{16\cdot 2^h} &\text{if BA comes first}.
\end{array}
$$

Indeed, the past forces the factor $3^r$ by cancelling powers of two. The two maps are
$F_{AB}(x)=(27x-9)/16$ and $F_{BA}(x)=(27x-8)/16$.
Subtract them and use $2^h\mid x_{b+2}-x_{a+2}$, which follows by cancelling powers of three in the common future.

If $k=3^j$, only BA first is possible and
$$
4\cdot2^h\mid r+3+j.
$$
Powers of three modulo sixteen are $1,3,9,11$, and the order modulo $16\cdot2^h$ is $4\cdot2^h$. For the needed divisibility, start modulo sixteen. If $3^n\equiv1$ at the next modulus, $4\mid n$, so $3^{n/2}\equiv1\pmod8$. In $3^n-1$ the factor $3^{n/2}+1$ contributes just one two. Apply the preceding divisibility to $n/2$.

The exponent condition is sharp on a single finite orbit. For any $q\ge0$, take $j=4\cdot8^q-3$ and $u=8\cdot3^j$. The pairs BA and AB overlap at positions 0 and 1, with gap $3^j$. After BA the value is $(3^{j+3}-1)/2$. Since $3^4-1$ has exactly four factors of two, successive squaring adds one each time, giving exactly $3q+3$ factors of two in that value. Thus both futures share $q$ rows B after the pairs, attaining $h=3q$ and $4\cdot2^h=j+3$. This family changes the input when $q$ changes.

Lean verifies the signed congruence and the power-of-three implication under survival in [Swap](Relaunch/Swap.lean), via `Weighted.SwapAt.exact` and `Weighted.SwapAt.power_order`. Its past test assumes $r\le a$, as in `Match.threes`. The calculation uses only the finite orbit through the matched future.

## Several equal-count replacements

**Written argument for independent review.** Fix a finite set $S$ of primes containing two and three, an integer $s\ge0$, and $0<\epsilon<1$. For $d\ne0$ let $H_S(d)$ be the factor left in $|d|$ after removing every prime of $S$, and set $H_S(0)=1$.

The next result works on two types of trajectories.

* $z_i=x_i$, $\eta=1$, starting above 12.
* The [signed trajectory](Beyond.md) of a finite word, with $\eta=7$, initial value $z_0\equiv10\pmod{27}$ and $w_i z_{i+1}=f_i z_i-\eta\mathbf1_{A_i}$.

Here $w=2,8$ and $f=3,9$ on A, B respectively. Compare two stretches of $L$ rows beginning at $a<b$, possibly overlapping. They agree outside at most $s$ disjoint replacement intervals. In each interval the two replacement words have the **same counts** of A and B. Their lengths and Hamming distances are unrestricted.

Write a word's map as $(mz-\eta C)/v$ with $m$ its scale multiplier and $v$ its width. Composition gives $0\le C\le m-v$. For replacement $i$ use $d_i=C_{i,b}-C_{i,a}$. Denote the common multiplier and width of the full stretches by $M,V$. Write $g=z_b-z_a$. Use $G=1$ in general. If $|g|\le V^B$ for a fixed $B$, one may instead use the largest odd divisor of $|g|$ supported on $S$. Then uniformly for sufficiently large $L$ (depending on $S,s,\epsilon$ and, in the stronger form, $B$),

$$
\boxed{\qquad V^{1-\epsilon}\ \le\ \frac{|g|}{G}\prod_{i=1}^s H_S(d_i).\qquad} \tag{1}
$$

Unused intervals have charge one. Each AB versus BA costs one. So does any replacement with $S$-smooth correction difference. Under the polynomial height hypothesis a common past contributing $3^r$ may be included in $G$.

### Proof

In both models $|g|\ge\eta+1$ for sufficiently long trajectories. In the ordinary case every state is at least 13, so the integer increases by at least two. In the signed case the only initial values of absolute size below 64 are $-44,-17,10,37$. They terminate within four steps. The inputs $-44$ and 10 stop immediately, $37\to52$ stops, and $-17\to-29\to-47\to-74$ stops. From absolute size at least 64 each step moves by at least eight, strictly outward on the same side.

Put $V_i$ equal to the width **before** replacement $i$ and $M_i$ equal to the multiplier **through** it, relative to the start of the stretch. All unchanged parts cancel, giving
$$
Z=M g-\eta\sum_i V_i(M/M_i)d_i
   =V(z_{b+L}-z_{a+L}).
$$
The whole correction difference has absolute value at most $M-V$, so $|Z|\ge M$.

Assume failure along an unbounded sequence of lengths. The displayed sum has at most $s+1$ integer coordinates. Since $M\le V^2$, every coordinate is bounded by a fixed power of $V$. Indeed in the case $G=1$ failure gives $|g|<V$, and in the stronger version the height hypothesis suffices.

Use a rational subspace of least dimension containing infinitely many vectors, and coordinate projections forming a basis of its dual. On this subsequence write $Z$ as a fixed rational linear combination of the projected coordinates. One coordinate with nonzero coefficient has absolute value at least a fixed positive constant times $M$. Pass to a subsequence fixing it.

Use coordinate forms at infinity and $S$, replacing this large coordinate by $Z$ at two. These systems are independent. Each untouched coordinate contributes its $S$-free part to the product of local absolute values. Replacing the chosen coordinate contributes a factor $|Z|_2\le1/V$ and loses its own two-adic factor. If that coordinate is $Mg$, dropping its two-adic factor leaves at most $|g|/G$ after the other places. If it comes from a replacement, its two-adic valuation is bounded. Indeed, two distinct equal-count words have
$$
\nu_2(C_{i,b}-C_{i,a})=\log_2 v_{\rm common},
$$
where $v_{\rm common}$ is the width of their maximal common prefix. Strip that prefix. Of the remaining words one begins with A and has odd correction, the other begins with B and has even correction. Moreover, the large-coordinate hypothesis forces both the preceding stretch and this common prefix to have bounded length. After division by $M$, the absolute value of the coordinate is at most $\eta(8/9)^t$, where $t$ is the total number of rows before the first mismatch in that replacement. This follows by stripping the prefix and using $|C_{i,b}-C_{i,a}|\le m$ on the remainders.

Thus the full product is
$$
\ll \frac{|g|}{GV}\prod_i H_S(d_i)<V^{-\epsilon}.
$$
Dimension one contradicts the product formula. In larger dimension the polynomial height bound permits [Schlickewei's Subspace Theorem, Bilu Theorem 2.3](https://smf.emath.fr/sites/default/files/2025-03/AST317__sample.pdf#page=5), exactly as in [Pieces](Pieces.md). The projected vectors lie in finitely many proper rational subspaces, contradicting minimality. This argument provides no effective length threshold.

### Consequences and comparison

For a signed trajectory supplied by a word whose last jump is $J$, the earlier height bound gives
$|g|\le |z_b|\le1512 W_J M_b^{\rm pre}/W_b$, where $M_b^{\rm pre},W_b$ are the multiplier and width before position $b$. Using (1) without removing $G$ gives
$$
W_J\ \ge\ \frac{V^{1-\epsilon} W_b}{1512 M_b^{\rm pre}\prod_i H_S(d_i)}.
$$
For a fixed number of adjacent exchanges alone the asymptotic copy-union argument already covers the changed rows. The new finite congruence has no lower threshold on length, and (1) can instead use one replacement containing linearly many unequal rows.

For a concrete distinction take even $L$ and all balanced length-$L$ words, with $M=3^{3L/2}$ and $V=2^{2L}$. Group the words by $C\bmod Q$, with $Q$ the smallest power of five at least $2^{0.8L}$. Cauchy–Schwarz gives at least $2^{1.2L-o(L)}$ ordered pairs in common classes. Among **all** binary words of length $2L$ fewer than $2^{1.18L}$ have any two distinct length-$\lceil0.85L\rceil$ windows differing in at most $\lfloor0.001L\rfloor$ positions, for large $L$. Indeed one chooses the two starts, the mismatch set and all rows except the later window, which is reconstructed left to right even for an overlap. There are at most $(2L)^2 2^{1.15L}\sum_{j\le0.001L}\binom Lj$ choices, and the sum is at most $2^{0.012L}$ for large $L$.

Choose a pair outside this exceptional set and concatenate it. The two halves differ in linearly many places. With $5\in S$, their nonzero correction difference costs at most $M/Q$. The signed bound with $b=L$ yields
$$
W_J\ \ge\ \frac{V^{2-\epsilon}Q}{1512 M^2}
\ \ge\ \frac{2^{(4.8-3\log_2 3-2\epsilon)L}}{1512}.
$$
The exponent is positive for $\epsilon=0.01$. Thus a single replacement can force exponentially large last-jump width with no bounded-mismatch copy even of length $\lceil0.85L\rceil$. Shorter windows could still contribute to a copy-union argument. This example distinguishes the local hypotheses without claiming the two tests are globally incomparable.

Neither test establishes the necessary patterns on every proposed integer orbit.


[check_swap.py](check_swap.py) verifies the finite tests on 78,848 swapped pairs across all 8,192 words of length 13, five sharp power gaps and 2,000 comparisons with several replacements. Each tested pair of stretches lies on one integer orbit prefix. The script tests the correction identity and valuations, not the ineffective asymptotic threshold.
