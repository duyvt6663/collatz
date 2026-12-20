# A consecutive return can hide any prescribed finite restart

Write A for the odd row, B for the multiple-of-eight row, and $r_j=b_j/P_j$ for the normalized base. Every lift starts at $(13,27)$ just after the forced A step from $u\equiv9\bmod18$.

**Arbitrary restart.** Given a restarted path $q$, any length $L$ and any integer $b\ge1$, there is an original path $p$ such that its very next launch, at an offset $d>0$, has exactly the row choices of $q$. For $0\le j\le L$ the original ratios satisfy
$$
 0<r_{d+j}<2^{-b}.
$$
All original digits at $d,\ldots,d+L-1$ are zero. Thus every original jump there is smaller than $2^{-b}$. This is [Path.mask](Relaunch/Mask.lean). It allows the original path to depend on the requested window.

**All jumps large on the restart.** We may choose both paths to have infinitely many nonmaximal digits. We can arrange that *every* restarted jump has size at least $1/10$, even while the original jumps in the specified window are arbitrarily small. See [all_odd_hidden](Relaunch/Hidden.lean). This rules out any unqualified transfer of a fixed number of jumps at aligned dates with a fixed positive threshold independent of the offset.

## Choosing the preceding run

Take any $y_0\equiv9\bmod18$ realizing the first $L$ rows of $q$ after its forced A. Such a finite representative exists by the lift construction. Pick $a=1+6m$ so that
$$
 9^b(1+13\cdot3^a)=8^b(y_0+2^{3L+1}z),\qquad z\ge0.
$$
To see why this is always possible, the left side is divisible by eight. Increasing $a$ by $6\cdot2^k$ changes it by a multiple of $2^{k+3}$ with odd quotient. Indeed $3^6-1=8\cdot91$ and each squaring increases the exponent of two in the difference from one by exactly one. Thus one can choose the next binary digit at each stage while retaining every earlier digit. Begin with $a$ large enough that the left side already exceeds the target $8^by_0$. Lifting to precision $3b+3L+1$ proves the displayed identity. See [select_return](Relaunch/SelectA.lean).

Now let $u=1+13\cdot2^a$. Since $a\equiv1\bmod6$, $u$ is odd and divisible by nine. Its initial $a$ A steps end at $1+13\cdot3^a$, followed by exactly $b$ B steps to the odd integer $y=y_0+2^{3L+1}z$. Each A image is $1\bmod3$ and each B image before $y$ is even. Hence $y$ is the next return to $9\bmod18$. After the forced A from $y$ the new coordinate is $x=F(y)=F(y_0)+3\cdot8^L z$.

On the original lift this date is $d=a+b$. Its scale is $27\cdot 3^a9^b$. In fact even the lower bound $27\cdot 3^{a+b}$ exceeds $2^b x$, since
$$
 2^b x \le \tfrac32\,2^b y
 \le21\cdot 3^a(9/4)^b <27\cdot 3^{a+b}.
$$
As the actual coordinate is below the scale, the original base is precisely $x$. See [Path.incoming](Relaunch/Conceal.lean). The multiple $3\cdot 8^Lz$ in the formula for $x$ preserves the next $L$ legal rows, each of which consumes at most three bits. Each uses a zero lift digit, decreasing the original ratio by at least a factor of two. The rest of the original row sequence is chosen to coincide with the full suffix $q$. This arbitrary continuation need not follow the same ordinary integer beyond the verified window.

## The constant-A restart

Choose $q$ with only A rows. Along this restart
$$
 b_j=1+c_jP_j/9,\qquad
 c_j=4,2,1,5,7,8,4,\ldots .
$$
Indeed the digit is $c_j\bmod2$, and $c_{j+1}=(c_j+9d_j)/2$. Consequently the jump is the absolute value of $(9d_j-c_j)/18-2/(3P_j)$. It is at least $1/10$ since $|9d_j-c_j|\ge2$ and $P_j\ge81$ after the first edge. The first jump is $20/81$.

Both paths are eventually A. An all-maximal tail on A would multiply the positive integer $P-b+1$ by $3/2$ forever. An all-zero tail on A would do the same with $b-1$. Neither is possible by divisibility by arbitrarily large powers of two. Thus the examples are qualifying and the original path eventually jumps again. They are **not** permanent counterexamples.

## Reproducible witness

Starting at $u=1{,}889{,}533{,}953=1+901\cdot2^{21}$ gives 21 A rows and four B rows before the next return $y=15{,}096{,}672{,}364{,}689$. This numerical example uses 901 in place of the construction's 13. After the forced A from $y$ the next three original jumps are respectively about $0.006110$, $0.003055$ and $0.001528$. The restarted jumps are $20/81$, $29/243$ and $322/729$. The same three row choices therefore give opposite outcomes at both $1/24$ and $7/100$.

[check_hidden.py](check_hidden.py) checks 1,293 target congruences, including words of length 256, replays 42 of those constructions at full integer precision, checks three further explicit examples and verifies the constant-A identities at 1,024 dates.

## Many consecutive restarts at once

Choose the alternating reading $q=(BA)^\infty$. On every edge write
$$
 11b=cP+v,\qquad
 v=8\text{ on B},\quad v=9\text{ on A}.
$$
Here $c=5$ initially. If $h$ is the digit, the next coefficient satisfies $wc'=c+11h$. The odd scale gives a unique digit, and $1\le c'\le10$. In fact the successive values repeat the list
$$
 5,2,1,7,9,8,4,6,3,10.
$$
The value of $11(r'-r)$ is $c'-c-7/P$ on B and $c'-c-19/(3P)$ on A. All negative differences of coefficients are at most $-1$, and every positive difference is at least two. Thus each jump exceeds $1/11$. [Alternating.lean](Relaunch/Alternating.lean) proves the weaker bound $7/100$ directly, without requiring the ten-term list.

The suffix restarts at every even offset, each time with exactly the same reading $q$. It cannot be eventually maximal. Otherwise $b-P$ would be a signed integer following the alternating rows indefinitely. Starting on B, one pair maps $z$ to $(27z-8)/16$, so $16^n$ would divide $11z-8$ for every $n$, which is impossible for an integer. A maximal original tail would force the restart to have a maximal tail too. Indeed the nonnegative complementary carry $m-1-c_i$ decreases strictly until it is zero under maximal original digits. It then stays zero with maximal restart digits. See `Link.maximal`, where $c_i$ denotes the carry, distinct from the coefficient above.

Now apply `Path.mask` to this $q$ with any $b\ge1$ and length $L$. All the restarts at offsets $d,d+2,d+4,\ldots$ jump on **every** edge available to them in the window $[d,d+L)$. All the original changes there are below $2^{-b}$. This is [`alternating_hidden`](Relaunch/Alternating.lean). It is consistent with delayed transfer because the original offset depends on the requested window, and the original reading must jump infinitely often later.

As an exact finite example, $u=1+13\cdot2^{399691}$ follows $A^{399691}B^2 A(BA)^4$ and then stops at $6\bmod8$. In the final eight legal edges, the four restarts with at least one available edge give $8+6+4+2=20$ jumps above $1/11$. All eight original jumps are below $1/100$. [check_alternating.py](check_alternating.py) verifies the example and a second one stopping at $2\bmod8$.
