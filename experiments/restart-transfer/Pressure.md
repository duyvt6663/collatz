# Counting arrivals at one fixed odd target within a logarithmic time window

**Written proof with a finite integer certificate, for independent review.** Take the shortcut step $T_1$ from [the fixed statements](../../Collatz/Statements.lean), with odd rule $(3n+1)/2$. Fix $0<\epsilon\le1$, and set
$$
 I_Y=\{Y<z\le(1+\epsilon)Y:z\equiv535\pmod{576}\}.
$$
For any fixed **odd** target $a$ prime to three, all sufficiently large $Y$ have the following counts of distinct $z\in I_Y$ by time of **first** visit to $a$. Constants may depend on $a,\epsilon$.

| First visit, in units of $\log_2 Y$ | Lower bound | Exponent |
|---|---|---|
| $[2.02,3.44]$ | $\gg Y^{46447/57000}$ | $0.814859\ldots$ |
| $[2.26,26]$ | $\gg Y^{2113/2384}$ | $0.886325\ldots$ |
| $[1.985,3.17]$ | $\gg Y^{9017/11250}$ | $0.801511\ldots$ |

In particular a single ordinary Collatz failure forces these lower bounds on **failures** in the indicated class, including in the case of a nontrivial cycle. Take for $a$ the first odd state prime to three on its orbit. A predecessor of this $a$ must also fail because the only odd state after reaching one is one itself.

One may restrict the search for failures to starts visiting some integer at most $M(Y)$ in the indicated window, for **any** function $M(Y)\to\infty$. For instance it suffices to bound the number of failures in this subset by $O(Y^{0.81})$ along unbounded $Y$ using the first window, $O(Y^{0.88})$ using the second or $O(Y^{0.8})$ using the third. The proof below gives no such upper bound. All paths counted may be required, outside a bounded initial and final number of steps, to use exponents at most 64 between odd states.

The argument uses the inverse tree and the nonperiodic seed trick of [N4410](https://research-crafter.com/p/collatz/map?step=N4410), with separate lower and upper weights that depend on elapsed time. The proof of the exponents here uses the standalone certificate below and the integer placement construction of [N4435](Local.md). It does not require a previous lower bound for the number of predecessors.

## The finite inequalities

Write $v$ for an odd positive integer prime to three. The odd predecessors prime to three are
$$
 u_j=(2^jv-1)/3,\qquad j\ge1,\quad 2^jv\equiv1\pmod3,\quad 2^jv\not\equiv1\pmod9 .
$$
Going from $u_j$ to $v$ costs precisely $j$ shortcut steps. For each line of the next table, $w$ is a different positive integer weight on the units modulo $m=3^k$, extended by zero on multiples of three.

| Bound | $k$ | $s$ | $d$ | Minimum integer slack |
|---|---:|---:|---:|---:|
| upper | 10 | 0 | 0.416 | 58,648,454,245,629 |
| lower | 14 | 0.547 | 0.132 | 6,863,736,101,281 |
| lower | 15 | 0.875 | 0.005 | 78,327,678,674 |
| upper | 14 | 0.200 | 0.303 | 122,689,372,641,502 |
| lower | 15 | 0.468 | 0.168 | 2,482,070,355,403 |

For lower lines the certified inequality is
$$
 w(v)\le\sum_{j\le64}3^s 2^{-(s+d)j}w(u_j). \tag{1}
$$
Only legal predecessors occur. Upper lines reverse (1), **even summing over all positive $j$**, with right side at most $(1-136/2^{30})w(v)$.

Here are the exact verification rules. Put $D=2^{30}$. Round $D3^s2^{-(s+d)j}$ down for a lower line and up for an upper line. The [Python driver](check_pressure.py) performs the comparisons by raising to the thousandth power. Given these coefficients $c_j$, the [C++17 checker](pressure.cpp) produces candidate weights by iteration, then independently checks **every** unit $v\bmod 3m$ against the integer inequality comparing $Dw(v)$ to $\sum_{j\le64}c_j w(u_j)$. The factor of three in the modulus allows the division by three. The first legal parity is $j=1$ or $2$ and successive candidates satisfy $u_{j+2}=4u_j+1$. A weight of zero implements the exclusion of multiples of three. The search iteration need not converge. Only the direct verification is used. The bounds $0\le w<D$ and $\sum c_j<16D$ prevent overflow of a 64-bit unsigned sum.

For each upper line the checked slack is at least $200\max w$. Both satisfy $3^s<2$, $2^{-(s+d)}<3/4$ and $65(s+d)>27$. Thus the omitted terms cost at most
$$
 D\cdot2\cdot2^{-27}\cdot4\max w=64\max w
$$
in the same integer units. This proves the stated strict inequality.

## Turning the weights into bounds on arrival times

Choose a fixed nonperiodic odd $r\ge5$ prime to three reaching $a$. Indeed infinitely many $j$ satisfy $2^ja\equiv4\pmod9$, giving an unbounded family of odd predecessors prime to three. Only finitely many of them could be periodic, since a periodic predecessor places $a$ on its own cycle.

Take $X$ large, start at $r$, and expand all legal children with $1\le j\le64$ while $2^{64}v\le3X$. Stop at first crossing of this threshold on each branch. The tree is finite. Every vertex is below $X$, and a coincidence between unequal depths in odd steps would make $r$ periodic. At equal depth the forward odd path is deterministic. In particular a vertex occurs at most once. All internal vertices have children by (1). The leaves $v$ satisfy $3X/2^{64}<v<X$. Write $t_v$ for the sum of the exponents on the branch. It is the time in shortcut steps from $v$ to $r$.

For a lower line, charge a vertex $v$ the mass $w(v)v^{-s}2^{-dt_v}$. Since $u_j<2^jv/3$, (1) makes the total mass nondecreasing on expansion. Hence
$$
 \sum_{v\text{ leaf}}2^{-dt_v}\gg X^s . \tag{2}
$$

For an upper line $(s_+,d_+)$, replacing the formal size $2^jv/3$ by $u_j$ increases child mass by the factor
$$
 (1-1/(2^jv))^{-s_+}\le (1-1/(2v))^{-1}.
$$
For $v\ge D$ the slack in (1) absorbs this factor. For $v<D$ multiply each descendant mass by $(1-1/(2v))^{s_+}$ for this small parent. The resulting total never increases. On each simple branch, restoring the original mass costs a factor at most
$$
 \prod_{v=1}^{D-1}(1-1/(2v))^{-s_+}
 \le \prod_{v=1}^{D-1}(1+1/v)^{s_+}=D^{s_+}\le64 .
$$
This proves
$$
 \sum_{v\text{ leaf}}2^{-d_+t_v}\ll X^{s_+} . \tag{3}
$$
The same argument applies to any finite inverse tree on odd states prime to three with no repeated vertex along a branch and all leaves below $X$, even without a bound on $j$.

Use $(s_+,d_+)=(0.200,0.303)$. Fix $A<(s-s_+)/(d_+-d)$ and $B>(1-s)/d$. The leaves with $t_v<A\log_2 X$ contribute at most $O(X^{s_++A(d_+-d)})=o(X^s)$ to (2) by (3). Those with $t_v>B\log_2 X$ contribute at most $X^{1-Bd}=o(X^s)$ because there are at most $X$ leaves. For the remaining $N$ leaves, Hölder gives
$$
 X^s\ll \sum 2^{-dt_v}
 \le N^{1-d/d_+}\left(\sum 2^{-d_+t_v}\right)^{d/d_+}
 \ll N^{1-d/d_+}X^{s_+d/d_+}.
$$
Thus $N\gg X^{(sd_+-s_+d)/(d_+-d)}$. The three lower lines give precisely the exponents displayed above. The admissible boundary values $(A_{\max},B_{\min})$ are $(347/171,151/44)$, $(675/298,25)$ and $(268/135,19/6)$. Take $A$ slightly above and $B$ slightly below the respective endpoints of each stated window. Pairing the first upper line with each of the first two lower lines also works if no lower cutoff on time is imposed. This gives $7111/8875$ and $364/411$, respectively.

## Placing the starts in the exact class

Use [the bounded-multiplicity placement proof](Local.md) with its word $P=\mathrm A$, $K=\lceil(Y+5)/4\rceil$ and relative width $\epsilon/2$. Take $X=\lfloor c_\epsilon Y\rfloor$ with $c_\epsilon>0$ sufficiently small to put every leaf inside the placement input range. The output $z\in I_Y$ reaches its input leaf because this leaf is already odd and prime to three. Only boundedly many leaves can give the same $z$.

This placement takes only $O_\epsilon(1)$ shortcut steps here. The leaf lies between two fixed positive multiples of $Y$. The first two exponents in the placement proof are at most six, so its intermediate $w$ is still between fixed positive multiples of $Y$. The number of further adjustments and the power $H$ there are consequently bounded. With boundedly many steps starting at $z>Y$, all states before the leaf exceed $a$ for sufficiently large $Y$. Nor can the path from the leaf to $r$ have met $a$ before $r$, since $r$ reaches $a$ and is nonperiodic. The extra time from $r$ to its first visit to $a$ is fixed. Finally $\log_2 X=\log_2 Y+O_\epsilon(1)$, so the slack in all three time windows absorbs these bounded shifts.
