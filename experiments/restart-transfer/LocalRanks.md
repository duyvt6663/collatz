# A limitation on local descent for the one-fifth tree

The [one-fifth reduction](Fifth.md) leaves the problem of ruling out one start $3k$ with arbitrarily long legal paths. Can a finite list of local formulas prove termination by a decreasing rank? The following obstruction uses only **finite paths that actually stop**. It leaves the all-budget question open.

## The part checked in Lean

Start [the progression tree](Relaunch/Tree.lean) at $(x,s,r)=(3,3,K)$, representing $x+st$ for $0\le t<r$. The rules are A on odd $x$, sending it to $(3x-1)/2$, and B on $8\mid x$, sending it to $9x/8$. The stride $s$ is multiplied by $3$ or $9$. A singleton has $r=1$.

* [Singletons](Relaunch/Singletons.lean) proves that for any $N$ and residue $u$ there are actual reachable singleton cells with arbitrarily large $s$ and
  $$
  24x=27+13s,\qquad x\equiv u\pmod{8^N}.
  $$
  Thus every fixed number of low octal digits along any input path can be copied.
* [PairCells](Relaunch/PairCells.lean) realizes any number $R$ of consecutive BA blocks from such a singleton, with immediate failure at $x_R\equiv2\pmod4$. At every boundary before failure, $x_i\equiv8\pmod{16}$, $16x_{i+1}=27x_i-8$ and $s_i=27^i s$. Both coordinates increase, and
  $$
  264\cdot16^i x_i=192\cdot16^i+105\cdot27^i+143s_i.
  $$
* [LocalRanks](Relaunch/LocalRanks.lean) allows finitely many tests into a common preorder. For each test require that for every sufficiently late pair of fixed indices $i<j$, all sufficiently large initial scales on this line with legal BA steps through $j$ give nondecreasing values from $i$ to $j$. Coordinatewise monotone tests qualify. Then there is an arbitrarily long interior interval where **all** these tests are nondecreasing. Given $m$ tests, every choice of $m+1$ increasing sites in that interval and every assignment of tests to those sites have two sites using the same test with nondecreasing value.

The last statement allows the sites and tests to be chosen after seeing the path. It rules out strict descent at every BA boundary, and also a rule requiring a lower rank within a uniformly bounded number of BA blocks at each boundary. Iterate the rule $m$ times inside an interval long enough. Transitivity would give strict decrease between the repeated labels.

Here is the construction. Take $L=1+6a$ and $3K=1+13\cdot2^L$. The last input in the root progression follows $A^L$ to $1+13\cdot3^L$, a multiple of eight. After B, the consumed width $8\cdot2^L$ exceeds $K$, so the progression is a singleton with
$$
 x=9(1+39\cdot729^a)/8,\qquad s=27\cdot3^L.
$$
Since $\nu_2(729^{2^j}-1)=j+3$ by successive squaring, changing $a$ by $2^j$ flips bit $j$ of $x$ and preserves lower bits. This realizes every finite residue with arbitrarily large $L$. Taking $11x-8\equiv 2\cdot16^R\bmod 4\cdot16^R$ produces the stated BA chain.

## A wider obstruction, proved here on paper

Suppose a rank on every reachable singleton is a fixed-length lexicographic tuple of natural numbers. At each site select one of finitely many formulas. Selection is unrestricted and can use the history or the root bound. Each coordinate must be an **exact rational function** over $\mathbb Q$ of
$$
 x,\ s,\ \nu_2(P(x,s)),\ \nu_3(P(x,s))
$$
for any fixed finite list of nonzero integral polynomials $P$. Each expression used must be defined and give a natural number. Any fixed convention for valuations at zero is harmless. Add the dummy polynomial $1$ if the list is empty. In the estimates we use $\nu_p(0)=+\infty$ and discard exceptional sites before evaluating formulas.

**Claim.** No such rank can guarantee a strictly lower rank somewhere in the next $D$ individual legal steps for fixed $D\ge1$ whenever that many steps are available. This includes arbitrary piecewise polynomial tests with discontinuous guards. The result holds even if one ignores a fixed number of steps at either end.

### 1. Choose a block that avoids the specified roots

Use $U=BA^h$ for $h\ge1$. Write
$$
 f=9\cdot3^h,\quad w=8\cdot2^h,\quad
 \gamma=\frac{8(3^h-2^h)}{f-w}.
$$
At block boundaries $x_i=\gamma+(f/w)^i(x-\gamma)$ and $s_i=f^i s$. Any prescribed $U^R$ followed by failure is attainable by the singleton construction. Pull the residue $2\bmod4$ back along each row $z\mapsto (Fz-c)/W$ by replacing $r\bmod M$ by $(Wr+c)F^{-1}\bmod WM$. This forces both legality and the required output.

The phases of a block are the boundary and the sites after $BA^j$ for $0\le j<h$. At the formal fixed point their values are
$$
 \gamma_j=1-\frac{2^{h-j}3^j}{f-w}\qquad(0\le j\le h),
$$
where $j=h$ denotes the boundary. These rationals are distinct over *all* pairs $(h,j)$ since the valuations of $1-\gamma_j$ at two and three are $h-j$ and $j$. Write each $P(X,S)=S^k Q(X,S)$ with $Q(X,0)\ne0$ as a polynomial. Choose $h$ so that every $Q(\gamma_j,0)\ne0$. Only finitely many $h$ are forbidden.

For a fixed phase, let $F,W$ be the products of row numerators and widths from the boundary to that phase, both one at the boundary. Its site $(X,S)$ in block $i$ satisfies
$$
 S=Ff^i s=3^V,\quad V=L+3+\log_3 F+(h+2)i,\qquad
 X=a_i S+b_i,
$$
$$
 a_i=\frac{13}{24Ww^i},\qquad
 b_i=\gamma_j+\frac FW(9/8-\gamma)(f/w)^i.
$$
In particular $a_i$ decreases to zero and $b_i$ tends to positive infinity.

### 2. Control the valuation data

The differences $x_i-\gamma$ have 3-adic valuation at least $(h+2)i$ by the forward formula and 2-adic valuation at least $(h+3)(R-i)$ by the backward formula from $x_R$. The denominator $f-w$ is prime to both primes. Passing to a phase multiplies differences by $F/W$. Thus sufficiently far from the left end,
$$
 \nu_3(P(X,S))=kV+\nu_3(Q(\gamma_j,0)).
$$
Sufficiently far from the right end, $X\equiv\gamma_j\bmod2^N$ for any fixed $N$.

In any $T$ consecutive blocks, fix a phase and set $H(S)=P(\gamma_j,S)$, of degree $d$ with leading coefficient $c\ne0$. At the $T$ strides $S_i$ the pairwise differences have 2-adic valuation at most
$$
 M=2+\nu_2(h+2)+\lfloor\log_2 T\rfloor
$$
by factoring $3^n-1$ through successive squarings, with $n=(h+2)|i-i'|$. Put $N=1+\nu_2(c)+dM$. At most $d$ of these strides can have $\nu_2(H(S_i))\ge N$. Otherwise Lagrange interpolation on $d+1$ of them gives
$$
 c=\sum_i H(S_i)\Big/\prod_{\ell\ne i}(S_i-S_\ell)
$$
with each summand of valuation greater than $\nu_2(c)$, impossible. Take the maximum $N$ across all phases and polynomials and allow enough room on the right. Outside a bounded number of exceptional sites every 2-adic valuation is below $N=O(1+\log T)$. The exceptional count is bounded by the sum of the degrees, independently of $T,L$ and the starting block.

### 3. Compare repeated formulas

Freeze the phase, the formula and these bounded 2-adic valuations. Substitution gives a rational function in $X,S,V$ for each coordinate. Identically undefined expressions cannot be used. We show that for all sufficiently late fixed $i<i'$ and then all sufficiently large $L$, any coordinate defined and natural at both sites is nondecreasing between them.

Write the coordinate in reduced form $A/B$. First suppose $B$ depends on $X$ or $S$. For all sufficiently late lines $X=a_i S+b_i$, the specialized denominator has positive degree in $S$ over $\mathbb Q(V)$, since its highest homogeneous part in $(X,S)$ vanishes at only finitely many slopes. Also the specialized polynomials are coprime there. Indeed, over the algebraic closure of $\mathbb Q(V)$ their original common zeros form a finite set. Clearing denominators in the univariate Bézout identity first in $X$ and then in $S$ confines both coordinates to finite root sets. No single point lies on infinitely many of these lines. Two such lines intersect at a rational point, and their slopes tend to zero while their intercepts diverge.

Now divide in $S$ over $\mathbb Q(V)$. At $S=3^V$ the quotient has denominator bounded by a polynomial in $V$ after clearing its finitely many coefficient denominators. The proper remainder fraction has magnitude at most a polynomial in $V$ times $3^{-V}$ and is eventually nonzero, by dominance of its highest power of $S$. This nonzero correction is eventually smaller than the reciprocal of the denominator bound, precluding integer values for large $V$.

Otherwise the expression is polynomial in $X,S$ over $\mathbb Q(V)$. If it depends only on $V$, ordinary polynomial division gives eventual nonintegrality or a polynomial, which is eventually increasing, constant or negative. In positive total degree $d$, among the coefficients of degree $d$ let $e$ be the largest growth exponent at $V=\infty$ (numerator degree minus denominator degree). Their leading constants for exponent $e$ give a nonzero polynomial $C(z)$ on setting $(X,S)=(z,1)$. For fixed late $i$ the coordinate divided by $3^{dL}L^e$ tends as $L\to\infty$ to
$$
 (27F)^d f^{di} C(a_i).
$$
If $q$ is the least power in $C$, these nonzero limits have eventual constant sign and successive ratio tending to $f^d/w^q>1$, since $q\le d$ and $f>w$. Negative values cannot be used. Positive ones force strict increase. This proves the comparison.

### 4. Take the interval before choosing the scale

For fixed $h$ there are at most $O((1+\log T)^p)$ labels consisting of phase, formula and bounded 2-adic data, where $p$ counts the valuation inputs. Choose $T$ large enough that a chain of moves of lengths $1$ to $D$ crossing the interval visits more sites than the number of labels plus the exceptional count. Then choose the starting block sufficiently late for all these finitely many comparisons, choose $R$ with enough right margin, and finally choose $L$ sufficiently large for every pair in the interval using the prescribed residue. Two nonexceptional visited sites have the same label. All coordinates are nondecreasing between them, contradicting strict descent.

The [extension to additional primes](OtherPrimes.md) permits any finite list of fixed primes.

## Scope

A single repeating word would miss an important loophole. On BA blocks $\nu_2(11x-8)$ drops by four, even though $\nu_2(x)=3$ at every initial boundary. Choosing the block after the finite valuation list is specified avoids that loophole. The proof leaves open grouping entire runs of unbounded length, using other unbounded carry information, using $K$ numerically in a formula, or allowing floor division by variable denominators. It imposes no obstruction to a proof that only concerns hypothetical infinite paths or one that first proves extra global constraints excluding these finite examples.

[Exact checks](check_singletons.py) exercise the residue lift, full integer trajectories, distinct fixed phases and the interpolation bound. They supplement the written proof. The Lean files cover the first section.
