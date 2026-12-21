# A gap below one fifth, apart from specific trajectories

**Written proof for review.** Take the weighted-sum test of [N4293](Irregular.md) on $n\ge32$ rows beginning with B. Put $Q=4T$, assume $H\ge1$ and $(15(n+1)+54)H<T$, and write $B_*$ for the budget, so $HW_n\le B_* M_n$. The residues satisfy
$$
 f_i r_i\equiv w_i r_{i+1}+\delta_i\pmod Q,
 \qquad(w,f,\delta)=(2,3,1)\text{ on A},\ (8,9,0)\text{ on B}.
$$
Let $P$ count the choices $c_i\in\{0,1,2,3,4\}$ with score residue in $[1,H]$.

**Claim.** If
$$
 7P>5^{n+1},
$$
at least one of the following holds.

1. The word is $\mathrm B\mathrm A^{n-1}$.
2. A positive ordinary integer between $2$ and $1+B_*/3$ reads either the first or the last $n-1$ rows. At most one endpoint row is omitted.
3. There is a trajectory $Y_0,\ldots,Y_n$ of positive integers for the map $G$ given by
   $$
    G(Y)=(3Y-5)/2 \quad(Y\text{ odd}),\qquad G(Y)=9Y/8\quad(8\mid Y),
   $$
   reading the entire word, with $5\nmid Y_0$, $8\mid Y_0$, and
   $$
    8\le Y_0\le\frac{40}{9} + \frac{5B_*}{7-6(2/3)^n}.
   $$
   This last alternative requires $5\nmid T$.

**Finite consequence.** For $B_*\le3\cdot2^{70}$ and $n\ge104$ only case 1 can occur, by the computational checks below.

Thus a density tending to $1/5$ cannot arise from an arbitrary collection of modular coincidences. Apart from the explicit fixed-point suffix, arbitrarily long examples at a fixed budget give one ordinary survivor or one survivor of $G$ with denominator five. The latter means that $Y_i/5$ satisfies the affine equations for the original rows, while its sites are nonintegral. Neither type of survivor is established here.

## From four choices to a rational trajectory

Fix an edge $i$. Some fiber with all coefficients other than $c_i,c_{i+1}$ fixed contains at least four passing choices, since $3/25<1/7$. For the difference of two choices within this fiber, write $a,b$ for their coefficient differences and $s$ for the difference of their score residues. With $D=wa+fb$ the row congruence gives
$$
 D r_i\equiv w s+\delta b,\qquad D r_{i+1}\equiv f s-\delta a\pmod Q.
$$
There is a pair with $D\ne0$. Among the 25 pairs of digits, $w c_i+f c_{i+1}$ has multiplicity at most two on A and one on B. In particular the largest spread on B within four choices is at least three.

Each congruence has the form $D r_j\equiv R\pmod Q$ with $|D|\le68$ and $|R|\le9H$. At the same site, even when the congruences come from different fibers or edges, $D'R-DR'$ is a multiple of $Q$ of magnitude at most $1224H<Q$. Thus every ratio $R/D$ with $D\ne0$ equals the same rational $y_j$. Using a pair of maximal spread gives $|y_j|\le4H$ on A and $|y_j|\le3H$ on B. At site zero we even have $|y_0|\le8H/3$. Here $|s|\le H-1$. Using the same pair for both sites of a row yields the exact relation
$$
 f_i y_i=w_i y_{i+1}+\delta_i.
$$

Let $\rho_j=(r_j-y_j)/Q$ modulo one, of reduced denominator $d_j$, taking $d_j=1$ for zero. Thus $f_i\rho_i=w_i\rho_{i+1}$ modulo one. Both denominators on each edge divide every difference $D$ from its four choices. Consequently four digit pairs share one value of $w c_i+f c_{i+1}$ modulo each denominator. Checking the 25 pairs gives the following complete lists.

| Row | Possible denominators at either endpoint |
| --- | --- |
| A | $1,2,3,4,5,6,7,8,9$ |
| B | $1,2,3,4,5,6,7,8,9,12,17$ |

Only integers up to 68 need checking since some $D$ is nonzero. The enumeration is reproduced by [check_stability.py](check_stability.py).

## Which denominators can persist?

The part of $d_j$ coprime to six is constant, since the multipliers and widths use only two and three. It is $1,5,7$ or $17$.

* If it is 17, all denominators are 17, all rows are B and consecutive phases are negatives modulo one. In any four consecutive coordinates with all others fixed, passing choices must have the same total phase. Indeed their score differences after subtracting the contribution of the $y_j$ have absolute value at most $65H<Q/17$. The multiplicity of a value of $a-b+c-d\pmod{17}$ on four digits is at most 85. The possible integer values are $-8$ to $8$, and the maximum is $1^2+2^2+3^2+4^2+5^2+4^2+3^2+2^2+1^2=85$. Thus $P/5^{n+1}\le85/625<1/7$.
* If it is 5 or 7, all denominators equal that prime.
* If it is 1, the first B removes the entire power of three in the denominator, because it is at most nine. The 3-part stays trivial thereafter. Once nontrivial the 2-part strictly increases at every step. Thus $d_0$ is $1,3$ or $9$, and all subsequent denominators divide eight, with $d_i\mid4$ for $1\le i<n$. Moreover $d_0d_n\le12$. To see this, fix the interior digits and vary just the endpoints. Passing choices have the same total phase because the difference after subtracting the rational contributions has magnitude at most $(1+4(8/3+4))H<Q/72$. The endpoint denominators are coprime, so each endpoint digit is fixed modulo its own denominator. If $d_0d_n>12$, at most $\lceil 5/d_0\rceil\lceil 5/d_n\rceil\le3$ endpoint pairs pass, contradicting the density.

In particular all phase denominators now divide a single integer at most twelve. If $y_0\le0$, then all $y_i\le0$ and $|y_{i+1}|\ge(9/8)|y_i|$. Thus $\sum|y_i|\le9|y_n|\le36H$. Any passing score $s$ would have $0<s-\sum c_i y_i\le145H<Q/12$, impossible because this difference is $Q$ times a rational with denominator at most twelve.

In the case coprime part one, $y_1,\ldots,y_{n-1}$ are integers because $4\mid Q$. Also $y_1>0$. If $y_1=1$, every remaining row is A. A B row would give $9/8$, impossible even at the terminal site where $2y_n$ is integral. This gives case 1. Otherwise $y_1\ge2$ and all sites are above one, since $y_0=8y_1/9$. If $y_n$ is integral, the last $n-1$ rows are ordinary. If it is nonintegral, $d_n=8$ because $4\mid Q$. Now $d_0d_n\le12$ forces $d_0=1$. Thus $y_0$ is integral and the first $n-1$ rows are ordinary.

The growth bound used below follows by multiplying $w_i(y_{i+1}-1)\ge f_i(y_i-1)$ after the first B.
$$
 y_n-1\ge\frac{M_n}{W_n}\left(y_0-\frac89\right)
 =\frac{M_n}{W_n}\frac89(y_1-1).
$$
In particular $4H\ge y_n-1\ge(9/8)^{n-1}\ge n$ since $n\ge32$. Also $\sum y_i\le n+1+9(y_n-1)\le n+36H$. Therefore for any passing score residue $s$,
$$
 \left|s-\sum c_i y_i\right|\le145H+4n\le161H<Q/12.
$$
This forces equality, since the phases have a common denominator at most twelve.

## Height from the last seven digits

Whenever $y_i>1$ and every passing choice has $s=\sum c_i y_i$, its last seven coordinates satisfy
$$
 H\ge y_n\sum_{j=0}^6 c_{n-j}(2/3)^j,
$$
because each slope is at most $3/2$. Exactly 9,766 of the $5^7=78,125$ possible last digits have weighted sum strictly below $27/8$, by the integer enumeration in [check_stability.py](check_stability.py). This is less than one seventh. Hence $H\ge(27/8)y_n$. The budget and growth bound imply $y_1\le1+B_*/3$. Since $y_0<y_1$, this gives the asserted height for either endpoint choice.

## Separating seven from five

For the remaining common denominator $p=5$ or $7$, each $p y_i$ is integral. The first B implies $8\mid p y_0$, so $y_0\ge8/p>1$. Hence $\sum y_i\le n+1+9(y_n-1)\le n+36H$. For any passing score $s$,
$$
 \left|s-\sum c_i y_i\right|\le145H+4n<Q/7.
$$
Thus every passing choice has zero phase sum modulo one and $s=\sum c_i y_i$ exactly.

For $p=7$ write $\rho_i=k_i/7$ with $7\nmid k_i$. The row equations give $k_{i+1}\equiv-2k_i$ on A and $k_{i+1}\equiv2k_i$ on B modulo seven. **The counts of the seven possible phase sums differ by at most one.** To see this, count sums using convolution on residues modulo seven. The multiset $\{0,k_i,2k_i,3k_i,4k_i\}$ is the full set of residues minus the pair $\{5k_i,6k_i\}$. Expand the convolution over all sites. Any term containing a full set of residues contributes a constant across residues. The remaining term is, up to sign, the convolution of the pairs alone. Each pair is a translate of $\{0,2^i k_0\}$, since changing the sign of a two-point difference merely translates the pair. Thus the pair sums, up to translation and multiplication by the unit $k_0$, are the ordinary binary sums $0,1,\ldots,2^{n+1}-1$, each once. Their counts modulo seven differ by at most one, proving the assertion.

There are at most $\lceil5^{n+1}/7\rceil$ zero-phase choices. One of them is empty, giving $P\le\lfloor5^{n+1}/7\rfloor$, contrary to the strict count hypothesis.

For $p=5$, if $5\mid T$ then all $y_i$ are integers and the same seven-digit estimate gives case 2. Otherwise $Y_i=5y_i$ are integers prime to five and satisfy the stated $G$ equations. To get the sharper height estimate, the zero phase condition determines $c_0$ uniquely given $c_1,\ldots,c_n$. Therefore the sum $S=\sum_{i=1}^n c_i y_i$ under uniformly chosen tail digits satisfies $\Pr(S\le H)>5/7$. It is symmetric about $\mu=2\sum_{i=1}^n y_i$. At most $2/5$ of its mass lies strictly between $\mu-y_n$ and $\mu+y_n$, by fixing all digits except the last. Symmetry gives $\Pr(S<\mu+y_n)\le7/10<5/7$. Hence
$$
 H\ge\mu+y_n\ge (7-6(2/3)^n)y_n,
$$
using $y_i\ge(2/3)^{n-i}y_n$. The budget and growth bound give case 3.

## A single accepted slope removes the exceptions

Use the integer slope from [N4293](Unit.md),
$$
 \Lambda(c)=\sum_{i=0}^n c_i M_i W_n/W_i .
$$
**If even one passing choice has $\gcd(\Lambda(c),30)=1$, the entire word has an ordinary realization starting at $2\le y_0\le1+B_*/3$.** The strict density hypothesis above still applies.

In all cases the accepted phase sum vanishes. This includes the fixed-point case $y_0=8/9$, $y_1=\cdots=y_n=1$, where $H+4(n+1)<Q/12$ gives the same conclusion. If the common denominator is five, we have $\rho_i=(M_i/W_i)\rho_0$ modulo one, interpreting division by powers of two in the order-five group. Multiplication by $W_n$ shows $5\mid\Lambda(c)$ for every passing choice. In particular one accepted slope prime to five rules out this obstruction for any $T$.

In the remaining case, if $3\mid d_0$, then $3\mid c_0$ because all later phase denominators are powers of two. Hence $3\mid\Lambda(c)$. If $2\mid d_n$, the last phase has strictly higher power of two in its denominator than every earlier one, so $c_n$ is even. Thus $2\mid\Lambda(c)$. The coprimality condition forces $d_0=d_n=1$, and hence all phases vanish. All sites are integers and $y_0$ is a positive multiple of eight. The preceding height bound applies.

Conversely, on an ordinary trajectory with all nonempty choices passing, take $c_n=1$, $c_0$ either one or two, and all other digits zero. Both slopes are odd and prime to three. They differ by $W_n$, so at least one is prime to five as well.

There is also an obstruction to the exact equalities in N4293. For a genuine denominator-five trajectory, $W_iY_i=M_iY_0-5C_i$ with $C_i$ integral by composition. Thus $\sum b_iY_i=0$ forces $5\mid\Lambda(b)$ since $5\nmid Y_0$. In particular the slope-one equality of ordinary trajectories cannot hold here.

## Converse for denominator five

If a single positive $G$ trajectory starting at $8\mid Y_0$, $5\nmid Y_0$ continues forever, set $H=\lceil 36Y_0 M_n/(5W_n)\rceil$, $T=5(15(n+1)+54)H+1$, and $r_i=Y_i\cdot5^{-1}\pmod{4T}$. The height budget $\lceil36Y_0/5\rceil+1$ works. For $Y_i\ge8$ every legal G step grows by at least $9/8$, so $4\sum Y_i\le36Y_n\le5H$. The passing condition is precisely a positive sum $\sum c_i Y_i$ divisible by five. This gives exactly $5^n-1$ hits, because $c_0$ is uniquely determined by the other coordinates and the all-zero choice is excluded.

The only assertion about an infinite $G$ orbit here is conditional. If the words are required to contain another B, the fixed-point exception is absent. If in addition $5\mid T$, only case 2 remains, and a bounded ordinary survivor follows from packets at arbitrarily large depths by the pigeonhole principle.


## Finite check of the two nontrivial cases

The same [finite sieve](fifth_sieve.cpp) can test the starts required by both alternatives. Use its default widths 48, 40, 16 and start exponent 70.

| Compile option | Rule and sites tested | Joins | Full replays | Maximum legal rows |
| --- | --- | ---: | ---: | ---: |
| `-DCASE=1` | $F$ at $t+2$, $0\le t<2^{70}$ | 1,745,975,946 | 14,698,049 | 102 |
| `-DCASE=2` | $G$ at $9(t+1)$, $0\le t<2^{70}$ | 1,745,959,497 | 14,678,913 | 101 |

Both runs generated 122,106,097 prefix classes, with at most 89 legal rows on paths outside the full replays. For $G$, the suffix lookup uses $5^{-1}Y$ modulo powers of two. This preserves the odd and multiple-of-eight domains. The update on these residues is exactly $F$ after consuming the row width. Full replays instead use the original $G$ arithmetic with subtraction of five and an explicit borrow.

For $B_*\le3\cdot2^{70}$, case 2 would require $n-1$ legal rows from a tested $F$ start. In case 3, $Y_0\le40/9+5B_*/6<8\cdot2^{70}$, so after B the site $9(Y_0/8)$ is among the tested $G$ starts. It too would require $n-1$ legal rows. Both are impossible when $n\ge104$. This finite bound uses the sieve, while the preceding classification is independent of its results.
