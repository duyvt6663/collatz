# A forced repetition that recovers the initial integer

**Written proof for review.** A single hypothetical survivor need never repeat a state. Nevertheless, at every sufficiently late date two different weighted sums of its states must agree. Their difference can be prescribed to have the **smallest possible nonzero slope**. This permits exact recovery of the initial state. One can test for the repetition using just the rows and a short continuation. The unresolved step is to force a failed test somewhere on every proposed infinite path.

## The forced identity

Start anywhere above one on the [partial map](README.md), with $n\ge1$ allowed steps. At step $i$ write $w_i x_{i+1}=f_i x_i-\delta_i$, using $(w,f,\delta)=(2,3,1)$ on A and $(8,9,0)$ on B. The prefix products and corrections satisfy
$$
 W_0=M_0=1,\quad C_0=0,\quad
 W_{i+1}=w_i W_i,\quad M_{i+1}=f_i M_i,\quad C_{i+1}=f_i C_i+\delta_i W_i.
$$
Thus $W_i x_i=M_i x_0-C_i$ and $0\le C_i\le M_i-W_i$.

**Theorem.** For every positive integer $t$ with $t x_n<M_n$ there are integers $|b_i|\le8$ such that
$$
 \sum_{i=0}^n b_i x_i=0,\qquad
 L(b):=\sum_{i=0}^n b_i M_i W_n/W_i=t. \tag{1}
$$
In particular every $1\le t<W_n/x_0$ works. Take the positive and negative parts of $b$ as two vectors with digits from zero through eight. The two sums agree at $x_0$, and their slopes as affine functions of the input differ by $t/W_n$. When $t=1$ this is the least possible positive difference. Define
$$
 Y(b):=\sum_{i=0}^n b_i C_i W_n/W_i.
$$
Then $t x_0=Y(b)$. Every eligible date therefore gives the **same** answer at $t=1$, however much the coefficients change. The [bound eight is sharp](UnitSharp.md) for the finite theorem even if $x_0\equiv13\pmod{27}$.

**Proof.** Work backwards from $t_n=t$ by solving
$$
 w_i t_i\equiv t_{i+1}\pmod{M_{i+1}},\qquad s_i=t_i/M_{i+1}.
$$
The modulus is odd. All fractional parts of $s_i$ are fixed, since changing $t_{i+1}$ by a multiple of $M_{i+2}$ leaves its class modulo $M_{i+1}$ unchanged. Put $b_0=t_0$ and $b_{i+1}=(t_{i+1}-w_i t_i)/M_{i+1}$. Expanding gives $L(b)=t$. Telescoping gives
$$
 \sum b_i x_i=t x_n/M_n+\sum_{i:\mathrm A}s_i. \tag{2}
$$
At B take $|s_i|<1/2$. At A take $-1<s_i\le0$ or increase this by one. Initially (2) is an integer below one. After all increases it is positive. Each increase contributes exactly one, hence some choice gives zero. At interior sites $b_i=f_i s_i-w_{i-1}s_{i-1}$ has absolute value less than $9/2+4$. At the ends $|b_0|<9/2$ and $|b_n|<5$. This proves (1), including when some fractional parts vanish.

For example, $8,9,13,19$ follows BAA. Taking $b=(2,-1,-2,1)$ gives $2\cdot8+19=9+2\cdot13=35$. Here $L=2\cdot32-36-2\cdot54+81=1$ and $Y=-2\cdot16+40=8$.

## A test with no assumed bound on the initial state

Fix a single infinite row word. At length $n$ let $a$ count the As among its first $n$ rows. Let $Q=2^h$ be the smallest power of two **strictly greater** than $8(24(a+1)+1)$. Compute residues $r_i$ modulo $Q$ for $0\le i\le n$ from the rows through $n+h-1$. One way is to start from zero at $n+h$ and solve the row equations backwards modulo $Q$, using the inverses of the odd multipliers. Every extra $h$ rows supply width divisible by $Q$, so any terminal choice gives the same residues through $n$.

The test asks for $|b_i|\le8$ satisfying
$$
 \boxed{L(b)=1,\qquad Y(b)\ge2,\qquad \sum b_i r_i\equiv0\pmod Q.} \tag{3}
$$

**Equivalence.** A single integer above one reads the entire word if and only if (3) passes at every sufficiently large $n$. The witnesses need no compatibility. For a prescribed root class $x_0\equiv13\pmod{27}$ add $Y(b)\equiv13\pmod{27}$ to (3).

Necessity follows from (1), since $W_n>x_0$ eventually. For sufficiency let $R$ be any ordinary representative of the word through the lookahead. Such an input always exists by solving backwards modulo the total width. Then
$$
 R-Y(b)=W_n\sum b_i x_i(R)\equiv0\pmod{Q W_n}, \tag{4}
$$
where $x_i(R)$ denotes its trajectory. In particular $Y(b)$ itself reads the first $n$ rows, as inputs differing by a multiple of $W_n$ follow the same prefix.

To bound $Y$, form $t_0=b_0$, $t_{i+1}=w_i t_i+M_{i+1}b_{i+1}$ and $s_i=t_i/M_{i+1}$. Since $w_i/f_i\le8/9$ and $|b_i|\le8$, induction gives $|t_i|/M_i\le72$ and $|s_i|\le24$ on A. Applying (2) to $R$ and comparing with (4) gives
$$
 \frac{Y(b)}{W_n}=\frac{C_n}{M_n W_n}-\sum_{i:\mathrm A}s_i,\qquad
 |Y(b)|\le(24a+1)W_n.
$$
For passes at consecutive lengths $n,n+1$, take a common $R$ realizing both extended words. $Q$ cannot decrease and $W_{n+1}\le8W_n$. Both answers therefore lie in $[2,QW_n)$ and are congruent modulo $QW_n$. They are equal. Eventual passage forces a constant answer that reads every prefix. This argument also identifies the integer when the root class is prescribed.

## Why a short continuation matters

For the test without the optional root constraint, **every** row word passes if one uses any dyadic $Q\le2a$, even with the positivity test. To see this, let $0\le R_0<W_n$ be the canonical input for the first $n$ rows. Zero and one are allowed in this auxiliary calculation. Its endpoint satisfies $0\le x_n(R_0)<M_n$. Start from $t_n=1$ and choose all $s_i\in(-1,0)$, possible since none of the numerators is divisible by three. Equation (2) gives an integer $z\le0$. Each A allows a further subtraction of zero, one or two from $s_i$. Any total subtraction $j$ between 1 and $2a$ is available. All digits still satisfy $|b_i|\le8$, since $-9<f_i s_i<0$, $-8<w_i s_i<0$ and $b_n=1/M_n-w_{n-1}s_{n-1}<9$.

The resulting answer $Y=R_0+(j-z)W_n$ is at least two. For the longer representative $R$ we have $W_n\mid R-R_0$. Choose $j$ so that $j-z\equiv(R-R_0)/W_n\pmod Q$. Equation (4) gives the required congruence. Thus linear order in the number of As for the modulus, or logarithmic order for the number of extra rows, is necessary in this sense. We do not claim an optimal constant.

[check_unit.py](check_unit.py) independently searches the coefficient choices backwards at unit slope, merging equal partial results. It checks all 1,022 words of lengths one through nine, 2,740 constructed collisions, 12,191 automatic residue classes and three longer continuations per word. A test failure at small $n$ alone leaves open larger inputs. To exclude one infinite path by this criterion one must show failures at arbitrarily large $n$.
