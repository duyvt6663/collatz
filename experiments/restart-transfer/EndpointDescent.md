# An unconditional endpoint test at gap four

**Written proof for independent review, following [N4952](TripleDescent.md) and [N4953](TileChoice.md).** Let $T$ be the shortcut map and $c(x)$ the indicator of never reaching one. For the endpoint comparison in N4953 put
$$
                 D_G(X)=c(3^G X-1)-c(X).
$$

Without a density, mixing or comparison assumption, **every failure $x$ forces a positive difference $D_4(X)=1$ at some $X\le16x+21$ prime to three**. Equivalently, it suffices to prove
$$
        3\nmid X,\quad X\text{ reaches one}
           \quad\Longrightarrow\quad 81X-1\text{ reaches one}.
$$
Without the restriction at three the bound improves to $X\le4x+5$. The ratio arises in one explicit branch where $X$ can exceed the least failed integer but is guaranteed to have a smaller iterate. The result concerns a fixed gap. It does not require or guarantee the additional ternary progression or growing gap of N4953. The displayed implication remains open.

## A strictly decreasing identity

From every $x>1$ we give a positive $y\le24x/25$ and one of the identities
$$
                 c(x)=c(y),\qquad c(x)=c(y)+D_4(X).
$$
In the latter case the two starts meet the corresponding two sides of the comparison, with $c(x)=c(81X-1)$ and $c(y)=c(X)$. Iterating down to one expresses $c(x)$ as a sum of $O(\log x)$ signed endpoint differences. All indices on this list can be found before reading any labels. If $x$ fails the sum is one, so at least one difference must be positive. In particular, if $N$ is the least index of a positive unit difference at gap four, **every** failed integer $x$ satisfies $16x+21\ge N$.

First halve even $x$. For $x\equiv1\bmod4$ take $T^2 x=(3x+1)/4$. For the remaining $x\equiv2\bmod3$ take the odd predecessor $(2x-1)/3$.

Now $x\equiv3\bmod4$ and $x\not\equiv2\bmod3$. Start with $w=x$. If $x\equiv11\bmod16$ take instead
$$
                  w=T^3x=(9x+5)/8,
$$
which is odd and one modulo three. In either case $c(w)=c(x)$ and $3\nmid w+1$. Use this table.

| Condition on $w$ | Smaller value $y$ | Index $X$ when needed |
|---|---|---|
| $1\bmod4$ | $T^2w=(3w+1)/4$ | |
| $3\bmod16$ | $T^4w=(9w+5)/16$ | |
| $15\bmod16$ | $(w+1)/16$ | $X=y$ |
| $23\bmod32$ | $T^5w=(27w+19)/32$ | |
| $7\bmod32$ | $(w+1)/8$ | $X=y$ |

For $w\equiv15\bmod16$ the first four odd steps give $T^4w=81X-1$. For $w\equiv7\bmod32$ the first three give $27X-1$ with $X\equiv1\bmod4$. For any $a\equiv3\bmod4$, $T^2(a-1)=T^2(3a-1)=(3a-1)/4$. Use $a=27X$ to get $T^5w=T^2(81X-1)$. The other rows follow by direct iteration.

## The remaining branch

Only $w\equiv11\bmod16$ can remain. Here $w$ must have been obtained by the three-step update, so $x=128m+123$ for an integer $m\ge0$. Put
$$
 X_1=4x+5=512m+497,\qquad X_2=16x+21=2048m+1989,
 \qquad y=72m+70.
$$
Direct shortcut steps give
$$
 \begin{aligned}
 T^7x=T^9(81X_1-1)=T^{11}(81X_2-1)&=243m+236,\\
 T^6X_1=T^8X_2&=y.
 \end{aligned}
$$
Thus either $X_i$ works. Choose $X_1$ unless it is divisible by three, in which case $X_2=4X_1+1$ is prime to three. For the version without a unit condition always use $X_1$. In particular if $x$ is the least failure on this branch both indices give positive differences, since their common smaller iterate $y$ must reach one.

[The integer checker](check_endpoint.py) verifies the identities and $25y\le24x$ over all 768 progressions of starts $x>1$ modulo $2^8\cdot3$. On each progression it carries the two coefficients of an affine expression $a j+b$, $j\ge0$, checking that every shortcut operation is valid on the entire progression. It checks the last branch on $x=128m+123$ separately as well.

## Odd indices and larger gaps

For every $d\ge0$,
$$
          D_4(2^d q)=D_{4+d}(q)
$$
by the first $d$ odd steps from $81\cdot 2^d q-1$ and halving the other arm. Thus one failure also supplies an **odd** $q$ prime to three with $D_G(q)=1$ for some $G\ge4$ and $2^{G-4}q\le16x+21$. This supplies one gap, with no assertion of arbitrarily large gaps.
