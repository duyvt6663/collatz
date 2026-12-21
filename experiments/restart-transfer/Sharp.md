# Sharpness of the weighted-sum test

**Written proof for review.** Consider $n$ rows and $n+1$ residues. A choice $c\in\{0,1,2,3,4\}^{n+1}$ passes if the least nonnegative residue of $\sum c_i r_i$ modulo $Q=4T$ lies in $[1,H]$. We count choices with multiplicity. Assume $(15(n+1)+54)H<T$ and the row congruences
$$
f_i r_i\equiv w_i r_{i+1}+\delta_i\pmod Q,
\qquad (f,w,\delta)=(3,2,1)\text{ on A},\ (9,8,0)\text{ on B}.
$$

## Why equality suffices

If at least $5^n$ choices pass, adjoin the all-zero choice, whose score is zero. The augmented set has more than $5^n$ members and all scores lie in $[0,H]$. Deleting any one coordinate leaves only $5^n$ possible outputs. Two choices in the augmented set therefore differ only at that coordinate. The score difference still lies in $[-H,H]$, which is the needed bound for the coordinate argument. There is an original positive passing choice for the positivity argument.

At $n=1$, take B with $T=1009$, $r_0=8\cdot3^{-1}\bmod Q$ and $r_1=3$. For $H=11$ exactly five choices pass, with scores $3,6,8,9,11$. At $H=12$ there is a sixth, of score 12. Both choices of $H$ satisfy the room inequality. The recovered small representatives of $3r_i\bmod T$ are $(8,9)$. Their values after division by three are $(8/3,3)$, illustrating why recovery of the corresponding ordinary trajectory starts at site one. When $3\mid T$, the first small representative must also be divisible by three.

## Exactly one fewer choice fails at a fixed cap

For every $n\ge12$ take the word $\mathrm B\mathrm A^{n-1}$. The rational data $8/9,1,1,\ldots,1$ satisfy the affine equations. Use
$$
 H=4(n+1),\quad T=9(15(n+1)+54)H+1,\quad
 r_0=8\cdot9^{-1}\pmod{4T},\quad r_i=1\quad(i\ge1).
$$
The inverse exists since $T\equiv1\pmod9$. The row congruences and room inequality hold. The multiplier-to-width ratio $(9/8)(3/2)^{n-1}$ exceeds $H$ at $n=12$ and grows faster thereafter. Thus $B_{\rm cap}=1$ works throughout.

If a choice passes with score residue $s$, then
$$
 9s\equiv 8c_0+9\sum_{i=1}^n c_i\pmod{4T}.
$$
Both sides lie in $[0,9H]$ and $9H<4T$, so they agree as integers. Hence $9\mid c_0$, forcing $c_0=0$. Conversely every nonzero choice with $c_0=0$ passes. There are **exactly $5^n-1$ such choices**.

Recovery would require a site-one integer $3\le x\le2(B_{\rm cap}+1)=4$ following the remaining A rows. Neither candidate reads even AA. More generally $n-1$ consecutive A rows require $2^{n-1}\mid x-1$, so no bounded nontrivial input reads these suffixes for unbounded lengths.

This proves sharpness of the finite recovery threshold even with a single fixed cap. Any fixed fraction below $1/5$ also fails for these words once $n$ is large enough. This says nothing about whether a different infinite word has an ordinary survivor. [check_packet.py](check_packet.py) verifies the exact counts by convolution at $n=12,32,64$.

## Two checks with nonconstant suffixes

**The same count without any integer site.** Take $q$ a nonnegative multiple of 8192 and use $\mathrm B^q\mathrm{BAABBABA}$, $n=q+8$, $H=20000\cdot9^q$, $T=(15(n+1)+54)H+1$ and $B_{\rm cap}=2500\cdot8^q$. The eight-row part has multiplier 531441 and width 65536, giving the cap inequality. Start $y_0=584\cdot8^q$ and apply $w_i y_{i+1}=f_i y_i-5\delta_i$. After $q$ rows $y_q=584\cdot9^q\equiv584\pmod{65536}$ by repeated squaring. The suffix is integral because it is integral from 584, where it gives
$$
584,657,983,1472,1656,1863,2792,3141,4709.
$$
The first $q$ values sum to $8\cdot584(9^q-8^q)$ and the nine suffix slope products sum to $2012983/65536<31$. Thus $4\sum y_i<5H$. Set $r_i=y_i\cdot5^{-1}\bmod 4T$. As above, passing means a positive sum divisible by five before division. Since $5\nmid y_0$, exactly one $c_0$ works for each tail, except for the all-zero choice. An ordinary site-one input must be $8^q t$ to read $q$ Bs. The last seven rows then require $59049\cdot9^q t\equiv43813\pmod{8192}$, hence $t\equiv6685\pmod{8192}$. This exceeds the proposed bound after scaling. Here the cap varies with $q$.

**A nonconstant rational cycle at cap one.** For $q\equiv1\pmod5$, $q\ge1$, use $n=44q-1$ alternating rows from B, $H=4(n+1)$, $T=11(15(n+1)+54)H+1$, and $r_i=y_i\cdot11^{-1}\bmod 4T$ with $y_i=8,9,8,9,\ldots$. These follow the rational cycle $8/11\to9/11\to8/11$. The ratio $(27/16)^{22q-1}(9/8)>H$ gives cap one. Passing means a nonempty sum of the $c_i y_i$ divisible by eleven, since $4\sum y_i<11H<4T$. In either half of the choices let $N_j$ count sums of residue $j$. Complementing each coefficient to four gives $N_j=N_{-j}$, as each half has $11q$ pairs. Since $P=\sum N_j=5^{22q}\equiv3\pmod{11}$, balancing eleven integer counts gives
$$
\sum N_j^2-1\ge P^2/11+3\cdot8/11-1>5^{n+1}/11
$$
passing choices. Neither 3 nor 4 reads the required AB.

The script enumerates the first example at $q=0$ and checks its arithmetic at $q=8192$. It verifies the cycle counts by convolution for $q=1,6,11$.
