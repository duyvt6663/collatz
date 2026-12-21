# Why bounded comparisons within 535 mod 576 leave many candidates

**Written proof for review.** One possible induction for [N4435](https://research-crafter.com/p/collatz/map?step=N4435) tries to match a start to a smaller member of its own residue class. Even if **every** other smaller start in this class is available, and the rival may take more steps, this test by itself leaves at least the target order of candidates at the depths below. These are counts of starts passing a finite test. We do not know how many of them fail to reach one.

Write $T$ for the shortcut map with odd step $(3z+1)/2$ and even step $z/2$. A path's odd count is the number of odd inputs used, excluding its endpoint. Let $\mathcal C$ be the positive integers $535\bmod576$. For $z=535+576j$ the first six parity bits are $111000$, so
$$
 q=T^6(z)=226+243j.
$$

## Result

Fix $0<\epsilon\le1$ and let $L=L(Y)\ge0$ be an integer with $B=Y/2^L\to\infty$. In $(Y,(1+\epsilon)Y]$ keep the starts $z\in\mathcal C$ for which $q$ takes $L$ consecutive odd steps, equivalently $2^L\mid q+1$. They number $N=\epsilon B/576+O(1)$.

For all sufficiently large $Y$, **more than 99.4%** of these $N$ starts have the following property. If a smaller $z'\in\mathcal C$ reaches any point on the first $6+L$ steps of $z$ (including both endpoints), then its path uses **more** than
$$
 \frac{21}{20}\log_3 B
$$
**additional odd inputs** compared with the path from $z$ to that point. There is no cap on the even inputs of the rival.

* At $L=0$ the result covers the entire class in the interval.
* At $L=\lfloor(\log_2 Y)/5\rfloor$ it leaves $\gg_\epsilon Y^{4/5}$ starts. Thus simply counting the starts left by this comparison cannot yield the little-oh bound in [the ordinary failure criterion](Local.md). Longer paths, other comparison classes and other methods remain available.

## Align the two paths

Continue both paths after their meeting to the endpoint
$$
 Q=(3/2)^L(q+1)-1 .
$$
The difference in odd counts is unchanged. The rival must have completed its own first six steps. Indeed at step $b<6$ its value is congruent to the corresponding entry of $(535,803,1205,1808,904,452)$ modulo $3^{2+\min(b,3)}$. The possible $Q$ residues modulo 243 are $226,218,206,188,161,242$ in order for $L=0,1,2,3,4,\ge5$. None agree at the indicated moduli, as checked [here](check_comparison.py).

Write $q'=T^6(z')<q$. From $q'$ to $Q$ let the rival take $L+h$ odd steps and $E$ even steps. In the shifted coordinate $v+1$, reversing an odd step multiplies by $2/3$ and reversing an even step doubles and subtracts one. Hence
$$
 q'+1=\alpha(q+1)-c,\qquad
 \alpha=2^E(2/3)^h,\qquad 0\le c\le2^E-1 .
$$
This rules out $h\le0$. For $1\le h\le H=\lfloor(21/20)\log_3 B\rfloor$, $q'<q$ forces
$$
 \alpha<\frac{1}{1-(3/2)^h/(q+1)}=1+o(1)
$$
uniformly, since $(3/2)^H=o(B)$ and $q\gg Y$. In particular $\alpha<2$ for large $Y$. For $h\le255$ we have $\alpha<1$ eventually, since for these finitely many $h$ the values below two form a finite set omitting one. Thus for these $h$ we can impose $E\le D_h=\lfloor h\log_2(3/2)\rfloor$.

## Five inverse odd steps

Reverse from $Q$ until $L$ odd steps have been reversed, stopping immediately after the last such reversal, or at $Q$ itself if $L=0$. If this uses $u$ even steps too, the current value is $2^u(q+1)-1-c_0$ with $0\le c_0\le2^u-1$. Substitute $226$ for $q$ in this value. The result belongs to the integer interval
$$
 S_{0,u}=[226\cdot2^u,227\cdot2^u)\cap\mathbb Z .
$$
Continue for up to five further inverse odd steps, allowing any number of intervening inverse even steps. The substituted values remain positive integers following the indicated steps. Indeed the initial difference is divisible by $3^5$ and each inverse odd step consumes one power of three. A positive integer input gives a positive output whenever the inverse is integral.

A superset of possible substituted values after $i$ extra inverse odd steps and $u$ total even steps, stopping at that last inverse odd step, is given by
$$
 S_{i,u}=\bigcup_{d=0}^u
 \left\{(2^{d+1}v-1)/3:\ v\in S_{i-1,u-d},\ 2^{d+1}v\equiv1\pmod3\right\}.
$$
Direct evaluation gives $S_{i,u}=\varnothing$ for $1\le i\le5$ and $u\le D_i$, ruling out those $h$ even if the rival had leading even steps. For $i=5$, $u=0,\ldots,12$, the sizes are
$$
 0,0,0,0,1,1,1,7,15,33,64,131,265 .
$$

For $h>5$ stop this reversal at $i=5$ and put $m_0$ equal to the substituted value. The actual value is
$$
 m=m_0+2^{u+5}j .
$$
For fixed $u$, the bound on the shifted inverse correction gives
$$
 227\,(2/3)^5 2^u-2^u\le m_0\le227\,(2/3)^5 2^u-1 .
$$
The output of the last inverse odd step is odd. Thus at most $2^{u-1}$ values are possible for $u\ge1$. Let $A_u$ be the displayed small sizes for $0\le u\le12$ and $2^{u-1}$ thereafter.

## Count the remaining rival words

There are $t=h-5$ odd inputs and $d=E-u$ even inputs left to reverse. For each of the $\binom{t+d}{d}$ words the inverse has the form $q'=(2^{t+d}m-C)/3^t$ with integer $C$. The condition $q'\equiv226\bmod243$ requires
$$
 2^{t+d}(m_0+2^{u+5}j)-C\equiv226\cdot3^t\pmod{3^h}.
$$
This fixes one class of $j$ modulo $3^h$. The chosen $N$ values of $j$ are consecutive in a progression of stride $2^L$. Each word for each possible $m_0$ therefore costs at most $N/3^h+1$ starts. There is no need to count different paths producing the same $m_0$.

For $6\le h\le255$ sum over $d\le D_h-u$ using the binomial sum identity. The exceptional fraction contributed is at most
$$
 \sum_{h=6}^{255}3^{-h}\sum_{u=4}^{D_h}
 A_u \binom{h-5+D_h-u+1}{h-4}+o(1)
 <0.00582+o(1).
$$
The finite sum is bounded by exact arithmetic in [the checker](check_comparison.py).

For $256\le h\le H$ let $W_h$ count choices of $u,m_0$ and the remaining word. Use $A_u\le2^{u-1}$ for $u\ge4$. Since $2^{u+d}\le2(3/2)^h$, majorize the indicator by $[2(3/2)^h/2^{u+d}]^{3/2}$. Putting $v=2^{-3/2}$ gives
$$
 \frac{W_h}{3^h}
 \le \sqrt 2\,(1-v)^4\left(\sum_{u\ge4}2^{-u/2}\right)
 \rho^h < 2\rho^h,
 \qquad \rho=\frac{(3/2)^{3/2}}{3(1-v)}<0.948.
$$
Here $\sum_{d\ge0}\binom{t+d}{d}v^d=(1-v)^{-t-1}$. Thus $\sum_{h\ge256}2\rho^h<0.000045$. The extra one per congruence costs $O((3\cdot0.948)^H/N)=o(1)$ in the fraction since $3\cdot0.948^{21}<1$. Adding the estimates gives less than $0.006$ for all sufficiently large $Y$.

[Independent finite checks](check_comparison.py) also examine 65,535 target endpoints generated from the first 32,768 members of the class. In a forward search of at most 60 shortcut steps with fewer than 36 odd inputs before the tested endpoint, 304 meetings with smaller members were found. The smallest observed excess was seven. These example counts are separate from the asymptotic bound.

## A power of the height for the entire class

At $L=0$ one can replace $(21/20)\log_3 Y$ by **$Y^{1/30}$** in the result. The extra range accounts for only $o(Y)$ endpoints $q$. This strengthens the allowed delay in the comparison. The meeting must still occur within the first six steps of the larger start.

Indeed suppose $(21/20)\log_3 Y<h\le Y^{1/30}$ and a path of length $d$ from $q'<q$ reaches $q$ with $h$ odd inputs. Every odd step multiplies by at most two. Thus $d\le 2h$ since the even steps halve. Let $n=\lfloor\log_2 Y\rfloor$, $p=14/23$. The number of binary words of length $s$ with at least $ps$ ones is at most $A^s$, with
$$
 A=p^{-p}(1-p)^{-(1-p)}<2^{29/30},\qquad 3^p<2^{29/30}.
$$
The word bound follows by putting independent probability $p$ on one. Each such word has probability at least $A^{-s}$. Each parity word fixes a single residue class of the start modulo $2^s$ by the shortcut affine formula.

For $d<n$ we have $h>pn\ge pd$. There are $O(Y(A/2)^d)$ possible $q'$ for each $d$, whose sum over $d\ge(21/20)\log_3 Y$ is $o(Y)$. For $d\ge n$ the set of all possible values $T^n(q')$ has size $O(Y^{29/30-\eta})$ for some $\eta>0$. Indeed prefixes with at least $pn$ ones admit $O(A^n)$ initial integers. If there are $r<pn$ ones, then
$$
 T^n(q')\le 3^r q'/2^n+(3/2)^r-1\ll 3^{pn}.
$$
The correction is bounded by omitting all halvings in the additive part. From this smaller set of possible values, determinism gives at most $O(Y^{1/30}Y^{29/30-\eta})=o(Y)$ endpoints within the allowed times. This counts distinct targets, even when many initial integers share one future.
