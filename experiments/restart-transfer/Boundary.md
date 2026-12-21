# Moving the lower edge of the second window

**Written argument and integer certificate, for independent review.** Use [the first-entry notation](Fast.md). Let $L=\log_2 Y$, $I_Y=\{Y<z\le(1+\epsilon)Y:z\equiv535\pmod {576}\}$ and $\tau_H$ be the first shortcut time at or below $H$. Take fixed $0<\epsilon\le 1$ and any $H=H(Y)\to\infty$ bounded by $Y^{1/20000}$.

* At most $O(Y^{0.79991015})$ starts in $I_Y$ satisfy $\tau_H\le1.99L$. This bounds failures in the first $0.01L$ of the window $(1.98L,3.17L]$, even counting successful starts with them.
* If a single ordinary Collatz failure exists, then $\gg Y^{251553/312250}$ failures in $I_Y$ satisfy $2.009L<\tau_H\le3.17L$. The exponent is $0.805614\ldots$.

Consequently an upper bound of $O(Y^{4/5})$ on **failures** even in the shorter interval along any unbounded sequence would suffice for Collatz. The argument gives no such bound there.

## Verification and proof

Add a row with $k=16$, $s=0.217$, $d=0.2929$ to [the upper inequalities](Pressure.md#the-finite-inequalities). The [checker](check_boundary.py) uses denominator 10000 and 92 search rounds. It verifies all $86{,}093{,}442$ unit lifts modulo $3^{17}$ with integer weights on units modulo $3^{16}$ in $[94{,}070{,}778,780{,}792{,}310]$. The minimum integer slack is $5{,}509{,}833{,}866{,}475$. The largest residue calculation in the direct check is bounded by $12\cdot3^{16}<2^{31}$ before division. The same tail bound applies since $3^s<2$, $2^{-(s+d)}<3/4$ and $65(s+d)>27$.

The [first-entry proof](Fast.md#proof-of-the-upper-bound) now gives, for $1\le H<Y$ and $t\ge0$,
$$
 \#\{z\in I_Y:\tau_H\le t\}\ll Y^sH^{1-s}2^{dt}.
$$
The small-parent correction product is bounded below by the fixed positive constant $(2^{30})^{-s}$, and $s+d<1$ for the sum over final odd states. At $t=1.99L$ this gives the first assertion. Dyadic summation also gives $O(Y^{0.799871})$ for the number of starts having $t+2.68\log_2(T^t z)\le1.99L$ at some integer $t\ge0$, since $1-s-2.68d<0$.

For an ordinary failure take a fixed odd failed target prime to three on its orbit. Apply the [timed predecessor construction](Pressure.md#turning-the-weights-into-bounds-on-arrival-times) to this target with lower line $(a,b)=(0.468,0.168)$ and the new upper line $(s,d)$. The small-parent correction in the upper estimate costs at most the constant $(2^{30})^s$. The early and late cutoffs for the discounted sum and the exponent from Hölder are
$$
 \frac{a-s}{d-b}=\frac{2510}{1249}>2.009,
 \qquad \frac{1-a}{b}=\frac{19}{6}<3.17,
 \qquad e=\frac{ad-sb}{d-b}=\frac{251553}{312250}.
$$
Thus $\gg Y^e$ distinct failed starts in $I_Y$ first visit this target by $3.17L$, allowing room for the bounded placement time. Eventually the target is at most $H$, so all have $\tau_H\le3.17L$. Subtract all starts with $\tau_H\le2.009L$ using the first-entry bound. Its exponent $s+(1-s)/20000+2.009d=0.80547525$ is strictly smaller than $e$.
