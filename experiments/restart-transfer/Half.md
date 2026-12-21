# An exact real interval count for one surviving integer

[The moving interval criterion](Bands.md) asks for few long-lived starts in a high range. In this version the dynamics on the real line use only multiplication, with two possible sets of permitted intervals. Each set occupies exactly half of every period. **A single surviving start always contributes one full unit of weighted length**, even when its interval is very short. No independence assumption is made.

## Two colours

Use the row names A and B. A label $x$ marks the interval of radius $6/5$ about $x-1$. The incoming colour chooses a congruence for $x$. The label then decides the next colour and multiplier.

| Incoming colour | Constraint | Centres for A modulo 24 | Centres for B modulo 24 |
|---|---|---|---|
| A | $x\equiv1\bmod3$ | $0,6,12,18$ | $15$ |
| B | $x\equiv0\bmod3$ | $2,8,14,20$ | $23$ |

From a permitted real point $z$ multiply by $3/2$ and set colour A if the label is odd. Multiply by $9/8$ and set colour B if the label is divisible by eight. Otherwise stop. The five intervals within either colour have disjoint closures on the circle of length 24. Their total length is $5(12/5)=12$. We use natural labels at positive heights.

**Infinite test.** Start in colour B at any real $z_0\ge2$. Retain the endpoints of the intervals. Then the universal single-depth assertion is equivalent to the nonexistence of an infinite real walk. See [Half](Relaunch/Half.lean) and [Shadow](Relaunch/Shadow.lean), especially `Half.universal_iff_half`.

To see the arithmetic, set $e_i=z_i-(x_i-1)$. If $x_{i+1}=F(x_i)$, then
$$
 e_{i+1}=\tfrac32e_i\quad\text{on A},\qquad
 e_{i+1}=(9e_i-1)/8\quad\text{on B}.
$$
Otherwise the proposed next label differs from the true one by a nonzero multiple of three, since the incoming colour agrees. On B the possible discrepancy is at most $(9\cdot6/5+1)/8+6/5=107/40<3$. On A it is at most three, with equality requiring both endpoints. Thus an interior target forces the exact step. Conversely pulling any interior target back along the true step gives an interior source, using $e_i=2e_{i+1}/3$ or $(8e_{i+1}+1)/9$.

Any endpoint requires $5z_i$ integral. If also $5z_{i+d}$ is integral, then $2^d$ divides $5z_i$ since the multiplier has odd numerator and denominator divisible by $2^d$. After the first such date only finitely many more are possible. Interior membership therefore propagates back to the very first date. The labels give one true integer orbit.

Conversely, take a surviving start in the return class and put $\lambda_i$ equal to the product of the first $i$ multipliers. The closed intervals $[(x_i-1)/\lambda_i,x_i/\lambda_i]$ nest by the two row equations. Any point of the intersection gives a real walk with $0\le e_i\le1$ throughout. The widths tend to zero so that point is unique.

## Finite test and exact mass

Here use **open** intervals. Choose any finite set $E$ of positive multiples of three. Take the union of their initial label intervals, with colour B, allowing real points below 2 for this finite test. Run $n$ rows. At the last date $n$ require membership in an interval with the incoming colour, with no outgoing condition. This last test uses **all** natural labels of that colour, including labels at which the next row would fail. Let $U_n(E)$ be the accepted set and $\lambda_n(z)$ the product of the actual multipliers. Then
$$
 \boxed{\qquad \frac5{12}\int_{U_n(E)}\lambda_n(z)\,dz
      =\#\{x\in E:x\text{ completes }n\text{ rows}\}.\qquad}
$$

Every accepted point reads the true labels by the interior argument. Conversely, fix any successful integer start. The **entire** final interval pulls back inside each preceding true interval by the inverse error formulas. Accordingly the initial points reading that path form an interval of length exactly $12/(5\lambda_n)$. Different roots have disjoint initial intervals. Summing proves the formula. This finite integral identity is a written consequence of the local lemmas. Using closed intervals adds at most finitely many points at any fixed depth and finite $E$.

In particular with $E$ the multiples in the specified return class and range, this mass is exactly $C_c(K,n)$ from [Bands](Bands.md). Simply proving the unweighted length tends to zero for fixed $E$ would leave the question open. Indeed it is always bounded by $(12/5)|E|(8/9)^n$.

## Why the boundary check matters

There can be a false **final** step after any prescribed number $n$ of correct steps if endpoints are allowed. Take $q=2$ for even $n$ and $q=10$ otherwise. Use A for $n$ steps with centres and points
$$
 y_i=2^{n-i}3^i q,\qquad z_i=y_i+(6/5)(2/3)^{n-i}.
$$
The initial label is a multiple of three. Now $y_n\equiv2\bmod4$ and $z_n=y_n+6/5$. The next point equals $3y_n/2+9/5$. It lies on the left endpoint at centre $3y_n/2+3$, whose label is odd and agrees with colour A. That label exceeds the correct label by three. This explains the use of open intervals for a pointwise finite test.

[Exact checks](check_half.py) intersect the intervals directly, including the two long record starts from [N4337](Fifth.md). They compare 10,897 accepted intervals against integer iteration, test one remaining start at depth 111 in this sample, and construct false endpoint steps at delays 0 through 80. The half-period fraction alone gives no upper bound on the weighted integral at successive dates.
