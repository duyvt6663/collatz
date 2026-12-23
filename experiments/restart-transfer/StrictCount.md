# A short calculation for the signed shortfall at 4

**For independent review.** [N5677, W2777](https://research-crafter.com/p/collatz/docs/W2777) compares a regularized shortfall with ordinary forward runs up to constant factors. [W2759](https://research-crafter.com/p/collatz/docs/W2759) gives an additive approximation to a related row using a shorter list and a binomial payment. Here we compute **the signed shortfall itself**, with an error small compared with the shortfall plus $1/n$. The main device is to subtract **inside** the sum over restricted inverse paths. It is important that the subtraction includes the contributions of all possible failures, at their true weights.

The deduction from even one failure to a strict label and the positive test in §2 require no mixing assumption. Sections 3–6 use the joint seed estimate [N3169](https://research-crafter.com/p/collatz/map?step=N3169) via [N2673](https://research-crafter.com/p/collatz/map?step=N2673), following [W2742 §§2,6](https://research-crafter.com/p/collatz/docs/W2742) and W2777. These estimates are project inputs for review. The [sampling argument](StrictSampling.md) gives a randomized calculation with a sublinear cost in the row index $n$. It does not decide whether the limiting shortfall vanishes.

## 1. The row and the proposed precision

Write $T(2x)=x$, $T(2x+1)=3x+2$, $K_t$ for odd departures before date $t$ and $\tau$ for first arrival at 4, allowing zero and infinity. For $x>2$ this arrival is equivalent to reaching 1, since the only entrance to the usual cycle from outside is $4\to2$. Keep the **odd** row of W2777,
$$
 g_n=2^{-2n}\binom{2n-1}{n-1},\qquad
 C_n=\frac{1}{g_n}\sum_{\substack{x>0\ {\rm odd}\\ T^{2n}x=4,\ K_{2n}(x)=n}}\frac1x,\qquad
 D_n=\Delta-C_n,\quad \Delta=\tfrac12\ln(4/3).
$$
The denominator uses the first odd step. The score and constants are
$$
 \theta=6309/10000,\quad \beta=1/\theta,\quad \alpha=\log_2 3,\quad
 h=H_2(\theta)<.95,\qquad \delta=1-h>.05.
$$
Here $H_2$ is binary entropy. The last inequality is equivalent to
$6309^{6309}3691^{3691}2^{9500}>10000^{10000}$.

For $n\ge2$ set
$$
 B=20\lceil\log_2 n\rceil,\quad X=2^B,\quad
 L=\lceil\sqrt{\lceil\log_2 n\rceil}\rceil,\quad
 J=\lceil\sqrt n\rceil(1+\lceil\log_2 n\rceil).
$$
All the quantities in the finite calculation below are rational. Its two outputs $S_n$ and $Q_n$ satisfy, for every fixed $A>0$,
$$
 \boxed{\displaystyle
 S_n\asymp \frac1n+(D_n)_+,\quad
 |D_n-Q_n|\ll_A (1+\log n)^{-A} S_n.}                              \tag{1}
$$
In particular this retains the sign to $o(1/n)$ absolute error when $|D_n|=O(1/n)$. In that case it would be unsafe just to replace the binomial ratios by a Gaussian or to omit the term at 4. In general $D_n\ge-O(1/n)$ and $S_n\asymp 1/n+|D_n|$. Constants and onset are not certified numerically.

## 2. Which starts must be tested?

A **label** is an integer $y>2$ prime to three with
$$
                  K_j(y)>\theta j \qquad (1\le j\le\tau(y)).
$$
Include 4, with an empty test. On a miss test all positive dates. At every other label the first step is odd. We write $\mathcal A$ for the labels and $\mathcal F$ for the ones missing 4 permanently.

Here are finite bounds on this apparently infinite test. For $x>2$ and $j\le\tau(x)$ the condition $K_j(x)\le\theta j$ implies
$$
 j\le 50000(1+\lfloor\log_2 x\rfloor+135\cdot65536).                 \tag{2}
$$
Indeed every integer from 2 through 65536 drops strictly in at most 135 steps by the [kernel check](Relaunch/VerifiedFloor.lean). Thus a positive input through 65536 reaches 1 in at most $135\cdot65536$ steps. Up to and including a date $j\le\tau(x)$ the current state is still above 2. For $k=j-135\cdot65536\ge0$ all states at dates through $k$ must therefore exceed 65536. On such a path
$$
 200k<317K_k(x)+200(1+\lfloor\log_2 x\rfloor)
$$
by $(3\cdot65536+1)^{200}\le 2^{317}65536^{200}$ and the product of the step multipliers. Use $K_k\le K_j$ and $200\cdot10000-317\cdot6309=47$ to get (2). On a permanent miss take $k=j$ and omit the table delay. The [finite proof](Relaunch/StrictLabel.lean) uses exactly these integer comparisons.

Any failure leads to a failing unit after at most the first odd departure. Starting there take the last minimum of $10000K_j-6309j$ over the whole path. It exists by (2), since the minimum is at most zero. Every subsequent score relative to that minimum is strictly positive. Its integer is still prime to three, since the unit condition is preserved by $T$. Thus **one failed start forces one fixed member of $\mathcal F$**, including if the path eventually repeats. The converse is immediate. Lean verifies this reduction, including a finite membership test for the candidate set above 65536. Failure itself is not a finite membership test.

For $b\ge1$ an octave $[2^b,2^{b+1})$ contains at most $O(2^{hb})$ labels. Above 65536 each label passes all first $b$ prefix inequalities by [VisitSites](Relaunch/VisitSites.lean), also used in `StrictLabel.first_word`. In fact a hit on the table while the prefix inequalities hold must occur after $b$. Each $b$-bit parity word occurs once on this octave by the parity bijection. A word with $k\ge\theta b$ ones has probability at least $2^{-hb}$ under independent Bernoulli bits of parameter $\theta$. Enlarge the constant for the small octaves. Therefore
$$
               \sum_{y\in\mathcal A,\ y\ge R}1/y\ll R^{-\delta}.    \tag{3}
$$

Our first output uses $w_n(y)=\min(1,\tau(y)^2/n)$ with weight 1 at infinity:
$$
               S_n=\frac1n+\sum_{y\in\mathcal A,\ y<X}\frac{w_n(y)}y .
$$
For each $y<X$ stop at the first failed prefix inequality or the first hit at 4, testing the score **also at the hitting date**. End at $J$ if neither has occurred. For all sufficiently large $n$, $J$ exceeds (2) for the entire list. To make the rule valid at every $n$, use
$J_*=\max(J,50000(B+135\cdot65536))$ throughout. Any unhit survivor is a label and pays 1. A label hit on the deadline pays its ordinary weight. No assumption on its later continuation is necessary.

By (3) and dominated convergence,
$$
          \lim S_n=\sum_{y\in\mathcal F}\frac1y.
$$
This is unconditional. A lower limit of zero would exclude both kinds of failure. The upper (3) does not exclude a fixed $y$.

## 3. The finite signed output

Write $G(a)=2^{-a}$ on positive integers, zero elsewhere. Let $G_b$ be its $b$-fold convolution, with $G_0$ the unit mass at zero, and use zero if $b<0$. Thus $G_n(2n)=g_n$.

For any label $y$ run inverse gaps $a_j\ge1$ by
$$
 v_0=y,\qquad v_j=(2^{a_j}v_{j-1}-1)/3,\quad t_j=a_1+\cdots+a_j .
$$
Keep only integral moves. Through length $m$ require $t_j\ge\beta j$ at every $1\le j\le m$, **except** that $j=m$ is exempt when $3\mid v_m$. This exception cannot occur at an earlier position since a multiple of three has no inverse gap. Define
$$
 V_m^y(t)=\sum_{t_m=t}\frac{y}{v_m},\quad V_0^y=\delta_0,\quad
 E_0^y=V_0^y,\qquad E_l^y=V_l^y-V_{l-1}^y*G\quad(l\ge1).
$$
For $y=4$ the atom at length zero is an algebraic convention. The odd row only uses it in the convolution. We suppress $y$ below.

For each selected label $y<X$ determine $s=\tau(y)$ and $i=K_s(y)$ if the hit is observed by $J_*$. The finite response is
$$
 r_{l,t}(y)=
 \begin{cases}
 G_{n-i-l}(2n-s-t)/g_n & \text{on an observed hit},\\
 0 & \text{otherwise}.
 \end{cases}
$$
Calculate only $l+t\le L$. For $d=i+l<n$ and $a=s+t$, on the support the quotient is simply
$$
 2^a\,\frac{(n-1)_{\underline d}\,n_{\underline{a-d}}}
                   {(2n-1)_{\underline a}},                         \tag{4}
$$
using falling factorials. This follows from $G_b(u)=2^{-u}\binom{u-1}{b-1}$ for $u\ge b\ge1$. Use the point mass convention for $d=n$.

The second output is
$$
 \boxed{\displaystyle
 Q_n=\sum_{\substack{y\in\mathcal A\\ y<X}}\frac{q_n(y)}y,\qquad
 q_n(y)=\sum_{l+t\le L} E_l(t)\big(1-r_{l,t}(y)\big).}             \tag{5}
$$
It uses the same list and forward runs as $S_n$. The additional computation from each label has at most $2^{O(L)}$ gap words. In the range of (4) with fixed $i,s,l,t$ the difference $1-r$ is $O(1/n)$. Truncating the two pieces separately with additive errors of order $L^{-A}$ could lose that whole scale.

## 4. Why the same weights account for all the mass

We give the extension to **every label**, including those off the tree at 4. The needed bounds are
$$
 \sum_{l,t}(1+l+t)^A|E_l^y(t)|\ll_A1,\qquad
 z_y:=\sum_{l,t}E_l^y(t)\asymp 1                                  \tag{6}
$$
uniformly in $y$. These are W2742 (9) with the slope of W2777 (7) on the success tree. We spell out how to use the comparison at the other labels as well.

For an admissible word write $\lambda=\beta-\alpha>0$. Then
$$
 v_j=2^{t_j-\alpha j}(y-C_j),\qquad
 C_j=\tfrac13\sum_{a=1}^j 2^{\alpha a-t_a}.
$$
Until the possible exception, $C_j\le1/(3(2^\lambda-1))<8192$ as in W2777. The final term adds at most $1/2$ since $t_m\ge\beta(m-1)+1$. Thus $y-C_j\gg y$ at $y>65536$, independently of its outcome. For a smaller label each such word is on the tree to 4, where the same comparison holds. For clarity, no state repeats on a path to 4. Along any finite injective path the sum of reciprocal states is bounded absolutely. In octave $b$ disregard the last $b$ departures and the $O(2^{H_2(.55)b})$ possible starts with more than $.55b$ odd departures in the next $b$ steps. All remaining $b$-step images are distinct and at most $2\cdot3^{.55b}+(3/2)^b$, using the affine correction bounded by that of $b$ consecutive odd steps. The counts times $2^{-b}$ are summable. Consequently the product of $1+1/(3v)$ over odd departures is bounded. This proves the comparison at small labels too.

Here are details of the uniform estimates, to specify the analytic input in (6).

* First use the linear weights $3^m2^{-t_m}$ without the final exception. Apply [N2673 §§2–3](https://research-crafter.com/p/collatz/map?step=N2673) at the fixed margin $\lambda$. Its signed estimate (1) uses the joint seed and total comparison at one extra trit, for which we use N3169. It gives a bounded total at every length and convergence to a limit bounded below on units. The Haar mean of the limit is the positive survival probability of independent gaps, and uniform convergence gives a positive cylinder. One bounded initial gap can take any unit to this cylinder while meeting the slope. This is the uniform positivity argument in N2673.
* The signed comparison works with the first $\lfloor m/2\rfloor$ gaps retained as labels. Indeed in the N2673 proof compare lengths $m,m+1$ and drop constraints beyond $m-b$, where $b=\lfloor c m\rfloor$ with $0<c<\lambda/(20\alpha)$ small. From a passing prefix through $m-2b$ a subsequent violation at $j>m-b$ requires a suffix of length at least $b$ with mean below $\beta<2$. The strip bound of N2673 through $m-2b$ applies to its indicator integrated over the remaining gap words, of depth at most $2b+1$. It costs $O(m)$ times the sum of exponentially small independent-gap tails. This pays also for the allowed final drop. On the unconstrained suffix the signed comparison costs $O_A(b^{-A})$ in integrated absolute sum over totals by the joint seed input, as in N2673 (1). Apply the strip bound through $m-b$ to this absolute sum. Total shifts and the labels of earlier prefixes do not increase the bound, since one has already taken the absolute sum before adding these prefixes.
* The ratio from linear to true weights is $y/(y-C_m)$. Freeze this bounded ratio at $\lfloor m/2\rfloor$ in both rows. Its remaining error is $O(2^{-\lambda\lfloor m/2\rfloor})$ by the geometric sum with at most one final exception. Thus $\sum_t|E_l(t)|\ll_A(1+l)^{-A}$. For $t>10l$ use the bound $|E_l(t)|\ll3^lG_l(t)$ and the independent-gap exponential moment at $3/2$. This gives the first part of (6). Summing over time telescopes. The true total dominates the linear one with all restrictions, giving the lower, and the moment bound gives the upper.

### Partition and normalization

For an odd start $x>2$, take the **last** minimum of $K_j(x)-\theta j$ among dates $0\le j\le\tau(x)$ whose integer is a unit. If $3\mid x$, begin at date 1. The minimum always exists. In the infinite case apply (2) after the first unit, which remains above 2. The resulting label $y$ has strict score on its remaining segment. On reversing the initial path from $y$ the conditions are exactly the ones defining $V_m^y$. It suffices to check the preceding odd inputs. Each intervening string of halvings can only increase the length of a suffix at unchanged odd count. If the start is a multiple of three, the last backward gap ends there, explaining the exemption. Conversely all these words give the specified last minimum. A path reaching such a label cannot previously have hit 4, since its successive states would then be 1 or 2.

Thus every odd start above 2 occurs once. Length zero at $y=4$ gives no odd start and is omitted in counting. For fixed $y$, the sum of $1/x$ over these starts through $U$ divided by $\ln U$ tends to
$$
                  \frac{z_y}{(2-\alpha)\ln(2)y}.
$$
In fact $V_m=\sum_{l\le m}E_l*G_{m-l}$ by telescoping, and this measure has mass tending to $z_y$, concentrated on $t/m\to2$. For the concentration, truncate the absolutely summable sources, apply the weak law to the remaining independent gaps from each fixed source and let the truncation grow. Also $\log_2 x=t-\alpha m+\log_2 y+O(1)$. For $x\le U$ one needs only $m\ll 1+\log U$ uniformly, by the slope through $m-1$. Consequently for fixed $y$ the cutoff on lengths can be placed at $(\log_2 U)/(2-\alpha)$ with an $o(\log U)$ error in mass. To see this, leave a fixed relative margin on either side, use the concentration off the margin in Cesàro mean and then shrink it. The normalized bound is $O(1/y)$ uniformly for $U\ge2$.

Sum by (3). The harmonic mass of the odd integers through $U$ is $\tfrac12\ln U+O(1)$, so
$$
               \boxed{\displaystyle\sum_{y\in\mathcal A}z_y/y=\Delta.}     \tag{7}
$$
Restricting to failed labels gives $\sum_{y\in\mathcal F}z_y/y=\Delta(1-p)$ for logarithmic success density $p$. Extending from odd integers to all integers leaves their normalized logarithmic fraction unchanged, by summing over the powers of two. The calculation did not set $p$ to one.

## 5. Why the error is small relative to the shortfall

Define $R_{l,t}$ by the same expression as $r_{l,t}$ but using the **true** arrival, zero on a permanent miss. At a successful label the contribution of its starts to $C_n$ is $V_{n-i}(2n-s)/(yg_n)$, using zero for negative index. This holds also at 4 since $i=0$ and $n>0$. The convolution identity and (7) give
$$
      D_n=\sum_{y\in\mathcal A}\frac1y
                         \sum_{l,t}E_l(t)(1-R_{l,t}).               \tag{8}
$$
This exact signed identity makes it possible to use short prefixes for the correction even if very long delays occur.

We claim on the support of $E_l(t)$ that
$$
 |1-R_{l,t}|\ll (1+l+t)^3\big(w_n(y)+1/n\big).                     \tag{9}
$$
A permanent miss is immediate. Otherwise $i\le s\le\beta i$ including $s=i=0$ at 4. Put $b=n-i-l$ and $u=2i-s+2l-t$, so the numerator is $G_b(2b+u)$.

* If $b\ge n/2$, the maximum of $G_b$ is $O(b^{-1/2})$ and $g_n\asymp n^{-1/2}$, so $R$ is bounded. Also $|1-R|\ll (1+i+l+u^2)/n$. In fact $g_b/g_n=1+O((i+l)/n)$ by successive central ratios. For $|u|\le\sqrt n$, shifting a date by one at offset $v$ multiplies its value by $(2b+v)/(2(b+v+1))$. Summing the absolute log changes gives $O((|u|+u^2)/n)$ for large $n$. For larger $|u|$ the bounded estimate suffices. Combining the two bounds gives (9).
* Otherwise, if $l+t\ge n/100$, the crude bound $R\ll\sqrt n$ suffices. For $l+t<n/100$, $i>.49n$ and $u\ge(2-\beta)i-t\gg n$. A positive $b<n/2$ gives an exponentially small upper tail for the gap total, and $b\le0$ gives no atom there. Here $w_n(y)=1$ for large $n$.

Consequently the contribution of each label to (8), before division by $y$, is $O(w_n(y)+1/n)$. The same bound holds for $q_n(y)$, including on a miss by $J_*$. Omission of $y\ge X$ costs $O(n^{-20\delta})$. For $y<X$ omission of $l+t>L$ costs
$O_a(L^{-a}(w_n(y)+1/n))$ per label before division by $y$, for any $a>0$ by (6). If a finite hit is still unseen, $s>J_*$ gives $i\ge\theta J$ and $u\ge(2-\beta)i-L\gg\sqrt n\log n$ on the retained range. For positive $b$ the independent geometric upper tail is $O(\exp(-c\min(u^2/b,u)))$ by the exponential moment. Thus replacing $R$ by zero here costs less than any inverse power of $n$ after summation. This proves the error in (1) since $20\delta>1$.

For completeness, (9) gives $|D_n|\ll S_n$ and the reverse up to the $1/n$ term follows as in W2777 (5)–(8). Namely, on a successful label the sum $\sum_{l,t}E_l(t)R_{l,t}$ is
$$
      z_y\exp(-(2i-s)^2/(4n))+O((1+\min(i,\sqrt n))/n).
$$
To recall the argument, discard $l+t>n^{1/20}$ at arbitrary power savings by (6). For $i>\sqrt n\ln n$ use the same geometric upper tail. Otherwise use the central ratios just given, and at fixed $u$ the ratio $(2b+u)(2b+u+1)/(4b(b+u+1))$ for increasing $b$ by one. Moving from $l=t=0$ costs a relative $O((l+t)(1+i+l+t)/n)$. At $l=t=0$ summing the log ratios gives $-(2i-s)^2/(4n)+O((1+i)/n+i^3/n^2)$ for the log of $R$. Exponentiating retains Gaussian decay since $2i-s\ge(2-\beta)i$. This gives the claimed error using the first two absolute moments in (6).

By (6) and $2i-s\asymp s$ for $s>0$, the main term of the shortfall at a successful label is bounded below by $c\,w_n(y)$ before division by $y$. At a failed label the exact term is $z_y$. For every $\epsilon>0$ the error just displayed is at most $\epsilon w_n(y)+O_\epsilon(1/n)$ after adjusting the constant. Summing with $\epsilon$ sufficiently small gives $D_n\ge c' S_n-O(1/n)$, as claimed. In particular $Q_n$ need not be positive. This completes (1).

### It suffices to evaluate a single inverse layer

The proof via the signed sources also gives a version using **only positive incoming weights**, all at the same gap count. For $m=L$ replace $q_n(y)$ by
$$
             q_n^*(y)=\sum_{t\le10m} V_m^y(t)(1-r_{m,t}(y)).         \tag{10}
$$
The response difference may have either sign. No earlier layer or subtraction of two nearly equal incoming distributions is needed. Both (1) and the bound $|q_n^*(y)|\ll w_n(y)+1/n$ still hold.

Indeed first retain $l\le m$ with **all** totals in the right side of (5). The same tail estimate applies by (9), using the response set to zero on a miss by the deadline. For large $n$ every observed $i$ satisfies $i+m\le n$, so
$G_{n-i-l}=G_{m-l}*G_{n-i-m}$. The constant 1 is preserved by that same averaging. Hence the answer before cutting the totals equals the sum in (10) over all $t$, by the identity for $V_m$. This also works on a miss. Now apply (9) to the discarded part, using $V_m(t)\ll3^mG_m(t)$ from §4. The moment at $3/2$ for a single gap equals 3, so the tail even with a factor $(1+m+t)^3$ is exponentially small in $m$ since $9(2/3)^{10}<1$. There are at most $2^{10m}$ gap words to inspect. The same conclusion holds for any $m$ between two fixed positive multiples of $L$.

## 6. What the computation could rule out

Using (8)–(9) and dominated convergence gives $D_n\to\sum_{y\in\mathcal F}z_y/y$. The count at 4 reaches its limiting target along some unbounded subsequence precisely when every start reaches 1, on the inputs of §4. Equivalently it suffices to prove $\liminf Q_n\le0$. A single persistent label $y$ would contribute a limiting $z_y/y>0$. The **unconditional** version with $S_n$ in §2 needs only the finite reduction and counting. Neither vanishing is proved here.

**A finite sign check.** At $n=12$ the only odd start in the row is 105. Thus $C_{12}=8388608/70984095<1/7<\Delta$, where the last inequality follows from $\Delta=\operatorname{arctanh}(1/7)$. In a deliberately shortened scan through 65536 the only label is 4. At $L=2$ the term $q_{12}(4)/4$ is $-1/184$. Its sign is opposite to the true shortfall. This is a check on the danger of using small cutoffs as certificates.

[Exact checks](check_strict_count.py) compare the sum against direct counts, including incomplete rows and the terminal nonunit case. [StrictSampling](StrictSampling.md) explains how to use fewer paths and the scope of the numerical tests. The kernel work verifies the finite reduction in §2. It does not certify the analytic inputs or any limiting estimate.
