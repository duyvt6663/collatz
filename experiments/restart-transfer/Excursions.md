# Counting first entrances by the time still needed after entry

**Written proof for independent review.** These estimates use the existing [pressure certificates](Pressure.md) and [placement](Local.md). They give a quantitative obstruction to the desired upper bound on failures. That upper bound remains open.

Use the shortcut map $T$ with even rule $x/2$ and odd rule $(3x+1)/2$. Let $D(x)$ be the first time to one, possibly infinite. For fixed $0<\epsilon\le1$, put
$$
 I_Y=\{z:Y<z\le(1+\epsilon)Y,\quad z\equiv535\pmod{576}\},\qquad L=\log_2Y.
$$
Write $\tau=\tau_H(z)$ for the first visit to $[1,H]$ and $v=T^\tau z$ when it exists. Let
$$
 V_H=\{v:H/2<v\le H,\ 3\nmid v\}.
$$
Every first entry from $I_Y$ with $H<Y$ belongs to $V_H$. Only a halving can cross, and $T$ preserves the property of being prime to three. The elements of $V_H$ correspond bijectively to odd positive integers prime to three up to $H$ by stripping powers of two.

## Main conclusions

Select the labels $S\subseteq V_H$ by $D(v)>b$ for any finite $b\ge0$, or by $D(v)=\infty$. Write $M=|S|$ and $N$ for the number of distinct $z\in I_Y$ with $AL<\tau\le BL$ and $v\in S$. The constants below are uniform over these choices.

1. If $H\le Y^{1/20000}$ and $(A,B)=(1.985,3.17)$, then
$$
 N\gg_\epsilon M(Y/H)^{9017/11250}.
$$
   Even at $H\le Y^{1/1000}$ the same holds with $A=1.98$. For $H\le Y^{9/100}$ and $(A,B)=(2.05,41)$ one gets $N\gg_\epsilon M(Y/H)^{2113/2384}$. In all three cases a single selected label gives more than order $Y^{4/5}$ starts.

2. For $H\to\infty$ and **one ordinary failure anywhere**, the following numbers of failures are necessary with *first entrance* between $1.98L$ and $BL$. Write $\beta=2113/2384$.

| Allowed $H$ | $B$ | Exponent $\alpha$ | Lower bound |
|---|---|---|---|
| $H\le Y^{1/384}$ | $19/6$ | $9017/11250$ | $\gg Y^\alpha H^{\beta-\alpha}$ |
| $H\le Y^{1/42}$ | $151/44$ | $46447/57000$ | $\gg Y^\alpha H^{\beta-\alpha}$ |
| $H\le Y^{1/8}$ | $25$ | $2113/2384$ | $\gg Y^\alpha$ |

   Thus one may enlarge the cutoff in [the fast-entry test](Fast.md) to $Y^{1/384}$ and reduce its upper time to $(19/6)L$. No density theorem is required. In fact [the weighted predecessor estimate](Incoming.md) permits multiplying every lower bound in this table by $H^\eta$ with the same $\eta>0$ as there.

3. A finite upper bound has consequences even at one scale. Suppose at most $O(Y^{4/5})$ starts with $1.98L<\tau\le3.17L$ are still missing one by an integer time $n$. Put $b=n-\lfloor1.98L\rfloor-1$. For $H\le Y^{1/1000}$ every odd unit $a\le H$ reaches one by $b$, for all sufficiently large such $Y$. For $H=Y^{1/384}$ the same conclusion holds for every odd unit $a\le Y^{0.00186}$. The analogous larger window in part 1 with $H=Y^{9/100}$ gives all odd units up to $H$ by $n-\lfloor2.05L\rfloor-1$.

Here an odd unit is an odd integer prime to three. The lower bounds in part 1 are collective over all selected labels. The argument permits individual labels to have fewer arrivals.

## Two candidates per label suffice

For each $v\in S$, use both exponents $3\le j\le8$ with $2^jv\equiv4,7\pmod9$. There are exactly two since two has order six. Then
$$
 r=(2^jv-1)/3
$$
is an odd unit above $H$ and below $86H$ for $H\ge4$. It first enters $[1,H]$ at $v$ in exactly $j$ steps, including when $v$ is even. All intervening states are even and exceed $H$. These $2M$ candidates are distinct by the deterministic first visit and its time.

Discard $r$ if a positive integer prime to three at most $H$ has a forward orbit through $r$. For a discarded candidate choose the **last** state $m\le H$ before that occurrence of $r$ on such a path. Then $Tm>H$, so $m$ is odd, prime to three and $m>(2H-1)/3\ge H/2$. Its first return to $[1,H]$ is $v$, and $D(m)\ge D(v)$ since $m>1$ and the excursion stays above $H$. Thus $m\in S$. This assignment is injective. The first excursion from $m$ has just one last odd state above $H$ before it returns, namely $r$. Hence **at least $M$ candidates remain**.

Each retained $r$ is nonperiodic since it reaches $v\le H$. Every inverse path on units from $r$ stays above $H$, and paths for distinct retained roots have disjoint vertices. Otherwise a common vertex would have two different last odd states before its first entrance. This proof needs only that the selection of labels is closed under the preceding excursion from such an $m$.

## A uniform inequality for the selected labels

Choose one row below from [the timed inverse-tree proof](Pressure.md#turning-the-weights-into-bounds-on-arrival-times). Write $s_+=0.200$, $d_+=0.303$, $R=Y/H$, $p=d/d_+$ and $\alpha=(s-p s_+)/(1-p)$.

| $s$ | $d$ | $\alpha$ | $(s-s_+)/(d_+-d)$ |
|---|---|---|---|
| $0.468$ | $0.168$ | $9017/11250$ | $268/135$ |
| $0.547$ | $0.132$ | $46447/57000$ | $347/171$ |
| $0.875$ | $0.005$ | $2113/2384$ | $675/298$ |

For fixed $\theta<1$, $4\le H\le Y^\theta$, and
$$
 A<(1-\theta)(s-s_+)/(d_+-d),\quad B>A,
$$
we claim the following estimate with constants independent of $b,H,Y$.
$$
 M\ll N R^{-\alpha} + Y^{1-Bd}R^{-s}. \tag{1}
$$
This holds also for the selection of all labels, by the same proof.

Take exactly $M$ retained roots and grow the trees from [Pressure](Pressure.md) at $X=\lfloor c_\epsilon Y\rfloor$, stopping when an odd state exceeds $3X/2^{64}$. Each leaf $x$ is below $X$, and its cost to its root is $t_x$. The lower and upper weights there are positive and uniformly bounded on units for each fixed certificate. Keeping the root mass $w(r)r^{-s}$ or $w_+(r)r^{-s_+}$ and using $r\asymp H$, the sums over all trees satisfy
$$
 \sum_x2^{-dt_x}\gg MR^s,\qquad
 \sum_x2^{-d_+t_x}\ll MR^{s_+}.
$$
Place all leaves at once in $I_Y$ as in [the placement proof](Pressure.md#placing-the-starts-in-the-exact-class). The multiplicity is bounded and the extra cost including the final $j$ steps is bounded by $C_\epsilon$. Every state in the initial placement segment is $\gg_\epsilon Y>H$ for sufficiently large $Y$. Hence $t_x\le\tau\le t_x+C_\epsilon$ with the prescribed entry label.

The contribution to the first sum from $t_x\le AL$ is $O(MR^{s_+}Y^{A(d_+-d)})$, absorbed by the strict condition on $A$. The part from $t_x>BL-C_\epsilon$ is $O(Y^{1-Bd})$ since the trees are disjoint with at most $X$ leaves in total. The remaining leaves give $O(N)$ occurrences by placement. Hölder bounds their contribution by $O(N^{1-p}(MR^{s_+})^p)$. Thus
$$
 MR^s\ll Y^{1-Bd} + N^{1-p}(MR^{s_+})^p .
$$
Taking the larger term proves (1), also trivially for $M=0$.

## Deductions

For part 1, $1-Bd<s(1-\theta)$ makes the second term of (1) uniformly $o(1)$. Absorb it for integer $M\ge1$. In all three cases $\alpha(1-\theta)>4/5$.

For part 2, fix any odd unit that fails, available from the orbit of one failure. [The fixed-target bound](Pressure.md) applied in $(H/2,H]$ gives $M\gg H^\beta$ for failed labels. Alternatively [the weighted estimate](Incoming.md) in that same interval gives $M\gg H^{\beta+\eta}$. Each table row has $1-Bd=s$ and $\beta>s$, so $H^s=o(M)$ absorbs the second term of (1). This proves the table.

For part 3, a selected label with $D(v)>b$ implies $D(z)>n$ since the first entry takes at least $\lfloor AL\rfloor+1$ steps. If $b<0$, every label qualifies and the same argument for all labels contradicts the assumed bound for large $Y$. For the smaller cutoff and the larger time window apply part 1. Removing initial powers of two can only reduce $D$, so every corresponding odd unit reaches one by $b$.

For $H=Y^{1/384}$, (1) gives
$$
 M\ll Y^{2489/4320000}+Y^{527/800000}\ll Y^{527/800000}.
$$
Suppose some odd unit $1<a\le Y^{0.00186}$ has $D(a)>b$. Take a nonperiodic odd predecessor prime to three of size comparable to $a$, using one of the two exponents from 3 to 8. At most one candidate lies on a cycle through $a$. Apply the last pressure row without time restrictions to its tree at scale $H$, with placement in $(H/2,H]$. The root is $o(H)$, so the same mass bounds and Hölder give $\gg(H/a)^\beta$ distinct labels reaching $a$. No such orbit can reach one before the odd target $a>1$. All these labels satisfy $D(v)>b$, yet $\beta(1/384-0.00186)>527/800000$, a contradiction.

[Exact checks](check_excursions.py) verify the exponent comparisons and exercise the excursion matching on finite trajectories. The pressure inequalities themselves use [the separate integer checker](check_pressure.py). These arguments identify how failure and delay information would propagate. They give no bound on the number of labels that actually fail.
