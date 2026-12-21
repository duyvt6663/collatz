# Adding the contributions of many failed targets without overcounting

**Written consequence of [the inverse-tree inequalities](Pressure.md).** Let $\alpha=2113/2384$, let $F_\epsilon(Y)$ count ordinary failures in $Y<z\le(1+\epsilon)Y$ with $z\equiv535\bmod576$, and put
$$
 H(X)=\sum_{\substack{a\le X,\ (a,6)=1\\a\text{ fails}}}a^{-\alpha}.
$$
All starts are positive integers. For each fixed $0<\epsilon\le1$ there is a $c_\epsilon>0$ with
$$
 F_\epsilon(Y)\gg_\epsilon Y^\alpha H(c_\epsilon Y)
 \qquad\text{for every sufficiently large }Y. \tag{1}
$$
This is uniform over **moving** targets. The sum can even include all failures after reducing $c_\epsilon$ and the implicit constant. We also have
$$
 H(X)\ge(1+2^{-72})H(X/2^{69}). \tag{2}
$$
Thus a single failure forces $H(X)\gg X^\eta$, where $\eta=\log_2(1+2^{-72})/69>2^{-79}$. The gain in exponent is tiny. The useful feature is that every target contributes its own weight at every sufficiently large scale. Even a bound $O(Y^\alpha)$ on the local count along arbitrarily large $Y$ would suffice to exclude all failures.

## A long step identifying the target

The lower certificate $(s,d)=(0.875,0.005)$ in [Pressure](Pressure.md#the-finite-inequalities) still works when we use only exponents $j\le32$. For $D=2^{30}$ the omitted integer contribution is bounded by
$$
 D^2\cdot3\cdot2^{-29}\cdot4
 <78,327,678,674 ,
$$
since $33(s+d)>29$, $2^{-(s+d)}<3/4$ and each weight is below $D$. This fits inside the verified slack.

For each failed $a\le X/2^{69}$ prime to six choose one odd predecessor
$$
 r=(2^h a-1)/3,\qquad 33\le h\le38,
$$
prime to three and nonperiodic. There are two candidates, from $2^h a\equiv4,7\bmod9$. At most one lies on a cycle because a cycle containing $a$ has a unique preceding odd state on it. We have $r<2^{37}a\le2^{-32}X$.

Expand the inverse tree from $r$ as in [the arrival-time proof](Pressure.md#turning-the-weights-into-bounds-on-arrival-times), now with $j\le32$ and threshold $3X/2^{32}$. Every leaf $v$ is a failed odd unit in $(3X/2^{32},X)$. **Leaves for distinct targets are disjoint.** From a leaf, iterate from odd state to odd state until the first exponent exceeding 32. That step goes from $r$ to $a$, so the original target is determined.

Write $t_v$ for elapsed shortcut time from a leaf to its root. The verified lower weights range from 485,767 to 436,419,309, with ratio below $2^{10}$. The upper weights at $(s_+,d_+)=(0.200,0.303)$ range from 86,663,111 to 651,140,401, with ratio below eight. Keeping the root dependence and using the upper correction cost of at most 64 gives
$$
 \sum_v 2^{-d t_v}\ge 2^{-38}(X/r)^s,\qquad
 \sum_v 2^{-d_+t_v}\le2^9(X/r)^{s_+}.
$$
Indeed $(2^{-32})^s=2^{-28}$. Hölder as before gives at least
$$
 2^{-(38\cdot303+9\cdot5)/298}(X/r)^\alpha
 \ge 2^{-39}(X/r)^\alpha
 \ge 2^{-72}(X/a)^\alpha
$$
distinct leaves per target, since $37\alpha<33$. Each contributes at least $X^{-\alpha}$ to $H(X)$, separately from all terms of $H(X/2^{69})$. This proves (2). Iterate from any fixed positive initial mass, which exists if one start fails since every orbit meets an odd number prime to three.

To obtain (1), use $X=\lfloor cY\rfloor$ for sufficiently small fixed $c>0$. Apply the same [integer placement](Local.md) to the union of all leaves at once. Its multiplicity is bounded over the whole input range independently of the targets. To include all failures $n$, use [step 1 of that placement](Local.md#1-retain-the-initial-powers-of-two) first. Its odd output $w$ prime to three satisfies $w\le2^{14}n/9$, still fails, and has at most 36 inputs. This changes the scale and constants only.

## Keeping a time window

Even restricting to visits to failed odd units $a\le Y^{1/512}$ between $2.26\log_2 Y$ and $26\log_2 Y$ shortcut steps, the count in the same class and interval is
$$
 \gg_\epsilon Y^\alpha H(Y^{1/512}) .
$$
Indeed $r\ll X^{1/512}$. Choose $A>2.26$ just below $(675/298)(511/512)$, and $B<26$ just above $25+175/512$. Uniformly over these targets, leaves with $t_v<A\log_2 X$ contribute to the lower sum at most $2^9 X^{A(d_+-d)}(X/r)^{s_+}=o((X/r)^s)$. Leaves with $t_v>B\log_2 X$ contribute at most $X^{1-Bd}=o((X/r)^s)$. The same Hölder argument, with a fixed loss in the constant, retains the claimed count. The extra $h$ steps and the placement both cost bounded time. The selected visit is the first one to that particular $a$ since $r$ is nonperiodic and the bounded placement prefix stays above $Y^{1/512}$ for large $Y$.

In particular one failure forces $\gg_\epsilon Y^{\alpha+\eta/512}$ starts in this restricted test. This still requires an upper bound on failures, since convergent targets also attract many predecessors.
