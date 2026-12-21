# A uniform 0.89 exponent with a logarithmic time limit

**Written proof with integer certificates for independent review.** This complements [the explicit bounds from Gemini's table](Gemini.md) with a larger exponent and a shorter deadline. The proof does not give numerical values for the implied constants. The argument uses a one-sided version of [the bounded time construction](Clock.md).

Let $T$ halve even inputs and send odd inputs to $(3x+1)/2$. An ordinary trajectory counts that odd step as two steps, first $3x+1$ and then a halving. Write $\alpha=\log_2 3$, $\beta=0.89$. Fix $0<\epsilon\le1$.

**First entrance.** There are constants $K,c_0>0$ depending only on $\epsilon$ such that for every $H\ge1$, every integer $H/2<v\le H$ prime to three and every $Y\ge KH$, at least
$$
              c_0(Y/H)^{0.89}
$$
distinct $Y<z\le(1+\epsilon)Y$, $z\equiv535\bmod576$ first enter $[1,H]$ at exactly $v$. They do so within both deadlines
$$
        4\log_2(z/H)\ \text{shortcut steps},\qquad
        (4+3/\alpha)\log_2(z/H)<8.51\ln(z/H)\ \text{ordinary steps}. \tag{1}
$$
The entry step is a halving. Passing from the shortcut to ordinary time cannot introduce an earlier entry since all inserted states exceed their preceding odd inputs.

**Consequences.** Every positive target $a$ prime to three has $\gg(X/a)^{0.89}$ predecessors below $X$ reaching it within $8.51\ln(n/a)$ ordinary steps from the start $n$, uniformly for $X>a$. Use $H=v=a$, $Y=X/3$, $\epsilon=1$ and use $a$ itself when $X/a$ is bounded. In particular
$$
                 \operatorname{countReachWithin}(8.51,X)\gg X^{0.89}
$$
for integers $X\ge2$. For arbitrary $a$ we may instead count starts reaching the orbit of $a$ within $8.51\ln n$ steps. Strip the twos from $a$ to get an odd $w$, then use the target $(3w+1)/2\le2a$, prime to three. Once again $a$ itself covers bounded $X/a$.

If one landing value fails, all of its first entrants fail. Counts add over distinct landing labels. For example, take $H=Y^{1/10}$. **Even one** failed label then forces $\gg Y^{0.801}$ failed starts in the stated residue class within (1). Consequently $O(Y^{4/5})$ failures in this test for unbounded $Y$ implies ordinary Collatz. Indeed any failed orbit provides a fixed odd unit $a$ that fails, and the unique $2^d a\in(H/2,H]$ is then a failed label at every sufficiently large scale. The same argument permits every fixed power $H=Y^\theta$ with $0<\theta<9/89$. We have no such upper bound. This test allows a later deadline than [the one-date test](ExactDate.md). It also applies if we use only the [sparse list of possible minimum witnesses](LandingList.md). Use the same construction of the list at height $H$, choosing either fixed band. No date or odd count needs to be imposed for (1). One listed failure is still enough.

## The additional inequalities

We need the following restricted family, where $f=4\alpha/3$. For each $0\le q\le\beta$ put $s(q)=(4q-\beta)/3$. There are positive weights $W_q$ on units modulo $3^{16}$, continuous in $q$, satisfying
$$
 \sum_{1\le j\le64,\;2^j v\equiv4,7\ (9)}
 3^{s(q)} 2^{-qj} W_q((2^j v-1)/3)>W_q(v). \tag{2}
$$
At $q=0$ this holds with $W_0=1$ even using only $6\le j\le17$.

For $0\le q\le0.730$, the weights of [Clock](Clock.md#how-to-check-1-and-2) at $c=2.03$ suffice, since
$$
 q+(q-0.8001)/1.03 \le (4q-0.89)/3.
$$
For the remaining intervals the [new driver](check_landing_power.py) verifies 514,080,594 lifted unit inequalities using [the same integer checker](pressure.cpp) as [Pressure](Pressure.md). For endpoints $a/1000,b/1000$ use the single lower coefficient
$$
       3^{(4b-890-\lceil211(b-a)/100\rceil)/3000}2^{-bj/1000}
$$
for every $q$ in the interval. Indeed the base-three log of the desired coefficient has slope $4/3-j/\alpha\le 4/3-1/\alpha<211/300$. This controls any loss on going left from the right endpoint. The driver rounds down once more at scale $2^{30}$. The direct check covers all lifts of every unit, with no omitted terms needed beyond $j=64$.

Lift to one common period. Each strict vector works on an open neighborhood of its closed interval by continuity and finiteness. Interpolate vectors on small overlaps by convex combinations as in [Clock](Clock.md). This includes the junction at $0.730$. All inequalities have a uniform positive margin in the ratio of the two sides.

## Only the upper time limit is needed

Start an inverse tree at a sufficiently large odd unit $r$. For a node $x$ at odd depth $n$ and total shortcut time $t$ back to $r$, let $d=fn-t$. Fix a large constant $M$ and keep only children with $d'=d+f-j\le M$. There is **no lower restriction on $d$**. Put $q_M(d)=\beta$ for $d\le0$, zero for $d\ge M/2$, and interpolate linearly in between. Assign the mass
$$
 x^{-\beta} W_{q_M(d)}(x)\,
           2^{-\int_0^d(\beta-q_M(a))\,da}.
$$
This is uniformly comparable to $x^{-\beta}$ since the integral vanishes on the unbounded side.

For $M$ sufficiently large the children have total mass greater than the parent's. If $d<M/2$, all legal edges are retained. Otherwise use just $6\le j\le17$, all of which decrease $d$. For $q=q_M(d)$ the mass ratio along an edge $x\to u_j=(2^jx-1)/3$ is bounded below by
$$
 (1-o(1))2^{-\beta(j-\alpha)-(\beta-q)(f-j)}
 \frac{W_q(u_j)}{W_q(x)}
 =
 (1-o(1))3^{s(q)}2^{-qj}\frac{W_q(u_j)}{W_q(x)}
$$
uniformly as $M\to\infty$. Here $u_j<2^jx/3$, the integral increment differs from $(\beta-q)(f-j)$ by $O(64^2/M)$, and uniform continuity with a positive minimum controls the weight ratio. Apply (2).

At odd depth $n$ with intermediate costs $t_i$, the exact value is
$$
 x=2^{t-\alpha n}\left(r-\sum_{i=1}^{n}3^{i-1}2^{-t_i}\right).
$$
Since $t_i\ge fi-M$ with $f>\alpha$, the sum is bounded by a fixed geometric series. Choose $r$ so large that the bracket is at least $r/2$. Since $n\le(t+M)/f$,
$$
 \log_2(x/r)\ge t/4-3M/4-1,\qquad
 t+n\le(4+3/\alpha)\log_2(x/r)+O(1). \tag{3}
$$
The constants are independent of $r$.

## First entrance, size and class

First choose the small fixed scale $X=c_\epsilon Y$ from [the placement argument](Pressure.md#placing-the-starts-in-the-exact-class). The construction there takes any odd unit $x\in(3X/2^{64},X]$ to a start $z$ in the required interval and class that reaches $x$ in bounded time, with bounded multiplicity. All states in this added segment are $\gg_\epsilon Y$. Write $P$ for a uniform bound on the additional ordinary steps.

Next choose $j_0$ large and fixed. Given $v$ as in the theorem choose $j_0\le h\le j_0+5$ with $2^hv\equiv4,7\bmod9$, and set $r=(2^h v-1)/3$. The time from $r$ to $v$ is $h$ shortcut steps and $h+1$ ordinary steps. Earlier values exceed $H$ because $r>H$ and $2v>H$. We have $\log_2(r/H)\ge h-3$ for large enough $j_0$. Thus (3) keeps **every** odd tree node above $H$ by taking $j_0$ large. The intermediate evens exceed the next odd input.

Expand while $x\le3X/2^{64}$, taking $K$ large so that the root is inside this cutoff. The tree is finite by (3). Every leaf is in $(3X/2^{64},X]$. Every node determines its path by following the forward orbit to its first visit to $[1,H]$, whose last odd input is $r$. Thus nodes are distinct. Summing mass gives $\gg (X/r)^\beta\gg_\epsilon(Y/H)^\beta$ leaves. Apply the placement and enlarge $K$ if necessary so it too stays above $H$.

Finally $\log_2(z/H)\ge\log_2(x/r)+h-3$ since $z\ge x$. The total times are bounded by $t+P+h$ and $t+n+P+h+1$ respectively. In (3) the coefficient of $\log_2(x/r)$ is at least four in both bounds, so the extra $h-3$ in the logarithm absorbs these additions by choosing $j_0$ sufficiently large after $P,M$. This proves (1), using $1.5849<\alpha$ and $\ln2>0.693$.

The asymptotic construction is written. [Landings.lean](Relaunch/Landings.lean) checks the numerical time conversion given these elementary logarithm estimates, as well as separate finite counting and descent lemmas.
