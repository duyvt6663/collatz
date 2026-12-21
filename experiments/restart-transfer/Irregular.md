# How much repetition does a single integer force?

Two different questions arise from [N4259](https://research-crafter.com/p/collatz/map?step=N4259). How often must weighted sums of the states agree? How long must the same row pattern recur? The first question admits an exact test for a single fixed integer. It remains unknown whether these equalities force long identical row patterns. The existence of a permanent survivor of the [partial map](README.md) remains open.

## One path, exponentially many equal sums

Take $n$ legal steps starting at any $x_0\ge2$, with states $x_0,\ldots,x_n$. Put $W=\prod_{i<n}w_i$ and $M=\prod_{i<n}f_i$. From $w_i x_{i+1}=f_i x_i-\delta_i$, with $(w,f,\delta)=(2,3,1)$ on A and $(8,9,0)$ on B, we have
$$
 \frac98 x_i\le x_{i+1}\le\frac{f_i}{w_i}x_i,\qquad
 \frac{f_i}{w_i}(x_i-1)\le x_{i+1}-1.
$$
The five possible coefficients at every site give $5^{n+1}$ sums $\sum c_i x_i$ with $0\le c_i\le4$. They are integers between zero and $4\sum x_i\le36 x_n\le36x_0 M/W$. So one **exact** sum is attained at least
$$
 \frac{5^{n+1}}{1+36 x_0(3/2)^n}
$$
times. In particular it has **more than $3^n$** representations once $8x_0\le2^{\lfloor n/7\rfloor}$. See the [growth bounds](Relaunch/Growth.lean) and `Packet.exponential_fiber` in [Forward](Relaunch/Forward.lean). This repetition persists modulo every modulus. Here the choices use all consecutive sites.

With coefficients through eight, one can force the difference of the two slopes to be exactly $1/W$. This [separate written result](Unit.md) also gives a test on one infinite word with just logarithmically many extra rows. The [sharpness proof](UnitSharp.md) exhibits a genuine finite path requiring eight.

## A fixed budget, even when the tested words change

Here is a converse in terms of concentration of weighted sums. It requires only bounded height relative to the slope. It permits unrelated row choices at different depths.

For $n\ge1$, pick an $n$-row word **beginning with B**, and integers $H\ge0,T>0$. Use a fixed nonnegative integer budget $B_{\rm cap}$. Require
$$
 (15(n+1)+54)H<T,\qquad HW\le B_{\rm cap}M.
$$
Pick residues $r_0,\ldots,r_n$ modulo $4T$ satisfying
$$
 f_i r_i\equiv w_i r_{i+1}+\delta_i\pmod{4T}.
$$
Count the coefficient vectors $c\in\{0,1,2,3,4\}^{n+1}$ whose least nonnegative residue of $\sum c_i r_i$ belongs to $[1,H]$. **Pass if at least $5^n$ vectors count**, exactly one fifth of the available choices or more.

**Theorem.** Some $u\equiv9\pmod{18}$ survives forever if and only if there is a fixed $B_{\rm cap}$ for which such tests pass at arbitrarily large depths. In Lean, [`Packet.Passes B n`](Relaunch/Recover.lean) counts $n$ rows **after** the initial B, so the test here is `Packet.Passes Bcap (n-1)`. The equivalence is [`Packet.survivor_iff_packets`](Relaunch/Irregular.lean).

### From one integer to many small sums

Every survivor above one visits a B and returns to $9\bmod18$ infinitely often by [Basic](Relaunch/Basic.lean). Start the test at a B input $x_0$. Take $B_{\rm cap}=36x_0+1$, $H=\lfloor36x_0M/W\rfloor+1$, and any sufficiently large $T$. The budget follows from $W\le M$. Use the ordinary states for the residues. Every nonzero choice counts by the growth bounds. This works at every depth.

### Recovering an integer from one fifth

1. Adjoin the all-zero choice to the passing choices. Every resulting score residue is in $[0,H]$. On deleting any coordinate $i$ there are only $5^n$ possible remaining vectors. Thus two choices differ only at $i$, by some $d$ with $1\le|d|\le4$. Their score difference $s$ satisfies $d r_i\equiv s\bmod 4T$ and $|s|\le H$. Multiply by $12/d$ and divide by four. The result is an integer $z_i$ with $3r_i\equiv z_i\bmod T$ and $|z_i|\le3H$. Indeed $(12/d)s$ is divisible by four by the congruence. See [Packet](Relaunch/Packet.lean).
2. The row congruences now give exact equations $f_i z_i=w_i z_{i+1}+3\delta_i$, since each error has magnitude at most $51H+3<T$. A positive passing choice with residue $s$ gives $\sum c_i z_i=3s$ by the same reasoning, using $(12(n+1)+3)H<T$. If $z_0\le0$ all later values are nonpositive, contradicting this identity. See [Extract](Relaunch/Extract.lean).
3. The first B forces $8\mid z_0$ and $9\mid z_1$. Hence $y=z_1/3\ge3$ is an ordinary integer divisible by three. All later $z_i$ are divisible by three and the equations give the prescribed rows from $y$. The first site $z_0/3$ may be fractional. Applying the lower growth bound after scaling by three gives $M(z_0-3)\le W(z_n-3)\le3WH$, so $z_0\le3(B_{\rm cap}+1)$. In particular $y\le2(B_{\rm cap}+1)$. See [Recover](Relaunch/Recover.lean).
4. These possible $y$ form a finite set independent of depth. If all stopped, their stopping dates would have a finite maximum. A longer passing test contradicts that maximum. The surviving $y$ has a later return to $9\bmod18$.

The [sharpness examples](Sharp.md) include a family with fixed cap one and **exactly one fewer** passing choice at every length $n\ge12$. These words cannot be realized from any uniformly bounded nontrivial site-one input. The check counts choices with multiplicity and makes no statistical assumptions.

To exclude every survivor via this criterion, one must show that at each fixed budget, all sufficiently deep tests fall below one fifth. This is an equivalent problem. The counting argument alone does not supply the missing upper bound.

## Where row matching helps and where it stops

* [Forced matches](ForcedMatches.md) give a two-sided match and exact divisibility on any large enough sample of one orbit. An [exchange of AB and BA](Swap.md) instead gives a signed congruence.
* [Copies](Copies.md) gives a written restriction on a single survivor. At every sufficiently large scale, at least a fraction $2\log_3 2-1-o(1)$ of the rows lie outside **every** repeated interval of fixed positive relative length, even allowing a fixed number of mismatches. It uses the Subspace Theorem, with an ineffective threshold.
* [Minimum](Minimum.md) and [DelayedMinimum](DelayedMinimum.md) give a complementary limitation. The smallest possible supremum of the repeated-width ratios is $8192/2187$. A qualifying symbolic path attains it, as do terminating integer examples continuing arbitrarily long past the candidate dates of any fixed initial batch of restarts. The integer varies. These are written proofs supported by finite checks.
