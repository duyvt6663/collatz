# Exact minimum records at the critical power

**Written proof for review.** This gives an endpoint version of [W2614 (3)](https://research-crafter.com/p/collatz/docs/W2614) for all components, including all dates and counts. It also works for long finite observation times. [W2651 §5](https://research-crafter.com/p/collatz/docs/W2651) gives this power for first hits of a fixed small table or the closed cycle, and a scalar tail for true minima. We keep the full record of the actual minimum, even when it occurs before the second cut. It uses the two cuts of [N3760](https://research-crafter.com/p/collatz/map?step=N3760) and [W2554](https://research-crafter.com/p/collatz/docs/W2554), with no injective path required. An extra issue is that a previous minimum can be lost at the second cut. We count those starts separately in §5. The elementary estimates used here are proved in [CriticalFloor](CriticalFloor.md) and [TranslatedBarrier](TranslatedBarrier.md).

## 1. Statement

Use the shortcut map $T$, odd count $K_i$, $D_i=i-\alpha K_i$ with $\alpha=\log_2 3$, $p=H_2(1/\alpha)$ and $h=H_2(t)$ with $t=.6309$. Work on
$$
 E_b=\{2^b\le v<2^{b+1}:K_i(v)>ti\text{ for }1\le i\le b\}.
$$
All logs of heights, times and indices are binary. Give each integer $v$ in this set any weight in $[0,1/v]$. At a common deadline $N$ in this octave, record the minimum $x$ through that date, the **first** date $d$ of the minimum and the count $k=K_d(v)$. Denote the total weight at each record by $W_{b,N}(x,d,k)$. We allow $N=\infty$ since every positive orbit has an attained least value. The deadline can differ across octaves.

For an absolute constant $C$, for every $N\ge C(1+b)\log(2+b)$,
$$
 \boxed{\displaystyle \sum_{x,d,k} W_{b,N}(x,d,k)^p
                      \ll (1+b)^{-3/2}.}                             \tag{1}
$$
In particular, for any such deadlines $N_b$ and $A\ge0$,
$$
 \sum_{b}\sum_{x\ge 2^A,d,k} W_{b,N_b}(x,d,k)^\gamma
 \ll_\gamma \begin{cases}
   (1+A)^{-1/2},&\gamma=p,\\
   2^{-(\gamma-p)A}(1+A)^{-3/2},&p<\gamma\le1 .
 \end{cases}                                                        \tag{2}
$$
This covers arbitrary subsets of sites, after constant rescaling for an atom bound $O(1/v)$ and a bounded adjustment for finitely many small sites. It keeps never-hitting starts in full. For true minima it gives a convergent critical-power sum for the actual minimum law, by merging records. It supplies no upper bound on the time for any particular start to get to its minimum.

To derive (2), use $b\ge A$ and sum (1) for the endpoint. For $p<\gamma\le1$ let $\beta=(\gamma-p)/(1-p)$. In octave $b=A+j$ the first-power mass in (2) is
$$
     \ll (1+A)^{-3/2}2^{-(1-p)A}2^{-(1-h)j}(1+j)^{-1/2}
$$
by [CriticalFloor (1)](CriticalFloor.md) with $J=j$ and a large enough $C$. Apply Hölder with exponents of the two bounds $1-\beta,\beta$, and sum the resulting geometric tail. The same interpolation retains a factor $2^{-\beta(1-h)J}(1+J)^{-\beta/2}$ if only $b\ge A+J$ is used.

## 2. An interior visit under the two barriers

Write $B_b=2^{pb}(1+b)^{-3/2}$, fix $D\ge 1$ and suppose that through $b$
$$
 D_i\le r+2+D\log(1+\min(i,b-i))                                    \tag{3}
$$
for an integer $r\ge0$. For a sufficiently large $G=G_D$, the number of such starts having **any** $D_i>G(1+r)$ through $b$ is
$$
                             O_D(2^{-2r} B_b).                        \tag{4}
$$

Here are details since using just the one-ended bound can lose a power of the log. Fix $i$ and put $m=\min(i,b-i)$. Under the Bernoulli tilt of [TranslatedBarrier §2](TranslatedBarrier.md) at $\rho=1/\alpha$ put $S_i=K_i-\rho i$. Specify $S_i$ with $D_i>0$ and $S_b=u$. The probability of those two values together with (3) is at most
$$
 \frac{C_D(1+r+\log(1+m)+|u|)^4}{(1+i)^{3/2}(1+b-i)^{3/2}} .
$$
Apply the three-piece argument of that section separately on $[0,i]$ and $[i,b]$, with the endpoint displacements fixed. At either occurrence of $i$, the barrier starts with depth at most $O_D(1+r+\log(1+m))$ since $S_i<0$ and $\min(j,b-j)\le m+|i-j|$. At $b$ add $|u|$. After taking out each initial depth only $O_D(\log(1+l))$ is needed at distance $l$ from the endpoint. The independence is of the two sets of increments with prescribed sums. Bounded segment lengths are covered by a constant.

There are $O_D(1+r+\log(1+m))$ possibilities for $S_i$. Undo the tilt and sum over $u\ge-\rho(r+2)$ with its geometric factor. The count at $i$ is
$$
        \ll_D 2^{O_D(1+r)} B_b
               (1+m)^{-3/2}(1+\log(1+m))^5.
$$
But the required large $D_i$ forces $1+m\ge2^{(G(1+r)-r-2)/D}$. Sum over $m$, with at most two dates at each distance, and increase $G$. This proves (4).

## 3. Keeping a finite observation budget

Choose $C_0$ large with $p(1-h)C_0/2>ph+4$, set $D=2C_0$, and take $G>4$ as in §2. Choose $p<s<h$ **after** these constants, with $(s-p)G<p/4$. Fix rational $q\in(t,\rho)$ with $h_q=H_2(q)<s$. Put $\delta=1-\alpha q$, $d_0>10+10/\delta$ an integer, and $H=4d_0$. A cut from $z$ uses the last minimum of $K_i(z)-qi$ through $L=d_0(b+1)$, at date $l$ with $k'=K_l(z)$, $w=T^lz$, $m'=l-\alpha k'$. We use [CriticalFloor (3)](CriticalFloor.md), including its strict suffix comparison. Whenever $z<v$ and $w>2C_q$,
$$
 m'\ge\delta l,\quad w\le z,\quad z=2^{m'}(w-O_q(1)),\quad
                        l\le(b+2)/\delta .
$$
In this case $w$ passes the strict $q$ test through its own octave exponent $a\le b$, and all values from $z$ up to but excluding $w$ are strictly above $w$.

One consequence of [CriticalFloor (7)](CriticalFloor.md) is needed. With $g(a)=\lceil C_1(1+a)\rceil$ for a sufficiently large fixed $C_1$, the number in octave $a$ passing the $q$ test there and staying at least $2^A$ through $g(a)$ steps, for $0\le A\le a$, is
$$
         \ll 2^{sa-(s-p)A}(1+A)^{-3/2}.                             \tag{5}
$$
Indeed the clock in that estimate at octave $a$ fits $g(a)$, and each start contributed at least $2^{-s(a+1)}$. Bounded $A$ are covered by $h_q<s$. The barrier constants in that auxiliary proof can be different from $C_0,D$ here.

At level $n\ge0$ take $U_{B,n}$ to be the maximum of 1 and
$$
 (1+b)^{3/2}\sum_{x,d,k} W_{b,N}(x,d,k)^p
$$
over $0\le b\le B$ and deadlines $N\ge g(b)+nH(1+b)$, including infinity. Use full weights $1/v$ by monotonicity and take a supremum if needed. Then $\log U_{B,0}\ll 1+B$ even by counting individuals. We will show, uniformly in integer $R\ge2$,
$$
           U_{B,n+1}\le C_2 2^{C_3 R}+C_2 2^{-cR}U_{B,n}.            \tag{6}
$$
For octaves $b\le C_4(1+R)$ a trivial count fits the first term, with a sufficiently large fixed $C_4$. For larger $b$ use the two cuts below. All recuts finish within $H(1+b)$, leaving a common deadline $N-j-l$ at fixed dates $j,l$, long enough for level $n$ in octave $a\le b$. Subtracting a finite number from infinity leaves infinity.

## 4. The first breach is before or at the minimum

Use the first $j\le 3d_0(1+b)$ with
$$
                  D_j>R+C_0\log(1+j).
$$
Writing $m=D_j$, the overshoot is at most one. The exact identity of [TranslatedBarrier (5)](TranslatedBarrier.md) gives $z=T^jv=2^{-m}(v+F_j)$ with $0\le F_j\ll2^R(1+b)^{C_0+1}$. By increasing $C_4$, we have $\log(1+F_j/v)< C_0\log((1+j)/j)$ uniformly. But $D_j-D_i>C_0\log((1+j)/j)$ for all $i<j$. Thus $z<T^iv$ for every such $i$, and $j\le d$ even for a finite minimum.

Recut from $z$. On small cuts $w\le2C_q$, $x$ is bounded and there are $O_q((1+b)^2)$ possible records. Indeed the date is either before $j+l$ or at most the first true minimum date of one of these finitely many $w$ beyond $j+l$. If the remaining horizon ends sooner this also bounds the delay. The total mass is $O(2^{-(1-h)b})$ by the test at $t$, so their powered sum is exponentially small by concavity.

Otherwise $w$ retains the minimum and its first date. Given the parameters $j,K_j(v),l,k'$ and the record $(x,d',k'')$ at $w$, the original record is exactly
$$
                     (x,j+l+d',K_j(v)+k'+k'').                     \tag{7}
$$
At fixed parameters the possible $a$ lie in a bounded interval about $b-m-m'$. For each $w$ the possible original starts lie in an interval of length $O((1+j)2^{m+m'})$ by the two affine expansions, using $F_j\le j2^m/3$. By [CriticalFloor (2)](CriticalFloor.md) at $t$, the total weight over such starts is bounded by
$$
                   C(1+j)^h 2^{-(1-h)(m+m')}/w .
$$
Sum over the $w$ in a record **before** taking the power $p$, using (7). Use subadditivity between groups. After normalization the cost at these parameters is at most
$$
 C(1+j)^{ph}(1+m+m')^{3/2}
           2^{-p(1-h)(m+m')} U_{B,n},
$$
since $(1+b)/(1+a)\ll1+m+m'$. Absorb the polynomial in $m+m'$ by half the exponential. The sum over $l,k'$ converges by $m'\ge\delta l$, paying at most $1+l$ counts at date $l$. There are boundedly many $K_j(v)$ per $j$. Sum over $j$ by the choice of $C_0$ to obtain the second term of (6).

## 5. The cut near the end of the parity word

If there was no breach, maximize
$$
              D_i-D\log(1+|b-i|)
$$
through $3d_0(1+b)$. If the maximum is less than $4R+4$, the starts satisfy (3) with $r=4R+4$. Count individuals by [TranslatedBarrier §1](TranslatedBarrier.md). Their total powered weight is $O(2^{O(R)}(1+b)^{-3/2})$. Otherwise put $r$ equal to the integer part of the maximum, and take a maximizing date $j$. Then $b/2<j<2b$ as in [CriticalFloor §4](CriticalFloor.md) and (3) holds with this $r$. At each $b,r$ delete the individuals in (4) and the exceptions of [TranslatedBarrier §1](TranslatedBarrier.md), before any grouping. The normalized cost of all deletions is bounded, by summing $O(2^{-2r})$.

Write $u=j-b$, $m=D_j$, $z=T^jv$, and recut from $z$. The arguments of CriticalFloor §4 give
$$
\begin{aligned}
 &r+D\log(1+|u|)\le m<r+1+D\log(1+|u|),\\
 &v\asymp 2^m z,\quad z<v,\quad
       \delta l\le m'\le D\log(1+l).
\end{aligned}
$$
In particular $l$ is absolutely bounded, $w>2C_q$ since $m\le R+C_0\log(1+2b)$ and $b>C_4(1+R)$, and $a=b-m+O(1)\ge b/2$ for $C_4$ large. At fixed $b,r,u$ each $w$ has at most
$$
                       O(2^R(1+r)^{C_5})
$$
original starts. Indeed $l$ is bounded and there are at most two immediate preimages. For each $z$, after the deletions all corresponding starts agree by date $\min(j,M_r)$ as in [CriticalFloor (6)](CriticalFloor.md). Here the first barrier controls the affine interval at that early date. This argument uses no information on when the minimum occurred.

**If $j\le d$**, the recut cannot cross the first minimum since every proper earlier value in the recut is strictly larger than $w$. Therefore (7) applies. At fixed $b,r,u$ we have boundedly many choices for $a,K_j(v),l,k'$. By grouping as in §4 the normalized cost is at most
$$
               C(1+r)^{C_6}2^{pR-pm} U_{B,n}.
$$
We use $v\asymp 2^m w$ and $a\ge b/2$. Sum over $u$ and $r\ge4R+4$ to get the second term of (6).

**If $d<j$**, (7) could be false. For $d\le b$ the deletion in (4) gives $D_d\le G(1+r)$. For $b<d<j$ the maximizing property gives $D_d\le r+1+D\log(1+|u|)$. Thus in both cases
$$
 x=T^dv\ge 2^{b-D_d}\ge2^A,\qquad
 A=\lfloor b-G(1+r)-D\log(1+|u|)\rfloor .
$$
We have $A\ge b/2$ on increasing $C_4$, since $r\le R+C_0\log(1+2b)$. The point $w$ and its remaining path through the deadline stay at least $x$. Apply (5) to these $w$ with the available time. Count their preimages as **individuals**, paying $2^{-pb}$ for each. After normalization, for fixed $b,r,u$ the cost is
$$
 \ll 2^R(1+r)^{C_5}2^{-sm+(s-p)(G(1+r)+D\log(1+|u|))}
 \ll 2^R(1+r)^{C_5}2^{-3pr/4}(1+|u|)^{-pD}.
$$
It sums to a bounded quantity since $p>1/2$, $r\ge4R+4$ and $pD>1$. This deals with the earlier minima, completing (6).

## 6. Finish

For fixed $B$ choose $R=\max(2,\lceil\log U_{B,n}/(C_3+c)\rceil)$ in (6). Then $U_{B,n+1}\ll U_{B,n}^{C_3/(C_3+c)}$. Thus $U_{B,n}$ is bounded uniformly for $n=\lceil C_7\log(2+B)\rceil$ with $C_7$ sufficiently large. Apply this with $B=b$ to get (1).

In [Lean](Relaunch/MinimumRecord.lean), `retain_record` checks the finite implication (7) given $j\le d$, the horizon, a last rational-score minimum, and the explicit lower threshold on $w$. It does not assume that the cut precedes the minimum. The case $d<j$ and the analytic estimates are written proofs.

The [replay](check_minimum_records.py) checks finite deadlines, lost minima at cuts made after $d$, regrouping by the common remaining horizon, and the count of records at small cuts. Its shortened barriers exercise both branches. It cannot check the limiting inequalities or give practical values for the absolute constants.
