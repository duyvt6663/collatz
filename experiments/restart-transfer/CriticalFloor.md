# A finite opposing bound at the critical entropy of actual high minima

**Written proof for independent review.** For the [N5499](RankLaw.md) test we need an upper on the part where a trajectory stays above a prescribed floor **up to a finite deadline**. [W2651 (4)](https://research-crafter.com/p/collatz/docs/W2651) obtains the endpoint estimate of [W2614 (1)–(2)](https://research-crafter.com/p/collatz/docs/W2614) for true infinite minima. Here the same upper works after only a constant times the number of bits in the threshold and launch cutoff. The clock uses the gap between the current octave and the floor. We also allow multiples of three and arbitrary weights up to $1/v$. [MinimumRecords](MinimumRecords.md) addresses a different issue, keeping the date and odd count of the actual minimum even when a cut would pass it.

The two barriers follow [N3760](https://research-crafter.com/p/collatz/map?step=N3760) and [W2554](https://research-crafter.com/p/collatz/docs/W2554). Compare the two cuts of W2651 §§2–3. The elementary part is §§1–5, using [TranslatedBarrier](TranslatedBarrier.md). The transfers in §6 state the additional project inputs.

## 1. What is counted?

Write $T(2u)=u$, $T(2u+1)=3u+2$, $\alpha=\log_2 3$, $\rho=1/\alpha$, $D_j=j-\alpha K_j$ for the odd departure count $K_j$ through $j$ steps. Let
$$
 X_N(v)=\min_{0\le j\le N}T^j v,\qquad X(v)=\min_{j\ge0}T^j v .
$$
Use base-two logs, binary entropy $H_2$, and
$$
 t=.6309,\quad q=.63091,\quad t<q<\rho,\qquad
 h=H_2(t)>h_q=H_2(q)>p_*=H_2(\rho).
$$
Let $E_b$ consist of all integers $v$ in $[2^b,2^{b+1})$ with $K_i(v)>t i$ for $1\le i\le b$. We need no restriction modulo three here. For **any** nonnegative weights $\omega(v)\le1/v$ there is an absolute constant $C$ such that for integers $A,J\ge0$, with $N_{A,J}=\lceil C(1+A+J)\rceil$,
$$
 \boxed{\displaystyle
 \sum_{b\ge A+J}\ \sum_{\substack{v\in E_b\\X_{N_{A,J}}(v)\ge2^A}}\omega(v)
 \ll \frac{2^{-(1-p_*)A}}{(1+A)^{3/2}}\,
      \frac{2^{-(1-h)J}}{\sqrt{1+J}} .}                             \tag{1}
$$
There is a small distinction between $1-p_*=.05004447\ldots$ and $1-h=.05002145\ldots$. Both the endpoint and the extra $(1+A)^{-3/2}$ matter in the comparison to bounds for each exponent strictly below $1-p_*$. We give no practical size for $C$ or the implicit constants.

## 2. Two elementary interval estimates

At either of the fixed rational slopes $\theta=t,q$, the count of strict words of length $n$ is $O_\theta(2^{H_2(\theta)n}(1+n)^{-3/2})$. For $\theta=c/e$ in integers give letters the weights $e\,{\rm bit}-c$. At positive total $d$ at most $d$ starting positions of the cyclic word have strictly positive partial sums. From one such position the heights at successive good positions are strictly increasing integers in $[0,d)$. Average over rotations. Above $\theta n$ the binomial coefficients decrease geometrically, and the first is $O(2^{H_2(\theta)n}/\sqrt{1+n})$. The resulting factor $1/n$ gives the assertion. By parity permutation, on any interval of length $W\ge1$ in the octave of exponent $b$ the count of integers passing the corresponding test through $b$ is
$$
               O_\theta\left(\frac{W^{H_2(\theta)}}{(1+\log W)^{3/2}}\right).       \tag{2}
$$
Use the first $\lfloor\log W\rfloor$ letters and at most two periods when $W\le 2^b$, and the full octave otherwise, adjusting the absolute constant for bounded lengths.

For a cut at $z$, choose $l$ to be the last minimum of $K_i(z)-qi$ in $0\le i\le L$, and put $k=K_l(z)$, $w=T^l z$, $m'=l-\alpha k$. Then every suffix ending at $l$ has odd fraction at most $q$. With $\delta=1-\alpha q>0$, $B=1/q-\alpha>0$ and $C_q=1/(3(2^B-1))$,
$$
      m'\ge\delta l,\qquad
      z=2^{m'}(w-E),\qquad 0\le E\le C_q(1-2^{-Bk}).                  \tag{3}
$$
Indeed expand the affine recursion. The contribution to $w$ from the $j$th odd step counted backwards is at most $2^{-Bj}/3$ by the suffix condition. If $w>2C_q$, then $z\le 2^{m'}w$ and $z\ge 2^{m'-1}w$. Also $z\ge w$ by $m'\ge Bk$ and the sharper bound on $E$. For $l>0$ the inequality $z>w$ is strict since either $k>0$ and $w>C_q$ or all steps are even. The same argument applies to every nonempty suffix ending at the cut. After $l$, all nonempty prefixes through $L-l$ are strictly above slope $q$.

The [Lean proof](Relaunch/MinimumRecord.lean) verifies existence of the last cut, the suffix and subsequent prefix inequalities, and strict comparison to the earlier integer inputs when the endpoint is at least $M>0$ with $(3M+1)^c<2^e M^c$ for the slope $c/e$. It checks this last condition for $M=65536$ and both numerical slopes. The uniform affine interval bound (3) is a written argument.

We use $A$ larger than an absolute constant, so that $2^A>2C_q$. Bounded $A$ in (1) follows immediately from (2) for $t$ and geometric summation.

## 3. A contraction for starts at the higher slope

Use $s=(h+h_q)/2$. For later use, §§2–5 work without change for any fixed rational $t<q<\rho$ and any fixed $h_q<s<h$, with constants depending on them. Take an integer $d_0>10+10/\delta$, $j_0=3d_0$, $H=j_0+d_0$. For fixed $A$ let $Y_{b,n}$ be the starts in octave $b\ge A$ passing the strict $q$ test through $b$ and satisfying
$$
                  X_{(1+nH)(b+1)}(v)\ge2^A .
$$
Let $i=b-A$ measure the distance from the floor in octaves. Use the normalized count
$$
 U_n(i)=(1+A)^{3/2} 2^{-p_*A-si}|Y_{A+i,n}|,\qquad
 B_A^{(s)}=\frac{2^{-(s-p_*)A}}{(1+A)^{3/2}} .
$$
First $U_0(i)\le C_1 2^{C_1 i}$. Indeed even the initial $b$ steps stay above the floor, so for every $j\le b$
$$
 D_j\le i+1+b\log(1+2^{-A}/3)\ll 1+i .
$$
Use the exact height product with one factor $1+1/(3y)$ at each odd state $y$, and $b=A+i$. The first estimate of [TranslatedBarrier §1](TranslatedBarrier.md) gives the assertion. Crucially the exponent paid here is proportional to $i$, even when $A$ is very large.

We prove that for every integer $R\ge1$, with fixed constants $C_2,C_3',c>0$,
$$
 U_{n+1}(i)\le C_2 2^{C_3'R-(s-p_*)i}
       + C_2 2^{-cR}\max_{0\le e\le i}U_n(e).                       \tag{4}
$$
The octave $b$ is fixed on the left. Multiplying the normalization by $v^{-s}2^{s b}$ changes it by only a bounded factor, so we may equivalently sum weights $v^{-s}$ and divide by $B_A^{(s)}$.

Throughout consider $v\in Y_{b,n+1}$. In (5) and the maximum below the letter $i$ inside the test runs over dates. In (4) and all normalized costs it denotes the fixed gap $b-A$. Octaves $b\le 2R+b_0$ may be put in the first term by (2) and $A\le b$, for a sufficiently large fixed $b_0$. For the others inspect dates through $j_0(b+1)$ and take the first breach of
$$
                   D_i(v)\le R+C_3\log(1+i) ,                         \tag{5}
$$
where $(s-h_q)C_3>h_q+3$ and $C_3\ge1$ is fixed. At a first breach $j$, the value $m=D_j(v)$ is in the unit interval just above $R+C_3\log(1+j)$ since increments are at most one. The odd count is determined by $j,m$ and has boundedly many choices given $j,R$. For $z=T^jv$, the exact expansion [TranslatedBarrier (5)](TranslatedBarrier.md) gives
$$
 v=2^m z-F_j(v),\qquad 0\le F_j(v)\le j2^m/3 .
$$
Through the inspection range, as long as (5) held at all earlier dates, $F_j(v)\ll 2^R(1+b)^{C_3+1}\le 2^{b-2}$ by taking $b_0$ large. Thus $v\asymp 2^m z$ and $z<v$ at a breach. This step controls accumulated rounding even on repeated paths.

Use (3) from $z$ with $L=d_0(b+1)$. The available horizon includes $j+L$, so $w\ge2^A$. Then $l\le(b+2)/\delta$ by (3) and $z<v$. Hence $L-l\ge b$, and the octave $b'$ of $w$ satisfies $A\le b'\le b$. There is enough time left for $(1+nH)(b'+1)$, so $w\in Y_{b',n}$. The same facts hold for any inspected date with $z<v$ in the second cut below.

Given $w,j,K_j(v),l,k$, the possible starts have
$$
 v\asymp 2^{m+m'}w,\qquad
       0\le 2^{m+m'}w-v\ll (1+j)2^{m+m'} .
$$
By (2) at $q$ the sum of $v^{-s}$ at these parameters is
$$
       \ll (1+j)^{h_q}2^{-(s-h_q)(m+m')}w^{-s}.
$$
At fixed $b,j,K_j(v),l,k$ there are boundedly many possible receiver octaves $b'$ since $b'=b-m-m'+O(1)$. The sum of $w^{-s}$ in each costs at most $B_A^{(s)}\max_{e\le i}U_n(e)$. There are at most $1+l$ choices of $k$ at $l$ and $m'\ge\delta l$. Thus the sum over $l,k$ costs a constant. Sum over $j$ by the choice of $C_3$. After normalization these first breaches cost $O(2^{-(s-h_q)R}\max_{e\le i}U_n(e))$.

## 4. Finding a second cut without specifying a destination path

Assume (5) holds throughout the inspection. Let $D=2C_3$ and take a maximizing date $j$ for
$$
            \max_{0\le i\le j_0(b+1)}
                      \{D_i(v)-D\log(1+|b-i|)\} .
$$
If the maximum is below $4R+4$, (5) on the first half and this bound on the second half give [TranslatedBarrier (1)](TranslatedBarrier.md) with $r=4R+4$. Their normalized cost is $O(2^{O(R)-(s-p_*)i})$ by the single-word bound.

Otherwise write $r$ for the integer part of the maximum. By (5), $b/2<j<2b$ for large $b$, since at $i\le b/2$ the first penalty dominates $\log(1+i)$ and at $i\ge2b$ one has $(1+i-b)^2\ge1+i$. Now (1) and (2) **of TranslatedBarrier** both hold up to the required dates with this $r$ and coefficient $D$. At each $b,r$ delete the exceptions of that lemma *before grouping*. Their normalized cost summed over $r$ is $O(2^{-(s-p_*)i})$.

Put $u=j-b$, $z=T^jv$ and $m=D_j(v)$. Thus
$$
 r+D\log(1+|u|)\le m<r+1+D\log(1+|u|).
$$
By the same rounding bound as in §3, $v\asymp 2^m z$ and $z<v$. At fixed $b,r,u,z$ all remaining starts coincide by date $i=\min(j,M_r)$ by the deletion lemma. For a common state at $i$ and a fixed odd count, the original integer is confined by (5) and the exact affine expansion to an interval of length $O(2^R(1+i)^{C_3+1})$. Sum over at most $i+1$ counts. Since $M_r=O((1+r)^3)$ the multiplicity is
$$
                       O(2^R(1+r)^{C_4})                            \tag{6}
$$
for a fixed $C_4$. The $R$ in this factor, as opposed to $r$, is important.

Make the cut (3) from $z$ just as before. Now $j+l\le 2b+d_0(b+1)\le j_0(b+1)$, so maximality gives
$$
     \delta l\le m'=D_{j+l}(v)-D_j(v)
       \le D\log\frac{1+|u+l|}{1+|u|}\le D\log(1+l).
$$
Consequently $l$ is bounded by an absolute constant, giving boundedly many $z$ per $w$ by binary indegree. For fixed $b,r,u$ there are boundedly many receiver octaves since
$$
        \log w=b-r-D\log(1+|u|)+O(1).
$$
Charge (6) using $v^{-s}\ll 2^{-sr}(1+|u|)^{-sD}w^{-s}$. After normalization the cost is at most
$$
     O\!\left(2^R\sum_{r\ge4R+4}(1+r)^{C_4}2^{-sr}
                 \sum_{u\in\mathbb Z}(1+|u|)^{-sD}\right)\max_{e\le i}U_n(e)
                    \ll 2^{-cR}\max_{e\le i}U_n(e)
$$
for some fixed $c>0$. This completes (4). In particular we never need to assume that two trajectories hitting the same low value at different dates have merged synchronously.

## 5. The clock and the original eligible set

Put $R=\max(1,\lfloor (s-p_*)i/(2C_3')\rfloor)$ in (4). For a fixed $\kappa>0$ this gives
$$
 U_{n+1}(i)\ll2^{-\kappa i}\left(1+\max_{0\le e\le i}U_n(e)\right).
$$
Each iteration reduces a nonnegative growth exponent in $i$ by $\kappa$. More precisely if $U_n(i)\le C_n 2^{\lambda i}$ for $\lambda\ge0$, the next estimate is $U_{n+1}(i)\le C_{n+1}2^{(\lambda-\kappa)i}$. Starting from $C_1$ and iterating a fixed number $n_0$ of times, independent of the floor, yields
$$
 \sum_{i\ge0} U_{n_0}(i)\ll1,\qquad
 \sum_{a\ge A}\sum_{w\in Y_{a,n_0}} w^{-s}\ll B_A^{(s)}.             \tag{7}
$$
We may drop the final negative exponent when estimating an individual octave.

Take $v\in E_b$ with $X_{(1+(n_0+1)H)(b+1)}(v)\ge2^A$. Apply (3) directly from $v$ for $L=d_0(b+1)$. As in §3 the result $w$ belongs to $Y_{a,n_0}$ in an octave $A\le a\le b$. Put $j=b-a$. For fixed $w,b,l$ there are boundedly many $k$ since $j-1\le m'\le j+2$. Also $l\ll1+j$. At fixed $k$ the possible $v$ lie in a translated interval of length $O(2^j)$. Apply (2) at $t$ and sum over dates. At fixed $w$ the contribution from $b\ge A+J$ is
$$
       \ll w^{-1}
          \frac{2^{-(1-h)(A+J-a)_+}}{\sqrt{1+(A+J-a)_+}} .          \tag{8}
$$
For $a=A+i$, this is bounded by an absolute constant times
$$
        w^{-s} 2^{-(1-s)A}
          \frac{2^{-(1-h)J}}{\sqrt{1+J}}\,
                     2^{-(h-s)i}\sqrt{1+i}.
$$
The last two factors involving $i$ have bounded product since $s<h$. Summing by (7) gives (1) with the longer, $b$-dependent horizon.

To get the stated horizon, discard $b>2A+J$ by summing (2) at $t$. The ratio of this bound to the right side of (1) is at most
$$
 O\!\left(2^{-(2(1-h)-(1-p_*))A}
 \frac{(1+A)^{3/2}\sqrt{1+J}}{(1+2A+J)^{3/2}}\right)=O(1).
$$
Here $2(1-h)>1-p_*$. For $b\le2A+J$ the clock $(1+(n_0+1)H)(b+1)$ fits $N_{A,J}$ for a fixed sufficiently large $C$. This proves (1).

**An elementary ordinary estimate.** For all integers $K\ge A$ the fraction of all $2^K\le v<2^{K+1}$ with $X_{\lceil C(1+K)\rceil}(v)\ge2^A$ is
$$
            \ll (1+K-A)\,2^{-(1-p_*)A}(1+A)^{-3/2}.
$$
Apply the same first cut to $v$, without any eligibility. At fixed $w$ in octave $a$, the interval in (3) has length $O(2^{K-a})$ for each of $O(1+K-a)$ choices of $l,k$. Dividing by $2^K$ bounds the cost by $O((1+K-A)/w)$. Sum over $w$ using $1/w\le w^{-s}2^{-(1-s)A}$ and (7). As before bounded $A$ is trivial. The stronger ordinary estimate below avoids the extra factor.

## 6. Two consequences, with the transfer inputs stated separately

**True minima.** Use the site law $\nu$ of [W2369](https://research-crafter.com/p/collatz/docs/W2369) with its atom bound $\nu(v)\ll 1/v$. Its high sites belong to $E_b$. Write $\mathcal M$ for unit minima $x>2$ with $X(x)=x$ and $3\nmid x$. In the notation of W2614, for $S\subseteq\mathcal M$ with $F=\min S$ and $J\ge0$,
$$
 \Pi_J(S)=\nu\{v:X(v)\in S,\ v\ge 2^J X(v)\}
 \ll \frac{F^{-(1-p_*)}}{(1+\log F)^{3/2}}\,
                        \frac{2^{-(1-h)J}}{\sqrt{1+J}} .              \tag{9}
$$
Apply (1) at $A=\lfloor\log F\rfloor$. Small sites cost only a bounded adjustment. The same bound holds for the event $X(v)\ge F,\ v\ge2^J F$. When $F$ is a high unit minimum, every prefix has odd fraction at least $1/\log_2(3+1/F)>t$ by staying above $F$. Thus $\nu(S)\ge\nu(F)\gg 1/F$ by the W2369 lower bound. For small minima use the finite exclusions in W2614 §4. Consequently the first factor in (9) is also
$$
        O\left(\frac{\nu(S)^{1-p_*}}{(1+\log(1/\nu(S)))^{3/2}}\right).
$$
For an empty $S$ the left side vanishes. These bounds cover both an escape and a different cycle. They allow all higher starts to enter the same small failing basin.

**Ordinary starts.** On a whole octave $[2^K,2^{K+1})$ with $K\ge A$ the fraction not falling below $2^A$ through
$$
               C_8(K+1)
$$
steps is $O(2^{-(1-p_*)A}(1+A)^{-3/2})$. Indeed the first site of [W2217 §2](https://research-crafter.com/p/collatz/docs/W2217) is reached deterministically within $O(K+1)$ steps. The ordinary probability of each site $v$ is $O(1/v)$ by that section using [N2673 §1](https://research-crafter.com/p/collatz/map?step=N2673). Use (1) with $J=0$ from the site onward. No assumption about continued descent from the small integers enters this upper bound.

[The finite replay](check_critical_floor.py) checks passage to the new start, the observation budget, affine intervals, real minima and the entropy inequalities. Some barriers are made smaller to exercise the cuts. These checks are separate from the proof of the asymptotic bounds. The application to [the parity rank test](RankFloor.md) specifies which low continuations remain unresolved. [LongMinima](LongMinima.md) explains a separate improvement if one assumes the project's long-path estimate in W2555.
