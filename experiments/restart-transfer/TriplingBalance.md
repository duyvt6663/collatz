# The two arms of an odd tripling have balanced marginals within every residue class

**Written proof for independent review under [N4847](OneResidue.md).** This uses the joint seed estimate [N3169](https://research-crafter.com/p/collatz/map?step=N3169) and the initial affine pair estimate [N3330](https://research-crafter.com/p/collatz/map?step=N3330). No signed comparison over a range of deadlines is required.

Let $T$ halve even integers and send odd $v$ to $(3v+1)/2$. Fix $0<c<1$, let $H=2^j$ and choose $0\le r,d\le\gamma j$ with $\gamma>0$ sufficiently small depending on $c$. Set $M=2^r3^d$. Fix a class
$$
            P=\{u:u\equiv z\pmod{2^r},\ u\equiv a\pmod{3^d}\}.
$$
For $w>0$ write $K_r(w)$ for the number of odd inputs in $r$ steps. Put
$$
     g_z=1+K_r(3u)-K_r(u)\quad(u\in P).
$$
This depends only on $z$. For **any** real function $|f|\le1$ on positive integers satisfying
$$
                     f(w)=f(Tw)\qquad(w>2^{cj}),
$$
and any $H/2\le X\le2H$, one has
$$
 \left| M\sum_{u\in P\cap[X,2X)}\frac{f(3u)-f(u)}u \right|
      \ll_c |g_z|/j+j^{-5}.                                          \tag{1}
$$
Both $X$ and $f$ may be chosen separately on each class after seeing the data. The exponent five in the error can be increased to any fixed power, reducing $\gamma$ if needed. By N3330,
$$
               2^{-r}\sum_z |g_z|\ll 1.                              \tag{2}
$$
Hence the sum of **absolute** errors across all classes, without the factor $M$ on the left, is $O_c(1/j)$. For odd tripling take $r\ge1$ and use just the odd $z$.

In particular one may use arbitrary bounded functions of the **exact first entry** into $[1,2^{cj}]$, assigning an additional symbol to never entering. In each class give a directed edge from the entry of $u$ to that of $3u$ weight $1/u$. Taking $f$ to give each vertex the sign of its incoming weight minus outgoing weight shows that the sum over classes and vertices of the absolute imbalances is $O_c(1/j)$.

## A uniform single-progression estimate

For $F(t)=f(\lfloor2^t\rfloor)$ when $t\ge0$, write
$$
       A_b F(t)=\int_0^b F(t+v)\,dv,\qquad D_b F(t)=F(t+b)-F(t).
$$
Fix $c<\theta<\theta'<1$. For $\theta j\le t\le2j$, $0\le b\le2$, $I=[2^t,2^{t+b})$, and $0\le h\le\delta j$ with $\delta$ sufficiently small, uniformly in a residue $a$ modulo $3^h$,
$$
  3^h\sum_{v\in I,\ v\equiv a\ (3^h)}\frac{f(v)}v
          =(\ln2) A_b F(t)+O(j^{-A}).                                \tag{3}
$$
Here $A$ is an arbitrary fixed positive integer. Constants including $\delta$ may depend on $A,c,\theta$.

We give details of the dependence on the floor in the [single-progression argument](LongSeparation.md#forgetting-a-seed-after-half-a-block). For a subinterval of $I$ of length at least $2^t j^{-A-2}$ take $l=\lfloor\lambda j\rfloor$ with $\lambda$ sufficiently small. Strip $e$ halvings until an odd state, then make $l$ odd-to-odd updates with gaps $G_i\ge1$ and total $S$. Use $e\le l$, $S\le4l$. For fair bits $e$ has law $2^{-e-1}$ and the independent gaps have law $2^{-G_i}$. The excluded tails are exponentially small. Each retained word including its terminal odd bit fixes one class modulo $2^{e+S+1}$, so the relative error in its probability under the given progression is $O(j^{A+2}3^h2^{5l-t})$. In particular the actual excluded probability is also exponentially small.

Every state through date $e+S$ exceeds $2^{cj}$ since $t-5l>cj$. Thus $f$ of the start equals $f$ of the terminal odd state. The latter is uniform on odd integers in one class modulo $3^{h+l}$ on the subinterval scaled by $3^l2^{-e-S}$ and translated by a correction of at most $2^S$. This follows from the odd-to-odd affine updates and the exact input stride $2^{e+S+1}3^h$. Dropping the translation costs exponentially little in total variation, at most
$$
 O\big(j^{A+2}(2^{4l}+3^{h+l})2^{5l-t}/3^l\big).
$$
For each $e$ the final residue is obtained from the initial ternary seed $a2^{-e}\bmod 3^h$ by the $l$ modular updates. By N3169 with power $A+2$ the joint law of **both** $S$ and that residue changes by $O(j^{-A-2})$ between any two seeds when $h\le\delta_{A+2} l$. Choose $\delta$ accordingly. After removing the translation the conditional output law depends only on these data and $e$. Thus the mean of $f$ agrees to this precision with the mean for unrestricted inputs, by mixing over the possible progressions. No averaging over the actual label choices is required.

On shorter intervals the unnormalized errors are bounded trivially by $O(2^t j^{-A-2}+3^h)$. Partial summation on the resulting uniform interval estimates gives (3), since the unrestricted harmonic sum equals the displayed integral up to $O(2^{-t})$.

## An extra cancellation over a full octave

Write $\alpha=\log_2 3$. For the remainder take $A\ge8$. Splitting the unrestricted harmonic sum over $2I$ into evens and odds gives
$$
       2 D_1 A_b F(t)=D_\alpha A_b F(t)+O(j^{-A}).                    \tag{4}
$$
Indeed the even contribution is half the sum over $I$. Odd inputs $v$ map to $y=(3v+1)/2\equiv2\pmod3$ in $3I+1/2$ with $1/v=3/(2y)+O(y^{-2})$. Apply (3) and absorb the endpoints.

For $\theta'j\le t\le 3j/2$ iterate (4) backwards $L=\lfloor\lambda' j\rfloor$ times, with $\lambda'>0$ small. This gives
$$
  A_bF(t)=\sum_{k=0}^L p_L(k) A_bF(t-L+\alpha k)+O(j^{1-A}),
                 \qquad p_L=\operatorname{Bin}(L,1/2).
$$
All intermediate arguments, including bounded shifts, are in the range of (4). The sum of absolute second differences of $p_L$ is $O(1/L)$ by splitting into two binomials of comparable lengths and convolving their first differences. Each has sum of absolute first differences equal to twice its peak. Thus
$$
 |D_\alpha^2 A_bF(t)|+|D_1D_\alpha A_bF(t)|+|D_1^2 A_bF(t)|
       \ll b/j+j^{1-A}.                                                \tag{5}
$$
For the last two terms use (4) again.

Set $J=A_1D_1F$ and $I_*=A_\alpha D_1F=D_\alpha A_1F$, using $A_aD_b=A_bD_a$. By (4), $I_*=2J+O(j^{-A})$. Both $J$ and $I_*$ change by $O(1/j)$ under shifts $0\le v\le2$, since
$$
          D_v J=A_vD_1^2 F,\qquad D_v I_*=A_v D_1D_\alpha F.
$$
But $A_1 I_*=A_\alpha J$ by commutativity. Consequently $I_*=\alpha J+O(1/j)$. Since $\alpha\ne2$ this proves
$$
                        |D_\alpha A_1 F(t)|\ll 1/j.                   \tag{6}
$$

## Passing both arms through a prescribed class

For $i=0,1$ put $k_i=K_r(3^i u)$ on the class, $t_i=\log_2 X-r+\alpha(k_i+i)$. Then $t_1-t_0=\alpha g_z$. Take $\gamma$ so small that $d+k_i+i\le\delta j$ and all $t_i$ and intermediate arguments lie well within $[\theta'j,3j/2]$. The exact image of $3^i u$ at date $r$ is
$$
            V=3^{k_i+i}2^{-r}u+E,\qquad 0\le E\le 2^r.
$$
All earlier values exceed the floor. As $u$ runs through $P\cap[X,2X)$ the images run through one progression of stride $3^{d+k_i+i}$ in $[2^{t_i},2^{t_i+1})+E$. Also $M/u=3^{d+k_i+i}/(V-E)$. The shift may be dropped with exponentially small cost in the weights and endpoints, since $2^r+3^{d+k_i+i}$ is exponentially smaller than $2^{t_i}$. Thus (3) gives $(\ln2) A_1F(t_i)+O(j^{-A})$ for the normalized harmonic sum of the $i$-th arm. Subtract and telescope using (6) to obtain (1).

For (2), with uniform binary input set $g_t=1+K_t(3u)-K_t(u)$ and let $\tau$ denote the first aligned meeting, meaning equal values and $g_t=0$. This is the N3330 initial state $(1,0)$, so $\Pr(\tau>t)\ll(t+1)^{-1/2}$. Each arm's next bit is conditionally fair by its odd slope, so the increments of $g_t$ are centered, bounded by one and vanish after alignment. Hence
$$
 \mathbb E g_r^2\le 1+\sum_{t<r}\Pr(\tau>t)\ll\sqrt{r+1}.
$$
Cauchy–Schwarz on $\{\tau>r\}$ proves (2).

## Nearby opposite tripling switches

Let $f$ now be the permanent failure indicator and $r=d=\lfloor\gamma j\rfloor$. In each class inside $[H,2H)$ one may keep only the less frequent orientation, choosing it independently in each class, and sum these counts. Indeed the total count of either orientation is at most twice the sum of these minima plus $O(H/j)$ by (1), (2) and $1/(2H)<1/u\le1/H$. This error is summable after the weighting of [N4847](OneResidue.md).

A further option uses $L=H/(M(\log j)^2)$. Except for $O(H/(\sqrt j(\log j)^2))$ switches in the octave, **each switch at $u$ has at least $L$ switches of the opposite orientation in its own class on each of $[u/2,u)$ and $[u,2u)$**. To prove it, only $O(2^r/\sqrt j)$ low words can support any switch, by N3330, because an aligned meeting excludes a switch for all representatives. For a class with a deficient forward interval, take its smallest such $u$ of the given orientation. All deficient starts of that orientation in this octave lie in $[u,2u)$, which has fewer than $L$ opposite starts. Inequality (1) bounds the number by
$$
          2L+O((H/M)(|g_z|/j+j^{-5})).
$$
For backward intervals use the largest deficient $u$ and include $u$ separately. Sum using (2) and the number of active words. The additive ones are absorbed since $M$ is exponentially smaller than $H$. Both exceptions are summable for N4847, so one may impose both restrictions before seeking the required upper bound. The bound on the remaining switches is open.
