# One chosen tripling class in each tile, with an explicit pair of endpoints

**Conditional written proof for review under [N4847](https://research-crafter.com/p/collatz/map?step=N4847).** Use Solver 4's [N4463 §1 (1)](https://research-crafter.com/p/collatz/map?step=N4463) on the permanent branch with all its hypotheses, including [N3169](https://research-crafter.com/p/collatz/map?step=N3169) and [N3330](https://research-crafter.com/p/collatz/map?step=N3330). The key input is that the **absolute** sibling score there is controlled by the **signed** tile score. This lets us pay for a small error using the same absolute score. No numerical value of the small constants below is certified.

Let $T$ be the shortcut map, $c(u)$ the indicator of never reaching one, $E(u)=c(3u)-c(u)$ and $K_r$ the number of odd departures in $r$ steps. A positive switch means $E(u)=1$. Here is a simple consequence of the general result.

## A single prescribed progression per level

On $2^j\le u<2^{j+1}$ choose
$$
      h=2\lfloor\beta j/2\rfloor,\qquad p=\lfloor\nu\sqrt j\rfloor
$$
for fixed sufficiently small $\beta,\nu>0$. Keep only
$$
 u=1+2^h a,\qquad 1+3^{h/2}a\equiv0\pmod{2^p},\qquad
 u\equiv b_j\pmod{3^h},                                               \tag{1}
$$
where $b_j$ is **any one** ternary class, even one chosen to minimize the number of positive switches. The binary condition is just one residue modulo $2^{h+p}$, contained in $1\bmod4$. Let $P_j$ be the proportion of positive switches among these inputs. Then
$$
          \boxed{\quad\text{one permanent failure}\quad\Longrightarrow\quad
                         \sum_{j\gg1}\frac{P_j}{j}=\infty .\quad}     \tag{2}
$$
Consequently an upper bound $P_j=O((\log j)^{-1-\epsilon})$ for any fixed $\epsilon>0$ at all large levels would suffice. This is an upper on a fraction among $\asymp 2^{j-h-p}/3^h$ starts. A bound over the whole level need not hold on this rare progression. We do not prove this saving.

The initial steps are explicit. For even $h\ge6$, both 1 and 3 have $h/2$ odd departures by date $h$, ending at 1 and 2 respectively. By the odd affine slopes, on (1) the values then are $V=1+3^{h/2}a$ and $3V-1$. The next $p$ steps are respectively all even and all odd. Thus, with $X=V/2^p$,
$$
           (T^{h+p}u,T^{h+p}(3u))=(X,3^{p+1}X-1).                    \tag{3}
$$
The only status question is whether $X$ reaches one while $3^{p+1}X-1$ never does. Without the optional ternary condition the values of $X$ run through one progression modulo $3^{h/2}$. It may also be useful to take $p=0$. The same proof gives $\sum_j P_j/\sqrt j=\infty$ in that case, with just $u\equiv1\bmod2^h$ and the optional ternary restriction.

## General test

Write $m$ for the power of two with $m\le j<2m$. For a small absolute $\delta>0$ put $R=\lfloor\delta^2m\rfloor$. Partition the level into N4463's aligned tiles $C$ of length $2^M$, $M=\lfloor\eta j/64\rfloor$. In **each tile separately**, select
$$
 1\le r\le R,\quad 0\le d\le R,\quad
 u\equiv z\pmod{2^r},\quad u\equiv b\pmod{3^d},
$$
with $z$ odd. Require only that the two adjusted odd counts, constant on this binary word, satisfy
$$
 a_0=K_r(u),\qquad a_1=1+K_r(3u),\qquad
 |a_i-r/2|\le\delta\sqrt m,\qquad G=a_1-a_0>0.                         \tag{4}
$$
Let $P_C$ be the positive switch proportion **within** the chosen class on $C$ and put
$$
                         W_j=\operatorname{avg}_C P_C/G ,
$$
where the division is inside the average. Even with all choices made to minimize $W_j$ after seeing the outcomes,
$$
          \text{one permanent failure}\quad\Longrightarrow\quad
                         \sum_{j\gg1}W_j/\sqrt j=\infty .            \tag{5}
$$
The negative direction can be used throughout by changing the sign in N4463. One may even allow $G<0$ in (4) provided such a tile counts negative switches divided by $|G|$ for the positive version of (5).

For (1), $r=h+p$, $a_0=h/2$, $a_1=h/2+p+1$. For instance $\beta=\delta^2/8$, $\nu=\delta/4$ suffice for all large $j$. Every tile has $2^{M-h-p}3^{-h}+O(1)$ representatives. With common choices on the whole level, $W_j=(P_j+O(2^{-\Omega(j)}))/(p+1)$, proving the stated consequences. One can also choose the ternary residue separately per tile in (1) if $P_j$ is the average of the resulting tile proportions.

An alternative construction illustrates the freedom in (4). For $k\ge10$ start the low word at $-19\bmod2^{3k}$. The signed representatives $-19,-57$ reach $-7,-1$ at date 30 with 19 odd inputs each. Every three further steps return to those states with two and three odd inputs respectively. Hence the counts at $3k$ are $2k-1,3k-11$ and $G=k-9$. To extend the word, either choice of the next bit toggles both next parities relative to the other choice. When the parities agree, force both even if $K_t(u)+K_t(3u)-t\ge0$, and both odd otherwise. When they differ, force the triple odd at gap $k-9$ and the other arm odd at gap $k-8$. The gap stays in these two values, and the absolute sum deviation stays at most $2k$, since it starts at $2k-12$ and each change moves it towards zero or one unit away from zero at equality. Thus for $k$ a sufficiently small multiple of $\delta\sqrt m$ the counts stay within (4) up to length $R$. This yields a different explicit word inside $1\bmod4$.

## 1. Two kernels on the same tile

Fix $t=\lfloor\kappa m\rfloor$ with $\kappa>0$ sufficiently small relative to $\eta$ and the seed comparison. Then take $\delta$ sufficiently small relative to $\kappa$ and the comparison constant of N4463. In particular $R<t/2$. Write $p_s$ for the mass function of $\operatorname{Bin}(s,1/2)$ on the integers, extended by zero. Put
$$
 f_C(l)=\operatorname{avg}_{v\in 3^l 2^{-t}C} c(v),\qquad
 \Delta f_C(l)=f_C(l+1)-f_C(l).
$$
Intervals are scaled before taking integers. Let $Z(v)=c(2v+1)-c(2v)=c(3v+2)-c(v)$, so the sign in N4463 is $\sigma=-1$ for this orientation. Then
$$
 \begin{aligned}
 \operatorname{avg}_{v\in C} Z(v)
       &=\sum_l p_t(l)\Delta f_C(l)+O(j^{-5}),\\
 \frac{\operatorname{avg}_{u\in C,\ \mathrm{selected}} E(u)}G
       &=\sum_l q_C(l)\Delta f_C(l)+O(j^{-5}),\\
 q_C(l)&=\frac1G\sum_{i=0}^{G-1} p_{t-r}(l-a_0-i).                    \tag{6}
 \end{aligned}
$$
For negative $G$ use the same positive kernel with the lower of the two counts and $|G|$ terms.

Indeed expose $t$ low bits of $v$ or $u$. For the two arms $v,3v+2$ or $u,3u$ the conditional mean on a full word is $f_C(l)+O(j^{-5})$, with $l$ its odd count plus one on a slope-three arm. This is the translated interval argument of [TriplingWords (3)](TriplingWords.md#from-sibling-bias-to-a-long-odd-step-lead). The length is $2^{M-t}3^l$, the stride $3^{d+l}$ with $d=0$ on unrestricted inputs, and translations are $O(2^{t+2})$. Taking $t+R+1$ sufficiently small compared with $M$ permits N3169 throughout. The free bits give binomial counts for each arm separately by odd lifting, with exponentially small rounding errors. The difference of the two means on the selected word telescopes across $G$ adjacent counts. This proves (6) and requires no comparison of joint distributions.

## 2. One error bound for every selection

For fixed $m$ set $e_m(l)=\sup |q_C(l)-p_t(l)|$, taking the supremum over all choices allowed by (4) including the reversed version. We claim
$$
       \sum_l e_m(l)\ll\delta/\sqrt\kappa,\qquad
       \sum_{|l-t/2|>t/20} e_m(l)\ll e^{-\Omega(t)}.                 \tag{7}
$$
For the first assertion write $p_t$ as the average of $p_{t-R}$ shifted by $B_R$, where $B_s$ is a single fair Bernoulli counting process. Each term $p_{t-r}$ in (6) similarly uses the shift $B_{R-r}+a_0+i$. All these shifts lie simultaneously within
$$
                D=\delta\sqrt m+\max_{0\le s\le R}|B_s-s/2|
$$
of $R/2$. The expected maximum is $O(\sqrt R)$ by the $L^2$ maximal inequality for the centered walk. For each outcome and each $l$ telescope the difference of any two translates over all consecutive integer shifts in the interval. Taking expectation gives an envelope valid even for the pointwise supremum. Summing over $l$ bounds its mass by
$$
           (2\mathbb E D+2)\|\Delta p_{t-R}\|_1
                      \ll(\delta\sqrt m+1)/\sqrt t
$$
since the norm is twice the binomial peak. The second assertion follows from binomial tails since all component means differ from $t/2$ by at most $\delta\sqrt m$ and there are only $O(t)$ possible positions $l$.

## 3. Charge the error to absolute sibling changes on smaller levels

Put
$$
  S_j=2^{-j}\sum_{2^j\le v<2^{j+1}}|Z(v)|,\qquad
  Q_j=\operatorname{avg}_C[\operatorname{avg}_{v\in C} Z(v)]_+ .
$$
For central $l$ in (7), set $\alpha=\log_2 3$, $k=j+\lfloor\alpha l-t\rfloor$. Then $j/2<k<k+1<j$ for all large $j$. On $I=3^l2^{-t}C$,
$$
        \Delta f_C(l)=\operatorname{avg}_{v\in I} Z(v)+O(j^{-5}).
$$
In fact $3v+2$ fills a single ternary class on $3I+2$, and the translated interval estimate gives the unrestricted mean on $3I$ with this error. Across tiles these $I$ partition the scaled level and have equal real lengths, exponentially large. Their union lies in the two levels $k,k+1$. Thus the tile average of $|\Delta f_C(l)|$ is at most $O(S_k+S_{k+1}+j^{-5})$. Taking positive parts in (6) gives
$$
            Q_j\le W_j+O(j^{-5})+
                O\left(\sum_{|l-t/2|\le t/20}e_m(l)(S_k+S_{k+1})\right).       \tag{8}
$$
Only positive switches were paid for because $[\operatorname{avg}E]_+\le\operatorname{avg}[E]_+$.

Use the permanent grids of N4463, $b\to\infty$, $B=\lceil b^{3/4}\rceil$, $\lambda_j=\min(1,(j/b)^2)$, $B\le j<J$. Denote the weighted sums of $S_j,Q_j$ with weights $\lambda_j/\sqrt j$ by $S,Q$. By N4463 with this sign, for some fixed $C_*>0$,
$$
              S\le C_*Q+o(1),\qquad
              \sum_{c(x)=1}x^{-2}\ll Q+o(1).                         \tag{9}
$$
For fixed $m,l$ each of the indices $k,k+1$ is a fixed translate of $j$. Its weight is comparable to the weight at $j$, and each translated level lies between $m/2$ and $2m$, so lies in the enlarged ranges of only boundedly many dyadic $m$. No index reaches $J$. Below $B$ the extra weighted sum over $B/2<k<B$ is $O((B/b)^2)=o(1)$ since $S_k\ll 1/\sqrt k$ by N3330 applied to $v,3v+2$ with initial gap one and offset two. Therefore summing (8), using (7) **within each dyadic band before combining bands**, gives
$$
          Q\le \sum_{j=B}^{J-1}\lambda_j W_j/\sqrt j
                   +O(\delta/\sqrt\kappa)\,S+o(1).
$$
Choose $\delta$ so the coefficient times $C_*$ is below $1/2$. Substitution of (9) proves (5), since convergence would make the right-hand tail vanish and hence exclude every failure. This uses the absolute-score comparison in (9), beyond the lower bound on $Q$ alone.

## What can already be bounded?

On (1), or the same class restricted to any one tile, the proportion of switches in **either** direction is
$$
                      O\left(\min(1,(p+1)/\sqrt j)\right).
$$
Indeed in (3) the relation has gap $p+1$ and offset $-1$. The values $X$ vary in an odd-stride progression with exponentially many terms, so a sufficiently small fixed multiple of $j$ further bits is uniform up to exponentially small total error. Apply N3330 from there. An aligned meeting precludes any switch. For $p\asymp\sqrt j$ this bound supplies no decay, and for $p=0$ its order is exactly at the nonsummable threshold. Either version still needs a saving for **permanent** switches. [Finite checks](check_tile_choice.py) cover (3) and the telescoping calculation of (6). The asymptotic reductions are written proofs only.
