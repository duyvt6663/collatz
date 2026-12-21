# A narrow set of Fourier coefficients of the permanent labels

**Conditional written criterion for independent review following [N4953](TileChoice.md).** We use its inputs, including [N4463 §1 (1)](https://research-crafter.com/p/collatz/map?step=N4463) for permanent labels and the estimates of [N3169](https://research-crafter.com/p/collatz/map?step=N3169) and [N3330](https://research-crafter.com/p/collatz/map?step=N3330). The frequency restrictions themselves use only N3330. The variable here is the real logarithm of the starting value.

Put $\alpha=\log_2 3$, $\omega=2-\alpha$ and $F(t)=c(\lfloor2^t\rfloor)$ for $t\ge0$, where $c$ is the indicator of never reaching one. Write $\|x\|$ for distance to the nearest integer. For large dyadic $m=2^i$, take the Fourier coefficients on $[m,2m)$
$$
       a_m(h)=\frac1m\int_m^{2m} F(t)e^{-2\pi iht/m}\,dt,
                    \qquad h\in\mathbb Z .
$$
Write $h=mk+b$ with $-m/2\le b<m/2$. Keep just the set $\mathcal R_m$ satisfying
$$
 \frac{\sqrt m}{\log m}\le |b|\le\sqrt m(\log m)^2,\qquad
 \left\|\frac{\omega h}{m}\right\|\le\frac{(\log m)^4}{m},
 \qquad |h|\le 2^{2m-m/(2(\log m)^4)}.                              \tag{1}
$$
Here $\log$ without a base is natural. Then
$$
 \boxed{\quad\text{one permanent failure}\quad\Longrightarrow\quad
    \sum_{m\text{ dyadic}}\ \sum_{h\in\mathcal R_m}
           \min(1,b^2/m)\, |a_m(h)|^2=\infty .\quad}                  \tag{2}
$$
An upper $O((\log m)^{-1-\epsilon})$ for the inner sum at all large dyadic $m$ would suffice. This estimate is open. No assertion is made about individual Fourier coefficients being large.

For each $k$ there are only $O((\log m)^4)$ eligible $b$. In fact $\omega b$ must lie within $(\log m)^4$ of $m(d-\omega k)$ for an integer $d$, and at most one such $d$ is possible by the first range in (1). Moreover
$$
                       \|\alpha k\|\ll(\log m)^2/\sqrt m .
$$
The case $k=0$ is excluded for large $m$ by the lower bound on $|b|$. These restrictions require no irrationality measure.

## 1. An unrestricted form of the endpoint test

Use $G_m=\lfloor\nu\sqrt m\rfloor$ with sufficiently small fixed $\nu>0$, constant within $m\le j<2m$. For integer $X\in[2^j,2^{j+1})$ let $P_j$ be the unrestricted proportion with $c(X)=0$, $c(3^{G_m}X-1)=1$. Then a failure forces
$$
                            \sum_j P_j/j=\infty .                    \tag{3}
$$
This requires a new application of the [tile proof](TileChoice.md) because the rare progression by itself controls too few inputs. See also the [finite checks](check_affine_families.py) for the arithmetic in §2.

To verify the variant keep its parent tiles $C$, exposure time $t=\lfloor\kappa m\rfloor$, means $f_C(l)$ and absolute and signed scores $S,Q$. Expose the $t$ low bits of $X$ with the two initial arms $X,3^{G_m}X-1$. For the first arm the number $l$ of odd updates has law $p_t=\operatorname{Bin}(t,1/2)$. For the second arm its adjusted count has law $G_m+\operatorname{Bin}(t,1/2)$ by the odd initial slope. No independence is required. On a fixed word with adjusted count $l$ the image lies in one progression of stride $3^l$ on $3^l2^{-t}C$, up to an endpoint shift of size at most $2^{t+2}$. The same N3169 comparison as in N4953 applies, since $l\le t+G_m$ and $\kappa$ is sufficiently small compared with the tile exponent. Thus
$$
 \frac{\operatorname{avg}_{X\in C}(c(3^{G_m}X-1)-c(X))}{G_m}
   =\sum_l q_m(l)\Delta f_C(l)+O(j^{-5}),\qquad
 q_m(l)=\frac1{G_m}\sum_{d=0}^{G_m-1}p_t(l-d).
$$
This replaces just the selected kernel in N4953 (6). Its distance in absolute sum from the sibling kernel $p_t$ is $O(G_m/\sqrt t)$ by telescoping first differences of the binomial mass. Its tails outside $|l-t/2|\le t/20$ are exponentially small. By exactly the charge to earlier levels in [N4953 §3](TileChoice.md#3-charge-the-error-to-absolute-sibling-changes-on-smaller-levels),
$$
 Q\le\sum_{B\le j<J}\frac{\lambda_j P_j}{G_m\sqrt j}
                         +O(\nu/\sqrt\kappa) S+o(1).
$$
Here $m$ in the sum is the dyadic band containing $j$. Choose $\nu$ sufficiently small for absorption using $S\le C_*Q+o(1)$. Since $G_m\asymp\sqrt j$, convergence in (3) would force $Q\to0$ and exclude a failure by N4463.

## 2. Two translation estimates on the same profile

Uniformly for large integer $j$ and integers $1\le q\le j/10$,
$$
 \begin{aligned}
   \int_j^{j+1}|F(t+1)-F(t)|\,dt &\ll j^{-1/2},\\
   \int_j^{j+1}|F(t+\omega q)-F(t)|\,dt &\ll \sqrt{q/j}.
 \end{aligned}                                                       \tag{4}
$$
The second bound for a long shift is stronger than summing $q$ one-step errors.

For the first bound draw $y=X+U$ uniformly on $[2^j,2^{j+1})$, so $X$ is a uniform integer and $U$ an independent uniform fraction. The log coordinate $t=\log_2 y$ has density bounded above and below on the octave. The integers at $t,t+1$ are $X$ and $2X+\lfloor2U\rfloor$. On the even choice their labels agree. On the odd choice compare $X$ with $3X+2=T(2X+1)$ by N3330 with gap one.

For the long shift first compare $F(t+2q)$ and $F(t+\alpha q)$. The second integer is $3^q X+\lfloor3^qU\rfloor$. Follow the first integer for $2q$ shortcut steps. It then equals
$$
                  3^K X+T^{2q}(\lfloor 2^{2q} U\rfloor),
$$
with $K$ the odd count from $\lfloor 2^{2q} U\rfloor$ and $T(0)=0$ for this formula only. Fixing $U$ fixes both offsets and exponents. The affine gap is $|K-q|$ and the difference after multiplying the lower slope by $3^{|K-q|}$ is at most $2^{O(q)}$ in absolute value. Either input still has a uniform residue modulo $2^j$ since its slope in $X$ is odd. N3330 bounds the conditional probability of differing labels by
$$
                  O((|K-q|+\sqrt q)/\sqrt j).
$$
The unconditional $K$ is binomial with $2q$ fair trials, so the mean cost is $O(\sqrt{q/j})$. To obtain (4), start this comparison on the translated octave $[j-\alpha q,j+1-\alpha q]$, covered by at most two whole octaves of comparable index. The preceding computation itself works for all positive $q$, so there is no restriction issue at the translated indices.

We also need the endpoint comparison in (3). With the same $y$, compare $3^{G_m}X-1$ to $\lfloor3^{G_m}y\rfloor$. The gap is zero and the offset is at most $3^{G_m}+1$, fixed given $U$. By N3330 the error probability is $O(\sqrt{G_m/j})=O(j^{-1/4})$. Hence
$$
     P_j\ll\int_j^{j+1}|F(t+\alpha G_m)-F(t)|\,dt + O(j^{-1/4}).
                                                                    \tag{5}
$$
This use of independent jitter concerns unrestricted $X$. Treating a sparse ternary progression as a complete real interval in (5) would not be justified.

## 3. Frequency restrictions

Let $F_m$ be the $m$-periodic extension of the restriction of $F$ to $[m,2m)$. Write
$$
 D_m(v)=\frac1m\int_m^{2m}|F_m(t+v)-F_m(t)|\,dt
       =\sum_h |e^{2\pi ihv/m}-1|^2|a_m(h)|^2.                      \tag{6}
$$
The equality uses the binary values followed by Parseval, and $\sum_h |a_m(h)|^2\le1$. Periodization changes a comparison with the actual profile by at most $|v|/m$ for $|v|\le m$. From (3) and (5), one failure forces $\sum_{m\text{ dyadic}} D_m(\alpha G_m)=\infty$. The accumulated errors per band are $O(m^{-1/4}+m^{-1/2})$.

For integers $1\le q\le m/10$, (4) and telescoping the unit shift give
$$
                D_m(q)\ll q/\sqrt m,\qquad
                D_m(\omega q)\ll\sqrt{q/m}.                         \tag{7}
$$
Average the first over $q=1,\ldots,\lceil2\sqrt m/(\log m)^2\rceil$, the second over $q=1,\ldots,\lceil2m/(\log m)^4\rceil$. On $\|v\|\ge 1/K$ the average of $|e^{2\pi iqv}-1|^2$ for $1\le q\le K$ is at least one by the geometric sum bound. Thus the total mass $\sum |a_m(h)|^2$ where either upper distance restriction in (1) fails is $O((\log m)^{-2})$.

Here is an elementary cutoff for the largest frequencies. Put $W=m/(\log m)^4$ and $v_*=2^{-2m+W}$. For $0\le v\le v_*$ we claim $D_m(v)\ll(\log m)^{-2}$. On each octave use $y=X+U$ as before. The shifted integer differs from $X$ by
$$
          \lfloor(2^v-1)X+2^v U\rfloor .
$$
For fixed $U$ this is piecewise constant on $O(2^W)$ intervals of consecutive $X$, and its size is $O(2^W)$. On an interval with at least $2^{\lfloor m/2\rfloor}$ terms the low $\lfloor m/2\rfloor$ bits have probabilities bounded by twice their uniform probabilities. N3330 at gap zero gives disagreement probability $O(\sqrt{W/m})$. All shorter intervals together cost $O(2^{W-m/2})$ per octave. Averaging in $U$ and allowing the negligible periodization error proves the claim. In (6) average $v$ uniformly on $[0,v_*]$. For $|h|>2^{2m-W/2}$, the product $|h|v_*/m$ tends uniformly to infinity, so the averaged multiplier is at least one for large $m$. This proves the same $O((\log m)^{-2})$ mass bound on the omitted tail.

Finally when $|b|<\sqrt m/\log m$ and the second condition of (1) holds,
$$
          \|\alpha h/m\|\le2|b|/m+(\log m)^4/m .
$$
Thus the multiplier for $D_m(\alpha G_m)$ costs $O((\log m)^{-2})$ there. On the retained set it is $O(\min(1,b^2/m))$ by the same inequality. Since $\sum_{m\text{ dyadic}}(\log m)^{-2}<\infty$, (6) now proves (2).

The argument restricts where a nonsummable contribution would have to occur. It supplies no bound of the required size inside those frequency ranges.
