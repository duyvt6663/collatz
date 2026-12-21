# A failure forces tripling switches even on very sparse prescribed progressions

**Conditional written reduction for independent review under [N4847](https://research-crafter.com/p/collatz/map?step=N4847).** We use the permanent version of Solver 4's [N4463 §1 (1)](https://research-crafter.com/p/collatz/map?step=N4463) with its stated hypotheses, and the joint seed comparison [N3169](https://research-crafter.com/p/collatz/map?step=N3169). We use no conjecture about independence of the two trajectories.

Let $T$ be the shortcut map, $c$ the permanent failure indicator, $E(u)=c(3u)-c(u)$ and $H=2^j$. For sufficiently small fixed $\gamma>0$ take any $0\le d=d_j\le\gamma j$ integral. Form
$$
 R_j=[\sqrt j,2\sqrt j]\cap 3\mathbb Z,\qquad
 p_{j,r,a}=\frac{2^r3^d}H
 \#\{H\le u<2H:\ u\equiv -5\pmod{2^r},\ u\equiv a\pmod{3^d},\ E(u)=1\}.
$$
Write $P_j$ for the **lower median** over $r\in R_j$ of $\min_{a\bmod 3^d}p_{j,r,a}$. These are proportions up to exponentially small rounding errors. Then
$$
 \boxed{\quad\text{one permanent failure}\quad\Longrightarrow\quad
   \sum_{j\gg1}\frac{(\log j)^\epsilon}{j}P_j=\infty
                  \quad\text{for every }\epsilon>0.\quad}            \tag{1}
$$
The same holds if either orientation is chosen separately for each $(j,r,a)$, and for any fixed positive lower quantile. It would suffice to show that on every large level, for a fixed positive fraction of the lengths $r$, **one** ternary class has at most
$$
            O\left(\frac H{2^r3^d(\log j)^{1+\delta}}\right)           \tag{2}
$$
positive switches, for some fixed $\delta>0$. Take $\epsilon<\delta$. Establishing (2) remains open. Although it asks for a weaker saving in the proportion than [N4847](OneResidue.md), an upper bound over all inputs can lose its strength on these particular classes. This test and [the least-witness argument](TripleDescent.md) use different residues modulo four.

## From sibling bias to a long odd-step lead

Take the aligned parent tiles $C\subset[H,2H)$ of length $2^M$, $M=\lfloor\eta j/64\rfloor$, from N4463. Put
$$
 \delta_C=\operatorname{avg}_{p\in C}(c(2p+1)-c(2p))
         =\operatorname{avg}_{p\in C}(c(3p+2)-c(p)),\qquad
 A_j=\operatorname{avg}_C|\delta_C|.
$$
One failure implies $\sum_j A_j/\sqrt j=\infty$. Indeed, otherwise N4463's $Q$ is bounded by a vanishing tail of this series for the permanent deadline on its admissible grids, since $\lambda_j\le1$. Its left side includes a fixed positive term $x^{-2}$ for any failed $x$.

Let $K_r$ count odd inputs in the first $r$ steps. On the selected low word and for $r\ge9$ in $R_j$,
$$
                    K_r(u)=2r/3,\qquad K_r(3u)=r-5.
$$
The low $r$ bits determine the first $r$ parities. The corresponding signed representatives run through $-5,-7,-10,-5$ and $-15,-22,-11,-16,-8,-4,-2,-1,-1,\ldots$. The second arm carries one extra factor of three from the outset. Thus its adjusted count is $r-4$, with lead $r/3-4$. See [the Lean prefix identities](Relaunch/Tripling.lean).

Write $D_{r,a}(C)$ for the mean of $E$ on the specified class inside $C$. Choose $L=\lceil 2\sqrt j\rceil$, $S=\lfloor\kappa j\rfloor$, $t=L+S$, with $\kappa,\gamma>0$ sufficiently small compared with $M/j$ and the seed comparison constants. Write $B_m\sim\operatorname{Bin}(m,1/2)$, taking independent copies when adding. Let $F_0(k)$ be the unrestricted mean of $c$ on the integers in $3^k2^{-t}C$ for $0\le k\le t+1$, extended by zero for other integer $k$. Define $F(k)=\mathbb E F_0(k+B_S)$, $\Delta F(k)=F(k+1)-F(k)$. Then, uniformly,
$$
 \begin{aligned}
 D_{r,a}(C)&=\mathbb E\{F(B_{L-r}+r-4)-F(B_{L-r}+2r/3)\}+O(j^{-6}),\\
 \delta_C&=\mathbb E\Delta F(B_L)+O(j^{-6}).                       \tag{3}
 \end{aligned}
$$

Here are details of the conditional means, following the mechanism of [N4736 (4)](https://research-crafter.com/p/collatz/map?step=N4736). Expose $t$ low bits of the input $u$ or $p$. In the pair $u,3u$ keep the ternary class, and in $p,3p+2$ set the ternary depth to zero. Each arm is affine on that word after $t$ steps. With $k$ its odd count plus one for a slope-three arm, the output runs through one progression modulo $3^{k+d}$ on $3^k2^{-t}C$ translated by $O(2^{t+2})$. The input stride is $2^t3^d$. Dropping translations at the endpoints costs exponentially little since the interval length is $2^{M-t}3^k$.

The unweighted progression argument in [TriplingBalance, proof of (3)](TriplingBalance.md#a-uniform-single-progression-estimate) applies also to this interval at arbitrary positive location. Use its log **length** in the word-count and rounding estimates. Explicitly, take $l=\lfloor\lambda M\rfloor$, first making $\lambda$ small and then taking $t+d+1$ sufficiently small relative to $l$ for N3169. Up to the exponentially small discarded tails, a retained word has relative counting error $O(3^{k+d}2^{5l-M+t})$, and removing the next terminal translation costs $O((2^{4l}+3^{k+d+l})2^{5l-M+t}/3^l)$. Both decay exponentially. The permanent label is invariant everywhere. The joint comparison of total gap and output residue therefore gives $F_0(k)+O(j^{-6})$ for the conditional mean. The input low words extending the given prefix have equal weights up to exponentially small relative error by coprimality. Each affine starting arm has odd slope, so its remaining parity bits separately are uniform up to this same error. This proves (3) by splitting off $S$ binomial trials.

## Extrapolate the lead back to the sibling difference

Use natural logs and put
$$
 q=\left\lceil20\frac{\ln\ln j}{\ln\ln\ln j}\right\rceil .
$$
For $1\le h\le q+1$ the binomial smoothing gives
$$
                \|\Delta^h F\|_\infty\le(C_0\sqrt{h/j})^h.
$$
Indeed split the binomial kernel into $h$ comparable binomials and put one difference on each. The sum of absolute first differences of each kernel is twice its peak.

Take the degree-at-most-$q$ Newton polynomial $Q$ for $F$ based at $-4$, with terms $\binom{x+4}h\Delta^hF(-4)$. Repeated telescoping on the integer interval $[-4,L+1]$ bounds $|F-Q|$ by
$$
 \binom{L+5}{q+1}(C_0\sqrt{(q+1)/j})^{q+1}\ll(\log j)^{-8}.
$$
On $[-4,L]$, $\Delta Q$ is itself the order $q-1$ Newton polynomial for $\Delta F$, so
$$
 |\Delta F-\Delta Q|\le
 \binom{L+5}q(C_0\sqrt{(q+1)/j})^{q+1}\ll j^{-1/2}(\log j)^{-8}.
$$
Both bounds follow from $(C_2/\sqrt q)^q=(\log j)^{-10+o(1)}$. The extra factor $j^{-1/2}$ in the second bound is needed at the extrapolation point.

Consider the polynomial in $s$ defined on integers $0\le s\le L$ by
$$
 U(s)=\mathbb E\{Q(B_{L-s}+s-4)-Q(B_{L-s}+2s/3)\}.
$$
It has degree at most $q$ by binomial factorial moments, $\mathbb E\binom{B_{L-s}}h=2^{-h}\binom{L-s}h$. The shifts coincide at **12**, so $U(12)=0$. At the other points,
$$
 \begin{aligned}
 U(r)&= D_{r,a}(C)+O((\log j)^{-8})\quad(r\in R_j),\\
 U(0)&=-4\delta_C+O(j^{-1}+j^{-1/2}(\log j)^{-8}).
 \end{aligned}
$$
For the second identity sum four first differences from $B_L-4$ up to $B_L$, using $\|\Delta^2 F\|_\infty\ll 1/j$ and (3).

Choose $q$ lengths $r_i$ with $\min_a p_{j,r_i,a}\le P_j$ separated by $\gg\sqrt j/q$, and a minimizing residue $a_i$ at each. This is possible by evenly spaced ranks among the good lengths. These choices are common to all tiles. Interpolate $U(s)/(s-12)$ to $s=0$ using the $q$ values. In increasing order the absolute Lagrange coefficients sum to at most
$$
       (C_3q)^{q-1}\sum_{i=1}^q\frac1{(i-1)!(q-i)!}
             \le C_4^q=(\log j)^{o(1)} .
$$
Since $r_i-12\gg\sqrt j$, we have
$$
 |\delta_C|\ll j^{-1}+\frac{C_4^q}{\sqrt j}
      \left((\log j)^{-8}+\max_i |D_{r_i,a_i}(C)|\right).             \tag{4}
$$
The exact zero at 12 supplies the factor $1/\sqrt j$.

## Pay for only one orientation

On each chosen class of modulus $m=2^r3^d$, [TriplingBalance (1)](TriplingBalance.md) bounds the absolute signed harmonic sum $|m\sum E(u)/u|$ in this octave by $O(|r/3-4|/j+j^{-5})=O(j^{-1/2})$. Only its pointwise part is needed. Since $1/(2H)<1/u\le1/H$,
$$
 \operatorname{avg}_C|D_{r,a}(C)|\le
       \frac mH\sum |E(u)|+O(m2^{-M})
         \le 4p_{j,r,a}+O(j^{-1/2}).
$$
Here each tile has $2^M/m+O(1)$ representatives and we used $|E|=2[E]_+-E$. The same proof works with the negative orientation by reversing signs. Average (4), bound the maximum by a sum and absorb $q$ into the exponential constant to get
$$
 \frac{A_j}{\sqrt j}\ll\frac{C_5^q}j
            \left(P_j+(\log j)^{-8}+j^{-1/2}\right).
$$
The two errors are summable and $C_5^q\le(\log j)^\epsilon$ eventually for each fixed $\epsilon>0$. This proves (1).

[Exact checks](check_tripling_words.py) cover positive lifts of the signed prefixes and the polynomial extrapolation identity on monomials. The asymptotic steps are written proofs only.
