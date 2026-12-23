# The square-root endpoint for encounters on one arrival row

**Proof for independent review.** This applies the bare-word bound of [IncomingWords §§1–3](IncomingWords.md) to [W3061](https://research-crafter.com/p/collatz/docs/W3061). Keep W3061's inputs including [W3039](https://research-crafter.com/p/collatz/docs/W3039), and use the quadratic Haar tail of [W3050 (4)](https://research-crafter.com/p/collatz/docs/W3050). There is no loss in the square-root exponent and no extra factor $\sqrt{\ln m}$ in the estimate for the part with a macroscopic distance left.

## 1. Statement

As in W3061, let $S_m$ consist of odd positive starts first hitting $4$ after $2m$ shortcut steps with $m$ odds. Give each start mass $\sqrt m/x$, with sum denoted by $w$. Set $\alpha=\log_2 3,\ \delta=2-\alpha$. In each octave $[2^k,2^{k+1})$ allow a target set $F_k$ occupying a fraction $p_k$, with $p_k=0$ for $k<K=K(m)\to\infty$. The sets may be chosen after inspecting the row. Write $E$ for all starts in $S_m$ meeting the targets by arrival.

For odd targets let $E_{\rm far}$ be those starts meeting at least one with at least $m/10$ odd departures left, counting the target itself. Put
$$
          p_*=\sup_{\delta m/40\le k\le 2m+2} p_k.
$$
Then, for every fixed $A>0$,
$$
 \boxed{\begin{aligned}
    w(E_{\rm far})&\ll_A m\sqrt{p_*}+m^{-A},\\
    w(E\setminus E_{\rm far})&\le o(1)+O\left(\sum_{k=K}^{2m+2}\sqrt{p_k}\right).
 \end{aligned}}                                                     \tag{1}
$$
The second line also holds for **all** starts meeting a target with fewer than $m/10$ odd departures left, including overlaps. For even targets use the preceding odd points as in §3 below.

For $p_k\ll k^{-D}$ this gives $O_D(m^{1-D/2})$ for the far part, reaching the endpoint in W3061 (3) without a log loss. Take the frequencies and $M,\eta=\sqrt m/M$ of W3039, in particular $\sqrt m=o(M)$ and $M=o(m^{3/5}/\ln^2m)$. For both odd and even targets the Fourier energy of $E$ in its prescribed band is $o(\eta)$ if
$$
                   p_k\ll k^{-11/5}\ln^4(2+k).                       \tag{2}
$$
More generally it suffices in (1) that the square-root sum tend to zero and $m\sqrt{p_*}=o(\eta)$ after the odd reduction. The contribution for the complementary set thus has the original leading energy. This is an excision result. It does not bound the energy of the remaining paths by zero.

## 2. Proof of (1)

We retain the notation and the following estimates from W3061 §§2–3. At an odd target $y$ with octave $k$ read back the gaps from $y$ toward the start. Pick the first minimum of $t_i-5i/3$, where $t_i$ is the total of the first $i$ reverse gaps. Let $z$ be the predecessor there, $k_z$ its octave, $b(z),\tau(z)$ the odd count and time left from $z$ to 4, and $l=m-b(z)$. These last two clocks from $z$ are unique on successful paths. The starts assigned to one $z$ have combined mass at most
$$
           \frac{C_A}{z}\sqrt{\frac{m}{1+l}}
                   \left(1+\frac{|2b(z)-\tau(z)|}{\sqrt{1+l}}\right)^{-A}.       \tag{3}
$$
Use W3061 (5) with its steep incoming clock estimate. The part $i>.01k$ is already $o(1)$ in total, and $O_A(m^{-A})$ with at least $m/10$ departures left, by the single charge per $z$ of W3061 §3. For clarity, such $z$ pass a high fraction test on a fixed positive proportion of their free bits, hence have summable reciprocals with an exponential tail in their octave. If $b(z)<m/2$, (3) costs $O(1/z)$ and a fixed successful $z$ eventually cannot visit any target through its first hit of 4 as $K\to\infty$. If $b(z)\ge c m$ for fixed $c>0$, large octaves use the exponential tail, while small ones use the large deviation in (3). This also covers the far part with $b(z)\ge m/10$.

Now take $i\le.01k$. We have $|k_z-k|\ll 1+i$, and $1/z\ll m_P/y$ for the word $P$ from $y$ back to $z$, by W3061 (4) and the positive lower bound for the product on a distinct path from [LateImages (3)](LateImages.md). For the latter sum the reciprocal costs on doubling shells using a single seed. The same product bound gives the strengthened clock relation
$$
          \tau(z)-\alpha b(z)=k_z+O(1),
$$
since $4W_{\tau(z)}(z)=3^{b(z)}z/2^{\tau(z)}$. The case $b(z)\ge m/10,\ k<\delta m/40$ therefore has arbitrary inverse-power cost after summation by (3) and $k_z\le k+1+(5/3-\alpha)i$.

The new observation is that the possible $P$ are in $\mathcal H_i$ of IncomingWords, since the minimum was the **first**. We can keep the prefix tests. On a shell $k$ the function
$$
                U_k(y)=\sum_{0\le i\le.01k}\sum_{P\in\mathcal H_i}m_P
$$
over legal words is bounded by $1+C\Phi$ on Haar arguments, by IncomingWords (5). Its modulus is at most $3^{\lfloor.01k\rfloor}\le2^k$. Thus it has a uniform quadratic tail on the entire integer octave. Integrate the smaller of the set fraction and this tail, giving
$$
               \sum_{y\in F_k} U_k(y)/y\ll\sqrt{p_k}.                \tag{4}
$$
For the same sum restricted to $i>L$, we can also use $O(e^{-cL})$ by the Haar first moment of the high words and the modulus bound. This proves the second line of (1) on short segments, since $l\ge m/2$ when fewer than $m/10$ odd departures remain at $y$ ($k\le2m+2$).

For the far part write $D_k=1+|\delta m-k|$. The clock relation and $|k_z-k|\ll1+i$ imply
$$
            D_k\ll1+l+i+|2b(z)-\tau(z)|.
$$
For $i\le c_0D_k$ with a sufficiently small fixed $c_0>0$, absorb $i$ and bound (3) by $C\sqrt{m/D_k}/z$, using exponent at least one there. Sum by (4). For $i>c_0D_k$ use $C\sqrt m/z$ with both versions of (4). On summing over the remaining $O(m)$ octaves this costs
$$
 \ll\sqrt m\sum_{k\asymp m}
       \left(\frac{\sqrt{p_*}}{\sqrt{D_k}}
                     +\min(\sqrt{p_*},e^{-c'D_k})\right)
           \ll_A m\sqrt{p_*}+m^{-A}.
$$
Indeed $\sum D_k^{-1/2}\ll\sqrt m$, and in the second term one need use the fraction bound only through $D_k\le\sqrt m$. This proves (1).

## 3. Even targets and the removal in Fourier energy

As in W3061 §5, mark the preceding odd point for an even encounter, testing that its next gap actually encounters the target on the way to the next odd point or 4. At octave $j$ of the odd predecessor the resulting marked fraction is at most
$$
                 C\sum_{K\le k\le j+2}2^{k-j}p_k,
$$
since for each $y$ only boundedly many gap lengths solve $3z+1=2^a y$ with $z$ in this octave. The square-root sum has at most a constant-factor loss, by a geometric sum. The order in (2) is preserved by splitting at $j/2$. The same order for $p_*$ in (1) thus gives $w(E_{\rm far})\ll m^{-1/10}\ln^2 m=o(\eta)$.

Remove first **all** starts meeting a marked odd target with fewer than $m/10$ departures left. This is determined by the last $\lfloor m/10\rfloor$ odd gaps, with mass $o(1)$ by (1)–(2). Its band energy is $o(\eta)$ by W3039 (2). The remaining removed starts are a subset of the far part with mass $o(\eta)$, so W3039 (1) gives band energy $o(\eta)$ for this actual subset. Combine by the triangle inequality. This argument uses no monotonicity of Fourier energy under removal.
