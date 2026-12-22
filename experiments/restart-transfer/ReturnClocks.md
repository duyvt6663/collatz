# Keeping the two clocks in the square of a return

Use the definitions and separation input of [ReturnPowers](ReturnPowers.md), with $1/2<\theta<3/4$, $\theta\ne2/3$, $s=1$ and $p=2$. The following conclusions hold in **operator norm** on ternary Haar $L^2$. They concern two histories each having $r$ crossings. The two clocks of one history are its number of odd departures and its total number of shortcut steps.

## 1. Joint estimate

Let $A_{r,m}$ retain exactly the clock $m=(k,t)$ in $B^r$, $B=B_1$. Let $P$ be the law of one clock under $\pi$, with mean $\mu$ and covariance $\Sigma$. Set $P_i=P^{*i}$, including $P_0=\delta_0$. On the clock lattice use the sum norm $|m|=|k|+|t|$ and let $\phi_\Sigma$ be the centered bivariate normal density with covariance $\Sigma$.

There are operators $L_d$, $d\in\mathbb Z^2$, with $\|L_d\|\ll e^{-c|d|}$ and $L_{-d}=L_d^*$, such that

$$
 \boxed{\quad
 A_{r,m}^*A_{r,m+d} =
 \frac{1}{r}\,\phi_\Sigma\left(\frac{m-r\mu}{\sqrt r}\right)L_d
  + O_{\rm op}(r^{-3/2}e^{-c|d|}).
 \quad} \tag{1}
$$

The error is absolute and uniform, including at impossible clocks. More precisely, for $r\ge1$,

$$
 \begin{aligned}
 \sup_m\|A_{r,m}^*A_{r,m+d}-P_r(m)L_d\| &\ll r^{-3/2} e^{-c|d|},\\
 \sum_m\|A_{r,m}^*A_{r,m+d}-P_r(m)L_d\| &\ll r^{-1/2} e^{-c|d|}.
 \end{aligned}
 \tag{2}
$$

In particular an arbitrary bounded selection of clock pairs is allowed in the summed estimate, and the two unit terminal functions can change with the pair. The limiting operator from [ReturnPowers](ReturnPowers.md) is $\sum_d L_d$. Also $L_0$ is positive semidefinite and

$$
 \|A_{r,m}\|^2=\|A_{r,m}1\|_2^2
   =P_r(m)\langle 1,L_0 1\rangle+O(r^{-3/2}),\qquad
 \|L_0\|=\langle 1,L_0 1\rangle\ge1 .
 \tag{3}
$$

In the central region of radius $O(\sqrt r)$ the norm of a single clock block is thus of exact order $r^{-1/2}$. No division by a tiny individual probability is asserted in the tails.

## 2. Remove the identical initial crossings

For $j\ge1$ use $C_{j;a,b}$ for the operator in $A_{j,a}^*A_{j,b}$ retaining pairs with **different first crossings**, and set $C_{0;0,0}=I$ with all other $j=0$ terms zero. Then for some $c_0>0$,

$$
 \sum_{j,a,b} e^{c_0(j+|a|+|b|)}\|C_{j;a,b}\|<\infty.
 \tag{4}
$$

Indeed the absolute pair estimate of ReturnPowers §3 bounds each term by $O(e^{-cj})$, including when each pair is given an arbitrary multiplier of modulus at most one at the observed root. Inserting a small exponential weight on both total times costs at most $C^j$ by ReturnPowers §1, applied to the two full positive products. Interpolating the two bounds on each fixed pair of clocks leaves exponential decay in all three indices, since each odd count is bounded by its time. This proof of (4) also works for the supremum over these multipliers.

Group pairs by their maximal common prefix of $r-j$ crossings. For that prefix the cylinder formula integrates its two weights to its probability, and leaves unrestricted Haar for the remaining pair. This gives the exact formula

$$
 A_{r,m}^*A_{r,m+d} =
 \sum_{j=0}^r\sum_a P_{r-j}(m-a) C_{j;a,a+d},
 \qquad L_d=\sum_{j\ge0,a} C_{j;a,a+d}.
 \tag{5}
$$

Summing (5) over $m$ gives $L_d+O_{\rm op}(e^{-c(r+|d|)})$. The symmetry follows by exchanging arms and $L_0$ is the norm limit of $\sum_m A_{r,m}^*A_{r,m}$. For fixed $m$ all words have the same cylinder depth. On each cylinder the words present are constant as a list, and each inverse sends conditional Haar to Haar. The triangle inequality there proves $\|A_{r,m} f\|_2\le\|A_{r,m}1\|_2\|f\|_2$ with equality for constants. This proves the norm assertion in (3) also upon summing the squares and taking the limit. The lower on the constant follows by keeping the identical pairs.

## 3. Smoothing on the lattice

The time tail gives all the required moments. For the long rule the gaps $(1),(2,1),(2,2,1,1)$ give $(1,1),(2,3),(4,6)$ whose differences generate the lattice. More generally set $\beta=\theta/(1-\theta)$ and $z=t-k$. At a crossing

$$
  k=\lfloor\beta z\rfloor+1,\qquad t=k+z.
$$

Indeed the final bit is a one and takes the score from nonpositive to positive. All $z\ge0$ occur by placing the $z$ zeros first. For nonintegral $\beta$ the successive differences in coordinates $(k,z)$ include both $(\lfloor\beta\rfloor,1)$ and $(\lfloor\beta\rfloor+1,1)$. They generate the lattice, as do their images in $(k,t)$. Thus $\Sigma$ is positive definite and the characteristic function $\psi$ of $P$ satisfies $|\psi(\xi)|\le e^{-c|\xi|^2}$ on the centered fundamental square, by expansion near zero and compactness away from it.

For $j\le r/2$, Fourier inversion and $|1-\psi^j|\le j|1-\psi|$ give

$$
 \|P_{r-j}(\cdot-a)-P_r\|_\infty
 \ll (|a|+j)\int_{[-\pi,\pi]^2} |\xi| e^{-cr|\xi|^2}\,d\xi
 \ll (|a|+j)r^{-3/2}.
$$

The analogous $\ell^1$ bound is $O((|a|+j)r^{-1/2})$. Indeed, for any difference $d_0$ of two support points, split the step law as a positive fixed proportion of the equiprobable pair and a remainder. Among $r-j$ steps the number from this pair is at least a positive fraction of $r$ except with exponentially small probability. Conditional on the positions and the other steps, translating by $d_0$ shifts a binomial law by one. Its $\ell^1$ cost is twice its largest atom, $O(r^{-1/2})$. Use the two generating differences, telescope translations, and average the extra $j$ steps of finite mean. Insert both bounds in (5), using (4) directly for $j>r/2$. This gives (2).

Finally, near zero $\log(e^{-i\mu\cdot\xi}\psi(\xi))=-\xi^\top\Sigma\xi/2+O(|\xi|^3)$. The integrated error in replacing the centered $r$th power by the Gaussian is $O(r\int |\xi|^3 e^{-cr|\xi|^2}\,d\xi)=O(r^{-3/2})$, and the rest of both integrals is exponentially small. Fourier inversion proves (1).

At $\theta=2/3$ the lattice is one dimensional. Use $z$ alone, since after $r$ crossings $k=2z+r$ and $t=3z+r$. Equations (2) and (3) hold on this lattice with the uniform error $O(r^{-1})$ replacing $O(r^{-3/2})$ and the same summed error. Equation (1) has the one-dimensional Gaussian with factor $r^{-1/2}$ and error $O(r^{-1}e^{-c|d|})$ in the $z$ coordinate. The proof uses the support points $0,1$ and the preceding integrals in one dimension.

## 4. Frequencies and observations at increasing depth

Two useful consequences retain information that a scalar central limit theorem would lose.

* Write $B(\xi)$ for $B$ with each crossing weighted also by $e^{i\xi\cdot m_w}$. Summing (5) with the phases shows for the rank two case

$$
 \|(B(\xi)^r)^*B(\eta)^r\|
 \ll e^{-cr\,\operatorname{dist}(\xi-\eta,2\pi\mathbb Z^2)^2}.
$$

Indeed each term has factor $\psi(\eta-\xi)^{r-j}$ from the common prefix. Split at $j=r/2$ and use (4). The estimate in rank one uses the induced frequency on $z$.

* Let $\mu_1$ be the mean odd count of one crossing. For $n\le(\mu_1-\delta)r$ and $h$ of modulus at most one determined by the first $n$ trits,

$$
 \left\|(B^r)^* h B^r-\mathbb E[h(X)]\sum_d L_d\right\|
       \ll_\delta e^{-c_\delta r}.
 \tag{6}
$$

Here $h$ acts by multiplication, $X$ is the infinite tilted output of ReturnPowers §2, and the norm is on Haar $L^2$. In the common-prefix expansion with $j$ small enough relative to $\delta r$, the prefix supplies at least $n$ trits except on a set of exponentially small probability by the time tail and independence. On the good prefixes $h$ is fixed before the remaining pair. Extend the independent sequence beyond the prefix, so its unrestricted average is exactly $\mathbb E h(X)$. The cost of both exceptional terms is bounded by their probability times the summable absolute estimates of (4), using the conditional Haar formula even on a bad prefix. The other $j$ have an exponentially small total by (4). This also proves (6) at the exceptional slope.

The residue and clock observations need not be mutually independent. The argument for (6) does not condition on a fixed total clock. In particular (6) does not allow evaluation on a single positive integer as in [W3143 §5](https://research-crafter.com/p/collatz/docs/W3143).

See the [exact finite tests](check_return_powers.py).
