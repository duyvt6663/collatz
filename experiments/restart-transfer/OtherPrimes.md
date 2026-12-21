# Extension to any finite choice of primes

The [local obstruction](LocalRanks.md) also holds with $\nu_p(P(X,S))$ among the inputs for any finite collection of additional fixed primes $p\ge5$. The argument below uses the notation of that proof.

First, the prescribed low bits allow $L=L_0+6\cdot2^J M n$ for all $n\ge0$, where $M$ is the product of $p-1$ over the additional primes. We can require $\nu_p(x-\gamma)$ bounded above by a constant independent of $J,L_0$. Indeed, $x=9/8+(13/8)3^L$, so the difference in $x$ between two choices $n\ne n'$ has valuation
$$
 C_p+\nu_p(n-n'),\qquad C_p=\nu_p(13)+\nu_p(3^{6M}-1).
$$
This follows by expanding an integer congruent to one modulo $p$ to powers divisible or prime to $p$. At most one class of $n\bmod p$ can have $\nu_p(x-\gamma)>C_p$. Avoid these classes simultaneously by the Chinese remainder theorem. This still allows arbitrarily large $L$.

For a given phase and polynomial, put $\alpha=f/w$ and $\beta=f$. At block $i$ we have
$$
 P(X,S)=P\big(\gamma_j+(F/W)(x-\gamma)\alpha^i,\ Fs\beta^i\big)
       =\sum_{a,b} c_{ab}(\alpha^a\beta^b)^i .
$$
Keep only nonzero terms. The bases are distinct by their valuations at two and three. They are $p$-adic units, and each coefficient has valuation bounded above by a constant by the choice of $L$. The latter follows by expanding $P(\gamma_j+Y,Z)$ before substituting for $Y,Z$.

**Determinant estimate.** Denote the $m$ bases by $\lambda_j$. Put $e=m(m-1)/2$, $A=e+2$ and $r=(p-1)p^A$. Among $T$ consecutive indices in any fixed class modulo $r$, write $m$ chosen distinct indices as $i_\ell=t+rk_\ell$ with $0\le t<r$. With $u_j=\lambda_j^r-1$, $\nu_p(u_j)\ge A$. For $V$ denoting the Vandermonde product,
$$
 \nu_p\det(\lambda_j^{i_\ell})
 =\nu_p\left(\frac{V(k)V(u)}{\prod_{a=0}^{m-1}a!}\right)
 \le C+e\log_p T .
$$
To see the equality, discard the column units $\lambda_j^t$ and expand $\det((1+u_j)^{k_\ell})$ by Cauchy–Binet. Each term is a product of the determinants of $\binom{k_\ell}{n_a}$ and $u_j^{n_a}$ for strictly increasing nonnegative $n_a$. The term $n_a=a$ is the displayed fraction. For any other term let $\Delta=\sum_a(n_a-a)>0$. After multiplying by $\prod_a n_a!$ the first determinant is an alternating polynomial with integer coefficients, divisible by $V(k)$. The second is divisible by $V(u)$ with homogeneous quotient of degree $\Delta$. Relative to the first term this gives valuation at least
$$
 A\Delta-\sum_a\nu_p(n_a!)\ge (A-1)\Delta-e\ge1 .
$$
The estimate follows since the $u_j$ are distinct fixed rationals and $|k_\ell-k_{\ell'}|\le T$.

If all $m$ sampled values had valuation above $C+e\log_p T$ plus the uniform upper bound on the coefficient valuations, multiplying by the adjugate of the evaluation matrix would contradict that bound. Hence at most $(m-1)r$ exceptional sites occur among any $T$ consecutive blocks per phase, prime and polynomial. The remaining valuations are bounded by $O(1+\log T)$, exactly what is needed for the finite-label count. The [finite checks](check_other_primes.py) verify the determinant formula for 150 examples.
