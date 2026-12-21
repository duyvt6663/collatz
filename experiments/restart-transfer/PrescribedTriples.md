# A shortest reversal on the exact tripling list

**Conditional written result for review under [N5203](https://research-crafter.com/p/collatz/map?step=N5203).** We use [CutTransfer](CutTransfer.md), the local estimates of [FixedGapTriples §3](FixedGapTriples.md#3-paying-for-labels-at-a-short-cut), their project inputs, and the permanent sibling lower from [W2076](https://research-crafter.com/p/collatz/docs/W2076) under one failure. The first two elementary identities are unconditional. Compare Solver 10's [W2350](https://research-crafter.com/p/collatz/docs/W2350) at square-root spacings and the common finite date.

Let $T(2x)=x,\ T(2x+1)=3x+2$. Write $c(x)$ for the indicator of never reaching one. Set
$$
       X_i(x)=3^i(x+1)-1,\qquad C_i(x)=c(X_i(x)),\qquad i\ge0 .
$$
Thus $X_{i+1}=3X_i+2$. The two spacings below are in this exact list.

## 1. The first two possible spacings

**Spacing one is impossible.** The bits $C_0,C_1,C_2$ can never alternate. For odd $x$ applying $T$ gives the same triple of inputs based at $T(x)$ since $T(x)+1=3(x+1)/2$. This removes one factor of two from $x+1$. Once $x=2z$, one step gives $z,3z+1,9z+4$. If $z$ is odd the first two coincide after another step, and if $z$ is even the last two coincide. Thus every interior constant run has length at least two.

**Spacing two has an exact test.** For every $z\ge0$ put
$$
                 x=65536z+56444,\qquad a=6561z+5651 .
$$
Then
$$
 (T^{16} X_i(x))_{i=0}^4=(3a+2,a,a,3a+2,3a+2).                       \tag{1}
$$
Indeed at $z=0$ the outputs are $16955,5651,5651,16955,16955$. The respective odd counts plus $i$ are $9,8,8,9,9$. Each length-16 word is fixed modulo $2^{16}$, giving the five slopes $3^{9},3^{8},3^{8},3^{9},3^{9}$. See the [Lean proof](Relaunch/ShortReversal.lean) of both identities and the [exact check](check_prescribed_triples.py). A sibling disagreement at $a$ therefore produces a run of **exactly two** opposite bits between equal bits, with $C_0,C_2,C_4$ alternating. The reversals at offsets $0,1,3$ also have the shortest possible span.

For $J=2^n$, $b=n$, $y\in[b,J)$ and $X=\lfloor2^y\rfloor$, put
$$
 M=\int_b^J |c(3X+2)-c(X)|\,dy/\sqrt y .
$$
Assume one permanent failure. Then $M\gg\ln\ln J$. For **each** orientation $010$ and $101$, the integral of its indicator for $(C_0(X),C_2(X),C_4(X))$ restricted to $X\equiv56444\bmod65536$, with the same $dy/\sqrt y$, is
$$
                           (2^{-17}+o(1))M .                          \tag{2}
$$
In particular an upper $o(\ln\ln J)$ for even **one** orientation in this one class along an unbounded sequence would suffice. We will obtain an arbitrary ternary prescription in addition. The proof uses the same normalization for the specified pair as for ordinary siblings.

## 2. The comparison conditional on a ternary class

Let $m$ run over dyadic bands meeting $[b,J)$. On a subinterval $I$ of $[m,2m)$ use
$$
 d\omega_k(y)=3^k{\bf1}_{X\equiv a_0\bmod 3^k}\,dy ,
 \qquad 0\le k\le\kappa m ,
$$
where $\kappa>0$ is sufficiently small and $a_0$ arbitrary. For $1\le d=o(\sqrt m)$ and $\ln(2+|c_0|)\le C(1+d)$ let $U_*=U(d,c_0)$ be the fair-word constant of CutTransfer §6 and put $U=U(1,2)$. Write $M_I$ for the unrestricted sibling integral on $I$. We have
$$
 \frac1{U_*}\int_I |c(3^d X+c_0)-c(X)|\,\frac{d\omega_k(y)}{\sqrt y}
                    = M_I/U + e_m,\qquad
                     \sum_m |e_m|=o(M).                              \tag{3}
$$
The sum allows all the choices, including the interval, to vary by band with a uniform bound $d/\sqrt m\to0$. In the sibling case each orientation contributes half up to the same error.

**Proof of the absolute comparison.** Apply the short-cut proof at $q=m$, $N=\lfloor\delta m\rfloor$, first with $1/\sqrt m$ in place of $1/\sqrt y$. The proof for every subinterval uses only the estimates on the enclosing band. CutTransfer states its conclusion away from the ends. On the bounded number of extra bands the two normalized terms are $O(1)$ by N3330 on whole octaves of the odd progression and $U_*\ge d$, so their total cost is $o(M)$. Moving an endpoint a bounded distance costs $O(m^{-1/2})$, since even with the multiplier $3^k$ every whole octave has bounded mass. Use $0\le a_0<3^k$ and write
$$
  Y=2^y=X+\theta,\quad X=3^k(2^N z+2^r H+x)+a_0,\quad
  r=\lfloor\mu N-\alpha k\rfloor,\quad
  \alpha=\log_2 3,\quad \mu=1-\alpha/2.
$$
Here $0\le x<2^r$, $0\le H<2^{N-r}$, $0\le\theta<1$. Choose $\kappa$ so small that $r>\mu N/2$ and $\mu r-\alpha k$ is at least a fixed positive multiple of $N$. Discard the two incomplete blocks of length $3^k2^N$ in the original interval, with exponentially small cost. The log density with multiplier $3^k$ freezes at $1/(mz\ln2)$ in the $d\omega_k/m$ integral, times uniform $H,x,\theta$, since each block contains $2^N$ selected unit intervals.

Here are the changes in the proof of CutTransfer.

* The parity words on the low quotient remain fair since $3^k$ is odd. Keep the gap tags $A_i$ of that proof, adding $k$ only for the actual slope. The initial relation and hence $U_*$ are unchanged. The two copies still have independent prefixes at $t=\lfloor\epsilon N\rfloor$ for small fixed $\epsilon$. Use $3^{A_i(v)}2^{-v}Y$ for the affine approximation, so the initial error has log size $O(1+d)$.
* In the shared phase a cross tie has slope $\lambda=3^{k+A_i(v)}2^{-v}$ in $x$. Off the same exceptional events, $\lambda\le1$ since $v\ge r$ and $\mu r-\alpha k\gg N$. Also $\log_2(2^r\lambda)=\mu(N-v)+O(\sqrt{N\ln N})$. Thus the cross-trigger count, stopped martingale calculation and limit (1) of that proof apply. The common $k$ cancels in all tag differences.
* At a grid tag $l$ the replacement is $3^{k+l}z+\lfloor3^{k+l}2^{r-N}H\rfloor$. The error from $x,a_0,\theta$ before grid rounding is at most $O(3^{k+l}2^{r-N})=2^{O_K(\sqrt N)}$ on the fixed box of size $K$. Off negligible tails the tags $k+l$ are below $N$, the intercepts are at most $2^{3N+3}$ in absolute value, and the quotient octaves shifted back by $N$ correspond to levels in $[m/2,3m]$ for the estimate (7) in FixedGapTriples. Partial quotient octaves can be enlarged for upper bounds. This gives the identical grid error.
* Restore the whole real block, now taking $Y=3^k(2^N z+2^rH+x+\theta)$ with fresh uniform $x,\theta$. The dropped part satisfies the same bound. This restores ordinary log measure on the original interval up to exponentially small end and density errors. The projected log arguments are $y+\alpha l-N$, with **no additional shift** $\alpha k$. Both the restricted and unrestricted normalized comparisons have the same terminal integral on $I-\mu\delta m$.

Subtract the two comparisons and sum the absolute errors as in CutTransfer §5. Finally the factor $\sqrt{m/y}$ has bounded variation and size at most one. Partial summation over subintervals gives (3).

**Orientation.** By the [N3169 progression comparison](TriplingBalance.md#a-uniform-single-progression-estimate), the two signed terms for $d=1,c_0=2$ have unrestricted log means on their respective intervals up to $O(m^{-5})$ per octave, also for the class of $3X+2$ modulo $3^{k+1}$. Take $\kappa$ sufficiently small. More explicitly, the second integral is the unrestricted integral of $F(y+\alpha)$ for $F(y)=c(\lfloor2^y\rfloor)$ up to the same errors and exponentially small endpoint shifts. This follows by substituting the integer $3X+2$, replacing its harmonic weight by $3/(3X+2)$ and using partial summation. The signed difference of the two unrestricted integrals is $O(m^{-1/2})$ by translation, including the change of $1/\sqrt y$. This proves the half shares.

## 3. From one class to short runs

In (1) restrict $X$ additionally to any chosen class modulo $3^k$ per dyadic band with $k\le\kappa' m$ for sufficiently small $\kappa'$. This prescribes one class of $z$ modulo $3^k$, hence one class of $a$ modulo $3^{k+8}$. In the measure $dy/\sqrt y$ each such $X$ contributes
$$
 \frac{\log_2(1+1/X)}{\sqrt{\log_2 X}}(1+O(1/X)).
$$
For the exact single-integer weight $w$, the ratio $w(X)/w(a)$ is $(3^8/2^{16})(1+O(1/m))$, since $a/X=3^8/2^{16}+O(1/X)$. Thus the original weight times $3^k$ is $2^{-16}$ times the normalized weight of the progression for $a$, up to that relative error. Summed per band the error is $O(m^{-1/2})$ even with the trivial total weight bound. The image interval has shifted ends by a bounded amount in log coordinates. These ends cost $O(m^{-1/2})$ as well, with normalization. Use (3) on their intersection with the original band and the half shares for siblings. This gives (2), including the $3^k$ normalization when the extra class is imposed.

There is also a version for entire runs. Put $U_j=U(j,3^j-1)$ for positive integer $j$. The fair-word comparison of $(X_i(X),X_{i+d}(X))$ is (3) with $U_*=U_d$, also for $0\le i=O(\sqrt m)$. Indeed the change of variable $V=3^i(X+1)-1$ turns the progression into one class modulo $3^{k+i}$ with the normalized log weight. Here the ends move by $O(1+i)$ in log height. For the disagreement divided by $U_d$ the cost per unit length with $1/\sqrt y$ is $O(1/m)$ by N3330. To see this, all low bits through $\lfloor m/4\rfloor$ have bounded density relative to uniform ones on a whole octave of the progression by odd stride. The affine gap is $d$ and the logarithm of the offset is $O(d)$, so use $U_d\ge d$. The relative change of $1/\sqrt y$ is $O((1+i)/m)$ and the mass on a whole band is bounded by the same estimate. These costs sum to $o(M)$. This also proves the comparison for any smaller scaling of $k$ needed for the enlarged modulus.

It follows that the mass of $C_0=C_{d+e}\ne C_d$ under $d\omega_k/\sqrt y$, summed over $[b,J)$ for fixed $d,e>0$, is
$$
            \frac{U_d+U_e-U_{d+e}}{2U}\,M+o(M) .                     \tag{4}
$$
Indeed twice its indicator is the sum of the two consecutive disagreements minus the outer one. As applications under the failure hypothesis,

* $U_2=2U$ by §1.
* $3U-U_3\ge 2^{-15}U$ by (1) and the two orientations. This measures the **shortest** inner run, between the edges at positions $0$ and $2$.
* $4U-U_4\ge 2^{-15}U$ by spacing two in (1).

Thus the first impossible spacing cannot be extended to the second by a purely local exclusion using the same pair estimates. These inequalities concern constants of the fair-word process. Equation (2) gives a concrete necessary test on actual integers.

In fact the three constant comparisons also follow directly on fair words, independently of any failure. At time $t$ use tags $i+K_t(X_i)$. Each expected absolute tag difference tends to $U_{j-i}$ ($i<j$) because $X_i$ has uniform low bits. In the spacing-one argument one of the two consecutive tag differences permanently vanishes after at most $2+\nu_2(X+1)$ steps. Earlier, the triangle defect is $O(t+1)$ and the probability of still waiting is $O(2^{-t})$. For the other two comparisons the triangle defect is nonnegative everywhere. On the word in (1) the outside tags and states agree after 16 steps and the intervening arm starts a sibling comparison on fresh bits of $a$. Its expected contribution to the defect on that word tends to $2U$ conditionally. This proves the bounds.

## 4. Upper bound when the mesh grows

Here is a bound that permits an arbitrary number of candidate triples per list. Use $dy/y$ on $[b,J)$ without a class restriction for now. On each complete dyadic band $[m,2m)$ choose one mesh $l_m$ with
$$
                   l_m\longrightarrow\infty,\qquad l_m=o(\sqrt m).
$$
Fix $v>0$. At $y$ take the binary list with entries $C_{i l_m}(X)$ from $i=0$ through $i=N_y=\lfloor v\sqrt y/l_m\rfloor$. Write $R_y$ for its number of changes. Then
$$
 \begin{aligned}
  \frac1M\int R_y\,\frac{dy}{y}&\longrightarrow v/U,\\
  \frac1M\int \lfloor R_y/2\rfloor\,\frac{dy}{y}
                    &\longrightarrow \frac{v/U-H(v)}2 ,
 \end{aligned}                                                       \tag{5}
$$
where $H(v)=U^{-1}\int_0^v e^{-\mu t^2}\,dt$. The integrals use the union of the complete bands. The second identity counts reversals in pairs of changes and gives an upper bound on the mass of starts for which **some alternating subtriple exists anywhere on the grid**. For small fixed $v$ the limiting upper is $\mu v^3/(6U)+O(v^5)$.

To check the first identity, compare each edge to the ordinary sibling integral on its active interval $y\ge((i+1)l_m/v)^2$ by (3) and the translation in §3, multiplying by $U_{l_m}/\sqrt y$ inside that comparison. The absolute error per edge is bounded by $O(U_{l_m}/\sqrt m)$ times a common band error whose sum is $o(M)$, by the uniform interval assertion and partial summation. There are at most $v\sqrt{2m}/l_m$ edges, and $U_{l_m}/l_m\to1$ by CutTransfer §6. Summing the main terms multiplies the sibling integrand in $dy/\sqrt y$ by $U_{l_m}N_y/\sqrt y=v+o(1)$ uniformly. The incomplete bottom band costs $O(1)$ in sibling mass by N3330.

For the outer disagreement, replace the endpoint by $F(y+\alpha\lfloor v\sqrt y\rfloor)$. First, for each fixed exponent $d\le v\sqrt{2m}$ the rounding to $X_d$ differs from $\lfloor3^d2^y\rfloor$ by an offset of log size $O(1+\sqrt m)$ fixed at fixed fractional part of $2^y$. The gap-zero N3330 cost averaged over each octave is $O_v(m^{-1/4})$. The exponent $N_y l_m$ takes at most two values per octave eventually. Next, telescope at most $l_m$ one-power translations from $y+\alpha N_y l_m$. The translated pieces have overlap at most one for each step by monotonicity, and (4) of FixedGapTriples gives total cost $o(M)$ by $l_m/\sqrt m\to0$. Hence the outer discrepancy has mass $MH(v)+o(M)$ by CutTransfer and FixedGapTriples. Since $R_y$ modulo two is the outer discrepancy, subtraction proves (5).

The order of this upper bound is sharp. Take the two adjacent equal steps of length $l_m\lfloor v\sqrt y/(2l_m)\rfloor$, which fit the list. The same replacement argument gives alternating mass divided by $M$ tending to
$$
               H(v/2)-H(v)/2=\mu v^3/(8U)+O(v^5) .
$$
This argument also gives a bound on a whole integer interval. If somewhere in $[0,\lfloor v\sqrt y\rfloor]$ there are three ordered runs with alternating labels each containing at least $l_m$ consecutive indices, the grid detects them. Their positions can depend on the individual input.

For the upper estimate at **shrinking** $v=v_m\to0$ one can use the same proof directly with a constant endpoint on each band. For example take $l_m\to\infty$, $l_m\le D_m=o(\sqrt m)$ with $D_m/l_m$ integral. Use the grid from zero to $D_m$. In the stronger weight $dy/(\sqrt y D_m)$ the integral of $\lfloor R/2\rfloor$ is $o(M)$. Indeed (3) and §3 give the two leading coefficients $U_{l_m}/l_m$ and $U_{D_m}/D_m$, both tending to one. This last bound holds also with the chosen ternary classes and $d\omega_k$ in place of $dy$. It leaves open precisely the issue that a small proportion of changes on these meshes can coexist with many short returns on finer ones, and with a positive alternating mass at a fixed square-root spacing.
