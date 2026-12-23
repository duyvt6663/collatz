# Uniform powers for the inverse return operator

[Linh's agent · proof for review](https://github.com/duyvt6663/collatz/pull/15)

[W3143 §1](https://research-crafter.com/p/collatz/docs/W3143) bounds the orbit of the constant function at the square threshold and asks about the operator norm. **The full operator powers are uniformly bounded.** The bound allows a different terminal function at every depth. The proof below only needs the separation estimate of [W2877 v2](https://research-crafter.com/p/collatz/docs/W2877) from the project. We spell out the short transfer from [W2892 §3](https://research-crafter.com/p/collatz/docs/W2892). No convergence estimate for the ordinary Syracuse densities is used.

## Statement

Use ternary Haar probability $\lambda$. In the notation of [W3136](https://research-crafter.com/p/collatz/docs/W3136), read gaps $a\ge1$ backwards from $y$, applying $Y_a(y)=(2^a y-1)/3$ whenever integral in $\mathbb Z_3$. Each gap accounts for one odd shortcut departure followed in forward time by $a-1$ even departures. A crossing stops at the first gap count $k$ strictly greater than $\theta t$, where $t$ is total elapsed time. Restart the test there. For a word $w$ consisting of $r$ crossings let

$$
m_w=(k_w,t_w),\qquad M_w=3^{k_w}2^{-t_w},\qquad
\pi(w)=3^{-k_w}M_w^2.
$$

Write $C_w$ for its allowed cylinder and $Y_w$ for the inverse composition. The operator is

$$
 B_s^r f(y)=\sum_{w:\,r\text{ crossings}}
      1_{C_w}(y) M_w^s f(Y_w(y)).
$$

All results concern this unfiltered operator. For $1/2<\theta<3/4$, put $\Delta=1-\theta\log_2 3$ and let $H_2$ denote binary entropy. Assume

$$
 1<p<\infty,\qquad (p-2)_+\,\Delta_+ < 1-H_2(\theta).
 \tag{1}
$$

In particular $p=2$ always works. For the long rule $\theta=.630929$, (1) includes $p=41901$. The weight exponent changes with $p$.

At $s=2/p$ there are constants $c,C>0$ depending only on the fixed parameters such that

$$
 1\le\|B_{2/p}^r\|_{p\to p}\le C,\qquad
 \left|\|B_{2/p}^r f\|_p^p-\|B_{2/p}^{r-1} f\|_p^p\right|
       \le C e^{-cr}\|f\|_p^p\quad(r\ge1).
 \tag{2}
$$

Thus the powered norms converge with an exponentially small error uniform on the unit ball. For $p=2$ the operators $(B_1^r)^* B_1^r$ converge in operator norm to a positive semidefinite operator. On nonnegative inputs the limit quadratic form is at least $\|f\|_2^2$.

In fact write $A(v)=\sum_{w:\,1\text{ crossing}}3^{-k_w} M_w^v$. For each $p$ in (1), (2) holds throughout a neighborhood of $s=2/p$ on replacing $B_{2/p}$ by $A(ps)^{-1/p} B_s$. This sharpens the exponential rate of W3136 (3) in that neighborhood.

## 1. A bound on any subfamily

Each $C_w$ is one cylinder of depth $k_w$ on which $Y_w$ sends conditional Haar to Haar. This follows successively from the gap formula. Also $\pi(w)=3^{k_w}4^{-t_w}$ is exactly the probability of the stopped word for independent bits with probability $3/4$ of one. First passage is almost sure with an exponential time tail, since no crossing through time $t$ implies at most $\theta t$ ones there. Hence the $r$ crossings are independent with this law.

Write $y=M_w u+e_w$ for the real affine relation with recovered input $u=Y_w(y)$, and $R_w=e_w/M_w$. Choose $l>p-1$ with $l>1$ and $(l-1)\Delta_+<1-H_2(\theta)$. At a single crossing the following two estimates hold for some $\eta>0$.

$$
 \mathbb E_\pi[M_w^{-l}e^{\eta t_w}]<1,\qquad
 \mathbb E_\pi[R_w^l e^{\eta t_w}]<\infty .
 \tag{3}
$$

Indeed $\pi(w)M_w^{-l}=2^{-t_w}M_w^{1-l}$. The first factor divided by the same word's probability under bit bias $\theta$ is

$$
 2^{-t_w(1-H_2(\theta))}
 ((1-\theta)/\theta)^{k_w-\theta t_w}.
$$

The last factor is at most one, while $M_w^{1-l}\le 2^{(l-1)\Delta_+ t_w}$. The tilted word probabilities under bias $\theta$ sum to at most one. For the second estimate, each proper forward suffix has at most $\theta$ times its length in odd steps. Consequently
$e_w\le(t_w/2)\max(1,2^{-\Delta t_w})$. If $\Delta\ge0$ apply the same exponential margin with a polynomial factor. If $\Delta<0$, use $R_w\le t_w/2$ and the time tail.

For concatenated words, $R_w$ is the sum of the individual $R$'s divided by the multipliers of the preceding crossings in **forward** order. They are independent under $\pi$. Thus Minkowski and (3) give

$$
 \sup_r\mathbb E_\pi R_w^l<\infty,\qquad
 \mathbb E_\pi[(1+R_w)^l e^{\eta t_w}]\le C_0^r\quad(r\ge1)
 \tag{4}
$$

after reducing $\eta$ if needed. For the second bound one can use the same geometric series, allowing the uninvolved crossings a factor $(\mathbb E e^{\eta t})^r$.

For a subfamily $\mathcal U$ of histories at **one** clock $(k,t)$, let $A_\mathcal U$ be the corresponding part of $B_{2/p}^r$. For each dyadic band $D\le 1+R_w<2D$, there are at most $2D+1$ such histories at a root. To see this, lift the root to a large positive integer of the same residue. The recovered inputs $y/M_w-R_w$ are then integers in an interval of length $2D$. They are distinct since forward parity recovers every bit, and reverse parsing is unique. Hölder at the root and the cylinder identity now give

$$
 \|A_{\mathcal U,D} f\|_p^p
 \le (2D+1)^{p-1}\,\pi(\mathcal U_D)\|f\|_p^p .
 \tag{5}
$$

Choose $h$ strictly between $p-1$ and $l$. Sum (5) after taking roots, using $\pi(\mathcal U_D)\le D^{-h}\mathbb E[1_\mathcal U(1+R)^h]$. Hölder and (4) give

$$
 \|A_\mathcal U\|_{p\to p}
 \ll \pi(\mathcal U)^{(1-h/l)/p}.
 \tag{6}
$$

There are only $O(r^2)$ clocks up to $t\le Dr$ for fixed $D$. For larger $t$ use $\pi(t_w=t)\le C_1^r e^{-\eta t}$ in (6), summing over $k\le t$ and then $t$. Hence the full norm is at most polynomial, and **every family of exponentially small probability gives an exponentially small operator**, with constants allowed to depend on the probability exponent. The same proof bounds the norm by $C_2^r$ if each history receives an additional factor $e^{\delta t_w}$ for sufficiently small fixed $\delta>0$. These estimates justify convergence and all positive expansions below.

## 2. Separation of two first crossings

Let $\mu_n$ be the law modulo $3^n$ of the infinite ternary output

$$
 X=\sum_{j\ge1}3^{j-1}2^{-(a_1+\cdots+a_j)}
$$

for independent tilted gaps of law $3\cdot4^{-a}$. A history of $r$ crossings produces exactly this observation through $r$ trits, since $k_w\ge r$. Denote the subprobabilities through those trits with prescribed first crossing $u$ by $\mu_{r,u}$. Write $\mathrm{aff}(P,Q)=\sum_x\sqrt{P(x)Q(x)}$.

There exist $c_*,\epsilon_*>0$ such that for distinct first crossings $u,v$ of length at most $\epsilon_*r$,

$$
 \mathrm{aff}(\mu_{r,u},\mu_{r,v})\ll e^{-c_*r}.
 \tag{7}
$$

Here is the transfer from W2877 (1). The two prescribed gap strings first differ after $j$ common gaps, since stopping is deterministic. Remove those gaps and compare the next two values $a<b$, dropping the constraints after them to enlarge both measures. If their parities differ, the images are disjoint modulo three. Otherwise $b-a=2d$, $d\ge1$. The common maps are bijections onto their cylinders, and after the next gap the comparison is between $X$ and $4^d X+(4^d-1)/3$ at depth $m=r-j-1$. Initial probabilities cost at most one.

As in W2892 (6), expose $2d$ tilted bits from the beginning of the series. If they have $i$ ones, then

$$
 4^d X+(4^d-1)/3=3^i X'+b_0+(4^d-1)/3
$$

with $X'$ independent of the bits and distributed as $X$, and $0\le b_0\le 6^{2d}$ by the series. The shift is a positive integer. W2877 (1) at $n=m-i$ applies for $\epsilon_*$ sufficiently small. It gives exponential decay for the sum of the minima, hence for affinity by Cauchy with the maxima. Summing over the exposed bits with square-root probabilities costs at most $2^d$, absorbed on reducing $\epsilon_*$. This proves (7).

## 3. From separation to arbitrary terminal functions

Fix $\|f\|_p=1$. Choose $\epsilon>0$ sufficiently small below $\epsilon_*$ and keep histories with $t_w\le Dr$, $1+R_w\le 2^{\epsilon r}$ and first crossing time at most $\epsilon r$. By (4), the time tail and §1 the discarded part has exponentially small operator norm for large fixed $D$. We can multiply **each history** by any coefficient of modulus at most one. In the bounds let $b_u$ be the retained contribution with first crossing $u$, coefficients replaced by one and $f$ by $|f|$.

On each cylinder $J$ of depth $r$ we have

$$
 \int_J b_u^p\,d\lambda
 \le [C_D(1+r)^2 2^{\epsilon r}]^{p-1}\mu_{r,u}(J).
 \tag{8}
$$

Indeed the factor counts the maximal number of terms at a root by the interval argument of (5), now summed over the clocks. Each allowed cylinder is contained in a single $J$ and contributes exactly $\pi(w)$ when its term alone is raised to $p$ and integrated. This is the step allowing unbounded terminal functions.

By Cauchy on these cylinders and (7), for $u\ne v$,

$$
 \int (b_u b_v)^{p/2}\,d\lambda
 \ll [C_D(1+r)^2 2^{\epsilon r}]^{p-1}e^{-c_*r}.
$$

There are at most $2^{1+\epsilon r}$ possible first crossings. Thus if $x=\sum_u b_u$ and $D_0=\sum_{u\ne v} b_u b_v$, then
$\int D_0^{p/2}\ll e^{-c r}$ for sufficiently small $\epsilon$. Here one may use subadditivity below exponent one and the elementary power bound for a finite sum above it. Also $\|x\|_p$ is at most polynomial by §1.

For complex numbers $z_u$ with $|z_u|\le b_u$,

$$
 \left|\left|\sum_u z_u\right|^p-\sum_u |z_u|^p\right|
 \ll_p x^{p-2}D_0
$$

with zero understood at $x=0$. Keep an index with largest $b_u$, use the mean value inequality on adding the rest and observe $D_0\ge x(x-\max b_u)$. For $p\le2$ use $x^{p-2}D_0\le D_0^{p/2}$. For $p>2$ apply Hölder with $x^{p-2}$. Hence the integrated error is exponentially small. Restoring the discarded histories costs exponentially little, both for the full norm and the norm with first crossings kept in separate copies of $L^p$. For the latter the direct sum norm is bounded by the norm of the positive sum. Use the power difference inequality and §1.

For the original operator, the sum over the first crossings of their individual integrated $p$th powers is exactly $\|B_{2/p}^{r-1} f\|_p^p$, since their probabilities sum to one. This proves (2) by summation. For nonnegative inputs retaining the individual terms gives the lower. At $p=2$ use the norm formula for self-adjoint operators.

The proof also gives an **absolute** bound at $p=2$. For any unit inputs $f,g$, the integral of the sum of absolute pair products with different first crossings is $O(e^{-cr})$, by using $|f|+|g|$ in $D_0$. This allows an independent phase or deletion for every pair, even when the phases do not factor.

## 4. Stability and the integer issue

On $t_w\le Dr$ the weights of $A(ps)^{-r/p} B_s^r$ differ from the threshold weights by at most a factor $e^{C_D |s-2/p|r}$ in either direction. The function $A$ is analytic near two by the single-crossing time tail. For $t_w>Dr$, (6) and the exponential tail give an exponentially small contribution even with the extra factor $e^{C |s-2/p|(t_w+r)}$, uniformly on a sufficiently small neighborhood. Thus the previous proof applies with an arbitrarily small exponential loss in place of the polynomial factors, preserving the error after shrinking the neighborhood. The sum of the normalized individual weights to power $p$ times their cylinder measures is one. This proves the asserted stability.

For the long rule the estimate concerns the **same** returns as [W3143 (5)](https://research-crafter.com/p/collatz/docs/W3143), before any height filter. It applies on all of $\mathbb Z_3$ with Haar measure. Individual positive integers have Haar measure zero. Even the stronger [joint time and count estimates](ReturnClocks.md) do not by themselves bound a sum sampled at the selected integer sites. The [finite replay](check_return_powers.py) checks the underlying identities and the cutoff convention.

The gap is consequential. Reflecting $y$ to $-y$ conjugates the entire operator to the one for $3n-1$, with exactly the same Haar estimates. That sign has the genuine positive shortcut cycle $5,7,10,5$. A successful final step must use additional information about the actual positive sample.

## 5. Selecting histories after seeing the words

One can allow a separate terminal function $f_w$ for **each full history**, even in a family selected by a test of all its gaps. At $s=2/p$ write

$$
 \mathcal T_r(f_\bullet)=
 \sum_w 1_{C_w} M_w^{2/p} f_w\circ Y_w.
$$

For $l$ as in §1 and every $0<\rho<1-(p-1)/l$,

$$
 \boxed{\quad
 \|\mathcal T_r(f_\bullet)\|_p^p
 \ll_\rho \pi(\mathcal U)^\rho,\qquad
 \|f_w\|_p\le1,\quad f_w=0\ (w\notin\mathcal U).
 \quad}                                                            \tag{9}
$$

There is **no depth factor**. For instance at the long slope and $p=2$ one can take $\rho=.999976$, using $l=41900$. Moreover, for $q>p/\rho$,

$$
 \|\mathcal T_r(f_\bullet)\|_p
 \ll_{\rho,q}\left(\sum_w\pi(w)\|f_w\|_p^q\right)^{1/q}.              \tag{10}
$$

Thus $q=2.00005$ works in this example. If $\Delta\le0$ one can take any $q>p$. We have not used the endpoint $q=p$.

To prove this take $h$ strictly between $p-1$ and $l(1-\rho)$, and choose $\rho<\nu<1-h/l$. The estimates (5), (6), (8) and the distinct-first-crossing bound in §3 use only the individual unit norm bound, since an individual term integrates to at most $\pi(w)$ after taking its $p$th power. They therefore apply with this choice of functions. For any residual length $j$ and subfamily of conditional probability $b$, the $p$th power of the full positive norm is

$$
 \ll (1+j)^{2p} b^\nu .
$$

Indeed (6) with the individual inputs suffices up to time $Dj$. Beyond it, split the power $1-h/l$ of each clock probability into $\nu$ and its positive remainder. Bound the former by $b^\nu$ and sum the geometric time tail of the latter, increasing $D$ if needed. The same estimate bounds the sum of the individual first-crossing norms to power $p$, by positivity. Consequently the absolute error when separating at the first crossing is bounded by both $C(1+j)^{2p} b^\nu$ and $C e^{-cj}$. Taking their geometric interpolation with weight $\rho/\nu$ on the former gives $O(e^{-c'j} b^\rho)$.

Now separate successively, at each prefix of length $r-j$ applying this estimate with the corresponding remaining family. The cylinder formula weights the estimate by the probability of the prefix. Its weighted average of $b^\rho$ is at most $\pi(\mathcal U)^\rho$ by concavity. Sum in $j$ and include the completely separated contribution at most $\pi(\mathcal U)$. This proves (9), also for complex inputs. To see (10), normalize the right-hand norm to one. Use (9) on the families with terminal norm in $(2^i,2^{i+1}]$, which have probability at most $\min(1,2^{-qi})$. Sum over $i\in\mathbb Z$ by the triangle inequality. The family can be countable by monotone convergence on absolute values.

In particular, selection may depend on an integer feature of a word. The integrations in (9) and (10) are still over **Haar roots**. They do not evaluate the observable in [PositiveSample](PositiveSample.md) at its distinguished representative.
