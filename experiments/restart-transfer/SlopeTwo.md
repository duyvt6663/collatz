# The second term at inverse slope two is uniform over roots

**Conditional proof for independent review.** [N2989](https://research-crafter.com/p/collatz/map?step=N2989) gives $Z_{2-d}=dA+O_\epsilon(d^{3/2-\epsilon})$ uniformly and the exact second term in Haar mean. Its question about the exponent $3/2$ in uniform norm has an affirmative answer on the additional input [N6132 / W3188 (1)](https://research-crafter.com/p/collatz/docs/W3188).

For $d\downarrow0$ through arbitrary positive reals, there is a fixed $\eta>0$ with

$$
 \boxed{\qquad
 Z_{2-d}(v)=A(v)\left(d-\kappa d^{3/2}\right)
                   +O(d^{3/2+\eta}),\quad
 \kappa=\frac1{2\sqrt\pi}\int_0^\infty\{s\}s^{-3/2}\,ds .
 \qquad}                                                         \tag{1}
$$

The error is uniform for **all** $v\in\mathbb Z_3$. Here $\{s\}=s-\lfloor s\rfloor$. The positive function on units $A$ is the same as $h$ in W3188 (2) and has Haar integral one. On nonunits all terms vanish. Thus the leading correction changes the normalization by the same relative amount at every unit. In particular $Z_{2-d}/\int Z_{2-d}=A+O(d^{1/2+\eta})$ uniformly.

The key is to retain a few **extra** gaps after a tested date, as in N2989, but center their contribution at the first *critical* failure. W3188 lets us average these gaps, including at the later failure of the moving boundary. An absolute bound by their length would lose the endpoint.

## 1. Inputs and normalization

Read positive inverse gaps $g_i$ from $v_0=v$ by $v_i=(2^{g_i}v_{i-1}-1)/3$ on admissible words. Let $T_i=\sum_{a\le i}g_a$, $X_i=T_i-2i$, $H_i^d=X_i+di$ and

$$
 U_j^d=\{H_i^d\ge0,\ 1\le i\le j\},\qquad
 \tau_d=\inf\{i\ge1:H_i^d<0\}.
$$

Use the fixed reference slope $b=5/3$. At depth $m$ let $\mu_m$ have weight $3^m 2^{-T_m}$ on each word for which $T_i\ge bi$ through $m$. Write $M$ for the limiting finite measure on prefixes of [N2673](https://research-crafter.com/p/collatz/map?step=N2673). Both depend on $v$. We leave them **unnormalized**, multiplying the measures in N2989 by $Z_b(v)$. The independent comparison gaps have probabilities $G(g)=2^{-g}$, with mean and variance two.

We use the following parts of N2989 §§1–3 and their inputs.

* $Z_{2-d}(v)=M(\tau_d=\infty)$ and the error on stopping at $N$ is $O(\sum_{j>N}(1+j)e^{-c d^2 j})$.
* $M(U_j^0)\ll j^{-1/2}$. Along dyadic $j$, $\int_{U_j^0}X_j\,dM=A(v)+O_\epsilon(j^{-1/2+\epsilon})$. Adding one to $X_j$ leaves the limit unchanged. With this reference measure W3188 (2) identifies the same limit.
* In a polynomial range of large dates $j$, take a buffer of $D$ gaps, growing as a fixed small power of the scale. At level $j+D$ the law of the first $j$ gaps agrees with $M$ up to errors smaller than every inverse power, also with fixed polynomial clock weights. Keeping the first $j$ gaps, one can pass from the clock at level $j+D$ to that at $j+D+1$ by convolution with $G$ to the same accuracy. The extra $D$ gaps total at most $10D$ except for negligible mass and moments. These are precisely the short suffix comparisons in N2989 §1. Its proof applies when $D$ is rounded or changed by a bounded factor, since only a lower power margin in the unused suffix and a polynomial range of dates are needed.

Use $n=1/d$. The word “negligible” below means $O_L(n^{-L})$ at every fixed $L$. Choose $c>0$ no larger than the power error in W3188 (1) at $\xi=1/3$, and no larger than $1/4$. Fix

$$
 0<\gamma<\min(c/10,1/100),\qquad \eta=\gamma/4,
 \qquad K=\lfloor n^{1-\gamma}\rfloor,\quad J=\lceil n^{1+\gamma}\rceil,
 \quad D=\lceil n^{\gamma/8}\rceil,\quad L=\lceil n^{1/8}\rceil .
 \tag{2}
$$

Take $N$ dyadic in $[n^{5/2},2n^{5/2})$. In particular $N\le K^3$ for large $n$.

## 2. The extra gaps at critical failure

The independent critical failure probabilities are
$p_i=2^{1-2i}\binom{2i-2}{i-1}/i$ by the ballot count of N2989 §4. On $\tau_0=i$, $X_i=-1$. For $0\le l\le L+D$ and $i\ge K$, the mass at depth $i+l$ with $\tau_0=i$ and a prescribed following word $w$ of $l$ gaps is

$$
 \left(A(v)p_i+O(i^{-3/2-c})\right)\Pr_G(w).
 \tag{3}
$$

Indeed the reference restriction is automatic through $i$ for large $i$, and even the shortest $l$ extra gaps retain it since $2i-1+l\ge 5(i+l)/3$. The word $w$ requires just one residue of $v_i$ modulo $3^l$. W3188 (1) gives its mass at the crossing with a factor $3^{-l}$. The continuation multiplies it by $3^l\Pr_G(w)$. Use $p_i=(2\sqrt\pi)^{-1}i^{-3/2}(1+O(i^{-1}))$. The error in (3) may depend on $w$ but the displayed absolute bound is uniform. For $M$ on up to $L$ extra gaps, extend by $D$ more, sum them and use the buffered comparison. This costs an additional negligible error in total variation for $K\le i\le N$.

## 3. Center before expanding

Set

$$
 B_j=\int_{U_j^0}(1+X_{j+D})\,d\mu_{j+D}.
$$

Hold $U_j^0$ fixed and compare the next date. Convolution adds a centered independent increment. The removed event $\tau_0=j+1$ has $1+X_{j+1}=0$, so (3) and the zero mean of the next $D$ centered gaps give

$$
 |B_{j+1}-B_j|\ll D(j+1)^{-3/2-c}+\text{negligible}.
$$

At $N$ the buffered and unbuffered expectations differ by $O(D/\sqrt N)$ plus negligible error. Apply the dyadic estimate in §1 there, for instance with $\epsilon=1/10$. Hence

$$
 B_K=A(v)+O(D K^{-1/2-c}+D/\sqrt N+N^{-2/5})
     =A(v)+O(n^{-1/2-\eta}).                                       \tag{4}
$$

Let $\lambda>0$ solve $\mathbb E_G e^{-\lambda(g-2+d)}=1$. Thus $\lambda=d+O(d^2)$ by the variance and Taylor expansion. Define

$$
 C_j=\int_{U_j^d}\big(1-e^{-\lambda(1+H_{j+D}^d)}\big)\,d\mu_{j+D}.
$$

At $K$ the two survival events agree because $dK<1$. On this event $1+H_{K+D}^d\ge-D$. Its squared integral is $O(\sqrt K\log^2 K)$ by critical survival and the clock tail beyond $\sqrt K\log K$ in N2989 §1. Taylor expansion thus gives

$$
 \begin{aligned}
 C_K
 &=\lambda B_K+O(d^2(K+D)K^{-1/2}+d^2\sqrt K\log^2 K)+\text{negligible}\\
 &=dA(v)+O(d^{3/2+\eta}).
 \end{aligned}                                                    \tag{5}
$$

At $N$, $C_N=Z_{2-d}(v)+\text{negligible}$. Indeed the exponential is bounded by $e^{\lambda D}$ on $U_N^d$ and negligible for $H_{N+D}^d>dN/2$. The mass below that bound is negligible by the empty-prefix clock comparison of N2989 §3 and the geometric lower tail. Also $d^2N\gg\sqrt n$ in the truncation estimate of §1.

When holding $U_j^d$ fixed the exponential is preserved under the extra independent gap. It is bounded by $e^{\lambda(D+1)}$ on both compared supports, so telescoping gives

$$
 C_K-C_N=\sum_{K<j\le N}
 \int_{\tau_d=j}\big(1-e^{-\lambda(1+H_{j+D}^d)}\big)\,d\mu_{j+D}
 +\text{negligible}.                                             \tag{6}
$$

We now evaluate this sum, retaining its sign.

## 4. The first failure of the moving boundary

On $\tau_d=j$, the last step can decrease the height by at most one. Since $X_j$ is integral,

$$
 X_j=-1-\lfloor dj\rfloor,\qquad 1+H_j^d=\{dj\}.                   \tag{7}
$$

In (6) every path has $i=\tau_0$ with $K<i\le j$. For $i\le K$ critical failure would already be failure at drift $d$.

First discard $i>J$ or $j>i+L$. The total error in (6) is

$$
 \ll dD\left(J^{-1/2}+K^{-1/2}n^\gamma/\sqrt L
                       +K^{-1/2-c}\right)+\text{negligible}
 \ll d^{3/2+\eta}.                                               \tag{8}
$$

Here each integrand is $O(dD)$ when the buffer total is at most $10D$, by (7), and otherwise bounded in absolute value by a constant. With this bound we may compare the **events through $j$** to the one measure $M$ and use disjointness. The first exceptional event costs $M(U_J^0)$. For the second use (3) under $M$ at each $K<i\le J$. In the comparison walk after $i$ set $m=\lfloor d(i+L)\rfloor$. The first time its fresh centered sum reaches $-m$ by $L$ forces failure by then, because $X_i=-1$. For $m=0$ use time zero. For $m\ge1$ the independent time to $-m$ exceeds $L$ with probability $O(m/\sqrt L)$. Indeed it is a sum of $m$ independent copies with law $p_i$ by the downward jump bound. An individual copy exceeds $L$ with probability $O(L^{-1/2})$ and its truncation has expectation $O(\sqrt L)$. Use a union bound and Markov's inequality. Here $m\ll n^\gamma$. Summing proves (8).

Now fix $K<i\le J$. In the independent experiment beginning at $X_i=-1$ let $j_i$ be the first drift failure at or after $i$. Up to date $i-1$ a critical survivor automatically survived the drift test. Apply (3) at depth $i+(j-i)+D$ separately for each $i\le j\le i+L$. On $j_i=j$, the $D$ extra gaps are independent and their exponential factor has expectation exactly one. Thus the contribution for this $i$ is

$$
 A(v)p_i\,\mathbb E_G
 \left[1_{\{j_i\le i+L\}}\left(1-e^{-\lambda\{d j_i\}}\right)\right]
     +O(dD\,i^{-3/2-c}).                                         \tag{9}
$$

This use of (3) does **not** cost a factor $L$. The absolute expectation of the buffered test on the event $j_i=j$ is $O(dD)\Pr_G(j_i=j)$ by (7) and the first moment of the buffer. The probabilities sum to at most one. No replacement of an unbuffered terminal distribution by $M$ was made for this test.

Expand (9) to first order in $d$. Drop the delay cutoff when replacing the result by $d\{di\}$, with the exceptional probability already bounded as in (8). If $j_i\le i+L$ the change in fractional part is at most $dL$ unless $(i,i+L]$ contains some $a/d$, $a$ a positive integer. The combined $p_i$ weight of those exceptional $i$ is

$$
 \ll\sum_{a\ge1}(L+1)(an)^{-3/2}\ll L n^{-3/2}.
$$

The half-open convention includes exact integer hits at the right end. At the left end the fractional part has already restarted. These costs and the Taylor error are $O(d^{3/2+\eta})$ after the factor $d$ on the fractional parts. Extend the sum to all $i\ge1$, losing $O(d^2\sqrt K+dJ^{-1/2})$. This proves

$$
 C_K-C_N=d A(v)\sum_{i\ge1}p_i\{di\}+O(d^{3/2+\eta}).              \tag{10}
$$

Replacing $p_i$ by $i^{-3/2}/(2\sqrt\pi)$ costs $O(d)$ inside the sum, since the error is $O(i^{-5/2})$ and $\{di\}\le\min(di,1)$. The remaining sum is $\kappa\sqrt d+O(d)$. This is a Riemann sum of mesh $d$ for $\{s\}s^{-3/2}$ times $\sqrt d/(2\sqrt\pi)$. Near zero the function is $s^{-1/2}$, with mesh error $O(\sqrt d)$ by monotonicity. On $[1,\infty)$ the total variation is finite, including its jumps. Combining (5) and (10) proves (1). No step requires $1/d$ to be integral.

## 5. Checks and scope

All finite crossing assertions used from W3188 extend from positive integer representatives to ternary roots by continuity. At fixed crossing time the word sum is finite and locally constant, and $h$ is continuous. The constants used in the proof are uniform in the representative.

[Lean](Relaunch/MovingBoundary.lean) checks the integer crossing, the strict convention at equality, the delay comparison and the fractional-part alternative on rational grids. The [arithmetic replay](check_moving_boundary.py) checks the stopped exponential identities on exact gap probabilities, including the correction in (9), and compares prefixes and residue restrictions before and after the critical crossing. These checks do not certify the analytic inputs. The secondary coefficient is a local asymptotic for the surviving inverse mass. It supplies no upper on the full signed disagreement or on the positive samples of [N6139](PositiveSample.md).
