# Counting from the other end of a path

**Written argument for review.** The [forward bound](Fourier.md) counts starts, including ones that have no predecessor. Here we restrict attention to the points with a long past. All sufficiently high returns of a single permanent path have this property. This produces a smaller set of candidates for the same [moving interval test](Bands.md).

Let $\varphi=(1+\sqrt5)/2$, $\tau=\log_3\varphi\approx0.438018$. For some fixed $1<c_-<3/2$ and $\epsilon_->0$, the number of positive $y\le X$ with at least $\lceil c_-\log_3 X\rceil$ legal predecessor steps is
$$
 \ll X^{\tau-\epsilon_-}. \tag{1}
$$
The saving is very small and ineffective. It applies to inputs with the stated past, without any restriction on the future.

In particular put $X=K^{8/5}$ and let $K$ grow. For any fixed start $u>1$ on a permanent orbit, each state $y>K$ has taken at least $\log_{3/2}(K/u)$ steps to reach. This exceeds $\lceil c_-\log_3 X\rceil$ eventually, since $3>(3/2)^{12/5}$. Thus (1) bounds the pool that must contain **all** those returns, even if we drop their forward survival and $9\bmod18$ requirements. The upper bound remains a growing power, and bounding the full count solely by (1) would be invalid.

## The backward digits

The two row images are disjoint. From $y\equiv1\bmod3$ undo A by $(2y+1)/3$ and from $y\equiv0\bmod9$ undo B by $8y/9$. Stop elsewhere. A backward word has ternary cost $E$ counting one per A and two per B. Its binary cost $D$ is one per A and three per B as before. Write $F_A(z)=(3z-1)/2$, $F_B(z)=9z/8$ as rational affine maps. A word $v$ in **backward order** requires
$$
 y\equiv F_{v_1}\circ\cdots\circ F_{v_l}(0)\pmod{3^E}.
$$
Denote the residue by $t_v$. The powers of two in the denominators are inverted modulo $3^E$. The slope of the composition is $3^E/2^D$.

Take independent rows with probabilities $p=\varphi^{-1}$ and $q=\varphi^{-2}$. Words hitting $E=d$ have weight $\varphi^{-d}$, giving the immediate $O(X^\tau)$ count at $d=\lceil\log_3 X\rceil$ and its one possible overshoot. To save a power we use the [forward Fourier proof](Fourier.md) with its parameters changed as follows. Write $T=3^m$ and let
$$
 P_d(h)=\sum_{E(v)=d}\varphi^{-d}\exp(2\pi i h t_v/3^d).
$$

## Mixed pairs

Group rows in pairs until the first boundary with $r_i=d-E_i\le m$. Again no scan reaches $d$ for large $m$. Now $F_A\circ F_B-F_B\circ F_A=1/16$, so exchanging the orientation of a mixed pair changes the residue by $3^{E_i}/2^{D_i+4}$ modulo $3^d$, up to sign. For $1\le h<T$ let $b_i(h)$ be the centred integer representing $h(2^{D_i+4})^{-1}\bmod3^{r_i}$ and put $\theta_i=b_i/3^{r_i}$. Use the final boundary as well. The orientation average and the conditional expectation calculation from the forward proof give
$$
 |P_d(h)|\le\mathbb E Q(h),\quad
 Q(h)=\prod_{i\text{ mixed}}|\cos(\pi\theta_i)|,\quad
 \mathbb E[e^{bN(h)}Q(h)]\le1
$$
for $b=-\log(1-2pq(1-\cos(\pi/146)))$. Here $N(h)$ counts the pair starts with $|\theta_i|\ge1/146$.

The integer increments are now
$$
 k_i=2^{D_{i+1}-D_i}\theta_{i+1}-3^{E_{i+1}-E_i}\theta_i.
$$
Indeed multiplying by $3^{r_{i+1}}$ gives $2^{D_{i+1}-D_i}b_{i+1}-b_i$, divisible by $3^{r_{i+1}}$. Again $|k_i|\le73$ and if both endpoints are inactive then $k_i=0$, since $64+81<146$.

## Why the frequencies are still determined

Fix $J$, take $R=32^J$ and suppose $Rm\le d\le 2Rm$. For each $1\le j\le J$ use the block $[u,v)$ from the first $r_u\le32^j m$ to the first $r_v\le32^{j-1}m$. Thus $r_u\ge32^jm-3$ and $r_v\le32^{j-1}m$. In this direction $2^{D_v-D_u}$ can be much smaller than $3^{r_u}$, so the forward size comparison cannot be copied.

Suppose two distinct frequencies give identical increments on this block. Subtract and telescope as in [PhaseRecord.telescope](Relaunch/Phases.lean). With $A=h-h'$ and $B=2^{D_v+4}(b_v(h)-b_v(h'))$ we get
$$
 b_u(h)-b_u(h')=2^{D_v-D_u}(b_v(h)-b_v(h')),\quad
 A\equiv B\bmod 3^{r_u}.
$$
In particular $0<|A|<3^m$, $B\ne0$, and $|B|\,|B|_2<3^{r_v}$. We have $D_v\ge r_u-r_v\ge31m-3$, so $|B/A|\to\infty$ on any sequence of failures as $m\to\infty$. The norm of $(A,B)$ is at most $\exp(O_J(m))$ because $D_v\le3d/2$.

Apply [Schlickewei's Subspace Theorem, Bilu Theorem 2.3](https://smf.emath.fr/sites/default/files/2025-03/AST317__sample.pdf#page=5) with coordinate forms at infinity and two, and $A-B,B$ at three. The product of the six absolute values is bounded by
$$
 |A|\, |B|\, |B|_2\,3^{-r_u}
      <3^{m+r_v-r_u}\le3^{-30m+3}.
$$
An infinite sequence of failures with $m$ unbounded would give a fixed rational line containing infinitely many such vectors. This contradicts $|B/A|\to\infty$. Hence **uniformly in the pair types**, for sufficiently large $m$ each block's increments determine the frequency. This step is ineffective.

## Counting and a check on the exact offset

For $m\ge1024J$, each block with fewer than $m/(1024j)$ active indices has at most $3m/(1024j)$ nonzero increments. The same binomial sum as in the forward argument bounds the number of these records by $2^{m/8}\le T^{1/8}$. Choose $J$ so that $b\sum_{j=1}^J1/j\ge1024\log 3$. Summing over the few exceptional frequencies on each scan and using the conditional expectation bound on the others gives $\sum_{1\le h<T}|P_d(h)|\ll T^{1/8}$.

Set $c_-=1+5/(4R)$, $d_0=\lceil c_-\log_3 X\rceil$, $m=\lfloor d_0/R\rfloor$. For large $X$ the two possible costs $d_0,d_0+1$ obey the required inequalities and $3^{d_0}\ge2TX$. The same nonnegative Fourier kernel as in the forward proof bounds the count by $O(\varphi^{d_0}T^{-7/8})$. As $\tau<3/5$, this proves (1) with $\epsilon_-=1/(8R)$.

The two bounds highlight a limitation of shifting the test. Let $\delta=\log_2\lambda$ be the forward exponent and $\rho=\tau/(1-\delta)\approx0.97655$. Take $H=\lceil X^\rho\rceil$. For each backward candidate $y$ in (1), count integer offsets $|h|\le H$ such that $y+h>0$ completes $\lceil c_0\log_2(2H+1)\rceil$ forward steps. The uniform progression bound in [Fourier](Fourier.md) applies to this entire interval of offsets. Thus the total number of pairs $(y,h)$ is
$$
 \ll X^{\tau-\epsilon_-}H^{\delta-\epsilon}
   \ll H X^{-\epsilon_- -\rho\epsilon}.
$$
Since $0<\rho<1$, a proportion tending to one of these offsets admit **no** pair at all. For instance $\delta<0.552$ and $\tau<0.439$ follow by substituting $1.4656$ and $1.6181$ in the defining polynomials and checking their powers. This conclusion still permits the required offset $h=0$ to be exceptional. The fixed point $y=1$ always passes at zero when all positive inputs are permitted. Restricting to $(K,K^{8/5}]$ and the return class removes it, and the same upper bound holds there.

[Exact checks](check_reverse.py) compare all backward residues at costs through 10, verify 277 exchanges and 1,620 phase records, and exhibit a collision on a short block. Those tests do not check the asymptotic Subspace Theorem or the Fourier estimates.
