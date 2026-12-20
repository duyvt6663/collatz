# Counting all tied maximizing starts still gives a finite critical escape moment

**Written argument for independent review.** [N2795](https://research-crafter.com/p/collatz/map?step=N2795) counts each retained destination once, even if several starts attain its maximum. Here a superlinear weight on the size of each tied family is allowed at the same critical height exponent. In the limit an analogous estimate includes all nearly minimizing starts in a component, with arbitrary joining dates. The proof takes as an input the finite image bound in the project draft [N139](https://research-crafter.com/p/collatz/map?step=N139). It leaves the vanishing of the limiting mass open.

## 1. Statement

Use the positive shortcut $T$, halving even inputs and sending odd inputs to $(3x+1)/2$. Write $K_i(x)$ for the number of odd inputs before time $i$, $P_i(x)=3^{K_i(x)}/2^i$, $f_i(y)=\max_{T^i x=y}P_i(x)$, and $h_i(y)=y/f_i(y)$. Retain $y$ at date $n\ge1$ when $f_n(y)>f_j(y)$ for every other date $0\le j\le2n$. Define

$$
 A_n(y)=\#\{x:T^n x=y,\ P_n(x)=f_n(y)\}.
$$

All logs are binary, $q=\log_3 2$, $\beta=H_2(q)=0.9499555\ldots$, and for $t\ge1$ put

$$
 L(t)=1+\log t,\qquad B(t)=t^\beta/L(t)^{3/2},
 \qquad \Psi(t)=t^{1/\beta}L(t)^{3/(2\beta)} .
$$

Two positive starts are in the same component if their paths meet at possibly different times. An escaping component has unbounded paths, so each path is injective. On that component put

$$
 H(x)=\lim_{i\to\infty}\frac{T^i x}{P_i(x)},\qquad
 m_C=\min_{x\in C} H(x),\quad s_C=\min C,\quad
 A_C=\#\{x\in C:H(x)=m_C\}.
$$

For every fixed real $\theta<\beta-1/2$, summing over retained destinations only,

$$
\boxed{
 \lim_{n\to\infty}\sum_{h_n(y)\le2^n}
 \frac{\Psi(A_n(y))L(h_n(y))^\theta}{h_n(y)^\beta}
 =
 \sum_{C\ {\rm escaping}}\frac{\Psi(A_C)L(m_C)^\theta}{m_C^\beta}
 <\infty .} \tag{1}
$$

The upper bound $2^n$ may be replaced by any cutoff tending to infinity and bounded above by $2^n$.

The limit-side estimate admits a larger family and a stronger logarithm. Write

$$
 W_C=m_C-s_C,\qquad
 D_C=\#\{x\in C:H(x)\le m_C+W_C\}.
$$

For $X\ge2$ we have

$$
 \boxed{\sum_{X\le m_C<2X}\big(W_C+\Psi(D_C)\big)\ll B(X).} \tag{2}
$$

In particular the series on the right of (1) converges with $D_C$ in place of $A_C$ for every $\theta<1/2$. Also

$$
 A_C\le D_C\ll m_C^{\beta^2}/L(m_C)^{3(1+\beta)/2}.
$$

The theorem gives no uniform constant bound on $A_C$, no assertion that a tie is necessary, and no exclusion of a single surviving component.

## 2. Two counting inputs

An interval of real length $D\ge1$ contains $O(B(D))$ positive starts with $P_i(x)\ge1/2$ for all $1\le i\le\lceil\log D\rceil$. The same estimate holds with a fixed multiplicative enlargement of the length and the corresponding change in the required horizon.

Here are details of this translated version of the prefix count in [N169](https://research-crafter.com/p/collatz/map?step=N169). A parity word of length $k$ fixes one residue modulo $2^k$ by lifting one binary digit at a time. The two lifts produce states after the common prefix differing by a power of 3, hence by an odd number. Thus each word occurs at most twice in an interval of length $2^k$. Under independent Bernoulli$(q)$ letters let $S_i=K_i-qi$. The barrier is $S_i\ge-q$. For an admissible terminal value $u\ge-q$, the probability of staying above this barrier and ending at $u$ is $O((1+|u|)/(1+k)^{3/2})$.

Indeed a centered bounded-increment walk of positive variance stays above $-a$ for $r$ steps with probability $O((1+a)/\sqrt r)$. Stop at exit from $[-a,\sqrt r]$ or time $r$. The stopped value has mean zero and second moment at most $(a+c)(\sqrt r+c)$ for jump bound $c$, by multiplying its distances from those enlarged endpoints. That moment equals the variance per step times the expected stopped time. Bound the chance of lasting $r$ steps with this estimate, and the chance of upper exit by the mean and the lower bound $-a-c$. Apply the survival estimate to the first third of the letters and to the negated reversed last third from $u$. The middle third must hit one specified value, of probability $O(k^{-1/2})$ by the binomial atom bound. Each word ending at $u$ has probability $2^{-\beta k+\lambda u}$ where $\lambda=\log(q/(1-q))>0$. Dividing and summing over $u$ spaced one apart proves the count. Bounded lengths cost only a constant.

We use N139's finite image theorem in the following form. For each dyadic $Z\ge1$ there is an integer $d_Z\ll L(Z)\log(2+L(Z))$ such that

$$
  \#T^{d_Z}([1,2Z]\cap\mathbb N)\ll B(Z). \tag{3}
$$

For instance take $k=\max(2,\log(2Z))$ and $d_Z=k(2+\lceil\log_{9/8}k\rceil)$. The only other estimates here are elementary. On a finite path with distinct states the number of visits to $[Z,2Z)$ is at most the count in (3) plus $d_Z$, since all dates with at least $d_Z$ steps left have distinct images after those steps. The same holds for an infinite injective path. Summing those counts divided by $Z$ over dyadic bands shows that the reciprocal sum on any such path is bounded by an absolute constant.

Put $x_i=T^ix$ and $H_i(x)=x_i/P_i(x)$. The two identities

$$
 H_i(x)=x\prod_{j<i,\ x_j\ {\rm odd}}\left(1+\frac1{3x_j}\right),
 \qquad H_{j+1}(x)-H_j(x)=\frac{H_j(x)}{3x_j}=\frac1{3P_j(x)}
 \quad(x_j\ {\rm odd})
 \tag{4}
$$

hold by direct substitution, and an even input adds zero. Hence $x\le H_i(x)\ll x$ on every distinct prefix. In particular $H$ is finite on escapes, and its minimum is attained since $H(x)\ge x$.

## 3. The component bound

The forward rays from $s_C$ over different components are disjoint and have all iterates jointly injective. Since $s_C\le m_C\le H(s_C)\ll s_C$, all states on those rays in the sum (2) are $\gg X$. By (3) the number of their states in each $[Z,2Z)$ is $O(B(Z))$ jointly. Thus (4) gives

$$
 \sum_{X\le m_C<2X} W_C
 \le\sum_{X\le m_C<2X}(H(s_C)-s_C)
 \ll X\sum_{Z\gg X\ {\rm dyadic}} B(Z)/Z
 \ll B(X).
$$

The number of components in the sum is itself $O(B(X))$ by applying (3) to the minima $s_C\le2X$.

Every start counted by $D_C$ lies in $[s_C,s_C+2W_C]$. Also $P_i(x)H(x)=H(T^ix)\ge m_C$, so $P_i(x)\ge1/2$ at **every** date. The prefix bound gives $D_C\ll B(1+W_C)$. For $a,z\ge1$, $a\ll B(z)$ implies $\Psi(a)\ll z$ by raising to $1/\beta$ and using $L(a)\ll L(z)$. This proves (2). The individual bound follows by applying the prefix bound with an interval of length $O(1+B(X))$ and noting $L(1+B(X))\asymp L(X)$.

## 4. Finite rows and the terminal error

Fix a shell $X\le h_n(y)<2X$ with $2\le X\le2^n$. Choose $x_y$ to be the smallest tied maximizing start. Write $W_y=h_n(y)-x_y$. Every maximizing start has $P_i>1$ for all $1\le i\le n$, since deleting a losing prefix improves the score at a different date and no positive duration can have multiplier exactly one. In particular $1/3\le W_y\le n/3$ by (4), and also $W_y<2X$.

The selected paths for distinct retained targets are disjoint **even across unequal dates**, and each has no repeat. If two positions agree at the same date on different paths their final targets agree. If the dates differ, their prefix multipliers are unequal by prime factorization. Substitute the larger prefix for the smaller one, keeping the suffix. The resulting path defeats a retained target at a different duration between zero and $2n$. This argument includes a repeat on one path. It does not require jointly disjoint paths for several tied starts of a single target.

By (4), $x_y\gg X$ and all states on its path are $\gg X$. In each dyadic band $[Z,2Z)$, all states with at least $d_Z$ steps remaining have distinct $d_Z$-step images, jointly over the selected paths. Their total contribution to $\sum_y W_y$ is $O(X B(Z)/Z)$. For each individual path the remaining states in the band contribute at most $O(X d_Z/Z)$. Summing separately gives a constant $C_0$ such that, with $J_X=C_0 L(X)\log(2+L(X))\ge1$,

$$
 \sum_y(W_y-J_X)_+\ll B(X). \tag{5}
$$

The tied starts at $y$ lie in an interval of length $W_y\le n/3$. There are enough prefix steps to apply the translated bound, so $A_n(y)\ll B(1+W_y)$. For $W_y>2J_X$ this gives $\Psi(A_n(y))\ll W_y-J_X$. For the rest, use $A_n(y)\ll B(1+J_X)$ and monotonicity of $\Psi(a)/a$ for $a\ge1$ to obtain

$$
 \frac{\Psi(A_n(y))}{A_n(y)}
 \ll J_X^{1-\beta}L(J_X)^{3/2}.
$$

Every tied start in the shell lies below $2X$, distinct targets use different starts, and all the starts survive through $\lceil\log X\rceil\le n$. Thus $\sum_y A_n(y)\ll B(X)$ by the prefix count on two intervals. Together with (5),

$$
 \sum_y \Psi(A_n(y))\ll B(X) J_X^{1-\beta} L(J_X)^{3/2}. \tag{6}
$$

If the diagonal includes exactly $h_n=2^n$, apply this shell estimate at $X=2^n$ as well. Small heights cost a constant. Multiplying (6) by $O_\theta(X^{-\beta}L(X)^\theta)$ and summing over dyadic $X$ gives a uniformly vanishing upper tail in (1), since $\theta-3/2+1-\beta<-1$. The extra logarithmic factors are powers of $\log(2+L(X))$.

## 5. Stabilization at a bounded cutoff

For fixed $Y$, only starts through $Y$ can contribute with $h_n\le Y$. On bounded trajectories the product in (4) diverges since a periodic part contains an odd input. A nonminimizer on an escaping component eventually loses to a minimizer at a fixed meeting with a smaller corrected height. Extending from that meeting to date $n$ gives a rival at duration $n$ plus a fixed offset, eventually in $[0,2n]$. If the offset is zero it beats the original start at the same duration.

All corrected minimizers of one component merge at equal dates with equal odd counts, since at a common state their prefix multipliers must coincide. Each minimizer wins at every prefix, with no competitor of a different duration achieving equality. Their finite corrected heights increase weakly to $m_C$. There are only finitely many such starts below a fixed cutoff. Thus eventually each component with $m_C\le Y$ contributes one target with exactly $A_C$ ties, including at equality with the cutoff. These finite terms converge to those on the right of (1). Combining with (6) proves the result.

This addresses multiplicity in the escape test. A single nonempty escaping component, even with one unique minimizing start, would make (1) strictly positive.

## Finite checks

The companion file `check_ties.py` uses exact rational arithmetic and integer powers. It compares 11,250 small inverse cells to the pruned forward computation, checks the disjointness and correction identities on 39,846 retained target-date pairs through height 32,768 and date 100, and rechecks two ties from [N163](https://research-crafter.com/p/collatz/map?step=N163). The small height scan encountered only unique winners. The two larger targets in N163 both have exactly two winning starts at date 34 when compared with all dates through 68. In this last test one can discard a backward branch once its multiplier, even extended by odd steps through date 68, falls below $3^{22}/2^{34}$. This checks the finite comparison only. N163 covers unrestricted durations separately. The examples show why one cannot assume uniqueness in finite rows.
