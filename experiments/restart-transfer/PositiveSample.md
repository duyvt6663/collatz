# A finite positive sample that retains cycles as well as escape

**Proof for review.** [W3143 §5](https://research-crafter.com/p/collatz/docs/W3143) separates a bounded Haar square from a moving integer sample detecting escape. [W2716](https://research-crafter.com/p/collatz/docs/W2716) and [W2727](https://research-crafter.com/p/collatz/docs/W2727) keep all inverse loops, with harmonic weights and two choices of the affine correction. Here we use a **single** finite sample of independent bits, an exponentially varying coefficient of the real affine sum, and squared reciprocal weights. No floor, success labels, asymptotic density theorem, or mixing assumption is required.

The sample converges to zero exponentially in every moment strictly below one. At moment one its limit is the full squared reciprocal mass of all permanent failures. The largest individual weighted term recovers the least failure. This identifies a precise limitation of bounds short of the endpoint. It does not prove the endpoint vanishes.

## 1. The sample

Take a binary word $w=(b_0,\ldots,b_{n-1})$ with independent bits of probability $3/4$ of one. For the positions $0\le i_1<\cdots<i_k<n$ of its ones put

$$
 B=\sum_{j=1}^k 2^{i_j}3^{k-j},\quad
 M=3^k2^{-n},\quad e=B2^{-n},\quad
 \pi(w)=3^k4^{-n}.
$$

Let $a$ be the unique integer in $[1,3^k]$ satisfying $2^n a\equiv B\bmod 3^k$. This is the **least positive representative**, including $a=1$ for $k=0$. With $0<\epsilon\le1$ use the observable

$$
 Z_n(\epsilon)=\frac{3^k}{(a-(1-\epsilon)e)^2}.
 \tag{1}
$$

The parameter of primary interest is $\epsilon_n=(7/8)^n$. For $T$ with odd step $(3x+1)/2$, write $\mathcal F$ for all positive integers never reaching 1. Then

$$
 \boxed{
 \begin{aligned}
 \lim_{n\to\infty}\mathbb E Z_n(\epsilon_n)
   &= \sum_{x\in\mathcal F}\frac1{x^2},\\
 \lim_{n\to\infty}\max_w \pi(w) Z_n(\epsilon_n)(w)
   &= \frac1{(\min\mathcal F)^2}.
 \end{aligned}}                                                     \tag{2}
$$

Use zero on the right for an empty set. Both limits count both ways to fail. At $\epsilon=1$ only escaping orbits contribute, as made precise below.

### Exact integer interpretation

The affine map of the word is $y=Mx+e$. Legal final outputs form one residue class modulo $3^k$. Indeed the last bit either requires an even inverse $2y$ or an odd inverse $(2y-1)/3$. In the latter case the congruence supplies divisibility by three and on division gives the shorter congruence. In the even case just double the output in the congruence. Every legal step is positive and recovers the specified parity. In particular

$$
 x_w=\frac{2^na-B}{3^k}\in\{1,\ldots,2^n\}.
$$

The upper uses $B\ge0$ and $a\le 3^k$. Different words yield distinct $x_w$, since forward decisions recover the word. Thus the correspondence is bijective, including the word of all zeros. In particular $a>e$. For $x=x_w$ put

$$
 W_n(x)=\frac{Mx}{a}
 =\prod_{\substack{0\le j<n\\ T^j x\ {\rm odd}}}
       \frac{3T^j x}{3T^j x+1}.
$$

The product follows by telescoping the actual ratios. The exact identity is

$$
 \pi(w)Z_n(\epsilon)(w)=
 \frac{1}{(x+\epsilon B/3^k)^2}
 =\frac1{x^2}\left(1-\epsilon+\frac{\epsilon}{W_n(x)}\right)^{-2}.
 \tag{3}
$$

This also explains why a Haar estimate on its own cannot substitute for the integer sample. Each word is observed at one arithmetically distinguished root. If all larger positive representatives $a+j3^k$ are included as well, their total contribution is at most $\sum_{x>2^n} x^{-2}\le 2^{-n}$, by the same inverse identity with $x=x_w+j2^n$.

## 2. Why the coefficient matters

If $x\in\mathcal F$, every odd departure is at least three. Thus $W_n(x)\ge(9/10)^n$ and
$\epsilon_n/W_n(x)\le(35/36)^n$. If $x$ reaches 1, then eventually every two steps multiply $W_n(x)$ by $3/4$. Hence $\epsilon_n/W_n(x)$ grows by $49/48$ every two dates from then on. Formula (3) and domination by $1/x^2$ prove (2) by convergence in $\ell^1$ on the positive integers, putting zero at $x>2^n$. In fact every fixed $\epsilon_n=\beta^n$ with $\sqrt3/2<\beta<9/10$ works.

There is a purely integer test. Define
$U_n(x)=7^n T^n x$ and $V_n(x)=4^n3^{K_n(x)}$ for $K_n(x)$ the odd count through $n$ departures. Then $U_n/V_n=x\epsilon_n/W_n$. The Collatz conjecture is equivalent to

$$
 \forall B_0\in\mathbb N\quad \exists n\quad
 \forall x\in\{1,\ldots,B_0\},\qquad B_0 V_n(x)<U_n(x).
 \tag{4}
$$

Indeed a failure $x$ blocks this at $B_0=x$. Conversely after all of a fixed finite set have reached 1, both parities of the date eventually pass the test. [Lean](Relaunch/PositiveSample.lean) checks the contraction, eventual growth, simultaneous date and both implications of (4). It does not assert that such dates exist unconditionally.

For a finite comparison let $H_j=\sum_{T^j x>2} x^{-2}$ over positive $x$. We have for some absolute $c>0$,

$$
 (1+(35/36)^n)^{-2}(H_n-2^{-n})
 \le\mathbb E Z_n(\epsilon_n)
 \le H_{\lfloor n/16\rfloor}+O(e^{-cn}).
 \tag{5}
$$

Indeed $T^n x>2$ implies no earlier entry to $\{1,2\}$, giving the contraction bound. A path in that set at time $\lfloor n/16\rfloor$ has $W_n\le (3/4)^{\lfloor 15n/32\rfloor}$ and its factor in (3) is at most $(W_n/\epsilon_n)^2$. Use $(3/4)^{15/32}<7/8$.

## 3. The exact obstruction at moment one

For **any** choice of the coefficients $0<\epsilon\le1$, even one per word, and $1/2<p<1$,

$$
 \mathbb E Z_n(\epsilon)^p
 \le (3/4)^{n(1-p)}\sum_{x\ge1} x^{-2p}.
 \tag{6}
$$

Indeed write each summand as $\pi(w)^{1-p}(\pi(w)Z_n)^p$ and apply (3) and $\max\pi(w)=(3/4)^n$. The result extends to exponential decay for every $0<p<1$ by monotonicity of probability-space norms. Also, for any $A>0$,

$$
 \mathbb E\!\left[Z_n\,1_{\{Z_n\le A(4/3)^n\}}\right]
 \le \sum_{x\ge1}\min(A,x^{-2}) \le 2\sqrt A .
 \tag{7}
$$

For the last inequality integrate the decreasing function starting at zero. For example the part through $(4/3)^n/n^2$ already has expectation at most $2/n$. In contrast a single permanent failure supplies a term with $Z_n\ge (4/3)^n/(4x^2)$ at all sufficiently large $n$ for $\epsilon_n$.

Thus even the weak estimate $\sup_{R>0}R\,\Pr(Z_n(\epsilon_n)\ge R)=o(1)$ **along an unbounded sequence** would suffice. It is equivalent to Collatz by (2), since choosing $R$ to be the value of an individual atom captures at least that atom's weighted contribution. This upper, or uniform integrability, remains missing.

The width of the remaining range of exponents is precise. If $p_n\uparrow1$ and $n(1-p_n)\to\infty$, (6) still forces decay. If $0<p_n\le1$ and $n(1-p_n)$ is bounded, decay on any unbounded subsequence for $\epsilon_n$ would exclude all failures. For a fixed failing $x$ its term in that moment is bounded below by $4^{-n(1-p_n)}(4x^2)^{-p_n}$ for large $n$, using $\pi(w)\ge4^{-n}$. If all succeed, Jensen and (2) give decay.

## 4. What is seen without the real shift?

At $\epsilon=1$ the first limit is $\sum_{x\ge1}W_\infty(x)^2/x^2$. A periodic tail has $W_\infty=0$. For completeness, any escaping path has $W_\infty>0$ by the following elementary version of the record argument in [W3136 §§1,5](https://research-crafter.com/p/collatz/docs/W3136).

Use auxiliary slope $p_0=3/5$, $\delta=1-p_0\log_2 3>0$, $C=1/[2(1-2^{-\delta})]$. On the tail of the path all states exceed $2C$. A weak running minimum of $K_i-p_0 i$ has all suffix scores nonpositive, so over $i$ steps the output is at most $2^{-\delta i}$ times the initial value plus $C$, by summing the affine corrections on proper suffixes. Such minima are consequently finite in number from any given start on this tail. The last, including time zero as an option, begins a path with every nonempty prefix score positive. Call such a start a record here.

From a record, move one step and take the last weak minimum from there. This gives a later record. The full intervening word has positive score and all proper suffix scores nonpositive. Its additive correction is bounded by $C$, so its contribution to the product $W$ is at least $1-C/y$ at its endpoint $y$. These endpoints are distinct along an escaping path. In $[2^b,2^{b+1})$ there are at most $2^{H_2(p_0)b}$ records, by the first $b$ parity decisions, their bijection with input residues, and the binomial tail. Their reciprocals are summable. Therefore the block product is positive, as is $W_\infty$.

For every fixed $0<\epsilon\le1$ the same argument and (3) give the escaping contribution with weight $(1-\epsilon+\epsilon/W_\infty)^{-2}/x^2$. If $\epsilon\to0$ subexponentially in $n$, the limit is the unweighted reciprocal square sum over escaping starts. With the exponential choice in (2) one gains exactly the extra mass of the nontrivial periodic basins.

The [replay](check_positive_sample.py) checks the affine coding on both signs through 16 decisions, the two-step ratio and the persistence of six starts in known nontrivial cycles of $3x-1$. The sign matters in the real shift. For that map $e$ is replaced by $-e$, the terminal numerator has opposite sign in the congruence, and the inverse denominator in (3) becomes $x-\epsilon B/3^k$. Along those cycles $0<B/3^k<x$ for words containing an odd step, so their terms persist. The $3x+1$ contraction and success test in §2 are specific to the stated sign.
