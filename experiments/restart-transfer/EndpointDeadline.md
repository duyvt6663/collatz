# Even an early genuine success can have a partner still high far past the descent time

**Conditional written proof for review under [N4953](TileChoice.md).** This is an obstruction to a proposed upper bound by finite deadlines. Use N4953 with its hypotheses, the smooth comparison of [N4955](SmoothTripling.md) including the stated Baker–Wüstholz input, and the joint seed comparison [N3169](https://research-crafter.com/p/collatz/map?step=N3169). We use the clock and progression arguments of [N4848](LongSeparation.md). No failure is assumed in the conclusion.

Write $\alpha=\log_2 3$, $\rho=1-\alpha/2$, $T$ for the shortcut and $\tau$ for first time at one, allowing infinity. Use a whole level of N4953 with sufficiently small fixed $\beta,\nu>0$ and a **common** ternary class $b_j$:
$$
 h=2\lfloor\beta j/2\rfloor,\qquad p=\lfloor\nu\sqrt j\rfloor,\qquad
 2^j\le u=1+2^h a<2^{j+1},\qquad u\equiv b_j\pmod{3^h},
 \quad 2^p\mid 1+3^{h/2}a.
$$
Let $X=(1+3^{h/2}a)/2^p$, $G=p+1$, $Y=3^G X-1$ and
$$
                       n=j-\rho h-p .
$$
The variable $X$ runs through one progression of stride $3^{3h/2}$ in $[2^n,2^{n+1})$ up to a translation bounded by two, and $G/\sqrt n$ tends to a positive constant. Probabilities below are fractions **among these representatives**, uniformly in the choice of $b_j$.

## Statement

For every fixed $C>0$, for all sufficiently large levels,
$$
 \Pr\left(\tau(X)\le n/\rho-C\sqrt n,\quad
       \min_{0\le t\le n/\rho+C\sqrt n}T^tY>2^{\sqrt n}\right)
                           \gg_C 1.                                  \tag{1}
$$
Moreover for each fixed $0<\xi\le1$ one can replace $C$ by $c_\xi\sqrt{\log\log n}$ for sufficiently small $c_\xi>0$, with lower bound $\gg_\xi(\log n)^{-\xi}$. Natural logs are used unless indicated otherwise. The constants are ineffective here.

The first input really reaches one. Its partner is only known to stay high for the indicated time. Thus replacing permanent failure by survival to these deadlines cannot prove the summable upper sought in N4953, even with an early-success requirement. This says nothing about whether a partner stays high forever.

## 1. A positive proportion of successes

Let $f(v)=\mathbf1_{\tau(v)<\infty}$, invariant under $T$ everywhere. On the octave with log scale $j$ let $d_j$ be its mean for unrestricted inputs weighted proportionally to $\phi(\log_2 v-j)/v$ for one fixed nonnegative smooth kernel of compact support and integral one. By [SmoothTripling](SmoothTripling.md) at power five applied at centers $j$ and $j+1$ on the same scale,
$$
               |d_{j+1}-d_j|\ll j^{-5},\qquad d_j=d+O(j^{-4}).
$$
The common law applies to this label because it is determined by the first entry value, with zero success assigned to no entry. Consequently on any sufficiently large real octave $[2^N,2^{N+1})$ and **any** progression modulo $3^a$, $a\le\kappa_0 N$ sufficiently small, the smooth mean with any other fixed such kernel is $d+O(N^{-4})$. Take $j=\lfloor N\rfloor$ and use the estimate on that scale. For a kernel supported inside $(0,1)$ the normalized weights are at most a constant times uniform octave weights. For a kernel bounded below on $[0,1]$ they dominate those weights up to a constant. Thus when $d>0$ the uniform success proportion in every such progression is at least a fixed $d_*>0$, and if $d=0$ it is $O(N^{-4})$.

In fact $d>0$. Otherwise a failure exists, and on the original N4953 levels with $\beta$ small enough the preceding upper bound on $X$ makes $\sum P_j/j$ finite, contradicting N4953 (2). Bounded endpoint translations change these proportions exponentially little. Likewise if any failure exists then $d<1$, using the failure indicator on the $Y$ progression, of stride $3^{3h/2+G}$ on scale $n+\alpha G$ up to translation $O(3^G)$. These deductions use the fixed sufficiently small depths permitted by the estimates. For (1) only the positivity of $d$ is needed.

## 2. Successful trajectories finish within a tight upper time window

For every $\epsilon>0$ there are constants $D,\kappa>0$ such that, for a uniform draw $w$ on any one progression modulo $3^a$ in $[2^N,2^{N+1})$, $0\le a\le\kappa N$,
$$
                \Pr(N/\rho+D\sqrt N<\tau(w)<\infty)\le\epsilon        \tag{2}
$$
for large $N$. We detail the terminal step because staying above a floor does not imply eventual success.

Use the iteration in [LongSeparation §2](LongSeparation.md#a-marginal-bound-started-in-one-progression), continuing until the current log scale is below a large **fixed** $N_0$. At scale $N_i\ge N_0$, the joint comparison there couples the sampled odd state and its date after at most $N_i/2$ steps to those of an unrestricted draw, except with probability $O(N_i^{-3})$. It couples the actual values as well as the counts. On a match, the trajectories coincide from that common date. Thus an upper bound for the time to one of the unrestricted draw transfers to the given draw with a maximum taken against $\lceil N_i/2\rceil+1$ if the unrestricted draw had already hit one. This uses the two-cycle after success.

For the unrestricted draw expose $r_i=\lfloor\eta N_i\rfloor$ steps with odd count $k_i$. The next scale is $N_{i+1}=N_i-r_i+\alpha k_i$ and the new progression has modulus $3^{k_i}$, dropping the small interval translation at exponentially small cost. As there, choose $\eta$ sufficiently small so the seed depth is allowed at each stage. Except for a tail $O(\exp(-c N_i))$,
$$
 (1-2\eta)N_i\le N_{i+1}\le(1-\rho\eta/4)N_i .
$$
The unrestricted prefix probabilities are bounded by twice the fair probabilities, so except at total cost $O(D_0^{-2})$ one has $|k_i-r_i/2|\le D_0(i+1)\sqrt{N_i}$ at each stage. Use the unrestricted marginal in this estimate, without conditioning it on earlier coupling success. More formally generate a stage with the stated coupling conditional on the entering scale and progression, then generate the next stage from the unrestricted image conditional on its prefix. Continue the second marginal even on a coupling failure. For estimates on good prefixes drop any requirements of coupling success before bounding the probability of a later error. The geometric decrease bounds the accumulated $O(N_i^{-3})$ and exponential errors by $O(N_0^{-3})$.

On this construction every date budget through stage $i$ is controlled by
$$
  \sum_{b<i} r_b+N_i/\rho
     =N/\rho+(\alpha/\rho)\sum_{b<i}(k_b-r_b/2)
     \le N/\rho+O_\eta(D_0\sqrt N).
$$
In particular this covers all the maxima against $\lceil N_i/2\rceil+1$. At the terminal scale the successful integers below $2^{N_0+1}$ have a finite maximum hitting time, since the set is finite. This gives one extra constant, without asserting that every element of this set succeeds. Taking $N_0,D_0$ large proves (2).

## 3. Force opposite count deviations before using the two marginal bounds

Choose $\epsilon<d_*/8$ and use (2) above and the count bound [LongSeparation (2)](LongSeparation.md#a-marginal-bound-started-in-one-progression) with this error. Fix $s=\lfloor\sigma n\rfloor$ with $\sigma$ sufficiently small, and $\beta$ small enough for both seed allowances. Expose $s$ bits of $X$. Up to exponentially small relative error these are uniform, by the progression length and odd stride.

Write
$$
      D_t=G+K_t(Y)-K_t(X),\qquad H_t=K_t(Y)+K_t(X)-t .
$$
For $B$ large and fixed, or $B=B_*+b\sqrt{\log\log n}$ with fixed $B_*$ large and $b>0$ sufficiently small, the following prefix event has probability at least $c_1\exp(-c_2(B+6)^2)$:
$$
      D_s\in[B,B+10]\sqrt n,\qquad |H_s|\le 3\sqrt n.                 \tag{3}
$$

Here is the adjustment to [the two-stream argument](LongSeparation.md#both-streams-are-used-at-a-linear-rate). At a parity disagreement $D$ makes a fair step and at agreement $H$ makes a fair step, with the choice of stream determined by the prefix. Use independent streams. The difference starts at $G\asymp\sqrt n$ and the offset at $-1$. On walks remaining positive, at least $v=\lfloor s/1000\rfloor$ difference moves occur by $s$ outside probability $o(n^{-1/2})$. Indeed use the clock estimate there for the first $8v$ moves. Its visit bound at powers of two uses bounded increments of the periodic test function independently of the starting point. The upper limit for powers now comes from $G+8v$ in place of $1+8v$, still $O(v)$. The geometric waiting bound is uniform in the initial offset. These are unconditional exception probabilities.

Ask the difference stream to stay positive up to move $v$ and end in $[B+4,B+6]\sqrt n$. By reflection, at an admissible endpoint $z$ the probability is the difference of the fair walk masses at $z-G$ and $z+G$. The second divided by the first is at most $\exp(-c zG/v)$ for large $n$, by the ratio of consecutive binomial coefficients (take $B$ larger than $G/\sqrt n$). Thus a fixed fraction of the first mass remains. Stirling's formula gives the stated lower order after summing over $\gg\sqrt n$ admissible endpoints, since these deviations are $O(\sqrt{n\log\log n})$. Require changes during the remaining moves up to move $s$ to have absolute value at most $3\sqrt n$, and impose that bound on the entire sum stream from zero. Each has probability bounded below by the maximal inequality. Remove the clock exceptions and project onto the actual prefixes. This proves (3). For the growing choice, take $b$ sufficiently small to obtain $\gg_\xi(\log n)^{-\xi}$.

## 4. One arm finishes and the other remains high

Given any of the selected prefixes, each arm at $s$ separately has a uniform progression law, up to exponentially small endpoint errors. The scale and ternary depth are
$$
 \begin{array}{c|c|c}
   &\text{log scale }N_w&\text{depth}\\ \hline
 X &n-\rho s+\alpha d_X\sqrt n&3h/2+K_s(X)\\
 Y &n-\rho s+\alpha d_Y\sqrt n&3h/2+G+K_s(Y)
 \end{array}
$$
where $d_X=(K_s(X)-s/2)/\sqrt n$ and $d_Y=(G+K_s(Y)-s/2)/\sqrt n$. The intervals have ratio two and the endpoint translations are $O(2^{s+2}3^G)$, negligible by the choices of $\sigma,\beta$. These choices can be made uniformly for every selected prefix. Now
$$
      d_Y-d_X=D_s/\sqrt n,\qquad d_Y+d_X=(G+H_s)/\sqrt n=O(1).
$$
So $d_X\le -B/2+O(1)$ and $d_Y\ge B/2-O(1)$.

With conditional probability at least $d_*-\epsilon-o(1)$ the first arm reaches one by $s+N_X/\rho+D\sqrt{N_X}$. By the count bound quoted in §3, with probability $1-\epsilon-o(1)$ on the second arm, for all $0\le t\le N_Y/\rho-A\sqrt{N_Y}$,
$$
        \log_2 T^{s+t}Y\ge N_Y-\rho t-\alpha D'\sqrt{N_Y}-O(1)
$$
for fixed $A,D'$. Earlier values are at least $Y/2^s$. Choose fixed $B$ large enough for the first deadline to be at most $n/\rho-C\sqrt n$ and the second estimate to give height greater than $2^{\sqrt n}$ through $n/\rho+C\sqrt n$. For the growing version first take $B_*$ large, then $c_\xi<\alpha b/(4\rho)$. These choices work since $N_w\le n$ eventually. The two conclusions hold together with conditional probability at least $d_*/2$ by a union bound. Combining with (3) proves the claim without assuming independence after the prefix.
