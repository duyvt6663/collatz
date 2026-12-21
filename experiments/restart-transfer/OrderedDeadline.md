# Ordered first entries still occur too often with either one permanent requirement

**Conditional written obstruction for independent review under [N5091](OrderToFloor.md).** We use the hypotheses of [N5012](EndpointDeadline.md) and [N5092](BoxDeadline.md), in particular the single-trajectory comparison N3169, N3330 and [N5010](AffineFamilies.md). The claims involving genuine labels also use the success and failure frequency conclusions of [N5012 §1](EndpointDeadline.md#1-a-positive-proportion-of-successes), including the smooth comparison and N4953 inputs there. No joint comparison of two trajectories or assertion of independence of their labels is used.

## Statement

Use the tiles and integers $X,G,h,p$ of [N5011](EndpointBoxes.md), with a uniform tile then a uniform input in its selected class. The ternary class may be selected **separately in every tile**. Write
$$
 \alpha=\log_2 3,\qquad \rho=1-\alpha/2,\qquad n=j-\rho h-p,
 \qquad m\le j<2m\quad(m\text{ dyadic}).
$$
Fix $0<\varepsilon<1$. Take the positive constants $\beta,\nu$ sufficiently small in the indicated comparison regime, then $\delta,\gamma>0$ sufficiently small. In particular $G/\sqrt n$ tends to a positive constant. Write $r=\lfloor\delta\sqrt m\rfloor$. For a real shift $z$ take all arms
$$
   V=\lfloor 3^a(X+z+e)\rfloor+b,\qquad |e|,|b|\le2^r,\qquad
   a\in[0,r]\ \text{(low)}\quad\text{or}\quad a\in[G,G+r]\ \text{(high)}
$$
with integer $a,e,b$. Write $L_t(V)=a+K_t(V)$ for adjusted odd count and $\tau_F(V)=\min\{t\ge0:T^t V\le F\}$, allowing infinity.

There is a fixed finite integer $F_0\ge2$ such that the following estimates hold. For each fixed $C>0$ set $t_\pm=n/\rho\pm C\sqrt n$. With probability $\gg_C1$ over the original sample there exists a set of shifts containing zero and of relative Lebesgue measure at least $1-\varepsilon$ in $[-2^{\lfloor\gamma m\rfloor},2^{\lfloor\gamma m\rfloor})$ for which **all** the following hold, even for pairs taken from different shifts.

1. Every low and high arm enters $[1,F_0]$. For every real $F_0\le F\le 2^{\sqrt n}$, every low $V$ and every high $W$,
$$
            \tau_F(V)\le t_-<t_+<\tau_F(W).
$$
2. For every such pair through the earlier first entry into $[1,F_0]$,
$$
           L_t(W)-L_t(V)\ge G/4,\qquad T^t W>3^{G/8} T^t V.
$$
This includes the entire order test at the smaller time horizon of N5091 since its floor lies in the stated range eventually.
3. All low arms have joined one another synchronously by a small fixed fraction of $n$ and likewise all high arms. The bounded total of changes and neighbor disagreements on the original powers in N5092 can be imposed as well.
4. **Choose either one** of the following two additional requirements in advance. Each gives the stated lower bound separately.
   * Every low arm genuinely reaches one by $t_-$, all on the same first date.
   * **Assuming one permanent failure exists**, every high arm genuinely fails forever.

For $0<\xi\le1$, one can instead take $C=c_\xi\sqrt{\log\log n}$ for a sufficiently small positive constant $c_\xi$, with lower bound $\gg_\xi(\log n)^{-\xi}$. The proportions in either case have divergent sum with weights $1/j$. In particular, conditional on a failure, even imposing genuine high failures alongside the order and the low entries to a large fixed floor is insufficient. The missing information is the **joint** event that the early low entries succeed and the late high entries fail. The fixed floor is chosen large to make the estimates work. No assumption is made that all integers below it succeed.

## 1. Keep many shifts while enforcing the initial order

Put $Y=3^G X-1$. As in [N5092](BoxDeadline.md) take $s=\lfloor\sigma n\rfloor$ small enough for the progression estimates below. Set $s_0=\lfloor\sigma_0 n\rfloor$, $\sigma_0<\sigma/4$ very small. Work with fair low $s$ bits of $X$. The actual joint law of these bits and tile index differs from the product with uniform tile index by exponentially little. Indeed the stride $3^{3h/2}$ is odd and the number of terms per tile is at least $2^{0.9M}$ for tile length $2^M$ before scaling, with $\beta,\sigma$ sufficiently small relative to $M/j$.

For a fixed shift, use the shifted variable $\lfloor X+z\rfloor$ for the low family and $\lfloor3^G(X+z)\rfloor$ for the high family. Each variable has uniform low bits in the fair experiment. For example the high start at $a=G+i$ is exactly $3^i\lfloor3^G(X+z)\rfloor+3^{G+i}e+\lfloor3^i\{3^G z\}\rfloor+b$, where braces denote fractional part. In either variable the exponent span is at most $r$, log size of the list $R=1+\log_2(\#\text{arms})=O(r+1)$ and log offset bound $D=O(G+r+1)$. Indeed after multiplying the shifted variable by $3^i$, the remaining rounding error is in $[0,3^i)$, in addition to the integer offsets. By N5010 the expected extra number of distinct forms at date $u\ge c(D+R)$ is
$$
            O(P/\sqrt u),\qquad P=1+r+\sqrt{(G+r+1)(r+1)}.
$$
In particular by $s_0$ all arms of that family have merged with equal adjusted counts except with probability $O(P/\sqrt{s_0})$. The shifted centers themselves meet $X,Y$ respectively with equal counts by $s_0$ except with probability
$$
             O\left(\sqrt{(1+G+\gamma m)/s_0}\right)
$$
by the gap-zero case of N3330. Their offsets relative to $X,Y$ have absolute values at most $2+3^G2^{\gamma m}$ and are fixed for that shift. This also works for shift zero.

For either fixed shifted family the expected maximum of $|K_t-t/2|$ over all its arms and $0\le t\le s_0$ is
$$
                 O\big(P+\sqrt{s_0}+\sqrt P\,s_0^{1/4}\big).       \tag{1}
$$
Up to $u_0=\lceil c(D+R)\rceil$ this follows by integrating the union bound on the maximal binomial tails over all arms, at cost $O(\sqrt{u_0R})$. For the next intervals $[u,\min(2u,s_0)]$, doubling from $u_0$, keep one representative per distinct form at $u$. Identical forms have identical future increments. Conditional on the prefix each representative has fair future parity bits, so the expected square of its maximal centered increment is $O(u)$. Bound the maximum squared by the sum of squares. Taking expectations then square roots costs $O(\sqrt u+\sqrt P\,u^{1/4})$ per interval. The geometric sum proves (1).

Choose $\sigma_0$ sufficiently small relative to $\varepsilon$ and $G/\sqrt n$, then $\delta,\gamma$ sufficiently small. We can ensure $r<G/16$ and, for each fixed shift, that the probability of any merger failure above or a deviation exceeding $G/16$ on any arm through $s_0$ is at most $\varepsilon/16$. Indeed $P/\sqrt n$ can be made arbitrarily small after $\sigma_0$ is fixed. Require these merger and deviation properties at shift zero and on at least a $1-\varepsilon$ fraction of shifts. Integration and Markov's inequality cost at most $1/8$ in total. These are prefix events since alignment at equal adjusted counts cancels the high quotient. All tests are measurable as the shifted families are piecewise constant in the shift.


Keep the bounded-change test at $s_0$ of [N5092 §1](BoxDeadline.md#1-first-synchronize-each-set-internally) on the unshifted powers. Its loss is at most $1/8$ for a large fixed bound. All retained low arms are at $T^{s_0}X$, with adjusted count $K_{s_0}(X)$, and the corresponding high statements hold for $Y$ with adjusted count $G+K_{s_0}(Y)$. Before this there is already adjusted separation at least $G-r-2G/16>G/2$ across all retained shifts.

## 2. Increase the separation before the marginal comparisons

Write
$$
      D_t=G+K_t(Y)-K_t(X),\qquad H_t=K_t(Y)+K_t(X)-t.
$$
The prefix through $s_0$ can additionally require $|H_{s_0}|\le\sqrt n$ at cost at most $1/8$ by the second moment bound for the martingale $H$. We already have $G/2\le D_{s_0}\le2G$. Use [N5092 §2](BoxDeadline.md#2-use-fresh-signs-after-synchronization) with the difference walk required to stay strictly above $\lfloor G/4\rfloor$ through move $v=\lfloor(s-s_0)/1000\rfloor$ instead of merely positive. The starting distance from this barrier is still comparable to $\sqrt n$, so the same reflection argument applies by subtracting the barrier. Specifically the direct mass at a terminal $z\in[B+4,B+6]\sqrt n$ dominates the reflected mass by a fixed factor, by the binomial ratios at distances $z-D_{s_0}$ and $z+D_{s_0}-2\lfloor G/4\rfloor$. Requiring subsequent changes at most $3\sqrt n$ from there keeps the barrier through $s$ for large $B$. The same clock estimate applies because the walk stays positive. Consequently with probability at least $c_1\exp(-c_2(B+6)^2)$ we have retained the earlier tests and
$$
  D_t\ge G/4\quad(s_0\le t\le s),\qquad
  D_s\in[B,B+10]\sqrt n,\qquad |H_s|\le4\sqrt n .                  \tag{2}
$$
Here $B$ is sufficiently large and fixed, or $B=B_*+b\sqrt{\log\log n}$ with $B_*$ fixed large and $b>0$ small. The event is still selected by the first $s$ bits.

## 3. Remove the tile choices for each trajectory separately

Fix a retained prefix through $s$, leaving the tile uniform up to exponentially small error. For $W=X,Y$ put $a_X=0,a_Y=G$ and
$$
 q_W=\frac{a_W+K_s(W)-s/2}{\sqrt n},\qquad
 N_W=n-\rho s+\alpha q_W\sqrt n.
$$
Thus $q_Y-q_X\ge B$ and $q_Y+q_X=O(1)$ independently of $B$. Both $N_W\asymp n$ and $N_W\le n$ eventually. In each tile, $T^s W$ runs over the progression of stride $3^{3h/2+a_W+K_s(W)}$ in the scaled tile, up to endpoint translations. The scaled tiles partition the octave of log size $N_W$ after dropping these translations.

By the [first comparison of N5091](OrderToFloor.md#the-first-coupling-removes-the-tile-restriction) for each $W$ we may couple this state with an unrestricted integer on that octave so that the values **and subsequent total counts from the state** agree at all elapsed times from $u=\lfloor M/4\rfloor$ onward, except with probability $O(j^{-5})$. Indeed the comparison matches initial halvings, the elapsed time and value after the prescribed number of odd updates, hence also the odd count at the match. It applies uniformly because the tile log length is at least $0.9M$, the stride exponent at most $3h/2+G+s$ is sufficiently small relative to $M$, and the endpoint translations are $2^{O(G+s)}$, negligible. The initial $u$ bits of the state separately have probabilities at most twice their fair probabilities, by odd stride. Both the state and the unrestricted draw are too large to enter any floor at most $2^{\sqrt n}$ by $u$, by halving. Thus entry and success statements and invariant labels transfer. The two couplings need only be made separately and their marginal errors added.

Fix a small error $\theta>0$. There are fixed $A,D,F_0$ independent of $C,B$ and the prefix such that on either arm, with probability at least $1-\theta$,
$$
\begin{split}
 |K_v(T^s W)-v/2|&\le D\sqrt n
                 \quad(0\le v\le N_W/\rho-A\sqrt n),\\
 \tau_{F_0}(W)&\le s+N_W/\rho+D\sqrt n,\\
 \tau_1(W)&\le s+N_W/\rho+D\sqrt n
                    \quad\text{if }\tau_1(W)<\infty .
\end{split}                                                       \tag{3}
$$
For the counts use the initial-bit bound with the maximal inequality through $u$ and [the marginal count bound](LongSeparation.md#2-a-marginal-bound-started-in-one-progression) on the unrestricted octave from $u$ onward. For the other two assertions use [N5012 §2](EndpointDeadline.md#2-successful-trajectories-finish-within-a-tight-upper-time-window). To detail the fixed-floor version, stop that iteration at its first log scale below a large fixed $N_0$. For the last processed scale $N_i\ge N_0$ one has $N_i\le N_0/(1-2\eta)$ by the geometric step bounds in N5012 §2, with $\eta<1/100$. Use **$F_0=\lceil 2^{3N_0}\rceil$** throughout. At elapsed date $\lceil N_i/2\rceil$ the value is at most $2^{N_i+1+\lceil N_i/2\rceil}\le F_0$ since $T(x)\le2x$. This date is late enough to transfer all earlier matches. In absolute coordinates the matching thresholds $\sum_{k<i}r_k+\lceil N_i/2\rceil$ are nondecreasing by $N_{i+1}\ge N_i-r_i$. The telescoping time bound of N5012 §2 controls this last date by $N_W/\rho+O_\theta(\sqrt n)$ with the stated small exception. This proves the fixed-floor assertion without assuming success of any small integer.


For the success variant, the low state's probability of eventual success is bounded below by a fixed positive constant by [N5012 §1](EndpointDeadline.md#1-a-positive-proportion-of-successes) on the unrestricted octave and the coupling. For the failure variant, assuming a failure, that same argument for the complementary label gives a positive lower bound on the high state's probability of permanent failure. Choose $\theta$ less than one eighth of the success lower bound and, if a failure exists, also less than one eighth of the failure lower bound before fixing $A,D,F_0$. Subtract both marginal exception probabilities by the union bound without conditioning on the chosen label. We retain both marginal conclusions (3) **and the chosen single label** with conditional probability bounded below. This step gives no lower bound with both labels.

## 4. Order through the earlier first entries

Increase $A$ after $D$ if needed so $\rho A-\alpha D>2$. Let $u_W=s+N_W/\rho-A\sqrt n$ and $v_W=s+N_W/\rho+D\sqrt n$. By the lower bound from the linear term of the iteration and (3), for $s\le t\le u_W$,
$$
     \log_2 T^t W\ge N_W-\rho(t-s)-\alpha D\sqrt n-O(1)>\sqrt n .
$$
All earlier starts also stay high by halving. Now
$$
       s+N_W/\rho=n/\rho+(\alpha/\rho)q_W\sqrt n .
$$
Choose $B$ large enough that $v_X\le t_-$ and $u_Y\ge t_+$, using $q_X\le-B/2+O(1)$ and $q_Y\ge B/2-O(1)$. For growing $C$ choose $B_*$ large, $b$ sufficiently small in terms of $\xi$ for (2) and $0<c_\xi<\alpha b/(4\rho)$. Then (2) still has probability $\gg_\xi(\log n)^{-\xi}$. These bounds and (3) give all the stated first entries, as well as the genuine early first hits for the success variant. The transfer to every retained arm is by its internal meeting before any possible entry.

Between $s$ and $u_X$ the adjusted separation is at least $(B-2D)\sqrt n$ by (2) and (3). From $u_X$ to $v_X$ it can decrease by at most $(A+D)\sqrt n+2$ since the gap changes by at most one per step. A further fixed increase in $B$ or $B_*$ therefore gives $G/4$ throughout, including the low first entry. Before $s$ the prefix tests already gave this order.

Finally, uniformly in all retained starts, $V=3^a X(1+o(1))$ at date zero. Through $s$ the orbit is exponentially large, so the cumulative factor from the additive terms in the shortcut is $1+o(1)$, by multiplying $1+1/(3x)$ over the odd inputs $x$. This remains true through $u_X$ on both arms, by the displayed height lower bound. Thus up to $\lfloor u_X\rfloor$ the high to low ratio is at least $3^{G/4}(1-o(1))$, and at $\lfloor u_X\rfloor$ at least $3^{(B-2D)\sqrt n}(1-o(1))$. Thereafter it can decrease by at most a factor four per step by halving and $T(x)\le2x$. There are at most $(A+D)\sqrt n+2$ further steps to $v_X$, so choosing $B$ or $B_*$ sufficiently large gives the asserted ratio through the low first entry to the fixed floor. This comparison requires no control of the subsequent trajectory from that entry.
