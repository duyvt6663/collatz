# One failure would force an excess above three eighths on many blocks

**Conditional written result for independent review under [N5458](ReferenceFlow.md).** This uses the joint laws and analytic inputs of N5458, [FirstTie](FirstTie.md) and [N5401](ReferenceSign.md). We obtain a sharp threshold for the signed excess on individual blocks of positive limiting frequency. We do not exclude those blocks for the integer dynamics.

## 1. A test on the original population

Keep $T(2n)=n$, $T(2n+1)=3n+2$, and let $f_s$ indicate no visit to $\{1,2\}$ through date $s$, including zero. Split $[2^K,2^{K+1})$ into $2^{\lfloor K/2\rfloor}$ equal integer blocks $I$ of length $L$. Keep the original box
$$
 S=(.49,.51)\times(.01,.02),\qquad
 (z_I,x_I)=\left(A_I/L,\sqrt K(A_I-H_I)/L\right),
$$
where $A_I,H_I$ count first site $65536$ on $a,3a+2$ over all $a\in I$.

Within $I$ take only $a=6561r+5651$, $r\ge0$, satisfying
$$
 1+k_j(3a+2)-k_j(a)>0\qquad(1\le j\le K),
$$
with $k_j$ the number of odd departures in the first $j$ steps. Write $N_I$ for their count. Among them let $P_I,R_I$ be the respective proportions of $101,010$ at $f_{5K+16}$ on $w,9w+8,81w+80$ with $w=65536r+56444$. Put $Y_I=P_I-R_I$, setting all three proportions to zero if $N_I=0$.

If **one** positive integer permanently misses one, then for every fixed $\epsilon>0$
$$
 \boxed{\displaystyle\liminf_{K\to\infty}
 \Pr_I\big((z_I,x_I)\in S,\ Y_I>3/8,\ R_I<\epsilon\big)>0.}       \tag{1}
$$
The probability samples blocks uniformly among **all** blocks. The lower bound may depend on the failure and on $\epsilon$. In particular, an upper bound of $o(2^{\lfloor K/2\rfloor})$ on the number of these blocks along any unbounded sequence, for just one fixed $\epsilon>0$, would exclude every failure. The same suffices with $P_I>3/8$ in place of $Y_I>3/8$.

More precisely $3/8$ may be replaced by any constant below a sharp threshold $M$ with
$$
                            .37528<M<.37529 .
$$
At or above $M$ the limiting frequency in the signed test is zero, even with no restriction on $R_I$. With the additional joint block limit specified in §2, the threshold is sharp for **$P_I$ alone** as well. This concerns positive frequency and allows exceptional individual blocks.

## 2. Which block quantities converge?

Let $\mu=1-\tfrac12\log_2 3$, $\lambda=\sqrt\pi/2$ and $D=\sqrt{2\pi\mu}$. Use the unit-time labeled coalescing system of N5401 at $b=1/2$. Write $g,c,h$ for its three indicator fields recording reference, permanent failure and other success. Thus $g+c+h=1$. For an independent standard normal $U$ let
$$
 Z_f=\mathbb E_U f(U),\qquad X_f=-2\sqrt{2\mu}\,\mathbb E_U[U f(U)].
$$
Here subscripts on expectations integrate only the indicated variables. Define $z=Z_g$, $x=X_g$, $Y=-\lambda X_c=D\mathbb E_U[U c(U)]$. For another independent standard normal $V$ set
$$
 \begin{aligned}
          P&=D\,\mathbb E_{U,V}[(V-U)_+ (1-c(U))c(V)],\\
          R&=D\,\mathbb E_{U,V}[(V-U)_+ c(U)(1-c(V))].
 \end{aligned}
$$
Swapping $U,V$ in one copy of the difference and averaging gives $P-R=D\mathbb E_U[U c(U)]=Y$. For (1) and the sharp **signed** threshold we need only
$$
 \begin{aligned}
 (z_I,x_I,Y_I)&\Longrightarrow(z,x,Y),\\
 \mathbb E_I[R_I W(z_I,x_I,Y_I)]&\longrightarrow
                    \mathbb E[R W(z,x,Y)]
 \end{aligned}                                                       \tag{2}
$$
for fixed bounded continuous $W$ and also for indicators of rectangles with null limiting boundary. The second line describes a weighted mean. It need not identify the joint law of $R_I$. For the upper threshold on $P_I$ alone use in addition the following joint limit from [RankLaw](RankLaw.md), in the normalization used here,
$$
              (z_I,x_I,P_I,R_I)\Longrightarrow(z,x,P,R).              \tag{2a}
$$
The same marked field is used in all four coordinates. Equation (2a) implies (2) directly by boundedness. We give the argument for (2) from N5458 separately to isolate which claims need (2a).

**Denominators.** Put $Q=6561$ and $d_I=Q\sqrt K N_I/L$. The count argument of N5458 §7 gives $d_I\to1/\lambda$ in block $L^1$. Indeed its high-quotient mask can be any block weights $|w_I|\le1$. The boundary cells cost $O(\sqrt K Q 2^{\lfloor K/2\rfloor+\lfloor\mu K-\log_2 Q\rfloor-K})$, the conditional count comparison is in $L^2$, and the replacement of a fixed initial lead by a lead through $K$ has a vanishing absolute error in the iterated limit there. Ordinary progression rounding costs $O(Q/L)$ in the unscaled block weights. Thus $\mathbb E_I[w_I(d_I-1/\lambda)]\to0$ uniformly, by taking the sign of the difference in particular. Consequently for any $|J_I|\le1$ one may replace $J_I$ by $\lambda d_I J_I$ in block $L^1$.

**Numerators.** By [N5249](SignedReversals.md) each $101$ is exactly the pair of $f_{5K}$ bits $(0,1)$ at $a,3a+2$, and each $010$ is exactly $(1,0)$. Write $B_I$ for $Q$ times the unrestricted progression count of $010$ minus $101$ in $I$, retaining the deadlines and dropping only the lead. FirstTie (1), with arbitrary block signs, gives
$$
       \mathbb E_I|d_I Y_I+\sqrt K B_I/L|=o(1).
$$
This and N5401 (3) prove the first line of (2). For the second line replace $R_I$ by $\lambda d_I R_I$ and $Y_I$ in the mask by $-\lambda\sqrt K B_I/L$. The latter replacement is valid by convergence in probability and uniform integrability of $d_I$. At a null boundary use tightness and then shrinking boundary neighborhoods. Replacing the pair of actual bits by the permanent site bits on this disagreement costs $o(1)$ in the scaled integral by N5458 §4. Indeed the $010$ indicator is the positive part of the signed bit difference.

For clarity, the joint argument of N5458 §§2–6 allows the extra coordinate $-\lambda\sqrt K B_I/L$ in this mask. Before replacing the mask, perform the early cuts with the literal block weights frozen, as in §2 there. The resulting measure in §2 (4) has bounded mass independent of the log coordinate. In §3 use in addition a finite difference of the forward means of the **permanent failure** bit with the same rotation increment as for the reference. The scaled $L^2$ errors in N5401 §§2–3 apply to this coordinate too, including the progression and the real clock. The fixed-difference polynomial approximation then has two colors of probes. The common site-label law of W2438 (4) used in N5458 §3 applies to every product of these bits. Keep their joint values, with no averaging over failure marks given the reference. The entrance and lead argument of N5458 §§5–6 is unchanged since $c(U)(1-c(V))$ vanishes on identical sites. Its kernel including the normalization $\lambda$ is
$$
       \lambda\sqrt{2\mu}\big(|V-U|+V-U\big)=D(V-U)_+ .
$$
This proves the second line of (2). In particular there is no assumption that each separate block realizes the entrance kernel.

## 3. The sharp signed threshold

Let $\Phi,\varphi$ be the standard normal distribution and density and put
$$
 F(t)=D\varphi(\Phi^{-1}(t)),\qquad F(0)=F(1)=0 .
$$
Write $m=Z_c$, $n=Z_h$. Among sets of Gaussian mass $m$ the rightmost tail maximizes the first moment. Applying this also to the leftmost tail for $h$, and using $Y=\lambda x+\lambda X_h$, yields
$$
                    Y\le\min\{F(m),\lambda x+F(n)\}.                \tag{3}
$$
Define $t_*$ by
$$
 F(t_*)=\lambda\cdot .02+F(.51-t_*),\qquad
 .255<t_*<.5,\qquad M=F(t_*).
$$
There is exactly one such root since $F'(t)=-D\Phi^{-1}(t)$, and the signs at the two ends follow also from the numerical brackets below. On the box $m+n<.51$. For $m\le t_*$ use the first bound of (3). For $m\ge t_*$ use $n<.51-t_*<.5$ and the second. Thus $Y\le M$.

Suppose a permanent failure exists. Each of $g,c,h$ then has strictly positive marking probability by [BoxTails §1](BoxTails.md), with $40960$ available as another successful site. Prescribe $h$ on the left tail of mass $.51-t_*$, $c$ on the right tail of mass $t_*$, and $g$ between. This realizes the corner $(z,x,Y)=(.49,.02,M)$. Approach it from inside the box by replacing $.51$ by $1-z$ and $.02$ by $x$ in the root equation, with $z>.49$ and $x<.02$. The root varies continuously by strict crossing. Every neighborhood of each resulting interior triple has positive probability. Indeed truncate the line to a large compact interval and leave tiny strips about the two boundaries. There is positive probability that the four strip endpoints stay distinct up to time one by disjoint Brownian tubes. Order prevents a terminal on one retained piece being shared with a second piece. Assign the finitely many terminals there their required colors, an event of positive conditional probability. The strips and tails can be made arbitrarily small in Gaussian mass and absolute first moment, as in N5401 §5. Therefore
$$
                \Pr((z,x)\in S,\ Y>M-\delta)>0\quad(\delta>0).       \tag{4}
$$
The three coordinates are atomless under this assumption by the antichain argument of N5401 §4 applied separately to each bit and derivative. When there are no failures $Y=0$. Thus (2) already proves the vanishing frequency at and above $M$.

## 4. Why the opposite orientation must become rare there

The kernel in §2 satisfies the stronger pointwise inequality
$$
                     R<M-Y,\qquad P<M \qquad\text{on }S.             \tag{5}
$$
To see this, fix $n_*=.51-t_*$ and the two boundary positions
$$
           u=\Phi^{-1}(1-t_*),\quad v=\Phi^{-1}(n_*),\quad
           k=\frac{-v}{u-v}.
$$
Here $v<-u<0$ and $k>.51$ by §5. Compare the failure field with the fixed right tail and the other successes with the fixed left tail. Their respective costs are
$$
 \begin{aligned}
 A&=\mathbb E_U[(u-U)_+c(U)+(U-u)_+(1-c(U))],\\
 H&=\mathbb E_U[(v-U)_+(1-h(U))+(U-v)_+h(U)] .
 \end{aligned}
$$
Expanding and using the Gaussian tail first moments gives
$$
 \begin{aligned}
 DA&=M-Y+Du(m-t_*),\\
 DH&=M-Y+\lambda(x-.02)-Dv(n-n_*).
 \end{aligned}
$$
Since $ku=-(1-k)v>0$, $m+n<.51$ and $x<.02$,
$$
                     D[kA+(1-k)H]<M-Y .
$$

It remains to pay for $R$ using these two costs. Split
$$
         (V-U)_+\le(\min(V,u)-U)_++(V-u)_+.
$$
In the first term drop $1-c(V)$ and average over $V$. The resulting function $W(s)=\mathbb E_V[(\min(V,u)-s)_+]$ is convex and $1$-Lipschitz. It vanishes on $[u,\infty)$ and
$$
 W(v)=-v+\mathbb E_V[(v-V)_+]-\mathbb E_V[(V-u)_+]\le -v
$$
by symmetry and $v<-u$. Apply the chord bound on $[v,u]$ and the Lipschitz bound to its left to obtain
$$
           W(s)\le k(u-s)_++(1-k)(v-s)_+ .
$$
Multiplying by $c(U)$ and using $c\le1-h$ pays for this term from the first parts of $kA$ and $(1-k)H$. The remaining term in $R/D$ is at most $m\mathbb E_V[(V-u)_+(1-c(V))]$, covered by the second part of $kA$ since $m<.51<k$. This proves (5).

For a threshold $a<M$ choose $0<\delta<\min(M-a,\epsilon/2)$. By (2) and (4) the proportion of blocks in the box with $Y_I>M-\delta$ tends to a positive number. On these blocks (2) and (5) give a limiting mean of $R_I$ at most $\delta$. Markov's inequality leaves a positive lower fraction with $R_I<\epsilon$, proving (1). The argument gives no lower bound uniform in $\epsilon$ or in the hypothetical failure mass.

If (2a) is used, (5) gives $\Pr_I((z_I,x_I)\in S,\ P_I\ge M)\to0$ by the closed-set upper bound with $\overline S$ and the null reference boundary. Thus even the forward proportion has sharp threshold $M$ by (1) with any $a<M$.

## 5. Numerical bounds

For an interval of reference color $[-b,a]$ with $a,b>0$ and failure on its right, the coordinates are
$$
 z=\Phi(a)+\Phi(b)-1,\quad x=2\sqrt{\mu/\pi}\,(e^{-a^2/2}-e^{-b^2/2}),
 \quad Y=\sqrt\mu\,e^{-a^2/2}.
$$
The [rational check](check_lead_extremes.py) gives $z>.49$, $x<.02$, $Y>.37528$ at $(a,b)=(.62260,.69597)$ and $z<.49$, $x>.02$, $Y<.37529$ at $(.62258,.69598)$. In the first case $m=1-\Phi(a)$ lies below the crossing, since $n<.51-m$ and $F(m)=\lambda x+F(n)$. In the second case the inequalities reverse. Both $m$ lie between $.255$ and $.5$, with $n<.5$. These bounds certify the root and threshold. Also $u<.62260$ and $\Phi(.62260)+\Phi(.69)<1.49$, so $n_*=\Phi(u)-.49<\Phi(-.69)$ and $k>.69/(.69+.62260)>.51$. The check also tests the orientation and cost formulas on a finite ordered measure. It does not verify any limit theorem.
