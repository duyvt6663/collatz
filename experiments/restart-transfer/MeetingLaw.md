# Where opposite changes meet at one date

**Conditional proof for independent review.** Compare [N5616, W2726](https://research-crafter.com/p/collatz/docs/W2726) on signed crossings, [W2703](https://research-crafter.com/p/collatz/docs/W2703) on repeated visits, [N3053](https://research-crafter.com/p/collatz/map?step=N3053) on two first-hit columns and [W2735](https://research-crafter.com/p/collatz/docs/W2735) on neighboring odd-gap totals. Here we take the change of a histogram of **actual endpoints**, keeping all visits. The comparison includes every starting parity, odd count and history. Opposite signs are canceled separately at each integer at each step.

The main conclusion is a limit in **sum of absolute errors over all integers** for the amount that cancels at one specified step. On this scale it can cancel only at cycle entrances. The excess that keeps moving along each escaping component has a separate explicit profile. The distribution of cycle entrances and the masses of the escaping components remain unknown. In particular this does not exclude either kind of permanent failure.

## 1. An experiment on positive integers

Use $T(2u)=u$, $T(2u+1)=3u+2$. Write $P$ for transport of mass by one step, so $(Pf)(u)=\sum_{Tx=u}f(x)$ even for signed mass. Put
$$
 \alpha=\log_2 3,\quad \mu=1-\alpha/2,\quad
 \beta=2\mu^2/\alpha^2,\qquad
 G(a)=e^{-\beta a^2},\quad R(a)=2\beta a G(a).
$$
Take even $n\to\infty$, $X=2^n/3^{n/2}$, $c_n=\mu\ln(2)\sqrt{2/(\pi n)}$. Give a positive integer $x$ weight
$$
 \lambda_n(x)=\frac{\psi(\log_3(x/X))}{x},\qquad
 \psi(z)=
 \begin{cases}
 3/4-z^2& |z|\le1/2,\\
 (3/2-|z|)^2/2&1/2<|z|<3/2,\\
 0&|z|\ge3/2.
 \end{cases}
$$
No normalization by the starting mass is made. This is a finite list. Section 2 gives an exact rational version.

For any integer $m$ with $n+m\ge0$, form the signed difference
$$
         D_m=\frac{P^{n+m+1}\lambda_n-P^{n+m}\lambda_n}{c_n}.
$$
Write $f_+(v)=\max(f(v),0)$ and $f_-=(-f)_+$. For $m\ge1$ let
$$
 \boxed{L_m=P(D_{m-1})_+-(D_m)_+
     =\min\{P(D_{m-1})_+,P(D_{m-1})_-\}.}                          \tag{1}
$$
The minimum and positive parts act pointwise. This is precisely the new cancellation when advancing from $m-1$ to $m$. Its total is $\|(D_{m-1})_+\|_1-\|(D_m)_+\|_1$. Any $u$ where it is positive has **two** predecessors $2u$ and $(2u-1)/3$, with opposite signs. Thus only $u\equiv2\bmod3$ contributes. In terms of the odd predecessor $v$ these are the siblings $v,3v+1$.

Let $q(u)$ be the ordinary density of starts whose **first** entrance into any cycle occurs at $u$. Include date zero. Let $p_C$ denote the basin density of cycle $C$, and $e$ the escaping density. These exist under the assumptions below and
$$
 \sum_u q(u)=\sum_C p_C=1-e .
$$
For the usual cycle $q(1)=0$ and $q(2)=p_{\{1,2\}}=:p$. Indeed 1 has no outside predecessor, whereas 4 enters at 2.

Take any sequence with $m/\sqrt n\to a>0$. Then
$$
\boxed{\begin{aligned}
 \|(D_m)_+\|_1&\longrightarrow e+(1-e)G(a),\\
 \sum_{u\ge1}\big|\sqrt n\,L_m(u)-R(a)\,q(u)\big|&\longrightarrow0.
\end{aligned}}                                                        \tag{2}
$$
The first line also holds at $a=0$. The convergence is uniform for $m/\sqrt n$ in any fixed compact positive interval, evaluating the right sides at that argument. Use the sequential statements and continuity. The second line is local in time. A limit for a sum over $\sqrt n$ steps would not by itself establish it.

## 2. What opposing bound would suffice?

For any fixed $a>0$ use $m=\lfloor a\sqrt n\rfloor$. All three quantities below are observable. Their limits are
$$
\begin{array}{c|c}
\text{statistic}&\text{limit}\\ \hline
 \sqrt n\,L_m(2)/R(a) & p\\
 \sqrt n\sum_{u>2}L_m(u)/R(a) & 1-e-p\\
 (\|(D_m)_+\|_1-G(a))/(1-G(a)) & e
\end{array}                                                        \tag{3}
$$
Here $\|\cdot\|_1$ means sum over the entire positive half-line. The last line stays bounded even if there are very many crossings on the same forward path. The middle line deals only with actual two-predecessor meetings after the usual entry is omitted.

The top line has a simpler equivalent. For large $n$ the sign at 1 in $D_{m-1}$ and the sign at 2 in $D_m$ are positive. Hence (1) gives
$$
 L_m(2)=\frac{(P^{n+m-1}\lambda_n)(4)-(P^{n+m}\lambda_n)(4)}{c_n}.      \tag{4}
$$
Thus at one pair of adjacent dates the difference at **one transient integer** has the upper
$$
 n\big((P^{n+m-1}\lambda_n)(4)-(P^{n+m}\lambda_n)(4)\big)
       \ \le\ \mu\ln(2)\sqrt{2/\pi}\,R(a)+o(1).                        \tag{5}
$$
A matching lower limit superior, for example at $a=1/\sqrt{2\beta}$ where $R$ is largest, would exclude one failure on the positivity input. Alternatively it suffices to force the lower limits of the last two lines in (3) to be at most zero. **These opposing estimates remain open.** Equation (5) leaves the success density undetermined.

For rational arithmetic take $Q=n^2$ and for $X/8\le x<8X$ use the unique integer $j$ with $3^j\le(x/X)^Q<3^{j+1}$. Replace $\psi(\log_3(x/X))$ by $\psi(j/Q)$, using zero off this list. This changes the initial mass in sum norm by $O(n^{-2})$ by Lipschitz continuity. Transport does not increase that norm. Even after division by $c_n$ and multiplication by $\sqrt n$ the change is $o(1)$ in (2)–(5). One may keep $c_n$ on the comparison side, clearing denominators on all actual counts. The same observations apply to the calculations below.

## 3. Inputs

We use [W1702 (1)–(2)](https://research-crafter.com/p/collatz/docs/W1702) with the stated uniformity and its inputs, including [N3169](https://research-crafter.com/p/collatz/map?step=N3169). We give the required comparison in [MeetingRecords](MeetingRecords.md), adapting the level average of [W2676](https://research-crafter.com/p/collatz/docs/W2676) and W2726. The density argument below is [W2668 §2](https://research-crafter.com/p/collatz/docs/W2668) with the extension to a fixed entrance. Positivity uses [N3184 (2)](https://research-crafter.com/p/collatz/map?step=N3184) with its inputs. We have not independently verified these project estimates here. In particular the transfer to single integer counterexamples requires more than the existence of densities.


## 4. The law of the moving excess

A component consists of integers reaching the same cycle or, on the escaping side, paths which meet at possibly different dates. For each escaping component $J$ choose one representative and let $v_{J,j}$ be its trajectory at age $j$. Write $e_J$ for the component density and $U_C$ for the uniform probability measure on the cycle $C$. The following stronger form of the first line in (2) explains the role of permanent failure. For $0\le m\le A_0\sqrt n$, put $a=m/\sqrt n$, and define
$$
 d_j(a)=G(j/\sqrt n-a)-G((j+1)/\sqrt n-a),\qquad j\ge0.
$$
Uniformly on this range,
$$
 \boxed{\displaystyle
 (D_m)_+=G(a)\sum_C p_C U_C+
        \sum_J e_J\sum_{j\ge0} (d_j(a))_+\,\delta_{v_{J,j}}
        +o_{\ell^1}(1).}                                            \tag{6}
$$
Here $o_{\ell^1}(1)$ means the sum of absolute differences tends to zero. There is no choice of cycles or rays in the integer experiment. For integral $m$ the positive part in the last sum is just zero for $j<m$ followed by the same probability weights as at $m=0$. This gives a direct meeting comparison even before taking a single-step derivative. By transport of (6),
$$
 P^m(D_0)_+-(D_m)_+
       =(1-G(a))\sum_C p_C U_C+o_{\ell^1}(1).                         \tag{7}
$$
For each integer the left side is the smaller of the transported positive and negative initial amounts. This counts all matches made by that date at their destinations. Their **first** matching locations can have a very different distribution, as in the second line of (2).

### Component densities and the time of reaching a bounded set

We detail the inputs for (6). Use the record calculation of W2668 §2 for component membership. In a real octave $[2^l,2^{l+1})$, take starting width $l$, position 1 and average the stopping level over $[b,2b]$ for fixed large $b$. At a delay $\lfloor b/4\rfloor$ after the fair crossing, W1702 identifies the true and renewed states except for $O(b^{-2})$ probability. This preserves each component label with the same error. It also preserves any fixed hitting indicator or a specified entrance to a fixed cycle. Indeed (1) of W1702 with exponent $1/2$ and positivity give $\log_2 T^i x\ge u_i-O(\sqrt{u_i})$ up to the crossing at width $u_i\ge b-1$. Halving for the delay still leaves the path above any fixed target, and the renewed integer starts at least at $2^{b-1}$. Neither can visit the fixed target or cycle before matching for large $b$ on this event.

For precision, we use W2668 §2's conclusion that for any label preserved in this way the limsup as $l\to\infty$ of the difference between the octave fraction and
$$
            \frac1{b\ln 2}\sum_{2^b\le y<2^{2b}}\frac{\mathbf1_{\text{label}}(y)}{y}
$$
in absolute value is $O(1/b)$. Only the label replacement needs the preceding extension. The record sum giving this estimate counts the renewed integers before any label is tested. This gives ordinary densities by first taking $b$ large and then decomposing arbitrary initial intervals into octaves. It gives the same limiting probabilities under the measure $\omega$ of [MeetingRecords §1](MeetingRecords.md), either by partial summation or the displayed comparison.

In addition the actual state reached after this coupling is at most $2^{3b}$ on agreement. For any arbitrarily small fixed error we therefore have a fixed finite set of possible renewed states. This proves tightness of the component masses, so that they sum to one. Nonrepeating paths of positive integers escape every bounded set. In particular $\sum_J e_J=e$ and $\sum_C p_C=1-e$. For a fixed cycle the density of its basin splits as the sum over its finitely many entrance labels. Positivity of the density of each nonempty component follows separately by N3184 (2) applied to any positive integer prime to three in the component. Such an integer is obtained at the latest just after the first odd step. Thus $p=1$ excludes every failure on those inputs.

For $y$ sampled by $\omega$ with $H=\lceil n^{3/5}\rceil$, the date $r_y$ of the coupled bounded state satisfies
$$
                      r_y=\ell/\mu+o_{\Pr}(\sqrt n),\qquad
                      \ell=\log_2 y.                                \tag{8}
$$
Here and below the agreement error is made small by first fixing $b$ large. On each integer octave the fair crossing is within $O_b(n^{2/5})$ of its mean-width date with probability tending to one, by the maximal binomial bound through $O(H)$ steps. The extra delay and the change from octave exponent to $\ell$ cost $O_b(1)$. The same estimates hold on the reciprocal sample by bounded density ratio in each octave. In the finitely many possible continuations any fixed cycle entry, fixed target hit or meeting with a chosen representative of the same escaping component takes at most a further bounded time when it occurs. This bound may depend on the chosen finite set. For a fixed target previously reached, use the no-earlier-hit argument above before making this inference.

### No large overlap with the earlier states

For data at any chosen set $E_n$ of $\exp(o(\sqrt n))$ positive integers, the portion of the absolute sum in MeetingRecords (1) with
$$
                        i\le\ell/\mu-\epsilon\sqrt n
$$
landing in $E_n$ tends to zero for each $\epsilon>0$. This holds uniformly for bounded $a$. Here are details independent of the positions of the selected integers.

By the Gaussian tails we need only consider ages within $C\sqrt n$ of $\ell/\mu$ with $C$ fixed, then send $C$ to infinity. In an octave of exponent $l$ and at one such fixed age $i$ the mean width $w=l-\mu i$ is at least $\mu\epsilon\sqrt n-O(1)$. Use W1702 on that octave with level $w+n^{2/5}$, valid since $l\asymp H$ and $i$ is of order $H$. With probability tending to one uniformly, the fair crossing occurs between $i-C_1 n^{2/5}$ and $i-c_1 n^{2/5}$ for suitable fixed $C_1>c_1>0$. Use the maximal bound with deviations below $n^{2/5}/4$. The delay in W1702 (2) can be taken below $c_1 n^{2/5}$ and tending to infinity. Given that fair word the renewed integer is uniform on an interval with at least $2^{w-2}$ integers. An endpoint in $E_n$ has at most $2^{C_1 n^{2/5}}|E_n|$ preimages at the remaining age, by binary indegree. Hence the desired probability is $o(1)$ uniformly. Passing to the reciprocal sample costs a bounded factor. The weights per age are $O(1/\sqrt n)$ by MeetingRecords §1, so the sum over $O_C(\sqrt n)$ ages still tends to zero. This reasoning requires no simultaneous success of all the couplings.

### Proof of (6)

Use MeetingRecords (1)–(3). With an $o(1)$ error in sum norm the coefficient at age $i$ on the renewed path is
$$
 \frac1{\sqrt n}\,R\left(\frac{i-\ell/\mu-m}{\sqrt n}\right).
$$
Here $o(1)$ controls the sum of absolute errors over $i$. These coefficients have bounded absolute sum. Before the date in (8) the positive part is negligible for $a\ge0$, because $R(x)\le0$ for $x\le0$ and ages within $\epsilon\sqrt n$ of that date cost $O(\epsilon)$ up to the exceptional probability. Moreover the preceding sparse-set estimate shows that the negative part before (8) has negligible overlap with any such lists, by letting $\epsilon$ decrease to zero.

After (8) shift the clock to that bounded state. A translation by $o(\sqrt n)$ in the center has $o(1)$ cost in the absolute sum of the coefficients by the integrable derivative of $R$. They can therefore be replaced by $d_j(a)$ starting at age zero, by integrating $R$ on intervals of length $1/\sqrt n$. On a fixed cycle these signed weights distribute their total $G(a)$ uniformly up to $o(1)$, since any fixed shift costs $O(1/\sqrt n)$ and any fixed initial segment costs that much too. On a fixed escaping continuation move to the chosen representative at its fixed meeting offset. The same estimates apply. These approximations hold simultaneously for every member of the finite set chosen using $b$. On the exceptional set use bounded total variation. Letting its probability tend to zero justifies the countable mixture, since the component probabilities converge and are tight.

Cycle supports and distinct escaping rays are disjoint, and each ray is injective. Thus taking the positive part of the resulting signed post-entry mixture gives exactly the main term on the right of (6). This measure is concentrated, up to arbitrarily small mass, on $O(\sqrt n)$ points by fixed truncation of the components and of the Gaussian tails. On these points the earlier negative contribution is negligible by the preceding estimate. Off them the positive part cannot increase except by the negligible earlier positive mass. This proves (6), using the fact that taking positive parts is a contraction in sum norm.


## 5. The single-step total

Write $h_n=1/\sqrt n$, $f(s)=e+(1-e)G(s)$ for $s\ge0$, and let
$$
                f_n(s)=\|(V_n(s))_+\|_1 ,
$$
where $V_n$ is the smooth signed vector of MeetingRecords (1). By (6) and the approximation there we have $f_n(mh_n)=f(mh_n)+o(1)$ on the grid, locally uniformly for $s\ge0$. The error comparing **the true value** $\|(D_m)_+\|_1$ **to $f_n(mh_n)$** is much smaller, $o(h_n)$. Both estimates matter here.

On each fixed compact interval there is a constant $C$ independent of $n$ such that $f_n(s)+Cs^2/2$ is convex. Indeed $f_n$ is the supremum over all sets of integers of the sum of the coordinates of $V_n$ on that set. Each such sum has second derivative bounded in absolute value by $C$, by MeetingRecords (2). Add the same quadratic before taking the supremum.

For a sequence of grid steps approaching $a>0$, the slope of the convex function on a single step is bounded between its slopes on adjacent longer grid intervals of lengths tending to a fixed $\eta\in(0,a)$. Apply the grid convergence and then let $\eta\downarrow0$. Subtracting the quadratic shows
$$
             \frac{f_n(mh_n)-f_n((m-1)h_n)}{h_n}\to f'(a).
$$
Replacing both endpoint values by the true ones costs $o(1)$ in this quotient. By (1) we have proved
$$
                      \sqrt n\sum_u L_m(u)\to (1-e)R(a).             \tag{9}
$$
This use of convexity is why no assumption about individual signs of the errors or differentiability of a positive part was needed.

## 6. The location of the first cancellation

For any fixed transient integer $z$ (a state not lying on a cycle), write $p_z$ for the ordinary density of starting integers that ever reach $z$. On the same sequence,
$$
                        \sqrt n\,D_{m-1}(z)\to -R(a)p_z.             \tag{10}
$$
In MeetingRecords (1) there is at most one visit to $z$ per renewed path. When a hit occurs, its date differs from $\ell/\mu$ by $o_{\Pr}(\sqrt n)$ outside arbitrarily small errors by (8) and the argument following it. The per-age form of MeetingRecords (3) after multiplying by $\sqrt n$ is uniformly bounded and has value tending to $R(-a)$ there. The density statement in §4 applies to this fixed hit. The expansion error in MeetingRecords (2) is $o(1)$ even after that multiplication, proving (10).

For any vertex $u$ on a fixed cycle of positive basin density, (6) gives strictly positive $D_m(u)$ and $D_{m-1}$ at its cyclic predecessor eventually. Besides that predecessor there can be at most one other, say $z$, which must be transient. Then
$$
                           L_m(u)=(-D_{m-1}(z))_+
$$
since the signed output stays positive. In the absence of an outside predecessor the left side is zero. The density $q(u)$ is precisely $p_z$ in the former case and zero in the latter, since entry at date zero costs just one integer. This proves the required limit at each such vertex, and also (4).

Together these vertices account for total limiting mass $R(a)(1-e)$, exactly (9). Nonnegativity now rules out a residual moving mass at other locations. Explicitly retain a finite set of these vertices with all but $\epsilon$ of the limiting mass. Its absolute errors vanish, and the tail on both sides has upper limit at most $2\epsilon$ together. This proves the sum-norm assertion in (2).

A nontrivial cycle has an odd departure $v$. In fact **every** odd departure $v$ on it forces nonzero limiting first cancellation at $(3v+1)/2$ on the outside edge from $3v+1$. That outside predecessor is prime to three, so N3184 (2) gives $q((3v+1)/2)\gg 1/(3v+1)$. At this merge the cyclic odd input carries the positive sign and its even sibling the negative sign. This conclusion uses no prior bound on the number of laps.

## 7. Checks and scope

The [finite merger proof](Relaunch/FirstCancellation.lean) uses nonnegative integer input amounts, which suffice for finite rational lists after clearing denominators. It checks the interpretation of (1) and how the signed difference progresses under one actual shortcut step. The [replay](check_first_cancellation.py) compares transported and direct counts and checks new cancellations against cumulative ones. [MeetingRecords](MeetingRecords.md) gives the analytic part separately. None of these finite checks establishes the conditional limit, the density of success or the requested opposing bound.
