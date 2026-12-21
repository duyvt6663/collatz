# The two short-cut comparisons for permanent labels

**Written proof for independent review under [N5203](https://research-crafter.com/p/collatz/map?step=N5203).** We prove [FixedGapTriples (5)](FixedGapTriples.md) and the whole-band comparison in [Adaptive](Adaptive.md). We use [N3330](https://research-crafter.com/p/collatz/map?step=N3330) and the permanent estimates (4), (6), (7) and refinement of (7) in FixedGapTriples, including their stated inputs. We use the standard martingale functional central limit theorem and Brownian reflection. The error below is $o(M+1)$, hence $o(M)$ under the lower in FixedGapTriples §1 from [W2076](https://research-crafter.com/p/collatz/docs/W2076). No comparison of the permanent labels with a finite deadline is required.

The ingredients are Solver 8's [W1634 §3](https://research-crafter.com/p/collatz/docs/W1634) and Solver 10's covariance, two-copy and grid arguments in [W2169 §5](https://research-crafter.com/p/collatz/docs/W2169), [W2189 §§2–5](https://research-crafter.com/p/collatz/docs/W2189), [W2204 §4](https://research-crafter.com/p/collatz/docs/W2204), [W2213 §§2–3](https://research-crafter.com/p/collatz/docs/W2213) and [W2229 §3](https://research-crafter.com/p/collatz/docs/W2229). We give a common proof for the two starting spacings. At the sibling spacing we start the Gaussian approximation at a small positive fraction of the cut and then send that fraction to zero. This also derives the calibration constant without assuming a conditional survival law.

## 1. Two pairs on one block

Use $T(2v)=v$, $T(2v+1)=3v+2$, and $F,D,\alpha,\mu,b,J,M,I_q,A_q,B_q,C_q,K_\delta$ as in FixedGapTriples §2. Write $q\in[m,2m)$ with $m$ dyadic, and $8b\le q\le J/8$. We allow also $q=m$, $I_q=[m,2m)$. Choose $\delta>0$ small enough for FixedGapTriples (7) and its further cut. Set
$$
 N=\lfloor\delta q\rfloor,\quad r=\lfloor\mu N\rfloor,\quad
 d=\lfloor h\sqrt q\rfloor,\quad Y=2^y,\quad X=\lfloor Y\rfloor .
$$
For the displaced comparison take $h>0$ fixed, since $h=0$ is exact. At a full $2^N$ block write
$$
 Y=2^N z+2^r H+x+\theta,\quad
 0\le H<2^{N-r},\quad 0\le x<2^r,\quad 0\le\theta<1,
$$
where $z,H,x$ are integers. For now keep $\theta$ fixed and draw $H,x$ uniformly and independently. Use the following starts, initial tags and weights.

| Pair | Starts $V_0,V_1$ | Tags $d_0,d_1$ | Weight $w$ |
|---|---|---|---|
| Displaced | $X,\lfloor3^dY\rfloor$ | $0,d$ | $1$ |
| Sibling | $X,3X+2$ | $0,1$ | $\sqrt N$ |

At date $v$ put $Z_i(v)=T^v V_i$, $A_i(v)=d_i+K_v^{\rm odd}(V_i)$, with $K_v^{\rm odd}$ the number of odd departures. Let $E_v$ mean that the two (tag, state) pairs differ. Alignment persists. At time $v$ each state has slope $3^{A_i(v)}$ on the remaining quotient after exposing the low $v$ bits of $X$. Thus every parity stream is marginally fair, the two centered counts are martingales, and $E_v$ is decided by the exposed bits. At $N$ the state is $3^{A_i(N)}z+c_i$ with $0\le c_i<3^{A_i(N)}$. Indeed on the unlifted word the strict bound $3^{A_i(v)}2^{N-v}$ holds at date zero and is preserved by integer iteration.

Write $W_i=(A_i(N)-N/2)/\sqrt N$ and $p_s$ for the centered Gaussian density of variance $s/4$. Put $p=p_1$. For each fixed bounded rectangle $R$ we claim, in $L^1$ over $H$ uniformly in $\theta$,
$$
 w\,\Pr_x(E_N,(W_0,W_1)\in R\mid H)\longrightarrow \int_R f(a,b')\,da\,db',                 \tag{1}
$$
where, writing $e=h/\sqrt\delta$ and $U=U(1,2)$,
$$
\begin{aligned}
 f_{\rm disp}(a,b')&={\bf1}_{a<b'}[p(a)p(b'-e)-p(b')p(a-e)],\\
 f_{\rm sib}(a,b')&=2[U|b'-a|+(b'-a)]p(a)p(b').
\end{aligned}
$$
Here and below, we may equivalently use $d/\sqrt N$ in place of $e$ with $o(1)$ error. The estimates are uniform for $h$ in compact subintervals of $(0,\infty)$.

## 2. A stopped estimate and a two-copy calculation

For siblings let $\tau$ be the alignment time. By N3330, $\Pr(E_v)\ll (v+1)^{-1/2}$. Each centered count $A_i(v)-d_i-v/2$, stopped at $\tau$, has second moment at most $\frac14\sum_{k<v}\Pr(E_k)\ll\sqrt v$. The gap $G_v=A_1(v)-A_0(v)$ is a martingale equal to zero on alignment. Thus
$$
 \mathbb E G_v=1,\qquad \mathbb E G_v^2\ll\sqrt{v+1},\qquad
 \mathbb E|G_v|\uparrow U<\infty .                                  \tag{2}
$$
The last assertion uses Cauchy on $E_v$ and the submartingale inequality. This is precisely the definition of [N3360](https://research-crafter.com/p/collatz/map?step=N3360)'s constant for initial gap and offset $(1,2)$.

Start the following comparison at $t=0$ for the displaced pair and $t=\lfloor\epsilon N\rfloor$ for siblings, $0<\epsilon<\mu/2$ fixed. Only words in $E_t$ matter. Give their prefix law weight $w$, so its mass is $O_\epsilon(1)$ by (2). Its scaled positions
$u_i=(A_i(t)-t/2)/\sqrt N$ are tight. In the sibling case
$$
 w\mathbb E[{\bf1}_{E_t}(|u_0|^2+|u_1|^2)]\ll \sqrt\epsilon+N^{-1/2}.       \tag{3}
$$

For the second moment draw two independent low parts $x_1,x_2$ with the same $H,\theta$. Their prefixes through $t$ are independent. Follow both pairs up to $v_*=N-\lceil N^{7/10}\rceil$. For the purpose of a Gaussian limit switch all streams permanently to independent fair bits before the first update with either of the following triggers, checking also at $t$.

* The two tags of one pair agree.
* At $v\ge r$ two tags across copies agree and their states agree modulo $2^\ell$, with $\ell=\lceil(\ln N)^2\rceil$.

The triggers are predictable since at equal tags the unused quotient cancels. Record the first internal contact. In the one-copy calculation omit the second trigger.

**The cross trigger is negligible.** On the original words, off probability $O(N^{-18})$, at every $v\le N$ one has
$$
 A_i(v)=v/2+O(\sqrt{N\ln N}),\qquad
 |Z_i(v)-3^{A_i(v)}2^{-v}Y|\le N^{40}.                               \tag{4}
$$
Use binomial tails for the first estimate. The affine error starts bounded by two and at parity $p'$ its absolute value updates by at most $E\mapsto(3^{p'}E+p')/2$. Its square-root expectation stays bounded since $(1+\sqrt3)/(2\sqrt2)<1$ and the current error is determined by the past and $\theta$. Markov's inequality and a union bound give (4).

At a possible cross trigger with common tag $k$ at $r\le v\le v_*$ the slope $\lambda=3^k2^{-v}$ has $\lambda\le1$ and
$\log_2(2^r\lambda)\ge\mu(N-v)-O(\sqrt{N\ln N})\ge\ell$.
Fix $H,x_1,v,k$ and both arms. By (4), $\lambda(x_2-x_1)$ must be within $2N^{40}$ of a multiple of $2^\ell$. At most
$(2^r\lambda2^{-\ell}+3)(4N^{40}/\lambda+1)$ choices qualify. Summing over arms, dates and tags gives $o(1)$ probability even multiplied by $w^2\le N$. This count is before any conditioning on survival.

**Block covariance.** Here are details of the W1634 and W2169 calculation so that the needed fair-word input is explicit. In either phase, before or after sharing starts at $r$, the centered count vector of the switched experiment has martingale increments. Conditional on any previous history, its displacement on a full block of $L=\lceil(\ln N)^{10}\rceil$ updates within that phase has covariance
$$
                       (L/4)\operatorname{Id}+o(L).                  \tag{5}
$$
Cross-copy increments in the independent phase have zero covariance. For two coordinates sharing bits their conditional centered product at a step is $1/4$ on equal parity and $-1/4$ otherwise. It suffices to control its sum in conditional expectation.

Take $l=\lfloor(\log_2 L)/4\rfloor$, $Q=2^{l+1}$. The parity sign $(-1)^{T^l x}$ on residues modulo $Q$ has normalized Fourier coefficients $c_k$ supported on odd $k$, by the sign change at translation $Q/2$. N3330 for $x,x+1$ bounds the squared norm of the unit translation difference by $O(l^{-1/2})$. Hence $\sum|c_k|=o(\sqrt Q)$ by Parseval and Cauchy, first splitting off frequencies within $\eta Q$ of zero and then letting $\eta\downarrow0$. The majorant
$R(g)=\sum_k |c_k c_{3^g k}|$ is at most one and has period $P=Q/4$ with mean $o(1)$, since every odd frequency has orbit size $P$ under multiplication by three for large $l$ and the mean is at most $(\sum|c_k|)^2/P$. Negative powers here use the inverse modulo $Q$.

Given the past before a switch, the next $l+1$ bits give uniform current input modulo $Q$ on one arm and an affine function of it with slope $3^g$ on the other, for tag difference $g$. Fourier expansion bounds the absolute expected parity-sign product after lag $l$ in the unswitched continuation by $R(g)$. Replacing the continuation by the switched one costs at most twice the chance of a switch within the lag. These latter errors sum to $O(l+1)$ in expectation as there is only one switch. After switching, the expected product is zero.

Before switching, whether the tag gap moves is predictable, and successive moves use fresh fair signs. Extend these signs to a simple walk $S_j$ starting at the initial gap of the block. At nonzero gap $g$, N3330 §2 bounds the conditional expected time to the next move by $4+\nu_2(|g|)$. At zero it is at most $\ell+1$ up to the switch, since each equal-parity step lowers the valuation of the state difference by one. Thus the expected sum of pre-switch majorants is bounded by
$$
 \sum_{j<L}\mathbb E[(4+\nu(S_j))R(S_j)]+O((\ell+1)\sqrt L),
$$
with $\nu(0)=0$ and $\nu(g)=\nu_2(|g|)$ otherwise. By binomial unimodality on the parity lattice the mass of any residue modulo $k$ is $O(1/k+1/\sqrt{j+1})$. Therefore $\sum_{j<L}\mathbb E R(S_j)^2=o(L)+O(P\sqrt L)$ and $\sum_{j<L}\mathbb E\nu(S_j)^2=O(L+\sqrt L\ln^2 N)$, the latter by summing powers of two up to $O(N)$. Cauchy proves (5), including the trivial first $l$ steps.

## 3. Killed transitions and the sibling normalization

Divide the centered block increments by $\sqrt N$. Jumps and interpolation within blocks cost $O(L/\sqrt N)$, including the bounded number of incomplete blocks. Equation (5) gives predictable covariance converging uniformly to elapsed time in units of $N$ times $\operatorname{Id}/4$. The martingale functional central limit theorem gives independent Brownian increments up to $v_*$, even along arbitrary sequences of fixed prefix histories at $t$ with converging scaled positions. This statement concerns the **switched** processes before testing avoidance.

For $s=1-t/N$, write $P_s(u;R)$ for the transition into $R$ of two such coordinates started at $u=(u_0,u_1)$ and killed at equality. For $u_0<u_1$ the density on $a<b'$ is
$$
 p_s(a-u_0)p_s(b'-u_1)-p_s(b'-u_0)p_s(a-u_1),                       \tag{6}
$$
zero elsewhere, by reflecting after contact. Reverse the two coordinates for the opposite order and use zero for equal starts. For starts away from equality the no-contact test through $v_*$ is a continuity event since a Brownian difference crosses upon hitting and its first hit has no endpoint atom. For positions tending to equality the avoidance probability tends to zero, since a Brownian difference from zero takes both signs immediately and discrete gap jumps are at most one. Thus convergence of the avoided rectangle probabilities to (6), and to the product of (6) in two copies, is uniform on compact sets of scaled starting positions by subsequence extraction. The bounded mass and tightness in (3) let us integrate against the one or two prefix laws with their weights. Up to the negligible cross trigger this is the original experiment on the event of no internal contact in any tested pair.

Consequently the conditional mass over $x$, given $H$, with weight $w$, $E_t$, avoidance through $v_*$ and endpoint in $R$ at $v_*$ (centered there), differs in $L^2(H)$ by $o_\epsilon(1)$ from
$$
                    w\mathbb E[{\bf1}_{E_t}P_s(u;R)].                 \tag{7}
$$
Indeed its first moment is (7) up to $o_\epsilon(1)$ and its second moment is the square up to that error, by independence of the prefixes. Here $o_\epsilon(1)$ tends to zero for each fixed $\epsilon$.

We need only $L^1(H)$ to restore $E_N$ and the actual endpoints. After a first internal tie at $t\le v\le v_*$ the states differ by at most $2N^{40}$ off (4)'s exception. The difference at the tie is measurable from the exposed prefix. With the unused bits fresh, N3330 bounds survival to $N$ by $O(\sqrt{\ln N}\,N^{-7/20})$ there. Multiply by $w\Pr(E_t)=O_\epsilon(1)$, using the tie-time bound alone at the stopping time and charging (4)'s exceptional probability separately. For the opposite error, an avoided path aligning after $v_*$ must have terminal gap at $v_*$ close to zero on the scaled coordinates, or a large centered fluctuation on the last $N-v_*$ bits. The first cost vanishes by (6) and tightness as the strip shrinks, the second by marginal binomial tails even with weight $\sqrt N$. The same reasoning for the boundary of $R$ restores the actual endpoints.

At $t=0$ this proves (1) for displaced starts. For siblings expand (6) at $u=0$ on each side. On each fixed bounded rectangle its density on the matching half-plane is
$$
 (4/s)(u_1-u_0)(b'-a)p_s(a)p_s(b')+O(|u|^2).
$$
The error is uniform for $1/2\le s\le1$, by bounded second derivatives. Its weighted integral is $O(\sqrt\epsilon+N^{-1/2})$ by (3). The coefficient from positive initial gaps is $\mathbb E(G_t)_+\to(U+1)/2$ and the magnitude from negative gaps is $\mathbb E(-G_t)_+\to(U-1)/2$ by (2). Let $N\to\infty$ and then $\epsilon\downarrow0$. This proves (1) with its stated normalization. In both experiments the total mass after averaging $H$ is bounded and the second moments of the scaled positions on $E_N$ are bounded, by (3) at the terminal date or marginal binomials. In particular tails weighted by $1+|W_0-W_1|$ are uniformly negligible.

## 4. Transport the actual labels

Integrate in $dy/q$ over $I_q$ with multiplier $w$ on the binary discrepancy, restricting to $E_N$ by invariance. This is $A_q(h)$ in the first case and $\sqrt{N/q}\,C_q$ in the second. Rounding to whole octaves costs $O(m^{-1/2})$ even at weight $\sqrt N$. Each octave is a union of full $2^N$ blocks. On each, freeze the log density at the left endpoint, giving weight $1/(q z\ln2)$ times uniform $H,x,\theta$ with exponentially small total error. In particular the remaining range of $z$ is independent of the three low variables.

Set $P_m=Q_m/\sqrt m$ with $Q_m$ from FixedGapTriples (6). By (7) there, for each fixed low word, two forms of tags $k,k'$ at $N$ have integrated label discrepancy over $z$ at most
$$
                 C(1+|k-k'|/\sqrt m)P_m .
$$
By its refinement, if the higher form is $3^{|k-k'|}$ times the lower plus $c_*$, the bound is
$C(1+|k-k'|+\sqrt{\ln(2+|c_*|)})P_m/\sqrt m$.
Discard (4)'s exceptions at negligible cost, including any tags above $N$. Truncating the two scaled positions to $[-K,K]^2$ costs $o_{K\to\infty}(1)P_m$ by the weighted tails just proved.

Use a fixed product grid on this box with mesh $\gamma$ and $k(a)=\lfloor N/2+a\sqrt N\rfloor$. Replace the true state on each axis by the following form at its grid representative $a$:
$$
                 3^{k(a)}z+\lfloor3^{k(a)}2^{r-N}H\rfloor .          \tag{8}
$$
First use the actual tag. Dropping the low part costs at most $3^k2^{r-N}\le2^{O_K(\sqrt N)}$ in the state, plus the affine error $N^{40}$ and rounding. Then the grid changes the tag by at most $\gamma\sqrt N+1$. For the combined change $|c_*|$ is bounded by $3^{|k-k'|}(2^{O_K(\sqrt N)}+N^{40}+3)$. Thus the refined estimate costs $O_K(\gamma+o(1))P_m$ after averaging the weighted live words.

Now (8) is independent of $x$. For fixed $H,\theta$ the discrepancy at two grid representatives costs $O_K(P_m)$ over $z$. Therefore (1) replaces the empirical rectangle coefficients by the limiting ones at cost $o_{K,\gamma}(1)P_m$. This uses the absolute conditional error in (1) and requires no independence of labels and counts. Undo the grid and restore a full independent low part $x+\theta$ within each $H$ in (8), at the same refined price, and restore the original log density. On the box the resulting test is the integral in $dy/q$ of the discrepancy of
$$
       F(y+\alpha k(a)-N),\qquad F(y+\alpha k(b')-N)
$$
against $f(a,b')\,da\,db'$.

## 5. Project to the absolute gap

Translate $y$ by $\alpha\min(k(a),k(b'))-N$. On the box the new interval differs from $I_q-\mu\delta q$ by $O_K(\sqrt q)$ length at the ends. The exponent difference is within one of $\lfloor |a-b'|\sqrt N\rfloor$, costing $O_K(m^{-1/2})$ by N3330 on whole levels of the translated interval, using $Z,3Z+i$ for $i=0,1,2$. We have obtained $B_q(|a-b'|\sqrt{N/q})$.

To restore the full plane put
$$
 L_m=m^{-1/2}\left(1+\int_{m/2}^{3m}|F(y+\alpha)-F(y)|\,dy\right).
$$
Telescoping gives $B_q(u)\ll(1+u)L_m$ for $u\le c\sqrt m$ with $c>0$ small, using $I_q\subset[m,5m/2]$. For larger $u$ the same bound follows from $B_q\le1$. The discarded Gaussian tails thus cost $o_{K\to\infty}(1)L_m$.

In the displaced case the density of the positive gap $x$ from (6) is $K_1(x-e)-K_1(x+e)$. In the sibling case the antisymmetric term cancels and the density of the absolute gap is $4UxK_1(x)$. Substitute $u=x\sqrt{N/q}$ and, for siblings, multiply the answer by $\sqrt{q/N}$. This yields respectively
$$
 \int_0^\infty [K_\delta(u-h)-K_\delta(u+h)] B_q(u)\,du,\qquad
 \frac{4U}{\delta}\int_0^\infty uK_\delta(u) B_q(u)\,du .
$$
Replacing $N/q$ by $\delta$ and $d/\sqrt q$ by $h$ costs $O_{\delta,h}(m^{-1/2})$ by smoothness of the Gaussian kernels in $L^1$.

Every estimate holds uniformly in the stated $q$ range on each band. The per-band error is bounded by
$$
 O_{K,\delta,h}(m^{-1/2})+
 \big[o_{K,\gamma}(1)+O_K(\gamma)+o_{K\to\infty}(1)\big](P_m+L_m).
$$
Here the first little-oh in brackets is taken at fixed box and grid as the band grows. FixedGapTriples (4),(6) give $\sum_m(P_m+L_m)\ll M+1$. Sum, first letting the minimum band grow, then refining the grid and enlarging the box. This gives $o(M+1)$ for the sum of absolute errors even with the supremum over the indicated intervals inside each band. It gives both the required $dq/q$ integral and the dyadic specialization. These are comparison identities only. An upper bound excluding one permanent failure remains open.

## 6. Starting gaps below the square-root scale

In place of siblings take $V_0=X$, $V_1=3^d X+c_0$, with tags $0,d$ and
$$
 1\le d=o(\sqrt N),\qquad \ln(2+|c_0|)\le C(1+d).
$$
Here $d,c_0$ are integers fixed on the interval of integration. They may vary from one $q$ to another, with the little-oh uniform and $C$ fixed. Use the fair-word gap constant
$U_*=U(d,c_0)=\lim_v\mathbb E|G_v|$ and weight $w=\sqrt N/U_*$. We claim
$$
 \frac{1}{U_*}\int_{I_q}|c(3^d X+c_0)-c(X)|\,\frac{dy}{\sqrt q}
 =\frac4\delta\int_0^\infty uK_\delta(u) B_q(u)\,du
       +\text{error},                                                \tag{9}
$$
with the same summed error conclusion as in §5. In particular the normalizing constant belongs to the actual affine starts. For large $d$, $U_*/d\to1$ as shown below.

For any initial gap and offset $(g,c')$ let $D_*=1+|g|+\sqrt{\ln(2+|c'|)}$. N3330 and the gap martingale give
$$
 \Pr(E_v)\ll D_*/\sqrt v,\qquad \mathbb E G_v^2\le g^2+O(D_*\sqrt v),
 \qquad |g|\le U(g,c')\ll D_* .
$$
For the last bound use Cauchy on survival for $v\ge D_*^2$, the second moment alone for earlier $v$, and monotonicity for existence. Hence $d\le U_*\ll d$. The two centered stopped counts now have second moments $O(d\sqrt v)$. Thus $w\Pr(E_t)=O_\epsilon(1)$ and the right side of (3) becomes $O(\sqrt\epsilon+d/\sqrt N)$.

**Uniform approximation of the first absolute moment.** The affine error in (4) may start at $\exp(O(1+d))$. The square-root contraction there gives a uniformly bounded square-root expectation at all $v\ge C_1(1+d)$ for sufficiently large $C_1$. In particular (4) still holds simultaneously from $t$ through $N$ with its stated exceptional probability. For any integer $j\ge C_1(1+d)$ stop at the first tag tie at or after $j$. Up to that tie the absolute gap is a martingale, because jumps cannot skip zero. At a tie at $v$ the remaining expected absolute gap, at any later horizon, is at most
$O(1+\sqrt{\ln(2+|Z_1(v)-Z_0(v)|)})$ by the general estimate above. The difference is bounded by the sum of the two affine errors, since the slopes agree.

Only words live at $j$ need payment. For a tie in $[l,2l)$, $l=j,2j,\ldots$, which contributes a nonzero future gap, the pair is live at $l$ (including if it ties there). If both errors at that tie have magnitude at most $l^{40}$ the charge is $O(d\sqrt{\ln(2l)}/\sqrt l)$. For larger errors, summing over the $l$ possible dates costs $O(l^{-9})$ since for error size $B>l^{40}$ one has $1+\sqrt{\ln(2+B)}\ll l^{-10}\sqrt B$ and the square-root moments are bounded. Applying the stopped martingale identity first at a finite horizon and summing the bins gives
$$
        0\le U_*-\mathbb E|G_j|\ll d\sqrt{\ln(2j)}/\sqrt j .            \tag{10}
$$
Taking $j=t$ gives relative error $o(1)$. Taking $j=\lceil C_1(1+d)\rceil$ and using $\mathbb E|G_j|\le d+\sqrt j$ proves $U_*/d\to1$ as $d\to\infty$.

The two-copy proof from $t$ now applies unchanged. The true terminal intercepts may be signed. On the unlifted residue the initial absolute size is at most $3^d2^N+|c_0|$, so iteration bounds the intercepts at $N$ by $2^{3N+3}$, sufficient for FixedGapTriples (7). The tag bound in (4) includes the shift $d=o(\sqrt N)$. By (10) the coefficients in §3 are now $\mathbb E(\pm G_t)_+/U_*=(1\pm d/U_*)/2+o(1)$. Thus the conditional rectangle errors tend to zero for the possibly varying comparison density
$$
       2[\,|b'-a|+(d/U_*)(b'-a)\,]p(a)p(b').
$$
The signed term disappears against the symmetric label discrepancy. The weighted second moments at $N$ are bounded as above, so all grid and tail costs in §§4–5 apply. Multiplication by $\sqrt{q/N}$ proves (9).
