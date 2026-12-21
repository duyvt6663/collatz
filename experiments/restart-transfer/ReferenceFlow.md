# Cancellation inside the box except at one specific first site

**Conditional written proof for review under [N5401](ReferenceSign.md).** We use its inputs, the entrance argument of [W2429 §§2–4](https://research-crafter.com/p/collatz/docs/W2429), including [W2189 §§2–3](https://research-crafter.com/p/collatz/docs/W2189), the cut argument of [W2421 §2](https://research-crafter.com/p/collatz/docs/W2421) and the rotation comparison of [W2438 §§2–3](https://research-crafter.com/p/collatz/docs/W2438). We detail the extra conditioning. The ordinary unweighted two-site law by itself would not justify it.

## 1. Which pairs cancel?

Keep $a$ uniform in $[2^K,2^{K+1})$, $x_0=a$, $x_1=3a+2$, $V_i=V(x_i)$ for the W2217 first sites, $r=65536$, $e=\delta_r$, $q=\nu(r)$ and $g_i={\bf1}_{V_i=r}$. Put
$$
 \nu_*=(\nu-qe)/(1-q).
$$
Use the **original rectangle** $S$ of N5401 at $b=1/2$, evaluated on the block containing $a$, and the original progression multiplier $P=6561{\bf1}_{a\equiv5651\ (6561)}$. The result holds also with $P=1$ and any fixed interior rectangle at $0<b<1$.

Disclose any $l=o(K)$ lowest bits of $a$, meaning the residue $z=a\bmod 2^l$. Write
$$
 d_z(v,w)=\sqrt K\,\mathbb E[P{\bf1}_S{\bf1}_{a\bmod 2^l=z}{\bf1}_{(V_0,V_1)=(v,w)}],
 \quad D_z=\sum_{v,w}d_z(v,w)({\bf1}_{v=r}-{\bf1}_{w=r}).
$$
Then, with $\ell^1$ on ordered site pairs,
$$
 \boxed{\displaystyle
 \sum_z\|d_z-d_z^\top-D_z(e\otimes\nu_*-\nu_*\otimes e)\|_1\longrightarrow0 .}   \tag{1}
$$
Thus all the asymptotic imbalance goes through a **direct** encounter with $r$ as one arm's first site. In particular for the genuine N5401 date $s=5K$,
$$
 \sum_z\left|\sqrt K\,\mathbb E[P{\bf1}_S{\bf1}_{a\bmod 2^l=z}
 (1-g_0)(1-g_1)(f_s(x_0)-f_s(x_1))]\right|\longrightarrow0 .          \tag{2}
$$
The signed bit difference with multiplier $P$ is exactly the reversal count at date $s+16$. There is no enlargement or reflection of the box in (2).

The two terms with exactly one reference arm remain. In fact the full signed answer in each class is $-D_z p/(1-q)$ up to errors summable to $o(1)$ in $z$, $p=\nu(f_\infty)$. The total $\sum_z D_z$ tends to the **strictly positive** reference score $\mathbb E[X_g{\bf1}_{(Z_g(0),X_g)\in S}]$ by [PrefixCancellation §§2–4](PrefixCancellation.md) applied to the site indicator $g$ and N5401. This establishes no vanishing for that last contribution.

## 2. Carrying the box through the early cuts

We first prove the following assertion. Use an arbitrary weight $0\le w_K(z)\le1$. For each **fixed** bounded function $F(v,w)$ vanishing on the diagonal, suppose that it has mean zero on each of
$$
 e\otimes\nu_*,\qquad \nu_*\otimes e,\qquad \nu_*\otimes\nu_* .
$$
Then uniformly over such residue weights
$$
             \sqrt K\,\mathbb E[P w_K(z){\bf1}_S F(V_0,V_1)]\to0.   \tag{3}
$$
The crucial issue is retaining the same local reference counts as on the actual inputs.

Write $\alpha=\log_2 3$, $\mu=1-\alpha/2$, $R u=\{u+\alpha\}$, and $u$ for the log coordinate on $[0,1)$ with density $(\ln2)2^u$. Let $W_K(u)$ be the exact block indicator. It has at most $2^{\lfloor bK\rfloor}+1$ boundaries. Fix small $\epsilon>0$ with $b'=b+\epsilon<1$, and set
$$
 h=\lfloor b'K+K^{1/4}\rfloor ,\quad
 t\in66\mathbb Z,\quad |t-(K-h)/\mu|\le66,\quad m=K-\mu t .
$$
Choose finitely many cuts, each a multiple of 66, totaling $t$. The first length $N\sim\delta K$ uses a sufficiently small fixed $\delta>0$ with $\delta< (1-b)/4$ and $\mu\delta<(1-b)/4$. **Keep this first cut fixed as $\epsilon\downarrow0$.** The remaining cuts have sufficiently small positive limiting fractions of $K$, each below $\epsilon K/4$ in length. Such a division exists by equal splitting and bounded rounding. We may restrict to $\epsilon<(1-b)/4$.

After the first cut and then the W2421 cuts, the expectation in (3) equals, up to $o(1)$ for fixed $\epsilon$, a bounded-mass mixture independent of $u$ of
$$
 \int_0^1 W_K(u)
 F\left(V(\lfloor 2^{m+u}3^{j_0}\rfloor),
         V(\lfloor 2^{m+u}3^{j_1}\rfloor)\right)(\ln 2)2^u\,du.       \tag{4}
$$
Here $(j_0,j_1)/\sqrt K$ is tight, so any zero input may be assigned a default value. The mass bound is independent of $\epsilon$. We justify this formulation below. In particular (4) has **no remaining factor $\sqrt K$**. Replacing a block indicator by a local approximation at the original scale without paying for the rare event would be unsafe.

### The first cut with the residue information

Let $Q=6561$ (or one) and $a=Qy+r_0$ in the requested progression. Use $y=2^N Z+2^{u_0} H+x$ where in this paragraph $u_0=\lfloor\mu N-\log_2 Q\rfloor$, $0\le x<2^{u_0}$, $0\le H<2^{N-u_0}$. Discard incomplete $Z$ cells and cells meeting a block boundary. Their normalized cost including $\sqrt K$ is $O(\sqrt K Q2^{N+\lfloor bK\rfloor-K})$. Freeze $W_K$ on the remaining cells. For $l=o(K)$ the weight $w_K(z)$ depends only on $x$.

Use the two tags, initially zero and one, with one added per odd step, and $E_i$ for distinct tagged states after $i$ steps. Off $E_N$ the site pair agrees except on exponentially rare early entries by W2217 §3. The total scaled mass on $E_N$ is bounded by N3330 since $Q$ is odd. We need the following variant of W2429 (4). Given any sequence of weights, pass to a subsequence. On fixed continuity rectangles in the centered tag coordinates at $N$, scaled by $\sqrt K$, the measures
$$
 \sqrt K\,\mathbb E_x[w_K(z){\bf1}_{E_N}\delta_{\rm tags}\mid H]
$$
converge in $L^2(H)$ to a deterministic finite measure along a further subsequence. Its exact density is unnecessary.

Here are the details for this variant of W2189 §3. Up to $u_0$ the input $a$ is uniform on its low bits, since multiplication by $Q$ is odd. The scaled weighted measures of the centered positions on $E_{u_0}$ are bounded and tight and any weak subsequential limit is dominated by the unweighted continuous entrance law of W1634. The subprobability weights depend only on the exposed bits. In the second moment calculation use independent lower words and their respective weights with common $H$. The weighted initial measures are products. Conditional on the prefixes, the unused bits are still fair. The block covariance and martingale limit after $u_0$ in W2189 §3 are uniform over starting histories in the switched comparison. The extra common factor $Q$ in the slopes is odd, hence cancels in the fresh-bit comparison. At an equal tag $j$ the cross-copy guard uses $\theta=Q3^j2^{-i}$ at date $i$. For $u_0\le i\le N-N^{.7}$ off the exceptional words of that proof, $\theta\le1$ and
$$
           \log_2(2^{u_0}\theta)=\mu(N-i)+O(\sqrt{N\ln N})
                                    \ge \lceil(\ln N)^2\rceil .
$$
Thus the same count of possible second lower words works, as also in [W2508 §2](https://research-crafter.com/p/collatz/docs/W2508). All exceptional-event bounds for the two copies, including restoring actual survival after the switch, hold by domination since $0\le w_K(z_1)w_K(z_2)\le1$. The limiting paths starting from the weighted law have no initial tie. The Brownian avoidance test has null boundary, so the two terminal sublaws factor as in W2189. The first moment has the same one-copy limit by the same argument with a single prefix. This proves the asserted conditional $L^2$ convergence, without any normalization by a possibly tiny weight.

Now apply the fixed-mesh comparison in W2429 §3. The omitted $Qx$ has image size $2^{O(\sqrt K)}$ on bounded tag boxes by the choice of $u_0$. The unused quotient $Z$ has odd slope $Q3^j$ on each arm. Equal-slope alignment, the single-exponent price and the affine-error exclusions therefore work as there. The scaled actual-site truncation charge and the ordinary reference-site truncation charge are bounded by the unrestricted estimates times the fixed $Q$. Importantly, the $Z$ averages in those **upper bounds** may drop $W_K$ by domination. After meshing, $W_K$ is frozen on $Z$ cells and stays in the bounded integrand when applying conditional convergence over $H$. Restore the entire discarded low part and also a continuous fractional part of length $Q$ as in W2429. This extra bounded change of input incurs the same alignment price. In log coordinates the restored input is now continuous uniform on the original octave, with density $(\ln2)2^u$. Thus after the first cut we have the asserted independent mixture with height $K-\mu N$ and the unchanged $W_K$.

### The subsequent cuts

Use W2421 §2 on the surviving pair of exponents. At each stage the current height is at least $h-O(1)$. For bounded normalized exponents, translating the smaller exponent as there changes this height by $O(\sqrt K)$. With cut length $n\le\epsilon K/4$, the union of complete quotient cells meeting a block boundary has mass
$$
              O(2^{bK+n-h+O(\sqrt K)})=o(1).
$$
On all other cells the mask is constant. Every alignment bound still holds by domination, and the conditional comparison in the low word may again retain this weight. This justifies each step with $W_K$ present. Iterate a fixed number of times for fixed $\epsilon$, as in W2421 §3. For rigor one may round on a fixed mesh at each cut before passing to the limit, or integrate each limiting vector and apply bounded convergence at the next cut. Boundary errors use the masks only through their upper bound. Tightness and bounded total mass follow from the first cut and the subsequent coalescing transition laws. This proves (4) on a further subsequence of every sequence.

## 3. Resolving the box jointly with the two marks

Write $G_j(u)=g(\lfloor2^{j+u}\rfloor)$ as a periodic function and use $S_w$ for circular forward averaging of width $w=2^{-b'K}$. Let
$$
       Y_K=S_wG_K,\qquad
       L_K=\frac{\sqrt K}{\mu n}(Y_K-Y_K\circ R^n),
       \qquad n=\lfloor v\sqrt K\rfloor,\quad v>0 .
$$
In (4) we may replace the two block coordinates defining $W_K$ by $(Y_K,L_K)$ at a cost tending to zero as $K\to\infty$, $v\downarrow0$, $\epsilon\downarrow0$, in that order. Indeed the ordinary block means and the finer sliding means have limiting squared distance given by the difference of their cumulative energies at $b'$ and $b$, as in N5401 §3. This applies both to the value and to the scaled derivative. For the latter N5401 §2 bounds the further finite-difference cost by $O(v)+o(1)$ in $L^2$ at fixed $b'$. The boundary probabilities are controlled by the atomless marginals in N5401 §4. More explicitly, first approximate the box by a continuous function with small boundary strips, then take the limits above, and finally send the strip widths to zero. The uniform mass bound in (4) suffices for all these replacements.

For fixed $\epsilon,v$, a continuous approximation on the bounded range can be uniformly approximated by polynomials in $Y_K,Y_K\circ R^n$. By [W2472 §2 (5)](https://research-crafter.com/p/collatz/docs/W2472), in each monomial we may replace each factor with
$$
             \mathbb E_B\,G_h(R^{B+s}u),\qquad s=0\ \text{or}\ n ,
$$
using independent stopped upward counts $B$ in the factors. The $L^2$ errors remain negligible against the bounded pair test. By W2430 §3 these exponents are tight after subtracting $t/2=(K-h)/(2\mu)+O(1)$ and dividing by $\sqrt K$.

The pair observations themselves may use $V(\lfloor2^{h+R^{t/2+k_i}u}\rfloor)$ where $k_i=\operatorname{round}(j_i/\mu)$. To see the phase exactly, $m=K-t+\alpha t/2$, so $m+u$ equals $h+R^{t/2}u$ up to a bounded integer since $m-h=O(1)$. A bounded integer shift of height costs $o(1)$ in the site by the one-unit comparison in W2438 §3, also at the translated heights $h+O(\sqrt K)$. For the remaining shift $\alpha j_i$, write $d=\lfloor\alpha j_i\rfloor$. Up to a bounded unit shift the site is at height $h+d$ rotated by $j_i$ from the common base. For $d\ge0$ use W2438 §3's short-height comparison from $h+d$ to $h$, adding $\lfloor d/(2\mu)\rfloor$ rotations at $o(1)$ cost. For negative $d$ apply the same comparison from $h$ down to $h+d$ with the inverse rotation of size $\lfloor -d/(2\mu)\rfloor$. This is legitimate by change of variable in the integrated error, since the density stays bounded. The resulting index is $j_i+d/(2\mu)+O(1)=j_i/\mu+O(1)$. The bounded difference costs $o(1)$ by the one-rotation estimate. The comparison can be used for the complete site or just any fixed finite set of site indicators, by tightness.

All factors now share one height and one base with rotation indices differing by $O(\sqrt K)$ on any fixed box of their scaled indices. Rotate away $t/2$. The translates of the starting density are compact in $L^1$, so W2438 (4) applies along every converging subsequence of normalized indices and densities, approximating the limiting density by bounded Lipschitz densities. The limit gives a common coalescing partition with independent site labels of law $\nu$ on its distinct parts. Conditional on this partition and all the reference bits on it, the extra polynomial factors are known. If the two pair positions have joined, $F$ vanishes. Otherwise their labels are independent, each with law $e$ or $\nu_*$ according to its reference bit. All four possibilities have conditional mean zero for $F$. Thus the limit of each monomial paired with $F$ is zero. This holds uniformly on compact sets of scaled indices by the subsequence argument. Removing the tails and then the approximations proves (3).

## 4. Total variation and true clocks

Let $J$ be any bounded antisymmetric matrix on sites, and set $c_J=\sum_v \nu_*(v)J(r,v)$. The matrix
$$
 F(v,w)=J(v,w)-c_J({\bf1}_{v=r}-{\bf1}_{w=r})
$$
satisfies (3)'s hypotheses. Apply (3) first to each fixed antisymmetric matrix unit. Choosing weights that separate positive and negative errors over $z$ shows convergence after summing the absolute errors over $z$ for each fixed pair. Off the diagonal the scaled original pair measures are uniformly tight on sites, by W2429 (3) and domination by the fixed multiplier 6561. Indeed distinct sites imply distinct records. The diagonal vanishes in the antisymmetrization, and $\sum_z |D_z|=O(1)$ by the same bound. Truncate both sites to a fixed finite set and then enlarge it to obtain (1).

For the signed counts use $c(v)=f_\infty(v)$. The scaled absolute difference between the true signed observation and $c(V_0)-c(V_1)$ costs $o(1)$ by [OneOctave §5](OneOctave.md#5-one-prescribed-late-date-with-uniformly-bounded-weights). This remains true on any restricted subset with the fixed multiplier, including after summing over the residue partition. Apply (1) to $c(v)-c(w)$ with or without the two reference exclusions to get (2) and the stated full score. All of these comparisons are conditional on the cited analytic estimates. In particular (1) leaves the possibility of a positive mass $p$ entirely open.

[The exact replay](check_reference_flow.py) checks the conditional imbalance formula on every partition of a pair and three probes with an illustrative three-site law. It also checks low-word slopes and genuine signed observations. It does not test the asymptotic comparisons.

## 5. More than 97.5 percent cancels even on the remaining pairs

For the original rectangle and $b=1/2$ set
$$
 B=\sqrt K\,\mathbb E[P{\bf1}_S(f_s(x_0)-f_s(x_1))],\qquad
 A=\sqrt K\,\mathbb E[P{\bf1}_S|g_0-g_1|\,|f_s(x_0)-f_s(x_1)|].
$$
Then under the same inputs
$$
             \lim A\ \ge\ 0.80\,\frac{p}{1-q}\Pr(\mathcal S),\qquad
             \left|\lim B\right|\le 0.02\,\frac{p}{1-q}\Pr(\mathcal S), \tag{5}
$$
where $\mathcal S$ is N5401's limiting box event. The first numerical lower coefficient may be increased strictly. Thus if a failure exists, the limiting signed magnitude is **less than $1/40$** of the unsigned mass even on pairs with one arm at the reference. Both orientations on pairs **off** the reference also have strictly positive equal limiting mass under a failure. These are leading-order comparisons, with no decay rate.

Here are details of the joint law needed for (5). Use $w_K=1$ in §2. Then the first cut has exactly the limiting entrance measure $M_\delta$ of W2429 (4), since the $N$ low bits are fair under the odd multiplier. In the original $\sqrt K$ units, at each subsequent cut drop a pair once it joins, as all tests in question vanish on the diagonal. W2429 §4's killed Brownian convolution gives $M_{(1-b')/\mu}$ at the final cut. Indeed total elapsed time divided by $K$ tends to $(1-b')/\mu$. The restored starts in (4) have exponents $j_i$ with $j_i/\sqrt K$ given by these positions. In §3 the resulting rotation lags centered at $t/2$ are $j_i/\mu+O(1)$. Thus in the unit-variance Brownian coordinates of N5401 the two positions are these entrance positions multiplied by $2\sqrt{\mu/b'}$. The probes in the same joint law give exactly N5401's Gaussian integrals, since the stopped counts center at $(K-h)/(2\mu)=t/2+O(1)$. The finite-difference argument of N5401 §2 now gives the joint box and site law as $v\downarrow0$. Finally let $b'\downarrow b$. The Gaussian integrals and derivatives are continuous in this parameter by dominated convergence. For the two marked positions one may equivalently integrate against the scaled entrance densities, continuous in $L^1$ with this parameter. As before the limiting box boundaries are null. These steps justify using the same coalescing system for both the box and the two marked positions.

Explicitly, set $s_0=(1-b)/\mu$, $a_b=\sqrt{(1-b)/b}$ and let $X,Y$ be independent standard normal variables independent of the labeled system. Evaluate the two first-site marks at the coalescing starts $a_b X,a_b Y$. For any bounded site-pair test zero on the diagonal its scaled integral on the box tends to the expectation of this test times
$$
         {\bf1}_{\mathcal S}\,\frac{U|Y-X|+(Y-X)}{\sqrt{s_0}},
$$
by W2429's formula for $M_{s_0}$. Here $U\ge1$ by nonnegativity of that measure. Write $G(X)=\xi_g(a_bX)$ and $z=\mathbb E_X G(X)=Z_g(0)$. On a reference mismatch the other mark has failure probability $p/(1-q)$ conditional on the system and all reference bits. Swapping $X,Y$ cancels the antisymmetric kernel term for the unsigned test. This gives
$$
       \lim A=\frac{p}{1-q}\frac{U}{\sqrt{s_0}}\,
       \mathbb E\left[{\bf1}_{\mathcal S}|X-Y|\,|G(X)-G(Y)|\right].
$$
For the off-reference claim, almost surely infinitely many distinct cells of positive length have nonreference marks, by the same countable marking argument as in N5401 §4. Conditional on the system and reference bits, choose two such cells in increasing order. The kernel is positive on the corresponding ordered product. Either assignment of exactly one failure has probability $(p/(1-q))(1-p/(1-q))>0$ under a failure, since another successful eligible site exists, for example $40960$. The two contributions are equal by (2).

To bound the displayed expectation, condition on the reference field and put $D=|X-Y|$, $h=G-z$. Then
$$
 \mathbb E_{X,Y}[D h(X)h(Y)]
 =-2\int_{\mathbb R}(\mathbb E_X[h(X){\bf1}_{X\le t}])^2\,dt\le0
$$
by expressing distance as the integral of the indicator of separation by $t$. Also $|\mathbb E_{X,Y}[Dh(X)]|\le\sqrt{(2-4/\pi)z(1-z)}\le1/2$ by centering $D$ and Cauchy. Expanding the binary mismatch gives
$$
 \mathbb E_{X,Y}[D|G(X)-G(Y)|]
 \ge 2z(1-z)\frac2{\sqrt\pi}-|1-2z|>0.54
$$
on the box. There $|z-1/2|<0.01$. Since $1/\sqrt{s_0}=\sqrt{2\mu}>\sqrt{0.4}$ at $b=1/2$, the lower coefficient exceeds $0.54\sqrt{0.4}\,U>0.34 U$. The [exact lower certificate](FirstTie.md#5-a-finite-lower-bound-for-the-mean-absolute-gap) gives $U>2.357$, so this exceeds $0.80$. N5401 (5) gives the signed bound from $X_g<0.02$. This establishes (5). A constant fractional cancellation cannot on its own force the required zero.

## 6. On the surviving population the kernel loses its free constant

Let $\sigma$ be the first count tie of [FirstTie](FirstTie.md). If the observations in §5 additionally require $\sigma>K$, the same limiting kernel works with $U$ replaced by exactly one. Thus on paths with a tie by $K$ every antisymmetric site test cancels. On paths without a tie the signed answer is unchanged, while every symmetric site test vanishing on the diagonal retains exactly the factor $1/U$ in its limit. In particular, under a failure the limiting fraction of the unsigned direct mismatch count without a tie is
$$
                 1/U<1000/2357 .
$$
The signed magnitude on this smaller population is still less than $1/17$ of its own unsigned direct mismatch limit, using $0.34$ in place of $0.80$.

**Proof.** Fix $j$ and first impose only $\sigma>j$. This is an allowed prefix weight in §2. By W1634 (2) restarted after each surviving $j$-bit prefix, the first entrance measure has the same form with coefficients
$$
   U_j=\mathbb E[{\bf1}_{\sigma>j}U(G_j,C_j)]\to1,\qquad
   \mathbb E[{\bf1}_{\sigma>j}G_j]=1 ,
$$
as proved in FirstTie §4. The first expectation uses fair low bits, since multiplication by the fixed odd stride permutes every binary period. The conditional comparison over $H$ gives this same law by its first moment. The killed convolution and the rest of §5 are linear in the two coefficients, giving the claimed replacement as $j\to\infty$.

To extend the restriction through $K$, first consider $E_K$ and $j<\sigma\le K$. On $|G_K|>\eta\sqrt K$ the scaled mass is at most $(U_j-1)/\eta$ by the stopped moment argument of FirstTie §4. On the remaining part W1634 (1)–(2) gives a scaled upper tending to zero as $\eta\downarrow0$, including live zero gaps. The fixed multiplier costs at most 6561. Off $E_K$ the genuine differences vanish at the deadline. Unequal sites after alignment by $K$ require a site by $K$ on one arm. Entries through the first cut $N$ are exponentially rare, and on $E_N$ the scaled entry dates are tight at $K/\mu+O_{\Pr}(\sqrt K)$ by W2217 (3), making entry by $K$ negligible. If the pair aligned by $N$ before either entry, the sites already agree. These bounds justify the extension for site tests as well.

## 7. A conditional proportion on the original progression

For the same $P,S$ one has
$$
 \sqrt K\,\mathbb E[P{\bf1}_S{\bf1}_{\sigma>K}]
          \longrightarrow \frac{2}{\sqrt\pi}\Pr(\mathcal S).
$$
Here a separate argument is needed since this test does not vanish on identical site labels. Apply the **count comparison only** from the first cut of §2 at length $K$, with $u_0=\lfloor\mu K-\log_2 Q\rfloor$, $Q=6561$. This uses W2189 (3), a full-period count comparison at arbitrary large integer length. No integer-site transport or further cuts are used. Write $a=Qy+r_0$ with $0\le y<2^K$ and select the subinterval giving the required octave. Its endpoints and the block boundaries affect at most $O(2^{\lfloor K/2\rfloor+u_0})$ values of $y$, negligible even after scaling. On other cells the octave and box indicators depend only on the high quotient $H$. Their weighted mass with factor $Q$ tends to $\Pr(\mathcal S)$ by ordinary progression rounding on each block.

For fixed $j$, take the low-word weight $\mathbf1_{\sigma>j}$ and the terminal test $G_K>0$. The conditional $L^2(H)$ comparison of §2 gives limiting scaled mass $(U_j+1)/\sqrt\pi$ independent of $H$, using W1634 (2) as in §6. The half-plane test follows by rectangle approximation since the limiting measure gives zero mass to ties and has vanishing tails. We may therefore multiply by the bounded high-quotient mask. The error in extending the restriction to $\sigma>K$ tends to zero as in §6, since $G_K>0$ already implies $E_K$. Let $j\to\infty$ to obtain the display.

Combining this with FirstTie (4) gives a test involving **only a difference of two proportions**. Select starts in N5401's original progression and box with $G_i>0$ for every $1\le i\le K$. On this population, at the original date $5K+16$,
$$
 \Pr(101\mid\text{selected})-\Pr(010\mid\text{selected})
    \longrightarrow
 \frac{\sqrt\pi\,p}{2(1-q)}\,
       \mathbb E[X_g\mid\mathcal S].
$$
The last conditional mean lies strictly between $.01$ and $.02$. The missing statement is that this difference has nonpositive lower limit. The exact cancellation of tied pairs and the constant percentage bound do not prove it.
