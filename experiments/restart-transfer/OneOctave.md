# Testing a signed reversal on a single octave

**Conditional proof for review under [N5249](SignedReversals.md).** We give two reductions. One uses an arbitrarily small fixed rectangle of the single-level spectrum in [W2430](https://research-crafter.com/p/collatz/docs/W2430). Its calibration is an ordinary **successful** site. The other recovers the same limiting sum as N5249 and retains rejection of fixed false assignments using [W2394](https://research-crafter.com/p/collatz/docs/W2394). In each case the only reversals read are those from **one octave of parents** in the fixed class. We use the cited project results with their inputs. Neither upper bound excluding a failure has been proved.

## 1. A formula on one level

Write $\alpha=\log_2 3$, $e(t)=e^{2\pi i t}$ and $Ru=\{u+\alpha\}$ on $[0,1)$. At height $K$, a large positive integer, let
$$
 Y=\lfloor2^{K+u}\rfloor,\qquad
 B_K(u)=6561\,\mathbf1_{Y\equiv5651\ (6561)}B_f(Y),
$$
using the sign of [N5249 §1](SignedReversals.md#1-observable) on the corresponding triple. Start with the true permanent labels $f=c$. Define
$$
 Z_K(u)=B_K(u)-\frac{\lfloor u+\alpha\rfloor}{2}B_K(Ru),
 \qquad F_K(u)=f(Y),\qquad L=\lfloor K^{19/20}\rfloor .
$$
Hats denote coefficients on the unit period with negative exponent. We claim
$$
 \left(\sum_{|m|\le2^{K-2L}}
 |\widehat Z_K(m)-(1-e(m\alpha))\widehat F_K(m)|^2\right)^{1/2}
                         \ll L^{-1}.                                  \tag{1}
$$
The floor is either one or two. Its placement accounts for the wrap on the log circle.

We also use (1) on static binary assignments $f=g\circ V$ for [W2217](https://research-crafter.com/p/collatz/docs/W2217) sites with the slopes specified below. For a true finite label $f=f_s$, indicating no hit of $\{1,2\}$ through date $s\ge2K$, read the **triple at date $s+16$** as in N5249. In this case the right side of (1) has the extra term
$$
 C\|f_s(\lfloor 2^{K+\alpha+u}\rfloor)
       -f_{s+2}(\lfloor 2^{K+\alpha+u}\rfloor)\|_{L^2(du)}.           \tag{2}
$$
All assertions are uniform in these choices. In a time average of genuine labels the extra cost is (2) applied to the average itself.

### Proof

For real $y$ put $H_s(y)$ equal to the forward mean of $f_s(\lfloor2^y\rfloor)$ over an interval of log length $w=2^{-K+L}$. Static labels use a constant schedule. For the proof on sites first replace them by the labels at the first site through $2^{K/3}$, default zero on nonentry. This is invariant above $2^{K/3}$. By W2217 §2 the replacement affects exponentially small mass on each relevant unit interval at the final observations, including the three fixed affine samples by bounded multiplicity and comparable heights. Parseval absorbs this replacement in (1).

For $|y-K|\le L/4$ the ordinary intervals have length at least a constant times $2^{3L/4}$. The [N3169 progression comparison](TriplingBalance.md#a-uniform-single-progression-estimate) gives
$$
  H_{s+1}(y+1)=\tfrac12[H_s(y)+H_s(y+\alpha)]+O(K^{-8}).
$$
Indeed split the children into evens and odds, leaving one progression of stride three on the tripled interval. The same calculation using the 16-step certificate gives
$$
    S_w B_K(u)=H_s(K+u)-H_s(K+u+\alpha)+O(K^{-8}),                   \tag{3}
$$
where $S_w$ is forward averaging, extending the definition of $B_K$ along the line for the last interval. This uses strides $3^8,3^9$ for the two terms and the same multiplier $3^8$ for both with the tripled harmonic weight. For these relative estimates use $\lfloor L/100\rfloor$ odd updates and subintervals of length at least the original length times $K^{-12}$ in the proof of the progression comparison. The word and endpoint errors are exponentially small in $L$. Take polynomial accuracy at least 14 there, cover shorter pieces trivially and use partial summation. For finite dates the initial halvings and total gap count are retained as in N5249 §2. Halving alone keeps every tested state above the cutoff during the short comparisons. The same holds with the date reduced by $O(L)$.

Iterate the recursion backwards for $h=\lfloor L/100\rfloor$ steps. Near height $K$ this writes $H_s(y)$ as the mean of $H_{s-h}(y-h+\alpha j)$ for a fair binomial $j$ of length $h$, to error $O(hK^{-8})$. The binomial mass has second difference of absolute sum $O(1/h)$ by splitting into two comparable binomials and using the peak bound on each first difference. Thus
$$
 H_s(y+2\alpha)-2H_s(y+\alpha)+H_s(y)=O(1/L)
$$
on all the bounded translates needed here. Iterating the recursion forward once or twice gives, for $d=1,2$,
$$
 H_{s+d}(y+d)=H_s(y)-\tfrac d2[H_s(y)-H_s(y+\alpha)]+O(1/L).
$$
For permanent labels one also has the useful pointwise comparison of **smoothed** reversals
$$
                   S_w B_K(Ru)=S_w B_K(u)+O(1/L).
$$
In fact $D(y)=H_\infty(y)-H_\infty(y+\alpha)$ satisfies $D(y+\alpha)-D(y)=O(1/L)$ by the second difference bound, and $D(y+1)-D(y)=O(1/L)$ by the recursion applied at $y$ and $y+\alpha$. Since $K+Ru=K+u+\alpha-\lfloor u+\alpha\rfloor$, (3) gives the comparison with the stated forward averaging on the line. This argument applies to the truncated invariant site labels as well. For a general finite date one must retain the time shift.

Use $y=K+Ru$ and $d=\lfloor u+\alpha\rfloor$, so $y+d=K+u+\alpha$. Substitution in (3) now gives (1) with smoothed functions, up to the change from $s$ to $s+d$ at $K+u+\alpha$. Monotonicity bounds this change by the smoothed two-date difference in (2). Its norm costs (2) plus $O(\sqrt w)$ by Jensen and boundedness at the end. This argument is linear before taking the error bounds and also applies to time averages.

Finally on each of the two wrap intervals, replacing forward averages of a bounded function by that function against any trigonometric polynomial of degree $D$ and unit $L^2$ norm costs $O(wD+\sqrt w)$. Move the shifts to the polynomial, use its derivative norm at most $2\pi D$, and use Cauchy on the two end strips. This holds on the rotated intervals too. At $D=2^{K-2L}$ duality gives negligible error in joint coefficient norm. Since the rotation has multiplier $e(m\alpha)$, (1) follows.

## 2. A test using one successful reference site

Use W2217 with $K_0=65536$, $\theta=.6309$ and let
$$
 G_K(u)=\mathbf1_{V(Y)=65536},\qquad
 q=\nu(65536),\qquad p=\nu(\{v:c(v)=1\}),
$$
where $\nu$ is the law in [W2369](https://research-crafter.com/p/collatz/docs/W2369). Then $q>0$. Fix any $0<a<b<1$ and $0<d<D<\infty$. Retain just
$$
  \mathcal R_K=\{m\ne0:a<\log_2|m|/K<b,\quad d<\sqrt K\|m\alpha\|<D\},
$$
where $\|\cdot\|$ is distance to the nearest integer. Write $C_{a,b,d,D}>0$ for the mass of this rectangle with **both** signs of the phase under the probability law in [W2430 (1)](https://research-crafter.com/p/collatz/docs/W2430) with period one. Explicitly, the first variable has density $1/(\pi\sqrt{y(1-y)})$ on $(0,1)$, and conditionally the second has centered normal law of variance $(1-\alpha/2)^3/(2\pi^2(1-y))$. For permanent labels
$$
 \boxed{\displaystyle
 -\sum_{m\in\mathcal R_K}
       \frac{\widehat Z_K(m)\overline{\widehat G_K(m)}}{1-e(m\alpha)}
          \longrightarrow C_{a,b,d,D}\,p q .}                         \tag{4}
$$
The sum is real by conjugacy. Its multiplier costs at most $\sqrt K/(4d)$, so (1) allows replacement of the quotient by $\widehat F_K$ at total error $o(1)$. Now the two site bits $c$ and $\mathbf1_{65536}$ are disjoint since $65536$ reaches one. Apply W2430 separately to both and to their union. Subtracting the first two energies from the third gives twice the real cross term, with coefficient
$$
       (p+q)(1-p-q)-p(1-p)-q(1-q)=-2pq .
$$
The rectangle has boundary of limiting mass zero.

One permanent failure implies $p>0$. Follow its path to a unit by removing factors of two and taking an odd step if necessary. If the resulting failed unit is not an eligible site, double it until above $K_0$, taking at least one doubling. Its first site on this enlarged path has the same outcome. Every state is a unit, and a first entry from above $K_0$ is strictly above $K_0/2$ by halving. W2369 gives positive weight to each such site. Thus decay of (4) along any unbounded sequence would exclude every failure. Even $b$ arbitrarily small and fixed suffices. The frequencies remain exponential in $K$. This reference alone does not reject arbitrary finite changes of the site labels.

## 3. Recovering the same sum as N5249

Use instead the site system and parameters of W2394 §1, with $n=\ln K$ in its definitions of $R,r,h$ and groups. Only those definitions and the site lists of W2394 §2 are needed here, with any fixed $A>0$ and sufficiently small fixed $\lambda>0$. Put
$$
 \mathcal S_K=\{m:1\le |m|\le2^{K-2L},\ \|m\alpha\|>K^{-.88}\},
 \qquad Y_K=\left(\frac{\widehat Z_K(m)}{1-e(m\alpha)}\right)_{m\in\mathcal S_K}.
$$
For the permanent and static cases (1) recovers the corresponding coefficients of $F_K$ in $\ell^2$ to $O(K^{-.07})$. We describe a real linear test of $Y_K$ with limit
$$
                             Q=\sum_{3\nmid v}c(v)/v^2 .                \tag{5}
$$
Here the sum is over positive integers.

For $M=(\ln K)^D$ with $D$ sufficiently large, let $E_M$ consist of sites $v\le M$ above $K_0/2$ and prime to three. Calibrate by the finite map
$$
    g\mapsto (\widehat{g\circ V}_K(m))_{m\in\mathcal S_K},
$$
on labels supported in $E_M$, zero elsewhere. The coefficients are of the log profile $g(V(Y))$. Orthogonally project onto its real range, invert and take the class modulo constants with norm
$\inf_z (\sum_{v\in E_M}|g(v)-z|^2/v)^{1/2}$. This decoder has bounded norm uniformly for large $K$.

To see this, use [W2386 §2 (3)](https://research-crafter.com/p/collatz/docs/W2386), which supplies the variance lower for the chosen fixed slope, in terms of the full quotient variance $V_g$ on all eligible sites. For $\|g\|_\infty\le1$ the omitted nonzero frequencies have norm smaller than every fixed inverse power of $\ln K$.

* At the small phases use [W2346 (1)](https://research-crafter.com/p/collatz/docs/W2346) with $.88>133/153$, extended from indicator assignments by integrating level sets. This uses its arbitrary fixed W2217 slope version as in W2386 §3.
* At high frequencies average translations from zero to $2^{-K+3L}$. Away from the wrap each integer offset is $O(2^{3L})$ with conditional probability $O(2^{-3L})$. For each fixed offset use N3330 on $\lfloor K/4\rfloor$ low bits after truncating first sites at $2^{K/3}$ as in §1. The integrated mean squared cost is $O(\sqrt{L/K})$ by coalescence, with negligible end errors. The averaged Parseval multiplier is bounded below on $|m|>2^{K-2L}$.

On the specified finite support $\|g\|_\infty^2\ll M V_g$ by comparing a maximizer with an eligible zero outside the support of size $O(M)$, as in W2386 §5. Taking the inverse-log power sufficiently large proves the claimed stability. For any bounded static assignment of modulus at most one, deleting sites outside $E_M$ costs $O(M^{-\gamma/2})$ in profile norm by W2217 §2 and W2386 §2, including the exponentially rare ineligible sites. Here $\gamma=1-H_2(\theta)>0$.

Apply W2394 §4's $l_p$ to this decoded class, with $p=(r,w,e)$ in that note. Its norm is $O(2^{h/2})=O(n^{A\lambda})$. Choose $D>2A+2$ with $D\gamma>2A\lambda+2$. All lists are inside $E_M$ and the total reconstruction error is $o(1)$ uniformly in $p$. On the actual permanent labels each site in the selected list for a unit $v\le r$ reaches $v$ within $20r$ steps, and the reference reaches one. Thus $l_p$ on these labels is $\sum_{v\le r,3\nmid v}c(v)/v^2$, giving (5). On any binary site assignment constant off the sites below $2^R$ the list comparison is zero, so these reconstructed signed tests give $o(1)$ instead. The norm before inversion of the angular multiplier can grow as $O(K^{.88}(\ln K)^{A\lambda})$ on the reversal input. We gain a single observation level at the price of sensitivity.

## 4. Actual finite deadlines

Take $t\ge 2K$ and either of the following prescriptions.

* Average the signed observations over $s=t,\ldots,t+K^2-1$. The clock cost (2) for this average is $O(K^{-2})$ by telescoping. In replacing $F_K$ by the average of $f_s(V(Y))$, the uniform cost is $O(K^{-1})$ since the first site date is $O(K)$ deterministically by W2217 §2 and no earlier hit is possible. Any averaging length $\lceil K^{1+\eta}\rceil$ with fixed $\eta>0$ works as well.
* One common date $s$ in the same length-$K^2$ interval suffices. Select it by minimizing
$$
 K^{1.76}\|f_s(\lfloor 2^{K+\alpha+u}\rfloor)-f_{s+2}(\lfloor 2^{K+\alpha+u}\rfloor)\|_2^2
  +\|f_s(Y)-f_s(V(Y))\|_2^2 .
$$
The mean of this expression is $O(K^{-.24}+K^{-1})$ by monotonicity and the same deterministic entry bound, since differences of bits equal their squares in absolute value. Thus the chosen date gives power-saving errors after inversion in both tests. This selection uses other finite label evaluations in addition to the measured triples.

In either case (4) holds because for every fixed site the finite labels at these dates converge to its permanent label. The site tail is uniformly small by W2217 §2. For (5) the decoder recovers the chosen or averaged site assignment up to the same vanishing error after applying $l_p$. For every fixed unit target the finite labels on its list agree with the permanent value eventually since the path to the target costs at most $20r$ steps and $t\ge2K$. The remaining tail in (5) is summable. These observations prove both limits with finite data. They do not provide decay of either measured signed sum.

## 5. One prescribed late date with uniformly bounded weights

There is a stronger finite version of §2. Smooth the rectangle by fixed nonnegative smooth functions $\phi(y),\psi(x)$ of compact support inside $(a,b)$ and $\{d<|x|<D\}$, each nonzero and $\psi$ even. Use centered fractional parts $\langle\cdot\rangle$. Define the Fourier multiplier $A_K$ with value zero at zero and
$$
    \phi(\log_2|m|/K)\,
    \frac{\psi(\sqrt K\langle m\alpha\rangle)}{\sqrt K(1-e(m\alpha))}
$$
on the remaining integers. Let $W_K=A_K^*G_K$ using the **same known successful site** as in §2. Put
$$
    w_K(u)=-W_K(u)+\tfrac12\lfloor R^{-1}u+\alpha\rfloor\,W_K(R^{-1}u).
$$
These are real weights of uniformly bounded size, determined without knowledge of permanent outcomes. For **every** integer sequence with
$(s-K/(1-\alpha/2))/\sqrt K\to+\infty$, for example $s=5K$, read the three labels at date $s+16$ on the one class. Then
$$
  \boxed{\displaystyle
       \sqrt K\int_0^1 w_K(u)B_K(u)\,du\ \longrightarrow                     p q\, C_{\phi,\psi},}                           \tag{6}
$$
where $C_{\phi,\psi}>0$ is the integral of $\phi(y)\psi(x)$ against the same probability law used in (4). Thus an $o(K^{-1/2})$ bound for just one of these explicit integrals along a subsequence would suffice. No search for a suitable date is needed here. The integral is a finite weighted sum over the parents, since the weights can be integrated on each parent interval.

**Proof.** For permanent labels this is the proof of (4) with the smooth weight. Moving $A_K$ to the reference and changing variables in the rotated term gives exactly $w_K$.

The angular factor on the circle, as a function of $z=\langle m\alpha\rangle$, has integral of its absolute value $O(K^{-1/2})$ and integral of its absolute second derivative $O(\sqrt K)$ by rescaling away from zero. Its Fourier coefficients at $j\ne0$ are $O(\min(K^{-1/2},\sqrt K/j^2))$, hence sum absolutely with bounded norm including the constant. Evaluating at $m\alpha$ makes its operator a sum of rotations with these coefficients. For the physical factor put $a_0=0$, $a_m=\phi(\log_2 m/K)$ for $m\ge1$. The even multiplier is a sum of Fejér averages of order $m$ with coefficients $(m+1)(a_m-2a_{m+1}+a_{m+2})$, by telescoping. The sum of their absolute values is bounded since the second differences are $O(1/(K m^2))$ on the enlarged support $2^{aK}-2\le m\le 2^{bK}$ for large $K$. Fejér averages have norm one on bounded functions. Both bounds also apply to the adjoints, proving $\|w_K\|_\infty\ll1$.

For the clock comparison apply [W2217 §3 (3)](https://research-crafter.com/p/collatz/docs/W2217) to the two starts $Y,3Y+2$. Formula (1) of N5249 identifies the signed triple exactly with their signed disagreement. After a small fixed linear cut the aligned rows have identical sites and dates except for exponentially rare early site visits. Their two signed disagreements at $s$ and infinity both vanish. On the unaligned rows W2217 gives a common discard $O(K^{-4})$ for each arm, mass $O(1/(v\sqrt K))$ for any first site $v$ there, and mass $O(e^{-c_1 z^2}/\sqrt K)$ on site entry dates outside $K/(1-\alpha/2)\pm z\sqrt K$ for fixed $z>0$. Use bounded density for the log law and the factor $6561$ for restriction to the one class. Sites above any fixed $M$ cost $O(M^{-\gamma}/\sqrt K)$ by the summable site tail. For the remaining finite set every successful site has bounded remaining time, so on the retained date range the finite and permanent outcomes agree eventually. Letting $z,M$ increase proves that the two signed observables differ in $L^1$ by $o(K^{-1/2})$. Bounded weights transfer (6).

The same live-row estimate without cancellation gives only $O(K^{-1/2})$ for the integral in (6). The needed extra cancellation is open.
