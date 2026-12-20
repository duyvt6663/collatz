# The critical exponent for the full inverse row

**Written proof for independent review.** The full row in [N2782](https://research-crafter.com/p/collatz/map?step=N2782) has a transition at $p=0.9786268046\ldots$. Its $p$-moment converges, and every smaller positive moment grows exponentially. The transition determines the best possible power of the uniform input cutoff in [N3084](https://research-crafter.com/p/collatz/map?step=N3084). The lower bounds here come from starts growing exponentially with the date. They do not establish positive or zero escape mass. The extra comparisons between dates in [N2795](https://research-crafter.com/p/collatz/map?step=N2795) change the row, so the lower bounds do not apply to that test.

## 1. Statement

Use $T(x)=x/2$ on positive evens and $(3x+1)/2$ on positive odds. Write $K_n(x)$ for the number of odd inputs in the first $n$ steps. Set

$$
 P_n(x)=3^{K_n(x)}/2^n,\qquad c_n(y)=\max_{T^n x=y}K_n(x),\qquad
 V_n(y)=\frac{3^{c_n(y)}}{2^n y},\qquad
 Q_{n,s}=\sum_{y=1}^{3^n}V_n(y)^s.
$$

All maxima are finite since $x\le 2^ny$, with equality attained by the all-even preimage. Write $Q_{n,s}^{[X]}$ for the same sum with each maximum of $P_n(x)/y$ restricted to $x\le X$, empty maximum zero. Use binary logarithms except for digit entropies in §2. Put $\alpha=\log 3$ and $H_2(u)=-u\log u-(1-u)\log(1-u)$. Let $q$ be the unique root of $H_2(q)=\alpha q$ in $(1/2,1)$. Define

$$
\begin{aligned}
 d&=1-\alpha q,\qquad p=\frac{\alpha}{\alpha+d},\qquad
 \gamma=1-p,\qquad \tau=\log\frac q{1-q},\\
 c&=\frac{3}{2(\alpha+\tau)},\qquad r=\alpha c,\qquad \eta=pr.
\end{aligned}
$$

Here $q=0.6090897679\ldots$, $d=0.0346155582\ldots$, $\gamma=0.0213731953\ldots$, $r=1.0686196961\ldots$, $\eta=1.0457798786\ldots$. Both $r>1$ and $\eta>1$ matter. For these inequalities it suffices to bracket $0.6090<q<0.6091$ by the signs of $H_2(u)-\alpha u$, $1.5849<\alpha<1.5850$ and $\tau<0.640$. These brackets follow, for example, by summing the first 40 terms of $\ln z=2\sum_{i\ge0}t^{2i+1}/(2i+1)$ with $t=(z-1)/(z+1)$ and a geometric remainder bound.

On unbounded orbits write $H(x)=\lim_n T^nx/P_n(x)$, which is finite by §5. Group the starts of such orbits by equivalence under meeting at the same date, meaning $T^i x=T^i x'$ for some $i\ge0$. For a class $S$ put $H(S)=\min_{x\in S}H(x)$. We prove

$$
 \boxed{\begin{aligned}
 s\ge p&:\quad \lim_{n\to\infty}Q_{n,s}=\sum_S H(S)^{-s}<\infty,\\
 0<s<p&:\quad \lim_{n\to\infty}\frac{\log Q_{n,s}}n=\alpha-s(\alpha+d)>0.
 \end{aligned}} \tag{1}
$$

For $X\ge2$, put $E(X)=\sup_n(Q_{n,1}-Q_{n,1}^{[X]})$. Then

$$
 \boxed{ E(X)\ll X^{-\gamma}(1+\log X)^{-\eta},
 \qquad \lim_{X\to\infty}\frac{-\log E(X)}{\log X}=\gamma. } \tag{2}
$$

The exponent of the logarithm in the upper bound is not claimed optimal. The implied constant is absolute. No rate of decay of the full $Q_{n,1}$ follows.

## 2. Counting inverse words with collisions

For a word $w$ of length $n$ with $k$ ones, put

$$
 F_w=\sum_{i:\,w_i=1}2^i 3^{\#\{j>i:w_j=1\}},\qquad 0\le i<n.
$$

A start following $w$ satisfies $2^nT^nx=3^k x+F_w$. A positive integer $y$ admits that word exactly when $y\equiv F_w/2^n\pmod {3^k}$. Indeed, stripping a final zero takes $y$ to $2y$. A final one forces $y\equiv 2\bmod 3$, and stripping it takes $y$ to the positive odd integer $(2y-1)/3$. The remaining congruence is precisely the one required at the previous date.

Let $D(n,k)$ be the number of different residues $F_w/2^n$ modulo $3^k$ for these words. If a word with more than $k$ ones reaches $y$, keep the suffix containing the last $k$ ones and pad at the beginning with zeros. Thus for uniform $y\in[1,3^n]$,

$$
 \Pr(c_n(y)\ge k)=D(n,k)/3^k\le \binom nk/3^k. \tag{3}
$$

The following exponential rate accounts for possible collisions. Fix integers $1\le K\le B$ and put $N=\binom BK$. Let $D_{\rm blk}(m)$ count the residues for concatenations of $m$ blocks, each of length $B$ with exactly $K$ ones. We claim

$$
 \boxed{ \lim_{m\to\infty}\frac{\log_3 D_{\rm blk}(m)}{m}=\min(K,\log_3 N). } \tag{4}
$$

Choose independent uniform blocks $w_0,w_1,\ldots$. Let $\lambda=3^K/2^B$ and work with compatible residues modulo all powers of 3. Define

$$
 Z_m=\sum_{j=0}^{m-1}\lambda^j F_{w_j}/2^B,\qquad Z=\sum_{j\ge0}\lambda^j F_{w_j}/2^B.
$$

Only finitely many terms contribute at any fixed precision. By the affine composition rule $Z_m=F_W/2^{mB}$ for the word $W=w_{m-1}\cdots w_0$. The integers $F_W$ are distinct. At the first differing bit $i$, earlier terms coincide because the total number of ones is fixed. The difference at $i$ is an odd multiple of $2^i$ and later terms are multiples of $2^{i+1}$. Also $0\le F_W<2^{mB}3^{mK}$. Choose any fixed integer $L>K+B$. Then the first $mL$ ternary digits, read from the least significant end, distinguish all $N^m$ choices.

Let $H_i(U)$ be Shannon entropy in base 3 of $U\bmod 3^i$, with $H_0=0$, and put $\Delta_{i,t}(U)=H_{i+t}(U)-H_i(U)$. This is the mean entropy of the next $t$ digits conditional on the first $i$. Hence

$$
 H_{mL}(Z_m)=m\log_3 N,\qquad H_{mK}(Z)=H_{mK}(Z_m)\le\log_3 D_{\rm blk}(m).
$$

For independent $U,V$ one has $\Delta_{i,t}(U+V)\ge\Delta_{i,t}(U)$. Conditioning separately on both low $i$-digit prefixes gives at least as much information as conditioning on the prefix of the sum. It fixes the carry. The next $t$ digits then have a translated convolution law on $\mathbb Z/(3^t)$, a mixture of translations of the conditional law of $U$, whose entropy cannot decrease by concavity. Multiplication by a unit preserves every $H_i$.

It follows from $Z=Z_1+\lambda Z'$ with $Z'$ an independent copy that $b_i=\Delta_{i,1}(Z)$ satisfies $b_{i+K}\ge b_i$. The bounded sequence has a limit along each progression modulo $K$. Let $h$ be the average of these $K$ limits. Then $H_i(Z)/i\to h$ and $\Delta_{i,K}(Z)\le hK$ for all $i$. We show $hK=\min(K,\log_3 N)$, which proves (4) by the trivial upper bounds on the support.

Suppose instead that $hK<\min(K,\log_3 N)$. For $R=Z_m\bmod 3^{mK}$ chosen in $[0,3^{mK})$, condition on $R$ and put $A_R=(Z_m-R)/3^{mK}$. The remaining digits of $Z$ have law $A_R+U$ with $U=2^{-mB} Z'$ independent of $(R,A_R)$. Set $M=m(L-K)$. Then

$$
 \mathbb E_R H_M(A_R)=m\log_3N-H_{mK}(Z)\ge m(\log_3N-hK).
$$

Consequently, for some $\delta>0$ independent of $m$, at least $\delta m$ indices $0\le i\le M-K$ have $\mathbb E_R\Delta_{i,1}(A_R)\ge\delta$ for all sufficiently large $m$. This follows by summing increments, each at most one, and dropping at most $K-1$ final indices.

At any such $i$ the conditional entropy of the next digit of $A_R$ is at least $\delta/2$ with probability at least $\delta/2$ over $R$ and its low prefix. Independently, the conditional entropy of the next $K$ digits of $U$ is at most $(1+h)K/2$ with probability at least $(1-h)/2$, since its mean is at most $hK$. On the joint event convolution raises the entropy of the $K$-digit law of $U$ by a fixed positive constant. Indeed the other law has support at two different residues modulo 3, whose difference generates $\mathbb Z/(3^K)$. Equality in strict concavity would force the two translates to coincide, making the law of $U$ uniform. The entropy gap is uniform by continuity and compactness on the two closed subsets of the finite probability simplex specified by the entropy thresholds. At every other prefix the gain is nonnegative.

By the conditioning argument above,

$$
 \sum_{i=0}^{M-K}\bigl(\mathbb E_R\Delta_{i,K}(A_R+U)-\Delta_{i,K}(U)\bigr)\gg m.
$$

But each single-digit increment occurs $K$ times in this sum except within $K$ places of the two ends. The left side is

$$
 K\bigl(H_{mL}(Z)-H_{mK}(Z)-H_M(Z)\bigr)+O(K^2)=o(m)
$$

by $H_i(Z)/i\to h$. This contradiction proves (4).

In particular, the unrestricted count has the rate

$$
 \lim_{n\to\infty} \frac{\log D(n,k)}{n}=\min\{\alpha u,H_2(u)\}
 \qquad\text{whenever }k/n\to u\in[0,1].
$$

Here logs are again binary and $H_2(0)=H_2(1)=0$. The upper bound is immediate from (3) and $\binom nk\le 2^{nH_2(k/n)}$. The endpoints follow from $D(n,k)\ge1$. For $0<u<1$, fix $0<K<B$ with $K/B$ near $u$ and take $m=\lfloor\min(k/K,(n-k)/(B-K))\rfloor$. Prepend a fixed word of length $n-mB$ with $k-mK$ ones to each block concatenation. Distinct suffix residues remain distinct modulo $3^{mK}$ by the affine composition rule. Thus $D(n,k)\ge D_{\rm blk}(m)$. By (4), the lower limit of $\log D(n,k)/n$ is at least

$$
 \min\left(\frac{u}{K/B},\frac{1-u}{1-K/B}\right)
 \min\left(\frac{\alpha K}B,\frac{\log\binom BK}B\right).
$$

Now let $B\to\infty$ with $K/B\to u$ and apply Stirling's formula.

## 3. A large family invisible below the cutoff

Put $k=\lfloor qn\rfloor$. By the unrestricted rate just proved, $D(n,k)\ge 3^k 2^{-o(n)}$.

For large $n$, $k\le n-1$. The top third $2\cdot 3^{n-1}<y\le3^n$ contains a whole number of periods modulo $3^k$, so at least $3^n 2^{-o(n)}$ destinations there have $c_n(y)\ge k$. Fix $0<\varepsilon<\min(1-q,d/\alpha)$. By (3) and the binomial upper bound, the fraction with $c_n(y)\ge(q+\varepsilon)n$ is exponentially small because $H_2(q+\varepsilon)<\alpha(q+\varepsilon)$. After deleting them we still have $3^n2^{-o(n)}$ destinations with

$$
 V_n(y)\ge 2^{-(\alpha+d)n-O(1)},\qquad
 P_n(x)\le 2^{-(d-\alpha\varepsilon)n}\quad\text{for every preimage }x.
$$

Every such $x$ satisfies $y\le P_n(x)x+(3/2)^n-1$ by iterating the affine maps. Thus for large $n$ it exceeds $X_n=2^{(\alpha+d-\alpha\varepsilon)n}/4$. This proves

$$
 E(X_n)\ge 2^{-dn-o(n)},\qquad
 Q_{n,s}\ge 2^{(\alpha-s(\alpha+d))n-o(n)}\quad(s>0).
$$

Since $E$ decreases weakly and $X_{n+1}/X_n$ is constant, the first estimate gives $\limsup(-\log E(X))/\log X\le d/(\alpha+d-\alpha\varepsilon)$. Let $\varepsilon\downarrow0$ to obtain the lower bounds on the quantities in (1) and (2).

## 4. A logarithmic gain from the first crossing

We adapt the moving-barrier argument of [N139](https://research-crafter.com/p/collatz/map?step=N139) to shorter horizons. The slope here balances the number of words against the number of distinct images at a date no larger than the input bit length. Write

$$
 A_n=\sup_{\text{integers }b\ge n} 2^{-b+dn}\# T^n([1,2^b]\cap\mathbb N_{>0}).
$$

We show

$$
 A_n\ll (1+n)^{-r}. \tag{5}
$$

Fix a large constant $D>0$, to be chosen below, and put $a_t=D+c\log(1+t)$. For the next calculation only, take independent Bernoulli$(q)$ letters. Let $S_t=K_t-qt$ be their centered partial sums, and $\rho$ the first $t\ge1$ with $S_t<-a_t$. For integers $\ell\ge0$,

$$
 \Pr\{\rho>n,\ S_n+a_n\in[\ell,\ell+1)\}
 \ll_D (1+\ell)(1+n)^{-3/2}. \tag{6}
$$

Here are details of the probability bound. For either sign of this centered walk and any $a\ge0$, the probability of staying above $-a$ through $m\ge1$ steps is $O((1+a)/\sqrt m)$. Stop at the first exit from $[-a,\sqrt m]$ or at $m$, whichever comes first. The stopped value $W$ has mean zero and second moment equal to the step variance times the expected stopped time, by conditioning each increment on its past. Since $-a-1\le W\le\sqrt m+1$, taking expectations of $(W+a+1)(\sqrt m+1-W)\ge0$ bounds that second moment by $(a+1)(\sqrt m+1)$. This bounds the probability of lasting to time $m$ by $O((1+a)/\sqrt m)$. The upper exit probability is bounded by $(a+1)/\sqrt m$ by the mean and lower bound.

Applying the flat bound with $a=a_m$ first gives $\Pr(\rho>m)\ll_D(1+\log(1+m))/\sqrt m$, so $\rho$ is finite almost surely and $\mathbb E\log(1+\rho)<\infty$ by summing on dyadic intervals. Split at $j=\lfloor m/2\rfloor$. Applying the flat estimate from $S_j$ with barrier $-a_m$ for the remainder gives

$$
 \Pr(\rho>m)\ll m^{-1/2}
 \big[(1+a_m)\Pr(\rho>j)+\mathbb E(S_j\,;\,\rho>j)\big]\ll_D m^{-1/2}.
$$

Indeed the first term in brackets is bounded by the crude estimate, and stopping at $\rho\wedge j$ bounds the second by $\mathbb E(1+a_\rho)$.

Use the curved estimate on the first $\lfloor n/3\rfloor$ letters. In reverse order the last $\lfloor n/3\rfloor$ letters must satisfy $S_n-S_{n-i}<\ell+1-a_n+a_{n-i}\le\ell+1$. This costs $O((1+\ell)/\sqrt n)$ by the flat estimate. After fixing these two independent pieces, the intervening letters must put the total in an interval of length one, with probability $O(n^{-1/2})$ by the binomial point mass bound from Stirling's formula. This proves (6), enlarging the constant for small $n$.

Each length-$n$ word has probability $2^{-(1-d)n+\tau S_n}$. Divide (6) by the minimum such probability on its specified interval and sum over $\ell\ge0$. Since $\tau>0$, the number of words with no crossing is

$$
 \ll_D 2^{(1-d)n+\tau a_n}(1+n)^{-3/2}
 \ll_D 2^{(1-d)n}(1+n)^{-r},
$$

where $r=3/2-\tau c$. A word occurs exactly $2^{b-n}$ times on $[1,2^b]$ for $b\ge n$. In fact a prefix of length $i$ fixes one residue modulo $2^i$, whose two lifts have states differing by $3^{K_i}$ at date $i$. The next parity distinguishes them.

For starts with first crossing at $t\le n$, the affine formula and $F_w<2^t3^{K_t}$ give

$$
 T^t x\le 3^{K_t}(2^{b-t}+1)\le 2\cdot 2^{b-dt}3^{-a_t}.
$$

A crossing is possible only if $qt>a_t$. Thus the last upper bound exceeds $2^{b-t}$ and can be rounded up to $2^l$ with $l\ge n-t$ and $2^l\le4\cdot 2^{b-dt}3^{-a_t}$. The entire group at this first crossing has at most $A_{n-t}2^{l-d(n-t)}$ final images. Summing and normalizing gives

$$
 A_n\le C_D(1+n)^{-r}
      +4\cdot3^{-D}\sum_{t=1}^n(1+t)^{-r}A_{n-t}.
$$

Because $r>1$, splitting at $n/2$ shows that the convolution of $(1+t)^{-r}$ with itself is at most $C_r(1+n)^{-r}$ with $C_r=2^{r+1}\sum_{t\ge0}(1+t)^{-r}$. Choose $D$ so $4\cdot3^{-D}C_r\le1/2$ and induct, obtaining (5).

The exponential part of (5) is sharp. For $k=\lfloor qn\rfloor$ select one word for each of the $D(n,k)$ distinct residues. Each selected word occurs $2^{b-n}$ times through $2^b$, giving that many distinct images by its positive affine slope. Images from different selected words are disjoint modulo $3^k$. Thus there are at least $2^{b-n}D(n,k)=2^{b-dn-o(n)}$ images, uniformly in $b\ge n$, by §2.

## 5. Endpoint summability and stabilization

For any set of starts having distinct $n$-step images and cardinality at most $3^n$, the number of its members through $2^b$ is

$$
 \ll 2^{pb}(1+b)^{-\eta}\qquad (b\ge0\text{ an integer}). \tag{7}
$$

If $b\le n$ the images are distinct at date $b$, so use (5) there and $1-d<p$. Otherwise the number is at most

$$
 \min\bigl(3^n,C 2^{b-dn}(1+n)^{-r}\bigr).
$$

If $n<b/(2(\alpha+d))$ the first term is below $2^{pb/2}$. For larger $n$ bound the minimum by the product of the first term to power $1-p$ and the second to power $p$. The $n$ in the exponent cancels since $\alpha(1-p)=pd$. This proves (7).

Choose one maximizing start per destination. Every omitted contribution in the difference of moments costs at most $x^{-s}$ for its chosen start $x>X$, since $P_n(x)x\le T^n x$. For $s>p$ summing (7) on dyadic shells gives, uniformly in $n$,

$$
 0\le Q_{n,s}-Q_{n,s}^{[X]}
 \ll_s X^{p-s}(1+\log X)^{-\eta}. \tag{8}
$$

Taking $s=1$ completes (2). We claim (8) also holds at $s=p$, including the displayed logarithmic power. To retain that power keep the date fixed during the dyadic summation. Put

$$
 b_n=(\alpha+d)n+r\log(1+n).
$$

For $0<s<1$ the sum over all chosen starts exceeding $2^n$ is bounded by

$$
 \sum_{\substack{x\ \mathrm{chosen}\\ x>2^n}}x^{-s}
 \ll_s\sum_{b>n} 2^{-sb}\min(3^n,2^{b-dn}(1+n)^{-r})
 \ll_s 3^n 2^{-s b_n}
 =2^{(\alpha-s(\alpha+d))n}(1+n)^{-rs}.
$$

Indeed the two terms in the minimum coincide at $b_n$, with geometric decay of the weighted summands on either side. For $s=p$ this gives $O((1+n)^{-\eta})$. If $n\ge(\log X)/(2(\alpha+d))$, the contribution from $X<x\le2^n$ is also acceptable by (5) applied at each band $b\le n$, since $1-d<p$. If $n<(\log X)/(2(\alpha+d))$, all omitted starts together cost at most $3^n X^{-p}\le X^{-p/2}$. This proves (8) for $s=p$.

For $0<s<p$, the sum over the chosen starts through $2^n$ is $O_s((1+n)2^{\max(0,1-d-s)n})$ by (5). Its exponential rate is strictly smaller than $\alpha-s(\alpha+d)$ since the latter is positive and their untruncated exponent difference is $(\alpha+d-1)(1-s)>0$. Hence

$$
 Q_{n,s}\ll_s 2^{(\alpha-s(\alpha+d))n}(1+n)^{-rs}\qquad (0<s<p),
$$

which completes the second line of (1).

It remains to evaluate the limits for $s\ge p$. For a fixed start define

$$
 w_n(x)=\frac{P_n(x)}{T^nx}
 =\frac{1}{x}\prod_{\substack{0\le j<n\\T^j x\ \mathrm{odd}}}
 \left(1+\frac1{3T^jx}\right)^{-1}.
$$

On a bounded orbit this tends to zero, since a positive cycle must have odd inputs. On an unbounded orbit no state repeats, so every fixed iterate is injective on its states. Applying (5) at $n=b$ bounds the number of these states through $2^b$ by $O(2^{(1-d)b})$. Thus $\sum_{j\ge0}1/T^j x<\infty$, the product has positive limit and $H(x)=1/\lim_n w_n(x)$ is finite. Since $H(x)\ge x$, the minimum on every escaping class is attained.

Fix $X$. Eventually every start through $X$ lies in the destination box at date $n$ because $T^nx\le2^nx$. For the finitely many pairs of starts through $X$, every equal-date meeting that ever occurs has occurred by some common finite date. Thus $Q_{n,s}^{[X]}$ converges to the sum over escaping classes represented through $X$ of the largest limiting $w(x)^s$ in each such finite group. Letting $X$ tend to infinity gives the sum in (1) by monotone convergence, and (8) identifies it with the finite limit of $Q_{n,s}$.

The lower construction in §3 forces exponential growth for smaller powers even if every fixed start is bounded. At and above the critical power, any single escaping orbit would give a positive limit. Determining whether there is such an orbit remains open.

## 6. One summable bound for winners over all dates

At each date and each destination, break ties in the maximum by taking the smallest start. Call $x$ canonical at date $n$ if it wins this comparison in its own fiber, without imposing a destination cutoff. Let $\mathcal E$ contain all starts that are canonical at some $n$ with $T^n x\le3^n$. Let $\mathcal P$ contain the starts canonical at every date. Each start eventually lies in the box, so $\mathcal P\subseteq\mathcal E$.

The lifetime argument in the Lean development treats exponent one and gives a total bound of $552$ for the reciprocal sum over $\mathcal E$. The sharper exponents and endpoint conclusions below are written arguments. For $s>0$,

$$
 \boxed{\sum_{x\in\mathcal E}x^{-s}<\infty\iff s\ge p,\qquad
 \sum_{x\in\mathcal P} x^{-(1-d)}<\infty.} \tag{9}
$$

Indeed, after two starts meet at equal dates their scores acquire the same positive factors forever. A loss, including a loss on the tie rule, is permanent. For large integer $b$ put

$$
 k=\left\lfloor\frac{b-r\log(1+b)}{\alpha+d}\right\rfloor.
$$

The members of $\mathcal E$ already defeated at $k$ must each have occupied a slot at some date $j<k$, of which there are altogether $(3^k-1)/2$. Those still canonical have distinct images under $T^k$. By (5) the count through $2^b$ therefore satisfies

$$
 \#(\mathcal E\cap[1,2^b])
 \ll 3^k+2^{b-dk}(1+k)^{-r}\ll 2^{pb}(1+b)^{-\eta}.
$$

In the last step use $k\asymp b$ and $1-d/(\alpha+d)=p$. Since $\eta>1$, dyadic summation gives convergence at $s=p$. For $s<p$ the series dominates $Q_{n,s}$ at every date, proving divergence by (1). For $\mathcal P$ one can use (5) directly at $k=b$ to bound the count by $O(2^{(1-d)b}(1+b)^{-r})$. This proves the second assertion by $r>1$. For $\mathcal P$ alone, [N139](https://research-crafter.com/p/collatz/map?step=N139) gives the stronger exponent $H_2(1/\alpha)=0.9499555\ldots$ by allowing longer horizons. The shorter estimate here is self-contained.

For $s\ge p$, define the vectors indexed by all positive starts,

$$
 u_{n,s}(x)=\mathbf1_{\{x\text{ canonical at }n,\ T^nx\le3^n\}} w_n(x)^s,\qquad
 u_{\infty,s}(x)=
 \begin{cases}
 H(x)^{-s},&x\in\mathcal P\text{ with unbounded orbit},\\
 0,&\text{otherwise}.
 \end{cases}
$$

For fixed $x$ the indicator eventually equals $\mathbf1_{\mathcal P}(x)$ by permanence of losses and eventual inclusion in the box. Hence there is pointwise convergence. The common summable bound $\mathbf1_{\mathcal E}(x)x^{-s}$ from (9) gives

$$
 \sum_{x\ge1}|u_{n,s}(x)-u_{\infty,s}(x)|\longrightarrow0.
$$

Each escaping equal-date class supplies exactly one permanent canonical winner. Indeed the least start attaining $H(S)$ beats all its rivals at every equal-date meeting, since a positive ratio of scores at a meeting is unchanged thereafter and is the ratio of the positive limiting scores. Any other member loses when it meets this one.

There is also finite total variation in this same norm. Once $T^nx\le3^n$ the box condition persists, since $T(y)\le 2y$. Thus each coordinate can become positive only on one interval of dates and decreases weakly there. Summing variation over starts gives

$$
 \sum_{n\ge0}\|u_{n+1,s}-u_{n,s}\|_1\le 2\sum_{x\in\mathcal E}x^{-s}<\infty.
$$

For $0<s<p$ the norms $\|u_{n,s}\|_1=Q_{n,s}$ grow exponentially by (1), so both convergence and finite variation fail.

## 7. Finite checks

Run [check_critical.py](check_critical.py) with Python 3.9 or later. It encloses the numerical constants with rational logarithm bounds. For dates 0 through 9 it checks all 55 threshold sets in (3), including 29,524 destination-date pairs and 9,417 tied maxima. Complete forward enumeration through date 6 agrees with the inverse computation. For the 22,692 distinct chosen starts it checks that the dates of selection are consecutive, scores are nonincreasing there, and each start was canonical at every earlier date, including outside the box.

The script also checks six block families totaling 58,721 concatenations. Each family has actual collisions at precision $mK$, and the script verifies 42 inequalities $b_{i+K}\ge b_i$ by comparing integer products of multiplicities. These are finite checks of identities used in the argument. They do not verify the asymptotic claims by computation.
