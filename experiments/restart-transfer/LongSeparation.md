# Neighboring paths can stay disjoint past the usual descent time

**Written obstruction for independent review under [N4804](https://research-crafter.com/p/collatz/map?step=N4804).** This uses the joint seed estimate of [N3169](https://research-crafter.com/p/collatz/map?step=N3169) as a separate input for the longest deadline. The shorter version below does not need that estimate. Neither version assumes a failure. [Exact checks](check_long_separation.py) exercise the clock transitions, reflection counts and progression identities.

Let $T$ halve even inputs and send odd inputs to $(3x+1)/2$. Fix $1/2<a<b\le1$, put $n=\lfloor\log_2 H\rfloor$, $\alpha=\log_2 3$, $\rho=1-\alpha/2$. For **every fixed** $C>0$ and all sufficiently large $H$, there are
$$
                 \gg_C H/\sqrt n
$$
pairs $x,x+2$ in $[aH,bH]$ with $x\equiv2\pmod3$ whose two sets of values through date
$$
                   n/\rho+C\sqrt n
                   \qquad (1/\rho=4.818\ldots)
                   \tag{1}
$$
are disjoint, **even allowing different dates**. Both paths remain above $2^{\sqrt n}$. One can specify either path to lead strictly in odd counts at every date from two through (1). One may also impose [the sustained lead inequalities](AcrossScales.md#a-further-restriction-to-one-sustained-lead) of N4804.

Without the seed estimate the same conclusions hold through $n+C n/\log n$. Here $\log$ without a base denotes the natural log. [N3330](https://research-crafter.com/p/collatz/map?step=N3330) gives the matching upper order for disjoint paths and is used to impose the sustained lead inequalities. Thus just counting pairs still disjoint at either deadline cannot yield the needed logarithmic saving. The argument makes no assertion that any of these pairs have different permanent labels.

## 1. Producing two high trajectories with a prescribed lead

Use $K_t$ for the number of odd inputs through $t$ steps. Write $X,Y$ for the two starts with $X$ the one chosen to lead. Fix a small constant $\sigma>0$ and set $s=\lfloor\sigma n\rfloor$. For any fixed $B,J>0$, one can retain $\gg_{B,J,\sigma} H/\sqrt n$ pairs by a restriction on the low $s$ bits alone with

* $K_t(X)>K_t(Y)$ for $2\le t\le s$,
* $K_s(X)-K_s(Y)\in[B,B+10]\sqrt n$ and $K_s(X)+K_s(Y)-s\in[J,J+10]\sqrt n$,
* $|K_t(w)-t/2|\le F\sqrt n$ for $w=X,Y$, $t\le s$, for a fixed $F$ that can depend on all three parameters.

To see this, take $x$ even and choose its residue modulo four so that $X/2$ is odd. At date two the difference is one and the centered sum is $-1$. Under uniform low bits, each next parity is fair given the previous bits, and agreement of the two parities is decided before drawing that bit. This follows from the odd slopes in the high quotient. On disagreement the difference makes a fair move by $\pm1$ and on agreement the centered sum makes a fair move by $\pm1$. Use two independent fair sign streams, one for each kind of move.

### Both streams are used at a linear rate

On paths with the difference always positive through $s$, except on a set of unconditional probability $o(n^{-1/2})$, each stream has been used at least $u=\lfloor s/1000\rfloor$ times by $s$. Here is a clock check.

At positive difference $k$, write the current leader as $3^k$ times the other value plus $c$. Disagreement occurs precisely for odd $c$. For even $c$ the new offset is $c/2$ or $(3c+1-3^k)/2$. As in [N3330, §2](https://research-crafter.com/p/collatz/map?step=N3330), the wait for disagreement is dominated by $v(k)+G$, where $v(k)=\nu_2(3^k-1)$ and $\Pr(G=j)=2^{-j}$ for $j\ge1$. Indeed a valuation below $v(k)$ decreases by one on every agreement, and from at least $v(k)$ at least one choice yields $v(k)-1$. Thus the sum of excess waits above the $v(k)$ allowances for the first $p=8u$ moves is at most $4p$ except with exponentially small probability, by the conditional geometric moment bound. Stop counting at zero.

For completeness, $\sum_{j<p}v(k_j)\le 5p$ except with probability $o(n^{-1/2})$ on walks staying positive for these moves. Here $k_j$ is the simple walk at move index $j$ starting at one. Use $v(k)\le2+\nu_2(k)$ for $k>0$. For $q$ a power of two up to $p^{1/4}$, let $g(k)=r(q-r)/q$, $r=k\bmod q$. The expected increment of $g$ is $\mathbf1_{q\mid k}-1/q$ and its increments are bounded by one. The bounded-increment martingale inequality gives at most $p/q+q+p^{2/3}$ visits to multiples of $q$, simultaneously for all these $q$, with exceptional probability $O((\log p)e^{-c p^{1/3}})$. For larger powers up to $p+1$ use the last such bound. Summing gives the claim. This calculation also bounds the sum over the positive initial segment before hitting zero, since visit counts only increase when the walk is continued.

Thus $p$ moves take at most $10p$ steps unless the walk hits zero earlier or an exception occurs. At every second move the pre-move difference $k$ is even. Then exactly one of the fair possibilities $(3c+1)/2$ and $(c-3^{k-1})/2$ is even, forcing at least one agreement next. Among those $p/2=4u$ even-level departures the number of even-offset results is at least $u$ except with exponentially small probability by the fair binomial tail, counting fresh trials up to absorption and padding if necessary. There is time for the last agreement. The checks use unconditional probabilities before imposing the two stream events.

### Choice of the streams

Ask the difference walk to stay positive up to move $u$ and end in $[B+4,B+6]\sqrt n$. The reflection formula gives probability $\gg n^{-1/2}$, since the mass at each admissible endpoint $z$ is the difference of the unrestricted masses at $z-1$ and $z+1$ from zero, of order $1/n$ there. Require all subsequent changes from that endpoint through move $s$ to be at most $3\sqrt n$ in absolute value. This costs only a constant factor by the maximal inequality. One can also bound the entire maximum by $F_1\sqrt n$ for sufficiently large $F_1$, since the chance of reaching that height before zero is at most $1/\lfloor F_1\sqrt n\rfloor$.

Independently, ask the centered sum stream from $-1$ to lie in $[J+4,J+6]\sqrt n$ at move $u$, with subsequent changes at most $3\sqrt n$ up to move $s$. This has positive probability bounded below by the binomial estimate and maximal inequality. Again bound its entire absolute maximum by $F_2\sqrt n$ for sufficiently large $F_2$. Remove the clock exceptions. The two independent stream events may involve unused signs. Projecting onto the exposed prefix retains at least this probability, since every projected prefix has the required count bounds. Finally each selected residue modulo $2^s$ has $\asymp H/2^s$ admissible representatives by the Chinese remainder theorem, including the condition modulo three. This proves the assertions of §1.

## 2. A marginal bound started in one progression

Assume the joint estimate N3169. We use the following consequence. Fix $1<d\le2$ and $\epsilon>0$. There are constants $\kappa>0$, $D,A>0$ such that for $N=\log_2 V$ sufficiently large, a uniform integer $z\in[V,dV)$ in **any one** residue modulo $3^h$, $0\le h\le\kappa N$, satisfies with probability at least $1-\epsilon$
$$
         |K_t(z)-t/2|\le D\sqrt N
          \quad(0\le t\le N/\rho-A\sqrt N).                 \tag{2}
$$
Only one trajectory is used in this estimate.

### Forgetting a seed after half a block

For these progressions the law of the entire count sequence $(K_t)_{t\ge\lceil N/2\rceil}$ differs in total variation by $O(N^{-3})$ from its law for unrestricted uniform starts in $[V,dV)$. Here are details to specify the exact input.

Put $l=\lfloor N/32\rfloor$. Strip $e$ initial halvings and then follow $l$ odd-to-odd updates with gaps $g_1,\ldots,g_l$ and total $S$. A gap $g$ from odd $w$ means reaching the next odd value $(3w+1)2^{-g}$ in $g$ shortcut steps. Use $e\le N/16$, $S\le4l$. The sampling law, to exponentially small total variation error, is as follows.

1. Sample $e$ with probabilities $2^{-e-1}$ and independent gaps with probabilities $2^{-g}$, $g\ge1$. The omitted tails are exponentially small.
2. Starting with the odd seed residue $z2^{-e}\bmod3^h$ determined by the progression, follow the modular updates to obtain the final residue $r$ modulo $3^{h+l}$. Any lift of the seed works, since the coefficient of that seed is $3^l2^{-S}$.
3. Take a uniform odd integer congruent to $r$ in
$$
                 3^l2^{-e-S}[V,dV).
$$
At date $e+S$ this integer supplies the future evolution with initial count $l$.

Indeed a prescribed word through the terminal odd bit fixes one residue modulo $2^{e+S+1}$ and the progression has odd stride. Its relative probability error is $O(3^h2^{e+S}/V)$. The exact output progression has stride $2\cdot 3^{h+l}$ and the displayed interval is shifted by at most $2^S$ by the additive corrections. One may bound those corrections by summing a geometric series in $3/2$ with coefficient $1/2$. Dropping the shift costs $O((2^S+3^{h+l})2^{e+S}/(3^l V))$ in conditional total variation. Both errors are exponentially small for small $\kappa$.

By N3169 with power three, for $h\le\delta_3 l$ the joint law of $(S,r)$ differs by $O(l^{-3})$ between any two seeds. Choose $\kappa$ to ensure this for large $N$. Truncation by $S$ is harmless since the total was retained. The end date is below $N/2$, so all counts from $\lceil N/2\rceil$ on are determined by the sampled output and $(e,S)$. Averaging over the initial seed proves the claimed comparison.

### Iteration

Use scales $N_0=N$ and start each stage $i$ with the specified progression law at $V_i=2^{N_i}$. While $N_i\ge\sqrt N$, couple this draw with an unrestricted draw on the same interval so that counts from $\lceil N_i/2\rceil$ onward agree except with probability $O(N_i^{-3})$, using the preceding comparison. For both draws all counts through $\lceil N_i/2\rceil$ deviate from half time by at most
$$
                    D_0(i+1)\sqrt{N_i}
$$
except with probability $O(1/(D_0(i+1))^2)$. Indeed each parity word has probability at most twice its fair probability by odd stride and interval length, so the maximal inequality applies.

For the unrestricted law expose only the first $r=\lfloor\eta N_i\rfloor$ bits, with fixed small $\eta>0$. Let $k$ be their odd count. Except with probability exponentially small in $N_i$, $|k-r/2|\le\rho r/(2\alpha)$. Put
$$
             N_{i+1}=N_i-r+\alpha k.
$$
Given this prefix the image is uniform on a progression of stride $3^k$ over $[V_{i+1},d V_{i+1})$ up to the additive shift at most $2^r$. Dropping it has exponentially small cost. For small $\eta$, $k\le\kappa N_{i+1}$ and
$$
             (1-2\eta)N_i\le N_{i+1}\le(1-\rho\eta/4)N_i.
$$
Use this progression for the next stage. In using the coupling, only the unrestricted prefix is conditioned upon to pass to that stage. Equivalently take a union bound at each stage for the early deviations and comparison errors, and bound the probability of a later violation under the unrestricted law by conditioning on its prefix **without** any earlier good-event restriction.

There are $O(\log N)$ stages. The exceptional probabilities sum to less than $\epsilon$ for $D_0$ large and then $N$ large. Along every retained branch,
$$
 \sum_i D_0(i+1)\sqrt{N_i}\le D\sqrt N
$$
for some fixed $D$. This bounds the centered counts through the total exposed time $R=\sum_i r_i$. Indeed any requested date within the current half block is already controlled, and any later date uses the matching unrestricted sequence, its first $r_i$ steps and the next stage. The terminal scale is
$$
      N_{\rm end}=N-\rho R+\alpha\sum_i(k_i-r_i/2)<\sqrt N .
$$
Thus $R\ge N/\rho-(1+\alpha D)\sqrt N/\rho$, proving (2).

## 3. Separation through the deadline

Use (2) with $d=b/a$ and $\epsilon=1/8$. Choose $\sigma$ small enough that after the first $s$ steps, conditional on any prefix in §1, the resulting progression qualifies. In detail, for either $w=X,Y$ put $k=K_s(w)$, $a_w=(k-s/2)/\sqrt n$. Its image has stride $3^{k+1}$ because the original pair also has a fixed residue modulo three. The new log scale is
$$
 N_w=\log_2(aH)-s+\alpha k=n-\rho s+\alpha a_w\sqrt n+O(1).
$$
The interval endpoint shifts from the initial gap and the additive corrections cost exponentially little as before. Thus $k+1\le\kappa N_w$ and $N_w\le n$ for all sufficiently large $n$. With conditional probability at least $1/2$, both paths obey
$$
   |K_t(w)-t/2-a_w\sqrt n|\le D\sqrt n
       \quad(s\le t\le s+N_w/\rho-A\sqrt{N_w}).                \tag{3}
$$
This is a union bound on marginal probabilities. No joint mixing is required.

Choose $B>2D+1$. Since $a_X-a_Y\in[B,B+10]$, the lead then persists. Next choose $J$ sufficiently large, depending on $B,D,A,C$. The minimum $a_w$ is at least $(J-B-10)/2$. Hence (3) covers (1), and we can arrange for both trajectories from date $s$ through (1) to stay above $2^{Q\sqrt n}$ for any fixed $Q$ chosen **before** $J$, by
$$
 \log_2 T^t w\ge\log_2 w+\alpha K_t(w)-t
          \ge [\alpha(a_w-D)-\rho C]\sqrt n+O(1).
$$
Earlier values are at least $aH/2^s$. We specify $Q$ next.

### Excluding contacts at unequal dates

For contact at dates $t,i$ write $p=K_t(X)-K_i(Y)$, $q=t-i$. Taking logs of the exact multipliers gives
$$
    |\alpha p-q|\ll H^{-1}
         +\sum_{j<t}1/T^j X+\sum_{j<i}1/T^j Y.                    \tag{4}
$$
The right side tends to zero if $Q>1$. For any integers $p,q$ with $0<|\alpha p-q|<1/2$, we have $|\alpha p-q|\gg 2^{-\alpha|p|}$ by comparing the distinct integers $3^{|p|},2^{|q|}$.

If $t,i\ge s$, (3) gives $|p-q/2|\le(B+10+2D)\sqrt n$. Thus (4) implies $|p|\le (B+11+2D)\sqrt n/\rho$ for large $n$. Choose $Q>2+\alpha(B+11+2D)/\rho$. Then (4) forces $p=q=0$, contradicting the strict lead. If one date is earlier than $s$, the centered counts from `1 and 3 still imply $p,q=O(\sqrt n)$, now with constants that may depend on $J$. Both dates are then at most $s+O(\sqrt n)$, so the right side of (4) is exponentially small in $n$. Again $p=q=0$ is necessary. The values at dates zero and one are distinct and the strict lead applies thereafter.

## 4. A shorter proof without N3169

Here the deadline is $n+C n/\log n$. Start with §1 for small fixed $\sigma$. Through date $n$ the centered counts after $s$ stay within $D\sqrt n$ of the centered counts at $s$ on at least half of the selected pairs for large enough fixed $D$. Indeed conditional on the prefix the next $n-s$ bits of each trajectory separately have probabilities bounded by a constant times their fair probabilities, since the high quotient runs through an interval with stride three and there are $\asymp2^{n-s}$ representatives.

For $w$ in the entire original band, put $k=K_n(w)$, $\lambda=3^k2^{-n}$, $E=T^n w-\lambda w$. Except on $o(H/\sqrt n)$ inputs we have $k\ge n/3$ and $E\le n^6$. The first claim is binomial. The second follows by $\mathbb E\sqrt E=O(1)$ on fair words, expanding the additive corrections and using the geometric series of ratio $(1+\sqrt3)/(2\sqrt2)<1$. Each word has bounded multiplicity in the band.

Write $g=\lfloor C n/\log n\rfloor$. Among residues modulo $2^g$ the proportion with any centered count exceeding $D'\sqrt n$ in absolute value through $g$ steps is at most $2\exp(-2D'^2 n/g)$ by the exponential maximal inequality. Take $D'$ large enough that this is $O(n^{-11})$. For each fixed $k$, all outputs lie in $[1,O(\lambda H)]$ on the retained inputs. Since $\lambda H\gg3^{n/3}\gg 2^g$, the number of bad outputs is $O(n^{-11}\lambda H)$. Each output accounts for at most $1+n^6/\lambda$ original inputs. For this last bound we can restrict to $k\le0.6n$ as well by another binomial tail, so $\lambda\le1$. Summing over $k$ removes $o(H/\sqrt n)$ inputs.

Take $B>2(D+D')+1$, for instance with $J=1$. The strict lead now lasts throughout the required dates. All centered counts are $O(\sqrt n)$, and all values remain above $2^{(1-\rho-o(1))n}$. Equation (4) forces $p=q=0$ as before, which is impossible.

## 5. Relation to the sustained lead condition

The exclusion estimate (6) of [AcrossScales](AcrossScales.md) removes only $O(H/(\sqrt n(\log n)^2))$ pairs that have no aligned meeting by date $n$ and violate the sustained lead inequalities. Its proof bounds all such unmerged residues using N3330, independently of permanent labels. This is negligible compared with either lower bound. Conversely N3330 for initial offset two bounds all disjoint pairs through $n$ by $O(H/\sqrt n)$. Whether the permanently opposite labels admit the stronger upper bound of N4804 remains open.

## 6. A growing extra delay for the target of N4804

Still assuming N3169, for each fixed $0<\xi\le1$ there is a $c_\xi>0$ such that through
$$
               n/\rho+c_\xi\sqrt{n\log\log n}
$$
there are $\gg_\xi H/(\sqrt n(\log n)^\xi)$ disjoint pairs in either prescribed direction with all the additional properties above. This still rules out the upper bound sought in N4804 for a test based solely on finding a common value by that time.

Indeed put $C_n=c_\xi\sqrt{\log\log n}$ and $J_n=J_*+(2\rho/\alpha)C_n$. Take $J_*$ large enough for §3 at $C=0$. Keep $B,Q,D,A,\sigma$ fixed. Only the centered sum stream in §1 requires a more distant endpoint. By Stirling's formula its chance of landing in $[J_n+4,J_n+6]\sqrt n$ at move $u$ is at least $c_1\exp(-c_2(J_n+6)^2)$ for fixed positive constants. In fact the endpoint deviations are $o(u)$ and the binomial entropy loss is bounded by a constant times the squared deviation divided by $u$. Each admissible endpoint has this exponential lower bound times $\gg u^{-1/2}$, and the interval contains $\gg\sqrt n$ such endpoints. For sufficiently small $c_\xi$ the probability is $\gg(\log n)^{-\xi}$. The following increments still cost only a constant factor. Use $F_2=\log n$ for the absolute maximum in §1, costing $O((\log n)^{-2})$ by the maximal inequality. The maximum loss is inside the sum stream before multiplying by the independent difference-walk probability. The clock exceptions there are smaller than every inverse power of $n$.

The conditional estimate (3) remains uniform since $a_w=O(1+\sqrt{\log\log n})$ and $N_w\le n$. The increase in $J_n$ compensates for the later date in both the applicability of (3) and the lower bound on the heights. In (4), the case of two dates after $s$ uses only the unchanged difference bound. If one is earlier, then $p,q=O(\sqrt n\log n)=o(n)$ still gives a contradiction unless $p=q=0$. The exclusions in §5 remain negligible.
