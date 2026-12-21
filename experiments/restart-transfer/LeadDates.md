# Two finite tests that separate the two kinds of failure in the signed excess

**Conditional proof for review under [N5458 §§4–7](ReferenceFlow.md) and its inputs.** Compare [N105](https://research-crafter.com/p/collatz/map?step=N105), [N2481](https://research-crafter.com/p/collatz/map?step=N2481), [W2510 §3](https://research-crafter.com/p/collatz/docs/W2510) and [W2585 §2](https://research-crafter.com/p/collatz/docs/W2585) for bounded correction and odd-count tests. Here we use the original selection and deadline. We also use the sign of the sibling gap at a random entry date. Neither test proves vanishing.

Use $T(2z)=z$, $T(2z+1)=3z+2$, $\alpha=\log_2 3$, $\mu=1-\alpha/2$, $c=1/\mu$. Let $k_j(x)$ count odd departures before date $j$ and $(s_i,V_i)$ denote the [W2217](https://research-crafter.com/p/collatz/docs/W2217) first-site record from $x_0=a,x_1=3a+2$. Select $2^K\le a<2^{K+1}$, $a\equiv5651\pmod{6561}$, [N5401's box](ReferenceSign.md) and
$$
G_j=1+k_j(x_1)-k_j(x_0)>0\qquad(1\le j\le K).
$$
A $101$ at the original triple deadline means only arm 1 still avoids $\{1,2\}$ through $5K$. A $010$ means only arm 0 does. Probabilities are proportions in this whole selected population, including when bounding exceptions on a smaller event.

## 1. A finite split of the signed excess

On either disagreement take the still-avoiding arm $i$ and put $L=5K-s_i$. Mark it $+$ if
$$
                         3^{k_L(V_i)}>2^L ,
$$
and $-$ otherwise. Use a default minus if a needed first-site test is undecided by $5K$.

Let $p_+$ and $p_-$ be the $\nu$-masses of escapes and eventual nontrivial cycles, respectively. With $q=\nu(65536)$ and $\mathcal S$ as in N5458, for either sign
$$
 \Pr(101,\pm)-\Pr(010,\pm)\ \longrightarrow \frac{\sqrt\pi}{2(1-q)}\mathbb E[X_g\mid\mathcal S]\ p_\pm .               \tag{1}
$$
For each type, even one such orbit forces its mass positive. Apply [W2387 §5](https://research-crafter.com/p/collatz/docs/W2387) to the least positive start prime to three **of that type**. Such a start exists since the step from any odd number gives a unit modulo three and units stay units. Every image has the same eventual type. Thus the same minimality test gives an eligible site, of positive mass by [W2369](https://research-crafter.com/p/collatz/docs/W2369).

**Proof.** For $y_j=T^j y$ write
$$
 R_n(y)=\sum_{j<n,\ y_j\text{ odd}}\log_2(1+1/(3y_j)),\qquad
 \log_2 y_n=\log_2 y+\alpha k_n(y)-n+R_n(y).
$$
Recall why $R_n=O(1)$ uniformly when $y_0,\dots,y_{n-1}$ are distinct. On $[2^h,2^{h+1})$ take $l=\lfloor h/2\rfloor$, ignoring bounded $h$. Set aside the last $l$ departures. At most $2^h\exp(-l/200)$ possible starting integers have more than $.55l$ odd departures over the next $l$ dates by the exact parity permutation and Hoeffding. For the others, each intermediate state is at least $2^{h-l}$ by halving. The log of the endpoint is at most $h+1-(1-.55\alpha)l+O(l2^{l-h})$. These endpoints are distinct since their indices are distinct and less than $n$. Multiply all three visit bounds by $2^{-h}$ and sum to bound $\sum_{j<n}1/y_j$.

A fixed escaping start has distinct states with $\log_2 y_n\to\infty$. A fixed eventually periodic start has bounded heights and $R_n\to\infty$, since a cycle contains an odd departure. Consequently
$$
 \alpha k_n(y)-n\longrightarrow
 \begin{cases}
 +\infty&\text{on escape},\\
 -\infty&\text{on eventual periodicity}.
 \end{cases}                                                                    \tag{2}
$$

By N5458 §7 the selected population has probability asymptotic to a positive constant times $1/\sqrt K$. Its progression and box masks can therefore be dropped in upper bounds for exceptions costing $o(K^{-1/2})$. On this population $s_i=cK+O_{\Pr}(\sqrt K)$ and both $V_i$ are tight by W2217 (3) on early survival. The site is determined if $s_i+\lfloor\log_2 V_i\rfloor\le 5K$. Indeed every earlier state $y$ at date $j$ has $y\le2^{s_i-j}V_i$ by halving, so its test also ends by that bound. Tightness and $c<5$ make default use negligible. Restrict to a fixed finite set of sites, with arbitrarily small loss. All finite success times there are bounded and $L\to\infty$ in probability. Thus (2) identifies the mark with the eventual failure type up to $o(1)$, without a convergence rate uniform over all sites.

For $h_\pm$ indicating the chosen failure type on sites and $h$ indicating success, the signed test is now
$$
          h(V_0) h_\pm(V_1)-h_\pm(V_0) h(V_1).
$$
It is antisymmetric. At the reference site $r=65536$, $h(r)=1$ and $h_\pm(r)=0$. Its coefficient against $\nu_*$ in N5458 §4 is $p_\pm/(1-q)$. Sections 6–7 there apply with the lead restriction and give (1).

## 2. Counts alone at one date

In fact two integer comparisons at $5K$ suffice, with **no first-site or target test** after selecting the population. For each arm put $b_i=k_{5K}(x_i)$ and
$$
    A_i=\mathbf1_{100 b_i>251 K},\qquad B_i=\mathbf1_{3^{b_i}>2^{4K}}.
$$
Then $B_i\le A_i$ exactly. The three possible pairs $(0,0),(1,1),(1,0)$ identify success, escape and eventual nontrivial cycling respectively, outside a set of selected proportion $o(1)$. In particular (1) holds if a $101$ of sign plus means $(0,0)$ on arm 0 and $(1,1)$ on arm 1, with $(1,0)$ in place of $(1,1)$ for sign minus. Reverse the arms for $010$.

One can even include all selected starts in the difference of the two readings. Write $C_0^*=\sqrt\pi\,\mathbb E[X_g\mid\mathcal S]/(2(1-q))$. Then
$$
 \mathbb E[B_1-B_0]\to C_0^* p_+,
 \qquad
 \mathbb E[(A_1-B_1)-(A_0-B_0)]\to C_0^* p_- .
$$
Indeed the difference of the two site indicators of a given failure type has the same antisymmetric coefficient as the corresponding disagreement test in §1. Thus even a nonpositive lower limit for $\mathbb E[A_1-A_0]$ would suffice to exclude both types. This inequality remains open.

**Proof.** Use the same finite site truncation. As in [W2585 §2](https://research-crafter.com/p/collatz/docs/W2585),
$$
 \alpha b_i-4K=\log_2 T^{5K}x_i-(\log_2 x_i-K)-R_{5K}(x_i).
$$
The middle bracket is bounded. On escape the final state leaves every finite set and the correction is uniformly bounded. On eventual periodicity the final state is bounded on the retained sites and the correction after entry diverges. This proves the assertion for $B_i$.

At entry, the log identity and bounded pre-entry correction give
$$
 k_{s_i}(x_i)=(s_i-K)/\alpha+O_{\Pr}(1)=s_i/2+O_{\Pr}(\sqrt K).
$$
A successful site adds $(5K-s_i)/2+O(1)$ since its continuation is eventually alternating. On a failure all odd states are at least three. Thus $T^L V_i\le 2^{-L}(10/3)^{k_L(V_i)}V_i$ with $L=5K-s_i$, as in [W2593 §1](https://research-crafter.com/p/collatz/docs/W2593). Positivity gives
$$
 b_i\ge \left(2.5+(5-c)\left(1/\log_2(10/3)-1/2\right)\right)K-O_{\Pr}(\sqrt K).
$$
The inequalities $3^{200}<2^{317}$ and $10^4<2^7 3^4$ imply $c<400/83$ and $1/\log_2(10/3)-1/2>1/14$. The coefficient therefore exceeds $2.51$. Also $2.51\alpha<4$, proving $B_i\le A_i$.

## 3. On 010 a single gap at entry suffices

On $010$ one may instead mark plus exactly when $G_{s_1}\le0$, keeping the same default. Both signed limits (1) are unchanged. More precisely for every fixed $B>0$,
$$
 \Pr(010,+,G_{s_1}\ge-B)+\Pr(010,-,G_{s_1}\le B)\to0                         \tag{3}
$$
with the original marks. In particular on the escaping part of $010$ the strict lead has been lost by the time arm 1 enters, up to a vanishing fraction. A positive gap at entry alone says nothing about earlier ties.

**Ordering the dates.** On unequal sites in the selected population, $s_1-s_0\to+\infty$ in the sense that each fixed upper bound has vanishing mass. To verify this, discard the progression and box in the upper bound. First impose only survival of the strict lead through a fixed $j$. Apply [W2429 §§2–4](https://research-crafter.com/p/collatz/docs/W2429) with this prefix weight. The first-cut comparison in N5458 §§2,6 gives exactly the entrance law there with $U$ replaced by
$$
 U_j=\mathbb E[\mathbf1_{\sigma>j}U(G_j,C_j)]\to1,
 \qquad \mathbb E[\mathbf1_{\sigma>j}G_j]=1
$$
in the notation of [FirstTie §4](FirstTie.md). Indeed the prefix weight depends only on the low word, so the subsequent record comparison and killed convolution of W2429 are unchanged. Its measure (3) for distinct records has gap coordinate $(s_1-s_0)/(c\alpha\sqrt K)$, no atom at zero and negative mass $(U_j-1)/\sqrt{\pi c}$. Unequal sites imply distinct records. The full lead is a subset for $K\ge j$, so sending $j\to\infty$ proves the claim without a path comparison after $K$.

**Reading the gap.** Put $d=s_1-s_0>0$. Neither pre-entry path repeats. Subtracting the two log identities through their respective dates gives
$$
 \alpha G_{s_1}
 =\log_2(V_1/V_0)-\log_2(1+2/(3a))
   +R_{s_0}(x_0)-R_{s_1}(x_1)
   -\big(\alpha k_d(V_0)-d\big).
$$
The first four terms are bounded on each fixed finite site set. On $010$ the first site of arm 0 is an eventual failure up to vanishing errors, and that of arm 1 is successful. Apply (2) at the growing duration $d$ and then remove the truncation. This proves (3). The [finite replay](check_lead_dates.py) checks integer identities and timing, without testing the asymptotic assumptions or producing any example of a permanent failure.
