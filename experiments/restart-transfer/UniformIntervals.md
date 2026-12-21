# Signed tests and two-sided interval counts at every length

**Written proof for independent review.** We apply [PhaseChanges (2)](PhaseChanges.md), including its use of Schlickewei's Subspace Theorem. We first locate which powers of three can have large correlations with parity tests. Then we remove the exceptional lengths in the height and age counts, keeping any fixed fraction strictly below one of the initial letters. The constant in the estimates is ineffective.

## 1. Location of possible correlations

Use the shortcut map, $X\in[0,2^n)$, $K_i$ and $e(x)$ of PhaseChanges. In the independent word law of parameter $\rho\in[d,1/\log 3]$ consider a frequency
$$
     h=3^u H,\qquad 3\nmid H,\quad 0<|H|\le2^{(1-\epsilon)n},\qquad
     -Cn\le u\le Cn,
$$
with integer $u,H$. Negative powers use modular division. Fix $0<\epsilon<1$, $C>0$, $0<d<1/2$, a degree bound $D$ and any $M>0$. Let $F$ be a product of real functions bounded by one in absolute value on sets of parity letters, with interaction graph of maximum degree $D$ as in PhaseChanges. The product can be chosen separately at every total odd count. Put $\ell=\log |H|$. Then
$$
 \boxed{\displaystyle
  |u-\rho(n-\ell)|\ge\epsilon n
    \quad\Longrightarrow\quad
 \sum_k \sup_F\left|\mathbb E_\rho
    \big[{\bf1}_{K_n=k} F\,e(hX/2^n)\big]\right|\ll n^{-M}.}          \tag{1}
$$
The same bound holds conditional on any specified total at its own density $\rho=k/n$ in the stated range, by starting with $M+1$.

To prove (1), choose fixed $0<\eta\ll\epsilon$ and a final even length $m=\ell+2\eta n+O(1)$. Use $a=n-m$, $b=n$ in PhaseChanges. Condition on the letters before position $a$. Except for exponentially small probability,
$$
                  |K_a-\rho a|\le\eta n .
$$
Take $v=3^{\max(u,0)}H$ and $q=3^{\max(-u,0)}$. Then (1) there holds with a sufficiently large fixed upper constant on the exponents. If $u\le\rho(n-\ell)-\epsilon n$ the first alternative of (1a) there holds for small enough $\eta$. In the other case
$$
 \log(|v|/q)-m-(\log 3)K_a
          = \ell-m+(\log 3)(u-K_a)\ge d\eta n
$$
for small enough $\eta$, so the second alternative applies. After pair counts are exposed the graph degree on mixed pairs is at most $2D$ because each pair uses two letters. All words corresponding to the same $g$ also have the same total. The triangle inequality followed by (2) there gives (1) with the sum over totals already included.

At $\rho=1/2$ all products of the signs $(-1)^{T^i X}$ are covered. In particular any fixed positive deficit in $u/n$ below $1/2$, with $|H|$ polynomial, suffices for decay to every inverse power. The same holds for a fixed positive excess. At $|u-n/2|=O(\sqrt n)$, [W2875](https://research-crafter.com/p/collatz/docs/W2875) gives a product of only $O(\log n)$ final signs with correlation $\gg n^{-3/4}\sqrt{\log n}$ for each positive odd multiplier through $n^{1/8}$. For comparison in (1) one can take $H=1$. Thus no such uniform bound holds through the central line. We have no assertion of a matching example at every point of the line with $\ell$ proportional to $n$.

### The signed clock sums on the actual starts

Use [W2861 §1](https://research-crafter.com/p/collatz/docs/W2861) notation with $t$ letters and $n$ odd steps. For any fixed $0<\zeta<2$ and $M,B>0$,
$$
 \boxed{\displaystyle
 \sup_{\substack{0<|h|\le 2^{(2-\zeta)n}\\3\nmid h}}
 \sum_{t\ge n}(1+t)^B\sup_{F_t}
   \left|2^{-t}\sum_{\substack{1\le x\le 2^t\\ K_t(x)=n}}
         F_t(w(x))\,e(hx/2^t)\right|
                         \ll n^{-M}.}                                \tag{2}
$$
Here $h$ is an integer, even or odd. One can use the same bounded-degree real products on the $t$ parity letters as above. The unweighted case includes both $D_n(h)$ and $L_n(h)$, every truncation in [W2841 (1)](https://research-crafter.com/p/collatz/docs/W2841), and absolute values before summation in time.

Indeed for $|t-2n|\le\zeta n/2$, the number $\log|h|$ is at most $t-\zeta n/2$. Apply PhaseChanges directly with the whole even part paired, leaving an initial singleton if necessary, at bias $1/2$, $q=1$ and a sufficiently small fixed $\eta$. The frequency is prime to three. The parity bijection allows either set of representatives including the endpoint $2^t$ in place of zero. Retain the exact count via $g$. Take the power in that estimate larger than $M+B+2$. Outside this time band use the binomial probability $2^{-t}\binom tn$, exponentially small in $t$ since $|n/t-1/2|$ is bounded below.

The required estimate in [W2755 (3)](https://research-crafter.com/p/collatz/docs/W2755) and its equivalent tests is **exponential** in $n$. Even (2) for every fixed $M$ does not prove that estimate. There is no uniformity here as $\zeta\downarrow0$.

## 2. Intervals and all the pair counts

Use the notation of [ParityComparison §1](ParityComparison.md) with the following choices. Fix $0<\rho<1$ and $A,M>0$. Give all $n$ letters the independent law of mean $\rho$. Take any contiguous segment of pairs occupying at least a fixed positive fraction of the word. Reveal everything else and the individual pair counts on this segment, calling this information $g$. Let $E_g$ be any product restriction on mixed orders. More generally it can be an event with indicator a product of local indicators with a fixed bound on the interaction degree on the remaining choices. For $Y_q=[q^{-1}X]_{2^n}/2^n$ we have at **every sufficiently large $n$**,
$$
 \boxed{\displaystyle
 \sum_g\Pr(g)\sup_{q,I,E_g}
 \left|\Pr(Y_q\in I,E_g\mid g)-|I|\Pr(E_g\mid g)\right|
                          \ll n^{-M}}                                \tag{3}
$$
where $1\le q\le n^A$ is odd and $I$ is a circular interval. There is no restriction on $K_n$.

In fact use the first alternative in PhaseChanges (1a) for all $1\le v\le n^{2M+4}$, choosing its $\eta$ less than half the paired fraction. Both $\nu_3(v)$ and $\log q$ are $O(\log n)$ so every fixed exterior word is allowed. Apply the elementary interval inequality of ParityComparison (6) at $V=\lfloor n^{2M+4}\rfloor$. Its error $O(V^{-1/2})$ is paid once. Summing the Fourier errors over $v,q$ costs at most $n^{2M+4+A}$, absorbed by choosing a larger power in PhaseChanges. Although the test may depend on the revealed data, the sum over frequencies and moduli was taken outside the supremum.

Thus ParityComparison (7) holds without exceptions for this $g$, by exactly the same interval lifting and reciprocal partial summation. The comparison now has a positive fraction of paired positions, which can be chosen as small a fixed fraction as desired.

### What can be observed jointly for ordinary inputs?

Let $X$ be uniform on the integers of $[u,w)\subseteq[0,2^n)$ in residue $c\bmod q$ with $q$ odd, $q\le n^A$, and $w-u\ge2^n/n^A$. Compare with $n$ independent fair parity bits. The laws of the following data have total variation distance $O_{A,M}(n^{-M})$, with constants also depending on the paired fraction.

* All letters outside the paired part and all counts inside it.
* In addition, the answers to up to $A\log n$ adaptive binary queries of individual letters. The decisions on what to read may use the entire first set of data and the previous answers.

In the fair law each word has weight $2^{-n}$. Given $g$ each transcript leaf uses only a product of restrictions. In (3) pass to the translated interval for $(X-c)/q$ as in ParityComparison §5. Sum over at most $2^{A\log n+1}$ possible leaves. Normalizing by the actual probability of the input restriction costs $O(n^{2A})$, and its rounding error relative to $(w-u)/(q2^n)$ is exponentially small. Take the initial power larger than $M+3A+2$. This proves the claim. Complete letters before **and** after the paired part can be kept simultaneously.

For example on any of these intervals restricted further to odd inputs, the difference of the probabilities of $11$ and $00$ in the last two departures is $O(n^{-M})$ for every fixed $M$, by pairing an earlier segment. This also gives cancellation of the two corresponding residue counts modulo four. Here the bit length of the input may be $n-O(\log n)$. The central test in [W2914](https://research-crafter.com/p/collatz/docs/W2914) uses $n\sim k/(1-(\log 3)/2)$ for $k$ starting bits. The input interval there is exponentially shorter. The $101$ and $010$ of [N5458](ReferenceFlow.md) are comparisons of **two trajectories at a late deadline**. They cannot be replaced by three successive fair letters of one word.

## 3. Actual heights

Put $\alpha=\log 3$, $\rho=1/\alpha$, $p=H_2(\rho)$ and
$$
 W_n=\#\{w\in\{0,1\}^n: K_i(w)\ge\rho i,\ 1\le i\le n\}
                 \asymp 2^{pn}n^{-3/2}.
$$
For each fixed $A,P>0$, simultaneously on $1\le n-b\le A\log n$, $q\le n^A$ odd and $c\bmod q$, we obtain on **every** large $n$
$$
 \#\{2^b\le x<2^{b+1}: x\equiv c\bmod q,\ T^i x\ge x\ (0\le i\le n)\}
           =\frac{W_n}{q\,2^{n-b}}(1+O(n^{-P})).                     \tag{4}
$$
For the binary word bound and the tail truncation use [ParityComparison §§5–6](ParityComparison.md). For clarity the exact-count probabilities in the auxiliary law have inverse at most $2^{pn}$ on $k\ge\rho n$. For $k-\rho n>R\log n$ each inverse is at most $2^{pn} n^{-R\log(\rho/(1-\rho))}$. The latter bound suffices even counting all words without the input restriction. Choose $R$ and the power in (3) larger than required by $P$, $n^{-3/2}$ and the interval and modulus losses. The prefix conditions are all allowed since any one partial count uses at most one orientation.

There is no exceptional rounding case left. For a start passing the height test when $K_i<\rho i$, actual multipliers give
$$
        0<2^i-3^{K_i}\ll n2^i/x .
$$
This is impossible for $i\le b-2\log n$ by integer separation, and for the remaining $i$ by the following standard consequence of the same Subspace Theorem. There are only finitely many pairs $r,s\ge1$ with $0<|2^r-3^s|\le2^{r/2}$. Use the vector $(2^r,3^s)$, forms $X-Y,Y$ at infinity and coordinate forms at two and three. Their product is at most $2^{-r/2}$ and the ratio would tend to one on an infinite sequence. No fixed rational line can hold such a sequence. Conversely the word barrier implies the height test by positivity of the affine correction.

The equality and upper-tail count comparison of ParityComparison (8) likewise holds for every sufficiently large length. At the $3/5$ slope the equality-to-tail ratio tends to $1/3$ on dates divisible by ten. This still does not reach the much smaller input cutoff of [N5796](https://research-crafter.com/p/collatz/map?step=N5796).
