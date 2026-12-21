# Simultaneous reverse paths must agree on their first switch distances

**Conditional written proof for independent review under [N5116](SpacedReturns.md).** Assume [N5011](EndpointBoxes.md) with its score inputs including N4463, [EntryLag](EntryLag.md) including its linear forms input, and the N3169 comparison used in [ShiftBarrier](ShiftBarrier.md). All outcomes in this test are permanent. The conclusion is a necessary condition on a nonsummable population of switches.

## Result

Use dyadic $M\le j<2M$ in N5011 and write
$$
 \alpha=\log_2 3,\quad \rho=1-\alpha/2,\quad
 n=j-\rho h-p,\quad G=p+1,\quad
 w=\lfloor\gamma M\rfloor,\quad L=2^w,\quad r=\lfloor\delta\sqrt M\rfloor.
$$
Use the usual $h=2\lfloor\beta j/2\rfloor$, $p=\lfloor\nu\sqrt j\rfloor$, $A=X$, $B=3^GX-1$. Choose the ternary class separately on each tile if desired. Put
$$
     s=\lfloor\sigma j\rfloor,\quad g=G+K_s(B)-K_s(A),\quad
     D=\lceil(\ln j)^2\rceil,\quad H=j^{-\theta},\quad
     Y=2^{n-w/4}.
$$
Here $\theta>0$ is as in N5116. The other constants are sufficiently small and fixed as specified below. Write $c$ for the permanent failure indicator.

Say a start $V$ has **stable labels** if for $a=0,G$, every integer $0\le i\le r$, $|e|,|b|\le 2^r$,
$$
       c(\lfloor3^{a+i}(V+z+e)\rfloor+b)=
       \begin{cases} c(V)&a=0,\\ c(3^G V-1)&a=G \end{cases}           \tag{1}
$$
simultaneously for $z=0$ and for a common set of relative measure at least $1-\varepsilon$ in $[-L,L)$. The set can depend on the start. Take $\varepsilon=1/100$.

If there is a permanent failure, the proportions of the following **positive** starts ($c(A)=0,c(B)=1$) still have divergent sum with weight $1/j$.

* The central start has stable labels, $|g|\le\sqrt j\ln j$, and has two integers $1\le d_+,d_-\le D$.
* For at least half the integer pairs
$$
        |m-g/\rho|\le P=\lfloor\kappa\sqrt j/D\rfloor,
             \qquad H\le\alpha m-\ell\le 2H,                            \tag{2}
$$
there is a chain of starts $X_{-d_-},\ldots,X_0=X,\ldots,X_{d_+}$ in the sample with **all** starts satisfying (1) and agreeing modulo $2^s$. Each adjacent join from $3^GX_i-1$ to $X_{i+1}$ has the same first entry integer at or below $Y$, with entry dates differing by $\ell$ and adjusted odd counts differing by $m$ as in N5116. Both arms on every edge reach this floor by date $j/4$ and reach the smaller N5116 floor as well. Hence these are also exact joins at that smaller floor.
* Both outermost starts have reversed labels $(1,0)$. At $0<i<d_+$ the labels are $(1,1)$ and at $-d_-<i<0$ they are $(0,0)$. In particular **both distances are common to every such chain**, even if all the intermediate starts differ. There are $\gg\sqrt j H/D$ distinct reverse starts on **each** side. This improves the count by a factor $D$ for the retained population. They have full reverse boxes, including the shifts, and log distances from $X$ between $H/2$ and $3DH$.

There is a deterministic restriction that can be tested without constructing chains. Let $M_c(I)$ be the ordinary mean of $c$ on the integers of a real interval $I$ and define
$$
         F_X(u)=M_c(3^u[X-L,X+L)).
$$
For **every** $-d_-\le i\le d_+$, the pair
$$
                         (F_X(ig),F_X(ig+G))                           \tag{3}
$$
is within $1/10$ in each coordinate of the indicated label pair. Consequently $d_\pm$ can be read off from this single sequence of local means. The required summable upper bound for starts passing all these tests remains open.

## 1. Cost of unstable starts in either orientation

Let $E_j$ be the probability that (1) fails, irrespective of the two central labels. Use the window, weights and scores of [PowerRuns §1](PowerRuns.md#1-what-has-to-be-paid-for). The estimate in [N5011](EndpointBoxes.md#enforcing-the-boxes), including [the shift extension](EndpointBoxes.md#an-additional-shared-shift), gives
$$
 \sum_{j=B_0}^{J-1}\frac{\lambda_j E_j}{G\sqrt j}
 \ll \varepsilon^{-1}
       \left(\frac{\sqrt\gamma}{\nu}+\frac\delta\nu+
                    \sqrt{\frac\delta\nu}+o(1)\right)(S+R)+o(1),      \tag{4}
$$
where $B_0$ denotes the window bottom. Indeed use the unshifted family test relative to its own center, the comparison of the high center with $3^G X-1$ (included in the unshifted family), and for each fixed real shift compare both centers to their shifted copies and apply the family test again. Integrate over shifts and use Markov. These charges use only discrepancies **within** a side. Neither the sign of the original pair nor that of a reverse or intermediate pair occurs in the bound.

Choose the tile and predictor parameters first, then $\nu$ small, and $\gamma,\delta$ sufficiently small that a fixed multiple, say $100$, of (4) uses less than $Q/4+o(1)$ by the score domination. One can then take $\beta>0$ arbitrarily small as needed below. To check uniformity, the comparison in [N4953](TileChoice.md) uses upper bounds on the binary and ternary depths and the deviations of their prescribed counts. The endpoint count deviations are at most $1+p/2$, independent of $h$. In [PowerRuns §2](PowerRuns.md#charging-the-two-costs) the available interval lengths and seed allowance improve when $\beta$ decreases and the derivative of the relocated level stays bounded below by $1/2$. The upper length requirement for fitting the tiles inside larger cells there follows from the fixed tile exponent $\eta/64$ and relocated level at least $M/2$. Thus no inverse power of $\beta$ enters (4). We choose the remaining parameters within these allowances.


## 2. Matching at a higher floor

For each retained prefix and lag (2), the shifted-record marginal comparison of [EntryLag](EntryLag.md#proof) holds at $Y$ with total variation $O(1/D)$. Here are the changes needed for the higher floor.

Take $u=\lfloor w/128\rfloor$ and $\gamma$ small relative to the tile exponent. In the first coupling from the selected tile after $s$ steps use $\lfloor u/8\rfloor$ odd updates. The total elapsed time to matching is at most $6\lfloor u/8\rfloor$ off exponentially small word tails and the N3169 comparison error $O(j^{-5})$. The image intervals have log length at least half the tile exponent times $j$ and initial stride exponent at most $3h/2+G+s$. Choose $\beta,\sigma$ sufficiently small after $\gamma$ so this exponent satisfies the seed allowance. As in [N5091 §1](OrderToFloor.md#the-first-coupling-removes-the-tile-restriction), averaging the tiles gives unrestricted octave draws, respecting elapsed counts and dates from time $u$ onward.

On these two octave draws expose $b'=\lfloor\lambda j\rfloor$ and $b'+\ell$ steps, with $\lambda>0$ sufficiently small after $\gamma$. Match counts differing by $m-g$. The binomial comparison costs
$$
                 O\!\left((P+1+\sqrt{|\ell|})/\sqrt{b'}\right)
                         =O(1/D).
$$
Use the same $u$ and same odd update count to remove each new progression. Its stride exponent is at most $b'+|\ell|$, within the seed allowance by choice of $\lambda$. The remaining octave log scales differ by $\alpha m-\ell$, costing $O(H)$ to match. All matches are effective by the respective dates $s+b'+u$ and $s+b'+\ell+u$, which are positive and less than $w/8$ by the small choices. Halving excludes any earlier entry at $Y$. This proves the asserted comparison. The low-prefix tail $|g|>\sqrt j\ln j$ has probability $O(j^{-5})$ by binomial tails. Both high-floor entries occur by date $j/4$ outside $O(j^{-4})$ of all starts. Use the prefix comparisons above and a further fixed small linear fraction of $j$ fair steps on each unrestricted octave. Taking $\gamma$ sufficiently small, by date $\lfloor j/5\rfloor$ their log heights are below $n-w/4$ by ordinary binomial tails. Affine corrections are negligible by halving. The [N5091 itinerary](OrderToFloor.md#2-an-itinerary-of-unrestricted-windows-for-one-arm) also guarantees entry to the smaller N5116 floor outside $O(1/D)$ of the sample, with no label conditions.

For each lag, in the conditional graph of [EntryLag](EntryLag.md#ordered-switches-alternate-within-short-chains-of-exact-joins), take both segments of length at most $D$ from each positive edge to its first reverse. The positive mass lost by open ends or excessive lengths is $O(1/D)$. Within each direction all such segments are disjoint by edge occurrences, including endpoints. Thus deleting a segment containing **any** unstable start, late high entry or missing entry at the smaller floor costs, in both directions together, at most twice the mass of such edges. Average the fraction of bad lags within each prefix, then average the prefixes. Markov excludes positive starts failing for more than half their lags at total cost
$$
                            4E_j+O(1/D).
$$
The constants in the last term may depend on all fixed choices. Fractional graph decompositions work because a central edge with no acceptable occurrence contributes its full weight to excluded occurrences. The $O(1/D)$ loss is summable with weight $1/j$ and hence contributes $o(1)$ to the moving windows. The charge (4) and [PowerRuns (2)–(3)](PowerRuns.md#1-what-has-to-be-paid-for) imply that the retained positive mass, with the $1/j$ weight, still has divergent sum under a failure.

## 3. Rigidity across lags

For a retained segment let $X_i$ be its start $i$ steps from $X$, allowing negative $i$. Summing the exact-join formula of [N5116](SpacedReturns.md#what-an-exact-join-does-to-the-starting-height) gives
$$
    \log_2(X_i/X)=i(\alpha m-\ell)+O(Dj/Y).
$$
Thus $X_i$ differs from $3^{im}2^{-i\ell}X$ by $O(Dj2^{w/4})=o(L)$, and the dilation factor differs from one by $O(DH)=o(1)$. For $I=[X-L,X+L)$ and $a=0,G$, the mean
$$
                          M_c(3^{a+im}2^{-i\ell}I)
$$
therefore differs by at most $\varepsilon+o(1)$ from the corresponding actual label at $X_i$ by (1) and relative symmetric difference.

Compare that mean with $F_X(a+ig)$. Apply the binomial smoothing of [ShiftBarrier](ShiftBarrier.md#smoothing-up-to-the-contraction-time-of-the-interval-length) for $t=\lfloor w/4\rfloor$ steps to the first interval and $t+i\ell$ steps to the second. Both lengths have log size $w+o(w)$ and $|i\ell|=o(w)$ uniformly. Even along the worst branch the lengths retain log size at least $w/2$, so the accumulated errors are $o(1)$. The final powers of two are identical. By binomial translation the difference of means is bounded by
$$
 \ll\frac{|i|\cdot|m-g-\ell/2|+1+\sqrt{|i\ell|}}{\sqrt w}+o(1)
      \ll \kappa/\sqrt\gamma+o(1).
$$
This uses $\rho m-g=O(P)$ and (2). Take $\kappa$ sufficiently small after $\gamma$. This proves (3) with the asserted error.

Two successful paths with different first reverse distances would give different actual labels at the shorter distance, contradicting (3) there. Thus both distances are common to all successful lags. The continued-fraction argument in N5116 supplies $\gg PH$ lags in (2). With the distances now fixed, the linear forms argument there makes their reverse starts distinct on each side, proving the count. All successful paths here give the same local binary pattern (3).

As a further deterministic exclusion, whenever two slots $(i,a),(k,b)$ in (3) have opposite labels, one must have
$$
                      |(i-k)g+a-b|\gg\sqrt w.
$$
Indeed the difference of the two means is at least $4/5$. Smoothing both by $t$ steps as above bounds it by $O(|(i-k)g+a-b|/\sqrt w)+o(1)$. This rejects a path as soon as two opposite slots are too close, but leaves open patterns in which all oppositely labeled slots are far apart.
