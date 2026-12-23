# The arithmetic positions alone allow opposite labels

**Control for [CommonReturn](CommonReturn.md).** Keep its $G,L,D,r,H,P,\rho,\alpha$ and sampling. This constructs a separate auxiliary coloring at each level. It does not assert that any integer fails.

Write $\omega=2-\alpha$. Choose a frequency $1\le\lambda\le j^C$ such that
$$
        \lambda\omega\in\mathbb Z,\qquad
        \left|\{\lambda\}-\frac1{4G}\right|\le\frac1{GL^8}.
$$
Indeed $1/\omega$ inherits a finite irrationality exponent from [the linear forms estimate](SmoothTripling.md), since $|a-b\omega|=|a-2b+b\alpha|$. As in [EntryLag](EntryLag.md#proof), choose a convergent of $1/\omega$ with denominator at least $10GL^8$ and at most polynomial in $j$. The multiples by integers from one to this denominator lie within one grid spacing of a permuted grid. Take $\lambda$ one of these multiples.

Assign $f(y)=\mathbf1_{\{\lambda\log_2 y\}\ge1/2}$. On a fixed positive fraction of starts, all the [CommonReturn](CommonReturn.md) **label** conditions (3) hold for $f$ simultaneously and the positive-to-reverse transition occurs at $d=1$. This also works with the larger original box exponent $r_0=\lfloor\delta\sqrt j\rfloor$ for sufficiently small fixed $\delta>0$ depending on $\nu$.

To see it, fix the starting phase in $[1/8,1/4]$. This has positive lower probability uniformly in the tile selections. Indeed over one octave the uniform log measure sees $\lfloor\lambda\rfloor$ full cycles and the ordinary integer measure is comparable. There are only polynomially many interval endpoints, each affecting a bounded number of exponentially short relative tiles. For each allowed move,
$$
  \lambda(\alpha m-\ell)\equiv \{\lambda\}(2m-\ell)
           \equiv \tfrac12+O(L^{-7})\pmod1,
$$
since $2m-\ell=2G+O(P+H)$. Also $\lambda\alpha G\equiv 1/2+O(L^{-8})\pmod1$. Thus every depth $i\le D+1$ and the power $3^{iG}X$ have phase equal to the original phase plus $i/2$ up to $O(L^{-5})$ modulo one. Polynomial frequency makes projection and additive rounding errors exponentially small. The additional powers $3^a$, $0\le a\le r_0$, perturb phase modulo one by at most $2a\{\lambda\}$, below $1/16$ by choosing $\delta$ small. Thus the required alternating colors persist. The actual finite meeting identities of CommonReturn are independent of labels, so under their inputs they too hold on this set after discarding vanishing mass.

Even the fraction of one-step violations $f(Tx)\ne f(x)$ on a uniform octave at these heights is $O(1/G)$. The two shifts in log coordinates are $-1$ and $1-\omega+O(1/x)$, so the phase moves by $O(1/G)$ modulo one. Only phase intervals of this width near the two boundaries contribute. This coloring need not be constant on complete trajectories, including all intermediate states in a meeting. The example leaves open the obstruction supplied by true permanent outcomes.

## A finite test including every state up to the joins

For the radius $r$ of CommonReturn, the same coloring can even be required to stay constant on every individual trajectory from launch to the earlier meetings specified here, simultaneously for all sequences and all offsets. Use the proof of CommonReturn with only $n=\lfloor j/L^3\rfloor$ further steps after exposure of $W$ bits. The total merger exception becomes
$$
             O(D\sqrt j/(L^4\sqrt n))=O(L^{-1/2})=o(1),
$$
which suffices for this positive-proportion control. These earlier mergers also imply the original later value equalities by determinism. The color agreement along all intermediate states is required only through the earlier meetings.

Here are details of the simultaneous count bound. Through exposure of $W$ bits, impose the same count concentrations as in CommonReturn at all earlier dates too. A union over $O(W)$ dates still has negligible cost. After exposure, in each group the number parameter $R$ (one plus log number of forms) is $O(r)$, log offsets are $O(W)$ and the exponent span is $O(\sqrt j/L^4)$. For each form $z$ use the centered count $K_t(z)-t/2$ from this new origin. We claim
$$
    \mathbb E\max_{z,\ 0\le t\le n}|K_t(z)-t/2|^2\ll n .
$$
Use fair bits on the remaining quotient, paying a factor at most two to transfer to the progression. As in [the shifted-family bound](OrderedDeadline.md), up to $u_0=\lceil C(W+r)\rceil$ the maximal binomial tails summed over forms give a second moment $O(u_0 R)$ by integrating the smaller of that sum and one. Over a following block $[u,\min(2u,n)]$, doubling from $u_0$, keep one representative per surviving form at its beginning. The conditional second moment of each maximal centered increment on the block is $O(u)$ by the fair maximal inequality. Bound the maximum squared by the sum of squares and use N5010 to get $O(u+\sqrt{ju}/L^4)$ for the expectation. Add the square roots over the geometric blocks, including the initial bound. This proves the claim since $u_0R=O(j/L^8)$ and $n\asymp j/L^3$.

By a union bound over $D+2$ groups the maximal deviations after exposure are at most $G/100$ outside probability $O(Dn/G^2)=o(1)$. Including the exposure segment the deviations are at most $G/50$. For a start $y$ and any date $t$ through the earlier merger, the phase increment modulo one is
$$
     \{\lambda\}(2K_t(y)-t)+o(1),
$$
uniformly, since all intermediate states exceed $2^{3j/4}$ and $\lambda\omega$ is integral. This increment is smaller than $1/32$ in magnitude for large $j$, within the retained phase margins. Thus even exact color agreement with all intermediate steps on these finite paths can coexist with all the reverse neighborhoods. The coloring changes with the level. None of the observed paths reaches one before this cut. In particular a zero color supplies no genuine success, and a one color supplies no permanent failure.
