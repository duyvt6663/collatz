# One reverse depth works for every sequence of allowed shifts

**Conditional written proof for review under [N5116](SpacedReturns.md).** The upper bound uses [N5010](AffineFamilies.md) via N3330 and the [N4955 linear forms estimate](SmoothTripling.md) only for counting and spacing the shifts. The application to one failure uses [N5011](EndpointBoxes.md) with its stated comparison inputs and the new depth choice of [N5120](OrderedChains.md). [Finite checks](check_common_return.py) cover the integral lifting and packing identities.

## Result

Write $c$ for the permanent failure indicator, $\alpha=\log_2 3$, $\rho=1-\alpha/2$, $L=\ln j$. Take
$$
 h=2\lfloor\sqrt j/2\rfloor,\quad p=\lfloor\nu\sqrt j\rfloor,\quad
 G=p+1,\quad s=\lfloor\sqrt j\rfloor,\quad
 Q=2^s3^{3h/2}.
$$
Use the N5011 tile-averaged sample of $X$ with this $h$ and an arbitrary selected ternary class per tile. For each $v\bmod 2^s$ define $\Pi_v(y)$ by rounding down to the progression of spacing $Q$ given by the selected class of the tile containing $y$ and the additional condition $X\equiv v\bmod 2^s$. Here the tiles are in the $X$ coordinate. Ignore endpoints for the moment. Use $v=X\bmod 2^s$ throughout, so $\Pi_v(X)=X$.

Put
$$
 D=\lceil L^2\rceil,\quad H=L^{-5},\quad
 P=\sqrt j/L^7,\quad r=\lfloor\sqrt j/L^{10}\rfloor .
$$
Allow every integer pair $(m,\ell)$ satisfying
$$
       |m-G/\rho|\le P,\qquad H\le |\alpha m-\ell|\le 2H.               \tag{1}
$$
Take **any sequence** of $D+1$ such pairs with cumulative sums $(M_i,B_i)$ through step $i$, starting at $(0,0)$. At each step use the prescribed integer
$$
           X_i=\Pi_v(3^{M_i}2^{-B_i}X),\qquad X_0=X.                   \tag{2}
$$
Round from the original $X$ each time. Write $V_i=3^{iG}X$.

Outside $O(L^{-2})$ of **all starts**, the following hold simultaneously for every sequence.

* Every $X_i$ is in the original sample. For $0\le i\le D$, all integers $0\le a\le r$ and $|e|,|b|\le 2^r$,
$$
   c(3^a(X_i+e)+b)=c(V_i),\qquad
   c(3^{G+a}(X_i+e)+b)=c(V_{i+1}).                                  \tag{3}
$$
The low equality holds also at $D+1$. Neither offset is required to preserve any residue class.
* Each high start at step $i$ and each low start at step $i+1$ meet exactly, with the high trajectory running $\ell_{i+1}$ steps longer. At the meeting their adjusted odd counts differ by $m_{i+1}$, counting each start's displayed initial exponent of three. The meetings precede first entry at $2^{3j/4}$, and hence at N5091's floor. They also match the corresponding original powers with the cumulative shifts as detailed below.
* If $c(X)=0$ and $c(3^G X-1)=1$, there is **one** $1\le d\le D$ for which all sequences have the reverse labels $(1,0)$ at step $d$, with labels $(1,1)$ at every intervening step. In particular, taking constant sequences gives $\gg\sqrt j/L^{12}$ distinct reverse centers on each side at log distances between $dH/2$ and $3dH$. Each has the full reverse neighborhoods in (3).

Consequently one failure would still force divergence in N5011 with these additional restrictions. For this consequence one can simply use one common ternary class, as in N5120, and mark the original centers with the larger radius exponent used there. The error has finite sum with weight $1/j$. The extra reverse neighborhoods here have a smaller radius exponent. The upper for simultaneous coexistence remains open.

## 1. A single family comparison per depth

We prove the first two assertions both for (2) and with $X$ inside its rounding formula replaced by $X+u$ for one arbitrary fixed $0\le u<Q$. Always retain the original powers $V_i$. A failure probability uniform in this fixed $u$ will suffice, without a union over $u$.

The scaled level has endpoints $2^N,2^{N+1}$ up to bounded translations, $N=j-\rho h-p$. Its equal-length real tiles have length $2^{\lambda j+O(\sqrt j)}$ for a fixed $\lambda>0$. Inside each the sample is an odd-stride progression of stride $3^{3h/2}$, up to endpoint convention. All displacements in log coordinates are $O(DH)=O(L^{-3})$. Discard this much mass at the ends of the level. At each depth there are only polynomially many aggregate pairs $(M_i,B_i)$ since both coordinates are $O(D\sqrt j)$, even though there are many more paths. In each initial tile, cut at all preimages of tile boundaries for these affine arguments. Each argument crosses at most a bounded number of boundaries since its slope is close to one. Discard inputs mapping within $2Q$ of a tile boundary, including on the identity argument, and discard subintervals shorter than $2^{\lambda j/2}$. The cost beyond the level ends is exponentially small by the odd-stride count and the polynomial number of cuts. Thus both rounding progressions and the original progression are fixed on each remaining subinterval once $v$ is fixed. In particular the rounded centers belong to the selected classes in their respective tiles. This procedure can be applied to both the zero and fixed $u$ arguments together.

Take $W=\lceil C D\sqrt j\rceil$ with $C$ large enough that $W\ge B_i+s$ always. For a fixed rounded argument, fixed source and destination ternary classes and fixed $u$, increase $X$ by $2^{B_i+s}3^{3h/2}$ while keeping $v$ fixed. This increases the output by $3^{M_i}Q$ exactly.

Consequently the low $W-B_i$ bits of each center are uniform up to exponentially small error on this subinterval. Indeed $v$ is nearly uniform, and fixing $X\bmod 2^{B_i+s}$ leaves the higher digits of the center above $s$ uniform by that odd slope after division by $2^s$. Each center has low $s$ bits $v$ by construction. The same uniformity applies separately to every displayed arm on this center, by odd lifting, and to the first $W$ bits of $V_i$. No independence is used.

Now condition on $X\bmod2^W$ and put $Z=\lfloor X/2^W\rfloor$. Run each arm $U=3^{a'}(X_i+e)+b$ for $W-B_i$ steps, where $a'=a$ or $G+a$, and $V_k$ for $W$ steps. All resulting forms are affine in $Z$,
$$
 T^{W-B_i}U=3^{M_i+a'+K_{W-B_i}(U)}Z+c_U,\qquad
 T^W V_k=3^{kG+K_W(V_k)}Z+c_k.                                     \tag{4}
$$
Indeed the step on $X$ is now $2^W3^{3h/2}$, increasing the center by $2^{W-B_i}3^{M_i+3h/2}$. This fixes the word and proves the first slope. The word for $V_k$ is fixed by the same conditioning. All offsets are integral with log size $O(W)$, by subtracting the linear top part before iteration and using the bounded rounding and shift errors, $M_i,kG=O(W)$ and at most $W$ steps of multiplication by $3/2$ plus $1/2$.

On the initial subinterval before this last conditioning, require every count used in (4) to differ from half its length by at most $C_1\sqrt j/L^4$. The binomial tail for each word costs at most $2\exp(-c C_1^2\sqrt j/L^{10})$ plus an exponentially small error. The total number of forms is at most $j^{O(1)}2^{O(r)}$, so the loss is negligible for large fixed $C_1$. This condition depends only on the exposed bits and the subinterval.

Group the first forms by $k=i$ for the low arms and $k=i+1$ for the high arms, including the corresponding $V_k$ in each group. All exponents in a group lie within $O(\sqrt j/L^4)$ of $W/2+kG$. Indeed
$$
 |M_i-B_i/2-iG|\le i(\rho P+H),
$$
by (1), and the remaining displacement is bounded by the count deviations and $r$.

The variable $Z$ runs on an odd-stride progression with at least $2^n$ terms for $n=\lfloor\lambda j/4\rfloor$. In [N5010 (1)](AffineFamilies.md) the log number of forms is $O(r)$, their log offset bound is $O(W)$, and the exponent span is $O(\sqrt j/L^4)$. Thus after another $n$ steps the probability of any surviving distinct forms in a group is
$$
        O\left(\frac{\sqrt j/L^4+\sqrt{(W+r)r}}{\sqrt n}\right)
                             = O(L^{-4}).
$$
Sum over $D+2$ groups and average the conditioning, at total cost $O(L^{-2})$. The argument holds in each initial tile up to the separately counted boundary losses.

Writing $K_v$ for the number of odd departures in $v$ steps, for $t=W+n$ each arm in group $k$ therefore has
$$
 T^{t-B_i}U=T^t V_k,\qquad
       M_i+a'+K_{t-B_i}(U)=kG+K_t(V_k).
$$
All starts are above $2^{j-o(j)}$ and $t<j/5$ for the N5011 tile parameter, so the meetings precede the indicated floors by halving. Subtract the two relations within group $i+1$ to obtain the prescribed one-step time and count shifts. Invariance gives (3).

## 2. A single depth by packing the first change

There are $\gg PH$ choices in (1) for either sign of $\alpha m-\ell$. Use [the convergent argument of N5116](SpacedReturns.md#many-choices-of-lag-with-uniform-errors) with a denominator $q\le j^{1/4}$ satisfying $q\gg j^c$ there. Each block of $q$ consecutive $m$ gives $\gg qH$ in each of the two phase intervals since $qH\to\infty$ and $P/q\to\infty$.

Use just one fixed positive phase $\Delta=\alpha m-\ell$ from this list repeatedly. Take $u$ uniform on $[0,Q)$ independently. Conditional on $v$, $\log_2(X+u)$ has bounded density on an interval of bounded length. In fact within each tile the inputs with this $v$ are spaced by $Q$ and their jitter intervals have disjoint interiors. Only adjacent tiles can overlap, and each input has conditional probability $O(Q/2^N)$ by counting progression terms. The change to log coordinates gives the stated bound.

Let $F_v(z)=c(\Pi_v(2^z))$ on the retained range, extending by zero where undefined. For any measurable binary function the set
$$
       E_v=\{z:F_v(z)=0,\ F_v(z+i\Delta)=1\ (1\le i\le D+1)\}
$$
has measure $O(1/D)$ on any interval of length two. Its first $D+1$ translates by $\Delta$ are disjoint on translating this restricted set and lie in an interval of length $2+O(DH)$.

Call $X$ a positive switch if $c(X)=0$ and $c(3^G X-1)=1$. If $X$ is a positive switch and $c(V_1),\ldots,c(V_{D+1})$ are all one, the jittered comparison in §1 puts $\log_2(X+u)$ in $E_v$ outside its exceptional mass. The event about the original $X$ is independent of $u$. Integration gives cost $O(1/D+L^{-2})$. For every remaining positive switch $X$, (3) at zero jitter gives $c(V_1)=1$, so the first zero in this list is $c(V_{d+1})$ for some $1\le d\le D$. Apply (3) at zero jitter for all sequences. This proves the common reverse assertion.

For constant sequences the log displacements at depth $d$ are $d(\alpha m-\ell)+O(Q2^{-N})$. Different choices have phase differences at least an inverse power of $j$ by the [linear forms input](SmoothTripling.md). The exponentially smaller rounding errors cannot identify two such centers. This proves the stated count and distance on both sides. The unresolved case is a simultaneous switch of the common row $(c(V_i))_i$. The argument only shows that a witness must carry all these returns together.
