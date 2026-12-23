# All first count ties through the binary length cancel inside the box

**Conditional proof for independent review under [N5401](ReferenceSign.md).** The cancellation here uses [N3169](https://research-crafter.com/p/collatz/map?step=N3169) for joint time and progression comparison, [W1634 §§1–2](https://research-crafter.com/p/collatz/docs/W1634) and its inputs including N3330. It does not use a Brownian approximation to the block selection. The last section applies the separate N5401 limit.

## 1. What can be discarded

Use $T(2z)=z$, $T(2z+1)=3z+2$. For uniform integers $2^K\le a<2^{K+1}$ set $x_0=a,\ x_1=3a+2$. Write $k_j(x)$ for the number of odd departures before date $j$ and
$$
 G_j=1+k_j(x_1)-k_j(x_0),\qquad
 \sigma=\min\{j\ge1:G_j=0\}.
$$
Use infinity for an empty minimum. The counts include the initial tag one on the second arm. A tie need not mean equal integers. Let $E_j$ mean the two pairs $(T^j x_i,i+k_j(x_i))$ are distinct. Both $G_j$ and $E_j$ depend only on the lowest $j$ input bits. Off $E_j$ the two paths agree from then on.

Set $P(a)=6561\,{\bf1}_{a\equiv5651\ (6561)}$, $f_s$ for no visit to $\{1,2\}$ through date $s$, and $D_s=f_s(x_0)-f_s(x_1)$. Let $I$ be the block of $a$ of length $2^{K-\lfloor K/2\rfloor}$. For **any** $|w_I|\le1$, uniformly in integer $s\ge K$ or infinity,
$$
 \boxed{\quad
  \left|\mathbb E_a w_I P(a)D_s\,{\bf1}_{\sigma\le K}\right|
       \le K^{-1+o(1)} .\quad}                                      \tag{1}
$$
One can insert an arbitrary sign **per first tie date and block**, or even per first-tie prefix and block. This includes the literal N5401 box. Thus the error is $K^{-1/2+o(1)}$ after its normalization. We give the two different reasons for cancellation.

## 2. Earlier ties cancel in every block

Fix a sufficiently small $0<\delta<1/4$. Condition on one block, the progression, and any residue $a\bmod 2^j$ specifying the first tie at $j\le\delta K$. Then
$$
 T^j x_0=2^{-j}3^{k_j(x_0)}a+c_0,\qquad
 T^j x_1=2^{-j}3^{k_j(x_0)}a+c_1 .
$$
The coefficients of $a$ agree exactly. On this fixed class both corrections are constant and have magnitude at most $2^{2j+3}$ by the affine recursion, including the initial two. Thus the two outputs run over progressions of the **same** stride $3^{8+k_j(x_0)}$ in intervals of the same length $\gg 2^{K/2-j}3^{k_j(x_0)}$, translated by at most $2^{2j+4}$. Both outputs are at least $2^{K-j}$.

Apply the short-interval proof of [the single-progression comparison](TriplingBalance.md#a-uniform-single-progression-estimate) with polynomial accuracy $K^{-4}$, as in [N5249 §2](SignedReversals.md#2-recover-middle-bit-contrasts-up-to-bounded-total-error). For precision take $l=\lfloor\eta K\rfloor$ odd updates there, choosing $\eta$ small first and then $\delta$ so $9\eta+(1+\log_2 3)\delta<1/2$ and $8+j$ fits the N3169 seed allowance at that accuracy. The retained initial halvings and gaps cost at most $5l$ dates, so no hit occurs before that cut by halving. The joint comparison keeps the elapsed time, hence uses the correct remaining deadline from $s-j$ on both arms. Rounding and word errors are exponentially small by the displayed length inequality. No invariance at a common finite date is assumed. Replacing each progression by the ordinary mean costs $O(K^{-4})$. The two ordinary means differ exponentially little by the endpoint translation bound. Thus the **conditional** signed mean is $O(K^{-4})$ on each class. Average over the disjoint first-tie prefixes. The fixed multiplier costs at most 6561, regardless of how many such prefixes occur.

## 3. Later first ties almost always lead to meeting

Drop the mask and the fixed multiplier in upper bounds for absolute errors, costing a constant. Under full-octave sampling the first $K$ low bits are exactly fair. We show
$$
             \Pr(\delta K<\sigma\le K,\ E_K)\le K^{-1+o(1)} .          \tag{2}
$$
This proves (1), since $\{1,2\}$ is closed, so equal states by $K$ have identical $f_s$ for $s\ge K$.

First control the offset at the tie. With
$$
 C_j=3^{(-G_j)_+}T^j x_1-3^{(G_j)_+}T^j x_0,\qquad
 Z_j=|C_j|3^{-|G_j|},
$$
W1634 §2 gives $\sup_{j\le K}\mathbb E\sqrt{Z_j}=O(1)$ for this fixed start. Hence outside probability $O(K^{-4})$ all $Z_j\le K^{10}$. At a tie $|C_j|=Z_j$. Given the prefix **through that tie**, the unused bits are fair, and the first arm has odd slope in the unused quotient. The N3330 bound recorded in W1634 §2 gives
$$
       \Pr(E_K\mid\text{prefix through }j)\ll
       \min\{1,\sqrt{\ln K/(K-j)}\}
$$
for $j<K$ with $|C_j|\le K^{10}$. We use just the bound on the offset at $j$ when conditioning. In particular we impose no restriction on future bits. First ties between $\delta K$ and $K/2$ cost $O(\sqrt{\ln K}/K)$ in (2), using $\Pr(\sigma>\delta K)\le\Pr(E_{\lfloor\delta K\rfloor})\ll K^{-1/2}$.

For the final half, we claim for $K/2\le m<K$, $r=K-m$,
$$
                  \Pr(m<\sigma\le K)\le \sqrt r\,K^{-1+o(1)}.        \tag{3}
$$
Indeed $G_j$ is a martingale in the low bits with increments bounded by one, since at each step each arm has a fair next parity. By the maximal bounded-increment inequality, apart from $O(K^{-5})$, its displacement after $m$ through $K$ is at most $4\sqrt{r\ln K}$. A first tie in that interval therefore requires $E_m$ and $0<G_m\le4\sqrt{r\ln K}$. Except for $O(K^{-5})$, $k_m(x_0)$ lies within $4\sqrt{K\ln K}$ of $m/2$ by its binomial law. There are $O(\sqrt{Kr}\ln K)$ possible count pairs in these ranges. Each has probability at most $K^{-3/2+o(1)}$ together with $E_m$ by W1634 (3), uniformly since $m\ge K/2$. This proves (3).

Group the remaining first ties by dyadic distances $h\le K-\sigma<2h$, $h\ge1$. Use (3) from $m=\max(\lfloor K/2\rfloor,K-2h)$, with harmless rounding, then condition at the tie and pay $O(\sqrt{\ln K/h})$. Each group costs $K^{-1+o(1)}$. A tie exactly at $K$ costs the same by (3) with $r=1$. Sum over the logarithmically many groups to prove (2).

## 4. The unresolved starts

For the original selected blocks take $s=5K$, and read the prescribed triple at $s+16$. By (1), N5249's identity and N5401 (5),
$$
 -\sqrt K\,\mathbb E_a{\bf1}_S P(a) D_s
          {\bf1}_{G_j>0\ (1\le j\le K)}
       \longrightarrow \lambda p/(1-q),
 \qquad \lambda=\mathbb E[X_g{\bf1}_{(Z_g,X_g)\in S}]>0 .             \tag{4}
$$
Positivity through $K$ is exactly $\sigma>K$, since $G_0=1$ and all changes are of size at most one. This condition is decidable from the low word alone and has probability $O(K^{-1/2})$ by N3330. This is the same scale at which the answer is measured. The estimate by itself gives no contradiction.

In fact the unconditional no-tie probability has the exact asymptotic
$$
                    \sqrt K\,\Pr(\sigma>K)\longrightarrow2/\sqrt\pi . \tag{5}
$$
To see this, fix $j$ first, and restart W1634 (2) after every length-$j$ prefix with $\sigma>j$. Such prefixes are live, though later ties need not be absorbing. Thus
$$
 \lim_{K\to\infty}\sqrt K\,\Pr(\sigma>j,\ G_K>0)
   =\pi^{-1/2}\,\mathbb E[{\bf1}_{\sigma>j}(U(G_j,C_j)+G_j)].
$$
The stopped gap is a martingale with mean one. The first term in this expectation is $1+o_j(1)$ by [W2564 (5)](https://research-crafter.com/p/collatz/docs/W2564), since $U(G_j,C_j)-G_j\ll\sqrt{\ln(2+Z_j)}$ on $\sigma>j$, $\mathbb E\ln(2+Z_j)=O(1)$ and $\Pr(\sigma>j)=O(j^{-1/2})$.

To justify replacing $\sigma>j$ by $\sigma>K$, the first moment of $|G_K|$ on $j<\sigma\le K$ is bounded by
$$
 \mathbb E[{\bf1}_{\sigma>j}U(G_j,C_j)]-1=o_j(1)
$$
by submartingale monotonicity and $\mathbb E[{\bf1}_{\sigma>K}G_K]=1$. This controls the scaled probability when $G_K>\eta\sqrt K$ for fixed $\eta>0$. For $0<G_K\le\eta\sqrt K$ the unrestricted scaled probability tends to $(U+1)(1-e^{-\eta^2})/\sqrt\pi$ by W1634 (2). Let $j\to\infty$ and then $\eta\downarrow0$. This proves (5).

By [PrefixCancellation §4](PrefixCancellation.md#4-blocks-polarization-and-real-deadlines) dropping $P$ in the original aggregate signed sum costs $o(1)$ after scaling. Apply (1) again with $P=1$, for which the same proof works. Dividing by (5) now yields an **ordinary conditional expectation** without a growing multiplier:
$$
 \mathbb E_a[{\bf1}_S(f_{5K}(3a+2)-f_{5K}(a))\mid \sigma>K]
             \longrightarrow \frac{\sqrt\pi\,\lambda p}{2(1-q)} .     \tag{6}
$$
Here one conditions on the count lead alone. The box remains inside the expectation. Nonpositive lower limit in (6) would rule out even a single permanent failure on the stated inputs. We do not obtain this last inequality.

## 5. A finite lower bound for the mean absolute gap

For fair words, $U=U(1,2)=\lim_j\mathbb E|G_j|$ in W1634. Reorient the two arms when necessary so that their current relation reads $y=3^d x+e$ with $d\ge0$. At each date the next increment in expected absolute gap is one if $d=0$ and $e$ is odd, and zero otherwise. This follows from the two equally likely parities of $x$ and the zero drift of the signed gap. After taking one step, the new gap before reorientation is $d'=d+(y\bmod2)-(x\bmod2)$. The new intercept is $Ty-3^{d'}Tx$ if $d'\ge0$, or $Tx-3Ty$ if $d'=-1$. It is independent of the high quotient once the parity of $x$ is fixed, and either arm still has fair unused bits.

Starting at $(1,2)$, accumulate these nonnegative increments through 220 updates. Keep a branch after each update only if $d\le6$, $|e|\le128\cdot3^d$ and $(d,e)\ne(0,0)$. Any discarded branch can only add nonnegative future increments. The [integer certificate](check_first_tie.py) counts the retained paths with exact multiplicities and compares the recurrence independently against all words through length 14. It gives
$$
                          U>2357/1000 .
$$
This lower bound measures the available unsigned mass. It does not lower-bound the signed discrepancy.
