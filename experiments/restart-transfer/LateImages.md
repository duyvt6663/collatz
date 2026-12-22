# Fewer exceptions for every path into an integer

**Written proof for independent review.** This strengthens the elementary incoming-path bound of [W3041 §1, N5967](https://research-crafter.com/p/collatz/docs/W3041) at its **original** deadline. It gives a second tradeoff at a longer deadline. Neither estimate assumes that any particular trajectory reaches 1. The original inputs of W3041 for the distribution of correction weights are separate.

Use $T(2u)=u$, $T(2u+1)=3u+2$, binary logs, $\alpha=\log 3$, $\rho=1/\alpha$, $p=H_2(\rho)$ and $F(E)=\bigcup_{i\ge0}T^i(E)$. Ranges of inputs and targets below contain positive integers.

## 1. The same deadline

Take
$$
        Y\to\infty,\qquad L=\lfloor\log Y\rfloor,\qquad
        U=Y^{1.0115},\qquad W=Y^{.9863}.
$$
Except for **$O(Y^{.973})$** targets $y\in[Y,2Y)$, each target is nonperiodic and all the following estimates hold on **every** path $u_0,\ldots,u_t=y$ with $u_{i+1}=T(u_i)$,
$$
 \boxed{\begin{aligned}
         u_i&>W &&(0\le i<t),\\
         u_i&>U &&(t-i\ge L),\\
         \sum_{0\le i<t,\ t-i\ge L}1/u_i
                &\ll (\log Y)/U,\\
         \sum_{0\le i<t}1/u_i
                &\ll (\log Y)/W.
 \end{aligned}}                                                       \tag{1}
$$
The first and second lines automatically apply to all proper ancestors, including even ones. The totals improve the powers $1.011$ and $.4$ respectively in W3041. In the main counting step, descendants of the **smaller** images must climb back to the target shell. Charging every one of those images the same cost as an unrestricted origin would miss the gain.

## 2. Image bounds and the cost of climbing back

We use two elementary estimates. Write $I_V=[1,V]$.

**A fixed large multiple of the bit length.** For some absolute $C$ and every integer $N\ge C(1+\log V)$,
$$
                        |T^N(I_V)|\ll V^{.95}.                       \tag{2}
$$
For clarity the elementary proof is the cut in [LinearRecords §3](LinearRecords.md), using only the original input bits after the cut. On each octave $[2^b,2^{b+1})$ take $q=.6309$, $\delta_q=1-\alpha q>0$ and $M_q=1/(3(2^{1/q-\alpha}-1))$. Cut at the last minimum $l$ of $K_i-qi$ through $\lceil C(1+b)\rceil$, with $K_i$ the odd count before $i$. The new value $w=T^l x$ satisfies
$$
       2^m(w-M_q)\le x\le 2^m w,\qquad m=l-\alpha K_l\ge\delta_q l.
$$
Indeed every suffix ending at the cut contains at most fraction $q$ odd departures. The $j$th odd step counted back contributes at most $2^{-(1/q-\alpha)j}/3$ to the affine correction at the cut. If $w\le2M_q$ there are just $O(1+b)$ pairs $(w,l)$. Otherwise $w<x$ for $l>0$ by the strict inverse suffix bound there, and $m=b-a+O(1)$ for $a=\lfloor\log w\rfloor$. Thus $l\le(b-a+2)/\delta_q$ and there remain at least $a$ tested dates after $l$ for large enough $C$. Those prefixes from $w$ have odd fraction strictly above $q$. The parity bijection over the whole octave gives at most $O(2^{H_2(q)a})$ choices of $w$. Since the pair $(w,l)$ determines the endpoint at $N$, summing $O((1+b-a)2^{H_2(q)a})$ over $a\le b$ and then over the octaves gives (2), as $H_2(.6309)<.95$. Choose the cut no later than $N$.

By the forward-closure argument of [N169](https://research-crafter.com/p/collatz/map?step=N169), for every finite set $E$,
$$
           |F(E)\cap I_V|\ll (1+\log V)|E|+V^{.95}.                  \tag{3}
$$
Process origins in any order. Keep each new chain up to its first repeated or already covered state, allowing an infinite chain. Delete its last $N$ states if finite, using $N=\lceil C(1+\log V)\rceil$. On the remaining states $T^N$ is injective across the disjoint chains since the images stay within their own fresh parts. Restricting the domain to $I_V$ gives (3).

**One bit length.** With $h=\lfloor\log V\rfloor$,
$$
                         |T^h(I_V)|\ll V^{.9655}.                   \tag{4}
$$
Inputs with more than $.609h$ odd steps cost $O(2^{H_2(.609)h})$ by the parity bijection and at most two representatives of any word. Otherwise the outputs are at most
$$
             (3^{.609h}/2^h)V+(3/2)^h\ll V^{.9655}
$$
by the elementary affine bound. Here $H_2(.609)<.9655$ and $.609\alpha<.9655$.

It follows that
$$
    |F(I_W)\cap[Y,2Y)|\ll
          (1+\log Y)(W^2/Y+W^{.9655})+Y^{.95}.                        \tag{5}
$$
At time $i<\lfloor\log W\rfloor$ an input $x\le W$ reaching this shell needs $3^{K_i}/2^i\ge Y/(2W)$ since the additive term is at most $(3/2)^i=o(Y)$. Over all length-$i$ words the mean of that multiplier is exactly one by the binomial theorem. The number of such inputs is therefore $O(W^2/Y)$ since each word has at most $2W/2^i$ representatives. Sum over the dates. From date $\lfloor\log W\rfloor$ onward apply (3) and (4). This proves (5).

## 3. The exception count

Discard the set in (5), of size $O(Y^{.973})$ because $2(.9863)-1=.9726$ and $.9863\cdot .9655<.953$. Among origins in $I_U$ mark those with $K_L>.615L$. Their number is
$$
       O\left((1+U/2^L)2^{H_2(.615)L}\right)
                    \ll Y^{.0115+H_2(.615)} .
$$
Discard their forward closures in the shell using (3). Since $H_2(.615)<.9615$, even the logarithmic factor is absorbed in $O(Y^{.973})$. This is a strict inequality, with a small margin. The integer check is $200^{2000}<2^{1923}123^{1230}77^{770}$.

For any unmarked origin in $I_U$, the image after $L$ steps is at most
$$
       (3^{.615L}/2^L)U+(3/2)^L
               \ll Y^{.0115+.615\alpha}+Y^{\alpha-1}<W
$$
for large $Y$ since $\alpha<1.585$. All subsequent visits to the shell were already discarded in (5). This proves both size assertions of (1). No remaining target can be periodic, since an arbitrary number of laps from the target itself would violate the second assertion. On any forward orbit at most $L$ visits to remaining targets are possible, since $2Y\le U$ and all later visits must be fewer than $L$ steps after the first.

## 4. Uniform reciprocal cost

Here is the charging argument, with the shell test for an ancestor chosen separately from the test for the destination. In a shell $[X,2X)$ call a site bad if it belongs to
$$
                F(T^{N_X}(I_{2X})),\qquad N_X=\lceil C(1+\log(2X))\rceil .
$$
There are $O(X^{.95}\log X)$ bad sites by (2) and (3). Any single path visits at most $N_X$ other sites of this shell because visits to them are impossible $N_X$ or more steps after its first entrance.

Use doubling shells $X=2^j U$, $j\ge0$. The total cost of sites that are not bad on any one path is $O((\log U)/U)$. Charge each bad site $z$ in its shell the amount $1/z$ to **each** remaining target it can reach. Its deterministic forward orbit visits at most $L$ of those, so the total over all remaining targets is
$$
             O\left(L\sum_{j\ge0}X^{-.05}\log X\right)
                            \ll L U^{-.05}\log U.
$$
At most $O(L U^{.95})=O(Y^{.973})$ targets can be charged more than $(\log U)/U$. Discard these as well. A path ending at a remaining target has no repetition, since any repeat would put the final state on a cycle. Thus each bad ancestor occurs at most once and all the distant ancestors exceed $U$. This proves the third line of (1). The fewer than $L$ nearby sites cost at most $L/W$. This gives the last line.

## 5. A tradeoff above the original deadline

For $N\ge C(1+\log V)$ we can replace $.95$ in (2) and (3) by a fixed $\theta<p$ after increasing $C$. Indeed [N5946 (1)](LinearRecords.md) counts all triples (minimum, first date, odd count). The first two entries determine the endpoint at the specified $N$. For this gain we use N2710 and the Subspace Theorem, with ineffective onset.

For any fixed $\eta\ge0$ with $\theta(1+\eta)<1$, let $U=2Y^{1+\eta}$ and $L_*=\lceil C(1+\log U)\rceil$. Then all but
$$
                       O(Y^{\theta(1+\eta)}\log Y)                  \tag{6}
$$
targets in $[Y,2Y)$ are nonperiodic, have all ancestors at distances at least $L_*$ above $U$, and on every path have reciprocal cost of these distant ancestors $O((\log U)/U)$. Just discard $F(T^{L_*}(I_U))$ by the improved (2) and (3), then repeat §4 with exponent $\theta$ and at most $L_*$ visits. This version alone does not cover the earlier distances between $L$ and $L_*$ of (1).

In particular one can have both a strictly positive $\eta$ and $O(Y^{p-\gamma})$ exceptions for some $\gamma>0$. For $\eta=.0115$ the count in (6) is $O(Y^{.961})$. Either result allows exceptional targets, including those visited from every sufficiently small fixed origin. A single permanently missed orbit is compatible with both results.

[The replay](check_incoming_window.py) checks the numerical inequalities as integers, the short multiplier count and the finite-chain coverage argument. The asymptotic estimates are written proofs.
