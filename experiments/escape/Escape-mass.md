# Counting several parity blocks removes the entropy loss in the high part of the escape sum

**Written argument for independent review.** At a fixed horizon, maximize a multiplier separately at each destination as in [N2782](https://research-crafter.com/p/collatz/map?step=N2782). Count the early parity decisions several times on disjoint blocks, with weights chosen so that each block has bounded total. An even-step estimate applies on the remaining suffix. The result controls the entire sum of the fast contributions with the same leading exponent as the single-path estimate. It leaves the mass of slower paths open.

## 1. Result

Use the shortcut $T$ taking even $x$ to $x/2$ and odd $x$ to $(3x+1)/2$. Let $E_n(x)$ count the even inputs before time $n$ and $K_n(x)=n-E_n(x)$. Logs are binary except for $\ln$. Put $\alpha=\log 3$, $f=\alpha-1$ and

$$
 V_n(y)=\max_{T^n x=y}\frac{3^{K_n(x)}}{2^n y},
 \qquad Q_n(B)=\sum_{1\le y\le B}V_n(y).
$$

Only positive integers enter the maximum. Put $L=\log n$. The only growth input is the following uniform estimate for $b=\log(x+1)$ and $n/b\to\infty$,

$$
 E_n(x)\ge c\big(L^2-(\log b)^2\big)-O(L\log L). \tag{1}
$$

The proof in [N2997 §3](https://research-crafter.com/p/collatz/map?step=N2997) gives $c=1/(2\log20\,\log6.185)$. The [fractional-grid proof](Fractional-grid.md) gives $c=1/(2\log53\,\log3.8989)$. The transfer below works with either input.

For $0\le a<\alpha c$ put $B_n=(3/2)^n2^{-aL^2}$. Then

$$
\boxed{0\le Q_n(3^n)-Q_n(B_n)
 \le 2^{-(\alpha c-a)L^2+O(L\log L)}.}\tag{2}
$$

In particular the fractional-grid value gives $\alpha c=0.070478533938\ldots$. One can take $a=0.07$, with error smaller than every fixed inverse power of $n$ for sufficiently large $n$. At $a=0$, the full exponent in this error bound is $0.07047853\ldots$. These estimates bound the loss on removing destinations. They supply no rate of convergence of the original sum.

Exactly the same omission bound applies to **any** sub-sum with the same nonnegative weights, including the exponent-one destination sum through $3^n$ of [N2795 §4](https://research-crafter.com/p/collatz/map?step=N2795). Keep its comparisons against all other dates through $2n$ unchanged. Each of the two limits is preserved separately.

## 2. A finite inequality for early even inputs

Take $b,J\ge1$ integers, $p=(2^J-1)b\le n$. Let $S$ consist of distinct starts $1\le x<2^b$ with pairwise distinct images at time $n$. **There is no assumption about the final heights.** Then

$$
 \boxed{\sum_{x\in S}3^{-E_p(x)}
 \le\frac1J\sum_{j=0}^{J-1}(1+3^{-J})^{2^j b}
 \le \exp\big(b(2/3)^J/2\big).} \tag{3}
$$

Use disjoint blocks $j=0,\ldots,J-1$ starting at $t_j=(2^j-1)b$ of length $m_j=2^j b$. The entrance values $T^{t_j}x$ are distinct for each fixed $j$. Also $T(u)\le2u$ for positive inputs, so these entrances lie below $2^{b+t_j}=2^{m_j}$.

A block of $m$ parities determines the starting residue modulo $2^m$. Indeed the two lifts of a residue with $i$ prescribed parities have states differing by $3^{K_i}$ at date $i$, so the next parity distinguishes them. Thus at fixed $j$ the words on $S$ are all distinct, and with $e_j(x)$ the even count in that block,

$$
 \sum_{x\in S}3^{-J e_j(x)}
 \le \sum_{w\in\{0,1\}^{m_j}}3^{-J\,\#0(w)}
 =(1+3^{-J})^{m_j}.
$$

For each start, $3^{-E_p(x)}$ is the geometric mean of the $J$ summands $3^{-Je_j(x)}$. Apply the arithmetic-geometric mean inequality before summing over $x$. The exponential bound follows from $m_j\le2^{J-1}b$. This uses no statistical independence.

A companion count follows from the same encoding. If $E_p(x)<J(w+1)$ on $S$ for an integer $w\ge0$, each start has some block with at most $w$ even inputs. List its index and the even positions, padding unused places with a sentinel. This gives

$$
 |S|\le J(2^J b+1)^w. \tag{4}
$$

The [Lean module](../../Collatz/EscapeBlocks.lean) proves the first inequality of (3) after multiplication by $J$ (`block_mass`) and the count (4) (`block_count`). It uses rational weights and natural numbers.

## 3. Proof of the truncation estimate

Choose one maximizing start for each $B_n<y\le3^n$. Distinct destinations give distinct final images. Such starts exist because $2^n y$ maps to $y$ and all preimages are at most $2^n y$. Each chosen start contributes exactly

$$
 \frac{(3/2)^n}{y}\,3^{-E_n(x)}<2^{aL^2}3^{-E_n(x)} .\tag{5}
$$

First discard starts $x\ge2^b$ with $b=\lceil L^3\rceil$. Here is a direct estimate, using the parity count from [N2782 §4](https://research-crafter.com/p/collatz/map?step=N2782). It applies to the chosen starts even when another preimage ties.

A winning contribution is at most $1/x$ since $T^n x\ge 3^{K_n(x)}x/2^n$. In a band $2^{r-1}\le x<2^r$, use $h=\min(r,n)$. Those with $K_h\le3h/5$ have distinct positive images at date $h$ bounded by $2^{r-h}3^{3h/5}+(3/2)^h$, by iterating the affine maps. The others number at most $2^{r-h}(5/2)^h/(3/2)^{3h/5}$ by weighting words by $(3/2)^{K_h}$. Each of the three terms is at most $2^{r-h/50}$, as follows by raising to power 50. The band's mass is at most $6\cdot2^{-h/50}$. There are only $O(n)$ bands since $x\le6^n$. Their sum for $r>b$ is $O(2^{-b/50}+n2^{-n/50})$.

For the remaining starts take $J=\lceil 8\log L\rceil$ for sufficiently large $n$. Then $p=(2^J-1)b=O(L^{11})$ and $b(2/3)^J=o(1)$. Thus (3) gives

$$
 \sum_{x\in S}3^{-E_p(x)}\le 1+o(1).
$$

At date $p$ every entrance has $\log(T^p x+1)\le b+p=O(L^{11})$. Apply (1) on the remaining $n-p$ steps. Uniformly over all these starts,

$$
 E_n(x)-E_p(x)\ge cL^2-O(L\log L).
$$

The squared logarithm of the new bit length is only $O((\log L)^2)$. Insert this bound into (5) and sum using (3). After restoring the large-start tail we obtain (2).

## 4. An extension for much larger lists of starts

There is also an estimate without the factor $1/y$. For $0<\rho<\exp(-\ln\alpha/\ln3)$, choose

$$
 \rho\exp(\ln\alpha/\ln3)<\sigma<1.
$$

For every set $S$ of starts below $2^{\lceil n^\rho\rceil}$ having distinct $n$-step images,

$$
 \sum_{x\in S}3^{-E_n(x)}
 \le 2^{-\alpha c(1-\sigma^2)L^2+O(L\log L)}.\tag{6}
$$

For example $\rho=.65,\ \sigma=.99$ work. The left side is exactly the sum of the corresponding multipliers after division by $(3/2)^n$.

Put $b=\lceil n^\rho\rceil$. Starting at $t_0=0$ take $m_j=\lceil b+ft_j\rceil$ and $t_{j+1}=t_j+m_j$. Since $T^t x+1\le(3/2)^t(x+1)$, the entrances are below $2^{m_j}$. The recursion gives $b\alpha^j\le m_j\le(b+1)\alpha^j$ by comparison with the recursions without rounding and with an added unit per step. Take $J=\lfloor(\sigma-\rho)L/\log\alpha\rfloor$ so that $t_J=O(n^\sigma)$. Write $s_j=\log_3(Lm_j)$. A Riemann sum gives

$$
 \sum_{j<J}\frac1{s_j}\ \longrightarrow\
 \frac{\ln3}{\ln\alpha}\ln(\sigma/\rho)>1.
$$

Indeed $s_j=(\rho L+j\log\alpha+O(\log L))/\alpha$. Therefore there exist positive weights $\lambda_j\le1/s_j$ summing to one, obtained by normalizing $1/s_j$. For each $x$, apply weighted arithmetic-geometric mean to $3^{-e_j(x)/\lambda_j}$. Using the distinct words in each block gives

$$
 \sum_{x\in S}3^{-E_{t_J}(x)}
 \le\sum_{j<J}\lambda_j (1+3^{-1/\lambda_j})^{m_j}
 \le e^{1/L}.
$$

Now use (1) on the suffix with initial bit length $O(n^\sigma)$, obtaining (6).

## 5. Exactly what is still needed

For any sequence $B_n\le3^n$ tending to infinity, the mass removed from the full row tends to zero **if and only if** every fixed positive start satisfies $T^n x\le B_n$ eventually. If all starts eventually satisfy the cutoff, fix $b$. All starts below $2^b$ satisfy it simultaneously for large enough $n$. The omitted weight is then $O(2^{-b/50}+n2^{-n/50})$ by the band estimate in §3. First let $n$ and then $b$ tend to infinity.

Conversely, suppose a fixed start $x$ exceeds the cutoff infinitely often. Its path is unbounded, hence never repeats. Each iterate is injective on the set of states along this path. Apply the same count from §3 to these states in each band with $h=r$. This gives $\sum_{i\ge0}1/T^i x<\infty$. Therefore

$$
 V_n(T^n x)\ \ge\ \frac1x\prod_{\substack{0\le i<n\\ T^i x\ {\rm odd}}}
 \left(1+\frac{1}{3T^i x}\right)^{-1}
$$

is bounded away from zero. Since $T^n x+1\le (3/2)^n(x+1)$, the endpoint is eventually inside $[1,3^n]$. This contradicts vanishing of the omitted weight.

Thus (2) removes a specific part of the escape test. A growing cutoff still leaves room for an unbounded orbit below it. The unsolved estimate is to make the sum on the retained region tend to zero, even along one subsequence.
