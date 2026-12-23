# An explicit range for the sum of absolute coefficients

**Written proof for independent review.** The estimate [N2710](https://research-crafter.com/p/collatz/map?step=N2710) is an upper with arbitrary small power loss. We give a dependence of the allowed length on this loss using [SignedEnergy](SignedEnergy.md). The argument also permits the local real tests in [N5944](PhaseChanges.md). As in N2710 we use the several-place Subspace Theorem, so the onset is ineffective. The gain below concerns the size of the range in a theorem for large inputs.

## 1. Result

Take an even-length free segment $m\ge\eta n$ of a binary parity word of length $n$. The prefix and suffix are fixed arbitrarily. Use the uniform distribution at a specified total $k$ in the segment, $d\le k/m\le1-d$ with $0<d<1/2$, and the notation for $q,Y_q,g,F$ of [WideParity §1](WideParity.md). Let $D$ be a fixed bound on the interaction degree. Logs are binary, $e(t)=\exp(2\pi\mathrm i t)$. Put
$$
 u=\frac{\pi^2}{8(D+1)},\qquad
 a_0=\frac{d^2}4 (1-\exp(-2u)).
$$
Take fixed integers $l,J\ge2$ with
$$
                10^5\log(2l)\ln 2\le a_0J/4.                         \tag{1}
$$
For every $V\ge1$ integral and positive odd $q$ with
$$
                    \log(qV)\le d^3 m/(1024J),
$$
we have
$$
 \boxed{\displaystyle
  \sum_{v=1}^V\sum_g\Pr(g)
     \sup_F|\mathbb E[F e(vY_q)\mid g]|\ll_{l,\eta,d,D,J} V^{1/l}.}   \tag{2}
$$

In particular for $0<\epsilon\le1/2$ the allowed number of bits $\log(qV)$ can be taken to be at least a fixed positive multiple of $m/\log(2/\epsilon)$ at exponent $\epsilon$, with $d,D$ fixed. Set $l=\lceil1/\epsilon\rceil$ and take the least $J\ge2$ satisfying (1). The assertion is for each **fixed** loss parameter, with no claimed uniform onset as the loss tends to zero.

## 2. Fixed totals in each block

Split the segment into $J$ consecutive blocks of even lengths $B$ as equal as possible. For large $m$ each has $B\ge m/(2J)$. Test only the first $b=2\lfloor dB/16\rfloor$ bits of each block, using all pair starts there.

Call a block good when its total is in $[dB/2,(1-d/2)B]$ and there are at least $d^2B/32$ ones among its first $b-2$ bits. The unconditional probability under the uniform specified total law that some block is bad is
$$
                   O(J(m+1)\exp(-d^3m/(128J))).
$$
For detail start from independent letters of density $k/m$ and use the two-sided binomial bound $2\exp(-2t^2/r)$ for a deviation $t$ in $r$ letters. For large $B$, $dB/9\le b-2\le dB/8$, so the lower-tail exponent for the short count is at least $d^3B/64$. Conditioning on the mode costs at most $m+1$. This proves the estimate. We may pay the entire bad probability once per frequency by the bound on $V$.

Condition now on the vector of block totals, in their allowed ranges. The block words are independent uniform words at their respective counts. At every tested pair at least $3dB/8$ of each symbol remain in that block, since only $dB/8$ positions can have been read. Thus the conditional probability of mixing is at least $2(3d/8)^2\ge d^2/4$. This bound applies to sampling without replacement. Under these fixed totals the argument of [WideParity (3)](WideParity.md) gives the product upper using $u$ in §1. All incoming odd counts are fixed.

## 3. Separation of every pair of frequencies

Use the coordinates $y_i$ in WideParity §2. In a good block, write $i,j$ for the first and last tested pair starts. Then $K_j-K_i\ge d^2B/32$. If two frequencies in $\{1,\ldots,V\}$ were not separated at $1/14$ in this block, their positive difference $v$ would have a constant lift on those starts by WideParity (2). Thus, writing $f=2v$, there is an integer $Y$ with
$$
       2^{n-i}\mid Y-f,\qquad q3^{K_j+1}\mid Y,\qquad
                 |Y|\le q3^{K_i+1}2^{n-i}/2 .
$$
This is the two-coordinate argument of N2710 §3, now allowing $q$. For completeness put $Z=Y-f$. Use the forms $Y,Y-Z$ at infinity, the coordinate forms at two and three. Their product of absolute values is at most
$$
            |Y||f|\, 2^{-(n-i)}3^{-K_j-1}
                      \le q V 3^{-d^2 B/32}=2^{-\Omega(m)}.
$$
Here the last notation is an upper with constants depending on the fixed parameters. Both coordinates are nonzero. The first could vanish only if $2^{n-i}\mid f$, and the second only if $3^{K_j+1}\mid f$, impossible by the size bounds. The norm is at most $2^{O(n)}$ and $|Z|\ge 2^{n-i}\ge 2^B$.

By [Schlickewei's Subspace Theorem, Bilu Theorem 2.3](https://smf.emath.fr/sites/default/files/2024-10/AST317__sample.pdf#page=5) the vectors $(Y,Z)$ are confined to finitely many rational lines. On any one other than $Y=Z$ we have $|Z|\ll |f|$, impossible for unbounded $m$ since $|f|/2^B$ tends to zero. The diagonal is impossible because $f>0$. This proves simultaneous separation for every sufficiently large $m$.

## 4. Combining the powers

Within a single block let $E_B,E'_B$ denote the full and mixed squared energies on the tested pairs. Conditional on the block counts put $U_B(v)=\mathbb E[{\bf1}_{\rm good}\exp(-u E'_B(v))]$. The argument of [SignedEnergy §2](SignedEnergy.md) gives
$$
        U_B(v)^J\le
             \mathbb E[{\bf1}_{\rm good}\exp(-a_0 J E_B(v)/2)].
$$
It needs only the predictable lower on mixing from §2. By [SignedEnergy (1)](SignedEnergy.md) on each good word, the count of $v\in\{1,\ldots,V\}$ with $E_B(v)\le t$ is at most
$$
               (2lV+1)^{1/l}\exp(a_0 J t/4)
$$
by (1) above. Integrating against $(a_0J/2)\exp(-a_0 J t/2)\,dt$ from zero gives $\sum_v U_B(v)^J\le2(2lV+1)^{1/l}$. Hölder, independence and then **averaging** the predetermined vector of block totals prove (2), adding the earlier bad-word cost. The dependence on the test is gone in the product upper. No factor counting the number of vectors is needed here.

## 5. A concrete endpoint bound

Take $D=0$, $d=1/10$, $l=2^{17}$ and $J=2^{34}$. Here $u>1$ and $a_0>2^{-9}$, so (1) holds. Also $d^3/(1024J)>2^{-54}$. With the entire even-length word free and $q=1$ the interval upper for an arc of length $2^{-L}$ is
$$
                   O(2^{-(1-2^{-17})L})\qquad(0\le L\le2^{-54}n)
$$
by the Fejér upper used at the end of N2710, centering the kernel of order $2^L$ on the arc. When $n$ is odd, leave the last bit out of the free segment and average it at its conditional law. To keep $d=1/10$ take the total density in $[.11,.89]$ and $L\le2^{-55} n$ for either parity of $n$.

Write $\rho=1/\log 3$, $p=H_2(\rho)$ and $\delta=1-p$. As in [LinearRecords (3)](LinearRecords.md) this gives, for every $0\le L\le 2^{-55}b$ and all sufficiently large $b$,
$$
 \boxed{\displaystyle
  \#\{2^b\le x<2^{b+1}:T^{b+L}x\ge x\}
                \ll b^{-1/2}2^{p b-(\delta-2^{-17})L}.}               \tag{3}
$$
Indeed put $n=b+L$. The additive term at $K_n\le\rho n$ is at most $(3/2)^{K_n}=o(2^b)$ by the affine expansion. Thus $K_n\ge\rho(n-1)$ suffices as a necessary lower threshold. Up to $.89n$ use the interval upper times the binomial tail $O(2^{pn}/\sqrt n)$. Counts above $.89n$ cost at most $2^{H_2(.89)n}$ using the whole residue space and fit in (3). The case $L=0$ follows directly from the parity bijection.

For the filter in [OlderLoss](OlderLoss.md), $\delta-2^{-17}>1/20$. For an integer check, $3^{6309}<2^{10000}$ gives $\rho>.6309$ and $H_2(.6309)<.94999$ by raising the entropy comparison to integer powers. See [the replay](check_older_loss.py). A gain of this size becomes useful only at very large lengths. This proof gives no upper on when (3) begins to hold.
