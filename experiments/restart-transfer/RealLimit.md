# Aperiodic binary words with prescribed real sums

The inference immediately following (16) in [López and Stoll, *The 3x+1 Periodicity Conjecture in ℝ*, p. 8](https://arxiv.org/pdf/2101.12747#page=8) would exclude a reduced even denominator for an existing real sum. The first example contradicts that inference. The second disproves the distinctness claim in Lemma 24 and yields a repair. These examples leave the preprint's main theorem and the existence of positive integral survivors undecided.

## Construct the word

Start with any real $x\in[-5,-1]$, with $t_0=x$. At each block boundary append the indicated bits and update the real state.

| Condition | Block | Next state |
| --- | --- | --- |
| $t_i\ge-11/3$ | $A=1$ | $(3t_i+1)/2$ |
| $t_i<-11/3$ | $B=110$ | $(9t_i+5)/8$ |

These are compositions of the formal real maps $T_1(t)=(3t+1)/2$ and $T_0(t)=t/2$. The interval test chooses bits without asserting that the real state has a prescribed parity. The first branch has image $[-5,-1]$ and the second has image $[-5,-7/2)$. Inside $110$, the first two states lie in $[-7,-5)$ and $[-10,-7)$. Thus every bit state stays in $[-10,-1]$.

## Identify the real sum

Let $d_j$ be the zero-based position of the $j$-th one, numbering ones from $j=0$. The real series is
$$
  \Phi_{\mathbb R}(v)=-\sum_{j\ge 0}\frac{2^{d_j}}{3^{j+1}}.
$$
After $i$ blocks with $\ell_i$ bits and $h_i$ ones, put $q_i=2^{\ell_i}/3^{h_i}$ and let $s_i$ be the sum of the first $h_i$ terms. Initially $q_0=1$, $s_0=0$. Block $A$ multiplies $q$ by $2/3$ and subtracts $q_i/3$ from the sum. Block $B$ multiplies $q$ by $8/9$ and subtracts $q_i(1/3+2/9)=5q_i/9$. Substitution gives
$$
  s_i+q_it_i=x,\qquad 0<s_i-x\le5(8/9)^i .
$$
All terms are negative, so partial sums inside each block lie between consecutive boundary sums. Hence $\Phi_{\mathbb R}(v)=x$ for every such seed.

## The seed $-5/2$

Write the state after $k$ bits as $p/2^{k+1}$ with $p$ odd, starting at $p=-5$. The next numerator is $p$ on a zero and $3p+2^{k+1}$ on a one. Both are odd. Thus the reduced denominators strictly increase and no two bit states coincide.

If tails starting at two distinct bit indices agreed, applying their next $N$ common bits would multiply the distance between those two states by $3^h/2^N$, where $h$ counts ones among those bits. Every three consecutive bits contain at least two ones because zeros occur at least three positions apart. For $N=3m$ the multiplier is at least $(9/8)^m$. This contradicts boundedness of the states. In particular, the word is not eventually periodic. Every prefix has proportion of ones at least $2/3$, since complete blocks and their nonempty prefixes satisfy that bound.

The same series converges in $\mathbb Z_2$, since the valuations of its terms are $d_j\to\infty$. Its 2-adic sum cannot be $-5/2$, which has valuation $-1$. Existence of the real sum does not identify it with the 2-adic sum.

## A repeat in the real trajectory

[Lemma 24, p. 28](https://arxiv.org/pdf/2101.12747#page=28) asserts pairwise distinctness of the real trajectory of an aperiodic word with a real limit. Here the trajectory is the sequence of real sums for successive tails, as [defined on p. 4](https://arxiv.org/pdf/2101.12747#page=4). Removing the first bit $b$ transforms the real sum by $T_b$, by splitting off that bit in the series. Thus the sequence is exactly the formal real states along the word.

Take $x=-19/11$. Prepend one block pair $AB=1110$ to the interval rule's word for $x$. This prefix takes the real state through
$$
  -19/11 \to -23/11 \to -29/11 \to -38/11 \to -19/11 .
$$
It adds $-19/27$ to the series and multiplies the remaining sum by $16/27$, so the full real sum is still $x$. The states after one and five bits are both $-23/11$.

The interval rule after that prefix starts with $1111$. At $-38/11$ the last of those ones yields $-103/22$, even though the input is even as a 2-adic integer. This is where assuming the prescribed bit must agree with parity fails. From then on the 2-part of each reduced denominator doubles at each bit. The boundedness and expansion argument above rules out an eventually periodic tail, since any such tail would give identical tails at two sufficiently late positions. The word is therefore aperiodic despite its repeated real state. Prepending any finite number of copies of $1110$ gives arbitrarily many repeats.

**Repair.** Every such aperiodic word with a finite real sum has an *eventually* pairwise distinct trajectory. If a state repeats, it is fixed by a nonempty bit segment with rational affine coefficients and slope $3^h/2^N\ne1$, so it is rational. Subsequent states are rational. If all their denominators, starting with the repeated state, are odd, the next bit must agree with parity to preserve that property. Determinism then forces the tail to be periodic. Hence an even denominator must occur, after which its 2-part doubles forever. This proves eventual distinctness and preserves the conclusion that the orbit is infinite.

## Scope of the checks

[RealLimit.lean](Relaunch/RealLimit.lean) verifies the interval, the bound on $q_i$, the identity, the absolute error estimate, and convergence at block boundaries, including $x=-5/2$. It also verifies the $1110$ return, the exit to $-103/22$, and the prefixed real limit. The bit expansion, aperiodicity, 2-adic argument, and repair are proved above on paper. [check_real_limit.py](check_real_limit.py) independently sums the bit terms with exact rational arithmetic and checks the block recurrences. It checks 1,024 blocks at $-5/2$ (2,988 bits, 2,006 ones), the prefix $1110$ followed by 1,024 blocks at $-19/11$ (2,992 bits, 2,009 ones), and 64 blocks each for 13 seeds including the endpoints and the branch boundary.
