# A power of the length except at sparse final counts

**Written proof for review.** The terminal estimate in [WideParity](WideParity.md) has a version that uses no logarithmic form estimate. It allows a **power** of the length in the number of extra bits, at any fixed bias including the critical one. There is an exceptional set in the final odd count. Its size is controlled in **every translated interval** of the comparison scale. The cost of discarding it in the loss test is treated separately in [OlderLoss](OlderLoss.md).

## 1. Precise statement

Fix $0<\epsilon<1$, $0<d<1/2$ and a degree bound $D$. All logs are binary. For every large integer $Z$ there is a set $\mathcal B_Z$ of nonnegative integers with
$$
      \#(\mathcal B_Z\cap [u,u+Z])\ll_\epsilon Z^\epsilon
                        \quad\text{for every real }u.                  \tag{1}
$$
Take any $n\ge Z$ with the last $m\ge Z$ letters free, $m$ even, independent with $\rho\in[d,1-d]$. Fix all other letters arbitrarily. Use $K_i,X,g,F,Y_q$ of WideParity §1. With constants $a,b>0$ depending only on the fixed parameters, put $L=\lfloor Z^a\rfloor$. For every positive odd $q\le2^L$ and **each** $k\notin\mathcal B_Z$,
$$
 \boxed{\displaystyle
 \sum_{v=1}^{2^L}\ \sum_{g:K_n=k}\Pr(g)\sup_F
          |\mathbb E[F e(vY_q)\mid g]|\le2^{-b(\log Z)^2}.}            \tag{2}
$$
The probability on the left is **not** divided by $\Pr(K_n=k)$. The bound is independent of $n$ above $Z$. For uniform sampling at a specified total of the free segment in the given density range, choose that density and pay at most $m+1$ when dividing. In applications $n$ is at most a fixed power of $Z$.

In particular [WideParity (7)](WideParity.md) applies with these $L$ and with the sum over $g$ restricted to $K_n=k$. This yields a relative scale $T$ as small as $2^{-L/4}$. All estimates are simultaneous in the choice of $q$ with $q$ fixed before summing over the data. The exceptional set does not depend on $q,\rho,n$ or the exterior letters.

## 2. A set at each scale

Put $\xi=\epsilon/20$. Choose a sufficiently large fixed integer $R\ge128$ so $\log_R 80<\epsilon/5$. Use scales
$$
 h_j=2\lceil Z^\xi\rceil R^j,\qquad 0\le j\le M
$$
through the last not exceeding $Z^{1-\xi}$. Thus $M\asymp_\epsilon\log Z$. Use the adjacent scales $h=h_{j-1}$ and $H=h_j$, $1\le j\le M$. The scale $j$ is marked for an integer $k\ge0$ if
$$
      3^{k+1}U\equiv V\pmod{2^{H-2h}}
       \quad\text{for some integers}\quad
       0<|U|\le2^{3h},\quad 0<|V|\le2^{5h}.                           \tag{3}
$$

If $k$ and $k'=k+t$ are both marked at this scale and $0<t\le H/4$, then
$$
                    3^t U'V=UV',\qquad t\le8h .                     \tag{4}
$$
Indeed multiply the congruences to eliminate $3^{k+1}$ without dividing by either small integer. The difference is bounded by $2^{(\log 3)H/4+8h+1}<2^{H-2h}$, so the equality holds in the integers. Now use $3^t\le 2^{8h}$. This allows completely different witnesses for the two marks.

Let $\mathcal B_Z$ consist of all $k$ for which fewer than $(\epsilon/5)M$ scales are unmarked. Cover an interval of length $Z$ by $O(Z/h_M)$ intervals of length $h_M/4$. Fix the pattern of marked scales and work downwards. A parent interval of length $H/4$ can always be covered by $R$ intervals of length $h/4$. At a marked scale (4) puts all its eligible integers in an interval of length $8h$, so at most $40$ children suffice. There are at most $2^M$ patterns. The count in (1) is bounded by
$$
         O\big((Z/h_M)80^M R^{(\epsilon/5)M}h_0\big)
                    \ll_\epsilon Z^{2\xi+2\epsilon/5}\ll Z^\epsilon.
$$
No bound on the absolute location of the parent interval was used.

## 3. Why an unmarked scale supplies an entire block

Take $a<\xi/2$ and the block $[n-H,n-h)$ from WideParity §3 case A, with buffer and strips of length $h$. Suppose $K_n=k$ and $A_l=A_r$ between the two strips at any $0<|v|\le 2^L$. Formula (4) there gives
$$
             3^{K_r+1}q z_r\equiv 2v\pmod{2^{H-2h}},
             \qquad |z_r|\le 2^{2h}.
$$
Here $z_r\ne0$ since $2|v|<2^{H-2h}$. Multiply through by $3^{k-K_r}$, where $0\le k-K_r\le 2h$. Then $U=qz_r$ and $V=2v3^{k-K_r}$ satisfy (3) for large $Z$. Therefore at every unmarked scale all these agreements are impossible, **for any word with the prescribed final count**.

For clarity, the proof of (2) need not sample a word conditioned on that count. Choose the unmarked scales for this $k$ before sampling. Use as local event $G_B$ the absence of agreements at all the tested nonzero frequencies in block $B$, defined by the incoming count and the block's pairs. This event makes sense on arbitrary words. We have proved the inclusion
$$
                      \{K_n=k\}\subseteq\bigcap_B G_B.
$$
First bound the conditional coefficient by the positive expression [WideParity (3)](WideParity.md) restricted to these blocks. Then replace the count indicator by the larger indicator of the intersection. The remaining law is the original independent law with local indicators. Fixing letters in all gaps **outside** the chosen blocks is harmless. Their counts become fixed contributions to each incoming count.

Order the chosen blocks chronologically. There are at least $(\epsilon/5)M\gg_\epsilon\log Z$ of them. Their scales are between $Z^\xi$ and $Z^{1-\xi}$, so the proof of WideParity §4 gives $2^{-b_0 J_2\log Z}$ up to a constant on the last $J_2$ blocks, with the local indicators. In that proof no estimate for $\Pr(G_B^c)$ is needed because we keep the indicators throughout. The counting proof uses the difference of dates and works even with the full modulus $2^n$ and arbitrarily large incoming counts.

On the first $J_1$ chosen blocks the proof of [SignedEnergy (4)](SignedEnergy.md) costs at most $(Z+1)^{J_1}$, since each block has at most $Z$ letters. Choose $J_1$ a sufficiently small fixed fraction of the total, absorbing this cost in the preceding gain. Decrease $a$ if necessary so $\log(2\cdot2^L+1)\le2^{cJ_1}$ for the constant in that estimate. This gives (2).

## 4. Scope and checks

This is a bound on a sum of errors at fixed final count. It allows different pair data in every block. It does not give a power length for **every** count at critical bias. In particular a single exceptionally large count cannot simply be discarded in a statement meant to cover every possible orbit.

[Lean](Relaunch/SignedEnergy.lean) checks the modular elimination and integer spacing in (4). [The finite replay](check_signed_energy.py) tests small rational congruences, including nonunit witnesses. The asymptotic estimates are written arguments.

## 5. One explicit choice for the application

For $d=1/4$, $D=0$, $\epsilon=1/4$ we may take
$$
                          a=2^{-76},\qquad b=2^{-48} .                \tag{5}
$$
Only these exponents are specified. The following estimates concern sufficiently large $Z$.

* Take $R=2^{160}$ and $\xi=1/80$. Then $M\ge(\log Z)/200$ and at least $m_0=(\log Z)/4000$ blocks are available at every nonexceptional count.
* In [PhaseChanges §3](PhaseChanges.md) take $\kappa=2^{-12}$ and $\theta=1/128$. Each change supplies at most 16 indices, since the endpoint ratio in the scale test is $64(16+16/d)=5120$. Thus $16\kappa<\theta$ and $H_2(\theta)+2\theta<1/8$. By WideParity §4, sparsity and the local condition in a single block have conditional probability at most $H^{-1/6}\le Z^{-1/480}$ for large $Z$. At least half of $J_2$ later blocks satisfying this event costs at most $2^{J_2}Z^{-J_2/960}$.
* On the remaining paths satisfying the local conditions the squared energy on all later pair starts is at least
$$
             \frac{\kappa J_2\log Z}{4\cdot80\cdot196}
                                \ge 2^{-28}J_2\log Z .
$$
Indeed at least half the blocks each have more than $\kappa(\log Z)/80$ changes, and each change has an incident pair start of squared norm at least $1/196$, used at most twice. Use $u=1$, $p_0=3/8$, $a_0=p_0(1-e^{-2})>1/4$ in SignedEnergy (5). Cauchy–Schwarz gives at most $\exp(-2^{-31}J_2\log Z)$ on these paths. Combining both cases gives the later-block upper $2^{-2^{-33}J_2\log Z}$ for large $Z$.
* Out of the $m_*$ available blocks take $J_1=\lfloor 2^{-37}m_*\rfloor$ first, so $J_1\ge2^{-50}\log Z$ for large $Z$ and $J_2=m_*-J_1\ge2^{-13}\log Z$. The factor $(Z+1)^{J_1}$ costs less than half the preceding exponent. This leaves at least $2^{-48}(\log Z)^2$.
* In [SignedEnergy (3)](SignedEnergy.md) at weight $a_0/2\ge1/8$ take $c_a=2^{-24}$. For $l=\lceil 2^{2c_a J_1}\rceil$ one has $10^5\log(2l)\ln2\le J_1/16$ for large $Z$. Also $\log(2\cdot2^L+1)\le 2^{c_a J_1}$ for $L=\lfloor Z^{2^{-76}}\rfloor$ since $c_a J_1\ge 2^{-74}\log Z$. This verifies the frequency range and completes (5).
