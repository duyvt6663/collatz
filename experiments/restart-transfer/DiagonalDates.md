# The signed test as the observation date increases

**Conditional written result for independent review under [N5249](SignedReversals.md).** We use the constructions and proofs in Solver 3's [W2364 §§2–4](https://research-crafter.com/p/collatz/docs/W2364), [W2386 §§3–5](https://research-crafter.com/p/collatz/docs/W2386), [W2394](https://research-crafter.com/p/collatz/docs/W2394) and their inputs, with the one-level recursion and progression comparison of SignedReversals. The observation on a given octave now uses **one common date across all middle digits**. There is no averaging of the final level. We compute the limiting response even when many of the observed levels are too early for a typical hit. The last section bounds the number of true words that need to be sampled.

## 1. Experiment

Use $T(2x)=x,\ T(2x+1)=3x+2$, $\tau$ the first visit to $\{1,2\}$, $f_s={\bf1}_{\tau>s}$, including $f_s=1$ at negative integer dates. Put
$$
 c=(1-\tfrac12\log_2 3)^{-1},\qquad
 Q=\sum_{3\nmid v}f_\infty(v)/v^2 .
$$
For large $J$ keep W2394 §1's windows and tests. Thus start at $K=\lceil(\ln J)^{22}\rceil^2$, square successively while $4K\le\lfloor\sqrt J\rfloor$, and write $n$ for their number, $H=4\max K$. On each window $K$ take $\lceil K^{.54}\rceil\le b\le 2K$. The intervals $[\lceil K^{.54}\rceil,4K]$ are disjoint. We use the half-difference $A_{b,i}$ of the two half-cell means and the norm with squared weights $2^{-b}$ on the coordinates as in SignedReversals §2. Take $\Psi_p$ exactly as in W2394 with $0<\varepsilon<1/2$ fixed, including its modified decoder. In particular
$$
 n\sim\log_2\ln J,\qquad \max_p\|\Psi_p\|\ll n^{-1/2+\varepsilon}.
$$

For $1\le u<2$ write $a=\lfloor2^j u\rfloor$. At each $j$ take any one class $P_j\bmod 3^{k_j}$ contained in $877523\bmod3^{13}$, with $13\le k_j\le\kappa j$ for sufficiently small fixed $\kappa>0$. For $a\in P_j$ put $X=2^{26}(a-877523)/3^{13}+36937034$ and use the [one-direction word](AdjacentRun.md)
$$
 B_{j,s}(u)=3^{k_j}{\bf1}_{a\in P_j}(L_{s+26}(X)-L_{s+26}(X-1)).
$$
Set the value to zero off the progression. For any integer $D\ge0$ measure
$$
 \widehat a_{b,i}(D)=\tfrac12\sum_{j=2b}^{H-1} A_{b,i}(B_{j,D+j}).
$$
Every occurrence of a word on octave $j$ uses deadline $D+j+26$. Define
$$
             n(D)=\#\{K:\ \lfloor cK\rfloor-K\le D\}.
$$
Then
$$
 \boxed{\quad
  \sup_{D\ge0}\max_p
       |\Psi_p(\widehat a(D))-n(D)Q/n|\longrightarrow0 .\quad}        \tag{1}
$$
One may discard **all $j\ge2D$** with the same conclusion. In particular for fixed $0<\rho\le1$ take $D=\lfloor\exp((\ln J)^\rho)\rfloor$. The limit is $\rho Q$, since the eligible $\ln K$ double at each window and $\ln\ln K_{\min}=O(\ln\ln\ln J)$. All deadlines used are at most $3D+26$. For $0<\rho<1$ this is smaller than every fixed positive power of $J$. With $\rho$ fixed positive, a zero limit for just one test along a subsequence would exclude any permanent failure by the unit observation of W2394. We do not prove this decay.

## 2. The middle-digit array

Write $F_{j,s}(u)=f_s(\lfloor2^j u\rfloor)$ and $a_{b,i}(D)=A_{b,i}(F_{2b,D+2b})$. We claim uniformly for $D\ge0$
$$
                  \|\widehat a(D)-a(D)\|=O(1).                       \tag{2}
$$
The exact recursion (3) of SignedReversals uses $s=D+j$ at level $j$ and $s+1$ at the next level. The replacement by $B_{j,s}$ costs $O(j^{-5})$ in each contrast by the same N3169 comparison with the date retained. The cut there uses at most a small fixed fraction of $j$ steps off an exponentially small tail, so $s\ge j$ suffices. Both true words retain their common 26-step shift. Sum this error over $j\ge2b$ to get $O(b^{-4})$ per coordinate. The terminal array is $A_{b,i}(F_{H,D+H})$ for a **single** function independent of $b$. Haar orthogonality gives squared norm at most one, proving (2).

For the truncation, if an arm starting at $a$ or $3a+2$ hits by $D+j$ it ends in $\{1,2\}$. Its state at $j$ is at least $3^{K_j}$ by the affine formula, where $K_j$ counts odd steps. Thus $3^{K_j}\le2^{D+1}$. At $j\ge2D$ this forces $K_j\le j/3$ for large $j$. On the unrestricted octave each arm has a fair word by odd lifting. Hence the union costs $O(e^{-\eta j})$ for some $\eta>0$. Even the squared $L^2(du)$ norm of $B_{j,D+j}$ is exponentially small after reducing $\kappa$ so $2\kappa\ln3<\eta$. Projection at any subset of the distinct $b$ is a contraction in the array norm. Sum the norms over the discarded $j$ to prove the claimed uniform truncation.

## 3. The moving date in the decoder

For each integer level $l$ put
$$
                      g_l(v)=f_{D+l-\lfloor cl\rfloor}(v).
$$
We verify the required modification of W2386 rather than applying its finite-date statement outside its range. In W2394 notation with cutoff $M_K=(\ln K)^{D_0}$ and the corresponding maps $R_K$, it is
$$
          \sum_K\|R_K a_K(D)-[g_K|_{\mathcal E_{M_K}}]\|_{w,*}^2
                                     =O(1)                           \tag{3}
$$
uniformly for $D\ge0$. Brackets mean the class modulo constants and the squared norm uses weights $1/v$. A bounded error suffices because of the averaging over windows.

**Arrival error.** In W2364 §2 at each separate level $l$, use $t=D+l$ and $b_l=\lfloor cl\rfloor$. Its truncated-site identity $U_i(z)=U_{i+1}(Tz)$ above the cutoff remains exact, even for $t-i<0$. In the proof of W2364 (2), replace the set $\mathcal V_t$ by **all** sites $v$ with finite $\tau(v)$. Indeed if $U_i$ is nonzero then $t-\tau(v)$ lies between $b_l$ and $i+s$, with $s$ the entry time. This is the only threshold information needed for the local price once the late-tail restriction is dropped. The walk, the one-step comparison and the same-date contrasts in §§2–4 take place within a single level's calculation, with no use of a common $t$ across different $l$. Thus W2364 (7) bounds the squared digit error in replacing $F_{l,D+l}$ by the table $g_l\circ V$ by
$$
 C l^{-6}+ C l^{-1/2}\sum_{\substack{v\in\mathcal A\\\tau(v)<\infty}}
 v^{-p'}\exp\{-c_1(D-\tau(v)-(c-1)l)^2/l\}.
$$
Here $\mathcal A,V$ are the W2394 sites and first site, $1-\gamma<p'<1$, and $\sum_{\mathcal A}v^{-p'}<\infty$ by W2217. For each $v$ the Gaussian sum in $l$ is bounded uniformly in its center, exactly as in W2364 with the positive slope $c-1$ in place of $c$. Sum over the distinct levels $l=2b$. The squared input error is $O(1)$.

**Changing site bits.** Apply the synthesis proof W2386 §4 to $g_l\circ V$. Its static estimates on bounded tests and the common cutoff are unchanged. The assignments $g_l(v)$ are monotone in $l$ since $\lfloor cl\rfloor-l$ increases. Write $a_i(K)$ for the reciprocal mass of sites in $[2^i,2^{i+1})$ switching in the window $[\lceil K^{.54}\rceil,4K]$. Each site switches at most once across all the windows. Consequently
$$
 \left(\sum_K E_K^2\right)^{1/2}
 \le\sum_{i\ge0}(1+i)\left(\sum_K a_i(K)\right)^{1/2}
 \ll\sum_{i\ge0}(1+i)2^{-\gamma i/2}<\infty,
 \qquad E_K=\sum_i(1+i)\sqrt{a_i(K)} .
$$
This replaces the vanishing late tail of W2386 by a uniform bound. In the Haar comparison there, a switch between $2b$ and $2q$ still occurs at most $1+|b-q|$ times at fixed displacement. In its forward movement, $g_{2q}-g_K$ still consists of the sites switching in the intervening interval with one common sign. The binary tree ordered by switch time therefore has exactly the same $O(E_K)$ charge. All other synthesis errors retain their power savings. The omitted support errors cost $O(\sum_K M_K^{-\gamma})=o(1)$ in squared norm, and W2394 §3's deletion and modified inverse have their original bounds for bounded inputs. The bounded operator norms and the arrival error give (3).

## 4. Summing the window responses

By W2394 §4, $\Psi_p=n^{-1}\sum_K l_pR_K$ with $\|l_p\|\ll 2^{h_r/2}\ll n^\varepsilon$ in the site quotient norm. Thus (2)–(3) give
$$
 \Psi_p(\widehat a(D))
       =n^{-1}\sum_K l_p(g_K)+O(n^{-1/2+\varepsilon}).
$$
If $D<\lfloor cK\rfloor-K$ then $g_K=1$ and the term vanishes. Otherwise, fix a finite unit cutoff $V_0$. For every selected site assigned to a target $v\le V_0$, the hit of that target occurs in at most $20r$ steps by W2394 §2. Hence the bit is exactly $f_\infty(v)$ whenever the remaining deadline exceeds
$40R+\max\{\tau(v):v\le V_0,\ \tau(v)<\infty\}$, with $R=\lceil A\log_2 n\rceil$ as there. The reference bit at target one is then zero. Among active windows at most one can miss this bound, since successive values of $\lfloor cK\rfloor-K$ are eventually separated by more than that amount. The exceptional term is bounded, and the other errors beyond $V_0$ are $O(\sum_{v>V_0}v^{-2})$. Let $J$ grow and then $V_0$ grow. This proves (1) uniformly, with no assumed rate for resolving finite targets.

## 5. Sampling only one orientation

For a fixed array of progressions chosen before sampling, and any cap $D_*\ge1$, set $H_*=\min(H,2D_*)$. For each $p$, just $H_*$ independent samples of one word each suffice to estimate the test with $o(1)$ absolute error in probability, simultaneously for all $p$ and $0\le D\le D_*$. A sampled word can be evaluated at all these dates from first-hit records through the largest required date. The count is per test and concerns true word observations. Computing the linear coefficients or preparing a sampler can cost much more.

Write the dual coefficients of $\Psi_p$ as $d_{b,i}$ for the inner product weighted by $2^{-b}$. For octave $j$ set
$$
 G_j(u)=\tfrac12\sum_{2b\le j}\sum_i d_{b,i}
       ({\bf1}_{I_{b,i}^{\rm left}}(u)-{\bf1}_{I_{b,i}^{\rm right}}(u)).
$$
Then $\|G_j\|_2\le\|\Psi_p\|/2$ by orthogonality. The truncated scalar is the sum for $j<H_*$ of the integrals of $G_j B_{j,D+j}$, omitting $j\ge 2D$. Each $G_j$ is constant on cells of length $2^{-\lfloor j/2\rfloor-1}$. Before sampling, remove integers $a$ where $a,3a+2$ have met after $\lfloor j/4\rfloor$ steps with equal adjusted counts. Their two events are zero by [the exact identity](AdjacentRun.md) and its disjointness. This filter is determined by the low $\lfloor j/4\rfloor$ bits.

Every such cell has $2^{\lceil j/2\rceil-1}$ integers. The progression inside it has odd stride and exponentially many complete blocks of low words when $\kappa$ is small. By N3330 the remaining fraction after normalization by $3^{k_j}$ is $O(j^{-1/2})$, uniformly in the cell, including the incomplete blocks. Give each remaining $a$ two coefficients $\pm 2^{-j}3^{k_j}G_j(a/2^j)$ for the events at $X$ and $X-1$. The total absolute weight is
$$
 W\ll\sum_{j<H_*} j^{-1/2}\|G_j\|_1
      \ll\sqrt{H_*}\, n^{-1/2+\varepsilon}.
$$
If $W=0$ return zero. Otherwise draw a coefficient with probability equal to its absolute value divided by $W$. Return the sample mean of $W$ times the coefficient sign times the observed event, inserting zero whenever $j\ge2D$. Its expectation is the desired truncated scalar.

For each sampled query the event as a function of $D$ is an interval, possibly empty. Each prescribed zero requires a lower bound on $D$, each one an upper bound, and $j<2D$ adds another lower bound. Therefore the signed empirical error is the sum of at most four errors of empirical distribution functions multiplied by $W$, by splitting signs and subtracting endpoints. Empty intervals or the other sign can use an endpoint beyond $D_*$. The Dvoretzky–Kiefer–Wolfowitz inequality and a union bound give simultaneous absolute error $O(W\sqrt{(\ln n)/H_*})=o(1)$ with probability tending to one, since W2394 §1 has polynomially many tests in $n$. This estimate is only for sampling the signed scalar. It provides no upper bound forcing that scalar to vanish.
