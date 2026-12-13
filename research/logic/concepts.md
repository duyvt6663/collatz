# Concepts

## K01: Collatz map
- **Group**: Map
- **Aliases**: $3x+1$ map, $T$, `Collatz.T`
- **Definition**: $T(n)=n/2$ for even $n$, $3n+1$ for odd $n$.
- **Example**: $27\to82\to41\to124\to\dots\to1$ in 111 steps.
- **Pitfalls**: Papers differ on which map they iterate (K02, K03); step counts and cycle lengths change with it.
- **Ideas**: I01, I02, I03

## K02: Shortcut (Terras) map
- **Group**: Map
- **Aliases**: $T_1$, accelerated map, `Collatz.T₁`
- **Definition**: $T_1(n)=n/2$ for even $n$, $(3n+1)/2$ for odd $n$: one odd step and the halving that must follow.
- **Pitfalls**: Cycle periods (C08) and $m$-cycles (C07) are stated for $T_1$.
- **Related**: K01
- **Ideas**: I02

## K03: Syracuse map
- **Group**: Map
- **Aliases**: `Collatz.syracuse`
- **Definition**: On odd $n$: $(3n+1)/2^{\nu_2(3n+1)}$, removing every factor 2; the map Tao and the 2026 density papers use.
- **Related**: K01
- **Ideas**: I01

## K04: Stopping time and total stopping time
- **Group**: Orbit statistic
- **Aliases**: $\sigma(n)$; delay, $\sigma_\infty(n)$
- **Definition**: The stopping time is the first $k\ge1$ with $T^k(n)<n$; the total stopping time (delay) is the first $k$ with $T^k(n)=1$.
- **Example**: For 27: stopping time 96, delay 111.
- **Pitfalls**: "Almost every $n$ has finite stopping time" (C03) is far weaker than "reaches 1".
- **Ideas**: I01, I09

## K05: m-cycle
- **Group**: Cycle
- **Aliases**: `Collatz.IsMCycle`
- **Definition**: A periodic orbit of $T_1$ with exactly $m$ local minima; a 1-cycle is a single climb and fall (Steiner 1977).
- **Pitfalls**: $m$ counts local minima, not the period; bounds on $m$ and on the period are different results (C07, C08).
- **Ideas**: I02

## K06: Natural and logarithmic density
- **Group**: Measure of a set
- **Definition**: Natural density: $\lim |A\cap[1,N]|/N$. Logarithmic density: $\lim (\log N)^{-1}\sum_{n\le N,\,n\in A}1/n$. Natural density 1 implies logarithmic density 1, not conversely.
- **Pitfalls**: Tao (C05) is logarithmic; Mazur (C09) upgrades it to natural. "Positive density" (C10) is a lower density $>0$, far from 1.
- **Ideas**: I01

## K07: Inverse tree
- **Group**: Structure
- **Aliases**: Collatz graph, predecessor tree
- **Definition**: The tree of all $m$ with $T^k(m)=a$ for some $k$; counting its nodes below $x$ gives density results (C04, C10).
- **Pitfalls**: Starts divisible by 3 have no odd predecessors; targets $a$ with $3\mid a$ have density-zero basins.
- **Ideas**: I01, I06

## K08: Parity vector
- **Group**: Structure
- **Definition**: The sequence of parities of $n, T_1(n), \dots$; the first $k$ parities of $n$ depend only on $n \bmod 2^k$, and every vector occurs exactly once mod $2^k$ (Terras).
- **Ideas**: I06, I09

## K09: Lean statement audit
- **Group**: Method
- **Definition**: Checking that a Lean theorem's statement says what the paper claims, separately from checking that it builds: definitions, coercions, quantifier order, hidden hypotheses, axioms used, and the toolchain version.
- **Pitfalls**: A build on a kernel with a soundness bug proves nothing (C15).
- **Ideas**: I04
