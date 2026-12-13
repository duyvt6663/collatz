# Referee report E: W12 and map step N49

**Reviewer E, 14 December 2026.** Independent referee of [W12](https://research-crafter.com/p/collatz/docs/W12) (version 3) and map step N49 ("Starting residues lose their power to predict the eventual cycle under uniform coalescence"). I treated both as data. I wrote nothing to the map, docs or notes.

**Sources opened.** W08, W12 v3, W06 v4, the N49 map item. Experiment folders \`experiments/w09-mirror-digits/\` (RESULT.md, \`out/min_counts.csv\`, \`out/run_info.json\`, \`out/final_consistency_check.txt\`) and \`experiments/w09-mirror-tree/\` (RESULT.md, \`predecessor_trees.py\`, \`out/counts_by_depth.csv\`, \`out/run.log\`). Petojević–Tamura (PT), arXiv:2611.39424v1 (29 Nov 2026, unrefereed). I downloaded the PDF and read the abstract, Cor. 8.4, Remarks 8.5–8.6, Lemmas 11.7–11.9, Prop. 11.10, Cor. 11.11–11.13, the §12 preamble, Prop. 12.1 (p. 39), Remark 12.14, Cor. 12.15, Prop. 12.16 and references [24] and [26]. Earlier referee reports in \`experiments/reviews/\` were used only to check citations.

**Independent computations** (my own code, written for this report; scratch copies are outside the repo):

1. A C program that runs every start $1\le n\le 9{,}999{,}999$ forward until it enters a known cycle set. It uses no induction on smaller starts and no early stop at the first smaller value. It also computes the mod-576 distance. I also ran the W12 script as printed.
2. A C program that computes W12's $f_h(c)$ exactly by brute force over residues. It covers both signs, every $0\le c\le 575$ and $h\le 20$, and every $c\le575$ at $h\le23$ for the plus rule. It also covers $c=1$ to $h=28$.
3. A Python version of the "relation chain" (defined in §2.4). I checked it against the brute force exactly through $h=28$, then ran 21,000 Monte Carlo paths to $h=20{,}000$ for $c=1$ and 14,000 paths for $c=575$.
4. A Python rebuild of all ten reverse trees to depth 40. I compared all 410 rows column by column with \`counts_by_depth.csv\`.
5. Python code for the forward and reverse residue filters for both signs, including the overlap of the two signs.

---

## 0. Verdicts at a glance

| # | Claim (W12 section / N49) | Kind | Verdict |
|---|---|---|---|
| F1 | Minimum counts for 9,999,999 starts: plus rule all minimum 1; minus rule 3,273,791 / 3,244,985 / 3,481,223 for minima 1 / 5 / 17 | finite computation | **correct** (reproduced exactly by two independent methods; matches \`w09-mirror-digits/out/min_counts.csv\`) |
| F2 | Mod-576 distances 4.5121%, 1.2387%, 0.4137% at $X=99{,}999$, $999{,}999$, $9{,}999{,}999$ | finite computation | **correct** (reproduced to all printed digits) |
| F3 | Tree level sizes and residue counts for all 410 rows agree with W09 | finite computation | **correct** (my rebuild matches every row; totals through depth 40 match \`run.log\`) |
| F4 | Depth-0 degree error in \`base_row\` for the $3x+5$ cycle through 1 | finite / code audit | **correct** (confirmed in code and CSV; it is the only mismatch among 410 rows × 15 columns) |
| F5 | Forward survivor counts 1, 19, 226, 2,114, 27,328 for each sign; the two survivor sets are disjoint; negation pairs them | finite computation | **correct** |
| F6 | Reverse survivors 1,678,710 mod $3^{14}$ for each sign, 347,094 shared | finite computation | **correct** |
| P1 | The total-variation (TV) inequality in "A bound that covers all the digits at once" | proof audit | **correct** (unconditional and elementary; complete proof) |
| P2 | All terms vanish for $h=\lfloor\log_2X/4\rfloor$ and $\log q=o(\log X)$ | proof audit | **correct, conditional on PT Prop. 12.1** (unrefereed; the statement matches the PDF exactly; I did not check its proof) |
| P3 | Reflection: the minus rule uses $f(-c)$ | proof audit | **correct**. In fact $f^-_h(c)=f^+_h(c)$ exactly, so the bound is the same number for both rules |
| P4 | Pair of destinations (both rules, same start) | proof audit | **correct** (union bound) |
| P5 | Capped global minimum with overflow symbol, extra cost $B2^h/X$ | proof audit | **correct** |
| P6 | Conditional per-basin bound: divide by the share $p$ | proof audit | **correct** |
| P7 | W06 two-sided filter applied to starts falls under the bound; modulus divides $2^s3^{\lfloor s\log_32\rfloor+2}$ | proof audit | **correct** (conditional on P2). The cost of small inputs is stated honestly |
| P8 | Tree identity: ratio of level sizes = 1 + fraction of nodes with two predecessors; ×5 relabelling | proof audit | **correct** |
| P9 | Two-step sign test: survivors are $3\bmod4$ (plus) and $1\bmod4$ (minus) | proof audit | **correct** (elementary; prior art) |
| N49 | Summary of the above as a "finding" | — | **correct with fix**: the prior art is understated (§6), the bound says nothing quantitative at any computable $X$ (§3), and one commit reference does not resolve (§5) |

**First invalid implication: none found.** The first *unproved* step is the sentence "Indeed, for each fixed $\epsilon>0$, Proposition 12.1 gives $f_h(c)\le\epsilon$ once $h\ge L(\epsilon)\log(2+|c|)+n_0(\epsilon)$". It imports an unrefereed 2026 theorem. Every step before it is a complete finite argument.

---

## 1. Finite computations (separate verdicts)

### F1–F2. Minimum census and mod-576 distances: correct

My C program follows every orbit forward until it enters the set $\{1,2\}$ (plus rule) or one of the three minus cycles: $\{1\}$, $\{5,7,10\}$ and $\{17,25,37,55,82,41,61,91,136,68,34\}$. Arithmetic is exact uint64 with an overflow guard; the largest value reached is $3.02\times10^{13}$. No start hit a step cap or an overflow. The W12 script uses a different method: it stops at the first smaller value and uses induction. It gives the same numbers.

| sign | $X$ | min 1 | min 5 | min 17 | TV mod 576 (mine) | W12 |
|---|---:|---:|---:|---:|---:|---:|
| − | 99,999 | 33,030 | 32,104 | 34,865 | 4.512109% | 4.5121% |
| − | 999,999 | 327,679 | 323,350 | 348,970 | 1.238683% | 1.2387% |
| − | 9,999,999 | 3,273,791 | 3,244,985 | 3,481,223 | 0.413683% | 0.4137% |
| + | 9,999,999 | 9,999,999 | 0 | 0 | 0.000561% | — |

The last row is a useful control. Under the plus rule the label is constant, so the whole distance comes from the incomplete last block of residues. It is 0.137% at $X=99{,}999$, 0.0056% at $999{,}999$ and 0.00056% at $9{,}999{,}999$. So the rounding effect W12 mentions is small.

At $X=9{,}999{,}999$ the counts equal \`w09-mirror-digits/out/min_counts.csv\` (minus 3,273,791 / 3,244,985 / 3,481,223; plus 9,999,999) and \`run_info.json\` (\`basin_totals\`). That run is a third implementation (JavaScript BigInt) and agrees too.

**What the distances mean.** For a table of $576\times3$ cells, a rough sampling-noise benchmark (cells with independent counts) is $\mathbb E\,\mathrm{TV}\approx \tfrac12\sqrt{2/\pi}\sum_{\rm cells}\sqrt{p_{\rm cell}/X}\approx 16.6/\sqrt X$. That gives 5.3%, 1.7% and 0.53%. The observed values are about 0.75 to 0.86 of that, and they fall by about $\sqrt{10}$ per decade. **The data are consistent with exact independence plus sampling-scale fluctuation.** They do not test the asymptotic theorem, which predicts only a rate like $(\log X)^{-1/2}$ (§3). W12's own caveat, "Three samples cannot establish a trend", is right.

### F3–F4. Reverse trees: correct, and the correction is correct

My rebuild generates positive predecessors $2x$ and $(2x-c)/3$, the latter only when it is a positive integer. It leaves out cycle edges at the root. I asserted that no deeper node falls back into the cycle. For all ten basins and depths 0–40 it matches \`node_count\`, \`mod3_*\`, \`mod9_*\` and both raw-degree columns in every row except one. That row is \`3x+5:min1\` at depth 0, where the CSV has \`raw_degree1=1, raw_degree2=2\` and the correct values are **2 and 1**. The cause is the one W12 names. In \`predecessor_trees.py\`, \`base_row\` counts \`r3[branch_residue(c)]\` (residue only) and ignores the positivity test $2x>c$. Node $x=1$ is $1\bmod3$ but has no positive odd predecessor, since $(2-5)/3=-1$.

The bug matters only at depth 0. Below the root every node is at least 3, so $2x>5$ always holds; for $c=\pm1$ positivity is automatic. No growth fit or depth-40 statistic in the W09 report uses that row. My totals through depth 40 (for example 356,033 for $3n+1$, 2,382,542 for the cycle through 17, 5,515,480 for the cycle through 347) match \`out/run.log\` exactly. The ×5 identity is also visible in the data. \`3x+5:min5\` has mod-3 counts (29,703, 29,622, 29,684), which are the $3n+1$ counts (29,703, 29,684, 29,622) with residues 1 and 2 swapped, because multiplying by 5 acts as multiplying by 2 mod 3.

**Provenance gap.** W12 cites "commit \`6a00b54\`". That object does not exist in \`/Users/duyvt6663/orca/projects/collatz\`: \`git cat-file\` fails. The W09 experiments arrived in merge commit \`c1c4822\`. Cite \`c1c4822\` or the file path instead.

### F5–F6. Sign-test counts: correct

For $s=2,8,12,16,20$ my forward filter (large-input model: survive while $3^{a_k}>2^k$ for all $k\le s$) leaves **1, 19, 226, 2,114 and 27,328** classes for each sign. The two sets have no class in common at any of these depths: every plus survivor is $3\bmod4$ and every minus survivor is $1\bmod4$. The map $r\mapsto -r \bmod 2^s$ sends the plus set exactly onto the minus set. For the reverse filter mod $3^{14}$ I wrote my own depth-first search over reverse words. It stops at the first prefix with $2^s<3^k$, removes the class unless the endpoint is divisible by $3^{k+1}$, and removes multiples of 3. Each sign leaves **1,678,710** classes, and **347,094** classes are common to both signs. That is 634,693 words searched per sign.

The forward counts are the classical Terras/Everett stopping-time residue counts. I recall them as OEIS A076227 but did not recheck that online. They are prior art, not new.

### Exact values of $f_h(c)$ (my computation, used in §3)

Here $f_h(c)$ is the fraction of residues $n \bmod 2^h$ for which $T^h(n)\ne T^h(n+c)$ or the odd counts differ. I computed it by brute force with representatives $0\le n<2^H$.

* **Identical for both signs.** $\max_{c<576,\,h\le20}|f^+_h(c)-f^-_h(c)|=0$. I also checked $c=1$ for the minus rule to $h=24$.
* $f_h(1)$: 0.8750 at $h=3$, 0.6572 at 10, 0.5979 at 20, **0.5738 at 28**. $f_{20}(575)=0.9985$.
* The average $\frac1{576}\sum_{c<576}f_h(c)$ is 0.99826 at $h=0$, 0.99585 at $h=10$, 0.98306 at $h=20$ and 0.97591 at $h=23$.

---

## 2. Proof audit of the total-variation bound (P1–P3)

### 2.1 Hypotheses, named

* **H0 (elementary).** $Y$ is defined on all positive integers and $Y(T n)=Y(n)$ for every $n\ge1$. True for "eventual cycle, or one symbol for orbits that never repeat", for either rule. Also, the first $h$ parities of $n$ depend only on $n \bmod 2^h$, and $T^h$ is affine on each class: $T^h(n)=(3^{a}n+r)/2^h$. This is standard (Terras 1976).
* **H1 (unrefereed 2026 preprint).** PT Prop. 12.1, "uniform coalescence". For $\epsilon\in(0,1)$ and $L(\epsilon)=76\big(1+3600\log(10/\epsilon)/\epsilon^2\big)$ there is $n_0(\epsilon)$ such that $f_n(c)\le\epsilon$ for every $c\in\mathbb Z$ and every $n\ge L(\epsilon)\log(2+|c|)+n_0(\epsilon)$. I checked this statement word for word on p. 39 of v1. PT's $f_n(c)$ is "the probability of non-absorption by step $n$ from $(0,c)$", and $U_n(c)$, the union of its classes, is "exactly failure of balanced coalescence by step $n$" (§12 preamble). That is the same object as W12's $f_h(c)$. **I did not check the proof.**
* **H1′ (weaker; enough for fixed $q$).** PT Prop. 11.10: for each fixed $c$, $f_n(c)\to0$. Its proof uses a Lyapunov drift argument (Lemmas 11.7–11.9) and is much shorter than Prop. 12.1. It is also unrefereed.
* **H1⁻ (minus rule).** PT Cor. 11.13 and 12.15(c): the same results for $T_-$ by reflection. My computation shows the counts are identical (§1), so this adds nothing beyond H1.

W12 uses no RH, no Mazur, no Leen, and no claim that every start reaches a cycle. Both W12 and N49 state this correctly.

### 2.2 The finite inequality (P1): correct

Write $R=N\bmod q$ and draw $C$ uniformly from $\{0,\dots,q-1\}$, independent of $N$.

1. **Step 1.** The pair $(Y(n), n\bmod q)$ is a function of $n$. The laws of $N$ and $N+c$ differ in total variation by exactly $c/X$ (two uniform intervals offset by $c$). Pushing forward cannot increase TV, and TV is convex under mixtures, so averaging over $c$ gives at most $\frac1q\sum c/X=(q-1)/(2X)$. Valid.
2. **Step 2.** Couple $(Y(N+C),(N+C)\bmod q)$ and $(Y(N),(N+C)\bmod q)$ on the same $(N,C)$. Their TV is at most $P\big(Y(N+C)\ne Y(N)\big)$. If $T^h(N)=T^h(N+C)$, then H0 gives $Y(N)=Y(T^hN)=Y(T^h(N+C))=Y(N+C)$. The failure set for shift $c$ is a union of classes mod $2^h$. When the odd counts agree, the difference $T^h(n+c)-T^h(n)=(3^a c+r'-r)/2^h$ is constant on the class. Agreement at time $h$ with equal counts is the same as merging by time $h$ with equal counts, because merged orbits stay merged and keep equal counts. Counting gives $\#\{n\le X: n\in U_h(c)\}\le\lceil X/2^h\rceil 2^h f_h(c)\le Xf_h(c)+2^h$. Valid. The bound is even a little loose: $2^hf_h(c)/X$ would do.
3. **Step 3.** For each $N$, $(N+C)\bmod q$ is exactly uniform and independent of $N$. So the third pair has law $\mathcal L(Y(N))\otimes\mathrm{Unif}_q$. Valid.

Triangle inequality: the displayed bound holds **for every $X,q,h$, unconditionally**.

### 2.3 Asymptotics (P2): correct, conditional on H1

Take $h=\lfloor\log_2X/4\rfloor$. Then $2^h/X\le X^{-3/4}$, and $(q-1)/(2X)\to0$ because $\log q=o(\log X)$. For fixed $\epsilon$, $\max_{c<q}\big(L(\epsilon)\log(2+c)+n_0(\epsilon)\big)\le L(\epsilon)\log(q+1)+n_0(\epsilon)=o(\log X)$, which is less than $h$ for large $X$. So $\frac1q\sum f_h(c)\le\epsilon$. Valid.

For fixed $q$ only H1′ is needed: finitely many shifts, each with $f_h(c)\to0$. W12 should say so, because H1′ is the more checkable input.

### 2.4 Independent support for H1 (not a proof)

I derived the "relation chain" myself. Write $y=3^jx+K$ with $j$ = (odd count of the second path) − (odd count of the first) and $x$ uniform 2-adic. The parity of $x$ is a fresh fair coin at each step, and $(j,K)$ moves as follows:

* $K$ even, coin 0: $(j,K/2)$.
* $K$ even, coin 1: $(j,(3K+1-3^j)/2)$.
* $K$ odd, coin 0: $(j+1,(3K+1)/2)$.
* $K$ odd, coin 1: $(j-1,(K-3^{j-1})/2)$.

Merging means reaching $(0,0)$. This matches PT's $(k,B)$ chain. An exact dynamic program over the chain reproduces the brute-force $f_h(1)$ in every digit for $h\le28$ (for example 0.5738251693546772 at $h=28$). Monte Carlo on the chain gives:

| $h$ | $f_h(1)$ | $\sqrt h\,f_h(1)$ | $f_h(575)$ | $\sqrt h\,f_h(575)$ |
|---:|---:|---:|---:|---:|
| 1,000 | 0.276 | 8.7 | 0.466 | 14.7 |
| 3,000 | 0.184 | 10.1 | 0.310 | 17.0 |
| 10,000 | 0.107 | 10.7 | 0.182 | 18.2 |
| 20,000 | 0.076 | 10.8 | 0.131 | 18.5 |

These are 21,000 and 14,000 paths, so the standard error is about 0.003 to 0.004. The decay $f_h(c)\asymp C(c)/\sqrt h$ with $C(575)/C(1)\approx1.7$ fits PT's abstract bound $C\sqrt{(1+\log(2+|c|))/(n+1)}$, which predicts a ratio of 1.87, and their lower bound $\sqrt{2/(\pi(n+1))}$. **The numbers support H1. They cannot prove it.**

### 2.5 Reflection (P3): correct, and stronger than stated

W12, following PT Cor. 12.15(c), writes $f^-_h(c)=f^+_h(-c)$. In addition, $f(c)=f(-c)$ for either rule: the pair $\{n,n-c\}$ is the pair $\{m,m+c\}$ with $m=n-c$, and the substitution $n\mapsto n-c$ permutes classes mod $2^h$. So $f^-_h\equiv f^+_h$, which is what I observe. **The right-hand side of the bound is literally the same number for $3n+1$ and $3n-1$.**

---

## 3. Strongest objection: the bound has no numerical content at any computable $X$

The argument is logically sound but **ineffective at every computable $X$**. This is not an error. N49 should say it, because "lose their power to predict" reads as a quantitative claim.

* At $X=9{,}999{,}999$, $q=576$, I minimized the right-hand side over $h$. For $h\le20$ the minimum is **0.994** (at $h=14$). For $21\le h\le23$ it is 1.19 to 1.81, and for $h\ge24$ the term $2^h/X$ alone exceeds 1. W12's own choice $h=5$ gives 0.998. The observed distance is 0.0041. **The bound and the data are 2.4 orders of magnitude apart, and the data play no part in supporting the theorem.**
* With PT's constant, $\epsilon=0.1$ already needs $h\ge L(0.1)\log(2+c)\approx1.3\times10^{8}\log(2+c)$, and $n_0(\epsilon)$ is not explicit in Prop. 12.1. With the empirical constant $C\approx11$–$19$ from §2.4, getting the third term down to 1% needs $h\approx2\times10^6$. That means $X\gtrsim2^{2\times10^6}$ for the best choice of $h$, and $X\gtrsim2^{8\times10^6}$ for W12's $h=\lfloor\log_2X/4\rfloor$.
* **Fix.** Add the rate form: with the abstract's bound, or Leen [24, Thm 2.11] as quoted in PT Remark 12.14, $\mathrm{TV}\le (q-1)/(2X)+2^h/X+C\sqrt{(1+\log(2+q))/h}$, which is $O\big(\sqrt{(1+\log q)/\log X}\big)$ for $h=\lfloor\log_2 X/2\rfloor$. State plainly that the result rules out residue tests **only in the limit**. It does not explain the small distances seen at $10^7$.

**Scope check (decisive and easy).** The bound is sharp in the sense that $\log q=o(\log X)$ cannot be relaxed to $\log q\asymp\log X$. If $q=2^{\lceil\log_2X\rceil}$, the residue determines $N$, and the distance equals the largest possible for the observed shares. W12's last bullet ("long paths tied to the size of the start lie outside this argument") is the right caveat.

---

## 4. Extensions and consequences (P4–P7)

* **P4, pair of destinations: correct.** In Step 2 the event $\{Y_+(N+C)\ne Y_+(N)\}\cup\{Y_-(N+C)\ne Y_-(N)\}$ has probability at most the sum of the two failure bounds, and these are equal by §2.5. Steps 1 and 3 only need the pair to be a function of $n$. W12 correctly says this gives no information about how the two labels depend on each other. (In the tested range $Y_+$ is constant, so the pair check is trivial there.)
* **P5, capped minimum: correct.** For $n>B2^h$ and $k\le h$, $T^k(n)\ge n/2^k>B$, because $T(x)\ge x/2$ under both rules. So the capped minimum of $n$ equals the capped minimum of $T^h(n)$, and the same holds for $n+c>n$. Merging then makes the labels equal. Starts $\le B2^h$ cost at most $B2^h/X$. This is the finite-defect invariance in PT Remark 8.5 ($E_C=\{N>C\}\cap T^{-1}E_C$).
* **P6, divide by $p$: correct.** For each $y$, $\tfrac12\sum_r|P(Y=y,R=r)-P(Y=y)/q|\le\mathrm{TV}$. Dividing by $p=P(Y=y)$ bounds the TV of the conditional residue law. W12 states the caveat correctly: if $p\to0$, the bound fails. **This caveat matters for 3n+1.** A hypothetical nontrivial cycle has minimum above $2^{71}$ (Bařina), so its basin has share 0 in every computable range. Only a positive-lower-density statement (Mazur, conditional and unrefereed) keeps $p$ bounded away from zero asymptotically.
* **P7, W06 filter on starts: correct (conditional on P2).** The forward decision needs $n(2^s-3^k)>c$ with $c\le s3^s$, and $n>s3^s$ is enough. The reverse decision uses $3^{k+1}$ with $k=\lfloor s\log_32\rfloor+1$, which gives $3^{14}$ at $s=20$, matching W06. So $\log q\approx 2s\log2+O(1)$. W12 rightly notes that W06's filter was built for the destination $m$, not for starts, so the limit applies only when it is used on starts. At $X=10^7$ the small-input exception $s3^s$ is about $7\times10^{10}$ for $s=20$, larger than $X$ itself. W12 says so ("can swamp the bound").

---

## 5. Reverse-tree appendix (P8): correct

Each node has exactly one forward image, and the code asserts that no deeper node returns to the cycle. So the levels are disjoint and $N_{d+1}=\sum_{x\in L_d}\deg(x)=N_d+\#\{x\in L_d:\deg x=2\}$. Hence $N_{d+1}/N_d=1+$ (fraction of degree-2 nodes). This is valid for $d\ge1$ and needs a correction at $d=0$. W12 rightly refuses to infer convergence to 1/3 or a common growth rate from depth 40. The $(4/3)^d$ growth heuristic for 3x+1 inverse trees is classical (Lagarias–Weiss branching-process model; Applegate–Lagarias tree-search density bounds); W12 should cite it rather than present it as an observation. The ×5 identity is exact: if $x$ follows $T_1$ then $5x$ follows $T_5$, and $(2\cdot5y-5)/3=5(2y-1)/3>0$ exactly when $y\ge1$. The W09 script \`exact_scaling_check.py\` and my per-row match both confirm it.

## 5b. Two-step sign test (P9): correct, and it separates rules, not destinations

For odd $n$, $(3n\pm1)/2$ is odd exactly when $n\equiv3$ (plus) or $n\equiv1$ (minus) mod 4. Otherwise the second value $(3n\pm1)/4$ is below $n$. Survivor sets at depth $s\ge2$ refine those at depth 2, so they are disjoint. Negation pairs parity words because $T_-(-x)=-T_+(x)$, so the slopes and the survivor counts are equal (verified in F5). W12's warning, report the comparison between rules apart from the comparison between basins of one rule, is correct and important. The mod-4 difference only says which rule is being run. It says nothing about which of the three minus-rule cycles a start reaches.

---

## 6. Prior art, conditional deductions, unsupported steps

**Prior art. N49 understates it; this needs a fix.** W12 says "Their paper discusses related progression estimates and prior work in sections 12.4–12.11. No priority claim." But the qualitative content of N49 is already stated in PT for the very control W12 uses:

* **PT Cor. 11.13** (the $3x-1$ problem): "for every fixed $c\ne0$, almost every pair $N,N+c$ has balanced coalescing trajectories. Membership in any specified cycle basin therefore agrees for almost every such pair. The counting functions of the basins of the cycles with minima 1, 5 and 17 … are equidistributed on the scale $x$ in every fixed family of classes modulo $3^j$."
* **PT Cor. 8.4(b) and 11.11(c):** the same for every $T$-invariant set of $3x+1$.
* **PT Prop. 12.16** (equidistribution with a rate): for finite-defect invariant sets, including the $3x-1$ cycle basins, and odd moduli $d$ with $(1+\log(2+d))^2\le\frac14\log_2x$, the error is $O\big(\log(2+d)/\sqrt{\log x}+d(K+5)/\sqrt x\big)$.
* **PT ref. [26]** (u/lyapunov_weaver, rStation, 21 Oct 2026), Prop. 1: per PT, "the corresponding individually normalized comparison for odd moduli, for bounded labels invariant above a threshold". This covers W12's capped-minimum extension. I did not open [26].

**What W12 adds** (small, but real and correctly proved given H1):

1. Arbitrary moduli, including the power-of-2 part. 576 is even, and PT's rate result is stated for odd $d$.
2. Moduli up to $\log q=o(\log X)$ instead of $\log q\lesssim\sqrt{\log X}$, at the cost of having no rate.
3. One joint TV statement over all labels at once.
4. The pair of rules on the same start.
5. A three-line coupling proof.

**Fix for N49:** cite PT Cor. 11.13 and Prop. 12.16 (and [26]) in the body. Describe the result as "a short coupling proof and mild extension of PT's equidistribution of invariant sets", not as a new finding.

**Conditional deductions:** P2, P4 (asymptotic part), P5, P6 and P7 depend on H1 (PT Prop. 12.1, unrefereed, 29 Nov 2026), or on H1′ (PT Prop. 11.10) for fixed $q$. For $3x+1$ itself, PT Remark 12.14 credits the uniform rate to Leen [24], also unrefereed. Earlier project reviews note that Leen depends on further companion preprints. **No other hypothesis is used:** not Mazur, not RH, not the Leen–Brownian results.

**Unsupported steps:** none in W12's logic. In wording, "lose their power to predict" (N49 title) needs the qualifier "asymptotically, with a $(\log X)^{-1/2}$ rate at best".

---

## 7. W08's core question: does this distinguish a minimum of 1 from a larger minimum?

**No, and it is not meant to. It is a no-go result, and it is fully sign-blind.**

* **The bound is the same for both rules.** $f^-_h\equiv f^+_h$ (§2.5), so the right-hand side of the TV inequality is identical for $3n+1$ and $3n-1$.
* **The 3n−1 control passes in the way a no-go should.** Under $3n-1$ there are three destinations (1, 5, 17), each with about one third of starts, and the start residue mod 576 still carries almost no information about which one is reached: 0.41% at $10^7$, at sampling-noise level. The argument does not exclude any known cycle, because it never says which cycles exist. It only says that, whatever they are, periodic tests on starts cannot tell their basins apart. So it passes W08's falsification test trivially and gives no lever on $3n+1$.
* **The only sign-sensitive item in W12** is the two-step mod-4 test (P9). It identifies the *rule*, not the *destination within a rule*.
* **Practical consequence (agreed with W12).** Stop looking for persistent gaps between basins in residues of starts with modulus $X^{o(1)}$. Remaining directions must use something these tests miss: properties of the endpoint or cycle itself (for example closure inequalities around the full cycle, which W12's "next test" proposes to check against the cycles at 1, 5 and 17), or statistics on scale $\log q\asymp\log X$.

---

## 8. Corrections requested

1. **N49 and W12, prior art.** Cite PT Cor. 11.13 (3x−1 basins at 1, 5, 17, fixed classes mod $3^j$), Cor. 8.4(b) / 11.11(c), Prop. 12.16 (rate, odd moduli) and [26]. Reword N49 as a short corollary or extension, not a finding.
2. **W12 "A bound that covers all the digits at once".** State that for fixed $q$ only PT Prop. 11.10 is needed. Add the rate form $O(\sqrt{(1+\log q)/\log X})$ from the abstract's bound or Leen Thm 2.11. State that at $X=10^7$, $q=576$ the right-hand side is at least 0.994 for every $h$, so the 0.41% figure is not evidence for the theorem.
3. **W12 reflection sentence.** Replace "Reflection replaces $c$ by $-c$" with "$f^-_h(c)=f^+_h(-c)=f^+_h(c)$, so the bound is identical for both rules". I verified this for all $c<576$, $h\le20$.
4. **W12 tree section.** Replace commit \`6a00b54\` (not in the collatz repo) with \`c1c4822\` or a file path. Cite Lagarias–Weiss / Applegate–Lagarias for the 4/3 growth heuristic.
5. **W12 sign test.** Note that 1, 19, 226, 2,114 and 27,328 are the classical Terras/Everett survivor counts.
6. **Optional.** In "Reproduce the counts", note that \`assert\` is disabled under \`python -O\`, so the "stops the check" guarantee holds only without \`-O\`. (W12 hints at this with "standard Python settings".)

No correction changes a number in W12 or N49. Every count and distance reproduces.

---

## Plain-language summary

1. Ten million starting numbers were rerun two different ways. The counts in W12 are exactly right: the 3n−1 rule splits them roughly in thirds among its three loops.
2. W12 proves that, for very large ranges, the last few digits of a starting number say almost nothing about which loop it ends in. The proof is sound but relies on a new, unrefereed paper by Petojević and Tamura.
3. Most of this result is already in that paper. W12 gives a shorter proof and small extensions, and should say so.
4. The guarantee only kicks in for numbers far too large to ever compute with. At ten million it promises nothing, even though the data already look perfectly mixed.
5. It works the same way for 3n+1 and 3n−1. So, like the earlier arguments, it cannot tell "everything reaches 1" apart from "some numbers reach another loop", and it does not claim to.
