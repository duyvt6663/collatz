# Referee review of W03 (version 2), "Can Tao's Collatz bound use a single fixed cutoff?"

Reviewer: independent referee, 2026-12-13. Parent read: W02 (version 11). Sources opened: Tao arXiv:1909.03562 (latest = v7, also v5), the ProofAtlas page for Mazur's predecessor result, Bařina's DNB catalogue record and project page. Scripts: `w03_checks.py`, `w03_checks2.py` in the scratchpad.

## Verdict in plain words

1. Every mathematical step in W03 checks out, and every number we could recompute matches. Nothing is wrong.
2. But the "target" (one fixed cutoff, $2^{71}-1$, with a vanishing share of exceptions) is not a step towards Collatz: given the sources W03 itself relies on, it is *exactly equivalent* to the Collatz conjecture. Tao poses this very question in his Remark 1.4 and expects it to be "almost as hard"; W03 does not cite that remark.
3. Splitting the target "one minimum at a time" is also exactly as hard: each piece is automatically true unless that number is itself a counterexample, so there is no concrete piece to work on.
4. The one new estimate ("short paths") is correct but modest. It rules out paths with at most $0.4log_2 n$ odd steps, while a typical path has about $2.4log_2 n$. It follows from a 1970s fact (Terras, Everett) that should be credited.
5. Best next move: relabel the equivalences, then try to make Tao's quantitative Theorem 3.1 explicit. That is the only route here that yields a number that can improve.

## Step table

| # | Step in W03 | Mark | Reason |
|---|---|---|---|
| 1 | Defines $M(n)$ (orbit minimum, start included) and $p_X(B)$ with weight $1/n$ normalised by the harmonic sum | VALID | Same as Tao's $\mathrm{Col}_{\min}$ and $\mathbf{Log}(\mathbb N+1\cap[1,X])$ (Def. 1.2). |
| 2 | Tao gives $\forall\varepsilon\,\exists B_\varepsilon:\ \limsup_X p_X(B_\varepsilon)\le\varepsilon$ | VALID | Remark 1.4 and footnote 2: lower *logarithmic* density of $\{\mathrm{Col}_{\min}\le C_\delta\}$ is at least $1-\delta$, which is the same as $\limsup$ of the failure probability $\le\delta$. Quantifier order (ε first, then B) is right. |
| 3 | "A smaller tolerance may need a much larger cutoff; no guarantee it lies in the checked range" | VALID, incomplete | Theorem 3.1 (p. 16) quantifies this: $p_X(B)\ll(\log B)^{-c}$ **for every** $X\ge2$, so $B_\varepsilon=\exp(O(\varepsilon^{-1/c}))$, matching Remark 1.4's $C_\delta\ll\exp(\delta^{-O(1)})$. The constants are not explicit. |
| 4 | Target: $p_X(V)\to0$ with $V=2^{71}-1$, or along a subsequence | VALID as sufficient; GAP in labelling | It is also trivially necessary (if Collatz holds, $p_X(V)=0$ for all $X$). With steps 6–9 the target is **equivalent** to Collatz. W03 says "remains open" but should say "equivalent to the conjecture" and cite Remark 1.4. |
| 5 | Toy model $P(\text{min}=j)=2^{-j}$ gives $P(>B)=2^{-B}$ | VALID | $\sum_{j>B}2^{-j}=2^{-B}$; correctly labelled as logic only. |
| 6 | $M(n)\le V$ exactly when $n$ reaches 1 | VALID | Needs every $n<2^{71}$ to reach 1 (Bařina; see citations). The start counts in $M(n)$, so $n\le V$ is covered. |
| 7 | A counterexample forces failures of positive lower natural density | VALID | ProofAtlas states this directly as a supporting theorem (`nonconvergence_positive_lower_density_of_counterexample`), not only via the predecessor theorem. |
| 8 | Summation by parts: $\sum_{n\le X,\,\text{fail}}1/n=F(X)/X+\int_1^X F(t)t^{-2}dt\ge c\ln X-O(1)$ | VALID | Identity checked numerically, agreeing to 1e-15 on a random set up to $10^5$. Mazur's bound holds for integer $X\ge X_0$; for real $t$, $F(t)\ge ct-c$, absorbed in $O(1)$. |
| 9 | Divide by $H_X\sim\ln X$: $\liminf p_X(V)\ge c>0$, so not even a subsequence tends to 0 | VALID | Positive lower natural density implies positive lower log density. |
| 10 | $p_X(V)=\sum_{m=V+1}^{B}q_X(m)+p_X(B)$ | VALID | $M$ is integer-valued. |
| 11 | Finitely many $q_X(m)\to0$ plus $\limsup p_X(B)\le\varepsilon$ with $B\ge V$, then $\varepsilon\to0$ | VALID | Enlarging $B$ only lowers $p_X(B)$. Limits in $X$ are taken before $\varepsilon\to0$, and $B$ depends on $\varepsilon$ only, so no uniformity in $m$ is needed. |
| 12 | Calls "$q_X(m)\to0$ for each fixed $m>V$" "a smaller question we can attack one minimum at a time" | GAP (overclaim) | (a) $q_X(m)\equiv0$ unless $m$ is itself a counterexample whose orbit never dips below $m$, so no specific $m$ gives a non-trivial instance. (b) If a least counterexample $m_0$ exists with $3\nmid m_0$, every start visiting $m_0$ has minimum $m_0$, and Mazur plus step 8 give $\liminf q_X(m_0)>0$. If $3\mid m_0$, the same argument applied to the next orbit value $a$ with $3\nmid a$ puts positive mass on the finite window $[m_0,a]$. So "for all $m$" is equivalent to Collatz, not weaker. |
| 13 | "If a least counterexample exists, all its predecessors satisfy both conditions" | VALID | Any value below $m_0$ on such a path would be a smaller counterexample. |
| 14 | Shortcut map $T$ keeps the odd count and the minimum | VALID | The omitted value $3x+1>x$. |
| 15 | With $h=j-\lceil\log_2m\rceil-1$, the value after $h$ steps is $\ge 2m$ | VALID | $2^j/2^h=2^{\lceil\log_2 m\rceil+1}\ge2m$. Brute force confirms it for every $n$ in blocks $j=18,20,21$. |
| 16 | First $h$ parities exactly uniform on the block | VALID (minor wording) | Terras–Everett bijection; the block is $2^{j-h}$ complete residue systems mod $2^h$. Brute force: bijection holds for $h\le14$; block counts equal binomial counts exactly (131072, 627248, 1048576). Wording: after $r$ steps, $n$ and $n+k2^r$ differ by $3^{\ell}k$, which is odd when $k$ is odd, not "by a power of 3". |
| 17 | Binomial($h$,1/2) with budget $0.4(j+1)$; Chebyshev gives $O(1/j)$ | VALID | Bites only once $0.4(j+1)<h/2$, i.e. $j>5\lceil\log_2m\rceil+9$; for $m\approx2^{71}$ that is $j\ge370$ ($n\ge2^{370}$). Hoeffding would give exponential decay. |
| 18 | $1/n$ weights vary by at most 2 within a block; averaging blocks gives log density 0 | VALID | The average over blocks of $O(1/j)$ is $O(\log J/J)\to0$. It even holds for natural density. |
| 19 | Presented as an estimate "among starts with minimum $m$" | GAP (presentation) | The proof never uses $M(n)=m$. It is an unconditional statement about all $n$ (few odd steps in the first $\approx\log_2 n$ steps is rare), a corollary of Terras/Everett. Credit it, and say the cap $\kappa<1/2$ is built into the method. |
| 20 | "What remains"; long paths unresolved | VALID, honest | The caveat is correct. Typical paths (about $2.41\log_2 n$ odd steps) are all in the unresolved part. |

No step is WRONG. Hidden assumptions checked: no independence of parity bits is assumed beyond the exact uniform window (the doc says so itself). Upper and lower density are used in the right places (a lower-density hypothesis from Mazur becomes a lower bound on failures; Tao's lower log density of successes becomes an upper bound on failures). The summation-by-parts constants are harmless.

## Citation checks

- **Tao, arXiv:1909.03562** (latest is v7; pages checked in v7 and v5, both the same at the anchors used).
  - Theorem 1.3, p. 3: "Let $f\to+\infty$. Then $\mathrm{Col}_{\min}(N)<f(N)$ for almost all $N$ (logarithmic density)". W03 states it correctly. "Almost all" is Def. 1.2: logarithmic density 1.
  - The "equivalent formulation" is **Remark 1.4 and footnote 2** (same page), which speaks of *lower* logarithmic density at least $1-\delta$ and $\mathrm{Col}_{\min}\le C_\delta$. W03's $\limsup p_X\le\varepsilon$ is the correct translation. Please cite "Remark 1.4, footnote 2" rather than "the discussion immediately after".
  - **Missing from W03:** Remark 1.4 asks exactly W03's question (an absolute constant $C_0$) and calls it "likely almost as hard to settle as the full Collatz conjecture". Footnote 3 (credited to Ben Green) says an explicit version plus numerical verification could give Collatz for a set of positive log density. Theorem 3.1 (p. 16) gives the uniform bound $P(\mathrm{Col}_{\min}(\mathbf{Log}(\mathbb N+1\cap[1,x]))\le N_0)\ge1-O(\log^{-c}N_0)$ for all $x\ge2$.
  - "Tao's first-passage comparison", p. 9: this is Proposition 1.11 (stated from p. 8), estimates (1.19)–(1.20). The anchor lands correctly; cite it as "Prop. 1.11, (1.20)".
- **Mazur, ProofAtlas "Positive Lower Density of Collatz Predecessors"**: it states, for fixed $a>0$ with $3\nmid a$, constants $c(a)>0$ and $X_0(a)$ such that at least $c(a)X$ distinct $n<X$ reach $a$ for every natural $X\ge X_0(a)$, with ordinary steps. This is lower *natural* density, as W03 and W02 say. Lean status: built, no `sorry`, axioms propext, Classical.choice and Quot.sound; ProofAtlas rebuilt the 388-file import closure but notes it was "not an independent LeanChecker run". W03's "ProofAtlas reports a Lean check" is accurate. A third root states that upper-natural-density-one convergence implies Collatz; W03's log-density version (steps 8–9) is a correct adaptation.
- **Bařina**: the link `https://d-nb.info/1370796994/34` returned "Kein Objekt vorhanden" (object not found) to curl on 2026-12-13. The DNB record 1370796994 exists: D. Barina, "Improved verification limit for the convergence of the Collatz conjecture", J. Supercomput. 81 (2025), article 810, DOI 10.1007/s11227-025-07337-0. The author's project page (pcbarina.fit.vutbr.cz) records "2025-01-15 the convergence of all numbers below $2^{71}$ is verified" and now $2075\times2^{60}\approx2^{71.02}$. So $V=2^{71}-1$ is supported. I did not read the paper's own text, because the PDF link failed. Switch the link to the DOI.
- **Terras (1976) / Everett (1977)** (Tao's refs [21], [8]): the parity-vector bijection used in step 16 comes from them and is not cited.

## Numbers (recomputed)

| Quantity | Value | Note |
|---|---|---|
| $3/\ln(4/3)$ | 10.4282 | Heuristic mean ordinary steps per $\ln n$; E03 measured mean $10.428\ln n+3.77$. The 10.46 clock is 0.3% above. |
| $2/\ln(4/3)$ | 6.9521 | Shortcut steps per $\ln n$ |
| $1/\ln(4/3)$ | 3.4761 | Odd steps per $\ln n$ |
| $\ln2/\ln(4/3)$ | 2.4094 | Odd steps per bit ($\log_2 n$). W03's 0.4 is 16.6% of this. |
| $3\ln2/\ln(4/3)$ | 7.2283 | Ordinary steps per bit |
| $\ln V$, $V=2^{71}-1$ | 49.21 | Enters Tao Thm 3.1 as $(\log V)^{-c}$ |
| $\log3/\log4$ | 0.7925 | Korec exponent quoted by Tao (context) |
| Toy model $P(>7)$ | 0.0078125 $=2^{-7}$ | matches |
| Short-path bound, $m\approx2^{71}$ | exact binomial tail: 0.52 ($j=369$), 0.37 ($j=400$), 0.10 ($j=500$), $1.7\times10^{-5}$ ($j=1000$) | Chebyshev: vacuous below $j=370$; 0.62 at $j=500$; 0.058 at $j=1000$ |

The typical-odd-count figures are heuristic (random-model) values, supported by E03's measured mean. They are not theorems.

## Questions for the author

1. Given Bařina ($M\le V\iff$ reaches 1) and Mazur (steps 7–9), do you agree that "$p_X(V)\to0$ along some subsequence" is *equivalent* to the Collatz conjecture? Will you say so in the first section and cite Tao's Remark 1.4, which poses the same question?
2. Do you agree that "$q_X(m)\to0$ for all $m>V$" is also equivalent to the conjecture (step 12b), so the decomposition moves the difficulty without reducing it? If not, which single $m$ gives a non-trivial instance, given that $q_X(m)\equiv0$ unless $m$ is a counterexample?
3. Why not use Theorem 3.1 (uniform in $X$, $p_X(B)\ll(\log B)^{-c}$) in place of the $\limsup$ form? It turns "we might get a much larger cutoff" into $B_\varepsilon=\exp(O(\varepsilon^{-1/c}))$.
4. The short-path proof never uses $M(n)=m$. Will you restate it as an unconditional corollary of Terras/Everett and drop "first estimate" phrasing that suggests it is specific to minima?
5. Can the coefficient $\kappa$ (now $<1/2$) be pushed past $1/2$ by any known tool? Tao's Prop. 1.9 needs $n_0\ge(2+c_0)n$ uniform bits for $n$ Syracuse (odd) steps, which caps that tool near $\log_2 N/2$ odd steps too. Is the 3-adic first-passage machinery (Prop. 1.11) the only way past it?
6. W04's "candidate time estimate" relies on Prop. 1.11. Is it a theorem, a conditional statement, or a heuristic? Please label it in W03's pointer.
7. Please replace the Bařina link with DOI 10.1007/s11227-025-07337-0 (the DNB PDF link returned not-found today).

## Recommended next steps (ranked by expected value)

Note first: **no experiment can test W03's target directly.** Every $n<2^{71}$ has $M(n)=1$, so measured $p_X(V)$ and $q_X(m)$ are identically 0 at every testable size. The short-path lemma has already been confirmed by brute force here (exact binomial counts in blocks $j=18,20,21$). Cheap falsification is only possible for the *quantitative* pieces below.

1. **Relabel W03 (hours, certain value, prerequisite).** State the equivalence chain Collatz ⇔ fixed cutoff ⇔ all $q_X(m)\to0$. Cite Remark 1.4, footnotes 2–3, Theorem 3.1 and Terras/Everett. Fix the Bařina link. Add the free sieve: $q_X(m)\equiv0$ for even $m$ and for $m\equiv1\pmod 4$, and $q_X(m)\to0$ when $3\mid m$ (only $2^km$ visit $m$). This is required before anything built on W03 compounds.
2. **Make Tao's Theorem 3.1 explicit (tree of checkable pieces, a number that only improves).** Target: explicit $C,c$ with $\sup_X p_X(B)\le C(\ln B)^{-c}$. Then plug in $B=V$ ($\ln V=49.2$). If $C\cdot49.2^{-c}<1$, the result is a *proven* positive lower log density of convergence (Green's footnote 3). It improves with every sharper lemma and every larger verified range (the dial is $V$ from Bařina, plus $\alpha$ and the exponent in (1.20)). The pieces are Prop. 1.9's $c_1$, Prop. 1.11's $c$ and $\alpha$, and the Section 3 reduction; each can be its own card and later its own Lean file. Cheap falsifier (one afternoon): trace how $c$ in Thm 3.1 depends on (1.20). If any step is ineffective, or $c$ comes out tiny, then $49.2^{-c}\approx1$ and the route is dead for this $V$. Label the result as log density, which is not comparable with Mazur's clocked natural-density bound. Prior: likely a useless bound, but cheap to find out and fully reusable.
3. **Measure first-passage stabilisation (pilot crowd, cheap, reuses E03 code).** Sample $N$ log-uniform on $[y,y^\alpha]$ for $y=x^\alpha$ and $x^{\alpha^2}$ ($x$ from $2^{20}$ to $2^{60}$), record the first Syracuse value below $x$, and estimate the total-variation distance in (1.20) on coarse bins (e.g. $\log$ of the value and residues mod $3^k$). Fit the decay against $\log x$. This gives an empirical exponent for the quantity W04 leans on, and falsifies W04's estimate quickly if the distance does not shrink. Label the output as measurement, not proof.
4. **Turn the short-path lemma into a stated dial $\kappa$ (low cost, low ceiling).** Use Hoeffding to get exponential decay, state the lemma for all $m\le n^{\theta}$ with $\theta<1-2\kappa$, and measure (cheaply, as in E03) the distribution of odd-step count divided by $\log_2 n$ up to the first value below $m$. Expect it to concentrate near 2.41, which shows how much of the mass the method leaves. Do not invest beyond this unless question 5 finds a way past $1/2$.
5. **Sieve of possible minima (bookkeeping, links to I09/Terras).** Count residue classes mod $2^k$ that can contain an $m$ whose orbit never drops below $m$ (infinite stopping time), as $k$ grows. This is a cheap, monotone number, but it is mostly known (Terras 1976; Lagarias's surveys), so search the literature before computing.
