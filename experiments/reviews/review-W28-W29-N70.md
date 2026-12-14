# Referee report: keep only the last exit (W28, W29; N70)

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** W28 v3, W29 v2 and map item N70 (revision 852), with the author's request in note #684. I also read the items they depend on: W25 v4 (the definitions of $P_k$ and $R(k,h)$, and the parity count in its section 3), W26 v1 (the file \`crossings.py\` that W29 imports) and N69. I wrote no map items, documents or notes, and I committed nothing.
**Evidence:** every W29 source block (and W26's \`crossings.py\` and its tests), extracted verbatim and run unchanged, plus an independent C program and two Python scripts of my own (section 6). All of this is light compute: the longest single run was 80 s of CPU time and used 0.55 GB.

## 0. Verdict in one paragraph

**The three proofs in W28 are correct, and every number in W28 and W29 reproduces exactly.** The proofs are: the last-exit lemma (stopping a path the first time it comes back to or below $2^k$ loses no first arrival, as long as you start from the whole level), the bound $E(k,h)\le 2^{k-h-1}$ on *early* arrivals together with the hard cutoff $E=0$ once $2^{k+h}\ge 3^k$, and the interval bound saying that at most $\lceil (k+1)/12\rceil$ starts can share a step-$k$ value. I checked the points the author asked about: short suffixes (including a jump straight onto the arrival), the early bound at $t=k-1$, and the interval for step-$k$ preimages. All three hold. My own program agrees with the author's counts row for row on all 242 pairs through 29 bits. I extended the exhaustive check to 32 bits (308 pairs), with the same set equality and no bound failing. **The most serious problem is what is still unproved.** The "revised late-only estimate" is not a theorem. Where $2^{k+h}\ge 3^k$ it is *exactly* the W25 conjecture $R(k,h)\le 2^{k-h}$. At $h=k+1$ it already implies that no Collatz orbit diverges. Nothing in W28 controls late paths. The proposed next step (use the narrow interval for $x$ to restrict the parity steps that follow $y$) cannot give a constraint: after step $k$ the orbit depends on $y$ alone, and $y$ already determines $x$. **I could not break the estimate.** The data leave a margin that grows with $k$, roughly $R(k,h)\approx 2^{0.86k-4.7-h}$, and the only tight case is the small level $(5,5)$. **Sign test:** every argument holds word for word for the $3n-1$ rule, and its counts look the same. The sign enters nowhere. That causes no conflict, because W28 claims nothing about cycles, but it also means W28 cannot help with the cycle question. **Thresholds:** W28 and W29 claim no new cycle or verification threshold. Nothing here changes 2075, 3781, 28955 or 44247 (no "3781 → 2331"). The one threshold-like statement ($R(k,k+1)=0$ read off the published path-record ceilings) is explicitly conditional on that table being complete, and it concerns escape only.

## 1. Inputs, prior art, conditional steps

| Ingredient | Where used | Status |
|---|---|---|
| Parity words of length $j$ correspond one to one with residues mod $2^j$ (the affine identity $2^jT^j(x)=3^{u_j}x+c$) | W28 early bound; W25 §3 | **Classical** (Terras 1976, Everett 1977). Applied correctly. No novelty is claimed. |
| Maximal inequality for the nonnegative martingale $Z_j=3^{u_j}/2^j$ under uniform words | W28 early bound | **Standard** (Doob/Ville); the "freeze at first passage" proof given is complete for finite words. |
| $\lvert P_k\rvert\le q^{2\beta}2^{H_2(\beta)k}$ | W28 "small relative heights" | Proved in W25 §3; I re-derived it (section 2, row 15). |
| Path-record table (Bařina), complete through its last row | W28 "conditional shortcut" | **External, assumed complete**, and stated as an assumption. It is used only for a conditional extinction statement. |
| Revised late-only estimate | W28 "What remains open" | **Open conjecture.** It is labelled open, correctly. |
| Prior-art search | — | Not run: W28 claims no novelty, and its tools are standard. |

## 2. W28 v3: claims and verdicts

| # | Claim (section) | Verdict | Strongest objection, correction or decisive test |
|---|---|---|---|
| 1 | Setup: a retained start is odd $x\in(B/2,B)$ with next odd value $>B$ and $T^j(x)>B/2$ for $1\le j\le k$ | **correct** | "Next odd value $>B$" forces $T(x)=(3x+1)/2>B$ with $T(x)$ odd, which is the same as $x\equiv3 \pmod 4$ and $x>(2B-1)/3$. This is what the code tests. |
| 2 | Implicit in the counters: levels cannot be skipped (the code throws on a skip) | **correct** | Same last-exit argument one level up. The last value $\le 2^{l}$ before a $P_{l+1}$ input is itself in $P_{l}$. So first arrivals come in increasing level order, and W25's iterated frontier equals W28's per-start first arrivals. W29's \`test_stress\` confirms this against \`frontier\` through 20 bits. |
| 3 | **Last-exit lemma** (requested check) | **correct** | Take the last $z\le B$ before $y$ ($z=x$ at time 0 is allowed). $T(z)>B$ forces $z$ odd and $z>(2B-1)/3$, so $z$ has $k$ bits. $T(z)$ is odd: either $T(z)=y$, or $T^2(z)=T(z)/2\le(3B-2)/4<B$ would fall at or before $y$. All values from $T(z)$ to $y$ exceed $B$, and the next $k+h$ after $y$ exceed $2^{k+h-1}\ge B$, so $z\in P_k$ whatever the length of the suffix. **Shortest suffix:** $T(z)=y$ forces $h=1$ and $y\in(4B/3,3B/2)$, and the argument still holds. No earlier qualifying arrival lies on $z\to y$ because that segment is part of $x$'s path before $y$. The other inclusion holds because a stopped path is a prefix of the full path, so its first arrival is the full first arrival. (W28 calls this the "reverse inclusion"; the wording is fine.) **Decisive test:** sorted-set equality for all 242 pairs through 29 bits (author). My separate program found the same for 308 pairs through 32 bits, and for 233 pairs of the $3n-1$ rule through 29 bits. |
| 4 | It can fail for a chosen subset (27 alone loses 47; 31 recovers it) | **correct** | $27\to41\to62\to31\le32$ stops; $T(31)=47\in P_6$. |
| 5 | Escape test: no unbounded orbit ⇔ for each $k$ the stopped paths eventually have no arrivals | **correct** | An unbounded orbit never repeats, so it has a last exit from $\le B$. That exit is in $P_k$, and its stopped path is its whole future. The converse follows because $P_k$ is finite. *Objection (framing only):* the equivalence also holds without stopping, so it is a restatement of "no divergent orbits". What the lemma adds is computational: one may stop. |
| 6 | Cycles are not excluded | **correct** | Agreed. |
| 7 | Early bound, counting: the first $k-1$ parities biject $[B/2,B)$ with words; retained starts begin with 11; maximal inequality $\Pr(\max_{2\le j\le k-1}Z_j\ge a)\le (9/4)/a$ | **correct** | Each digit multiplies $Z$ by $1/2$ or $3/2$ with mean 1. Freezing at first passage preserves the average. |
| 8 | Additive error $\le(3/2)^j-1$ | **correct** | The error satisfies $e'=3e/2+1/2$ on odd steps and $e'=e/2$ on even steps, so $e_j\le(3/2)^j-1$. |
| 9 | $Z_t>\tfrac23(1-(3/4)^k2^{-h})2^h>\tfrac9{16}2^h$ at an early arrival, **including $t=k-1$** (requested check) | **correct** | From $2^{k+h}<T^{t+1}(x)<Z_{t+1}B+(3/2)^{t+1}-1$ with $t+1\le k$. At $t=k-1$ the parity of $y$ is the $k$-th decision, outside the $(k-1)$-word. The proof uses it only to write $Z_{t+1}=3Z_t/2$, and the count uses $Z_{k-1}$, which *is* inside the word. The last inequality needs $(3/4)^k2^{-h}<5/32$: true for $k\ge5,h\ge1$ (worst $k=5,h=1$: 0.119). |
| 10 | Case $t=1$ | **correct** | It only happens for $h=1$, and then $Z_2=9/4>Z_1$ also passes the threshold. |
| 11 | $E(k,h)\le2^{k-h-1}$ for $k\ge5$ | **correct** | Each start has at most one first arrival per level, so arrivals inject into qualifying words. The bound counts starts and uses neither stopping nor the retention of $y$. **Data:** the largest $E\cdot2^{h+1}/2^k$ is 0.25 (at $k=5$) and at most 0.094 for every $k\ge7$ through 32 bits, so there is much room. |
| 12 | Hard cutoff: $E=0$ when $2^{k+h}\ge3^k$ | **correct** | $T(v)+1\le\tfrac32(v+1)$ gives $T^{t+1}(x)\le3^k-1$. No early route above the cutoff in the exhaustive data (author's audit and mine) or in the 5,845 record and family pairs (section 6). |
| 13 | Revised late-only estimate $L\le2^{k-h-1}$ (low), $L\le2^{k-h}$ (high) | **gap (open, labelled open)** | Together with row 11 it gives W25's $R\le2^{k-h}$. In the high region $E=0$, so it **is** W25's conjecture. At $h=k+1$ it says $R(k,k+1)=0$ for all $k$, which implies no divergent orbits. So it is at least as hard as the divergence half of Collatz. Its two cases are tuned to the data at $(5,5)$, as W28 says. It holds on all 308 exhaustive pairs (section 6). |
| 14 | Uniform half bound fails only at $(5,5)$; quarter bound fails at $(5,4),(5,5)$ | **correct** | Reproduced: \`[(5, 5)]\` and \`[(5, 4, 1), (5, 5, 1)]\`. No new failure through 32 bits. |
| 15 | $L\le\lvert P_k\rvert\le q^{2\beta}2^{Hk}$; half bound when $h\le(1-H)k-2-2\beta\log_2q$; $1-H\approx0.05004$ | **correct (one unit conservative)** | $q^{2\beta}2^{Hk}\le2^{k-h-1}$ needs only $h\le(1-H)k-1-2\beta\log_2q$. With $2\beta\log_2 q=0.976$ the range is empty until $k\approx60$–80, so this has no effect at computable sizes. |
| 16 | 3,835,479 retained 29-bit starts; one arrival at 49 bits, none at 50; level lists for 2–4 | **correct** | Reproduced (\`stress29.out\`) and matched independently. |
| 17 | 2,205 starts $a2^{k-5}-1$ are all retained and reach 1; largest climb 234 → 356 bits at $a=25$ | **correct** | Reproduced: \`(2205, 2205, (-7, 13, 32, 19), (122, 234, 25, 356))\`. |
| 18 | 98 record peaks reproduced; no record orbit reaches a retained level above $2\times$ its bit length; 27 attains equality | **correct** | Reproduced. The table's maxima are shortcut-map maxima (27 → 4616), which matches \`trace\`. |
| 19 | Conditional shortcut: ceiling $2^{2k+1}$ misses levels 5, 29, 42, 61; $2^{2k+3}$ works through 71 bits | **correct, conditional** | Reproduced \`[5, 29, 42, 61]\`. It depends on the table being complete and says nothing about convergence, as W28 states. |
| 20 | 73 starts reach a retained 43-bit input; 73 distinct step-29 values, 71 distinct first crossings, 52 distinct arrivals | **correct** | Reproduced: \`43 73 73 71 52 0\`. |
| 21 | 479,707,247: step 29 = 84,119,225,435; step 64 = 504,060,955,606,655 (49 bits); 60-bit peak at step 90; first $\le2^{29}$ at step 260; reaches 1 at step 373; same peak as row 43 | **correct** | My own replay: peak 707,118,223,359,971,240 at step 90. Row 43 has start 319,804,831 and the same peak. |
| 22 | **Merging bound** $\le\lceil(k+1)/12\rceil$ starts per step-$k$ value (requested check) | **correct** | $r=By/3^a=x\prod(1+1/(3x_i))$. Then $0<r-x\le B[(1+\tfrac1{3B})^k-1]\le k/(3-k/B)<(k+1)/3$, using $\binom kj\le k^j$ and $k(k+1)<3\cdot2^k$. Since $x>2B/3$ and $r<2B$, $y/3^a\in(2/3,2)$ fixes $a$. The open interval has length $(k+1)/3$, and the points $\equiv3\pmod 4$ in it number at most $\lceil(k+1)/12\rceil$. **Decisive test:** among the starts that stay above $B$ through step $k$, the largest number sharing a step-$k$ value is **1 for every $k\le32$** (bound 1–3). Merging *by step $k$* never happens in range. The 73 → 52 merging above happens later. |
| 23 | Candidates 479,707,239 / 243 / 247 with $a=23$; only the last fits | **correct** | Reproduced by \`prefix_audit.py\`; the other two reach 115,389,886 and 115,389,884. |
| 24 | Interval check on 14,200 prefixes through 20 bits and the 73 starts | **correct** | Reproduced: \`14200\`, \`73\`. |
| 25 | Research decision: "assuming fresh independent bits after $k-1$ decisions would bypass the hard part" | **correct** | This is the key point, and it is stated well. |
| 26 | Research decision: "use the narrow interval for $x$ to test which later parity sequences can follow a given $y$" | **gap (cannot work as stated)** | From step $k$ on, the orbit is a function of $y$ alone. Exactly one parity sequence follows a given $y$, whatever $x$ was. The interval constrains $x$ *given* $y$, which is information about the past. Since $y$ already pins $x$ (row 22), it adds nothing about the future. What a proof of row 13 needs is the **distribution of $y=T^k(x)\bmod 2^m$ over the roughly $2^{0.9k}$ starts that stay up**, for $m$ up to about $h$. That is the same fresh-bits problem as row 25 (no 2-adic freedom is left, because $x<2^k$). |

**First invalid implication in W28:** none. **Open:** row 13 (and loops, which W28 does not claim).

## 3. W29 v2: the reproduction

| # | Item | Verdict | Note |
|---|---|---|---|
| 1 | The run block end to end | **correct** | Exit 0, 55 s wall time, 106 MB, on Python 3.15.2 and Apple clang. Outputs in section 6. The URL \`pcbarina.fit.vut.cz\` serves the page (its canonical host is \`pcbarina.fit.vutbr.cz\`). |
| 2 | Start enumeration from \`(2B/3)\|3\` in steps of 4 | **correct** | It gives the first $x\equiv3\pmod 4$ at or above $\lfloor2B/3\rfloor$ for any residue. The remark that $\lfloor2B/3\rfloor\equiv1,2\pmod 4$ is true (checked for $k=2..5$; the pattern is periodic) but not needed. |
| 3 | Retention test in the C++ (\`v&3==3\`, \`path[i+1]>2^l\`, window minimum) | **correct** | Equivalent to $P_l$, because for odd $v$, $T(v)$ is odd exactly when $v\equiv3\pmod 4$. The guard \`i+l>=path.size()\` skips only windows that would contain 1, which could not pass anyway. |
| 4 | \`routes.cpp\` stopped flag (\`v<=B\` checked before the membership test, from time 1) | **correct** | The "strict" sets are exactly the stopped first arrivals. The set comparison throws on any difference. |
| 5 | Unit tests (\`test_stress\`, \`test_split\`, \`test_exit\`) | **correct** | 4 tests pass in 3.5 s. They compare against independent Python replays through 16–20 bits. |
| 6 | Audits (\`stress.py\`, \`split_audit.py\`, \`exit_audit.py\`, \`route_audit.py\`, \`prefix_audit.py\`) | **correct** | All assertions pass. \`prefix_audit.py\` sits outside the run block, as W29 says. |

## 4. N70 (revision 852)

N70's summary matches W28 exactly. Its last sentence ("Next test the later parity constraints using the recovered start interval") inherits the objection in W28 row 26.

## 5. The mirror gate and the threshold question

**Does the argument hold verbatim for $3n-1$? Yes, every part.**
- **Last-exit lemma:** the same proof works with $T(z)=(3z-1)/2>B$, so $z>(2B+1)/3$, and $T(z)/2<B$. Exhaustive check: set equality on all 233 nonempty pairs for $3n-1$ through 29 bits. Paths end in one of the cycles through 1, 5 or 17, each followed one extra lap.
- **Early bound and cutoff:** the martingale is unchanged. The additive error is now *negative*, which only helps, and $T(v)-1\le\tfrac32(v-1)$ gives the same $3^k$ cutoff. No failure in the data.
- **Merging bound:** $r=x\prod(1-1/(3x_i))<x$, so the interval sits on the other side with the same length.
- **Counts:** statistically the same as $3n+1$. For example $\lvert P_{29}\rvert$ is 3,835,610 against 3,835,479, and $R(29,20)=1$ for both rules. The revised estimate and W25's bound hold for $3n-1$ on every pair through 29 bits.

**Where the sign enters: nowhere.** This is not a defect of W28, because W28 is about escape and states that it cannot exclude cycles. Both rules are believed to have no divergent orbits, so the mirror is a *consistency* control here and cannot falsify anything. What the escape argument does use is the multiplier: $3/2$ and $1/2$ average to exactly 1, which makes $Z_j$ a martingale. Under $5n+1$ (average $3/2$) the early-bound proof breaks, as it must, because $5n+1$ orbits are believed to diverge. A $5n+1$ control is the meaningful falsification test for any future proof of the late estimate. The sign test applies to cycle claims, and there are none here.

**Thresholds.** W28 and W29 assert no bound on cycle length or minimum. They do not touch N13's window counts or the Lean bounds F1–F6 (2075, 3781, 28955, 44247 in units of $2^{60}$), and they do not justify replacing any of them (for example 3781 → 2331). The numbers they do give are exact finite counts, which I confirmed. The extinction cutoffs $R(k,k+1)=0$ are proved by enumeration for $k\le29$ (mine: $\le32$) and otherwise depend on the path-record table being complete.

## 6. Reproduction

All files are under \`experiments/reviews/review-W28-W29-N70/\`.

**\`verbatim/\`**: W29's 13 source blocks and \`prefix_audit.py\`, plus W26's \`crossings.py\` and \`test_crossings.py\`, extracted unchanged. \`run.sh\` is W29's run block. Outputs are in \`verbatim/.crafter/\`.

\`\`\`
python3 -m unittest test_stress test_split test_exit   -> Ran 4 tests in 3.497s, OK
stress.py      -> (29, [3835479, 1329138, 525521, 241719, 105626, 47492, 22458, 10054, 4847, 2268, 1013, 520, 232, 102, 52, 24, 14, 10, 4, 2, 1, 0])
                  (96, (0, 5, 27, 5, 10), [5, 29, 42, 61])
                  (2205, 2205, (-7, 13, 32, 19), (122, 234, 25, 356))
split_audit.py -> (242, [(5, 4, 1), (5, 5, 1)], (0.25, 6, 4, 1))
exit_audit.py  -> (242, [(5, 5)])
route_audit.py -> 43 73 73 71 52 0 / 44 35 35 34 24 0 / 45 22 22 21 14 0 / 46 13 13 12 10 0 /
                  47 5 5 4 4 0 / 48 2 2 2 2 0 / 49 1 1 1 1 0
                  [(479707247, 84119225435, 189268257230, 504060955606655, 64)]
prefix_audit.py-> 14200 / 73 / 23 84119225435 [479707239, 479707243, 479707247]
                  479707239 115389886 / 479707243 115389884 / 479707247 84119225435
total: 55 s wall, 106 MB
\`\`\`

**\`own/\`** (independent; \`run_own.sh\` lists the commands):

- **\`indep.c\`**: plain C with 128-bit arithmetic. It tests *every* odd $x\in(B/2,B)$ against the definition of $P_k$, using the next odd value computed directly rather than the code's mod-4 shortcut. Retention of every candidate is re-simulated from the candidate itself rather than read from a stored path. It computes full and stopped first arrivals separately for each level (no no-skip assumption), and the early/late split. It checks set equality, $E\le2^{k-h-1}$ ($k\ge5$), the cutoff, the revised estimate, W25's bound and the merging multiplicity. A sign switch runs $3n-1$, with terminal cycles.
  - $3n+1$, $k=2..29$: all 242 rows of \`(k, h, R, E, L)\` **identical** to the author's \`exit.out\`; 0 failures (20 s).
  - $3n+1$, $k=30,31,32$: 66 more pairs. Set equality and all bounds hold. $\lvert P_{30}\rvert,\lvert P_{31}\rvert,\lvert P_{32}\rvert$ = 7,075,405, 12,806,255, 25,101,877. The last nonzero heights are $R(30,19)=1$, $R(31,24)=1$, $R(32,23)=1$ (24 s, 48 s, 80 s CPU; 0.55 GB peak).
  - Merging: the largest multiplicity of a step-$k$ value among starts that stay up is 1 for every $k\le32$.
  - $3n-1$, $k=2..29$: 233 pairs, set equality, no failures (18 s).
  - Margins (largest ratio to the bound, over $h$): $R\cdot2^h/2^k$ and $L$/revised limit are 1.0 at $k=5$, 0.25 at $k=6$, 0.125 at $k=7$, at most 0.063 for $k\ge8$, and at most 0.008 for $k\ge23$. A fit of $\log_2(R(k,h)2^h)$ over $k=16..32$ gives slope 0.857 and intercept −4.67, so $R(k,h)\approx2^{0.86k-4.7-h}$. The margin against $2^{k-h}$ grows like $2^{0.14k+4.7}$. Under this fit, the expected number of levels $k>32$ with $R(k,k+1)\ge1$ is 0.008. Even if the slope beyond 32 bits rose to $H\approx0.95$, the most that $\lvert P_k\rvert$ allows, it would be about 0.02 (anchored at the observed 32-bit value). This is a heuristic, not evidence of a proof.
- **\`climbs.py\`**: every retained crossing on every path in the record table (rows 0–97) and in the families $2^k-1$ and $a2^{k-5}-1$ ($k\le128$) is used as a start: 24,434 crossings, giving **lower bounds** on $R(l,h)$ for 5,845 pairs up to level 179. Late-only status is decided exactly by a backward search over routes of length $\le l-1$. Results: no violation of W25's bound or the revised estimate; no early route above the cutoff; for $l>32$ the worst ratio $R_{\rm found}\cdot2^h/2^l$ is $1/64$ (at $(42,36)$); the largest $h-l$ is 0, at $(5,5)$. Runs in 5 s. Output in \`own/climbs.out\`.
- **\`check_479707247.py\`**: the 49-bit climb and row 43, replayed from scratch. Output in \`own/check_479707247.out\`.

## 7. Corrections and suggestions for the author

1. **W28 row 26 / N70:** drop "use the narrow interval for $x$ to test which later parity sequences can follow $y$". The future after step $k$ is a function of $y$, and $y$ determines $x$ (no merge by step $k$ through 32 bits). A useful next object is the empirical distribution of $T^k(x)\bmod 2^m$ over the starts that stay up, compared with uniform, for $m$ up to about $h$. Any proof of row 13 must show something like that, and the data can show how far equidistribution holds.
2. **W28 "What remains open":** say plainly that in the high region the revised estimate *is* W25's conjecture, and that at $h=k+1$ it implies no divergent orbits. Then a reader cannot mistake the split for a reduction.
3. **W28 small heights:** "$-2$" can be "$-1$" (cosmetic).
4. **W28 merging bound:** add the observation that the bound is never attained. The multiplicity is 1 through 32 bits, so merging by step $k$ plays no role in the small counts; the late merging (73 → 52) is where it happens.
5. **Controls:** for any future argument about late paths, run a $5n+1$ control (it should fail) alongside the $3n-1$ control (it should pass, and here it does).

## 8. Plain-language summary

1. The author showed that when you follow every climbing number from one size class, you can stop following a path the moment it drops back, without losing any of the places the group reaches. That proof is right.
2. The author also proved two limits: few numbers can climb high *quickly*, and almost no two starts can meet within the first $k$ steps. Both proofs are right, and every count re-ran exactly. My separate program agrees and extends the counts from 29 to 32 bits.
3. The real question, whether numbers that climb *slowly* must eventually stop climbing, is still open. The proposed estimate for it is the earlier conjecture in a new form, and proving it would already rule out runaway Collatz orbits.
4. I tried to break the estimate with all starts up to 32 bits, the published record-holders and long special families. Nothing came close except one tiny case at 5 bits that the author already knew.
5. Everything here works equally for the "twin" rule $3n-1$. So none of it can rule out extra loops, and it does not change any of the project's verified loop-length thresholds.
