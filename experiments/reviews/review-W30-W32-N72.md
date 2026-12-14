# Referee report: future parity words and the first-band climb bound (W30, W31, W32; N72)

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** W30 v4, W31 v1, W32 v2 and map item N72 (revision 862), with the author's request in note #699 on N72. I also read N70 (revision 862), the earlier report \`review-W28-W29-N70.md\`, W28 v5 (the last-exit lemma and the merging interval that W30 and W32 use) and W26 v1 (\`crossings.py\`, which W31 and W32 import). I wrote no map items, documents or notes, and I committed nothing.
**Evidence:** every source block of W31 and both scripts of W32, extracted verbatim and run unchanged, plus independent C and Python programs of my own (section 6). All light compute: the longest run was 124 s wall (44 s CPU) and the largest used 0.1 GB.

## 0. Verdict in one paragraph

**Everything the author asked about is correct, and every number reproduces exactly.** In W30, the parity inversion (Claim 1: at most $2^{k-b}$ step-$k$ values can be followed by a given word of $s$ decisions) and the full-period construction (Claim 2: every finite word is realised after step $k$ on a path that stays above $2^k$, for infinitely many $k$) are both proved correctly. The 2-adic step ($9^{2^j}-1$ has exactly $j+3$ factors of two) is right. In W32, the three key points hold: **43 intervals** of width $3\cdot2^{k-7}$ are exactly enough to cover the band; **at most two** eligible values (not divisible by 3) share a word in each interval; and the **frozen comparison path** started at the interval's right end succeeds whenever a real path with the same word succeeds. The bound $C\le\frac{44763}{57344}2^{k-h}$ is therefore **proved, not heuristic**, and the constant is exact arithmetic. The counts 4,530 / 4,529 / 59,091 are right. My own programs agree on all 77 pairs and extend the check to 153 pairs ($k\le24$, $h\le10$) for both $3x+1$ and $3x-1$ with no failure. **The most serious problem is scope, not correctness.** W32 covers only routes whose step-$k$ value lies in the first band (between 1% and 31% of the starts that stay up, 19% at 29 bits). It covers only the next $k-7$ steps, and the count is trivially zero once $h\ge1+0.585(k-7)$. The proposed next step (carry the surviving residues into a second window "without adding fresh starts") meets the obstacle the previous report named. After one window the surviving values are no longer whole residue classes, so the equal-weight average over words has nothing to average over. With no time limit, a version of W32 with any constant below 2 would already rule out divergent Collatz orbits. **Sign test:** W30's parity coding and W32's bound hold for $3x-1$ (for W32 word for word, with a better drift of $-1/4$). The sign enters nowhere. That is harmless, because neither document says anything about cycles. **Thresholds:** nothing here touches N13 or the Lean bounds 2075, 3781, 28955 and 44247 (no "3781 → 2331"). The only new constant, $44763/57344$, belongs to a finite-window climb bound. It is proved, but it is not a verification threshold.

## 1. Inputs, prior art, conditional steps

| Ingredient | Where used | Status |
|---|---|---|
| Parity words of length $j$ correspond one to one with residues mod $2^j$; lifting a residue changes the value after $j$ steps by $3^a$ | W30 Claim 1 and the exact recovery; W32 (words ↔ residues mod $2^n$) | **Classical** (Terras 1976, Everett 1977). W30 cites Rozier and Terracol, arXiv:2502.00948 ("Paradoxical behavior in Collatz sequences"; I checked that the link resolves to that paper) and claims no priority. |
| $T(v)+1\le\tfrac32(v+1)$ | W30 Claim 1, W30 size filters | Elementary; correct. |
| Merging interval: at most $\lceil(k+1)/12\rceil$ starts per step-$k$ value | W30 Claim 1 corollary, \`decode.starts\` | Proved in W28 and confirmed in the previous report. |
| Equal-weight average over words with freezing (a discrete optional-stopping argument) | W32 | A standard tool: it is the deterministic form of the maximal inequality W28 already used for early arrivals. It is applied correctly, with no randomness assumption. |
| Prior-art search | — | Not run beyond the citation check. Neither document claims novelty, and the tools are standard. |

## 2. W30 v4: claims and verdicts

| # | Claim (section) | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | Surviving starts ($T^i(x)>2^k$, $1\le i\le k$) are exactly the starts that can feed W28's late paths, and are a subset of W28's retained starts | **correct** | A stopped path must stay above $B$ from step 1, so a late arrival needs survival through step $k$. Survival implies $x$ odd, $x\equiv3\pmod4$ and $x>(2B-1)/3$, which is the enumeration \`(2B/3)\|3\` step 4 in \`buckets.cpp\`. My census tests every $x<2^{29}$ with no shortcut and gets the same 1,642,808. |
| 2 | 29-bit census: all step-29 values distinct; every 17-step word seen; 427 absent at 18; 1,641,297 words at 29; most common 29-word occurs twice | **correct** | Reproduced verbatim (\`buckets.out\`) and independently with future words *simulated* rather than read from residues (\`census.out\`): 131,072/131,072 at $s=17$, 261,717 = $2^{18}-427$ at $s=18$, 1,641,297 with maximum multiplicity 2 at $s=29$. |
| 3 | Long climb: the first 14 / 20 / 29 of the 35 decisions after step 29 leave 106 / 3 / 1 starts; the 35 end at 504,060,955,606,655 (49 bits) | **correct** | Reproduced both ways (also 2 starts at 24, and 1 at 32 and 35). $T^{64}(479{,}707{,}247)$ = 504,060,955,606,655. W30 says honestly that the word was chosen after seeing the climb. |
| 4 | **Claim 1** (requested): at most $2^m$, $m=k-b$, $b=\min(k,\lfloor s\log_32\rfloor)$, distinct step-$k$ values per word, for *all* $1\le x<2^k$ | **correct** | $u=T^b(x)$ satisfies $u+1\le(\tfrac32)^b2^k=3^b2^m$, so $0<u<3^b2^m\le2^{m+s}$. The word of length $m+s$ from $u$ fixes $u$ mod $2^{m+s}$, so each of the $2^m$ guesses of the first $m$ decisions leaves at most one $u$, and hence at most one $y=T^m(u)$. **Decisive test:** brute force over every $x<2^k$, $k\le14$, $0\le s\le k+8$ (221 pairs, words simulated): no failure, and the bound is never attained when $m>0$. The size step $u<3^b2^m$ also holds for every $x$. |
| 5 | Inputs per word $\le2^m\lceil(k+1)/12\rceil$ for surviving starts; $s=k$ gives $2^{\lceil(1-\log_32)k\rceil}$; 2,048 at 29 bits | **correct** | $29\log_32=18.30$, so $m=11$. Uses the merging interval from W28. |
| 6 | Parity-fact induction (lifts differ by $3^a$, odd) | **correct** | Classical; \`test_all_parity_words_invert_correctly\` checks all words through length 10. |
| 7 | **Exact recovery** (requested, "parity inversion"): $T^m(v+2^mt)=z+3^at$, $t\equiv(r-z)3^{-a}\pmod{2^s}$, least solution, size filter $u<3^b2^m$ and $u>B$ (when $b\ge1$) | **correct** | The first $m$ parities of $v+2^mt$ are those of $v$, so the affine form holds. $u<2^{m+s}$ forces $t<2^s$, so the least solution is the only one. The extra filter $u>B$ is valid because $u=T^b(x)$ with $b\ge1$ is a post-crossing value. The extension $T(0)=0$ handles $v=0$. **Test:** 128 guesses, 41 candidate endpoints, one start at $k=29,s=35$ (verbatim). W31's unit test compares every bucket with brute force for $k\le10$. My \`allodd_inv.c\` self-test recovers every survivor from its own $y$ for $k=8..22$ by a separate inverse (the W28 interval only). |
| 8 | **Claim 2** (requested, "full-period construction"): $x=7\cdot2^{k-3}-1$ ($k$ even, $\ge8$) survives; $y_k=(7\cdot3^{k-2}+1)/8$; $y_{k+2}=9y_k-1$; $y_k>2^{k+s}$ for $k\ge8+2s$ | **correct** | $T^j(x)=7\cdot3^j2^{k-3-j}-1$ while odd. $z=7\cdot3^{k-3}-1\equiv4\pmod8$ because $3^{\rm odd}\equiv3$. Then two halvings and one odd step. $y_{k+2}/2^{k+2}=\tfrac94(y_k/2^k)-2^{-k-2}>2\,y_k/2^k$ because $y_k>1$, and $y_8/2^8=2.49$. So $y_k>2^{k+s}$ and $s$ halvings cannot reach $2^k$. **Test:** direct simulation for every even $k\in[8,400]$ (W31 goes to 256), including the recurrence and the margin. |
| 9 | $v_2\big((9^{2^j}-1)/8\big)=j$; $F(y)=9y-1$ has exact period $2^s$ on every residue mod $2^s$ | **correct** | $F^N(y)-y=(9^N-1)(y-\tfrac18)=(8y-1)(9^N-1)/8$, with $8y-1$ odd. By lifting the exponent, $v_2(9^N-1)=3+v_2(N)$ for even $N$ and $3$ for odd $N$. So $F^N\equiv{\rm id}\pmod{2^s}$ exactly when $2^s\mid N$, which makes the orbit a single cycle through all residues. Checked for $j\le24$ and $s\le18$. |
| 10 | Every word of length $s$ is realised at one of the $2^s$ even lengths starting at $8+2s$; bit-by-bit search | **correct** | **Decisive test** (\`claim2.py\`): for $s\le10$, each word occurs *exactly once* in one period, and the realising start was replayed in full through step $k+s$ above $2^k$ (2,047 paths, $k$ up to 2,074). |
| 11 | Research decision: no fixed word or fixed finite list of words can be forbidden across all surviving starts | **correct** | Immediate from row 10. W30 rightly adds that this says nothing about one escaping orbit, and that a ban whose length grows with $k$ is not excluded. |
| 12 | No all-odd word of length $k$ at step $k$ among survivors, $2\le k\le39$ | **correct (finite observation)** | Verbatim audit passes. Independently: forward with simulated words through $k=33$, and my own inverse through $k=39$ (7.4 million candidate $y$ at 39 bits): no hit. *Objection (weight):* few hits are expected. Each survivor has a $2^{-k}$ chance, so the expected number of hits at level $k$ is (survivors)$/2^k$. Summed over $k=2..33$ from my census that is 0.77, and only 0.15 for $k>10$, so seeing none is unsurprising. The absence is not evidence of a structural ban, which W30 also says. |
| 13 | Height bound $\min(2^{k-b},2^{\max(0,k+d-1-s)})$; one at 29 bits with $s=29,d=1$ | **correct** | One residue mod $2^s$ has at most $\max(1,2^{k+d-1-s})$ representatives in an interval of length $2^{k+d-1}$. |
| 14 | Route-log replay: 22 starts reach a retained 45-bit input, 14 arrivals, step-29 lengths 30–42 bits, extra time 12–155; 376,081,663 ($y$ = 814,171,931, input at step 98); 490,471,119 ($y$ = 86,006,727,854, step 184) | **correct** | \`heights.py\` line \`45 22 14 1 13 12 155 376081663 490471119\`. Both values of $y$ and both bit lengths checked by hand. |
| 15 | Follow-up paragraph pointing to W32 | **correct** | See section 3. |

**First invalid implication in W30:** none.

## 3. W32 v2: claims and verdicts

Notation: $B=2^k$, $H=2^{k+h}$, $n=k-7$, $C$ = number of $y\in(B,2B)$, $3\nmid y$, that exceed $H$ within $n$ steps before returning to or below $B$.

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | Link to the last-exit argument: a stopped path's step-$k$ value is $\not\equiv0\pmod3$; an arrival in $P_{k+h}$ at time $t\ge k$ with $t+1\le2k-7$ makes $y$ count in $C$; distinct such arrivals $\le C$ | **correct** | $T(x)=(3x+1)/2\equiv2\pmod 3$ and both branches keep a nonzero residue. The arrival's next value exceeds $H$ at step $t+1-k\le n$ after $y$, and the stopped path stays above $B$ until then. $y$ determines its future, so arrivals inject into counted $y$. (An arrival at $t=k$ is impossible, since $y<2B\le2^{k+h-1}$.) |
| 2 | **43 intervals** (requested): $U_j=B+3j2^n$, width $3\cdot2^n$, last trimmed | **correct** | $2^n=B/128$; $42\cdot3=126<128\le129=43\cdot3$, so 43 is the least number that covers $(B,2B)$. |
| 3 | **Two eligible values per word** (requested) | **correct** | The three representatives $y_0,y_0+2^n,y_0+2^{n+1}$ are distinct mod 3 because $3\nmid2^n$. Exactly one is a multiple of 3. **Test:** the largest number of successes sharing a word in one interval is 2 in every pair checked (\`band_check.c\`, column 7). |
| 4 | **Comparison path and freezing before a return** (requested) | **correct** | For $y\le U_j$ with the same word, $T^i(y)=\varphi_i(y)\le\varphi_i(U_j)$ because the branch maps are increasing affine maps. If the real path succeeds at $t$, it is above $B$ at every earlier step, so the comparison cannot have frozen low before $t$. At $t$ the comparison is above $H$, so it has frozen high at or before $t$. Freezing high early is harmless, because all completions are counted. |
| 5 | Average over all $2^n$ words is at most $U_j+n/4$; terminal values $\ge B/2$; so $p_j\le(U_j+n/4-B/2)/(H-B/2)$ | **correct** | Children average $v+\tfrac14$. A path frozen low was above $B$ one step before, so it ends above $B/2$; still-active paths end above $B$; successes end above $H$. **Test:** the exact average over the tree is checked in integer arithmetic for every interval (\`AVG\` and \`P\` assertions), with no failure. |
| 6 | Summation: $C\le2^{k-h}\frac{86}{128}\frac{1/2+66/128+n/(4B)}{1-2^{-h-1}}\le\frac{44763}{57344}2^{k-h}<\frac45 2^{k-h}$ | **correct** | Re-derived: $\sum_j(U_j-B/2+n/4)=43(B/2+66\cdot2^n+n/4)$; $n\le2^{k-8}$ for $k\ge8$; $1-2^{-h-1}\ge7/8$. Exact fraction: $\frac{86}{128}\cdot\frac{1041}{1024}\cdot\frac87=\frac{44763}{57344}=0.78060$. **This is a theorem**: it uses no randomness or unproved hypothesis. |
| 7 | "This is only a subset of late arrivals … no conclusion about the full arrival count follows" | **correct, and the restriction is large** | Only 1%–31% of surviving starts have $y$ in the first band (19.1% at 29 bits, 1.8% at 27; \`band_share.out\`). The constant 0.78 also exceeds the half share in W28's revised estimate, as W32 says. Also, $C=0$ trivially once $2(3/2)^n\le2^h$, that is $h\ge1+0.585(k-7)$ (for example $h\ge8$ at $k=18$). The content lies at small $h$. |
| 8 | All 77 pairs $8\le k\le18$, $2\le h\le8$ pass; $(18,4)$: 4,530 succeed, tree allows 4,658 | **correct** | Verbatim \`band.py\` passes all assertions and prints 4,530/4,658. My separate C program gives the same seven $k=18$ rows. It extends to $k\le24$, $h\le10$ (153 pairs) for $3x+1$ and $3x-1$ with no failure. The largest ratio $C/2^{k-h}$ is 0.497 and the tree's is 0.511, both at $(24,2)$, against the proved 0.781. |
| 9 | 376,081,663 lies in the band at step 29 but arrives 69 steps later, outside the 22-step window | **correct** | $y$ = 814,171,931 $<2^{30}$; input at step 98. |
| 10 | Iterating "would require controlling which residues survive … resetting them to the full band can charge the same descendants repeatedly" | **correct, and the obstacle is the main open problem** | See section 5. |
| 11 | Variants at $(18,4)$: 4,530 ($3v+1$), 4,529 ($3v-1$), 59,091 ($5v+1$, which exceeds $2^{14}$=16,384); means $v-\tfrac14$ and $\tfrac32v+\tfrac14$ | **correct** | Verbatim \`signed_band.py\` and my \`horizon.c\` agree. The $5v+1$ control fails, as it must: its average grows by a factor $3/2$ per step, so no bound of this form can hold for it. |

**First invalid implication in W32:** none.

## 4. W31 v1 and N72

**W31.** The run block exits 0 in 19 s using 102 MB (Python 3.15.2, Apple clang 21). The 6 unit tests pass, and \`audit_future.py\` prints both success lines. \`decode.py\`, \`full.py\` and \`heights.py\` print the numbers W30 quotes. Two practical notes: \`./buckets > buckets.out\` writes into the working directory, not \`.crafter/\`. \`heights.py\` needs W29's \`routes.out\`; I used the copy from the previous referee's verbatim W29 run. The 35-step word gives $k$ = 52,824,327,294 in \`full.py\`. That is the start's bit length, as W31 says, though W30 does not quote it.

**N72 (revision 862)** states W32's theorem, its scope and the three variant counts correctly. It says "Exact enumeration supports all 77 tested (k,h) pairs", which is accurate, and "Only short continuations from one band are covered", which is the right caveat.

## 5. The mirror gate, the next step, and thresholds

**Does the argument hold verbatim for $3x-1$?**
- *W30 Claim 1, the recovery and the height bound:* yes. Parity coding is sign-independent, and $T(v)\le\tfrac32v$ gives the same size step.
- *W30 Claim 2:* the idea transfers (a full-period affine orbit mod $2^s$), but the explicit family $7\cdot2^{k-3}-1$ uses the $+1$. A mirror family would start from $c\cdot2^{j}+1$. This is a realisability statement, so the sign question does not bite.
- *W32:* yes, word for word. The children average $v-\tfrac14$, the terminal floor $B/2$ is the same, and $(3v-1)/2\equiv1\pmod3$ keeps the mod-3 exclusion. The counts are nearly identical (4,529 against 4,530; up to 24 bits the largest ratios agree to four digits).

**Where the sign enters: nowhere.** That is consistent: neither document claims anything about cycles. A finite-window climb bound is compatible with the cycles of $3x-1$ through 1, 5 and 17, which all lie far below $2^k$ for $k\ge8$. So the mirror is only a consistency control here. The meaningful falsification control is $5x+1$, which W32 already runs and which fails as it should.

**The next step the author proposes** (count inherited residues after a second window without fresh starts). W32 works because the first band is a union of *whole* residue classes mod $2^n$, and $n\le k-7$ is what makes that true. After one window, the survivors with a given first word form an arithmetic progression $z+3^at$ with only $2^{k-n}=128$ terms. Their next-window words are 128 particular residues mod $2^n$, not a whole class, so the equal-weight average over words no longer describes them. Bounding them needs exactly the missing fact the previous report named: how $T^n(y)\bmod2^{n'}$ is distributed over the survivors. Two observations size the task:
1. *Strength.* A version of W32 with no time limit and any constant $c<2$ would imply that no Collatz orbit diverges. A divergent orbit has a last exit $z\le2^k$. Its next value $T(z)\in(B,3B/2]$ is $\equiv2\pmod 3$ and would count in $C_\infty(k,k+1)\le c/2<1$.
2. *Data.* The extension is not contradicted numerically. For $k=10..24$, $h=2..8$, the count with no time limit is at most $0.75\cdot2^{k-h}$ (at $(10,8)$) for $3x+1$ and $0.56\cdot2^{k-h}$ for $3x-1$. Doubling the window already raises the $(24,4)$ ratio from 0.377 to 0.426, close to the unlimited 0.429 (\`horizon_*.out\`). So the hard part is not the first $k-7$ steps but the steps after them, which W32 states.

**Thresholds.** W30 and W32 assert nothing about cycle length or minimum. They do not touch N13's window counts or the Lean bounds F1–F6 (2075, 3781, 28955, 44247 in units of $2^{60}$), and they give no basis for replacing any of them (no "3781 → 2331"). The numbers they do claim stand: 2,048, 106/3/1, 128/41/1, 427, 1,641,297, the 43 intervals, $44763/57344$ (proved), and 4,530, 4,658, 4,529, 59,091 (exact counts). The all-odd result for $k\le39$ is a finite observation.

## 6. Reproduction

All files are under \`experiments/reviews/review-W30-W32-N72/\`.

**\`verbatim/\`**: W31's run block (\`run.sh\`) and its eight source files, W32's \`band.py\` and \`signed_band.py\`, and W26's \`crossings.py\` and \`test_crossings.py\`, all extracted unchanged. \`crossings.py\` is byte-identical to the previous review's copy. \`.crafter/routes.out\` is the W29 route log from the previous review. Outputs are in \`verbatim/.crafter/\`.

\`\`\`
sh run.sh  (exit 0, 18.9 s, 102 MB)
  unittest test_decode test_full   -> Ran 6 tests in 0.190s, OK
  buckets.out   -> level 29 1642808 1642808 17 ; tail 18 261717 21 2837 11 ; tail 29 1641297 2 1639786 1
  audit_future  -> Census checks passed / No all-odd length-k match at levels 2 through 39
  decode.py     -> 14 1115 2097152 125071 106 ... / 20 ... 3 / 24 ... 2 / 29 ... 2048 389 1 /
                   32 ... 512 127 1 / 35 15399748699 128 41 1 [(479707247, 84119225435)]
  full.py       -> 1 10 / 00000000 340 / 11111111 342 / <35-step word> 52824327294
  heights.py    -> 43 73 52 1 14 3 133 ... / 45 22 14 1 13 12 155 376081663 490471119 / ... / 49 1 1 8 8 35 35
python3 band.py  (1.7 s, 16 MB; all assertions pass)
  18 2 32408 33344 / 18 3 13044 13380 / 18 4 4530 4658 / 18 5 1387 1432 / 18 6 220 224 / 18 7 45 46 / 18 8 0 0
python3 signed_band.py
  3 1 4530 / 3 -1 4529 / 5 1 59091
\`\`\`

**\`own/\`** (independent; \`run_own.sh\` lists the commands):

- **\`band_check.c\`** (W32): direct count over eligible $y$; the largest number of successes per word per interval; the comparison tree in exact integer arithmetic (numerators over $2^i$, 128-bit); the exact tree average against $U_j+n/4$; the bound on $p_j$; and the analytic constant. A sign switch runs $3x-1$. Results: \`pairs=77 fails=0\` ($k\le18$, $h\le8$; the $k=18$ rows are identical to \`band.py\`); \`pairs=153 fails=0\` for $3x+1$ and for $3x-1$ ($k\le24$, $h\le10$). Largest ratios to $2^{k-h}$: actual 0.4969 and tree 0.5113, at $(24,2)$. Under 1.3 s each.
- **\`horizon.c\`**: the same count with windows $n$, $2n$, $4n$ and no limit, for $3x\pm1$ ($k=10..24$) and $5x+1$ ($k=18$). For example, at $(24,4)$ the ratios are 0.377 / 0.426 / 0.429 / 0.429. With no limit the largest ratio is 0.750 for $3x+1$ (at $(10,8)$) and 0.563 for $3x-1$. For $5x+1$ at $(18,4)$ the counts are 59,091 / 63,771 / 63,932 / 63,932.
- **\`census.c\`** (W30 census): tests every $x<2^{29}$ for survival with no mod-4 shortcut and simulates future words. Output: 1,642,808 survivors, all values distinct; $s=17$: 131,072 seen; $s=18$: 427 absent, maximum 21; $s=29$: 1,641,297, maximum 2, 1,639,786 singletons; prefix matches 106 / 3 / 2 / 1 / 1 / 1 for $s$ = 14 / 20 / 24 / 29 / 32 / 35. All-odd forward check, $k=2..33$: 0 hits. 122 s wall, 43 s CPU, 41 MB.
- **\`allodd_inv.c\`**: a separate inverse search over all $y=j2^k-1<3^k$, using only W28's interval and replaying each candidate forward. Self-test: every survivor is recovered from its own $y$ for $k=8..22$. All-odd: 0 hits for every $k=2..39$. 14 s.
- **\`claim1.py\`**: Claim 1 brute force over all $x<2^k$, $k\le14$. Output: 221 pairs, 0 failures, largest ratio to the bound 1.0 (only when $m=0$), never attained for $m>0$.
- **\`claim2.py\`**: the family for even $k\le400$, the valuations for $j\le24$, full periods for $s\le18$, and every word through length 10 realised exactly once per period, with all 2,047 paths replayed through step $k+s$. 124 s wall, 44 s CPU, 87 MB.
- **\`band_share.c\`**: share of surviving starts whose step-$k$ value is in the first band, $k=16..29$. It ranges from 0.011 (at 19) to 0.309 (at 18), and is 0.191 at 29.

## 7. Corrections and suggestions for the author

1. **W32 "Check and limitation":** add that $C=0$ trivially when $h\ge1+0.585(k-7)$, and give the share of survivors whose step-$k$ value is in the first band (19% at 29 bits). Then readers can see how much of W28's late set the theorem reaches.
2. **Next step (note #699):** state up front that a version with no time limit and constant below 2 implies there are no divergent orbits (section 5). A second-window count needs the distribution of the surviving progressions $z+3^at$ mod $2^n$. Whole-class averaging cannot supply it. A useful finite experiment is to measure, for the 128-term progressions that survive window 1, how far their next-window word counts are from uniform.
3. **W30 row 12:** add the one-line expectation (about 0.8 expected hits in total, 0.15 above 10 bits), so the absence of all-odd words is not read as structure.
4. **W31:** write \`buckets.out\` into \`.crafter/\` to match the other outputs, and say that \`heights.py\` needs W29's route log.
5. Keep the $5x+1$ control on every later climb bound. It is the test that can fail.

## 8. Plain-language summary

1. W30 shows two things about the odd/even pattern a number follows after it first climbs. For a number of known size, a long pattern pins the number down almost exactly. But if the size may vary, every pattern really happens. Both proofs are right, and every count re-ran exactly.
2. W32 proves a real, unconditional limit: among numbers just above $2^k$, fewer than $0.78\cdot2^{k-h}$ can climb past $2^{k+h}$ within the next $k-7$ steps without falling back first. The counting trick (43 blocks, two usable numbers per pattern, a "shadow" path that always runs ahead of the real one) is sound. My own program checked it up to 24 bits for both $3x+1$ and $3x-1$.
3. The limit is narrow. It covers only numbers in the lowest band, about one in five of the relevant climbers at 29 bits, and only for a short time. Extending it to all later times would already prove that no Collatz sequence runs off to infinity, so the next step is the hard part, not a routine one.
4. Everything works the same for the "twin" rule $3x-1$, which has extra loops. So none of it can rule out Collatz loops, and it does not change any of the project's verified loop thresholds (no 3781 → 2331).
