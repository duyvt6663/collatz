# Referee report: overlapping height checks and paired even steps (W39, W40, W41; N77, N78)

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** W39 v3, W40 v3, W41 v1, and map items N77 and N78 (both revision 870), with the author's request in note #716 on N78 (as quoted to me; I did not open the inbox). I also read the items they depend on: W36 v3 (stopping rule, first sustained crossings, the backward search), W34 v2 (the forward prefix test and $S_k$), N76/W37 (the band bound that W40 compares against), N77, and the earlier reports `review-W30-W32-N72.md` and `review-W36-W38-N75.md` (including its `own/high29.out` and `verbatim/compare.out`). I wrote no map items, documents or notes, and I committed nothing.
**Evidence:** W41's run block and all five of its source files, extracted verbatim and run unchanged, plus independent Python and C programs of my own (section 6). All light compute: the longest run was 33 s and the largest used 0.43 GB.

## 0. Verdict in one paragraph

**Every step the author asked about is correct, and every number reproduces exactly.** W39's counterexample is right. Checks that only compare *remainders* of the recorded numbers across overlapping blocks of height levels can accept a climb that no single Collatz path makes. Its theorem pins down exactly how many binary digits such a check may drop: at least 2, 5, 8, 10 and 13 for one to five transitions. My brute force over 1,188 cases agrees. The growing binary-and-ternary construction works at all 29,083 checkpoints I re-ran with my own code, and its inequalities hold for every $n$ from 48 to 200,000. W40's restricted count is **proved**, with no randomness assumption: band $j$ holds at most $S_k\,|R_{q,r}|\le S_k\,2^q\binom{q+r}{r}$ possible record inputs whose **last $q$ odd groups** contain at most $r$ pairs of even steps. The six residue counts (16,384 / 196,638 / 963,262 at $q=14$; 32,768 / 426,016 / 2,314,454 at $q=15$) are right. I rebuilt them from real integers, one for each of up to 4.46 million even-run patterns, without the author's recursion. **On the requested point (which pair counts are last-$q$ counts):** the only last-$q$ quantities in W40 are $N_{k,j}(r)$, $R_{q,r}$ and the band-22/23 numbers. The witness-path counts ("zero", "two pairs each", "five pairs each") and the backward searches with budgets 0–4 all count pairs over the **whole history**. In the last $q_j$ groups the 19 inputs need **0, 1 and 0** pairs (not 0, 2 and 5). So all 19 lie in the $r=1$ family, and 13 lie in the $r=0$ family. W40 should say this. **No step is wrong. The most serious problem is reach.** The bound helps only while the pairs in the last $q$ groups stay below about 0.13 per group. Already at band 22, four pairs in 14 groups leave 96% of every residue allowed, and six pairs leave all of them. A path that runs off to infinity can carry up to about 0.29 pairs per group. The author states both gaps. Also, the percentages are measured against a ceiling that ignores the free fact "not a multiple of 3". Against the same method with no pair restriction (3,188,646 $S_k$ at band 22), two pairs leave 30%, not 23%. **Sign test:** everything holds word for word for $3x-1$, with $u-1$ in place of $u+1$. My mirror runs give identical residue counts and pass the construction. Only the sufficiency half of W39's exact digit threshold uses the $+1$ (the extremal input $2^n-1$). The sign never enters anything about cycles, and none of the three documents claims anything about cycles. **Thresholds:** nothing here touches N13 or the Lean bounds 2075, 3781, 28955 and 44247 (no "3781 → 2331"). The claimed numbers are exact counts or a proved counting bound. None is a verification threshold.

## 1. Inputs, prior art, conditional steps

| Ingredient | Where used | Status |
|---|---|---|
| W36 stopping rule and first sustained crossings; "an exact integer determines the later first crossing" | W39 throughout; W40 witness paths | Proved in W36 and confirmed in `review-W36-W38-N75.md` (rows 2, 9, 10). |
| $T(u)+1=\tfrac32(u+1)$ for odd $u$, so $a(u)=v_2(u+1)$ counts the coming odd steps | W39 transfer lemma | Classical (an $x\equiv-1\pmod{2^a}$ start makes $a$ odd steps). Correct. |
| Recorded inputs satisfy $\tfrac23z<u<z$, $u$ odd | W39, W40 | $u\le z$ (W36 row 6). $u$ is odd because $T(u)>z\ge u$. $3u>2z$ because $T(u)>z$ and $3\nmid 2z$. |
| Backward step $x=(2^{e+1}y-1)/3$, parity of $e$ forced by $y\bmod3$ | W40 | Classical (inverse Collatz tree; for example Wirsching 1998 and Applegate–Lagarias' tree-search bounds). W40 claims no priority. |
| W34 forward prefix test, $S_k$ | W40 bound | Re-derived. The odd factors $1+\frac1{3x}$ over a window above $B$ multiply to at most $e^{k/(3B)}$, and $e^{-k/(3B)}\ge1-\frac{k}{3B}$. |
| Chinese remainder theorem joining residues mod $2^k$ and $3^q$ | W40 bound | Standard. It is a union bound, and no independence enters. |
| Prior-art search | — | Not run. No document claims novelty, and every tool is standard. |

## 2. W39 v3: claims and verdicts

Notation: $B=2^k$; $u_i$ is the recorded input at threshold $2^{n+i}$ (the value just before the first $k$ consecutive values above it); $a(u)=v_2(u+1)$.

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | 4-bit example: only 15 clears $2^4$; it records 23 at 32 and nothing at 64; the fresh piece at 31 records 31 at 32 and 47 at 64; 23 ≡ 31 (mod 8) | **correct** | Recomputed with my own simulator: recorded sets {15}, {23}, ∅ at $2^4,2^5,2^6$; 31 → (31, 47). |
| 2 | With exact integers the later first crossing is determined, and no earlier higher crossing is missed | **correct** | This is W36's monotonicity (a window above the higher threshold also qualifies for the lower one). |
| 3 | $\tfrac23z<u<z$; keeping the low $n-1$ bits is exact | **correct** | The interval has length $z/3<2^{n-1}$ and lies in $[2^{n-1},2^n)$, so $u\bmod2^{n-1}$ fixes $u$. |
| 4 | $n-2$ bits already fail: $v=2^n-1$ records $3\cdot2^{n-1}-1$ at $2^{n+1}$ (for $k=n$ via $(3^k-1)/2>2^{k+1}$); both are $-1$ at their precision; it differs from the fresh $2^{n+1}-1$ by $2^{n-1}$ | **correct** | $T^i(v)=3^i2^{n-i}-1$ for $i\le n$. Checked for 96 pairs $(k,n)$, $k=4..11$: the record, the fresh start's own record and both congruences hold. |
| 5 | **Transfer lemma:** if $a(u)\ge k+2$, the next record is 1 or 2 steps later and $a$ drops by exactly that many | **correct** | $T(u)<\tfrac32z<2z$, $T^3(u)+1>\tfrac94z$, and the window $T^3..T^{k+2}$ is still in the odd run, so it is increasing. Exhaustive check over every recorded $u$ with $a(u)\ge\min(k+2,{\rm power}(k))$, $k=4..12$: 463 cases, 0 failures. *Remark:* W41's test uses the weaker cutoff power$(k)$ (least $a$ with $3^a\ge2^{k+4}$), which also suffices: after the odd run, $(u+1)\,3^a/2^{k+2}\ge4(u+1)>2z$. W39 could state this stronger form. |
| 6 | **Sharp criterion** (requested): with every label $-1$ mod $2^{n+i-C}$ and $n\ge k+C+2$, a genuine $h$-transition block exists iff $C\ge h+\lfloor h/\log_2(3/2)\rfloor$; minima 2, 5, 8, 10, 13 | **correct** | *Necessity:* $a(u_0)\ge n-C\ge k+2$, so every transfer stays in one odd run. Then $n\ge a(u_0)=a(u_h)+t\ge n+h-C+t$, and $T(u_h)>2^{n+h}$ forces $(3/2)^{t+1}>2^h$. *Sufficiency:* from $2^n-1$, the record at level $i$ is at time $\lfloor i/\log_2\tfrac32\rfloor$ (strictness from $3^{t+1}-2^{i+t+1}\ge1>2^{t+1-n}$). **Decisive test:** exhaustive search over all $u\equiv-1$ (mod $2^{n-C}$) in $(\tfrac23z,z)$ for $k=4..9$, $C=1..11$, $n=k+C+2..k+C+4$, $h=1..6$: 1,188 cases, 0 disagreements. The hypothesis $n\ge k+C+2$ matters: below it, 9 cases disagree (for example $k=4,C=4,n=6,h=2$ exists although $C<5$). |
| 7 | Growing labels $M_n=2^{\lfloor2n/3\rfloor}3^{\lfloor n/32\rfloor}$, blocks $n..n+\lfloor n/16\rfloor$, $k\ge48$: every block test passes, and no genuine orbit has the whole sequence | **correct** | *Impossibility:* on a genuine orbit $a(u_n)\ge\lfloor2n/3\rfloor\to\infty$. Once this is $\ge k+2$, row 5 makes $a(u_n)$ strictly decrease, a contradiction. *Construction:* $Q\le2^{17n/256}\le2^{E-2}$ (true for every $n\ge48$; tight near $n=8m+7$, and it needs $m\ge6$); $\tfrac34 2^n<v+1\le2^n$; first value above $2^{n+i}$ by step $2i+1$; $v_2(u_i+1)\ge n-E-2h\ge3n/4\ge\lfloor2(n+h)/3\rfloor$; $u_i\equiv2\pmod3$; persistence slack $\ge n/8$ bits. **Tests:** own witness code, $k\in\{48,50,64,96,128\}$, 1,697 blocks, 29,083 checkpoints, 0 failures (labels, mod 3, times $\le2i$, odd-run transfers). The five inequalities hold exactly for every $48\le n\le200{,}000$. |
| 8 | 1,716 blocks for $k=48,64,96,128$ through exponent 512 | **correct** | 465 + 449 + 417 + 385 = 1,716 (verbatim `join.py`). |
| 9 | Scope: defeats only the stated local tests; says nothing about escaping orbits or algorithms that carry more information | **correct** | The precision $\lfloor2n/3\rfloor+0.05n$ bits is below the exact $n-1$, and row 6 shows the precise trade-off. |

**First invalid implication in W39:** none.

## 3. W40 v3: claims and verdicts

Notation: a **group** is one odd step plus the $e$ even steps after it; $e=\epsilon(y)+2d$; $d$ = number of **pairs**. $L=2^{k+j}$; $q$ = least integer with $3^q\ge2^j$.

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | 479,707,247 reaches its $2^{52}$ input in 72 steps: 60 odd, 12 even, no two evens adjacent, so the source is unique given the endpoint and $k$ | **correct** | Own replay: 72 / 60 / 12, no adjacent evens. No adjacency means every $e\le1$, so $d=0$ in every group and there is one backward chain. |
| 2 | $3x+1=2^{e+1}y$; $3\mid y$ has no group; $e$ even for $y\equiv2$, odd for $y\equiv1$; 23 ← 15 and 23 ← 61 → 92 → 46 | **correct** | $2^{e+1}y\equiv1\pmod3$. $3\cdot61+1=184=8\cdot23$. |
| 3 | At most $\binom{q+r}{r}$ histories of exactly $q$ groups with at most $r$ pairs per endpoint; with $d=0$ throughout there is one chain of any length | **correct** | Stars and bars (with one slack variable). Reverse doublings only increase, so the first value $\le B$ on the way back is an odd group input. |
| 4 | **Witness counts** (requested): 9 inputs from 479,707,247 with 0 pairs; 6 from 394,393,759 with 2 each; 4 from 502,840,991 with 5 each (19 in bands ≥ 19) | **correct, but these are whole-history counts** | My own record census of the three paths gives the same 19 inputs with the same credits as `review-W36-W38-N75/own/high29.out`, split 9 / 6 / 4. *(That report's row 15 tallied them as 7 / 7 / 5; that is a slip in the earlier report, not in W40.)* **In the last $q_j$ groups**, which is what $N_{k,j}(r)$ restricts, the pair counts are **0 for all nine, 1 for all six, and 0 for all four** (bands 19–23, $q_j=12..15$; `w40_paths.out`). So all 19 lie in $N_{29,j}(1)$, and 13 lie in $N_{29,j}(0)$. W40 should print this column. |
| 5 | At 331,907,378,359,535 ($z=u$) budgets 0 and 1 fail and 2 recovers 394,393,759; at the top crossing budgets 1–4 find only 479,707,247; at 289,865,525,019,263 the last 14 groups have no pairs | **correct** | The budgets in W41's `recover` (and in W40's sentences) are **total pairs over the whole history**, not last-$q$ pairs. My own step-by-step backward search, which matches forward truth on 16,432 small cases for both signs, gives the same results. It extends them: the top crossing still has only 479,707,247 at total budgets 5–8 (542,385 nodes at 8), and 289,865,525,019,263 needs 5 (budgets 0–4 find nothing). *Cosmetic:* that input is in band 19, where $q=12$. Its last 12 (and 14) groups have no pairs. |
| 6 | The search terminates (repeat cut, earlier-stretch ban bounds heights) | **correct** | Same argument as W36 row 9. |
| 7 | Every counted path has at least $q$ groups | **correct** | $u+1\le(3/2)^a(x+1)$ with $x+1\le B$, so $(3/2)^a>2^j$. Then $a>1.7j\ge q$. W40's "$3^{q-1}<2^j$" is a looser but valid form. Asserted on every contributor in my census. |
| 8 | W34 test: the next $k$ states exceed $u$, so the $k$-word passes $3^{a_s}/2^s>1-k/(3B)$ | **correct** | See section 1. *Wording:* "Equivalently one may use … all $2^k$ words" should be "Alternatively (a weaker bound)". |
| 9 | **Restricted bound** (requested): $N_{k,j}(r)\le S_k|R_{q,r}|\le S_k2^q\binom{q+r}{r}$; one length list gives one residue mod $3^q$; CRT with $2^k3^q\ge L$ | **correct (proved)** | $q$ composed groups give $u=(3^qx+c)/2^{E}$, so $u\equiv c\,2^{-E}\pmod{3^q}$ whatever $x$ is. $2^q\binom{q+r}{r}$ length lists. A modulus $2^k3^q\ge L$ leaves at most one representative in a half-open band of length $L$. **Test:** on every record input in bands $j\ge1$ for $k=8..18$, both signs (8,287 membership checks at $k=18$), the residue mod $3^q$ lies in my own $R_{q,r}$, the $k$-word passes W34, and the counts respect the bound. |
| 10 | $N_{k,j}(r)=O_{k,r}(j^r2^{(\log_32)j})$, exponent 0.631, against W37's 0.950 | **correct** | $2^q\le2\cdot2^{j\log_32}$ and $\binom{q+r}{r}=O(q^r)$. |
| 11 | $|R_{q,0}|=2^q$ (branches disjoint mod 3, each injective) | **correct** | $e=0$ gives $u\equiv2$, $e=1$ gives $u\equiv1\pmod3$. Confirmed for $q=12,14,15$, both signs. |
| 12 | **Residue counts** (requested): $q=14$: 16,384 / 196,638 / 963,262; $q=15$: 32,768 / 426,016 / 2,314,454; ratios 1/256, 4.69%, 22.97% of $2^{22}S_k$ | **correct** | **Decisive test** (`residues_int.c`): for every allowed list of even-run lengths (1,966,080 lists at $q=14,r=2$; 4,456,448 at $q=15,r=2$), I lift a real integer with that parity word, run $T$ forward, check every parity, and record $u\bmod3^q$. A second lift gives the same residue. Same six counts, and the same for $q=12$ (4,096 / 40,986 / 159,232), 0 bad words. No residue is a multiple of 3. |
| 13 | "These are ratios of upper bounds for different classes" | **correct, but the baseline is generous** | Record inputs above $B$ are never multiples of 3, and the same CRT method with *no* pair restriction gives $S_k\cdot2\cdot3^{q-1}=3{,}188{,}646\,S_k$ at band 22 (76% of $2^{22}S_k$). Against that, $r=0,1,2$ leave 0.51%, 6.2% and 30.2%. $|R_{14,r}|$ for $r=3,4,5,6$ is 71.4%, 96.4%, 99.98% and 100% of it (`residues_dp.out`). So the restriction says nothing beyond about 4–5 pairs in 14 groups. |
| 14 | The two gaps: the bound grows with $j$, and an escape need not belong to the family | **correct, and quantifiable** | The closed form beats the trivial ceiling only while $2^q\binom{q+r}{r}<2^j$, that is, $r/q<\rho^*\approx0.131$ as $j\to\infty$. A divergent orbit needs on average fewer than $\log_23-1=0.585$ evens per group, so up to about 0.29 pairs per group is compatible with escape. *Data, for calibration only:* in my $k\le18$ census, 93–98% of record inputs in bands $j\ge1$ have no pair in their last $q_j$ groups, and at most one input per $k$ needs 3. These are mostly low bands with $q\le3$, so this says nothing about large $j$. |
| 15 | Next test (compare the pair count forced by the residue with the pair count allowed by the height) | **proposal, not a claim** | W39 correctly warns that per-depth witnesses can break such comparisons. The comparison has to follow one integer, as W36 does. |

**First invalid implication in W40:** none.

## 4. W41 v1, N77 and N78

**W41.** The run block, executed unchanged (Python 3.15.2), exits 0 in 15 s with a 0.43 GB peak. The 7 tests pass in 1.2 s. Every printed number matches W39 and W40: the costs 2, 5, 8, 10, 13; the 465 / 449 / 417 / 385 blocks; the six residue counts, printed twice; the budget lines; the 9 / 6 / 4 positive-gain lists. Audit notes:
1. `audit_pairs.py` is independent of the *merging* in `residues`, but it uses the same map $(3y+1)2^{-e-1}$ mod $3^q$. My integer-lifting check (row 12 above) removes that shared assumption.
2. `audit_pairs.py` scans hand-picked step windows (12 steps from steps 114, 77 and 63) for positive *gain*, not record status. W41 says that completeness and record status come from W38. That is accurate, and my census confirms both.
3. `join.py` prints "29-bit orders … cutoff 21" without explanation. `test_valuation` uses that weaker cutoff (power$(k)$), not W39's $k+2$. It is valid (row 5 of section 2), but W39 or W41 should say so. On the real climb the trailing-ones count reaches 21 only at level 41, and then falls by 1 or 2 per level (21, 19, 17, 16, 14, 12, 11, 9, 7, 6), exactly as the lemma says.
4. The "Top crossing" block of `pair_decode.py` relies on `u` and `z` left over from the previous loop. It works, but it is fragile.
5. `test_all_ones_fragment_is_sharp_by_enumeration` tests only the boundary $n=k+c+2$. My check covers $n$ up to $k+C+4$.

**N77 (revision 870)** states W39 accurately ("excludes the specified local test as a sufficient condition"). **N78 (revision 870)** states W40 accurately, including "There is no bound here on r for general climbs". Suggested additions: "the witness pair counts in W40 are whole-history counts; in the last $q$ groups all 19 inputs need at most one pair", and "the restriction stops helping at about 4 pairs per 14 groups".

## 5. The mirror gate and thresholds

**Does the argument hold verbatim for $3x-1$?**
- *W39:* yes, with $a(u)=v_2(u-1)$ and labels $+1$, because $T(u)-1=\tfrac32(u-1)$. My mirror run passes the transfer lemma (404 cases) and the whole $M_n$ construction ($v-1=2^{n-E}Q\lfloor2^E/Q\rfloor$; 1,697 blocks, 29,083 checkpoints, 0 failures). The necessity half of the sharp criterion holds in all 1,188 mirror cases. The sufficiency half fails in 180 of them. This is the one place a sign enters: the extremal input $2^n-1$ is $-1$ mod everything, and the mirror's largest admissible input below $2^n$ is $2^n-2^{n-C}+1$, which is smaller. It concerns realisability for one label pattern, not cycles.
- *W40:* yes. $3x-1=2^{e+1}y$ forces the parity of $e$ with the roles of $y\equiv1,2$ swapped. Since $x\mapsto-x$ turns one family of maps into the other, $R^{-}_{q,r}=-R_{q,r}$, and my integer lifting gives the identical six counts. The bound, the census and the backward search all pass for $3x-1$.

**Where the sign enters:** only in the sufficiency half of W39's digit threshold. Nowhere in W40. That is harmless, because none of W39–W41 says anything about cycles. All three are about escape and say that no unconditional bound on escape is claimed. As in the earlier reports, the meaningful control for an escape argument is $5x+1$: W40's residue count works for it unchanged, so any Collatz-specific content would have to come from the height side.

**Thresholds.** W39–W41 assert no bound on cycle length or cycle minimum. They do not touch N13's window counts or the Lean bounds F1–F6 (2075, 3781, 28955, 44247 in units of $2^{60}$), and they give no basis for replacing any of them (no "3781 → 2331"). The claimed numbers all stand: 2, 5, 8, 10, 13 (proved minima, for $n\ge k+C+2$); 1,716 blocks; 72 / 60 / 12; 9 / 6 / 4; the six residue counts; 1/256, 4.69%, 22.97%; exponent 0.631. The band bound $S_k2^q\binom{q+r}{r}$ is **proved** but is not a threshold.

## 6. Reproduction

All files are under `experiments/reviews/review-W39-W41-N78/`.

**`verbatim/`**: W41's run block (`run.sh`) and its five source files, extracted unchanged. Output is in `run.out`.

```
sh run.sh  (exit 0, 14.7 s wall, 0.43 GB)
  unittest test_join test_pairs -> Ran 7 tests in 1.235s, OK
  join.py   -> width and minimum discarded bits [(1,2),(2,5),(3,8),(4,10),(5,13),(6,16),(7,18),(8,21),(9,24),(10,27)]
               Four-bit chain [15, 23] alternate [31, 47]
               k, blocks, checkpoints 48 465 8385 / 64 449 8321 / 96 417 8145 / 128 385 7905
               29-bit orders [4,3,7,6,8,6,5,3,3,7,5,3,21,19,17,16,14,12,11,9,7,6,4,4] cutoff 21
  pair_decode.py -> 502840991: odd 84, pairs 5, first 14 = 0, budgets 0-2 [] ;
                    394393759: odd 61, pairs 2, budgets 0,1 [] 2 [394393759] ;
                    479707247: odd 60, pairs 0, budget 0..4 [479707247]
                    q 12 [4096, 40986, 159232] / q 14 [16384, 196638, 963262] / q 15 [32768, 426016, 2314454]
  audit_pairs.py -> audited (same six + q 12); 4 / 6 / 9 positive-gain inputs with pair totals 5 / 2 / 0
```

**`own/`** (independent; `run_own.sh` lists the commands; nothing is imported from W41):

- **`w39_check.py`** (`w39_check.out`, `w39_check_minus.out`): the 4-bit example; the transfer lemma (463 cases for $+1$, 404 for $-1$, 0 failures); the $2^n-1$ example (96 pairs); the sharp criterion by exhaustive search (1,188 cases, 0 failures for $3x+1$; for $3x-1$, 0 against necessity and 180 against sufficiency); the $M_n$ construction with my own witness and crossing code (1,697 blocks, 29,083 checkpoints, 0 failures, both signs); the inequalities for $48\le n\le200{,}000$ (0 failures). 10 s ($+1$), 32 s ($-1$), 16 MB.
- **`w40_paths.py`** (`w40_paths.out`): the 72-step path (60 odd, 12 even, no adjacent evens); the record census of the three source paths. It gives the 19 inputs, their credits (identical to the earlier report), and for each the band $j$, $q_j$, total pairs and pairs in the last $q_j$ groups: 479,707,247 → 0/0 (9 inputs), 394,393,759 → 2/1 (6), 502,840,991 → 5/0 (4).
- **`w40_backward.py`**, **`w40_backward_validate.py`**: my own step-by-step backward search with a total pair budget. It matches forward truth on 8,272 ($+1$) and 8,160 ($-1$) cases, $k=5..11$, budgets 0–3. Top crossing: only 479,707,247 at every budget 0–8. 331,907,378,359,535: [], [], [394,393,759] at budgets 0, 1, 2. 289,865,525,019,263: nothing at budgets 0–4, [502,840,991] at 5.
- **`residues_int.c`** (`residues_int.out`): residue counts from real integers (bit-by-bit lifting, forward replay, two lifts). $q=12,14,15$, $r=0,1,2$, both signs: the same nine counts as W41, 0 bad words, no residue divisible by 3. Under 30 s in total.
- **`residues_dp.c`** (`residues_dp.out`): $|R_{q,r}|$ up to $r=8$ (the W40 recursion, so not independent; it agrees with `residues_int` for $r\le2$). It saturates at $2\cdot3^{q-1}$ by $r=5$ ($q=12$) and $r=6$ ($q=14,15$).
- **`w40_census.py`** (`w40_census.out`): all starts for $k=8..18$, both signs. Every record input in bands $j\ge1$ has at least $q_j$ groups, passes W34, and lies in $R_{q,r}$ at its last-$q$ pair count. The bound holds. Distribution of the minimum last-$q$ pair count at $k=18$: $3x+1$ {0: 1,983, 1: 115, 2: 5}; $3x-1$ {0: 1,971, 1: 129, 2: 5, 3: 1}.

## 7. Corrections and suggestions for the author

1. **W40 "What the real paths needed":** add the last-$q_j$ pair count next to each total: 0 / 1 / 0 for the three sources. Say explicitly that "two pairs", "five pairs" and the budgets of `recover` count pairs over the whole history. Then all 19 inputs sit in $N_{29,j}(1)$. Use $q=12$, not 14, for 289,865,525,019,263 (band 19).
2. **W40 percentages:** add the baseline with every residue allowed ($2\cdot3^{q-1}S_k$ = 3,188,646 $S_k$ at band 22). Against it, the shares are 0.5% / 6.2% / 30.2% for $r$ = 0 / 1 / 2. Also say that $|R_{14,r}|$ reaches 96% at $r=4$ and 100% at $r=6$.
3. **W40 scope:** state the break-even density ($r/q\approx0.131$ for the closed form) against the up to about 0.29 pairs per group that escape allows. This makes the second gap concrete.
4. **W40 wording:** "Equivalently one may use the looser count of all $2^k$ words" should read "Alternatively (a weaker bound)".
5. **W39/W41:** state that the transfer lemma also holds once $3^{a}\ge2^{k+2}$ (W41 tests the cutoff power$(k)$), and explain the "29-bit orders … cutoff" line.
6. **W41:** do not rely on loop variables leaking into the "Top crossing" block of `pair_decode.py`.
7. **Earlier report:** `review-W36-W38-N75.md` row 15 gives the per-source split of the 19 full credits as 5 / 7 / 7. It is 4 / 6 / 9, as W40 says.

## 8. Plain-language summary

1. W39 shows that checking only the last few binary (and base-3) digits of the "launch points" of a climb, in overlapping pieces, can be fooled. Each piece can be made to look right by a different number, while no single real Collatz path fits them all. The proof is right, and my own code re-checked tens of thousands of cases.
2. W39 also works out exactly how many digits may be dropped before such a check is fooled (2, 5, 8, 10, 13 for one to five steps up). That is right too.
3. W40 shows that if the last stretch of a path before a high launch point has very few "double even" steps, then far fewer numbers can be such launch points. The proof is a sound counting argument, and all six counts re-ran exactly, from real integers.
4. Two caveats. The pair counts quoted for the three real example paths are for the whole path. Over the last stretch, which is what the bound uses, they are 0, 1 and 0. And the restriction stops helping once there are about four such pairs in fourteen steps, which a path running off to infinity could easily have. The author says no unconditional result is claimed, and that is accurate.
5. Everything works the same for the "twin" rule $3x-1$, which has extra loops. So none of this can rule out Collatz loops, and none of the project's loop thresholds changes (no 3781 → 2331).
