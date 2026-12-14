# Referee report: first sustained crossings and the backward search (W36, W37, W38; N75)

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** W36 v3, W37 v2, W38 v1 and map item N75 (revision 867), with the author's request in note #710 on N75 (as quoted to me; I did not open the inbox). I also read the items they depend on: N74 and W34 v2 (the window minima $m_i$, the gain $g_k$, the sum $V_k$ and the prefix count $S_k$), W35 v1 (\`gate.py\`, which W38 imports), W33 v3 (the three-piece argument that W37 cites), W28 (the last-exit lemma and $R(k,h)$, through the earlier report), W26 v1 (\`crossings.py\`), and the earlier reports \`review-W28-W29-N70.md\` and \`review-W30-W32-N72.md\`. I wrote no map items, documents or notes, and I committed nothing.
**Evidence:** every W38 source block, W35's \`gate.py\` and W26's \`crossings.py\`, extracted verbatim and run unchanged with W38's run block, plus independent C and Python programs of my own (section 6). All light compute: the longest run was 122 s wall (37 s CPU) and the largest used 0.55 GB.

## 0. Verdict in one paragraph

**Every step the author asked about is correct, and every number reproduces exactly.** In W36: the first-crossing count $D_k(z)$ never increases as the threshold $z$ rises; the backward search is finite (its tree closes) and exact (it finds a source exactly when one exists); and the "one-charge" identity $W_k=B\,D_k(B)+\sum_{z\ge B}D_k(z)$ holds, so $W_k\le B^2/2$ would give W28's bound $R(k,h)\le2^{k-h}$. In W37: the backward-suffix inequalities and the joined parity count are right, so the band bound on $N_{k,j}$ is **proved**, and its growth rate $O_k(2^{0.95j}/j^{3/2})$ follows from W33's argument. At 29 bits the totals (22,039,440,631,651,484 → 20,915,408,076,385,348, a 5.10% cut, 0.072565 $B^2$), the counts (3,772,453 → 3,740,522 contributors; $D_{29}$ = 1,642,808 / 4,794 / 1 / 0 at $2^{29},2^{37},2^{52},2^{53}$) and the split of the 22 high contributors (19 full, 3 zero, the four highest from 479,707,247, the three zeros at steps 147, 148 and 151 of that path) all came out the same in my own program, which uses none of the author's shortcuts. **No step is wrong. The most serious problem is reach, not correctness.** The backward search settles one candidate at a time, and the number of candidates per band that W37 allows still grows like $2^{0.95j}$. Each one could be worth about $2^{k+j}$, so these counts can never show that $W_k$ is finite. Showing that $W_k$ is finite for every large $k$ is the same as showing that no Collatz orbit runs off to infinity. The 9,216-draw sample is a speed test and says nothing about how many real contributors there are (the expected number of hits is about $10^{-9}$). **Sign test:** everything holds word for word for $3x-1$, and my mirror census passes every check. The sign enters nowhere, which is harmless because none of these documents claims anything about cycles. **Thresholds:** nothing here touches N13 or the Lean bounds 2075, 3781, 28955 and 44247 (no "3781 → 2331"). The new numbers are exact finite counts and one proved counting bound. They are not verification thresholds.

## 1. Inputs, prior art, conditional steps

| Ingredient | Where used | Status |
|---|---|---|
| Last-exit lemma and $R(k,h)$ (W28) | W36 $R\le D_k(2^{k+h-1})$ | Proved; confirmed in \`review-W28-W29-N70.md\`. |
| $(m_{i+1}-m_i)_+=g_k(v_i)$; a positive gain needs $u\equiv3\pmod4$ (W34) | W36 identity, \`recordsum.cpp\` | Elementary. Re-derived: when the new minimum exceeds $u$, the old minimum was $u$. A value $\equiv1\pmod4$ drops below itself in two steps. |
| $T(v)+1\le\frac32(v+1)$ and the additive error $\le(3/2)^s-1$ | W36 size test, W37 suffix inequality | Elementary (also row 8 of the W28 report). They hold for $3x-1$ with room to spare. |
| Parity words of length $n$ correspond to residues mod $2^n$ | W37 joining step | Classical (Terras 1976, Everett 1977). |
| $S_k$ = \`cap(k)\` bounds the residues mod $B$ of $u>B$ with $g_k(u)>0$ (W34) | W37 future side | Re-derived: every odd factor is at most $3+1/B$, and $(1+\frac1{3B})^{-a}\ge1-\frac{k}{3B}$. I checked \`cap\` against brute force over all words for $k\le16$. |
| Ballot-type survival bound, three-piece split (W33 §2) | W37 asymptotics | Standard; the change of weights is on a finite set of words, and no randomness is assumed. |
| Backward (inverse) tree search | W36 | Classical as a tool (inverse Collatz trees; for example Applegate and Lagarias's tree-search density bounds). What is new here is the stopping rule, which is a simple, correct observation. W36 claims no priority, so I ran no web search. |

## 2. W36 v3: claims and verdicts

Notation: $B=2^k$. A **kept start** is a $k$-bit $x$ whose stopped path has a complete first window, with $m_1>B$. The **recorded input** for threshold $z$ is $v_{i-1}$, where $i$ is the first window with $m_i>z$.

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | The four band-22/23 contributors come from 479,707,247 at steps 68, 69, 72 and 73. The witness search expands 71, 72, 75 and 76 nodes. No second source on routes of at most 120 steps | **correct** | Reproduced verbatim (\`record.out\`, \`ancestry.out\`) and checked by forward replay (\`high29.out\`). As W36 says, the 120-step search is not a uniqueness proof. |
| 2 | **$D_k(z)$ never increases with $z$** (requested) | **correct** | If $z<z'$, the first window above $z'$ is at or after the first window above $z$. When the recorded input is $u>B$, everything after it is a function of $u$ alone (including where the path stops), so $u\mapsto u'$ is a map, and some $u$ drop out. A recorded start ($i=1$) is its own path. **Test:** $D_k(z)$ computed from the definition at *every* integer $z\ge B$ for $k\le12$ ($3x\pm1$), and at powers of two for $k\le29$ (both signs). Never increasing. |
| 3 | $R(k,h)\le D_k(2^{k+h-1})$, $h\ge1$ | **correct** | A retained level-$(k+h)$ arrival $y$ at time $t$ has $T^{1..k+h}(y)>2^{k+h-1}\ge B$, so window $t+1$ is complete and qualifies. The first qualifying window $i\le t+1$ has recorded input at time $\le t$. From it the first arrival is determined, and it is $y$. **Test:** $R(k,h)$ recomputed from W28's label definition on stopped paths, with $R\le D$ at every $(k,h)$, $k\le29$, for both $3x+1$ and $3x-1$. Example: $R(29,1..20)$ = 1,329,138 … 1 against $D$ = 1,642,808 … 4. |
| 4 | $D_{29}(2^{29})$=1,642,808, $D_{29}(2^{37})$=4,794, $D_{29}(2^{52})$=1 (the step-72 value), $D_{29}(2^{53})$=0 | **correct** | Reproduced by both programs. 1,642,808 is also W30's survivor count, as it must be: at $z=B$ only starts are recorded. |
| 5 | Vanishing for every large $k$ ⇔ no escape | **correct** | Same argument as W28 row 5. A divergent orbit has a last exit $x_k$ from $[1,B]$, and $T(x_k)>B$ forces $x_k>(2B-1)/3$, so $x_k$ is a $k$-bit start. Its window minima grow without bound, so $D_k(z)\ge1$ for every $z$. |
| 6 | Candidate window: $u\le z<u+g_k(u)$ | **correct** | If $u>z$, window $i-1$ (which is $u$ followed by the first $k-1$ values of window $i$) would already qualify. And $z<m_i=u+g_k(u)$. |
| 7 | Reverse moves; stop at the first value $\le B$; success iff $B/2<v<B$; drop multiples of 3 above $B$ | **correct** | Every value strictly between the start and $u$ is $>B$, so the first value $\le B$ found going backward is the start. A multiple of 3 above $B$ has only doublings as predecessors, so it never reaches $\le B$. |
| 8 | **Rejection rule and size test** $w+1\le(z+1)(3/2)^{k-c}$ (requested, "reverse tree finiteness") | **correct** | A $k$-run above $z\ge B$ before $u$ consists of positive-time values, so it is an earlier complete qualifying window. If $c$ values from $w$ exceed $z$, the nearest earlier value $\le z$ is $d\le k-c$ steps back (the run is shorter than $k$, and the start is $<B\le z$). The code's integer form \`(w+1)<<(k-c) > (z+1)*3**(k-c)\` is the same test. |
| 9 | **Termination** (requested) | **correct** | Every node is $\le z$ or bounded by the size test, so all nodes lie in a finite set. A repeated value on a branch puts $u$ on a cycle. Then $T^{1..k}(u)>z\ge u$ forces the period to exceed $k$, and the earlier copy's $k$ successors form a rejected $k$-run *before* the repeat is reached. So branches have no repeats, and the tree is finite (finite branching, finite depth). *Remark:* the size test only prunes faster. Without it, a node above $z$ is still at most $2^{k-1}z$, and the tree is still finite. My exhaustive searches with independently written code (no size test for $k\le12$; my own size test at 29 bits) closed with the same outcomes. |
| 10 | **Exactness** | **correct** | Necessary: a real first crossing passes every test. Sufficient: a surviving route has no earlier $k$-run above $z$; windows that contain $u$ fail because $u\le z$; and window $i$ qualifies. **Test:** for $k\le12$ and both signs, the source sets from the author's \`search(..., all_paths=True)\` and from my own search equal the forward truth. For $k\le7$ this covers every eligible $(u,z)$ (47,440 pairs at $k=5$), and for $k=8..12$ it covers the boundary thresholds of every candidate $u$. |
| 11 | Successful thresholds form a final interval; one search at $u+g-1$ proves zero, one at $u$ proves full credit | **correct** | A route that works at $z$ works at every $z'\in[z,u+g)$, because fewer values exceed $z'$. \`charge\` (binary search) equals the forward count for every candidate $u$ at $k\le12$. |
| 12 | **One-charge identity** $W_k=B\,D_k(B)+\sum_{z\ge B}D_k(z)$ (requested) | **correct** | $D_k(B)$ counts only kept starts (a $u>B$ needs $u\le z$). A start contributes at $z\in[B,m_1)$, which is $m_1-B$ thresholds, and each $u$ contributes $c_k(u)$ thresholds. Everything is nonnegative, so the identity also holds when the sums are infinite. **Test:** the identity holds exactly at every integer threshold for $k\le12$, both signs. *Cosmetic:* monotonicity gives even $(z+1)D_k(z)\le W_k$. |
| 13 | $W_k\le B^2/2$ suffices for $R\le2^{k-h}$, and is stronger than eventual vanishing | **correct** | $R\le D(2^{k+h-1})\le W/2^{k+h-1}\le2^{k-h}$. Also: "$W_k<\infty$ for every large $k$" is *equivalent* to no divergent orbits (row 5), so the target is at least that hard. |
| 14 | 29-bit totals: 3,772,453 → 3,740,522 contributors; 22,039,440,631,651,484 → 20,915,408,076,385,348 (−5.10%, 0.072565 $B^2$); half bound fails only at $k=5$ (1,367 > 512) | **correct** | My program enumerates all $x\in[B/2,B)$, takes window minima directly with a deque, and unions the threshold intervals per $u$ in general (it does not assume a shared right endpoint). It matches every row of \`totals.txt\` for $k=2..29$. The cut is 5.1001%. |
| 15 | 22 contributors in bands ≥19: 19 full, 3 zero; the zeros are values on the 479,707,247 path at steps 147, 148 and 151; the trees close after 343,536, 384,688 and 558,440 expansions | **correct** | Two independent methods agree. (a) The exhaustive forward census over every 29-bit start gives these three no record interval. (b) My own exhaustive DFS at $z=u+g-1$ closes with exactly the same node counts. The 19 full credits each have a forward witness that I checked from its source: 502,840,991 (5), 394,393,759 (7) or 479,707,247 (7). The three zeros come after the path's window minimum has already passed $8.29\times10^{15}$, far above their tops. |
| 16 | 9,216 sampled band-22/23 candidates all rejected | **correct, but weak** | Reproduced (0 / 0 / 0; at most 120,563 expansions; depth ≤ 176). *Objection:* a band holds about $2.7\times10^{13}$ candidates with positive gain and at most 3 real contributors, so the expected number of hits in 9,216 draws is about $10^{-9}$. This is a speed and closure test only. W36 calls it "weak evidence", and I would say it is no evidence about counts. |
| 17 | Outstanding: bound all qualifying integers at once; cycles are separate | **correct** | See section 5. |

**First invalid implication in W36:** none.

## 3. W37 v2: claims and verdicts

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | $N_{k,j}\le 2^jS_k$ | **correct** | A band $[L,2L)$ contains $2^j$ full periods mod $B$, and each period holds at most $S_k$ admissible residues. |
| 2 | $z+1\le T(u)\le(3u+1)/2$, so $z<3L$ | **correct** | $u+g\le T(u)$ (the $j=1$ term of the minimum). |
| 3 | At least $j$ steps precede $u$ | **correct** | $u+1\le B(3/2)^d$ after $d$ steps from $x<B$. For $d\le j$ this is $<L\le u$ when $j\ge1$, and $\le B<u+1$ when $j=0$. So $d\ge j+1$, and states at backward distance $\le j$ are positive-time values. |
| 4 | Some state at distance $t\in[j-k+1,j]$ is $\le z$ (or $t=0$ when $j<k$) | **correct** | Those $k$ states form a complete window before $u$, and a whole one above $z$ is forbidden. |
| 5 | **Backward suffix inequality** $v_s+1\le(3/2)^k(u+1)$ for $s\le t$ (requested) | **correct** | Each value above $z$ lies in a run shorter than $k$ that starts after a value $\le z$. So $v_s+1\le(3/2)^{k-1}(z+1)$, and $z+1\le\frac32(u+1)$. |
| 6 | Tests $3^{a_s}/2^s>\frac34(\frac23)^k$ ($1\le s\le t$) and $3^{a_t}/2^t>\frac12$ | **correct** | $u+1\le\frac{3^{a_s}}{2^s}v_s+(3/2)^s$ and $(3/2)^s<(u+1)/4$ (true for $k\ge2$, using $u\ge B+1$ when $j=0$). Then $\frac34(u+1)<\frac{3^{a_s}}{2^s}v_s$, which is bounded by row 5, or by $v_t\le z<\frac32(u+1)$ at $s=t$. **Test:** both inequalities hold on all 6,516 actual (recorded input, threshold) cases for $k=4..16$, with $t$ chosen as in W37. |
| 7 | **Joined parity count** $N_{k,j}\le3S_k\sum_t2^{j-t}M_t(k)$ (requested) | **correct** | Each counted $u$ gives a cut $t$, a past word (one of $M_t$, read in reverse) and a future word (one of $S_k$). Together they fix $v_t$ mod $2^{t+k}$. That class has at most $3\cdot2^{j-t}$ members in $(0,3L)$, and $v_t$ determines $u$. This is a union bound, with no independence assumed. **Test:** \`band_bound.limits\` dominates the actual count of record contributors in every band for every $k=2..29$ (largest ratio 0.5, at $k=3$). |
| 8 | $M_t(k)$ as computed by \`prefixes\` | **correct** | My own DP equals the author's for $k=29$, $t\le1024$. Both equal explicit word enumeration for $k\le7$, $t\le12$ (W38 tests $k\le6$, $t\le13$). |
| 9 | $M_t(k)=O_k(2^{Dt}/t^{3/2})$, hence $N_{k,j}=O_k(2^{Dj}/j^{3/2})$ | **correct (sketch adequate)** | W33's three pieces apply with the barrier $-c_k$, $c_k\approx0.37k$, in place of $-1$. The end condition $S_t>-\log_32$ keeps the geometric sum. Numerically, $M_t(29)\,t^{3/2}/2^{Dt}$ = 645, 917, 1,439, 1,928, 2,372, 2,910, 2,486 at $t=2^8..2^{14}$. It levels off once $t\gg c_k^2/p(1-p)\approx500$, with lattice wobble. The constant depends on $k$, as stated. |
| 10 | Ratios to $2^jS_k$: 1 at bands 22 and 23; 0.332 at 128; 0.0299 at 192; 0.00272 at 256 | **correct** | Reproduced exactly (\`band_bound.out\`). At $k=29$ the bound is the trivial one up to band 100 at least. In bands 19–23 it allows about $3\times10^{12}$ to $5\times10^{13}$ integers against 6, 5, 4, 3 and 1 actual. |
| 11 | "The estimate does not control the total gains … a vanishing fraction cannot exclude a last path" | **correct, and decisive** | $\sum_jN_{k,j}\,2^{k+j}$ with $N_{k,j}\asymp2^{0.95j}$ diverges, so no bound of this kind can make $W_k$ finite. More generally, any argument that looks at only a bounded stretch of parity decisions around $u$ cannot force $N_{k,j}=0$. Those words keep occurring among integers in the band (compare W30 Claim 2). The constraint has to reach back to the start below $B$, which is exactly what the backward search does one candidate at a time. |

**First invalid implication in W37:** none.

## 4. W38 v1 and N75

**W38.** The run block, executed unchanged (Python 3.15.2, Apple clang 21), exits 0. \`unittest\`: 7 tests pass in 0.9 s. \`record.py\` 0.07 s; \`ancestry.py\` 21 s; \`check_reverse.py\` 7.8 s; \`band_bound.py\` 1.3 s; \`recordsum\` 12.4 s wall, 209 MB; \`audit_curve.py\` prints "Curve checks passed"; \`compare.py\` reproduces all 22 rows. The descriptions in "How to read the checks" match the code. Notes: (i) the files need W35's \`gate.py\` and W26's \`crossings.py\` (W38 says so; my copy of \`crossings.py\` is byte-identical to W26); (ii) \`recordsum.cpp\` tests gains only at $y\equiv3\pmod4$, which is valid for $k\ge2$ (W34). It keeps the largest credit per repeated $u$ through the sort order of \`(u, credit)\` pairs. That gives the union size because all intervals for one $u$ end at $u+g$. My census does not assume this and agrees.

**N75 (revision 867)** summarises W36 accurately: the finite exact test, weak monotonicity, the identity, 479,707,247, the 19/3 split and the 5.10%, the half-bound failure at 5 bits, and "independent review pending". Suggested addition: "the open part (finiteness of $W_k$ for all large $k$) is equivalent to excluding divergent orbits".

## 5. The mirror gate, reach, and thresholds

**Does the argument hold verbatim for $3x-1$? Yes, every part.**
- *Monotonicity, $R\le D$, the identity:* these are bookkeeping on stopped paths, with no sign anywhere. My mirror census ($k=2..29$, all starts) has non-increasing $D$, $R\le D$ at every pair, and no unresolved paths. The cycles through 1, 5 and 17 lie below $B$ once $k\ge8$. For smaller $k$ no 3-bit to 7-bit start enters them above $B$.
- *Backward search:* predecessors are $2v$ and $(2v+1)/3$, and $T(v)+1\le\frac32(v+1)$ still holds. The termination argument handles cycles in general: a repeat forces a rejected $k$-run. The author's code (\`sign=-1\`) and mine both match the forward truth for every candidate at $k\le9$ and $k\le12$ respectively.
- *W37:* the additive error is negative for $3x-1$, so every inequality holds with room to spare.
- *Numbers:* $W_k/B^2$ for $3x-1$ stays below 0.152 (at $k=21$) and is 0.0347 at $k=29$. The half bound even holds at $k=5$.

**Where the sign enters: nowhere.** That is consistent, because W36–W38 are about escape and say that cycles are a separate problem. The meaningful control is $5x+1$: the backward search still terminates (its proof never uses the multiplier's average), but $D_k(z)$ cannot vanish if $5x+1$ orbits diverge. So the decision procedure carries no Collatz-specific content. All of that content sits in the open uniform bound.

**Reach.** A finite search per candidate is exact but has no a-priori cost bound (only the size bound $(z+1)(3/2)^{k-1}$ on the nodes). The candidates per band, by W37, number up to $\asymp2^{0.95j}$. So W36 + W37 give a semi-decision band by band, never a proof for all bands. The author says the same thing ("this leaves the contribution from arbitrarily high bands open").

**Thresholds.** W36–W38 assert no bound on cycle length or cycle minimum. They do not touch N13's window counts or the Lean bounds F1–F6 (2075, 3781, 28955, 44247 in units of $2^{60}$), and they give no basis for replacing any of them (no "3781 → 2331"). The numbers they claim all stand as exact finite counts: $D_{29}$ at all powers of two; 3,772,453 / 3,740,522; the two totals and 5.10%; 0.072565; 1,367 vs 512; 22 = 19 + 3; 71/72/75/76 and 343,536/384,688/558,440 expansions; 0 of 9,216 sampled; and the ratios 1, 0.332, 0.0299, 0.00272. The band bound of W37 is **proved** but is not a threshold.

## 6. Reproduction

All files are under \`experiments/reviews/review-W36-W38-N75/\`.

**\`verbatim/\`**: W38's eleven source blocks and its run block (\`run.sh\`), W35's \`gate.py\` and W26's \`crossings.py\`, all extracted unchanged. Outputs sit next to them.

\`\`\`
python3 -m unittest test_ancestry test_record test_bounds  -> Ran 7 tests in 0.891s, OK
record.py        -> 2551808587758695 ... ([(479707247, 68)], 71, 68) / ... 69 72 / ... 72 75 / ... 73 76 (same at z=u and z=u+g-1)
ancestry.py      -> each of the four targets, n = 73, 90, 120: [(479707247, 68|69|72|73)] only   (21 s)
check_reverse.py -> 29 22 7423 1024 0 742357 32836 112
                    29 22 70448 4096 0 3226253 120563 176
                    29 23 70449 4096 0 2636875 45481 148
band_bound.py    -> 22: 1.0, 23: 1.0, 29: 1.0, 64: 1.0, 100: 1.0, 128: 0.33176, 192: 0.029907,
                    256: 0.0027162, 512: 2.45e-07, 1024: 2.57e-15
recordsum        -> totals.txt row 29: 1074597483919636 20964843147731848 19840810592465712 3772453 3740522
                    (12.4 s wall, 209 MB); D 29 1642808 733078 ... 4794 ... 2 1 0
audit_curve.py   -> Curve checks passed
compare.py       -> 29-bit totals 22039440631651484 20915408076385348 3772453 3740522, then 22 rows:
                    19 with a root (502840991, 394393759 or 479707247), three [] after 343536 / 384688 / 558440 nodes
\`\`\`

**\`own/\`** (independent; \`run_own.sh\` lists the commands):

- **\`census.c\`**: 128-bit C. It covers every $x\in[B/2,B)$ with no mod-4 or $2B/3$ shortcut, computes the stopped paths, takes $k$-window minima directly with a deque, and emits a record interval $[{\rm prev\ max},m_i)$ for each strict prefix record. It forms the general union of intervals per $u$, then $W_k$, $D_k(2^j)$, the band counts and $R(k,h)$ from W28's label definition. Sign switch for $3x-1$.
  - $3x+1$, $k=2..29$: $W_k$, contributor counts and $D$ curves **identical** to \`totals.txt\` / \`details.txt\` at every level. The 19 printed high contributors have credit equal to the gain. Monotone and $R\le D$ at every level (78 s wall, 14 s CPU, 0.55 GB).
  - $3x-1$, $k=2..29$: monotone, $R\le D$, 0 unresolved, $\max W_k/B^2=0.152$ ($k=21$) (82 s wall, 0.47 GB).
- **\`small_exact.py\`**: $D_k(z)$ at every integer $z$ from the definition, monotonicity, the identity, and the author's \`search\`/\`charge\` and my own DFS search (no size test) against the forward truth. All pass for $k\le12$, $3x+1$ (for example $k=12$: 115,618 thresholds, 6,381 candidates) and $3x-1$.
- **\`high29.py\`**: replays the 479,707,247 path (steps 68, 69, 72, 73, 147, 148, 151; first return at step 260; peak $7.07\times10^{17}$ at step 90). It checks the forward witnesses for the 19 full credits and runs my own exhaustive DFS for the 3 zeros: no source; 343,536 / 384,688 / 558,440 nodes, identical to the author's.
- **\`w37_check.py\`**: my $M_t$ DP equals \`prefixes\` ($k=29$, $t\le1024$) and explicit words ($k\le7$); \`cap\` equals brute force for $k\le16$; the band bound dominates every actual band count for $k\le29$; the two suffix inequalities hold on 6,516 real cases.
- **\`asymptotic.py\`**: $M_t(29)\,t^{3/2}/2^{Dt}$ for $t$ up to 16,384 (row 9 of section 3).

One self-correction for transparency: my first version of \`small_exact.py\` counted a $(u,z)$ pair once per path, and its identity check failed at $k=6$. With the pair counted once, every check passes. The author's code was not involved.

## 7. Corrections and suggestions for the author

1. **W36 sample paragraph:** say that the expected number of hits in 9,216 draws is about $10^{-9}$, so the sample tests speed and tree closure only. It says nothing about how many contributors exist.
2. **W36 "What the backward test removed" / N75:** add one line saying that finiteness of $W_k$ for all large $k$ is equivalent to excluding divergent orbits, and that $W_k\le B^2/2$ is stronger still.
3. **W37 last section:** state the divergence explicitly: $\sum_j N_{k,j}2^{k+j}=\infty$ for any $N_{k,j}$ growing like $2^{Dj}$. Add that bounded-length parity constraints near $u$ cannot by themselves force $N_{k,j}=0$. A proof has to use the whole route back to the start, which is what the backward search does.
4. **W36 identity (cosmetic):** monotonicity gives $(z+1)D_k(z)\le W_k$.
5. Keep a $5x+1$ control on any future uniform bound. The backward search and the identity both work for $5x+1$, so only the uniform step can carry Collatz-specific content.

## 8. Plain-language summary

1. W36 asks, for one large number, whether some Collatz path from the starting size class could make that number the launch point of a long, high climb. It answers by tracing the number backward. The search always ends, never wrongly rejects, and gives the exact answer. I checked the proof and re-ran it with my own code.
2. The bookkeeping identity is right too. It counts each climb once, and it trims the earlier total by about 5% at 29 bits. Of the 22 biggest climbs, 19 really count and 3 were reached but never set a new high. The four biggest all come from the single start 479,707,247.
3. W37 proves a limit on how many numbers in a height band could ever qualify. The share shrinks as the band rises, but the count still grows. Each number could be worth a lot, so this cannot close the problem. The author says so.
4. Everything works the same for the "twin" rule $3x-1$, which has extra loops. So none of this can rule out Collatz loops, and it changes none of the project's loop thresholds (no 3781 → 2331).
5. What is still open, finding one bound that covers every band, is as hard as proving that no Collatz sequence runs off to infinity.
