# Referee report: fixed-height arrivals, six-apart rounding and local ancestry (W43, W44, W45, W46; N80, N81, N82)

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** W43 v1, W44 v1, W45 v1, W46 v1, and map items N80, N81 and N82 (all revision 914), with the author's request in note #723 on N81 (as quoted to me; I did not open the inbox). I also read the items they depend on: W33 v3 (the $k^{-3/2}$ word count), W28 v5 (retained inputs $P_k$, the last-exit lemma, $R(k,h)$), W36 v3 (first-crossing inputs, $D_k(z)$), W40 v4 (reverse uniqueness, pairs), W42 v2 (the 110/101 construction) and N78, as well as the earlier report `review-W39-W41-N78.md`. For W44 I read the two papers it cites: Andrieu–Eliahou–Vivion, arXiv:2510.11723v2, §3.3, and Akiyama–Frougny–Sakarovitch, *Powers of rationals modulo 1 and rational base number systems*, §5.1. I wrote no map items, documents or notes, and I committed nothing.
**Evidence:** the Python block in W43 and W46's run block with its four source files, extracted verbatim and run unchanged, plus independent Python and C programs of my own (section 6). All light compute: the longest run took 22 s and the largest used 0.29 GB.

## 0. Verdict in one paragraph

**Every step the author asked about is correct, and every number reproduces exactly, with my own code as well as the author's.**
- *W43, the distinct-arrival injection.* All the paths it uses come from a fixed prefix 1110 1110 …, which never has two even steps in a row. So the recorded input determines the whole path back to its start, and different starts give different recorded inputs. With W33's upper count, this gives the order $2^{Hk}/k^{3/2}$ ($H\approx0.950$) for both counts at each fixed height. This is **proved**. My own program, which reproduces W36's published census numbers exactly, finds the same 5,343 / 23 / 33 starts and the same number of distinct arrivals.
- *W44, the rational-base alignment.* The reduction to $y\mapsto\lceil 9y/8\rceil$, the six-gap equivalence and the eight-expansion equivalence are all correct. "Exactly five starts below $2^{80}$ make 38 blocks, none make 39" and "the least 42-block start is 74,884,198,802,306,635,577,180,041" are exact. My own meet-in-the-middle search, checked against brute force on 101 small cases, gives the same numbers.
- *W45, the endpoint multiplicity bound.* The bound is correct, and so is the limit $\log_2|A_{k,j}|/j\to H_2(\log_32)$.

**No step is wrong.** The most serious problems concern context and reach, not correctness:
1. W44's six-gap question is an open problem that is already known. It is the case $p/q=9/8$, $S=\{0,7\}$ of the Dubickas–Mossinghoff question (2009), which W44 cites through Andrieu–Eliahou–Vivion. By W44's own eight-expansion criterion, it also follows from Akiyama's 2008 conjecture that no real number has more than two expansions in base $p/q$. That conjecture is open and "believed to be difficult" when $p<2q-1$. W44 does not mention it. So W44 is a correct reformulation that lands on a known hard problem, not a new way in.
2. W45 shows that the local count cannot beat the unrestricted rate at pair density 0.158. But W40's pair bound is already worse than trivial at that density. So the "even if we track W40's pairs" framing is weaker than it sounds.

**Sign test:** W43 and W45 hold word for word for $3x-1$, and my mirror runs pass every assertion. W44's reductions also carry over, with $y=(x-5)/2$ and $\lfloor9y/8\rfloor$. But the mirror version of the six-gap statement is **false**: 1 and 7 stay six apart forever, which is the $3x-1$ cycle 5 → 7 → 10 → 5. The sign enters exactly in "round up": $\lceil 9y/8\rceil\ge y+1$ for $y\ge1$, so every positive orbit grows. Any proof of W44's question must use this, so it is a statement about escape, not about cycles. None of the documents claims anything about cycles. **Thresholds:** nothing here touches N13 or the Lean bounds 2075, 3781, 28955 and 44247, and there is no basis for "3781 → 2331". The new numbers are exact finite counts and proved asymptotic orders, not verification thresholds.

## 1. Inputs, prior art, conditional steps

| Ingredient | Where used | Status |
|---|---|---|
| W33 three-piece ballot count: starts with first $k$ values above $B$ number $O(2^{Hk}/k^{3/2})$ | W43 upper bound | Accepted in `review-W36-W38-N75.md` (row 9, "sketch adequate"). My exact word counts (`w43_asymptotics.out`): ratio to $2^{Hn}/n^{3/2}$ is 11.9, 21.6, 33.3, 39.6, 46.8, 52.2, 55.7, 54.7 at $n$ = 10 … 1200, so it levels off. |
| W40 zero-pair reverse uniqueness ($3x+1=2^{e+1}y$, $e\in\{0,1\}$ forced by $y \bmod 3$) | W43 injection | Proved in W40 and confirmed in `review-W39-W41-N78.md` (row 2). |
| W28 last-exit lemma; W36 monotonicity and $R(k,h)\le D_k(2^{k+h-1})$ | W43 | Proved there. My census confirms $R(k,h)\le D_k(2^{k+h-1})$ for $k\le29$, $h\le3$. |
| Cycle lemma (rotate after the last minimum; increments $b\log_23-1$ never tie) | W43, W45 | Standard. Correct, because $3^a\ne2^i$ for $i\ge1$. |
| Akiyama–Frougny–Sakarovitch rational base $p/q$: tree of integer prefixes, unique parent $\lfloor qu/p\rfloor$, Corollary 38 needs $p\ge2q-1$ | W44 | Checked against the paper (§5.1, Corollary 38 and Proposition 37). W44's statement that the corollary does not apply to 9/8 is right. |
| Andrieu–Eliahou–Vivion Question 3.12 / Proposition 3.13 | W44 | Checked against arXiv:2510.11723v2, p. 14. Question 3.12 is **Dubickas–Mossinghoff's** "4/3 problem": does $x\mapsto\lceil px/q\rceil$, stopped when $x \bmod q\notin S$, always stop? W44 is its case $p/q=9/8$, $S=\{0,7\}$. Proposition 3.13 is conditional on the normality conjecture, as W44 says. The same section has **Akiyama's Conjecture 3.9 (2008)**: every positive real has at most two expansions in base $p/q$. It is "easily verified for $p\ge2q-1$", but "in the case $p<2q-1$ … believed to be difficult". By W44's criterion, Akiyama's conjecture for 9/8 implies W44's six-gap statement. W44 does not mention this. |
| Stirling and entropy estimates | W43, W45 | Standard. Constants checked numerically (sections 2 and 4). |
| Prior-art search | — | Limited to the two cited papers. None of the documents claims novelty. W44's reformulation is a special case of the open problems above. |

## 2. W43 v1: claims and verdicts

Notation: $B=2^k$, $z=2^{k+h}$, $\beta=\log_32$, $H=H_2(\beta)\approx0.949956$; $t$ = prefix length, $n=k-t-4$, $p=\lceil\beta(k+h)\rceil$.

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | From any start $\ge15B/16$, every positive step of the 1110… prefix clears $B$, and time $t$ clears $z$ | **correct** | $T(v)\ge\tfrac32v$ on odd steps gives $T^t(x)\ge x\,3^{a_t}/2^t>z$. Block boundaries are $\ge(15/16)(27/16)^mB$, and within a block the value is at least $\tfrac32\cdot\tfrac{15}{16}B$. |
| 2 | Each suffix (length $n$, $p$ ones, every prefix $3^{a_i}>2^i$) keeps the path above $z$ from time $t$ to $t+k+h$ | **correct** | At time $k-4$ the value is $>z\,3^p/2^n\ge z\,2^{t+4+h}$, since $3^p\ge2^{k+h}$. The next $t+4+h$ steps at worst halve. |
| 3 | At least $\binom np/n$ admissible suffixes (cycle lemma) | **correct** | The total $p\log_23-n\ge k+h-n>0$, and no two partial sums are equal. Checked: 385, 1, 1 for $(29,1),(36,2),(50,3)$. The exact counts are 5,343, 23 and 33 (own DFS, author's DP). |
| 4 | Each word of length $k-4$ gives exactly one start in $[15B/16,B)$ | **correct** | Odd slope of the affine numerator. My own bit-lifting reproduces every start and its parities. |
| 5 | The first W36 input lies before time $t$ | **correct** | The window from time $t$ qualifies, so the first qualifying window starts at $i\le t$ and its input is at time $\le t-1$. Asserted on every start (own code). |
| 6 | The first W28 arrival lies before time $t$ (last value $\le z$ before $t$ is in $P_{k+h}$) | **correct** | $v_s$ is odd because $v_{s+1}>z\ge v_s$. $v_{s+1}\le(3z+1)/2<2z$ and must be odd, otherwise $v_{s+2}<z$ inside the high stretch. The next $k+h$ values are $>z$. My test uses W28's literal "next odd value" wording, not the author's simplification. The two are equivalent, and I get the same arrivals. |
| 7 | **Distinct-arrival injection** (requested): the recorded input determines the start | **correct** | Every decision before the input comes from the fixed prefix, which has no "00". So $e\in\{0,1\}$ in every group, and $e$ is forced by $y\bmod3$. The backward chain is unique, and the start is its first state $\le B$, because all positive-time states are $>B$. **Test:** 5,343 starts → 5,343 W36 inputs and 5,343 W28 arrivals at $(29,1)$. Also 46,193 at $(33,1)$, 4,400 at $(44,2)$, 23 at $(36,2)$, 1 at $(46,3)$ and 33 at $(50,3)$, all distinct, for both signs. |
| 8 | Upper bound $O(2^{Hk}/k^{3/2})$ for both counts, uniformly in $h$ | **correct** | A contributing start has its first $k$ values $>B$, so $3^{a_j}/2^j>(1+\frac1{3B})^{-k}>\frac13$. The words then satisfy W33's barrier, and a $k$-word fixes the start in $[B/2,B)$. At most one first input of each kind per start. Census ($k\le29$, `census.out`): $S_k=D_k(2^k)$, and $D_k(2^{k+h})$, $R(k,h)$ divided by $2^{Hk}/k^{3/2}$ stay between 0.05 and 1.31 for $k=10..29$ and rise slowly with $k$. |
| 9 | **Fixed $h$: both counts are $\Theta_h(2^{Hk}/k^{3/2})$** | **correct (proved)** | $n=k-O_h(1)$ and $p=\beta n+O_h(1)$, so $\binom np/n=\Theta_h(2^{Hk}/k^{3/2})$. *Wording:* this holds for $k\ge k_0(h)$, where $p\le n$. Here $k_0=18,34,46,67,82$ for $h=1..5$. At $(29,2)$ the family is empty ($p=20>n=18$), and the W43 script skips that case without saying so. |
| 10 | Growing heights: for $k\ge100$, $1\le h\le k/50$, the counts are $\ge c\,2^{Hk-26h}/k^{3/2}$ | **correct** | $t\le8h$ (since $(729/256)^h\cdot15/16>2^h$), $n\ge0.8k$, $p/n<0.83$, and $|H_2'|<3$ there. Arithmetic: $Hk-(8h+4)-3(\beta(9h+4)+1)\ge Hk-25.03h-14.57$. **Test** (`w43_asymptotics.out`): for all $100\le k\le3000$ and $1\le h\le k/50$ the hypotheses hold, and $\log_2(\binom np/n)-(Hk-26h-15)+1.5\log_2k\ge30.1$. |
| 11 | W42's constructed starts give distinct first recorded inputs | **correct** | Same argument: 110/101 blocks have no "00", and the first crossing is within the prescribed decisions. |
| 12 | Scope: this rules out a better uniform order in $k$, but escape needs decay in $h$ at fixed $k$, which this does not give | **correct** | The lower constant decays like $2^{-O(h)}$. Nothing here forces either count to zero. |

**First invalid implication in W43:** none.

## 3. W44 v1: claims and verdicts

Notation: A = odd, odd, even; B = odd, even, odd; $y=(x+5)/2$; $F(y)=\lceil9y/8\rceil$.

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | A: $x\mapsto(9x+5)/8$, B: $x\mapsto(9x+7)/8$; with $y=(x+5)/2$, $8y'=9y+d$, $d\in\{0,1\}$; allowed $y\equiv0,7\pmod8$, that is, $x\equiv11,9\pmod{16}$ | **correct** | Algebra re-derived. $y'$ is an integer exactly when the endpoint $x'=2y'-5$ is an odd integer. **Test:** the odd-ended A/B block count from $x=2y-5$ equals the allowed-run length of $y$ for every $3\le y<200{,}000$ (0 disagreements). |
| 2 | Special case of AEV Question 3.12, conditional via Proposition 3.13 | **correct, but attribute it** | Verified in the paper. Question 3.12 is Dubickas–Mossinghoff's (2009), which AEV quote. W44's case is $p/q=9/8$, $S=\{0,7\}$. |
| 3 | $d(y)=(-y)\bmod 8$; $F(y)-F(y-6)=6$ if $d(y)\in\{0,1\}$, else 7; gaps never shrink; **six-gap equivalence** | **correct** | $F(y)-F(y-6)=(54+d(y)-d(y-6))/8$. **Test:** the table and "steps the gap stays 6 = allowed-run length" hold for every $7\le y<200{,}000$. |
| 4 | **Rational-base alignment** (requested): an infinite allowed path exists iff some real has eight distinct admissible expansions in base 9/8 | **correct** | *Forward:* the prefixes $y_n-j$, $j=0..7$, use digits $d_n+j\in[0,8]$, and padding with leading zeros aligns them. *Converse:* $(9/8)^Nr-u_N=\sum a_{N+i}(8/9)^i/9\in(0,8]$ (strict below, because all-zero tails force $8^m\mid u_N$). So at most eight prefixes fit. If there are eight, they are consecutive, and the top digit is 0 or 1. Unique parent $\lfloor8u/9\rfloor$ and strictly ordered children keep distinct expansions apart. **Tests:** the tree facts for $u<200{,}000$; the eight shifted prefixes of the 38-block seed all carry digits in 0..8. *Context:* this is AEV's "minimal word that is also maximal" picture (Proposition 3.10). An infinite allowed path is a minimal word over $\{0,1\}$. So Akiyama's conjecture (at most two expansions) would settle W44's question, and W44 should say so. |
| 5 | Complexity $p(m)\ge\frac{\log8}{\log(9/8)}m-O(1)\approx17.65m$ | **correct** | Equal words at $i<j$ give $8^m\mid y_j-y_i$, and $0<y_j-y_i<(9/8)^j(y_0+1)$. The constant is 17.655. Checked on the 42-step seed (0 violations). This excludes eventual periodicity and nothing more, as W44 says. |
| 6 | One residue $y_0\equiv-\sum d_i8^i9^{-i-1}\pmod{8^n}$ per word | **correct** | It follows from $8^ny_n=9^ny_0+\sum d_i9^{n-1-i}8^i$. Reduction mod $8^m$ gives integrality at every step. |
| 7 | **Exactly five** starts below $2^{80}$ complete 38 odd-ended blocks; none completes 39; two can end with an even A | **correct** | Verbatim run lists the five. My own meet-in-the-middle (different decomposition: high weights divided by $8^{19}$, low sums split as $a+8^{19}b$) finds the same five. A raw-$T$ replay gives exactly 38 odd-ended blocks for each. Next blocks: 111, 111, 110 (ends even), 100, 110 (ends even). So the maximum of 39 with an unrestricted endpoint follows. |
| 8 | Least 42-block start 74,884,198,802,306,635,577,180,041 (shifted seed 37,442,099,401,153,317,788,590,023); its next digit is 5 | **correct** | Verbatim Python and C++ agree. My own enumeration of **all** 42-block starts below $2^{86}$ finds exactly this one, which settles minimality without the C++ min trick, and my minimiser agrees. Raw replay: 42 blocks. |
| 9 | Scope: no claim beyond this language; arbitrarily long runs exist as the start varies | **correct** | Heuristically about $2^{38}\cdot2^{79}/2^{114}=8$ starts are expected below $2^{80}$ (5 found), and about 2 at length 42 below $2^{86}$ (1 found). |

**First invalid implication in W44:** none.

## 4. W45 v1: claims and verdicts

Notation: $c=\log_2\tfrac32$, $\rho=c^2/(1+2c)\approx0.157693$, $q=\lceil j\log_32\rceil$, $L=2^{k+j}$; $H_s=cs-\sum_{i\le s}e_i$ (log of how far $y_s$ sits below $u$).

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | $u\equiv-1\pmod B$ makes the next $k$ steps odd and above $u$ | **correct** | $T^i(u)+1=(3/2)^i(u+1)$. |
| 2 | Upper bound $|A_{k,j}|\le\binom jq$ (one endpoint per word via CRT, modulus $B3^q\ge L$) | **correct** | **Exact test** (`w45_exact.c`, every word, $k=4,6$, $j\le28$, both signs): $|A|/\binom jq$ falls from 0.11 to 0.012. $|A|\cdot j\,/\,(\binom jq2^j/3^q)$ stays in $[0.40,1.66]$ (period-3 wobble), and passing words per endpoint stay about 2. So $|A|\asymp\binom jq/j$, consistent with the limit 0.950. At $j=28$ the measured rate is only 0.615: the limit cannot be seen at sizes we can reach. |
| 3 | Block lists: $E=\lfloor cb\rfloor$, $P=\mathrm{round}(\rho b)$, $F_b=\binom bm\binom{b+P-1}{b-1}$, at least $F_b/b$ survive the in-block nonnegativity rule | **correct** | Rotation keeps $m$ and $P$, and the total $cb-E>0$. Own composition enumeration: 57 lists at $b=8$ ($F_b/b\ge28$) and 119 at $b=10$ ($\ge55$). |
| 4 | $\frac1b\log_2F_b\to H_2(c-2\rho)+(1+\rho)H_2(\frac\rho{1+\rho})=(1+c)H_2(\frac1{1+c})$, and $q/j\to1/(1+c)$, so the rate is $H_2(\log_32)$ | **correct** | Both sides equal 1.505643887946. $\rho$ is exactly the mean pair count of a geometric even-run length with mean $c$ (0.157693), which is why the identity holds. |
| 5 | Realisation: step-by-step 3-adic lifts; coprime lift for $y_s$; CRT with $u\equiv-1\pmod B$, modulus $B3^{q-1}<L$ | **correct** | Adding $3^i$ to $u$ moves $y_i$ by a unit mod 3. My own construction (incremental lifting, smallest $u\ge L$, then step to the first coprime lift) reproduces the author's endpoints exactly: 57 / 3,249 / 3,249 / 13,645. |
| 6 | Reserved groups: $e\in\{0,1\}$ by residue, $e+2$ if the predecessor is divisible by 3, giving $4w+1$; final height $\ge12c-6>c$ | **correct** | $(4(3w+1)-1)/3=4w+1$. $12c-6=1.0196$. |
| 7 | States: $y_i\le2^{-H_i}u$, doubling portion $\le2^{c-H_i}u\le u$, $t=q\log_23-H_q\le j$, oldest state $\le2^{j-q\log_23}u\le u$, all $v+1\ge(2/3)^j(u+1)>B(4/3)^j$ | **correct** | Re-derived. **Test:** a forward replay of every history ($j+k+1$ steps) asserts states $>B$, $\le u$ before $u$, $>u$ after, coprime to 3, $q$ odd decisions, $u\equiv-1\pmod B$, and $u$ in the band. 0 failures, both signs. |
| 8 | **Endpoint multiplicity bound** (requested): $y_s=2^{-H_s}u-\frac13\sum2^{H_i-H_s}$; all lists share $H_s$; $H_i-H_s\le cb$; hence at most $1+s2^{cb}/3$ histories per $u$ | **correct** | One step is $y_i=2^{-(H_i-H_{i-1})}y_{i-1}-\frac13$. Block boundaries never fall, and a block rises at most $cb$. Given $(u,y_s)$ the forward orbit fixes the list. **Test:** at $(29,50,10)$, histories sharing an endpoint always have distinct $y_s$. The maximum multiplicity is 2, against the bound 578 (223 at $b=8$). |
| 9 | Pair count $\rho q+O(\sqrt q)$ | **correct** | Pair totals at $(29,50)$: {4: 6,298, 5: 6,318, 6: 1,545}, with $\rho q=5.05$. |
| 10 | "Even if we track W40's pairs …" | **correct, but weaker than it reads** | At pair density $\rho\approx0.158$, W40's closed form $S_k2^q\binom{q+r}r$ has rate $1.050$ per step of $j$. That is worse than the trivial band count $2^j$, since the break-even is $r/q\approx0.131$ (earlier report). So the construction does not test W40 where W40 has force. *Remark (mine, not checked line by line):* the same construction with $P=\mathrm{round}(xb)$ seems to work for every $0\le x\le c/2$. It would give the local rate $\ge\beta[H_2(c-2x)+(1+x)H_2(\frac x{1+x})]$ against W40's $\beta[1+(1+x)H_2(\frac x{1+x})]$. These are 0.618 vs 0.631 at $x=0$ and 0.8135 vs 0.8139 at $x=0.05$, and they are equal where $c-2x=\tfrac12$. If so, W40's pair bound is essentially sharp for the local problem at every density. That supports W45's conclusion more strongly than the $\rho$ case does. |
| 11 | Numerical check: 119 lists, 14,161 histories, 13,645 endpoints, multiplicity at most 2 | **correct** | Verbatim and own code agree exactly. My code also prints the pair counters, which match the verbatim ones line by line. |
| 12 | Interpretation: local relaxation only; no lower bound for W37's genuinely reachable set; no escape claim | **correct** | Every element of $A_{k,j}$ (not just the family) has its oldest state above $B(4/3)^j$, so no connection to a $k$-bit start is visible within the segment. |

**First invalid implication in W45:** none.

## 5. W46, N80–N82, the mirror gate and thresholds

**W46 v1.** The run block, executed unchanged (Python 3.15.2, Apple clang 21), exits 0 in 21.7 s with a 0.29 GB peak. `test_switch` runs 3 tests, all OK. Every printed number matches W44 and W45. Audit notes: (1) `test_switch` checks only $k\le15$, $n\le9$, and my brute-force comparison extends this to $k\le22$ (101 cases); (2) the C++ minimiser's correctness argument is terse, but the singleton result of the full enumeration below $2^{86}$ makes it unnecessary; (3) `local_history.py` checks the properties of each history but not the multiplicity bound itself, and my `w45_own.py` does.

**N80, N81, N82 (revision 914)** state W43–W45 accurately ("draft for review", "no general termination claim", "local relaxation only"). Suggested additions:
- N80: "for $k\ge k_0(h)$".
- N81: "a special case of the Dubickas–Mossinghoff question; implied by Akiyama's two-expansion conjecture".
- N82: "at pair density 0.158, where W40's bound is already trivial".

**Does each argument hold verbatim for $3x-1$?**
- *W43:* yes. Reverse uniqueness uses $3x-1=2^{e+1}y$, with the parity of $e$ forced by $y\bmod3$ with the roles swapped. The growth inequalities have slack for the $-1$. My mirror run passes every assertion with identical counts (5,343 / 46,193 / 23 / 4,400 / 1 / 33).
- *W44:* the reductions hold with $y=(x-5)/2$ and $G(y)=\lfloor9y/8\rfloor$, allowed residues $\{0,1\}$ (0 disagreements for $-2\le y<200{,}000$). **The mirror's six-gap statement is false:** $G(0)=0$ and $G(1)=1$ are the 5 → 7 → 10 → 5 cycle, and the pair (7, 1) stays six apart forever. On the $+1$ side the same fixed point is $y=0$, that is, $x=-5$, the negative cycle −5 → −7 → −10, and positivity excludes it. **Where the sign enters:** rounding up gives $F(y)\ge y+1$ for $y\ge1$, so every positive orbit grows, while rounding down fixes 0..7. Among growing seeds the two problems look alike: the longest runs below $10^6$ are 9 for both. So W44's question is an escape question. No proof of it can be blind to the sign, and W44 claims none.
- *W45:* yes. My mirror rebuild passes all checks (13,642 endpoints, multiplicity 2), and the exact $|A_{k,j}|$ counts for $3x-1$ match the $3x+1$ counts to within 4% at every $j\ge17$ (for example 152,540 against 152,863 at $j=28$).

None of W43–W46 says anything about cycles, so the sign never touches a cycle claim.

**Thresholds.** No cycle-length or cycle-minimum bound is asserted. N13's window counts and the Lean bounds F1–F6 (2075, 3781, 28955, 44247 in units of $2^{60}$) are untouched, and nothing here supports replacing one (no "3781 → 2331"). The claimed numbers all stand:
- **W43:** 385, 5,343, 23, 33 (exact); the order $\Theta_h(2^{Hk}/k^{3/2})$ and the coarse $2^{Hk-26h}/k^{3/2}$ bound (proved).
- **W44:** five starts below $2^{80}$, none with 39, the maximum of 39 unrestricted, and 74,884,198,802,306,635,577,180,041 (exact); 17.65 (proved).
- **W45:** the limit 0.950 and $\rho\approx0.158$ (proved); 119 / 14,161 / 13,645 / 2 (exact).

## 6. Reproduction

All files are under `experiments/reviews/review-W43-W46-N80-N82/`.

**`verbatim/`**: W43's Python block (`w43_check.py`), W46's run block (`run.sh`) and its four source files, extracted unchanged, plus snapshots of W43–W46 as read.

```
python3 w43_check.py   (exit 0, 0.2 s, 16 MB)
  29 1 2 23 19 385 5343 5343 5343
  36 2 7 25 24 1 23 23 23
  50 3 11 35 34 1 33 33 33
sh run.sh   (exit 0, 21.7 s, 0.29 GB)
  unittest test_switch -> Ran 3 tests in 0.234s, OK
  switch_search.py -> total 5
    127998940987533797572489 38 ... 111 1 | 527527670436897454039033 38 ... 111 1
    949573419824799202978569 38 ... 110 0 | 1030465063665953254188025 38 ... 100 1
    1103508406373473798732907 38 ... 110 0
  survivors(86,42) -> [74884198802306635577180041]
  switch_min -> 37442099401153317788590023 / 1001100010000110110110111111000110010010105
  local_history.py -> 6 31 20 8 57 57 57 1 {2: 29, 1: 23, 3: 5}
                      6 44 28 8 57 3249 3249 1 {2: 1501, 3: 1401, 4: 347}
                      29 44 28 8 57 3249 3249 1 {2: 1460, 3: 1441, 4: 348}
                      29 50 32 10 119 14161 13645 2 {5: 6318, 4: 6298, 6: 1545}
```

**`own/`** (independent; `run_own.sh` lists the commands; nothing is imported from the author's code):

- **`w43_own.py`** (`w43_own.out`, `w43_own_minus.out`): my own DFS over suffixes, affine bit-lifting, W36 window test and W28 membership in W28's literal wording. Cases $(29,1),(29,2),(33,1),(36,2),(44,2),(46,3),(50,3)$ give 5,343 / empty / 46,193 / 23 / 4,400 / 1 / 33 starts, all with distinct W36 inputs and W28 arrivals, identical for $3x-1$. 3 s each.
- **`census.c`** (`census.out`): the full census of $k$-bit starts, $k=10..29$, under the stopped convention. It reproduces W36's $D_{29}(2^{29})=1{,}642{,}808$ and $D_{29}(2^{37})=4{,}794$ exactly. At $k=29$: $D(2^{30}),D(2^{31}),D(2^{32})$ = 733,078 / 341,169 / 162,389; $R(29,1..3)$ = 1,329,138 / 525,521 / 241,719. Ratios to $2^{Hk}/k^{3/2}$ are in section 2, row 8. 8.6 s, 0.11 GB.
- **`w43_asymptotics.py`** (`w43_asymptotics.out`): the W33 word count up to $n=1200$, and W43's coarse bound over $100\le k\le3000$ (0 failures, margin $\ge30.1$ bits). 6 s.
- **`w44_small.py`** (`w44_small.out`): the block reduction (both signs), the gap table and six-gap persistence, base-9/8 tree facts, the eight shifted prefixes, repeated-word divisibility, and the mirror fixed points and the (7, 1) pair. 1.3 s.
- **`w44_mitm.c`** (`w44_mitm.out`): my own meet-in-the-middle. It agrees with direct raw-Collatz enumeration on 101 small $(k,n)$ cases. It finds the 5 starts below $2^{80}$ (each replayed to exactly 38 odd-ended blocks), the 42-block minimum, and exactly one 42-block start below $2^{86}$. Under 2 s, 85 MB.
- **`w45_own.py`** (`w45_own.out`, `w45_own_minus.out`): own enumeration of block lists by compositions, own incremental 3-adic construction, a full forward replay of every history, the multiplicity bound checked against distinct $y_s$, the Stirling identity, $\rho$ as a mean pair count, and W40's rate at $r=\rho q$ (1.0504). It reproduces 57 / 3,249 / 3,249 / 13,645 endpoints and the pair counters. 4.5 s.
- **`w45_exact.c`** (`w45_exact.out`): exact $|A_{k,j}|$ by enumerating all $\binom jq$ words, $k=4,6$, $j=8..28$, both signs (for example $j=28$: 152,598 endpoints out of $\binom{28}{18}=13{,}123{,}110$ words). 9 s, 68 MB.

## 7. Corrections and suggestions for the author

1. **W44:** credit Question 3.12 to Dubickas–Mossinghoff (2009). Add that by the eight-expansion criterion, Akiyama's 2008 conjecture (at most two expansions in base $p/q$, open and "believed difficult" for $p<2q-1$) implies the six-gap statement. Then readers see that the reformulation lands on a known hard problem.
2. **W44:** add the sign remark. The $3x-1$ version fails, because 1 and 7 stay six apart (the 5 → 7 → 10 cycle). Any proof must use $\lceil9y/8\rceil\ge y+1$ on positive integers.
3. **W43:** state that $\Theta_h$ holds for $k\ge k_0(h)$ ($k_0=18,34,46$ for $h=1,2,3$). Make the script print "empty" for $(29,2)$ instead of skipping it silently.
4. **W45:** say that the pair density $\rho\approx0.158$ lies above W40's break-even 0.131. Consider stating the general-density version (section 4, row 10). If it is proved, it shows W40's pair bound is essentially sharp for the local problem at every density.
5. **W45 / N82:** the exact counts for $j\le28$ give $|A_{k,j}|\asymp\binom jq/j$. That is far above the block family at finite $j$, and the rate there is still only 0.615. Say that the limit 0.950 cannot be seen at sizes we can compute.

## 8. Plain-language summary

1. W43 counts how many different places a climb of a fixed number of levels can start being "high", and shows the count grows at a precise rate as numbers get longer. The key step works because the paths it builds never take two halving steps in a row, so each path can be traced back to its unique start. The proof is right, and my own programs give the same counts.
2. W44 turns one kind of endless climb into a simple question: if you keep multiplying by 9/8 and rounding up, can two numbers six apart stay six apart forever? The translation is right, and so are the computer searches: five starts below $2^{80}$ manage 38 rounds, and none manages 39. But this question is a special case of a puzzle mathematicians have posed before and consider hard, so it is not an easier road.
3. W45 shows that looking only at the recent past of a climb cannot rule out exponentially many candidates. Some connection to where the path started is needed. The proof is right, and the duplicate-counting bound holds.
4. Everything here also works for the "twin" rule $3x-1$, except that the twin rule really has numbers that stay six apart, because of its loop 5 → 7 → 10. So these results are about paths that run away to infinity, not about loops. None of the project's loop thresholds changes (no 3781 → 2331).
