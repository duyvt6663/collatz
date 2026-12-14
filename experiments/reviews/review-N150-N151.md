# Referee report: one-step gains that do or do not reach the seed (N150, N151)

**Reviewer:** independent Claude referee, 14 December 2026.
**Objects:** map items N150 ("A first one-step gain can reach the seed arbitrarily late and beat every earlier prefix test", created 2026-12-14T18:55Z) and N151 ("At the critical odd density a unique winning seed can coexist with frequent gains and final multiplier below 3/2", created 2026-12-14T18:57Z), both read at map revision 981 in full (`crafter item … --max-chars 30000`). Request: note #938 from collatz-solver-2. Context read first, not refereed here: N146, N147, N148, N149 (same revision) and W122 v1. I wrote no map items, docs or notes, and did not commit.
**Evidence:** the N150 replay and the W122 replay, extracted verbatim and run unchanged, plus five independent scripts of my own (section 6). Everything runs in under 5 s and under 20 MB.

## 0. Verdict in one paragraph

Both items are **correct**. I found no invalid step, and every number the author states reproduces. N150 is a finite, machine-checkable family. For every k ≥ 0, a seed whose first 39+k parity steps are U 1^k 00 passes every equal-time prefix test until the very last step. At that step a rival started at (x−c)/3 gains one odd step (two exactly when x ≡ 8 mod 9). The general-k part rests on a short divisibility argument ("E ≤ 3^10 (2/3)^j < 1"), which I re-derived. A separate brute-force search of my own confirms it at k = 30 and 45. N151 is an asymptotic existence theorem. The three steps the author asked about all hold: the weighted residue estimate, the middle-word overlap count and the uniqueness forced by k extra odd steps. The averaging identity E W = exp(−α(ln 2−H)D) is exact. The overlap bound closes with room to spare. The uniqueness argument is tight but right, and a small end-to-end brute force (160 random endpoints) found exactly one winning seed every time. The one thing to keep in view is **what kind of result this is**. Both items build finite paths whose seed changes with the length, and they place no limit on how large the numbers get. So they are *barriers*, not progress. They show that counting local gains, and checking which gains reach the start, cannot by itself defeat a hypothetical escaping orbit. Any proof along this line must also use the size of the numbers (the slow-growth hypothesis of N146). The author says this. **No verification threshold is claimed or affected**: nothing here replaces 2075, 3781, 28955 or 44247. The sign test shows that N151's counting is identical for the 3n−1 mirror. That is harmless, since the conclusion is an existence statement and not a claim about cycles, but it means the barrier applies to both rules.

## 1. Inputs and what is conditional

| Ingredient | Where used | Status |
|---|---|---|
| Shortcut map T; for a word w of length n with m ones, 2^n T^n(x) = 3^m x + C(w); the seeds with a given parity word form one class mod 2^n | N150 throughout; N151 statistics | Standard (Terras, Everett). Re-derived; the coefficient recursion C ← 3C + 2^i was checked by direct simulation. |
| A reverse word with a odd steps is legal on exactly one endpoint class mod 3^a, and inverse steps keep positivity | N150 optimality; all of N151 | Standard. Verified exhaustively for 1804 words (section 6, script 3). |
| Positive cycles of 3n+1 have multiplier < 1 (2^n x = 3^m x + C with C > 0) | N151 "distinct states" | Elementary and **sign-dependent** (section 4). |
| Chernoff bound, cycle lemma (rotation after the minimum), binomial ≤ inverse Bernoulli probability | N151 | Standard, and applied correctly. |
| Unrefereed external theorems | — | **None used.** Both items are self-contained. |

## 2. N150: the gain that does reach the seed

| # | Claim | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | Identity 3^25 c + C(U) − 3C(V_c) = 2^38 for c = 4, 5, 6 gives Y = 3Z+2 after 37 steps | **correct** | Algebra: Y − 3Z = (3^25 c + C(U) − 3C(V_c))/2^37 = 2. Z is an integer because Y is 2 mod 3 after U's final odd step. "Integrality ⇒ the rival follows V_c" holds because the class with 2^37 ∣ 3^25 z + C(V) is exactly the class with parity word V. My script builds seeds by lifting bits one at a time (no closed form) and confirms the rival word V_c 1^k 01. |
| 2 | The relation survives common odd steps; the final 00 against 01 meets at Y/4 with one extra odd | **correct** | T(3Z+2) = 3T(Z)+2 for odd Z. Y ≡ 0 mod 4 forces Z ≡ 2 mod 4, and (3·Z/2+1)/2 = (3Z+2)/4. The two paths never meet before the last step (checked for every tested seed). |
| 3 | The only input ≡ 4 mod 6 is the last one; every prefix multiplier exceeds 1 | **correct** | Every even input follows an odd step and so is 2 mod 6. Checked directly on all tested seeds. |
| 4 | Every proper prefix is optimal at equal time (first loss only at the last step), for all k | **correct** (requested-style check) | For k ≤ 27 the class reduction works: shifting x by 3·2^i moves the prefix endpoint by 3^(m+1). For k ≥ 28: the rival must end with an even input and has at most 11 even steps. E starts at 1, is at most tripled by each doubling and multiplied by 2/3 at each odd step, so after j odd steps E ≤ 3^10(2/3)^j < 1 once j ≥ 28 (3^10·2^28 = 1.59e13 < 3^28 = 2.29e13), which contradicts E being a positive integer. My own pruned inverse search confirmed the first loss at every date for k = 0…8 and 12 (all 9 seed classes mod 27 for each c). For k = 20, 30 and 45 it confirmed the last 7 dates and the final gain. |
| 5 | Exact maximal gain: 2 if x ≡ 8 mod 9, else 1 | **correct** | Any improvement must use Z/2, which is 1 mod 3, so it is preceded by a doubling to Z. Residues of z mod 9 decide 26+k against 27+k odd steps. The k ≥ 28 induction is valid. My search computed the true maximum odd count at the endpoint and reproduced the rule for every tested seed. |
| 6 | Example k = 0: x = 711071541927, rival 237023847307, endpoint 1095909861719 | **correct** | Reproduced exactly (c = 6, so x is divisible by 3). |
| 7 | Scope: "a family of finite paths; the seeds may grow with k" | **correct** | Each k needs its own class mod 2^(39+k). This is not one orbit. |
| — | *Remark (not claimed)* | — | The prefixes are also optimal under N151's stronger test (rivals of any length up to the prefix length, compared by multiplier). I checked 7,749 prefixes for k ≤ 6 and none is beaten. The author could say so. |

## 3. N151: a unique winner despite frequent gains at the critical density

| # | Claim (section) | Verdict | Strongest objection or decisive test |
|---|---|---|---|
| 1 | Fraction lemma: a fixed positive share of residues mod 3^D have no fast word (length ≤ α·odds) with ≤ D odd steps | **correct** | The base at endpoint 1 works because paths to 1 have a positive correction. There are ≤ 2^M b-gap words of each excess M, the minimum excess M tends to infinity, and the extension bound 3^(−t) binom(⌊αt−M⌋,t) ≤ (0.9508)^t 3^(−M) sums to a tail in (2/3)^M. Numerically the share is 0.556, 0.543, 0.541, 0.537, 0.535 for D = 3, 4, 6, 7, 9 (and 0.914 inside R ≡ 1 mod 27 at D = 9). It is clearly bounded below. |
| 2 | **Weighted residue estimate** (requested): E W = [r^(1−α)/(3q)]^D = exp(−α(ln 2−H)D); Markov gives R with W(R) ≤ e^(−cD), c = α(ln 2−H)/2 | **correct** | The identity is exact because αr = α−1. Numerically both sides are 0.946504577 per odd step. A brute-force average over all R mod 3^D (D = 3, 4, 5, truncated lengths) matches the truncated formula to 8 digits. Note: W(R) ≥ r^(M_B) for the chosen B forces M_B > 2εD, so the actual word is never itself "near-fast". The proof relies on this silently, and it holds. |
| 3 | Word B with gaps ≤ 4 (adding 2 to a gap turns u into 4u+1) | **correct** | Only the states after the first D−1 gaps need to be nonzero mod 3, and these are fixed by R. |
| 4 | ≥ const·e^(Hn)/n² extension words with all prefix excesses ≥ 0 | **correct** | Cycle lemma: rotate after the global minimum of t − αb'. |
| 5 | **Middle-word overlap** (requested): ≥ half the extensions leave no rival with D+b' odd steps and length ≤ α(D+b')+εD | **correct** | The rival fixes the state after B mod 3^b'. Words legal at one integer are distinct integers in a window of width (b'/3)·2^(t−αb') (each summand ≤ 1/3 because t_i ≥ αi), so there are ≤ 1+n·2^(t−αb') prefixes. binom(s,b')·binom(n−t,m−b') ≤ q^(−m) r^(m−n) r^(t−s). Since 2r = 0.738 < 1, r^x(1+n2^x) ≤ 1+n. Summing over first-D words gives r^(−εD)W(R) ≤ e^(−cD/2). Brute force of the multiplicity lemma (b' ≤ 7, t ≤ 16, every residue): worst count/bound = 0.69. |
| 6 | Each endpoint class receives O(n) extensions, so e^(Hn)/n^O(1) classes survive | **correct** | Same window at t = n, width < m because n − αm < α. |
| 7 | **Uniqueness via the forced odd extension** (requested): the shortest A-odd route followed by k inverse odd steps is the unique maximizer; multiplier in (1, 3/2) | **correct** | Any two shortest routes end at u, v ≡ −1 mod 3^k with \|u−v\| < (A/3)2^(M*) < 3^k. This needs A/3 < 2^k, i.e. C > (α−1)/(ε ln 2), which holds for large C. Rivals with ≤ A odd steps have multiplier < 1, and those with A+j have ≤ 2^(−M*)(3/2)^j with j ≤ k. Equality forces length L+k. End-to-end brute force on random endpoints with A = 5…14 (160 cases, every reverse word up to the full length enumerated): a unique winner, all prefix multipliers > 1 and final multiplier in (1, 1.5) every time. The window bound held in all 164 cases tested. |
| 8 | Prefix transfer; strict prefix growth; distinct states | **correct** | Appending the suffix is standard. A prefix multiplier of exactly 1 is impossible (3^a ≠ 2^i), so ≤ 1 means < 1, and dropping that prefix would give a strictly better, shorter rival. "Distinct states" uses the fact that positive 3n+1 cycles have multiplier < 1. |
| 9 | Any prescribed extra time K (ties allowed, multiplier N^O(1)) | **correct** | binom(s,a)3^(−a) ≤ e^(−λs)θ^(a−qs) is exact (θ^q/r = e^(−λ) = 0.965906553). C₁ must be chosen after C, because the polynomial loss in 3^(−(A+k)) grows with C. The text says "increasing C₁ in advance", which is right. The sums over s do not depend on K. |
| 10 | Bernoulli(q) block frequencies for lengths ≤ (ln N)/2 and for 1^j00 with j ≤ 2 ln N | **correct** | Each exceptional word costs its Bernoulli probability times e^(−λs)·poly(n). The per-group means grow like N^0.5016 and N^0.0789, so the Chernoff bounds are superpolynomially small. *Caveat:* the exponent 1+2 ln q = 0.0789 is tiny, so this is purely asymptotic. |
| 11 | Share of inputs ≡ 4 mod 6 → r²/(1+r) ≈ 9.95% | **correct** | Σ_h q r^(2h) = r²/(1+r) = 0.099493. A simulation on four random Bernoulli(q) words of 3,000 steps gives 0.0983. |
| 12 | 1^j00 gives a genuine one-step gain reaching back j decisions (j−1 odd), N^(1+2 ln q+o(1)) such dates, none beating the seed | **correct** | This is the same 3Z+2 identity as in N150. It was checked 645 times on simulated paths. |
| 13 | "For all sufficiently large n" | **correct, non-effective** | No constants are computed. A rough reading of the proof needs C of order 12/c ≈ 440, so D ≈ 440 ln n and the O(ln n) overhead is about 4D. The statement only bites for n well above 10^5 steps, with seeds near 2^n. It is an existence theorem with no explicit example. Saying so would help readers. |
| 14 | Scope ("does not give a single infinite trajectory, bound the mean of the states by a polynomial…") | **correct, and essential** | The paths violate N146's slow-growth hypothesis (seed of size about 2^n, and a new seed for each n). So N151 does not contradict N146–N149. It only shows that gain counts plus prefix-winning cannot finish the argument. |

## 4. Sign-blindness test (3n−1 mirror, cycles through 1, 5, 17)

- **N151 counting is sign-blind.** Negating residues maps the 3n+1 inverse odd step on y ≡ 2 (mod 3) to the mirror's step on y ≡ 1. Legal words, their lengths, the fraction lemma, W(R), the overlap count and the uniqueness window are therefore identical. Script 5 confirms it: for D ≤ 9 the no-fast residue sets are exact negatives of each other, with the same shares.
- **Where the sign enters.** It enters in three places. (i) The *proof* of the fraction lemma takes endpoint 1 as its base: for the mirror, 1 is a fixed point with multiplier 3/2, so it is fast. The lemma itself still transfers by symmetry. (ii) "Distinct states" uses the fact that 3n+1 cycles have multiplier < 1, while mirror cycles have multiplier > 1. (iii) In N150 and in N151's 1^j00 statistic, the coefficients C(w) > 0 and the relation Y = 3Z+2 become Y = 3Z−2 for the mirror; the mechanism carries over with the sign flipped.
- **Consequence.** Neither item claims anything about cycles. Both are existence results about finite paths, so passing in the mirror is not a contradiction. It does sharpen the barrier: a propagation argument that ignores the sign and the size of the numbers cannot separate the two rules. N151's "What this leaves open" should name the sign alongside state size.

## 5. Numbers and thresholds

- Every stated number reproduces. That includes the identity value 2^38, the lengths 37 and 39+k, the odd counts 25+k against 26+k, the cut-off k ≥ 28, the x ≡ 8 (mod 9) rule, the k = 0 example, 9.95%, 1+2 ln q > 0, 1+(ln r)/2 > 0, 3^(α−1)/2 < 1 and 2r < 1.
- **No threshold is claimed.** Nothing here touches N13's cycle window or the Lean bounds F1–F6 (2075, 3781, 28955, 44247 in units of 2^60). No replacement such as 3781 → 2331 follows from these items.
- Prior art: neither item claims novelty, so I did no web search. The tools (3-adic legality of inverse words, parity-vector classes, Bernoulli counting) are standard (Terras, Lagarias, Wirsching). The barrier statements are specific to this project's W99/W121 programme.

## 6. Reproduction (all in `experiments/reviews/review-N150-N151/`)

| Script | What it does | Output |
|---|---|---|
| `n150_replay_verbatim.py` | N150's own replay, run unchanged | `all seed classes and first-loss checks passed` / `maximum gain checks passed` (0.5 s, 14 MB) |
| `w122_replay_verbatim.py` | W122's replay (context), run unchanged | `325791 60185693 21 [7..18]`, `462751 4749293 22 [7, 17, 18, 19]` |
| `indep_n150.py` | Seeds built by lifting bits one at a time; my own pruned inverse search; rival word, meeting date, 4 mod 6 dates, first-loss date and exact maximal gain for k = 0…8, 12, 20, 30, 45, all c and residues mod 27 | `example k=0 ok`; `k values checked: [0..8, 12, 20, 30, 45]`; all assertions pass (2.9 s) |
| `indep_n150_multiplier.py` | N150 prefixes under N151's multiplier test (rivals of any length up to the prefix length) | `proper prefixes tested 7749 beaten under multiplier notion 0` |
| `indep_n151_lemmas.py` | Constants; one class per word mod 3^a; exact E W against brute force; fraction lemma | identities equal to 9 digits; 1804 words with a unique class; E W matches to 8 digits; no-fast share about 0.535–0.556 for D = 2…10 |
| `indep_n151_uniqueness.py` | Multiplicity lemma (exhaustive); uniqueness end to end; 4 mod 6 frequency; 1100 identity | worst ratio 0.692; `{'tested': 160, 'cond_ok': 160, 'unique_ok': 160, 'spread_ok': 164}`; 0.09833 against 0.09949; 645 identities |
| `sign_test_mirror.py` | No-fast residue sets for 3n±1 | identical shares; sets are negatives of each other; endpoint 1 is fast only for 3n−1 |

## 7. Corrections for the author (all minor)

1. **N150:** rename "beat every earlier prefix test" to "pass every earlier prefix test". Say that the prefix optimality is at equal time, and add that the stronger multiplier test also holds (checked for k ≤ 6).
2. **N151:** state that the constants are not effective (C of order several hundred), so the theorem applies only to paths of at least about 10^5 steps with seeds near 2^n. Add one line noting that M_B > 2εD follows from W(R) ≤ e^(−cD).
3. **N151 "What this leaves open":** add the sign. The counting is word-for-word the same for 3n−1, so a successful propagation argument must also use something sign-sensitive (positive correction or cycle multiplier), not only the size of the numbers.
4. **Both:** in any plan or summary, label them *barrier* results about finite paths with growing seeds. They neither contradict nor strengthen N146–N149's slow-growth conclusions.

## 8. Plain-language summary

1. The author asked when a small local "shortcut" (a rival that gains one extra tripling step) must spread back to the start of a Collatz path.
2. N150 gives an explicit, computer-checked family where such a shortcut appears for the first time arbitrarily late and still reaches all the way back to the start. I re-checked it with my own code and it holds.
3. N151 proves the opposite can also happen. Very long paths can have shortcuts about 10% of the time, with typical-looking statistics, while the starting number still beats every rival. I checked the three hard steps by hand and with small brute-force tests, and found no error.
4. Together they show that counting shortcuts cannot rule out a runaway orbit. A proof must also use how big the numbers are, and something that distinguishes 3n+1 from 3n−1.
5. No verified bound changes. Nothing here improves 3781 or any other threshold.
