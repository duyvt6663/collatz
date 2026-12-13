# Referee report on W06 and E06 (reviewer B)

Reviewer B (Claude, independent second reviewer), 13 December 2026. Scope is W06 (version 1) and E06 (version 1), as
assigned in W08. I audited W06 and wrote my own recount code before opening E06. I did not review W03 or W04 here.
All code is in `experiments/reviews/w06-recount/`, and every number below comes from those files.

**Bottom line.** I found no invalid implication in W06. Sections 1 and 2 are correct. Two wording fixes are needed
(F1 and F2 below). My independent recount reproduces every count in W06 and E06 exactly. Section 3 is a valid
deduction from four unproved or unrefereed hypotheses, and it is mostly a re-application of Petojević–Tamura's own
proof of their Theorem 12.42. On W08's core question the answer is **no**. Neither the sieve nor the block claim
tells a minimum of 1 apart from a larger minimum. Both ingredients are unchanged under the substitution x ↦ −x, which
swaps 3n+1 and 3n−1, and in the 3n−1 control they hold just as well for the cycles through 5 and 17.

## 0. Hypotheses used anywhere in W06

| Label | Statement used | Status |
|---|---|---|
| P1 | Bařina: every n < 2^71 reaches 1 | Prior art, refereed (J. Supercomputing 2025). Taken as given; I did not re-check it. |
| H1 | Mazur (ProofAtlas, 2026): for fixed a > 0 with 3 ∤ a, at least c(a)·X starts n < X reach a under the ordinary map, for all X ≥ X0(a) | Unrefereed. A Lean 4 formalization is reported on the page; I did not rebuild it. Its statement (fetched) matches how W06 §1 uses it: ordinary map, lower natural density, target coprime to 3. |
| H2 | Riemann hypothesis | Open. |
| H3 | Petojević–Tamura, arXiv 2611.39424 (29 Nov 2026), Theorem 12.53: under RH, for T-invariant sets with finite defect K(E) ≤ K0, the density among primes equals the natural density, uniformly | Unrefereed. I read the statement in the PDF. I did not check the proof. |
| H4 | Same paper, Theorem 12.x: the share f_n(1) of residue classes mod 2^n on which n and n+1 have not yet merged with equal odd counts lies between sqrt(2/(π(n+1))) and C(L/√n + L²/n) | Unrefereed. I did not check the proof. My numbers are consistent with it but show a large constant (§3.3). |

## 1. Section 1: choosing m and the global-minimum lemma

**Verdict: correct (conditional on H1 for the last paragraph).**

- *Choosing m.* The odd step of the ordinary map gives 3x+1 ≡ 1 mod 3, so any failing start leads to a failing value
  coprime to 3. Let m be the least such value. If m were even, m/2 would be a smaller one, so m is odd. Every forward
  value of m is coprime to 3 and fails, so none lies below m. The bound m ≥ 2^71 follows from P1. All correct.
- *Global minimum exactly m (uses H1).* Take a path that reaches m and has an earlier value v < m. Then v fails, so
  minimality forces 3 | v. The only predecessors of a multiple of 3 are its doublings, so the start is 2^j·v. Over
  all v < m this gives at most (m/3)(log₂X + 1) = O_m(log X) starts up to X. So a positive lower share of starts
  have global minimum exactly m. Correct.
- *Strongest objection.* This step is only as strong as H1. If H1 holds, the same argument shows that, were Collatz
  true, a positive share of starts would have minimum 1. The lemma carries no information that separates 1 from m.
- *Decisive test.* Treat this as an H1 audit (owned by the W05 lead), not as a W06 issue.

## 2. Section 2: the two-sided filter

### 2.1 Forward (binary) filter

**Proof audit: correct.** Under the shortcut map, T^s(m) = (3^k m + c)/2^s. The odd step sends c to 3c + 2^j and the
even step leaves c unchanged. That gives 0 ≤ c ≤ s·3^(s−1) < 2^71 for s ≤ 20. Since m ≥ 2^71 > c, a prefix with
3^k < 2^j gives a value below m that is coprime to 3, which contradicts minimality. A prefix with 3^k > 2^j gives a
value above m. The test is therefore exact at this scale and depends only on m mod 2^s.

### 2.2 Backward (ternary) filter

**Proof audit: correct with a wording fix (F1).** I re-derived every step:

- The reverse moves are x ↦ 2x and x ↦ (2x−1)/3. The second needs 2x ≡ 1 mod 3, and its result is automatically odd.
  The value is (2^s m − c)/3^k, where c ↦ 2c (doubling) or c ↦ 2c + 3^k (division), and c < s·3^s. Correct.
- Example from W06: m ≡ 2 (mod 3) gives the smaller predecessor (2m−1)/3. That kills m unless 9 | 2m−1, that is,
  unless m ≡ 5 (mod 9). Correct.
- *Integrality at intermediate steps.* Write N_s = 2^s m − c_s. If 3^k | N_s, then 3^(k−1) | N_(s−1) after a
  division step, or 3^k | N_(s−1) after a doubling step, because 2 is invertible mod 3. By induction every
  intermediate value is an integer. Correct.
- *Smaller predecessors divisible by 3.* This is the case the assignment asked about, and W06 handles it correctly. If
  any intermediate value is a multiple of 3, then 2x − 1 ≡ 2 (mod 3) at that value, so no later division can be an
  integer. Only doublings follow, and they stay multiples of 3, so they can never refute m. Hence:
  - A word whose endpoint is divisible by 3^k but not 3^(k+1) yields a genuine smaller predecessor that is coprime
    to 3 and fails, so it kills m.
  - A word whose endpoint is a multiple of 3 below m is a dead end.
  - Stopping at the first crossing loses nothing.
- *Only the first crossing matters.* Prefixes before the first crossing have slope 2^j/3^k' > 1, and c < m, so their
  values lie above m. At the first crossing, 3^(k−1) < 2^(s−1) < 2^s < 3^k, so k = ⌈s·log₃2⌉ = ⌊s·log₃2⌋ + 1. The
  last move must be a division. Correct.
- *The modulus at the first reverse descent (F1).* For s ≤ 20, k ≤ 13, so the elimination test depends on m mod
  3^(k+1), which divides 3^14. **3^14 is sufficient, not necessary.** My recount shows that the depth-20 survivor set
  is already periodic mod 3^13: there are 559,570 of 1,594,323 classes, and 3 × 559,570 = 1,678,710. The direct
  integer search confirms this with two different representatives. At lower depths the true period is smaller still:

  | Depth | Modulus used | True period |
  |---|---|---|
  | 8 | 3^7 | 3^5 |
  | 12 | 3^9 | 3^8 |
  | 16 | 3^12 | 3^10 |

  I did not prove why the top lift always merges. **Fix:** replace "the necessary modulus therefore divides 3^14" with
  "a sufficient modulus is 3^14 (the depth-20 survivor set is in fact periodic mod 3^13)". The surviving fraction is
  unchanged.

### 2.3 Combination and "survives every finite depth"

**Verdict: correct.**

- The CRT product is the exact surviving share of classes mod 2^20·3^14: 119468195/13060694016 ≈ 0.914716%.
- *Survival at every depth.* Take m ≡ −1 (mod 2^s) and m ≡ 1 (mod 3^(s+1)). Every relevant elimination congruence
  has modulus 3^(k+1) dividing 3^(s+1), so m is eliminated exactly when 1 would be. Reverse paths from 1 stay
  positive integers, because x ≥ 1 implies (2x−1)/3 ≥ 1/3. Yet a crossing endpoint would be
  (2^s − c)/3^k < 2^s/3^k < 1. So no word eliminates m. On the binary side, −1 is a fixed point of T, so the class
  never descends. W06 also correctly notes that no single integer is shown to survive all depths.
- *Strongest objection, and the W08 point.* The witnesses here are the actual cycle {1, 2} (3-adically) and the
  negative cycle {−1} (2-adically). The backward filter cannot exclude anything 3-adically close to the true minimum 1.
  That is structural, not a weakness of the depth.

### 2.4 Finite-computation verdict (separate from the proof audit)

**Reproduced exactly, with independent code written before I opened E06.**

| Depth | Binary survivors | Ternary survivors | Combined | W06 / E06 |
|---|---|---|---|---|
| 8 | 19 / 256 | 792 / 3^7 | 2.687757% | 2.688% ✓ |
| 12 | 226 / 4096 | 6990 / 3^9 | 1.959451% | 1.959% ✓ |
| 16 | 2114 / 65536 | 187794 / 3^12 | 1.139861% | 1.140% ✓ |
| 20 | **27328** / 1048576 | **1678710** / 4782969 | **0.914716%** | 27328, 1678710, 0.914716% ✓ |

Two independent methods produced these counts:

- `sieve.py` uses word dynamic programming for the binary side and congruence marking over 3,331 first-crossing words
  for the ternary side. It uses the slope and modulus theory from W06.
- `direct.c` uses no theory. It iterates T on m = a + 2^20·L and searches the full reverse tree of m = a + 3^K·L to
  depth 20 with exact 128-bit integers, for m > 2^71.

Both agree at depths 8 and 20. Using the modulus 3^15 gives exactly 3× the count, which confirms that 3^14 suffices.
Random sampling of 2.19M integers in [2^72, 2^73) gives a 0.9146% survival rate (`mixed.c`). After all of this
agreed, I opened E06. Its outcome (27328, 1678710) and summary (0.914716%) match mine.

### 2.5 Second wording fix (F2): 0.915% is not what "a 20-step test" leaves

W06's opening line says that "a 20-step arithmetic test leaves about 0.915%". That is the share for **this** two-sided
test. A mixed test with the same depth budget is strictly stronger:

- Method: walk forward up to 20 steps from m, then search the other branch of each forward value's reverse tree (to
  depth 20) for a value y < m with 3 ∤ y. Such a y fails and is coprime to 3, which contradicts minimality.
- Result: this kills **35.3%** of 20,000 random two-sided survivors (`mixed.c`). Roughly 0.59% of classes remain.

**Fix:** say "this two-sided 20-step test leaves 0.915%". Optionally add the mixed test. It needs a joint modulus
2^a·3^b rather than a CRT product. This does not change any conclusion, because W06 already says that the share of
labels does not bound the share of starts.

## 3. Section 3: the prime-centred block claim

### 3.1 Proof audit

**Verdict: correct as a conditional deduction from H1, H2, H3 and H4.** No step fails. Step by step:

1. *Prime centres.* Let E be the set of starts with minimum m. If n > m, then n ∈ E exactly when T(n) ∈ E. So E is
   T-invariant with defect K(E) ≤ m, which is fixed. Theorem 12.53 (H2, H3) moves the positive lower natural density
   from §1 (H1) over to the primes. This is valid.

   RH is genuinely needed here. The unconditional Theorem 12.42 gives only an upper bound,
   d_P(E) ≤ 6·log2·L(ε)·d(E) + 6ε. Its factor exceeds 1, so applying it to the complement of E does not give
   positivity.
2. *Neighbours.* When the odd counts are equal, the merge condition for n and n+1 is c − c′ = 3^k. That depends only
   on n mod 2^h, so the bad set U_h(1) is periodic and has 2^h·f_h(1) classes. For large n, merging with unequal odd
   counts at a common step is impossible, because (3^k − 3^k′)·n would exceed (h+1)·3^h. I observed none in about
   3·10^7 pairs. Once merged, the two orbits stay merged. Correct.
3. *Brun–Titchmarsh.* Take q = 2^h ≈ X^(1/4) and apply the interval form, which is equation (12.18) in the paper. The
   share of primes p ≤ X in the shifted bad classes U_h(1) − i is at most (16/3)·f_h(1)·(1 + o(1)), uniformly in i.
   A union bound over 2r edges gives O(r/√h) = o(1) when r = o(√h), and √h ≍ √(ln X). Correct.

   This is exactly the mechanism of equation (12.19) in the proof of P–T's Theorem 12.42. W06's "no novelty claim" is
   appropriate.
4. *Synchronization in ordinary time.* This was the specific attack I was asked to make, and it fails.
   - Discarding centres below √X means every value up to step h is at least (√X − r)/2^h ≥ X^(1/4)·(1 − o(1)), which
     exceeds m. So the merge happens before any visit to m.
   - The minimum m carries over along each edge, and chains link the whole block.
   - Shortcut step h with k odd steps equals ordinary time h + k. Equal k means equal ordinary time, and m is odd, so
     it cannot be skipped as an intermediate 3x+1 value. Same-time arrival in ordinary time is therefore correct.
   - The phrase "these times may differ from one block to another" is right. Nothing synchronizes different blocks.

### 3.2 Strongest objection: the result does not distinguish destinations (W08)

The block statement is a property of the synchronization mechanism, not of m:

- **Exact symmetry.** The substitution x ↦ −x conjugates 3n+1 to 3n−1 and maps shift-one pairs to shift-one pairs.
  The unsynchronized share is therefore **identical** for the two maps at every h. `sync.c` gives the same digits
  for both signs: 0.81250 at h = 4, down to 0.58476 at h = 24.
- **3n−1 control in ordinary time** (`control.c`, primes up to 10^7, "good" meaning every start in [p−r, p+r] has
  the same destination and the same first-visit time in ordinary steps):

  | Map, destination | Primes | r = 1 | r = 2 | r = 3 | r = 5 | r = 8 |
  |---|---|---|---|---|---|---|
  | 3n−1, minimum 1 | 217,145 | 0.315 | 0.093 | 0.048 | 0.015 | 0.003 |
  | 3n−1, minimum 5 | 216,065 | 0.301 | 0.083 | 0.041 | 0.012 | 0.002 |
  | 3n−1, minimum 17 | 231,369 | 0.336 | 0.112 | 0.062 | 0.022 | 0.005 |
  | 3n+1, minimum 1 | 664,579 | 0.304 | 0.085 | 0.042 | 0.012 | 0.002 |

  Prime-centred synchronized blocks feed all three 3n−1 cycles at essentially the same rates. Under the 3n−1
  analogues of H1 and H3, which hold empirically here (about a third of primes reach each cycle), W06 §3 would prove
  the same statement for m = 5 and m = 17. An obstruction to such blocks would therefore also rule out the known
  cycles. That is W06 §4's own falsification test, and the claim passes it only in the sense that it says nothing
  specific to m.
- **The sieve is just as symmetric.** The 3n−1 backward sieve, with reverse moves 2x and (2x+1)/3, is exactly the
  negation of the 3n+1 survivor set: the same 1,678,710 classes at depth 20 (`control_sieve.py`). The forward word
  counts are identical.
- **Exact filters on known minima.** Run on the actual 3n−1 basin minima 5 and 17, the exact depth-20 filters find no
  smaller forward value and no smaller predecessor coprime to 3. This is correct, since the filters are sound, but it
  shows they cannot rule out a true minimum.
- **Where 3n+1 differs.** The forward filter excludes the residue class of 1, because the cycle {1, 2} has slope 3/4.
  That happens only because the argument assumes m ≥ 2^71 > c. The distinction comes from the verification bound,
  not from structure.

### 3.3 Finite-computation verdict on H4 (the rate f_h(1) = O(1/√h))

**Consistent, but numerically ineffective at every scale where you could use it.** Source: exhaustive `sync.c` for
h ≤ 24, then 40,000-sample Monte Carlo in `sync_mc_par.py` with 20,200-bit starts.

| h | f_h(1) | f_h(1)·√h |
|---|---|---|
| 24 | 0.585 | 2.86 |
| 100 | 0.480 | 4.80 |
| 1000 | 0.274 | 8.65 |
| 4000 | 0.162 | 10.25 |
| 10000 | 0.109 | 10.85 ± 0.16 |

f·√h is still creeping up at h = 10^4 but appears to level off near 11. That is compatible with H4 with a constant of
roughly 11. The paper's lower bound, √(2/π) ≈ 0.8, is about 14 times smaller.

Consequence: the union bound needs (16/3)·2r·f_h < δ_m, where δ_m is the unknown density of primes with minimum m.
Even for r = 1, (32/3)·f_h < 1 forces f_h < 0.094, so h > ~13,000, that is, X > 2^52,000 or so. The phrases "a
positive proportion" and "most of these primes ... inside growing blocks" are purely asymptotic.

The same picture shows up in real integers. The share of n with the same total stopping time as n+1 is flat at about
0.56 for windows at 2^40, 2^50 and 2^60 (`equal_time.c`). **Fix:** state the result as qualitative and asymptotic,
and drop "most" from the opening line, or qualify it.

## 4. First invalid implication

**None found.** The weakest links are:

- the four hypotheses H1–H4, all unproved or unrefereed;
- two wording overstatements, F1 ("necessary modulus") and F2 ("a 20-step test leaves 0.915%");
- the asymptotic-only reading of "most", per §3.3.

## 5. Verdict table

| Claim (section) | Proof audit | Finite computation |
|---|---|---|
| Choice of m, m odd, m ≥ 2^71 (§1) | Correct (P1) | – |
| A positive share of starts have global minimum exactly m (§1) | Correct, conditional on H1 | – |
| Forward filter is exact for m ≥ 2^71 (§2) | Correct | 27328/2^20 reproduced |
| The m ≡ 5 (mod 9) exception; intermediate integrality; multiples-of-3 predecessors (§2) | Correct | Confirmed by direct reverse-tree search |
| Modulus at first reverse descent divides 3^14 (§2) | Correct with fix F1 (sufficient; true period 3^13) | 1678710/3^14 and 559570/3^13 reproduced |
| CRT fraction 0.914716%; depths 8, 12 and 16 (§2) | Correct | Reproduced exactly; matches E06 |
| "A 20-step test leaves 0.915%" (opening) | Correct with fix F2 (two-sided test only; mixed test removes 35% more) | `mixed.c` |
| Some classes survive every finite depth (§2) | Correct (witnesses: 1 and −1) | Class of 1 alive at all tested depths |
| Prime centres (§3) | Correct, conditional on H1, H2, H3 | – |
| Neighbour synchronization, Brun–Titchmarsh, union bound (§3) | Correct, conditional on H4 (rate O(1/√h)) | H4 consistent, constant ≈ 11 (§3.3) |
| Same ordinary time and odd count within a block (§3) | Correct | Confirmed in the controls |
| Distinguishes minimum 1 from a larger minimum (W08 core) | **No.** The sieve and the blocks are both symmetric under the 3n+1 ↔ 3n−1 conjugation and hold for the 5 and 17 cycles. | 3n−1 control, §3.2 |

## 6. Reproduction (`experiments/reviews/w06-recount/`)

```
python3 sieve.py 8 12 16 20                     # word DP + congruence sieve (0.2 s)
cc -O2 -o direct direct.c && ./direct 20 14 60  # theory-free integer check (about 15 s); also: ./direct 20 13 60, ./direct 8 5 70
cc -O2 -o mixed mixed.c && ./mixed 20000 12345  # mixed forward-then-back test
cc -O2 -o sync sync.c -lm && ./sync 1 4 24 && ./sync -1 4 24
python3 sync_mc_par.py 5000 8 10000             # about 50 s on 8 processes
cc -O2 -o control control.c && ./control 1 10000000 && ./control -1 10000000
cc -O2 -o equal_time equal_time.c && ./equal_time
python3 control_sieve.py
```

## Plain-language summary

1. If Collatz failed, there would be a smallest "bad" number. W06 shows that this number must pass two quick
   arithmetic tests, and I re-derived both tests and rechecked their counts with my own programs. They are right.
2. About 0.915% of number patterns pass both tests. That does not mean the bad number is rare among all numbers: one
   pattern could still catch a huge share of starting points.
3. W06 then argues, using several unproven 2026 papers, that many primes and their close neighbours would all fall to
   that bad number in lockstep. The logic holds if those papers are right.
4. The same tests and the same lockstep behaviour also hold for a sister puzzle (3n−1) that really does have three
   separate endpoints. So none of this can tell "everything ends at 1" apart from "some numbers end elsewhere".
5. No step in W06 is wrong. Two sentences overstate slightly, and the lockstep result only shows up at astronomically
   large sizes.
