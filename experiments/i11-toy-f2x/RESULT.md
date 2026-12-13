# I11 "toy first": the Collatz analogue over F2[x] — result

**In plain words.** There is a version of the Collatz game played with polynomials whose coefficients are only 0 or 1
(binary strings where "adding" never carries). For that game it is *proved* that every start ends at 1, and the proof
is short. We rewrote the proof step by step, checked it by computer on every one of the 33,554,431 nonzero polynomials
of degree up to 24, and then asked exactly where the same argument fails for whole numbers. The answer is one property:
in the polynomial game the "multiply by 3" step (multiply by x+1) followed by "halve" (divide by x) never makes a
number longer, because no carries happen. With ordinary numbers, 3/2 is bigger than 1, carries push numbers longer
about 6 times in 10 multiply-steps, and nothing simple stops them growing. We then built a dial that lets carries
travel at most c places: with c = 0 or 1 every start still ends at 1, as in the toy, but from c = 2 on, sizes can grow
and new loops appear (at c = 2, 4, 6); from c = 8 up to unlimited carries, the samples we ran behave like real Collatz.
So the carry dial does not interpolate smoothly: the toy's proof dies at c = 2 and nothing proof-shaped survives
between. Finally, the honest bridge between the two games is not "same bits" (the orbits split after 2 steps on
average) but "same even/odd pattern"; through that bridge the toy's polynomials are negative fractions, never
positive integers, and in Monks' variant the polynomial "degree" carried over becomes exactly the Collatz step count.
So the toy theorem, transported, says nothing new about positive integers: what breaks is the size measure itself.

## 1. The proof, step by step (sources read)

Sources read in full: Snapp & Tracy, *The Collatz Problem and Analogues*, JIS 11 (2008) Art. 08.4.7 (the emis.univie.ac.at
copy was down on 2026-12-13; read the cs.uwaterloo.ca JIS mirror); Nichols, arXiv:1610.02545 §1–2; Lagarias'
annotated bibliography arXiv:math/0608208 item 35 (for the Hicks–Mullen–Yucas–Zavislak statement and map); Monks,
arXiv:2508.10153 (abstract only). **No open copy of the Monthly paper (HMYZ 2008) was found** (JSTOR/T&F only), so
the n²+2n argument below is my reconstruction; it reproduces their bound exactly.

Write F2[x] for polynomials with 0/1 coefficients, adding without carries (1+1 = 0). "Odd" means the constant term is 1
(x does not divide f). Map (Snapp–Tracy, condensed): T(f) = f/x if f is even, ((x+1)f+1)/x if f is odd. HMYZ use the
uncondensed map C1(f) = (x+1)f+1 (odd), f/x (even); one odd T-step = two C1-steps.

1. **Even step lowers the degree by exactly 1** (f/x).
2. **Odd step keeps the degree exactly.** deg((x+1)f) = deg f + 1 (top coefficient 1·1 = 1, no overflow), adding 1 only
   touches the constant term, dividing by x subtracts 1. *This is the property that makes everything easy: the size
   (degree) never goes up. Over the integers the matching step multiplies size by 3/2.*
3. **An odd run is short and always ends in an even step.** For odd f, put g = f + 1 (divisible by x). Then
   T(f) + 1 = g·(x+1)/x. So after j odd steps, g becomes x^(v−j)·h·(x+1)^j where g = x^v·h, h(0) = 1. The value stays odd
   exactly while x still divides g, i.e. for exactly v = (number of trailing zeros of f+1) steps, and then it is even.
   Since f ≠ 1 has degree k, v ≤ k.
4. **Count.** At degree k we spend at most k odd steps and then one even step drops the degree. Levels k = n, …, 1 give at
   most Σ(k+1) = (n²+3n)/2 T-steps, i.e. Σ(2k+1) = n² + 2n C1-steps — exactly the HMYZ bound. Degree 0 means f = 1
   (T never produces 0 from f ≠ 0), and T(1) = 1.
   (Snapp–Tracy's own proof is the soft version: degree never rises, so the orbit lives in a finite set and cycles; on
   a cycle every step is odd; their coefficient-chasing shows the only such cycle is {1} — the same fact as step 3.)

**Step 3 holds over the integers too** (checked, §3): from odd n = 2^k·m − 1, Collatz does exactly k odd steps and
lands on the even number 3^k·m − 1. The *only* difference is step 2: the toy run keeps the size, the integer run
multiplies it by (3/2)^k.

## 2. Exhaustive check of the toy (exact numbers)

| what | number | from |
|---|---|---|
| nonzero polys checked (deg ≤ 24), all reach 1 | 33,554,431 | `python3 f2x.py 24 f2x_results_deg24.json` → f2x_out_deg24.txt (134.7 s) |
| same, deg ≤ 20 (task scope) | 2,097,151, all reach 1 | `python3 f2x.py 20` → f2x_out.txt, f2x_results.json |
| times T raised the degree | 0 | same runs |
| odd-run lemma (step 3) violations, all odd f, deg ≤ 24 | 0 | same runs |
| max C1 steps vs HMYZ bound n²+2n | n=10: 48 vs 120; n=20: 122 vs 440; n=24: 152 vs 624 | f2x_out_deg24.txt |
| max T steps vs (n²+3n)/2 | n=20: 71 vs 230; n=24: 88 vs 324 | same |
| HMYZ lower bound "some degree-n poly needs ≥ 3n C1 steps" | holds for every n ≤ 24 (max C1 ≥ 3n) | same |
| mean T steps per degree | ≈ 2n − 2.2 (n=20: 37.83; n=24: 45.82) | f2x_results_deg24.json |
| max C1 / n | 3.0 (n=1,2) rising to 6.33 (n=24); growth law not determined | same |

Extremal polynomials (max C1 steps; unique unless noted): n=1 x+1; 2 x²+1; 3 x³+1; 5 x⁵+1; 9 x⁹+1;
n=10 x¹⁰+x⁹+x⁷+1; n=20 x²⁰+x¹⁹+x¹⁶+x¹⁴+x¹²+x⁹+x⁸+1; n=24 x²⁴+x¹⁹+x¹⁴+x⁹+x⁸+1; n=6,18,21,22,23 have 2 maximisers.
Full list (first 6 maximisers per degree, both maps) in f2x_results_deg24.json. Every maximiser listed is odd (constant
term 1). The worst cases start with an odd run (step 3), but we did not characterise them further. The bound n²+2n is far from tight
(observed max ≈ 6n at n ≤ 24).

## 3. Bridge to the integers

Identify f with N = f(2) (same bits), x ↔ 2, x+1 ↔ 3. In F2, +1 = −1, so the odd step has two integer lifts:
L+ = (3n+1)/2 (Collatz) and L− = (3n−1)/2 (the 3x−1 map, i.e. Collatz on negatives).

| what | number | from |
|---|---|---|
| starts 2 ≤ N < 2^20 whose L+ orbit equals the F2 orbit until both hit 1 | 19 (exactly the powers of 2) | `python3 bridge.py 20` → bridge_results.json |
| L+: first divergence is the first odd step, every N < 2^16 | true (3n is odd, so +1 always carries) | same |
| L+ mean first-divergence step / histogram | 2.00; step k has 2^(20−k) − 1 starts | same |
| L−: first divergence = first odd value with two adjacent 1-bits (n+2n carries) | mean step 2.02, max 19; 19 never diverge | same |
| parity-vector map (N mod 2^k → first k even/odd bits) is a bijection, k ≤ 14 | true for F2, 3n+1 and 3n−1 | same |
| odd Collatz steps that make the number one bit longer | 60.8% (log2(3/2) = 58.5%) over 832,481 odd steps on all orbits from N < 2^20 | same |
| mean carries per odd step (n+2n, then +1) | 12.18 (10.18 from n+2n) | same |
| fraction of steps where a candidate "potential" goes UP: bitlength / zeros / bitlength+popcount / popcount / adjacent 1-pairs | 30.4% / 27.8% / 23.8% / 19.1% / 18.4% | same |
| integer odd-run lemma (n = 2^k m − 1 → exactly k odd steps → 3^k m − 1, even), all odd n < 2^18 | 0 violations | same |
| bit-length change over a full integer odd run, odd n < 2^18 | 0 bits: 21,845; +1: 72,210; +2: 25,604; … up to +11 (in F2 it is always 0) | same |

**Carry count is not a potential.** Every local carry-based count we tried rises on 18–30% of steps. The only exact
ledger is bitlength(Tᵗn) = bitlength(n) − (#even steps) + (#top carries); in F2 the last term is identically 0, which is
the whole proof. Over Z, termination ⇔ even steps eventually beat top carries by bitlength(n) − 1, which is the open
problem restated, not a handle on it.

**The right bridge is the 2-adic one (Monks, arXiv:2508.10153: T_q and Collatz are conjugate on F2[[q]] and Z₂).**
`python3 conjugacy.py 16 16` → conjugacy_results.json, conjugacy_out.txt:
- All 131,071 nonzero polys of degree ≤ 16 map to **negative** rationals with denominator a power of 3 that Collatz
  sends to −1 (forward check 131,071/131,071); 198 of them are integers (all negative). Examples: 1 ↔ −1, x ↔ −2,
  x+1 ↔ −5/3, x³+1 ↔ −67/27. Reason: polynomials end at 1 (all-odd parity tail) ↔ the 2-adic fixed point −1, and both
  inverse Collatz branches keep negatives negative. **So the toy theorem is a statement about negative rationals in the
  basin of −1; it says nothing about any positive integer.**
- The cycle {1,2} corresponds to the non-polynomial series g = 1/(1+q+q²) (checked to 61 terms: T_q²(g) = g).
- Monks' map T_{1,1+q²} (also degree-non-increasing): for every 2 ≤ n < 2^16 the series with n's parity sequence is a
  polynomial whose **degree equals n's number of Collatz steps to 1** (65,534/65,534). The transported "degree potential"
  is the total stopping time itself: circular. Of the 65,536 polys of degree ≤ 16 that end on its {1,q} cycle, only 274
  are images of positive integers.

## 4. Carry-aware variants (dials) — which still always terminate?

All starts 1 ≤ n < 2^20, step cap 100,000; `python3 variants.py 20` → variants_results.json, variants_out.txt.
trunc_c = 3n+1 where every carry may travel at most c places, leftover carries dropped (c=0 is exactly the F2 map,
c=∞ exactly Collatz; both checked for n < 2^16).

| variant | reach 1 | other outcomes | max bits seen |
|---|---|---|---|
| c=0 (= F2 toy) | 100% | — | 20 (never grows) |
| c=1 | 100% | — | 20 (never grows: same mechanism as the toy) |
| c=2 | 77.21% | 8 nontrivial cycles (min 7 len 4, 43 len 3, 135 len 12, 4711, 79371, 153535, 899079 len 48, 1602315) | 31 |
| c=3 | 60.55% | 39.45% fall to 0 (carries dropped), no cycles | 25 |
| c=4 | 74.85% | cycles at 47 (len 14), 79519 (len 18) | 35 |
| c=5 | 97.45% | 2.55% fall to 0 | 34 |
| c=6 | 99.93% | cycles at 35483, 44911 (len 19) catch 749 starts | 35 |
| c=8, 12, 16, ∞ | 100% | — | 36 |
| mult-carries only, (3n−1)/2 | 32.84% | known 3x−1 cycles at 5 (len 3), 17 (len 11) | 36 |
| const-carry only, ((n XOR 2n)+1)/2 | 75.00% | fixed point 3 traps 25.00% | 20 |
| cap_top (3n+1)/2 mod 2^bitlength(n): size forced not to grow | 88.48% | 11.52% fall to 0 | 20 |

Large random starts (`python3 probe_dial.py` and `python3 probe_dial.py 0,1,3,5,7,9 probe_dial_results_odd_c.json`; 2,000 odd
starts each at 40 and 64 bits, seed 20261213, cap 20,000 steps): c=2: 314 / 318 end in cycles; c=4: 496 / 457 (all the
47-cycle); c=6: 1 / 1; c = 8, 10, 12, 16, 20, 24, ∞: 0 cycles, 0 unresolved. c=0, 1: all reach 1. Odd c lose starts to 0
(c=3: 836/811, c=9: 71/98). Fraction of odd Collatz steps where trunc_c differs from exact Collatz: c=8 2.4%/3.3%,
c=12 0.11%/0.20%, c=16 0.003%/0.013%.

Reading: (a) the toy's proof survives exactly as long as size cannot grow (c ≤ 1; also cap_top keeps size but loses
values to 0). (b) Each carry type alone already breaks termination (mult-only: 3x−1 cycles; const-only: fixed point 3).
(c) The dial is non-monotone: loops appear at c = 2, 4, 6 and vanish (in our samples) from c = 8 on, where trunc_c
is a small perturbation of Collatz. So the carry dial does not carry the toy proof toward Collatz.

## 5. Conclusion: what breaks, and is there a dial?

**What breaks:** one property — in F2[x] the multiplier x+1 and the divisor x have the same size, and addition never
carries, so the odd step is size-neutral and degree is a potential (proved in Lean, below). Over Z no odd multiplier
has the size of 2 (|3| > |2|): every odd step expands by 3/2 and ~60% of odd steps add a bit. Everything else in the
toy proof (odd runs are short and end even; even/odd patterns are uniformly distributed) *does* hold over Z.

**Dial candidates.** (1) Carry truncation c: tested, not worth a deeper attempt — non-monotone, loses termination at
c = 2. (2) The size ratio λ = log(size of multiplier / size of divisor): λ = 0 for x+1 (proved), λ = 1 for degree-2
multipliers over F2 (cycles and divergence exist, Nichols §2), λ = log2(3/2) ≈ 0.585 for Collatz. This is the dial
Nichols already draws (his b_m); at any λ > 0 the size walk has up-steps and only "almost all" (Terras-type) results
are available, which Nichols proves for F2. (3) Monks' family T_{A,B} on F2[[q]] with the exact 2-adic conjugacy:
Collatz ⇔ "the series attached to every positive integer is a polynomial". This is the most promising place for a
deeper attempt, but our data show the degree there is exactly the step count, so any proof must find a *different*
size than degree.

## Lean (stretch)

F2xToy.lean: defines TP and C1 on `Polynomial (ZMod 2)`; **proves** `natDegree_TP_le` (the toy map never
raises the degree, no sorry); **states with sorry** `C1_reaches_one` (∃ k ≤ n²+2n, C1^[k] f = 1) and
`TP_reaches_one` (k ≤ (n²+3n)/2). Checked: `cd /Users/duyvt6663/orca/projects/grh-exploration && lake env lean <path>/F2xToy.lean`
→ only two "declaration uses sorry" warnings (Lean 4.33.1, that project's Mathlib, read-only).

## Proposed map items

- Claim "Over F2[x] every nonzero polynomial reaches 1 within n²+2n uncondensed steps (HMYZ 2008)" — status **known
  (literature)**; experiment: exhaustive deg ≤ 24, 33,554,431 polys, 0 failures, 0 degree increases; max steps ≈ 6n,
  far below n²+2n.
- Claim "The toy proof uses exactly one property absent over Z: the odd step is size-neutral (no carries, |x+1| = |x|)"
  — status **supported** (step-by-step proof; odd-run lemma verified on both sides, Lean degree lemma proved).
- Claim "Bit identity N = f(2) is not a usable bridge" — status **supported**: orbits split at the first odd step for
  every non-power-of-2 N < 2^20 (mean 2 steps).
- Claim "Under the 2-adic conjugacy the toy theorem concerns only negative rationals (basin of −1)" — status
  **verified for deg ≤ 16** (131,071/131,071); a two-line argument makes it general (both inverse branches keep sign).
- Claim "In Monks' T_{1,1+q²} the polynomial degree attached to n equals n's Collatz step count" — status
  **verified for n < 2^16**; follows from the backward construction (each step shifts by one degree).
- Experiment outcome "carry-truncation dial": c ≤ 1 terminates (n < 2^20 and 4,000 large samples), c = 2, 4, 6 have
  nontrivial cycles, c ≥ 8 behaves like Collatz in samples — **negative: the dial is non-monotone**.
- Finding headline: **"The F2[x] Collatz proof is just 'degree never rises'; over the integers that one fact fails, and
  every bridge we tried either splits after two steps or turns the degree into the step count."**

## Caveats

- The HMYZ paper itself was not read (no open copy); its map and bound come from Lagarias' bibliography. The proof in §1
  is my reconstruction (it matches their bound exactly); Snapp–Tracy's proof was read in full.
- Monks (arXiv:2508.10153) was read as an abstract only; the conjugacy checks in §3 are my own computations, not a
  reproduction of his tables.
- All "always terminates" statements for variants are numerical (n < 2^20 exhaustive, plus 2,000 random starts at 40
  and 64 bits), not proofs; "c = 1 terminates" in particular is unproved (we only saw that size never grows).
- trunc_c drops leftover carries, which lets values collapse to 0 (odd c). Other truncation rules (e.g. absorbing the
  leftover carry without propagating) were not tried.
- "Carry count is not a potential" was tested only for five local candidates; no general impossibility is claimed.
- Lean: only the degree lemma is proved; the termination theorems are statements with sorry.
- Python 3.15.2 on this Mac; run times in the *_out.txt files. Nothing was written outside this folder.

Files (all in /Users/duyvt6663/orca/projects/collatz/experiments/i11-toy-f2x/): f2x.py, bridge.py, conjugacy.py,
variants.py, probe_dial.py, F2xToy.lean, and their *_results*.json / *_out*.txt outputs.
