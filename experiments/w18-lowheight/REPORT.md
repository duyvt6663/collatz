# A global cap on low cycle elements: documented no-go (experiments/w18-lowheight, 14 Dec 2026)

## Plain-language summary
1. N13 can only rule out a hidden Collatz loop near the computer-checked range if it proves the loop rarely comes close to its own smallest number. Fewer than about 9.4% of the loop's odd numbers may lie within a factor of 2 of that smallest number.
2. I tried to prove that limit using facts about whole numbers. A number's binary digits decide its next steps, and two different numbers of similar size cannot share too many of those digits.
3. These facts prove a real but weak limit: at most 65 places in the loop can start a run of 45 odd steps that stays next to the smallest number. A loop that stays close with short breaks is untouched by this.
4. At least 6.5·10^14 actual whole numbers near the cutoff behave like such loop members for 44 steps. Estimates say look-alikes outnumber the loop's own numbers for about 300 steps. Beyond that, counting them is the same job as extending the computer check.
5. So these methods cannot give the limit, and N13's constant stays at 28,955 × 2^60. The one unused ingredient is the single divisibility condition that makes the loop close. No known method handles it for loops this long.

## 1. Setting and exact target
On N13's branch L = tP, K = tQ, D = tδ, and Σ ln(1 + 1/(3x_i)) = D < Σ 1/(3x_i). So M < A·2^60·mean(M/x), with A = Q/(3δ·2^60) = 44246.33908.

- To exclude M ≥ B = 2075·2^60 one needs mean(B/x) ≤ 2075/A = 0.0468965.
- In terms of low elements (reviewer D, section 4, item 1): fewer than 2·2075/A = **9.379%** of odd elements may lie below 2M, even if all others were infinitely high.
- In N13's notation, the certified mean must reach U > 0.67445. N13 certifies 0.06695.

## 2. What is proved

**Lemma 1 (Terras separation; prior art).** Let k be odd and let x, x′ be odd. If their T_k-orbits share the first S parity bits, then x ≡ x′ (mod 2^S).
*Proof.* With m ones among those bits, T_k^S(y) = (3^m·y + c)/2^S, where c depends only on the bits and k. So 2^S·(T^S x − T^S x′) = 3^m·(x − x′) with the left factor an integer, hence 2^S divides x − x′. ∎
This fails for rational cycles: their elements satisfy it 2-adically but can be closer than 2^S in size.

**Lemma 2 (low-run cap; new, rigorous, weak).** On the branch, #{i : h_i = … = h_{i+44} = 0} ≤ 65.
*Proof.* Use N13 section 3 unchanged. On each of the 45 phase cells, all-zero heights force every exponent: a = f_j − f_{j−1}. The cell's word therefore fixes x_i modulo 2^{f_44+1}. The starting element lies in a box of width W_{z,w} = 44247·2^60·(1.4(w−z)+10)/Q, valid on the branch because M < Q/(3δ). Distinct starts are distinct integers, so each cell holds at most 1 + ⌊W/2^{f_44+1}⌋ of them. Summing over the cells gives exactly 65 (`lowrun_cap.py`). ∎
*Corollary.* At most 65 maximal height-0 runs of length ≥ 45 exist, and together they hold at most 2925 elements.
*Requirements.* The balanced fractional cycle (K flat starts) violates the lemma, so integrality is used. Its size-free core is Lemma 1.
*Why it does not help.* Relaxing the allowed heights makes the same count vacuous:

| Window n, heights allowed | Count bound | Bound / Q |
|---|---|---|
| 44, {0} | 65 | 4.7e-10 |
| 44, {0,1} | 6,529,326,641,280 | 47.5 |
| 44, {0,1,2} | 3.77e16 | 2.7e5 |
| 60, {0,1} | 4.77e16 | 3.5e5 |
| 80, {0,1} | 6.12e21 | 4.4e10 |

Since K ≤ 6Q, every row after the first says nothing. In those rows the count is words, not integers.

**Lemma 3 (survival bound).** For every n, #{x_i ∈ [M, 2M)} ≤ #{odd x ∈ [M, 2M) whose next n odd iterates stay ≥ M}. This holds because cycle elements are distinct and never go below M. It is true but cannot be computed at the needed strength (section 3.3).

## 3. Obstruction

**3.1 Scale-free arguments fail.** For any cyclic word, the numerators N_i = (2^L − 3^K)·x_i form an integer cycle of n ↦ (3n + d)/2^a. I checked this exactly up to the ratio 24727/15601. For the balanced word on P/Q, every element lies in [M, 2M) and M/d ≈ 31917·2^60. So integrality must enter in absolute form: either through strides 2^{s+1} against the actual size of x, or through the closing divisibility (2^L − 3^K) | N_0.

**3.2 Windows of 44 steps or fewer fail (rigorous).**
- Count words whose partial sums satisfy 0 < j·log2 3 − S_j < H − 1 − 2^-20 for every j ≤ n.
- Each such word fixes x modulo 2^{S_n+1}, and every class contains at least ⌊B/2^{S_n+1}⌋ odd x in [B, 2B).
- For such x, the next n odd iterates stay inside [B, 2^H·B).

| n | Window inside | Distinct odd integers in [B, 2B), lower bound | / Q |
|---|---|---|---|
| 44 | [B, 8B) | 132,239,526,912 | 0.96 |
| 40 | [B, 16B) | 2,331,477,192,611,142 | 16,950 |
| 44 | [B, 16B) | **647,223,079,967,298** | **4,706** |

These are real orbits, and they agree with N13's phase grid. Every such window has mean(B/x) > 1/16 > 0.0469. Any bound on low windows by counting integers is therefore at least 4706·Q, which exceeds 6Q ≥ K.

**3.3 Longer windows need verification.** The 2-adic survival density for odd x in [B, 2B), cross-checked by sampling 2·10^5 exact integers:

| n | Density | Expected count / Q |
|---|---|---|
| 44 | 3.8e-3 | 3.3e7 |
| 100 | 6.3e-5 | 5.5e5 |
| 200 | 1.0e-7 | 8.8e2 |
| 300 | 2.4e-10 | 2.0 |
| 350 | 1.2e-11 | 0.105 |
| 400 | 6.4e-13 | 0.0055 |

- Lemma 3 would heuristically give the cap at n ≈ 350.
- But for n ≳ 45 each residue class holds at most one integer, so the density proves nothing.
- A rigorous count means enumerating survivors (about 2^66 live classes at 71 bits). That is stopping-time verification of [M, 2M).
- It is needed for every M in [B, 44247·2^60], which amounts to verifying up to about 2^75.4. That is already beyond N13's cutoff of about 2^74.8, so the route is circular.

**3.4 What is left: the closing divisibility.** A word's height profile fixes the minimum: M ≈ (K/(3D))·mean(M/x). This holds to about 2e-6 at 485/306.
- Random words give minima far below B: for 485/306, the median low fraction is 1.6% and the median mean(M/x) is 0.039.
- Only near-balanced words (mean ≥ 0.047) can have a minimum this large.
- The unused fact is (2^L − 3^K) | N_0(word). Baker-type methods (Steiner, Simons–de Weger, Hercher) handle at most 91 local minima, far fewer than a near-balanced cycle of this length has.

## 4. Constant
There is no improvement: 28955·2^60 stands (coefficient 28954.38551). I scanned N13's own family exactly over w = 36..72 and T = 40..110 (`scan_wT.py`):

| (w, T) | Coefficient |
|---|---|
| (44, 70), N13's choice | 28954.39 |
| (44, 65) | 29003.5 |
| (46, 70) | 29044.2 |
| (44, 75) | 29077.0 |

The family's algebraic floor is 20855.4 (W11).

## 5. Tests on cycles of 3x+k
I took every cycle reached from starts x ≤ 20000, for |k| ≤ 301 (k odd, not a multiple of 3). That gives 1121 cycles, 414 of them primitive.

- **Lemma 1** holds on all pairs in all 1121 cycles. Its size form holds too: low elements sharing their next log2 M + 2 parity bits coincide.
- **No scale-free cap is true.** 332 of 414 primitive cycles have more than 9.4% of odd elements below 2M, and 403 have mean(M/x) > 0.0469. Examples:
  - 3x−1 cycles through 1, 5 and 17: 100%, 100% and 28.6% (mean 0.476).
  - 3x+5 cycles at 19, 23, 187 and 347: 66.7%, 100%, 11.8% and 47.1%.
- **Near-minimum visits can be adjacent:** 252 primitive cycles have two consecutive low odd elements. At the 2^71 scale, W11's integer path keeps 44 consecutive odd elements in [B, 3B).
- **Large M/|k| does not mean few low elements.** Median low fraction by M/|k|:

| M/\|k\| | Median low fraction |
|---|---|
| [0, 1) | 14% |
| [1, 3) | 46% |
| [3, 10) | 50% |
| [10, 30) | 43% |
| ≥ 30 | 26% (minimum 4.9%, at k = 29, K = 41) |

## 6. Open
1. Show that no near-balanced P/Q word satisfies the closing divisibility. One test is whether Baker-type bounds extend from "few local minima" to "few excursions above height about 4".
2. A future cap must also cover reviewer D's 70 off-line ratios that survive at 2075.
3. Reviewer D's cost gate stands: extending verification by about 14 times is the cheaper way to make N13 apply.


## Files

`cycles.py` (W10's file, checksum unchanged), `scan_wT.py`, `lowrun_cap.py`, `witnesses.py`, `survival_density.py`, `rational_controls.py`, `kcycles.py`, `run_all.sh` (all of it in about 12 minutes).
