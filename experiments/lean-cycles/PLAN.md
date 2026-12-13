# Lean plan: from a verified range to a long cycle period

Files:

- `Collatz/Cycles.lean`: every lemma below. It builds with no `sorry`, and the main theorems depend only on
  `propext`, `Classical.choice` and `Quot.sound`.
- `experiments/lean-cycles/constants.py`: exact search for the brackets and the precision needed.
- `experiments/lean-cycles/lean_certificates.py`: rechecks each numeric lemma from the same rationals.
- `experiments/lean-cycles/constants.out`: their output.
- `experiments/lean-cycles/PRIOR-ART.md`.

## In plain words

Suppose some number does not end at 1 but loops forever. Then it lies on a cycle. Each halving step
shrinks the number by a factor of 2, and each "times 3 plus 1, then halve" step grows it by a little more
than 3/2. Going once around a cycle returns to the start, so the total shrinking equals the total growth.
Write `L` for the cycle length and `K` for the number of odd steps. Then `2^L` must be just a hair
bigger than `3^K`. How big the hair is depends on how small the numbers in the cycle can be. A computer
has checked that every number below about 2.4·10^21 reaches 1, so every number on such a cycle is at least
that large. The hair is then tiny, and `L/K` must lie in an extremely narrow window just above
log₂3 = 1.58496…. Fractions that fit in so narrow a window have huge denominators. With 30-digit values
of log 2 and log 3, the Lean file proves that no fraction in the window has a numerator below
114,208,327,604. Every cycle is therefore at least that long. Stronger inputs give stronger bounds:
Hercher's computer search, a larger verified range, or N13's window count.

## Results (all proved in `Collatz/Cycles.lean`)

Each theorem assumes `2 < n`, `0 < p` and `T₁^[p] n = n`. Here `p` is any period, `K = oddCount n p`,
and the unit is u = 2^60.

| Id | Hypotheses | Conclusion | What it needs |
|---|---|---|---|
| F1 | `VerifiedBelow (2^71)` | `114208327604 ≤ p`, `72057431991 ≤ K` | (a)-(c) only, bracket A |
| F1' | `VerifiedBelow (2075·u)` (C06) | same as F1 | F1 and monotonicity |
| F2 | `VerifiedBelow (2^71)`, `HercherCor29` | `217976794617 ≤ p` (C08) | bracket A plus Hercher's K > 1.375·10^11 |
| F6 | `VerifiedBelow (3781·u)` | `217976794617 ≤ p` | bracket A and exclusion of 114208327604/72057431991 |
| F3 | `VerifiedBelow (28955·u)` | `217976794617 ≤ p` | bracket C only |
| F4 | `VerifiedBelow (28955·u)`, `N13WindowBound` | `1411629234715 ≤ p` | bracket C plus N13 sections 2-3, as a hypothesis |
| F5 | `VerifiedBelow (44247·u)` | `1411629234715 ≤ p` | bracket C and exclusion of P/Q; no counting |

**What each layer needs.**

- Every bound except F4 uses only the cycle equation, the window and one Farey bracket, which are steps
  (a)-(c) below.
- N13's windowed counting (sections 2-3) matters only for F4. There it lowers the verified range needed
  for 1,411,629,234,715 from 44,247·u (F5) to 28,955·u, a factor of 1.53.
- The bracket arguments make 28,955·u alone worth only 217,976,794,617 (F3), because the ratio P/Q
  survives the window up to 44,246.34·u.
- With today's range (2075·u), the honest bound with no computer search beyond Bařina's is
  114,208,327,604. The value 217,976,794,617 needs one of two things: Hercher's search, which works from
  1536·u, or a verified range of at least 3781·u, about 2^71.88.

## The mathematics, with exact constants

### (a) Cycle equation

For an odd `x`, `T₁ x = (3x+1)/2 = x·(3 + 1/x)/2`. For an even `x`, `T₁ x = x/2`. Take logarithms
and sum around the cycle (lemmas B1-B4):

    L ln2 - K ln3 = Σ_{odd x_i} ln(1 + 1/(3 x_i))          (exact; B4)

Every term is positive and smaller than `1/(3 x_i)` (B5). This gives `3^K < 2^L ≤ ∏(3 + 1/x_i)
≤ 3^K (1 + 1/(3m))^K`, where `m` is the least point of the cycle.

### (b) The window

Assume `VerifiedBelow X0`. Every point of a nontrivial cycle reaches 1 or has to be at least `X0`.
A periodic point that reaches 1 is 1 or 2 (A9, A10). With `K ≥ 1` (B7), the window is:

    0 < L ln2 - K ln3 < K/(3 X0)                                (B8, multiplied out: 3 X0 (L ln2 - K ln3) < K)

### (c) The Diophantine step

Take a Farey bracket `a/b < log₂3 < p/q` with `p b - a q = 1`. Any fraction strictly between has
denominator at least `b + q` (D1).

If `K < b + q`, every ratio `L/K` other than `p/q` is excluded, provided the gap certificate holds
(D2):

    q (b+q) < 3 X0 ((p (b+q) + 1) ln2 - q (b+q) ln3)      i.e. (p/q + 1/(q(b+q))) ln2 - ln3 > 1/(3 X0)

If `K ≥ b + q`, then `L ≥ a + p` whenever `(a+p-1) ln2 < (b+q) ln3` (D3).

The exact ratio gives `(L, K) = t (p, q)` (D4). That ratio is itself excluded when
`q ≤ 3 X0 (p ln2 - q ln3)` (D6), that is, when `X0` exceeds its budget `q/(3(p ln2 - q ln3))`.

The brackets used:

| Bracket | a/b | p/q | gap holds for X0 ≥ | budget of p/q |
|---|---|---|---|---|
| A | 103768467013/65470613321 | 114208327604/72057431991 | 1974.55·u | 3780.385·u |
| C | 1193652440098/753110839881 | 217976794617/137528045312 | 23711.54·u | 44246.339·u |

For bracket A, `b + q = 137528045312` and `a + p = 217976794617`. For bracket C,
`b + q = 890638885193` and `a + p = 1411629234715`.

`constants.py` independently confirms the following. In each case the reported fraction is the simplest
in the window, so no bracket choice can do better at that cutoff:

- For X0 between 2^71 and 3780·u, the least admissible fraction is 114208327604/72057431991.
- For X0 between 3781·u and 44246·u, it is 217976794617/137528045312.
- At 44247·u, it is 1411629234715/890638885193.

### (d) The four conclusions

- **F1.** Bracket A at X0 = 2^71. If `K < 137528045312`, then `(L, K) = t·(114208327604, 72057431991)`
  with `t ≥ 1`. Otherwise `L ≥ 217976794617`. Either way, `L ≥ 114208327604` and `K ≥ 72057431991`.
- **F2 (Hercher).** Assume `K ≥ 1.375·10^11`. Since `q0 = 72057431991 < 1.375·10^11 < Q = 137528045312 < 2 q0`,
  no multiple `t·q0` lies in `[1.375·10^11, Q)`. So `K ≥ Q` and `L ≥ P = 217976794617`.
- **F3, F4 (N13).** Bracket C at 28955·u. If `K < 890638885193`, then `(L, K) = t·(P, Q)` with
  `6Q < 890638885193 < 7Q`, so `t ≤ 6`. That is the case `N13WindowBound` excludes. Otherwise
  `L ≥ 1411629234715`.
- **F5 and F6** replace the counting by exclusion of the exact ratio at 44247·u and 3781·u.

### Precision and how it is certified

The brackets and exclusions need `ln 2` and `ln 3` to **29 decimal digits**. Brackets A and C alone need
26. In log₂3 form they need log₂3 to 25 digits plus Mathlib's 10-digit `log 2`.

`Cycles.lean` states 32-digit enclosures (C1-C4):

    0.69314718055994530941723212145817 < ln 2 < 0.69314718055994530941723212145818
    1.09861228866810969139524523692252 < ln 3 < 1.09861228866810969139524523692253

They are proved in these steps:

1. Mathlib's `Real.abs_log_sub_add_sum_range_le` at `x = 1/2` with 115 terms, which gives `ln 2` with
   remainder `2^-115`.
2. The same lemma at `x = 1/3` with 70 terms, which gives `ln 3 - ln 2` with remainder `3^-70/2`.
3. The partial sums are evaluated over `ℚ` by `decide +kernel`. This is the method of
   `Real.log_two_near_10` and Alick's `LogTwoThreeBounds.lean`.

Each certificate E1-E9 then follows by `linarith`. The whole file builds in about 35 s.
`lean_certificates.py` rederives each E-lemma from the same four rationals.

## Lemma tree

S, M and L give the difficulty. Everything listed is proved, so no leaf is open in this layer. A cheap
agent's useful work is now in layer G below, or in porting.

### A. Orbit facts

**A1** Uses: —. Difficulty: S. Status: proved.

```lean
lemma T₁_pos {n : ℕ} (hn : 0 < n) : 0 < T₁ n
```

**A2** Uses: A1. Difficulty: S. Status: proved.

```lean
lemma iterate_T₁_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < T₁^[k] n
```

**A0a** Uses: —. Difficulty: S. Status: proved.

```lean
lemma T₁_even {n : ℕ} (h : n % 2 = 0) : T₁ n = n / 2
```

**A0b** Uses: —. Difficulty: S. Status: proved.

```lean
lemma T₁_odd {n : ℕ} (h : n % 2 = 1) : T₁ n = (3 * n + 1) / 2
```

**A3** Uses: A0a. Difficulty: S. Status: proved.

```lean
lemma cast_T₁_even {n : ℕ} (h : n % 2 = 0) : ((T₁ n : ℕ) : ℝ) = (n : ℝ) / 2
```

**A4** Uses: A0b. Difficulty: S. Status: proved.

```lean
lemma cast_T₁_odd {n : ℕ} (h : n % 2 = 1) : ((T₁ n : ℕ) : ℝ) = (3 * (n : ℝ) + 1) / 2
```

**A5** One step of `T₁` is one or two steps of `T`. Uses: —. Difficulty: S. Status: proved.

```lean
lemma exists_iterate_T_eq_T₁ (n : ℕ) : ∃ j, 0 < j ∧ T^[j] n = T₁ n
```

**A6** The `T₁`-orbit is a subsequence of the `T`-orbit. Uses: A5. Difficulty: S. Status: proved.

```lean
lemma exists_iterate_T_eq_iterate_T₁ (k n : ℕ) : ∃ j, k ≤ j ∧ T^[j] n = T₁^[k] n
```

**A7** Uses: —. Difficulty: S. Status: proved.

```lean
lemma iterate_T_one (k : ℕ) : T^[k] 1 = 1 ∨ T^[k] 1 = 4 ∨ T^[k] 1 = 2
```

**A8** Uses: —. Difficulty: S. Status: proved.

```lean
lemma iterate_T₁_one_two (k : ℕ) :
    (T₁^[k] 1 = 1 ∨ T₁^[k] 1 = 2) ∧ (T₁^[k] 2 = 1 ∨ T₁^[k] 2 = 2)
```

**A8b** Iterating a period. Uses: —. Difficulty: S. Status: proved.

```lean
lemma iterate_mul_eq {f : ℕ → ℕ} {n p : ℕ} (h : f^[p] n = n) (t : ℕ) : f^[p * t] n = n
```

**A9** A `T₁`-periodic point that reaches 1 is 1 or 2. Uses: A6, A7, A8, A8b. Difficulty: M. Status: proved.

```lean
lemma mem_one_two_of_periodic_reachesOne {n p : ℕ} (hp : 0 < p) (hper : T₁^[p] n = n)
    (hr : ReachesOne n) : n = 1 ∨ n = 2
```

**A10** Under `VerifiedBelow X₀`, every point of a nontrivial cycle is at least `X₀`. Uses: A2, A8, A8b, A9. Difficulty: M. Status: proved.

```lean
lemma cycle_elem_ge_of_verified {X₀ n p : ℕ} (hV : VerifiedBelow X₀) (hn : 2 < n) (hp : 0 < p)
    (hper : T₁^[p] n = n) (i : ℕ) : X₀ ≤ T₁^[i] n
```

### B. Cycle identity and the window

**B1** Uses: A3. Difficulty: S. Status: proved.

```lean
lemma log_T₁_even {n : ℕ} (hn : 0 < n) (h : n % 2 = 0) :
    Real.log ((T₁ n : ℕ) : ℝ) = Real.log n - Real.log 2
```

**B2** Uses: A4. Difficulty: S. Status: proved.

```lean
lemma log_T₁_odd {n : ℕ} (hn : 0 < n) (h : n % 2 = 1) :
    Real.log ((T₁ n : ℕ) : ℝ) =
      Real.log n + Real.log 3 - Real.log 2 + Real.log (1 + 1 / (3 * (n : ℝ)))
```

**B0a** Uses: —. Difficulty: S. Status: proved.

```lean
lemma oddCount_succ (n k : ℕ) : oddCount n (k + 1) = oddCount n k + T₁^[k] n % 2
```

**B0b** Uses: —. Difficulty: S. Status: proved.

```lean
lemma corr_succ (n k : ℕ) : corr n (k + 1) = corr n k +
    (if T₁^[k] n % 2 = 1 then Real.log (1 + 1 / (3 * ((T₁^[k] n : ℕ) : ℝ))) else 0)
```

**B3** `log` along the orbit. Uses: A2, B0a, B0b, B1, B2. Difficulty: M. Status: proved.

```lean
lemma log_iterate_T₁ {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Real.log ((T₁^[k] n : ℕ) : ℝ) =
      Real.log n + (oddCount n k : ℝ) * Real.log 3 - (k : ℝ) * Real.log 2 + corr n k
```

**B4** **Cycle identity**: `L log 2 - K log 3 = ∑ log (1 + 1/(3 x_i))`. Uses: B3. Difficulty: S. Status: proved.

```lean
theorem cycle_log_identity {n p : ℕ} (hn : 0 < n) (hper : T₁^[p] n = n) :
    (p : ℝ) * Real.log 2 - (oddCount n p : ℝ) * Real.log 3 = corr n p
```

**B5** Each correction term is positive and below `1/(3 X₀)`. Uses: — (Mathlib Real.log_lt_sub_one_of_pos). Difficulty: S. Status: proved.

```lean
lemma log_one_add_inv_three_mul_bounds {x X₀ : ℝ} (hX₀ : 0 < X₀) (hx : X₀ ≤ x) :
    0 < Real.log (1 + 1 / (3 * x)) ∧ Real.log (1 + 1 / (3 * x)) < 1 / (3 * X₀)
```

**B6** Summing [B5] over the odd points: `0 < corr < K / (3 X₀)` when `K > 0`. Uses: B5. Difficulty: M. Status: proved.

```lean
lemma corr_bounds {n p X₀ : ℕ} (hX₀ : 0 < X₀) (hge : ∀ i, X₀ ≤ T₁^[i] n)
    (hK : 0 < oddCount n p) :
    0 < corr n p ∧ 3 * (X₀ : ℝ) * corr n p < oddCount n p
```

**B7** A positive cycle has an odd point. Uses: B4. Difficulty: S. Status: proved.

```lean
lemma oddCount_pos {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (hper : T₁^[p] n = n) :
    0 < oddCount n p
```

**B8** **The window.** Under `VerifiedBelow X₀`, a nontrivial cycle has `0 < L log 2 - K log 3` and `3 X₀ (L log 2 - K log 3) < K`. Uses: A10, B4, B6, B7. Difficulty: S. Status: proved.

```lean
theorem cycle_window {X₀ n p : ℕ} (hX₀ : 0 < X₀) (hV : VerifiedBelow X₀) (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) :
    0 < oddCount n p ∧ 0 < (p : ℝ) * Real.log 2 - (oddCount n p : ℝ) * Real.log 3 ∧
      3 * (X₀ : ℝ) * ((p : ℝ) * Real.log 2 - (oddCount n p : ℝ) * Real.log 3) <
        oddCount n p
```

### C. Enclosures of log 2 and log 3

**C0a** Uses: —. Difficulty: S. Status: proved.

```lean
lemma logSum_cast (x : ℚ) (n : ℕ) :
    ((logSum x n : ℚ) : ℝ) = ∑ i ∈ range n, (x : ℝ) ^ (i + 1) / ((i : ℝ) + 1)
```

**C0b** Mathlib tail bound at `x = 1/2`. Uses: C0a, Mathlib Real.abs_log_sub_add_sum_range_le. Difficulty: S. Status: proved.

```lean
lemma log_two_near (n : ℕ) : |Real.log 2 - ((logSum (1 / 2) n : ℚ) : ℝ)| ≤ (1 / 2 : ℝ) ^ n
```

**C0c** Mathlib tail bound at `x = 1/3`. Uses: C0a, same. Difficulty: S. Status: proved.

```lean
lemma log_three_sub_log_two_near (n : ℕ) :
    |Real.log 3 - Real.log 2 - ((logSum (1 / 3) n : ℚ) : ℝ)| ≤ (1 / 3 : ℝ) ^ n / 2
```

**C1** Uses: C0b, decide +kernel. Difficulty: S. Status: proved.

```lean
lemma log_two_gt : (69314718055994530941723212145817 / 10 ^ 32 : ℝ) < Real.log 2
```

**C2** Uses: C0b. Difficulty: S. Status: proved.

```lean
lemma log_two_lt : Real.log 2 < (69314718055994530941723212145818 / 10 ^ 32 : ℝ)
```

**C3** Uses: C0b, C0c. Difficulty: S. Status: proved.

```lean
lemma log_three_gt : (109861228866810969139524523692252 / 10 ^ 32 : ℝ) < Real.log 3
```

**C4** Uses: C0b, C0c. Difficulty: S. Status: proved.

```lean
lemma log_three_lt : Real.log 3 < (109861228866810969139524523692253 / 10 ^ 32 : ℝ)
```

### D. Farey step (no constants)

**D1** Farey neighbours: a fraction strictly between `a/b < p/q` (`p b = a q + 1`) has denominator at least `b + q`. Uses: —. Difficulty: S. Status: proved.

```lean
lemma farey_den_bound {a b p q K L : ℕ} (hdet : p * b = a * q + 1) (h1 : a * K < b * L)
    (h2 : L * q < p * K) : b + q ≤ K
```

**D2** Inside the bracket, below denominator `b + q` the only ratio left is `p/q`. Uses: D1. Difficulty: M. Status: proved.

```lean
theorem ratio_eq_of_bracket {a b p q K L X₀ : ℕ} (hX₀ : 0 < X₀) (hb : 0 < b) (hq : 0 < q)
    (hdet : p * b = a * q + 1)
    (hleft : (a : ℝ) * Real.log 2 < b * Real.log 3)
    (hgap : (q : ℝ) * (b + q) <
      3 * X₀ * (((p : ℝ) * (b + q) + 1) * Real.log 2 - q * (b + q) * Real.log 3))
    (hK : 0 < K) (hKlt : K < b + q)
    (hpos : 0 < (L : ℝ) * Real.log 2 - K * Real.log 3)
    (hlt : 3 * (X₀ : ℝ) * ((L : ℝ) * Real.log 2 - K * Real.log 3) < K) :
    L * q = p * K
```

**D3** Beyond the bracket: `K ≥ b + q` forces `L ≥ a + p`. Uses: —. Difficulty: S. Status: proved.

```lean
lemma le_of_far {a b p q K L : ℕ} (hKge : b + q ≤ K)
    (hpos : 0 < (L : ℝ) * Real.log 2 - K * Real.log 3)
    (hfar : ((a : ℝ) + p - 1) * Real.log 2 < (b + q) * Real.log 3) : a + p ≤ L
```

**D4** Uses: —. Difficulty: S. Status: proved.

```lean
lemma exists_eq_mul_of_coprime {p q K L : ℕ} (hp : 0 < p) (hcop : Nat.Coprime p q)
    (h : L * q = p * K) : ∃ t, L = t * p ∧ K = t * q
```

**D4b** Uses: —. Difficulty: S. Status: proved.

```lean
lemma coprime_of_det {a b p q : ℕ} (hdet : p * b = a * q + 1) : Nat.Coprime p q
```

**D5** **Bracket dichotomy.** Either `(L, K) = t (p, q)` with `K < b + q`, or `K ≥ b + q` and `L ≥ a + p`. Uses: D2, D3, D4, D4b. Difficulty: S. Status: proved.

```lean
theorem bracket_dichotomy {a b p q K L X₀ : ℕ} (hX₀ : 0 < X₀) (hb : 0 < b) (hp : 0 < p)
    (hq : 0 < q) (hdet : p * b = a * q + 1)
    (hleft : (a : ℝ) * Real.log 2 < b * Real.log 3)
    (hgap : (q : ℝ) * (b + q) <
      3 * X₀ * (((p : ℝ) * (b + q) + 1) * Real.log 2 - q * (b + q) * Real.log 3))
    (hfar : ((a : ℝ) + p - 1) * Real.log 2 < (b + q) * Real.log 3)
    (hK : 0 < K) (hpos : 0 < (L : ℝ) * Real.log 2 - K * Real.log 3)
    (hlt : 3 * (X₀ : ℝ) * ((L : ℝ) * Real.log 2 - K * Real.log 3) < K) :
    (∃ t, 0 < t ∧ L = t * p ∧ K = t * q ∧ K < b + q) ∨ (b + q ≤ K ∧ a + p ≤ L)
```

**D6** The exact ratio `p/q` is excluded once `q ≤ 3 X₀ (p log 2 - q log 3)`. Uses: —. Difficulty: S. Status: proved.

```lean
lemma not_exact_ratio {p q K L t X₀ : ℕ} (hL : L = t * p) (hKt : K = t * q)
    (hexcl : (q : ℝ) ≤ 3 * X₀ * ((p : ℝ) * Real.log 2 - q * Real.log 3))
    (hlt : 3 * (X₀ : ℝ) * ((L : ℝ) * Real.log 2 - K * Real.log 3) < K) : False
```

### E. Numeric certificates

**E1** Uses: C2, C3. Difficulty: S. Status: proved.

```lean
lemma certA_left : (103768467013 : ℝ) * Real.log 2 < 65470613321 * Real.log 3
```

**E2** Uses: C1, C4. Difficulty: S. Status: proved.

```lean
lemma certA_gap : (72057431991 : ℝ) * (65470613321 + 72057431991) <
    3 * 2 ^ 71 * ((114208327604 * (65470613321 + 72057431991) + 1) * Real.log 2 -
      72057431991 * (65470613321 + 72057431991) * Real.log 3)
```

**E3** Uses: C2, C3. Difficulty: S. Status: proved.

```lean
lemma certA_far : ((103768467013 : ℝ) + 114208327604 - 1) * Real.log 2 <
    (65470613321 + 72057431991) * Real.log 3
```

**E4** Uses: C2, C3. Difficulty: S. Status: proved.

```lean
lemma certC_left : (1193652440098 : ℝ) * Real.log 2 < 753110839881 * Real.log 3
```

**E5** At `X₀ = 28955·2^60` (also covers every larger `X₀`, see [E7]). Uses: C1, C4. Difficulty: S. Status: proved.

```lean
lemma certC_gap : (137528045312 : ℝ) * (753110839881 + 137528045312) <
    3 * (28955 * 2 ^ 60) * ((217976794617 * (753110839881 + 137528045312) + 1) * Real.log 2 -
      137528045312 * (753110839881 + 137528045312) * Real.log 3)
```

**E6** Uses: C2, C3. Difficulty: S. Status: proved.

```lean
lemma certC_far : ((1193652440098 : ℝ) + 217976794617 - 1) * Real.log 2 <
    (753110839881 + 137528045312) * Real.log 3
```

**E7** Bracket C at `X₀ = 44247·2^60`. Uses: C1, C4. Difficulty: S. Status: proved.

```lean
lemma certD_gap : (137528045312 : ℝ) * (753110839881 + 137528045312) <
    3 * (44247 * 2 ^ 60) * ((217976794617 * (753110839881 + 137528045312) + 1) * Real.log 2 -
      137528045312 * (753110839881 + 137528045312) * Real.log 3)
```

**E8** At `X₀ = 44247·2^60` the ratio 217976794617/137528045312 itself is excluded (its budget is 44246.34·2^60). Uses: C1, C4. Difficulty: S. Status: proved.

```lean
lemma certD_excl : (137528045312 : ℝ) ≤
    3 * (44247 * 2 ^ 60) * (217976794617 * Real.log 2 - 137528045312 * Real.log 3)
```

**E9** At `X₀ = 3781·2^60` the ratio 114208327604/72057431991 itself is excluded (its budget is 3780.39·2^60). Uses: C1, C4. Difficulty: S. Status: proved.

```lean
lemma certA_excl : (72057431991 : ℝ) ≤
    3 * (3781 * 2 ^ 60) * (114208327604 * Real.log 2 - 72057431991 * Real.log 3)
```

### F. Main theorems

**F1** **No computer search beyond the verified range** (Bařina's published `2^71`): period at least 114,208,327,604 and at least 72,057,431,991 odd points. Uses: B8, D5, E1-E3. Difficulty: S. Status: proved.

```lean
theorem period_ge_of_verified_2pow71 (hV : VerifiedBelow (2 ^ 71)) {n p : ℕ} (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) :
    114208327604 ≤ p ∧ 72057431991 ≤ oddCount n p
```

**F1'** The same from the project's recorded range `2075·2^60` (claim C06). Uses: F0, F1. Difficulty: S. Status: proved.

```lean
theorem period_ge_of_verified_2075 (hV : VerifiedBelow (2075 * 2 ^ 60)) {n p : ℕ} (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) :
    114208327604 ≤ p ∧ 72057431991 ≤ oddCount n p
```

**F2** With Hercher's Corollary 29 as a hypothesis (claim C08): period at least 217,976,794,617. Uses: B8, D5, E1-E3, hypothesis HercherCor29. Difficulty: S. Status: proved.

```lean
theorem period_ge_of_hercher (hV : VerifiedBelow (2 ^ 71)) (hH : HercherCor29) {n p : ℕ}
    (hn : 2 < n) (hp : 0 < p) (hper : T₁^[p] n = n) : 217976794617 ≤ p
```

**F3** A verified range of `28955·2^60` alone gives period at least 217,976,794,617. Uses: B8, D5, E4-E6. Difficulty: S. Status: proved.

```lean
theorem period_ge_of_verified_28955 (hV : VerifiedBelow (28955 * 2 ^ 60)) {n p : ℕ} (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) : 217976794617 ≤ p
```

**F4** N13's conditional bound: `VerifiedBelow (28955·2^60)` and the window count give period at least 1,411,629,234,715. Uses: A10, B8, D5, E4-E6, hypothesis N13WindowBound. Difficulty: S. Status: proved.

```lean
theorem period_ge_of_N13 (hV : VerifiedBelow (28955 * 2 ^ 60)) (hN : N13WindowBound) {n p : ℕ}
    (hn : 2 < n) (hp : 0 < p) (hper : T₁^[p] n = n) : 1411629234715 ≤ p
```

**F5** Without any counting, a verified range of `44247·2^60` gives period at least 1,411,629,234,715 (N13's count buys the factor 44247/28955 ≈ 1.53 in the cutoff). Uses: B8, D5, D6, E4, E6-E8. Difficulty: S. Status: proved.

```lean
theorem period_ge_of_verified_44247 (hV : VerifiedBelow (44247 * 2 ^ 60)) {n p : ℕ} (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) : 1411629234715 ≤ p
```

**F6** Without Hercher's search, a verified range of `3781·2^60` (about `2^71.88`) already gives period at least 217,976,794,617; Hercher's Corollary 29 reaches the same from `1536·2^60` with a search. Uses: F0, B8, D5, D6, E1-E3, E9. Difficulty: S. Status: proved.

```lean
theorem period_ge_of_verified_3781 (hV : VerifiedBelow (3781 * 2 ^ 60)) {n p : ℕ} (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) : 217976794617 ≤ p
```


Definitions in the file:

- `oddCount n L := ∑ i ∈ range L, T₁^[i] n % 2`;
- `corr n L := ∑ i ∈ range L, if T₁^[i] n % 2 = 1 then log (1 + 1/(3 T₁^[i] n)) else 0`;
- `logSum x n := ∑_{i<n} x^(i+1)/(i+1)`, computable over `ℚ`;
- `HercherCor29 : Prop := ∀ n p, 2 < n → 0 < p → T₁^[p] n = n → 137500000000 ≤ oddCount n p`;
- `N13WindowBound : Prop := ∀ n p t, 2 < n → 0 < p → T₁^[p] n = n → 0 < t → t ≤ 6 → p = t * 217976794617 → oddCount n p = t * 137528045312 → ∃ i, T₁^[i] n < 28955 * 2 ^ 60`.

## Layer G (not in the file): proving `N13WindowBound` (N13 sections 2-3)

This is the only open subtree. It upgrades F4 from conditional to unconditional, given
`VerifiedBelow (28955·u)`. That verified range is 14 times today's, and F5 shows that 44247·u gives the
same bound with no counting. **Recommendation: low priority.**

Below is a draft decomposition. These statements are sketches and have not been compiled.

1. **G1 (M) Odd-point recurrence.** Define `oddIdx n k := Nat.nth (fun i => T₁^[i] n % 2 = 1) k`,
   `x k := T₁^[oddIdx n k] n` and `a k := oddIdx n (k+1) - oddIdx n k`. The lemma is
   `2 ^ a k * x (k+1) = 3 * x k + 1` and `1 ≤ a k`. A cheap agent can do it.
2. **G2 (M) Height formula.** With `M = x 0` the cycle minimum and `D = L ln2 - K ln3`:
   `|log₂(x k / M) - (k L/K - ∑_{j<k} a j)| ≤ D / ln 2`. This follows from B3-type telescoping. A
   cheap agent can do it.
3. **G3 (M) Grid heights.** Assume `L = tP`, `K = tQ` and set `E = D/ln2`. Then
   `h k := ⌊k P/Q + E⌋ - ∑_{j<k} a j` is `≥ 0`, and `h k + r k - 2E ≤ log₂(x k/M) ≤ h k + r k` with
   `r k = fract(k P/Q + E)`.
4. **G4 (L) Riemann-sum bound.**
   `(1/K) ∑ M/x k ≤ e^{2D} (1/(2 ln2) + 1/Q - U)`, where `U = mean of 2^{-r k}(1 - 2^{-h k})`. It needs
   `{k P mod Q}` to be a permutation (`gcd(P,Q) = 1`) and a left Riemann sum for `2^{-r}`.
5. **G5 (M) Residue uniqueness.** A fixed exponent word of length 44 with sum `s` determines `x k`
   modulo `2^(s+1)`. This is Terras-type; compare `Collatz/Parity.lean`. A cheap agent can do it.
6. **G6 (L) Window-count certificate.** Port `window_deficit` from `cycles.py` (W10) to Lean. Prove it
   sound against G5 and the cost rule `c_j ≤ 16 u_{i+j}`, and evaluate it to `565835263630` by
   `decide +kernel`. The kernel runtime is unknown: measure a 5-transition case first, as the unit test
   `test_window_count_matches_direct_valuation_words` does.
7. **G7 (S) Mean loss.** `70 K ≤ (280 + 16·44) K U + 565835263630` gives `U > 0.06695`. Pure
   arithmetic; a cheap agent can do it.
8. **G8 (M) Assembly.** `M < Q/(3δ)·mean(M/x) < 28955·u` proves `N13WindowBound`. It uses
   `e^{2D} ≤ 1/(1 - 12δ)` and `ln(1+v) < v`.

## Checking

    lake build                                    # Collatz (now imports Collatz.Cycles); about 35 s
    python3 experiments/lean-cycles/constants.py
    python3 experiments/lean-cycles/lean_certificates.py
