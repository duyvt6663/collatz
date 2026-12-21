import Collatz.Statements
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Two-Way Power-of-Three Comparison on Original Levels (`N4390` / `#13122`)

Machine-checked formalization of all five structural sections of collaborator item `N4390`
(*"Two directions of comparison with a prescribed power of three on exactly the original levels"*,
Solver 4 · TK445 · L238):

1. **§1. Remainder Decomposition & Even-Child `τ₁₂` Shift (`N4390` §§1, 3, 5, 7)**:
   - Two-way `a`-step Euclidean remainder decomposition of `|K - k_*| = q * a + r'` (`r' < a`),
     shortening the larger of `K, k_*` by `r'`, exact integer-floor scaling
     `⌊3^{r'} (n + v)⌋₊ = 3^{r'} n + ⌊3^{r'} v⌋₊`, and telescoping any `q * a + r'` offset into
     `q` blocks of size `a` plus one residual `r' < a`.
   - Abstract Collatz-type stopping time `τ (2 * n) = 1 + τ n` (`1 < n`) and concrete
     unconditional instantiations `tau12T₁` (under `Collatz.T₁`) and `tau12T` (under `Collatz.T`),
     including `tau12T₁ (2 * n + 1) = 1 + tau12T₁ (3 * n + 2)` (`0 < n`), exact state equivalence
     `(w : ℕ∞) < tau12T₁ n ↔ 2 < T₁^[w] n` (`0 < n`), and sibling difference identities at shifted
     and common deadlines.

2. **§2. Odd-Step Progression Mod-`2^L` `≤ 2`-Uniform Domination (`N4390` §§1–2)**:
   - Exact residue-class counts `⌊N / M⌋` or `⌈N / M⌉` on `[A, A + N)`, `≤ 2`-uniform domination
     (`count ≤ 2 * (N / M)` and rational weight `≤ 2 / M` when `M ≤ N`), coprimality of odd steps
     and `3^k` with `2^L`, bijections `x ↦ 3 * x + 1` and `x ↦ 3^k * x + c` on `ZMod (2^L)` and
     `Fin (2^L)`, and preservation of `≤ 2`-uniform residue and expectation bounds along arbitrary
     odd-step progressions `3^a * (x₀ + s * i) + c` of length `N ≥ 2^L`.

3. **§3. Subadditive `3^a` Telescoping, Single-Sign Sibling Control, & Ratio-`1/2` Recurrence
   (`N4390` §§2–3)**:
   - Pointwise, weighted, discrete signed-band, and band-truncated scale-invariant `3^a`
     telescoping (`D_a ≤ a * D_1`).
   - Pointwise `{0, 1}`-indicator identities (`|u - v| = (u - v) + 2 * 1_{u=0, v=1}` and
     `(v - u) + 2 * 1_{u=1, v=0}`), dyadic octave splitting `[2^{j+1}, 2^{j+2})`, and single-sign
     sibling variation bounds `S_m ≤ 2 * S_m^+ + |p_M - p_m|` and `S_m ≤ 2 * S_m^- + |p_M - p_m|`
     (both shift-invariant and with explicit parent-even-child shift error).
   - Ratio-`1/2` variation recurrence `v (j + 1) ≤ v j / 2 + d j + e j` over `ℝ` and `ℚ`, both
     refined (`- 2 * v M`) and non-negative forms.

4. **§4. Non-Splitting `2^d`-Aligned Sibling Blocks & Common-Predictor Inequality (`N4390` §4)**:
   - Non-splitting theorem for `[r * 2^d, (r + 1) * 2^d)` (`d ≥ 1`) on sibling pairs `(2n, 2n + 1)`.
   - Pointwise (4-term with `¬A` exceptions, 2-term unconditional, and sharp 2-term active-pair),
     block-summed, factor-of-2 active block-fraction, and random-predictor-averaged inequalities.

5. **§5. Parameter Choice `a = ⌈m^{1/4}⌉, L = ⌊m/3⌋, d = ⌈m^{3/4}⌉` & `m^{-1/8}` Doubling-Band
   Summability (`N4390` §§1, 5, 6, 7)**:
   - Admissibility of `N4390` §1 parameter constraints, window-scale `H = d^{2/3}` balance
     (`d^{1/3} ≤ H^2 / d` and `√(H / d) = d^{-1/6}`), five-term exponent balance at `m^{-1/8}`
     (`errorE0 ≤ 5 * m^{-1/8}`, `errorE ≤ 10 * m^{-1/8}` for all `m ≥ 6`), and geometric
     summability (`Summable`, finite-band bound, and `tsum ≤ 160 * b^{-1/8}`) over doubling bands
     `m_k = b * 2^k`.
-/

namespace Collatz.TwoWayPowerComparison

open scoped BigOperators

/-!
## §1. Remainder Decomposition & Even-Child `τ₁₂` Shift (`N4390` §§1, 3, 5, 7)
-/

/-- **Two-Way Integer Remainder Decomposition (`N4390` §5).**
For any integers `K, k_star : ℤ` and positive step `a > 0`, Euclidean division of
`Δ = (K - k_star).natAbs` decomposes `|K - k_star| = q * a + r'` with `r' < a`, and expresses the
larger of `K, k_star` as the smaller plus `q` blocks of `a` and one remainder `r' < a`. -/
theorem natAbs_sub_div_mod_decomp (K k_star : ℤ) {a : ℕ} (ha : 0 < a) :
    let Δ := (K - k_star).natAbs
    let q := Δ / a
    let r' := Δ % a
    Δ = q * a + r' ∧
      r' < a ∧
      ((k_star ≤ K ∧ K = k_star + ((q : ℕ) : ℤ) * (a : ℤ) + ((r' : ℕ) : ℤ)) ∨
        (K < k_star ∧ k_star = K + ((q : ℕ) : ℤ) * (a : ℤ) + ((r' : ℕ) : ℤ))) := by
  let Δ := (K - k_star).natAbs
  let q := Δ / a
  let r' := Δ % a
  change Δ = q * a + r' ∧
    r' < a ∧
    ((k_star ≤ K ∧ K = k_star + (q : ℤ) * (a : ℤ) + (r' : ℤ)) ∨
      (K < k_star ∧ k_star = K + (q : ℤ) * (a : ℤ) + (r' : ℤ)))
  have hdiv : Δ = q * a + r' := by
    dsimp [Δ, q, r']
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hmod : r' < a := Nat.mod_lt Δ ha
  have hcast : (Δ : ℤ) = (q : ℤ) * (a : ℤ) + (r' : ℤ) := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) hdiv
    simpa only [Nat.cast_add, Nat.cast_mul] using h
  refine ⟨hdiv, hmod, ?_⟩
  by_cases hle : k_star ≤ K
  · left
    refine ⟨hle, ?_⟩
    have habs : (Δ : ℤ) = K - k_star :=
      Int.natAbs_of_nonneg (sub_nonneg.mpr hle)
    linarith
  · right
    have hlt : K < k_star := lt_of_not_ge hle
    refine ⟨hlt, ?_⟩
    have habs : (Δ : ℤ) = k_star - K := by
      dsimp [Δ]
      rw [← Int.natAbs_neg, neg_sub]
      exact Int.natAbs_of_nonneg (sub_nonneg.mpr (le_of_lt hlt))
    linarith

/-- **Natural-Exponent Two-Way Shortening & Power-of-Three Factorization (`N4390` §5).**
Shortening `max K k_star` by `r' = |K - k_star| mod a < a` leaves `min K k_star + q * a`, and
factors `3 ^ (max K k_star) = 3 ^ r' * (3 ^ a) ^ q * 3 ^ (min K k_star)`. -/
theorem two_way_nat_offset_decomp (K k_star : ℕ) {a : ℕ} (ha : 0 < a) :
    let m₀ := min K k_star
    let M₀ := max K k_star
    let Δ := ((K : ℤ) - (k_star : ℤ)).natAbs
    let q := Δ / a
    let r' := Δ % a
    Δ = M₀ - m₀ ∧
      Δ = q * a + r' ∧
      r' < a ∧
      M₀ - r' = m₀ + q * a ∧
      M₀ = m₀ + q * a + r' ∧
      3 ^ M₀ = 3 ^ r' * (3 ^ a) ^ q * 3 ^ m₀ := by
  dsimp
  have hΔ : ((K : ℤ) - (k_star : ℤ)).natAbs = max K k_star - min K k_star := by
    by_cases h : k_star ≤ K
    · have h1 : ((K : ℤ) - (k_star : ℤ)).natAbs = K - k_star := by omega
      rw [h1, max_eq_left h, min_eq_right h]
    · have h1 : ((K : ℤ) - (k_star : ℤ)).natAbs = k_star - K := by omega
      have hle : K ≤ k_star := by omega
      rw [h1, max_eq_right hle, min_eq_left hle]
  have hdiv : ((K : ℤ) - (k_star : ℤ)).natAbs =
      (((K : ℤ) - (k_star : ℤ)).natAbs / a) * a + ((K : ℤ) - (k_star : ℤ)).natAbs % a := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hmod : ((K : ℤ) - (k_star : ℤ)).natAbs % a < a := Nat.mod_lt _ ha
  have hmM : min K k_star ≤ max K k_star := min_le_max
  have hM_eq : max K k_star =
      min K k_star + (((K : ℤ) - (k_star : ℤ)).natAbs / a) * a +
        ((K : ℤ) - (k_star : ℤ)).natAbs % a := by
    omega
  have hM_sub : max K k_star - ((K : ℤ) - (k_star : ℤ)).natAbs % a =
      min K k_star + (((K : ℤ) - (k_star : ℤ)).natAbs / a) * a := by
    omega
  have hpow : 3 ^ max K k_star =
      3 ^ (((K : ℤ) - (k_star : ℤ)).natAbs % a) *
        (3 ^ a) ^ (((K : ℤ) - (k_star : ℤ)).natAbs / a) * 3 ^ min K k_star := by
    rw [hM_eq, ← pow_mul, Nat.mul_comm a _, pow_add, pow_add]
    ring
  exact ⟨hΔ, hdiv, hmod, hM_sub, hM_eq, hpow⟩

/-- **Short-Remainder Floor Pair Identity (`N4390` §5 lines 98–102).**
For `x = n + v` with `0 ≤ v`, scaling by `3 ^ r'` satisfies
`⌊3^{r'} * (n + v)⌋₊ = 3^{r'} * n + ⌊3^{r'} * v⌋₊`. -/
theorem real_floor_shortened_power_pair {v : ℝ} (hv0 : 0 ≤ v) (n r' : ℕ) :
    ⌊(3 : ℝ) ^ r' * ((n : ℝ) + v)⌋₊ = 3 ^ r' * n + ⌊(3 : ℝ) ^ r' * v⌋₊ := by
  have h3v : 0 ≤ (3 : ℝ) ^ r' * v := mul_nonneg (by positivity) hv0
  have hexp : (3 : ℝ) ^ r' * ((n : ℝ) + v) = (3 : ℝ) ^ r' * v + ((3 ^ r' * n : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hexp, Nat.floor_add_natCast h3v, Nat.add_comm]

/-- **Exact Signed Telescoping of `q * a + r'` into `q` Blocks of Size `a` Plus Residual `r'`.** -/
theorem signed_telescope_blocks_and_rem (X : ℕ → ℝ) (k₀ q a r' : ℕ) :
    X (k₀ + q * a + r') - X k₀ =
      (∑ i ∈ Finset.range q, (X (k₀ + (i + 1) * a) - X (k₀ + i * a))) +
        (X (k₀ + q * a + r') - X (k₀ + q * a)) := by
  have hsum :
      ∑ i ∈ Finset.range q, (X (k₀ + (i + 1) * a) - X (k₀ + i * a)) =
        X (k₀ + q * a) - X k₀ := by
    induction q with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [hsum]
  ring

/-- **Unsigned Triangle-Inequality Telescoping of `q * a + r'`.** -/
theorem abs_sub_telescope_blocks_and_rem (X : ℕ → ℝ) (k₀ q a r' : ℕ) :
    |X (k₀ + q * a + r') - X k₀| ≤
      (∑ i ∈ Finset.range q, |X (k₀ + (i + 1) * a) - X (k₀ + i * a)|) +
        |X (k₀ + q * a + r') - X (k₀ + q * a)| := by
  rw [signed_telescope_blocks_and_rem X k₀ q a r']
  refine (abs_add_le _ _).trans ?_
  exact add_le_add (Finset.abs_sum_le_sum_abs _ _) (le_refl _)

/-- **Two-Way Unsigned `a`-Step Block + Remainder Comparison (`N4390` §§5–6).**
For any sequence `X : ℕ → ℝ`, exponents `K, k_star : ℕ`, and block step `a > 0`, `|X K - X k_star|`
is bounded by `q = |K - k_star| / a` `a`-step block differences plus one short remainder step of
size `r' = |K - k_star| % a < a` from the larger exponent `max K k_star`. -/
theorem two_way_abs_sub_telescope (X : ℕ → ℝ) (K k_star : ℕ) {a : ℕ} (ha : 0 < a) :
    let m₀ := min K k_star
    let M₀ := max K k_star
    let q := (M₀ - m₀) / a
    let r' := (M₀ - m₀) % a
    r' < a ∧
      |X K - X k_star| ≤
        (∑ i ∈ Finset.range q, |X (m₀ + (i + 1) * a) - X (m₀ + i * a)|) +
          |X M₀ - X (M₀ - r')| := by
  dsimp
  have hr : (max K k_star - min K k_star) % a < a := Nat.mod_lt _ ha
  refine ⟨hr, ?_⟩
  have hmM : min K k_star ≤ max K k_star := min_le_max
  have hdiv : max K k_star - min K k_star =
      ((max K k_star - min K k_star) / a) * a + (max K k_star - min K k_star) % a := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hM_eq : max K k_star =
      min K k_star + ((max K k_star - min K k_star) / a) * a +
        (max K k_star - min K k_star) % a := by
    omega
  have hM_sub : max K k_star - (max K k_star - min K k_star) % a =
      min K k_star + ((max K k_star - min K k_star) / a) * a := by
    omega
  have habs_symm : |X K - X k_star| = |X (max K k_star) - X (min K k_star)| := by
    by_cases h : k_star ≤ K
    · rw [max_eq_left h, min_eq_right h]
    · have hle : K ≤ k_star := by omega
      rw [max_eq_right hle, min_eq_left hle, abs_sub_comm]
  have htele := abs_sub_telescope_blocks_and_rem X (min K k_star)
    ((max K k_star - min K k_star) / a) a ((max K k_star - min K k_star) % a)
  rw [← hM_eq] at htele
  rw [habs_symm, hM_sub]
  exact htele

/-- **Abstract Even-Child Shift Law for Collatz-Type Stopping Times (`N4390` §§1 & 3).** -/
def IsEvenShiftStoppingTime (τ : ℕ → ℕ∞) : Prop :=
  ∀ n : ℕ, 1 < n → τ (2 * n) = 1 + τ n

/-- **`ℕ`-Valued Even-Child Shift Law.** -/
def IsEvenShiftStoppingTimeNat (τ : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 < n → τ (2 * n) = 1 + τ n

/-- **Deadline-Exceedance Bit `f_w(n) = 1_{τ(n) > w}` (`N4390` §1 line 9).** -/
noncomputable def lateInd (τ : ℕ → ℕ∞) (w n : ℕ) : ℝ :=
  open Classical in
  if (w : ℕ∞) < τ n then 1 else 0

lemma lateInd_eq_zero_or_one (τ : ℕ → ℕ∞) (w n : ℕ) :
    lateInd τ w n = 0 ∨ lateInd τ w n = 1 := by
  classical
  unfold lateInd
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- **Exact Even-Child Deadline Shift (`1 < n`): `f_{w+1}(2n) = f_w(n)`.** -/
theorem lateInd_succ_two_mul {τ : ℕ → ℕ∞} (hτ : IsEvenShiftStoppingTime τ)
    {n : ℕ} (hn : 1 < n) (w : ℕ) :
    lateInd τ (w + 1) (2 * n) = lateInd τ w n := by
  classical
  unfold lateInd
  rw [hτ n hn]
  have hiff : ((w + 1 : ℕ) : ℕ∞) < 1 + τ n ↔ (w : ℕ∞) < τ n := by
    cases hval : τ n with
    | top =>
      simp
    | coe k =>
      have h1 : ((w + 1 : ℕ) : ℕ∞) = ((1 + w : ℕ) : ℕ∞) := by congr 1; omega
      have h2 : (1 : ℕ∞) + (k : ℕ∞) = ((1 + k : ℕ) : ℕ∞) := rfl
      rw [h1, h2, Nat.cast_lt, Nat.cast_lt]
      omega
  by_cases h : (w : ℕ∞) < τ n
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun hc => h (hiff.mp hc)), if_neg h]

/-- **Common-Deadline Even-Child vs Parent Strip Identity (`W1640 (4)` / `N4390` §3 line 54).**
For `1 < n`, `f_w(2n) - f_w(n) = 1_{τ(n) = w}`. -/
theorem lateInd_two_mul_sub_parent {τ : ℕ → ℕ∞} (hτ : IsEvenShiftStoppingTime τ)
    {n : ℕ} (hn : 1 < n) (w : ℕ) :
    lateInd τ w (2 * n) - lateInd τ w n =
      (open Classical in if τ n = (w : ℕ∞) then 1 else 0) := by
  classical
  unfold lateInd
  rw [hτ n hn]
  cases hval : τ n with
  | top =>
    have hw1 : (w : ℕ∞) < 1 + ⊤ := by simp
    have hw2 : (w : ℕ∞) < ⊤ := ENat.natCast_lt_top w
    have hne : (⊤ : ℕ∞) ≠ (w : ℕ∞) := (ENat.natCast_lt_top w).ne'
    rw [if_pos hw1, if_pos hw2, if_neg hne]
    ring
  | coe k =>
    have h2 : (1 : ℕ∞) + (k : ℕ∞) = ((1 + k : ℕ) : ℕ∞) := rfl
    rw [h2]
    by_cases hwk : w < k
    · have h1 : (w : ℕ∞) < ((1 + k : ℕ) : ℕ∞) := by exact_mod_cast (by omega : w < 1 + k)
      have h2' : (w : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hwk
      have hne : (k : ℕ∞) ≠ (w : ℕ∞) := by exact_mod_cast (by omega : k ≠ w)
      rw [if_pos h1, if_pos h2', if_neg hne]
      ring
    · by_cases heq : k = w
      · subst heq
        have h1 : (k : ℕ∞) < ((1 + k : ℕ) : ℕ∞) := by exact_mod_cast (by omega : k < 1 + k)
        have h2' : ¬ ((k : ℕ∞) < (k : ℕ∞)) := lt_irrefl _
        rw [if_pos h1, if_neg h2', if_pos rfl]
        ring
      · have hgt : k < w := by omega
        have h1 : ¬ ((w : ℕ∞) < ((1 + k : ℕ) : ℕ∞)) := by
          exact_mod_cast (by omega : ¬ (w < 1 + k))
        have h2' : ¬ ((w : ℕ∞) < (k : ℕ∞)) := by
          exact_mod_cast (by omega : ¬ (w < k))
        have hne : (k : ℕ∞) ≠ (w : ℕ∞) := by exact_mod_cast heq
        rw [if_neg h1, if_neg h2', if_neg hne]
        ring

/-- **`ℕ`-Valued Sibling Stopping-Time Difference Identity (`1 < n`).** -/
theorem sibling_stopping_diff_nat {τ : ℕ → ℕ} (hτ : IsEvenShiftStoppingTimeNat τ)
    {n : ℕ} (hn : 1 < n) :
    (τ (2 * n + 1) : ℤ) - (τ (2 * n) : ℤ) = ((τ (2 * n + 1) : ℤ) - (τ n : ℤ)) - 1 := by
  rw [hτ n hn]
  push_cast
  ring

/-- **Shifted-Deadline Sibling Difference Identity (`1 < n`):
`f_{w+1}(2n) - f_{w+1}(2n+1) = f_w(n) - f_{w+1}(2n+1)`.** -/
theorem sibling_lateInd_diff_succ {τ : ℕ → ℕ∞} (hτ : IsEvenShiftStoppingTime τ)
    {n : ℕ} (hn : 1 < n) (w : ℕ) :
    lateInd τ (w + 1) (2 * n) - lateInd τ (w + 1) (2 * n + 1) =
      lateInd τ w n - lateInd τ (w + 1) (2 * n + 1) := by
  rw [lateInd_succ_two_mul hτ hn w]

/-- **Common-Deadline Sibling Difference vs Parent-Odd-Child Comparison (`N4390` §3 line 54).**
Replacing the even child `2n` by the parent `n` at common deadline `w` shifts the sibling
difference by the single-date indicator `1_{τ(n) = w}`. -/
theorem sibling_lateInd_diff_common_deadline {τ : ℕ → ℕ∞} (hτ : IsEvenShiftStoppingTime τ)
    {n : ℕ} (hn : 1 < n) (w : ℕ) :
    (lateInd τ w (2 * n) - lateInd τ w (2 * n + 1)) -
        (lateInd τ w n - lateInd τ w (2 * n + 1)) =
      (open Classical in if τ n = (w : ℕ∞) then 1 else 0) := by
  have hstrip := lateInd_two_mul_sub_parent hτ hn w
  linarith

/-- **Unsigned Common-Deadline Sibling Discrepancy Bound (`N4390` §3 line 54).** -/
theorem abs_sibling_lateInd_sub_parent_le {τ : ℕ → ℕ∞} (hτ : IsEvenShiftStoppingTime τ)
    {n : ℕ} (hn : 1 < n) (w : ℕ) :
    |(|lateInd τ w (2 * n) - lateInd τ w (2 * n + 1)| -
        |lateInd τ w n - lateInd τ w (2 * n + 1)|)| ≤
      (open Classical in if τ n = (w : ℕ∞) then 1 else 0) := by
  classical
  have htri :
      |(|lateInd τ w (2 * n) - lateInd τ w (2 * n + 1)| -
          |lateInd τ w n - lateInd τ w (2 * n + 1)|)| ≤
        |(lateInd τ w (2 * n) - lateInd τ w (2 * n + 1)) -
          (lateInd τ w n - lateInd τ w (2 * n + 1))| :=
    abs_abs_sub_abs_le_abs_sub _ _
  refine htri.trans ?_
  rw [sibling_lateInd_diff_common_deadline hτ hn w]
  split_ifs <;> norm_num

/-- Standard Collatz map `Collatz.T` on even integers: `T (2 * n) = n`. -/
theorem T_two_mul (n : ℕ) : Collatz.T (2 * n) = n := by
  unfold Collatz.T
  have hev : (2 * n) % 2 = 0 := by omega
  rw [if_pos hev]
  omega

/-- Standard Collatz map `Collatz.T` on odd integers: `T (2 * n + 1) = 6 * n + 4`. -/
theorem T_two_mul_add_one (n : ℕ) : Collatz.T (2 * n + 1) = 6 * n + 4 := by
  unfold Collatz.T
  have hodd : (2 * n + 1) % 2 ≠ 0 := by omega
  rw [if_neg hodd]
  omega

/-- Shortcut Collatz map `Collatz.T₁` (`N4390` §1's `T`) on even integers: `T₁ (2 * n) = n`. -/
theorem T₁_two_mul (n : ℕ) : Collatz.T₁ (2 * n) = n := by
  unfold Collatz.T₁
  have hev : (2 * n) % 2 = 0 := by omega
  rw [if_pos hev]
  omega

/-- Shortcut Collatz map `Collatz.T₁` (`N4390` §1's `T`) on odd integers:
`T₁ (2 * n + 1) = 3 * n + 2`. -/
theorem T₁_two_mul_add_one (n : ℕ) : Collatz.T₁ (2 * n + 1) = 3 * n + 2 := by
  unfold Collatz.T₁
  have hodd : (2 * n + 1) % 2 ≠ 0 := by omega
  rw [if_neg hodd]
  omega

/-- **Concrete First-Visit Time `τ_{1,2}` to `{1, 2}` Under `Collatz.T₁` (`N4390` §1 line 9).** -/
noncomputable def tau12T₁ (n : ℕ) : ℕ∞ :=
  open Classical in
  if h : ∃ k : ℕ, Collatz.T₁^[k] n = 1 ∨ Collatz.T₁^[k] n = 2 then (Nat.find h : ℕ∞) else ⊤

/-- **Concrete First-Visit Time `τ_{1,2}` to `{1, 2}` Under `Collatz.T` (`Collatz.Statements`).** -/
noncomputable def tau12T (n : ℕ) : ℕ∞ :=
  open Classical in
  if h : ∃ k : ℕ, Collatz.T^[k] n = 1 ∨ Collatz.T^[k] n = 2 then (Nat.find h : ℕ∞) else ⊤

private lemma firstHit12_step_shift_aux {F : ℕ → ℕ} {x y : ℕ}
    (hx : 2 < x) (hstep : F x = y) :
    (open Classical in
      if h : ∃ k : ℕ, F^[k] x = 1 ∨ F^[k] x = 2 then (Nat.find h : ℕ∞) else ⊤) =
    1 + (open Classical in
      if h : ∃ k : ℕ, F^[k] y = 1 ∨ F^[k] y = 2 then (Nat.find h : ℕ∞) else ⊤) := by
  classical
  have h0_ne : ¬ (F^[0] x = 1 ∨ F^[0] x = 2) := by
    simp only [Function.iterate_zero_apply]
    omega
  have hsucc : ∀ k : ℕ, F^[k + 1] x = F^[k] y := by
    intro k
    rw [Function.iterate_succ_apply, hstep]
  by_cases hex : ∃ k : ℕ, F^[k] y = 1 ∨ F^[k] y = 2
  · have hex2 : ∃ k : ℕ, F^[k] x = 1 ∨ F^[k] x = 2 := by
      rcases hex with ⟨k, hk⟩
      exact ⟨k + 1, by rwa [hsucc k]⟩
    rw [dif_pos hex2, dif_pos hex]
    have hfind : Nat.find hex2 = 1 + Nat.find hex := by
      apply le_antisymm
      · apply Nat.find_min'
        rw [Nat.add_comm 1 _, hsucc]
        exact Nat.find_spec hex
      · have hpos : 0 < Nat.find hex2 := by
          by_contra hle
          have hz : Nat.find hex2 = 0 := by omega
          have hspec := Nat.find_spec hex2
          rw [hz] at hspec
          exact h0_ne hspec
        have hsub : F^[Nat.find hex2 - 1] y = 1 ∨ F^[Nat.find hex2 - 1] y = 2 := by
          rw [← hsucc (Nat.find hex2 - 1), Nat.sub_add_cancel hpos]
          exact Nat.find_spec hex2
        have hle' : Nat.find hex ≤ Nat.find hex2 - 1 := Nat.find_min' hex hsub
        omega
    rw [hfind]
    rfl
  · have hex2 : ¬ ∃ k : ℕ, F^[k] x = 1 ∨ F^[k] x = 2 := by
      rintro ⟨k, hk⟩
      cases k with
      | zero => exact h0_ne hk
      | succ m =>
        rw [hsucc m] at hk
        exact hex ⟨m, hk⟩
    rw [dif_neg hex2, dif_neg hex]
    simp

/-- **Unconditional Even-Child Shift `tau12T₁ (2 * n) = 1 + tau12T₁ n` for all `1 < n`.** -/
theorem isEvenShiftStoppingTime_tau12T₁ : IsEvenShiftStoppingTime tau12T₁ := by
  intro n hn
  unfold tau12T₁
  exact firstHit12_step_shift_aux (by omega : 2 < 2 * n) (T₁_two_mul n)

/-- **Unconditional Odd-Child Shift `tau12T₁ (2 * n + 1) = 1 + tau12T₁ (3 * n + 2)` (`0 < n`,
`N4390` §7 line 158).** -/
theorem tau12T₁_two_mul_add_one {n : ℕ} (hn : 0 < n) :
    tau12T₁ (2 * n + 1) = 1 + tau12T₁ (3 * n + 2) := by
  unfold tau12T₁
  exact firstHit12_step_shift_aux (by omega : 2 < 2 * n + 1) (T₁_two_mul_add_one n)

/-- **Unconditional Even-Child Shift `tau12T (2 * n) = 1 + tau12T n` for all `1 < n`.** -/
theorem isEvenShiftStoppingTime_tau12T : IsEvenShiftStoppingTime tau12T := by
  intro n hn
  unfold tau12T
  exact firstHit12_step_shift_aux (by omega : 2 < 2 * n) (T_two_mul n)

/-- **Exact State-Threshold Characterization `(w : ℕ∞) < tau12T₁ n ↔ 2 < T₁^[w] n` (`0 < n`,
`N4390` §7 line 157 `f(n) == int(shift(n, w) > 2)`).** -/
theorem tau12T₁_gt_iff_two_lt_iterate {n : ℕ} (hn : 0 < n) (w : ℕ) :
    (w : ℕ∞) < tau12T₁ n ↔ 2 < Collatz.T₁^[w] n := by
  classical
  have hpos : ∀ k : ℕ, 0 < Collatz.T₁^[k] n := by
    intro k
    induction k with
    | zero => simpa using hn
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      set z := Collatz.T₁^[m] n
      have hz : 0 < z := ih
      unfold Collatz.T₁
      split_ifs <;> omega
  have hinv : ∀ {k j : ℕ}, k ≤ j →
      (Collatz.T₁^[k] n = 1 ∨ Collatz.T₁^[k] n = 2) →
      (Collatz.T₁^[j] n = 1 ∨ Collatz.T₁^[j] n = 2) := by
    intro k j hkj hmem
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
    induction d with
    | zero => simpa using hmem
    | succ d' ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
      rcases ih (Nat.le_add_right k d') with h1 | h2
      · rw [h1]; right; decide
      · rw [h2]; left; decide
  unfold tau12T₁
  constructor
  · intro hlt
    by_contra hnot
    have h12 : Collatz.T₁^[w] n = 1 ∨ Collatz.T₁^[w] n = 2 := by
      have hwpos := hpos w
      omega
    have hex : ∃ k : ℕ, Collatz.T₁^[k] n = 1 ∨ Collatz.T₁^[k] n = 2 := ⟨w, h12⟩
    rw [dif_pos hex] at hlt
    have hfind_le : Nat.find hex ≤ w := Nat.find_min' hex h12
    have hlt_nat : w < Nat.find hex := Nat.cast_lt.mp hlt
    omega
  · intro hgt2
    by_cases hex : ∃ k : ℕ, Collatz.T₁^[k] n = 1 ∨ Collatz.T₁^[k] n = 2
    · rw [dif_pos hex]
      rw [Nat.cast_lt]
      by_contra hle
      have h12 := hinv (by omega : Nat.find hex ≤ w) (Nat.find_spec hex)
      omega
    · rw [dif_neg hex]
      exact ENat.natCast_lt_top w

/-- Concrete sibling difference identity for `tau12T₁` (`1 < n`). -/
theorem tau12T₁_sibling_lateInd_diff {n : ℕ} (hn : 1 < n) (w : ℕ) :
    (lateInd tau12T₁ w (2 * n) - lateInd tau12T₁ w (2 * n + 1)) -
        (lateInd tau12T₁ w n - lateInd tau12T₁ w (2 * n + 1)) =
      (open Classical in if tau12T₁ n = (w : ℕ∞) then 1 else 0) :=
  sibling_lateInd_diff_common_deadline isEvenShiftStoppingTime_tau12T₁ hn w

/-- Concrete sibling difference identity for `tau12T` (`1 < n`). -/
theorem tau12T_sibling_lateInd_diff {n : ℕ} (hn : 1 < n) (w : ℕ) :
    (lateInd tau12T w (2 * n) - lateInd tau12T w (2 * n + 1)) -
        (lateInd tau12T w n - lateInd tau12T w (2 * n + 1)) =
      (open Classical in if tau12T n = (w : ℕ∞) then 1 else 0) :=
  sibling_lateInd_diff_common_deadline isEvenShiftStoppingTime_tau12T hn w

/-!
## §2. Odd-Step Progression Mod-`2^L` `≤ 2`-Uniform Domination (`N4390` §§1–2)
-/

/-- Number of integers in `[A, A + N)` congruent to `r` modulo `M`. -/
def intervalResidueCount (A N M r : ℕ) : ℕ :=
  ((Finset.Ico A (A + N)).filter fun x => x % M = r % M).card

lemma intervalResidueCount_eq_range (A N M r : ℕ) :
    intervalResidueCount A N M r =
      ((Finset.range N).filter fun i => (A + i) % M = r % M).card := by
  unfold intervalResidueCount
  apply Finset.card_bij (fun x _ => x - A)
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hIco, hmod⟩
    rcases Finset.mem_Ico.mp hIco with ⟨hlo, hhi⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rwa [Nat.add_sub_of_le hlo]
  · intro x₁ hx₁ x₂ hx₂ heq
    have h₁ : A ≤ x₁ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx₁).1).1
    have h₂ : A ≤ x₂ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx₂).1).1
    omega
  · intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hrange, hmod⟩
    have hiN : i < N := Finset.mem_range.mp hrange
    refine ⟨A + i, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hmod⟩, ?_⟩
    omega

/-- In any window `[B, B + K)` of length `K ≤ M`, each residue mod `M` appears at most once. -/
lemma range_residue_card_le_one {B K M r : ℕ} (hKM : K ≤ M) :
    ((Finset.range K).filter fun i => (B + i) % M = r % M).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro i hi j hj
  rcases Finset.mem_filter.mp hi with ⟨hiK, himod⟩
  rcases Finset.mem_filter.mp hj with ⟨hjK, hjmod⟩
  have hi_lt : i < K := Finset.mem_range.mp hiK
  have hj_lt : j < K := Finset.mem_range.mp hjK
  have hcong : (B + i) % M = (B + j) % M := himod.trans hjmod.symm
  by_cases hij : i ≤ j
  · have hdvd : M ∣ (B + j) - (B + i) := by
      have h1 := Nat.div_add_mod (B + i) M
      have h2 := Nat.div_add_mod (B + j) M
      have hq : M * ((B + j) / M - (B + i) / M) = (B + j) - (B + i) := by
        rw [Nat.mul_sub_left_distrib]
        omega
      exact ⟨(B + j) / M - (B + i) / M, hq.symm⟩
    have hdiff : (B + j) - (B + i) = j - i := by omega
    rw [hdiff] at hdvd
    rcases hdvd with ⟨c, hc⟩
    have hltM : j - i < M := by omega
    cases c with
    | zero => omega
    | succ c' =>
      have : M ≤ M * (c' + 1) := Nat.le_mul_of_pos_right M (by omega)
      omega
  · have hdvd : M ∣ (B + i) - (B + j) := by
      have h1 := Nat.div_add_mod (B + i) M
      have h2 := Nat.div_add_mod (B + j) M
      have hq : M * ((B + i) / M - (B + j) / M) = (B + i) - (B + j) := by
        rw [Nat.mul_sub_left_distrib]
        omega
      exact ⟨(B + i) / M - (B + j) / M, hq.symm⟩
    have hdiff : (B + i) - (B + j) = i - j := by omega
    rw [hdiff] at hdvd
    rcases hdvd with ⟨c, hc⟩
    have hltM : i - j < M := by omega
    cases c with
    | zero => omega
    | succ c' =>
      have : M ≤ M * (c' + 1) := Nat.le_mul_of_pos_right M (by omega)
      omega

/-- In any full period `[B, B + M)` (`0 < M`), each residue mod `M` appears **exact `1`** time. -/
lemma range_residue_card_eq_one {B M r : ℕ} (hM : 0 < M) :
    ((Finset.range M).filter fun i => (B + i) % M = r % M).card = 1 := by
  apply le_antisymm (range_residue_card_le_one (le_refl M))
  let i₀ := (r % M + M - B % M) % M
  have hi₀ : i₀ ∈ (Finset.range M).filter (fun i => (B + i) % M = r % M) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hM), ?_⟩
    have hBM : B % M < M := Nat.mod_lt B hM
    have hsum : B % M + (r % M + M - B % M) = r % M + M := by omega
    calc
      (B + i₀) % M = (B % M + i₀) % M := (Nat.mod_add_mod B M i₀).symm
      _ = (B % M + (r % M + M - B % M) % M) % M := rfl
      _ = (B % M + (r % M + M - B % M)) % M := Nat.add_mod_mod _ _ M
      _ = (r % M + M) % M := by rw [hsum]
      _ = r % M := by rw [Nat.add_mod_right, Nat.mod_mod]
  exact Finset.card_pos.mpr ⟨i₀, hi₀⟩

private lemma intervalResidueCount_add (A N₁ N₂ M r : ℕ) :
    intervalResidueCount A (N₁ + N₂) M r =
      intervalResidueCount A N₁ M r + intervalResidueCount (A + N₁) N₂ M r := by
  unfold intervalResidueCount
  have hunion : Finset.Ico A (A + (N₁ + N₂)) =
      Finset.Ico A (A + N₁) ∪ Finset.Ico (A + N₁) (A + N₁ + N₂) := by
    rw [← Nat.add_assoc, Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
  have hdisj : Disjoint (Finset.Ico A (A + N₁)) (Finset.Ico (A + N₁) (A + N₁ + N₂)) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have h₁ := (Finset.mem_Ico.mp hx₁).2
    have h₂ := (Finset.mem_Ico.mp hx₂).1
    omega
  rw [hunion, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), Nat.add_assoc]

private lemma intervalResidueCount_mul_period (A q M r : ℕ) (hM : 0 < M) :
    intervalResidueCount A (q * M) M r = q := by
  induction q with
  | zero => simp [intervalResidueCount]
  | succ q' ih =>
    rw [Nat.succ_mul, intervalResidueCount_add, ih]
    have h1 : intervalResidueCount (A + q' * M) M M r = 1 := by
      rw [intervalResidueCount_eq_range]
      exact range_residue_card_eq_one hM
    omega

/-- **Exact Two-Value Interval Residue Count Theorem (`N4390` §2).**
When partitioning `[A, A + N)` into residue classes modulo `M` (`0 < M`), every residue class
appears `⌊N / M⌋` or `⌈N / M⌉` times:
`N / M ≤ intervalResidueCount A N M r ≤ (N + M - 1) / M ≤ N / M + 1`. -/
theorem intervalResidueCount_bounds (A N M r : ℕ) (hM : 0 < M) :
    N / M ≤ intervalResidueCount A N M r ∧
      intervalResidueCount A N M r ≤ (N + M - 1) / M ∧
      (intervalResidueCount A N M r = N / M ∨ intervalResidueCount A N M r = N / M + 1) := by
  have hN : N = (N / M) * M + N % M := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hsplit : intervalResidueCount A N M r =
      N / M + intervalResidueCount (A + (N / M) * M) (N % M) M r := by
    conv_lhs => rw [hN]
    rw [intervalResidueCount_add, intervalResidueCount_mul_period A (N / M) M r hM]
  let tail := intervalResidueCount (A + (N / M) * M) (N % M) M r
  have htail_le : tail ≤ 1 := by
    dsimp [tail]
    rw [intervalResidueCount_eq_range]
    exact range_residue_card_le_one (le_of_lt (Nat.mod_lt N hM))
  have hlo : N / M ≤ intervalResidueCount A N M r := by omega
  have hor : intervalResidueCount A N M r = N / M ∨ intervalResidueCount A N M r = N / M + 1 := by
    omega
  refine ⟨hlo, ?_, hor⟩
  by_cases hrem : N % M = 0
  · have htail0 : tail = 0 := by
      dsimp [tail]
      rw [hrem]
      simp [intervalResidueCount]
    have hceil : (N + M - 1) / M = N / M := by
      have hN' : N = M * (N / M) := by
        have := Nat.div_add_mod N M
        omega
      have hsub : N + M - 1 = (M - 1) + M * (N / M) := by omega
      rw [hsub, Nat.add_mul_div_left _ _ hM]
      have hlt : (M - 1) / M = 0 := Nat.div_eq_of_lt (by omega)
      omega
    omega
  · have hceil : N / M + 1 ≤ (N + M - 1) / M := by
      have hpos : 1 ≤ N % M := by omega
      have hge : M * (N / M + 1) ≤ N + M - 1 := by
        have := Nat.div_add_mod N M
        rw [Nat.mul_add, Nat.mul_one]
        omega
      have hdiv := Nat.div_le_div_right (c := M) hge
      rwa [Nat.mul_div_cancel_left _ hM] at hdiv
    omega

/-- **`≤ 2`-Uniform Count Domination (`0 < M ≤ N`).** -/
theorem intervalResidueCount_le_two_mul_div {A N M r : ℕ} (hM : 0 < M) (hMN : M ≤ N) :
    intervalResidueCount A N M r ≤ 2 * (N / M) := by
  have hb := intervalResidueCount_bounds A N M r hM
  have hdiv_pos : 1 ≤ N / M := Nat.div_pos hMN hM
  rcases hb.2.2 with h0 | h1 <;> omega

/-- **`≤ 2`-Uniform Multiplicative Domination (`0 < M ≤ N`): `count * M ≤ 2 * N`.** -/
theorem intervalResidueCount_mul_le_two_mul {A N M r : ℕ} (hM : 0 < M) (hMN : M ≤ N) :
    intervalResidueCount A N M r * M ≤ 2 * N := by
  have hb := intervalResidueCount_bounds A N M r hM
  have hqM : (N / M) * M ≤ N := Nat.div_mul_le_self N M
  rcases hb.2.2 with h0 | h1
  · rw [h0]
    omega
  · rw [h1, Nat.add_mul, Nat.one_mul]
    omega

/-- **`≤ 2`-Uniform Rational Empirical Measure Bound (`0 < M ≤ N`).** -/
theorem intervalResidueCount_rat_weight_le {A N M r : ℕ} (hM : 0 < M) (hMN : M ≤ N) :
    (intervalResidueCount A N M r : ℚ) / (N : ℚ) ≤ 2 / (M : ℚ) := by
  have hN : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (lt_of_lt_of_le hM hMN)
  have hM' : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  rw [div_le_div_iff₀ hN hM']
  exact_mod_cast intervalResidueCount_mul_le_two_mul hM hMN

/-- **`≤ 2`-Uniform Real Empirical Measure Bound (`0 < M ≤ N`).** -/
theorem intervalResidueCount_real_weight_le {A N M r : ℕ} (hM : 0 < M) (hMN : M ≤ N) :
    (intervalResidueCount A N M r : ℝ) / (N : ℝ) ≤ 2 / (M : ℝ) := by
  have hN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le hM hMN)
  have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  rw [div_le_div_iff₀ hN hM']
  exact_mod_cast intervalResidueCount_mul_le_two_mul hM hMN

/-- Any odd natural number `s` (`s % 2 = 1`) is coprime to `2 ^ L`. -/
theorem coprime_odd_two_pow {s : ℕ} (hs : s % 2 = 1) (L : ℕ) : Nat.Coprime s (2 ^ L) := by
  have hc2 : Nat.Coprime s 2 := by
    rw [Nat.coprime_two_right]
    exact Nat.odd_iff.mpr hs
  exact hc2.pow_right L

/-- `3` is coprime to `2 ^ L` for every `L : ℕ`. -/
theorem coprime_three_two_pow (L : ℕ) : Nat.Coprime 3 (2 ^ L) :=
  coprime_odd_two_pow (by decide) L

/-- `3 ^ k` is coprime to `2 ^ L` for all `k, L : ℕ`. -/
theorem coprime_three_pow_two_pow (k L : ℕ) : Nat.Coprime (3 ^ k) (2 ^ L) :=
  (coprime_three_two_pow L).pow_left k

/-- Explicit affine equivalence `x ↦ a * x + c` on `ZMod M` whenever `Nat.Coprime a M`. -/
def affineZModEquiv {a M : ℕ} (ha : Nat.Coprime a M) (c : ZMod M) : ZMod M ≃ ZMod M where
  toFun x := (a : ZMod M) * x + c
  invFun y := ((ZMod.unitOfCoprime a ha)⁻¹ : (ZMod M)ˣ) * (y - c)
  left_inv x := by
    have hunit : ((ZMod.unitOfCoprime a ha : (ZMod M)ˣ) : ZMod M) = (a : ZMod M) :=
      ZMod.coe_unitOfCoprime a ha
    calc
      (((ZMod.unitOfCoprime a ha)⁻¹ : (ZMod M)ˣ) : ZMod M) * (((a : ZMod M) * x + c) - c)
          = (((ZMod.unitOfCoprime a ha)⁻¹ : (ZMod M)ˣ) : ZMod M) *
              (((ZMod.unitOfCoprime a ha : (ZMod M)ˣ) : ZMod M) * x) := by
            rw [add_sub_cancel_right, hunit]
      _ = ((((ZMod.unitOfCoprime a ha)⁻¹ * ZMod.unitOfCoprime a ha : (ZMod M)ˣ) : ZMod M)) * x := by
            rw [Units.val_mul, mul_assoc]
      _ = x := by simp
  right_inv y := by
    have hunit : ((ZMod.unitOfCoprime a ha : (ZMod M)ˣ) : ZMod M) = (a : ZMod M) :=
      ZMod.coe_unitOfCoprime a ha
    calc
      (a : ZMod M) * ((((ZMod.unitOfCoprime a ha)⁻¹ : (ZMod M)ˣ) : ZMod M) * (y - c)) + c
          = (((ZMod.unitOfCoprime a ha : (ZMod M)ˣ) : ZMod M) *
              (((ZMod.unitOfCoprime a ha)⁻¹ : (ZMod M)ˣ) : ZMod M)) * (y - c) + c := by
            rw [← hunit, mul_assoc]
      _ = ((((ZMod.unitOfCoprime a ha * (ZMod.unitOfCoprime a ha)⁻¹ : (ZMod M)ˣ) : ZMod M))) *
            (y - c) + c := by
            rw [Units.val_mul]
      _ = y := by simp

theorem affineZMod_bijective {a M : ℕ} (ha : Nat.Coprime a M) (c : ZMod M) :
    Function.Bijective (fun x : ZMod M => (a : ZMod M) * x + c) :=
  (affineZModEquiv ha c).bijective

theorem affineFin_bijective {a M : ℕ} (hM : 0 < M) (ha : Nat.Coprime a M) (c : ℕ) :
    Function.Bijective
      (fun x : Fin M => (⟨(a * x.val + c) % M, Nat.mod_lt _ hM⟩ : Fin M)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, rfl⟩
  intro x y hxy
  have hmod : (a * x.val + c) % M = (a * y.val + c) % M := congrArg Fin.val hxy
  have hcast : ((a * x.val + c : ℕ) : ZMod M) = ((a * y.val + c : ℕ) : ZMod M) := by
    rw [← ZMod.natCast_mod (a * x.val + c) M, ← ZMod.natCast_mod (a * y.val + c) M, hmod]
  push_cast at hcast
  have hx_eq_y : (x.val : ZMod M) = (y.val : ZMod M) :=
    (affineZMod_bijective ha (c : ZMod M)).1 hcast
  have : NeZero M := ⟨hM.ne'⟩
  have hval := congrArg ZMod.val hx_eq_y
  rw [ZMod.val_natCast_of_lt x.isLt, ZMod.val_natCast_of_lt y.isLt] at hval
  exact Fin.ext hval

/-- Single odd-step numerator map `x ↦ 3 * x + 1` is a bijection on `ZMod (2 ^ L)`. -/
theorem oddStepZMod_bijective (L : ℕ) :
    Function.Bijective (fun x : ZMod (2 ^ L) => 3 * x + 1) := by
  simpa using affineZMod_bijective (coprime_three_two_pow L) (1 : ZMod (2 ^ L))

/-- Single odd-step numerator map `x ↦ (3 * x + 1) % 2^L` is a bijection on `Fin (2 ^ L)`. -/
theorem oddStepFin_bijective (L : ℕ) :
    Function.Bijective
      (fun x : Fin (2 ^ L) =>
        (⟨(3 * x.val + 1) % 2 ^ L, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ L))) :=
  affineFin_bijective (by positivity) (coprime_three_two_pow L) 1

/-- `k`-odd-step affine composition `x ↦ 3^k * x + c` is a bijection on `ZMod (2 ^ L)`. -/
theorem threePowAffineZMod_bijective (k L : ℕ) (c : ZMod (2 ^ L)) :
    Function.Bijective (fun x : ZMod (2 ^ L) => (3 ^ k : ZMod (2 ^ L)) * x + c) := by
  have hbij := affineZMod_bijective (coprime_three_pow_two_pow k L) c
  simpa using hbij

/-- `k`-odd-step affine composition `x ↦ (3^k * x + c) % 2^L` is a bijection on `Fin (2 ^ L)`. -/
theorem threePowAffineFin_bijective (k L c : ℕ) :
    Function.Bijective
      (fun x : Fin (2 ^ L) =>
        (⟨(3 ^ k * x.val + c) % 2 ^ L, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ L))) :=
  affineFin_bijective (by positivity) (coprime_three_pow_two_pow k L) c

/-- Odd-step progression + `3^a` map `i ↦ 3^a * (x₀ + s * i) + c` (`s` odd) is a bijection on
`ZMod (2 ^ L)`. -/
theorem oddProgressionThreePowZMod_bijective {s : ℕ} (hs : s % 2 = 1) (a L : ℕ)
    (x₀ c : ZMod (2 ^ L)) :
    Function.Bijective
      (fun i : ZMod (2 ^ L) => (3 ^ a : ZMod (2 ^ L)) * (x₀ + (s : ZMod (2 ^ L)) * i) + c) := by
  have hcop : Nat.Coprime (3 ^ a * s) (2 ^ L) :=
    (coprime_three_pow_two_pow a L).mul_left (coprime_odd_two_pow hs L)
  have hbij := affineZMod_bijective hcop ((3 ^ a : ZMod (2 ^ L)) * x₀ + c)
  have hfun :
      (fun i : ZMod (2 ^ L) => (3 ^ a : ZMod (2 ^ L)) * (x₀ + (s : ZMod (2 ^ L)) * i) + c) =
        (fun i : ZMod (2 ^ L) => ((3 ^ a * s : ℕ) : ZMod (2 ^ L)) * i +
          ((3 ^ a : ZMod (2 ^ L)) * x₀ + c)) := by
    ext i
    push_cast
    ring
  rwa [hfun]

/-- General coprime affine preimage reduction on `[A, A + N)`:
every target residue class `(a * x + c) % M = r % M` is identically one source residue class
`x % M = r₀`, so its count on `[A, A + N)` equals `intervalResidueCount A N M r₀`. -/
theorem affine_interval_residue_eq_intervalResidueCount {a M : ℕ} (hM : 0 < M)
    (ha : Nat.Coprime a M) (A N c r : ℕ) :
    ∃ r₀ < M,
      ((Finset.Ico A (A + N)).filter (fun x => (a * x + c) % M = r % M)).card =
        intervalResidueCount A N M r₀ := by
  let φ : Fin M → Fin M := fun z => ⟨(a * z.val + c) % M, Nat.mod_lt _ hM⟩
  have hbij : Function.Bijective φ := affineFin_bijective hM ha c
  obtain ⟨x₀, hx₀⟩ := hbij.2 ⟨r % M, Nat.mod_lt r hM⟩
  refine ⟨x₀.val, x₀.isLt, ?_⟩
  unfold intervalResidueCount
  congr 1
  ext x
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro _
  have hx₀_mod : (a * x₀.val + c) % M = r % M := congrArg Fin.val hx₀
  have hxm_lt : x % M < M := Nat.mod_lt x hM
  have hax_mod : (a * x + c) % M = (a * (x % M) + c) % M := by
    calc
      (a * x + c) % M = ((a * x) % M + c) % M := (Nat.mod_add_mod (a * x) M c).symm
      _ = ((a * (x % M)) % M + c) % M := by rw [← Nat.mul_mod_mod a x M]
      _ = (a * (x % M) + c) % M := Nat.mod_add_mod (a * (x % M)) M c
  constructor
  · intro h
    rw [hax_mod, ← hx₀_mod] at h
    have hfin : φ ⟨x % M, hxm_lt⟩ = φ x₀ := Fin.ext h
    have hinj : (⟨x % M, hxm_lt⟩ : Fin M) = x₀ := hbij.1 hfin
    rw [Nat.mod_eq_of_lt x₀.isLt]
    exact congrArg Fin.val hinj
  · intro h
    rw [Nat.mod_eq_of_lt x₀.isLt] at h
    rw [hax_mod, h, hx₀_mod]

/-- **Preservation of `≤ 2`-Uniform Domination Under `3^k`-Affine Maps (`2^L ≤ N`).** -/
theorem threePow_affine_residue_two_uniform_domination (k L A N c r : ℕ) (hLN : 2 ^ L ≤ N) :
    let C := ((Finset.Ico A (A + N)).filter (fun x => (3 ^ k * x + c) % 2 ^ L = r % 2 ^ L)).card
    N / 2 ^ L ≤ C ∧
      C ≤ (N + 2 ^ L - 1) / 2 ^ L ∧
      C ≤ 2 * (N / 2 ^ L) ∧
      (C : ℚ) / (N : ℚ) ≤ 2 / (2 : ℚ) ^ L := by
  dsimp
  have hM : 0 < 2 ^ L := by positivity
  obtain ⟨r₀, _, hC⟩ :=
    affine_interval_residue_eq_intervalResidueCount hM (coprime_three_pow_two_pow k L) A N c r
  rw [hC]
  have hb := intervalResidueCount_bounds A N (2 ^ L) r₀ hM
  have hrat := intervalResidueCount_rat_weight_le (A := A) (r := r₀) hM hLN
  push_cast at hrat
  exact ⟨hb.1, hb.2.1, intervalResidueCount_le_two_mul_div hM hLN, hrat⟩

/-- **`≤ 2`-Uniform Domination Along Any Odd-Step Progression with Adaptive Integer Offset `c : ℤ`
(`N4390` §§1–2).**
For any odd step `s` (`s % 2 = 1`), power `3^a`, base `x₀ : ℕ`, signed integer offset `c : ℤ`, and
progression length `N ≥ 2^L`, every residue `r : ZMod (2^L)` appears in
`i ∈ [0, N) ↦ 3^a * (x₀ + s * i) + c (mod 2^L)` with count `≤ 2 * (N / 2^L)` and rational weight
`≤ 2 / 2^L`. -/
theorem odd_progression_threePow_two_uniform_domination {s : ℕ} (hs : s % 2 = 1)
    (a L x₀ N : ℕ) (c : ℤ) (r : ZMod (2 ^ L)) (hLN : 2 ^ L ≤ N) :
    let C := ((Finset.range N).filter (fun i : ℕ =>
      (3 ^ a : ZMod (2 ^ L)) * ((x₀ : ZMod (2 ^ L)) + (s : ZMod (2 ^ L)) * (i : ZMod (2 ^ L))) +
        (c : ZMod (2 ^ L)) = r)).card
    N / 2 ^ L ≤ C ∧
      C ≤ 2 * (N / 2 ^ L) ∧
      C * 2 ^ L ≤ 2 * N ∧
      (C : ℚ) / (N : ℚ) ≤ 2 / (2 : ℚ) ^ L := by
  dsimp
  have hM : 0 < 2 ^ L := by positivity
  have : NeZero (2 ^ L) := ⟨hM.ne'⟩
  have hbij := oddProgressionThreePowZMod_bijective hs a L (x₀ : ZMod (2 ^ L)) (c : ZMod (2 ^ L))
  obtain ⟨z₀, hz₀⟩ := hbij.2 r
  dsimp only at hz₀
  let r₀ := z₀.val
  have hr₀_lt : r₀ < 2 ^ L := ZMod.val_lt z₀
  have hcard_eq :
      ((Finset.range N).filter (fun i : ℕ =>
        (3 ^ a : ZMod (2 ^ L)) * ((x₀ : ZMod (2 ^ L)) + (s : ZMod (2 ^ L)) * (i : ZMod (2 ^ L))) +
          (c : ZMod (2 ^ L)) = r)).card =
      intervalResidueCount 0 N (2 ^ L) r₀ := by
    rw [intervalResidueCount_eq_range]
    congr 1
    ext i
    simp only [Finset.mem_filter, Nat.zero_add, Nat.mod_eq_of_lt hr₀_lt, and_congr_right_iff]
    intro _
    constructor
    · intro h
      rw [← hz₀] at h
      have hiz : (i : ZMod (2 ^ L)) = z₀ := hbij.1 h
      have hval := congrArg ZMod.val hiz
      rwa [ZMod.val_natCast] at hval
    · intro h
      have hiz : (i : ZMod (2 ^ L)) = z₀ := by
        rw [← ZMod.natCast_zmod_val z₀]
        change (i : ZMod (2 ^ L)) = (r₀ : ZMod (2 ^ L))
        rw [← ZMod.natCast_mod i (2 ^ L), h]
      rw [hiz, hz₀]
  rw [hcard_eq]
  have hrat := intervalResidueCount_rat_weight_le (A := 0) (r := r₀) hM hLN
  push_cast at hrat
  exact ⟨(intervalResidueCount_bounds 0 N (2 ^ L) r₀ hM).1,
    intervalResidueCount_le_two_mul_div hM hLN,
    intervalResidueCount_mul_le_two_mul hM hLN,
    hrat⟩

/-- **Expectation Domination by Twice the Uniform Law on `ZMod (2^L)` (`N4390` §2 line 46).**
For any non-negative function `g : ZMod (2^L) → ℝ` (e.g. the `N3330` non-meeting indicator) and
any odd-step progression of length `N ≥ 2^L`, the empirical average of `g` along
`3^a * (x₀ + s * i) + c (mod 2^L)` is at most `2` times the uniform expectation over `ZMod (2^L)`. -/
theorem odd_progression_expectation_le_two_mul_uniform {s : ℕ} (hs : s % 2 = 1)
    (a L x₀ N : ℕ) (c : ℤ) (g : ZMod (2 ^ L) → ℝ) (hg : ∀ z, 0 ≤ g z) (hLN : 2 ^ L ≤ N) :
    (∑ i ∈ Finset.range N,
      g ((3 ^ a : ZMod (2 ^ L)) *
          ((x₀ : ZMod (2 ^ L)) + (s : ZMod (2 ^ L)) * (i : ZMod (2 ^ L))) +
        (c : ZMod (2 ^ L)))) / (N : ℝ) ≤
      2 * ((∑ z : ZMod (2 ^ L), g z) / (2 : ℝ) ^ L) := by
  have hM : 0 < 2 ^ L := by positivity
  have : NeZero (2 ^ L) := ⟨hM.ne'⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le hM hLN)
  let φ : ℕ → ZMod (2 ^ L) := fun i =>
    (3 ^ a : ZMod (2 ^ L)) * ((x₀ : ZMod (2 ^ L)) + (s : ZMod (2 ^ L)) * (i : ZMod (2 ^ L))) +
      (c : ZMod (2 ^ L))
  have hfiber :
      ∑ i ∈ Finset.range N, g (φ i) =
        ∑ z : ZMod (2 ^ L), (((Finset.range N).filter (fun i => φ i = z)).card : ℝ) * g z := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
      (fun i _ => Finset.mem_univ (φ i)) (fun i => g (φ i))]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hcongr :
        ∑ i ∈ (Finset.range N).filter (fun i => φ i = z), g (φ i) =
          ∑ _i ∈ (Finset.range N).filter (fun i => φ i = z), g z := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hfiber]
  have hlhs :
      (∑ z : ZMod (2 ^ L), (((Finset.range N).filter (fun i => φ i = z)).card : ℝ) * g z) /
          (N : ℝ) =
        ∑ z : ZMod (2 ^ L),
          ((((Finset.range N).filter (fun i => φ i = z)).card : ℝ) / (N : ℝ)) * g z := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  have hrhs :
      2 * ((∑ z : ZMod (2 ^ L), g z) / (2 : ℝ) ^ L) =
        ∑ z : ZMod (2 ^ L), (2 / (2 : ℝ) ^ L) * g z := by
    rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  rw [hlhs, hrhs]
  refine Finset.sum_le_sum fun z _ => ?_
  have hdom := odd_progression_threePow_two_uniform_domination hs a L x₀ N c z hLN
  have hmul : (((Finset.range N).filter (fun i => φ i = z)).card : ℝ) * (2 : ℝ) ^ L ≤
      2 * (N : ℝ) := by
    have hcast := (Nat.cast_le (α := ℝ)).mpr hdom.2.2.1
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hrat :
      (((Finset.range N).filter (fun i => φ i = z)).card : ℝ) / (N : ℝ) ≤ 2 / (2 : ℝ) ^ L := by
    rw [div_le_div_iff₀ hN_pos h2L_pos]
    exact hmul
  exact mul_le_mul_of_nonneg_right hrat (hg z)

/-!
## §3. Subadditive `3^a` Telescoping, Single-Sign Sibling Control, & Ratio-`1/2` Recurrence
(`N4390` §§2–3)
-/

/-- **Pointwise `a`-Step Shift-Chain Triangle Inequality.** -/
theorem abs_sub_iterate_le_sum {α : Type*} (f : α → ℝ) (T_shift : α → α) (a : ℕ) (x : α) :
    |f x - f (T_shift^[a] x)| ≤
      ∑ k ∈ Finset.range a, |f (T_shift^[k] x) - f (T_shift (T_shift^[k] x))| := by
  induction a with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Function.iterate_succ_apply']
    have hsplit :
        f x - f (T_shift (T_shift^[m] x)) =
          (f x - f (T_shift^[m] x)) + (f (T_shift^[m] x) - f (T_shift (T_shift^[m] x))) := by
      ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add ih (le_refl _))

/-- **Weighted `a`-Step Subadditive Discrepancy Bound (`D_a ≤ a * D_1`).** -/
theorem weighted_shift_discrepancy_le_mul {α : Type*} (S : Finset α) (w : α → ℝ)
    (f : α → ℝ) (T_shift : α → α) (a : ℕ) {D₁ : ℝ}
    (hw : ∀ x ∈ S, 0 ≤ w x)
    (hstep : ∀ k < a, ∑ x ∈ S, w x * |f (T_shift^[k] x) - f (T_shift (T_shift^[k] x))| ≤ D₁) :
    ∑ x ∈ S, w x * |f x - f (T_shift^[a] x)| ≤ (a : ℝ) * D₁ := by
  calc
    ∑ x ∈ S, w x * |f x - f (T_shift^[a] x)|
        ≤ ∑ x ∈ S, w x *
            (∑ k ∈ Finset.range a, |f (T_shift^[k] x) - f (T_shift (T_shift^[k] x))|) := by
          refine Finset.sum_le_sum fun x hx => ?_
          exact mul_le_mul_of_nonneg_left (abs_sub_iterate_le_sum f T_shift a x) (hw x hx)
    _ = ∑ k ∈ Finset.range a,
          ∑ x ∈ S, w x * |f (T_shift^[k] x) - f (T_shift (T_shift^[k] x))| := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
    _ ≤ ∑ _k ∈ Finset.range a, D₁ := by
          refine Finset.sum_le_sum fun k hk => hstep k (Finset.mem_range.mp hk)
    _ = (a : ℝ) * D₁ := by simp [nsmul_eq_mul]

/-- **Band-Truncated `3^a` Pointwise Telescoping (`N4390` §3 line 50).**
If `G : ℝ → ℝ` vanishes above `B` (`∀ x ≥ B, G x = 0`, matching `G` supported on `Q = [2^m, 2^M)`),
then for every `x ≥ A` (`0 < A`), every intermediate `3^k * x` either lies inside `[A, B)` or lies
at/above `B` where both `G (3^k * x)` and `G (3 * 3^k * x)` vanish. -/
theorem band_truncated_three_pow_pointwise_le {G : ℝ → ℝ} {A B : ℝ}
    (hA : 0 < A) (_hAB : A ≤ B) (hzero_hi : ∀ x : ℝ, B ≤ x → G x = 0)
    (a : ℕ) {x : ℝ} (hxA : A ≤ x) :
    |G x - G ((3 : ℝ) ^ a * x)| ≤
      ∑ k ∈ Finset.range a,
        (if A ≤ (3 : ℝ) ^ k * x ∧ (3 : ℝ) ^ k * x < B then
          |G ((3 : ℝ) ^ k * x) - G (3 * ((3 : ℝ) ^ k * x))|
        else 0) := by
  have hiter : ∀ k : ℕ, ((fun y : ℝ => 3 * y)^[k] x) = (3 : ℝ) ^ k * x := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ']
      ring
  have htri := abs_sub_iterate_le_sum G (fun y : ℝ => 3 * y) a x
  rw [hiter a] at htri
  refine htri.trans ?_
  refine Finset.sum_le_sum fun k _ => ?_
  rw [hiter k]
  have h3k_ge_one : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)
  have hyA : A ≤ (3 : ℝ) ^ k * x := by nlinarith
  by_cases hyB : (3 : ℝ) ^ k * x < B
  · rw [if_pos ⟨hyA, hyB⟩]
  · rw [if_neg (fun hc => hyB hc.2)]
    have hgeB : B ≤ (3 : ℝ) ^ k * x := le_of_not_gt hyB
    have h3geB : B ≤ 3 * ((3 : ℝ) ^ k * x) := by linarith
    rw [hzero_hi _ hgeB, hzero_hi _ h3geB]
    simp

/-- **Scale-Invariant Band-Truncated `3^a` Discrepancy Bound `D_a ≤ a * D_1` (`N4390` §3 line 50).**
For any monotone additive functional `I : (ℝ → ℝ) → ℝ` invariant under `x ↦ 3 * x`
(modeling logarithmic measure `dν(x) = dx / (x ln 2)` on `Q = [2^m, 2^M)`), `D_a ≤ a * D_1`. -/
theorem band_truncated_three_pow_discrepancy_le {G : ℝ → ℝ} {A B : ℝ}
    (hA : 0 < A) (hAB : A ≤ B) (hzero_hi : ∀ x : ℝ, B ≤ x → G x = 0)
    (I : (ℝ → ℝ) → ℝ)
    (hI_zero : I (fun _ => 0) = 0)
    (hI_add : ∀ f₁ f₂ : ℝ → ℝ, I (fun x => f₁ x + f₂ x) = I f₁ + I f₂)
    (hI_mono : ∀ f₁ f₂ : ℝ → ℝ, (∀ x, f₁ x ≤ f₂ x) → I f₁ ≤ I f₂)
    (hI_scale : ∀ F : ℝ → ℝ, I (fun x => F (3 * x)) = I F)
    (a : ℕ) :
    I (fun x => if A ≤ x ∧ x < B then |G x - G ((3 : ℝ) ^ a * x)| else 0) ≤
      (a : ℝ) * I (fun x => if A ≤ x ∧ x < B then |G x - G (3 * x)| else 0) := by
  let F₁ : ℝ → ℝ := fun y => if A ≤ y ∧ y < B then |G y - G (3 * y)| else 0
  have hI_scale_pow : ∀ k : ℕ, I (fun x => F₁ ((3 : ℝ) ^ k * x)) = I F₁ := by
    intro k
    induction k with
    | zero =>
      have h0 : (fun x : ℝ => F₁ ((3 : ℝ) ^ 0 * x)) = F₁ := by ext x; simp
      rw [h0]
    | succ m ih =>
      let Gm : ℝ → ℝ := fun y => F₁ ((3 : ℝ) ^ m * y)
      have hstep : (fun x : ℝ => F₁ ((3 : ℝ) ^ (m + 1) * x)) = (fun x : ℝ => Gm (3 * x)) := by
        ext x
        dsimp [Gm]
        congr 1
        rw [pow_succ]
        ring
      rw [hstep, hI_scale Gm]
      exact ih
  have hI_sum : ∀ n : ℕ,
      I (fun x => ∑ k ∈ Finset.range n, F₁ ((3 : ℝ) ^ k * x)) = (n : ℝ) * I F₁ := by
    intro n
    induction n with
    | zero =>
      simpa using hI_zero
    | succ m ih =>
      have hfun :
          (fun x : ℝ => ∑ k ∈ Finset.range (m + 1), F₁ ((3 : ℝ) ^ k * x)) =
            (fun x : ℝ => (∑ k ∈ Finset.range m, F₁ ((3 : ℝ) ^ k * x)) + F₁ ((3 : ℝ) ^ m * x)) := by
        ext x
        exact Finset.sum_range_succ _ m
      rw [hfun, hI_add, ih, hI_scale_pow m]
      push_cast
      ring
  have hpt : ∀ x : ℝ,
      (if A ≤ x ∧ x < B then |G x - G ((3 : ℝ) ^ a * x)| else 0) ≤
        ∑ k ∈ Finset.range a, F₁ ((3 : ℝ) ^ k * x) := by
    intro x
    by_cases hx : A ≤ x ∧ x < B
    · rw [if_pos hx]
      exact band_truncated_three_pow_pointwise_le hA hAB hzero_hi a hx.1
    · rw [if_neg hx]
      refine Finset.sum_nonneg fun k _ => ?_
      dsimp [F₁]
      split_ifs
      · exact abs_nonneg _
      · exact le_refl 0
  exact (hI_mono _ _ hpt).trans (le_of_eq (hI_sum a))

/-- **Discrete Signed `3^a`-Band Telescoping Identity (`N4390` §2 line 38 & §7 lines 169–171).**
For `X ≤ s * X ≤ Y ≤ s * Y`, subtracting the sum over `[s * X, s * Y)` from `[X, Y)` cancels the
overlap `[s * X, Y)` and leaves `[X, s * X)` minus `[Y, s * Y)`. -/
theorem signed_band_dilation_telescope (g : ℕ → ℝ) {X Y s : ℕ}
    (hXs : X ≤ s * X) (hsXY : s * X ≤ Y) (hYs : Y ≤ s * Y) :
    (∑ k ∈ Finset.Ico X Y, g k) - (∑ k ∈ Finset.Ico (s * X) (s * Y), g k) =
      (∑ k ∈ Finset.Ico X (s * X), g k) - (∑ k ∈ Finset.Ico Y (s * Y), g k) := by
  have h1 : Finset.Ico X Y = Finset.Ico X (s * X) ∪ Finset.Ico (s * X) Y :=
    (Finset.Ico_union_Ico_eq_Ico hXs hsXY).symm
  have h2 : Finset.Ico (s * X) (s * Y) = Finset.Ico (s * X) Y ∪ Finset.Ico Y (s * Y) :=
    (Finset.Ico_union_Ico_eq_Ico hsXY hYs).symm
  have hd1 : Disjoint (Finset.Ico X (s * X)) (Finset.Ico (s * X) Y) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have hlt := (Finset.mem_Ico.mp hk1).2
    have hge := (Finset.mem_Ico.mp hk2).1
    omega
  have hd2 : Disjoint (Finset.Ico (s * X) Y) (Finset.Ico Y (s * Y)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have hlt := (Finset.mem_Ico.mp hk1).2
    have hge := (Finset.mem_Ico.mp hk2).1
    omega
  rw [h1, h2, Finset.sum_union hd1, Finset.sum_union hd2]
  ring

/-- **Pointwise Real Identity `|u - v| = (u - v) + 2 * 1_{u < v} (v - u)`.** -/
theorem abs_sub_eq_add_two_mul_if_lt (u v : ℝ) :
    |u - v| = (u - v) + 2 * (if u < v then v - u else 0) := by
  by_cases h : u < v
  · rw [if_pos h, abs_of_neg (sub_neg.mpr h)]
    ring
  · rw [if_neg h, abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h))]
    ring

/-- **Symmetric Pointwise Real Identity `|u - v| = (v - u) + 2 * 1_{v < u} (u - v)`.** -/
theorem abs_sub_eq_rev_add_two_mul_if_gt (u v : ℝ) :
    |u - v| = (v - u) + 2 * (if v < u then u - v else 0) := by
  rw [abs_sub_comm]
  exact abs_sub_eq_add_two_mul_if_lt v u

/-- **Pointwise Integer Identity `|u - v| = (u - v) + 2 * 1_{u < v} (v - u)`.** -/
theorem abs_sub_int_eq_add_two_mul_if_lt (u v : ℤ) :
    |u - v| = (u - v) + 2 * (if u < v then v - u else 0) := by
  by_cases h : u < v
  · rw [if_pos h, abs_of_neg (sub_neg.mpr h)]
    ring
  · rw [if_neg h, abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h))]
    ring

/-- **`{0, 1}`-Indicator Identity (`-` direction `(0, 1)`):
`|u - v| = (u - v) + 2 * 1_{u = 0 ∧ v = 1}`.** -/
theorem abs_sub_bit_eq_sub_add_two_mul_zero_one {u v : ℝ}
    (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1) :
    |u - v| = (u - v) + 2 * (if u = 0 ∧ v = 1 then 1 else 0) := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> norm_num

/-- **`{0, 1}`-Indicator Identity (`+` direction `(1, 0)`):
`|u - v| = (v - u) + 2 * 1_{u = 1 ∧ v = 0}`.** -/
theorem abs_sub_bit_eq_rev_add_two_mul_one_zero {u v : ℝ}
    (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1) :
    |u - v| = (v - u) + 2 * (if u = 1 ∧ v = 0 then 1 else 0) := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> norm_num

/-- **Dyadic Octave Even/Odd Sibling Decomposition:**
`∑_{z ∈ [2^{j+1}, 2^{j+2})} g(z) = ∑_{n ∈ [2^j, 2^{j+1})} (g(2n) + g(2n + 1))`. -/
theorem sum_Ico_next_dyadic_eq_sum_siblings (g : ℕ → ℝ) (j : ℕ) :
    ∑ z ∈ Finset.Ico (2 ^ (j + 1)) (2 ^ (j + 2)), g z =
      ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (g (2 * n) + g (2 * n + 1)) := by
  let P := Finset.Ico (2 ^ j) (2 ^ (j + 1))
  let E := P.image (fun n => 2 * n)
  let O := P.image (fun n => 2 * n + 1)
  have hdisj : Disjoint E O := by
    rw [Finset.disjoint_left]
    intro z hzE hzO
    rcases Finset.mem_image.mp hzE with ⟨n₁, _, rfl⟩
    rcases Finset.mem_image.mp hzO with ⟨n₂, _, heq⟩
    omega
  have hunion : Finset.Ico (2 ^ (j + 1)) (2 ^ (j + 2)) = E ∪ O := by
    ext z
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Ico, E, O, P]
    constructor
    · intro ⟨hlo, hhi⟩
      have h2j1 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ']
      have h2j2 : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by rw [pow_succ']
      by_cases hev : z % 2 = 0
      · left
        refine ⟨z / 2, ⟨by omega, by omega⟩, by omega⟩
      · right
        refine ⟨z / 2, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨n, ⟨hlo, hhi⟩, rfl⟩ | ⟨n, ⟨hlo, hhi⟩, rfl⟩)
      · have h2j1 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ']
        have h2j2 : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by rw [pow_succ']
        omega
      · have h2j1 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ']
        have h2j2 : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by rw [pow_succ']
        omega
  have hinjE : Set.InjOn (fun n : ℕ => 2 * n) ↑P := by
    intro a _ b _ h
    dsimp at h
    omega
  have hinjO : Set.InjOn (fun n : ℕ => 2 * n + 1) ↑P := by
    intro a _ b _ h
    dsimp at h
    omega
  rw [hunion, Finset.sum_union hdisj,
    Finset.sum_image hinjE, Finset.sum_image hinjO, ← Finset.sum_add_distrib]

/-- Dyadic level mean `p_j = 2^{-j} ∑_{n ∈ [2^j, 2^{j+1})} f(n)` (`N4390` §3 line 54). -/
noncomputable def levelMean (f : ℕ → ℝ) (j : ℕ) : ℝ :=
  (1 / (2 : ℝ) ^ j) * ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f n

/-- Dyadic band sibling variation `S_m` across `j ∈ [m, M)`. -/
noncomputable def bandSiblingVar (f : ℕ → ℝ) (m M : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico m M,
    (1 / (2 : ℝ) ^ (j + 1)) * ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), |f (2 * n) - f (2 * n + 1)|

/-- Directed `(1, 0)` sibling variation `S_m^+` across `j ∈ [m, M)`. -/
noncomputable def bandSiblingVarPlus (f : ℕ → ℝ) (m M : ℕ) : ℝ :=
  open Classical in
  ∑ j ∈ Finset.Ico m M,
    (1 / (2 : ℝ) ^ (j + 1)) *
      ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (if f (2 * n) = 1 ∧ f (2 * n + 1) = 0 then 1 else 0)

/-- Directed `(0, 1)` sibling variation `S_m^-` across `j ∈ [m, M)`. -/
noncomputable def bandSiblingVarMinus (f : ℕ → ℝ) (m M : ℕ) : ℝ :=
  open Classical in
  ∑ j ∈ Finset.Ico m M,
    (1 / (2 : ℝ) ^ (j + 1)) *
      ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (if f (2 * n) = 0 ∧ f (2 * n + 1) = 1 then 1 else 0)

/-- **One-Level Mean Increment Decomposition (`N4390` §3 line 54):**
`p_{j+1} - p_j = 2^{-(j+1)} ∑_{n ∈ I_j} (f(2n + 1) - f(2n)) + 2^{-j} ∑_{n ∈ I_j} (f(2n) - f(n))`. -/
theorem levelMean_succ_sub (f : ℕ → ℝ) (j : ℕ) :
    levelMean f (j + 1) - levelMean f j =
      (1 / (2 : ℝ) ^ (j + 1)) *
          (∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (f (2 * n + 1) - f (2 * n))) +
        (1 / (2 : ℝ) ^ j) *
          (∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (f (2 * n) - f n)) := by
  unfold levelMean
  rw [sum_Ico_next_dyadic_eq_sum_siblings f j]
  have hpow : (1 / (2 : ℝ) ^ j) = 2 * (1 / (2 : ℝ) ^ (j + 1)) := by
    rw [pow_succ']
    ring
  rw [hpow, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

private lemma sum_Ico_telescope (p : ℕ → ℝ) {m M : ℕ} (hmM : m ≤ M) :
    ∑ j ∈ Finset.Ico m M, (p (j + 1) - p j) = p M - p m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmM
  induction k with
  | zero => simp
  | succ k' ih =>
    have hle : m ≤ m + k' := Nat.le_add_right m k'
    have hIco : Finset.Ico m (m + (k' + 1)) = insert (m + k') (Finset.Ico m (m + k')) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot : m + k' ∉ Finset.Ico m (m + k') := by simp
    rw [hIco, Finset.sum_insert hnot, ih hle, ← Nat.add_assoc]
    ring

/-- **Exact Single-Sign Sibling Control with Parent-Even-Child Shift Error (`+` Direction,
`N4390` §3 line 54).** -/
theorem bandSiblingVar_le_two_mul_plus_with_shift (f : ℕ → ℝ) {m M : ℕ} (hmM : m ≤ M)
    (hf : ∀ z : ℕ, f z = 0 ∨ f z = 1) :
    bandSiblingVar f m M ≤
      2 * bandSiblingVarPlus f m M + |levelMean f M - levelMean f m| +
        ∑ j ∈ Finset.Ico m M,
          (1 / (2 : ℝ) ^ j) * ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), |f (2 * n) - f n| := by
  classical
  have hid :
      bandSiblingVar f m M =
        2 * bandSiblingVarPlus f m M + (levelMean f M - levelMean f m) -
          ∑ j ∈ Finset.Ico m M,
            (1 / (2 : ℝ) ^ j) * ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (f (2 * n) - f n) := by
    unfold bandSiblingVar bandSiblingVarPlus
    rw [← sum_Ico_telescope (levelMean f) hmM, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [levelMean_succ_sub f j]
    have hpt :
        ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), |f (2 * n) - f (2 * n + 1)| =
          (∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (f (2 * n + 1) - f (2 * n))) +
            2 * ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
              (if f (2 * n) = 1 ∧ f (2 * n + 1) = 0 then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      exact abs_sub_bit_eq_rev_add_two_mul_one_zero (hf (2 * n)) (hf (2 * n + 1))
    rw [hpt]
    ring
  rw [hid]
  have h1 : levelMean f M - levelMean f m ≤ |levelMean f M - levelMean f m| := le_abs_self _
  have h2 :
      -(∑ j ∈ Finset.Ico m M,
          (1 / (2 : ℝ) ^ j) * ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (f (2 * n) - f n)) ≤
        ∑ j ∈ Finset.Ico m M,
          (1 / (2 : ℝ) ^ j) * ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), |f (2 * n) - f n| := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hpos : 0 ≤ (1 / (2 : ℝ) ^ j) := by positivity
    rw [← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ hpos
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun n _ => neg_le_abs _
  linarith

/-- **Exact Single-Sign Sibling Control with Parent-Even-Child Shift Error (`-` Direction,
`N4390` §3 line 54).** -/
theorem bandSiblingVar_le_two_mul_minus_with_shift (f : ℕ → ℝ) {m M : ℕ} (hmM : m ≤ M)
    (hf : ∀ z : ℕ, f z = 0 ∨ f z = 1) :
    bandSiblingVar f m M ≤
      2 * bandSiblingVarMinus f m M + |levelMean f M - levelMean f m| +
        ∑ j ∈ Finset.Ico m M,
          (1 / (2 : ℝ) ^ j) * ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), |f (2 * n) - f n| := by
  classical
  have hid :
      bandSiblingVar f m M =
        2 * bandSiblingVarMinus f m M - (levelMean f M - levelMean f m) +
          ∑ j ∈ Finset.Ico m M,
            (1 / (2 : ℝ) ^ j) * ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (f (2 * n) - f n) := by
    unfold bandSiblingVar bandSiblingVarMinus
    rw [← sum_Ico_telescope (levelMean f) hmM, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [levelMean_succ_sub f j]
    have hpt :
        ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), |f (2 * n) - f (2 * n + 1)| =
          (∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (f (2 * n) - f (2 * n + 1))) +
            2 * ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
              (if f (2 * n) = 0 ∧ f (2 * n + 1) = 1 then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      exact abs_sub_bit_eq_sub_add_two_mul_zero_one (hf (2 * n)) (hf (2 * n + 1))
    have hneg_sum :
        ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (f (2 * n) - f (2 * n + 1)) =
          - ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (f (2 * n + 1) - f (2 * n)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    rw [hpt, hneg_sum]
    ring
  rw [hid]
  have h1 : -(levelMean f M - levelMean f m) ≤ |levelMean f M - levelMean f m| := neg_le_abs _
  have h2 :
      ∑ j ∈ Finset.Ico m M,
          (1 / (2 : ℝ) ^ j) * ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (f (2 * n) - f n) ≤
        ∑ j ∈ Finset.Ico m M,
          (1 / (2 : ℝ) ^ j) * ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), |f (2 * n) - f n| := by
    refine Finset.sum_le_sum fun j _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Finset.sum_le_sum fun n _ => le_abs_self _
  linarith

/-- **Single-Sign Sibling Variation Control (`+` Direction): `S_m ≤ 2 * S_m^+ + |p_M - p_m|`.** -/
theorem bandSiblingVar_le_two_mul_plus (f : ℕ → ℝ) {m M : ℕ} (hmM : m ≤ M)
    (hf : ∀ z : ℕ, f z = 0 ∨ f z = 1)
    (heven : ∀ j ∈ Finset.Ico m M, ∀ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f (2 * n) = f n) :
    bandSiblingVar f m M ≤ 2 * bandSiblingVarPlus f m M + |levelMean f M - levelMean f m| := by
  have h := bandSiblingVar_le_two_mul_plus_with_shift f hmM hf
  have hzero :
      ∑ j ∈ Finset.Ico m M,
          (1 / (2 : ℝ) ^ j) * ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), |f (2 * n) - f n| = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    suffices hinner : ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), |f (2 * n) - f n| = 0 by
      rw [hinner, mul_zero]
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [heven j hj n hn, sub_self, abs_zero]
  linarith

/-- **Single-Sign Sibling Variation Control (`-` Direction): `S_m ≤ 2 * S_m^- + |p_M - p_m|`.** -/
theorem bandSiblingVar_le_two_mul_minus (f : ℕ → ℝ) {m M : ℕ} (hmM : m ≤ M)
    (hf : ∀ z : ℕ, f z = 0 ∨ f z = 1)
    (heven : ∀ j ∈ Finset.Ico m M, ∀ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f (2 * n) = f n) :
    bandSiblingVar f m M ≤ 2 * bandSiblingVarMinus f m M + |levelMean f M - levelMean f m| := by
  have h := bandSiblingVar_le_two_mul_minus_with_shift f hmM hf
  have hzero :
      ∑ j ∈ Finset.Ico m M,
          (1 / (2 : ℝ) ^ j) * ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), |f (2 * n) - f n| = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    suffices hinner : ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), |f (2 * n) - f n| = 0 by
      rw [hinner, mul_zero]
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [heven j hj n hn, sub_self, abs_zero]
  linarith

/-- **Refined Ratio-`1/2` Variation Recurrence Bound Over `ℝ` (`N4390` §3 line 56).**
If `v (j + 1) ≤ v j / 2 + d j + e j` for all `j ∈ [m, M)` (`m ≤ M`), then
`∑_{j ∈ [m, M)} v j ≤ 2 * v m - 2 * v M + 2 * ∑_{j ∈ [m, M)} (d j + e j)`. -/
theorem ratio_half_recurrence_sum_refined {v d e : ℕ → ℝ} {m M : ℕ} (hmM : m ≤ M)
    (hrec : ∀ j ∈ Finset.Ico m M, v (j + 1) ≤ v j / 2 + d j + e j) :
    ∑ j ∈ Finset.Ico m M, v j ≤
      2 * v m - 2 * v M + 2 * ∑ j ∈ Finset.Ico m M, (d j + e j) := by
  have hpt :
      ∑ j ∈ Finset.Ico m M, v j ≤
        ∑ j ∈ Finset.Ico m M, (2 * (v j - v (j + 1)) + 2 * (d j + e j)) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_rec := hrec j hj
    linarith
  have htele :
      ∑ j ∈ Finset.Ico m M, (2 * (v j - v (j + 1)) + 2 * (d j + e j)) =
        2 * v m - 2 * v M + 2 * ∑ j ∈ Finset.Ico m M, (d j + e j) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hneg :
        ∑ j ∈ Finset.Ico m M, (v j - v (j + 1)) = -(∑ j ∈ Finset.Ico m M, (v (j + 1) - v j)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hneg, sum_Ico_telescope v hmM]
    ring
  exact hpt.trans (le_of_eq htele)

/-- **Ratio-`1/2` Variation Recurrence Bound Over `ℝ` (`N4390` §3 line 56).** -/
theorem ratio_half_recurrence_sum_le {v d e : ℕ → ℝ} {m M : ℕ} (hmM : m ≤ M)
    (hvM : 0 ≤ v M)
    (hrec : ∀ j ∈ Finset.Ico m M, v (j + 1) ≤ v j / 2 + d j + e j) :
    ∑ j ∈ Finset.Ico m M, v j ≤
      2 * v m + 2 * ∑ j ∈ Finset.Ico m M, (d j + e j) := by
  have href := ratio_half_recurrence_sum_refined hmM hrec
  linarith

/-- **Refined Ratio-`1/2` Variation Recurrence Bound Over `ℚ`.** -/
theorem ratio_half_recurrence_sum_refined_rat {v d e : ℕ → ℚ} {m M : ℕ} (hmM : m ≤ M)
    (hrec : ∀ j ∈ Finset.Ico m M, v (j + 1) ≤ v j / 2 + d j + e j) :
    ∑ j ∈ Finset.Ico m M, v j ≤
      2 * v m - 2 * v M + 2 * ∑ j ∈ Finset.Ico m M, (d j + e j) := by
  have hreal : ∀ j ∈ Finset.Ico m M,
      ((v (j + 1) : ℚ) : ℝ) ≤ (v j : ℝ) / 2 + (d j : ℝ) + (e j : ℝ) := by
    intro j hj
    exact_mod_cast hrec j hj
  have href := ratio_half_recurrence_sum_refined
    (v := fun j => (v j : ℝ)) (d := fun j => (d j : ℝ)) (e := fun j => (e j : ℝ)) hmM hreal
  exact_mod_cast href

/-- **Ratio-`1/2` Variation Recurrence Bound Over `ℚ`.** -/
theorem ratio_half_recurrence_sum_le_rat {v d e : ℕ → ℚ} {m M : ℕ} (hmM : m ≤ M)
    (hvM : 0 ≤ v M)
    (hrec : ∀ j ∈ Finset.Ico m M, v (j + 1) ≤ v j / 2 + d j + e j) :
    ∑ j ∈ Finset.Ico m M, v j ≤
      2 * v m + 2 * ∑ j ∈ Finset.Ico m M, (d j + e j) := by
  have href := ratio_half_recurrence_sum_refined_rat hmM hrec
  linarith

/-!
## §4. Non-Splitting `2^d`-Aligned Sibling Blocks & Common-Predictor Inequality (`N4390` §4)
-/

/-- **Non-Splitting of `2^d`-Aligned Blocks (`d ≥ 1`, `N4390` §4 line 72).**
For `d ≥ 1`, `2^d` is even, so an aligned child interval `[r * 2^d, (r + 1) * 2^d)` contains the
even sibling `2 * n` if and only if it contains the odd sibling `2 * n + 1`. -/
theorem aligned_block_not_split_siblings {d : ℕ} (hd : 1 ≤ d) (r n : ℕ) :
    (r * 2 ^ d ≤ 2 * n ∧ 2 * n < (r + 1) * 2 ^ d) ↔
      (r * 2 ^ d ≤ 2 * n + 1 ∧ 2 * n + 1 < (r + 1) * 2 ^ d) := by
  have h1 : r * 2 ^ d = 2 * (r * 2 ^ (d - 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
    ring
  have h2 : (r + 1) * 2 ^ d = 2 * ((r + 1) * 2 ^ (d - 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
    ring
  rw [h1, h2]
  set A := r * 2 ^ (d - 1)
  set B := (r + 1) * 2 ^ (d - 1)
  omega

/-- Even sibling `2 * n` lies in `[r * 2^d, (r + 1) * 2^d)` (`d ≥ 1`) iff parent `n` lies in
`[r * 2^{d-1}, (r + 1) * 2^{d-1})`. -/
theorem mem_aligned_block_even_iff_parent {d : ℕ} (hd : 1 ≤ d) (r n : ℕ) :
    2 * n ∈ Finset.Ico (r * 2 ^ d) ((r + 1) * 2 ^ d) ↔
      n ∈ Finset.Ico (r * 2 ^ (d - 1)) ((r + 1) * 2 ^ (d - 1)) := by
  simp only [Finset.mem_Ico]
  have h1 : r * 2 ^ d = 2 * (r * 2 ^ (d - 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
    ring
  have h2 : (r + 1) * 2 ^ d = 2 * ((r + 1) * 2 ^ (d - 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
    ring
  rw [h1, h2]
  set A := r * 2 ^ (d - 1)
  set B := (r + 1) * 2 ^ (d - 1)
  omega

/-- Odd sibling `2 * n + 1` lies in `[r * 2^d, (r + 1) * 2^d)` (`d ≥ 1`) iff parent `n` lies in
`[r * 2^{d-1}, (r + 1) * 2^{d-1})`. -/
theorem mem_aligned_block_odd_iff_parent {d : ℕ} (hd : 1 ≤ d) (r n : ℕ) :
    2 * n + 1 ∈ Finset.Ico (r * 2 ^ d) ((r + 1) * 2 ^ d) ↔
      n ∈ Finset.Ico (r * 2 ^ (d - 1)) ((r + 1) * 2 ^ (d - 1)) := by
  simp only [Finset.mem_Ico]
  rw [← aligned_block_not_split_siblings hd r n]
  have := mem_aligned_block_even_iff_parent hd r n
  simpa only [Finset.mem_Ico] using this

/-- **Aligned Child-Block Sibling Decomposition (`d ≥ 1`):**
Summing over children `z ∈ [r * 2^d, (r + 1) * 2^d)` equals summing `g (2 * n) + g (2 * n + 1)`
over parents `n ∈ [r * 2^{d-1}, (r + 1) * 2^{d-1})`. -/
theorem sum_aligned_child_block_eq_sum_parent_siblings {d : ℕ} (hd : 1 ≤ d) (r : ℕ)
    (g : ℕ → ℝ) :
    ∑ z ∈ Finset.Ico (r * 2 ^ d) ((r + 1) * 2 ^ d), g z =
      ∑ n ∈ Finset.Ico (r * 2 ^ (d - 1)) ((r + 1) * 2 ^ (d - 1)),
        (g (2 * n) + g (2 * n + 1)) := by
  let P := Finset.Ico (r * 2 ^ (d - 1)) ((r + 1) * 2 ^ (d - 1))
  let E := P.image (fun n => 2 * n)
  let O := P.image (fun n => 2 * n + 1)
  have hdisj : Disjoint E O := by
    rw [Finset.disjoint_left]
    intro z hzE hzO
    rcases Finset.mem_image.mp hzE with ⟨n₁, _, rfl⟩
    rcases Finset.mem_image.mp hzO with ⟨n₂, _, heq⟩
    omega
  have hunion : Finset.Ico (r * 2 ^ d) ((r + 1) * 2 ^ d) = E ∪ O := by
    ext z
    simp only [Finset.mem_union, Finset.mem_image, E, O, P]
    constructor
    · intro hz
      by_cases hev : z % 2 = 0
      · left
        have hz2 : 2 * (z / 2) = z := by omega
        rw [← hz2] at hz
        exact ⟨z / 2, (mem_aligned_block_even_iff_parent hd r (z / 2)).mp hz, hz2⟩
      · right
        have hz2 : 2 * (z / 2) + 1 = z := by omega
        rw [← hz2] at hz
        exact ⟨z / 2, (mem_aligned_block_odd_iff_parent hd r (z / 2)).mp hz, hz2⟩
    · rintro (⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩)
      · exact (mem_aligned_block_even_iff_parent hd r n).mpr hn
      · exact (mem_aligned_block_odd_iff_parent hd r n).mpr hn
  have hinjE : Set.InjOn (fun n : ℕ => 2 * n) ↑P := by
    intro a _ b _ h
    dsimp at h
    omega
  have hinjO : Set.InjOn (fun n : ℕ => 2 * n + 1) ↑P := by
    intro a _ b _ h
    dsimp at h
    omega
  rw [hunion, Finset.sum_union hdisj,
    Finset.sum_image hinjE, Finset.sum_image hinjO, ← Finset.sum_add_distrib]

/-- **Common-Predictor 4-Term Pointwise Inequality with Arbitrary Event `A` (`N4390` §4).**
For any constant predictor `b` and any event `A`,
`1_{f(2n) ≠ f(2n+1)} ≤ 1_{¬A(2n)} + 1_{¬A(2n+1)} + 1_{A(2n) ∧ f(2n) ≠ b} + 1_{A(2n+1) ∧ f(2n+1) ≠ b}`. -/
theorem common_predictor_pointwise_with_exceptions {β : Type*} [DecidableEq β]
    (f : ℕ → β) (A : ℕ → Prop) [DecidablePred A] (b : β) (n : ℕ) :
    (if f (2 * n) ≠ f (2 * n + 1) then (1 : ℝ) else 0) ≤
      (if ¬ A (2 * n) then 1 else 0) +
        (if ¬ A (2 * n + 1) then 1 else 0) +
        (if A (2 * n) ∧ f (2 * n) ≠ b then 1 else 0) +
        (if A (2 * n + 1) ∧ f (2 * n + 1) ≠ b then 1 else 0) := by
  by_cases hneq : f (2 * n) ≠ f (2 * n + 1)
  · rw [if_pos hneq]
    by_cases hA0 : A (2 * n)
    · by_cases hA1 : A (2 * n + 1)
      · by_cases hb0 : f (2 * n) = b
        · have hb1 : f (2 * n + 1) ≠ b := fun hc => hneq (hb0.trans hc.symm)
          simp [hA0, hA1, hb0, hb1]
        · have h0 : A (2 * n) ∧ f (2 * n) ≠ b := ⟨hA0, hb0⟩
          rw [if_pos h0]
          have : 0 ≤ (if ¬ A (2 * n) then (1 : ℝ) else 0) := by positivity
          have : 0 ≤ (if ¬ A (2 * n + 1) then (1 : ℝ) else 0) := by positivity
          have : 0 ≤ (if A (2 * n + 1) ∧ f (2 * n + 1) ≠ b then (1 : ℝ) else 0) := by positivity
          linarith
      · rw [if_pos hA1]
        have : 0 ≤ (if ¬ A (2 * n) then (1 : ℝ) else 0) := by positivity
        have : 0 ≤ (if A (2 * n) ∧ f (2 * n) ≠ b then (1 : ℝ) else 0) := by positivity
        have : 0 ≤ (if A (2 * n + 1) ∧ f (2 * n + 1) ≠ b then (1 : ℝ) else 0) := by positivity
        linarith
    · rw [if_pos hA0]
      have : 0 ≤ (if ¬ A (2 * n + 1) then (1 : ℝ) else 0) := by positivity
      have : 0 ≤ (if A (2 * n) ∧ f (2 * n) ≠ b then (1 : ℝ) else 0) := by positivity
      have : 0 ≤ (if A (2 * n + 1) ∧ f (2 * n + 1) ≠ b then (1 : ℝ) else 0) := by positivity
      linarith
  · rw [if_neg hneq]
    positivity

/-- **Common-Predictor 2-Term Unconditional Pointwise Inequality (`N4390` §4).** -/
theorem common_predictor_pointwise {β : Type*} [DecidableEq β]
    (f : ℕ → β) (b : β) (n : ℕ) :
    (if f (2 * n) ≠ f (2 * n + 1) then (1 : ℝ) else 0) ≤
      (if f (2 * n) ≠ b then 1 else 0) +
        (if f (2 * n + 1) ≠ b then 1 else 0) := by
  have h := common_predictor_pointwise_with_exceptions f (fun _ => True) b n
  simpa using h

/-- **Sharp Active-Pair Pointwise Common-Predictor Inequality (`N4390` §4 line 72:
"An unequal pair is active").**
Whenever `f (2 * n) ≠ f (2 * n + 1) → A (2 * n) ∧ A (2 * n + 1)`, no `¬A` exception terms occur. -/
theorem common_predictor_pointwise_of_active_unequal {β : Type*} [DecidableEq β]
    (f : ℕ → β) (A : ℕ → Prop) [DecidablePred A] (b : β) (n : ℕ)
    (hact : f (2 * n) ≠ f (2 * n + 1) → A (2 * n) ∧ A (2 * n + 1)) :
    (if f (2 * n) ≠ f (2 * n + 1) then (1 : ℝ) else 0) ≤
      (if A (2 * n) ∧ f (2 * n) ≠ b then 1 else 0) +
        (if A (2 * n + 1) ∧ f (2 * n + 1) ≠ b then 1 else 0) := by
  by_cases hneq : f (2 * n) ≠ f (2 * n + 1)
  · obtain ⟨hA0, hA1⟩ := hact hneq
    rw [if_pos hneq]
    by_cases hb0 : f (2 * n) = b
    · have hb1 : f (2 * n + 1) ≠ b := fun hc => hneq (hb0.trans hc.symm)
      simp [hA0, hA1, hb0, hb1]
    · have h0 : A (2 * n) ∧ f (2 * n) ≠ b := ⟨hA0, hb0⟩
      rw [if_pos h0]
      have : 0 ≤ (if A (2 * n + 1) ∧ f (2 * n + 1) ≠ b then (1 : ℝ) else 0) := by positivity
      linarith
  · rw [if_neg hneq]
    positivity

/-- **Aligned-Block Summed Common-Predictor Inequality with `¬A` Exceptions (`d ≥ 1`).** -/
theorem common_predictor_block_sum_with_exceptions {β : Type*} [DecidableEq β]
    {d : ℕ} (hd : 1 ≤ d) (r : ℕ)
    (f : ℕ → β) (A : ℕ → Prop) [DecidablePred A] (b : β) :
    ∑ n ∈ Finset.Ico (r * 2 ^ (d - 1)) ((r + 1) * 2 ^ (d - 1)),
        (if f (2 * n) ≠ f (2 * n + 1) then (1 : ℝ) else 0) ≤
      ∑ z ∈ Finset.Ico (r * 2 ^ d) ((r + 1) * 2 ^ d),
        ((if ¬ A z then (1 : ℝ) else 0) + (if A z ∧ f z ≠ b then 1 else 0)) := by
  rw [sum_aligned_child_block_eq_sum_parent_siblings hd r]
  refine Finset.sum_le_sum fun n _ => ?_
  have h := common_predictor_pointwise_with_exceptions f A b n
  linarith

/-- **Factor-of-Two Active Child Disagreement Fraction Bound on `2^d`-Aligned Blocks (`N4390` §4
line 72).**
*"An unequal pair is active. For any common bit predicted in `I`, the fraction of unequal pairs is
at most twice the fraction of active children disagreeing with that bit."* -/
theorem common_predictor_block_fraction_le_two_mul_active {β : Type*} [DecidableEq β]
    {d : ℕ} (hd : 1 ≤ d) (r : ℕ)
    (f : ℕ → β) (A : ℕ → Prop) [DecidablePred A] (b : β)
    (hact : ∀ n ∈ Finset.Ico (r * 2 ^ (d - 1)) ((r + 1) * 2 ^ (d - 1)),
      f (2 * n) ≠ f (2 * n + 1) → A (2 * n) ∧ A (2 * n + 1)) :
    (∑ n ∈ Finset.Ico (r * 2 ^ (d - 1)) ((r + 1) * 2 ^ (d - 1)),
        (if f (2 * n) ≠ f (2 * n + 1) then (1 : ℝ) else 0)) / (2 : ℝ) ^ (d - 1) ≤
      2 * ((∑ z ∈ Finset.Ico (r * 2 ^ d) ((r + 1) * 2 ^ d),
        (if A z ∧ f z ≠ b then (1 : ℝ) else 0)) / (2 : ℝ) ^ d) := by
  have hsum :
      ∑ n ∈ Finset.Ico (r * 2 ^ (d - 1)) ((r + 1) * 2 ^ (d - 1)),
          (if f (2 * n) ≠ f (2 * n + 1) then (1 : ℝ) else 0) ≤
        ∑ z ∈ Finset.Ico (r * 2 ^ d) ((r + 1) * 2 ^ d),
          (if A z ∧ f z ≠ b then (1 : ℝ) else 0) := by
    rw [sum_aligned_child_block_eq_sum_parent_siblings hd r]
    refine Finset.sum_le_sum fun n hn => ?_
    exact common_predictor_pointwise_of_active_unequal f A b n (hact n hn)
  have hpow : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (d - 1) := by positivity
  calc
    (∑ n ∈ Finset.Ico (r * 2 ^ (d - 1)) ((r + 1) * 2 ^ (d - 1)),
        (if f (2 * n) ≠ f (2 * n + 1) then (1 : ℝ) else 0)) / (2 : ℝ) ^ (d - 1)
        ≤ (∑ z ∈ Finset.Ico (r * 2 ^ d) ((r + 1) * 2 ^ d),
            (if A z ∧ f z ≠ b then (1 : ℝ) else 0)) / (2 : ℝ) ^ (d - 1) :=
          div_le_div_of_nonneg_right hsum (le_of_lt hpos)
    _ = 2 * ((∑ z ∈ Finset.Ico (r * 2 ^ d) ((r + 1) * 2 ^ d),
          (if A z ∧ f z ≠ b then (1 : ℝ) else 0)) / (2 : ℝ) ^ d) := by
          rw [hpow]
          field_simp

/-- **Random-Predictor-Averaged Active Disagreement Bound on `2^d`-Aligned Blocks (`N4390` §4
lines 72–73).**
*"This remains true on averaging a random prediction independent of the child given `I`."* -/
theorem common_random_predictor_block_fraction_le_two_mul_active
    {β γ : Type*} [DecidableEq β]
    {d : ℕ} (hd : 1 ≤ d) (r : ℕ)
    (f : ℕ → β) (A : ℕ → Prop) [DecidablePred A]
    (Ω : Finset γ) (μ : γ → ℝ) (b : γ → β)
    (hμ_nonneg : ∀ ω ∈ Ω, 0 ≤ μ ω)
    (hμ_sum : ∑ ω ∈ Ω, μ ω = 1)
    (hact : ∀ n ∈ Finset.Ico (r * 2 ^ (d - 1)) ((r + 1) * 2 ^ (d - 1)),
      f (2 * n) ≠ f (2 * n + 1) → A (2 * n) ∧ A (2 * n + 1)) :
    (∑ n ∈ Finset.Ico (r * 2 ^ (d - 1)) ((r + 1) * 2 ^ (d - 1)),
        (if f (2 * n) ≠ f (2 * n + 1) then (1 : ℝ) else 0)) / (2 : ℝ) ^ (d - 1) ≤
      2 * (∑ ω ∈ Ω, μ ω * ((∑ z ∈ Finset.Ico (r * 2 ^ d) ((r + 1) * 2 ^ d),
        (if A z ∧ f z ≠ b ω then (1 : ℝ) else 0)) / (2 : ℝ) ^ d)) := by
  let LHS :=
    (∑ n ∈ Finset.Ico (r * 2 ^ (d - 1)) ((r + 1) * 2 ^ (d - 1)),
      (if f (2 * n) ≠ f (2 * n + 1) then (1 : ℝ) else 0)) / (2 : ℝ) ^ (d - 1)
  calc
    LHS = (∑ ω ∈ Ω, μ ω) * LHS := by rw [hμ_sum, one_mul]
    _ = ∑ ω ∈ Ω, μ ω * LHS := Finset.sum_mul _ _ _
    _ ≤ ∑ ω ∈ Ω, μ ω * (2 * ((∑ z ∈ Finset.Ico (r * 2 ^ d) ((r + 1) * 2 ^ d),
          (if A z ∧ f z ≠ b ω then (1 : ℝ) else 0)) / (2 : ℝ) ^ d)) := by
          refine Finset.sum_le_sum fun ω hω => ?_
          exact mul_le_mul_of_nonneg_left
            (common_predictor_block_fraction_le_two_mul_active hd r f A (b ω) hact)
            (hμ_nonneg ω hω)
    _ = 2 * (∑ ω ∈ Ω, μ ω * ((∑ z ∈ Finset.Ico (r * 2 ^ d) ((r + 1) * 2 ^ d),
          (if A z ∧ f z ≠ b ω then (1 : ℝ) else 0)) / (2 : ℝ) ^ d)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ => ?_
          ring

/-!
## §5. Parameter Choice `a = ⌈m^{1/4}⌉, L = ⌊m/3⌋, d = ⌈m^{3/4}⌉` & `m^{-1/8}` Doubling-Band
Summability (`N4390` §§1, 5, 6, 7)
-/

/-- Converse-direction error functional `E_0` from `N4390` §1 Eq. (1). -/
noncomputable def errorE0 (m a C L : ℝ) : ℝ :=
  1 / Real.sqrt m + (Real.sqrt m / a) * Real.sqrt ((a + C) / L)

/-- Full two-way error functional `E` from `N4390` §1 Eq. (1). -/
noncomputable def errorE (m a C L d : ℝ) : ℝ :=
  errorE0 m a C L + d ^ (-(1 / 6 : ℝ)) + Real.sqrt (d / m) + a / Real.sqrt d

/-- Quarter-power stride exponent `a(m) = ⌈m^{1/4}⌉` (`N4390` §1 line 30). -/
noncomputable def paramA (m : ℕ) : ℕ :=
  Nat.ceil ((m : ℝ) ^ (1 / 4 : ℝ))

/-- Progression-length binary exponent `L(m) = ⌊m / 3⌋` (`N4390` §1 line 30). -/
def paramL (m : ℕ) : ℕ :=
  m / 3

/-- Aligned-block binary width `d(m) = ⌈m^{3/4}⌉` (`N4390` §1 line 30). -/
noncomputable def paramD (m : ℕ) : ℕ :=
  Nat.ceil ((m : ℝ) ^ (3 / 4 : ℝ))

/-- Offset binary bound `C(m) = 2 * a(m)`, covering `|c(n)| ≤ 3^a ≤ 4^a = 2^{2a}` (`N4390` §1
line 30). -/
noncomputable def paramC (m : ℕ) : ℕ :=
  2 * paramA m

/-- **`|c(n)| ≤ 3^a` Admissibility:** `3 ^ paramA m ≤ 2 ^ paramC m` for every `m : ℕ`. -/
theorem three_pow_paramA_le_two_pow_paramC (m : ℕ) :
    3 ^ paramA m ≤ 2 ^ paramC m := by
  unfold paramC
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by decide : 3 ≤ 2 ^ 2) (paramA m)

/-- **Window-Scale `H` Exponent Balance (`N4390` §4 line 65 & §6 line 117).**
Whenever `0 < d` and `d^{2/3} ≤ H`, the binomial concentration exponent satisfies
`d^{1/3} ≤ H^2 / d`, and at the optimal lower endpoint `H = d^{2/3}` the replacement loss
`√(H / d)` equals `d^{-1/6}`. -/
theorem window_scale_H_exponent_balance {d H : ℝ} (hd : 0 < d) (hH : d ^ (2 / 3 : ℝ) ≤ H) :
    d ^ (1 / 3 : ℝ) ≤ H ^ 2 / d ∧
      Real.sqrt (d ^ (2 / 3 : ℝ) / d) = d ^ (-(1 / 6 : ℝ)) := by
  have hd_nn : 0 ≤ d := le_of_lt hd
  have hd23_pos : 0 < d ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hd _
  constructor
  · have hsq : (d ^ (2 / 3 : ℝ)) ^ 2 ≤ H ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hd23_pos) hH 2
    have hpow : (d ^ (2 / 3 : ℝ)) ^ 2 = d ^ (1 / 3 : ℝ) * d := by
      calc
        (d ^ (2 / 3 : ℝ)) ^ 2 = (d ^ (2 / 3 : ℝ)) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
        _ = d ^ ((2 / 3 : ℝ) * 2) := (Real.rpow_mul hd_nn _ _).symm
        _ = d ^ ((1 / 3 : ℝ) + 1) := by norm_num
        _ = d ^ (1 / 3 : ℝ) * d ^ (1 : ℝ) := Real.rpow_add hd _ _
        _ = d ^ (1 / 3 : ℝ) * d := by rw [Real.rpow_one]
    rw [hpow] at hsq
    exact (le_div_iff₀ hd).mpr hsq
  · rw [Real.sqrt_eq_rpow]
    have hquot : d ^ (2 / 3 : ℝ) / d = d ^ (-(1 / 3 : ℝ)) := by
      calc
        d ^ (2 / 3 : ℝ) / d = d ^ (2 / 3 : ℝ) / d ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = d ^ ((2 / 3 : ℝ) - 1) := (Real.rpow_sub hd _ _).symm
        _ = d ^ (-(1 / 3 : ℝ)) := by norm_num
    rw [hquot, ← Real.rpow_mul hd_nn]
    norm_num

/-- Two-sided sandwich bounds on `paramA m = ⌈m^{1/4}⌉` and `paramD m = ⌈m^{3/4}⌉` for `m ≥ 1`. -/
theorem params_bounds_of_pos {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) ^ (1 / 4 : ℝ) ≤ (paramA m : ℝ) ∧
      (paramA m : ℝ) ≤ 2 * (m : ℝ) ^ (1 / 4 : ℝ) ∧
      (m : ℝ) ^ (3 / 4 : ℝ) ≤ (paramD m : ℝ) ∧
      (paramD m : ℝ) ≤ 2 * (m : ℝ) ^ (3 / 4 : ℝ) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have ha_ge_one : (1 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by
    simpa using Real.rpow_le_rpow (by norm_num) hm1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hd_ge_one : (1 : ℝ) ≤ (m : ℝ) ^ (3 / 4 : ℝ) := by
    simpa using Real.rpow_le_rpow (by norm_num) hm1 (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have ha_lo : (m : ℝ) ^ (1 / 4 : ℝ) ≤ (paramA m : ℝ) := Nat.le_ceil _
  have hd_lo : (m : ℝ) ^ (3 / 4 : ℝ) ≤ (paramD m : ℝ) := Nat.le_ceil _
  have ha_hi : (paramA m : ℝ) ≤ 2 * (m : ℝ) ^ (1 / 4 : ℝ) := by
    have hlt : (paramA m : ℝ) < (m : ℝ) ^ (1 / 4 : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    linarith
  have hd_hi : (paramD m : ℝ) ≤ 2 * (m : ℝ) ^ (3 / 4 : ℝ) := by
    have hlt : (paramD m : ℝ) < (m : ℝ) ^ (3 / 4 : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    linarith
  exact ⟨ha_lo, ha_hi, hd_lo, hd_hi⟩

private lemma eighth_root_powers {x : ℝ} (hx : 0 < x) :
    let u := x ^ (1 / 8 : ℝ)
    0 < u ∧
      u ^ 2 = x ^ (1 / 4 : ℝ) ∧
      u ^ 4 = Real.sqrt x ∧
      u ^ 6 = x ^ (3 / 4 : ℝ) ∧
      u ^ 8 = x ∧
      1 / u = x ^ (-(1 / 8 : ℝ)) := by
  dsimp
  have hx_nn : 0 ≤ x := le_of_lt hx
  have hu_pos : 0 < x ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hx _
  have hpow : ∀ n : ℕ, (x ^ (1 / 8 : ℝ)) ^ n = x ^ ((1 / 8 : ℝ) * (n : ℝ)) := by
    intro n
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_nn]
  have hu2 : (x ^ (1 / 8 : ℝ)) ^ 2 = x ^ (1 / 4 : ℝ) := by
    rw [hpow 2]; norm_num
  have hu4 : (x ^ (1 / 8 : ℝ)) ^ 4 = Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, hpow 4]; norm_num
  have hu6 : (x ^ (1 / 8 : ℝ)) ^ 6 = x ^ (3 / 4 : ℝ) := by
    rw [hpow 6]; norm_num
  have hu8 : (x ^ (1 / 8 : ℝ)) ^ 8 = x := by
    rw [hpow 8]; norm_num
  have hinv : 1 / (x ^ (1 / 8 : ℝ)) = x ^ (-(1 / 8 : ℝ)) := by
    rw [one_div, ← Real.rpow_neg hx_nn]
  exact ⟨hu_pos, hu2, hu4, hu6, hu8, hinv⟩

/-- **Full Admissibility of the Quarter-Power Choice in `N4390` §1 (lines 11–20 & 30).**
For `m ≥ 1001 ^ 4`, `a = paramA m`, `L = paramL m`, `C = paramC m`, `d = paramD m` simultaneously
satisfy `1 ≤ a ≤ √m`, `1 ≤ L ≤ m / 3`, `3^a ≤ 2^C ∧ C ≤ m / 3`, and `√m / 2 ≤ d ≤ m / 1000`. -/
theorem params_admissible_N4390 {m : ℕ} (hm : 1001 ^ 4 ≤ m) :
    (1 ≤ paramA m ∧ (paramA m : ℝ) ≤ Real.sqrt (m : ℝ)) ∧
      (1 ≤ paramL m ∧ 3 * paramL m ≤ m) ∧
      (3 ^ paramA m ≤ 2 ^ paramC m ∧ 3 * paramC m ≤ m) ∧
      (Real.sqrt (m : ℝ) / 2 ≤ (paramD m : ℝ) ∧ 1000 * paramD m ≤ m) := by
  have hm1 : 1 ≤ m := le_trans (by decide : 1 ≤ 1001 ^ 4) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  obtain ⟨hu_pos, hu2, hu4, hu6, hu8, _⟩ := eighth_root_powers hm_pos
  obtain ⟨ha_lo, _, hd_lo, _⟩ := params_bounds_of_pos hm1
  let u := (m : ℝ) ^ (1 / 8 : ℝ)
  have hu2_ge : (1001 : ℝ) ≤ u ^ 2 := by
    have hm_ge : ((1001 : ℝ) ^ 4) ≤ (m : ℝ) := by exact_mod_cast hm
    have hpow4 : ((1001 : ℝ) ^ 4) ^ (1 / 4 : ℝ) = (1001 : ℝ) := by
      rw [← Real.rpow_natCast (1001 : ℝ) 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1001)]
      norm_num
    have hr := Real.rpow_le_rpow (by positivity) hm_ge (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [hpow4, ← hu2] at hr
    exact hr
  have ha_lt_add : (paramA m : ℝ) < u ^ 2 + 1 := by
    rw [hu2]
    exact Nat.ceil_lt_add_one (by positivity)
  have hd_lt_add : (paramD m : ℝ) < u ^ 6 + 1 := by
    rw [hu6]
    exact Nat.ceil_lt_add_one (by positivity)
  have ha_pos : 1 ≤ paramA m := by
    have : (1 : ℝ) ≤ (paramA m : ℝ) := by linarith
    exact_mod_cast this
  have ha_le_sqrt : (paramA m : ℝ) ≤ Real.sqrt (m : ℝ) := by
    rw [← hu4]
    have hsq : u ^ 2 + 1 ≤ u ^ 4 := by
      have : (1001 : ℝ) ^ 2 ≤ (u ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hu2_ge 2
      nlinarith
    linarith
  have hL : 1 ≤ paramL m ∧ 3 * paramL m ≤ m := by
    unfold paramL
    exact ⟨by omega, Nat.mul_div_le m 3⟩
  have hC_le : 3 * paramC m ≤ m := by
    have hreal : (6 : ℝ) * (paramA m : ℝ) ≤ (m : ℝ) := by
      rw [← hu8]
      have hu4_ge : (1001 : ℝ) ^ 2 ≤ u ^ 4 := by nlinarith
      have hu8_ge : (1001 : ℝ) ^ 3 * u ^ 2 ≤ u ^ 8 := by
        have hu6_ge : (1001 : ℝ) ^ 3 ≤ u ^ 6 := by nlinarith
        nlinarith
      nlinarith
    unfold paramC
    have hnat : 6 * paramA m ≤ m := by exact_mod_cast hreal
    omega
  have hd_lo' : Real.sqrt (m : ℝ) / 2 ≤ (paramD m : ℝ) := by
    rw [← hu4]
    rw [← hu6] at hd_lo
    have hu4_le_u6 : u ^ 4 ≤ u ^ 6 := by nlinarith
    linarith
  have hd_hi' : 1000 * paramD m ≤ m := by
    have hreal : (1000 : ℝ) * (paramD m : ℝ) < (m : ℝ) + 1 := by
      rw [← hu8]
      have h1001 : (1001 : ℝ) * u ^ 6 ≤ u ^ 8 := by nlinarith
      have hu6_ge : (1001 : ℝ) ^ 3 ≤ u ^ 6 := by nlinarith
      nlinarith
    have hnat : 1000 * paramD m < m + 1 := by exact_mod_cast hreal
    omega
  exact ⟨⟨ha_pos, ha_le_sqrt⟩, hL, ⟨three_pow_paramA_le_two_pow_paramC m, hC_le⟩,
    ⟨hd_lo', hd_hi'⟩⟩

/-- **Converse Error Bound `E_0 ≤ 5 * m^{-1/8}` (`m ≥ 6`, `0 ≤ C ≤ 2 * a(m)`).** -/
theorem errorE0_le_five_mul_rpow_neg_eighth {m : ℕ} (hm : 6 ≤ m) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : C ≤ (paramC m : ℝ)) :
    0 ≤ errorE0 (m : ℝ) (paramA m : ℝ) C (paramL m : ℝ) ∧
      errorE0 (m : ℝ) (paramA m : ℝ) C (paramL m : ℝ) ≤ 5 * (m : ℝ) ^ (-(1 / 8 : ℝ)) := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  obtain ⟨hu_pos, hu2, hu4, _, hu8, hinv⟩ := eighth_root_powers hm_pos
  obtain ⟨ha_lo, _, _, _⟩ := params_bounds_of_pos hm1
  let u := (m : ℝ) ^ (1 / 8 : ℝ)
  have hu_ge_one : (1 : ℝ) ≤ u := by
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    simpa [u] using Real.rpow_le_rpow (by norm_num) hm_ge1 (by norm_num : (0 : ℝ) ≤ 1 / 8)
  let a := (paramA m : ℝ)
  let L := (paramL m : ℝ)
  have ha_ge_u2 : u ^ 2 ≤ a := by
    dsimp [u, a]
    rw [hu2]
    exact ha_lo
  have ha_pos : 0 < a := by
    have : 0 < u ^ 2 := by positivity
    linarith
  have hL_ge : (m : ℝ) / 4 ≤ L := by
    have hnat : m ≤ 4 * (m / 3) := by omega
    have hcast : (m : ℝ) ≤ 4 * (paramL m : ℝ) := by
      unfold paramL
      exact_mod_cast hnat
    dsimp [L]
    linarith
  have hL_pos : 0 < L := by linarith
  have hC_le : C ≤ 2 * a := by
    unfold paramC at hC
    push_cast at hC
    exact hC
  have hE0_nn : 0 ≤ errorE0 (m : ℝ) a C L := by
    unfold errorE0
    have h1 : 0 ≤ 1 / Real.sqrt (m : ℝ) := by positivity
    have h2 : 0 ≤ (Real.sqrt (m : ℝ) / a) * Real.sqrt ((a + C) / L) :=
      mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (le_of_lt ha_pos)) (Real.sqrt_nonneg _)
    linarith
  refine ⟨hE0_nn, ?_⟩
  -- Term 1: `1 / √m = 1 / u^4 ≤ 1 / u = m^{-1/8}`
  have ht1 : 1 / Real.sqrt (m : ℝ) ≤ (m : ℝ) ^ (-(1 / 8 : ℝ)) := by
    rw [← hinv, ← hu4]
    have hu_le_u4 : u ≤ u ^ 4 := by
      have : u ^ 1 ≤ u ^ 4 := pow_le_pow_right₀ hu_ge_one (by decide : 1 ≤ 4)
      simpa using this
    exact one_div_le_one_div_of_le hu_pos hu_le_u4
  -- Term 2: `(√m / a) * √((a + C) / L) ≤ 4 / u = 4 * m^{-1/8}`
  have ht2 : (Real.sqrt (m : ℝ) / a) * Real.sqrt ((a + C) / L) ≤
      4 * (m : ℝ) ^ (-(1 / 8 : ℝ)) := by
    have haCL_nn : 0 ≤ (a + C) / L := div_nonneg (by linarith) (le_of_lt hL_pos)
    have haCL_le : (a + C) / L ≤ (12 * a) / u ^ 8 := by
      have hnum : a + C ≤ 3 * a := by linarith
      have hden : u ^ 8 / 4 ≤ L := by
        change ((m : ℝ) ^ (1 / 8 : ℝ)) ^ 8 / 4 ≤ L
        rw [hu8]
        exact hL_ge
      have hu8_div4_pos : 0 < u ^ 8 / 4 := by positivity
      calc
        (a + C) / L ≤ (3 * a) / L := div_le_div_of_nonneg_right hnum (le_of_lt hL_pos)
        _ ≤ (3 * a) / (u ^ 8 / 4) :=
              div_le_div_of_nonneg_left (by positivity) hu8_div4_pos hden
        _ = (12 * a) / u ^ 8 := by ring
    have hsq : ((Real.sqrt (m : ℝ) / a) * Real.sqrt ((a + C) / L)) ^ 2 ≤ (4 / u) ^ 2 := by
      have hlhs_sq :
          ((Real.sqrt (m : ℝ) / a) * Real.sqrt ((a + C) / L)) ^ 2 =
            (u ^ 8 / a ^ 2) * ((a + C) / L) := by
        rw [mul_pow, div_pow, Real.sq_sqrt (le_of_lt hm_pos), Real.sq_sqrt haCL_nn]
        change (m : ℝ) / a ^ 2 * ((a + C) / L) =
          (((m : ℝ) ^ (1 / 8 : ℝ)) ^ 8 / a ^ 2) * ((a + C) / L)
        rw [hu8]
      rw [hlhs_sq]
      calc
        (u ^ 8 / a ^ 2) * ((a + C) / L)
            ≤ (u ^ 8 / a ^ 2) * ((12 * a) / u ^ 8) :=
              mul_le_mul_of_nonneg_left haCL_le (by positivity)
        _ = 12 / a := by
              have hu8_ne : u ^ 8 ≠ 0 := by positivity
              have ha_ne : a ≠ 0 := ha_pos.ne'
              field_simp
        _ ≤ 12 / u ^ 2 :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) ha_ge_u2
        _ ≤ (4 / u) ^ 2 := by
              rw [div_pow]
              exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have h4u := (abs_le_of_sq_le_sq' hsq (by positivity)).2
    have hrhs : 4 / u = 4 * (m : ℝ) ^ (-(1 / 8 : ℝ)) := by
      rw [← hinv]
      ring
    rwa [hrhs] at h4u
  unfold errorE0
  change 1 / Real.sqrt (m : ℝ) + (Real.sqrt (m : ℝ) / a) * Real.sqrt ((a + C) / L) ≤
    5 * (m : ℝ) ^ (-(1 / 8 : ℝ))
  linarith

/-- **Full Five-Term Error Decay `E ≤ 10 * m^{-1/8}` (`N4390` §1 line 30).**
For every `m ≥ 6` and offset exponent `0 ≤ C ≤ 2 * ⌈m^{1/4}⌉`, choosing `a = ⌈m^{1/4}⌉`,
`L = ⌊m / 3⌋`, and `d = ⌈m^{3/4}⌉` balances all four leading error terms at `m^{-1/8}` and
satisfies `E ≤ 10 * m^{-1/8}`. -/
theorem errorE_le_ten_mul_rpow_neg_eighth {m : ℕ} (hm : 6 ≤ m) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : C ≤ (paramC m : ℝ)) :
    0 ≤ errorE (m : ℝ) (paramA m : ℝ) C (paramL m : ℝ) (paramD m : ℝ) ∧
      errorE (m : ℝ) (paramA m : ℝ) C (paramL m : ℝ) (paramD m : ℝ) ≤
        10 * (m : ℝ) ^ (-(1 / 8 : ℝ)) := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  obtain ⟨hu_pos, hu2, _, hu6, hu8, hinv⟩ := eighth_root_powers hm_pos
  obtain ⟨ha_lo, ha_hi, hd_lo, hd_hi⟩ := params_bounds_of_pos hm1
  obtain ⟨hE0_nn, hE0_le⟩ := errorE0_le_five_mul_rpow_neg_eighth hm hC0 hC
  let u := (m : ℝ) ^ (1 / 8 : ℝ)
  let a := (paramA m : ℝ)
  let d := (paramD m : ℝ)
  have ha_lo_u : u ^ 2 ≤ a := by dsimp [u, a]; rw [hu2]; exact ha_lo
  have ha_hi_u : a ≤ 2 * u ^ 2 := by dsimp [u, a]; rw [hu2]; exact ha_hi
  have hd_lo_u : u ^ 6 ≤ d := by dsimp [u, d]; rw [hu6]; exact hd_lo
  have hd_hi_u : d ≤ 2 * u ^ 6 := by dsimp [u, d]; rw [hu6]; exact hd_hi
  have ha_nn : 0 ≤ a := by
    have : 0 < u ^ 2 := by positivity
    linarith
  have hd_pos : 0 < d := by
    have : 0 < u ^ 6 := by positivity
    linarith
  -- Term 3: `d^{-1/6} ≤ (u^6)^{-1/6} = 1 / u = m^{-1/8}`
  have ht3 : d ^ (-(1 / 6 : ℝ)) ≤ (m : ℝ) ^ (-(1 / 8 : ℝ)) := by
    rw [← hinv]
    have hu6_pos : 0 < u ^ 6 := by positivity
    have hpow_le : (u ^ 6) ^ (1 / 6 : ℝ) ≤ d ^ (1 / 6 : ℝ) :=
      Real.rpow_le_rpow (le_of_lt hu6_pos) hd_lo_u (by norm_num)
    have hu6_sixth : (u ^ 6) ^ (1 / 6 : ℝ) = u := by
      rw [← Real.rpow_natCast u 6, ← Real.rpow_mul (le_of_lt hu_pos)]
      norm_num
      rfl
    rw [hu6_sixth] at hpow_le
    rw [Real.rpow_neg (le_of_lt hd_pos), ← one_div]
    exact one_div_le_one_div_of_le hu_pos hpow_le
  -- Term 4: `√(d / m) ≤ 2 / u = 2 * m^{-1/8}`
  have ht4 : Real.sqrt (d / (m : ℝ)) ≤ 2 * (m : ℝ) ^ (-(1 / 8 : ℝ)) := by
    have hdm_nn : 0 ≤ d / (m : ℝ) := div_nonneg (le_of_lt hd_pos) (le_of_lt hm_pos)
    have hsq : (Real.sqrt (d / (m : ℝ))) ^ 2 ≤ (2 / u) ^ 2 := by
      rw [Real.sq_sqrt hdm_nn]
      have hm_eq : (m : ℝ) = u ^ 8 := hu8.symm
      rw [hm_eq]
      calc
        d / u ^ 8 ≤ (2 * u ^ 6) / u ^ 8 :=
          div_le_div_of_nonneg_right hd_hi_u (by positivity)
        _ = 2 / u ^ 2 := by
          have hu_ne : u ≠ 0 := hu_pos.ne'
          field_simp
        _ ≤ (2 / u) ^ 2 := by
          rw [div_pow]
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have h2u := (abs_le_of_sq_le_sq' hsq (by positivity)).2
    have hrhs : 2 / u = 2 * (m : ℝ) ^ (-(1 / 8 : ℝ)) := by
      rw [← hinv]
      ring
    rwa [hrhs] at h2u
  -- Term 5: `a / √d ≤ 2 / u = 2 * m^{-1/8}`
  have ht5 : a / Real.sqrt d ≤ 2 * (m : ℝ) ^ (-(1 / 8 : ℝ)) := by
    have hu3_le_sqrtd : u ^ 3 ≤ Real.sqrt d := by
      have hsq : (u ^ 3) ^ 2 ≤ (Real.sqrt d) ^ 2 := by
        rw [Real.sq_sqrt (le_of_lt hd_pos)]
        have hp : (u ^ 3) ^ 2 = u ^ 6 := by ring
        rw [hp]
        exact hd_lo_u
      exact (abs_le_of_sq_le_sq' hsq (Real.sqrt_nonneg d)).2
    have h2u : a / Real.sqrt d ≤ 2 / u := by
      calc
        a / Real.sqrt d ≤ a / u ^ 3 :=
          div_le_div_of_nonneg_left ha_nn (by positivity) hu3_le_sqrtd
        _ ≤ (2 * u ^ 2) / u ^ 3 :=
          div_le_div_of_nonneg_right ha_hi_u (by positivity)
        _ = 2 / u := by
          have hu_ne : u ≠ 0 := hu_pos.ne'
          field_simp
    have hrhs : 2 / u = 2 * (m : ℝ) ^ (-(1 / 8 : ℝ)) := by
      rw [← hinv]
      ring
    rwa [hrhs] at h2u
  have hE_nn : 0 ≤ errorE (m : ℝ) a C (paramL m : ℝ) d := by
    unfold errorE
    have h3_nn : 0 ≤ d ^ (-(1 / 6 : ℝ)) := Real.rpow_nonneg (le_of_lt hd_pos) _
    have h4_nn : 0 ≤ Real.sqrt (d / (m : ℝ)) := Real.sqrt_nonneg _
    have h5_nn : 0 ≤ a / Real.sqrt d := div_nonneg ha_nn (Real.sqrt_nonneg _)
    linarith
  refine ⟨hE_nn, ?_⟩
  unfold errorE
  change errorE0 (m : ℝ) a C (paramL m : ℝ) + d ^ (-(1 / 6 : ℝ)) +
      Real.sqrt (d / (m : ℝ)) + a / Real.sqrt d ≤
    10 * (m : ℝ) ^ (-(1 / 8 : ℝ))
  linarith

/-- Bandwise evaluated error `E` at level `m` with offset binary exponent `C m`. -/
noncomputable def bandErrorE (m : ℕ) (C : ℕ → ℝ) : ℝ :=
  errorE (m : ℝ) (paramA m : ℝ) (C m) (paramL m : ℝ) (paramD m : ℝ)

/-- Elementary upper bound `(1 - 2^{-1/8})⁻¹ ≤ 16` via `1 - r^8 = 1/2 = (1 - r)(1 + r + … + r^7)`. -/
theorem inv_one_sub_two_rpow_neg_eighth_le :
    0 ≤ (2 : ℝ) ^ (-(1 / 8 : ℝ)) ∧
      (2 : ℝ) ^ (-(1 / 8 : ℝ)) < 1 ∧
      (1 - (2 : ℝ) ^ (-(1 / 8 : ℝ)))⁻¹ ≤ 16 := by
  let r := (2 : ℝ) ^ (-(1 / 8 : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr8 : r ^ 8 = (1 / 2 : ℝ) := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hr_lt_one : r < 1 := by
    by_contra hge
    have h1 : (1 : ℝ) ≤ r := le_of_not_gt hge
    have h8 : (1 : ℝ) ^ 8 ≤ r ^ 8 := pow_le_pow_left₀ (by norm_num) h1 8
    rw [hr8] at h8
    norm_num at h8
  have hsum_le_8 :
      1 + r + r ^ 2 + r ^ 3 + r ^ 4 + r ^ 5 + r ^ 6 + r ^ 7 ≤ 8 := by
    have hp : ∀ k : ℕ, r ^ k ≤ 1 := fun k => pow_le_one₀ (le_of_lt hr_pos) (le_of_lt hr_lt_one)
    have h1 := hp 1; have h2 := hp 2; have h3 := hp 3; have h4 := hp 4
    have h5 := hp 5; have h6 := hp 6; have h7 := hp 7
    linarith
  have hfac :
      (1 - r) * (1 + r + r ^ 2 + r ^ 3 + r ^ 4 + r ^ 5 + r ^ 6 + r ^ 7) = 1 - r ^ 8 := by
    ring
  have h16 : (1 / 16 : ℝ) ≤ 1 - r := by
    have hmul :
        (1 - r) * (1 + r + r ^ 2 + r ^ 3 + r ^ 4 + r ^ 5 + r ^ 6 + r ^ 7) ≤ (1 - r) * 8 :=
      mul_le_mul_of_nonneg_left hsum_le_8 (by linarith)
    rw [hfac, hr8] at hmul
    linarith
  have hinv_le : (1 - r)⁻¹ ≤ 16 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 16) h16
    simpa [one_div] using h
  exact ⟨le_of_lt hr_pos, hr_lt_one, hinv_le⟩

/-- **Doubling-Band Summability & Explicit `O(b^{-1/8})` Total Error Bound (`N4390` §1 line 30 &
§7 Eq. (7)).**
Across all doubling bands `m_k = b * 2^k` (`b ≥ 6`), `k ↦ bandErrorE (b * 2^k) C` is summable and
both every finite window sum and the infinite `tsum` are bounded by `160 * b^{-1/8}`. -/
theorem doubling_band_errorE_summable_and_tsum_le {b : ℕ} (hb : 6 ≤ b) (C : ℕ → ℝ)
    (hC0 : ∀ k : ℕ, 0 ≤ C (b * 2 ^ k))
    (hC : ∀ k : ℕ, C (b * 2 ^ k) ≤ (paramC (b * 2 ^ k) : ℝ)) :
    Summable (fun k : ℕ => bandErrorE (b * 2 ^ k) C) ∧
      (∀ K : ℕ, ∑ k ∈ Finset.range K, bandErrorE (b * 2 ^ k) C ≤
        160 * (b : ℝ) ^ (-(1 / 8 : ℝ))) ∧
      (∑' k : ℕ, bandErrorE (b * 2 ^ k) C) ≤ 160 * (b : ℝ) ^ (-(1 / 8 : ℝ)) := by
  let r := (2 : ℝ) ^ (-(1 / 8 : ℝ))
  obtain ⟨hr_nn, hr_lt_one, hinv16⟩ := inv_one_sub_two_rpow_neg_eighth_le
  have hb_nn : (0 : ℝ) ≤ (b : ℝ) := by positivity
  let g : ℕ → ℝ := fun k => (10 * (b : ℝ) ^ (-(1 / 8 : ℝ))) * r ^ k
  have hg_summable : Summable g :=
    (summable_geometric_of_lt_one hr_nn hr_lt_one).mul_left _
  have hterm : ∀ k : ℕ, 0 ≤ bandErrorE (b * 2 ^ k) C ∧ bandErrorE (b * 2 ^ k) C ≤ g k := by
    intro k
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hbk : 6 ≤ b * 2 ^ k := by nlinarith
    obtain ⟨hnn, hle⟩ := errorE_le_ten_mul_rpow_neg_eighth hbk (hC0 k) (hC k)
    refine ⟨hnn, ?_⟩
    have hpow_split :
        ((b * 2 ^ k : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) = (b : ℝ) ^ (-(1 / 8 : ℝ)) * r ^ k := by
      push_cast
      rw [Real.mul_rpow hb_nn (by positivity)]
      congr 1
      dsimp [r]
      rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 8 : ℝ))) k,
        ← Real.rpow_mul (by positivity)]
      ring_nf
    unfold bandErrorE
    calc
      errorE ((b * 2 ^ k : ℕ) : ℝ) (paramA (b * 2 ^ k) : ℝ) (C (b * 2 ^ k))
          (paramL (b * 2 ^ k) : ℝ) (paramD (b * 2 ^ k) : ℝ)
          ≤ 10 * ((b * 2 ^ k : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) := hle
      _ = g k := by
          dsimp [g]
          rw [hpow_split]
          ring
  have hband_summable : Summable (fun k : ℕ => bandErrorE (b * 2 ^ k) C) :=
    Summable.of_nonneg_of_le (fun k => (hterm k).1) (fun k => (hterm k).2) hg_summable
  have htsum_g : (∑' k : ℕ, g k) ≤ 160 * (b : ℝ) ^ (-(1 / 8 : ℝ)) := by
    dsimp [g]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt_one]
    have hb_rpow_nn : 0 ≤ (b : ℝ) ^ (-(1 / 8 : ℝ)) := Real.rpow_nonneg hb_nn _
    nlinarith
  have htsum_le :
      (∑' k : ℕ, bandErrorE (b * 2 ^ k) C) ≤ 160 * (b : ℝ) ^ (-(1 / 8 : ℝ)) :=
    (Summable.tsum_le_tsum (fun k => (hterm k).2) hband_summable hg_summable).trans htsum_g
  have hfin_le : ∀ K : ℕ,
      ∑ k ∈ Finset.range K, bandErrorE (b * 2 ^ k) C ≤ 160 * (b : ℝ) ^ (-(1 / 8 : ℝ)) := by
    intro K
    exact (hband_summable.sum_le_tsum (Finset.range K) (fun k _ => (hterm k).1)).trans htsum_le
  exact ⟨hband_summable, hfin_le, htsum_le⟩

/-- **Multi-Band Doubling Transfer Bound (`N4390` §1 Eq. (1) & §7 Eq. (7)).**
Summing any bandwise bound `S_k ≤ κ * (B_k + bandErrorE (b * 2^k) C)` across `K` doubling bands
`m_k = b * 2^k` (`b ≥ 6`) controls total sibling disagreement by `κ * ∑ B_k + 160 * κ * b^{-1/8}`. -/
theorem doubling_bands_total_sibling_le {b : ℕ} (hb : 6 ≤ b) (C : ℕ → ℝ)
    (hC0 : ∀ k : ℕ, 0 ≤ C (b * 2 ^ k))
    (hC : ∀ k : ℕ, C (b * 2 ^ k) ≤ (paramC (b * 2 ^ k) : ℝ))
    {κ : ℝ} (hκ : 0 ≤ κ)
    (S_band B_band : ℕ → ℝ) (K : ℕ)
    (hband : ∀ k < K, S_band k ≤ κ * (B_band k + bandErrorE (b * 2 ^ k) C)) :
    ∑ k ∈ Finset.range K, S_band k ≤
      κ * (∑ k ∈ Finset.range K, B_band k) + 160 * κ * (b : ℝ) ^ (-(1 / 8 : ℝ)) := by
  obtain ⟨_, hfin_le, _⟩ := doubling_band_errorE_summable_and_tsum_le hb C hC0 hC
  calc
    ∑ k ∈ Finset.range K, S_band k
        ≤ ∑ k ∈ Finset.range K, (κ * B_band k + κ * bandErrorE (b * 2 ^ k) C) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have := hband k (Finset.mem_range.mp hk)
          linarith
    _ = κ * (∑ k ∈ Finset.range K, B_band k) +
          κ * (∑ k ∈ Finset.range K, bandErrorE (b * 2 ^ k) C) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ κ * (∑ k ∈ Finset.range K, B_band k) +
          κ * (160 * (b : ℝ) ^ (-(1 / 8 : ℝ))) := by
          exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hfin_le K) hκ)
    _ = κ * (∑ k ∈ Finset.range K, B_band k) + 160 * κ * (b : ℝ) ^ (-(1 / 8 : ℝ)) := by
          ring

end Collatz.TwoWayPowerComparison
