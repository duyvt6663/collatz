import Collatz.Affine
import Mathlib.Data.ZMod.Defs

/-!
# Equal-Elapsed-Time Adjacent Pairs Along One Actual Path (`W1911` / `N4627`)

Machine-checked formalization of the deterministic shortcut-map algebra, center-neighborhood
disjointness, parity-frozen affine slope cancellation, diagonal equal-elapsed-time pair chain,
and exact `{1, 2}` hitting-time shift from **`W1911`** (*"Many adjacent pairs share two exact
futures along one actual path"*, TK517 / `N4627`, inbox `#13656`) for `Collatz.T₁`.

## Main Results (`namespace Collatz.EqualElapsedPairs`)

1. **§1. Exact Adjacent-Pair Opening & 2-Adic Halving Separation (`W1911` §1)**:
   - `T₁_mul_two`, `T₁_mul_two_add_one`: `T₁ (2 * x) = x` and `T₁ (2 * x + 1) = 3 * x + 2`.
   - `T₁_iterate_right_arm`, `oddCount_right_arm`:
     `T₁^[d] (2 ^ d * u) = u` and `oddCount (2 ^ d * u) d = 0`.
   - `T₁_iterate_left_arm`, `oddCount_left_arm`: for `1 ≤ u`,
     `T₁^[d] (2 ^ d * u - 1) = 3 ^ d * u - 1` and `oddCount (2 ^ d * u - 1) d = d`.
   - `right_arm_halving_prefix`, `two_pow_mul_odd_inj`, `rightArm_shift_inj_of_odd`,
     `rightArm_intShift_inj_of_odd`: for odd `u`, the 2-adic halving prefix length of
     `R_d u = 2 ^ d * u` is uniquely `d`, so `R_{D + j₁} u₁ = R_{D + j₂} u₂` with `u₁, u₂` odd
     forces `j₁ = j₂` and `u₁ = u₂`.

2. **§2. Exact Center Disjointness Along One Path (`W1911` §1 lines 51–57)**:
   - `numer_lt_three_pow`, `numer_lt_three_pow_mul_two_pow`, `numer_lt_six_pow`,
     `path_segment_affine_rel`, `path_segment_diff_int`: along `X s = T₁^[s] q`, for `m = a' - a`,
     `2 ^ m * (X a' - X a) = (3 ^ k - 2 ^ m) * X a + B'` with `k = oddCount (X a) m` and
     `0 ≤ B' < 6 ^ m` (in fact `B' < 3 ^ m` and `B' < 3 ^ k * 2 ^ m`).
   - `three_pow_ne_two_pow`, `one_le_abs_three_pow_sub_two_pow`: for `1 ≤ m`,
     `(3 ^ k : ℤ) ≠ 2 ^ m` and `1 ≤ |(3 ^ k : ℤ) - 2 ^ m|`.
   - `center_dist_gt_two_mul_radius`, `center_intervals_disjoint`, `threeParam_rightArm_inj`:
     if `a < a'` and `X a > 2 * R * 2 ^ (a' - a) + 6 ^ (a' - a)`, then
     `|(X a' : ℤ) - X a| > 2 * R`, so `[X a - R, X a + R]` and `[X a' - R, X a' + R]` are
     strictly disjoint, and `(a, j, b) ↦ R_{D + j}(X_a + b)` is injective across odd centers and
     even offsets `|b| ≤ R`.

3. **§3. Parity-Frozen Affine Law, Mod-`2 ^ N` Bijection, & Slope Cancellation (`W1911` §2)**:
   - `parityVector_x_frozen`, `parityVector_y_frozen`, `X_affine_law`, `Y_affine_law`:
     freezing `q = 2 ^ a * u + i` (`1 ≤ i < 2 ^ a`, e.g. odd `i`) freezes all first `a` parities
     of both `q` and `3 ^ D * q - 1`, giving `X_a(u) = 3 ^ k * u + x₀` and
     `Y_a(u) = 3 ^ (D + l) * u + y₀` with `k, l, x₀, y₀` depending only on `(a, D, i)` and sharp
     height bounds `x₀ < 3 ^ a`, `y₀ < 3 ^ (D + a)`.
   - `affineModFin_bijective`, `affineZMod_bijective`, `X_mod_two_pow_bijective`,
     `Y_mod_two_pow_bijective`: exact bijections on `Fin (2 ^ N)` and `ZMod (2 ^ N)`.
   - `exact_slope_cancellation`, `exact_slope_cancellation_indep_u`, `slopeCancelConst_abs_lt`:
     for `Z(u) = 3 ^ (D + j) * (X_a(u) + b) - 1` and `g = j + k - l`,
     `3 ^ ((-g)_+) * Z(u) - 3 ^ (g_+) * Y_a(u) = c'` is completely independent of `u` with
     `|c'| < 3 ^ (D + 2 * a + |j|) * (2 + |b|)`.

4. **§4. Equal-Elapsed-Time Diagonal Chain & `{1, 2}` First-Entry Shift (`W1911` §4 Eq. (4))**:
   - `B`, `B_succ_of_even`, `B_succ_of_odd`, `three_mul_B_lt_B_succ_of_odd`,
     `T₁_iterate_B_sync`: exact recursion and terminal synchronization
     `T₁^[D + K] (B D s q j) = T₁^[s + K] q` for `j ≤ K`.
   - `equal_elapsed_pair_merger`, `equal_elapsed_center_merger`, `equal_elapsed_pair_merger_nat`,
     `general_shifted_pair_merger`:
     all selected shifted pairs `(B_j' - 1, B_j')` (`B_j' = B D s q j + 2 ^ (D + j) * b`) reach
     `(Y_M, X_M)` at the **common elapsed time `D + M - s`** (independent of `j` and `b`), plus
     the general three-parameter `(a, j, b)` merger (`W1911` §1 Eq. (2)).
   - `tau12`, `two_lt_iterate_T₁_of_two_mul_pow_lt`, `tau12_add_eq_of_sync`,
     `equal_elapsed_tau12_shift`, `general_shifted_tau12_shift`, `YM_ne_XM_of_tau12_ne`,
     `shiftedB_inj_across_odd_centers`:
     exact `-s` (and general `+ j - a`) shift of both `{1, 2}` first-entry times in `ℕ∞`
     (allowing `⊤`), distinct terminal futures `Y_M ≠ X_M`, and pairwise distinctness of all
     `(j, b)` adjacent pairs across odd centers `X_{s + j}`.
-/

namespace Collatz.EqualElapsedPairs

open Collatz.Cycles Collatz.Affine

/-! ## §1. Exact Adjacent-Pair Opening & 2-Adic Halving Separation (`W1911` §1) -/

/-- Left arm `L_d(u) = 2 ^ d * u - 1` of the `d`-spaced adjacent pair (`W1911` §1 line 16). -/
def leftArm (d u : ℕ) : ℕ := 2 ^ d * u - 1

/-- Right arm `R_d(u) = 2 ^ d * u` of the `d`-spaced adjacent pair (`W1911` §1 line 16). -/
def rightArm (d u : ℕ) : ℕ := 2 ^ d * u

/-- On even inputs `2 * x`, the shortcut map `T₁` halves: `T₁ (2 * x) = x`. -/
lemma T₁_mul_two (x : ℕ) : T₁ (2 * x) = x := by
  unfold T₁
  split_ifs <;> omega

/-- On odd inputs `2 * x + 1`, the shortcut map `T₁` satisfies `T₁ (2 * x + 1) = 3 * x + 2`. -/
lemma T₁_mul_two_add_one (x : ℕ) : T₁ (2 * x + 1) = 3 * x + 2 := by
  unfold T₁
  split_ifs <;> omega

/-- For `1 ≤ u`, `(leftArm d u, rightArm d u)` is an adjacent integer pair `R_d(u) = L_d(u) + 1`. -/
lemma leftArm_add_one {d u : ℕ} (hu : 1 ≤ u) : leftArm d u + 1 = rightArm d u := by
  unfold leftArm rightArm
  have hpos : 1 ≤ 2 ^ d * u := Nat.mul_le_mul Nat.one_le_two_pow hu
  omega

/-- For `1 ≤ d` and `1 ≤ u`, the left arm `L_d(u) = 2 ^ d * u - 1` is strictly positive. -/
lemma leftArm_pos {d u : ℕ} (hd : 1 ≤ d) (hu : 1 ≤ u) : 0 < leftArm d u := by
  unfold leftArm
  have h2 : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  have hmul : 2 ≤ 2 ^ d * u := by
    calc 2 = 2 * 1 := rfl
      _ ≤ 2 ^ d * u := Nat.mul_le_mul h2 hu
  omega

/-- Right-arm `d`-step opening (`W1911` §1 line 19): `T₁^[d] (2 ^ d * u) = u`. -/
theorem T₁_iterate_right_arm (d u : ℕ) : T₁^[d] (2 ^ d * u) = u := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hsplit : 2 ^ (d + 1) * u = 2 * (2 ^ d * u) := by
      rw [pow_succ']
      ring
    rw [Function.iterate_succ_apply, hsplit, T₁_mul_two, ih]

/-- Named right-arm wrapper: `T₁^[d] (rightArm d u) = u`. -/
theorem T₁_iterate_rightArm (d u : ℕ) : T₁^[d] (rightArm d u) = u :=
  T₁_iterate_right_arm d u

/-- Every step of the `d`-step opening of `2 ^ d * u` is even (`oddCount (2 ^ d * u) d = 0`). -/
theorem oddCount_right_arm (d u : ℕ) : oddCount (2 ^ d * u) d = 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hsplit : 2 ^ (d + 1) * u = 2 * (2 ^ d * u) := by
      rw [pow_succ']
      ring
    rw [oddCount_succ_left, hsplit, T₁_mul_two]
    have hev : (2 * (2 ^ d * u)) % 2 = 0 := by omega
    rw [hev, zero_add, ih]

/-- One step on the left arm `2 ^ (d + 1) * u - 1` (`u ≥ 1`) is odd and yields `2 ^ d * (3 * u) - 1`. -/
lemma T₁_left_arm_succ {d u : ℕ} (hu : 1 ≤ u) :
    (2 ^ (d + 1) * u - 1) % 2 = 1 ∧
      T₁ (2 ^ (d + 1) * u - 1) = 2 ^ d * (3 * u) - 1 := by
  have hpos : 1 ≤ 2 ^ d * u := Nat.mul_le_mul Nat.one_le_two_pow hu
  have hodd_repr : 2 ^ (d + 1) * u - 1 = 2 * (2 ^ d * u - 1) + 1 := by
    have h2 : 2 ^ (d + 1) * u = 2 * (2 ^ d * u) := by
      rw [pow_succ']
      ring
    omega
  constructor
  · omega
  · rw [hodd_repr, T₁_mul_two_add_one]
    have h3 : 2 ^ d * (3 * u) = 3 * (2 ^ d * u) := by ring
    omega

/-- Left-arm `d`-step opening (`W1911` §1 line 19): for `1 ≤ u`,
`T₁^[d] (2 ^ d * u - 1) = 3 ^ d * u - 1`. -/
theorem T₁_iterate_left_arm {d u : ℕ} (hu : 1 ≤ u) :
    T₁^[d] (2 ^ d * u - 1) = 3 ^ d * u - 1 := by
  induction d generalizing u with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply, (T₁_left_arm_succ hu).2, ih (by omega : 1 ≤ 3 * u)]
    have h3 : 3 ^ d * (3 * u) = 3 ^ (d + 1) * u := by
      rw [pow_succ']
      ring
    rw [h3]

/-- Named left-arm wrapper: for `1 ≤ u`, `T₁^[d] (leftArm d u) = 3 ^ d * u - 1`. -/
theorem T₁_iterate_leftArm {d u : ℕ} (hu : 1 ≤ u) :
    T₁^[d] (leftArm d u) = 3 ^ d * u - 1 :=
  T₁_iterate_left_arm hu

/-- Every step of the `d`-step opening of `2 ^ d * u - 1` (`u ≥ 1`) is odd
(`oddCount (2 ^ d * u - 1) d = d`). -/
theorem oddCount_left_arm {d u : ℕ} (hu : 1 ≤ u) :
    oddCount (2 ^ d * u - 1) d = d := by
  induction d generalizing u with
  | zero => simp
  | succ d ih =>
    obtain ⟨hpar, hstep⟩ := T₁_left_arm_succ (d := d) hu
    rw [oddCount_succ_left, hpar, hstep, ih (by omega : 1 ≤ 3 * u)]
    omega

/-- Exact halving prefix of `R_d(u) = 2 ^ d * u` when `u` is odd: the first `d` iterates are
even and the `d`-th iterate `u` is odd. -/
theorem right_arm_halving_prefix {d u : ℕ} (hu : u % 2 = 1) :
    (∀ i < d, T₁^[i] (2 ^ d * u) % 2 = 0) ∧ T₁^[d] (2 ^ d * u) % 2 = 1 := by
  refine ⟨?_, ?_⟩
  · intro i hi
    have hsplit : 2 ^ d * u = 2 ^ i * (2 ^ (d - i) * u) := by
      have hd : d = i + (d - i) := by omega
      conv_lhs => rw [hd, pow_add]
      ring
    rw [hsplit, T₁_iterate_right_arm]
    obtain ⟨t, ht⟩ : ∃ t, d - i = t + 1 := ⟨d - i - 1, by omega⟩
    rw [ht, pow_succ', mul_assoc]
    omega
  · rw [T₁_iterate_right_arm]
    exact hu

/-- Unique factorization of a positive integer into `2 ^ d * u` with `u` odd. -/
theorem two_pow_mul_odd_inj {d₁ d₂ u₁ u₂ : ℕ} (hu₁ : u₁ % 2 = 1) (hu₂ : u₂ % 2 = 1)
    (heq : 2 ^ d₁ * u₁ = 2 ^ d₂ * u₂) : d₁ = d₂ ∧ u₁ = u₂ := by
  induction d₁ generalizing d₂ with
  | zero =>
    cases d₂ with
    | zero =>
      simp only [pow_zero, one_mul] at heq
      exact ⟨rfl, heq⟩
    | succ k₂ =>
      simp only [pow_zero, one_mul, pow_succ', mul_assoc] at heq
      omega
  | succ k₁ ih =>
    cases d₂ with
    | zero =>
      simp only [pow_zero, one_mul, pow_succ', mul_assoc] at heq
      omega
    | succ k₂ =>
      simp only [pow_succ', mul_assoc] at heq
      have heq' : 2 ^ k₁ * u₁ = 2 ^ k₂ * u₂ := by omega
      obtain ⟨rfl, rfl⟩ := ih heq'
      exact ⟨rfl, rfl⟩

/-- **`W1911` §1 Valuation Separation (Natural Shifts):**
`R_{D + j₁}(u₁) = R_{D + j₂}(u₂)` with `u₁, u₂` odd forces `j₁ = j₂` and `u₁ = u₂`. -/
theorem rightArm_shift_inj_of_odd {D j₁ j₂ u₁ u₂ : ℕ}
    (hu₁ : u₁ % 2 = 1) (hu₂ : u₂ % 2 = 1)
    (heq : rightArm (D + j₁) u₁ = rightArm (D + j₂) u₂) :
    j₁ = j₂ ∧ u₁ = u₂ := by
  obtain ⟨hd, hu⟩ := two_pow_mul_odd_inj hu₁ hu₂ heq
  exact ⟨by omega, hu⟩

/-- **`W1911` §1 Valuation Separation (Signed Shifts `j₁, j₂ : ℤ` with `D + j ≥ 0`):**
*"Even varying `j` preserves distinctness because the right input has precisely `D + j` factors
of two"* (`W1911` §1 line 57). -/
theorem rightArm_intShift_inj_of_odd {D : ℕ} {j₁ j₂ : ℤ} {u₁ u₂ : ℕ}
    (hd₁ : 0 ≤ (D : ℤ) + j₁) (hd₂ : 0 ≤ (D : ℤ) + j₂)
    (hu₁ : u₁ % 2 = 1) (hu₂ : u₂ % 2 = 1)
    (heq : rightArm (Int.toNat ((D : ℤ) + j₁)) u₁ = rightArm (Int.toNat ((D : ℤ) + j₂)) u₂) :
    j₁ = j₂ ∧ u₁ = u₂ := by
  obtain ⟨hd, hu⟩ := two_pow_mul_odd_inj hu₁ hu₂ heq
  exact ⟨by omega, hu⟩

/-! ## §2. Exact Center Disjointness Along One Path (`W1911` §1 lines 51–57) -/

/-- Tight affine numerator bound: `numer n m + 2 ^ m ≤ 3 ^ m`, hence `numer n m < 3 ^ m`. -/
lemma numer_lt_three_pow (n m : ℕ) : numer n m < 3 ^ m := by
  have hle : numer n m + 2 ^ m ≤ 3 ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h23 : 2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by norm_num) m
      rw [numer_succ, pow_succ, pow_succ]
      rcases Nat.mod_two_eq_zero_or_one (T₁^[m] n) with h | h
      · rw [h]; simp only [pow_zero, one_mul, zero_mul, add_zero]; omega
      · rw [h]; simp only [pow_one, one_mul]; omega
  have hpos : 0 < 2 ^ m := pow_pos (by norm_num) m
  omega

/-- Odd-count-sensitive numerator bound: `numer n m < 3 ^ (oddCount n m) * 2 ^ m`. -/
theorem numer_lt_three_pow_mul_two_pow (n m : ℕ) :
    numer n m < 3 ^ oddCount n m * 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [numer_succ, oddCount_succ]
    rcases Nat.mod_two_eq_zero_or_one (T₁^[m] n) with h | h
    · rw [h, add_zero, pow_zero, one_mul, zero_mul, add_zero, pow_succ]
      have hpos : 0 < 3 ^ oddCount n m * 2 ^ m := by positivity
      have hmul2 : 3 ^ oddCount n m * (2 ^ m * 2) = 2 * (3 ^ oddCount n m * 2 ^ m) := by ring
      omega
    · rw [h, pow_one, one_mul, pow_add, pow_one, pow_succ]
      have h3pos : 1 ≤ 3 ^ oddCount n m := Nat.one_le_pow _ _ (by norm_num)
      nlinarith

/-- **`W1911` §1 Numerator Bound (`0 ≤ B' < 6 ^ m`):**
For every starting integer `n` and segment length `m`, `numer n m < 6 ^ m`. -/
theorem numer_lt_six_pow (n m : ℕ) : numer n m < 6 ^ m :=
  lt_of_lt_of_le (numer_lt_three_pow n m) (Nat.pow_le_pow_left (by norm_num) m)

/-- Exact affine segment relation along a trajectory `X s = T₁^[s] q`:
`2 ^ m * X (a + m) = 3 ^ k * X a + C` with `k = oddCount (X a) m`, `C < 3 ^ k * 2 ^ m`, and
`C < 6 ^ m`. -/
theorem path_segment_affine_rel (q a m : ℕ) :
    2 ^ m * T₁^[a + m] q =
        3 ^ oddCount (T₁^[a] q) m * T₁^[a] q + numer (T₁^[a] q) m ∧
      numer (T₁^[a] q) m < 3 ^ oddCount (T₁^[a] q) m * 2 ^ m ∧
      numer (T₁^[a] q) m < 6 ^ m := by
  refine ⟨?_, numer_lt_three_pow_mul_two_pow _ _, numer_lt_six_pow _ _⟩
  rw [iterate_add', two_pow_mul_iterate]

/-- **`W1911` §1 Line 54 Segment Difference Formula:**
For `a ≤ a'`, `2 ^ (a' - a) * (X_{a'} - X_a) = (3 ^ k - 2 ^ (a' - a)) * X_a + B'`
with `k = oddCount (X_a) (a' - a)` and `B' = numer (X_a) (a' - a) < 6 ^ (a' - a)`. -/
theorem path_segment_diff_int {q a a' : ℕ} (haa' : a ≤ a') :
    (2 : ℤ) ^ (a' - a) * ((T₁^[a'] q : ℤ) - (T₁^[a] q : ℤ)) =
      ((3 : ℤ) ^ oddCount (T₁^[a] q) (a' - a) - (2 : ℤ) ^ (a' - a)) * (T₁^[a] q : ℤ) +
        (numer (T₁^[a] q) (a' - a) : ℤ) := by
  have ha' : a' = a + (a' - a) := by omega
  have hrel := (path_segment_affine_rel q a (a' - a)).1
  rw [← ha'] at hrel
  have hrelZ :
      (2 : ℤ) ^ (a' - a) * (T₁^[a'] q : ℤ) =
        (3 : ℤ) ^ oddCount (T₁^[a] q) (a' - a) * (T₁^[a] q : ℤ) +
          (numer (T₁^[a] q) (a' - a) : ℤ) := by
    exact_mod_cast hrel
  linarith

/-- No non-negative power of `3` equals a positive power of `2`: `(3 ^ k : ℤ) ≠ 2 ^ m` for `m ≥ 1`. -/
theorem three_pow_ne_two_pow {k m : ℕ} (hm : 1 ≤ m) : (3 ^ k : ℤ) ≠ 2 ^ m := by
  have h3_odd : (3 ^ k) % 2 = 1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
  intro heq
  have hnat : 3 ^ k = 2 ^ m := by exact_mod_cast heq
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
  have h2_even : (2 ^ (t + 1)) % 2 = 0 := by
    rw [pow_succ']
    omega
  omega

/-- For `1 ≤ m`, the integer slope difference `3 ^ k - 2 ^ m` is nonzero, hence `|3 ^ k - 2 ^ m| ≥ 1`. -/
theorem one_le_abs_three_pow_sub_two_pow {k m : ℕ} (hm : 1 ≤ m) :
    (1 : ℤ) ≤ |(3 ^ k : ℤ) - 2 ^ m| := by
  have hne := three_pow_ne_two_pow (k := k) hm
  have hsub : (3 ^ k : ℤ) - 2 ^ m ≠ 0 := sub_ne_zero.mpr hne
  exact Int.one_le_abs hsub

/-- **`W1911` §1 Line 56 Center Separation Theorem:**
If `a < a'` and `T₁^[a] q > 2 * R * 2 ^ (a' - a) + 6 ^ (a' - a)` (or even `≥`), then
`|(T₁^[a'] q : ℤ) - (T₁^[a] q : ℤ)| > 2 * R`. -/
theorem center_dist_gt_two_mul_radius {q a a' R : ℕ} (haa' : a < a')
    (hXa : 2 * R * 2 ^ (a' - a) + 6 ^ (a' - a) ≤ T₁^[a] q) :
    (2 * R : ℤ) < |(T₁^[a'] q : ℤ) - (T₁^[a] q : ℤ)| := by
  set m : ℕ := a' - a
  have hm : 1 ≤ m := by omega
  set k : ℕ := oddCount (T₁^[a] q) m
  have hdiff := path_segment_diff_int (q := q) haa'.le
  change (2 : ℤ) ^ m * ((T₁^[a'] q : ℤ) - (T₁^[a] q : ℤ)) =
    ((3 : ℤ) ^ k - (2 : ℤ) ^ m) * (T₁^[a] q : ℤ) + (numer (T₁^[a] q) m : ℤ) at hdiff
  have hB_nonneg : (0 : ℤ) ≤ (numer (T₁^[a] q) m : ℤ) := Nat.cast_nonneg _
  have hB_lt : (numer (T₁^[a] q) m : ℤ) < (6 : ℤ) ^ m := by
    exact_mod_cast numer_lt_six_pow (T₁^[a] q) m
  have hXaZ : (2 * (R : ℤ)) * (2 : ℤ) ^ m + (6 : ℤ) ^ m ≤ (T₁^[a] q : ℤ) := by
    exact_mod_cast hXa
  have hne : (3 : ℤ) ^ k - (2 : ℤ) ^ m ≠ 0 := by
    have := three_pow_ne_two_pow (k := k) hm
    omega
  have h2m_pos : (0 : ℤ) < (2 : ℤ) ^ m := by positivity
  have hscaled : (2 * (R : ℤ)) * (2 : ℤ) ^ m < (2 : ℤ) ^ m * |(T₁^[a'] q : ℤ) - (T₁^[a] q : ℤ)| := by
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hle_neg1 : (3 : ℤ) ^ k - (2 : ℤ) ^ m ≤ -1 := by omega
      have hXa_nonneg : (0 : ℤ) ≤ (T₁^[a] q : ℤ) := Nat.cast_nonneg _
      have hmul_le : ((3 : ℤ) ^ k - (2 : ℤ) ^ m) * (T₁^[a] q : ℤ) ≤ -(T₁^[a] q : ℤ) := by
        nlinarith
      have hneg_diff : (2 : ℤ) ^ m * ((T₁^[a] q : ℤ) - (T₁^[a'] q : ℤ)) >
          (2 * (R : ℤ)) * (2 : ℤ) ^ m := by
        linarith
      have habs_ge : (T₁^[a] q : ℤ) - (T₁^[a'] q : ℤ) ≤ |(T₁^[a'] q : ℤ) - (T₁^[a] q : ℤ)| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      nlinarith
    · have hge_pos1 : (1 : ℤ) ≤ (3 : ℤ) ^ k - (2 : ℤ) ^ m := by omega
      have hXa_nonneg : (0 : ℤ) ≤ (T₁^[a] q : ℤ) := Nat.cast_nonneg _
      have hmul_ge : (T₁^[a] q : ℤ) ≤ ((3 : ℤ) ^ k - (2 : ℤ) ^ m) * (T₁^[a] q : ℤ) := by
        nlinarith
      have h6_pos : (0 : ℤ) < (6 : ℤ) ^ m := by positivity
      have hpos_diff : (2 * (R : ℤ)) * (2 : ℤ) ^ m <
          (2 : ℤ) ^ m * ((T₁^[a'] q : ℤ) - (T₁^[a] q : ℤ)) := by
        linarith
      have habs_ge : (T₁^[a'] q : ℤ) - (T₁^[a] q : ℤ) ≤ |(T₁^[a'] q : ℤ) - (T₁^[a] q : ℤ)| :=
        le_abs_self _
      nlinarith
  by_contra hnot
  have hle : |(T₁^[a'] q : ℤ) - (T₁^[a] q : ℤ)| ≤ 2 * (R : ℤ) := not_lt.mp hnot
  nlinarith

/-- **`W1911` §1 Neighborhood Disjointness Theorem:**
If `a < a'` and `T₁^[a] q > 2 * R * 2 ^ (a' - a) + 6 ^ (a' - a)`, the offset intervals
`[X_a - R, X_a + R]` and `[X_{a'} - R, X_{a'} + R]` in `ℤ` are strictly disjoint. -/
theorem center_intervals_disjoint {q a a' R : ℕ} (haa' : a < a')
    (hXa : 2 * R * 2 ^ (a' - a) + 6 ^ (a' - a) < T₁^[a] q) :
    Disjoint
      (Finset.Icc ((T₁^[a] q : ℤ) - R) ((T₁^[a] q : ℤ) + R))
      (Finset.Icc ((T₁^[a'] q : ℤ) - R) ((T₁^[a'] q : ℤ) + R)) := by
  have hdist := center_dist_gt_two_mul_radius (R := R) haa' hXa.le
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  rw [Finset.mem_Icc] at hz1 hz2
  rcases le_total (T₁^[a'] q : ℤ) (T₁^[a] q : ℤ) with hle | hle
  · rw [abs_of_nonpos (by linarith)] at hdist
    linarith
  · rw [abs_of_nonneg (by linarith)] at hdist
    linarith

/-- **`W1911` §1 Full Three-Parameter `(a, j, b)` Distinctness:**
Across odd centers `X_a` satisfying the center separation hypothesis and even offsets `|b| ≤ R`,
equality of right arms `R_{D + j₁}(X_{a₁} + b₁) = R_{D + j₂}(X_{a₂} + b₂)` forces
`a₁ = a₂`, `j₁ = j₂`, and `b₁ = b₂`. -/
theorem threeParam_rightArm_inj {q D R a₁ a₂ : ℕ} {j₁ j₂ b₁ b₂ : ℤ}
    (hsep : ∀ ⦃x y : ℕ⦄, x < y → (x = a₁ ∨ x = a₂) → (y = a₁ ∨ y = a₂) →
      2 * R * 2 ^ (y - x) + 6 ^ (y - x) ≤ T₁^[x] q)
    (hd₁ : 0 ≤ (D : ℤ) + j₁) (hd₂ : 0 ≤ (D : ℤ) + j₂)
    (hodd₁ : T₁^[a₁] q % 2 = 1) (hodd₂ : T₁^[a₂] q % 2 = 1)
    (hb₁_even : b₁ % 2 = 0) (hb₂_even : b₂ % 2 = 0)
    (hb₁_abs : |b₁| ≤ R) (hb₂_abs : |b₂| ≤ R)
    (hpos₁ : 1 ≤ (T₁^[a₁] q : ℤ) + b₁) (hpos₂ : 1 ≤ (T₁^[a₂] q : ℤ) + b₂)
    (heq :
      rightArm (Int.toNat ((D : ℤ) + j₁)) (Int.toNat ((T₁^[a₁] q : ℤ) + b₁)) =
        rightArm (Int.toNat ((D : ℤ) + j₂)) (Int.toNat ((T₁^[a₂] q : ℤ) + b₂))) :
    a₁ = a₂ ∧ j₁ = j₂ ∧ b₁ = b₂ := by
  have hu₁_odd : (Int.toNat ((T₁^[a₁] q : ℤ) + b₁)) % 2 = 1 := by omega
  have hu₂_odd : (Int.toNat ((T₁^[a₂] q : ℤ) + b₂)) % 2 = 1 := by omega
  obtain ⟨hj, hu⟩ := rightArm_intShift_inj_of_odd hd₁ hd₂ hu₁_odd hu₂_odd heq
  have huZ : (T₁^[a₁] q : ℤ) + b₁ = (T₁^[a₂] q : ℤ) + b₂ := by
    have hcast : ((Int.toNat ((T₁^[a₁] q : ℤ) + b₁) : ℕ) : ℤ) =
        ((Int.toNat ((T₁^[a₂] q : ℤ) + b₂) : ℕ) : ℤ) := by exact_mod_cast hu
    omega
  have ha_eq : a₁ = a₂ := by
    rcases lt_trichotomy a₁ a₂ with hlt | hEq | hgt
    · have hdist := center_dist_gt_two_mul_radius (R := R) hlt
        (hsep hlt (Or.inl rfl) (Or.inr rfl))
      have hle2R : |(T₁^[a₂] q : ℤ) - (T₁^[a₁] q : ℤ)| ≤ 2 * (R : ℤ) := by
        rw [abs_le] at hb₁_abs hb₂_abs ⊢
        constructor <;> linarith
      linarith
    · exact hEq
    · have hdist := center_dist_gt_two_mul_radius (R := R) hgt
        (hsep hgt (Or.inr rfl) (Or.inl rfl))
      have hle2R : |(T₁^[a₁] q : ℤ) - (T₁^[a₂] q : ℤ)| ≤ 2 * (R : ℤ) := by
        rw [abs_le] at hb₁_abs hb₂_abs ⊢
        constructor <;> linarith
      linarith
  subst ha_eq
  exact ⟨rfl, hj, by linarith⟩

/-! ## §3. Parity-Frozen Affine Law, Mod-`2 ^ N` Bijection, & Slope Cancellation (`W1911` §2) -/

/-- Frozen `X_a`-path odd count `k = oddCount i a` (`W1911` §2 line 72). -/
def xSlope (a i : ℕ) : ℕ := oddCount i a

/-- Frozen `X_a`-path affine intercept `x₀ = T₁^[a] i` (`W1911` §2 line 74). -/
def xBase (a i : ℕ) : ℕ := T₁^[a] i

/-- Frozen `Y_a`-path odd count `l = oddCount (3 ^ D * i - 1) a` (`W1911` §2 line 72). -/
def yOddCount (D a i : ℕ) : ℕ := oddCount (3 ^ D * i - 1) a

/-- Frozen `Y_a`-path affine intercept `y₀ = T₁^[a] (3 ^ D * i - 1)` (`W1911` §2 line 74). -/
def yBase (D a i : ℕ) : ℕ := T₁^[a] (3 ^ D * i - 1)

private lemma three_pow_mul_decomp {D a u i : ℕ} (hi : 1 ≤ i) :
    3 ^ D * (2 ^ a * u + i) - 1 = (3 ^ D * i - 1) + 2 ^ a * (3 ^ D * u) := by
  have h3D_pos : 1 ≤ 3 ^ D := Nat.one_le_pow _ _ (by norm_num)
  have h3Di_pos : 1 ≤ 3 ^ D * i := Nat.mul_le_mul h3D_pos hi
  have hexpand : 3 ^ D * (2 ^ a * u + i) = 3 ^ D * i + 2 ^ a * (3 ^ D * u) := by ring
  omega

/-- Freezing the low `a` bits `q = 2 ^ a * u + i` freezes the first `a` parity bits of `q`. -/
theorem parityVector_x_frozen (a u i : ℕ) :
    parityVector (2 ^ a * u + i) a = parityVector i a := by
  apply parityVector_eq_of_modEq
  rw [add_comm]
  unfold Nat.ModEq
  simp

/-- Freezing the low `a` bits `q = 2 ^ a * u + i` (`1 ≤ i`, e.g. odd `q`) freezes the first `a`
parity bits of `3 ^ D * q - 1`. -/
theorem parityVector_y_frozen {D a u i : ℕ} (hi : 1 ≤ i) :
    parityVector (3 ^ D * (2 ^ a * u + i) - 1) a = parityVector (3 ^ D * i - 1) a := by
  rw [three_pow_mul_decomp hi]
  apply parityVector_eq_of_modEq
  unfold Nat.ModEq
  simp

/-- **`W1911` §2 Line 74 Frozen Affine Law for `X_a`:**
`T₁^[a] (2 ^ a * u + i) = 3 ^ (xSlope a i) * u + xBase a i`. -/
theorem X_affine_law (a u i : ℕ) :
    T₁^[a] (2 ^ a * u + i) = 3 ^ xSlope a i * u + xBase a i := by
  unfold xSlope xBase
  rw [add_comm (2 ^ a * u) i, iterate_add_two_pow_mul, add_comm]

/-- **`W1911` §2 Line 74 Frozen Affine Law for `Y_a`:**
For `1 ≤ i` (automatic when `q` is odd),
`T₁^[a] (3 ^ D * (2 ^ a * u + i) - 1) = 3 ^ (D + yOddCount D a i) * u + yBase D a i`. -/
theorem Y_affine_law {D a u i : ℕ} (hi : 1 ≤ i) :
    T₁^[a] (3 ^ D * (2 ^ a * u + i) - 1) =
      3 ^ (D + yOddCount D a i) * u + yBase D a i := by
  unfold yOddCount yBase
  rw [three_pow_mul_decomp hi, iterate_add_two_pow_mul]
  have hpow : 3 ^ oddCount (3 ^ D * i - 1) a * (3 ^ D * u) =
      3 ^ (D + oddCount (3 ^ D * i - 1) a) * u := by
    rw [pow_add]
    ring
  rw [hpow, add_comm]

/-- Sharp `a`-step height growth bound: `i < M * 2 ^ a` implies `T₁^[a] i < M * 3 ^ a`. -/
lemma iterate_T₁_lt_mul_three_pow (a : ℕ) :
    ∀ {M i : ℕ}, i < M * 2 ^ a → T₁^[a] i < M * 3 ^ a := by
  induction a with
  | zero =>
    intro M i hi
    simpa using hi
  | succ a ih =>
    intro M i hi
    rw [Function.iterate_succ_apply]
    have hsplit : M * 2 ^ (a + 1) = 2 * (M * 2 ^ a) := by
      rw [pow_succ']
      ring
    rw [hsplit] at hi
    rcases Nat.mod_two_eq_zero_or_one i with hev | hodd
    · rw [T₁_even hev]
      have hdiv : i / 2 < M * 2 ^ a := by omega
      have hlt := ih hdiv
      have hM : M * 3 ^ a ≤ M * 3 ^ (a + 1) :=
        Nat.mul_le_mul_left M (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ a))
      exact lt_of_lt_of_le hlt hM
    · rw [T₁_odd hodd]
      have hdiv : (3 * i + 1) / 2 < (3 * M) * 2 ^ a := by
        have h3M : (3 * M) * 2 ^ a = 3 * (M * 2 ^ a) := by ring
        omega
      have hlt := ih hdiv
      have hrew : (3 * M) * 3 ^ a = M * 3 ^ (a + 1) := by
        rw [pow_succ']
        ring
      rwa [hrew] at hlt

/-- Sharp intercept bound `x₀ < 3 ^ a` when `i < 2 ^ a` (`W1911` §2 line 77). -/
theorem xBase_lt_three_pow {a i : ℕ} (hi : i < 2 ^ a) : xBase a i < 3 ^ a := by
  unfold xBase
  simpa using iterate_T₁_lt_mul_three_pow a (M := 1) (by simpa using hi)

/-- Sharp intercept bound `y₀ < 3 ^ (D + a)` when `i < 2 ^ a` (`W1911` §2 line 77). -/
theorem yBase_lt_three_pow {D a i : ℕ} (hi_lt : i < 2 ^ a) :
    yBase D a i < 3 ^ (D + a) := by
  unfold yBase
  have h3D_pos : 1 ≤ 3 ^ D := Nat.one_le_pow _ _ (by norm_num)
  have hlt : 3 ^ D * i - 1 < 3 ^ D * 2 ^ a := by
    have hmul : 3 ^ D * i < 3 ^ D * 2 ^ a :=
      Nat.mul_lt_mul_of_pos_left hi_lt (by omega)
    omega
  have hbound := iterate_T₁_lt_mul_three_pow a hlt
  rwa [← pow_add] at hbound

/-- Odd-slope affine map `u ↦ (3 ^ m * u + c) mod 2 ^ N` on `Fin (2 ^ N)`. -/
def affineModFin (m c N : ℕ) (u : Fin (2 ^ N)) : Fin (2 ^ N) :=
  ⟨(3 ^ m * u.val + c) % 2 ^ N, Nat.mod_lt _ (pow_pos (by norm_num) N)⟩

/-- **`W1911` §2 Mod-`2 ^ N` Bijection on `Fin (2 ^ N)`:**
For any `m c N : ℕ`, `u ↦ (3 ^ m * u + c) mod 2 ^ N` is a bijection on `Fin (2 ^ N)`. -/
theorem affineModFin_bijective (m c N : ℕ) : Function.Bijective (affineModFin m c N) := by
  refine Finite.injective_iff_bijective.mp ?_
  intro u₁ u₂ heq
  have hval : (3 ^ m * u₁.val + c) % 2 ^ N = (3 ^ m * u₂.val + c) % 2 ^ N :=
    congrArg Fin.val heq
  have hmod : 3 ^ m * u₁.val + c ≡ 3 ^ m * u₂.val + c [MOD 2 ^ N] := hval
  have hmul : 3 ^ m * u₁.val ≡ 3 ^ m * u₂.val [MOD 2 ^ N] :=
    Nat.ModEq.add_right_cancel' c hmod
  have hcop : Nat.Coprime (2 ^ N) (3 ^ m) := Nat.Coprime.pow N m (by decide)
  have hu : u₁.val ≡ u₂.val [MOD 2 ^ N] :=
    Nat.ModEq.cancel_left_of_coprime hcop hmul
  exact Fin.ext (hu.eq_of_lt_of_lt u₁.isLt u₂.isLt)

private def invThreeModTwoPow (N : ℕ) : ℕ :=
  if N % 2 = 0 then (2 * 2 ^ N + 1) / 3 else (2 ^ N + 1) / 3

private lemma three_mul_invThreeModTwoPow (N : ℕ) :
    ∃ q : ℕ, 3 * invThreeModTwoPow N = q * 2 ^ N + 1 := by
  have hmod3 : (if N % 2 = 0 then 2 * 2 ^ N + 1 else 2 ^ N + 1) % 3 = 0 := by
    induction N with
    | zero => decide
    | succ N ih =>
      rcases Nat.mod_two_eq_zero_or_one N with h | h
      · have h1 : (N + 1) % 2 = 1 := by omega
        simp only [h, ↓reduceIte] at ih
        simp only [h1, Nat.one_ne_zero, ↓reduceIte, pow_succ']
        omega
      · have h0 : (N + 1) % 2 = 0 := by omega
        simp only [h, Nat.one_ne_zero, ↓reduceIte] at ih
        simp only [h0, ↓reduceIte, pow_succ']
        omega
  unfold invThreeModTwoPow
  by_cases hN : N % 2 = 0
  · simp only [hN, ↓reduceIte] at hmod3 ⊢
    exact ⟨2, by omega⟩
  · simp only [hN, ↓reduceIte] at hmod3 ⊢
    exact ⟨1, by omega⟩

open scoped Fin.NatCast in
private lemma natCast_two_pow_eq_zero_zmod (N : ℕ) :
    (Nat.cast (2 ^ N) : ZMod (2 ^ N)) = 0 := by
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ N = m + 1 :=
    ⟨2 ^ N - 1, by have := Nat.one_le_two_pow (n := N); omega⟩
  rw [hm]
  exact (@Fin.natCast_eq_zero (m + 1) (m + 1) _).mpr (dvd_refl (m + 1))

/-- **`W1911` §2 Mod-`2 ^ N` Bijection on `ZMod (2 ^ N)`:**
For any `m N : ℕ` and `c : ZMod (2 ^ N)`, `u ↦ 3 ^ m * u + c` is an exact bijection on
`ZMod (2 ^ N)`. -/
theorem affineZMod_bijective (m N : ℕ) (c : ZMod (2 ^ N)) :
    Function.Bijective (fun u : ZMod (2 ^ N) => (3 : ZMod (2 ^ N)) ^ m * u + c) := by
  obtain ⟨q, hq⟩ := three_mul_invThreeModTwoPow N
  have hcast : (Nat.cast (3 * invThreeModTwoPow N) : ZMod (2 ^ N)) =
      (Nat.cast (q * 2 ^ N + 1) : ZMod (2 ^ N)) :=
    congrArg Nat.cast hq
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    natCast_two_pow_eq_zero_zmod N, mul_zero, zero_add] at hcast
  let inv : ZMod (2 ^ N) := ((invThreeModTwoPow N : ZMod (2 ^ N))) ^ m
  have hmul_one : (3 : ZMod (2 ^ N)) ^ m * inv = 1 := by
    dsimp [inv]
    rw [← mul_pow, hcast, one_pow]
  have hinv_mul : inv * (3 : ZMod (2 ^ N)) ^ m = 1 := by
    rw [mul_comm, hmul_one]
  refine Function.bijective_iff_has_inverse.mpr ⟨fun w => inv * (w - c), ?_, ?_⟩
  · intro u
    calc inv * ((3 : ZMod (2 ^ N)) ^ m * u + c - c)
        = (inv * (3 : ZMod (2 ^ N)) ^ m) * u := by ring
      _ = 1 * u := by rw [hinv_mul]
      _ = u := one_mul u
  · intro w
    calc (3 : ZMod (2 ^ N)) ^ m * (inv * (w - c)) + c
        = ((3 : ZMod (2 ^ N)) ^ m * inv) * (w - c) + c := by ring
      _ = 1 * (w - c) + c := by rw [hmul_one]
      _ = w := by ring

/-- **`W1911` §2 Uniformity Bijection for `X_a(u) mod 2 ^ N` (`N = M - a`):**
As `u` varies in `ZMod (2 ^ N)`, `(3 ^ k * u + x₀ : ZMod (2 ^ N))` is a bijection. -/
theorem X_mod_two_pow_bijective (a i N : ℕ) :
    Function.Bijective
      (fun u : ZMod (2 ^ N) =>
        (3 : ZMod (2 ^ N)) ^ xSlope a i * u + (xBase a i : ZMod (2 ^ N))) :=
  affineZMod_bijective (xSlope a i) N (xBase a i : ZMod (2 ^ N))

/-- **`W1911` §2 Uniformity Bijection for `Y_a(u) mod 2 ^ N` (`N = M - a`):**
As `u` varies in `ZMod (2 ^ N)`, `(3 ^ (D + l) * u + y₀ : ZMod (2 ^ N))` is a bijection. -/
theorem Y_mod_two_pow_bijective (D a i N : ℕ) :
    Function.Bijective
      (fun u : ZMod (2 ^ N) =>
        (3 : ZMod (2 ^ N)) ^ (D + yOddCount D a i) * u + (yBase D a i : ZMod (2 ^ N))) :=
  affineZMod_bijective (D + yOddCount D a i) N (yBase D a i : ZMod (2 ^ N))

/-- Odd-count mismatch `g = j + k - l` between the shifted `X_a` branch and `Y_a` (`W1911` §2 line 78). -/
def slopeGap (a D i : ℕ) (j : ℤ) : ℤ :=
  j + (xSlope a i : ℤ) - (yOddCount D a i : ℤ)

/-- Shifted left-branch comparison point `Z(u) = 3 ^ (D + j) * (X_a(u) + b) - 1` (`W1911` §2 line 78). -/
def shiftedLeftTarget (D a u i : ℕ) (j b : ℤ) : ℤ :=
  (3 : ℤ) ^ (Int.toNat ((D : ℤ) + j)) * ((T₁^[a] (2 ^ a * u + i) : ℤ) + b) - 1

/-- Explicit `u`-independent constant `c'` after slope cancellation (`W1911` §2 line 80). -/
def slopeCancelConst (D a i : ℕ) (j b : ℤ) : ℤ :=
  let g := slopeGap a D i j
  (3 : ℤ) ^ (Int.toNat (-g)) *
      ((3 : ℤ) ^ (Int.toNat ((D : ℤ) + j)) * ((xBase a i : ℤ) + b) - 1) -
    (3 : ℤ) ^ (Int.toNat g) * (yBase D a i : ℤ)

/-- **`W1911` §2 Line 80 Exact Slope Cancellation:**
For any integer shift `j` with `D + j ≥ 0`, integer offset `b`, and frozen odd residue `1 ≤ i`,
`3 ^ ((-g)_+) * Z(u) - 3 ^ (g_+) * Y_a(u) = slopeCancelConst D a i j b` is completely
independent of `u` (all `u`-dependence cancels identically). -/
theorem exact_slope_cancellation {D a i : ℕ} {j b : ℤ}
    (hi : 1 ≤ i) (hDj : 0 ≤ (D : ℤ) + j) (u : ℕ) :
    let g := slopeGap a D i j
    (3 : ℤ) ^ (Int.toNat (-g)) * shiftedLeftTarget D a u i j b -
        (3 : ℤ) ^ (Int.toNat g) * (T₁^[a] (3 ^ D * (2 ^ a * u + i) - 1) : ℤ) =
      slopeCancelConst D a i j b := by
  dsimp only
  unfold shiftedLeftTarget slopeCancelConst
  rw [X_affine_law a u i, Y_affine_law (D := D) (a := a) (u := u) hi]
  push_cast
  set g : ℤ := slopeGap a D i j
  have hexp_eq :
      Int.toNat (-g) + Int.toNat ((D : ℤ) + j) + xSlope a i =
        Int.toNat g + D + yOddCount D a i := by
    have hg_def : g = j + (xSlope a i : ℤ) - (yOddCount D a i : ℤ) := rfl
    omega
  have hpow_eq :
      (3 : ℤ) ^ (Int.toNat (-g)) * ((3 : ℤ) ^ (Int.toNat ((D : ℤ) + j)) * (3 : ℤ) ^ xSlope a i) =
        (3 : ℤ) ^ (Int.toNat g) * (3 : ℤ) ^ (D + yOddCount D a i) := by
    simp only [← pow_add]
    congr 1
    omega
  calc
    (3 : ℤ) ^ Int.toNat (-g) *
        ((3 : ℤ) ^ Int.toNat ((D : ℤ) + j) *
            ((3 : ℤ) ^ xSlope a i * (u : ℤ) + (xBase a i : ℤ) + b) - 1) -
      (3 : ℤ) ^ Int.toNat g *
        ((3 : ℤ) ^ (D + yOddCount D a i) * (u : ℤ) + (yBase D a i : ℤ))
      = ((3 : ℤ) ^ Int.toNat (-g) *
            ((3 : ℤ) ^ Int.toNat ((D : ℤ) + j) * (3 : ℤ) ^ xSlope a i) -
          (3 : ℤ) ^ Int.toNat g * (3 : ℤ) ^ (D + yOddCount D a i)) * (u : ℤ) +
        ((3 : ℤ) ^ Int.toNat (-g) *
            ((3 : ℤ) ^ Int.toNat ((D : ℤ) + j) * ((xBase a i : ℤ) + b) - 1) -
          (3 : ℤ) ^ Int.toNat g * (yBase D a i : ℤ)) := by ring
    _ = slopeCancelConst D a i j b := by
      unfold slopeCancelConst
      rw [hpow_eq, sub_self, zero_mul, zero_add]

/-- Direct two-point `u`-invariance corollary of `exact_slope_cancellation`. -/
theorem exact_slope_cancellation_indep_u {D a i : ℕ} {j b : ℤ}
    (hi : 1 ≤ i) (hDj : 0 ≤ (D : ℤ) + j) (u₁ u₂ : ℕ) :
    let g := slopeGap a D i j
    (3 : ℤ) ^ (Int.toNat (-g)) * shiftedLeftTarget D a u₁ i j b -
        (3 : ℤ) ^ (Int.toNat g) * (T₁^[a] (3 ^ D * (2 ^ a * u₁ + i) - 1) : ℤ) =
      (3 : ℤ) ^ (Int.toNat (-g)) * shiftedLeftTarget D a u₂ i j b -
        (3 : ℤ) ^ (Int.toNat g) * (T₁^[a] (3 ^ D * (2 ^ a * u₂ + i) - 1) : ℤ) := by
  dsimp only
  rw [exact_slope_cancellation hi hDj u₁, exact_slope_cancellation hi hDj u₂]

/-- **`W1911` §2 Line 81 Explicit Height Bound on `c'`:**
For `i < 2 ^ a` and `0 ≤ D + j`,
`|slopeCancelConst D a i j b| < 3 ^ (D + 2 * a + |j|) * (2 + |b|)`. -/
theorem slopeCancelConst_abs_lt {D a i : ℕ} {j b : ℤ}
    (hi_lt : i < 2 ^ a) (hDj : 0 ≤ (D : ℤ) + j) :
    |slopeCancelConst D a i j b| <
      (3 : ℤ) ^ (D + 2 * a + j.natAbs) * (2 + |b|) := by
  unfold slopeCancelConst
  set g : ℤ := slopeGap a D i j
  have hk_le : xSlope a i ≤ a := oddCount_le i a
  have hl_le : yOddCount D a i ≤ a := oddCount_le (3 ^ D * i - 1) a
  have hg_def : g = j + (xSlope a i : ℤ) - (yOddCount D a i : ℤ) := rfl
  have hng_le : Int.toNat (-g) ≤ a + j.natAbs := by omega
  have hpg_le : Int.toNat g ≤ a + j.natAbs := by omega
  have hngDj_le : Int.toNat (-g) + Int.toNat ((D : ℤ) + j) ≤ D + a + j.natAbs := by omega
  have hx0_lt : (xBase a i : ℤ) < (3 : ℤ) ^ a := by
    exact_mod_cast xBase_lt_three_pow hi_lt
  have hy0_lt : (yBase D a i : ℤ) < (3 : ℤ) ^ (D + a) := by
    exact_mod_cast yBase_lt_three_pow hi_lt
  have hx0_nonneg : (0 : ℤ) ≤ (xBase a i : ℤ) := Nat.cast_nonneg _
  have hy0_nonneg : (0 : ℤ) ≤ (yBase D a i : ℤ) := Nat.cast_nonneg _
  let E : ℕ := D + 2 * a + j.natAbs
  have hpow_mono : ∀ {u v : ℕ}, u ≤ v → (3 : ℤ) ^ u ≤ (3 : ℤ) ^ v :=
    fun huv => pow_le_pow_right₀ (by norm_num) huv
  have h3_ngDj :
      (3 : ℤ) ^ (Int.toNat (-g) + Int.toNat ((D : ℤ) + j)) ≤ (3 : ℤ) ^ (D + a + j.natAbs) :=
    hpow_mono hngDj_le
  have h3_ng : (3 : ℤ) ^ (Int.toNat (-g)) ≤ (3 : ℤ) ^ (D + a + j.natAbs) :=
    hpow_mono (by omega)
  have h3_ngDj_E :
      (3 : ℤ) ^ (Int.toNat (-g) + Int.toNat ((D : ℤ) + j)) ≤ (3 : ℤ) ^ E :=
    hpow_mono (by omega)
  have h3_pg : (3 : ℤ) ^ (Int.toNat g) ≤ (3 : ℤ) ^ (a + j.natAbs) :=
    hpow_mono hpg_le
  have hE_split1 : (3 : ℤ) ^ (D + a + j.natAbs) * (3 : ℤ) ^ a = (3 : ℤ) ^ E := by
    rw [← pow_add]
    congr 1
    omega
  have hE_split2 : (3 : ℤ) ^ (a + j.natAbs) * (3 : ℤ) ^ (D + a) = (3 : ℤ) ^ E := by
    rw [← pow_add]
    congr 1
    omega
  have hterm1 :
      |(3 : ℤ) ^ Int.toNat (-g) *
          ((3 : ℤ) ^ Int.toNat ((D : ℤ) + j) * ((xBase a i : ℤ) + b) - 1)| ≤
        (3 : ℤ) ^ E * (1 + |b|) := by
    have hinner :
        |(3 : ℤ) ^ Int.toNat ((D : ℤ) + j) * ((xBase a i : ℤ) + b) - 1| ≤
          (3 : ℤ) ^ Int.toNat ((D : ℤ) + j) * ((xBase a i : ℤ) + |b|) + 1 := by
      have hDj_pos : (0 : ℤ) < (3 : ℤ) ^ Int.toNat ((D : ℤ) + j) := by positivity
      have hxb_abs : |(xBase a i : ℤ) + b| ≤ (xBase a i : ℤ) + |b| := by
        calc |(xBase a i : ℤ) + b|
            ≤ |(xBase a i : ℤ)| + |b| := abs_add_le _ _
          _ = (xBase a i : ℤ) + |b| := by rw [abs_of_nonneg hx0_nonneg]
      calc
        |(3 : ℤ) ^ Int.toNat ((D : ℤ) + j) * ((xBase a i : ℤ) + b) - 1|
          ≤ |(3 : ℤ) ^ Int.toNat ((D : ℤ) + j) * ((xBase a i : ℤ) + b)| + |(1 : ℤ)| :=
            abs_sub _ _
        _ = (3 : ℤ) ^ Int.toNat ((D : ℤ) + j) * |(xBase a i : ℤ) + b| + 1 := by
            rw [abs_mul, abs_of_pos hDj_pos, abs_one]
        _ ≤ (3 : ℤ) ^ Int.toNat ((D : ℤ) + j) * ((xBase a i : ℤ) + |b|) + 1 := by
            nlinarith
    have hng_pos : (0 : ℤ) < (3 : ℤ) ^ Int.toNat (-g) := by positivity
    rw [abs_mul, abs_of_pos hng_pos]
    have hmul1 :
        (3 : ℤ) ^ Int.toNat (-g) *
            |(3 : ℤ) ^ Int.toNat ((D : ℤ) + j) * ((xBase a i : ℤ) + b) - 1| ≤
          (3 : ℤ) ^ (Int.toNat (-g) + Int.toNat ((D : ℤ) + j)) * (xBase a i : ℤ) +
            (3 : ℤ) ^ (Int.toNat (-g) + Int.toNat ((D : ℤ) + j)) * |b| +
            (3 : ℤ) ^ Int.toNat (-g) := by
      calc
        (3 : ℤ) ^ Int.toNat (-g) *
            |(3 : ℤ) ^ Int.toNat ((D : ℤ) + j) * ((xBase a i : ℤ) + b) - 1|
          ≤ (3 : ℤ) ^ Int.toNat (-g) *
              ((3 : ℤ) ^ Int.toNat ((D : ℤ) + j) * ((xBase a i : ℤ) + |b|) + 1) :=
            mul_le_mul_of_nonneg_left hinner hng_pos.le
        _ = ((3 : ℤ) ^ Int.toNat (-g) * (3 : ℤ) ^ Int.toNat ((D : ℤ) + j)) * (xBase a i : ℤ) +
              ((3 : ℤ) ^ Int.toNat (-g) * (3 : ℤ) ^ Int.toNat ((D : ℤ) + j)) * |b| +
              (3 : ℤ) ^ Int.toNat (-g) := by ring
        _ = (3 : ℤ) ^ (Int.toNat (-g) + Int.toNat ((D : ℤ) + j)) * (xBase a i : ℤ) +
              (3 : ℤ) ^ (Int.toNat (-g) + Int.toNat ((D : ℤ) + j)) * |b| +
              (3 : ℤ) ^ Int.toNat (-g) := by rw [← pow_add]
    have hx_part :
        (3 : ℤ) ^ (Int.toNat (-g) + Int.toNat ((D : ℤ) + j)) * (xBase a i : ℤ) ≤
          (3 : ℤ) ^ E - (3 : ℤ) ^ (D + a + j.natAbs) := by
      have hx0_le : (xBase a i : ℤ) ≤ (3 : ℤ) ^ a - 1 := by omega
      have h1 :
          (3 : ℤ) ^ (Int.toNat (-g) + Int.toNat ((D : ℤ) + j)) * (xBase a i : ℤ) ≤
            (3 : ℤ) ^ (D + a + j.natAbs) * ((3 : ℤ) ^ a - 1) := by
        have ha_pos : (0 : ℤ) ≤ (3 : ℤ) ^ a - 1 := by
          have : (1 : ℤ) ≤ (3 : ℤ) ^ a := one_le_pow₀ (by norm_num)
          omega
        exact mul_le_mul h3_ngDj hx0_le hx0_nonneg (by positivity)
      linarith
    have hb_part :
        (3 : ℤ) ^ (Int.toNat (-g) + Int.toNat ((D : ℤ) + j)) * |b| ≤ (3 : ℤ) ^ E * |b| :=
      mul_le_mul_of_nonneg_right h3_ngDj_E (abs_nonneg b)
    linarith
  have hterm2 :
      |(3 : ℤ) ^ Int.toNat g * (yBase D a i : ℤ)| < (3 : ℤ) ^ E := by
    have hpg_pos : (0 : ℤ) < (3 : ℤ) ^ Int.toNat g := by positivity
    rw [abs_mul, abs_of_pos hpg_pos, abs_of_nonneg hy0_nonneg]
    calc
      (3 : ℤ) ^ Int.toNat g * (yBase D a i : ℤ)
        ≤ (3 : ℤ) ^ (a + j.natAbs) * (yBase D a i : ℤ) :=
          mul_le_mul_of_nonneg_right h3_pg hy0_nonneg
      _ < (3 : ℤ) ^ (a + j.natAbs) * (3 : ℤ) ^ (D + a) :=
          mul_lt_mul_of_pos_left hy0_lt (by positivity)
      _ = (3 : ℤ) ^ E := hE_split2
  calc
    |(3 : ℤ) ^ Int.toNat (-g) *
          ((3 : ℤ) ^ Int.toNat ((D : ℤ) + j) * ((xBase a i : ℤ) + b) - 1) -
        (3 : ℤ) ^ Int.toNat g * (yBase D a i : ℤ)|
      ≤ |(3 : ℤ) ^ Int.toNat (-g) *
            ((3 : ℤ) ^ Int.toNat ((D : ℤ) + j) * ((xBase a i : ℤ) + b) - 1)| +
          |(3 : ℤ) ^ Int.toNat g * (yBase D a i : ℤ)| := abs_sub _ _
    _ < (3 : ℤ) ^ E * (1 + |b|) + (3 : ℤ) ^ E := by linarith
    _ = (3 : ℤ) ^ E * (2 + |b|) := by ring

/-! ## §4. Equal-Elapsed-Time Diagonal Chain & `{1, 2}` Hitting-Time Shift (`W1911` §4) -/

/-- Diagonal right-arm center `B_j = 2 ^ (D + j) * T₁^[s + j] q` (`W1911` §4 line 111). -/
def B (D s : ℕ) (q : ℕ) (j : ℕ) : ℕ :=
  2 ^ (D + j) * T₁^[s + j] q

/-- Offset-shifted diagonal right-arm `B_j' = B_j + 2 ^ (D + j) * b` for signed offset `b : ℤ`
(`W1911` §4 line 120). -/
def shiftedB (D s q j : ℕ) (b : ℤ) : ℕ :=
  Int.toNat ((B D s q j : ℤ) + (2 : ℤ) ^ (D + j) * b)

lemma shiftedB_eq_rightArm {D s q j : ℕ} {b : ℤ} (hpos : 0 ≤ (T₁^[s + j] q : ℤ) + b) :
    shiftedB D s q j b = 2 ^ (D + j) * Int.toNat ((T₁^[s + j] q : ℤ) + b) := by
  unfold shiftedB B
  have h2_nonneg : (0 : ℤ) ≤ (2 : ℤ) ^ (D + j) := by positivity
  have hrew :
      ((2 ^ (D + j) * T₁^[s + j] q : ℕ) : ℤ) + (2 : ℤ) ^ (D + j) * b =
        (2 : ℤ) ^ (D + j) * ((T₁^[s + j] q : ℤ) + b) := by
    push_cast
    ring
  have hprod_nonneg : (0 : ℤ) ≤ (2 : ℤ) ^ (D + j) * ((T₁^[s + j] q : ℤ) + b) :=
    mul_nonneg h2_nonneg hpos
  apply (Nat.cast_injective (R := ℤ))
  rw [hrew, Int.toNat_of_nonneg hprod_nonneg]
  push_cast
  rw [Int.toNat_of_nonneg hpos]

@[simp] lemma shiftedB_zero (D s q j : ℕ) : shiftedB D s q j 0 = B D s q j := by
  unfold shiftedB
  simp

@[simp] lemma shiftedB_natCast (D s q j b : ℕ) :
    shiftedB D s q j (b : ℤ) = B D s q j + 2 ^ (D + j) * b := by
  unfold shiftedB
  have hcast :
      ((B D s q j : ℤ) + (2 : ℤ) ^ (D + j) * (b : ℤ)) =
        ((B D s q j + 2 ^ (D + j) * b : ℕ) : ℤ) := by
    push_cast
    rfl
  rw [hcast, Int.toNat_natCast]

/-- **`W1911` §4 Line 124 Even-Step Diagonal Recursion:**
If `T₁^[s + j] q` is even, `B_{j + 1} = B_j`. -/
theorem B_succ_of_even {D s q j : ℕ} (heven : T₁^[s + j] q % 2 = 0) :
    B D s q (j + 1) = B D s q j := by
  unfold B
  have hstep : T₁^[s + (j + 1)] q = T₁ (T₁^[s + j] q) := by
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
  rw [hstep, T₁_even heven]
  have hdiv : 2 * (T₁^[s + j] q / 2) = T₁^[s + j] q := by omega
  calc
    2 ^ (D + (j + 1)) * (T₁^[s + j] q / 2)
      = 2 ^ (D + j) * (2 * (T₁^[s + j] q / 2)) := by
        rw [← Nat.add_assoc, pow_succ]
        ring
    _ = 2 ^ (D + j) * T₁^[s + j] q := by rw [hdiv]

/-- **`W1911` §4 Line 125 Odd-Step Diagonal Recursion:**
If `T₁^[s + j] q` is odd, `B_{j + 1} = 3 * B_j + 2 ^ (D + j)`. -/
theorem B_succ_of_odd {D s q j : ℕ} (hodd : T₁^[s + j] q % 2 = 1) :
    B D s q (j + 1) = 3 * B D s q j + 2 ^ (D + j) := by
  unfold B
  have hstep : T₁^[s + (j + 1)] q = T₁ (T₁^[s + j] q) := by
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
  rw [hstep, T₁_odd hodd]
  have hdiv : 2 * ((3 * T₁^[s + j] q + 1) / 2) = 3 * T₁^[s + j] q + 1 := by omega
  calc
    2 ^ (D + (j + 1)) * ((3 * T₁^[s + j] q + 1) / 2)
      = 2 ^ (D + j) * (2 * ((3 * T₁^[s + j] q + 1) / 2)) := by
        rw [← Nat.add_assoc, pow_succ]
        ring
    _ = 2 ^ (D + j) * (3 * T₁^[s + j] q + 1) := by rw [hdiv]
    _ = 3 * (2 ^ (D + j) * T₁^[s + j] q) + 2 ^ (D + j) := by ring

/-- At every odd center `T₁^[s + j] q`, `B_{j + 1}` grows strictly faster than `3 * B_j`
(`W1911` §4 line 129). -/
theorem three_mul_B_lt_B_succ_of_odd {D s q j : ℕ} (hodd : T₁^[s + j] q % 2 = 1) :
    3 * B D s q j < B D s q (j + 1) := by
  rw [B_succ_of_odd hodd]
  have hpos : 0 < 2 ^ (D + j) := pow_pos (by norm_num) _
  omega

/-- The diagonal center sequence `j ↦ B D s q j` is non-decreasing. -/
theorem B_mono (D s q : ℕ) : Monotone (B D s q) := by
  refine monotone_nat_of_le_succ fun j => ?_
  rcases Nat.mod_two_eq_zero_or_one (T₁^[s + j] q) with hev | hodd
  · rw [B_succ_of_even hev]
  · rw [B_succ_of_odd hodd]
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ (by norm_num)) (Nat.le_add_right _ _)

/-- **`W1911` §4 Line 129 Common Terminal Synchronization:**
For every `j ≤ K`, `T₁^[D + K] (B D s q j) = T₁^[s + K] q`. -/
theorem T₁_iterate_B_sync {D s q j K : ℕ} (hjK : j ≤ K) :
    T₁^[D + K] (B D s q j) = T₁^[s + K] q := by
  unfold B
  have hDK : D + K = (K - j) + (D + j) := by omega
  have hsK : (K - j) + (s + j) = s + K := by omega
  rw [hDK, Function.iterate_add_apply, T₁_iterate_right_arm, ← Function.iterate_add_apply, hsK]

/-- **`W1911` §4 Eq. (4) & Line 120 Equal-Elapsed-Time Pair Merger (Signed Offset `b : ℤ`):**
Whenever `s + j ≤ M`, `X_{s + j} + b ≥ 1`, and the conditional mergers at remaining time
`M - (s + j)` hold, the adjacent pair `(B_j' - 1, B_j')` (`B_j' = shiftedB D s q j b`) reaches
`(Y_M, X_M) = (T₁^[M] (3 ^ D * q - 1), T₁^[M] q)` at the **common elapsed time `D + M - s`**
(completely independent of `j` and `b`). -/
theorem equal_elapsed_pair_merger {D M s q j : ℕ} {b : ℤ}
    (hsj : s + j ≤ M)
    (hpos : 1 ≤ (T₁^[s + j] q : ℤ) + b)
    (hmerge_left :
      T₁^[M - (s + j)] (3 ^ (D + j) * Int.toNat ((T₁^[s + j] q : ℤ) + b) - 1) =
        T₁^[M] (3 ^ D * q - 1))
    (hmerge_right :
      T₁^[M - (s + j)] (Int.toNat ((T₁^[s + j] q : ℤ) + b)) = T₁^[M] q) :
    T₁^[D + M - s] (shiftedB D s q j b - 1) = T₁^[M] (3 ^ D * q - 1) ∧
      T₁^[D + M - s] (shiftedB D s q j b) = T₁^[M] q := by
  set u' : ℕ := Int.toNat ((T₁^[s + j] q : ℤ) + b)
  have hu'_pos : 1 ≤ u' := by omega
  have hB' : shiftedB D s q j b = 2 ^ (D + j) * u' :=
    shiftedB_eq_rightArm (by omega)
  have htime : D + M - s = (M - (s + j)) + (D + j) := by omega
  rw [hB', htime]
  refine ⟨?_, ?_⟩
  · rw [Function.iterate_add_apply, T₁_iterate_left_arm hu'_pos]
    exact hmerge_left
  · rw [Function.iterate_add_apply, T₁_iterate_right_arm]
    exact hmerge_right

/-- **`W1911` §4 Boxed Eq. (4) (`b = 0` Center Identity):**
`(T₁^[D + M - s] (B_j - 1), T₁^[D + M - s] B_j) = (Y_M, X_M)`. -/
theorem equal_elapsed_center_merger {D M s q j : ℕ}
    (hsj : s + j ≤ M)
    (hpos : 1 ≤ T₁^[s + j] q)
    (hmerge_left : T₁^[M - (s + j)] (3 ^ (D + j) * T₁^[s + j] q - 1) = T₁^[M] (3 ^ D * q - 1))
    (hmerge_right : T₁^[M - (s + j)] (T₁^[s + j] q) = T₁^[M] q) :
    T₁^[D + M - s] (B D s q j - 1) = T₁^[M] (3 ^ D * q - 1) ∧
      T₁^[D + M - s] (B D s q j) = T₁^[M] q := by
  have h := equal_elapsed_pair_merger (D := D) (M := M) (s := s) (q := q) (j := j) (b := 0) hsj
    (by exact_mod_cast hpos)
    (by simpa using hmerge_left)
    (by simpa using hmerge_right)
  simpa using h

/-- Non-negative offset specialization `B_j' = B D s q j + 2 ^ (D + j) * b` (`b : ℕ`) of Eq. (4). -/
theorem equal_elapsed_pair_merger_nat {D M s q j b : ℕ}
    (hsj : s + j ≤ M)
    (hpos : 1 ≤ T₁^[s + j] q + b)
    (hmerge_left : T₁^[M - (s + j)] (3 ^ (D + j) * (T₁^[s + j] q + b) - 1) = T₁^[M] (3 ^ D * q - 1))
    (hmerge_right : T₁^[M - (s + j)] (T₁^[s + j] q + b) = T₁^[M] q) :
    T₁^[D + M - s] (B D s q j + 2 ^ (D + j) * b - 1) = T₁^[M] (3 ^ D * q - 1) ∧
      T₁^[D + M - s] (B D s q j + 2 ^ (D + j) * b) = T₁^[M] q := by
  have hcast : Int.toNat ((T₁^[s + j] q : ℤ) + (b : ℤ)) = T₁^[s + j] q + b := by omega
  have h := equal_elapsed_pair_merger (D := D) (M := M) (s := s) (q := q) (j := j) (b := (b : ℤ))
    hsj (by omega) (by rwa [hcast]) (by rwa [hcast])
  simpa only [shiftedB_natCast] using h

/-- First-visit hitting time `τ(n) ∈ ℕ∞` of `T₁` into `{1, 2}` (`W1911` §1 line 13 & line 51,
taking value `⊤` if `n` never visits `{1, 2}`). -/
noncomputable def tau12 (n : ℕ) : ℕ∞ :=
  open Classical in
  if h : ∃ k : ℕ, T₁^[k] n = 1 ∨ T₁^[k] n = 2 then (Nat.find h : ℕ∞) else ⊤

/-- One step of `T₁` shrinks any integer by at most a factor of `2`: `z ≤ 2 * T₁ z`. -/
lemma le_two_mul_T₁ (z : ℕ) : z ≤ 2 * T₁ z := by
  unfold T₁
  split_ifs <;> omega

/-- `r` steps of `T₁` shrink any integer by at most `2 ^ r`: `z ≤ 2 ^ r * T₁^[r] z`. -/
lemma le_two_pow_mul_iterate_T₁ (z r : ℕ) : z ≤ 2 ^ r * T₁^[r] z := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    have hstep := le_two_mul_T₁ (T₁^[r] z)
    calc
      z ≤ 2 ^ r * T₁^[r] z := ih
      _ ≤ 2 ^ r * (2 * T₁ (T₁^[r] z)) := Nat.mul_le_mul_left _ hstep
      _ = 2 ^ (r + 1) * T₁ (T₁^[r] z) := by rw [pow_succ]; ring

/-- **Halving Lower Bound (`W1911` §1 line 51):**
If `z > 2 * 2 ^ t`, then `T₁^[r] z > 2` (so `z` cannot visit `{1, 2}`) for every `r ≤ t`. -/
theorem two_lt_iterate_T₁_of_two_mul_pow_lt {z t : ℕ} (hz : 2 * 2 ^ t < z)
    {r : ℕ} (hr : r ≤ t) : 2 < T₁^[r] z := by
  have hle := le_two_pow_mul_iterate_T₁ z r
  have hpow : 2 ^ r ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) hr
  by_contra hnot
  have h2 : T₁^[r] z ≤ 2 := by omega
  have hmul : 2 ^ r * T₁^[r] z ≤ 2 ^ t * 2 := Nat.mul_le_mul hpow h2
  omega

lemma tau12_eq_natCast_iff {n k : ℕ} :
    tau12 n = (k : ℕ∞) ↔
      (T₁^[k] n = 1 ∨ T₁^[k] n = 2) ∧ ∀ r < k, T₁^[r] n ≠ 1 ∧ T₁^[r] n ≠ 2 := by
  classical
  unfold tau12
  constructor
  · intro h
    by_cases hex : ∃ m : ℕ, T₁^[m] n = 1 ∨ T₁^[m] n = 2
    · rw [dif_pos hex] at h
      have hfind : Nat.find hex = k := Nat.cast_injective h
      subst hfind
      refine ⟨Nat.find_spec hex, fun r hr => ?_⟩
      have hmin := Nat.find_min hex hr
      tauto
    · rw [dif_neg hex] at h
      exact absurd h (ENat.top_ne_natCast k)
  · rintro ⟨hk, hmin⟩
    have hex : ∃ m : ℕ, T₁^[m] n = 1 ∨ T₁^[m] n = 2 := ⟨k, hk⟩
    rw [dif_pos hex]
    congr 1
    rw [Nat.find_eq_iff]
    exact ⟨hk, fun r hr => by have := hmin r hr; tauto⟩

lemma tau12_eq_top_iff {n : ℕ} :
    tau12 n = ⊤ ↔ ∀ k : ℕ, T₁^[k] n ≠ 1 ∧ T₁^[k] n ≠ 2 := by
  classical
  unfold tau12
  by_cases hex : ∃ k : ℕ, T₁^[k] n = 1 ∨ T₁^[k] n = 2
  · rw [dif_pos hex]
    constructor
    · intro h
      exact absurd h (ne_of_lt (ENat.natCast_lt_top _))
    · intro hall
      obtain ⟨k, hk | hk⟩ := hex
      · exact False.elim ((hall k).1 hk)
      · exact False.elim ((hall k).2 hk)
  · rw [dif_neg hex]
    constructor
    · intro _ k
      have : ¬ (T₁^[k] n = 1 ∨ T₁^[k] n = 2) := fun h => hex ⟨k, h⟩
      tauto
    · intro _
      rfl

/-- Prefix decomposition of `tau12`: if `w` stays strictly above `2` for the first `t` steps,
`tau12 w = t + tau12 (T₁^[t] w)` in `ℕ∞` (both when finite and when `= ⊤`). -/
theorem tau12_eq_add_of_no_early_hit {w t : ℕ} (hw : ∀ r < t, 2 < T₁^[r] w) :
    tau12 w = (t : ℕ∞) + tau12 (T₁^[t] w) := by
  classical
  let z := T₁^[t] w
  by_cases hex : ∃ m : ℕ, T₁^[m] z = 1 ∨ T₁^[m] z = 2
  · let m₀ := Nat.find hex
    have hm₀_spec : T₁^[m₀] z = 1 ∨ T₁^[m₀] z = 2 := Nat.find_spec hex
    have hm₀_min : ∀ j < m₀, T₁^[j] z ≠ 1 ∧ T₁^[j] z ≠ 2 := by
      intro j hj
      have := Nat.find_min hex hj
      tauto
    have htau_z : tau12 z = (m₀ : ℕ∞) :=
      tau12_eq_natCast_iff.mpr ⟨hm₀_spec, hm₀_min⟩
    change tau12 w = (t : ℕ∞) + tau12 z
    rw [htau_z, ← Nat.cast_add]
    refine tau12_eq_natCast_iff.mpr ⟨?_, ?_⟩
    · rw [Nat.add_comm t m₀, Function.iterate_add_apply]
      exact hm₀_spec
    · intro r hr
      by_cases hrt : r < t
      · have h2 := hw r hrt
        omega
      · have hsub : r - t < m₀ := by omega
        have heq : T₁^[r] w = T₁^[r - t] z := by
          have hrw : r = (r - t) + t := by omega
          conv_lhs => rw [hrw, Function.iterate_add_apply]
        rw [heq]
        exact hm₀_min (r - t) hsub
  · have htau_z : tau12 z = ⊤ := by
      refine tau12_eq_top_iff.mpr fun m => ?_
      have : ¬ (T₁^[m] z = 1 ∨ T₁^[m] z = 2) := fun h => hex ⟨m, h⟩
      tauto
    change tau12 w = (t : ℕ∞) + tau12 z
    rw [htau_z]
    simp only [add_top]
    refine tau12_eq_top_iff.mpr fun r => ?_
    by_cases hrt : r < t
    · have h2 := hw r hrt
      omega
    · have heq : T₁^[r] w = T₁^[r - t] z := by
        have hrw : r = (r - t) + t := by omega
        conv_lhs => rw [hrw, Function.iterate_add_apply]
      rw [heq]
      have : ¬ (T₁^[r - t] z = 1 ∨ T₁^[r - t] z = 2) := fun h => hex ⟨r - t, h⟩
      tauto

/-- Synchronization shift of `{1, 2}` hitting times in `ℕ∞`: if `T₁^[t₁] w = T₁^[t₁ + s] w₀` and
neither trajectory visits `{1, 2}` prior to merger, then `tau12 w + s = tau12 w₀`. -/
theorem tau12_add_eq_of_sync {w w₀ t₁ s : ℕ}
    (h_sync : T₁^[t₁] w = T₁^[t₁ + s] w₀)
    (hw : ∀ r < t₁, 2 < T₁^[r] w)
    (hw₀ : ∀ r < t₁ + s, 2 < T₁^[r] w₀) :
    tau12 w + (s : ℕ∞) = tau12 w₀ := by
  rw [tau12_eq_add_of_no_early_hit hw, tau12_eq_add_of_no_early_hit hw₀, h_sync,
    add_comm _ (s : ℕ∞), ← add_assoc, ← Nat.cast_add, Nat.add_comm s t₁]

private lemma two_mul_pow_lt_leftArm_of_pow_add_two_le {d t u : ℕ}
    (hu : 2 ^ (t + 2) ≤ u) : 2 * 2 ^ (d + t) < 2 ^ d * u - 1 := by
  have h1 : 2 * 2 ^ t + 2 ≤ 2 ^ (t + 2) := by
    have ht_pos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    rw [pow_add]
    norm_num
    omega
  have hu' : 2 * 2 ^ t + 2 ≤ u := le_trans h1 hu
  have hd_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hmul : 2 ^ d * (2 * 2 ^ t + 2) ≤ 2 ^ d * u := Nat.mul_le_mul_left _ hu'
  have hpow : 2 ^ d * (2 * 2 ^ t + 2) = 2 * 2 ^ (d + t) + 2 * 2 ^ d := by
    rw [pow_add]
    ring
  omega

/-- **`W1911` §1 Line 51 & §4 Line 120 Exact `{1, 2}` First-Entry Shift Theorem:**
Suppose `s + j ≤ M`, `q ≥ 2 ^ (M + 2)`, `X_{s + j} + b ≥ 2 ^ (M - (s + j) + 2)` (in particular
whenever `X_{s + j} + b ≥ 2 ^ (M + 2)`), and the conditional mergers hold. Then:
1. Neither `B_j' - 1` nor `B_j'` (`B_j' = shiftedB D s q j b`) hits `{1, 2}` at or before
   `D + M - s`;
2. Both `{1, 2}` hitting dates in `ℕ∞` (allowing `⊤`) shift by exactly `-s` independently of
   `j` and `b`:
   `tau12 (B_j' - 1) + s = tau12 (leftArm D q)` and `tau12 B_j' + s = tau12 (rightArm D q)`. -/
theorem equal_elapsed_tau12_shift {D M s q j : ℕ} {b : ℤ}
    (hsj : s + j ≤ M)
    (hq : 2 ^ (M + 2) ≤ q)
    (hu' : (2 ^ (M - (s + j) + 2) : ℤ) ≤ (T₁^[s + j] q : ℤ) + b)
    (hmerge_left :
      T₁^[M - (s + j)] (3 ^ (D + j) * Int.toNat ((T₁^[s + j] q : ℤ) + b) - 1) =
        T₁^[M] (3 ^ D * q - 1))
    (hmerge_right :
      T₁^[M - (s + j)] (Int.toNat ((T₁^[s + j] q : ℤ) + b)) = T₁^[M] q) :
    (∀ r ≤ D + M - s, 2 < T₁^[r] (shiftedB D s q j b - 1) ∧ 2 < T₁^[r] (shiftedB D s q j b)) ∧
      tau12 (shiftedB D s q j b - 1) + (s : ℕ∞) = tau12 (leftArm D q) ∧
      tau12 (shiftedB D s q j b) + (s : ℕ∞) = tau12 (rightArm D q) := by
  have hu'_posZ : 1 ≤ (T₁^[s + j] q : ℤ) + b := by
    have : (4 : ℤ) ≤ (2 ^ (M - (s + j) + 2) : ℤ) := by
      have hnat : 4 ≤ 2 ^ (M - (s + j) + 2) := by
        rw [pow_add]
        have := Nat.one_le_two_pow (n := M - (s + j))
        norm_num
        omega
      exact_mod_cast hnat
    omega
  obtain ⟨hL_eq, hR_eq⟩ :=
    equal_elapsed_pair_merger hsj hu'_posZ hmerge_left hmerge_right
  set u : ℕ := Int.toNat ((T₁^[s + j] q : ℤ) + b)
  have hu_ge : 2 ^ (M - (s + j) + 2) ≤ u := by
    have : ((2 ^ (M - (s + j) + 2) : ℕ) : ℤ) ≤ (u : ℤ) := by
      rw [Int.toNat_of_nonneg (by omega)]
      exact hu'
    exact_mod_cast this
  have hB' : shiftedB D s q j b = 2 ^ (D + j) * u :=
    shiftedB_eq_rightArm (by omega)
  have htime : (D + j) + (M - (s + j)) = D + M - s := by omega
  have hB'_left_gt : 2 * 2 ^ (D + M - s) < shiftedB D s q j b - 1 := by
    rw [hB', ← htime]
    exact two_mul_pow_lt_leftArm_of_pow_add_two_le hu_ge
  have hB'_right_gt : 2 * 2 ^ (D + M - s) < shiftedB D s q j b := by omega
  have hno_hit_B' :
      ∀ r ≤ D + M - s,
        2 < T₁^[r] (shiftedB D s q j b - 1) ∧ 2 < T₁^[r] (shiftedB D s q j b) := by
    intro r hr
    exact ⟨two_lt_iterate_T₁_of_two_mul_pow_lt hB'_left_gt hr,
      two_lt_iterate_T₁_of_two_mul_pow_lt hB'_right_gt hr⟩
  have hq_pos : 1 ≤ q := by
    have : 4 ≤ 2 ^ (M + 2) := by
      rw [pow_add]
      have := Nat.one_le_two_pow (n := M)
      norm_num
      omega
    omega
  have hL0_gt : 2 * 2 ^ (D + M) < leftArm D q :=
    two_mul_pow_lt_leftArm_of_pow_add_two_le hq
  have hR0_gt : 2 * 2 ^ (D + M) < rightArm D q := by
    have := leftArm_add_one (d := D) hq_pos
    omega
  have hts : (D + M - s) + s = D + M := by omega
  have hL0_sync : T₁^[(D + M - s) + s] (leftArm D q) = T₁^[M] (3 ^ D * q - 1) := by
    rw [hts, Nat.add_comm D M, Function.iterate_add_apply, T₁_iterate_leftArm hq_pos]
  have hR0_sync : T₁^[(D + M - s) + s] (rightArm D q) = T₁^[M] q := by
    rw [hts, Nat.add_comm D M, Function.iterate_add_apply, T₁_iterate_rightArm]
  refine ⟨hno_hit_B', ?_, ?_⟩
  · exact tau12_add_eq_of_sync
      (hL_eq.trans hL0_sync.symm)
      (fun r hr => (hno_hit_B' r hr.le).1)
      (fun r hr => two_lt_iterate_T₁_of_two_mul_pow_lt hL0_gt (by omega))
  · exact tau12_add_eq_of_sync
      (hR_eq.trans hR0_sync.symm)
      (fun r hr => (hno_hit_B' r hr.le).2)
      (fun r hr => two_lt_iterate_T₁_of_two_mul_pow_lt hR0_gt (by omega))

/-- **`W1911` §1 Line 52 Distinct Terminal Futures (`Y_M ≠ X_M`):**
If `q ≥ 2 ^ (M + 2)` and the original adjacent pair `(L_D q, R_D q)` has distinct `{1, 2}` hitting
times (e.g. `tau12 (L_D q) ≤ w < 2 * v < tau12 (R_D q)`), then the two common futures at time `M`
must be distinct: `T₁^[M] (3 ^ D * q - 1) ≠ T₁^[M] q`. -/
theorem YM_ne_XM_of_tau12_ne {D M q : ℕ} (hq : 2 ^ (M + 2) ≤ q)
    (hne : tau12 (leftArm D q) ≠ tau12 (rightArm D q)) :
    T₁^[M] (3 ^ D * q - 1) ≠ T₁^[M] q := by
  intro heq
  have hq_pos : 1 ≤ q := by
    have : 4 ≤ 2 ^ (M + 2) := by
      rw [pow_add]
      have := Nat.one_le_two_pow (n := M)
      norm_num
      omega
    omega
  have hL0_gt : 2 * 2 ^ (D + M) < leftArm D q :=
    two_mul_pow_lt_leftArm_of_pow_add_two_le hq
  have hR0_gt : 2 * 2 ^ (D + M) < rightArm D q := by
    have := leftArm_add_one (d := D) hq_pos
    omega
  have hsync : T₁^[D + M] (leftArm D q) = T₁^[D + M + 0] (rightArm D q) := by
    simp only [add_zero]
    rw [Nat.add_comm D M, Function.iterate_add_apply, Function.iterate_add_apply,
      T₁_iterate_leftArm hq_pos, T₁_iterate_rightArm, heq]
  have htau := tau12_add_eq_of_sync hsync
    (fun r hr => two_lt_iterate_T₁_of_two_mul_pow_lt hL0_gt hr.le)
    (fun r hr => two_lt_iterate_T₁_of_two_mul_pow_lt hR0_gt (by omega))
  simp only [Nat.cast_zero, add_zero] at htau
  exact hne htau

/-- **`W1911` §4 Line 120 Pairwise Distinctness of All Diagonal `(j, b)` Adjacent Pairs:**
Across all indices `j` with odd center `T₁^[s + j] q % 2 = 1` and all even integer offsets `b`
with `T₁^[s + j] q + b ≥ 1`, both the right arms `shiftedB D s q j b` and the adjacent pairs
`(shiftedB D s q j b - 1, shiftedB D s q j b)` are pairwise distinct (`j₁ = j₂ ∧ b₁ = b₂`). -/
theorem shiftedB_inj_across_odd_centers {D s q j₁ j₂ : ℕ} {b₁ b₂ : ℤ}
    (hodd₁ : T₁^[s + j₁] q % 2 = 1) (hodd₂ : T₁^[s + j₂] q % 2 = 1)
    (hb₁_even : b₁ % 2 = 0) (hb₂_even : b₂ % 2 = 0)
    (hpos₁ : 1 ≤ (T₁^[s + j₁] q : ℤ) + b₁) (hpos₂ : 1 ≤ (T₁^[s + j₂] q : ℤ) + b₂)
    (heq : shiftedB D s q j₁ b₁ = shiftedB D s q j₂ b₂) :
    j₁ = j₂ ∧ b₁ = b₂ := by
  rw [shiftedB_eq_rightArm (by omega), shiftedB_eq_rightArm (by omega)] at heq
  have hu₁_odd : (Int.toNat ((T₁^[s + j₁] q : ℤ) + b₁)) % 2 = 1 := by omega
  have hu₂_odd : (Int.toNat ((T₁^[s + j₂] q : ℤ) + b₂)) % 2 = 1 := by omega
  obtain ⟨hj, hu⟩ := rightArm_shift_inj_of_odd (D := D) hu₁_odd hu₂_odd heq
  subst hj
  have huZ : ((Int.toNat ((T₁^[s + j₁] q : ℤ) + b₁) : ℕ) : ℤ) =
      ((Int.toNat ((T₁^[s + j₁] q : ℤ) + b₂) : ℕ) : ℤ) := by exact_mod_cast hu
  exact ⟨rfl, by omega⟩

/-- **`W1911` §1 Eq. (2) General Three-Parameter `(a, j, b)` Pair Merger:**
For any `a ≤ M`, signed spacing shift `j : ℤ` (`0 ≤ D + j`), and signed offset `b : ℤ`
(`1 ≤ X_a + b`), conditional merger after `M - a` steps implies both arms of
`(L_{D + j}(X_a + b), R_{D + j}(X_a + b))` reach `(Y_M, X_M)` at time `D + j + M - a`. -/
theorem general_shifted_pair_merger {D M a q : ℕ} {j b : ℤ}
    (haM : a ≤ M)
    (hDj : 0 ≤ (D : ℤ) + j)
    (hpos : 1 ≤ (T₁^[a] q : ℤ) + b)
    (hmerge_left :
      T₁^[M - a] (3 ^ Int.toNat ((D : ℤ) + j) * Int.toNat ((T₁^[a] q : ℤ) + b) - 1) =
        T₁^[M] (3 ^ D * q - 1))
    (hmerge_right :
      T₁^[M - a] (Int.toNat ((T₁^[a] q : ℤ) + b)) = T₁^[M] q) :
    let d := Int.toNat ((D : ℤ) + j)
    let u := Int.toNat ((T₁^[a] q : ℤ) + b)
    T₁^[d + (M - a)] (leftArm d u) = T₁^[M] (3 ^ D * q - 1) ∧
      T₁^[d + (M - a)] (rightArm d u) = T₁^[M] q := by
  dsimp only
  set d : ℕ := Int.toNat ((D : ℤ) + j)
  set u : ℕ := Int.toNat ((T₁^[a] q : ℤ) + b)
  have hu_pos : 1 ≤ u := by omega
  have _ := haM
  have _ := hDj
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm d (M - a), Function.iterate_add_apply, T₁_iterate_leftArm hu_pos]
    exact hmerge_left
  · rw [Nat.add_comm d (M - a), Function.iterate_add_apply, T₁_iterate_rightArm]
    exact hmerge_right

/-- **`W1911` §1 Line 51 General `+ j - a` Hitting-Time Shift in `ℕ∞`:**
Under the hypotheses of `general_shifted_pair_merger` with `q ≥ 2 ^ (M + 2)` and
`X_a + b ≥ 2 ^ (M - a + 2)`, both `{1, 2}` hitting times shift by `j - a` (stated additively
in `ℕ∞` as `tau12 (new) + (D + a) = tau12 (orig) + (D + j)`, valid for all signed `j ≥ -D`
and allowing `⊤`). -/
theorem general_shifted_tau12_shift {D M a q : ℕ} {j b : ℤ}
    (haM : a ≤ M)
    (hDj : 0 ≤ (D : ℤ) + j)
    (hq : 2 ^ (M + 2) ≤ q)
    (hu' : (2 ^ (M - a + 2) : ℤ) ≤ (T₁^[a] q : ℤ) + b)
    (hmerge_left :
      T₁^[M - a] (3 ^ Int.toNat ((D : ℤ) + j) * Int.toNat ((T₁^[a] q : ℤ) + b) - 1) =
        T₁^[M] (3 ^ D * q - 1))
    (hmerge_right :
      T₁^[M - a] (Int.toNat ((T₁^[a] q : ℤ) + b)) = T₁^[M] q) :
    let d := Int.toNat ((D : ℤ) + j)
    let u := Int.toNat ((T₁^[a] q : ℤ) + b)
    tau12 (leftArm d u) + ((D + a : ℕ) : ℕ∞) = tau12 (leftArm D q) + (d : ℕ∞) ∧
      tau12 (rightArm d u) + ((D + a : ℕ) : ℕ∞) = tau12 (rightArm D q) + (d : ℕ∞) := by
  dsimp only
  set d : ℕ := Int.toNat ((D : ℤ) + j)
  set u : ℕ := Int.toNat ((T₁^[a] q : ℤ) + b)
  have hu_posZ : 1 ≤ (T₁^[a] q : ℤ) + b := by
    have h4 : (4 : ℤ) ≤ (2 ^ (M - a + 2) : ℤ) := by
      have hnat : 4 ≤ 2 ^ (M - a + 2) := by
        rw [pow_add]
        have := Nat.one_le_two_pow (n := M - a)
        norm_num
        omega
      exact_mod_cast hnat
    omega
  obtain ⟨hL_eq, hR_eq⟩ :=
    general_shifted_pair_merger haM hDj hu_posZ hmerge_left hmerge_right
  have hu_ge : 2 ^ (M - a + 2) ≤ u := by
    have : ((2 ^ (M - a + 2) : ℕ) : ℤ) ≤ (u : ℤ) := by
      rw [Int.toNat_of_nonneg (by omega)]
      exact hu'
    exact_mod_cast this
  have hu_pos : 1 ≤ u := by omega
  have hq_pos : 1 ≤ q := by
    have : 4 ≤ 2 ^ (M + 2) := by
      rw [pow_add]
      have := Nat.one_le_two_pow (n := M)
      norm_num
      omega
    omega
  have hLd_gt : 2 * 2 ^ (d + (M - a)) < leftArm d u :=
    two_mul_pow_lt_leftArm_of_pow_add_two_le hu_ge
  have hRd_gt : 2 * 2 ^ (d + (M - a)) < rightArm d u := by
    have := leftArm_add_one (d := d) hu_pos
    omega
  have hL0_gt : 2 * 2 ^ (D + M) < leftArm D q :=
    two_mul_pow_lt_leftArm_of_pow_add_two_le hq
  have hR0_gt : 2 * 2 ^ (D + M) < rightArm D q := by
    have := leftArm_add_one (d := D) hq_pos
    omega
  have hL0_sync : T₁^[D + M] (leftArm D q) = T₁^[M] (3 ^ D * q - 1) := by
    rw [Nat.add_comm D M, Function.iterate_add_apply, T₁_iterate_leftArm hq_pos]
  have hR0_sync : T₁^[D + M] (rightArm D q) = T₁^[M] q := by
    rw [Nat.add_comm D M, Function.iterate_add_apply, T₁_iterate_rightArm]
  have htau_Ld := tau12_eq_add_of_no_early_hit (w := leftArm d u) (t := d + (M - a))
    (fun r hr => two_lt_iterate_T₁_of_two_mul_pow_lt hLd_gt hr.le)
  have htau_Rd := tau12_eq_add_of_no_early_hit (w := rightArm d u) (t := d + (M - a))
    (fun r hr => two_lt_iterate_T₁_of_two_mul_pow_lt hRd_gt hr.le)
  have htau_L0 := tau12_eq_add_of_no_early_hit (w := leftArm D q) (t := D + M)
    (fun r hr => two_lt_iterate_T₁_of_two_mul_pow_lt hL0_gt hr.le)
  have htau_R0 := tau12_eq_add_of_no_early_hit (w := rightArm D q) (t := D + M)
    (fun r hr => two_lt_iterate_T₁_of_two_mul_pow_lt hR0_gt hr.le)
  have htime_eq : ((d + (M - a) + (D + a) : ℕ) : ℕ∞) = ((D + M + d : ℕ) : ℕ∞) := by
    congr 1
    omega
  refine ⟨?_, ?_⟩
  · rw [htau_Ld, htau_L0, hL_eq, hL0_sync]
    calc
      ((d + (M - a) : ℕ) : ℕ∞) + tau12 (T₁^[M] (3 ^ D * q - 1)) + ((D + a : ℕ) : ℕ∞)
        = (((d + (M - a) : ℕ) : ℕ∞) + ((D + a : ℕ) : ℕ∞)) + tau12 (T₁^[M] (3 ^ D * q - 1)) := by
            rw [add_right_comm]
      _ = ((d + (M - a) + (D + a) : ℕ) : ℕ∞) + tau12 (T₁^[M] (3 ^ D * q - 1)) := by
            rw [← Nat.cast_add]
      _ = ((D + M + d : ℕ) : ℕ∞) + tau12 (T₁^[M] (3 ^ D * q - 1)) := by
            rw [htime_eq]
      _ = (((D + M : ℕ) : ℕ∞) + (d : ℕ∞)) + tau12 (T₁^[M] (3 ^ D * q - 1)) := by
            rw [Nat.cast_add]
      _ = ((D + M : ℕ) : ℕ∞) + tau12 (T₁^[M] (3 ^ D * q - 1)) + (d : ℕ∞) := by
            rw [add_right_comm]
  · rw [htau_Rd, htau_R0, hR_eq, hR0_sync]
    calc
      ((d + (M - a) : ℕ) : ℕ∞) + tau12 (T₁^[M] q) + ((D + a : ℕ) : ℕ∞)
        = (((d + (M - a) : ℕ) : ℕ∞) + ((D + a : ℕ) : ℕ∞)) + tau12 (T₁^[M] q) := by
            rw [add_right_comm]
      _ = ((d + (M - a) + (D + a) : ℕ) : ℕ∞) + tau12 (T₁^[M] q) := by
            rw [← Nat.cast_add]
      _ = ((D + M + d : ℕ) : ℕ∞) + tau12 (T₁^[M] q) := by
            rw [htime_eq]
      _ = (((D + M : ℕ) : ℕ∞) + (d : ℕ∞)) + tau12 (T₁^[M] q) := by
            rw [Nat.cast_add]
      _ = ((D + M : ℕ) : ℕ∞) + tau12 (T₁^[M] q) + (d : ℕ∞) := by
            rw [add_right_comm]

end Collatz.EqualElapsedPairs
