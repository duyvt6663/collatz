import Collatz.Statements
import Collatz.Cycles
import Collatz.Affine

/-!
# Leading Ternary Digits, Four-Digit Coboundary, Eight-Step Phase Cover, and One-Bit Binary Flips

Machine-checked formalization of the discrete algebraic, phase-cover, waiting-indicator, and
one-bit binary-flip theorems from:
* **W1736 (`N4404`)** — *"Two leading ternary digits three steps apart"*
* **W1731** — *"Flip one binary input bit and read one leading ternary digit"*

Working with the shortcut Collatz map `T₁` (`T₁ (2x) = x`, `T₁ (2x + 1) = 3x + 2`, i.e.,
`T₁ n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2`) from `Collatz/Statements.lean`, we prove:

1. **§1. Leading Ternary Digit & Exact Four-Digit Coboundary (`W1736` §§1–2, 100% Unconditional)**:
   - `no_adjacent_zeros`: on every positive `T₁`-orbit, a leading ternary digit `2`
     (`leadingTrit y = 0`) is always immediately followed by a leading ternary digit `1`
     (`leadingTrit (T₁ y) = 1`).
   - `no_three_consecutive_ones`: three consecutive leading ternary `1`s are impossible on any
     positive `T₁`-orbit (`leadingTrit y = 1 → leadingTrit (T₁ y) = 1 → leadingTrit (T₁^[2] y) = 0`).
   - `orbitScore_eq_coboundary` (**`W1736` Eq. (3)**): for **every** `x > 0` and **every** `s : ℕ`
     (phase-aligned or not),
     `orbitScore x s = leadingTrit (T₁^[s] x) + leadingTrit (T₁^[s + 3] x)
                         - leadingTrit (T₁^[s + 1] x) - leadingTrit (T₁^[s + 2] x)`.
   - `sum_orbitScore_period_eq_zero`: exact telescoping to `0` over any `T₁`-cycle of period `p > 0`.

2. **§2. Unconditional Eight-Step Phase Cover (`W1731` §1 & `W1736` §1 Eq. (1))**:
   - `ternaryMantissa` & `inPhaseWindow_iff_ternaryMantissa_lt`: unique power-of-3 rescaling of any
     positive rational `q > 0` into `[1, 3)`.
   - `exists_phase_aligned_in_eight`: for every `q : ℚ` with `0 < q`, some `i ∈ Finset.range 8`
     places `q / 2 ^ i` into the aligned window `[1, 32 / 27)` modulo powers of `3`.
   - `alignedDate`: first aligned step `s ∈ [t, t + 7]` for `x / 2 ^ s` (`x > 0`).

3. **§3. Exact Multiplicative Product & `W1736` Eq. (2) First-Hit Waiting Indicator**:
   - `iterate_T₁_eq_mul_oddProduct`: exact rational factorization
     `(T₁^[s] x : ℚ) = x * (3 ^ oddCount x s / 2 ^ s) * oddProduct x s`.
   - `leadingTrit_eq_one_of_phase_and_product`: phase alignment at `s` together with
     `oddProduct < 1483 / 1000` forces `(g_s, g_{s+3}) = (1, 1)` and `orbitScore x s = 1`.
   - `orbitScore_eq_zero_of_firstHitT₁_le`: **unconditional** proof of all four boundary/post-hit
     cases `firstHitT₁ x ≤ s + 3` (`s ≥ τ`, `s = τ - 1` at state `2`, `s = τ - 2` at state `4`,
     `s = τ - 3` at state `8`).
   - `orbitScore_eq_waiting_indicator` (**`W1736` Eq. (2)**): assuming `N2630ProductBound`,
     `orbitScore x (alignedDate x t) = if alignedDate x t + 3 < firstHitT₁ x then 1 else 0`
     for every `x > 0` reaching `1`, plus the escape and `-2` non-convergence corollaries.

4. **§4. `W1731` §2 Eq. (4) — One-Bit Binary Flip Leading-Digit Dichotomy**:
   - For `B ≥ 5`, `A = 2 ^ (B - 2)`, `X = 2 * A + j`, `Y = 3 * A + j` (`j < A / 8`), we prove
     `X ^^^ A = Y`, exact agreement of the first `B - 2` `T₁`-parities, opposite `(B - 2)`-th
     parities (`T₁^[B - 2] Y = T₁^[B - 2] X + 3 ^ oddCount X (B - 2)`), and the unconditional
     product-to-digit dichotomy at `t = alignedDate A (5 * B)`:
     `oddProduct X t < 32 / 27 → (g(T₁^[t - 1] X), g(T₁^[t] X)) = (1, 0)` and
     `oddProduct Y t < 32 / 27 → (g(T₁^[t - 1] Y), g(T₁^[t] Y)) = (0, 1)`.
-/

namespace Collatz.TernaryDigits

open Finset Classical
open Collatz.Cycles Collatz.Affine

/-! ## §1. Leading Ternary Digit, Forbidden Word Transitions & Four-Digit Coboundary -/

/-- Indicator of a leading base-3 digit equal to `1`: for `y > 0` with `k = Nat.log 3 y`,
`leadingTrit y = 1` when `3 ^ k ≤ y < 2 * 3 ^ k` (leading ternary digit `1`) and
`leadingTrit y = 0` when `2 * 3 ^ k ≤ y < 3 ^ (k + 1)` (leading ternary digit `2`). -/
def leadingTrit (y : ℕ) : ℤ :=
  if y < 2 * 3 ^ Nat.log 3 y then 1 else 0

/-- The `W1736` §1 scoring table on two leading-trit indicators `(g₀, g₃)`:
`11 ↦ 1`, `01` or `10 ↦ 0`, `00 ↦ -2`. -/
def tritScore (g0 g3 : ℤ) : ℤ :=
  if g0 = 1 ∧ g3 = 1 then 1 else if g0 = 0 ∧ g3 = 0 then -2 else 0

/-- The two-reading score `Z` at distance `3` starting from step `s` on the `T₁`-orbit of `x`. -/
def orbitScore (x s : ℕ) : ℤ :=
  tritScore (leadingTrit (T₁^[s] x)) (leadingTrit (T₁^[s + 3] x))

lemma leadingTrit_zero_or_one (y : ℕ) : leadingTrit y = 0 ∨ leadingTrit y = 1 := by
  unfold leadingTrit
  split_ifs <;> simp

lemma three_pow_mod_two (n : ℕ) : (3 ^ n) % 2 = 1 := by
  induction n with
  | zero => rfl
  | succ r ih => rw [pow_succ, Nat.mul_mod, ih]

/-- Uniqueness of the base-3 exponent `k = Nat.log 3 y` from `3 ^ k ≤ y < 3 ^ (k + 1)`. -/
lemma nat_log_three_eq_of_bounds {y k : ℕ} (hlo : 3 ^ k ≤ y) (hhi : y < 3 ^ (k + 1)) :
    Nat.log 3 y = k := by
  have hy0 : y ≠ 0 := by
    have hkpos : 0 < 3 ^ k := pow_pos (by norm_num) k
    omega
  have hlog_lo : 3 ^ Nat.log 3 y ≤ y := Nat.pow_log_le_self 3 hy0
  have hlog_hi : y < 3 ^ (Nat.log 3 y + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 3) y
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hle : 3 ^ (Nat.log 3 y + 1) ≤ 3 ^ k :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have hle : 3 ^ (k + 1) ≤ 3 ^ Nat.log 3 y :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

lemma leadingTrit_eq_one_of_bounds {y k : ℕ} (hlo : 3 ^ k ≤ y) (hhi : y < 2 * 3 ^ k) :
    leadingTrit y = 1 := by
  have hkpos : 0 < 3 ^ k := pow_pos (by norm_num) k
  have hhi3 : y < 3 ^ (k + 1) := by
    rw [pow_succ]
    omega
  have hlog := nat_log_three_eq_of_bounds hlo hhi3
  unfold leadingTrit
  rw [hlog, if_pos hhi]

lemma leadingTrit_eq_zero_of_bounds {y k : ℕ} (hlo : 2 * 3 ^ k ≤ y) (hhi : y < 3 ^ (k + 1)) :
    leadingTrit y = 0 := by
  have hlo1 : 3 ^ k ≤ y := by omega
  have hlog := nat_log_three_eq_of_bounds hlo1 hhi
  unfold leadingTrit
  rw [hlog, if_neg (by omega)]

/-- **First Forbidden Transition (`W1736` §2): No Adjacent Zeros.**
On every positive `T₁`-trajectory, after a leading ternary digit `2` (`leadingTrit y = 0`) always
comes a leading ternary digit `1` (`leadingTrit (T₁ y) = 1`). -/
theorem no_adjacent_zeros {y : ℕ} (hy : 0 < y) (h0 : leadingTrit y = 0) :
    leadingTrit (T₁ y) = 1 := by
  let k := Nat.log 3 y
  have hpow_pos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
  have hlo_k : 3 ^ k ≤ y := Nat.pow_log_le_self 3 (by omega)
  have hhi_k : y < 3 * 3 ^ k := by
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 3) y
    change y < 3 ^ (k + 1) at h
    rw [pow_succ] at h
    linarith
  have hge2 : 2 * 3 ^ k ≤ y := by
    unfold leadingTrit at h0
    change (if y < 2 * 3 ^ k then (1 : ℤ) else 0) = 0 at h0
    split_ifs at h0 with hlt <;> omega
  rcases Nat.mod_two_eq_zero_or_one y with hev | hodd
  · rw [T₁_even hev]
    exact leadingTrit_eq_one_of_bounds (k := k) (by omega) (by omega)
  · rw [T₁_odd hodd]
    refine leadingTrit_eq_one_of_bounds (k := k + 1) ?_ ?_
    · rw [pow_succ]
      omega
    · rw [pow_succ]
      omega

/-- **Second Forbidden Transition (`W1736` §2): No Three Consecutive Ones.**
Three consecutive leading ternary digits equal to `1` are impossible on any positive `T₁`-orbit. -/
theorem no_three_consecutive_ones {y : ℕ} (hy : 0 < y)
    (h0 : leadingTrit y = 1) (h1 : leadingTrit (T₁ y) = 1) :
    leadingTrit (T₁^[2] y) = 0 := by
  let k := Nat.log 3 y
  have hlo_k : 3 ^ k ≤ y := Nat.pow_log_le_self 3 (by omega)
  have hlt2_k : y < 2 * 3 ^ k := by
    unfold leadingTrit at h0
    change (if y < 2 * 3 ^ k then (1 : ℤ) else 0) = 1 at h0
    split_ifs at h0 with hlt
    · exact hlt
    · omega
  let z := T₁ y
  have hm_exists : ∃ m : ℕ, 3 * 3 ^ m < 2 * z ∧ z < 2 * 3 ^ m := by
    rcases Nat.mod_two_eq_zero_or_one y with hev | hodd
    · rcases hk : k with _ | m
      · exfalso
        rw [hk] at hlo_k hlt2_k
        omega
      · rw [hk] at hlo_k hlt2_k
        have hz_eq : 2 * z = y := by
          dsimp [z]
          rw [T₁_even hev]
          omega
        have hk_eq : 3 ^ (m + 1) = 3 * 3 ^ m := by
          rw [pow_succ]
          ring
        rw [hk_eq] at hlo_k hlt2_k
        have hm_odd : (3 * 3 ^ m) % 2 = 1 := by
          have := three_pow_mod_two m
          omega
        have h2z_gt : 3 * 3 ^ m < 2 * z := by omega
        have hz_lo : 3 ^ m ≤ z := by
          have : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by norm_num)
          omega
        have hz_hi : z < 3 ^ (m + 1) := by
          rw [hk_eq]
          omega
        have hlog_z : Nat.log 3 z = m := nat_log_three_eq_of_bounds hz_lo hz_hi
        have hz_lt2 : z < 2 * 3 ^ m := by
          change leadingTrit z = 1 at h1
          unfold leadingTrit at h1
          rw [hlog_z] at h1
          split_ifs at h1 with hlt
          · exact hlt
          · omega
        exact ⟨m, h2z_gt, hz_lt2⟩
    · have hz_eq : 2 * z = 3 * y + 1 := by
        dsimp [z]
        rw [T₁_odd hodd]
        omega
      have hk_pos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
      have h2z_gt : 3 * 3 ^ k < 2 * z := by omega
      have hz_lo : 3 ^ k ≤ z := by omega
      have hz_hi : z < 3 ^ (k + 1) := by
        rw [pow_succ]
        omega
      have hlog_z : Nat.log 3 z = k := nat_log_three_eq_of_bounds hz_lo hz_hi
      have hz_lt2 : z < 2 * 3 ^ k := by
        change leadingTrit z = 1 at h1
        unfold leadingTrit at h1
        rw [hlog_z] at h1
        split_ifs at h1 with hlt
        · exact hlt
        · omega
      exact ⟨k, h2z_gt, hz_lt2⟩
  obtain ⟨m, h2z_gt, hz_lt2⟩ := hm_exists
  change leadingTrit (T₁ z) = 0
  rcases Nat.mod_two_eq_zero_or_one z with hzev | hzodd
  · rcases m with _ | r
    · omega
    · rw [T₁_even hzev]
      have hm_eq : 3 ^ (r + 1) = 3 * 3 ^ r := by
        rw [pow_succ]
        ring
      rw [hm_eq] at h2z_gt hz_lt2
      have hr_pos : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by norm_num)
      refine leadingTrit_eq_zero_of_bounds (k := r) ?_ ?_
      · omega
      · rw [hm_eq]
        omega
  · rw [T₁_odd hzodd]
    have hm_pos : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by norm_num)
    refine leadingTrit_eq_zero_of_bounds (k := m) ?_ ?_
    · omega
    · rw [pow_succ]
      omega

/-- **`W1736` §2 Eq. (3) — Exact Four-Digit Coboundary Identity (100% Unconditional).**
For **every** positive integer `x` and **every** step `s : ℕ` (whether phase-aligned or not),
the distance-3 score `orbitScore x s` equals the coboundary `g_s + g_{s+3} - g_{s+1} - g_{s+2}`. -/
theorem orbitScore_eq_coboundary {x : ℕ} (hx : 0 < x) (s : ℕ) :
    orbitScore x s =
      leadingTrit (T₁^[s] x) + leadingTrit (T₁^[s + 3] x)
        - leadingTrit (T₁^[s + 1] x) - leadingTrit (T₁^[s + 2] x) := by
  let y := T₁^[s] x
  have hy0 : 0 < y := iterate_T₁_pos hx s
  have hy1 : 0 < T₁ y := T₁_pos hy0
  have hy2 : 0 < T₁^[2] y := iterate_T₁_pos hy0 2
  have hs1 : T₁^[s + 1] x = T₁ y := by
    rw [Nat.add_comm s 1, Function.iterate_add_apply, Function.iterate_one]
  have hs2 : T₁^[s + 2] x = T₁^[2] y := by
    rw [Nat.add_comm s 2, Function.iterate_add_apply]
  have hs3 : T₁^[s + 3] x = T₁ (T₁^[2] y) := by
    calc
      T₁^[s + 3] x = T₁^[(s + 2) + 1] x := by ring_nf
      _ = T₁ (T₁^[s + 2] x) := Function.iterate_succ_apply' T₁ (s + 2) x
      _ = T₁ (T₁^[2] y) := by rw [hs2]
  unfold orbitScore
  change tritScore (leadingTrit y) (leadingTrit (T₁^[s + 3] x)) =
    leadingTrit y + leadingTrit (T₁^[s + 3] x)
      - leadingTrit (T₁^[s + 1] x) - leadingTrit (T₁^[s + 2] x)
  rw [hs1, hs2, hs3]
  have h01 := no_adjacent_zeros hy0
  have h12 := no_adjacent_zeros hy1
  have h23 := no_adjacent_zeros hy2
  have h012 := no_three_consecutive_ones hy0
  have h123 := no_three_consecutive_ones hy1
  rw [show T₁^[2] y = T₁ (T₁ y) from rfl] at h012 h23 ⊢
  rw [show T₁^[2] (T₁ y) = T₁ (T₁ (T₁ y)) from rfl] at h123
  rcases leadingTrit_zero_or_one y with g0 | g0 <;>
    rcases leadingTrit_zero_or_one (T₁ y) with g1 | g1 <;>
    rcases leadingTrit_zero_or_one (T₁ (T₁ y)) with g2 | g2 <;>
    rcases leadingTrit_zero_or_one (T₁ (T₁ (T₁ y))) with g3 | g3 <;>
    simp_all [tritScore]

/-- Periodic shift invariance of finite range sums. -/
lemma sum_range_periodic_shift {f : ℕ → ℤ} {p : ℕ} (hf : ∀ s : ℕ, f (s + p) = f s) :
    ∀ k : ℕ, ∑ s ∈ Finset.range p, f (s + k) = ∑ s ∈ Finset.range p, f s := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : ∑ s ∈ Finset.range (p + 1), f (s + k) =
        (∑ s ∈ Finset.range p, f (s + k)) + f (p + k) :=
      Finset.sum_range_succ (fun s => f (s + k)) p
    have h2 : ∑ s ∈ Finset.range (p + 1), f (s + k) =
        (∑ s ∈ Finset.range p, f (s + 1 + k)) + f (0 + k) :=
      Finset.sum_range_succ' (fun s => f (s + k)) p
    have hfk : f (p + k) = f (0 + k) := by
      rw [Nat.add_comm p k, Nat.zero_add, hf k]
    have hshift : (∑ s ∈ Finset.range p, f (s + (k + 1))) = ∑ s ∈ Finset.range p, f (s + k) := by
      have hrew : (∑ s ∈ Finset.range p, f (s + 1 + k)) =
          ∑ s ∈ Finset.range p, f (s + (k + 1)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Nat.add_assoc, Nat.add_comm 1 k]
      linarith
    exact hshift.trans ih

/-- **Unconditional Periodic Cancellation (`W1736` §2).**
Over any `T₁`-cycle of period `p > 0` on positive integers, the distance-3 score `orbitScore`
telescopes identically to `0`. -/
theorem sum_orbitScore_period_eq_zero {y p : ℕ} (hy : 0 < y) (_hp : 0 < p)
    (hper : T₁^[p] y = y) :
    ∑ s ∈ Finset.range p, orbitScore y s = 0 := by
  let f : ℕ → ℤ := fun s => leadingTrit (T₁^[s] y)
  have hf_per : ∀ s : ℕ, f (s + p) = f s := by
    intro s
    dsimp [f]
    rw [Function.iterate_add_apply, hper]
  have hcob : ∀ s ∈ Finset.range p,
      orbitScore y s = f s + f (s + 3) - f (s + 1) - f (s + 2) :=
    fun s _ => orbitScore_eq_coboundary hy s
  rw [Finset.sum_congr rfl hcob, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  rw [sum_range_periodic_shift hf_per 3, sum_range_periodic_shift hf_per 1,
    sum_range_periodic_shift hf_per 2]
  ring

/-! ## §2. Unconditional Eight-Step Phase Cover (`W1731` §1 & `W1736` §1 Eq. (1)) -/

/-- A positive rational `q` lies in the aligned ternary phase window `[1, 32 / 27)` modulo powers
of `3` (`W1731` Eq. (1) & `W1736` Eq. (1)). -/
def InPhaseWindow (q : ℚ) : Prop :=
  ∃ k : ℤ, (1 : ℚ) ≤ q * (3 : ℚ) ^ k ∧ q * (3 : ℚ) ^ k < 32 / 27

lemma nat_cast_le_three_pow (m : ℕ) : (m : ℚ) ≤ (3 : ℚ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have h1 : (1 : ℚ) ≤ (3 : ℚ) ^ m := one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 3)
    push_cast
    rw [pow_succ]
    linarith

/-- Every positive rational `q > 0` rescales into `[1, 3)` by an integer power of `3`. -/
lemma exists_rescale_into_one_three {q : ℚ} (hq : 0 < q) :
    ∃ k : ℤ, (1 : ℚ) ≤ q * (3 : ℚ) ^ k ∧ q * (3 : ℚ) ^ k < 3 := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / q)
  have hM3 : (1 / q : ℚ) < (3 : ℚ) ^ M := lt_of_lt_of_le hM (nat_cast_le_three_pow M)
  let r : ℚ := q * (3 : ℚ) ^ M
  have hr1 : (1 : ℚ) ≤ r := by
    dsimp [r]
    have := mul_lt_mul_of_pos_left hM3 hq
    rw [mul_one_div_cancel hq.ne'] at this
    exact this.le
  let n : ℕ := ⌊r⌋₊
  have hnr_lo : (n : ℚ) ≤ r := Nat.floor_le (by positivity)
  have hnr_hi : r < (n : ℚ) + 1 := Nat.lt_floor_add_one r
  have hn1 : 1 ≤ n := by
    by_contra hlt
    have hn0 : n = 0 := by omega
    rw [hn0] at hnr_hi
    norm_num at hnr_hi
    linarith
  let N : ℕ := Nat.log 3 n
  have hN_lo : 3 ^ N ≤ n := Nat.pow_log_le_self 3 (by omega)
  have hN_hi : n + 1 ≤ 3 ^ (N + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 3) n
  have h3N_pos : (0 : ℚ) < (3 : ℚ) ^ N := by positivity
  have hr_lo : (3 : ℚ) ^ N ≤ r := by
    calc
      (3 : ℚ) ^ N = ((3 ^ N : ℕ) : ℚ) := by push_cast; rfl
      _ ≤ (n : ℚ) := by exact_mod_cast hN_lo
      _ ≤ r := hnr_lo
  have hr_hi : r < 3 * (3 : ℚ) ^ N := by
    calc
      r < (n : ℚ) + 1 := hnr_hi
      _ = ((n + 1 : ℕ) : ℚ) := by push_cast; ring
      _ ≤ ((3 ^ (N + 1) : ℕ) : ℚ) := by exact_mod_cast hN_hi
      _ = 3 * (3 : ℚ) ^ N := by push_cast; rw [pow_succ]; ring
  refine ⟨(M : ℤ) - (N : ℤ), ?_, ?_⟩
  · have hrew : q * (3 : ℚ) ^ ((M : ℤ) - (N : ℤ)) = r / (3 : ℚ) ^ N := by
      dsimp [r]
      rw [zpow_sub₀ (by norm_num : (3 : ℚ) ≠ 0), zpow_natCast, zpow_natCast]
      ring
    rw [hrew, one_le_div h3N_pos]
    exact hr_lo
  · have hrew : q * (3 : ℚ) ^ ((M : ℤ) - (N : ℤ)) = r / (3 : ℚ) ^ N := by
      dsimp [r]
      rw [zpow_sub₀ (by norm_num : (3 : ℚ) ≠ 0), zpow_natCast, zpow_natCast]
      ring
    rw [hrew, div_lt_iff₀ h3N_pos]
    exact hr_hi

/-- Uniqueness of the integer exponent rescaling `q > 0` into `[1, 3)`. -/
lemma rescale_into_one_three_unique {q : ℚ} (hq : 0 < q) {k₁ k₂ : ℤ}
    (hk₁ : (1 : ℚ) ≤ q * (3 : ℚ) ^ k₁ ∧ q * (3 : ℚ) ^ k₁ < 3)
    (hk₂ : (1 : ℚ) ≤ q * (3 : ℚ) ^ k₂ ∧ q * (3 : ℚ) ^ k₂ < 3) :
    k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (3 : ℚ) ^ (k₁ + 1) ≤ (3 : ℚ) ^ k₂ :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 3) (by omega)
    have hmul : q * (3 : ℚ) ^ (k₁ + 1) ≤ q * (3 : ℚ) ^ k₂ :=
      mul_le_mul_of_nonneg_left hle hq.le
    rw [zpow_add_one₀ (by norm_num : (3 : ℚ) ≠ 0)] at hmul
    linarith
  · have hle : (3 : ℚ) ^ (k₂ + 1) ≤ (3 : ℚ) ^ k₁ :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 3) (by omega)
    have hmul : q * (3 : ℚ) ^ (k₂ + 1) ≤ q * (3 : ℚ) ^ k₁ :=
      mul_le_mul_of_nonneg_left hle hq.le
    rw [zpow_add_one₀ (by norm_num : (3 : ℚ) ≠ 0)] at hmul
    linarith

/-- The base-3 mantissa `m(q) ∈ [1, 3)` of a positive rational `q > 0` (`0` if `q ≤ 0`). -/
noncomputable def ternaryMantissa (q : ℚ) : ℚ :=
  if hq : 0 < q then
    q * (3 : ℚ) ^ Classical.choose (exists_rescale_into_one_three hq)
  else 0

lemma ternaryMantissa_bounds {q : ℚ} (hq : 0 < q) :
    (1 : ℚ) ≤ ternaryMantissa q ∧ ternaryMantissa q < 3 := by
  unfold ternaryMantissa
  rw [dif_pos hq]
  exact Classical.choose_spec (exists_rescale_into_one_three hq)

lemma ternaryMantissa_eq_of_bounds {q : ℚ} (hq : 0 < q) {k : ℤ}
    (hlo : (1 : ℚ) ≤ q * (3 : ℚ) ^ k) (hhi : q * (3 : ℚ) ^ k < 3) :
    ternaryMantissa q = q * (3 : ℚ) ^ k := by
  unfold ternaryMantissa
  rw [dif_pos hq]
  have hspec := Classical.choose_spec (exists_rescale_into_one_three hq)
  have heq := rescale_into_one_three_unique hq hspec ⟨hlo, hhi⟩
  rw [heq]

theorem inPhaseWindow_iff_ternaryMantissa_lt {q : ℚ} (hq : 0 < q) :
    InPhaseWindow q ↔ ternaryMantissa q < 32 / 27 := by
  constructor
  · rintro ⟨k, hlo, hhi⟩
    have hhi3 : q * (3 : ℚ) ^ k < 3 := by linarith
    rw [ternaryMantissa_eq_of_bounds hq hlo hhi3]
    exact hhi
  · intro hlt
    unfold ternaryMantissa at hlt
    rw [dif_pos hq] at hlt
    have hspec := Classical.choose_spec (exists_rescale_into_one_three hq)
    exact ⟨Classical.choose (exists_rescale_into_one_three hq), hspec.1, hlt⟩

/-- **Unconditional Eight-Step Phase Cover (`W1731` §1 & `W1736` §1 Eq. (1)).**
For **every** positive rational `q > 0`, dividing by one of `2 ^ 0, 2 ^ 1, …, 2 ^ 7` lands inside
the aligned phase window `InPhaseWindow (q / 2 ^ i)`. -/
theorem exists_phase_aligned_in_eight {q : ℚ} (hq : 0 < q) :
    ∃ i ∈ Finset.range 8, InPhaseWindow (q / (2 : ℚ) ^ i) := by
  obtain ⟨k, hk_lo, hk_hi⟩ := exists_rescale_into_one_three hq
  let w : ℚ := q * (3 : ℚ) ^ k
  have hw_lo : (1 : ℚ) ≤ w := hk_lo
  have hw_hi : w < 3 := hk_hi
  have hstep : ∀ (i j : ℕ),
      (q / (2 : ℚ) ^ i) * (3 : ℚ) ^ (k + (j : ℤ)) = w * ((3 : ℚ) ^ j / (2 : ℚ) ^ i) := by
    intro i j
    dsimp [w]
    rw [zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0), zpow_natCast]
    ring
  by_cases h1 : w < 32 / 27
  · refine ⟨0, by decide, k + (0 : ℕ), ?_, ?_⟩ <;> rw [hstep 0 0] <;> norm_num <;> linarith
  · by_cases h2 : w < 4 / 3
    · refine ⟨5, by decide, k + (3 : ℕ), ?_, ?_⟩ <;> rw [hstep 5 3] <;> norm_num <;> linarith
    · by_cases h3 : w < 128 / 81
      · refine ⟨2, by decide, k + (1 : ℕ), ?_, ?_⟩ <;> rw [hstep 2 1] <;> norm_num <;> linarith
      · by_cases h4 : w < 16 / 9
        · refine ⟨7, by decide, k + (4 : ℕ), ?_, ?_⟩ <;> rw [hstep 7 4] <;> norm_num <;> linarith
        · by_cases h5 : w < 2
          · refine ⟨4, by decide, k + (2 : ℕ), ?_, ?_⟩ <;> rw [hstep 4 2] <;> norm_num <;> linarith
          · by_cases h6 : w < 64 / 27
            · refine ⟨1, by decide, k + (0 : ℕ), ?_, ?_⟩ <;> rw [hstep 1 0] <;> norm_num <;> linarith
            · by_cases h7 : w < 8 / 3
              · refine ⟨6, by decide, k + (3 : ℕ), ?_, ?_⟩ <;> rw [hstep 6 3] <;> norm_num <;> linarith
              · refine ⟨3, by decide, k + (1 : ℕ), ?_, ?_⟩ <;> rw [hstep 3 1] <;> norm_num <;> linarith

lemma exists_phase_offset {x : ℕ} (hx : 0 < x) (t : ℕ) :
    ∃ i : ℕ, i < 8 ∧ InPhaseWindow ((x : ℚ) / (2 : ℚ) ^ (t + i)) := by
  have hq : (0 : ℚ) < (x : ℚ) / (2 : ℚ) ^ t := by positivity
  obtain ⟨i, hi_mem, hwin⟩ := exists_phase_aligned_in_eight hq
  refine ⟨i, Finset.mem_range.mp hi_mem, ?_⟩
  have hrew : ((x : ℚ) / (2 : ℚ) ^ t) / (2 : ℚ) ^ i = (x : ℚ) / (2 : ℚ) ^ (t + i) := by
    rw [div_div, ← pow_add]
  rwa [← hrew]

/-- The first aligned date `s ∈ [t, t + 7]` satisfying `InPhaseWindow (x / 2 ^ s)` for `x > 0`
(defaults to `t` if `x = 0`). -/
noncomputable def alignedDate (x t : ℕ) : ℕ :=
  if hx : 0 < x then t + Nat.find (exists_phase_offset hx t) else t

theorem le_alignedDate {x : ℕ} (hx : 0 < x) (t : ℕ) : t ≤ alignedDate x t := by
  unfold alignedDate
  rw [dif_pos hx]
  exact Nat.le_add_right t _

theorem alignedDate_le_add_seven {x : ℕ} (hx : 0 < x) (t : ℕ) : alignedDate x t ≤ t + 7 := by
  unfold alignedDate
  rw [dif_pos hx]
  have hlt : Nat.find (exists_phase_offset hx t) < 8 := (Nat.find_spec (exists_phase_offset hx t)).1
  omega

theorem alignedDate_inPhaseWindow {x : ℕ} (hx : 0 < x) (t : ℕ) :
    InPhaseWindow ((x : ℚ) / (2 : ℚ) ^ alignedDate x t) := by
  unfold alignedDate
  rw [dif_pos hx]
  exact (Nat.find_spec (exists_phase_offset hx t)).2

theorem alignedDate_min {x t s : ℕ} (hx : 0 < x) (hts : t ≤ s) (hs : s < alignedDate x t) :
    ¬ InPhaseWindow ((x : ℚ) / (2 : ℚ) ^ s) := by
  unfold alignedDate at hs
  rw [dif_pos hx] at hs
  have hlt : s - t < Nat.find (exists_phase_offset hx t) := by omega
  have hmin := Nat.find_min (exists_phase_offset hx t) hlt
  intro hwin
  have hlt8 : s - t < 8 := by
    have := (Nat.find_spec (exists_phase_offset hx t)).1
    omega
  have hs_eq : t + (s - t) = s := Nat.add_sub_of_le hts
  rw [← hs_eq] at hwin
  exact hmin ⟨hlt8, hwin⟩

/-! ## §3. Multiplicative Correction Identity & `W1736` Eq. (2) Waiting Indicator -/

/-- The multiplicative odd-step correction product `∏_{i < s, T₁^[i] x odd} (1 + 1 / (3 T₁^[i] x))`. -/
def oddProduct (x s : ℕ) : ℚ :=
  ∏ i ∈ (Finset.range s).filter (fun i => T₁^[i] x % 2 = 1),
    (1 + 1 / (3 * (T₁^[i] x : ℚ)))

lemma oddProduct_eq_prod_range (x s : ℕ) :
    oddProduct x s =
      ∏ i ∈ Finset.range s,
        if T₁^[i] x % 2 = 1 then (1 + 1 / (3 * (T₁^[i] x : ℚ))) else 1 := by
  unfold oddProduct
  rw [Finset.prod_filter]

@[simp] lemma oddProduct_zero (x : ℕ) : oddProduct x 0 = 1 := by
  simp [oddProduct]

lemma oddProduct_succ (x s : ℕ) :
    oddProduct x (s + 1) =
      oddProduct x s * if T₁^[s] x % 2 = 1 then (1 + 1 / (3 * (T₁^[s] x : ℚ))) else 1 := by
  rw [oddProduct_eq_prod_range, oddProduct_eq_prod_range, Finset.prod_range_succ]

lemma one_le_oddProduct {x : ℕ} (hx : 0 < x) (s : ℕ) : (1 : ℚ) ≤ oddProduct x s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [oddProduct_succ]
    have hy : (0 : ℚ) < (T₁^[s] x : ℚ) := by exact_mod_cast iterate_T₁_pos hx s
    have hfac : (1 : ℚ) ≤ if T₁^[s] x % 2 = 1 then (1 + 1 / (3 * (T₁^[s] x : ℚ))) else 1 := by
      split_ifs
      · have : (0 : ℚ) ≤ 1 / (3 * (T₁^[s] x : ℚ)) := by positivity
        linarith
      · exact le_rfl
    nlinarith

lemma oddProduct_mono {x : ℕ} (hx : 0 < x) {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂) :
    oddProduct x s₁ ≤ oddProduct x s₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, oddProduct_succ]
    have hp_pos : (0 : ℚ) ≤ oddProduct x (s₁ + d) :=
      le_trans (by norm_num) (one_le_oddProduct hx (s₁ + d))
    have hy : (0 : ℚ) < (T₁^[s₁ + d] x : ℚ) := by exact_mod_cast iterate_T₁_pos hx (s₁ + d)
    have hfac : (1 : ℚ) ≤
        if T₁^[s₁ + d] x % 2 = 1 then (1 + 1 / (3 * (T₁^[s₁ + d] x : ℚ))) else 1 := by
      split_ifs
      · have : (0 : ℚ) ≤ 1 / (3 * (T₁^[s₁ + d] x : ℚ)) := by positivity
        linarith
      · exact le_rfl
    have hstep : oddProduct x (s₁ + d) ≤
        oddProduct x (s₁ + d) *
          if T₁^[s₁ + d] x % 2 = 1 then (1 + 1 / (3 * (T₁^[s₁ + d] x : ℚ))) else 1 := by
      nlinarith
    exact le_trans ih hstep

/-- **Exact Multiplicative `T₁`-Trajectory Identity.**
For every `x > 0` and `s : ℕ`, `(T₁^[s] x : ℚ) = x * (3 ^ oddCount x s / 2 ^ s) * oddProduct x s`. -/
theorem iterate_T₁_eq_mul_oddProduct {x : ℕ} (hx : 0 < x) (s : ℕ) :
    (T₁^[s] x : ℚ) =
      (x : ℚ) * ((3 : ℚ) ^ Collatz.Cycles.oddCount x s / (2 : ℚ) ^ s) * oddProduct x s := by
  induction s with
  | zero => simp [Collatz.Cycles.oddCount]
  | succ s ih =>
    have hstep : T₁^[s + 1] x = T₁ (T₁^[s] x) := Function.iterate_succ_apply' T₁ s x
    rw [hstep, oddCount_succ, oddProduct_succ]
    let y := T₁^[s] x
    have hy_pos : 0 < y := iterate_T₁_pos hx s
    have hyQ_ne : (y : ℚ) ≠ 0 := by exact_mod_cast hy_pos.ne'
    change (T₁ y : ℚ) =
      (x : ℚ) * ((3 : ℚ) ^ (Collatz.Cycles.oddCount x s + y % 2) / (2 : ℚ) ^ (s + 1)) *
        (oddProduct x s * if y % 2 = 1 then 1 + 1 / (3 * (y : ℚ)) else 1)
    change (y : ℚ) =
      (x : ℚ) * ((3 : ℚ) ^ Collatz.Cycles.oddCount x s / (2 : ℚ) ^ s) * oddProduct x s at ih
    rcases Nat.mod_two_eq_zero_or_one y with hev | hodd
    · have hTy : (T₁ y : ℚ) = (y : ℚ) / 2 := by
        rw [T₁_even hev]
        have hdiv : y / 2 * 2 = y := by omega
        have hdivQ : ((y / 2 : ℕ) : ℚ) * 2 = (y : ℚ) := by exact_mod_cast hdiv
        linarith
      rw [hTy, ih, hev, if_neg (by norm_num), Nat.add_zero, pow_succ]
      ring
    · have hTy : (T₁ y : ℚ) = (y : ℚ) * (3 / 2 : ℚ) * (1 + 1 / (3 * (y : ℚ))) := by
        rw [T₁_odd hodd]
        have hdiv : (3 * y + 1) / 2 * 2 = 3 * y + 1 := by omega
        have hdivQ : (((3 * y + 1) / 2 : ℕ) : ℚ) * 2 = 3 * (y : ℚ) + 1 := by exact_mod_cast hdiv
        field_simp
        linarith
      rw [hTy, ih, hodd, if_pos rfl, pow_succ, pow_succ]
      ring

/-- Bridge from `ℚ`-zpow bounds `3 ^ m ≤ z < 2 * 3 ^ m` (`m : ℤ`) to `leadingTrit z = 1`. -/
lemma leadingTrit_eq_one_of_zpow_bounds {z : ℕ} {m : ℤ} (hz : 0 < z)
    (hlo : (3 : ℚ) ^ m ≤ (z : ℚ)) (hhi : (z : ℚ) < 2 * (3 : ℚ) ^ m) :
    leadingTrit z = 1 := by
  have hz1 : (1 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hz
  have hm_nonneg : 0 ≤ m := by
    by_contra hneg
    have hle : (3 : ℚ) ^ m ≤ (3 : ℚ) ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 3) (by omega)
    norm_num at hle
    linarith
  have hm_eq : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm_nonneg
  rw [← hm_eq, zpow_natCast] at hlo hhi
  have hloN : 3 ^ m.toNat ≤ z := by exact_mod_cast hlo
  have hhiN : z < 2 * 3 ^ m.toNat := by exact_mod_cast hhi
  exact leadingTrit_eq_one_of_bounds hloN hhiN

/-- Bridge from `ℚ`-zpow bounds `2 * 3 ^ m ≤ z < 3 * 3 ^ m` (`m : ℤ`) to `leadingTrit z = 0`. -/
lemma leadingTrit_eq_zero_of_zpow_bounds {z : ℕ} {m : ℤ} (hz : 0 < z)
    (hlo : 2 * (3 : ℚ) ^ m ≤ (z : ℚ)) (hhi : (z : ℚ) < 3 * (3 : ℚ) ^ m) :
    leadingTrit z = 0 := by
  have hz1 : (1 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hz
  have hm_nonneg : 0 ≤ m := by
    by_contra hneg
    have hle : (3 : ℚ) ^ m ≤ (3 : ℚ) ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 3) (by omega)
    norm_num at hle
    linarith
  have hm_eq : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm_nonneg
  rw [← hm_eq, zpow_natCast] at hlo hhi
  have hloN : 2 * 3 ^ m.toNat ≤ z := by exact_mod_cast hlo
  have hhiN : z < 3 ^ (m.toNat + 1) := by
    rw [pow_succ, mul_comm]
    exact_mod_cast hhi
  exact leadingTrit_eq_zero_of_bounds hloN hhiN

/-- **`N2630` Distinct-Departure Product Bound (as a clean `Prop` hypothesis).**
Along any `T₁`-segment of length `L` whose states `T₁^[i] x` (`i < L`) all exceed `1` and whose odd
states are pairwise distinct, `oddProduct x L < 1483 / 1000`. -/
def N2630ProductBound : Prop :=
  ∀ x L : ℕ,
    (∀ i < L, 1 < T₁^[i] x) →
    (∀ i j : ℕ, i < j → j < L → T₁^[i] x % 2 = 1 → T₁^[j] x % 2 = 1 → T₁^[i] x ≠ T₁^[j] x) →
    oddProduct x L < 1483 / 1000

/-- **Phase Alignment + Product Bound Forces Two Leading Ones (`W1736` §1).**
If `x / 2 ^ s` is phase-aligned and `oddProduct x s, oddProduct x (s + 3) < 1483 / 1000`, then
`leadingTrit (T₁^[s] x) = 1`, `leadingTrit (T₁^[s + 3] x) = 1`, and `orbitScore x s = 1`. -/
theorem leadingTrit_eq_one_of_phase_and_product {x s : ℕ} (hx : 0 < x)
    (hphase : InPhaseWindow ((x : ℚ) / (2 : ℚ) ^ s))
    (hPs : oddProduct x s < 1483 / 1000)
    (hPs3 : oddProduct x (s + 3) < 1483 / 1000) :
    leadingTrit (T₁^[s] x) = 1 ∧ leadingTrit (T₁^[s + 3] x) = 1 ∧ orbitScore x s = 1 := by
  obtain ⟨k, hk_lo, hk_hi⟩ := hphase
  let w : ℚ := ((x : ℚ) / (2 : ℚ) ^ s) * (3 : ℚ) ^ k
  have hw_lo : (1 : ℚ) ≤ w := hk_lo
  have hw_hi : w < 32 / 27 := hk_hi
  have hPs_lo : (1 : ℚ) ≤ oddProduct x s := one_le_oddProduct hx s
  have hPs3_lo : (1 : ℚ) ≤ oddProduct x (s + 3) := one_le_oddProduct hx (s + 3)
  -- First reading at step s
  let K₀ := Collatz.Cycles.oddCount x s
  let m₀ : ℤ := (K₀ : ℤ) - k
  have h3m₀_pos : (0 : ℚ) < (3 : ℚ) ^ m₀ := zpow_pos (by norm_num) m₀
  have hTs_eq : (T₁^[s] x : ℚ) = (w * oddProduct x s) * (3 : ℚ) ^ m₀ := by
    rw [iterate_T₁_eq_mul_oddProduct hx s]
    dsimp [w, m₀, K₀]
    rw [zpow_sub₀ (by norm_num : (3 : ℚ) ≠ 0), zpow_natCast]
    have h3k_ne : (3 : ℚ) ^ k ≠ 0 := (zpow_pos (by norm_num) k).ne'
    field_simp
  have hwP_lo : (1 : ℚ) ≤ w * oddProduct x s := by nlinarith
  have hwP_hi : w * oddProduct x s < 2 := by nlinarith
  have hg₀ : leadingTrit (T₁^[s] x) = 1 := by
    refine leadingTrit_eq_one_of_zpow_bounds (m := m₀) (iterate_T₁_pos hx s) ?_ ?_
    · rw [hTs_eq]
      nlinarith
    · rw [hTs_eq]
      nlinarith
  -- Second reading at step s + 3 (factor 3 ^ 2 / 2 ^ 3 = 9 / 8)
  let K₃ := Collatz.Cycles.oddCount x (s + 3)
  let m₃ : ℤ := (K₃ : ℤ) - (k + 2)
  have h3m₃_pos : (0 : ℚ) < (3 : ℚ) ^ m₃ := zpow_pos (by norm_num) m₃
  have hTs3_eq : (T₁^[s + 3] x : ℚ) = ((9 / 8 : ℚ) * w * oddProduct x (s + 3)) * (3 : ℚ) ^ m₃ := by
    rw [iterate_T₁_eq_mul_oddProduct hx (s + 3)]
    dsimp [w, m₃, K₃]
    rw [pow_add (2 : ℚ) s 3, zpow_sub₀ (by norm_num : (3 : ℚ) ≠ 0), zpow_natCast,
      zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0)]
    norm_num
    have h3k_ne : (3 : ℚ) ^ k ≠ 0 := (zpow_pos (by norm_num) k).ne'
    field_simp
  have hwP3_lo : (1 : ℚ) ≤ (9 / 8 : ℚ) * w * oddProduct x (s + 3) := by nlinarith
  have hwP3_hi : (9 / 8 : ℚ) * w * oddProduct x (s + 3) < 2 := by nlinarith
  have hg₃ : leadingTrit (T₁^[s + 3] x) = 1 := by
    refine leadingTrit_eq_one_of_zpow_bounds (m := m₃) (iterate_T₁_pos hx (s + 3)) ?_ ?_
    · rw [hTs3_eq]
      nlinarith
    · rw [hTs3_eq]
      nlinarith
  refine ⟨hg₀, hg₃, ?_⟩
  unfold orbitScore tritScore
  rw [hg₀, hg₃]
  norm_num

/-- Reaching `1` under `T` on positive integers is equivalent to reaching `1` under `T₁`. -/
lemma reachesOne_iff_exists_iterate_T₁_one {x : ℕ} (hx : 0 < x) :
    ReachesOne x ↔ ∃ k : ℕ, T₁^[k] x = 1 := by
  constructor
  · rintro ⟨k, hk⟩
    revert x
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro x hx hk
      rcases k with _ | m
      · exact ⟨0, hk⟩
      · rcases Nat.mod_two_eq_zero_or_one x with h2 | h2
        · have hTx : T x = x / 2 := by simp [T, h2]
          have hT₁x : T₁ x = x / 2 := by simp [T₁, h2]
          have hk' : T^[m] (x / 2) = 1 := by rwa [Function.iterate_succ_apply, hTx] at hk
          obtain ⟨i, hi⟩ := ih m (Nat.lt_succ_self m) (by omega) hk'
          exact ⟨i + 1, by rw [Function.iterate_succ_apply, hT₁x, hi]⟩
        · have hTx : T x = 3 * x + 1 := by simp [T, h2]
          have hT₁x : T₁ x = (3 * x + 1) / 2 := by simp [T₁, h2]
          rcases m with _ | m'
          · rw [Function.iterate_one, hTx] at hk; omega
          · have hTTx : T (3 * x + 1) = (3 * x + 1) / 2 := by unfold T; rw [if_pos (by omega)]
            have hk'' : T^[m'] ((3 * x + 1) / 2) = 1 := by
              rw [Function.iterate_succ_apply, hTx, Function.iterate_succ_apply, hTTx] at hk
              exact hk
            obtain ⟨i, hi⟩ := ih m' (by omega) (by omega) hk''
            exact ⟨i + 1, by rw [Function.iterate_succ_apply, hT₁x, hi]⟩
  · rintro ⟨i, hi⟩
    obtain ⟨k, _, hk⟩ := exists_iterate_T_eq_iterate_T₁ i x
    exact ⟨k, hk.trans hi⟩

/-- First hitting time `τ₁(x)` of `1` under `T₁` (`0` if `x` never reaches `1` under `T₁`). -/
noncomputable def firstHitT₁ (x : ℕ) : ℕ :=
  if h : ∃ k : ℕ, T₁^[k] x = 1 then Nat.find h else 0

lemma iterate_firstHitT₁_eq_one {x : ℕ} (hx : 0 < x) (hR : ReachesOne x) :
    T₁^[firstHitT₁ x] x = 1 := by
  have hex : ∃ k : ℕ, T₁^[k] x = 1 := (reachesOne_iff_exists_iterate_T₁_one hx).mp hR
  unfold firstHitT₁
  rw [dif_pos hex]
  exact Nat.find_spec hex

lemma iterate_ne_one_of_lt_firstHitT₁ {x : ℕ} (hx : 0 < x) (hR : ReachesOne x)
    {i : ℕ} (hi : i < firstHitT₁ x) : T₁^[i] x ≠ 1 := by
  have hex : ∃ k : ℕ, T₁^[k] x = 1 := (reachesOne_iff_exists_iterate_T₁_one hx).mp hR
  unfold firstHitT₁ at hi
  rw [dif_pos hex] at hi
  exact Nat.find_min hex hi

lemma one_lt_iterate_of_lt_firstHitT₁ {x : ℕ} (hx : 0 < x) (hR : ReachesOne x)
    {i : ℕ} (hi : i < firstHitT₁ x) : 1 < T₁^[i] x := by
  have hpos := iterate_T₁_pos hx i
  have hne := iterate_ne_one_of_lt_firstHitT₁ hx hR hi
  omega

/-- No two states strictly before `firstHitT₁ x` can coincide: a repeat before hitting `1` would
force a `T₁`-periodic point reaching `1`, hence `1` or `2`, hitting `1` by step `i + 1 ≤ j < τ₁`. -/
lemma iterate_ne_before_firstHitT₁ {x : ℕ} (hx : 0 < x) (hR : ReachesOne x)
    {i j : ℕ} (hij : i < j) (hj : j < firstHitT₁ x) : T₁^[i] x ≠ T₁^[j] x := by
  intro heq
  have hper : T₁^[j - i] (T₁^[i] x) = T₁^[i] x := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hij), heq]
  have hhit_z : T₁^[firstHitT₁ x - i] (T₁^[i] x) = 1 := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
    exact iterate_firstHitT₁_eq_one hx hR
  have hRz : ReachesOne (T₁^[i] x) :=
    (reachesOne_iff_exists_iterate_T₁_one (iterate_T₁_pos hx i)).mpr ⟨firstHitT₁ x - i, hhit_z⟩
  rcases mem_one_two_of_periodic_reachesOne (by omega : 0 < j - i) hper hRz with h1 | h2
  · exact iterate_ne_one_of_lt_firstHitT₁ hx hR (lt_trans hij hj) h1
  · have hi1 : T₁^[i + 1] x = 1 := by
      rw [Function.iterate_succ_apply', h2]
      decide
    exact iterate_ne_one_of_lt_firstHitT₁ hx hR (by omega : i + 1 < firstHitT₁ x) hi1

lemma T₁_eq_one_iff {z : ℕ} : T₁ z = 1 ↔ z = 2 := by
  unfold T₁; split_ifs <;> omega

lemma T₁_eq_two_iff {z : ℕ} : T₁ z = 2 ↔ z = 1 ∨ z = 4 := by
  unfold T₁; split_ifs <;> omega

lemma T₁_eq_four_iff {z : ℕ} : T₁ z = 4 ↔ z = 8 := by
  unfold T₁; split_ifs <;> omega

/-- **Unconditional Boundary & Post-Hit Vanishing (`W1736` §1).**
For **any** `x > 0` reaching `1` and **any** step `s` with `firstHitT₁ x ≤ s + 3` (without `hP` or
phase alignment), `orbitScore x s = 0`. -/
theorem orbitScore_eq_zero_of_firstHitT₁_le {x s : ℕ} (hx : 0 < x) (hR : ReachesOne x)
    (hle : firstHitT₁ x ≤ s + 3) : orbitScore x s = 0 := by
  have hhit := iterate_firstHitT₁_eq_one hx hR
  have horb : ∀ y : ℕ, y = 1 ∨ y = 2 ∨ y = 4 ∨ y = 8 →
      tritScore (leadingTrit y) (leadingTrit (T₁^[3] y)) = 0 := by
    intro y hy
    rcases hy with rfl | rfl | rfl | rfl <;> decide +kernel
  have hrew : orbitScore x s =
      tritScore (leadingTrit (T₁^[s] x)) (leadingTrit (T₁^[3] (T₁^[s] x))) := by
    unfold orbitScore
    rw [Nat.add_comm s 3, Function.iterate_add_apply]
  rw [hrew]
  by_cases h0 : firstHitT₁ x ≤ s
  · have hs_eq : T₁^[s] x = T₁^[s - firstHitT₁ x] 1 := by
      rw [← hhit, ← Function.iterate_add_apply, Nat.sub_add_cancel h0]
    rw [hs_eq]
    rcases (iterate_T₁_one_two (s - firstHitT₁ x)).1 with h1 | h2
    · exact horb _ (Or.inl h1)
    · exact horb _ (Or.inr (Or.inl h2))
  · by_cases h1 : firstHitT₁ x = s + 1
    · rw [h1, Function.iterate_succ_apply'] at hhit
      exact horb _ (Or.inr (Or.inl (T₁_eq_one_iff.mp hhit)))
    · by_cases h2 : firstHitT₁ x = s + 2
      · have hs_lt : s < firstHitT₁ x := by omega
        have hne1 := iterate_ne_one_of_lt_firstHitT₁ hx hR hs_lt
        rw [h2, show s + 2 = (s + 1) + 1 by omega, Function.iterate_succ_apply'] at hhit
        have hs1_eq2 : T₁^[s + 1] x = 2 := T₁_eq_one_iff.mp hhit
        rw [Function.iterate_succ_apply'] at hs1_eq2
        rcases T₁_eq_two_iff.mp hs1_eq2 with h_one | h_four
        · exact (hne1 h_one).elim
        · exact horb _ (Or.inr (Or.inr (Or.inl h_four)))
      · have h3 : firstHitT₁ x = s + 3 := by omega
        have hs1_lt : s + 1 < firstHitT₁ x := by omega
        have hne1 := iterate_ne_one_of_lt_firstHitT₁ hx hR hs1_lt
        rw [h3, show s + 3 = (s + 2) + 1 by omega, Function.iterate_succ_apply'] at hhit
        have hs2_eq2 : T₁^[s + 2] x = 2 := T₁_eq_one_iff.mp hhit
        rw [show s + 2 = (s + 1) + 1 by omega, Function.iterate_succ_apply'] at hs2_eq2
        rcases T₁_eq_two_iff.mp hs2_eq2 with h_one | h_four
        · exact (hne1 h_one).elim
        · rw [Function.iterate_succ_apply'] at h_four
          exact horb _ (Or.inr (Or.inr (Or.inr (T₁_eq_four_iff.mp h_four))))

/-- Unconditionally (without `N2630ProductBound`), `orbitScore x s ≠ -2` for every step `s` with
`firstHitT₁ x ≤ s + 3` on any positive trajectory reaching `1`. -/
theorem orbitScore_ne_neg_two_of_firstHitT₁_le {x s : ℕ} (hx : 0 < x) (hR : ReachesOne x)
    (hle : firstHitT₁ x ≤ s + 3) : orbitScore x s ≠ -2 := by
  rw [orbitScore_eq_zero_of_firstHitT₁_le hx hR hle]
  decide

/-- **`W1736` §1 Eq. (2) — Exact First-Hit Waiting Indicator Theorem.**
Assuming `N2630ProductBound`, on every positive trajectory reaching `1`, the score at the aligned
date `s = alignedDate x t` equals `1` if `s + 3 < firstHitT₁ x` and `0` otherwise. -/
theorem orbitScore_eq_waiting_indicator (hP : N2630ProductBound) {x : ℕ}
    (hx : 0 < x) (hR : ReachesOne x) (t : ℕ) :
    orbitScore x (alignedDate x t) =
      if alignedDate x t + 3 < firstHitT₁ x then 1 else 0 := by
  let s := alignedDate x t
  change orbitScore x s = if s + 3 < firstHitT₁ x then 1 else 0
  split_ifs with hwait
  · have hphase : InPhaseWindow ((x : ℚ) / (2 : ℚ) ^ s) := alignedDate_inPhaseWindow hx t
    have hPs : oddProduct x s < 1483 / 1000 :=
      hP x s
        (fun i hi => one_lt_iterate_of_lt_firstHitT₁ hx hR (by omega))
        (fun i j hij hj _ _ => iterate_ne_before_firstHitT₁ hx hR hij (by omega))
    have hPs3 : oddProduct x (s + 3) < 1483 / 1000 :=
      hP x (s + 3)
        (fun i hi => one_lt_iterate_of_lt_firstHitT₁ hx hR (by omega))
        (fun i j hij hj _ _ => iterate_ne_before_firstHitT₁ hx hR hij (by omega))
    exact (leadingTrit_eq_one_of_phase_and_product hx hphase hPs hPs3).2.2
  · exact orbitScore_eq_zero_of_firstHitT₁_le hx hR (by omega)

/-- Any `T₁`-orbit that hits `1` or repeats a state is bounded. -/
lemma bounded_orbit_T₁_of_hit_one_or_repeat {x : ℕ}
    (h : (∃ i : ℕ, T₁^[i] x = 1) ∨ (∃ i j : ℕ, i < j ∧ T₁^[i] x = T₁^[j] x)) :
    ∃ B : ℕ, ∀ k : ℕ, T₁^[k] x ≤ B := by
  rcases h with ⟨i, hi⟩ | ⟨i, j, hij, heq⟩
  · refine ⟨max ((Finset.range i).sup (fun r => T₁^[r] x)) 2, fun k => ?_⟩
    by_cases hk : k < i
    · exact le_trans (Finset.le_sup (f := fun r => T₁^[r] x) (Finset.mem_range.mpr hk))
        (le_max_left _ _)
    · have htail : T₁^[k] x = T₁^[k - i] 1 := by
        rw [← hi, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
      rw [htail]
      rcases (iterate_T₁_one_two (k - i)).1 with h1 | h2 <;>
        exact le_trans (by omega : _ ≤ 2) (le_max_right _ _)
  · let p := j - i
    have hp : 0 < p := by omega
    let z := T₁^[i] x
    have hper : T₁^[p] z = z := by
      dsimp [z, p]
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hij), heq]
    let M₁ := (Finset.range i).sup (fun r => T₁^[r] x)
    let M₂ := (Finset.range p).sup (fun r => T₁^[r] z)
    refine ⟨max M₁ M₂, fun k => ?_⟩
    by_cases hk : k < i
    · exact le_trans (Finset.le_sup (f := fun r => T₁^[r] x) (Finset.mem_range.mpr hk))
        (le_max_left _ _)
    · let m := k - i
      have htail : T₁^[k] x = T₁^[m % p] z := by
        have hk_eq : k = m + i := (Nat.sub_add_cancel (by omega : i ≤ k)).symm
        have hm_eq : m = m % p + p * (m / p) := (Nat.mod_add_div m p).symm
        rw [hk_eq, Function.iterate_add_apply]
        change T₁^[m] z = T₁^[m % p] z
        conv_lhs => rw [hm_eq]
        rw [Function.iterate_add_apply, iterate_mul_eq hper (m / p)]
      rw [htail]
      exact le_trans
        (Finset.le_sup (f := fun r => T₁^[r] z) (Finset.mem_range.mpr (Nat.mod_lt m hp)))
        (le_max_right _ _)

/-- **Certification of Boundedness from `orbitScore ≠ 1` (`W1736` §1).**
Under `N2630ProductBound`, if `orbitScore x (alignedDate x t) ≠ 1` for some `t`, then `1` or a
repeated odd departure already occurs before `alignedDate x t + 3`, certifying a bounded orbit. -/
theorem bounded_of_orbitScore_ne_one (hP : N2630ProductBound) {x t : ℕ} (hx : 0 < x)
    (hne : orbitScore x (alignedDate x t) ≠ 1) :
    ∃ B : ℕ, ∀ k : ℕ, T₁^[k] x ≤ B := by
  let s := alignedDate x t
  by_cases hhit : ∃ i < s + 3, T₁^[i] x = 1
  · obtain ⟨i, _, hi⟩ := hhit
    exact bounded_orbit_T₁_of_hit_one_or_repeat (Or.inl ⟨i, hi⟩)
  · by_cases hrep : ∃ i j : ℕ, i < j ∧ j < s + 3 ∧ T₁^[i] x = T₁^[j] x
    · obtain ⟨i, j, hij, _, heq⟩ := hrep
      exact bounded_orbit_T₁_of_hit_one_or_repeat (Or.inr ⟨i, j, hij, heq⟩)
    · exfalso
      have hgt1 : ∀ i < s + 3, 1 < T₁^[i] x := by
        intro i hi
        have hpos := iterate_T₁_pos hx i
        have hne1 : T₁^[i] x ≠ 1 := fun h1 => hhit ⟨i, hi, h1⟩
        omega
      have hdist : ∀ i j : ℕ, i < j → j < s + 3 →
          T₁^[i] x % 2 = 1 → T₁^[j] x % 2 = 1 → T₁^[i] x ≠ T₁^[j] x :=
        fun i j hij hj _ _ heq => hrep ⟨i, j, hij, hj, heq⟩
      have hPs3 : oddProduct x (s + 3) < 1483 / 1000 := hP x (s + 3) hgt1 hdist
      have hPs : oddProduct x s < 1483 / 1000 :=
        lt_of_le_of_lt (oddProduct_mono hx (by omega : s ≤ s + 3)) hPs3
      have h1 := (leadingTrit_eq_one_of_phase_and_product hx
        (alignedDate_inPhaseWindow hx t) hPs hPs3).2.2
      exact hne h1

/-- **Escaping Path Score (`W1736` §1): Every Unbounded `T₁`-Orbit Gives `orbitScore = 1`.** -/
theorem orbitScore_eq_one_of_unbounded_T₁ (hP : N2630ProductBound) {x : ℕ} (hx : 0 < x)
    (hunb : ∀ B : ℕ, ∃ k : ℕ, B < T₁^[k] x) (t : ℕ) :
    orbitScore x (alignedDate x t) = 1 := by
  by_contra hne
  obtain ⟨B, hB⟩ := bounded_of_orbitScore_ne_one hP hx hne
  obtain ⟨k, hk⟩ := hunb B
  exact absurd (hB k) (not_le_of_gt hk)

/-- **Score `-2` Excludes Convergence to `1` and Certifies a Nontrivial Cycle (`W1736` §1).**
Under `N2630ProductBound`, observing `orbitScore x (alignedDate x t) = -2` implies both
`¬ ReachesOne x` and boundedness of the `T₁`-orbit of `x`. -/
theorem not_reachesOne_and_bounded_of_orbitScore_eq_neg_two (hP : N2630ProductBound)
    {x t : ℕ} (hx : 0 < x) (hneg : orbitScore x (alignedDate x t) = -2) :
    ¬ ReachesOne x ∧ ∃ B : ℕ, ∀ k : ℕ, T₁^[k] x ≤ B := by
  refine ⟨?_, bounded_of_orbitScore_ne_one hP hx (by rw [hneg]; norm_num)⟩
  intro hR
  have hind := orbitScore_eq_waiting_indicator hP hx hR t
  rw [hneg] at hind
  split_ifs at hind

/-! ## §4. `W1731` §2 Eq. (4) — One-Bit Binary Flip Leading-Digit Dichotomy -/

/-- Helper bitwise lemma: for `r < 2 ^ n`, bit `n` of `2 ^ n + r` is `true`. -/
lemma testBit_two_pow_add_self {n r : ℕ} (hr : r < 2 ^ n) : (2 ^ n + r).testBit n = true := by
  by_contra hne
  have hfalse : (2 ^ n + r).testBit n = false := Bool.eq_false_iff.mpr hne
  have heq : 2 ^ n + r = r := by
    apply Nat.eq_of_testBit_eq
    intro k
    rcases lt_trichotomy k n with hlt | rfl | hgt
    · have hmod : (2 ^ n + r) % 2 ^ n = r := by
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hr]
      have htb := Nat.testBit_mod_two_pow (2 ^ n + r) n k
      rw [hmod, decide_eq_true hlt, Bool.true_and] at htb
      exact htb.symm
    · rw [hfalse, Nat.testBit_lt_two_pow hr]
    · have hpow_le : 2 ^ (n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hlt_lhs : 2 ^ n + r < 2 ^ k := by
        have : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
        omega
      have hlt_rhs : r < 2 ^ k := lt_trans hr (lt_of_lt_of_le (by
        have := Nat.two_pow_pos n
        rw [pow_succ]
        omega) hpow_le)
      rw [Nat.testBit_lt_two_pow hlt_lhs, Nat.testBit_lt_two_pow hlt_rhs]
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  omega

/-- **One-Bit XOR Pairing (`W1731` §1).**
For `B ≥ 5`, `A = 2 ^ (B - 2)`, and `j < A / 8`, `X = 2 * A + j` and `Y = 3 * A + j` satisfy
`X ^^^ A = Y` and `Y = X + A`. -/
theorem one_bit_flip_xor {B j : ℕ} (_hB : 5 ≤ B) (hj : j < 2 ^ (B - 2) / 8) :
    let A := 2 ^ (B - 2)
    (2 * A + j) ^^^ A = 3 * A + j ∧ 3 * A + j = (2 * A + j) + A := by
  let m := B - 2
  have hj_lt : j < 2 ^ m := by
    have hdiv : 2 ^ m / 8 ≤ 2 ^ m := Nat.div_le_self _ _
    exact lt_of_lt_of_le hj hdiv
  refine ⟨?_, by ring⟩
  change (2 * 2 ^ m + j) ^^^ 2 ^ m = 3 * 2 ^ m + j
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  rcases lt_trichotomy i m with hlt | rfl | hgt
  · have hne : decide (m = i) = false := decide_eq_false (by omega)
    rw [hne, Bool.xor_false]
    have hmodX : (2 * 2 ^ m + j) % 2 ^ m = j := by
      rw [show 2 * 2 ^ m + j = j + 2 ^ m * 2 by ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hj_lt]
    have hmodY : (3 * 2 ^ m + j) % 2 ^ m = j := by
      rw [show 3 * 2 ^ m + j = j + 2 ^ m * 3 by ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hj_lt]
    have htbX := Nat.testBit_mod_two_pow (2 * 2 ^ m + j) m i
    have htbY := Nat.testBit_mod_two_pow (3 * 2 ^ m + j) m i
    rw [hmodX, decide_eq_true hlt, Bool.true_and] at htbX
    rw [hmodY, decide_eq_true hlt, Bool.true_and] at htbY
    rw [← htbX, ← htbY]
  · simp only [decide_true]
    have hmodX : (2 * 2 ^ m + j) % 2 ^ (m + 1) = j := by
      have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
      have hj2 : j < 2 ^ (m + 1) := by
        have := Nat.two_pow_pos m
        omega
      rw [show 2 * 2 ^ m + j = 2 ^ (m + 1) + j by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hj2]
    have hmodY : (3 * 2 ^ m + j) % 2 ^ (m + 1) = 2 ^ m + j := by
      have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
      have hj2 : 2 ^ m + j < 2 ^ (m + 1) := by omega
      rw [show 3 * 2 ^ m + j = 2 ^ (m + 1) + (2 ^ m + j) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt hj2]
    have htbX := Nat.testBit_mod_two_pow (2 * 2 ^ m + j) (m + 1) m
    have htbY := Nat.testBit_mod_two_pow (3 * 2 ^ m + j) (m + 1) m
    rw [hmodX, decide_eq_true (Nat.lt_succ_self m), Bool.true_and] at htbX
    rw [hmodY, decide_eq_true (Nat.lt_succ_self m), Bool.true_and] at htbY
    rw [← htbX, Nat.testBit_lt_two_pow hj_lt, ← htbY, testBit_two_pow_add_self hj_lt]
    rfl
  · have hne : decide (m = i) = false := decide_eq_false (by omega)
    rw [hne, Bool.xor_false]
    by_cases hi1 : i = m + 1
    · subst hi1
      have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
      have hX_eq : 2 * 2 ^ m + j = 2 ^ (m + 1) + j := by omega
      have hY_eq : 3 * 2 ^ m + j = 2 ^ (m + 1) + (2 ^ m + j) := by omega
      have hj1 : j < 2 ^ (m + 1) := by omega
      have hj2 : 2 ^ m + j < 2 ^ (m + 1) := by omega
      rw [hX_eq, hY_eq, testBit_two_pow_add_self hj1, testBit_two_pow_add_self hj2]
    · have hi2 : m + 2 ≤ i := by omega
      have hpow_le : 2 ^ (m + 2) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi2
      have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
      have hX_lt : 2 * 2 ^ m + j < 2 ^ i := by omega
      have hY_lt : 3 * 2 ^ m + j < 2 ^ i := by omega
      rw [Nat.testBit_lt_two_pow hX_lt, Nat.testBit_lt_two_pow hY_lt]

/-- **Shared First `B - 2` Parities & Opposite `(B - 2)`-th Parity (`W1731` §1).**
For `A = 2 ^ (B - 2)`, `X = 2 * A + j`, and `Y = 3 * A + j`, the first `B - 2` `T₁`-parities of `X`
and `Y` agree, `oddCount X (B - 2) = oddCount Y (B - 2)`, `T₁^[B - 2] Y = T₁^[B - 2] X + 3 ^ K`,
and the `(B - 2)`-th `T₁`-parities disagree. -/
theorem one_bit_flip_parities_and_lift {B j : ℕ} :
    let A := 2 ^ (B - 2)
    let X := 2 * A + j
    let Y := 3 * A + j
    (∀ i < B - 2, T₁^[i] X % 2 = T₁^[i] Y % 2) ∧
      Collatz.Cycles.oddCount X (B - 2) = Collatz.Cycles.oddCount Y (B - 2) ∧
      T₁^[B - 2] Y = T₁^[B - 2] X + 3 ^ Collatz.Cycles.oddCount X (B - 2) ∧
      T₁^[B - 2] X % 2 ≠ T₁^[B - 2] Y % 2 := by
  let A := 2 ^ (B - 2)
  let X := 2 * A + j
  let Y := 3 * A + j
  have hYX : Y = X + 2 ^ (B - 2) * 1 := by
    dsimp [X, Y, A]
    ring
  have hmod : X ≡ Y [MOD 2 ^ (B - 2)] := by
    rw [hYX]
    unfold Nat.ModEq
    simp
  have hpar : ∀ i < B - 2, T₁^[i] X % 2 = T₁^[i] Y % 2 :=
    fun i hi => parity_eq_of_modEq hmod i hi
  have hcnt : Collatz.Cycles.oddCount X (B - 2) = Collatz.Cycles.oddCount Y (B - 2) :=
    oddCount_eq_of_modEq hmod
  have hlift : T₁^[B - 2] Y = T₁^[B - 2] X + 3 ^ Collatz.Cycles.oddCount X (B - 2) := by
    have h := iterate_add_two_pow_mul X 1 (B - 2)
    rw [← hYX, mul_one] at h
    exact h
  have h3_odd : (3 ^ Collatz.Cycles.oddCount X (B - 2)) % 2 = 1 :=
    three_pow_mod_two (Collatz.Cycles.oddCount X (B - 2))
  have hopp : T₁^[B - 2] X % 2 ≠ T₁^[B - 2] Y % 2 := by
    rw [hlift]
    omega
  exact ⟨hpar, hcnt, hlift, hopp⟩

private lemma rescale_at_t_same (A c P : ℚ) (t K : ℕ) (k : ℤ) :
    A * c * ((3 : ℚ) ^ K / (2 : ℚ) ^ t) * P =
      (((A / (2 : ℚ) ^ t) * (3 : ℚ) ^ k) * c * P) * (3 : ℚ) ^ ((K : ℤ) - k) := by
  rw [zpow_sub₀ (by norm_num : (3 : ℚ) ≠ 0), zpow_natCast]
  have h3k_ne : (3 : ℚ) ^ k ≠ 0 := (zpow_pos (by norm_num) k).ne'
  field_simp

private lemma rescale_at_t_shift (A c P : ℚ) (t K : ℕ) (k : ℤ) :
    A * c * ((3 : ℚ) ^ K / (2 : ℚ) ^ t) * P =
      ((1 / 3 : ℚ) * ((A / (2 : ℚ) ^ t) * (3 : ℚ) ^ k) * c * P) *
        (3 : ℚ) ^ ((K : ℤ) - k + 1) := by
  rw [zpow_add_one₀ (by norm_num : (3 : ℚ) ≠ 0),
    zpow_sub₀ (by norm_num : (3 : ℚ) ≠ 0), zpow_natCast]
  have h3k_ne : (3 : ℚ) ^ k ≠ 0 := (zpow_pos (by norm_num) k).ne'
  field_simp

private lemma rescale_at_pred_shift (A c P : ℚ) {t : ℕ} (ht1 : 1 ≤ t) (K : ℕ) (k : ℤ) :
    A * c * ((3 : ℚ) ^ K / (2 : ℚ) ^ (t - 1)) * P =
      ((2 / 3 : ℚ) * ((A / (2 : ℚ) ^ t) * (3 : ℚ) ^ k) * c * P) *
        (3 : ℚ) ^ ((K : ℤ) - k + 1) := by
  have ht_pow : (2 : ℚ) ^ t = 2 * (2 : ℚ) ^ (t - 1) := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
    ring
  rw [ht_pow, zpow_add_one₀ (by norm_num : (3 : ℚ) ≠ 0),
    zpow_sub₀ (by norm_num : (3 : ℚ) ≠ 0), zpow_natCast]
  have h3k_ne : (3 : ℚ) ^ k ≠ 0 := (zpow_pos (by norm_num) k).ne'
  field_simp

private lemma arm_X_bounds {w u P P1 : ℚ}
    (hw_lo : 1 ≤ w) (hw_hi : w < 32 / 27)
    (hu_lo : 0 ≤ u) (hu_hi : u < 1 / 8)
    (hP_lo : 1 ≤ P) (hP_hi : P < 32 / 27)
    (hP1_lo : 1 ≤ P1) (hP1_hi : P1 < 32 / 27) :
    (2 ≤ w * (2 + u) * P ∧ w * (2 + u) * P < 3) ∧
    (1 ≤ (2 / 3) * w * (2 + u) * P1 ∧ (2 / 3) * w * (2 + u) * P1 < 2) := by
  have hwu_lo : (2 : ℚ) ≤ w * (2 + u) := by
    calc (2 : ℚ) = 1 * 2 := by norm_num
      _ ≤ w * (2 + u) := mul_le_mul hw_lo (by linarith) (by norm_num) (by linarith)
  have hwu_hi : w * (2 + u) < 68 / 27 := by
    calc w * (2 + u) < (32 / 27) * (2 + u) := mul_lt_mul_of_pos_right hw_hi (by linarith)
      _ < (32 / 27) * (17 / 8) := mul_lt_mul_of_pos_left (by linarith) (by norm_num)
      _ = 68 / 27 := by norm_num
  have h1_lo : (2 : ℚ) ≤ w * (2 + u) * P := by
    calc (2 : ℚ) = 2 * 1 := by norm_num
      _ ≤ w * (2 + u) * P := mul_le_mul hwu_lo hP_lo (by norm_num) (by linarith)
  have h1_hi : w * (2 + u) * P < 3 := by
    calc w * (2 + u) * P < (68 / 27) * P := mul_lt_mul_of_pos_right hwu_hi (by linarith)
      _ < (68 / 27) * (32 / 27) := mul_lt_mul_of_pos_left hP_hi (by norm_num)
      _ < 3 := by norm_num
  have h2_lo : (1 : ℚ) ≤ (2 / 3) * w * (2 + u) * P1 := by
    have h23 : (4 / 3 : ℚ) ≤ (2 / 3) * (w * (2 + u)) :=
      by linarith
    calc (1 : ℚ) ≤ (4 / 3) * 1 := by norm_num
      _ ≤ ((2 / 3) * (w * (2 + u))) * P1 := mul_le_mul h23 hP1_lo (by norm_num) (by linarith)
      _ = (2 / 3) * w * (2 + u) * P1 := by ring
  have h2_hi : (2 / 3) * w * (2 + u) * P1 < 2 := by
    have h23 : (2 / 3) * (w * (2 + u)) < 136 / 81 := by linarith
    calc (2 / 3) * w * (2 + u) * P1 = ((2 / 3) * (w * (2 + u))) * P1 := by ring
      _ < (136 / 81) * P1 := mul_lt_mul_of_pos_right h23 (by linarith)
      _ < (136 / 81) * (32 / 27) := mul_lt_mul_of_pos_left hP1_hi (by norm_num)
      _ < 2 := by norm_num
  exact ⟨⟨h1_lo, h1_hi⟩, ⟨h2_lo, h2_hi⟩⟩

private lemma arm_Y_bounds {w u P P1 : ℚ}
    (hw_lo : 1 ≤ w) (hw_hi : w < 32 / 27)
    (hu_lo : 0 ≤ u) (hu_hi : u < 1 / 8)
    (hP_lo : 1 ≤ P) (hP_hi : P < 32 / 27)
    (hP1_lo : 1 ≤ P1) (hP1_hi : P1 < 32 / 27) :
    (1 ≤ (1 / 3) * w * (3 + u) * P ∧ (1 / 3) * w * (3 + u) * P < 2) ∧
    (2 ≤ (2 / 3) * w * (3 + u) * P1 ∧ (2 / 3) * w * (3 + u) * P1 < 3) := by
  have hwu_lo : (3 : ℚ) ≤ w * (3 + u) := by
    calc (3 : ℚ) = 1 * 3 := by norm_num
      _ ≤ w * (3 + u) := mul_le_mul hw_lo (by linarith) (by norm_num) (by linarith)
  have hwu_hi : w * (3 + u) < 100 / 27 := by
    calc w * (3 + u) < (32 / 27) * (3 + u) := mul_lt_mul_of_pos_right hw_hi (by linarith)
      _ < (32 / 27) * (25 / 8) := mul_lt_mul_of_pos_left (by linarith) (by norm_num)
      _ = 100 / 27 := by norm_num
  have h1_lo : (1 : ℚ) ≤ (1 / 3) * w * (3 + u) * P := by
    have h13 : (1 : ℚ) ≤ (1 / 3) * (w * (3 + u)) := by linarith
    calc (1 : ℚ) = 1 * 1 := by norm_num
      _ ≤ ((1 / 3) * (w * (3 + u))) * P := mul_le_mul h13 hP_lo (by norm_num) (by linarith)
      _ = (1 / 3) * w * (3 + u) * P := by ring
  have h1_hi : (1 / 3) * w * (3 + u) * P < 2 := by
    have h13 : (1 / 3) * (w * (3 + u)) < 100 / 81 := by linarith
    calc (1 / 3) * w * (3 + u) * P = ((1 / 3) * (w * (3 + u))) * P := by ring
      _ < (100 / 81) * P := mul_lt_mul_of_pos_right h13 (by linarith)
      _ < (100 / 81) * (32 / 27) := mul_lt_mul_of_pos_left hP_hi (by norm_num)
      _ < 2 := by norm_num
  have h2_lo : (2 : ℚ) ≤ (2 / 3) * w * (3 + u) * P1 := by
    have h23 : (2 : ℚ) ≤ (2 / 3) * (w * (3 + u)) := by linarith
    calc (2 : ℚ) = 2 * 1 := by norm_num
      _ ≤ ((2 / 3) * (w * (3 + u))) * P1 := mul_le_mul h23 hP1_lo (by norm_num) (by linarith)
      _ = (2 / 3) * w * (3 + u) * P1 := by ring
  have h2_hi : (2 / 3) * w * (3 + u) * P1 < 3 := by
    have h23 : (2 / 3) * (w * (3 + u)) < 200 / 81 := by linarith
    calc (2 / 3) * w * (3 + u) * P1 = ((2 / 3) * (w * (3 + u))) * P1 := by ring
      _ < (200 / 81) * P1 := mul_lt_mul_of_pos_right h23 (by linarith)
      _ < (200 / 81) * (32 / 27) := mul_lt_mul_of_pos_left hP1_hi (by norm_num)
      _ < 3 := by norm_num
  exact ⟨⟨h1_lo, h1_hi⟩, ⟨h2_lo, h2_hi⟩⟩

/-- **`W1731` §2 Eq. (4), Arm `X = 2 * A + j` (`(1, 0)` Output Pair).**
At any aligned date `t ≥ 1` with `InPhaseWindow (A / 2 ^ t)`, `oddProduct X t < 32 / 27` forces
`(leadingTrit (T₁^[t - 1] X), leadingTrit (T₁^[t] X)) = (1, 0)`. -/
theorem one_bit_flip_digits_X {B j t : ℕ} (_hB : 5 ≤ B) (hj : j < 2 ^ (B - 2) / 8)
    (ht1 : 1 ≤ t) (hphase : InPhaseWindow ((2 ^ (B - 2) : ℚ) / (2 : ℚ) ^ t))
    (hPX : oddProduct (2 * 2 ^ (B - 2) + j) t < 32 / 27) :
    (leadingTrit (T₁^[t - 1] (2 * 2 ^ (B - 2) + j)),
     leadingTrit (T₁^[t] (2 * 2 ^ (B - 2) + j))) = (1, 0) := by
  have hA_pos : 0 < 2 ^ (B - 2) := Nat.two_pow_pos (B - 2)
  have hX_pos : 0 < 2 * 2 ^ (B - 2) + j := by omega
  have h8j_lt : 8 * j < 2 ^ (B - 2) := by
    have hdiv := Nat.mul_div_le (2 ^ (B - 2)) 8
    omega
  have hAQ : ((2 ^ (B - 2) : ℕ) : ℚ) = (2 : ℚ) ^ (B - 2) := by push_cast; rfl
  have hAQ_pos : (0 : ℚ) < (2 : ℚ) ^ (B - 2) := by positivity
  let u : ℚ := (j : ℚ) / (2 : ℚ) ^ (B - 2)
  have hu_lo : (0 : ℚ) ≤ u := by positivity
  have hu_hi : u < 1 / 8 := by
    dsimp [u]
    rw [div_lt_div_iff₀ hAQ_pos (by norm_num)]
    have hcast : 8 * (j : ℚ) < ((2 ^ (B - 2) : ℕ) : ℚ) := by exact_mod_cast h8j_lt
    rw [hAQ] at hcast
    linarith
  have hXQ : ((2 * 2 ^ (B - 2) + j : ℕ) : ℚ) = (2 : ℚ) ^ (B - 2) * (2 + u) := by
    dsimp [u]
    push_cast
    field_simp
  obtain ⟨k, hk_lo, hk_hi⟩ := hphase
  have hPX_lo : (1 : ℚ) ≤ oddProduct (2 * 2 ^ (B - 2) + j) t := one_le_oddProduct hX_pos t
  have hPX1_lo : (1 : ℚ) ≤ oddProduct (2 * 2 ^ (B - 2) + j) (t - 1) :=
    one_le_oddProduct hX_pos (t - 1)
  have hPX1_hi : oddProduct (2 * 2 ^ (B - 2) + j) (t - 1) < 32 / 27 :=
    lt_of_le_of_lt (oddProduct_mono hX_pos (by omega : t - 1 ≤ t)) hPX
  obtain ⟨⟨hα_lo, hα_hi⟩, ⟨hβ_lo, hβ_hi⟩⟩ :=
    arm_X_bounds hk_lo hk_hi hu_lo hu_hi hPX_lo hPX hPX1_lo hPX1_hi
  have hgt_X : leadingTrit (T₁^[t] (2 * 2 ^ (B - 2) + j)) = 0 := by
    let mt : ℤ := (Collatz.Cycles.oddCount (2 * 2 ^ (B - 2) + j) t : ℤ) - k
    have h3mt_pos : (0 : ℚ) < (3 : ℚ) ^ mt := zpow_pos (by norm_num) mt
    have hXt_eq :
        (T₁^[t] (2 * 2 ^ (B - 2) + j) : ℚ) =
          ((((2 : ℚ) ^ (B - 2) / (2 : ℚ) ^ t) * (3 : ℚ) ^ k) * (2 + u) *
            oddProduct (2 * 2 ^ (B - 2) + j) t) * (3 : ℚ) ^ mt := by
      rw [iterate_T₁_eq_mul_oddProduct hX_pos t, hXQ]
      exact rescale_at_t_same _ _ _ _ _ _
    refine leadingTrit_eq_zero_of_zpow_bounds (m := mt) (iterate_T₁_pos hX_pos t) ?_ ?_
    · rw [hXt_eq]
      exact mul_le_mul_of_nonneg_right hα_lo h3mt_pos.le
    · rw [hXt_eq]
      exact mul_lt_mul_of_pos_right hα_hi h3mt_pos
  have hgt1_X : leadingTrit (T₁^[t - 1] (2 * 2 ^ (B - 2) + j)) = 1 := by
    let mt1 : ℤ := (Collatz.Cycles.oddCount (2 * 2 ^ (B - 2) + j) (t - 1) : ℤ) - k + 1
    have h3mt1_pos : (0 : ℚ) < (3 : ℚ) ^ mt1 := zpow_pos (by norm_num) mt1
    have hXt1_eq :
        (T₁^[t - 1] (2 * 2 ^ (B - 2) + j) : ℚ) =
          ((2 / 3 : ℚ) * (((2 : ℚ) ^ (B - 2) / (2 : ℚ) ^ t) * (3 : ℚ) ^ k) * (2 + u) *
            oddProduct (2 * 2 ^ (B - 2) + j) (t - 1)) * (3 : ℚ) ^ mt1 := by
      rw [iterate_T₁_eq_mul_oddProduct hX_pos (t - 1), hXQ]
      exact rescale_at_pred_shift _ _ _ ht1 _ _
    refine leadingTrit_eq_one_of_zpow_bounds (m := mt1) (iterate_T₁_pos hX_pos (t - 1)) ?_ ?_
    · rw [hXt1_eq]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hβ_lo h3mt1_pos.le
    · rw [hXt1_eq]
      exact mul_lt_mul_of_pos_right hβ_hi h3mt1_pos
  exact Prod.ext hgt1_X hgt_X

/-- **`W1731` §2 Eq. (4), Arm `Y = 3 * A + j` (`(0, 1)` Output Pair).**
At any aligned date `t ≥ 1` with `InPhaseWindow (A / 2 ^ t)`, `oddProduct Y t < 32 / 27` forces
`(leadingTrit (T₁^[t - 1] Y), leadingTrit (T₁^[t] Y)) = (0, 1)`. -/
theorem one_bit_flip_digits_Y {B j t : ℕ} (_hB : 5 ≤ B) (hj : j < 2 ^ (B - 2) / 8)
    (ht1 : 1 ≤ t) (hphase : InPhaseWindow ((2 ^ (B - 2) : ℚ) / (2 : ℚ) ^ t))
    (hPY : oddProduct (3 * 2 ^ (B - 2) + j) t < 32 / 27) :
    (leadingTrit (T₁^[t - 1] (3 * 2 ^ (B - 2) + j)),
     leadingTrit (T₁^[t] (3 * 2 ^ (B - 2) + j))) = (0, 1) := by
  have hA_pos : 0 < 2 ^ (B - 2) := Nat.two_pow_pos (B - 2)
  have hY_pos : 0 < 3 * 2 ^ (B - 2) + j := by omega
  have h8j_lt : 8 * j < 2 ^ (B - 2) := by
    have hdiv := Nat.mul_div_le (2 ^ (B - 2)) 8
    omega
  have hAQ : ((2 ^ (B - 2) : ℕ) : ℚ) = (2 : ℚ) ^ (B - 2) := by push_cast; rfl
  have hAQ_pos : (0 : ℚ) < (2 : ℚ) ^ (B - 2) := by positivity
  let u : ℚ := (j : ℚ) / (2 : ℚ) ^ (B - 2)
  have hu_lo : (0 : ℚ) ≤ u := by positivity
  have hu_hi : u < 1 / 8 := by
    dsimp [u]
    rw [div_lt_div_iff₀ hAQ_pos (by norm_num)]
    have hcast : 8 * (j : ℚ) < ((2 ^ (B - 2) : ℕ) : ℚ) := by exact_mod_cast h8j_lt
    rw [hAQ] at hcast
    linarith
  have hYQ : ((3 * 2 ^ (B - 2) + j : ℕ) : ℚ) = (2 : ℚ) ^ (B - 2) * (3 + u) := by
    dsimp [u]
    push_cast
    field_simp
  obtain ⟨k, hk_lo, hk_hi⟩ := hphase
  have hPY_lo : (1 : ℚ) ≤ oddProduct (3 * 2 ^ (B - 2) + j) t := one_le_oddProduct hY_pos t
  have hPY1_lo : (1 : ℚ) ≤ oddProduct (3 * 2 ^ (B - 2) + j) (t - 1) :=
    one_le_oddProduct hY_pos (t - 1)
  have hPY1_hi : oddProduct (3 * 2 ^ (B - 2) + j) (t - 1) < 32 / 27 :=
    lt_of_le_of_lt (oddProduct_mono hY_pos (by omega : t - 1 ≤ t)) hPY
  obtain ⟨⟨hγ_lo, hγ_hi⟩, ⟨hδ_lo, hδ_hi⟩⟩ :=
    arm_Y_bounds hk_lo hk_hi hu_lo hu_hi hPY_lo hPY hPY1_lo hPY1_hi
  have hgt_Y : leadingTrit (T₁^[t] (3 * 2 ^ (B - 2) + j)) = 1 := by
    let mt : ℤ := (Collatz.Cycles.oddCount (3 * 2 ^ (B - 2) + j) t : ℤ) - k + 1
    have h3mt_pos : (0 : ℚ) < (3 : ℚ) ^ mt := zpow_pos (by norm_num) mt
    have hYt_eq :
        (T₁^[t] (3 * 2 ^ (B - 2) + j) : ℚ) =
          ((1 / 3 : ℚ) * (((2 : ℚ) ^ (B - 2) / (2 : ℚ) ^ t) * (3 : ℚ) ^ k) * (3 + u) *
            oddProduct (3 * 2 ^ (B - 2) + j) t) * (3 : ℚ) ^ mt := by
      rw [iterate_T₁_eq_mul_oddProduct hY_pos t, hYQ]
      exact rescale_at_t_shift _ _ _ _ _ _
    refine leadingTrit_eq_one_of_zpow_bounds (m := mt) (iterate_T₁_pos hY_pos t) ?_ ?_
    · rw [hYt_eq]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hγ_lo h3mt_pos.le
    · rw [hYt_eq]
      exact mul_lt_mul_of_pos_right hγ_hi h3mt_pos
  have hgt1_Y : leadingTrit (T₁^[t - 1] (3 * 2 ^ (B - 2) + j)) = 0 := by
    let mt1 : ℤ := (Collatz.Cycles.oddCount (3 * 2 ^ (B - 2) + j) (t - 1) : ℤ) - k + 1
    have h3mt1_pos : (0 : ℚ) < (3 : ℚ) ^ mt1 := zpow_pos (by norm_num) mt1
    have hYt1_eq :
        (T₁^[t - 1] (3 * 2 ^ (B - 2) + j) : ℚ) =
          ((2 / 3 : ℚ) * (((2 : ℚ) ^ (B - 2) / (2 : ℚ) ^ t) * (3 : ℚ) ^ k) * (3 + u) *
            oddProduct (3 * 2 ^ (B - 2) + j) (t - 1)) * (3 : ℚ) ^ mt1 := by
      rw [iterate_T₁_eq_mul_oddProduct hY_pos (t - 1), hYQ]
      exact rescale_at_pred_shift _ _ _ ht1 _ _
    refine leadingTrit_eq_zero_of_zpow_bounds (m := mt1) (iterate_T₁_pos hY_pos (t - 1)) ?_ ?_
    · rw [hYt1_eq]
      exact mul_le_mul_of_nonneg_right hδ_lo h3mt1_pos.le
    · rw [hYt1_eq]
      exact mul_lt_mul_of_pos_right hδ_hi h3mt1_pos
  exact Prod.ext hgt1_Y hgt_Y

/-- **`W1731` §2 Eq. (4) — Combined One-Bit Binary Flip Leading-Digit Dichotomy at `alignedDate A (5 * B)`.**
For `B ≥ 5`, `A = 2 ^ (B - 2)`, `X = 2 * A + j`, `Y = 3 * A + j` (`j < A / 8`), and
`t = alignedDate A (5 * B)`, a product below `32 / 27` forces `(g(T₁^[t - 1] X), g(T₁^[t] X)) = (1, 0)`
and `(g(T₁^[t - 1] Y), g(T₁^[t] Y)) = (0, 1)`. -/
theorem one_bit_flip_dichotomy_at_alignedDate {B j : ℕ} (hB : 5 ≤ B)
    (hj : j < 2 ^ (B - 2) / 8) :
    let A := 2 ^ (B - 2)
    let X := 2 * A + j
    let Y := 3 * A + j
    let t := alignedDate A (5 * B)
    (oddProduct X t < 32 / 27 →
      (leadingTrit (T₁^[t - 1] X), leadingTrit (T₁^[t] X)) = (1, 0)) ∧
    (oddProduct Y t < 32 / 27 →
      (leadingTrit (T₁^[t - 1] Y), leadingTrit (T₁^[t] Y)) = (0, 1)) := by
  let A := 2 ^ (B - 2)
  have hA_pos : 0 < A := Nat.two_pow_pos (B - 2)
  have ht1 : 1 ≤ alignedDate A (5 * B) :=
    le_trans (by omega : 1 ≤ 5 * B) (le_alignedDate hA_pos (5 * B))
  have hphase : InPhaseWindow ((2 ^ (B - 2) : ℚ) / (2 : ℚ) ^ alignedDate A (5 * B)) := by
    have h := alignedDate_inPhaseWindow hA_pos (5 * B)
    dsimp [A] at h
    push_cast at h
    exact h
  exact ⟨fun hPX => one_bit_flip_digits_X hB hj ht1 hphase hPX,
         fun hPY => one_bit_flip_digits_Y hB hj ht1 hphase hPY⟩

end Collatz.TernaryDigits

#print axioms Collatz.TernaryDigits.no_adjacent_zeros
#print axioms Collatz.TernaryDigits.no_three_consecutive_ones
#print axioms Collatz.TernaryDigits.orbitScore_eq_coboundary
#print axioms Collatz.TernaryDigits.sum_orbitScore_period_eq_zero
#print axioms Collatz.TernaryDigits.inPhaseWindow_iff_ternaryMantissa_lt
#print axioms Collatz.TernaryDigits.exists_phase_aligned_in_eight
#print axioms Collatz.TernaryDigits.le_alignedDate
#print axioms Collatz.TernaryDigits.alignedDate_le_add_seven
#print axioms Collatz.TernaryDigits.alignedDate_inPhaseWindow
#print axioms Collatz.TernaryDigits.alignedDate_min
#print axioms Collatz.TernaryDigits.iterate_T₁_eq_mul_oddProduct
#print axioms Collatz.TernaryDigits.leadingTrit_eq_one_of_phase_and_product
#print axioms Collatz.TernaryDigits.orbitScore_eq_zero_of_firstHitT₁_le
#print axioms Collatz.TernaryDigits.orbitScore_ne_neg_two_of_firstHitT₁_le
#print axioms Collatz.TernaryDigits.orbitScore_eq_waiting_indicator
#print axioms Collatz.TernaryDigits.bounded_of_orbitScore_ne_one
#print axioms Collatz.TernaryDigits.orbitScore_eq_one_of_unbounded_T₁
#print axioms Collatz.TernaryDigits.not_reachesOne_and_bounded_of_orbitScore_eq_neg_two
#print axioms Collatz.TernaryDigits.one_bit_flip_xor
#print axioms Collatz.TernaryDigits.one_bit_flip_parities_and_lift
#print axioms Collatz.TernaryDigits.one_bit_flip_digits_X
#print axioms Collatz.TernaryDigits.one_bit_flip_digits_Y
#print axioms Collatz.TernaryDigits.one_bit_flip_dichotomy_at_alignedDate
