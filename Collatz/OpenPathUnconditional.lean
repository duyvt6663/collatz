import Collatz.OpenPath
import Collatz.CyclesWhole

/-!
# Unconditional open-path descent and least-counterexample prefix bounds

`Collatz/OpenPath.lean` proves open-path descent before `217,976,794,617` shortcut steps
conditionally on the external computer-search hypothesis `W85Cover`. Meanwhile,
`Collatz/CyclesWhole.lean` certifies packed whole-window mean bounds (`coverA0` at
`2159 * 2 ^ 60` and `coverB0` at `25529 * 2 ^ 60`) directly inside Lean's kernel, without
requiring periodicity (`T₁^[L] x = x`) in the underlying grid-path and slot-sum machinery.

This module eliminates **both** `W85Cover` and `N13WindowBound` on open paths, establishing
three unconditional tiers of open-path descent, least-counterexample multiplier and trajectory
floors, and sharp odd-step prefix lower bounds from `VerifiedBelow` alone:

1. **Tier 1 (`VerifiedBelow (2 ^ 71)` → `114,208,327,604` shortcut steps, zero search hypotheses)**:
   Bracket A (`103768467013 / 65470613321 < log₂ 3 < 114208327604 / 72057431991`) already forces
   every nondecreasing prefix with a multiplier drop `3 ^ oddCount x n < 2 ^ n` to have length
   `n ≥ 114,208,327,604`. Hence at any least counterexample (`0 < x`, `¬ ReachesOne x`,
   `VerifiedBelow x`), `stoppingTime x = ⊤`, and for all `1 ≤ n < 114,208,327,604`:
   `2 ^ n < 3 ^ oddCount x n` and `x < T₁^[n] x` (with `72,057,431,991 ≤ oddCount x 114208327603`).

2. **Tier 2 (`VerifiedBelow (2159 * 2 ^ 60)` → `217,976,794,617` shortcut steps, zero `W85Cover`)**:
   After the first odd shortcut step `j₀`, `y = T₁^[j₀ + 1] x` satisfies `∀ j, T₁^[j] y % 3 ≠ 0`
   (`not_dvd_three_after_odd`), and `¬ ReachesOne` guarantees a future odd step after step `n`
   (`exists_future_odd_of_not_reachesOne`) restoring a complete block of `Q = 72,057,431,991`
   odd inputs. Because `WindowPath` subtracts `(i : ℝ) * (G.delta / G.den)` in `err i`, the
   level bound `(G.den : ℝ) < 3 * B * (G.d + G.delta)` alone keeps every grid error inside
   `(-G.delta, G.d)` (`makePath_of_level`) without needing periodicity or an upper bound on
   `corr y L'`. Applying `coverA0` rules out `(n, oddCount x n) = (114208327604, 72057431991)`.

3. **Tier 3 (`VerifiedBelow (25529 * 2 ^ 60)` → `1,411,629,234,715` shortcut steps = `1.41` trillion
   steps, zero `W85Cover` and zero `N13WindowBound`)**:
   Transferring `coverB0` across `t ∈ {1, …, 6}` blocks via `Window.Packed.blocks` rules out
   all multiples of `(217976794617, 137528045312)` below Bracket C's far threshold
   `1193652440098 + 217976794617 = 1,411,629,234,715`.
-/

namespace Collatz.OpenPathUnconditional

open Finset Real
open Collatz.Cycles
open Collatz.Cycles.Window
open Collatz.Cycles.Window.Packed
open Collatz.Cycles.Window.Packed.Whole

/-! ## 1. Open-path invariants, `mod 3` absorption, and future odd steps -/

private lemma T_pos {x : ℕ} (hx : 0 < x) : 0 < T x := by
  unfold T; split_ifs <;> omega

private lemma iterate_T_pos {x : ℕ} (hx : 0 < x) (k : ℕ) : 0 < T^[k] x := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact T_pos ih

private lemma avoids_T {x : ℕ} (hx : ¬ ReachesOne x) (k : ℕ) : ¬ ReachesOne (T^[k] x) := by
  rintro ⟨m, hm⟩
  exact hx ⟨m + k, by rw [Function.iterate_add_apply, hm]⟩

/-- At any least positive counterexample (`0 < x`, `¬ ReachesOne x`, `VerifiedBelow x`),
no positive iterate of the full Collatz map `T` ever drops below `x`, so `stoppingTime x = ⊤`. -/
theorem stoppingTime_eq_top_of_least {x : ℕ} (hx0 : 0 < x) (hx : ¬ ReachesOne x)
    (hmin : VerifiedBelow x) : stoppingTime x = ⊤ := by
  unfold stoppingTime
  refine dif_neg ?_
  rintro ⟨k, _, hlt⟩
  exact avoids_T hx k (hmin (T^[k] x) (iterate_T_pos hx0 k) hlt)

/-- Under `VerifiedBelow B`, every shortcut iterate of a positive nonconvergent start is at least `B`. -/
lemma orbit_ge_of_verified {B x : ℕ} (hV : VerifiedBelow B) (hx0 : 0 < x)
    (hx : ¬ ReachesOne x) (i : ℕ) : B ≤ T₁^[i] x := by
  by_contra! hlt
  exact W85.avoids hx i (hV _ (iterate_T₁_pos hx0 i) hlt)

/-- Whenever `2 ^ n < 3 ^ oddCount x n` on a positive start `x`, the exact log-iterate identity
and nonnegativity of `corr x n` force strict trajectory growth `x < T₁^[n] x`. -/
theorem lt_iterate_of_two_pow_lt_three_pow {x n : ℕ} (hx0 : 0 < x)
    (h : 2 ^ n < 3 ^ oddCount x n) : x < T₁^[n] x := by
  have hp : (2 : ℝ) ^ n < (3 : ℝ) ^ oddCount x n := by exact_mod_cast h
  have hl := Real.log_lt_log (by positivity) hp
  rw [Real.log_pow, Real.log_pow] at hl
  have hcorr0 : 0 ≤ corr x n := by simpa [corr] using Grid.corr_mono hx0 (Nat.zero_le n)
  have hlog := log_iterate_T₁ hx0 n
  have hx_real : (0 : ℝ) < x := by exact_mod_cast hx0
  have hT_real : (0 : ℝ) < ((T₁^[n] x : ℕ) : ℝ) := by exact_mod_cast iterate_T₁_pos hx0 n
  have hlt_real : (x : ℝ) < ((T₁^[n] x : ℕ) : ℝ) :=
    (Real.log_lt_log_iff hx_real hT_real).mp (by linarith)
  exact_mod_cast hlt_real

/-- Real log-density form of `2 ^ n < 3 ^ k`. -/
lemma log_density_gt_of_two_pow_lt_three_pow {n k : ℕ} (h : 2 ^ n < 3 ^ k) :
    (n : ℝ) * Real.log 2 < (k : ℝ) * Real.log 3 := by
  have hp : (2 : ℝ) ^ n < (3 : ℝ) ^ k := by exact_mod_cast h
  have hl := Real.log_lt_log (by positivity) hp
  simpa only [Real.log_pow] using hl

private lemma two_pow_ne_three_pow {n k : ℕ} (hn1 : 1 ≤ n) : 2 ^ n ≠ 3 ^ k := by
  have h2 : (2 ^ n) % 2 = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn1
    rw [pow_add]
    omega
  have h3 : (3 ^ k) % 2 = 1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]
  intro heq
  omega

private lemma least_prefix_of_descent {x n : ℕ} (hx0 : 0 < x) (hx : ¬ ReachesOne x)
    (hmin : VerifiedBelow x) (hn1 : 1 ≤ n)
    (hdesc : 3 ^ oddCount x n < 2 ^ n → T₁^[n] x < x) :
    2 ^ n < 3 ^ oddCount x n ∧ x < T₁^[n] x := by
  rcases lt_trichotomy (2 ^ n) (3 ^ oddCount x n) with hlt | heq | hgt
  · exact ⟨hlt, lt_iterate_of_two_pow_lt_three_pow hx0 hlt⟩
  · exact (two_pow_ne_three_pow hn1 heq).elim
  · exact absurd (hmin _ (iterate_T₁_pos hx0 n) (hdesc hgt)) (W85.avoids hx n)

private lemma corr_eq_zero_of_oddCount_eq_zero (x m : ℕ) (h : oddCount x m = 0) :
    corr x m = 0 := by
  induction m with
  | zero => simp [corr]
  | succ m ih =>
    rw [oddCount_succ] at h
    rw [corr_succ, ih (by omega), if_neg (by omega), add_zero]

private lemma oddCount_add (x k l : ℕ) :
    oddCount x (k + l) = oddCount x k + oddCount (T₁^[k] x) l := by
  unfold oddCount
  rw [sum_range_add]
  simp only [add_comm k, Function.iterate_add_apply]

private lemma corr_add (x k l : ℕ) :
    corr x (k + l) = corr x k + corr (T₁^[k] x) l := by
  unfold corr
  rw [sum_range_add]
  simp only [add_comm k, Function.iterate_add_apply]

/-- Open-path analogue of `Collatz.Cycles.cycle_window`: on any nondecreasing prefix
`x ≤ T₁^[n] x` of a positive nonconvergent orbit under `VerifiedBelow X₀`, a multiplier drop
`3 ^ oddCount x n < 2 ^ n` places `(n, oddCount x n)` inside the Farey log window at level `X₀`. -/
lemma open_window {X₀ x n : ℕ} (hX₀ : 0 < X₀) (hV : VerifiedBelow X₀)
    (hx0 : 0 < x) (hx : ¬ ReachesOne x)
    (ha : 3 ^ oddCount x n < 2 ^ n) (he : x ≤ T₁^[n] x) :
    0 < oddCount x n ∧
      0 < (n : ℝ) * Real.log 2 - (oddCount x n : ℝ) * Real.log 3 ∧
      3 * (X₀ : ℝ) * ((n : ℝ) * Real.log 2 - (oddCount x n : ℝ) * Real.log 3) <
        oddCount x n := by
  have hp : (3 : ℝ) ^ oddCount x n < (2 : ℝ) ^ n := by exact_mod_cast ha
  have hl := Real.log_lt_log (by positivity) hp
  rw [Real.log_pow, Real.log_pow] at hl
  have hpos : 0 < (n : ℝ) * Real.log 2 - (oddCount x n : ℝ) * Real.log 3 := sub_pos.mpr hl
  have hm := Real.log_le_log (by exact_mod_cast hx0 : (0 : ℝ) < x)
    (show (x : ℝ) ≤ T₁^[n] x by exact_mod_cast he)
  rw [log_iterate_T₁ hx0 n] at hm
  have hgap_le : (n : ℝ) * Real.log 2 - (oddCount x n : ℝ) * Real.log 3 ≤ corr x n := by
    linarith only [hm]
  have hK : 0 < oddCount x n := by
    by_contra h0
    have hc0 := corr_eq_zero_of_oddCount_eq_zero x n (by omega)
    linarith
  have hb := (corr_bounds hX₀ (orbit_ge_of_verified hV hx0 hx) hK).2
  have hX3 : (0 : ℝ) < 3 * (X₀ : ℝ) := by
    have : (0 : ℝ) < X₀ := by exact_mod_cast hX₀
    positivity
  exact ⟨hK, hpos, (mul_le_mul_of_nonneg_left hgap_le hX3.le).trans_lt hb⟩

/-- An odd shortcut step produces an output congruent to `2 mod 3`, hence not divisible by `3`. -/
lemma T₁_mod_three_ne_zero_of_odd {u : ℕ} (hu : u % 2 = 1) : (T₁ u) % 3 ≠ 0 := by
  rw [T₁_odd hu]
  omega

/-- Non-divisibility by `3` is forward-invariant under the shortcut map `T₁`. -/
lemma T₁_mod_three_ne_zero {v : ℕ} (hv : v % 3 ≠ 0) : (T₁ v) % 3 ≠ 0 := by
  rcases Nat.mod_two_eq_zero_or_one v with he | ho
  · rw [T₁_even he]
    omega
  · exact T₁_mod_three_ne_zero_of_odd ho

/-- Once a shortcut orbit takes an odd step at time `j₀`, every subsequent state
`T₁^[j] (T₁^[j₀ + 1] x)` is coprime to `3` (`% 3 ≠ 0`). -/
theorem not_dvd_three_after_odd {x j₀ : ℕ} (ho : T₁^[j₀] x % 2 = 1) (j : ℕ) :
    T₁^[j] (T₁^[j₀ + 1] x) % 3 ≠ 0 := by
  have h1 : (T₁^[j₀ + 1] x) % 3 ≠ 0 := by
    rw [Function.iterate_succ_apply']
    exact T₁_mod_three_ne_zero_of_odd ho
  induction j with
  | zero => exact h1
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact T₁_mod_three_ne_zero ih

private lemma oddCount_succ_left (z m : ℕ) :
    oddCount z (m + 1) = z % 2 + oddCount (T₁ z) m := by
  have h := oddCount_add z 1 m
  rw [add_comm 1 m] at h
  simpa [oddCount] using h

/-- Every positive start `z` that does not reach `1` eventually encounters a first odd shortcut
state `T₁^[m] z` (`oddCount z m = 0 ∧ T₁^[m] z % 2 = 1`). -/
theorem exists_future_odd_of_not_reachesOne :
    ∀ {z : ℕ}, 0 < z → ¬ ReachesOne z → ∃ m : ℕ, oddCount z m = 0 ∧ T₁^[m] z % 2 = 1 := by
  intro z
  induction z using Nat.strong_induction_on with
  | h z ih =>
    intro hz0 hz
    rcases Nat.mod_two_eq_zero_or_one z with he | ho
    · have hz2_pos : 0 < z / 2 := by omega
      have hz2_lt : z / 2 < z := by omega
      have hz2_not : ¬ ReachesOne (z / 2) := by
        have hT : T₁^[1] z = z / 2 := by simpa using T₁_even he
        rw [← hT]
        exact W85.avoids hz 1
      obtain ⟨m, hm0, hmodd⟩ := ih (z / 2) hz2_lt hz2_pos hz2_not
      refine ⟨m + 1, ?_, ?_⟩
      · rw [oddCount_succ_left, he, T₁_even he, hm0]
      · rw [Function.iterate_succ_apply, T₁_even he]
        exact hmodd
    · exact ⟨0, by simp [oddCount], ho⟩

/-! ## 2. Tier 1: `VerifiedBelow (2 ^ 71)` (`114.2` billion shortcut steps, zero search hypotheses) -/

/-- **Unconditional open-path descent below `114,208,327,604` steps from `VerifiedBelow (2 ^ 71)`.**
Requires neither `W85Cover` nor any window count: Bracket A alone excludes every nondecreasing
multiplier drop of length `n < 114,208,327,604`. -/
theorem descent_before_114B_of_verified_2pow71 (hV : VerifiedBelow (2 ^ 71))
    (x : ℕ) (hx0 : 0 < x) (hx : ¬ ReachesOne x)
    (n : ℕ) (_hn1 : 1 ≤ n) (hn : n < 114208327604)
    (ha : 3 ^ oddCount x n < 2 ^ n) : T₁^[n] x < x := by
  by_contra! he
  obtain ⟨hK, hpos, hlt⟩ := open_window (by norm_num) hV hx0 hx ha he
  rcases bracket_dichotomy (a := 103768467013) (b := 65470613321) (p := 114208327604)
      (q := 72057431991) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by exact_mod_cast certA_left) (by exact_mod_cast certA_gap)
      (by exact_mod_cast certA_far) hK hpos hlt with ⟨t, ht, hL, _, _⟩ | ⟨_, hLge⟩
  · have : 114208327604 ≤ t * 114208327604 := Nat.le_mul_of_pos_left _ ht
    omega
  · omega

/-- **Least-counterexample multiplier and trajectory floor across `114,208,327,603` steps**
from `VerifiedBelow (2 ^ 71)` alone (zero `W85Cover`). -/
theorem multiplier_gt_before_114B_of_least_2pow71 (hV : VerifiedBelow (2 ^ 71))
    (x : ℕ) (hx0 : 0 < x) (hx : ¬ ReachesOne x) (hmin : VerifiedBelow x)
    (n : ℕ) (hn1 : 1 ≤ n) (hn : n < 114208327604) :
    2 ^ n < 3 ^ oddCount x n ∧ x < T₁^[n] x :=
  least_prefix_of_descent hx0 hx hmin hn1
    (descent_before_114B_of_verified_2pow71 hV x hx0 hx n hn1 hn)

/-- **Uniform odd-step log-density lower bound** across the first `114,208,327,603` shortcut steps
of any least counterexample under `VerifiedBelow (2 ^ 71)`. -/
theorem odd_density_before_114B_of_least_2pow71 (hV : VerifiedBelow (2 ^ 71))
    (x : ℕ) (hx0 : 0 < x) (hx : ¬ ReachesOne x) (hmin : VerifiedBelow x)
    (n : ℕ) (hn1 : 1 ≤ n) (hn : n < 114208327604) :
    (n : ℝ) * Real.log 2 < (oddCount x n : ℝ) * Real.log 3 :=
  log_density_gt_of_two_pow_lt_three_pow
    (multiplier_gt_before_114B_of_least_2pow71 hV x hx0 hx hmin n hn1 hn).1

/-- **Sharp integer odd-step count at `n = 114,208,327,603`** for any least counterexample
under `VerifiedBelow (2 ^ 71)`: at least `72,057,431,991` odd steps occur in the first
`114,208,327,603` shortcut steps. -/
theorem oddCount_at_114B_pred_of_least_2pow71 (hV : VerifiedBelow (2 ^ 71))
    (x : ℕ) (hx0 : 0 < x) (hx : ¬ ReachesOne x) (hmin : VerifiedBelow x) :
    72057431991 ≤ oddCount x 114208327603 := by
  have hlog := odd_density_before_114B_of_least_2pow71 hV x hx0 hx hmin
    114208327603 (by decide) (by decide)
  by_contra! hlt
  have hle : (oddCount x 114208327603 : ℝ) ≤ 72057431990 := by
    exact_mod_cast Nat.le_of_lt_succ hlt
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hmul : (oddCount x 114208327603 : ℝ) * Real.log 3 ≤ 72057431990 * Real.log 3 :=
    mul_le_mul_of_nonneg_right hle hl3.le
  push_cast at hlog
  linarith only [hlog, hmul, log_two_gt, log_three_lt]

/-- Corollary of `descent_before_114B_of_verified_2pow71` at the recorded project range
`2075 * 2 ^ 60` (Claim C06). -/
theorem descent_before_114B_of_verified_2075 (hV : VerifiedBelow (2075 * 2 ^ 60))
    (x : ℕ) (hx0 : 0 < x) (hx : ¬ ReachesOne x)
    (n : ℕ) (hn1 : 1 ≤ n) (hn : n < 114208327604)
    (ha : 3 ^ oddCount x n < 2 ^ n) : T₁^[n] x < x :=
  descent_before_114B_of_verified_2pow71 (verifiedBelow_mono (by norm_num) hV) x hx0 hx n hn1 hn ha

/-- Corollary of `multiplier_gt_before_114B_of_least_2pow71` at `2075 * 2 ^ 60` (Claim C06). -/
theorem multiplier_gt_before_114B_of_least_2075 (hV : VerifiedBelow (2075 * 2 ^ 60))
    (x : ℕ) (hx0 : 0 < x) (hx : ¬ ReachesOne x) (hmin : VerifiedBelow x)
    (n : ℕ) (hn1 : 1 ≤ n) (hn : n < 114208327604) :
    2 ^ n < 3 ^ oddCount x n ∧ x < T₁^[n] x :=
  multiplier_gt_before_114B_of_least_2pow71 (verifiedBelow_mono (by norm_num) hV) x hx0 hx hmin n hn1 hn

/-! ## 3. Level-bounded window path and open-path transfer of whole-window covers -/

private lemma three_mul_corr_le_oddCount {B z : ℕ} (hB : 0 < B)
    (hg : ∀ k, B ≤ T₁^[k] z) (m : ℕ) :
    3 * (B : ℝ) * corr z m ≤ (oddCount z m : ℝ) := by
  induction m with
  | zero => simp [corr, oddCount]
  | succ m ih =>
    rw [corr_succ, oddCount_succ, mul_add, Nat.cast_add]
    refine add_le_add ih ?_
    split_ifs with ho
    · have hB' : (0 : ℝ) < B := by exact_mod_cast hB
      have hge : (B : ℝ) ≤ ((T₁^[m] z : ℕ) : ℝ) := by exact_mod_cast hg m
      have hlt := (log_one_add_inv_three_mul_bounds hB' hge).2
      have hmul := mul_le_mul_of_nonneg_left hlt.le (by positivity : (0 : ℝ) ≤ 3 * (B : ℝ))
      have hcancel : 3 * (B : ℝ) * (1 / (3 * (B : ℝ))) = 1 := by field_simp
      rw [ho, Nat.cast_one]
      linarith
    · have h0 : T₁^[m] z % 2 = 0 := by omega
      simp [h0]

private lemma three_mul_corr_sub_le {B y a b : ℕ} (hB : 0 < B)
    (hg : ∀ k, B ≤ T₁^[k] y) (hab : a ≤ b) :
    3 * (B : ℝ) * (corr y b - corr y a) ≤ (oddCount y b : ℝ) - (oddCount y a : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hc : corr y (a + m) - corr y a = corr (T₁^[a] y) m := by linarith [corr_add y a m]
  have ho := oddCount_add y a m
  have hg' : ∀ k, B ≤ T₁^[k] (T₁^[a] y) := fun k => by
    rw [← Function.iterate_add_apply]
    exact hg _
  have hle := three_mul_corr_le_oddCount hB hg' m
  have ho' : (oddCount y (a + m) : ℝ) = (oddCount y a : ℝ) + (oddCount (T₁^[a] y) m : ℝ) := by
    exact_mod_cast ho
  rw [hc]
  linarith

private lemma err_diff_bounds (G : Row) {B : ℕ} (hB : 0 < B)
    (hstep : (G.den : ℝ) < 3 * (B : ℝ) * (G.d + G.delta))
    {Δ m : ℝ} (hΔ0 : 0 ≤ Δ) (hm0 : 0 ≤ m) (hmlt : m < (G.den : ℝ))
    (h3B : 3 * (B : ℝ) * Δ ≤ m) :
    -G.delta < Δ - m * (G.delta / G.den) ∧ Δ - m * (G.delta / G.den) < G.d := by
  have hd := dpos G
  obtain ⟨hδ, _, _⟩ := tiny G
  have hden : (0 : ℝ) < G.den := by exact_mod_cast den_pos G
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have dq : (G.den : ℝ) * (G.delta / G.den) = G.delta :=
    mul_div_cancel₀ _ hden.ne'
  have hs_pos : 0 < G.delta / G.den := div_pos hδ hden
  constructor
  · have hms : m * (G.delta / G.den) < G.delta :=
      (mul_lt_mul_of_pos_right hmlt hs_pos).trans_eq dq
    linarith
  · have hlin : m * (G.den : ℝ) <
        3 * (B : ℝ) * ((G.den : ℝ) * G.d + m * G.delta) := by
      have hpos1 : 0 < ((G.den : ℝ) - m) * (3 * (B : ℝ) * G.d) :=
        mul_pos (by linarith) (by positivity)
      have hnonneg2 : 0 ≤ m * (3 * (B : ℝ) * (G.d + G.delta) - (G.den : ℝ)) :=
        mul_nonneg hm0 (by linarith)
      have hid : 3 * (B : ℝ) * ((G.den : ℝ) * G.d + m * G.delta) - m * (G.den : ℝ) =
          ((G.den : ℝ) - m) * (3 * (B : ℝ) * G.d) +
            m * (3 * (B : ℝ) * (G.d + G.delta) - (G.den : ℝ)) := by ring
      linarith
    have hmul_den : (3 * (B : ℝ) * Δ) * (G.den : ℝ) <
        (3 * (B : ℝ) * (G.d + m * (G.delta / G.den))) * (G.den : ℝ) := by
      have h1 : (3 * (B : ℝ) * Δ) * (G.den : ℝ) ≤ m * (G.den : ℝ) :=
        mul_le_mul_of_nonneg_right h3B hden.le
      have h2 : (3 * (B : ℝ) * (G.d + m * (G.delta / G.den))) * (G.den : ℝ) =
          3 * (B : ℝ) * ((G.den : ℝ) * G.d + m * G.delta) := by
        calc (3 * (B : ℝ) * (G.d + m * (G.delta / G.den))) * (G.den : ℝ)
            = 3 * (B : ℝ) * ((G.den : ℝ) * G.d + m * ((G.den : ℝ) * (G.delta / G.den))) := by ring
          _ = 3 * (B : ℝ) * ((G.den : ℝ) * G.d + m * G.delta) := by rw [dq]
      linarith
    have h3B_lt : 3 * (B : ℝ) * Δ < 3 * (B : ℝ) * (G.d + m * (G.delta / G.den)) :=
      lt_of_mul_lt_mul_right hmul_den hden.le
    have hlt_sum : Δ < G.d + m * (G.delta / G.den) :=
      lt_of_mul_lt_mul_left h3B_lt (by positivity)
    linarith

/-- Refinement of `Window.makePath` replacing the global upper hypothesis `corr n L < G.d`
with the static level threshold `(G.den : ℝ) < 3 * B * (G.d + G.delta)`. Because `err i`
subtracts `(i : ℝ) * (G.delta / G.den)`, every grid error and pairwise grid-error difference
stays strictly inside `(-G.delta, G.d)` on any open path above `B`. -/
private lemma makePath_of_level (G : Row) {B n L : ℕ} (hB : 0 < B)
    (hc : oddCount n L = G.den)
    (hu : ∀ k, T₁^[k] n % 3 ≠ 0) (ha : 4 < B → ∀ k, ¬ ReachesOne (T₁^[k] n))
    (hstep : (G.den : ℝ) < 3 * (B : ℝ) * (G.d + G.delta))
    (hg : ∀ k, B ≤ T₁^[k] n) :
    ∃ A : Path G B, total B n L = ∑ i ∈ range G.den, (B : ℝ) / A.x i := by
  have hn : 0 < n := hB.trans_le (hg 0)
  have H (i : ℕ) : ∃ k, i < G.den → k < L ∧ oddCount n k = i ∧ T₁^[k] n % 2 = 1 := by
    by_cases hi : i < G.den
    · obtain ⟨k, hk⟩ := locate n L i (hc.symm ▸ hi)
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => False.elim (hi h)⟩
  choose t ht using H
  let x := fun i => T₁^[t i] n
  have order {i j} (hi : i < G.den) (hj : j < G.den) (h : i < j) : t i < t j := by
    by_contra! h'
    have := monoCount n h'
    rw [(ht i hi).2.1, (ht j hj).2.1] at this
    omega
  have sumEq : total B n L = ∑ i ∈ range G.den, (B : ℝ) / x i := by
    rw [total, ← sum_filter]
    symm
    apply sum_bij (fun i _ => t i)
    · intro i hi
      exact mem_filter.mpr ⟨mem_range.mpr (ht i (mem_range.mp hi)).1,
        (ht i (mem_range.mp hi)).2.2⟩
    · intro i hi j hj e
      exact (ht i (mem_range.mp hi)).2.1.symm.trans
        ((congrArg _ e).trans (ht j (mem_range.mp hj)).2.1)
    · intro k hk
      obtain ⟨hk, ho⟩ := mem_filter.mp hk
      have hh := monoCount n (show k + 1 ≤ L from mem_range.mp hk)
      rw [oddCount_succ, ho, hc] at hh
      refine ⟨oddCount n k, mem_range.mpr hh, ?_⟩
      obtain ⟨_, he, ha'⟩ := ht _ hh
      rcases lt_trichotomy (t (oddCount n k)) k with h | h | h
      · have := monoCount n (Nat.succ_le_of_lt h)
        rw [oddCount_succ, he, ha'] at this
        omega
      · exact h
      · have := monoCount n (Nat.succ_le_of_lt h)
        rw [oddCount_succ, ho, he] at this
        omega
    · intros; rfl
  have hd := dpos G
  obtain ⟨_, hdδ, _⟩ := tiny G
  let err := fun i : ℕ => corr n (t i) - (i : ℝ) * (G.delta / G.den)
  have dq : (G.den : ℝ) * (G.delta / G.den) = G.delta :=
    mul_div_cancel₀ _ (by cases G <;> norm_num [Row.den, Window.Q])
  have errBounds (i) (hi : i < G.den) : -G.delta < err i ∧ err i < G.d := by
    have hcorr0 : 0 ≤ corr n (t i) := by
      simpa [corr] using Grid.corr_mono hn (Nat.zero_le (t i))
    have h3B : 3 * (B : ℝ) * corr n (t i) ≤ (i : ℝ) := by
      have h := three_mul_corr_le_oddCount hB hg (t i)
      rwa [(ht i hi).2.1] at h
    exact err_diff_bounds G hB hstep hcorr0 (Nat.cast_nonneg i) (by exact_mod_cast hi) h3B
  have errDiffBounds {i j} (hi : i < G.den) (hj : j < G.den) (hij : i < j) :
      -G.delta < err j - err i ∧ err j - err i < G.d := by
    have hcorr_sub : 0 ≤ corr n (t j) - corr n (t i) :=
      sub_nonneg.mpr (Grid.corr_mono hn (order hi hj hij).le)
    have h3B : 3 * (B : ℝ) * (corr n (t j) - corr n (t i)) ≤ (j : ℝ) - (i : ℝ) := by
      have h := three_mul_corr_sub_le hB hg (order hi hj hij).le
      rwa [(ht j hj).2.1, (ht i hi).2.1] at h
    have hij_real : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    have hj_real : (j : ℝ) < (G.den : ℝ) := by exact_mod_cast hj
    have hdiff := err_diff_bounds G hB hstep hcorr_sub (by linarith) (by linarith) h3B
    have heq : err j - err i =
        (corr n (t j) - corr n (t i)) - ((j : ℝ) - (i : ℝ)) * (G.delta / G.den) := by
      unfold err; ring
    rwa [← heq] at hdiff
  have hlog (i) (hi : i < G.den) :
      log (x i) = log n + ((i : ℝ) * G.num - t i * (G.den : ℝ)) * G.d + err i := by
    have he : log 3 = G.num * G.d - G.delta / G.den := by
      apply mul_left_cancel₀ (show (G.den : ℝ) ≠ 0 by cases G <;> norm_num [Row.den, Window.Q])
      rw [mul_sub, dq, mul_left_comm, qd G, Row.delta]
      ring
    unfold x err
    rw [log_iterate_T₁ hn, (ht i hi).2.1, he, ← qd G]
    ring
  let c := ⌈(log n - log B) / G.d⌉₊ + 1
  have h0 := sub_nonneg.mpr (log_le_log (show (0 : ℝ) < B by exact_mod_cast hB)
    (show (B : ℝ) ≤ n by exact_mod_cast (show B ≤ n from hg 0)))
  have cc : log n - log B + G.d ≤ (c : ℝ) * G.d ∧ (c : ℝ) * G.d ≤ log n - log B + 2 * G.d := by
    have h1 := (div_le_iff₀ hd).mp (Nat.le_ceil ((log n - log B) / G.d))
    have h2 := (lt_div_iff₀ hd).mp (show (⌈(log n - log B) / G.d⌉₊ : ℝ) - 1 <
      (log n - log B) / G.d by linarith [Nat.ceil_lt_add_one (div_nonneg h0 hd.le)])
    unfold c
    push_cast
    constructor <;> linarith
  let r := fun i : ℕ => (c + i * G.num) % G.den
  let h := fun i : ℕ => (c + i * G.num) / G.den - t i
  have nc (i) (hi : i < G.den) : t i ≤ (c + i * G.num) / G.den := by
    apply (Nat.le_div_iff_mul_le (den_pos G : 0 < G.den)).mpr
    suffices (t i : ℝ) * G.den ≤ c + (i : ℝ) * G.num by exact_mod_cast this
    apply le_of_mul_le_mul_right _ hd
    have hm := log_le_log (show (0 : ℝ) < B by exact_mod_cast hB)
      (show (B : ℝ) ≤ x i by exact_mod_cast hg (t i))
    have he := hlog i hi
    have herr := (errBounds i hi).2
    linarith only [he, herr, cc.1, hm]
  have de (i) (hi : i < G.den) : r i + G.den * (h i + t i) = c + i * G.num := by
    unfold h r
    rw [Nat.sub_add_cancel (nc i hi), Nat.mod_add_div]
  have ri : Set.InjOn r ↑(range G.den) := by
    intro i hi j hj e
    have em : c + i * G.num ≡ c + j * G.num [MOD G.den] := e
    exact (Nat.ModEq.cancel_right_of_coprime
      (by cases G <;> decide +kernel : Nat.Coprime G.den G.num)
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl c) em)).eq_of_lt_of_lt
        (mem_range.mp hi) (mem_range.mp hj)
  have neq (i j) (hi : i < G.den) (hj : j < G.den) (hij : i < j) (eq : x i = x j) : False := by
    have he := hlog i hi
    rw [eq, hlog j hj] at he
    obtain ⟨hd_low, hd_high⟩ := errDiffBounds hi hj hij
    have eqn : i * G.num + t j * G.den = j * G.num + t i * G.den := by
      rcases lt_trichotomy (i * G.num + t j * G.den) (j * G.num + t i * G.den) with hl | hl | hl
      · have k := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr
          (Nat.succ_le_of_lt hl)) hd.le
        push_cast at k
        linarith only [he, hd_low, hd_high, hdδ, k]
      · exact hl
      · have k := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr
          (Nat.succ_le_of_lt hl)) hd.le
        push_cast at k
        linarith only [he, hd_low, hd_high, hdδ, k]
    apply hij.ne (ri (mem_range.mpr hi) (mem_range.mpr hj) _)
    unfold r
    have := congrArg (fun a => (c + a) % G.den) eqn
    simpa only [← add_assoc, Nat.add_mul_mod_self_right] using this
  refine ⟨⟨x, h, r, ?_, ri, ?_, fun i hi => (ht i hi).2.2, fun i _ => hg (t i),
    fun i _ h => ha h (t i), fun i _ => hu (t i),
    ?_, ?_⟩, sumEq⟩
  · apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun _ _ => mem_range.mpr (Nat.mod_lt _ (den_pos G : 0 < G.den))
    · rw [card_image_of_injOn ri]
  · intro i hi j hj eq
    exact le_antisymm
      (le_of_not_gt fun e => neq j i (mem_range.mp hj) (mem_range.mp hi) e eq.symm)
      (le_of_not_gt fun e => neq i j (mem_range.mp hi) (mem_range.mp hj) e eq)
  · intro i hi
    have h' : i < G.den := by omega
    obtain ⟨lt, st⟩ := between n (t i) (t (i + 1)) (ht i h').2.2
      (by rw [(ht i h').2.1, (ht _ hi).2.1])
    refine ⟨_, Nat.sub_pos_of_lt lt, st, ?_⟩
    have e1 := de i h'
    have e2 := de _ hi
    refine Nat.add_right_cancel (m := G.den * t i) ?_
    rw [add_assoc, ← mul_add, add_assoc, Nat.sub_add_cancel lt.le, e2]
    rw [add_assoc (r i + G.num), ← mul_add, add_right_comm (r i), e1]
    ring
  · intro i hi
    have e : (r i : ℝ) + G.den * ((h i : ℝ) + t i) = c + (i : ℝ) * G.num := by
      exact_mod_cast de i hi
    have e' := congrArg (fun z => z * G.d) e
    have he := hlog i hi
    obtain ⟨herr_gt, herr_lt⟩ := errBounds i hi
    rw [← qd G]
    constructor <;> linarith only [herr_gt, herr_lt, he, e', cc.1, cc.2, hdδ]

private lemma mean_of_level {B n L need : ℕ} (C : Scheme) (cs : List (ℕ × ℕ)) (hB : 0 < B)
    (v : C.valid)
    (hcheck : need + 2 * C.len * C.top + (C.grid.den + C.len) * C.tip ≤ C.check B 0 cs)
    (hv : C.inputs B) (hc : oddCount n L = C.grid.den)
    (hu : ∀ k, T₁^[k] n % 3 ≠ 0) (ha : 4 < B → ∀ k, ¬ ReachesOne (T₁^[k] n))
    (hstep : (C.grid.den : ℝ) < 3 * (B : ℝ) * (C.grid.d + C.grid.delta))
    (hg : ∀ k, B ≤ T₁^[k] n) :
    Grid.weight * (C.slots * C.S * total B n L + need) * (69314718 / 10 ^ 8) ≤
      (C.slots : ℝ) * C.S * C.grid.den / 2 := by
  obtain ⟨A, e⟩ := makePath_of_level C.grid hB hc hu ha hstep hg
  have he := hcheck.trans (C.lower A hv v hB cs)
  have hn : (need : ℝ) ≤ C.slots * ∑ i ∈ range C.grid.den, (C.raw A i : ℝ) := by
    exact_mod_cast (show need ≤ C.slots * ∑ i ∈ range C.grid.den, C.raw A i by omega)
  have hraw (i : ℕ) (_ : i ∈ range C.grid.den) :
      (C.raw A i : ℝ) ≤ C.S * loss C.grid (A.r i) (A.h i) := by
    apply Nat.floor_le
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (exp_pos _).le
      (sub_nonneg.mpr (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))))
  have hh := hn.trans (mul_le_mul_of_nonneg_left (sum_le_sum hraw) (Nat.cast_nonneg C.slots))
  rw [← mul_sum] at hh
  have hw : (0 : ℝ) ≤ Grid.weight := by norm_num [Grid.weight]
  have hi := mul_le_mul_of_nonneg_left (sum_slots A hB)
    (show (0 : ℝ) ≤ C.slots * C.S from mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  rw [e]
  linarith only [hi, mul_le_mul_of_nonneg_left hh hw]

/-- Open-path analogue of `Window.Packed.exclude`: shifts past the first odd step `j₀` so
`T₁^[k] y % 3 ≠ 0` holds everywhere, appends one future odd step after `T₁^[n] x` via
`exists_future_odd_of_not_reachesOne` to restore `t * C.grid.den` odd steps, and contradicts
`x ≤ T₁^[n] x` using `mean_of_level` and `Window.Packed.blocks` (paying a single `1 / (3 B)`
allowance for the dropped initial odd step). -/
private lemma exclude_open_whole {C : Scheme} {B x n t score need : ℕ}
    (hcover : Cover C B 0 score) (hv : C.inputs B)
    (test : 0 < B ∧ C.valid ∧ need + 2 * C.len * C.top + (C.grid.den + C.len) * C.tip ≤ score)
    (hstep : (C.grid.den : ℝ) < 3 * (B : ℝ) * (C.grid.d + C.grid.delta))
    (gap : (C.slots : ℝ) * C.S * C.grid.den / 2 <
      Grid.weight * (C.slots * C.S * (3 * (B : ℝ) * C.grid.delta - 1) + need) *
        (69314718 / 10 ^ 8))
    (hx : ¬ ReachesOne x) (hg : ∀ k, B ≤ T₁^[k] x) (ht : 0 < t)
    (hl : n = t * C.grid.num) (hc : oddCount x n = t * C.grid.den)
    (he : x ≤ T₁^[n] x) : False := by
  obtain ⟨cs, hcs⟩ := hcover
  obtain ⟨hB, v, ok⟩ := test
  have hx0 : 0 < x := hB.trans_le (hg 0)
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have h3B_pos : (0 : ℝ) < 3 * (B : ℝ) := by positivity
  have hq : 0 < C.grid.den := den_pos C.grid
  have hKpos : 0 < oddCount x n := by
    rw [hc]
    exact Nat.mul_pos ht hq
  -- 1. Locate the first odd step j₀ < n and shift to y = T₁^[j₀ + 1] x.
  obtain ⟨j₀, hj₀_lt, hj₀_cnt, hj₀_odd⟩ := locate x n 0 hKpos
  let y := T₁^[j₀ + 1] x
  let r := n - (j₀ + 1)
  have hr_eq : (j₀ + 1) + r = n := by omega
  have hy0 : 0 < y := iterate_T₁_pos hx0 (j₀ + 1)
  have hy_not : ¬ ReachesOne y := W85.avoids hx (j₀ + 1)
  have hy_ge : ∀ k, B ≤ T₁^[k] y := fun k => by
    show B ≤ T₁^[k] (T₁^[j₀ + 1] x)
    rw [← Function.iterate_add_apply]
    exact hg _
  have hcnt_j1 : oddCount x (j₀ + 1) = 1 := by
    rw [oddCount_succ, hj₀_cnt, hj₀_odd]
  have hcnt_yr : oddCount y r = t * C.grid.den - 1 := by
    have hsplit : oddCount x ((j₀ + 1) + r) = 1 + oddCount y r := by
      rw [oddCount_add x (j₀ + 1) r, hcnt_j1]
    rw [hr_eq, hc] at hsplit
    omega
  have hcorr_j1 : 3 * (B : ℝ) * corr x (j₀ + 1) < 1 := by
    rw [corr_succ, corr_eq_zero_of_oddCount_eq_zero x j₀ hj₀_cnt, zero_add, if_pos hj₀_odd]
    have hge : (B : ℝ) ≤ ((T₁^[j₀] x : ℕ) : ℝ) := by exact_mod_cast hg j₀
    have hlt := (log_one_add_inv_three_mul_bounds hB' hge).2
    have hmul := mul_lt_mul_of_pos_left hlt h3B_pos
    have hcancel : 3 * (B : ℝ) * (1 / (3 * (B : ℝ))) = 1 := by field_simp
    linarith
  have hcorr_split : corr x n = corr x (j₀ + 1) + corr y r := by
    have hsplit := corr_add x (j₀ + 1) r
    rwa [hr_eq] at hsplit
  have hcorr_xn_ge : (t : ℝ) * C.grid.delta ≤ corr x n := by
    have hm := Real.log_le_log (by exact_mod_cast hx0 : (0 : ℝ) < x)
      (show (x : ℝ) ≤ T₁^[n] x by exact_mod_cast he)
    rw [log_iterate_T₁ hx0 n] at hm
    have hn_real : (n : ℝ) = (t : ℝ) * C.grid.num := by exact_mod_cast hl
    have hc_real : (oddCount x n : ℝ) = (t : ℝ) * C.grid.den := by exact_mod_cast hc
    rw [hn_real, hc_real] at hm
    unfold Row.delta
    linarith
  -- 2. Append one future odd step from z = T₁^[r] y.
  obtain ⟨m, hm_cnt, hm_odd⟩ :=
    exists_future_odd_of_not_reachesOne (iterate_T₁_pos hy0 r) (W85.avoids hy_not r)
  let L' := r + (m + 1)
  have hcnt_yL' : oddCount y L' = t * C.grid.den := by
    have hsplit := oddCount_add y r (m + 1)
    have hm1 : oddCount (T₁^[r] y) (m + 1) = 1 := by
      rw [oddCount_succ, hm_cnt, hm_odd]
    dsimp [L']
    rw [hsplit, hcnt_yr, hm1]
    have htq_pos : 0 < t * C.grid.den := Nat.mul_pos ht hq
    omega
  have hcorr_yL'_low :
      3 * (B : ℝ) * ((t : ℝ) * C.grid.delta) - 1 < 3 * (B : ℝ) * corr y L' := by
    have hmono : corr y r ≤ corr y L' := Grid.corr_mono hy0 (Nat.le_add_right r (m + 1))
    have h1 := mul_le_mul_of_nonneg_left hcorr_xn_ge h3B_pos.le
    have h2 := mul_le_mul_of_nonneg_left hmono h3B_pos.le
    have hsplit_mul : 3 * (B : ℝ) * corr x n =
        3 * (B : ℝ) * corr x (j₀ + 1) + 3 * (B : ℝ) * corr y r := by
      rw [hcorr_split, mul_add]
    linarith
  -- 3. Upper-bound corr on each full block of C.grid.den odd steps starting along y's orbit.
  have block_upper : ∀ i k, oddCount (T₁^[i] y) k = C.grid.den →
      corr (T₁^[i] y) k < C.grid.delta - 1 / (3 * (B : ℝ)) := by
    intro i k hk
    have hw0 : 0 < T₁^[i] y := iterate_T₁_pos hy0 i
    have hu' : ∀ j, T₁^[j] (T₁^[i] y) % 3 ≠ 0 := fun j => by
      rw [← Function.iterate_add_apply]
      exact not_dvd_three_after_odd hj₀_odd (j + i)
    have ha' : 4 < B → ∀ j, ¬ ReachesOne (T₁^[j] (T₁^[i] y)) := fun _ j => by
      rw [← Function.iterate_add_apply]
      exact W85.avoids hy_not (j + i)
    have hg' : ∀ j, B ≤ T₁^[j] (T₁^[i] y) := fun j => by
      rw [← Function.iterate_add_apply]
      exact hy_ge (j + i)
    have upper := mean_of_level C cs hB v (ok.trans hcs) hv hk hu' ha' hstep hg'
    by_contra! hge
    have hge_mul : 3 * (B : ℝ) * C.grid.delta - 1 ≤ 3 * (B : ℝ) * corr (T₁^[i] y) k := by
      have hmul := mul_le_mul_of_nonneg_left hge h3B_pos.le
      have hcancel : 3 * (B : ℝ) * (1 / (3 * (B : ℝ))) = 1 := by field_simp
      linarith
    have low : 3 * (B : ℝ) * C.grid.delta - 1 ≤ total B (T₁^[i] y) k :=
      hge_mul.trans (corr_le_total hw0)
    have hw : 0 ≤ Grid.weight := by norm_num [Grid.weight]
    exact gap.not_ge (le_trans (by gcongr) upper)
  have hblocks := blocks hq block_upper ht L' hcnt_yL'
  have hblocks_mul := mul_lt_mul_of_pos_left hblocks h3B_pos
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hcancel_t :
      3 * (B : ℝ) * ((t : ℝ) * (C.grid.delta - 1 / (3 * (B : ℝ)))) =
        3 * (B : ℝ) * ((t : ℝ) * C.grid.delta) - (t : ℝ) := by
    field_simp
  rw [hcancel_t] at hblocks_mul
  linarith

/-! ### Assembling `openCoverA0` and `openCoverB0` from public `WindowWholeCells` certificates -/

section Covers

private lemma openCoverA41 : Cover (scheme .a) levelA 70648708572 5639845553473 :=
  join cellA41 finish (by decide +kernel)
private lemma openCoverA40 : Cover (scheme .a) levelA 69239985153 11274051839866 :=
  join cellA40 openCoverA41 (by decide +kernel)
private lemma openCoverA39 : Cover (scheme .a) levelA 67831261734 16902161845985 :=
  join cellA39 openCoverA40 (by decide +kernel)
private lemma openCoverA38 : Cover (scheme .a) levelA 65230890664 27229257590178 :=
  join cellA38 openCoverA39 (by decide +kernel)
private lemma openCoverA37 : Cover (scheme .a) levelA 63822167245 32869445381023 :=
  join cellA37 openCoverA38 (by decide +kernel)
private lemma openCoverA36 : Cover (scheme .a) levelA 62413443826 38504049638637 :=
  join cellA36 openCoverA37 (by decide +kernel)
private lemma openCoverA35 : Cover (scheme .a) levelA 59813072756 48904541281138 :=
  join cellA35 openCoverA36 (by decide +kernel)
private lemma openCoverA34 : Cover (scheme .a) levelA 58404349337 54554045859665 :=
  join cellA34 openCoverA35 (by decide +kernel)
private lemma openCoverA33 : Cover (scheme .a) levelA 56995625918 60199524359377 :=
  join cellA33 openCoverA34 (by decide +kernel)
private lemma openCoverA32 : Cover (scheme .a) levelA 55586902499 65839134202144 :=
  join cellA32 openCoverA33 (by decide +kernel)
private lemma openCoverA31 : Cover (scheme .a) levelA 52986531429 76225424217358 :=
  join cellA31 openCoverA32 (by decide +kernel)
private lemma openCoverA30 : Cover (scheme .a) levelA 51577808010 81842012294730 :=
  join cellA30 openCoverA31 (by decide +kernel)
private lemma openCoverA29 : Cover (scheme .a) levelA 50169084591 87453756312850 :=
  join cellA29 openCoverA30 (by decide +kernel)
private lemma openCoverA28 : Cover (scheme .a) levelA 47568713521 97897689336313 :=
  join cellA28 openCoverA29 (by decide +kernel)
private lemma openCoverA27 : Cover (scheme .a) levelA 46159990102 103561456116495 :=
  join cellA27 openCoverA28 (by decide +kernel)
private lemma openCoverA26 : Cover (scheme .a) levelA 44751266683 109219908781549 :=
  join cellA26 openCoverA27 (by decide +kernel)
private lemma openCoverA25 : Cover (scheme .a) levelA 43342543264 114872531099094 :=
  join cellA25 openCoverA26 (by decide +kernel)
private lemma openCoverA24 : Cover (scheme .a) levelA 40742172194 125183225670352 :=
  join cellA24 openCoverA25 (by decide +kernel)
private lemma openCoverA23 : Cover (scheme .a) levelA 39333448775 130731592481479 :=
  join cellA23 openCoverA24 (by decide +kernel)
private lemma openCoverA22 : Cover (scheme .a) levelA 37924725356 136271316809851 :=
  join cellA22 openCoverA23 (by decide +kernel)
private lemma openCoverA21 : Cover (scheme .a) levelA 35324354286 146596357494140 :=
  join cellA21 openCoverA22 (by decide +kernel)
private lemma openCoverA20 : Cover (scheme .a) levelA 33915630867 152154401993160 :=
  join cellA20 openCoverA21 (by decide +kernel)
private lemma openCoverA19 : Cover (scheme .a) levelA 32506907448 157704540768439 :=
  join cellA19 openCoverA20 (by decide +kernel)
private lemma openCoverA18 : Cover (scheme .a) levelA 29906536378 168098732168056 :=
  join cellA18 openCoverA19 (by decide +kernel)
private lemma openCoverA17 : Cover (scheme .a) levelA 28497812959 173703064730898 :=
  join cellA17 openCoverA18 (by decide +kernel)
private lemma openCoverA16 : Cover (scheme .a) levelA 27089089540 179300036350575 :=
  join cellA16 openCoverA17 (by decide +kernel)
private lemma openCoverA15 : Cover (scheme .a) levelA 25680366121 184888934760595 :=
  join cellA15 openCoverA16 (by decide +kernel)
private lemma openCoverA14 : Cover (scheme .a) levelA 23079995051 195286599249176 :=
  join cellA14 openCoverA15 (by decide +kernel)
private lemma openCoverA13 : Cover (scheme .a) levelA 21671271632 200885615907540 :=
  join cellA13 openCoverA14 (by decide +kernel)
private lemma openCoverA12 : Cover (scheme .a) levelA 20262548213 206477128279668 :=
  join cellA12 openCoverA13 (by decide +kernel)
private lemma openCoverA11 : Cover (scheme .a) levelA 17662177143 216935911049143 :=
  join cellA11 openCoverA12 (by decide +kernel)
private lemma openCoverA10 : Cover (scheme .a) levelA 16253453724 222566051628635 :=
  join cellA10 openCoverA11 (by decide +kernel)
private lemma openCoverA9 : Cover (scheme .a) levelA 14844730305 228189576623321 :=
  join cellA9 openCoverA10 (by decide +kernel)
private lemma openCoverA8 : Cover (scheme .a) levelA 13436006886 233805230406544 :=
  join cellA8 openCoverA9 (by decide +kernel)
private lemma openCoverA7 : Cover (scheme .a) levelA 10835635816 244333782655148 :=
  join cellA7 openCoverA8 (by decide +kernel)
private lemma openCoverA6 : Cover (scheme .a) levelA 9426912397 249906388113729 :=
  join cellA6 openCoverA7 (by decide +kernel)
private lemma openCoverA5 : Cover (scheme .a) levelA 8018188978 255471429334575 :=
  join cellA5 openCoverA6 (by decide +kernel)
private lemma openCoverA4 : Cover (scheme .a) levelA 5417817908 266038995155636 :=
  join cellA4 openCoverA5 (by decide +kernel)
private lemma openCoverA3 : Cover (scheme .a) levelA 4009094489 271745434376215 :=
  join cellA3 openCoverA4 (by decide +kernel)
private lemma openCoverA2 : Cover (scheme .a) levelA 2600371070 277445360277820 :=
  join cellA2 openCoverA3 (by decide +kernel)
private lemma openCoverA1 : Cover (scheme .a) levelA 1191647651 283137342516515 :=
  join cellA1 openCoverA2 (by decide +kernel)
private lemma openCoverA0 : Cover (scheme .a) levelA 0 287921951650506 :=
  join cellA0 openCoverA1 (by decide +kernel)

private lemma openCoverB44 : Cover (scheme .b) levelB 134839370836 10924775280124 :=
  join cellB44 finish (by decide +kernel)
private lemma openCoverB43 : Cover (scheme .b) levelB 132150696360 21845807922917 :=
  join cellB43 openCoverB44 (by decide +kernel)
private lemma openCoverB42 : Cover (scheme .b) levelB 129462021884 32764553033111 :=
  join cellB42 openCoverB43 (by decide +kernel)
private lemma openCoverB41 : Cover (scheme .b) levelB 124498981425 53441255089109 :=
  join cellB41 openCoverB42 (by decide +kernel)
private lemma openCoverB40 : Cover (scheme .b) levelB 121810306949 64456326326531 :=
  join cellB40 openCoverB41 (by decide +kernel)
private lemma openCoverB39 : Cover (scheme .b) levelB 119121632473 75467572560992 :=
  join cellB39 openCoverB40 (by decide +kernel)
private lemma openCoverB38 : Cover (scheme .b) levelB 116432957997 86473947765466 :=
  join cellB38 openCoverB39 (by decide +kernel)
private lemma openCoverB37 : Cover (scheme .b) levelB 114158592014 95523493333072 :=
  join cellB37 openCoverB38 (by decide +kernel)
private lemma openCoverB36 : Cover (scheme .b) levelB 111469917538 106266267157547 :=
  join cellB36 openCoverB37 (by decide +kernel)
private lemma openCoverB35 : Cover (scheme .b) levelB 108781243062 117004411408749 :=
  join cellB35 openCoverB36 (by decide +kernel)
private lemma openCoverB34 : Cover (scheme .b) levelB 106092568586 127736324716351 :=
  join cellB34 openCoverB35 (by decide +kernel)
private lemma openCoverB33 : Cover (scheme .b) levelB 101129528127 147845984570782 :=
  join cellB33 openCoverB34 (by decide +kernel)
private lemma openCoverB32 : Cover (scheme .b) levelB 98440853651 158645233270358 :=
  join cellB32 openCoverB33 (by decide +kernel)
private lemma openCoverB31 : Cover (scheme .b) levelB 95752179175 169439519820425 :=
  join cellB31 openCoverB32 (by decide +kernel)
private lemma openCoverB30 : Cover (scheme .b) levelB 90789138716 189742505086930 :=
  join cellB30 openCoverB31 (by decide +kernel)
private lemma openCoverB29 : Cover (scheme .b) levelB 88100464240 200625772200477 :=
  join cellB29 openCoverB30 (by decide +kernel)
private lemma openCoverB28 : Cover (scheme .b) levelB 85411789764 211504765848438 :=
  join cellB28 openCoverB29 (by decide +kernel)
private lemma openCoverB27 : Cover (scheme .b) levelB 82723115288 222376236061841 :=
  join cellB27 openCoverB28 (by decide +kernel)
private lemma openCoverB26 : Cover (scheme .b) levelB 77760074829 243134224306821 :=
  join cellB26 openCoverB27 (by decide +kernel)
private lemma openCoverB25 : Cover (scheme .b) levelB 75071400353 254120531123797 :=
  join cellB25 openCoverB26 (by decide +kernel)
private lemma openCoverB24 : Cover (scheme .b) levelB 72382725877 265099020016724 :=
  join cellB24 openCoverB25 (by decide +kernel)
private lemma openCoverB23 : Cover (scheme .b) levelB 67419685418 286038249651273 :=
  join cellB23 openCoverB24 (by decide +kernel)
private lemma openCoverB22 : Cover (scheme .b) levelB 64731010942 297111115641283 :=
  join cellB22 openCoverB23 (by decide +kernel)
private lemma openCoverB21 : Cover (scheme .b) levelB 62042336466 308175588588579 :=
  join cellB21 openCoverB22 (by decide +kernel)
private lemma openCoverB20 : Cover (scheme .b) levelB 59353661990 319229599132090 :=
  join cellB20 openCoverB21 (by decide +kernel)
private lemma openCoverB19 : Cover (scheme .b) levelB 57079296007 328373696779024 :=
  join cellB19 openCoverB20 (by decide +kernel)
private lemma openCoverB18 : Cover (scheme .b) levelB 54390621531 339310223144729 :=
  join cellB18 openCoverB19 (by decide +kernel)
private lemma openCoverB17 : Cover (scheme .b) levelB 51701947055 350240932283216 :=
  join cellB17 openCoverB18 (by decide +kernel)
private lemma openCoverB16 : Cover (scheme .b) levelB 49013272579 361165301919425 :=
  join cellB16 openCoverB17 (by decide +kernel)
private lemma openCoverB15 : Cover (scheme .b) levelB 44050232120 381880517168242 :=
  join cellB15 openCoverB16 (by decide +kernel)
private lemma openCoverB14 : Cover (scheme .b) levelB 41361557644 392882398875606 :=
  join cellB14 openCoverB15 (by decide +kernel)
private lemma openCoverB13 : Cover (scheme .b) levelB 38672883168 403878144130263 :=
  join cellB13 openCoverB14 (by decide +kernel)
private lemma openCoverB12 : Cover (scheme .b) levelB 35984208692 414865108297863 :=
  join cellB12 openCoverB13 (by decide +kernel)
private lemma openCoverB11 : Cover (scheme .b) levelB 33709842709 424160142349052 :=
  join cellB11 openCoverB12 (by decide +kernel)
private lemma openCoverB10 : Cover (scheme .b) levelB 31021168233 435238038771985 :=
  join cellB10 openCoverB11 (by decide +kernel)
private lemma openCoverB9 : Cover (scheme .b) levelB 28332493757 446307097387456 :=
  join cellB9 openCoverB10 (by decide +kernel)
private lemma openCoverB8 : Cover (scheme .b) levelB 25643819281 457364337150811 :=
  join cellB8 openCoverB9 (by decide +kernel)
private lemma openCoverB7 : Cover (scheme .b) levelB 20680778822 478227040965626 :=
  join cellB7 openCoverB8 (by decide +kernel)
private lemma openCoverB6 : Cover (scheme .b) levelB 17992104346 489329641161787 :=
  join cellB6 openCoverB7 (by decide +kernel)
private lemma openCoverB5 : Cover (scheme .b) levelB 15303429870 500421577649353 :=
  join cellB5 openCoverB6 (by decide +kernel)
private lemma openCoverB4 : Cover (scheme .b) levelB 10340389411 521452475622215 :=
  join cellB4 openCoverB5 (by decide +kernel)
private lemma openCoverB3 : Cover (scheme .b) levelB 7651714935 532638421167198 :=
  join cellB3 openCoverB4 (by decide +kernel)
private lemma openCoverB2 : Cover (scheme .b) levelB 4963040459 543814082772450 :=
  join cellB2 openCoverB3 (by decide +kernel)
private lemma openCoverB1 : Cover (scheme .b) levelB 2274365983 554976701604625 :=
  join cellB1 openCoverB2 (by decide +kernel)
private lemma openCoverB0 : Cover (scheme .b) levelB 0 564223587411042 :=
  join cellB0 openCoverB1 (by decide +kernel)

private lemma excludeOpenA (hV : VerifiedBelow levelA) {x n t : ℕ}
    (hx0 : 0 < x) (hx : ¬ ReachesOne x) (ht : 0 < t)
    (hl : n = t * 114208327604) (hc : oddCount x n = t * 72057431991)
    (he : x ≤ T₁^[n] x) : False := by
  apply exclude_open_whole (need := 261981275741130) openCoverA0 (fun _ => ⟨by decide, hV⟩)
    (by unfold Scheme.valid; decide +kernel) _ _ hx
    (orbit_ge_of_verified hV hx0 hx) ht hl hc he
  · norm_num [levelA, scheme, Row.d, Row.delta, Row.num, Row.den, P, Q]
    linarith only [log_two_gt, log_three_lt]
  · norm_num [levelA, scheme, Scheme.slots, Scheme.len, Scheme.last,
      Row.delta, Row.num, Row.den, P, Q, Grid.weight]
    linarith only [log_two_gt, log_three_lt]

private lemma excludeOpenB (hV : VerifiedBelow levelB) {x n t : ℕ}
    (hx0 : 0 < x) (hx : ¬ ReachesOne x) (ht : 0 < t)
    (hl : n = t * 217976794617) (hc : oddCount x n = t * 137528045312)
    (he : x ≤ T₁^[n] x) : False := by
  apply exclude_open_whole (need := 514713490677378) openCoverB0 (fun _ => ⟨by decide, hV⟩)
    (by unfold Scheme.valid; decide +kernel) _ _ hx
    (orbit_ge_of_verified hV hx0 hx) ht hl hc he
  · norm_num [levelB, scheme, Row.d, Row.delta, Row.num, Row.den]
    linarith only [log_two_gt, log_three_lt]
  · norm_num [levelB, scheme, Scheme.slots, Scheme.len, Scheme.last,
      Row.delta, Row.num, Row.den, Grid.weight]
    linarith only [log_two_gt, log_three_lt]

end Covers

/-! ## 4. Tier 2: `VerifiedBelow (2159 * 2 ^ 60)` (`217.97` billion steps, zero `W85Cover`) -/

/-- **Unconditional open-path descent below `217,976,794,617` shortcut steps** from
`VerifiedBelow (2159 * 2 ^ 60)` alone, completely eliminating `W85Cover` from
`Collatz.Cycles.descent_before_P_add_R`. -/
theorem descent_before_217B_of_verified_2159 (hV : VerifiedBelow (2159 * 2 ^ 60))
    (x : ℕ) (hx0 : 0 < x) (hx : ¬ ReachesOne x)
    (n : ℕ) (_hn1 : 1 ≤ n) (hn : n < 217976794617)
    (ha : 3 ^ oddCount x n < 2 ^ n) : T₁^[n] x < x := by
  by_contra! he
  have hV71 : VerifiedBelow (2 ^ 71) := verifiedBelow_mono (by norm_num) hV
  obtain ⟨hK, hpos, hlt⟩ := open_window (by norm_num) hV71 hx0 hx ha he
  rcases bracket_dichotomy (a := 103768467013) (b := 65470613321) (p := 114208327604)
      (q := 72057431991) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by exact_mod_cast certA_left) (by exact_mod_cast certA_gap)
      (by exact_mod_cast certA_far) hK hpos hlt with ⟨t, ht, hL, hKt, _⟩ | ⟨_, hLge⟩
  · exact excludeOpenA hV hx0 hx ht hL hKt he
  · omega

/-- **Least-counterexample multiplier and trajectory floor across `217,976,794,616` steps**
from `VerifiedBelow (2159 * 2 ^ 60)` alone (zero `W85Cover`), eliminating `W85Cover` from
`Collatz.Cycles.multiplier_gt_of_least` and adding `x < T₁^[n] x`. -/
theorem multiplier_gt_before_217B_of_least_2159 (hV : VerifiedBelow (2159 * 2 ^ 60))
    (x : ℕ) (hx0 : 0 < x) (hx : ¬ ReachesOne x) (hmin : VerifiedBelow x)
    (n : ℕ) (hn1 : 1 ≤ n) (hn : n < 217976794617) :
    2 ^ n < 3 ^ oddCount x n ∧ x < T₁^[n] x :=
  least_prefix_of_descent hx0 hx hmin hn1
    (descent_before_217B_of_verified_2159 hV x hx0 hx n hn1 hn)

/-- **Sharp integer odd-step count at `n = 217,976,794,616`** for any least counterexample
under `VerifiedBelow (2159 * 2 ^ 60)`: at least `137,528,045,312` odd steps occur in the first
`217,976,794,616` shortcut steps. -/
theorem oddCount_at_217B_pred_of_least_2159 (hV : VerifiedBelow (2159 * 2 ^ 60))
    (x : ℕ) (hx0 : 0 < x) (hx : ¬ ReachesOne x) (hmin : VerifiedBelow x) :
    137528045312 ≤ oddCount x 217976794616 := by
  have hlog := log_density_gt_of_two_pow_lt_three_pow
    (multiplier_gt_before_217B_of_least_2159 hV x hx0 hx hmin
      217976794616 (by decide) (by decide)).1
  by_contra! hlt
  have hle : (oddCount x 217976794616 : ℝ) ≤ 137528045311 := by
    exact_mod_cast Nat.le_of_lt_succ hlt
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hmul : (oddCount x 217976794616 : ℝ) * Real.log 3 ≤ 137528045311 * Real.log 3 :=
    mul_le_mul_of_nonneg_right hle hl3.le
  push_cast at hlog
  linarith only [hlog, hmul, log_two_gt, log_three_lt]

/-! ## 5. Tier 3: `VerifiedBelow (25529 * 2 ^ 60)` (`1.41` trillion steps, zero `W85Cover` & `N13WindowBound`) -/

/-- **Unconditional open-path descent below `1,411,629,234,715` shortcut steps (`1.41` trillion)**
from `VerifiedBelow (25529 * 2 ^ 60)` alone, with zero `W85Cover` and zero `N13WindowBound`. -/
theorem descent_before_1411B_of_verified_25529 (hV : VerifiedBelow (25529 * 2 ^ 60))
    (x : ℕ) (hx0 : 0 < x) (hx : ¬ ReachesOne x)
    (n : ℕ) (_hn1 : 1 ≤ n) (hn : n < 1411629234715)
    (ha : 3 ^ oddCount x n < 2 ^ n) : T₁^[n] x < x := by
  by_contra! he
  obtain ⟨hK, hpos, hlt⟩ := open_window (by norm_num) hV hx0 hx ha he
  rcases bracket_dichotomy (a := 1193652440098) (b := 753110839881) (p := 217976794617)
      (q := 137528045312) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by exact_mod_cast certC_left)
      (by push_cast; linarith only [log_two_gt, log_three_lt])
      (by exact_mod_cast certC_far) hK hpos hlt with ⟨t, ht, hL, hKt, _⟩ | ⟨_, hLge⟩
  · exact excludeOpenB hV hx0 hx ht hL hKt he
  · omega

/-- **Least-counterexample multiplier and trajectory floor across `1,411,629,234,714` steps**
(`1.41` trillion shortcut steps) from `VerifiedBelow (25529 * 2 ^ 60)` alone. -/
theorem multiplier_gt_before_1411B_of_least_25529 (hV : VerifiedBelow (25529 * 2 ^ 60))
    (x : ℕ) (hx0 : 0 < x) (hx : ¬ ReachesOne x) (hmin : VerifiedBelow x)
    (n : ℕ) (hn1 : 1 ≤ n) (hn : n < 1411629234715) :
    2 ^ n < 3 ^ oddCount x n ∧ x < T₁^[n] x :=
  least_prefix_of_descent hx0 hx hmin hn1
    (descent_before_1411B_of_verified_25529 hV x hx0 hx n hn1 hn)

/-- **Sharp integer odd-step count at `n = 1,411,629,234,714`** for any least counterexample
under `VerifiedBelow (25529 * 2 ^ 60)`: at least `890,638,885,193` odd steps occur in the first
`1,411,629,234,714` shortcut steps. -/
theorem oddCount_at_1411B_pred_of_least_25529 (hV : VerifiedBelow (25529 * 2 ^ 60))
    (x : ℕ) (hx0 : 0 < x) (hx : ¬ ReachesOne x) (hmin : VerifiedBelow x) :
    890638885193 ≤ oddCount x 1411629234714 := by
  have hlog := log_density_gt_of_two_pow_lt_three_pow
    (multiplier_gt_before_1411B_of_least_25529 hV x hx0 hx hmin
      1411629234714 (by decide) (by decide)).1
  by_contra! hlt
  have hle : (oddCount x 1411629234714 : ℝ) ≤ 890638885192 := by
    exact_mod_cast Nat.le_of_lt_succ hlt
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hmul : (oddCount x 1411629234714 : ℝ) * Real.log 3 ≤ 890638885192 * Real.log 3 :=
    mul_le_mul_of_nonneg_right hle hl3.le
  push_cast at hlog
  linarith only [hlog, hmul, log_two_gt, log_three_lt]

end Collatz.OpenPathUnconditional
