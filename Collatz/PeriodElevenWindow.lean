import Collatz.PeriodEleven

/-!
# Moving the final exponent of the two-width test

An exact pair of affine lifts and a finite identity for signed sums
over consecutive exponents. The estimates that replace a residue mean
by an interval mean, and the large-scale limits, are separate inputs.
-/

namespace Collatz.PeriodEleven.Window

open Finset Collatz.Cycles Collatz.Affine

def leftRank (b k : ℕ) : ℕ := oddCount b k

def rightRank (b k : ℕ) : ℕ := 1 + oddCount (3 * b + 2) k

theorem children (u : ℕ) : T₁ (2 * u) = u ∧ T₁ (2 * u + 1) = 3 * u + 2 := by
  constructor
  · rw [T₁_even (by omega)]
    omega
  · rw [T₁_odd (by omega)]
    omega

theorem hit_child {n : ℕ} (hne : n ≠ 1) (E : ℕ) :
    HitsBy n (E + 1) ↔ HitsBy (T₁ n) E := by
  constructor
  · rintro ⟨_ | t, ht, h⟩
    · exact (hne h).elim
    · exact ⟨t, by omega, h⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨t + 1, by omega, h⟩

theorem hit_pair {u : ℕ} (hu : 0 < u) (E : ℕ) :
    (HitsBy (2 * u) (E + 1) ↔ HitsBy u E) ∧
    (HitsBy (2 * u + 1) (E + 1) ↔ HitsBy (3 * u + 2) E) := by
  rw [hit_child (n := 2 * u) (by omega), hit_child (n := 2 * u + 1) (by omega),
    (children u).1, (children u).2]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- Both slopes use the very same unrestricted quotient. -/
theorem pair_lift (b k q : ℕ) :
    T₁^[k + 1] (2 * (b + 2 ^ k * q)) = T₁^[k] b + 3 ^ leftRank b k * q ∧
    T₁^[k + 1] (2 * (b + 2 ^ k * q) + 1) =
      T₁^[k] (3 * b + 2) + 3 ^ rightRank b k * q := by
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
    (children _).1, (children _).2, iterate_add_two_pow_mul]
  refine ⟨rfl, ?_⟩
  rw [show 3 * (b + 2 ^ k * q) + 2 = 3 * b + 2 + 2 ^ k * (3 * q) by ring,
    iterate_add_two_pow_mul, rightRank, pow_add]
  ring

theorem example_ranks :
    (leftRank 0 2, rightRank 0 2) = (0, 2) ∧
    (leftRank 2 2, rightRank 2 2) = (1, 1) ∧
    rightRank 56 6 + 1 = leftRank 56 6 := by decide +kernel

/-- Sum over a range of exponents with initial displacement i. -/
def block (f : ℕ → ℚ) (i n : ℕ) : ℚ := ∑ j ∈ range n, f (i + j)

theorem block_step (f : ℕ → ℚ) (i n : ℕ) :
    block f (i + 1) n - block f i n = f (i + n) - f i := by
  unfold block
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ _ n, show i + 1 + n = i + (n + 1) by omega]
    linarith

theorem slide (f : ℕ → ℚ) (a n g : ℕ) :
    block f (a + g) n - block f a n =
      ∑ i ∈ range g, (f (a + i + n) - f (a + i)) := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [← Nat.add_assoc, sum_range_succ, ← ih, ← block_step]
    ring

theorem reverse_slide (f : ℕ → ℚ) (a n g : ℕ) :
    block f a n - block f (a + g) n =
      -∑ i ∈ range g, (f (a + i + n) - f (a + i)) := by
  rw [← slide]
  ring

/-- The error of the normalized sum is independent of the sign of the gap. -/
theorem window_error (f : ℕ → ℚ) (a n g : ℕ) (v e : ℚ)
    (h : ∀ i < g, |f (a + i + n) - f (a + i) - v| ≤ e) :
    |block f (a + g) n - block f a n - g * v| ≤ g * e := by
  rw [slide]
  have hs : ∑ _i ∈ range g, v = g * v := by simp
  rw [← hs, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range g, e := sum_le_sum fun i hi => h i (mem_range.mp hi)
    _ = _ := by simp

/-- At any finite scale, old wins plus forward changes minus reversals
give the actual full count. -/
theorem threshold (full old up down half : ℤ)
    (h : full + down = old + up) :
    600 * full ≤ 503401 * half ↔
      600 * (up - down) ≤ 503401 * half - 600 * old := by omega

/-- A sufficient bound after moving the last probe inward by 101/1000000
in units of the scaling parameter. -/
theorem broad_test (full old up down half : ℤ)
    (h : full + down = old + up) (ho : 600 * old ≤ 503201 * half)
    (hs : 3 * (up - down) ≤ half) :
    600 * full ≤ 503401 * half := by omega

/-- Transfer any margin left by the shifted count to a bound for the
original upper excess. The error may also absorb endpoint rounding. -/
theorem excess_transfer (full old half signedAvg err : ℚ)
    (hs : full - old ≤ signedAvg + err)
    (ho : old + err + half / 3 ≤ 839 * half) :
    max (full - 839 * half) 0 ≤ max (signedAvg - half / 3) 0 := by
  apply max_le_max _ le_rfl
  linarith

theorem no_excess (full old half signedAvg err : ℚ)
    (hs : full - old ≤ signedAvg + err)
    (ho : old + err + half / 3 ≤ 839 * half)
    (hc : 3 * signedAvg ≤ half) :
    full ≤ 839 * half := by linarith

end Collatz.PeriodEleven.Window
