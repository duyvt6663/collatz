import Collatz.PeriodElevenCutoff

/-!
# A six-probe change of measure on the low bits

At low word w, each probe starts at its base value plus a power of three
times w. The two lifts of a word have complementary next parities in
every probe. This gives an exact integer normalization for the path
weights and a finite transfer inequality for the gains in W14147 §2.
-/

namespace Collatz.PeriodEleven.Bias

open Finset Collatz.Cycles Collatz.Affine Collatz.PeriodEleven.Cutoff

/-- An arm evaluated at the first base of the octave, with its slope exponent. -/
structure Arm where
  base : ℕ
  exponent : ℕ

def Arm.start (a : Arm) (w : ℕ) : ℕ := a.base + 3 ^ a.exponent * w

/-- The center arm after its initial step debit. -/
def centerArm (r u : ℕ) : Arm :=
  ⟨T₁^[2 * r] (center r u), oddCount (center r u) (2 * r)⟩

theorem center_arm_start (r u w : ℕ) (hu : 17 ≤ 2 ^ (2 * r) * u) :
    (centerArm r u).start w = T₁^[2 * r] (center r (u + w)) := by
  have h : center r (u + w) = center r u + 2 ^ (2 * r) * w := by
    unfold center
    rw [Nat.mul_add]
    omega
  rw [h, iterate_add_two_pow_mul]
  rfl

def bit (a : Arm) (i w : ℕ) : ℤ := (T₁^[i] (a.start w) % 2 : ℕ)

theorem bit_bounds (a : Arm) (i w : ℕ) : 0 ≤ bit a i w ∧ bit a i w ≤ 1 := by
  unfold bit
  omega

private theorem three_mod (n : ℕ) : 3 ^ n % 2 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]

theorem bit_lift (a : Arm) (i w q : ℕ) :
    bit a i (w + 2 ^ i * q) = if q % 2 = 0 then bit a i w else 1 - bit a i w := by
  have h : a.start (w + 2 ^ i * q) = a.start w + 2 ^ i * (3 ^ a.exponent * q) := by
    unfold Arm.start
    ring
  unfold bit
  rw [h, iterate_add_two_pow_mul, Nat.add_mod, Nat.mul_mod, three_mod, one_mul,
      Nat.mul_mod (3 ^ a.exponent) q, three_mod, one_mul]
  split <;> omega

/-- Probe order a, a', b, b', center, d'. -/
def score (p : Fin 6 → Arm) (i w : ℕ) : ℤ :=
  -bit (p 0) i w + 2 * bit (p 1) i w - 3 * bit (p 2) i w +
    6 * bit (p 3) i w - 3 * bit (p 4) i w - bit (p 5) i w

theorem score_bounds (p : Fin 6 → Arm) (i w : ℕ) :
    -8 ≤ score p i w ∧ score p i w ≤ 8 := by
  have h (j : Fin 6) := bit_bounds (p j) i w
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  unfold score
  omega

theorem score_flip (p : Fin 6 → Arm) (i w : ℕ) :
    score p i (w + 2 ^ i) = -score p i w := by
  have h (a : Arm) : bit a i (w + 2 ^ i) = 1 - bit a i w := by
    simpa using bit_lift a i w 1
  simp only [score, h]
  ring

theorem score_stable (p : Fin 6 → Arm) {i n : ℕ} (hi : i < n) (w : ℕ) :
    score p i (w + 2 ^ n) = score p i w := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hi
  have h : 2 ^ n = 2 ^ i * (2 * 2 ^ j) := by
    rw [hj, pow_add, pow_succ, mul_assoc]
  rw [h]
  simp [score, bit_lift]

def countOdds (a : Arm) (n w : ℕ) : ℤ := oddCount (a.start w) n

/-- The cumulative score only needs the six odd counts. -/
theorem score_total (p : Fin 6 → Arm) (n w : ℕ) :
    ∑ i ∈ range n, score p i w =
      -countOdds (p 0) n w + 2 * countOdds (p 1) n w - 3 * countOdds (p 2) n w +
      6 * countOdds (p 3) n w - 3 * countOdds (p 4) n w - countOdds (p 5) n w := by
  simp [score, countOdds, bit, oddCount, sum_sub_distrib, sum_add_distrib, ← mul_sum]

variable (p : Fin 6 → Arm) (M k : ℤ)

/-- Divide by 2M to obtain the conditional probability of this lift for M > 0. -/
def factor (i w : ℕ) : ℤ := M + k * score p i w

theorem factor_nonneg (hk : 0 ≤ k) (hM : 8 * k ≤ M) (i w : ℕ) :
    0 ≤ factor p M k i w := by
  have h := mul_le_mul_of_nonneg_left (score_bounds p i w).1 hk
  unfold factor
  linarith

theorem factor_sum (i w : ℕ) :
    factor p M k i w + factor p M k i (w + 2 ^ i) = 2 * M := by
  rw [factor, factor, score_flip]
  ring

/-- The mass of the low word w is this numerator divided by (2M)^n. -/
def weight (n w : ℕ) : ℤ := ∏ i ∈ range n, factor p M k i w

theorem weight_nonneg (hk : 0 ≤ k) (hM : 8 * k ≤ M) (n w : ℕ) :
    0 ≤ weight p M k n w :=
  prod_nonneg fun i _ => factor_nonneg p M k hk hM i w

theorem weight_split (n w : ℕ) :
    weight p M k (n+1) w + weight p M k (n+1) (w+2^n) = weight p M k n w * (2*M) := by
  have h : weight p M k n (w+2^n) = weight p M k n w := by
    refine prod_congr rfl fun i hi => ?_
    rw [factor, factor, score_stable p (mem_range.mp hi)]
  have hs (u : ℕ) : weight p M k (n+1) u = weight p M k n u * factor p M k n u :=
    prod_range_succ _ _
  rw [hs, hs, h, ← mul_add, factor_sum]

theorem weight_sum (n : ℕ) :
    ∑ w ∈ range (2 ^ n), weight p M k n w = (2*M)^n := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    rw [pow_succ, Nat.mul_two, sum_range_add, ← sum_add_distrib, pow_succ, ← ih, sum_mul]
    refine sum_congr rfl fun w _ => ?_
    rw [Nat.add_comm (2^n), weight_split]

/-- Exact mass without rounding or a residual normalizing constant. -/
def probability (n w : ℕ) : ℚ := (weight p M k n w : ℚ) / (2 * (M : ℚ)) ^ n

theorem probability_nonneg (hk : 0 ≤ k) (hM : 8 * k ≤ M) (n w : ℕ) :
    0 ≤ probability p M k n w := by
  have h : 0 ≤ M := by omega
  unfold probability
  exact div_nonneg (by exact_mod_cast weight_nonneg p M k hk hM n w) (by positivity)

theorem probability_sum (hm : 0 < M) (n : ℕ) :
    ∑ w ∈ range (2 ^ n), probability p M k n w = 1 := by
  unfold probability
  simp only [div_eq_mul_inv]
  rw [← sum_mul, ← Int.cast_sum, weight_sum]
  push_cast
  exact mul_inv_cancel₀ (by positivity)

/-- A lower bound for the retained gain from an earlier through a later deadline. -/
theorem outside_lower {f g b : ℤ} (h : f ≤ g) :
    g - 839 * b - upper f b ≤ outside f g b := by
  unfold upper outside clipped
  omega

/-- For a threshold R in weight units, transfer the weighted signed comparison
to the original gain plus the weighted mass of exceptional words. Here f and g
are the two full counts, b is the half count, and A bounds new arrivals per word. -/
theorem transfer (hk : 0 ≤ k) (hM : 8 * k ≤ M) (n : ℕ)
    (f g b : ℕ → ℤ) (A R : ℤ) (hR : 0 ≤ R)
    (hf : ∀ w ∈ range (2 ^ n), f w ≤ g w)
    (hg : ∀ w ∈ range (2 ^ n), g w - f w ≤ A) :
    ∑ w ∈ range (2 ^ n), weight p M k n w * (g w - 839 * b w - upper (f w) (b w)) ≤
      R * (∑ w ∈ range (2 ^ n), outside (f w) (g w) (b w)) +
      A * (∑ w ∈ range (2 ^ n), if R < weight p M k n w then weight p M k n w else 0) := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun w hw => ?_
  have hn := weight_nonneg p M k hk hM n w
  have ho := outside_bounds (b := b w) (hf w hw)
  refine (mul_le_mul_of_nonneg_left (outside_lower (b := b w) (hf w hw)) hn).trans ?_
  split
  · apply le_add_of_nonneg_of_le (mul_nonneg hR ho.1)
    rw [mul_comm A]
    exact mul_le_mul_of_nonneg_left (ho.2.trans (hg w hw)) hn
  · rename_i hle
    rw [mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_right (le_of_not_gt hle) ho.1

end Collatz.PeriodEleven.Bias
