import Collatz.PeriodEleven

/-!
# Lifting floor divisions along one moving trajectory

These deterministic statements do not use a distribution of outcomes.
-/

namespace Collatz.PeriodEleven.Moving

open Collatz.Cycles Collatz.Affine

/-- Write a signed offset as b - c, requiring no truncation at zero. -/
def start (x s d l b c : ℕ) :=
  3 ^ l * T₁^[s] x / 2 ^ d + b - c

def rank (x s d l b c j : ℕ) :=
  oddCount x s + l + oddCount (start x s d l b c) j

theorem floor_lift (x s d l b c j q : ℕ)
    (hc : c ≤ 3 ^ l * T₁^[s] x / 2 ^ d + b) :
    start (x + 2 ^ (s + (d + j)) * q) s d l b c =
    start x s d l b c + 2 ^ j * (3 ^ (oddCount x s + l) * q) := by
  unfold start
  rw [pow_add 2 s, mul_assoc, iterate_add_two_pow_mul, mul_add,
    show 3 ^ l * (3 ^ oddCount x s * (2 ^ (d + j) * q)) =
        2 ^ d * (2 ^ j * (3 ^ (oddCount x s + l) * q)) by
      rw [pow_add, pow_add]; ring,
    Nat.add_mul_div_left _ _ (by positivity)]
  omega

/-- At virtual time t = s+i+j take d = k+i. The modulus here is
2^(k+t) for every active entry, including those born on different dates. -/
theorem moving_lift (x s d l b c j q : ℕ)
    (hc : c ≤ 3 ^ l * T₁^[s] x / 2 ^ d + b) :
    rank (x + 2 ^ (s + (d + j)) * q) s d l b c j = rank x s d l b c j ∧
    T₁^[j] (start (x + 2 ^ (s + (d + j)) * q) s d l b c) =
      T₁^[j] (start x s d l b c) + 3 ^ rank x s d l b c j * q := by
  have hr : oddCount (x + 2 ^ (s + (d + j)) * q) s = oddCount x s := by
    apply oddCount_eq_of_modEq
    rw [pow_add 2 s, mul_assoc]
    simp [Nat.ModEq]
  unfold rank
  rw [hr, floor_lift x s d l b c j q hc]
  constructor
  · congr 1
    apply oddCount_eq_of_modEq
    simp [Nat.ModEq]
  · rw [iterate_add_two_pow_mul, pow_add 3 (oddCount x s + l)]
    ring

/-- Two outcomes at opposite ends of a truncation chain force an odd
successful child of a failing quotient. -/
theorem crossing (win : ℕ → Prop) (even : ∀ u, win (2 * u) → win u)
    (x a k : ℕ) (ha : a ≤ k) (h₁ : win (x / 2 ^ a)) (h₂ : ¬win (x / 2 ^ k)) :
    ∃ i, a ≤ i ∧ i < k ∧ x / 2 ^ i = 2 * (x / 2 ^ (i+1)) + 1 ∧
      win (x / 2 ^ i) ∧ ¬win (x / 2 ^ (i+1)) := by
  classical
  induction k with
  | zero =>
    have : a = 0 := by omega
    subst a
    exact (h₂ h₁).elim
  | succ k ih =>
    have hle : a ≤ k := by
      by_contra hn
      have : a = k + 1 := by omega
      subst a
      exact h₂ h₁
    by_cases hk : win (x / 2 ^ k)
    · refine ⟨k, hle, by omega, ?_, hk, h₂⟩
      rw [pow_succ, ← Nat.div_div_eq_div_mul] at h₂ ⊢
      have hne : x / 2 ^ k ≠ 2 * (x / 2 ^ k / 2) := by
        intro he
        exact h₂ (even _ (he ▸ hk))
      omega
    · obtain ⟨i, hi, hj, ht⟩ := ih hle hk
      exact ⟨i, hi, by omega, ht⟩

theorem excess_bound (full half shifted err both : ℚ)
    (h : full ≤ both + shifted + err)
    (hs : shifted ≤ 8386665 / 10000 * half) (he : err ≤ half / 6000) :
    max (full - 839 * half) 0 ≤ max (both - half / 3) 0 ∧
    max (full - 839 * half) 0 ≤ max (2517 * both - full) 0 / 2516 := by
  constructor
  · exact max_le_max (by linarith) le_rfl
  · apply max_le
    · linarith [le_max_left (2517 * both - full) (0 : ℚ)]
    · exact div_nonneg (le_max_right _ _) (by norm_num)

/-- Index i is the offset 1-M/2+i, and d is the next ternary digit. -/
def wrap (p d : ℕ) (i : Fin (2 ^ p)) : Fin (2 ^ p) :=
  ⟨(3 * i.val + (2 - d)) % (2 ^ p), Nat.mod_lt _ (by positivity)⟩

theorem wrap_bijective (p d : ℕ) : Function.Bijective (wrap p d) := by
  apply (Finite.injective_iff_bijective).mp
  intro i j h
  have hm : 3 * i.val + (2 - d) ≡ 3 * j.val + (2 - d) [MOD 2 ^ p] :=
    congrArg Fin.val h
  have hc : Nat.Coprime (2 ^ p) 3 := Nat.Coprime.pow_left p (by decide)
  apply Fin.ext
  exact (Nat.ModEq.cancel_left_of_coprime hc
    (Nat.ModEq.add_right_cancel' (2 - d) hm)).eq_of_lt_of_lt i.isLt j.isLt

def member (a half i : ℤ) := a + 1 - half + i

theorem wrap_shift (p d : ℕ) (hd : d ≤ 2) (i : Fin (2 ^ p))
    (a half : ℤ) (hh : 2 * half = (↑(2 ^ p : ℕ) : ℤ)) :
    let u := member a half i.val
    let v := member (3 * a + d) half (wrap p d i).val
    v = 3 * u - 2 * half ∨ v = 3 * u ∨ v = 3 * u + 2 * half := by
  have hi := i.isLt
  let m := 2 ^ p
  let z := 3 * i.val + (2 - d)
  have hm : z % m + m * (z / m) = z := Nat.mod_add_div z m
  have hq : z / m < 3 := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < m)).mpr
    unfold z m
    omega
  have hs (v : ℕ) (hv : v < 3) : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  have hv : z % m = z ∨ z % m + m = z ∨ z % m + 2 * m = z := by
    rcases hs _ hq with he | he | he
    · rw [he, mul_zero, add_zero] at hm
      exact Or.inl hm
    · rw [he, mul_one] at hm
      exact Or.inr (Or.inl hm)
    · rw [he, mul_comm m 2] at hm
      exact Or.inr (Or.inr hm)
  have hsub : (↑(2 - d : ℕ) : ℤ) = 2 - d := by omega
  have hwrap : (wrap p d i).val = z % m := rfl
  have ht (u v : ℕ) (hu : u = v ∨ u + m = v ∨ u + 2 * m = v) :
      (u : ℤ) = v ∨ (u : ℤ) + m = v ∨ (u : ℤ) + 2 * m = v := by omega
  have hr := ht _ _ hv
  have hz : (z : ℤ) = 3 * (i.val : ℤ) + (2 - d) := by
    unfold z
    rw [Nat.cast_add, Nat.cast_mul, hsub]
    norm_num
  dsimp only [member]
  rw [hwrap]
  rw [hz] at hr
  change 2 * half = (m : ℤ) at hh
  rcases hr with hr | hr | hr
  · right; right; linarith
  · right; left; linarith
  · left; linarith

open Finset

/-- Signed change across all rows for an arbitrary outcome assignment.
The row count n and the width 2^p are independent. -/
theorem signed_change (p n : ℕ) (digit : ℕ → ℕ) (label : ℕ → Fin (2 ^ p) → ℤ)
    (lo : ∀ i, label 0 i = 0) (hi : ∀ i, label n i = 1) :
    (∑ t ∈ range n, ∑ i, (label (t + 1) (wrap p (digit t) i) - label t i)) =
    (↑(2 ^ p : ℕ) : ℤ) := by
  have h (t : ℕ) :
      ∑ i, label (t + 1) (wrap p (digit t) i) = ∑ i, label (t + 1) i :=
    Equiv.sum_comp (Equiv.ofBijective _ (wrap_bijective p (digit t))) (label (t + 1))
  simp_rw [sum_sub_distrib, h]
  rw [← sum_sub_distrib, sum_range_sub (fun t => ∑ i, label t i)]
  simp [lo, hi]

end Collatz.PeriodEleven.Moving
