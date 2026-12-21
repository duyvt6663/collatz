import Collatz.Statements
import Collatz.Cycles
import Collatz.FourLagCoverage

/-!
# Universal Ultrametric `U_{3^t}` Odd-Departure Stabilization & Trailing-Ones Ancestor Invariance
(`N4403` / `W1735` §4 & `#13191`)

This module formalizes the trailing-ones invariance, universal ultrametric odd-departure
stabilization law, infinite-`h'` ancestor stabilization, and `h = 0 → h = 1` unsoundness
obstruction underlying `W1735` §4 and `#13191` on Research Crafter step `N4403`:

1. **Exact Trailing-Ones Potential Invariance & `h'`-Independent Residual Pricing (`W1735` §4)**:
   * Defines the unit-valuation Syracuse step `unitStep y = (3 * y + 1) / 2` (coinciding with
     `Collatz.syracuse y` on `y % 4 = 3`, where `padicValNat 2 (3 * y + 1) = 1`).
   * Proves that for any `y₀` with `2 ^ h' ∣ (y₀ + 1)` and `y_{h'} = unitStep^[h'] y₀`,
     `2 ^ h' * (y_{h'} + 1) = 3 ^ h' * (y₀ + 1)`, and when `h₃ y₀ = 0` (`¬ 3 ∣ (y₀ + 1)`),
     `h₃ y_{h'} = h'`, `zBase y_{h'} = y₀`, and the `W1735` §4 normalized potential
     `(2 / 3 : ℚ) ^ (h' + t) * (y_{h'} + 1) = (2 / 3 : ℚ) ^ t * (y₀ + 1)` is strictly
     invariant in `h'`.
   * Proves that the residual pricing equation `3 ^ t * u + b = 2 ^ (f + t) * (y₀ + 1)` is
     equivalent to `3 ^ (h' + t) * u + 3 ^ h' * b = 2 ^ (f + h' + t) * (y_{h'} + 1)` and
     characterizes membership in the `k = h' + t` ancestor family via valid `U_{3^t}` residuals
     satisfying `od(b) ≤ h' + t`.

2. **Universal Ultrametric Law `maxOd t f = maxOd 0 f + t` for All `t ∈ ℕ` and `f ≥ 1`**:
   * Formalizes the backward `U_{3^t}` predecessor tree `BackTree t d ev od` on excess
     `d = b - 3 ^ t > 0` and proves exact equivalence with forward iteration of
     `resStep (3 ^ t)` reaching `3 ^ t` for the first time in `ev` even and `od` odd steps.
   * Proves the universal 3-adic ultrametric dichotomy on `BackTree t`: while `3 ^ t ∣ d`,
     transitions mirror the `t = 0` tree; once an odd step exits `3 ^ t ∣ d` (`v₃(d) < t`),
     backward even steps preserve `v₃(2 * d + 3 ^ t) = v₃(d)` while backward odd steps
     strictly decrease `v₃(2 * (d / 3)) = v₃(d) - 1`.
   * Deduces `maxOd t f = maxOd 0 f + t` for **all** `t : ℕ` and `f ≥ 1`, certifies `maxOd 0 f`
     for `f = 0..8` via `decide +kernel`, and proves unconditionally for **all** `t : ℕ`:
     `f ≤ 5 → od ≤ t + 2` (`maxOd t 5 = t + 2`) and `f ≤ 7 → od ≤ t + 3` (`maxOd t 7 = t + 3`).

3. **Infinite-`h'` Stabilization & Explicit `h = 0 → h = 1` Unsoundness Certificates**:
   * Proves monotonicity in `h'` and permanent stabilization to the `h' = ∞` limit for all
     `h' ≥ maxOd 0 F` (specifically `h' ≥ 2` for `F = 5` and `h' ≥ 3` for `F = 7`) in both
     residual space `resTrunc` and concrete target ancestor space `ancTrunc`.
   * Certifies via `decide +kernel` the strict stabilization chain
     `resTrunc 0 3 5 ⊂ resTrunc 1 3 5 ⊂ resTrunc 2 3 5 = resTrunc h' 3 5`, the concrete
     `y₀ = 7` (`y₁ = 11`) single-middle dominance failure on `(0, 3, 7)`, and the exact
     `h = 0 → h = 1` rival unlocking tables across all five `#13191` unsound `h = 0` keys
     `(0, 3, 7)`, `(0, 4, 193)`, `(0, 5, 472)`, `(0, 6, 1255)`, and `(0, 7, 3523)`.
-/

namespace Collatz.TrailingOnesStabilization

open Finset Collatz.Cycles Collatz.FourLagCoverage

/-!
====================================================================================================
## Part 1 — Exact Trailing-Ones Potential Invariance & `h'`-Independent Residual Pricing (`W1735` §4)
====================================================================================================
-/

/-- The unit-valuation (`q = 1`) Syracuse step `y ↦ (3 * y + 1) / 2`. -/
def unitStep (y : ℕ) : ℕ := (3 * y + 1) / 2

/-- On `y % 4 = 3`, `3 * y + 1` has exact 2-adic valuation `1`. -/
theorem padicValNat_three_mul_add_one_of_mod_four {y : ℕ} (hy : y % 4 = 3) :
    padicValNat 2 (3 * y + 1) = 1 := by
  rw [FourLagCoverage.padicValNat_eq_iff (by norm_num) (by omega)]
  refine ⟨⟨(3 * y + 1) / 2, by omega⟩, ?_⟩
  rintro ⟨c, hc⟩
  have h4 : (2 : ℕ) ^ (1 + 1) = 4 := rfl
  rw [h4] at hc
  omega

/-- On `y % 4 = 3`, `Collatz.syracuse y` coincides with `unitStep y`. -/
theorem syracuse_eq_unitStep_of_mod_four {y : ℕ} (hy : y % 4 = 3) :
    Collatz.syracuse y = unitStep y := by
  unfold Collatz.syracuse unitStep
  rw [padicValNat_three_mul_add_one_of_mod_four hy, pow_one]

/-- On odd `y`, the shortcut map `Collatz.T₁ y` coincides with `unitStep y`. -/
theorem T₁_eq_unitStep_of_odd {y : ℕ} (hy : y % 2 = 1) :
    Collatz.T₁ y = unitStep y := by
  unfold unitStep
  exact T₁_odd hy

/-- `h₃ y = 0` holds if and only if `3` does not divide `y + 1`. -/
theorem h₃_eq_zero_iff {y : ℕ} : FourLagCoverage.h₃ y = 0 ↔ ¬ 3 ∣ (y + 1) := by
  unfold FourLagCoverage.h₃
  constructor
  · intro h0 hdvd
    have hnd :=
      FourLagCoverage.not_pow_succ_padicValNat_dvd (p := 3) (n := y + 1) (by norm_num) (by omega)
    rw [h0, zero_add, pow_one] at hnd
    exact hnd hdvd
  · exact FourLagCoverage.padicValNat_eq_zero_of_not_dvd

private lemma two_mul_unitStep_add_one_of_odd {y : ℕ} (hy : y % 2 = 1) :
    2 * (unitStep y + 1) = 3 * (y + 1) := by
  unfold unitStep
  omega

/-- **Exact `ℕ` Trailing-Ones Scaling Identity.**
If `2 ^ h' ∣ (y₀ + 1)`, then `y_{h'} = unitStep^[h'] y₀` satisfies
`2 ^ h' * (y_{h'} + 1) = 3 ^ h' * (y₀ + 1)`. -/
theorem two_pow_mul_iterate_unitStep_add_one {y₀ h' : ℕ} (hdvd : 2 ^ h' ∣ (y₀ + 1)) :
    2 ^ h' * (unitStep^[h'] y₀ + 1) = 3 ^ h' * (y₀ + 1) := by
  induction h' generalizing y₀ with
  | zero => simp
  | succ h' ih =>
    rcases hdvd with ⟨q, hq⟩
    have hy0_odd : y₀ % 2 = 1 := by
      have h2 : y₀ + 1 = 2 * (2 ^ h' * q) := by
        calc y₀ + 1 = 2 ^ (h' + 1) * q := hq
          _ = 2 * (2 ^ h' * q) := by rw [pow_succ]; ring
      omega
    have hstep : 2 * (unitStep y₀ + 1) = 3 * (y₀ + 1) :=
      two_mul_unitStep_add_one_of_odd hy0_odd
    have hdvd1 : 2 ^ h' ∣ (unitStep y₀ + 1) := by
      refine ⟨3 * q, ?_⟩
      have hmul : 2 * (unitStep y₀ + 1) = 2 * (2 ^ h' * (3 * q)) := by
        calc 2 * (unitStep y₀ + 1) = 3 * (y₀ + 1) := hstep
          _ = 3 * (2 ^ (h' + 1) * q) := by rw [hq]
          _ = 2 * (2 ^ h' * (3 * q)) := by rw [pow_succ]; ring
      exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) hmul
    rw [Function.iterate_succ_apply]
    calc 2 ^ (h' + 1) * (unitStep^[h'] (unitStep y₀) + 1)
        = 2 * (2 ^ h' * (unitStep^[h'] (unitStep y₀) + 1)) := by rw [pow_succ]; ring
      _ = 2 * (3 ^ h' * (unitStep y₀ + 1)) := by rw [ih hdvd1]
      _ = 3 ^ h' * (2 * (unitStep y₀ + 1)) := by ring
      _ = 3 ^ h' * (3 * (y₀ + 1)) := by rw [hstep]
      _ = 3 ^ (h' + 1) * (y₀ + 1) := by rw [pow_succ]; ring

/-- If `h₃ y₀ = 0` and `2 ^ h' ∣ (y₀ + 1)`, then `h₃ (unitStep^[h'] y₀) = h'`. -/
theorem h₃_iterate_unitStep {y₀ h' : ℕ} (hh₀ : FourLagCoverage.h₃ y₀ = 0)
    (hdvd : 2 ^ h' ∣ (y₀ + 1)) :
    FourLagCoverage.h₃ (unitStep^[h'] y₀) = h' := by
  have hnd3 : ¬ 3 ∣ (y₀ + 1) := h₃_eq_zero_iff.mp hh₀
  have heq := two_pow_mul_iterate_unitStep_add_one hdvd
  unfold FourLagCoverage.h₃
  rw [FourLagCoverage.padicValNat_eq_iff (by norm_num) (by omega)]
  have h3dvd : 3 ^ h' ∣ 2 ^ h' * (unitStep^[h'] y₀ + 1) := ⟨y₀ + 1, heq⟩
  have hcop : Nat.Coprime (3 ^ h') (2 ^ h') :=
    Nat.Coprime.pow_left h' (Nat.Coprime.pow_right h' (by decide))
  refine ⟨hcop.dvd_of_dvd_mul_left h3dvd, ?_⟩
  rintro ⟨c, hc⟩
  have hmul : 3 ^ h' * (y₀ + 1) = 3 ^ h' * (3 * (2 ^ h' * c)) := by
    calc 3 ^ h' * (y₀ + 1) = 2 ^ h' * (unitStep^[h'] y₀ + 1) := heq.symm
      _ = 2 ^ h' * (3 ^ (h' + 1) * c) := by rw [hc]
      _ = 3 ^ h' * (3 * (2 ^ h' * c)) := by rw [pow_succ]; ring
  have hpos : 0 < 3 ^ h' := Nat.pos_of_ne_zero (pow_ne_zero h' (by norm_num))
  have hy0 : y₀ + 1 = 3 * (2 ^ h' * c) := Nat.eq_of_mul_eq_mul_left hpos hmul
  exact hnd3 ⟨2 ^ h' * c, hy0⟩

/-- If `h₃ y₀ = 0` and `2 ^ h' ∣ (y₀ + 1)`, then `zBase (unitStep^[h'] y₀) = y₀`. -/
theorem zBase_iterate_unitStep {y₀ h' : ℕ} (hh₀ : FourLagCoverage.h₃ y₀ = 0)
    (hdvd : 2 ^ h' ∣ (y₀ + 1)) :
    FourLagCoverage.zBase (unitStep^[h'] y₀) = y₀ := by
  have hh : FourLagCoverage.h₃ (unitStep^[h'] y₀) = h' := h₃_iterate_unitStep hh₀ hdvd
  have hzb := FourLagCoverage.three_pow_h₃_mul_zBase_add_one (unitStep^[h'] y₀)
  rw [hh, two_pow_mul_iterate_unitStep_add_one hdvd] at hzb
  have hpos : 0 < 3 ^ h' := Nat.pos_of_ne_zero (pow_ne_zero h' (by norm_num))
  have heq := Nat.eq_of_mul_eq_mul_left hpos hzb
  omega

private lemma oddCount_succ_left (n L : ℕ) :
    oddCount n (L + 1) = n % 2 + oddCount (Collatz.T₁ n) L := by
  induction L with
  | zero => simp [oddCount]
  | succ L ih =>
    rw [oddCount_succ, ih, oddCount_succ, Function.iterate_succ_apply]
    omega

lemma oddCount_add (n L₁ L₂ : ℕ) :
    oddCount n (L₁ + L₂) = oddCount n L₁ + oddCount (Collatz.T₁^[L₁] n) L₂ := by
  induction L₁ generalizing n with
  | zero => simp [oddCount]
  | succ L₁ ih =>
    rw [Nat.succ_add, oddCount_succ_left, ih (Collatz.T₁ n), oddCount_succ_left,
      Function.iterate_succ_apply]
    omega

/-- When `2 ^ (h' + 1) ∣ (y₀ + 1)`, `y_{h'} = unitStep^[h'] y₀` is odd and coincides with both
`syracuse^[h'] y₀` and `T₁^[h'] y₀` via `h'` consecutive odd unit-valuation steps. -/
theorem iterate_unitStep_odd_and_syracuse {y₀ h' : ℕ} (hdvd : 2 ^ (h' + 1) ∣ (y₀ + 1)) :
    (unitStep^[h'] y₀) % 2 = 1 ∧
      Collatz.syracuse^[h'] y₀ = unitStep^[h'] y₀ ∧
      Collatz.T₁^[h'] y₀ = unitStep^[h'] y₀ ∧
      oddCount y₀ h' = h' := by
  induction h' generalizing y₀ with
  | zero =>
    rcases hdvd with ⟨q, hq⟩
    rw [zero_add, pow_one] at hq
    refine ⟨by simp only [Function.iterate_zero, id_eq]; omega, rfl, rfl, by simp [oddCount]⟩
  | succ h' ih =>
    rcases hdvd with ⟨q, hq⟩
    have hy0_mod4 : y₀ % 4 = 3 := by
      have h4 : y₀ + 1 = 4 * (2 ^ h' * q) := by
        calc y₀ + 1 = 2 ^ (h' + 2) * q := hq
          _ = 4 * (2 ^ h' * q) := by rw [pow_succ, pow_succ]; ring
      omega
    have hy0_odd : y₀ % 2 = 1 := by omega
    have hstep : 2 * (unitStep y₀ + 1) = 3 * (y₀ + 1) :=
      two_mul_unitStep_add_one_of_odd hy0_odd
    have hdvd1 : 2 ^ (h' + 1) ∣ (unitStep y₀ + 1) := by
      refine ⟨3 * q, ?_⟩
      have hmul : 2 * (unitStep y₀ + 1) = 2 * (2 ^ (h' + 1) * (3 * q)) := by
        calc 2 * (unitStep y₀ + 1) = 3 * (y₀ + 1) := hstep
          _ = 3 * (2 ^ (h' + 2) * q) := by rw [hq]
          _ = 2 * (2 ^ (h' + 1) * (3 * q)) := by rw [show h' + 2 = (h' + 1) + 1 by omega, pow_succ]; ring
      exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) hmul
    obtain ⟨hodd, hsyr, hT1, hodc⟩ := ih hdvd1
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [Function.iterate_succ_apply] using hodd
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        syracuse_eq_unitStep_of_mod_four hy0_mod4, hsyr]
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        T₁_eq_unitStep_of_odd hy0_odd, hT1]
    · rw [oddCount_succ_left, hy0_odd, T₁_eq_unitStep_of_odd hy0_odd, hodc]
      omega

/-- **`W1735` §4 Target Potential Invariance.**
Whenever `2 ^ h' ∣ (y₀ + 1)`, the normalized potential
`(2 / 3 : ℚ) ^ (h' + t) * (y_{h'} + 1)` equals `(2 / 3 : ℚ) ^ t * (y₀ + 1)`, independent of `h'`. -/
theorem target_potential_invariant {y₀ h' : ℕ} (hdvd : 2 ^ h' ∣ (y₀ + 1)) (t : ℕ) :
    (2 / 3 : ℚ) ^ (h' + t) * ((unitStep^[h'] y₀ : ℚ) + 1) =
      (2 / 3 : ℚ) ^ t * ((y₀ : ℚ) + 1) := by
  have hq : (2 : ℚ) ^ h' * ((unitStep^[h'] y₀ : ℚ) + 1) = (3 : ℚ) ^ h' * ((y₀ : ℚ) + 1) := by
    exact_mod_cast two_pow_mul_iterate_unitStep_add_one hdvd
  have h3ne : (3 : ℚ) ^ h' ≠ 0 := pow_ne_zero h' (by norm_num)
  apply mul_left_cancel₀ h3ne
  calc (3 : ℚ) ^ h' * ((2 / 3 : ℚ) ^ (h' + t) * ((unitStep^[h'] y₀ : ℚ) + 1))
      = ((3 : ℚ) ^ h' * (2 / 3 : ℚ) ^ h') * ((unitStep^[h'] y₀ : ℚ) + 1) * (2 / 3 : ℚ) ^ t := by
          rw [pow_add]; ring
    _ = (2 : ℚ) ^ h' * ((unitStep^[h'] y₀ : ℚ) + 1) * (2 / 3 : ℚ) ^ t := by
          rw [div_pow (2 : ℚ) 3 h', mul_div_cancel₀ _ h3ne]
    _ = (3 : ℚ) ^ h' * ((y₀ : ℚ) + 1) * (2 / 3 : ℚ) ^ t := by rw [hq]
    _ = (3 : ℚ) ^ h' * ((2 / 3 : ℚ) ^ t * ((y₀ : ℚ) + 1)) := by ring

/-- The `W1735` §4 residual step `U_m(b)`: `b / 2` for even `b`, `(3 * b - m) / 2` for odd `b`. -/
def resStep (m b : ℕ) : ℕ := if b % 2 = 0 then b / 2 else (3 * b - m) / 2

/-- Number of odd iterates among the first `L` steps of `resStep m` starting from `b`. -/
def resOddCount (m b L : ℕ) : ℕ := ∑ i ∈ Finset.range L, (resStep m)^[i] b % 2

/-- `b` is a valid `U_m` residual at `(ev, od)` if `b` reaches `m` for the first time at step
`ev + od`, remaining strictly above `m` at all earlier steps, with `od` odd steps (and `ev` even
steps). -/
def IsValidResidual (m b ev od : ℕ) : Prop :=
  (resStep m)^[ev + od] b = m ∧
    (∀ i < ev + od, m < (resStep m)^[i] b) ∧
    resOddCount m b (ev + od) = od

/-- `u` belongs to the `(k, f)` ancestor slice of target `y` if `u > 0` reaches `y` under `T₁` in
`k + f` steps with `k` odd steps and `f` even steps. -/
def IsAncestorAt (y k f u : ℕ) : Prop :=
  0 < u ∧ Collatz.T₁^[k + f] u = y ∧ oddCount u (k + f) = k

/-- **`h'`-Invariance of the Residual Pricing Equation (`W1735` §4).**
When `2 ^ h' ∣ (y₀ + 1)`, the residual pricing equation at height `h'` (`k = h' + t`) is strictly
equivalent to the `h'`-independent base pricing equation `3 ^ t * u + b = 2 ^ (f + t) * (y₀ + 1)`. -/
theorem pricing_equation_iff {y₀ h' : ℕ} (hdvd : 2 ^ h' ∣ (y₀ + 1)) (t f u b : ℕ) :
    3 ^ t * u + b = 2 ^ (f + t) * (y₀ + 1) ↔
      3 ^ (h' + t) * u + 3 ^ h' * b = 2 ^ (f + h' + t) * (unitStep^[h'] y₀ + 1) := by
  have hscale := two_pow_mul_iterate_unitStep_add_one hdvd
  have hpos : 0 < 3 ^ h' := Nat.pos_of_ne_zero (pow_ne_zero h' (by norm_num))
  have hlhs : 3 ^ (h' + t) * u + 3 ^ h' * b = 3 ^ h' * (3 ^ t * u + b) := by
    rw [pow_add]; ring
  have hrhs : 2 ^ (f + h' + t) * (unitStep^[h'] y₀ + 1) = 3 ^ h' * (2 ^ (f + t) * (y₀ + 1)) := by
    calc 2 ^ (f + h' + t) * (unitStep^[h'] y₀ + 1)
        = 2 ^ (f + t) * (2 ^ h' * (unitStep^[h'] y₀ + 1)) := by
            rw [show f + h' + t = (f + t) + h' by omega, pow_add]; ring
      _ = 2 ^ (f + t) * (3 ^ h' * (y₀ + 1)) := by rw [hscale]
      _ = 3 ^ h' * (2 ^ (f + t) * (y₀ + 1)) := by ring
  rw [hlhs, hrhs]
  exact ⟨fun h => by rw [h], Nat.eq_of_mul_eq_mul_left hpos⟩

/-- Exact shifted `T₁` upper-bound inequality: `3 ^ oddCount u L * (u + 1) ≤ 2 ^ L * (T₁^[L] u + 1)`
(with equality on pure-odd runs and strict gain on every even step). -/
theorem three_pow_oddCount_mul_add_one_le (u L : ℕ) :
    3 ^ oddCount u L * (u + 1) ≤ 2 ^ L * (Collatz.T₁^[L] u + 1) := by
  induction L generalizing u with
  | zero => simp [oddCount]
  | succ L ih =>
    rw [oddCount_succ_left, Function.iterate_succ_apply]
    rcases Nat.mod_two_eq_zero_or_one u with hu | hu
    · rw [hu, zero_add, T₁_even hu]
      have hstep : u + 1 ≤ 2 * (u / 2 + 1) := by omega
      have hpow : 1 ≤ 3 ^ oddCount (u / 2) L := Nat.one_le_pow _ 3 (by norm_num)
      calc 3 ^ oddCount (u / 2) L * (u + 1)
          ≤ 3 ^ oddCount (u / 2) L * (2 * (u / 2 + 1)) := Nat.mul_le_mul_left _ hstep
        _ = 2 * (3 ^ oddCount (u / 2) L * (u / 2 + 1)) := by ring
        _ ≤ 2 * (2 ^ L * (Collatz.T₁^[L] (u / 2) + 1)) := Nat.mul_le_mul_left 2 (ih (u / 2))
        _ = 2 ^ (L + 1) * (Collatz.T₁^[L] (u / 2) + 1) := by rw [pow_succ]; ring
    · rw [hu, T₁_odd hu]
      have hstep : 2 * ((3 * u + 1) / 2 + 1) = 3 * (u + 1) := by omega
      calc 3 ^ (1 + oddCount ((3 * u + 1) / 2) L) * (u + 1)
          = 3 ^ oddCount ((3 * u + 1) / 2) L * (3 * (u + 1)) := by rw [pow_add, pow_one]; ring
        _ = 2 * (3 ^ oddCount ((3 * u + 1) / 2) L * ((3 * u + 1) / 2 + 1)) := by
              rw [← hstep]; ring
        _ ≤ 2 * (2 ^ L * (Collatz.T₁^[L] ((3 * u + 1) / 2) + 1)) :=
              Nat.mul_le_mul_left 2 (ih ((3 * u + 1) / 2))
        _ = 2 ^ (L + 1) * (Collatz.T₁^[L] ((3 * u + 1) / 2) + 1) := by rw [pow_succ]; ring

private lemma odd_pow_three (n : ℕ) : (3 ^ n) % 2 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ]; omega

private lemma resStep_even {m b : ℕ} (h : b % 2 = 0) : resStep m b = b / 2 := by
  simp [resStep, h]

private lemma resStep_odd {m b : ℕ} (h : b % 2 = 1) : resStep m b = (3 * b - m) / 2 := by
  simp [resStep, h]

private lemma resOddCount_succ (m b k : ℕ) :
    resOddCount m b (k + 1) = resOddCount m b k + (resStep m)^[k] b % 2 := by
  simp [resOddCount, Finset.sum_range_succ]

private lemma resOddCount_succ_left (m b L : ℕ) :
    resOddCount m b (L + 1) = b % 2 + resOddCount m (resStep m b) L := by
  induction L with
  | zero => simp [resOddCount]
  | succ L ih =>
    rw [resOddCount_succ, ih, resOddCount_succ, Function.iterate_succ_apply]
    omega

private lemma resOddCount_add (m b L₁ L₂ : ℕ) :
    resOddCount m b (L₁ + L₂) =
      resOddCount m b L₁ + resOddCount m ((resStep m)^[L₁] b) L₂ := by
  induction L₁ generalizing b with
  | zero => simp [resOddCount]
  | succ L₁ ih =>
    rw [Nat.succ_add, resOddCount_succ_left, ih (resStep m b), resOddCount_succ_left,
      Function.iterate_succ_apply]
    omega

private lemma resOddCount_le (m b L : ℕ) : resOddCount m b L ≤ L := by
  induction L with
  | zero => simp [resOddCount]
  | succ L ih =>
    rw [resOddCount_succ]
    have : (resStep m)^[L] b % 2 ≤ 1 := by omega
    omega

private lemma resStep_self_of_odd {m : ℕ} (hm : m % 2 = 1) : resStep m m = m := by
  rw [resStep_odd hm]
  omega

private lemma iterate_resStep_self_of_odd {m : ℕ} (hm : m % 2 = 1) (k : ℕ) :
    (resStep m)^[k] m = m := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, resStep_self_of_odd hm]

private lemma resOddCount_self_of_odd {m : ℕ} (hm : m % 2 = 1) (k : ℕ) :
    resOddCount m m k = k := by
  induction k with
  | zero => simp [resOddCount]
  | succ k ih =>
    rw [resOddCount_succ, ih, iterate_resStep_self_of_odd hm, hm]

private lemma validResidual_padded {t b ev od k : ℕ}
    (hval : IsValidResidual (3 ^ t) b ev od) (hod : od ≤ k) :
    (∀ i ≤ k + ev, 3 ^ t ≤ (resStep (3 ^ t))^[i] b) ∧
      (resStep (3 ^ t))^[k + ev] b = 3 ^ t ∧
      resOddCount (3 ^ t) b (k + ev) = k := by
  rcases hval with ⟨harr, hgt, hodc⟩
  have hm_odd : (3 ^ t) % 2 = 1 := odd_pow_three t
  have hge : ∀ i ≤ k + ev, 3 ^ t ≤ (resStep (3 ^ t))^[i] b := by
    intro i _
    rcases lt_or_ge i (ev + od) with hlt | hge_i
    · exact Nat.le_of_lt (hgt i hlt)
    · have hsplit : i = (i - (ev + od)) + (ev + od) := by omega
      rw [hsplit, Function.iterate_add_apply, harr, iterate_resStep_self_of_odd hm_odd]
  have hfin : (resStep (3 ^ t))^[k + ev] b = 3 ^ t := by
    have hsplit : k + ev = (k - od) + (ev + od) := by omega
    rw [hsplit, Function.iterate_add_apply, harr, iterate_resStep_self_of_odd hm_odd]
  have hcnt : resOddCount (3 ^ t) b (k + ev) = k := by
    have hsplit : k + ev = (ev + od) + (k - od) := by omega
    rw [hsplit, resOddCount_add, hodc, harr, resOddCount_self_of_odd hm_odd]
    omega
  exact ⟨hge, hfin, hcnt⟩

private lemma extract_validResidual_of_padded {m : ℕ} (hm : m % 2 = 1) :
    ∀ N b : ℕ, (resStep m)^[N] b = m → (∀ i ≤ N, m ≤ (resStep m)^[i] b) →
      ∃ od ≤ resOddCount m b N, IsValidResidual m b (N - resOddCount m b N) od := by
  intro N
  induction N with
  | zero =>
    intro b harr _
    simp at harr
    subst harr
    refine ⟨0, by simp [resOddCount], ?_⟩
    simp [IsValidResidual, resOddCount]
  | succ N ih =>
    intro b harr hge
    have hb0 : m ≤ b := hge 0 (Nat.zero_le _)
    rcases eq_or_lt_of_le hb0 with rfl | hlt
    · rw [resOddCount_self_of_odd hm (N + 1), Nat.sub_self]
      exact ⟨0, Nat.zero_le _, by simp [IsValidResidual, resOddCount]⟩
    · let b₁ := resStep m b
      have harr1 : (resStep m)^[N] b₁ = m := by
        simpa [b₁, Function.iterate_succ_apply] using harr
      have hge1 : ∀ i ≤ N, m ≤ (resStep m)^[i] b₁ := by
        intro i hi
        have := hge (i + 1) (by omega)
        simpa [b₁, Function.iterate_succ_apply] using this
      obtain ⟨od₁, hod₁, hval₁⟩ := ih b₁ harr1 hge1
      rcases hval₁ with ⟨ha₁, hgt₁, hc₁⟩
      have hcnt₁_le : resOddCount m b₁ N ≤ N := resOddCount_le m b₁ N
      rcases Nat.mod_two_eq_zero_or_one b with hb_ev | hb_od
      · rw [resOddCount_succ_left, hb_ev, zero_add]
        have hsub : N + 1 - resOddCount m b₁ N = (N - resOddCount m b₁ N) + 1 := by omega
        rw [hsub]
        refine ⟨od₁, hod₁, ?_, ?_, ?_⟩
        · rw [show (N - resOddCount m b₁ N + 1) + od₁ = ((N - resOddCount m b₁ N) + od₁) + 1 by omega,
            Function.iterate_succ_apply]
          exact ha₁
        · intro i hi
          cases i with
          | zero => exact hlt
          | succ i =>
            rw [Function.iterate_succ_apply]
            exact hgt₁ i (by omega)
        · rw [show (N - resOddCount m b₁ N + 1) + od₁ = ((N - resOddCount m b₁ N) + od₁) + 1 by omega,
            resOddCount_succ_left, hb_ev, zero_add]
          exact hc₁
      · rw [resOddCount_succ_left, hb_od]
        dsimp only [b₁] at *
        have hsub : N + 1 - (1 + resOddCount m (resStep m b) N) = N - resOddCount m (resStep m b) N := by omega
        rw [hsub]
        refine ⟨od₁ + 1, by omega, ?_, ?_, ?_⟩
        · rw [show (N - resOddCount m (resStep m b) N) + (od₁ + 1) =
              ((N - resOddCount m (resStep m b) N) + od₁) + 1 by omega,
            Function.iterate_succ_apply]
          exact ha₁
        · intro i hi
          cases i with
          | zero => exact hlt
          | succ i =>
            rw [Function.iterate_succ_apply]
            exact hgt₁ i (by omega)
        · rw [show (N - resOddCount m (resStep m b) N) + (od₁ + 1) =
              ((N - resOddCount m (resStep m b) N) + od₁) + 1 by omega,
            resOddCount_succ_left, hb_od, hc₁]
          omega

private lemma parity_eq_of_pricing_step {h' t L o₀ y x b : ℕ}
    (heq : 3 ^ (h' + t) * x + 3 ^ h' * b = 2 ^ (L + 1) * 3 ^ o₀ * (y + 1)) :
    x % 2 = b % 2 := by
  have hA : ∃ A, 3 ^ (h' + t) = 2 * A + 1 :=
    ⟨3 ^ (h' + t) / 2, by have := odd_pow_three (h' + t); omega⟩
  have hB : ∃ B, 3 ^ h' = 2 * B + 1 :=
    ⟨3 ^ h' / 2, by have := odd_pow_three h'; omega⟩
  obtain ⟨A, hA⟩ := hA
  obtain ⟨B, hB⟩ := hB
  let M := 2 ^ L * 3 ^ o₀ * (y + 1)
  have hM : 2 ^ (L + 1) * 3 ^ o₀ * (y + 1) = 2 * M := by
    dsimp [M]; rw [pow_succ]; ring
  have hlin : 2 * (A * x + B * b) + (x + b) = 2 * M := by
    calc 2 * (A * x + B * b) + (x + b)
        = (2 * A + 1) * x + (2 * B + 1) * b := by ring
      _ = 3 ^ (h' + t) * x + 3 ^ h' * b := by rw [← hA, ← hB]
      _ = 2 * M := heq.trans hM
  omega

private lemma pricing_one_step {h' t L o₀ y x b : ℕ}
    (hb_ge : 3 ^ t ≤ b)
    (heq : 3 ^ (h' + t) * x + 3 ^ h' * b = 2 ^ (L + 1) * 3 ^ o₀ * (y + 1)) :
    x % 2 = b % 2 ∧
      3 ^ (h' + t) * Collatz.T₁ x + 3 ^ h' * resStep (3 ^ t) b =
        2 ^ L * 3 ^ (o₀ + x % 2) * (y + 1) := by
  have hpar : x % 2 = b % 2 := parity_eq_of_pricing_step heq
  refine ⟨hpar, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one b with hb_ev | hb_od
  · have hx_ev : x % 2 = 0 := hpar.trans hb_ev
    rw [hx_ev, add_zero, T₁_even hx_ev, resStep_even hb_ev]
    have h2 : 2 * (3 ^ (h' + t) * (x / 2) + 3 ^ h' * (b / 2)) =
        2 * (2 ^ L * 3 ^ o₀ * (y + 1)) := by
      have hx2 : 2 * (x / 2) = x := by omega
      have hb2 : 2 * (b / 2) = b := by omega
      calc 2 * (3 ^ (h' + t) * (x / 2) + 3 ^ h' * (b / 2))
          = 3 ^ (h' + t) * (2 * (x / 2)) + 3 ^ h' * (2 * (b / 2)) := by ring
        _ = 3 ^ (h' + t) * x + 3 ^ h' * b := by rw [hx2, hb2]
        _ = 2 ^ (L + 1) * 3 ^ o₀ * (y + 1) := heq
        _ = 2 * (2 ^ L * 3 ^ o₀ * (y + 1)) := by rw [pow_succ]; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) h2
  · have hx_od : x % 2 = 1 := hpar.trans hb_od
    rw [hx_od, T₁_odd hx_od, resStep_odd hb_od]
    have hm_od : (3 ^ t) % 2 = 1 := odd_pow_three t
    have hx2 : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
    have hb2 : 2 * ((3 * b - 3 ^ t) / 2) + 3 ^ t = 3 * b := by omega
    have h2 : 2 * (3 ^ (h' + t) * ((3 * x + 1) / 2) + 3 ^ h' * ((3 * b - 3 ^ t) / 2)) =
        2 * (2 ^ L * 3 ^ (o₀ + 1) * (y + 1)) := by
      calc 2 * (3 ^ (h' + t) * ((3 * x + 1) / 2) + 3 ^ h' * ((3 * b - 3 ^ t) / 2))
          = 3 ^ (h' + t) * (2 * ((3 * x + 1) / 2)) +
              3 ^ h' * (2 * ((3 * b - 3 ^ t) / 2)) := by ring
        _ = 3 ^ (h' + t) * (3 * x + 1) + 3 ^ h' * (2 * ((3 * b - 3 ^ t) / 2)) := by rw [hx2]
        _ = 3 * (3 ^ (h' + t) * x) +
              3 ^ h' * (2 * ((3 * b - 3 ^ t) / 2) + 3 ^ t) := by rw [pow_add]; ring
        _ = 3 * (3 ^ (h' + t) * x + 3 ^ h' * b) := by rw [hb2]; ring
        _ = 3 * (2 ^ (L + 1) * 3 ^ o₀ * (y + 1)) := by rw [heq]
        _ = 2 * (2 ^ L * 3 ^ (o₀ + 1) * (y + 1)) := by rw [pow_succ, pow_succ]; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) h2

private lemma pricing_forward_sync {h' t y : ℕ} :
    ∀ L x b o₀ : ℕ,
      (∀ i < L, 3 ^ t ≤ (resStep (3 ^ t))^[i] b) →
      3 ^ (h' + t) * x + 3 ^ h' * b = 2 ^ L * 3 ^ o₀ * (y + 1) →
      oddCount x L = resOddCount (3 ^ t) b L ∧
        3 ^ (h' + t) * Collatz.T₁^[L] x + 3 ^ h' * (resStep (3 ^ t))^[L] b =
          3 ^ (o₀ + oddCount x L) * (y + 1) := by
  intro L
  induction L with
  | zero =>
    intro x b o₀ _ heq
    simp only [oddCount, resOddCount, Finset.range_zero, Finset.sum_empty, add_zero,
      Function.iterate_zero, id_eq]
    simpa using heq
  | succ L ih =>
    intro x b o₀ hge heq
    have hb0 : 3 ^ t ≤ b := by simpa using hge 0 (Nat.zero_lt_succ L)
    obtain ⟨hpar, heq1⟩ := pricing_one_step hb0 heq
    have hge1 : ∀ i < L, 3 ^ t ≤ (resStep (3 ^ t))^[i] (resStep (3 ^ t) b) := by
      intro i hi
      simpa [Function.iterate_succ_apply] using hge (i + 1) (Nat.succ_lt_succ hi)
    obtain ⟨hodc1, hfin1⟩ := ih (Collatz.T₁ x) (resStep (3 ^ t) b) (o₀ + x % 2) hge1 heq1
    refine ⟨?_, ?_⟩
    · rw [oddCount_succ_left, resOddCount_succ_left, hpar, hodc1]
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, oddCount_succ_left,
        ← add_assoc]
      exact hfin1

private lemma pricing_converse_sync {h' t y : ℕ} :
    ∀ L x b o₀ : ℕ,
      Collatz.T₁^[L] x = y →
      o₀ + oddCount x L = h' + t →
      3 ^ (h' + t) * x + 3 ^ h' * b = 2 ^ L * 3 ^ o₀ * (y + 1) →
      (∀ i ≤ L, 3 ^ t ≤ (resStep (3 ^ t))^[i] b) ∧
        (resStep (3 ^ t))^[L] b = 3 ^ t ∧
        resOddCount (3 ^ t) b L = oddCount x L := by
  intro L
  induction L with
  | zero =>
    intro x b o₀ hx ho heq
    simp only [Function.iterate_zero, id_eq] at hx
    subst hx
    simp only [oddCount, Finset.range_zero, Finset.sum_empty, add_zero] at ho
    rw [pow_zero, one_mul, ho] at heq
    have hpos : 0 < 3 ^ h' := Nat.pos_of_ne_zero (pow_ne_zero h' (by norm_num))
    have hb : b = 3 ^ t := by
      have hmul : 3 ^ h' * (3 ^ t * x + b) = 3 ^ h' * (3 ^ t * x + 3 ^ t) := by
        calc 3 ^ h' * (3 ^ t * x + b) = 3 ^ (h' + t) * x + 3 ^ h' * b := by rw [pow_add]; ring
          _ = 3 ^ (h' + t) * (x + 1) := heq
          _ = 3 ^ h' * (3 ^ t * x + 3 ^ t) := by rw [pow_add]; ring
      have := Nat.eq_of_mul_eq_mul_left hpos hmul
      omega
    subst hb
    refine ⟨?_, rfl, by simp [oddCount, resOddCount]⟩
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    exact le_rfl
  | succ L ih =>
    intro x b o₀ hx ho heq
    have hbound := three_pow_oddCount_mul_add_one_le x (L + 1)
    rw [hx] at hbound
    have hmul_le : 3 ^ (h' + t) * (x + 1) ≤ 3 ^ (h' + t) * x + 3 ^ h' * b := by
      calc 3 ^ (h' + t) * (x + 1)
          = 3 ^ o₀ * (3 ^ oddCount x (L + 1) * (x + 1)) := by
              rw [← ho, pow_add]; ring
        _ ≤ 3 ^ o₀ * (2 ^ (L + 1) * (y + 1)) := Nat.mul_le_mul_left _ hbound
        _ = 2 ^ (L + 1) * 3 ^ o₀ * (y + 1) := by ring
        _ = 3 ^ (h' + t) * x + 3 ^ h' * b := heq.symm
    have hb0 : 3 ^ t ≤ b := by
      have hpos : 0 < 3 ^ h' := Nat.pos_of_ne_zero (pow_ne_zero h' (by norm_num))
      have hle : 3 ^ h' * 3 ^ t ≤ 3 ^ h' * b := by
        have : 3 ^ (h' + t) * x + 3 ^ h' * 3 ^ t ≤ 3 ^ (h' + t) * x + 3 ^ h' * b := by
          simpa [pow_add, mul_add] using hmul_le
        omega
      exact Nat.le_of_mul_le_mul_left hle hpos
    obtain ⟨hpar, heq1⟩ := pricing_one_step hb0 heq
    have hx1 : Collatz.T₁^[L] (Collatz.T₁ x) = y := by
      simpa [Function.iterate_succ_apply] using hx
    have ho1 : (o₀ + x % 2) + oddCount (Collatz.T₁ x) L = h' + t := by
      rw [add_assoc, ← oddCount_succ_left]
      exact ho
    obtain ⟨hge1, harr1, hcnt1⟩ := ih (Collatz.T₁ x) (resStep (3 ^ t) b) (o₀ + x % 2) hx1 ho1 heq1
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact hb0
      | succ i =>
        rw [Function.iterate_succ_apply]
        exact hge1 i (by omega)
    · simpa [Function.iterate_succ_apply] using harr1
    · rw [resOddCount_succ_left, oddCount_succ_left, hpar, hcnt1]

/-- **Exact `h'`-Independent Residual Ancestor Characterization (`W1735` §4).**
For any `y₀` with `2 ^ h' ∣ (y₀ + 1)` and `y_{h'} = unitStep^[h'] y₀`, an ancestor candidate
`(u, f, b)` belongs to the `k = h' + t` ancestor slice of `y_{h'}` under the base pricing equation
`3 ^ t * u + b = 2 ^ (f + t) * (y₀ + 1)` if and only if `u > 0`, `b` is a valid `U_{3^t}` residual
at even-count `f`, and `od(b) ≤ h' + t`. -/
theorem ancestor_pricing_characterization {y₀ h' : ℕ} (hdvd : 2 ^ h' ∣ (y₀ + 1))
    (t f u b : ℕ) :
    (0 < u ∧ 3 ^ t * u + b = 2 ^ (f + t) * (y₀ + 1) ∧
        ∃ od ≤ h' + t, IsValidResidual (3 ^ t) b f od) ↔
      (IsAncestorAt (unitStep^[h'] y₀) (h' + t) f u ∧
        3 ^ t * u + b = 2 ^ (f + t) * (y₀ + 1)) := by
  constructor
  · rintro ⟨hu, hprice, od, hod, hval⟩
    have hprice_h :
        3 ^ (h' + t) * u + 3 ^ h' * b =
          2 ^ ((h' + t) + f) * 3 ^ 0 * (unitStep^[h'] y₀ + 1) := by
      have hp := (pricing_equation_iff hdvd t f u b).mp hprice
      simpa [show f + h' + t = (h' + t) + f by omega] using hp
    obtain ⟨hge, harr, hcnt⟩ := validResidual_padded hval hod
    obtain ⟨hodc_eq, hfin⟩ :=
      pricing_forward_sync ((h' + t) + f) u b 0 (fun i hi => hge i (Nat.le_of_lt hi)) hprice_h
    have hodc : oddCount u ((h' + t) + f) = h' + t := hodc_eq.trans hcnt
    rw [harr, zero_add, hodc] at hfin
    have hpos_k : 0 < 3 ^ (h' + t) := Nat.pos_of_ne_zero (pow_ne_zero (h' + t) (by norm_num))
    have hy_eq : Collatz.T₁^[(h' + t) + f] u = unitStep^[h'] y₀ := by
      have hmul : 3 ^ (h' + t) * (Collatz.T₁^[(h' + t) + f] u + 1) =
          3 ^ (h' + t) * (unitStep^[h'] y₀ + 1) := by
        calc 3 ^ (h' + t) * (Collatz.T₁^[(h' + t) + f] u + 1)
            = 3 ^ (h' + t) * Collatz.T₁^[(h' + t) + f] u + 3 ^ h' * 3 ^ t := by
                rw [pow_add]; ring
          _ = 3 ^ (h' + t) * (unitStep^[h'] y₀ + 1) := hfin
      have := Nat.eq_of_mul_eq_mul_left hpos_k hmul
      omega
    exact ⟨⟨hu, hy_eq, hodc⟩, hprice⟩
  · rintro ⟨⟨hu, hy_eq, hodc⟩, hprice⟩
    refine ⟨hu, hprice, ?_⟩
    have hprice_h :
        3 ^ (h' + t) * u + 3 ^ h' * b =
          2 ^ ((h' + t) + f) * 3 ^ 0 * (unitStep^[h'] y₀ + 1) := by
      have hp := (pricing_equation_iff hdvd t f u b).mp hprice
      simpa [show f + h' + t = (h' + t) + f by omega] using hp
    obtain ⟨hge, harr, hcnt⟩ :=
      pricing_converse_sync ((h' + t) + f) u b 0 hy_eq (by omega) hprice_h
    have hrc : resOddCount (3 ^ t) b ((h' + t) + f) = h' + t := hcnt.trans hodc
    obtain ⟨od, hod, hval⟩ :=
      extract_validResidual_of_padded (odd_pow_three t) ((h' + t) + f) b harr hge
    rw [hrc] at hod
    rw [hrc, show (h' + t) + f - (h' + t) = f by omega] at hval
    exact ⟨od, hod, hval⟩

/-!
====================================================================================================
## Part 2 — Backward `U_{3^t}` Tree & Universal Ultrametric Law `maxOd t f = maxOd 0 f + t`
====================================================================================================
-/

/-- Backward `U_{3^t}` predecessor tree tracking excess `d = b - 3 ^ t > 0`, even-departure count
`ev ≥ 1`, and odd-departure count `od`:
* `root`: `d = 3 ^ t` (`b = 2 * 3 ^ t`), `ev = 1`, `od = 0`;
* `even`: `d' = 2 * d + 3 ^ t` (`b' = 2 * b`), `ev' = ev + 1`, `od' = od`;
* `odd` (when `3 ∣ d`): `d' = 2 * (d / 3)` (`b' = 3 ^ t + 2 * (d / 3)`), `ev' = ev`, `od' = od + 1`. -/
inductive BackTree (t : ℕ) : ℕ → ℕ → ℕ → Prop
  | root : BackTree t (3 ^ t) 1 0
  | even {d ev od : ℕ} : BackTree t d ev od → BackTree t (2 * d + 3 ^ t) (ev + 1) od
  | odd {d ev od : ℕ} : BackTree t d ev od → 3 ∣ d → BackTree t (2 * (d / 3)) ev (od + 1)

/-- For fixed `(m, b)`, first-arrival counts `(ev, od)` in `IsValidResidual m b ev od` are unique. -/
theorem isValidResidual_uniqueness {m b ev₁ od₁ ev₂ od₂ : ℕ}
    (h₁ : IsValidResidual m b ev₁ od₁) (h₂ : IsValidResidual m b ev₂ od₂) :
    ev₁ = ev₂ ∧ od₁ = od₂ := by
  rcases h₁ with ⟨ha₁, hgt₁, hc₁⟩
  rcases h₂ with ⟨ha₂, hgt₂, hc₂⟩
  have hsum : ev₁ + od₁ = ev₂ + od₂ := by
    rcases lt_trichotomy (ev₁ + od₁) (ev₂ + od₂) with hlt | heq | hgt
    · exfalso; have := hgt₂ (ev₁ + od₁) hlt; omega
    · exact heq
    · exfalso; have := hgt₁ (ev₂ + od₂) hgt; omega
  have hod : od₁ = od₂ := by rw [← hc₁, hsum, hc₂]
  exact ⟨by omega, hod⟩

/-- At `ev = 0`, the unique valid `U_{3^t}` residual is `(b = 3 ^ t, od = 0)`. -/
theorem isValidResidual_zero_ev_iff (t b od : ℕ) :
    IsValidResidual (3 ^ t) b 0 od ↔ b = 3 ^ t ∧ od = 0 := by
  constructor
  · rintro ⟨harr, hgt, hodc⟩
    cases od with
    | zero =>
      simp at harr
      exact ⟨harr, rfl⟩
    | succ od =>
      exfalso
      have hstrict : ∀ k ≤ od + 1, 3 ^ t < (resStep (3 ^ t))^[k] b := by
        intro k hk
        induction k with
        | zero => exact hgt 0 (by omega)
        | succ k ih =>
          have hk_lt : k < 0 + (od + 1) := by omega
          have hprev : 3 ^ t < (resStep (3 ^ t))^[k] b := ih (by omega)
          have hpar_all : resOddCount (3 ^ t) b (0 + (od + 1)) = 0 + (od + 1) := by
            omega
          have hmod1 : (resStep (3 ^ t))^[k] b % 2 = 1 := by
            by_contra hne
            have h0 : (resStep (3 ^ t))^[k] b % 2 = 0 := by omega
            have hsplit : 0 + (od + 1) = k + ((od - k) + 1) := by omega
            rw [hsplit, resOddCount_add, resOddCount_succ_left, h0, zero_add] at hpar_all
            have h1 := resOddCount_le (3 ^ t) b k
            have h2 := resOddCount_le (3 ^ t) (resStep (3 ^ t) ((resStep (3 ^ t))^[k] b)) (od - k)
            omega
          rw [Function.iterate_succ_apply', resStep_odd hmod1]
          have hm_odd : (3 ^ t) % 2 = 1 := odd_pow_three t
          omega
      have := hstrict (od + 1) le_rfl
      simp only [zero_add] at harr
      omega
  · rintro ⟨rfl, rfl⟩
    simp [IsValidResidual, resOddCount]

private lemma backTree_pos_and_ev {t d ev od : ℕ} (h : BackTree t d ev od) :
    0 < d ∧ 1 ≤ ev := by
  induction h with
  | root =>
    exact ⟨Nat.pos_of_ne_zero (pow_ne_zero t (by norm_num)), le_rfl⟩
  | even _ ih =>
    rcases ih with ⟨hd, hev⟩
    have hm : 0 < 3 ^ t := Nat.pos_of_ne_zero (pow_ne_zero t (by norm_num))
    exact ⟨by omega, by omega⟩
  | odd _ hdvd ih =>
    rcases hdvd with ⟨q, hq⟩
    have hq_pos : 0 < q := by omega
    have hdiv : (3 * q) / 3 = q := Nat.mul_div_cancel_left q (by norm_num)
    rw [hq, hdiv]
    exact ⟨by omega, ih.2⟩

/-- **Backward-Tree / Forward-`U_{3^t}` Equivalence.**
`BackTree t d ev od` holds if and only if `0 < d`, `1 ≤ ev`, and `b = 3 ^ t + d` is a valid
`U_{3^t}` residual at `(ev, od)`. -/
theorem backTree_iff_isValidResidual (t d ev od : ℕ) :
    BackTree t d ev od ↔ 0 < d ∧ 1 ≤ ev ∧ IsValidResidual (3 ^ t) (3 ^ t + d) ev od := by
  constructor
  · intro h
    induction h with
    | root =>
      have hm_pos : 0 < 3 ^ t := Nat.pos_of_ne_zero (pow_ne_zero t (by norm_num))
      refine ⟨hm_pos, le_rfl, ?_, ?_, ?_⟩
      · have hev : (3 ^ t + 3 ^ t) % 2 = 0 := by omega
        simp only [add_zero, Function.iterate_one, resStep_even hev]
        omega
      · intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        simp [hm_pos]
      · have hev : (3 ^ t + 3 ^ t) % 2 = 0 := by omega
        simp [resOddCount, hev]
    | @even d ev od _ ih =>
      rcases ih with ⟨hd_pos, hev_ge, ha, hgt, hc⟩
      have hm_pos : 0 < 3 ^ t := Nat.pos_of_ne_zero (pow_ne_zero t (by norm_num))
      have hb' : 3 ^ t + (2 * d + 3 ^ t) = 2 * (3 ^ t + d) := by ring
      have hb'_ev : (2 * (3 ^ t + d)) % 2 = 0 := by omega
      have hstep : resStep (3 ^ t) (3 ^ t + (2 * d + 3 ^ t)) = 3 ^ t + d := by
        rw [hb', resStep_even hb'_ev]
        exact Nat.mul_div_cancel_left _ (by norm_num)
      refine ⟨by omega, by omega, ?_, ?_, ?_⟩
      · rw [show (ev + 1) + od = (ev + od) + 1 by omega, Function.iterate_succ_apply, hstep]
        exact ha
      · intro i hi
        cases i with
        | zero => simp only [Function.iterate_zero, id_eq]; omega
        | succ i =>
          rw [Function.iterate_succ_apply, hstep]
          exact hgt i (by omega)
      · rw [show (ev + 1) + od = (ev + od) + 1 by omega, resOddCount_succ_left, hstep,
          hb', hb'_ev, zero_add]
        exact hc
    | @odd d ev od _ hdvd ih =>
      rcases ih with ⟨hd_pos, hev_ge, ha, hgt, hc⟩
      rcases hdvd with ⟨q, rfl⟩
      have hq_pos : 0 < q := by omega
      have hdiv : (3 * q) / 3 = q := Nat.mul_div_cancel_left q (by norm_num)
      rw [hdiv]
      have hm_odd : (3 ^ t) % 2 = 1 := odd_pow_three t
      have hb'_odd : (3 ^ t + 2 * q) % 2 = 1 := by omega
      have hstep : resStep (3 ^ t) (3 ^ t + 2 * q) = 3 ^ t + 3 * q := by
        rw [resStep_odd hb'_odd]
        omega
      refine ⟨by omega, hev_ge, ?_, ?_, ?_⟩
      · rw [show ev + (od + 1) = (ev + od) + 1 by omega, Function.iterate_succ_apply, hstep]
        exact ha
      · intro i hi
        cases i with
        | zero => simp only [Function.iterate_zero, id_eq]; omega
        | succ i =>
          rw [Function.iterate_succ_apply, hstep]
          exact hgt i (by omega)
      · rw [show ev + (od + 1) = (ev + od) + 1 by omega, resOddCount_succ_left, hstep,
          hb'_odd, hc]
        omega
  · suffices ∀ N d ev od : ℕ, ev + od = N → 0 < d → 1 ≤ ev →
        IsValidResidual (3 ^ t) (3 ^ t + d) ev od → BackTree t d ev od by
      rintro ⟨hd, hev, hval⟩
      exact this (ev + od) d ev od rfl hd hev hval
    intro N
    induction N with
    | zero =>
      intro d ev od hsum _ hev _
      omega
    | succ N ih =>
      intro d ev od hsum hd_pos hev hval
      rcases hval with ⟨ha, hgt, hc⟩
      rw [hsum] at ha hgt hc
      cases N with
      | zero =>
        have hev1 : ev = 1 := by omega
        have hod0 : od = 0 := by omega
        subst hev1 hod0
        simp only [zero_add, Function.iterate_one, resOddCount, Finset.range_one,
          Finset.sum_singleton, Function.iterate_zero, id_eq] at ha hc
        rw [resStep_even hc] at ha
        have hd_eq : d = 3 ^ t := by omega
        subst hd_eq
        exact BackTree.root
      | succ N =>
        let b₁ := resStep (3 ^ t) (3 ^ t + d)
        have hb₁_gt : 3 ^ t < b₁ := by
          simpa [b₁, Function.iterate_one] using hgt 1 (by omega)
        let d₁ := b₁ - 3 ^ t
        have hd₁_pos : 0 < d₁ := by omega
        have hb₁_eq : b₁ = 3 ^ t + d₁ := by omega
        rcases Nat.mod_two_eq_zero_or_one (3 ^ t + d) with hpar | hpar
        · have hb₁_val : b₁ = (3 ^ t + d) / 2 := resStep_even hpar
          have hd_eq : d = 2 * d₁ + 3 ^ t := by omega
          have hc1 : resOddCount (3 ^ t) (3 ^ t + d₁) (N + 1) = od := by
            rw [resOddCount_succ_left, hpar, zero_add] at hc
            simpa [b₁, hb₁_eq] using hc
          have hval₁ : IsValidResidual (3 ^ t) (3 ^ t + d₁) (ev - 1) od := by
            have hsum1 : (ev - 1) + od = N + 1 := by omega
            refine ⟨?_, ?_, ?_⟩
            · rw [hsum1, ← hb₁_eq]
              simpa [b₁, Function.iterate_succ_apply] using ha
            · intro i hi
              rw [← hb₁_eq]
              have := hgt (i + 1) (by omega)
              simpa [b₁, Function.iterate_succ_apply] using this
            · rw [hsum1]
              exact hc1
          have hev2 : 1 ≤ ev - 1 := by
            by_contra hlt
            have hev_z : ev - 1 = 0 := by omega
            rw [hev_z] at hval₁
            have h0 := (isValidResidual_zero_ev_iff t (3 ^ t + d₁) od).mp hval₁
            omega
          have hbt1 : BackTree t d₁ (ev - 1) od :=
            ih d₁ (ev - 1) od (by omega) hd₁_pos hev2 hval₁
          rw [hd_eq, show ev = (ev - 1) + 1 by omega]
          exact hbt1.even
        · have hm_odd : (3 ^ t) % 2 = 1 := odd_pow_three t
          have hb₁_val : b₁ = (3 * (3 ^ t + d) - 3 ^ t) / 2 := resStep_odd hpar
          have hrel : 3 * d = 2 * d₁ := by omega
          have hdvd3 : 3 ∣ d₁ := by
            have h3 : 3 ∣ 2 * d₁ := ⟨d, hrel.symm⟩
            exact (by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left h3
          have hd_eq : d = 2 * (d₁ / 3) := by omega
          have hod1 : 1 ≤ od := by
            rw [resOddCount_succ_left, hpar] at hc
            omega
          have hc1 : resOddCount (3 ^ t) (3 ^ t + d₁) (N + 1) = od - 1 := by
            rw [resOddCount_succ_left, hpar] at hc
            change 1 + resOddCount (3 ^ t) b₁ (N + 1) = od at hc
            have : resOddCount (3 ^ t) b₁ (N + 1) = od - 1 := by omega
            simpa [hb₁_eq] using this
          have hval₁ : IsValidResidual (3 ^ t) (3 ^ t + d₁) ev (od - 1) := by
            have hsum1 : ev + (od - 1) = N + 1 := by omega
            refine ⟨?_, ?_, ?_⟩
            · rw [hsum1, ← hb₁_eq]
              simpa [b₁, Function.iterate_succ_apply] using ha
            · intro i hi
              rw [← hb₁_eq]
              have := hgt (i + 1) (by omega)
              simpa [b₁, Function.iterate_succ_apply] using this
            · rw [hsum1]
              exact hc1
          have hbt1 : BackTree t d₁ ev (od - 1) :=
            ih d₁ ev (od - 1) (by omega) hd₁_pos hev hval₁
          rw [hd_eq, show od = (od - 1) + 1 by omega]
          exact hbt1.odd hdvd3

/-- Corollary phrasing `IsValidResidual (3 ^ t) b ev od` for `1 ≤ ev` directly in terms of `b - 3 ^ t`. -/
theorem isValidResidual_pos_ev_iff {t b ev od : ℕ} (hev : 1 ≤ ev) :
    IsValidResidual (3 ^ t) b ev od ↔ 3 ^ t < b ∧ BackTree t (b - 3 ^ t) ev od := by
  constructor
  · intro hval
    have hgt0 : 3 ^ t < b := by
      simpa using hval.2.1 0 (by omega)
    refine ⟨hgt0, ?_⟩
    rw [backTree_iff_isValidResidual]
    refine ⟨by omega, hev, ?_⟩
    simpa [Nat.add_sub_of_le (Nat.le_of_lt hgt0)] using hval
  · rintro ⟨hgt0, hbt⟩
    have h := (backTree_iff_isValidResidual t (b - 3 ^ t) ev od).mp hbt
    simpa [Nat.add_sub_of_le (Nat.le_of_lt hgt0)] using h.2.2

/-- Every valid `U_{3^t}` residual at even-count `ev` satisfies `3 ^ t ≤ b ≤ 2 ^ ev * 3 ^ t`. -/
theorem isValidResidual_bounds {t b ev od : ℕ} (h : IsValidResidual (3 ^ t) b ev od) :
    3 ^ t ≤ b ∧ b ≤ 2 ^ ev * 3 ^ t := by
  cases ev with
  | zero =>
    obtain ⟨rfl, _⟩ := (isValidResidual_zero_ev_iff t b od).mp h
    simp
  | succ ev =>
    obtain ⟨hgt, hbt⟩ := (isValidResidual_pos_ev_iff (by omega : 1 ≤ ev + 1)).mp h
    refine ⟨Nat.le_of_lt hgt, ?_⟩
    have hd_bound : ∀ {d f o : ℕ}, BackTree t d f o → 3 ^ t + d ≤ 2 ^ f * 3 ^ t := by
      intro d f o htree
      induction htree with
      | root => rw [pow_one]; ring_nf; exact le_rfl
      | @even d' f' _ _ ih =>
        calc 3 ^ t + (2 * d' + 3 ^ t) = 2 * (3 ^ t + d') := by ring
          _ ≤ 2 * (2 ^ f' * 3 ^ t) := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (f' + 1) * 3 ^ t := by rw [pow_succ]; ring
      | @odd d' f' _ hprev _ ih =>
        have hpos := (backTree_pos_and_ev hprev).1
        have hlt : 2 * (d' / 3) ≤ d' := by omega
        exact le_trans (Nat.add_le_add_left hlt _) ih
    have := hd_bound hbt
    rwa [Nat.add_sub_of_le (Nat.le_of_lt hgt)] at this

/-- Computable chain of consecutive backward odd steps (`d ↦ 2 * (d / 3)`, `od ↦ od + 1` while `3 ∣ d`). -/
def oddChain : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, d, od => [(d, od)]
  | fuel + 1, d, od =>
      (d, od) :: (if d % 3 = 0 then oddChain fuel (2 * (d / 3)) (od + 1) else [])

/-- Computable enumeration of all `(d, od)` nodes of `BackTree t` at even-departure count `f`. -/
def backNodesAt (t : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | 1 => oddChain (3 ^ t) (3 ^ t) 0
  | f + 2 =>
      (backNodesAt t (f + 1)).flatMap fun p =>
        let d' := 2 * p.1 + 3 ^ t
        oddChain d' d' p.2

private inductive OddReach : ℕ → ℕ → ℕ → ℕ → Prop
  | refl (d od : ℕ) : OddReach d od d od
  | step {d₀ od₀ d₁ od₁ : ℕ} :
      3 ∣ d₀ → OddReach (2 * (d₀ / 3)) (od₀ + 1) d₁ od₁ → OddReach d₀ od₀ d₁ od₁

private lemma oddReach_snoc {d₀ od₀ d₁ od₁ : ℕ} (h : OddReach d₀ od₀ d₁ od₁) (hdvd : 3 ∣ d₁) :
    OddReach d₀ od₀ (2 * (d₁ / 3)) (od₁ + 1) := by
  induction h with
  | refl => exact OddReach.step hdvd (OddReach.refl _ _)
  | step hd₀ _ ih => exact OddReach.step hd₀ (ih hdvd)

private lemma backTree_of_oddReach {t f d₀ od₀ d₁ od₁ : ℕ}
    (hbt : BackTree t d₀ f od₀) (hor : OddReach d₀ od₀ d₁ od₁) :
    BackTree t d₁ f od₁ := by
  induction hor with
  | refl => exact hbt
  | step hdvd _ ih => exact ih (hbt.odd hdvd)

private lemma mem_oddChain_iff :
    ∀ {fuel d₀ od₀ d od : ℕ}, 0 < d₀ → d₀ ≤ fuel →
      ((d, od) ∈ oddChain fuel d₀ od₀ ↔ OddReach d₀ od₀ d od) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d₀ _ _ _ hpos hle
    omega
  | succ fuel ih =>
    intro d₀ od₀ d od hpos hle
    unfold oddChain
    by_cases hmod : d₀ % 3 = 0
    · have hdvd : 3 ∣ d₀ := Nat.dvd_of_mod_eq_zero hmod
      have hpos' : 0 < 2 * (d₀ / 3) := by omega
      have hle' : 2 * (d₀ / 3) ≤ fuel := by omega
      rw [if_pos hmod, List.mem_cons, ih hpos' hle']
      constructor
      · rintro (heq | htail)
        · cases heq; exact OddReach.refl _ _
        · exact OddReach.step hdvd htail
      · intro hor
        cases hor with
        | refl => exact Or.inl rfl
        | step _ htail => exact Or.inr htail
    · rw [if_neg hmod, List.mem_singleton]
      constructor
      · intro heq
        cases heq
        exact OddReach.refl _ _
      · intro hor
        cases hor with
        | refl => rfl
        | step hdvd _ =>
          exfalso
          exact hmod (Nat.mod_eq_zero_of_dvd hdvd)

private lemma backTree_layer_decomp {t d f od : ℕ} (h : BackTree t d f od) :
    (f = 1 ∧ OddReach (3 ^ t) 0 d od) ∨
      (∃ f' d₀ od₀, f = f' + 1 ∧ BackTree t d₀ f' od₀ ∧
        OddReach (2 * d₀ + 3 ^ t) od₀ d od) := by
  induction h with
  | root => exact Or.inl ⟨rfl, OddReach.refl _ _⟩
  | even hprev _ =>
    exact Or.inr ⟨_, _, _, rfl, hprev, OddReach.refl _ _⟩
  | odd _ hdvd ih =>
    rcases ih with ⟨hf1, hor⟩ | ⟨f', d₀, od₀, hfeq, hprev, hor⟩
    · exact Or.inl ⟨hf1, oddReach_snoc hor hdvd⟩
    · exact Or.inr ⟨f', d₀, od₀, hfeq, hprev, oddReach_snoc hor hdvd⟩

/-- Exact soundness and completeness of the executable layer enumerator `backNodesAt t f`. -/
theorem mem_backNodesAt_iff (t f d od : ℕ) :
    (d, od) ∈ backNodesAt t f ↔ BackTree t d f od := by
  induction f generalizing d od with
  | zero =>
    simp only [backNodesAt, List.not_mem_nil, false_iff]
    intro h
    have := (backTree_pos_and_ev h).2
    omega
  | succ f ih =>
    cases f with
    | zero =>
      simp only [backNodesAt]
      have hm_pos : 0 < 3 ^ t := Nat.pos_of_ne_zero (pow_ne_zero t (by norm_num))
      rw [mem_oddChain_iff hm_pos le_rfl]
      constructor
      · exact backTree_of_oddReach BackTree.root
      · intro hbt
        rcases backTree_layer_decomp hbt with ⟨_, hor⟩ | ⟨f', _, _, hfeq, hprev, _⟩
        · exact hor
        · have := (backTree_pos_and_ev hprev).2
          omega
    | succ f =>
      simp only [backNodesAt, List.mem_flatMap, Prod.exists]
      have hm_pos : 0 < 3 ^ t := Nat.pos_of_ne_zero (pow_ne_zero t (by norm_num))
      constructor
      · rintro ⟨d₀, od₀, hmem, hchain⟩
        have hbt₀ : BackTree t d₀ (f + 1) od₀ := (ih d₀ od₀).mp hmem
        have hor : OddReach (2 * d₀ + 3 ^ t) od₀ d od :=
          (mem_oddChain_iff (by omega) le_rfl).mp hchain
        exact backTree_of_oddReach hbt₀.even hor
      · intro hbt
        rcases backTree_layer_decomp hbt with ⟨hf1, _⟩ | ⟨f', d₀, od₀, hfeq, hprev, hor⟩
        · omega
        · have hf' : f' = f + 1 := by omega
          subst hf'
          refine ⟨d₀, od₀, (ih d₀ od₀).mpr hprev, ?_⟩
          exact (mem_oddChain_iff (by omega) le_rfl).mpr hor

/-- Maximum element of a list of natural numbers (returning `0` on `[]`). -/
def listMax : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (listMax xs)

/-- Maximum odd-departure count `maxOd t f` across all valid `U_{3^t}` residuals at even-count `f`. -/
def maxOd (t f : ℕ) : ℕ :=
  listMax ((backNodesAt t f).map Prod.snd)

private lemma le_listMax_of_mem {x : ℕ} {L : List ℕ} (h : x ∈ L) : x ≤ listMax L := by
  induction L with
  | nil => cases h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

private lemma listMax_mem : ∀ {L : List ℕ}, L ≠ [] → listMax L ∈ L
  | [], h => absurd rfl h
  | [x], _ => by simp [listMax]
  | x :: y :: ys, _ => by
    unfold listMax
    rcases le_total x (listMax (y :: ys)) with hle | hle
    · rw [max_eq_right hle]
      exact List.mem_cons_of_mem x (listMax_mem (List.cons_ne_nil y ys))
    · rw [max_eq_left hle]
      exact List.mem_cons_self

private lemma exists_pure_even_backTree (t : ℕ) : ∀ {f : ℕ}, 1 ≤ f → ∃ d, BackTree t d f 0 := by
  intro f hf
  induction f with
  | zero => omega
  | succ f ih =>
    cases f with
    | zero => exact ⟨3 ^ t, BackTree.root⟩
    | succ f =>
      obtain ⟨d, hd⟩ := ih (by omega)
      exact ⟨2 * d + 3 ^ t, hd.even⟩

private lemma backTree_od_le_maxOd {t d f od : ℕ} (h : BackTree t d f od) :
    od ≤ maxOd t f := by
  unfold maxOd
  apply le_listMax_of_mem
  exact List.mem_map_of_mem ((mem_backNodesAt_iff t f d od).mpr h)

/-- Every valid `U_{3^t}` residual `(b, f, od)` satisfies `od ≤ maxOd t f`. -/
theorem isValidResidual_od_le_maxOd {t b f od : ℕ} (h : IsValidResidual (3 ^ t) b f od) :
    od ≤ maxOd t f := by
  cases f with
  | zero =>
    obtain ⟨_, rfl⟩ := (isValidResidual_zero_ev_iff t b od).mp h
    exact Nat.zero_le _
  | succ f =>
    obtain ⟨_, hbt⟩ := (isValidResidual_pos_ev_iff (by omega : 1 ≤ f + 1)).mp h
    exact backTree_od_le_maxOd hbt

private lemma exists_backTree_maxOd (t : ℕ) {f : ℕ} (hf : 1 ≤ f) :
    ∃ d, BackTree t d f (maxOd t f) := by
  obtain ⟨d₀, hd₀⟩ := exists_pure_even_backTree t hf
  have hne : (backNodesAt t f).map Prod.snd ≠ [] := by
    intro hemp
    have : (0 : ℕ) ∈ (backNodesAt t f).map Prod.snd :=
      List.mem_map_of_mem ((mem_backNodesAt_iff t f d₀ 0).mpr hd₀)
    rw [hemp] at this
    cases this
  have hmem : maxOd t f ∈ (backNodesAt t f).map Prod.snd := listMax_mem hne
  rcases List.mem_map.mp hmem with ⟨⟨d, od⟩, hnode, hsnd⟩
  dsimp at hsnd
  rw [← hsnd]
  exact ⟨d, (mem_backNodesAt_iff t f d od).mp hnode⟩

/-- For every `t, f : ℕ`, `maxOd t f` is attained by a valid `U_{3^t}` residual. -/
theorem exists_isValidResidual_maxOd (t f : ℕ) :
    ∃ b, IsValidResidual (3 ^ t) b f (maxOd t f) := by
  cases f with
  | zero =>
    refine ⟨3 ^ t, ?_⟩
    simp [maxOd, backNodesAt, listMax, IsValidResidual, resOddCount]
  | succ f =>
    obtain ⟨d, hd⟩ := exists_backTree_maxOd t (by omega : 1 ≤ f + 1)
    exact ⟨3 ^ t + d, ((backTree_iff_isValidResidual t d (f + 1) _).mp hd).2.2⟩

/-- `maxOd t f` is monotone nondecreasing in the even-departure count `f`. -/
theorem maxOd_mono_f (t : ℕ) {f₁ f₂ : ℕ} (hf : f₁ ≤ f₂) :
    maxOd t f₁ ≤ maxOd t f₂ := by
  have hstep : ∀ f, maxOd t f ≤ maxOd t (f + 1) := by
    intro f
    cases f with
    | zero =>
      simp [maxOd, backNodesAt, listMax]
    | succ f =>
      obtain ⟨d, hd⟩ := exists_backTree_maxOd t (by omega : 1 ≤ f + 1)
      exact backTree_od_le_maxOd hd.even
  obtain ⟨k, rfl⟩ : ∃ k, f₂ = f₁ + k := ⟨f₂ - f₁, by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc]
    exact le_trans (ih (by omega)) (hstep (f₁ + k))

/-- **Ultrametric 3-Adic Valuation Preservation on Backward Even Steps (`v₃(d) < t`).**
Whenever `0 < d` and `padicValNat 3 d < t`, `padicValNat 3 (2 * d + 3 ^ t) = padicValNat 3 d`. -/
theorem padicValNat_three_two_mul_add_pow {d t : ℕ} (hd : 0 < d) (hlt : padicValNat 3 d < t) :
    padicValNat 3 (2 * d + 3 ^ t) = padicValNat 3 d := by
  set k := padicValNat 3 d
  have hk : 3 ^ k ∣ d ∧ ¬ 3 ^ (k + 1) ∣ d :=
    (FourLagCoverage.padicValNat_eq_iff (by norm_num) (by omega)).mp rfl
  have hkt : 3 ^ k ∣ 3 ^ t := Nat.pow_dvd_pow 3 (by omega)
  have hk1t : 3 ^ (k + 1) ∣ 3 ^ t := Nat.pow_dvd_pow 3 (by omega)
  have h2d_ne : 2 * d + 3 ^ t ≠ 0 :=
    Nat.ne_of_gt (Nat.add_pos_left (Nat.mul_pos (by norm_num) hd) _)
  rw [FourLagCoverage.padicValNat_eq_iff (by norm_num) h2d_ne]
  refine ⟨dvd_add (dvd_mul_of_dvd_right hk.1 2) hkt, ?_⟩
  intro hsum
  rcases hsum with ⟨q₁, hq₁⟩
  rcases hk1t with ⟨q₂, hq₂⟩
  have hpos_k1 : 0 < 3 ^ (k + 1) := Nat.pos_of_ne_zero (pow_ne_zero (k + 1) (by norm_num))
  have hq_le : q₂ ≤ q₁ := by
    have : 3 ^ (k + 1) * q₂ ≤ 3 ^ (k + 1) * q₁ := by omega
    exact Nat.le_of_mul_le_mul_left this hpos_k1
  have h2d : 3 ^ (k + 1) ∣ 2 * d := by
    refine ⟨q₁ - q₂, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  have hcop : Nat.Coprime (3 ^ (k + 1)) 2 := Nat.Coprime.pow_left (k + 1) (by decide)
  exact hk.2 (hcop.dvd_of_dvd_mul_left h2d)

/-- **3-Adic Valuation Unit Drop on Backward Odd Steps (`3 ∣ d`).**
Whenever `0 < d` and `3 ∣ d`, `padicValNat 3 (2 * (d / 3)) = padicValNat 3 d - 1`. -/
theorem padicValNat_three_two_mul_div_three {d : ℕ} (hd : 0 < d) (hdvd : 3 ∣ d) :
    padicValNat 3 (2 * (d / 3)) = padicValNat 3 d - 1 := by
  have hval_pos : 1 ≤ padicValNat 3 d := by
    by_contra h0
    have hz : padicValNat 3 d = 0 := by omega
    have hnd := FourLagCoverage.not_pow_succ_padicValNat_dvd (p := 3) (n := d) (by norm_num) (by omega)
    rw [hz, zero_add, pow_one] at hnd
    exact hnd hdvd
  set k := padicValNat 3 d - 1
  have hk_eq : padicValNat 3 d = k + 1 := by omega
  have hk : 3 ^ (k + 1) ∣ d ∧ ¬ 3 ^ (k + 2) ∣ d :=
    (FourLagCoverage.padicValNat_eq_iff (by norm_num) (by omega)).mp hk_eq
  have hd_eq : 3 * (d / 3) = d := Nat.mul_div_cancel' hdvd
  have hq_pos : 0 < d / 3 := by omega
  rw [FourLagCoverage.padicValNat_eq_iff (by norm_num) (by omega)]
  refine ⟨?_, ?_⟩
  · rcases hk.1 with ⟨c, hc⟩
    have hmul : 3 * (d / 3) = 3 * (3 ^ k * c) := by
      rw [hd_eq, hc, pow_succ]
      ring
    have hdiv_dvd : 3 ^ k ∣ d / 3 := ⟨c, Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 3) hmul⟩
    exact dvd_mul_of_dvd_right hdiv_dvd 2
  · intro h2dvd
    have hcop : Nat.Coprime (3 ^ (k + 1)) 2 := Nat.Coprime.pow_left (k + 1) (by decide)
    rcases hcop.dvd_of_dvd_mul_left h2dvd with ⟨c, hc⟩
    apply hk.2
    refine ⟨c, ?_⟩
    calc d = 3 * (d / 3) := hd_eq.symm
      _ = 3 * (3 ^ (k + 1) * c) := by rw [hc]
      _ = 3 ^ (k + 2) * c := by rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]; ring

private lemma padicValNat_three_two_mul_mul_pow {c m : ℕ} (hc0 : 0 < c) (hc3 : ¬ 3 ∣ c) :
    padicValNat 3 (2 * c * 3 ^ m) = m := by
  have hm_pos : 0 < 3 ^ m := Nat.pos_of_ne_zero (pow_ne_zero m (by norm_num))
  have hprod_pos : 0 < 2 * c * 3 ^ m := Nat.mul_pos (by omega) hm_pos
  rw [FourLagCoverage.padicValNat_eq_iff (by norm_num) (by omega)]
  refine ⟨dvd_mul_left (3 ^ m) (2 * c), ?_⟩
  rintro ⟨q, hq⟩
  have hmul : 3 ^ m * (2 * c) = 3 ^ m * (3 * q) := by
    calc 3 ^ m * (2 * c) = 2 * c * 3 ^ m := by ring
      _ = 3 ^ (m + 1) * q := hq
      _ = 3 ^ m * (3 * q) := by rw [pow_succ]; ring
  have h2c : 3 ∣ 2 * c := ⟨q, Nat.eq_of_mul_eq_mul_left hm_pos hmul⟩
  exact hc3 ((by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left h2c)

/-- **Universal Ultrametric Dichotomy on `BackTree t`.**
Every node `(d, f, od)` of `BackTree t` either:
1. still satisfies `3 ^ t ∣ d` (`d = c * 3 ^ t`) with `(c, f, od)` in the base `t = 0` tree
   `BackTree 0`, or
2. has exited `3 ^ t ∣ d` (`padicValNat 3 d < t`) and obeys the ultrametric budget invariant
   `od + padicValNat 3 d ≤ maxOd 0 f + t`. -/
theorem backTree_ultrametric_dichotomy {t d f od : ℕ} (h : BackTree t d f od) :
    (∃ c, d = c * 3 ^ t ∧ BackTree 0 c f od) ∨
      (padicValNat 3 d < t ∧ od + padicValNat 3 d ≤ maxOd 0 f + t) := by
  induction h with
  | root =>
    exact Or.inl ⟨1, by simp, BackTree.root⟩
  | @even d f od hprev ih =>
    rcases ih with ⟨c, rfl, hc⟩ | ⟨hlt, hbud⟩
    · refine Or.inl ⟨2 * c + 1, by ring, ?_⟩
      simpa using hc.even
    · refine Or.inr ⟨?_, ?_⟩
      · rw [padicValNat_three_two_mul_add_pow (backTree_pos_and_ev hprev).1 hlt]
        exact hlt
      · rw [padicValNat_three_two_mul_add_pow (backTree_pos_and_ev hprev).1 hlt]
        have hmono : maxOd 0 f ≤ maxOd 0 (f + 1) := maxOd_mono_f 0 (Nat.le_succ f)
        omega
  | @odd d f od hprev hdvd ih =>
    rcases ih with ⟨c, rfl, hc⟩ | ⟨hlt, hbud⟩
    · by_cases hc3 : 3 ∣ c
      · rcases hc3 with ⟨q, rfl⟩
        have hdiv1 : (3 * q * 3 ^ t) / 3 = q * 3 ^ t := by
          rw [show 3 * q * 3 ^ t = 3 * (q * 3 ^ t) by ring]
          exact Nat.mul_div_cancel_left _ (by norm_num)
        have hdiv2 : (3 * q) / 3 = q := Nat.mul_div_cancel_left _ (by norm_num)
        refine Or.inl ⟨2 * q, by rw [hdiv1]; ring, ?_⟩
        have hodd0 := hc.odd ⟨q, rfl⟩
        rwa [hdiv2] at hodd0
      · have ht_pos : 1 ≤ t := by
          by_contra ht0
          have htz : t = 0 := by omega
          subst htz
          simp at hdvd
          exact hc3 hdvd
        obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
        have hdiv : (c * 3 ^ (m + 1)) / 3 = c * 3 ^ m := by
          rw [pow_succ, show c * (3 ^ m * 3) = 3 * (c * 3 ^ m) by ring]
          exact Nat.mul_div_cancel_left _ (by norm_num)
        rw [hdiv, show 2 * (c * 3 ^ m) = 2 * c * 3 ^ m by ring]
        have hc_pos : 0 < c := (backTree_pos_and_ev hc).1
        have hval : padicValNat 3 (2 * c * 3 ^ m) = m :=
          padicValNat_three_two_mul_mul_pow hc_pos hc3
        have hod_le : od ≤ maxOd 0 f := backTree_od_le_maxOd hc
        refine Or.inr ⟨by omega, by omega⟩
    · have hd_pos : 0 < d := (backTree_pos_and_ev hprev).1
      have hval_pos : 1 ≤ padicValNat 3 d := by
        by_contra h0
        have hz : padicValNat 3 d = 0 := by omega
        have hnd :=
          FourLagCoverage.not_pow_succ_padicValNat_dvd (p := 3) (n := d) (by norm_num) (by omega)
        rw [hz, zero_add, pow_one] at hnd
        exact hnd hdvd
      have hdrop := padicValNat_three_two_mul_div_three hd_pos hdvd
      refine Or.inr ⟨by omega, by omega⟩

/-- Every valid `U_{3^t}` residual at even-count `f` satisfies `od ≤ maxOd 0 f + t` for all `t : ℕ`. -/
theorem isValidResidual_od_le_maxOd_zero_add {t b f od : ℕ}
    (h : IsValidResidual (3 ^ t) b f od) :
    od ≤ maxOd 0 f + t := by
  cases f with
  | zero =>
    obtain ⟨_, rfl⟩ := (isValidResidual_zero_ev_iff t b od).mp h
    exact Nat.zero_le _
  | succ f =>
    obtain ⟨_, hbt⟩ := (isValidResidual_pos_ev_iff (by omega : 1 ≤ f + 1)).mp h
    rcases backTree_ultrametric_dichotomy hbt with ⟨c, _, hc⟩ | ⟨_, hbud⟩
    · have := backTree_od_le_maxOd hc
      omega
    · omega

private lemma backTree_scale_pow_three (t : ℕ) {c f od : ℕ} (h : BackTree 0 c f od) :
    BackTree t (c * 3 ^ t) f od := by
  induction h with
  | root =>
    simpa using (BackTree.root : BackTree t (3 ^ t) 1 0)
  | @even c f od _ ih =>
    have heq : (2 * c + 3 ^ 0) * 3 ^ t = 2 * (c * 3 ^ t) + 3 ^ t := by simp; ring
    rw [heq]
    exact ih.even
  | @odd c f od _ hdvd ih =>
    rcases hdvd with ⟨q, rfl⟩
    have hdiv0 : (3 * q) / 3 = q := Nat.mul_div_cancel_left _ (by norm_num)
    have hdivt : (3 * q * 3 ^ t) / 3 = q * 3 ^ t := by
      rw [show 3 * q * 3 ^ t = 3 * (q * 3 ^ t) by ring]
      exact Nat.mul_div_cancel_left _ (by norm_num)
    have hdvd_t : 3 ∣ 3 * q * 3 ^ t := ⟨q * 3 ^ t, by ring⟩
    have hstep := ih.odd hdvd_t
    rw [hdivt, show 2 * (q * 3 ^ t) = (2 * q) * 3 ^ t by ring] at hstep
    rwa [hdiv0]

private lemma backTree_unwind_odd_steps {t : ℕ} :
    ∀ (k a f od : ℕ), BackTree t (a * 3 ^ k) f od → BackTree t (2 ^ k * a) f (od + k) := by
  intro k
  induction k with
  | zero =>
    intro a f od h
    simpa using h
  | succ k ih =>
    intro a f od h
    have hdvd : 3 ∣ a * 3 ^ (k + 1) := ⟨a * 3 ^ k, by rw [pow_succ]; ring⟩
    have hdiv : (a * 3 ^ (k + 1)) / 3 = a * 3 ^ k := by
      rw [pow_succ, show a * (3 ^ k * 3) = 3 * (a * 3 ^ k) by ring]
      exact Nat.mul_div_cancel_left _ (by norm_num)
    have h1 : BackTree t ((2 * a) * 3 ^ k) f (od + 1) := by
      have hodd := h.odd hdvd
      rw [hdiv, show 2 * (a * 3 ^ k) = (2 * a) * 3 ^ k by ring] at hodd
      exact hodd
    have h2 := ih (2 * a) f (od + 1) h1
    rw [show 2 ^ k * (2 * a) = 2 ^ (k + 1) * a by rw [pow_succ]; ring,
      show (od + 1) + k = od + (k + 1) by omega] at h2
    exact h2

/-- **Universal Ultrametric Odd-Departure Stabilization Law.**
For **every** `t : ℕ` and **every** `f ≥ 1`, `maxOd t f = maxOd 0 f + t`. -/
theorem maxOd_eq_maxOd_zero_add (t : ℕ) {f : ℕ} (hf : 1 ≤ f) :
    maxOd t f = maxOd 0 f + t := by
  apply le_antisymm
  · obtain ⟨b, hb⟩ := exists_isValidResidual_maxOd t f
    exact isValidResidual_od_le_maxOd_zero_add hb
  · obtain ⟨c, hc⟩ := exists_backTree_maxOd 0 hf
    have hscaled : BackTree t (c * 3 ^ t) f (maxOd 0 f) := backTree_scale_pow_three t hc
    have hunwound : BackTree t (2 ^ t * c) f (maxOd 0 f + t) :=
      backTree_unwind_odd_steps t c f (maxOd 0 f) hscaled
    exact backTree_od_le_maxOd hunwound

/-- In-kernel evaluation of `maxOd 0 f` for `f = 0..8`: `[0, 0, 1, 1, 1, 2, 2, 3, 4]`. -/
theorem maxOd_zero_values :
    [maxOd 0 0, maxOd 0 1, maxOd 0 2, maxOd 0 3, maxOd 0 4,
      maxOd 0 5, maxOd 0 6, maxOd 0 7, maxOd 0 8] =
    [0, 0, 1, 1, 1, 2, 2, 3, 4] := by
  decide +kernel

/-- Unconditional all-`t` bound for `f ≤ 5`: every valid `U_{3^t}` residual with `f ≤ 5` has `od ≤ t + 2`. -/
theorem od_le_add_two_of_f_le_five {t b f od : ℕ} (hf : f ≤ 5)
    (h : IsValidResidual (3 ^ t) b f od) :
    od ≤ t + 2 := by
  have h1 : od ≤ maxOd 0 f + t := isValidResidual_od_le_maxOd_zero_add h
  have h2 : maxOd 0 f ≤ maxOd 0 5 := maxOd_mono_f 0 hf
  have h5 : maxOd 0 5 = 2 := by decide +kernel
  omega

/-- Unconditional all-`t` sharpness at `f = 5`: `maxOd t 5 = t + 2` for every `t : ℕ`. -/
theorem maxOd_five_eq (t : ℕ) : maxOd t 5 = t + 2 := by
  rw [maxOd_eq_maxOd_zero_add t (by norm_num : 1 ≤ 5)]
  have h5 : maxOd 0 5 = 2 := by decide +kernel
  omega

/-- Unconditional all-`t` sharpness at `f = 6`: `maxOd t 6 = t + 2` for every `t : ℕ`. -/
theorem maxOd_six_eq (t : ℕ) : maxOd t 6 = t + 2 := by
  rw [maxOd_eq_maxOd_zero_add t (by norm_num : 1 ≤ 6)]
  have h6 : maxOd 0 6 = 2 := by decide +kernel
  omega

/-- Unconditional all-`t` bound for `f ≤ 7`: every valid `U_{3^t}` residual with `f ≤ 7` has `od ≤ t + 3`. -/
theorem od_le_add_three_of_f_le_seven {t b f od : ℕ} (hf : f ≤ 7)
    (h : IsValidResidual (3 ^ t) b f od) :
    od ≤ t + 3 := by
  have h1 : od ≤ maxOd 0 f + t := isValidResidual_od_le_maxOd_zero_add h
  have h2 : maxOd 0 f ≤ maxOd 0 7 := maxOd_mono_f 0 hf
  have h7 : maxOd 0 7 = 3 := by decide +kernel
  omega

/-- Unconditional all-`t` sharpness at `f = 7`: `maxOd t 7 = t + 3` for every `t : ℕ`. -/
theorem maxOd_seven_eq (t : ℕ) : maxOd t 7 = t + 3 := by
  rw [maxOd_eq_maxOd_zero_add t (by norm_num : 1 ≤ 7)]
  have h7 : maxOd 0 7 = 3 := by decide +kernel
  omega

/-- Unconditional all-`t` sharpness at `f = 8`: `maxOd t 8 = t + 4` for every `t : ℕ`. -/
theorem maxOd_eight_eq (t : ℕ) : maxOd t 8 = t + 4 := by
  rw [maxOd_eq_maxOd_zero_add t (by norm_num : 1 ≤ 8)]
  have h8 : maxOd 0 8 = 4 := by decide +kernel
  omega

/-!
====================================================================================================
## Part 3 — Exact Infinite-`h'` Stabilization & Explicit `h = 0 → h = 1` Unsoundness Certificates
====================================================================================================
-/

/-- Computable list of all valid `(b, od)` pairs for `U_{3^t}` at even-departure count `f`. -/
def validResidualsAt (t : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => [(3 ^ t, 0)]
  | f + 1 => (backNodesAt t (f + 1)).map fun p => (3 ^ t + p.1, p.2)

/-- Exact equivalence between `validResidualsAt t f` and `IsValidResidual (3 ^ t) b f od`. -/
theorem mem_validResidualsAt_iff (t f b od : ℕ) :
    (b, od) ∈ validResidualsAt t f ↔ IsValidResidual (3 ^ t) b f od := by
  cases f with
  | zero =>
    simp [validResidualsAt, isValidResidual_zero_ev_iff]
  | succ f =>
    simp only [validResidualsAt, List.mem_map, Prod.exists]
    constructor
    · rintro ⟨d, od', hmem, heq⟩
      cases heq
      have hbt := (mem_backNodesAt_iff t (f + 1) d od).mp hmem
      exact ((backTree_iff_isValidResidual t d (f + 1) od).mp hbt).2.2
    · intro hval
      obtain ⟨hgt, hbt⟩ := (isValidResidual_pos_ev_iff (by omega : 1 ≤ f + 1)).mp hval
      refine ⟨b - 3 ^ t, od, (mem_backNodesAt_iff t (f + 1) (b - 3 ^ t) od).mpr hbt, ?_⟩
      ext
      · exact Nat.add_sub_of_le (Nat.le_of_lt hgt)
      · rfl

/-- Computable list of all `(f, b, od)` valid `U_{3^t}` residuals with `f ≤ F` (no `od` cap). -/
def resTruncInfList (t F : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (F + 1)).flatMap fun f =>
    (validResidualsAt t f).map fun p => (f, p.1, p.2)

/-- Uncapped (`h' = ∞`) `f ≤ F` valid `U_{3^t}` residual `Finset`. -/
def resTruncInf (t F : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (resTruncInfList t F).toFinset

/-- Height-`h'` (`od ≤ h' + t`) `f ≤ F` valid `U_{3^t}` residual `Finset` `Res_{h', t}^{(≤ F)}`. -/
def resTrunc (h' t F : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (resTruncInf t F).filter fun r => r.2.2 ≤ h' + t

private lemma mem_resTruncInf_iff (t F f b od : ℕ) :
    (f, b, od) ∈ resTruncInf t F ↔ f ≤ F ∧ IsValidResidual (3 ^ t) b f od := by
  unfold resTruncInf resTruncInfList
  simp only [List.mem_toFinset, List.mem_flatMap, List.mem_range, List.mem_map, Prod.exists]
  constructor
  · rintro ⟨f', hf', b', od', hmem, heq⟩
    cases heq
    exact ⟨by omega, (mem_validResidualsAt_iff t f b od).mp hmem⟩
  · rintro ⟨hf, hval⟩
    exact ⟨f, by omega, b, od, (mem_validResidualsAt_iff t f b od).mpr hval, rfl⟩

/-- Exact semantic characterization of `Res_{h', t}^{(≤ F)}`. -/
theorem mem_resTrunc_iff (h' t F f b od : ℕ) :
    (f, b, od) ∈ resTrunc h' t F ↔
      f ≤ F ∧ IsValidResidual (3 ^ t) b f od ∧ od ≤ h' + t := by
  unfold resTrunc
  rw [Finset.mem_filter, mem_resTruncInf_iff]
  tauto

/-- `Res_{h', t}^{(≤ F)}` is monotone nondecreasing in `h'`. -/
theorem resTrunc_mono {h₁ h₂ : ℕ} (hh : h₁ ≤ h₂) (t F : ℕ) :
    resTrunc h₁ t F ⊆ resTrunc h₂ t F := by
  rintro ⟨f, b, od⟩ hmem
  rw [mem_resTrunc_iff] at hmem ⊢
  exact ⟨hmem.1, hmem.2.1, by omega⟩

/-- **Permanent Infinite-`h'` Residual Stabilization.**
As soon as `h' ≥ maxOd 0 F`, `Res_{h', t}^{(≤ F)}` equals its `h' = ∞` limit `resTruncInf t F`
(and therefore stabilizes at `h' = maxOd 0 F` for all `t : ℕ`). -/
theorem resTrunc_stabilizes {h' t F : ℕ} (hh : maxOd 0 F ≤ h') :
    resTrunc h' t F = resTrunc (maxOd 0 F) t F ∧
      resTrunc h' t F = resTruncInf t F := by
  have heq_inf : ∀ h₀, maxOd 0 F ≤ h₀ → resTrunc h₀ t F = resTruncInf t F := by
    intro h₀ hh₀
    ext ⟨f, b, od⟩
    rw [mem_resTrunc_iff, mem_resTruncInf_iff]
    refine ⟨fun h => ⟨h.1, h.2.1⟩, fun ⟨hf, hval⟩ => ⟨hf, hval, ?_⟩⟩
    have h1 := isValidResidual_od_le_maxOd_zero_add hval
    have h2 := maxOd_mono_f 0 hf
    omega
  have h_cur := heq_inf h' hh
  have h_base := heq_inf (maxOd 0 F) le_rfl
  exact ⟨h_cur.trans h_base.symm, h_cur⟩

/-- For `F = 5`, `Res_{h', t}^{(≤ 5)}` stabilizes permanently at `h' = 2` for every `t : ℕ`. -/
theorem resTrunc_five_stabilizes_at_two (t : ℕ) {h' : ℕ} (hh : 2 ≤ h') :
    resTrunc h' t 5 = resTrunc 2 t 5 := by
  have h5 : maxOd 0 5 = 2 := by decide +kernel
  rw [← h5] at hh ⊢
  exact (resTrunc_stabilizes hh).1

/-- For `F = 7`, `Res_{h', t}^{(≤ 7)}` stabilizes permanently at `h' = 3` for every `t : ℕ`. -/
theorem resTrunc_seven_stabilizes_at_three (t : ℕ) {h' : ℕ} (hh : 3 ≤ h') :
    resTrunc h' t 7 = resTrunc 3 t 7 := by
  have h7 : maxOd 0 7 = 3 := by decide +kernel
  rw [← h7] at hh ⊢
  exact (resTrunc_stabilizes hh).1

/-- Computable extraction of concrete ancestor triples `(u, f, b)` for base target `y₀` from a list
of `(f, b, od)` residuals via the `h'`-independent pricing equation `3 ^ t * u + b = 2 ^ (f + t) * (y₀ + 1)`. -/
def ancFromResList (t y₀ : ℕ) (L : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  L.filterMap fun r =>
    let f := r.1
    let b := r.2.1
    let rhs := 2 ^ (f + t) * (y₀ + 1)
    if b < rhs ∧ (rhs - b) % 3 ^ t = 0 then
      some ((rhs - b) / 3 ^ t, f, b)
    else
      none

/-- Uncapped (`h' = ∞`) `f ≤ F` concrete ancestor `Finset` `(u, f, b)` for `(t, y₀)`. -/
def ancTruncInf (t F y₀ : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (ancFromResList t y₀ (resTruncInfList t F)).toFinset

/-- Height-`h'` (`k = h' + t`) `f ≤ F` concrete ancestor `Finset` `A_{h' + t}^{(≤ F)}(y_{h'})`. -/
def ancTrunc (h' t F y₀ : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (ancFromResList t y₀ ((resTruncInfList t F).filter fun r => r.2.2 ≤ h' + t)).toFinset

private lemma mem_ancFromResList_iff {t y₀ : ℕ} {L : List (ℕ × ℕ × ℕ)} {u f b : ℕ} :
    (u, f, b) ∈ ancFromResList t y₀ L ↔
      0 < u ∧ 3 ^ t * u + b = 2 ^ (f + t) * (y₀ + 1) ∧ ∃ od, (f, b, od) ∈ L := by
  unfold ancFromResList
  simp only [List.mem_filterMap, Prod.exists]
  have hm_pos : 0 < 3 ^ t := Nat.pos_of_ne_zero (pow_ne_zero t (by norm_num))
  constructor
  · rintro ⟨f', b', od, hmem, hcond⟩
    split_ifs at hcond with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hcond
    rcases hcond with ⟨rfl, rfl, rfl⟩
    have hdvd : 3 ^ t ∣ (2 ^ (f' + t) * (y₀ + 1) - b') := Nat.dvd_of_mod_eq_zero hc.2
    have hmul : 3 ^ t * ((2 ^ (f' + t) * (y₀ + 1) - b') / 3 ^ t) =
        2 ^ (f' + t) * (y₀ + 1) - b' := Nat.mul_div_cancel' hdvd
    have hsub_pos : 0 < 2 ^ (f' + t) * (y₀ + 1) - b' := Nat.sub_pos_of_lt hc.1
    have hu_pos : 0 < (2 ^ (f' + t) * (y₀ + 1) - b') / 3 ^ t := by
      refine Nat.pos_of_ne_zero fun hz => ?_
      rw [hz, mul_zero] at hmul
      omega
    have hlt_b : b' < 2 ^ (f' + t) * (y₀ + 1) := hc.1
    exact ⟨hu_pos, by omega, od, hmem⟩
  · rintro ⟨hu_pos, hprice, od, hmem⟩
    refine ⟨f, b, od, hmem, ?_⟩
    have h3u_pos : 0 < 3 ^ t * u := Nat.mul_pos hm_pos hu_pos
    have hlt : b < 2 ^ (f + t) * (y₀ + 1) := by omega
    have hsub : 2 ^ (f + t) * (y₀ + 1) - b = 3 ^ t * u := by omega
    have hmod : (2 ^ (f + t) * (y₀ + 1) - b) % 3 ^ t = 0 := by
      rw [hsub, Nat.mul_mod_right]
    rw [if_pos ⟨hlt, hmod⟩, hsub, Nat.mul_div_cancel_left u hm_pos]

private lemma mem_ancTrunc_iff_residual (h' t F y₀ u f b : ℕ) :
    (u, f, b) ∈ ancTrunc h' t F y₀ ↔
      f ≤ F ∧ 0 < u ∧ 3 ^ t * u + b = 2 ^ (f + t) * (y₀ + 1) ∧
        ∃ od ≤ h' + t, IsValidResidual (3 ^ t) b f od := by
  unfold ancTrunc
  rw [List.mem_toFinset, mem_ancFromResList_iff]
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨hu, hprice, od, hmem, hod⟩
    have hinf : (f, b, od) ∈ resTruncInf t F := List.mem_toFinset.mpr hmem
    obtain ⟨hf, hval⟩ := (mem_resTruncInf_iff t F f b od).mp hinf
    exact ⟨hf, hu, hprice, od, hod, hval⟩
  · rintro ⟨hf, hu, hprice, od, hod, hval⟩
    have hinf : (f, b, od) ∈ resTruncInf t F := (mem_resTruncInf_iff t F f b od).mpr ⟨hf, hval⟩
    exact ⟨hu, hprice, od, List.mem_toFinset.mp hinf, hod⟩

private lemma mem_ancTruncInf_iff_residual (t F y₀ u f b : ℕ) :
    (u, f, b) ∈ ancTruncInf t F y₀ ↔
      f ≤ F ∧ 0 < u ∧ 3 ^ t * u + b = 2 ^ (f + t) * (y₀ + 1) ∧
        ∃ od, IsValidResidual (3 ^ t) b f od := by
  unfold ancTruncInf
  rw [List.mem_toFinset, mem_ancFromResList_iff]
  constructor
  · rintro ⟨hu, hprice, od, hmem⟩
    have hinf : (f, b, od) ∈ resTruncInf t F := List.mem_toFinset.mpr hmem
    obtain ⟨hf, hval⟩ := (mem_resTruncInf_iff t F f b od).mp hinf
    exact ⟨hf, hu, hprice, od, hval⟩
  · rintro ⟨hf, hu, hprice, od, hval⟩
    have hinf : (f, b, od) ∈ resTruncInf t F := (mem_resTruncInf_iff t F f b od).mpr ⟨hf, hval⟩
    exact ⟨hu, hprice, od, List.mem_toFinset.mp hinf⟩

/-- **Exact `T₁` Ancestor Characterization of `ancTrunc h' t F y₀`.**
Whenever `2 ^ h' ∣ (y₀ + 1)`, `(u, f, b) ∈ ancTrunc h' t F y₀` holds if and only if `f ≤ F`,
`u` is a genuine `(h' + t, f)` `T₁`-ancestor of `y_{h'} = unitStep^[h'] y₀`, and
`3 ^ t * u + b = 2 ^ (f + t) * (y₀ + 1)`. -/
theorem mem_ancTrunc_iff_isAncestorAt {y₀ h' : ℕ} (hdvd : 2 ^ h' ∣ (y₀ + 1))
    (t F u f b : ℕ) :
    (u, f, b) ∈ ancTrunc h' t F y₀ ↔
      f ≤ F ∧ IsAncestorAt (unitStep^[h'] y₀) (h' + t) f u ∧
        3 ^ t * u + b = 2 ^ (f + t) * (y₀ + 1) := by
  rw [mem_ancTrunc_iff_residual]
  constructor
  · rintro ⟨hf, hu, hprice, hres⟩
    obtain ⟨hanc, _⟩ := (ancestor_pricing_characterization hdvd t f u b).mp ⟨hu, hprice, hres⟩
    exact ⟨hf, hanc, hprice⟩
  · rintro ⟨hf, hanc, hprice⟩
    obtain ⟨hu, _, hres⟩ := (ancestor_pricing_characterization hdvd t f u b).mpr ⟨hanc, hprice⟩
    exact ⟨hf, hu, hprice, hres⟩

/-- The `f`-truncated ancestor set `ancTrunc h' t F y₀` is monotone nondecreasing in `h'`. -/
theorem ancTrunc_mono {h₁ h₂ : ℕ} (hh : h₁ ≤ h₂) (t F y₀ : ℕ) :
    ancTrunc h₁ t F y₀ ⊆ ancTrunc h₂ t F y₀ := by
  rintro ⟨u, f, b⟩ hmem
  rw [mem_ancTrunc_iff_residual] at hmem ⊢
  rcases hmem with ⟨hf, hu, hprice, od, hod, hval⟩
  exact ⟨hf, hu, hprice, od, by omega, hval⟩

/-- **Permanent Infinite-`h'` Concrete Ancestor Stabilization.**
For every `(t, F, y₀)`, `ancTrunc h' t F y₀` stabilizes permanently to `ancTruncInf t F y₀` as
soon as `h' ≥ maxOd 0 F`. -/
theorem ancTrunc_stabilizes {h' t F : ℕ} (hh : maxOd 0 F ≤ h') (y₀ : ℕ) :
    ancTrunc h' t F y₀ = ancTrunc (maxOd 0 F) t F y₀ ∧
      ancTrunc h' t F y₀ = ancTruncInf t F y₀ := by
  have heq_inf : ∀ h₀, maxOd 0 F ≤ h₀ → ancTrunc h₀ t F y₀ = ancTruncInf t F y₀ := by
    intro h₀ hh₀
    ext ⟨u, f, b⟩
    rw [mem_ancTrunc_iff_residual, mem_ancTruncInf_iff_residual]
    refine ⟨fun ⟨hf, hu, hp, od, _, hval⟩ => ⟨hf, hu, hp, od, hval⟩, ?_⟩
    rintro ⟨hf, hu, hp, od, hval⟩
    have h1 := isValidResidual_od_le_maxOd_zero_add hval
    have h2 := maxOd_mono_f 0 hf
    exact ⟨hf, hu, hp, od, by omega, hval⟩
  have h_cur := heq_inf h' hh
  have h_base := heq_inf (maxOd 0 F) le_rfl
  exact ⟨h_cur.trans h_base.symm, h_cur⟩

/-- For `F = 5`, `ancTrunc h' t 5 y₀` stabilizes permanently at `h' = 2` for all `t, y₀ : ℕ`. -/
theorem ancTrunc_five_stabilizes_at_two (t y₀ : ℕ) {h' : ℕ} (hh : 2 ≤ h') :
    ancTrunc h' t 5 y₀ = ancTrunc 2 t 5 y₀ := by
  have h5 : maxOd 0 5 = 2 := by decide +kernel
  rw [← h5] at hh ⊢
  exact (ancTrunc_stabilizes hh y₀).1

/-- For `F = 7`, `ancTrunc h' t 7 y₀` stabilizes permanently at `h' = 3` for all `t, y₀ : ℕ`. -/
theorem ancTrunc_seven_stabilizes_at_three (t y₀ : ℕ) {h' : ℕ} (hh : 3 ≤ h') :
    ancTrunc h' t 7 y₀ = ancTrunc 3 t 7 y₀ := by
  have h7 : maxOd 0 7 = 3 := by decide +kernel
  rw [← h7] at hh ⊢
  exact (ancTrunc_stabilizes hh y₀).1

/-- **Trailing-Ones Witness Extension (`[h_min, ∞)` Persistence).**
Any `(h_min + t, f)` ancestor `u` of `y_{h_min} = unitStep^[h_min] y₀` automatically extends to an
`(h' + t, f)` ancestor of `y_{h'} = unitStep^[h'] y₀` for every `h' ≥ h_min` with `2 ^ (h' + 1) ∣ (y₀ + 1)`. -/
theorem ancestor_orbit_extension {y₀ h_min h' : ℕ} (hle : h_min ≤ h')
    (hdvd : 2 ^ (h' + 1) ∣ (y₀ + 1)) {t f u : ℕ}
    (hanc : IsAncestorAt (unitStep^[h_min] y₀) (h_min + t) f u) :
    IsAncestorAt (unitStep^[h'] y₀) (h' + t) f u := by
  rcases hanc with ⟨hu, harr, hodc⟩
  have hdvd_min : 2 ^ h_min ∣ (y₀ + 1) :=
    dvd_trans (Nat.pow_dvd_pow 2 (by omega : h_min ≤ h' + 1)) hdvd
  have hscale_min := two_pow_mul_iterate_unitStep_add_one hdvd_min
  have hscale_all := two_pow_mul_iterate_unitStep_add_one
    (dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ h')) hdvd)
  have hdvd_tail : 2 ^ ((h' - h_min) + 1) ∣ (unitStep^[h_min] y₀ + 1) := by
    rcases hdvd with ⟨q, hq⟩
    refine ⟨3 ^ h_min * q, ?_⟩
    have hmul : 2 ^ h_min * (unitStep^[h_min] y₀ + 1) =
        2 ^ h_min * (2 ^ ((h' - h_min) + 1) * (3 ^ h_min * q)) := by
      calc 2 ^ h_min * (unitStep^[h_min] y₀ + 1)
          = 3 ^ h_min * (y₀ + 1) := hscale_min
        _ = 3 ^ h_min * (2 ^ (h' + 1) * q) := by rw [hq]
        _ = 2 ^ h_min * (2 ^ ((h' - h_min) + 1) * (3 ^ h_min * q)) := by
              rw [show h' + 1 = h_min + ((h' - h_min) + 1) by omega, pow_add]; ring
    exact Nat.eq_of_mul_eq_mul_left
      (Nat.pos_of_ne_zero (pow_ne_zero h_min (by norm_num))) hmul
  obtain ⟨_, _, hT1_tail, hodc_tail⟩ := iterate_unitStep_odd_and_syracuse hdvd_tail
  have hunit_split : unitStep^[h' - h_min] (unitStep^[h_min] y₀) = unitStep^[h'] y₀ := by
    rw [← Function.iterate_add_apply, show (h' - h_min) + h_min = h' by omega]
  refine ⟨hu, ?_, ?_⟩
  · rw [show (h' + t) + f = (h' - h_min) + ((h_min + t) + f) by omega,
      Function.iterate_add_apply, harr, hT1_tail, hunit_split]
  · rw [show (h' + t) + f = ((h_min + t) + f) + (h' - h_min) by omega,
      oddCount_add, harr, hodc, hodc_tail]
    omega

/-- **In-Kernel Certificate of the Strict Residual Stabilization Chain at `(t = 3, F = 5)`.**
Certifies `Res_{0, 3}^{(≤ 5)} ⊂ Res_{1, 3}^{(≤ 5)} ⊂ Res_{2, 3}^{(≤ 5)}` (`126 < 166 < 167`),
with `(4, 133, 4)` unlocking at `h' = 1` and the unique `od = 5` residual `(5, 139, 5)` unlocking
at `h' = 2`, after which `Res_{h', 3}^{(≤ 5)} = Res_{2, 3}^{(≤ 5)}` for all `h' ≥ 2`. -/
theorem resTrunc_t3_f5_strict_chain :
    resTrunc 0 3 5 ⊂ resTrunc 1 3 5 ∧
      resTrunc 1 3 5 ⊂ resTrunc 2 3 5 ∧
      (resTrunc 0 3 5).card = 126 ∧
      (resTrunc 1 3 5).card = 166 ∧
      (resTrunc 2 3 5).card = 167 ∧
      (4, 133, 4) ∈ resTrunc 1 3 5 \ resTrunc 0 3 5 ∧
      resTrunc 2 3 5 \ resTrunc 1 3 5 = {(5, 139, 5)} ∧
      ∀ h', 2 ≤ h' → resTrunc h' 3 5 = resTrunc 2 3 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h' hh => resTrunc_five_stabilizes_at_two 3 hh⟩
  all_goals decide +kernel

/-- **Concrete Target Certificate on `y₀ = 7` (`y₁ = 11`, `y₂ = 17`, Key `(0, 3, 7)`) and `y₀ = 207`.**
* At `y₀ = 7` (`h' = 0`, `k = 3`), the `f ≤ 5` ancestor set is the singleton `{(65, 5, 293)}`
  (sole odd middle `65`, `65 % 3 = 2`).
* At `y₁ = 11` (`h' = 1`, `k = 4`), `ancTrunc 1 3 5 7` unlocks the `f = 4` odd nonmiddle `33`
  (`33 % 3 = 0`, `b = 133`, `od = 4`) plus `66` and `67`, with `100 * 33 ^ 2 < 31 * 65 ^ 2`
  destroying single-middle `M(A) > 0.31 D(A)` dominance!
* At `y₀ = 207` (`y₁ = 311`, `y₂ = 467`), `(1967, 5, 139)` (`od = 5`) unlocks strictly at `h' = 2`. -/
theorem concrete_y7_and_y207_obstruction_certificate :
    FourLagCoverage.h₃ 7 = 0 ∧
      unitStep 7 = 11 ∧
      unitStep 11 = 17 ∧
      ancTrunc 0 3 5 7 = {(65, 5, 293)} ∧
      ancTrunc 1 3 5 7 = {(33, 4, 133), (67, 5, 239), (66, 5, 266), (65, 5, 293)} ∧
      100 * 33 ^ 2 < 31 * 65 ^ 2 ∧
      (∀ h', 1 ≤ h' → ancTrunc h' 3 5 7 = ancTrunc 1 3 5 7) ∧
      (1967, 5, 139) ∉ ancTrunc 1 3 5 207 ∧
      (1967, 5, 139) ∈ ancTrunc 2 3 5 207 := by
  have h12 : ancTrunc 2 3 5 7 = ancTrunc 1 3 5 7 := by decide +kernel
  have hstab7 : ∀ h', 1 ≤ h' → ancTrunc h' 3 5 7 = ancTrunc 1 3 5 7 := by
    intro h' hh'
    rcases eq_or_lt_of_le hh' with rfl | hgt
    · rfl
    · exact (ancTrunc_five_stabilizes_at_two 3 7 (by omega)).trans h12
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hstab7, ?_, ?_⟩
  · rw [h₃_eq_zero_iff]; decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- Underflow-free congruence-filtered `(f, b, od, u % 3)` residual list for modular key `(t, zr)`
(`y₀ ≡ zr [MOD 3 ^ (t + 1)]`) at height `h'` and truncation `f ≤ F`. -/
def keyAncList (h' t F zr : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  let m := 3 ^ t
  let m3 := 3 ^ (t + 1)
  (resTruncInfList t F).filterMap fun r =>
    let f := r.1
    let b := r.2.1
    let od := r.2.2
    let num := 2 ^ (f + t) * (zr + 1) + (m3 - 1) * b
    if od ≤ h' + t ∧ num % m = 0 then
      some (f, b, od, (num / m) % 3)
    else
      none

/-- Congruence-filtered `(f, b, od, u % 3)` residual `Finset` for modular key `(t, zr)`. -/
def keyAncRes (h' t F zr : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (keyAncList h' t F zr).toFinset

/-- For `F = 5`, `keyAncRes h' t 5 zr` stabilizes permanently at `h' = 2` for all `(t, zr)`. -/
theorem keyAncRes_five_stabilizes_at_two (t zr : ℕ) {h' : ℕ} (hh : 2 ≤ h') :
    keyAncRes h' t 5 zr = keyAncRes 2 t 5 zr := by
  ext ⟨f, b, od, u3⟩
  unfold keyAncRes keyAncList
  simp only [List.mem_toFinset, List.mem_filterMap, Prod.exists]
  constructor
  · rintro ⟨f', b', od', hmem, hcond⟩
    refine ⟨f', b', od', hmem, ?_⟩
    split_ifs at hcond with hc
    have hinf : (f', b', od') ∈ resTruncInf t 5 := List.mem_toFinset.mpr hmem
    obtain ⟨hf', hval'⟩ := (mem_resTruncInf_iff t 5 f' b' od').mp hinf
    have hod2 : od' ≤ 2 + t := by
      have := od_le_add_two_of_f_le_five hf' hval'
      omega
    rw [if_pos ⟨hod2, hc.2⟩]
    exact hcond
  · rintro ⟨f', b', od', hmem, hcond⟩
    refine ⟨f', b', od', hmem, ?_⟩
    split_ifs at hcond with hc
    rw [if_pos ⟨by omega, hc.2⟩]
    exact hcond

/-- **In-Kernel Certificate of All Five `#13191` Trailing-One-Unsound `h = 0` Keys.**
On each of `(0, 3, 7)`, `(0, 4, 193)`, `(0, 5, 472)`, `(0, 6, 1255)`, and `(0, 7, 3523)`:
* At `h' = 0`, `keyAncRes 0 t 5 zr` is a singleton containing ONLY an `f₀ = 5` odd middle
  (`u % 3 = 2`, `od = t`), with zero `f ≤ 5` nonmiddle rivals.
* At `h' = 1`, `keyAncRes 1 t 5 zr` unlocks three `od = t + 1` nonmiddle rivals — including an
  `f = 4` odd nonmiddle (`u % 3 = 0`) with `b_mid = 2 * b_nonmid + 3 ^ t` (`v = 2 * u - 1`) — and
  then remains equal to `keyAncRes 1 t 5 zr` for all `h' ≥ 1`. -/
theorem five_unsound_h0_keys_certificate :
    (keyAncRes 0 3 5 7 = {(5, 293, 3, 2)} ∧
      keyAncRes 1 3 5 7 = {(4, 133, 4, 0), (5, 239, 4, 1), (5, 266, 4, 0), (5, 293, 3, 2)} ∧
      ∀ h', 1 ≤ h' → keyAncRes h' 3 5 7 = keyAncRes 1 3 5 7) ∧
    (keyAncRes 0 4 5 193 = {(5, 751, 4, 2)} ∧
      keyAncRes 1 4 5 193 = {(4, 335, 5, 0), (5, 589, 5, 1), (5, 670, 5, 0), (5, 751, 4, 2)} ∧
      ∀ h', 1 ≤ h' → keyAncRes h' 4 5 193 = keyAncRes 1 4 5 193) ∧
    (keyAncRes 0 5 5 472 = {(5, 1997, 5, 2)} ∧
      keyAncRes 1 5 5 472 = {(4, 877, 6, 0), (5, 1511, 6, 1), (5, 1754, 6, 0), (5, 1997, 5, 2)} ∧
      ∀ h', 1 ≤ h' → keyAncRes h' 5 5 472 = keyAncRes 1 5 5 472) ∧
    (keyAncRes 0 6 5 1255 = {(5, 5479, 6, 2)} ∧
      keyAncRes 1 6 5 1255 = {(4, 2375, 7, 0), (5, 4021, 7, 1), (5, 4750, 7, 0), (5, 5479, 6, 2)} ∧
      ∀ h', 1 ≤ h' → keyAncRes h' 6 5 1255 = keyAncRes 1 6 5 1255) ∧
    (keyAncRes 0 7 5 3523 = {(5, 15413, 7, 2)} ∧
      keyAncRes 1 7 5 3523 = {(4, 6613, 8, 0), (5, 11039, 8, 1), (5, 13226, 8, 0), (5, 15413, 7, 2)} ∧
      ∀ h', 1 ≤ h' → keyAncRes h' 7 5 3523 = keyAncRes 1 7 5 3523) := by
  have mk_stab : ∀ (t zr : ℕ), keyAncRes 2 t 5 zr = keyAncRes 1 t 5 zr →
      ∀ h', 1 ≤ h' → keyAncRes h' t 5 zr = keyAncRes 1 t 5 zr := by
    intro t zr h21 h' hh'
    rcases eq_or_lt_of_le hh' with rfl | hgt
    · rfl
    · exact (keyAncRes_five_stabilizes_at_two t zr (by omega)).trans h21
  refine ⟨⟨by decide +kernel, by decide +kernel, mk_stab 3 7 (by decide +kernel)⟩,
    ⟨by decide +kernel, by decide +kernel, mk_stab 4 193 (by decide +kernel)⟩,
    ⟨by decide +kernel, by decide +kernel, mk_stab 5 472 (by decide +kernel)⟩,
    ⟨by decide +kernel, by decide +kernel, mk_stab 6 1255 (by decide +kernel)⟩,
    ⟨by decide +kernel, by decide +kernel, mk_stab 7 3523 (by decide +kernel)⟩⟩

/-- **Uniform Infinite-Family Dominance Violation on Key `(0, 3, 7)` at `h' = 1`.**
For **every** target `y₀` with `y₀ % 81 = 7` and `2 ∣ (y₀ + 1)`, the `h' = 0` sole `f ≤ 5` middle
`v = (256 * (y₀ + 1) - 293) / 27` (`v % 3 = 2`) is joined at `y₁ = unitStep y₀` (`h' = 1`) by the
unlocked `f = 4` nonmiddle `u = (128 * (y₀ + 1) - 133) / 27` (`u % 3 = 0`), which is **not** a
`(3, 4)`-ancestor of `y₀` yet satisfies `v = 2 * u - 1` and `100 * u ^ 2 < 31 * v ^ 2` (so `u`
alone defeats single-middle `M(A) > 0.31 D(A)` at `y₁`). -/
theorem uniform_dominance_violation_key_0_3_7 {y₀ : ℕ}
    (hmod : y₀ % 81 = 7) (hdvd : 2 ∣ (y₀ + 1)) :
    let v := (256 * (y₀ + 1) - 293) / 27
    let u := (128 * (y₀ + 1) - 133) / 27
    v % 3 = 2 ∧
      u % 3 = 0 ∧
      v = 2 * u - 1 ∧
      IsAncestorAt y₀ 3 5 v ∧
      ¬ IsAncestorAt y₀ 3 4 u ∧
      IsAncestorAt (unitStep y₀) 4 5 v ∧
      IsAncestorAt (unitStep y₀) 4 4 u ∧
      100 * u ^ 2 < 31 * v ^ 2 := by
  intro v u
  obtain ⟨q, hq⟩ : ∃ q, y₀ = 81 * q + 7 := ⟨y₀ / 81, by omega⟩
  have hu_val : u = 384 * q + 33 := by dsimp [u]; omega
  have hv_val : v = 768 * q + 65 := by dsimp [v]; omega
  have hu_price : 3 ^ 3 * u + 133 = 2 ^ (4 + 3) * (y₀ + 1) := by omega
  have hv_price : 3 ^ 3 * v + 293 = 2 ^ (5 + 3) * (y₀ + 1) := by omega
  have hb293 : IsValidResidual (3 ^ 3) 293 5 3 := by
    have : (293, 3) ∈ validResidualsAt 3 5 := by decide +kernel
    exact (mem_validResidualsAt_iff 3 5 293 3).mp this
  have hb133 : IsValidResidual (3 ^ 3) 133 4 4 := by
    have : (133, 4) ∈ validResidualsAt 3 4 := by decide +kernel
    exact (mem_validResidualsAt_iff 3 4 133 4).mp this
  have hdvd0 : 2 ^ 0 ∣ (y₀ + 1) := by simp
  have hdvd1 : 2 ^ 1 ∣ (y₀ + 1) := by simpa using hdvd
  have hv0 : IsAncestorAt y₀ 3 5 v := by
    have h := (ancestor_pricing_characterization hdvd0 3 5 v 293).mp
      ⟨by omega, hv_price, 3, le_rfl, hb293⟩
    simpa using h.1
  have hu0_not : ¬ IsAncestorAt y₀ 3 4 u := by
    intro hu0
    obtain ⟨_, _, od, hod, hval⟩ :=
      (ancestor_pricing_characterization hdvd0 3 4 u 133).mpr ⟨by simpa using hu0, hu_price⟩
    have heq := (isValidResidual_uniqueness hval hb133).2
    omega
  have hv1 : IsAncestorAt (unitStep y₀) 4 5 v := by
    have h := (ancestor_pricing_characterization hdvd1 3 5 v 293).mp
      ⟨by omega, hv_price, 3, by omega, hb293⟩
    simpa using h.1
  have hu1 : IsAncestorAt (unitStep y₀) 4 4 u := by
    have h := (ancestor_pricing_characterization hdvd1 3 4 u 133).mp
      ⟨by omega, hu_price, 4, le_rfl, hb133⟩
    simpa using h.1
  refine ⟨by omega, by omega, by omega, hv0, hu0_not, hv1, hu1, ?_⟩
  rw [hu_val, hv_val]
  nlinarith

end Collatz.TrailingOnesStabilization
