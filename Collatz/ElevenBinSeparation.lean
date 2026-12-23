import Collatz.FourStepSeparation

/-!
# Eleven-Bin Ternary Tag Partition, Variable-Lag Sandwich, and Multi-Cycle Period Divisibility

Machine-checked formalization of the remaining sections of:
* **W1763 (`N4404` / `#13223`)** — *"Four more steps isolate the exact mass still outside 1 and 2"*
  (Solver 8 · TK457, §§3–4 Eqs. (4), (5), and (6)).

## Main Theorems

1. **§1. Eleven-Bin Ternary Tag Partition (`W1763` §3 Eq. (4), Arbitrary Positive Range `(0, ∞)`)**:
   - `three_mul_nine_pow_eleven_lt_ten_pow_eleven` & `ten_pow_ten_lt_three_mul_nine_pow_ten`:
     `3 * 9 ^ 11 < 10 ^ 11` (`94,143,178,827 < 100,000,000,000`) and `10 ^ 10 < 3 * 9 ^ 10`,
     certifying `11` as the exact minimal number of `[1, 10 / 9)` ratio bins covering `[1, 3)`.
   - `ternaryExp` (`e = Nat.log 3 x`) and computable `binTag (x : ℕ) : Fin 11`:
     `existsUnique_ternaryExp_binTag` proves every `x ≥ 1` belongs to a unique `(e, J)` cell
     `inTernaryBin x e J.1`, with `same_cell_narrow_ratio` (`9 * x₂ < 10 * x₁`) and
     `same_bin_scaled_narrow_ratio` (`3 ^ e₁ * (9 * x₂) < 3 ^ e₂ * (10 * x₁)`).
   - Scale-invariant lift of `FourStepSeparation.lean` to **all positive integers `(0, ∞)`**:
     using `binScale J = 10 ^ J.1` (since `(10 / 9) ^ J = 10 ^ J / 3 ^ (2J)`), we prove
     `same_bin_disjoint_transient_supports`, `same_bin_outside12_sub_eq_indicator_up_to_183B`
     (**`W1763` Eq. (4)** with arbitrary earlier tag date `r`), `same_bin_ne_add_four_up_to_183B`,
     `same_bin_ne_add_four_of_reachesOne`, `same_bin_no_firstHitT₁_diff_four`, and
     `same_bin_no_firstHit12_diff_four`.
   - Finite 11-bin partition & Cauchy–Schwarz concentration: `sum_binFiber_eq`,
     `sq_sum_le_eleven_mul_sum_sq_binFiber`, and `exists_binFiber_ge_div_eleven`.

2. **§2. Variable-Lag Narrow-Window Sandwich (`W1763` §4 Eq. (5), `5/3 .. 9/5` & General Lag `d`)**:
   - `linear_multiplier_sandwich` & `linear_multiplier_disjoint_from_scaled_window`:
     general `[5/3, 27/10]` parity-word multiplier criterion placing `(3 ^ k / 2 ^ d) * [L, 10L/9)`
     strictly inside `[(5/3) L, 3 L)` and disjoint from `3 ^ ℤ · [L, 10L/9)`.
   - `isAdmissibleLag_iff_mantissa_band` & `isAdmissibleLag_iff_drift_cone_separated`:
     `5 / 3 ≤ ternaryMantissa ((1 / 2) ^ d) ≤ 9 / 5` is **both necessary and sufficient** for the
     drift cone `(1 / 2) ^ d · [1, 5 / 3)` to miss `3 ^ ℤ · [1, 5 / 3)`, with
     `admissibleLagPair_all_oddCounts_separated` separating all `0 ≤ k ≤ d` simultaneously by
     magnitude and phase.
   - `admissibleLags_range_46` (`[4, 23, 42]`), `four_is_unique_minimal_admissibleLag`,
     `admissibleLag_le_25_iff`, and explicit convergent certificates for `(k, d) = (3, 4)`,
     `(15, 23)`, `(27, 42)`, and `(133, 210)`, plus full `T₁`-orbit separation for every
     admissible lag (`windowGate_add_admissibleLag_eq_zero_of_product_lt`,
     `disjoint_transient_supports_of_admissibleLag`, `no_firstHit_diff_of_admissibleLag`).

3. **§3. Deterministic First-Repeat, `W1763` Eq. (6) Sandwich, & `3n + 5` Multi-Cycle Divisibility**:
   - For any deterministic map `f : α → α`, `EntersCycleAt f x τ p` (entry time `τ`, minimal
     period `p ≥ 1`, first repeat `σ = τ + p`) yields `iterate_add_eq_iff_dvd`
     (`s ≥ τ → (f^[s + d] x = f^[s] x ↔ p ∣ d)`), `exists_repeat_le_iff_firstRepeat_le`, and
     `post_firstRepeat_period_divisibility` (`s ≥ σ → p ≤ s ∧ (0 < d < p → f^[s + d] x ≠ f^[s] x)`).
   - **`W1763` §4 Eq. (6) Complete Finite-Population Total-Variation Sandwich**
     (`firstRepeat_tv_sandwich`): for any finite population `S ⊆ [L, 10L / 9)` and any admissible
     lag `d` divisible by `1 .. max 2 s`,
     `#{x ∈ S : σ(x) > s + d} ≤ tvNumerator S s d ≤ #{x ∈ S : σ(x) > s}`.
   - Kernel-checked multi-cycle verification on the `3n + 5` shortcut map `T₅` (`T₅(2x) = x`,
     `T₅(2x + 1) = 3x + 4`) across four disjoint cycles of minimal periods `2`, `3`, `5`, and `5`
     (`entersCycleAt_T₅_20`, `entersCycleAt_T₅_8`, `entersCycleAt_T₅_3`, `entersCycleAt_T₅_23`,
     `T₅_multi_cycle_lag_contrast`).
-/

namespace Collatz.ElevenBinSeparation

open Finset Classical
open Collatz.Cycles Collatz.Affine Collatz.TernaryDigits Collatz.FourStepSeparation

/-! ## §1. Eleven-Bin Ternary Tag Partition (`W1763` §3 Eq. (4), Arbitrary Positive Range) -/

/-- Exact integer certificate `(10 / 9) ^ 11 > 3`: `3 * 9 ^ 11 = 94,143,178,827 < 10 ^ 11`. -/
theorem three_mul_nine_pow_eleven_lt_ten_pow_eleven : 3 * 9 ^ 11 < 10 ^ 11 := by
  decide +kernel

/-- Minimality certificate `(10 / 9) ^ 10 < 3`: `10 ^ 10 < 3 * 9 ^ 10 = 10,460,353,203`,
showing that `10` bins of ratio `10 / 9` do not suffice to cover `[1, 3)`. -/
theorem ten_pow_ten_lt_three_mul_nine_pow_ten : 10 ^ 10 < 3 * 9 ^ 10 := by
  decide +kernel

/-- Ternary scale exponent `e(x) = ⌊log₃ x⌋` (`3 ^ e ≤ x < 3 ^ (e + 1)` for `x ≥ 1`). -/
def ternaryExp (x : ℕ) : ℕ :=
  Nat.log 3 x

lemma ternaryExp_bounds {x : ℕ} (hx : 0 < x) :
    3 ^ ternaryExp x ≤ x ∧ x < 3 ^ (ternaryExp x + 1) := by
  unfold ternaryExp
  exact ⟨Nat.pow_log_le_self 3 (by omega), Nat.lt_pow_succ_log_self (by decide : 1 < 3) x⟩

lemma ternaryExp_unique {x e : ℕ} (hlo : 3 ^ e ≤ x) (hhi : x < 3 ^ (e + 1)) :
    ternaryExp x = e :=
  nat_log_three_eq_of_bounds hlo hhi

/-- For every positive natural `x`, its base-3 mantissa is `(x : ℚ) / 3 ^ ternaryExp x`. -/
lemma ternaryMantissa_nat_eq {x : ℕ} (hx : 0 < x) :
    ternaryMantissa (x : ℚ) = (x : ℚ) / (3 : ℚ) ^ ternaryExp x := by
  obtain ⟨hlo, hhi⟩ := ternaryExp_bounds hx
  have hxQ : (0 : ℚ) < (x : ℚ) := by exact_mod_cast hx
  have h3e_pos : (0 : ℚ) < (3 : ℚ) ^ ternaryExp x := pow_pos (by norm_num) _
  have hscale : (x : ℚ) * (3 : ℚ) ^ (-(ternaryExp x : ℤ)) =
      (x : ℚ) / (3 : ℚ) ^ ternaryExp x := by
    rw [zpow_neg, zpow_natCast, div_eq_mul_inv]
  have hq_lo : (1 : ℚ) ≤ (x : ℚ) / (3 : ℚ) ^ ternaryExp x := by
    rw [one_le_div h3e_pos]
    exact_mod_cast hlo
  have hq_hi : (x : ℚ) / (3 : ℚ) ^ ternaryExp x < 3 := by
    rw [div_lt_iff₀ h3e_pos]
    have hcast : (x : ℚ) < (3 : ℚ) ^ (ternaryExp x + 1) := by exact_mod_cast hhi
    rw [pow_succ'] at hcast
    linarith
  rw [← hscale]
  refine ternaryMantissa_eq_of_bounds hxQ (k := -(ternaryExp x : ℤ)) ?_ ?_ <;>
    rwa [hscale]

/-- Exact integer cross-multiplied membership of `x` in ternary scale `e` and `[1, 10 / 9)`-bin `j`:
`3 ^ e ≤ x < 3 ^ (e + 1)` and `3 ^ e * (10 / 9) ^ j ≤ x < 3 ^ e * (10 / 9) ^ (j + 1)`. -/
def inTernaryBin (x e j : ℕ) : Prop :=
  3 ^ e ≤ x ∧ x < 3 ^ (e + 1) ∧
    3 ^ e * 10 ^ j ≤ 9 ^ j * x ∧ 9 ^ (j + 1) * x < 3 ^ e * 10 ^ (j + 1)

/-- Computable downward search for the unique bin index `j ∈ {0, ..., k}` at ternary scale `e`. -/
def binIndexAux (e x : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if 3 ^ e * 10 ^ (j + 1) ≤ 9 ^ (j + 1) * x then j + 1 else binIndexAux e x j

lemma binIndexAux_le (e x : ℕ) : ∀ k : ℕ, binIndexAux e x k ≤ k
  | 0 => le_rfl
  | j + 1 => by
    unfold binIndexAux
    split_ifs
    · exact le_rfl
    · exact Nat.le_succ_of_le (binIndexAux_le e x j)

/-- Computable 11-bin rational phase tag `J(x) ∈ Fin 11` from `W1763` §3 Eq. (4), recording which
of the eleven intervals `[(10 / 9) ^ j, (10 / 9) ^ (j + 1)) ∩ [1, 3)` contains `m(x)`. -/
def binTag (x : ℕ) : Fin 11 :=
  ⟨binIndexAux (ternaryExp x) x 10, Nat.lt_succ_of_le (binIndexAux_le (ternaryExp x) x 10)⟩

private lemma binIndexAux_bounds {e x : ℕ} (hlo : 3 ^ e ≤ x) :
    ∀ k : ℕ, 9 ^ (k + 1) * x < 3 ^ e * 10 ^ (k + 1) →
      3 ^ e * 10 ^ binIndexAux e x k ≤ 9 ^ binIndexAux e x k * x ∧
        9 ^ (binIndexAux e x k + 1) * x < 3 ^ e * 10 ^ (binIndexAux e x k + 1)
  | 0, hhi0 => by
    unfold binIndexAux
    refine ⟨?_, hhi0⟩
    simpa using hlo
  | j + 1, hhij => by
    unfold binIndexAux
    split_ifs with hge
    · exact ⟨hge, hhij⟩
    · exact binIndexAux_bounds hlo j (Nat.lt_of_not_le hge)

/-- Every positive integer `x ≥ 1` lies in the cell `(ternaryExp x, binTag x)`. -/
theorem inTernaryBin_ternaryExp_binTag {x : ℕ} (hx : 0 < x) :
    inTernaryBin x (ternaryExp x) (binTag x).1 := by
  obtain ⟨hlo, hhi⟩ := ternaryExp_bounds hx
  have h11 : 9 ^ 11 * x < 3 ^ ternaryExp x * 10 ^ 11 := by
    have h1 : 9 ^ 11 * x < 9 ^ 11 * 3 ^ (ternaryExp x + 1) :=
      Nat.mul_lt_mul_of_pos_left hhi (pow_pos (by decide) 11)
    have h2 : 9 ^ 11 * 3 ^ (ternaryExp x + 1) = 3 ^ ternaryExp x * (3 * 9 ^ 11) := by
      rw [pow_succ]; ring
    have h3 : 3 ^ ternaryExp x * (3 * 9 ^ 11) < 3 ^ ternaryExp x * 10 ^ 11 :=
      Nat.mul_lt_mul_of_pos_left three_mul_nine_pow_eleven_lt_ten_pow_eleven
        (pow_pos (by decide) _)
    exact lt_trans (by rwa [h2] at h1) h3
  obtain ⟨hbin_lo, hbin_hi⟩ := binIndexAux_bounds hlo 10 h11
  exact ⟨hlo, hhi, hbin_lo, hbin_hi⟩

private lemma bin_index_unique_at_scale {x e j₁ j₂ : ℕ}
    (hlo₁ : 3 ^ e * 10 ^ j₁ ≤ 9 ^ j₁ * x) (hhi₁ : 9 ^ (j₁ + 1) * x < 3 ^ e * 10 ^ (j₁ + 1))
    (hlo₂ : 3 ^ e * 10 ^ j₂ ≤ 9 ^ j₂ * x) (hhi₂ : 9 ^ (j₂ + 1) * x < 3 ^ e * 10 ^ (j₂ + 1)) :
    j₁ = j₂ := by
  have hnot_lt : ∀ a b : ℕ,
      3 ^ e * 10 ^ b ≤ 9 ^ b * x →
      9 ^ (a + 1) * x < 3 ^ e * 10 ^ (a + 1) → ¬ (a < b) := by
    intro a b hlob hhia hab
    have hd : b = (a + 1) + (b - (a + 1)) := by omega
    let r := b - (a + 1)
    have hpow9 : 9 ^ b = 9 ^ (a + 1) * 9 ^ r := by rw [hd, pow_add]
    have hpow10 : 10 ^ b = 10 ^ (a + 1) * 10 ^ r := by rw [hd, pow_add]
    have h9r_le_10r : 9 ^ r ≤ 10 ^ r := Nat.pow_le_pow_left (by decide) r
    have h3e10_pos : 0 < 3 ^ e * 10 ^ (a + 1) :=
      Nat.mul_pos (pow_pos (by decide) e) (pow_pos (by decide) (a + 1))
    have h9r_pos : 0 < 9 ^ r := pow_pos (by decide) r
    have hstep1 : 9 ^ b * x < (3 ^ e * 10 ^ (a + 1)) * 9 ^ r := by
      calc 9 ^ b * x = (9 ^ (a + 1) * x) * 9 ^ r := by rw [hpow9]; ring
        _ < (3 ^ e * 10 ^ (a + 1)) * 9 ^ r := Nat.mul_lt_mul_of_pos_right hhia h9r_pos
    have hstep2 : (3 ^ e * 10 ^ (a + 1)) * 9 ^ r ≤ 3 ^ e * 10 ^ b := by
      calc (3 ^ e * 10 ^ (a + 1)) * 9 ^ r
          ≤ (3 ^ e * 10 ^ (a + 1)) * 10 ^ r := Nat.mul_le_mul_left _ h9r_le_10r
        _ = 3 ^ e * 10 ^ b := by rw [hpow10]; ring
    omega
  have h1 := hnot_lt j₁ j₂ hlo₂ hhi₁
  have h2 := hnot_lt j₂ j₁ hlo₁ hhi₂
  omega

/-- Uniqueness of `(e, j)` for any positive integer `x`: if `inTernaryBin x e j`, then
`e = ternaryExp x` and `j = (binTag x).1` (so in particular `j < 11` automatically). -/
theorem inTernaryBin_unique {x e j : ℕ} (h : inTernaryBin x e j) :
    e = ternaryExp x ∧ j = (binTag x).1 := by
  obtain ⟨hlo, hhi, hbin_lo, hbin_hi⟩ := h
  have hx : 0 < x := lt_of_lt_of_le (pow_pos (by decide) e) hlo
  have he : e = ternaryExp x := (ternaryExp_unique hlo hhi).symm
  subst he
  obtain ⟨_, _, htag_lo, htag_hi⟩ := inTernaryBin_ternaryExp_binTag hx
  exact ⟨rfl, bin_index_unique_at_scale hbin_lo hbin_hi htag_lo htag_hi⟩

/-- **Unique Cell Partition of `ℕ⁺`**: every `x ≥ 1` belongs to a unique `(e, J) : ℕ × Fin 11`
ternary-scale and 11-bin tag cell. -/
theorem existsUnique_ternaryExp_binTag {x : ℕ} (hx : 0 < x) :
    ∃! p : ℕ × Fin 11, inTernaryBin x p.1 p.2.1 := by
  refine ⟨(ternaryExp x, binTag x), inTernaryBin_ternaryExp_binTag hx, ?_⟩
  rintro ⟨e, J⟩ h
  obtain ⟨he, hj⟩ := inTernaryBin_unique h
  ext
  · exact he
  · exact hj

/-- Exact rational characterization of `binTag x = J` in terms of `ternaryMantissa (x : ℚ)`. -/
theorem binTag_eq_iff_mantissa_bounds {x : ℕ} (hx : 0 < x) (J : Fin 11) :
    binTag x = J ↔
      (10 / 9 : ℚ) ^ (J : ℕ) ≤ ternaryMantissa (x : ℚ) ∧
        ternaryMantissa (x : ℚ) < (10 / 9 : ℚ) ^ ((J : ℕ) + 1) := by
  rw [ternaryMantissa_nat_eq hx]
  let e := ternaryExp x
  have h3e_pos : (0 : ℚ) < (3 : ℚ) ^ e := pow_pos (by norm_num) e
  have h9J_pos : (0 : ℚ) < (9 : ℚ) ^ (J : ℕ) := pow_pos (by norm_num) (J : ℕ)
  have h9J1_pos : (0 : ℚ) < (9 : ℚ) ^ ((J : ℕ) + 1) := pow_pos (by norm_num) ((J : ℕ) + 1)
  have hrat_iff :
      ((10 / 9 : ℚ) ^ (J : ℕ) ≤ (x : ℚ) / (3 : ℚ) ^ e ∧
        (x : ℚ) / (3 : ℚ) ^ e < (10 / 9 : ℚ) ^ ((J : ℕ) + 1)) ↔
      (3 ^ e * 10 ^ (J : ℕ) ≤ 9 ^ (J : ℕ) * x ∧
        9 ^ ((J : ℕ) + 1) * x < 3 ^ e * 10 ^ ((J : ℕ) + 1)) := by
    rw [div_pow, div_pow, div_le_div_iff₀ h9J_pos h3e_pos, div_lt_div_iff₀ h3e_pos h9J1_pos]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : ((3 ^ e * 10 ^ (J : ℕ) : ℕ) : ℚ) ≤ ((9 ^ (J : ℕ) * x : ℕ) : ℚ) := by
        push_cast; linarith
      have h2' : ((9 ^ ((J : ℕ) + 1) * x : ℕ) : ℚ) < ((3 ^ e * 10 ^ ((J : ℕ) + 1) : ℕ) : ℚ) := by
        push_cast; linarith
      exact ⟨by exact_mod_cast h1', by exact_mod_cast h2'⟩
    · rintro ⟨h1, h2⟩
      have h1' : ((3 ^ e * 10 ^ (J : ℕ) : ℕ) : ℚ) ≤ ((9 ^ (J : ℕ) * x : ℕ) : ℚ) := by
        exact_mod_cast h1
      have h2' : ((9 ^ ((J : ℕ) + 1) * x : ℕ) : ℚ) < ((3 ^ e * 10 ^ ((J : ℕ) + 1) : ℕ) : ℚ) := by
        exact_mod_cast h2
      push_cast at h1' h2'
      exact ⟨by linarith, by linarith⟩
  rw [hrat_iff]
  constructor
  · rintro rfl
    obtain ⟨_, _, hlo, hhi⟩ := inTernaryBin_ternaryExp_binTag hx
    exact ⟨hlo, hhi⟩
  · rintro ⟨hlo, hhi⟩
    obtain ⟨he_lo, he_hi⟩ := ternaryExp_bounds hx
    have huniq := (inTernaryBin_unique ⟨he_lo, he_hi, hlo, hhi⟩).2
    exact Fin.ext huniq.symm

/-- Every `x ≥ 1` lies in `[3 ^ e * (10 / 9) ^ J, min (3 ^ (e + 1)) (3 ^ e * (10 / 9) ^ (J + 1)))`
for `e = ternaryExp x` and `J = binTag x`. -/
theorem nat_in_bin_rational_interval {x : ℕ} (hx : 0 < x) :
    (3 : ℚ) ^ ternaryExp x * (10 / 9 : ℚ) ^ (binTag x).1 ≤ (x : ℚ) ∧
      (x : ℚ) < min ((3 : ℚ) ^ (ternaryExp x + 1))
        ((3 : ℚ) ^ ternaryExp x * (10 / 9 : ℚ) ^ ((binTag x).1 + 1)) := by
  obtain ⟨hm_lo, hm_hi⟩ := (binTag_eq_iff_mantissa_bounds hx (binTag x)).mp rfl
  rw [ternaryMantissa_nat_eq hx] at hm_lo hm_hi
  have h3e_pos : (0 : ℚ) < (3 : ℚ) ^ ternaryExp x := pow_pos (by norm_num) _
  have hlo : (3 : ℚ) ^ ternaryExp x * (10 / 9 : ℚ) ^ (binTag x).1 ≤ (x : ℚ) := by
    have := (le_div_iff₀ h3e_pos).mp hm_lo
    linarith
  have hhi2 : (x : ℚ) < (3 : ℚ) ^ ternaryExp x * (10 / 9 : ℚ) ^ ((binTag x).1 + 1) := by
    have := (div_lt_iff₀ h3e_pos).mp hm_hi
    linarith
  have hhi1 : (x : ℚ) < (3 : ℚ) ^ (ternaryExp x + 1) := by
    exact_mod_cast (ternaryExp_bounds hx).2
  exact ⟨hlo, lt_min hhi1 hhi2⟩

/-- **Same-Cell Narrow-Window Ratio Bound**: any two positive integers `x₁, x₂` in the same
`(ternaryExp, binTag)` cell satisfy `9 * x₂ < 10 * x₁` (in both orders!). -/
theorem same_cell_narrow_ratio {x₁ x₂ : ℕ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (he : ternaryExp x₁ = ternaryExp x₂) (hb : binTag x₁ = binTag x₂) :
    9 * x₂ < 10 * x₁ := by
  obtain ⟨_, _, hlo₁, _⟩ := inTernaryBin_ternaryExp_binTag hx₁
  obtain ⟨_, _, _, hhi₂⟩ := inTernaryBin_ternaryExp_binTag hx₂
  rw [← he, ← hb] at hhi₂
  let J := (binTag x₁).1
  have h9J_pos : 0 < 9 ^ J := pow_pos (by decide) J
  have hmul : 9 ^ J * (9 * x₂) < 9 ^ J * (10 * x₁) := by
    calc 9 ^ J * (9 * x₂) = 9 ^ (J + 1) * x₂ := by rw [pow_succ]; ring
      _ < 3 ^ ternaryExp x₁ * 10 ^ (J + 1) := hhi₂
      _ = 10 * (3 ^ ternaryExp x₁ * 10 ^ J) := by rw [pow_succ]; ring
      _ ≤ 10 * (9 ^ J * x₁) := Nat.mul_le_mul_left 10 hlo₁
      _ = 9 ^ J * (10 * x₁) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- **Same-Bin Scaled Narrow-Window Ratio Bound**: any two positive integers `x₁, x₂` with the
same 11-bin tag `binTag x₁ = binTag x₂` (at arbitrary ternary scales `e₁, e₂`) satisfy
`3 ^ ternaryExp x₁ * (9 * x₂) < 3 ^ ternaryExp x₂ * (10 * x₁)`. -/
theorem same_bin_scaled_narrow_ratio {x₁ x₂ : ℕ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hb : binTag x₁ = binTag x₂) :
    3 ^ ternaryExp x₁ * (9 * x₂) < 3 ^ ternaryExp x₂ * (10 * x₁) := by
  obtain ⟨_, _, hlo₁, _⟩ := inTernaryBin_ternaryExp_binTag hx₁
  obtain ⟨_, _, _, hhi₂⟩ := inTernaryBin_ternaryExp_binTag hx₂
  rw [← hb] at hhi₂
  let J := (binTag x₁).1
  let e₁ := ternaryExp x₁
  let e₂ := ternaryExp x₂
  have hmul : 9 ^ J * (3 ^ e₁ * (9 * x₂)) < 9 ^ J * (3 ^ e₂ * (10 * x₁)) := by
    calc 9 ^ J * (3 ^ e₁ * (9 * x₂))
        = 3 ^ e₁ * (9 ^ (J + 1) * x₂) := by rw [pow_succ]; ring
      _ < 3 ^ e₁ * (3 ^ e₂ * 10 ^ (J + 1)) :=
          Nat.mul_lt_mul_of_pos_left hhi₂ (pow_pos (by decide) e₁)
      _ = (3 ^ e₂ * 10) * (3 ^ e₁ * 10 ^ J) := by rw [pow_succ]; ring
      _ ≤ (3 ^ e₂ * 10) * (9 ^ J * x₁) := Nat.mul_le_mul_left _ hlo₁
      _ = 9 ^ J * (3 ^ e₂ * (10 * x₁)) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-! ### Scale-Invariant Lift of `windowGate` Across `(0, ∞)` via `binScale J = 10 ^ J` -/

/-- Natural-number reference scale `10 ^ J` for bin `J : Fin 11`. Because `(10 / 9) ^ J =
10 ^ J / 3 ^ (2J)` differs from `10 ^ J` by an integer power of `3`, `windowGate (10 ^ J) s`
evaluates the exact `W1763` §3 Eq. (4) conditional test at `L = (10 / 9) ^ J` across **all**
ternary scales `e ∈ ℕ` simultaneously! -/
def binScale (J : Fin 11) : ℕ :=
  10 ^ (J : ℕ)

lemma binScale_pos (J : Fin 11) : 0 < binScale J :=
  pow_pos (by decide) (J : ℕ)

/-- The `W1763` §3 Eq. (4) bin-conditioned two-trit test `f_J(v) = windowGate (10 ^ J) s v`. -/
noncomputable def binGate (J : Fin 11) (s v : ℕ) : ℤ :=
  windowGate (binScale J) s v

/-- The `W1763` §3 Eq. (4) restricted bin-conditioned test `b_J(v) = 1_{v > 2} f_J(v)`. -/
noncomputable def binGateOutside12 (J : Fin 11) (s v : ℕ) : ℤ :=
  windowGateOutside12 (binScale J) s v

/-- Every `x ≥ 1` decomposes modulo powers of `3` relative to `binScale (binTag x)` into a reduced
factor `α ∈ [1, 10 / 9)` times `3 ^ (ternaryExp x - 2 * binTag x)`. -/
lemma exists_bin_phase_factor {x : ℕ} (hx : 0 < x) :
    ∃ α : ℚ, ∃ m : ℤ,
      (1 : ℚ) ≤ α ∧ α < 10 / 9 ∧
        (x : ℚ) / (binScale (binTag x) : ℚ) = α * (3 : ℚ) ^ m := by
  let J := binTag x
  let e := ternaryExp x
  obtain ⟨hm_lo, hm_hi⟩ := (binTag_eq_iff_mantissa_bounds hx J).mp rfl
  let α : ℚ := ternaryMantissa (x : ℚ) / (10 / 9 : ℚ) ^ (J : ℕ)
  have h109_pos : (0 : ℚ) < (10 / 9 : ℚ) ^ (J : ℕ) := pow_pos (by norm_num) (J : ℕ)
  have hα_lo : (1 : ℚ) ≤ α := (one_le_div h109_pos).mpr hm_lo
  have hα_hi : α < 10 / 9 := by
    dsimp [α]
    rw [div_lt_iff₀ h109_pos]
    simpa only [pow_succ'] using hm_hi
  refine ⟨α, (e : ℤ) - 2 * ((J : ℕ) : ℤ), hα_lo, hα_hi, ?_⟩
  dsimp [α, binScale]
  rw [ternaryMantissa_nat_eq hx, div_pow, zpow_sub₀ (by norm_num : (3 : ℚ) ≠ 0), zpow_natCast]
  have h3_2J : (3 : ℚ) ^ (2 * ((J : ℕ) : ℤ)) = (9 : ℚ) ^ (J : ℕ) := by
    rw [zpow_mul, show (3 : ℚ) ^ (2 : ℤ) = 9 by norm_num, zpow_natCast]
  rw [h3_2J]
  push_cast
  have h3e_ne : (3 : ℚ) ^ e ≠ 0 := pow_ne_zero e (by norm_num)
  have h9J_ne : (9 : ℚ) ^ (J : ℕ) ≠ 0 := pow_ne_zero (J : ℕ) (by norm_num)
  have h10J_ne : (10 : ℚ) ^ (J : ℕ) ≠ 0 := pow_ne_zero (J : ℕ) (by norm_num)
  field_simp
  dsimp only [J, e]
  ring

/-- Date-`s` pass lemma across **all** positive integers: `oddProduct x s < 3 / 2` forces
`binGate (binTag x) s (T₁^[s] x) = 1`. -/
theorem binGate_eq_one_of_product_lt {x s : ℕ} (hx : 0 < x)
    (hPs : oddProduct x s < 3 / 2) :
    binGate (binTag x) s (T₁^[s] x) = 1 := by
  obtain ⟨α, m, hα_lo, hα_hi, hx_div⟩ := exists_bin_phase_factor hx
  have hTs_pos : 0 < T₁^[s] x := iterate_T₁_pos hx s
  have hP_lo : (1 : ℚ) ≤ oddProduct x s := one_le_oddProduct hx s
  let γ : ℚ := α * oddProduct x s
  have hγ_lo : (1 : ℚ) ≤ γ := by
    calc (1 : ℚ) = 1 * 1 := by norm_num
      _ ≤ γ := mul_le_mul hα_lo hP_lo (by norm_num) (by linarith)
  have hγ_hi : γ < 5 / 3 := by
    calc γ < (10 / 9) * oddProduct x s := mul_lt_mul_of_pos_right hα_hi (by linarith)
      _ < (10 / 9) * (3 / 2) := mul_lt_mul_of_pos_left hPs (by norm_num)
      _ = 5 / 3 := by norm_num
  let K := Collatz.Cycles.oddCount x s
  have harg : ((2 : ℚ) ^ s * (T₁^[s] x : ℚ)) / (binScale (binTag x) : ℚ) =
      γ * (3 : ℚ) ^ (m + (K : ℤ)) := by
    rw [iterate_T₁_eq_mul_oddProduct hx s]
    have hrew : ((2 : ℚ) ^ s * ((x : ℚ) * ((3 : ℚ) ^ K / (2 : ℚ) ^ s) * oddProduct x s)) /
        (binScale (binTag x) : ℚ) =
        ((x : ℚ) / (binScale (binTag x) : ℚ)) * oddProduct x s * (3 : ℚ) ^ K := by
      have h2s_ne : (2 : ℚ) ^ s ≠ 0 := pow_ne_zero s (by norm_num)
      field_simp
    rw [hrew, hx_div, zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0), zpow_natCast]
    dsimp [γ]; ring
  have hm_eq : ternaryMantissa (((2 : ℚ) ^ s * (T₁^[s] x : ℚ)) / (binScale (binTag x) : ℚ)) = γ := by
    rw [harg, ternaryMantissa_mul_zpow (lt_of_lt_of_le (by norm_num) hγ_lo),
      ternaryMantissa_eq_self hγ_lo (by linarith)]
  unfold binGate windowGate
  rw [if_pos ⟨binScale_pos (binTag x), hTs_pos, by linarith⟩]

/-- Date-`(s + d)` fail lemma across **all** positive integers for any lag `d` in the
`[5 / 3, 9 / 5]` mantissa band: `oddProduct x (s + d) < 3 / 2` forces
`binGate (binTag x) s (T₁^[s + d] x) = 0`. -/
theorem binGate_add_lag_eq_zero_of_mantissa_band {x s d : ℕ} (hx : 0 < x)
    (hd_lo : (5 / 3 : ℚ) ≤ ternaryMantissa ((1 / 2 : ℚ) ^ d))
    (hd_hi : ternaryMantissa ((1 / 2 : ℚ) ^ d) ≤ 9 / 5)
    (hPsd : oddProduct x (s + d) < 3 / 2) :
    binGate (binTag x) s (T₁^[s + d] x) = 0 := by
  obtain ⟨α, m, hα_lo, hα_hi, hx_div⟩ := exists_bin_phase_factor hx
  have h2d_pos : (0 : ℚ) < (1 / 2 : ℚ) ^ d := pow_pos (by norm_num) d
  obtain ⟨kd, hkd_lo, hkd_hi⟩ := exists_rescale_into_one_three h2d_pos
  let μ : ℚ := ternaryMantissa ((1 / 2 : ℚ) ^ d)
  have hμ_eq : μ = (1 / 2 : ℚ) ^ d * (3 : ℚ) ^ kd :=
    ternaryMantissa_eq_of_bounds h2d_pos hkd_lo hkd_hi
  have hP_lo : (1 : ℚ) ≤ oddProduct x (s + d) := one_le_oddProduct hx (s + d)
  have hαP_lo : (1 : ℚ) ≤ α * oddProduct x (s + d) := by
    calc (1 : ℚ) = 1 * 1 := by norm_num
      _ ≤ α * oddProduct x (s + d) := mul_le_mul hα_lo hP_lo (by norm_num) (by linarith)
  have hαP_hi : α * oddProduct x (s + d) < 5 / 3 := by
    calc α * oddProduct x (s + d)
        < (10 / 9) * oddProduct x (s + d) := mul_lt_mul_of_pos_right hα_hi (by linarith)
      _ < (10 / 9) * (3 / 2) := mul_lt_mul_of_pos_left hPsd (by norm_num)
      _ = 5 / 3 := by norm_num
  let β : ℚ := μ * (α * oddProduct x (s + d))
  have hβ_lo : (5 / 3 : ℚ) ≤ β := by
    calc (5 / 3 : ℚ) = (5 / 3) * 1 := by norm_num
      _ ≤ μ * (α * oddProduct x (s + d)) := mul_le_mul hd_lo hαP_lo (by norm_num) (by linarith)
  have hβ_hi : β < 3 := by
    calc β < μ * (5 / 3) := mul_lt_mul_of_pos_left hαP_hi (by linarith)
      _ ≤ (9 / 5) * (5 / 3) := mul_le_mul_of_nonneg_right hd_hi (by norm_num)
      _ = 3 := by norm_num
  let K := Collatz.Cycles.oddCount x (s + d)
  have harg : ((2 : ℚ) ^ s * (T₁^[s + d] x : ℚ)) / (binScale (binTag x) : ℚ) =
      β * (3 : ℚ) ^ (m + (K : ℤ) - kd) := by
    rw [iterate_T₁_eq_mul_oddProduct hx (s + d)]
    have hrew : ((2 : ℚ) ^ s * ((x : ℚ) * ((3 : ℚ) ^ K / (2 : ℚ) ^ (s + d)) *
        oddProduct x (s + d))) / (binScale (binTag x) : ℚ) =
        (1 / 2 : ℚ) ^ d * ((x : ℚ) / (binScale (binTag x) : ℚ)) *
          oddProduct x (s + d) * (3 : ℚ) ^ K := by
      rw [pow_add (2 : ℚ) s d, one_div_pow]
      have h2s_ne : (2 : ℚ) ^ s ≠ 0 := pow_ne_zero s (by norm_num)
      have h2d_ne : (2 : ℚ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
      field_simp
    rw [hrew, hx_div]
    dsimp [β]
    rw [hμ_eq, zpow_sub₀ (by norm_num : (3 : ℚ) ≠ 0), zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0),
      zpow_natCast]
    have h3kd_ne : (3 : ℚ) ^ kd ≠ 0 := (zpow_pos (by norm_num) kd).ne'
    field_simp
  have hm_eq :
      ternaryMantissa (((2 : ℚ) ^ s * (T₁^[s + d] x : ℚ)) / (binScale (binTag x) : ℚ)) = β := by
    rw [harg, ternaryMantissa_mul_zpow (lt_of_lt_of_le (by norm_num) hβ_lo),
      ternaryMantissa_eq_self (by linarith) hβ_hi]
  unfold binGate windowGate
  rw [if_neg (fun h => by rw [hm_eq] at h; linarith [h.2.2])]

lemma ternaryMantissa_inv_sixteen :
    ternaryMantissa ((1 / 2 : ℚ) ^ 4) = 27 / 16 := by
  have hpos : (0 : ℚ) < (1 / 2 : ℚ) ^ 4 := by norm_num
  have hscale : (1 / 2 : ℚ) ^ 4 * (3 : ℚ) ^ (3 : ℤ) = 27 / 16 := by norm_num
  rw [← hscale]
  refine ternaryMantissa_eq_of_bounds hpos (k := 3) ?_ ?_ <;>
    rw [hscale] <;> norm_num

/-- Date-`(s + 4)` fail lemma across **all** positive integers: `oddProduct x (s + 4) < 3 / 2`
forces `binGate (binTag x) s (T₁^[s + 4] x) = 0`. -/
theorem binGate_add_four_eq_zero_of_product_lt {x s : ℕ} (hx : 0 < x)
    (hPs4 : oddProduct x (s + 4) < 3 / 2) :
    binGate (binTag x) s (T₁^[s + 4] x) = 0 :=
  binGate_add_lag_eq_zero_of_mantissa_band hx
    (by rw [ternaryMantissa_inv_sixteen]; norm_num)
    (by rw [ternaryMantissa_inv_sixteen]; norm_num)
    hPs4

/-- **Same-Bin Disjoint Transient Supports Across `(0, ∞)`**: under `N2630ProductBound`, for ANY
two positive integers `x₁, x₂ ≥ 1` (at arbitrary, possibly different ternary scales!) with
`binTag x₁ = binTag x₂`, if `x₁` is unrepeated and above `1` up to `s` and `x₂` is unrepeated and
above `1` up to `s + 4`, then `T₁^[s] x₁ ≠ T₁^[s + 4] x₂`. -/
theorem same_bin_disjoint_transient_supports (hP : N2630ProductBound)
    {x₁ x₂ s : ℕ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hb : binTag x₁ = binTag x₂)
    (h₁_gt1 : ∀ i < s, 1 < T₁^[i] x₁)
    (h₁_dist : ∀ i j : ℕ, i < j → j < s →
      T₁^[i] x₁ % 2 = 1 → T₁^[j] x₁ % 2 = 1 → T₁^[i] x₁ ≠ T₁^[j] x₁)
    (h₂_gt1 : ∀ i < s + 4, 1 < T₁^[i] x₂)
    (h₂_dist : ∀ i j : ℕ, i < j → j < s + 4 →
      T₁^[i] x₂ % 2 = 1 → T₁^[j] x₂ % 2 = 1 → T₁^[i] x₂ ≠ T₁^[j] x₂) :
    T₁^[s] x₁ ≠ T₁^[s + 4] x₂ := by
  have hP₁ : oddProduct x₁ s < 3 / 2 := lt_trans (hP x₁ s h₁_gt1 h₁_dist) (by norm_num)
  have hP₂ : oddProduct x₂ (s + 4) < 3 / 2 :=
    lt_trans (hP x₂ (s + 4) h₂_gt1 h₂_dist) (by norm_num)
  have hg₁ : binGate (binTag x₁) s (T₁^[s] x₁) = 1 := binGate_eq_one_of_product_lt hx₁ hP₁
  have hg₂ : binGate (binTag x₁) s (T₁^[s + 4] x₂) = 0 := by
    rw [hb]; exact binGate_add_four_eq_zero_of_product_lt hx₂ hP₂
  intro heq
  rw [heq] at hg₁
  omega

/-- Auxiliary lemma: for any `x > 0` under `VerifiedBelow (2 ^ 36)` and `N2630ProductBound`
(with **no** `ReachesOne x` hypothesis), if `h + 4 ≤ 183300000000`, then
`binGateOutside12 (binTag x) h (T₁^[h] x) = if 2 < T₁^[h] x then 1 else 0` and
`binGateOutside12 (binTag x) h (T₁^[h + 4] x) = 0`. -/
lemma binGateOutside12_eval_up_to_183B
    (hV : VerifiedBelow (2 ^ 36)) (hP : N2630ProductBound)
    {x h : ℕ} (hx : 0 < x) (hh : h + 4 ≤ 183300000000) :
    binGateOutside12 (binTag x) h (T₁^[h] x) = (if 2 < T₁^[h] x then 1 else 0) ∧
      binGateOutside12 (binTag x) h (T₁^[h + 4] x) = 0 := by
  by_cases hR : ReachesOne x
  · by_cases hle1 : firstHitT₁ x ≤ h + 1
    · obtain ⟨hle2, heq4⟩ := iterate_add_four_eq_of_firstHitT₁_le_add_one hx hR hle1
      have hnot_gt2 : ¬ (2 < T₁^[h] x) := by omega
      have h0 : binGateOutside12 (binTag x) h (T₁^[h] x) = 0 := by
        unfold binGateOutside12 windowGateOutside12
        rw [if_neg hnot_gt2]
      refine ⟨by rw [h0, if_neg hnot_gt2], ?_⟩
      rw [heq4, h0]
    · have hge2 : h + 2 ≤ firstHitT₁ x := by omega
      have hgt2 : 2 < T₁^[h] x := (two_lt_iterate_iff_add_two_le_firstHitT₁ hx hR).mpr hge2
      have hPh : oddProduct x h < 3 / 2 :=
        lt_trans
          (hP x h
            (fun i hi => one_lt_iterate_of_lt_firstHitT₁ hx hR (by omega))
            (fun i j hij hj _ _ => iterate_ne_before_firstHitT₁ hx hR hij (by omega)))
          (by norm_num)
      have hg_h : binGateOutside12 (binTag x) h (T₁^[h] x) = 1 := by
        unfold binGateOutside12 windowGateOutside12
        rw [if_pos hgt2]
        exact binGate_eq_one_of_product_lt hx hPh
      have hg_h4 : binGateOutside12 (binTag x) h (T₁^[h + 4] x) = 0 := by
        by_cases hle3 : firstHitT₁ x ≤ h + 3
        · have hnot4 : ¬ (2 < T₁^[h + 4] x) := by
            rw [two_lt_iterate_iff_add_two_le_firstHitT₁ hx hR]; omega
          unfold binGateOutside12 windowGateOutside12
          rw [if_neg hnot4]
        · have hPh4 : oddProduct x (h + 4) < 3 / 2 :=
            lt_trans
              (hP x (h + 4)
                (fun i hi => one_lt_iterate_of_lt_firstHitT₁ hx hR (by omega))
                (fun i j hij hj _ _ => iterate_ne_before_firstHitT₁ hx hR hij (by omega)))
              (by norm_num)
          unfold binGateOutside12 windowGateOutside12
          split_ifs
          · exact binGate_add_four_eq_zero_of_product_lt hx hPh4
          · rfl
      exact ⟨by rw [hg_h, if_pos hgt2], hg_h4⟩
  · have hF_all : ∀ i : ℕ, 2 ^ 36 ≤ T₁^[i] x := floor_le_iterate_of_not_reachesOne hV hx hR
    have hgt2 : 2 < T₁^[h] x := lt_of_lt_of_le (by decide : 2 < 2 ^ 36) (hF_all h)
    have hPh4 : oddProduct x (h + 4) < 3 / 2 :=
      oddProduct_lt_three_halves_up_to_183B hx hh (fun i _ => hF_all i)
    have hPh : oddProduct x h < 3 / 2 :=
      lt_of_le_of_lt (oddProduct_mono hx (by omega : h ≤ h + 4)) hPh4
    have hg_h : binGateOutside12 (binTag x) h (T₁^[h] x) = 1 := by
      unfold binGateOutside12 windowGateOutside12
      rw [if_pos hgt2]
      exact binGate_eq_one_of_product_lt hx hPh
    have hg_h4 : binGateOutside12 (binTag x) h (T₁^[h + 4] x) = 0 := by
      unfold binGateOutside12 windowGateOutside12
      split_ifs
      · exact binGate_add_four_eq_zero_of_product_lt hx hPh4
      · rfl
    exact ⟨by rw [hg_h, if_pos hgt2], hg_h4⟩

/-- **`W1763` §3 Eq. (4) — Earlier Eleven-Bin Tag Exact Pointwise Identity Through `183.3B` Steps.**
Assuming `VerifiedBelow (2 ^ 36)` and `N2630ProductBound`, for **every** positive integer `x ≥ 1`
(of arbitrary height, with **no** `ReachesOne x` assumption!), **every** earlier tag date `r : ℕ`,
and **every** elapsed horizon `h` with `h + 4 ≤ 183,300,000,000` (representing date `s = r + h`),
recording `J = binTag (T₁^[r] x)` gives
`binGateOutside12 J h (T₁^[r + h] x) - binGateOutside12 J h (T₁^[r + h + 4] x) =
  if 2 < T₁^[r + h] x then 1 else 0`. -/
theorem same_bin_outside12_sub_eq_indicator_up_to_183B
    (hV : VerifiedBelow (2 ^ 36)) (hP : N2630ProductBound)
    {x : ℕ} (hx : 0 < x) (r h : ℕ) (hh : h + 4 ≤ 183300000000) :
    let J := binTag (T₁^[r] x)
    binGateOutside12 J h (T₁^[r + h] x) - binGateOutside12 J h (T₁^[r + h + 4] x) =
      if 2 < T₁^[r + h] x then 1 else 0 := by
  have hy_pos : 0 < T₁^[r] x := iterate_T₁_pos hx r
  have hstep1 : T₁^[r + h] x = T₁^[h] (T₁^[r] x) := by
    rw [Nat.add_comm r h, Function.iterate_add_apply]
  have hstep2 : T₁^[r + h + 4] x = T₁^[h + 4] (T₁^[r] x) := by
    rw [show r + h + 4 = (h + 4) + r by omega, Function.iterate_add_apply]
  dsimp only
  rw [hstep1, hstep2]
  obtain ⟨h1, h2⟩ := binGateOutside12_eval_up_to_183B hV hP hy_pos hh
  rw [h1, h2, sub_zero]

/-- **Same-Bin Pointwise Four-Step Separation Through `183.3B` Steps (No `ReachesOne` Needed)**:
under `VerifiedBelow (2 ^ 36)` and `N2630ProductBound`, for ANY `x₁, x₂ ≥ 1` with
`binTag x₁ = binTag x₂` and ANY `s` with `s + 4 ≤ 183,300,000,000`,
`2 < T₁^[s] x₁ → T₁^[s + 4] x₂ ≠ T₁^[s] x₁`. -/
theorem same_bin_ne_add_four_up_to_183B
    (hV : VerifiedBelow (2 ^ 36)) (hP : N2630ProductBound)
    {x₁ x₂ s : ℕ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hb : binTag x₁ = binTag x₂) (hs : s + 4 ≤ 183300000000)
    (hgt2 : 2 < T₁^[s] x₁) :
    T₁^[s + 4] x₂ ≠ T₁^[s] x₁ := by
  have hg₁ := (binGateOutside12_eval_up_to_183B hV hP hx₁ hs).1
  rw [if_pos hgt2] at hg₁
  have hg₂ := (binGateOutside12_eval_up_to_183B hV hP hx₂ hs).2
  rw [← hb] at hg₂
  intro heq
  rw [heq] at hg₂
  omega

/-- **Same-Bin Unbounded-Time Four-Step Separation on Convergent Trajectories**:
under `N2630ProductBound` alone, for ANY `x₁, x₂ ≥ 1` with `binTag x₁ = binTag x₂`,
`ReachesOne x₁`, `ReachesOne x₂`, and **every** `s : ℕ` (no horizon cap),
`2 < T₁^[s] x₁ → T₁^[s + 4] x₂ ≠ T₁^[s] x₁`. -/
theorem same_bin_ne_add_four_of_reachesOne (hP : N2630ProductBound)
    {x₁ x₂ s : ℕ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hb : binTag x₁ = binTag x₂)
    (hR₁ : ReachesOne x₁) (hR₂ : ReachesOne x₂)
    (hgt2 : 2 < T₁^[s] x₁) :
    T₁^[s + 4] x₂ ≠ T₁^[s] x₁ := by
  intro heq
  have hge2₁ : s + 2 ≤ firstHitT₁ x₁ :=
    (two_lt_iterate_iff_add_two_le_firstHitT₁ hx₁ hR₁).mp hgt2
  have hgt2₂ : 2 < T₁^[s + 4] x₂ := by rwa [heq]
  have hge2₂ : (s + 4) + 2 ≤ firstHitT₁ x₂ :=
    (two_lt_iterate_iff_add_two_le_firstHitT₁ hx₂ hR₂).mp hgt2₂
  have hne := same_bin_disjoint_transient_supports (s := s) hP hx₁ hx₂ hb
    (fun i hi => one_lt_iterate_of_lt_firstHitT₁ hx₁ hR₁ (by omega))
    (fun i j hij hj _ _ => iterate_ne_before_firstHitT₁ hx₁ hR₁ hij (by omega))
    (fun i hi => one_lt_iterate_of_lt_firstHitT₁ hx₂ hR₂ (by omega))
    (fun i j hij hj _ _ => iterate_ne_before_firstHitT₁ hx₂ hR₂ hij (by omega))
  exact hne heq.symm

/-- **Same-Bin No First-Hit-to-`1` Difference of Four Across `(0, ∞)`**:
under `N2630ProductBound`, no two convergent positive integers `x₁, x₂ ≥ 1` with
`binTag x₁ = binTag x₂` can satisfy `firstHitT₁ x₂ = firstHitT₁ x₁ + 4`. -/
theorem same_bin_no_firstHitT₁_diff_four (hP : N2630ProductBound)
    {x₁ x₂ : ℕ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hb : binTag x₁ = binTag x₂)
    (hR₁ : ReachesOne x₁) (hR₂ : ReachesOne x₂) :
    firstHitT₁ x₂ ≠ firstHitT₁ x₁ + 4 := by
  intro hdiff
  let s := firstHitT₁ x₁
  have hne := same_bin_disjoint_transient_supports hP hx₁ hx₂ hb
    (fun i hi => one_lt_iterate_of_lt_firstHitT₁ hx₁ hR₁ hi)
    (fun i j hij hj _ _ => iterate_ne_before_firstHitT₁ hx₁ hR₁ hij hj)
    (fun i hi => one_lt_iterate_of_lt_firstHitT₁ hx₂ hR₂ (by omega))
    (fun i j hij hj _ _ => iterate_ne_before_firstHitT₁ hx₂ hR₂ hij (by omega))
  have h1 : T₁^[s] x₁ = 1 := iterate_firstHitT₁_eq_one hx₁ hR₁
  have h2 : T₁^[s + 4] x₂ = 1 := by
    change T₁^[firstHitT₁ x₁ + 4] x₂ = 1
    rw [← hdiff]
    exact iterate_firstHitT₁_eq_one hx₂ hR₂
  exact hne (h1.trans h2.symm)

/-- First entry date `τ_{1,2}(x)` into `{1, 2}` under `T₁` (`0` if `x` never enters `{1, 2}`). -/
noncomputable def firstHit12 (x : ℕ) : ℕ :=
  if h : ∃ k : ℕ, T₁^[k] x ≤ 2 then Nat.find h else 0

/-- Every convergent start `x > 1` enters `{1, 2}` through `2` (never directly at `1`), so
`firstHitT₁ x = firstHit12 x + 1`. -/
theorem firstHitT₁_eq_firstHit12_add_one {x : ℕ} (hx : 1 < x) (hR : ReachesOne x) :
    firstHitT₁ x = firstHit12 x + 1 := by
  have hx0 : 0 < x := by omega
  have hhit1 : T₁^[firstHitT₁ x] x = 1 := iterate_firstHitT₁_eq_one hx0 hR
  have hex12 : ∃ k : ℕ, T₁^[k] x ≤ 2 := ⟨firstHitT₁ x, by omega⟩
  have hf12_spec : T₁^[firstHit12 x] x ≤ 2 := by
    unfold firstHit12; rw [dif_pos hex12]; exact Nat.find_spec hex12
  have hf12_min : ∀ j < firstHit12 x, 2 < T₁^[j] x := by
    intro j hj
    unfold firstHit12 at hj
    rw [dif_pos hex12] at hj
    have hnot := Nat.find_min hex12 hj
    omega
  have hpos_t1 : 0 < firstHitT₁ x := by
    by_contra h0
    have heq0 : firstHitT₁ x = 0 := by omega
    rw [heq0] at hhit1
    change x = 1 at hhit1
    omega
  -- At step firstHitT₁ x - 1, the state must be 2 (since T₁ y = 1 ↔ y = 2)
  have hprev2 : T₁^[firstHitT₁ x - 1] x = 2 := by
    have hsucc : T₁^[(firstHitT₁ x - 1) + 1] x = 1 := by
      rwa [Nat.sub_add_cancel hpos_t1]
    rw [Function.iterate_succ_apply'] at hsucc
    exact T₁_eq_one_iff.mp hsucc
  -- No j < firstHitT₁ x - 1 can satisfy T₁^[j] x ≤ 2
  have hle_t1 : firstHitT₁ x - 1 ≤ firstHit12 x := by
    by_contra hlt
    have hlt' : firstHit12 x < firstHitT₁ x - 1 := by omega
    have hpos_v : 0 < T₁^[firstHit12 x] x := iterate_T₁_pos hx0 (firstHit12 x)
    have hne1 : T₁^[firstHit12 x] x ≠ 1 :=
      iterate_ne_one_of_lt_firstHitT₁ hx0 hR (by omega)
    have heq2 : T₁^[firstHit12 x] x = 2 := by omega
    have hnext1 : T₁^[firstHit12 x + 1] x = 1 := by
      rw [Function.iterate_succ_apply', heq2]; decide
    exact iterate_ne_one_of_lt_firstHitT₁ hx0 hR (by omega) hnext1
  have hge_t1 : firstHit12 x ≤ firstHitT₁ x - 1 := by
    by_contra hgt
    have := hf12_min (firstHitT₁ x - 1) (by omega)
    omega
  omega

/-- **Same-Bin No First-`{1, 2}`-Entry Difference of Four**:
under `N2630ProductBound`, for ANY `x₁ > 1` and `x₂ ≥ 1` with `binTag x₁ = binTag x₂`,
`ReachesOne x₁`, and `ReachesOne x₂`, `firstHit12 x₂ ≠ firstHit12 x₁ + 4`.
(Note `x₁ > 1` is sharp because `x₁ = 1` starts at `1` with `firstHit12 1 = 0`, whereas `x₂ = 3`
has `binTag 3 = 0 = binTag 1` and enters `{1, 2}` at `2` at step `firstHit12 3 = 4`.) -/
theorem same_bin_no_firstHit12_diff_four (hP : N2630ProductBound)
    {x₁ x₂ : ℕ} (hx₁ : 1 < x₁) (hx₂ : 0 < x₂)
    (hb : binTag x₁ = binTag x₂)
    (hR₁ : ReachesOne x₁) (hR₂ : ReachesOne x₂) :
    firstHit12 x₂ ≠ firstHit12 x₁ + 4 := by
  intro hdiff
  have hx₂_gt1 : 1 < x₂ := by
    by_contra hle1
    have hx₂_eq1 : x₂ = 1 := by omega
    have hf0 : firstHit12 1 = 0 := by
      have hex : ∃ k : ℕ, T₁^[k] 1 ≤ 2 := ⟨0, by decide⟩
      unfold firstHit12
      rw [dif_pos hex]
      exact Nat.eq_zero_of_le_zero (Nat.find_min' hex (m := 0) (by decide))
    rw [hx₂_eq1, hf0] at hdiff
    omega
  have ht₁ := firstHitT₁_eq_firstHit12_add_one hx₁ hR₁
  have ht₂ := firstHitT₁_eq_firstHit12_add_one hx₂_gt1 hR₂
  exact same_bin_no_firstHitT₁_diff_four hP (by omega) hx₂ hb hR₁ hR₂ (by omega)

/-! ### Finite 11-Bin Partition & Cauchy–Schwarz Concentration -/

/-- The `J`-th 11-bin fiber `{x ∈ S : binTag x = J}` of any finite set `S : Finset ℕ`. -/
def binFiber (S : Finset ℕ) (J : Fin 11) : Finset ℕ :=
  S.filter (fun x => binTag x = J)

/-- Exact 11-bin partition identity for any real-valued weight `w : ℕ → ℝ` on `S : Finset ℕ`. -/
theorem sum_binFiber_eq (S : Finset ℕ) (w : ℕ → ℝ) :
    ∑ J : Fin 11, (∑ x ∈ binFiber S J, w x) = ∑ x ∈ S, w x := by
  unfold binFiber
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp

/-- Elementary Cauchy–Schwarz inequality on `Fin 11 → ℝ`:
`(∑ J, b J) ^ 2 ≤ 11 * ∑ J, (b J) ^ 2`. -/
lemma sq_sum_fin11_le (b : Fin 11 → ℝ) :
    (∑ J : Fin 11, b J) ^ 2 ≤ 11 * ∑ J : Fin 11, (b J) ^ 2 := by
  have hnonneg : (0 : ℝ) ≤ ∑ i : Fin 11, ∑ j : Fin 11, (b i - b j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hcard : ((Finset.univ : Finset (Fin 11)).card : ℝ) = 11 := by norm_num
  have hinner : ∀ i : Fin 11, ∑ j : Fin 11, (b i - b j) ^ 2 =
      11 * (b i) ^ 2 - 2 * b i * (∑ j : Fin 11, b j) + ∑ j : Fin 11, (b j) ^ 2 := by
    intro i
    have hsub : ∀ j : Fin 11, (b i - b j) ^ 2 = (b i) ^ 2 - 2 * b i * b j + (b j) ^ 2 :=
      fun _ => by ring
    simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, ← Finset.mul_sum]
    rw [nsmul_eq_mul, hcard]
  have hexpand : ∑ i : Fin 11, ∑ j : Fin 11, (b i - b j) ^ 2 =
      2 * (11 * (∑ i : Fin 11, (b i) ^ 2) - (∑ i : Fin 11, b i) ^ 2) := by
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [nsmul_eq_mul, hcard]
    ring
  linarith

/-- **Finite 11-Bin Cauchy–Schwarz Concentration Bound**:
`(∑ x ∈ S, w x) ^ 2 ≤ 11 * ∑ J : Fin 11, (∑ x ∈ binFiber S J, w x) ^ 2`. -/
theorem sq_sum_le_eleven_mul_sum_sq_binFiber (S : Finset ℕ) (w : ℕ → ℝ) :
    (∑ x ∈ S, w x) ^ 2 ≤ 11 * ∑ J : Fin 11, (∑ x ∈ binFiber S J, w x) ^ 2 := by
  rw [← sum_binFiber_eq S w]
  exact sq_sum_fin11_le (fun J => ∑ x ∈ binFiber S J, w x)

/-- **11-Bin Pigeonhole / Maximum-Fiber Lower Bound**: at least one bin `J : Fin 11` carries at
least `(∑ x ∈ S, w x) / 11` of the total weight. -/
theorem exists_binFiber_ge_div_eleven (S : Finset ℕ) (w : ℕ → ℝ) :
    ∃ J : Fin 11, (∑ x ∈ S, w x) / 11 ≤ ∑ x ∈ binFiber S J, w x := by
  by_contra hall
  push Not at hall
  have hne : (Finset.univ : Finset (Fin 11)).Nonempty := ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
  have hlt : ∑ J ∈ (Finset.univ : Finset (Fin 11)), (∑ x ∈ binFiber S J, w x) <
      ∑ _J ∈ (Finset.univ : Finset (Fin 11)), (∑ x ∈ S, w x) / 11 :=
    Finset.sum_lt_sum_of_nonempty hne fun J _ => hall J
  have hcard : ((Finset.univ : Finset (Fin 11)).card : ℝ) = 11 := by norm_num
  rw [sum_binFiber_eq S w, Finset.sum_const, nsmul_eq_mul, hcard] at hlt
  linarith

/-! ## §2. Variable-Lag Narrow-Window Sandwich (`W1763` §4 Eq. (5), `5/3 .. 9/5` & General `d`) -/

/-- **General `[5 / 3, 27 / 10]` Linear Multiplier Sandwich**:
whenever `5 * 2 ^ d ≤ 3 * 3 ^ k` and `10 * 3 ^ k ≤ 27 * 2 ^ d`, for every `x` in `[L, 10L / 9)`
(`L > 0`), the linear image `y = (3 ^ k / 2 ^ d) * x` lands strictly inside `[(5 / 3) L, 3 L)`,
with `5 / 3 ≤ ternaryMantissa (y / L)`. -/
theorem linear_multiplier_sandwich {L x d k : ℕ} (hL : 0 < L)
    (hx_lo : L ≤ x) (hx_hi : 9 * x < 10 * L)
    (hlo : 5 * 2 ^ d ≤ 3 * 3 ^ k) (hhi : 10 * 3 ^ k ≤ 27 * 2 ^ d) :
    let y : ℚ := ((3 : ℚ) ^ k / (2 : ℚ) ^ d) * (x : ℚ)
    (5 / 3 : ℚ) * (L : ℚ) ≤ y ∧ y < 3 * (L : ℚ) ∧
      (5 / 3 : ℚ) ≤ ternaryMantissa (y / (L : ℚ)) := by
  have hLQ_pos : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL
  have h2d_pos : (0 : ℚ) < (2 : ℚ) ^ d := pow_pos (by norm_num) d
  have hμ_lo : (5 / 3 : ℚ) ≤ (3 : ℚ) ^ k / (2 : ℚ) ^ d := by
    rw [div_le_div_iff₀ (by norm_num) h2d_pos]
    have hcast : 5 * (2 : ℚ) ^ d ≤ 3 * (3 : ℚ) ^ k := by exact_mod_cast hlo
    linarith
  have hμ_hi : (3 : ℚ) ^ k / (2 : ℚ) ^ d ≤ 27 / 10 := by
    rw [div_le_div_iff₀ h2d_pos (by norm_num)]
    have hcast : 10 * (3 : ℚ) ^ k ≤ 27 * (2 : ℚ) ^ d := by exact_mod_cast hhi
    linarith
  have hxQ_lo : (L : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx_lo
  have hxQ_hi : (x : ℚ) < (10 / 9 : ℚ) * (L : ℚ) := by
    have hcast : 9 * (x : ℚ) < 10 * (L : ℚ) := by exact_mod_cast hx_hi
    linarith
  let y : ℚ := ((3 : ℚ) ^ k / (2 : ℚ) ^ d) * (x : ℚ)
  have hy_lo : (5 / 3 : ℚ) * (L : ℚ) ≤ y :=
    mul_le_mul hμ_lo hxQ_lo hLQ_pos.le (by linarith)
  have hy_hi : y < 3 * (L : ℚ) := by
    calc y < ((3 : ℚ) ^ k / (2 : ℚ) ^ d) * ((10 / 9 : ℚ) * (L : ℚ)) :=
          mul_lt_mul_of_pos_left hxQ_hi (by linarith)
      _ ≤ (27 / 10 : ℚ) * ((10 / 9 : ℚ) * (L : ℚ)) :=
          mul_le_mul_of_nonneg_right hμ_hi (by positivity)
      _ = 3 * (L : ℚ) := by ring
  have hyL_lo : (5 / 3 : ℚ) ≤ y / (L : ℚ) := (le_div_iff₀ hLQ_pos).mpr hy_lo
  have hyL_hi : y / (L : ℚ) < 3 := (div_lt_iff₀ hLQ_pos).mpr hy_hi
  have hm_eq : ternaryMantissa (y / (L : ℚ)) = y / (L : ℚ) :=
    ternaryMantissa_eq_self (by linarith) hyL_hi
  exact ⟨hy_lo, hy_hi, by rw [hm_eq]; exact hyL_lo⟩

/-- Under the `[5 / 3, 27 / 10]` multiplier criterion, `(3 ^ k / 2 ^ d) * [L, 10L / 9)` is
completely disjoint from `3 ^ ℤ · [L, 10L / 9)`. -/
theorem linear_multiplier_disjoint_from_scaled_window {L x z d k : ℕ} (hL : 0 < L)
    (hx_lo : L ≤ x) (hx_hi : 9 * x < 10 * L)
    (hz_lo : L ≤ z) (hz_hi : 9 * z < 10 * L)
    (hlo : 5 * 2 ^ d ≤ 3 * 3 ^ k) (hhi : 10 * 3 ^ k ≤ 27 * 2 ^ d) (m : ℤ) :
    ((3 : ℚ) ^ k / (2 : ℚ) ^ d) * (x : ℚ) ≠ (3 : ℚ) ^ m * (z : ℚ) := by
  intro heq
  have hLQ_pos : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL
  have hm_lhs := (linear_multiplier_sandwich hL hx_lo hx_hi hlo hhi).2.2
  have hzL_lo : (1 : ℚ) ≤ (z : ℚ) / (L : ℚ) := by
    rw [one_le_div hLQ_pos]; exact_mod_cast hz_lo
  have hzL_hi : (z : ℚ) / (L : ℚ) < 10 / 9 := by
    rw [div_lt_div_iff₀ hLQ_pos (by norm_num)]
    have hcast : 9 * (z : ℚ) < 10 * (L : ℚ) := by exact_mod_cast hz_hi
    linarith
  have hrhs_rew : ((3 : ℚ) ^ m * (z : ℚ)) / (L : ℚ) = ((z : ℚ) / (L : ℚ)) * (3 : ℚ) ^ m := by
    ring
  have hm_rhs : ternaryMantissa (((3 : ℚ) ^ m * (z : ℚ)) / (L : ℚ)) = (z : ℚ) / (L : ℚ) := by
    rw [hrhs_rew, ternaryMantissa_mul_zpow (lt_of_lt_of_le (by norm_num) hzL_lo),
      ternaryMantissa_eq_self hzL_lo (by linarith)]
  rw [heq, hm_rhs] at hm_lhs
  linarith

/-- Integer witness `(d, k)` for the drift-robust `W1763` §4 Eq. (5) admissible-lag band
`5 / 3 ≤ 3 ^ k / 2 ^ d ≤ 9 / 5` (`k ≤ d`). -/
def isAdmissibleLagPair (d k : ℕ) : Prop :=
  k ≤ d ∧ 5 * 2 ^ d ≤ 3 * 3 ^ k ∧ 5 * 3 ^ k ≤ 9 * 2 ^ d

/-- A lag `d : ℕ` is admissible (`W1763` §4 Eq. (5)) if some `k ≤ d` places `3 ^ k / 2 ^ d` in
`[5 / 3, 9 / 5]`. -/
def isAdmissibleLag (d : ℕ) : Prop :=
  ∃ k : ℕ, isAdmissibleLagPair d k

/-- Computable Boolean check for `isAdmissibleLag d`. -/
def isAdmissibleLagBool (d : ℕ) : Bool :=
  (List.range (d + 1)).any (fun k => decide (5 * 2 ^ d ≤ 3 * 3 ^ k ∧ 5 * 3 ^ k ≤ 9 * 2 ^ d))

lemma isAdmissibleLagBool_eq_true_iff (d : ℕ) :
    isAdmissibleLagBool d = true ↔ isAdmissibleLag d := by
  unfold isAdmissibleLagBool isAdmissibleLag isAdmissibleLagPair
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk, h1, h2⟩
    exact ⟨k, by omega, h1, h2⟩
  · rintro ⟨k, hk, h1, h2⟩
    exact ⟨k, by omega, h1, h2⟩

/-- Exact equivalence between `isAdmissibleLag d` and `W1763` §4's mantissa condition
`5 / 3 ≤ ternaryMantissa ((1 / 2) ^ d) ≤ 9 / 5`. -/
theorem isAdmissibleLag_iff_mantissa_band (d : ℕ) :
    isAdmissibleLag d ↔
      (5 / 3 : ℚ) ≤ ternaryMantissa ((1 / 2 : ℚ) ^ d) ∧
        ternaryMantissa ((1 / 2 : ℚ) ^ d) ≤ 9 / 5 := by
  have h2d_pos : (0 : ℚ) < (2 : ℚ) ^ d := pow_pos (by norm_num) d
  have hinv_pos : (0 : ℚ) < (1 / 2 : ℚ) ^ d := pow_pos (by norm_num) d
  constructor
  · rintro ⟨k, _, hlo, hhi⟩
    have hμ_lo : (5 / 3 : ℚ) ≤ (3 : ℚ) ^ k / (2 : ℚ) ^ d := by
      rw [div_le_div_iff₀ (by norm_num) h2d_pos]
      have hcast : 5 * (2 : ℚ) ^ d ≤ 3 * (3 : ℚ) ^ k := by exact_mod_cast hlo
      linarith
    have hμ_hi : (3 : ℚ) ^ k / (2 : ℚ) ^ d ≤ 9 / 5 := by
      rw [div_le_div_iff₀ h2d_pos (by norm_num)]
      have hcast : 5 * (3 : ℚ) ^ k ≤ 9 * (2 : ℚ) ^ d := by exact_mod_cast hhi
      linarith
    have hscale : (1 / 2 : ℚ) ^ d * (3 : ℚ) ^ (k : ℤ) = (3 : ℚ) ^ k / (2 : ℚ) ^ d := by
      rw [zpow_natCast, one_div, inv_pow, div_eq_inv_mul]
    have hm_eq : ternaryMantissa ((1 / 2 : ℚ) ^ d) = (3 : ℚ) ^ k / (2 : ℚ) ^ d := by
      rw [← hscale]
      refine ternaryMantissa_eq_of_bounds hinv_pos (k := (k : ℤ)) ?_ ?_ <;>
        rw [hscale] <;> linarith
    rw [hm_eq]
    exact ⟨hμ_lo, hμ_hi⟩
  · rintro ⟨hm_lo, hm_hi⟩
    obtain ⟨kz, hkz_lo, hkz_hi⟩ := exists_rescale_into_one_three hinv_pos
    have hm_eq := ternaryMantissa_eq_of_bounds hinv_pos hkz_lo hkz_hi
    rw [hm_eq] at hm_lo hm_hi
    have hkz_nonneg : 0 ≤ kz := by
      by_contra hneg
      have hkz_le : kz ≤ -1 := by omega
      have h3kz : (3 : ℚ) ^ kz ≤ 1 / 3 := by
        calc (3 : ℚ) ^ kz ≤ (3 : ℚ) ^ (-1 : ℤ) :=
              zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 3) hkz_le
          _ = 1 / 3 := by norm_num
      have hinv_le1 : (1 / 2 : ℚ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hprod_le : (1 / 2 : ℚ) ^ d * (3 : ℚ) ^ kz ≤ 1 * (1 / 3) :=
        mul_le_mul hinv_le1 h3kz (zpow_pos (by norm_num) kz).le (by norm_num)
      linarith
    lift kz to ℕ using hkz_nonneg
    rw [zpow_natCast, one_div_pow] at hm_lo hm_hi
    have hloQ : 5 * (2 : ℚ) ^ d ≤ 3 * (3 : ℚ) ^ kz := by
      have h1 : (5 / 3 : ℚ) ≤ (3 : ℚ) ^ kz / (2 : ℚ) ^ d := by
        simpa [div_eq_inv_mul] using hm_lo
      have h2 := (div_le_div_iff₀ (by norm_num : (0 : ℚ) < 3) h2d_pos).mp h1
      linarith
    have hhiQ : 5 * (3 : ℚ) ^ kz ≤ 9 * (2 : ℚ) ^ d := by
      have h1 : (3 : ℚ) ^ kz / (2 : ℚ) ^ d ≤ 9 / 5 := by
        simpa [div_eq_inv_mul] using hm_hi
      have h2 := (div_le_div_iff₀ h2d_pos (by norm_num : (0 : ℚ) < 5)).mp h1
      linarith
    have hloN : 5 * 2 ^ d ≤ 3 * 3 ^ kz := by exact_mod_cast hloQ
    have hhiN : 5 * 3 ^ kz ≤ 9 * 2 ^ d := by exact_mod_cast hhiQ
    have hkz_le_d : kz ≤ d := by
      by_contra hgt
      have hge : d + 1 ≤ kz := by omega
      have h3pow : 3 * 2 ^ d ≤ 3 ^ kz := by
        calc 3 * 2 ^ d ≤ 3 * 3 ^ d := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by decide) d)
          _ = 3 ^ (d + 1) := by rw [pow_succ']
          _ ≤ 3 ^ kz := Nat.pow_le_pow_right (by decide) hge
      have h2d_posN : 0 < 2 ^ d := pow_pos (by decide) d
      omega
    exact ⟨kz, hkz_le_d, hloN, hhiN⟩

/-- **Necessary and Sufficient Drift-Cone Separation Theorem (`W1763` §4)**:
`isAdmissibleLag d` (`5 / 3 ≤ m(2 ^ (-d)) ≤ 9 / 5`) holds **if and only if** every drift factor
`α ∈ [1, 5 / 3)` (`= [1, 10 / 9) · [1, 3 / 2)`) lands on `ternaryMantissa ((1 / 2) ^ d * α) ≥ 5 / 3`
(avoiding both direct overlap `< 5 / 3` and wraparound past `3` back into `[1, 5 / 3)`). -/
theorem isAdmissibleLag_iff_drift_cone_separated (d : ℕ) :
    isAdmissibleLag d ↔
      ∀ α : ℚ, (1 : ℚ) ≤ α → α < 5 / 3 →
        (5 / 3 : ℚ) ≤ ternaryMantissa ((1 / 2 : ℚ) ^ d * α) := by
  rw [isAdmissibleLag_iff_mantissa_band]
  have hinv_pos : (0 : ℚ) < (1 / 2 : ℚ) ^ d := pow_pos (by norm_num) d
  obtain ⟨kd, hkd_lo, hkd_hi⟩ := exists_rescale_into_one_three hinv_pos
  let μ : ℚ := ternaryMantissa ((1 / 2 : ℚ) ^ d)
  have hμ_eq : μ = (1 / 2 : ℚ) ^ d * (3 : ℚ) ^ kd :=
    ternaryMantissa_eq_of_bounds hinv_pos hkd_lo hkd_hi
  have hμ_bounds := ternaryMantissa_bounds hinv_pos
  have hμ_lo1 : (1 : ℚ) ≤ μ := hμ_bounds.1
  have hμ_hi3 : μ < 3 := hμ_bounds.2
  have hinv_eq : (1 / 2 : ℚ) ^ d = μ * (3 : ℚ) ^ (-kd) := by
    rw [hμ_eq, mul_assoc, ← zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0), add_neg_cancel, zpow_zero,
      mul_one]
  constructor
  · rintro ⟨hlo, hhi⟩ α hα1 hα53
    have hprod_lo : (5 / 3 : ℚ) ≤ μ * α := by
      calc (5 / 3 : ℚ) = (5 / 3) * 1 := by norm_num
        _ ≤ μ * α := mul_le_mul hlo hα1 (by norm_num) (by linarith)
    have hprod_hi : μ * α < 3 := by
      calc μ * α < μ * (5 / 3) := mul_lt_mul_of_pos_left hα53 (by linarith)
        _ ≤ (9 / 5) * (5 / 3) := mul_le_mul_of_nonneg_right hhi (by norm_num)
        _ = 3 := by norm_num
    have hrew : (1 / 2 : ℚ) ^ d * α = (μ * α) * (3 : ℚ) ^ (-kd) := by rw [hinv_eq]; ring
    rw [hrew, ternaryMantissa_mul_zpow (lt_of_lt_of_le (by norm_num) hprod_lo),
      ternaryMantissa_eq_self (by linarith) hprod_hi]
    exact hprod_lo
  · intro hall
    have hlo : (5 / 3 : ℚ) ≤ μ := by
      have h1 := hall 1 le_rfl (by norm_num)
      rwa [mul_one] at h1
    refine ⟨hlo, ?_⟩
    by_contra hgt
    have hμ_gt : (9 / 5 : ℚ) < μ := lt_of_not_ge hgt
    have hμ_pos : (0 : ℚ) < μ := lt_of_lt_of_le (by norm_num) hμ_lo1
    have h3μ_gt1 : (1 : ℚ) < 3 / μ := (one_lt_div hμ_pos).mpr hμ_hi3
    have h3μ_lt53 : 3 / μ < 5 / 3 := by
      rw [div_lt_div_iff₀ hμ_pos (by norm_num)]
      linarith
    let α : ℚ := (3 / μ + 5 / 3) / 2
    have hα_lo : (1 : ℚ) ≤ α := by dsimp [α]; linarith
    have hα_hi : α < 5 / 3 := by dsimp [α]; linarith
    have hα_gt : 3 / μ < α := by dsimp [α]; linarith
    have hμα_gt3 : 3 < μ * α := by
      have := (div_lt_iff₀ hμ_pos).mp hα_gt
      linarith
    have hμα_lt5 : μ * α < 5 := by
      calc μ * α < μ * (5 / 3) := mul_lt_mul_of_pos_left hα_hi hμ_pos
        _ < 3 * (5 / 3) := mul_lt_mul_of_pos_right hμ_hi3 (by norm_num)
        _ = 5 := by norm_num
    have hrew : (1 / 2 : ℚ) ^ d * α = ((μ * α) / 3) * (3 : ℚ) ^ ((1 : ℤ) - kd) := by
      have hsub : (1 : ℤ) - kd = 1 + (-kd) := by omega
      rw [hinv_eq, hsub, zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0), zpow_one]
      ring
    have hm_wrap : ternaryMantissa ((1 / 2 : ℚ) ^ d * α) = (μ * α) / 3 := by
      rw [hrew, ternaryMantissa_mul_zpow (by linarith),
        ternaryMantissa_eq_self (by linarith) (by linarith)]
    have hge := hall α hα_lo hα_hi
    rw [hm_wrap] at hge
    linarith

/-- **All-`k` Magnitude and Phase Separation for an Admissible Pair `(d, k₀)`**:
whenever `isAdmissibleLagPair d k₀`, for every `x ∈ [L, 10L / 9)` (`L > 0`), every drift factor
`P ∈ [1, 3 / 2)`, and **every** odd-step count `k : ℕ` (`0 ≤ k ≤ d`), the affine scale
`y = (3 ^ k / 2 ^ d) * x * P` satisfies:
1. `5 / 3 ≤ ternaryMantissa (y / L)` (phase-separated from `[1, 5 / 3)` for **every** `k`),
2. `k < k₀ → y < L` (strictly below the window in magnitude),
3. `k = k₀ → (5 / 3) * L ≤ y ∧ y < 3 * L` (strictly inside `[(5 / 3) L, 3 L)`),
4. `k₀ < k → 5 * L ≤ y` (strictly above `(10 / 9) * L` in magnitude). -/
theorem admissibleLagPair_all_oddCounts_separated {d k₀ L x : ℕ} {P : ℚ}
    (hadm : isAdmissibleLagPair d k₀) (hL : 0 < L)
    (hx_lo : L ≤ x) (hx_hi : 9 * x < 10 * L)
    (hP_lo : (1 : ℚ) ≤ P) (hP_hi : P < 3 / 2) (k : ℕ) :
    let y : ℚ := ((3 : ℚ) ^ k / (2 : ℚ) ^ d) * (x : ℚ) * P
    (5 / 3 : ℚ) ≤ ternaryMantissa (y / (L : ℚ)) ∧
      (k < k₀ → y < (L : ℚ)) ∧
      (k = k₀ → (5 / 3 : ℚ) * (L : ℚ) ≤ y ∧ y < 3 * (L : ℚ)) ∧
      (k₀ < k → 5 * (L : ℚ) ≤ y) := by
  obtain ⟨_, hlo, hhi⟩ := hadm
  have hLQ_pos : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL
  have h2d_pos : (0 : ℚ) < (2 : ℚ) ^ d := pow_pos (by norm_num) d
  have hμ₀_lo : (5 / 3 : ℚ) ≤ (3 : ℚ) ^ k₀ / (2 : ℚ) ^ d := by
    rw [div_le_div_iff₀ (by norm_num) h2d_pos]
    have hcast : 5 * (2 : ℚ) ^ d ≤ 3 * (3 : ℚ) ^ k₀ := by exact_mod_cast hlo
    linarith
  have hμ₀_hi : (3 : ℚ) ^ k₀ / (2 : ℚ) ^ d ≤ 9 / 5 := by
    rw [div_le_div_iff₀ h2d_pos (by norm_num)]
    have hcast : 5 * (3 : ℚ) ^ k₀ ≤ 9 * (2 : ℚ) ^ d := by exact_mod_cast hhi
    linarith
  have hxL_lo : (1 : ℚ) ≤ (x : ℚ) / (L : ℚ) := (one_le_div hLQ_pos).mpr (by exact_mod_cast hx_lo)
  have hxL_hi : (x : ℚ) / (L : ℚ) < 10 / 9 := by
    rw [div_lt_div_iff₀ hLQ_pos (by norm_num)]
    have hcast : 9 * (x : ℚ) < 10 * (L : ℚ) := by exact_mod_cast hx_hi
    linarith
  have hα_lo : (1 : ℚ) ≤ ((x : ℚ) / (L : ℚ)) * P := by
    calc (1 : ℚ) = 1 * 1 := by norm_num
      _ ≤ ((x : ℚ) / (L : ℚ)) * P := mul_le_mul hxL_lo hP_lo (by norm_num) (by linarith)
  have hα_hi : ((x : ℚ) / (L : ℚ)) * P < 5 / 3 := by
    calc ((x : ℚ) / (L : ℚ)) * P
        < (10 / 9) * P := mul_lt_mul_of_pos_right hxL_hi (by linarith)
      _ < (10 / 9) * (3 / 2) := mul_lt_mul_of_pos_left hP_hi (by norm_num)
      _ = 5 / 3 := by norm_num
  let β₀ : ℚ := ((3 : ℚ) ^ k₀ / (2 : ℚ) ^ d) * (((x : ℚ) / (L : ℚ)) * P)
  have hβ₀_lo : (5 / 3 : ℚ) ≤ β₀ := by
    calc (5 / 3 : ℚ) = (5 / 3) * 1 := by norm_num
      _ ≤ β₀ := mul_le_mul hμ₀_lo hα_lo (by norm_num) (by linarith)
  have hβ₀_hi : β₀ < 3 := by
    calc β₀ < ((3 : ℚ) ^ k₀ / (2 : ℚ) ^ d) * (5 / 3) :=
          mul_lt_mul_of_pos_left hα_hi (by linarith)
      _ ≤ (9 / 5) * (5 / 3) := mul_le_mul_of_nonneg_right hμ₀_hi (by norm_num)
      _ = 3 := by norm_num
  let y : ℚ := ((3 : ℚ) ^ k / (2 : ℚ) ^ d) * (x : ℚ) * P
  have hyL_eq : y / (L : ℚ) = β₀ * (3 : ℚ) ^ ((k : ℤ) - (k₀ : ℤ)) := by
    dsimp [y, β₀]
    rw [zpow_sub₀ (by norm_num : (3 : ℚ) ≠ 0), zpow_natCast, zpow_natCast]
    have hL_ne : (L : ℚ) ≠ 0 := hLQ_pos.ne'
    have h2d_ne : (2 : ℚ) ^ d ≠ 0 := h2d_pos.ne'
    have h3k₀_ne : (3 : ℚ) ^ k₀ ≠ 0 := pow_ne_zero k₀ (by norm_num)
    field_simp
  have hm_eq : ternaryMantissa (y / (L : ℚ)) = β₀ := by
    rw [hyL_eq, ternaryMantissa_mul_zpow (lt_of_lt_of_le (by norm_num) hβ₀_lo),
      ternaryMantissa_eq_self (by linarith) hβ₀_hi]
  refine ⟨by rw [hm_eq]; exact hβ₀_lo, ?_, ?_, ?_⟩
  · intro hlt
    have hk_le : (k : ℤ) - (k₀ : ℤ) ≤ -1 := by omega
    have h3pow : (3 : ℚ) ^ ((k : ℤ) - (k₀ : ℤ)) ≤ 1 / 3 := by
      calc (3 : ℚ) ^ ((k : ℤ) - (k₀ : ℤ))
          ≤ (3 : ℚ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 3) hk_le
        _ = 1 / 3 := by norm_num
    have hyL_lt1 : y / (L : ℚ) < 1 := by
      rw [hyL_eq]
      calc β₀ * (3 : ℚ) ^ ((k : ℤ) - (k₀ : ℤ))
          ≤ β₀ * (1 / 3) := mul_le_mul_of_nonneg_left h3pow (by linarith)
        _ < 3 * (1 / 3) := mul_lt_mul_of_pos_right hβ₀_hi (by norm_num)
        _ = 1 := by norm_num
    have := (div_lt_one hLQ_pos).mp hyL_lt1
    exact this
  · rintro rfl
    rw [sub_self, zpow_zero, mul_one] at hyL_eq
    have h1 : (5 / 3 : ℚ) * (L : ℚ) ≤ y := (le_div_iff₀ hLQ_pos).mp (by linarith)
    have h2 : y < 3 * (L : ℚ) := (div_lt_iff₀ hLQ_pos).mp (by linarith)
    exact ⟨h1, h2⟩
  · intro hgt
    have hk_ge : (1 : ℤ) ≤ (k : ℤ) - (k₀ : ℤ) := by omega
    have h3pow : (3 : ℚ) ≤ (3 : ℚ) ^ ((k : ℤ) - (k₀ : ℤ)) := by
      calc (3 : ℚ) = (3 : ℚ) ^ (1 : ℤ) := by norm_num
        _ ≤ (3 : ℚ) ^ ((k : ℤ) - (k₀ : ℤ)) :=
            zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 3) hk_ge
    have hyL_ge5 : (5 : ℚ) ≤ y / (L : ℚ) := by
      rw [hyL_eq]
      calc (5 : ℚ) = (5 / 3) * 3 := by norm_num
        _ ≤ β₀ * (3 : ℚ) ^ ((k : ℤ) - (k₀ : ℤ)) :=
            mul_le_mul hβ₀_lo h3pow (by norm_num) (by linarith)
    exact (le_div_iff₀ hLQ_pos).mp hyL_ge5

/-! ### Kernel Certificates for Convergent Lags & Small-Lag Classification (`1 ≤ d ≤ 45`) -/

/-- Minimal convergent lag `(d, k) = (4, 3)` (`27 / 16 = 1.6875 ∈ [5 / 3, 9 / 5]`). -/
theorem admissibleLagPair_four_three : isAdmissibleLagPair 4 3 := by
  unfold isAdmissibleLagPair; decide +kernel

/-- Next convergent lag `(d, k) = (23, 15)` (`3 ^ 15 / 2 ^ 23 = 14348907 / 8388608 ≈ 1.710523`). -/
theorem admissibleLagPair_twentyThree_fifteen : isAdmissibleLagPair 23 15 := by
  unfold isAdmissibleLagPair; decide +kernel

/-- Third convergent lag `(d, k) = (42, 27)` (`3 ^ 27 / 2 ^ 42 ≈ 1.733860 ∈ [5 / 3, 9 / 5]`). -/
theorem admissibleLagPair_fortyTwo_twentySeven : isAdmissibleLagPair 42 27 := by
  unfold isAdmissibleLagPair; decide +kernel

/-- Admissible lag `(d, k) = (210, 133)` (`210 = 7 * 30`, divisible by `2`, `3`, and `5`). -/
theorem admissibleLagPair_210_133 : isAdmissibleLagPair 210 133 := by
  unfold isAdmissibleLagPair; decide +kernel

/-- Complete `decide +kernel` classification of all admissible lags `d ≤ 45`:
the ONLY lags in `0 ≤ d ≤ 45` satisfying `5 / 3 ≤ m(2 ^ (-d)) ≤ 9 / 5` are `4`, `23`, and `42`. -/
theorem admissibleLags_range_46 :
    (List.range 46).filter isAdmissibleLagBool = [4, 23, 42] := by
  decide +kernel

/-- Among `0 ≤ d ≤ 25`, the only admissible lags are `d = 4` and `d = 23`. -/
theorem admissibleLag_le_25_iff {d : ℕ} (hd : d ≤ 25) :
    isAdmissibleLag d ↔ d = 4 ∨ d = 23 := by
  rw [← isAdmissibleLagBool_eq_true_iff]
  have hmem : d ∈ (List.range 46).filter isAdmissibleLagBool ↔
      d < 46 ∧ isAdmissibleLagBool d = true := by
    rw [List.mem_filter, List.mem_range]
  rw [admissibleLags_range_46] at hmem
  have hd46 : d < 46 := by omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  constructor
  · intro hb
    rcases hmem.mpr ⟨hd46, hb⟩ with rfl | rfl | rfl <;> omega
  · rintro (rfl | rfl)
    · exact (hmem.mp (Or.inl rfl)).2
    · exact (hmem.mp (Or.inr (Or.inl rfl))).2

/-- **`d = 4` Is the Unique Minimal Admissible Lag**: `isAdmissibleLag 4` holds and no `d < 4` is
admissible (in particular every `d < 4` fails `isAdmissibleLag_iff_drift_cone_separated`). -/
theorem four_is_unique_minimal_admissibleLag :
    isAdmissibleLag 4 ∧ ∀ d < 4, ¬ isAdmissibleLag d := by
  refine ⟨⟨3, admissibleLagPair_four_three⟩, fun d hd hadm => ?_⟩
  rcases (admissibleLag_le_25_iff (by omega : d ≤ 25)).mp hadm with rfl | rfl <;> omega

lemma four_le_of_isAdmissibleLag {d : ℕ} (hd : isAdmissibleLag d) : 4 ≤ d := by
  by_contra hlt
  exact four_is_unique_minimal_admissibleLag.2 d (by omega) hd

/-! ### Full `T₁`-Trajectory Separation for Every Admissible Lag `d` (`W1763` §4 Eq. (5)) -/

/-- General admissible-lag date-`(s + d)` fail theorem on `[L, 10L / 9)` (`L > 0`):
whenever `isAdmissibleLag d` and `oddProduct x (s + d) < 3 / 2`,
`windowGate L s (T₁^[s + d] x) = 0`. -/
theorem windowGate_add_admissibleLag_eq_zero_of_product_lt {L x s d : ℕ}
    (hadm : isAdmissibleLag d) (hL : 0 < L)
    (hx_lo : L ≤ x) (hx_hi : 9 * x < 10 * L)
    (hPsd : oddProduct x (s + d) < 3 / 2) :
    windowGate L s (T₁^[s + d] x) = 0 := by
  obtain ⟨k, _, hlo, hhi⟩ := hadm
  have hx : 0 < x := lt_of_lt_of_le hL hx_lo
  obtain ⟨h53, _, _⟩ := admissibleLagPair_all_oddCounts_separated
    ⟨by omega, hlo, hhi⟩ hL hx_lo hx_hi (one_le_oddProduct hx (s + d)) hPsd
    (Collatz.Cycles.oddCount x (s + d))
  have harg : ((2 : ℚ) ^ s * (T₁^[s + d] x : ℚ)) / (L : ℚ) =
      (((3 : ℚ) ^ Collatz.Cycles.oddCount x (s + d) / (2 : ℚ) ^ d) * (x : ℚ) *
        oddProduct x (s + d)) / (L : ℚ) := by
    rw [iterate_T₁_eq_mul_oddProduct hx (s + d), pow_add (2 : ℚ) s d]
    have h2s_ne : (2 : ℚ) ^ s ≠ 0 := pow_ne_zero s (by norm_num)
    have h2d_ne : (2 : ℚ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
    field_simp
  unfold windowGate
  rw [harg, if_neg (fun h => by linarith [h.2.2])]

/-- **`W1763` §4 Disjoint Transient Supports for Every Admissible Lag `d` (`5/3 ≤ m(2^(-d)) ≤ 9/5`)**:
under `N2630ProductBound`, for any `x, y ∈ [L, 10L / 9)` (`L > 0`) and any admissible lag `d`,
transient supports at dates `s` and `s + d` are completely disjoint (`T₁^[s] x ≠ T₁^[s + d] y`). -/
theorem disjoint_transient_supports_of_admissibleLag (hP : N2630ProductBound)
    {L x y s d : ℕ} (hadm : isAdmissibleLag d) (hL : 0 < L)
    (hx_lo : L ≤ x) (hx_hi : 9 * x < 10 * L)
    (hy_lo : L ≤ y) (hy_hi : 9 * y < 10 * L)
    (hx_gt1 : ∀ i < s, 1 < T₁^[i] x)
    (hx_dist : ∀ i j : ℕ, i < j → j < s →
      T₁^[i] x % 2 = 1 → T₁^[j] x % 2 = 1 → T₁^[i] x ≠ T₁^[j] x)
    (hy_gt1 : ∀ i < s + d, 1 < T₁^[i] y)
    (hy_dist : ∀ i j : ℕ, i < j → j < s + d →
      T₁^[i] y % 2 = 1 → T₁^[j] y % 2 = 1 → T₁^[i] y ≠ T₁^[j] y) :
    T₁^[s] x ≠ T₁^[s + d] y := by
  have hPx : oddProduct x s < 3 / 2 := lt_trans (hP x s hx_gt1 hx_dist) (by norm_num)
  have hPy : oddProduct y (s + d) < 3 / 2 :=
    lt_trans (hP y (s + d) hy_gt1 hy_dist) (by norm_num)
  have hg1 : windowGate L s (T₁^[s] x) = 1 :=
    windowGate_eq_one_of_product_lt hL hx_lo hx_hi hPx
  have hg0 : windowGate L s (T₁^[s + d] y) = 0 :=
    windowGate_add_admissibleLag_eq_zero_of_product_lt hadm hL hy_lo hy_hi hPy
  intro heq
  rw [heq] at hg1
  omega

/-- Under `N2630ProductBound`, no two convergent starts `x, y ∈ [L, 10L / 9)` can have first-hit
dates to `1` differing by any admissible lag `d` (`d = 4, 23, 42, ...`). -/
theorem no_firstHit_diff_of_admissibleLag (hP : N2630ProductBound)
    {L x y d : ℕ} (hadm : isAdmissibleLag d) (hL : 0 < L)
    (hx_lo : L ≤ x) (hx_hi : 9 * x < 10 * L)
    (hy_lo : L ≤ y) (hy_hi : 9 * y < 10 * L)
    (hRx : ReachesOne x) (hRy : ReachesOne y) :
    firstHitT₁ y ≠ firstHitT₁ x + d := by
  intro hdiff
  have hx : 0 < x := lt_of_lt_of_le hL hx_lo
  have hy : 0 < y := lt_of_lt_of_le hL hy_lo
  let s := firstHitT₁ x
  have hne := disjoint_transient_supports_of_admissibleLag hP hadm hL hx_lo hx_hi hy_lo hy_hi
    (fun i hi => one_lt_iterate_of_lt_firstHitT₁ hx hRx hi)
    (fun i j hij hj _ _ => iterate_ne_before_firstHitT₁ hx hRx hij hj)
    (fun i hi => one_lt_iterate_of_lt_firstHitT₁ hy hRy (by omega))
    (fun i j hij hj _ _ => iterate_ne_before_firstHitT₁ hy hRy hij (by omega))
  have hx1 : T₁^[s] x = 1 := iterate_firstHitT₁_eq_one hx hRx
  have hy1 : T₁^[s + d] y = 1 := by
    change T₁^[firstHitT₁ x + d] y = 1
    rw [← hdiff]
    exact iterate_firstHitT₁_eq_one hy hRy
  exact hne (hx1.trans hy1.symm)

/-! ## §3. Deterministic First-Repeat, `W1763` Eq. (6) Sandwich, & `3n + 5` Multi-Cycle Divisibility -/

/-- `z` is a periodic point of `f : α → α` with **minimal period** `p ≥ 1`. -/
def IsMinimalPeriod {α : Type*} (f : α → α) (z : α) (p : ℕ) : Prop :=
  0 < p ∧ f^[p] z = z ∧ ∀ q : ℕ, 0 < q → q < p → f^[q] z ≠ z

lemma iterate_mul_eq_self {α : Type*} {f : α → α} {z : α} {p : ℕ}
    (hper : f^[p] z = z) : ∀ m : ℕ, f^[p * m] z = z
  | 0 => rfl
  | m + 1 => by
    rw [Nat.mul_succ, Function.iterate_add_apply, hper]
    exact iterate_mul_eq_self hper m

lemma iterate_eq_self_of_dvd {α : Type*} {f : α → α} {z : α} {p d : ℕ}
    (hper : f^[p] z = z) (hdvd : p ∣ d) : f^[d] z = z := by
  obtain ⟨m, rfl⟩ := hdvd
  exact iterate_mul_eq_self hper m

/-- If `z` has minimal period `p`, then `f^[d] z = z ↔ p ∣ d`. -/
theorem iterate_eq_self_iff_dvd_of_isMinimalPeriod {α : Type*} {f : α → α} {z : α} {p : ℕ}
    (hp : IsMinimalPeriod f z p) (d : ℕ) :
    f^[d] z = z ↔ p ∣ d := by
  obtain ⟨hp_pos, hper, hmin⟩ := hp
  constructor
  · intro hd
    have hdiv : (d % p) + p * (d / p) = d := by
      rw [Nat.add_comm]; exact Nat.div_add_mod d p
    have hrem : f^[d % p] z = z := by
      have h1 : f^[(d % p) + p * (d / p)] z = z := by rwa [hdiv]
      rwa [Function.iterate_add_apply, iterate_mul_eq_self hper (d / p)] at h1
    have hlt : d % p < p := Nat.mod_lt d hp_pos
    by_cases h0 : d % p = 0
    · exact Nat.dvd_of_mod_eq_zero h0
    · exact (hmin (d % p) (by omega) hlt hrem).elim
  · exact iterate_eq_self_of_dvd hper

/-- Minimal period `p` is preserved at every point `f^[r] z` along the periodic orbit. -/
lemma isMinimalPeriod_iterate {α : Type*} {f : α → α} {z : α} {p : ℕ}
    (hp : IsMinimalPeriod f z p) (r : ℕ) :
    IsMinimalPeriod f (f^[r] z) p := by
  obtain ⟨hp_pos, hper, hmin⟩ := hp
  refine ⟨hp_pos, ?_, ?_⟩
  · rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hper]
  · intro q hq_pos hq_lt heq
    let c := p - r % p
    have hrc_dvd : p ∣ c + r := by
      have hmod : r % p < p := Nat.mod_lt r hp_pos
      have hdiv := Nat.div_add_mod r p
      refine ⟨r / p + 1, ?_⟩
      dsimp [c]
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hback : f^[c] (f^[r] z) = z := by
      rw [← Function.iterate_add_apply]
      exact iterate_eq_self_of_dvd hper hrc_dvd
    have hqz : f^[q] z = z := by
      calc f^[q] z = f^[q] (f^[c] (f^[r] z)) := by rw [hback]
        _ = f^[c] (f^[q] (f^[r] z)) := by
            rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
        _ = f^[c] (f^[r] z) := by rw [heq]
        _ = z := hback
    exact hmin q hq_pos hq_lt hqz

/-- `x` enters a periodic cycle of `f : α → α` with minimal period `p ≥ 1` at exact entry date `τ`
(so pre-entry states `i < τ` never repeat, and `σ = τ + p` is the first repeat date). -/
def EntersCycleAt {α : Type*} (f : α → α) (x : α) (τ p : ℕ) : Prop :=
  IsMinimalPeriod f (f^[τ] x) p ∧ ∀ i j : ℕ, i < τ → i < j → f^[i] x ≠ f^[j] x

/-- **Period Divisibility After Entry**: for any `s ≥ τ` and `d : ℕ`,
`f^[s + d] x = f^[s] x ↔ p ∣ d`. -/
theorem iterate_add_eq_iff_dvd {α : Type*} {f : α → α} {x : α} {τ p s : ℕ}
    (hper : IsMinimalPeriod f (f^[τ] x) p) (hs : τ ≤ s) (d : ℕ) :
    f^[s + d] x = f^[s] x ↔ p ∣ d := by
  have hs_eq : f^[s] x = f^[s - τ] (f^[τ] x) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hs]
  have hsd_eq : f^[s + d] x = f^[d] (f^[s] x) := by
    rw [Nat.add_comm s d, Function.iterate_add_apply]
  rw [hsd_eq, hs_eq]
  exact iterate_eq_self_iff_dvd_of_isMinimalPeriod (isMinimalPeriod_iterate hper (s - τ)) d

/-- Trajectory `x, f x, ..., f^[n] x` has no repeated values through date `n` (`σ(x) > n`). -/
def UnrepeatedThrough {α : Type*} (f : α → α) (x : α) (n : ℕ) : Prop :=
  ∀ i j : ℕ, i < j → j ≤ n → f^[i] x ≠ f^[j] x

/-- **Exact First-Repeat Date `σ = τ + p` Theorem**:
under `EntersCycleAt f x τ p`, a repeat occurs at or before date `n` (`¬ UnrepeatedThrough f x n`)
if and only if `τ + p ≤ n` (`σ ≤ n`), equivalently `UnrepeatedThrough f x n ↔ n < τ + p`. -/
theorem exists_repeat_le_iff_firstRepeat_le {α : Type*} {f : α → α} {x : α} {τ p n : ℕ}
    (henter : EntersCycleAt f x τ p) :
    (∃ i j : ℕ, i < j ∧ j ≤ n ∧ f^[i] x = f^[j] x) ↔ τ + p ≤ n := by
  obtain ⟨hper, hpre⟩ := henter
  constructor
  · rintro ⟨i, j, hij, hjn, heq⟩
    by_cases hi : i < τ
    · exact (hpre i j hi hij heq).elim
    · have hτi : τ ≤ i := by omega
      have hji_eq : f^[i + (j - i)] x = f^[i] x := by
        rw [Nat.add_sub_of_le (le_of_lt hij)]
        exact heq.symm
      have hdvd : p ∣ (j - i) := (iterate_add_eq_iff_dvd hper hτi (j - i)).mp hji_eq
      have hp_le : p ≤ j - i := Nat.le_of_dvd (by omega) hdvd
      omega
  · intro hσ
    refine ⟨τ, τ + p, by linarith [hper.1], hσ, ?_⟩
    rw [Nat.add_comm τ p, Function.iterate_add_apply, hper.2.1]

theorem unrepeatedThrough_iff_lt_firstRepeat {α : Type*} {f : α → α} {x : α} {τ p n : ℕ}
    (henter : EntersCycleAt f x τ p) :
    UnrepeatedThrough f x n ↔ n < τ + p := by
  rw [← not_iff_not]
  unfold UnrepeatedThrough
  push Not
  exact exists_repeat_le_iff_firstRepeat_le henter

/-- **Post-First-Repeat Period Divisibility (`s ≥ σ = τ + p`)**:
once `s ≥ τ + p`, we have `p ≤ s`, `f^[s + d] x = f^[s] x ↔ p ∣ d`,
`0 < d < p → f^[s + d] x ≠ f^[s] x`, and every lag `d` divisible by `1 .. s` satisfies
`f^[s + d] x = f^[s] x`. -/
theorem post_firstRepeat_period_divisibility {α : Type*} {f : α → α} {x : α} {τ p s : ℕ}
    (henter : EntersCycleAt f x τ p) (hs : τ + p ≤ s) :
    p ≤ s ∧
      (∀ d : ℕ, f^[s + d] x = f^[s] x ↔ p ∣ d) ∧
      (∀ d : ℕ, 0 < d → d < p → f^[s + d] x ≠ f^[s] x) ∧
      (∀ d : ℕ, (∀ m : ℕ, 1 ≤ m → m ≤ s → m ∣ d) → f^[s + d] x = f^[s] x) := by
  have hp_pos : 0 < p := henter.1.1
  have hp_le : p ≤ s := by omega
  have hτ_le : τ ≤ s := by omega
  have hiff : ∀ d : ℕ, f^[s + d] x = f^[s] x ↔ p ∣ d :=
    iterate_add_eq_iff_dvd henter.1 hτ_le
  refine ⟨hp_le, hiff, ?_, ?_⟩
  · intro d hd_pos hd_lt heq
    have hdvd := (hiff d).mp heq
    have := Nat.le_of_dvd hd_pos hdvd
    omega
  · intro d hall
    exact (hiff d).mpr (hall p (by omega) hp_le)

/-! ### `W1763` §4 Eq. (6) — Complete Finite-Population First-Repeat Total-Variation Sandwich -/

/-- Population histogram count `#{x ∈ S : T₁^[t] x = v}` at date `t` and site `v`. -/
def histCount (S : Finset ℕ) (t v : ℕ) : ℕ :=
  (S.filter (fun x => T₁^[t] x = v)).card

/-- Unnormalized total-variation numerator `∑_{v} max(histCount S s v - histCount S (s + d) v, 0)`
between the histograms of `T₁^[s]` and `T₁^[s + d]` on finite population `S : Finset ℕ`
(matching `variation = sum((left - right).values())` in `check_four_steps.py`). -/
def tvNumerator (S : Finset ℕ) (s d : ℕ) : ℕ :=
  ∑ v ∈ S.image (fun x => T₁^[s] x), (histCount S s v - histCount S (s + d) v)

private lemma sum_histCount_filter_image {A : Finset ℕ} (t : ℕ) :
    ∑ v ∈ A.image (fun x => T₁^[t] x), (A.filter (fun x => T₁^[t] x = v)).card = A.card := by
  rw [← Finset.card_biUnion]
  · congr 1
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hx, _⟩; exact hx
    · intro hx; exact ⟨T₁^[t] x, ⟨x, hx, rfl⟩, hx, rfl⟩
  · intro v₁ _ v₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
    rintro x ⟨_, rfl⟩ ⟨_, h2⟩
    exact hne h2

private lemma iterate_add_eq_of_repeat_and_dvd {f : ℕ → ℕ} {x s d : ℕ}
    (hrep : ¬ UnrepeatedThrough f x s)
    (hdvd_all : ∀ m : ℕ, 1 ≤ m → m ≤ s → m ∣ d) :
    f^[s + d] x = f^[s] x := by
  unfold UnrepeatedThrough at hrep
  push Not at hrep
  obtain ⟨i, j, hij, hjs, heq⟩ := hrep
  let k := j - i
  have hk1 : 1 ≤ k := by omega
  have hks : k ≤ s := by omega
  have hper_i : f^[k] (f^[i] x) = f^[i] x := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hij)]
    exact heq.symm
  have hper_s : f^[k] (f^[s] x) = f^[s] x := by
    have hs_eq : f^[s] x = f^[s - i] (f^[i] x) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : i ≤ s)]
    rw [hs_eq, ← Function.iterate_add_apply, Nat.add_comm k (s - i),
      Function.iterate_add_apply, hper_i]
  rw [Nat.add_comm s d, Function.iterate_add_apply]
  exact iterate_eq_self_of_dvd hper_s (hdvd_all k hk1 hks)

/-- **`W1763` §4 Eq. (6) Upper Bound (100% Unconditional)**:
for any finite population `S : Finset ℕ` and any lag `d` divisible by every `1 ≤ m ≤ s`,
`tvNumerator S s d ≤ #{x ∈ S : σ(x) > s}`. -/
theorem tvNumerator_le_unrepeated_card (S : Finset ℕ) (s d : ℕ)
    (hdvd_all : ∀ m : ℕ, 1 ≤ m → m ≤ s → m ∣ d) :
    tvNumerator S s d ≤ (S.filter (fun x => UnrepeatedThrough T₁ x s)).card := by
  let U := S.filter (fun x => UnrepeatedThrough T₁ x s)
  let R := S.filter (fun x => ¬ UnrepeatedThrough T₁ x s)
  have hpointwise : ∀ v : ℕ,
      histCount S s v - histCount S (s + d) v ≤
        (U.filter (fun x => T₁^[s] x = v)).card := by
    intro v
    have hsplit : S.filter (fun x => T₁^[s] x = v) =
        U.filter (fun x => T₁^[s] x = v) ∪ R.filter (fun x => T₁^[s] x = v) := by
      ext x
      simp only [U, R, Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj : Disjoint (U.filter (fun x => T₁^[s] x = v))
        (R.filter (fun x => T₁^[s] x = v)) := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [U, R, Finset.mem_filter] at hx₁ hx₂
      exact hx₂.1.2 hx₁.1.2
    have hcard_s : histCount S s v =
        (U.filter (fun x => T₁^[s] x = v)).card +
          (R.filter (fun x => T₁^[s] x = v)).card := by
      unfold histCount
      rw [hsplit, Finset.card_union_of_disjoint hdisj]
    have hR_sub : R.filter (fun x => T₁^[s] x = v) ⊆
        S.filter (fun x => T₁^[s + d] x = v) := by
      intro x hx
      simp only [R, Finset.mem_filter] at hx ⊢
      refine ⟨hx.1.1, ?_⟩
      rw [iterate_add_eq_of_repeat_and_dvd hx.1.2 hdvd_all, hx.2]
    have hcard_sd : (R.filter (fun x => T₁^[s] x = v)).card ≤ histCount S (s + d) v :=
      Finset.card_le_card hR_sub
    omega
  calc tvNumerator S s d
      ≤ ∑ v ∈ S.image (fun x => T₁^[s] x), (U.filter (fun x => T₁^[s] x = v)).card :=
        Finset.sum_le_sum fun v _ => hpointwise v
    _ = ∑ v ∈ U.image (fun x => T₁^[s] x), (U.filter (fun x => T₁^[s] x = v)).card := by
        symm
        refine Finset.sum_subset (Finset.image_subset_image (Finset.filter_subset _ S)) ?_
        intro v _ hv_not
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx heq
        exact hv_not (Finset.mem_image.mpr ⟨x, hx, heq⟩)
    _ = U.card := sum_histCount_filter_image s

/-- `T₁`-invariant basin predicate for `W1763` §4 Eq. (6): `ShortBasin d v` holds when the
forward `T₁`-orbit of `v` eventually enters a periodic cycle whose period `k ≥ 1` divides `d`. -/
private def ShortBasin (d v : ℕ) : Prop :=
  ∃ a k : ℕ, 1 ≤ k ∧ k ∣ d ∧ T₁^[k] (T₁^[a] v) = T₁^[a] v

private lemma shortBasin_step_iff (d u : ℕ) :
    ShortBasin d (T₁ u) ↔ ShortBasin d u := by
  constructor
  · rintro ⟨a, k, hk1, hkd, hper⟩
    refine ⟨a + 1, k, hk1, hkd, ?_⟩
    simpa only [Function.iterate_succ_apply] using hper
  · rintro ⟨a, k, hk1, hkd, hper⟩
    refine ⟨a, k, hk1, hkd, ?_⟩
    have h1 : T₁^[a] (T₁ u) = T₁ (T₁^[a] u) := by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    have h2 : T₁^[k] (T₁ (T₁^[a] u)) = T₁ (T₁^[k] (T₁^[a] u)) := by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    rw [h1, h2, hper]

private lemma shortBasin_iterate_iff (d u : ℕ) :
    ∀ t : ℕ, ShortBasin d (T₁^[t] u) ↔ ShortBasin d u
  | 0 => Iff.rfl
  | t + 1 => by
    rw [Function.iterate_succ_apply', shortBasin_step_iff]
    exact shortBasin_iterate_iff d u t

/-- **`W1763` §4 Eq. (6) Lower Bound**:
under `N2630ProductBound`, for any `L > 0`, any finite population `S ⊆ [L, 10L / 9)`, any date `s`,
and any admissible lag `d` divisible by every `1 ≤ m ≤ max 2 s`,
`#{x ∈ S : σ(x) > s + d} ≤ tvNumerator S s d`. -/
theorem unrepeated_add_lag_card_le_tvNumerator (hP : N2630ProductBound)
    {L : ℕ} (hL : 0 < L) (S : Finset ℕ)
    (hS : ∀ x ∈ S, L ≤ x ∧ 9 * x < 10 * L)
    (s d : ℕ) (hadm : isAdmissibleLag d)
    (hdvd_all : ∀ m : ℕ, 1 ≤ m → m ≤ max 2 s → m ∣ d) :
    (S.filter (fun x => UnrepeatedThrough T₁ x (s + d))).card ≤ tvNumerator S s d := by
  have hd_ge4 : 4 ≤ d := four_le_of_isAdmissibleLag hadm
  have h2_dvd_d : 2 ∣ d := hdvd_all 2 (by decide) (le_max_left 2 s)
  let V := S.image (fun x => T₁^[s] x)
  let V₁ := V.filter (fun v => ShortBasin d v)
  let V₂ := V.filter (fun v => ¬ ShortBasin d v)
  let U := S.filter (fun x => UnrepeatedThrough T₁ x (s + d))
  let U₁ := U.filter (fun x => ShortBasin d x)
  let U₂ := U.filter (fun x => ¬ ShortBasin d x)
  have hU_card : U.card = U₁.card + U₂.card := by
    have hsplit : U = U₁ ∪ U₂ := by
      ext x; simp only [U₁, U₂, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint U₁ U₂ := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [U₁, U₂, Finset.mem_filter] at hx₁ hx₂
      exact hx₂.2 hx₁.2
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
  have hV_sum : tvNumerator S s d =
      (∑ v ∈ V₁, (histCount S s v - histCount S (s + d) v)) +
        (∑ v ∈ V₂, (histCount S s v - histCount S (s + d) v)) := by
    unfold tvNumerator
    change ∑ v ∈ V, _ = _
    have hsplit : V = V₁ ∪ V₂ := by
      ext v; simp only [V₁, V₂, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint V₁ V₂ := by
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      simp only [V₁, V₂, Finset.mem_filter] at hv₁ hv₂
      exact hv₂.2 hv₁.2
    rw [hsplit, Finset.sum_union hdisj]
  -- Helper: any positive integer unrepeated through n ≥ t + 2 avoids 1 before t
  have havoid1_of_unrep : ∀ z t n : ℕ, 0 < z → UnrepeatedThrough T₁ z n → t + 1 ≤ n →
      ∀ i < t, 1 < T₁^[i] z := by
    intro z t n hz hunrep htn i hit
    have hpos_i : 0 < T₁^[i] z := iterate_T₁_pos hz i
    have hne1 : T₁^[i] z ≠ 1 := by
      intro heq1
      have heq1' : T₁^[i + 2] z = 1 := by
        rw [Nat.add_comm i 2, Function.iterate_add_apply, heq1]
        decide
      exact hunrep i (i + 2) (by omega) (by omega) (heq1.trans heq1'.symm)
    omega
  -- Part 1: Short-period basins (U₁.card ≤ sum over V₁)
  have hpart1 : U₁.card ≤ ∑ v ∈ V₁, (histCount S s v - histCount S (s + d) v) := by
    let W₁ := U₁.image (fun x => T₁^[s] x)
    have hW₁_sub : W₁ ⊆ V₁ := by
      intro v hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      simp only [U₁, U, Finset.mem_filter] at hx
      simp only [V₁, V, Finset.mem_filter]
      exact ⟨Finset.mem_image.mpr ⟨x, hx.1.1, rfl⟩, (shortBasin_iterate_iff d x s).mpr hx.2⟩
    have hzero_sd : ∀ v ∈ W₁, histCount S (s + d) v = 0 := by
      intro v hv
      obtain ⟨x, hx_U₁, rfl⟩ := Finset.mem_image.mp hv
      simp only [U₁, U, Finset.mem_filter] at hx_U₁
      obtain ⟨⟨hx_S, hx_unrep⟩, hx_short⟩ := hx_U₁
      obtain ⟨hx_lo, hx_hi⟩ := hS x hx_S
      have hx_pos : 0 < x := lt_of_lt_of_le hL hx_lo
      -- First prove T₁^[s] x is NOT periodic under T₁
      have hnot_per : ∀ m : ℕ, 1 ≤ m → T₁^[m] (T₁^[s] x) ≠ T₁^[s] x := by
        intro m hm1 hper_m
        obtain ⟨a, k, hk1, hkd, hper_k⟩ := (shortBasin_iterate_iff d x s).mpr hx_short
        let c := m - a % m
        have hdiv_m : m ∣ c + a := by
          have hmod : a % m < m := Nat.mod_lt a (by omega)
          have hdm := Nat.div_add_mod a m
          refine ⟨a / m + 1, ?_⟩
          dsimp [c]
          rw [Nat.mul_add, Nat.mul_one]
          omega
        have hback : T₁^[c] (T₁^[a] (T₁^[s] x)) = T₁^[s] x := by
          rw [← Function.iterate_add_apply]
          exact iterate_eq_self_of_dvd hper_m hdiv_m
        have hper_v_k : T₁^[k] (T₁^[s] x) = T₁^[s] x := by
          calc T₁^[k] (T₁^[s] x)
              = T₁^[k] (T₁^[c] (T₁^[a] (T₁^[s] x))) := by rw [hback]
            _ = T₁^[c] (T₁^[k] (T₁^[a] (T₁^[s] x))) := by
                rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
            _ = T₁^[c] (T₁^[a] (T₁^[s] x)) := by rw [hper_k]
            _ = T₁^[s] x := hback
        have hper_v_d : T₁^[s + d] x = T₁^[s] x := by
          rw [Nat.add_comm s d, Function.iterate_add_apply]
          exact iterate_eq_self_of_dvd hper_v_k hkd
        exact hx_unrep s (s + d) (by omega) le_rfl hper_v_d.symm
      unfold histCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y hy_S heq_y
      obtain ⟨hy_lo, hy_hi⟩ := hS y hy_S
      have hy_pos : 0 < y := lt_of_lt_of_le hL hy_lo
      -- y cannot repeat before s + d, else T₁^[s + d] y = T₁^[s] x would be periodic
      have hy_dist : ∀ i j : ℕ, i < j → j < s + d → T₁^[i] y ≠ T₁^[j] y := by
        intro i j hij hj heq_ij
        have hper_i : T₁^[j - i] (T₁^[i] y) = T₁^[i] y := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hij)]
          exact heq_ij.symm
        have hper_sd : T₁^[j - i] (T₁^[s + d] y) = T₁^[s + d] y := by
          have hsd_eq : T₁^[s + d] y = T₁^[(s + d) - i] (T₁^[i] y) := by
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : i ≤ s + d)]
          rw [hsd_eq, ← Function.iterate_add_apply, Nat.add_comm (j - i),
            Function.iterate_add_apply, hper_i]
        rw [heq_y] at hper_sd
        exact hnot_per (j - i) (by omega) hper_sd
      -- y cannot hit 1 before s + d, else T₁^[s + d] y ∈ {1, 2} would have period 2
      have hy_gt1 : ∀ i < s + d, 1 < T₁^[i] y := by
        intro i hi
        have hpos_i : 0 < T₁^[i] y := iterate_T₁_pos hy_pos i
        have hne1 : T₁^[i] y ≠ 1 := by
          intro hi1
          have hper1 : T₁^[2] (T₁^[i] y) = T₁^[i] y := by rw [hi1]; decide
          have hper_sd : T₁^[2] (T₁^[s + d] y) = T₁^[s + d] y := by
            have hsd_eq : T₁^[s + d] y = T₁^[(s + d) - i] (T₁^[i] y) := by
              rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hi)]
            rw [hsd_eq, ← Function.iterate_add_apply, Nat.add_comm 2,
              Function.iterate_add_apply, hper1]
          rw [heq_y] at hper_sd
          exact hnot_per 2 (by decide) hper_sd
        omega
      have hx_gt1 : ∀ i < s, 1 < T₁^[i] x :=
        havoid1_of_unrep x s (s + d) hx_pos hx_unrep (by omega)
      have hne := disjoint_transient_supports_of_admissibleLag hP hadm hL
        hx_lo hx_hi hy_lo hy_hi
        hx_gt1 (fun i j hij hj _ _ => hx_unrep i j hij (by omega))
        hy_gt1 (fun i j hij hj _ _ => hy_dist i j hij hj)
      exact hne heq_y.symm
    calc U₁.card
        = ∑ v ∈ W₁, (U₁.filter (fun x => T₁^[s] x = v)).card := (sum_histCount_filter_image s).symm
      _ ≤ ∑ v ∈ W₁, (histCount S s v - histCount S (s + d) v) := by
          refine Finset.sum_le_sum fun v hv => ?_
          rw [hzero_sd v hv, Nat.sub_zero]
          exact Finset.card_le_card (Finset.filter_subset_filter _
            (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)))
      _ ≤ ∑ v ∈ V₁, (histCount S s v - histCount S (s + d) v) :=
          Finset.sum_le_sum_of_subset hW₁_sub
  -- Part 2: Long-period or escaping basins (U₂.card ≤ sum over V₂)
  have hpart2 : U₂.card ≤ ∑ v ∈ V₂, (histCount S s v - histCount S (s + d) v) := by
    let S₂ := S.filter (fun x => ¬ ShortBasin d x)
    let V₂' := V₂.filter (fun v => windowGate L s v = 1)
    -- Every z ∈ S₂ avoids 1 at ALL times and is unrepeated through s
    have hS₂_gt1 : ∀ z ∈ S₂, ∀ i : ℕ, 1 < T₁^[i] z := by
      intro z hz i
      simp only [S₂, Finset.mem_filter] at hz
      obtain ⟨hz_S, hz_not_short⟩ := hz
      have hz_pos : 0 < z := lt_of_lt_of_le hL (hS z hz_S).1
      have hpos_i : 0 < T₁^[i] z := iterate_T₁_pos hz_pos i
      have hne1 : T₁^[i] z ≠ 1 := by
        intro hi1
        apply hz_not_short
        refine ⟨i, 2, by decide, h2_dvd_d, ?_⟩
        rw [hi1]; decide
      omega
    have hS₂_unrep_s : ∀ z ∈ S₂, UnrepeatedThrough T₁ z s := by
      intro z hz i j hij hjs heq
      simp only [S₂, Finset.mem_filter] at hz
      apply hz.2
      refine ⟨i, j - i, by omega, hdvd_all (j - i) (by omega) (by omega), ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hij)]
      exact heq.symm
    have hS₂_gate1 : ∀ z ∈ S₂, windowGate L s (T₁^[s] z) = 1 := by
      intro z hz
      have hz_S : z ∈ S := (Finset.mem_filter.mp hz).1
      obtain ⟨hz_lo, hz_hi⟩ := hS z hz_S
      have hPz : oddProduct z s < 3 / 2 :=
        lt_trans
          (hP z s (fun i _ => hS₂_gt1 z hz i)
            (fun i j hij hj _ _ => hS₂_unrep_s z hz i j hij (le_of_lt hj)))
          (by norm_num)
      exact windowGate_eq_one_of_product_lt hL hz_lo hz_hi hPz
    have hU₂_gate0 : ∀ w ∈ U₂, windowGate L s (T₁^[s + d] w) = 0 := by
      intro w hw
      simp only [U₂, U, Finset.mem_filter] at hw
      obtain ⟨⟨hw_S, hw_unrep⟩, hw_not_short⟩ := hw
      have hw_S₂ : w ∈ S₂ := Finset.mem_filter.mpr ⟨hw_S, hw_not_short⟩
      obtain ⟨hw_lo, hw_hi⟩ := hS w hw_S
      have hPw : oddProduct w (s + d) < 3 / 2 :=
        lt_trans
          (hP w (s + d) (fun i _ => hS₂_gt1 w hw_S₂ i)
            (fun i j hij hj _ _ => hw_unrep i j hij (le_of_lt hj)))
          (by norm_num)
      exact windowGate_add_admissibleLag_eq_zero_of_product_lt hadm hL hw_lo hw_hi hPw
    -- Sum of histCount S s v over V₂' equals S₂.card
    have hsum_s_eq : ∑ v ∈ V₂', histCount S s v = S₂.card := by
      have hfib_eq : ∀ v ∈ V₂', S.filter (fun x => T₁^[s] x = v) =
          S₂.filter (fun x => T₁^[s] x = v) := by
        intro v hv
        have hv_not_short : ¬ ShortBasin d v := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
        ext x
        simp only [S₂, Finset.mem_filter]
        constructor
        · rintro ⟨hx_S, rfl⟩
          exact ⟨⟨hx_S, fun hsx => hv_not_short ((shortBasin_iterate_iff d x s).mpr hsx)⟩, rfl⟩
        · rintro ⟨⟨hx_S, _⟩, heq⟩
          exact ⟨hx_S, heq⟩
      have himg_sub : S₂.image (fun x => T₁^[s] x) ⊆ V₂' := by
        intro v hv
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
        have hz_S : z ∈ S := (Finset.mem_filter.mp hz).1
        have hz_not : ¬ ShortBasin d z := (Finset.mem_filter.mp hz).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, hS₂_gate1 z hz⟩
        · exact Finset.mem_image.mpr ⟨z, hz_S, rfl⟩
        · exact fun hs_z => hz_not ((shortBasin_iterate_iff d z s).mp hs_z)
      calc ∑ v ∈ V₂', histCount S s v
          = ∑ v ∈ V₂', (S₂.filter (fun x => T₁^[s] x = v)).card :=
              Finset.sum_congr rfl fun v hv => by unfold histCount; rw [hfib_eq v hv]
        _ = ∑ v ∈ S₂.image (fun x => T₁^[s] x), (S₂.filter (fun x => T₁^[s] x = v)).card := by
              symm
              refine Finset.sum_subset himg_sub fun v _ hv_not => ?_
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro z hz heq
              exact hv_not (Finset.mem_image.mpr ⟨z, hz, heq⟩)
        _ = S₂.card := sum_histCount_filter_image s
    -- Sum of histCount S (s + d) v over V₂' is at most (S₂ \ U₂).card = S₂.card - U₂.card
    let R₂ := S₂.filter (fun x => ¬ UnrepeatedThrough T₁ x (s + d))
    have hS₂_split : S₂.card = U₂.card + R₂.card := by
      have heq_set : S₂ = U₂ ∪ R₂ := by
        ext x
        simp only [S₂, U₂, U, R₂, Finset.mem_union, Finset.mem_filter]
        tauto
      have hdisj : Disjoint U₂ R₂ := by
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [U₂, U, R₂, Finset.mem_filter] at hx₁ hx₂
        exact hx₂.2 hx₁.1.2
      rw [heq_set, Finset.card_union_of_disjoint hdisj]
    have hsum_sd_le : ∑ v ∈ V₂', histCount S (s + d) v ≤ R₂.card := by
      have hfib_sub : ∀ v ∈ V₂', S.filter (fun y => T₁^[s + d] y = v) ⊆
          R₂.filter (fun y => T₁^[s + d] y = v) := by
        intro v hv y hy
        have hv_not_short : ¬ ShortBasin d v :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
        have hv_gate1 : windowGate L s v = 1 := (Finset.mem_filter.mp hv).2
        obtain ⟨hy_S, hy_eq⟩ := Finset.mem_filter.mp hy
        have hy_not_short : ¬ ShortBasin d y := by
          intro hshort
          apply hv_not_short
          rw [← hy_eq]
          exact (shortBasin_iterate_iff d y (s + d)).mpr hshort
        have hy_not_unrep : ¬ UnrepeatedThrough T₁ y (s + d) := by
          intro hunrep
          have hy_U₂ : y ∈ U₂ :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hy_S, hunrep⟩, hy_not_short⟩
          have hg0 := hU₂_gate0 y hy_U₂
          rw [hy_eq] at hg0
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨hy_S, hy_not_short⟩, hy_not_unrep⟩, hy_eq⟩
      calc ∑ v ∈ V₂', histCount S (s + d) v
          ≤ ∑ v ∈ V₂', (R₂.filter (fun y => T₁^[s + d] y = v)).card :=
              Finset.sum_le_sum fun v hv => Finset.card_le_card (hfib_sub v hv)
        _ ≤ ∑ v ∈ V₂' ∪ R₂.image (fun y => T₁^[s + d] y),
              (R₂.filter (fun y => T₁^[s + d] y = v)).card :=
              Finset.sum_le_sum_of_subset Finset.subset_union_left
        _ = ∑ v ∈ R₂.image (fun y => T₁^[s + d] y),
              (R₂.filter (fun y => T₁^[s + d] y = v)).card := by
              symm
              refine Finset.sum_subset Finset.subset_union_right fun v _ hv_not => ?_
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro y hy heq
              exact hv_not (Finset.mem_image.mpr ⟨y, hy, heq⟩)
        _ = R₂.card := sum_histCount_filter_image (s + d)
    -- Use (∑ a_v) - (∑ b_v) ≤ ∑ (a_v - b_v) in ℕ
    have hnat_sum_sub :
        (∑ v ∈ V₂', histCount S s v) - (∑ v ∈ V₂', histCount S (s + d) v) ≤
          ∑ v ∈ V₂', (histCount S s v - histCount S (s + d) v) := by
      have hadd : ∑ v ∈ V₂', histCount S s v ≤
          (∑ v ∈ V₂', (histCount S s v - histCount S (s + d) v)) +
            (∑ v ∈ V₂', histCount S (s + d) v) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun v _ => by omega
      omega
    have hV₂'_le_V₂ :
        ∑ v ∈ V₂', (histCount S s v - histCount S (s + d) v) ≤
          ∑ v ∈ V₂, (histCount S s v - histCount S (s + d) v) :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ V₂)
    omega
  change U.card ≤ tvNumerator S s d
  rw [hU_card, hV_sum]
  exact Nat.add_le_add hpart1 hpart2

/-- **`W1763` §4 Eq. (6) — Complete Finite-Population First-Repeat Total-Variation Sandwich.**
Under `N2630ProductBound`, for any `L > 0`, any finite population `S ⊆ [L, 10L / 9)`, any date `s`,
and any admissible lag `d` (`5 / 3 ≤ m(2 ^ (-d)) ≤ 9 / 5`) divisible by every integer in
`[1, max 2 s]`,
`#{x ∈ S : σ(x) > s + d} ≤ tvNumerator S s d ≤ #{x ∈ S : σ(x) > s}`. -/
theorem firstRepeat_tv_sandwich (hP : N2630ProductBound)
    {L : ℕ} (hL : 0 < L) (S : Finset ℕ)
    (hS : ∀ x ∈ S, L ≤ x ∧ 9 * x < 10 * L)
    (s d : ℕ) (hadm : isAdmissibleLag d)
    (hdvd_all : ∀ m : ℕ, 1 ≤ m → m ≤ max 2 s → m ∣ d) :
    (S.filter (fun x => UnrepeatedThrough T₁ x (s + d))).card ≤ tvNumerator S s d ∧
      tvNumerator S s d ≤ (S.filter (fun x => UnrepeatedThrough T₁ x s)).card :=
  ⟨unrepeated_add_lag_card_le_tvNumerator hP hL S hS s d hadm hdvd_all,
   tvNumerator_le_unrepeated_card S s d (fun m hm1 hms => hdvd_all m hm1 (le_trans hms (le_max_right 2 s)))⟩

/-! ### Concrete `decide +kernel` Multi-Cycle Verification on the `3n + 5` Shortcut Map (`T₅`) -/

/-- The `3n + 5` shortcut map `T₅`: `T₅ (2x) = x`, `T₅ (2x + 1) = 3x + 4`. -/
def T₅ (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 5) / 2

theorem T₅_even (x : ℕ) : T₅ (2 * x) = x := by
  unfold T₅
  rw [if_pos (by omega)]
  omega

theorem T₅_odd (x : ℕ) : T₅ (2 * x + 1) = 3 * x + 4 := by
  unfold T₅
  rw [if_neg (by omega)]
  omega

private def checkEntersCycleT₅ (x τ p : ℕ) : Bool :=
  decide (0 < p) &&
  decide (T₅^[p] (T₅^[τ] x) = T₅^[τ] x) &&
  (List.range p).all (fun q => decide (q = 0 ∨ T₅^[q] (T₅^[τ] x) ≠ T₅^[τ] x)) &&
  (List.range τ).all (fun i =>
    decide (T₅^[i] x ∉ (List.range (τ + p - (i + 1))).map (fun k => T₅^[i + 1 + k] x)))

private lemma entersCycleAt_T₅_of_check {x τ p : ℕ}
    (hc : checkEntersCycleT₅ x τ p = true) :
    EntersCycleAt T₅ x τ p := by
  unfold checkEntersCycleT₅ at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    List.mem_map] at hc
  obtain ⟨⟨⟨hp_pos, hper⟩, hmin_list⟩, hpre_list⟩ := hc
  have hmin : IsMinimalPeriod T₅ (T₅^[τ] x) p := by
    refine ⟨hp_pos, hper, fun q hq_pos hq_lt => ?_⟩
    rcases hmin_list q hq_lt with rfl | hne
    · omega
    · exact hne
  refine ⟨hmin, fun i j hi_lt hij heq => ?_⟩
  -- For any j ≥ τ, T₅^[j] x equals T₅^[τ + ((j - τ) % p)] x ∈ {T₅^[i + 1] x, ..., T₅^[τ + p - 1] x}
  by_cases hj_lt : j < τ + p
  · apply hpre_list i hi_lt
    refine ⟨j - (i + 1), by omega, ?_⟩
    rw [show i + 1 + (j - (i + 1)) = j by omega]
    exact heq.symm
  · have hτj : τ ≤ j := by omega
    let r := (j - τ) % p
    have hr_lt : r < p := Nat.mod_lt (j - τ) hp_pos
    have hj_red : T₅^[j] x = T₅^[τ + r] x := by
      have hdiv : r + p * ((j - τ) / p) = j - τ := by
        rw [Nat.add_comm]; exact Nat.div_add_mod (j - τ) p
      have hj_eq : j = (r + p * ((j - τ) / p)) + τ := by omega
      rw [hj_eq, Function.iterate_add_apply, Function.iterate_add_apply,
        iterate_mul_eq_self hper ((j - τ) / p),
        Nat.add_comm τ r, Function.iterate_add_apply]
    rw [hj_red] at heq
    apply hpre_list i hi_lt
    refine ⟨(τ + r) - (i + 1), by omega, ?_⟩
    rw [show i + 1 + (τ + r - (i + 1)) = τ + r by omega]
    exact heq.symm

/-- `T₅`-trajectory from `20` (`20 → 10 → 5 → 10`): entry `τ = 1`, minimal period `p = 2`,
first repeat `σ = 3`. -/
theorem entersCycleAt_T₅_20 : EntersCycleAt T₅ 20 1 2 :=
  entersCycleAt_T₅_of_check (by decide +kernel)

/-- `T₅`-trajectory from `8` (`8 → 4 → 2 → 1 → 4`): entry `τ = 1`, minimal period `p = 3`,
first repeat `σ = 4`. -/
theorem entersCycleAt_T₅_8 : EntersCycleAt T₅ 8 1 3 :=
  entersCycleAt_T₅_of_check (by decide +kernel)

/-- `T₅`-trajectory from `3` (`3 → 7 → 13 → 22 → 11 → 19 → 31 → 49 → 76 → 38 → 19`):
entry `τ = 5`, minimal period `p = 5`, first repeat `σ = 10`. -/
theorem entersCycleAt_T₅_3 : EntersCycleAt T₅ 3 5 5 :=
  entersCycleAt_T₅_of_check (by decide +kernel)

/-- Second disjoint `5`-cycle of `T₅` from `23` (`(23, 37, 58, 29, 46)`): entry `τ = 0`,
minimal period `p = 5`, first repeat `σ = 5`. -/
theorem entersCycleAt_T₅_23 : EntersCycleAt T₅ 23 0 5 :=
  entersCycleAt_T₅_of_check (by decide +kernel)

/-- **Multi-Cycle Period Divisibility Contrast on `T₅`**:
for every date `s ≥ 5`:
1. At fixed lag `d = 4` (`isAdmissibleLag 4`): the period-`2` orbit from `20` self-matches
   (`T₅^[s + 4] 20 = T₅^[s] 20`), whereas the period-`3` orbit from `8` and both period-`5`
   orbits from `3` and `23` NEVER self-match (`T₅^[s + 4] x ≠ T₅^[s] x`, because `3 ∤ 4` and `5 ∤ 4`).
2. At the admissible lag `d = 210` (`isAdmissibleLag 210`, divisible by `30 = lcm(2, 3, 5)`):
   ALL FOUR distinct cycles self-match simultaneously (`T₅^[s + 210] x = T₅^[s] x`). -/
theorem T₅_multi_cycle_lag_contrast {s : ℕ} (hs : 5 ≤ s) :
    (isAdmissibleLag 4 ∧
      T₅^[s + 4] 20 = T₅^[s] 20 ∧
      T₅^[s + 4] 8 ≠ T₅^[s] 8 ∧
      T₅^[s + 4] 3 ≠ T₅^[s] 3 ∧
      T₅^[s + 4] 23 ≠ T₅^[s] 23) ∧
    (isAdmissibleLag 210 ∧
      T₅^[s + 210] 20 = T₅^[s] 20 ∧
      T₅^[s + 210] 8 = T₅^[s] 8 ∧
      T₅^[s + 210] 3 = T₅^[s] 3 ∧
      T₅^[s + 210] 23 = T₅^[s] 23) := by
  have h20 := iterate_add_eq_iff_dvd entersCycleAt_T₅_20.1 (by omega : 1 ≤ s)
  have h8 := iterate_add_eq_iff_dvd entersCycleAt_T₅_8.1 (by omega : 1 ≤ s)
  have h3 := iterate_add_eq_iff_dvd entersCycleAt_T₅_3.1 (by omega : 5 ≤ s)
  have h23 := iterate_add_eq_iff_dvd entersCycleAt_T₅_23.1 (by omega : 0 ≤ s)
  refine ⟨⟨⟨3, admissibleLagPair_four_three⟩,
      (h20 4).mpr (by decide),
      mt (h8 4).mp (by decide),
      mt (h3 4).mp (by decide),
      mt (h23 4).mp (by decide)⟩,
    ⟨⟨133, admissibleLagPair_210_133⟩,
      (h20 210).mpr (by decide),
      (h8 210).mpr (by decide),
      (h3 210).mpr (by decide),
      (h23 210).mpr (by decide)⟩⟩

end Collatz.ElevenBinSeparation
