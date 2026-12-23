import Collatz.Statements
import Collatz.Affine
import Collatz.Terras

/-!
# Fixed-Block `R` Prefix Multiplicities, `z`-Box Bijections, Exponential `L^∞` Blowup, and `L^2` Spike Excision

This module formalizes the complete structural and quantitative theory of fixed-block-position `R`
prefix multiplicities `M_R(z₀, k)` and boundary `R + h = B` (zero free high bits) forced-parity
`z`-box transfers for the shortcut Collatz map `T₁`:

1. **Theorem B.1 — Exact Base-`3^k` Prefix Range & Forced-Parity `z`-Box Bijection (`R + h = B`)**:
   * `T₁_iterate_lt_three_pow`: every `r < 2 ^ R` satisfies `T₁^[R] r < 3 ^ Cycles.oddCount r R`,
     with sharpness at both endpoints (`T₁_iterate_zero`, `oddCount_zero_start` at `r = 0`, and
     `T₁_iterate_top_endpoint`, `oddCount_top_endpoint` at `r = 2 ^ R - 2 ^ (R - k)` for `k ≤ R`).
   * `oddCount_add_two_pow_mul` & `T₁_iterate_add_two_pow_mul`: shift laws across `r + 2 ^ R * w`.
   * `prefixMult`, `boxMult`, and `boxMult_eq_prefixMult`: exact quotient–remainder multiplicity
     independence `boxMult R h k z = prefixMult R k (z % 3 ^ k)` for all `z < 3 ^ k * 2 ^ h`.
   * `forcedParitySlice_card`, `forcedParitySlice_image_mod_three_pow`,
     `forcedParitySlice_bijOn_mod_three_pow`, and `forcedParityWordSlice_bijOn_mod_three_pow`:
     every forced `h`-step parity slice `{z < 3 ^ k * 2 ^ h | z % 2 ^ h = u}` (`u < 2 ^ h`, or
     equivalently `{z < 3 ^ k * 2 ^ h | parityBoolVector z h = ω}` for `ω : Fin h → Bool`) has
     exact cardinality `3 ^ k` and projects bijectively onto `Finset.range (3 ^ k)` under
     `z ↦ z % 3 ^ k`.

2. **Theorem B.2 — Exact `3n + 1` ↔ `3n - 1` Complement Duality**:
   * `TMinus` and `oddCountMinus` for the mirror shortcut map `x ↦ x / 2` (even),
     `(3 * x - 1) / 2` (odd).
   * `complement_duality_parity`, `complement_duality_oddCount`, and `complement_duality_sum`:
     for every `1 ≤ n < 2 ^ R`, `T₁^[i] (2 ^ R - n)` and `TMinus^[i] n` have identical parities
     for `i < R`, equal odd-step counts for `i ≤ R`, and satisfy
     `T₁^[i] (2 ^ R - n) + TMinus^[i] n = 2 ^ (R - i) * 3 ^ Cycles.oddCount (2 ^ R - n) i`.
   * `prefixMult_top_eq_card_TMinus_one`: for `1 ≤ k`,
     `prefixMult R k (3 ^ k - 1) = #{1 ≤ n < 2 ^ R | oddCountMinus n R = k ∧ TMinus^[R] n = 1}`.

3. **Theorem B.3 — Unconditional Mod-27 Minimax Proof of Exponential Central Multiplicity Blowup**:
   * The 6-word prefix-`E` backward `TMinus` macro-alphabet
     `S = {EE, EEO, EEOO, EOE, EOEO, EOOE}` (`Δe = 2`, `Δk₀ ∈ {0, 1, 2}`), unique decodability
     (`concatMacros_injective`), global injectivity of backward evaluation from `y₀ = 4`
     (`applyLetters_four_injective`), and exact padding via the odd fixed point `TMinus 1 = 1`
     to any `(R, k)` with `R - k = 2 * m + 2` and `2 * m + 1 ≤ k ≤ R`.
   * Kernel-certified (`decide +kernel`) integer mod-27 minimax eigenvector `W27 : Fin 27 → ℕ`:
     `∀ c : Fin 27, 18566 * W27 c ≤ 10000 * minimaxStep27 W27 c` (`18566 / 10000 > 16 / 9`).
   * `central_prefixMult_div_HR_exp_lower`, `central_prefixMult_div_HR_superpoly_tendsto`, and
     `not_central_prefixMult_div_HR_le_poly`: at exact central `k = 2 * m + 2` (`R = 2 * k`,
     `H_R = (4 / 3) ^ k`), `prefixMult (2 * k) k (3 ^ k - 1) / (4 / 3) ^ k` grows exponentially in
     `m` with base `83547 / 80000 > 1` and cannot be bounded by any polynomial in `R`.

4. **Constructive `L^2` Cauchy–Schwarz & Markov Spike-Excision Transfer Bounds**:
   * `sum_prefixMult_sq_cauchy_schwarz` and `prefixMult_spike_excision_bound` (plus explicit
     high-spike Markov mass bound `prefixMult_spikeSet_sum_le`) on `B ⊆ Finset.range (3 ^ k)`.
   * Exact `z`-box lifted bounds on single forced-parity slices and across full `2 ^ h` families of
     forced-parity subsets (`boxMult_slice_spike_excision_bound`,
     `boxMult_family_spike_excision_bound`, `boxMult_wordFamily_spike_excision_bound`,
     `boxMult_family_cauchy_schwarz`, `boxMult_wordFamily_cauchy_schwarz`).
-/

namespace Collatz
namespace PrefixMultiplicityBlowup

open Finset Filter Topology Collatz.Cycles Collatz.Affine

/-! ## Part 1: Theorem B.1 — Exact Base-`3^k` Prefix Range & Forced-Parity `z`-Box Bijection -/

/-- Translation of `Cycles.oddCount` by a multiple of `2 ^ R`. -/
theorem oddCount_add_two_pow_mul (R r w : ℕ) :
    Cycles.oddCount (r + 2 ^ R * w) R = Cycles.oddCount r R := by
  have hmod : r + 2 ^ R * w ≡ r [MOD 2 ^ R] := by
    unfold Nat.ModEq
    exact Nat.add_mul_mod_self_left r (2 ^ R) w
  exact Affine.oddCount_eq_of_modEq hmod

/-- Translation of `T₁^[R]` by a multiple of `2 ^ R`. -/
theorem T₁_iterate_add_two_pow_mul (R r w : ℕ) :
    T₁^[R] (r + 2 ^ R * w) = T₁^[R] r + 3 ^ Cycles.oddCount r R * w :=
  Affine.iterate_add_two_pow_mul r w R

/-- **Theorem B.1(1) — Sharp Base-`3^k` Prefix Range.**
Every `r < 2 ^ R` satisfies `T₁^[R] r < 3 ^ Cycles.oddCount r R`. -/
theorem T₁_iterate_lt_three_pow :
    ∀ {R r : ℕ}, r < 2 ^ R → T₁^[R] r < 3 ^ Cycles.oddCount r R
  | 0, r, hr => by
      have hr0 : r = 0 := by omega
      subst hr0
      simp
  | R + 1, r, hr => by
      set r₀ : ℕ := r % 2 ^ R
      set b : ℕ := r / 2 ^ R
      have h2R_pos : 0 < 2 ^ R := by positivity
      have hr₀_lt : r₀ < 2 ^ R := Nat.mod_lt r h2R_pos
      have hr_eq : r = r₀ + 2 ^ R * b := by
        dsimp [r₀, b]
        have hdiv := (Nat.div_add_mod r (2 ^ R)).symm
        omega
      have hb_le : b ≤ 1 := by
        by_contra hgt
        have hb2 : 2 ≤ b := by omega
        have hge : 2 ^ (R + 1) ≤ r := by
          calc 2 ^ (R + 1) = 2 ^ R * 2 := by rw [pow_succ]
            _ ≤ 2 ^ R * b := Nat.mul_le_mul_left (2 ^ R) hb2
            _ ≤ r₀ + 2 ^ R * b := Nat.le_add_left _ _
            _ = r := hr_eq.symm
        omega
      have hk_eq : Cycles.oddCount r R = Cycles.oddCount r₀ R := by
        rw [hr_eq]
        exact oddCount_add_two_pow_mul R r₀ b
      have hiter_R : T₁^[R] r = T₁^[R] r₀ + 3 ^ Cycles.oddCount r₀ R * b := by
        rw [hr_eq]
        exact T₁_iterate_add_two_pow_mul R r₀ b
      have hih : T₁^[R] r₀ < 3 ^ Cycles.oddCount r₀ R := T₁_iterate_lt_three_pow hr₀_lt
      have hb_mul : 3 ^ Cycles.oddCount r₀ R * b ≤ 3 ^ Cycles.oddCount r₀ R := by
        have h1 := Nat.mul_le_mul_left (3 ^ Cycles.oddCount r₀ R) hb_le
        simpa using h1
      set y : ℕ := T₁^[R] r
      set k₀ : ℕ := Cycles.oddCount r₀ R
      have hy_lt : y < 2 * 3 ^ k₀ := by
        rw [hiter_R]
        omega
      rw [Function.iterate_succ_apply', Cycles.oddCount_succ, hk_eq]
      change T₁ y < 3 ^ (k₀ + y % 2)
      rcases Nat.mod_two_eq_zero_or_one y with hy0 | hy1
      · rw [Cycles.T₁_even hy0, hy0, Nat.add_zero]
        omega
      · rw [Cycles.T₁_odd hy1, hy1, pow_succ]
        omega

/-- Bottom endpoint sharpness (`r = 0`): `T₁^[R] 0 = 0`. -/
theorem T₁_iterate_zero (R : ℕ) : T₁^[R] 0 = 0 := by
  induction R with
  | zero => rfl
  | succ R ih =>
      rw [Function.iterate_succ_apply', ih]
      rfl

/-- Bottom endpoint sharpness (`r = 0`): `Cycles.oddCount 0 R = 0`. -/
theorem oddCount_zero_start (R : ℕ) : Cycles.oddCount 0 R = 0 := by
  induction R with
  | zero => simp
  | succ R ih =>
      rw [Cycles.oddCount_succ, ih, T₁_iterate_zero]

lemma T₁_iterate_two_pow_mul (a u : ℕ) : T₁^[a] (2 ^ a * u) = u := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [Function.iterate_succ_apply]
      have hmul : 2 ^ (a + 1) * u = 2 * (2 ^ a * u) := by
        rw [pow_succ]
        ring
      have hev : (2 ^ (a + 1) * u) % 2 = 0 := by
        rw [hmul, Nat.mul_mod_right]
      rw [Cycles.T₁_even hev, hmul, Nat.mul_div_right _ (by norm_num), ih]

lemma oddCount_two_pow_mul (a u : ℕ) : Cycles.oddCount (2 ^ a * u) a = 0 := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [Affine.oddCount_succ_left]
      have hmul : 2 ^ (a + 1) * u = 2 * (2 ^ a * u) := by
        rw [pow_succ]
        ring
      have hev : (2 ^ (a + 1) * u) % 2 = 0 := by
        rw [hmul, Nat.mul_mod_right]
      rw [hev, zero_add, Cycles.T₁_even hev, hmul, Nat.mul_div_right _ (by norm_num), ih]

lemma T₁_and_oddCount_mul_two_pow_sub_one :
    ∀ (k : ℕ) {c : ℕ}, 1 ≤ c →
      T₁^[k] (c * 2 ^ k - 1) = c * 3 ^ k - 1 ∧ Cycles.oddCount (c * 2 ^ k - 1) k = k
  | 0, c, _ => by simp
  | k + 1, c, hc => by
      have hc2_pos : 1 ≤ c * 2 ^ k :=
        Nat.mul_le_mul hc (Nat.one_le_pow k 2 (by norm_num))
      have hx_eq : c * 2 ^ (k + 1) - 1 = 2 * (c * 2 ^ k) - 1 := by
        rw [pow_succ]
        ring_nf
      have hodd : (c * 2 ^ (k + 1) - 1) % 2 = 1 := by omega
      have hT : T₁ (c * 2 ^ (k + 1) - 1) = (3 * c) * 2 ^ k - 1 := by
        rw [Cycles.T₁_odd hodd]
        have hnum : 3 * (c * 2 ^ (k + 1) - 1) + 1 = 2 * ((3 * c) * 2 ^ k - 1) := by
          have hmul3 : (3 * c) * 2 ^ k = 3 * (c * 2 ^ k) := by ring
          rw [hx_eq, hmul3]
          omega
        rw [hnum, Nat.mul_div_right _ (by norm_num)]
      obtain ⟨hiter, hcnt⟩ := T₁_and_oddCount_mul_two_pow_sub_one k (by omega : 1 ≤ 3 * c)
      constructor
      · rw [Function.iterate_succ_apply, hT, hiter]
        have h3 : (3 * c) * 3 ^ k = c * 3 ^ (k + 1) := by
          rw [pow_succ]
          ring
        rw [h3]
      · rw [Affine.oddCount_succ_left, hodd, hT, hcnt, Nat.add_comm]

/-- Top endpoint sharpness (`r = 2 ^ R - 2 ^ (R - k)` for `k ≤ R`):
`T₁^[R] (2 ^ R - 2 ^ (R - k)) = 3 ^ k - 1`. -/
theorem T₁_iterate_top_endpoint {R k : ℕ} (hk : k ≤ R) :
    T₁^[R] (2 ^ R - 2 ^ (R - k)) = 3 ^ k - 1 := by
  have hpow : 2 ^ R = 2 ^ (R - k) * 2 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  have hr_eq : 2 ^ R - 2 ^ (R - k) = 2 ^ (R - k) * (2 ^ k - 1) := by
    rw [hpow, Nat.mul_sub_left_distrib, mul_one]
  have hstep : T₁^[R] (2 ^ (R - k) * (2 ^ k - 1)) =
      T₁^[k + (R - k)] (2 ^ (R - k) * (2 ^ k - 1)) := by
    rw [Nat.add_sub_of_le hk]
  rw [hr_eq, hstep, Function.iterate_add_apply, T₁_iterate_two_pow_mul]
  simpa using (T₁_and_oddCount_mul_two_pow_sub_one k (c := 1) (le_refl 1)).1

/-- Top endpoint sharpness (`r = 2 ^ R - 2 ^ (R - k)` for `k ≤ R`):
`Cycles.oddCount (2 ^ R - 2 ^ (R - k)) R = k`. -/
theorem oddCount_top_endpoint {R k : ℕ} (hk : k ≤ R) :
    Cycles.oddCount (2 ^ R - 2 ^ (R - k)) R = k := by
  have hpow : 2 ^ R = 2 ^ (R - k) * 2 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  have hr_eq : 2 ^ R - 2 ^ (R - k) = 2 ^ (R - k) * (2 ^ k - 1) := by
    rw [hpow, Nat.mul_sub_left_distrib, mul_one]
  have hstep : Cycles.oddCount (2 ^ (R - k) * (2 ^ k - 1)) R =
      Cycles.oddCount (2 ^ (R - k) * (2 ^ k - 1)) ((R - k) + k) := by
    rw [Nat.sub_add_cancel hk]
  rw [hr_eq, hstep, Affine.oddCount_add, oddCount_two_pow_mul, zero_add, T₁_iterate_two_pow_mul]
  simpa using (T₁_and_oddCount_mul_two_pow_sub_one k (c := 1) (le_refl 1)).2

/-- Exact prefix multiplicity `M_R(z₀, k)` of `z₀` at early odd-step count `k` over `r < 2 ^ R`. -/
def prefixMult (R k z₀ : ℕ) : ℕ :=
  ((Finset.range (2 ^ R)).filter (fun r => Cycles.oddCount r R = k ∧ T₁^[R] r = z₀)).card

/-- Exact dyadic box multiplicity at `R + h = B` (zero free high bits) of `z = T₁^[R] x` over
`x < 2 ^ (R + h)`. -/
def boxMult (R h k z : ℕ) : ℕ :=
  ((Finset.range (2 ^ (R + h))).filter (fun x => Cycles.oddCount x R = k ∧ T₁^[R] x = z)).card

/-- `prefixMult R k z₀ = 0` outside the base-`3^k` prefix range `z₀ < 3 ^ k`. -/
theorem prefixMult_eq_zero_of_ge {R k z₀ : ℕ} (hz : 3 ^ k ≤ z₀) :
    prefixMult R k z₀ = 0 := by
  unfold prefixMult
  rw [card_eq_zero, filter_eq_empty_iff]
  intro r hr
  rintro ⟨hk, hT⟩
  have hlt := T₁_iterate_lt_three_pow (mem_range.mp hr)
  rw [hk, hT] at hlt
  omega

/-- **Theorem B.1(2) — Exact Quotient–Remainder Multiplicity Independence.**
At `R + h = B`, for every `z < 3 ^ k * 2 ^ h`, `boxMult R h k z = prefixMult R k (z % 3 ^ k)`,
independent of `w = z / 3 ^ k`. -/
theorem boxMult_eq_prefixMult {R h k z : ℕ} (hz : z < 3 ^ k * 2 ^ h) :
    boxMult R h k z = prefixMult R k (z % 3 ^ k) := by
  unfold boxMult prefixMult
  symm
  set w : ℕ := z / 3 ^ k
  have h3k_pos : 0 < 3 ^ k := by positivity
  have hw_lt : w < 2 ^ h := by
    dsimp [w]
    exact Nat.div_lt_of_lt_mul hz
  refine card_bij (fun r _ => r + 2 ^ R * w) ?_ ?_ ?_
  · intro r hr
    obtain ⟨hr_range, hr_k, hr_T⟩ := mem_filter.mp hr
    have hr_lt : r < 2 ^ R := mem_range.mp hr_range
    have hx_lt : r + 2 ^ R * w < 2 ^ (R + h) := by
      have h1 : r + 2 ^ R * w < 2 ^ R * (w + 1) := by
        rw [mul_add, mul_one]
        omega
      have h2 : 2 ^ R * (w + 1) ≤ 2 ^ R * 2 ^ h := Nat.mul_le_mul_left (2 ^ R) (by omega)
      rw [pow_add]
      omega
    refine mem_filter.mpr ⟨mem_range.mpr hx_lt, ?_, ?_⟩
    · rw [oddCount_add_two_pow_mul, hr_k]
    · rw [T₁_iterate_add_two_pow_mul, hr_k, hr_T]
      dsimp [w]
      have hdiv := Nat.div_add_mod z (3 ^ k)
      omega
  · intro r₁ _ r₂ _ heq
    omega
  · intro x hx
    obtain ⟨hx_range, hx_k, hx_T⟩ := mem_filter.mp hx
    set r : ℕ := x % 2 ^ R
    set w' : ℕ := x / 2 ^ R
    have h2R_pos : 0 < 2 ^ R := by positivity
    have hr_lt : r < 2 ^ R := Nat.mod_lt x h2R_pos
    have hx_eq : x = r + 2 ^ R * w' := by
      dsimp [r, w']
      have hdiv := (Nat.div_add_mod x (2 ^ R)).symm
      omega
    have hr_k : Cycles.oddCount r R = k := by
      have h := oddCount_add_two_pow_mul R r w'
      rw [← hx_eq] at h
      omega
    have hz_eq : z = T₁^[R] r + 3 ^ k * w' := by
      have h := T₁_iterate_add_two_pow_mul R r w'
      rw [← hx_eq, hx_T, hr_k] at h
      exact h
    have hr_T_lt : T₁^[R] r < 3 ^ k := by
      rw [← hr_k]
      exact T₁_iterate_lt_three_pow hr_lt
    have hz_mod : z % 3 ^ k = T₁^[R] r := by
      rw [hz_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_T_lt]
    have hw_eq : w = w' := by
      dsimp [w]
      rw [hz_eq, Nat.add_mul_div_left _ _ h3k_pos, Nat.div_eq_zero_iff.mpr (Or.inr hr_T_lt),
        zero_add]
    refine ⟨r, mem_filter.mpr ⟨mem_range.mpr hr_lt, hr_k, hz_mod.symm⟩, ?_⟩
    rw [hw_eq, ← hx_eq]

/-- The forced-parity `z`-box slice `{z < 3 ^ k * 2 ^ h | z % 2 ^ h = u}`. -/
def forcedParitySlice (k h u : ℕ) : Finset ℕ :=
  (Finset.range (3 ^ k * 2 ^ h)).filter (fun z => z % 2 ^ h = u)

/-- **Exact Cardinality of a Forced-Parity `z`-Box Slice.**
For every `u < 2 ^ h`, `forcedParitySlice k h u` has exact cardinality `3 ^ k`. -/
theorem forcedParitySlice_card {k h u : ℕ} (hu : u < 2 ^ h) :
    (forcedParitySlice k h u).card = 3 ^ k := by
  have hbij : (Finset.range (3 ^ k)).card = (forcedParitySlice k h u).card := by
    unfold forcedParitySlice
    have h2h_pos : 0 < 2 ^ h := by positivity
    refine card_bij (fun q _ => 2 ^ h * q + u) ?_ ?_ ?_
    · intro q hq
      have hq_lt : q < 3 ^ k := mem_range.mp hq
      have hz_lt : 2 ^ h * q + u < 3 ^ k * 2 ^ h := by
        have h1 : 2 ^ h * q + u < 2 ^ h * (q + 1) := by
          rw [mul_add, mul_one]
          omega
        have h2 : 2 ^ h * (q + 1) ≤ 2 ^ h * 3 ^ k := Nat.mul_le_mul_left (2 ^ h) (by omega)
        have h3 : 2 ^ h * 3 ^ k = 3 ^ k * 2 ^ h := mul_comm _ _
        omega
      refine mem_filter.mpr ⟨mem_range.mpr hz_lt, ?_⟩
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
    · intro q₁ _ q₂ _ heq
      have hmul : 2 ^ h * q₁ = 2 ^ h * q₂ := Nat.add_right_cancel heq
      exact Nat.eq_of_mul_eq_mul_left h2h_pos hmul
    · intro z hz
      obtain ⟨hz_range, hz_mod⟩ := mem_filter.mp hz
      have hz_lt : z < 3 ^ k * 2 ^ h := mem_range.mp hz_range
      set q : ℕ := z / 2 ^ h
      have hq_lt : q < 3 ^ k := by
        dsimp [q]
        rw [mul_comm] at hz_lt
        exact Nat.div_lt_of_lt_mul hz_lt
      refine ⟨q, mem_range.mpr hq_lt, ?_⟩
      dsimp [q]
      rw [← hz_mod]
      exact Nat.div_add_mod z (2 ^ h)
  rw [← hbij, card_range]

/-- Injectivity of `z ↦ z % 3 ^ k` on `forcedParitySlice k h u`. -/
lemma forcedParitySlice_injOn_mod_three_pow (k h u : ℕ) :
    Set.InjOn (fun z => z % 3 ^ k) (forcedParitySlice k h u : Set ℕ) := by
  intro z₁ hz₁ z₂ hz₂ hmod3
  rw [mem_coe, forcedParitySlice, mem_filter, mem_range] at hz₁ hz₂
  have hcop : Nat.Coprime (3 ^ k) (2 ^ h) := Nat.Coprime.pow k h (by decide)
  have hm3 : z₁ ≡ z₂ [MOD 3 ^ k] := hmod3
  have hm2 : z₁ ≡ z₂ [MOD 2 ^ h] := by
    unfold Nat.ModEq
    rw [hz₁.2, hz₂.2]
  rcases le_total z₁ z₂ with hle | hle
  · have hd3 : 3 ^ k ∣ z₂ - z₁ := (Nat.modEq_iff_dvd' hle).mp hm3
    have hd2 : 2 ^ h ∣ z₂ - z₁ := (Nat.modEq_iff_dvd' hle).mp hm2
    have hdmul : 3 ^ k * 2 ^ h ∣ z₂ - z₁ := hcop.mul_dvd_of_dvd_of_dvd hd3 hd2
    have hzero : z₂ - z₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdmul (by omega)
    omega
  · have hd3 : 3 ^ k ∣ z₁ - z₂ := (Nat.modEq_iff_dvd' hle).mp hm3.symm
    have hd2 : 2 ^ h ∣ z₁ - z₂ := (Nat.modEq_iff_dvd' hle).mp hm2.symm
    have hdmul : 3 ^ k * 2 ^ h ∣ z₁ - z₂ := hcop.mul_dvd_of_dvd_of_dvd hd3 hd2
    have hzero : z₁ - z₂ = 0 := Nat.eq_zero_of_dvd_of_lt hdmul (by omega)
    omega

/-- **Theorem B.1(3) — Surjective Image of a Forced-Parity Slice Modulo `3 ^ k`.**
For every `u < 2 ^ h`, projecting `forcedParitySlice k h u` by `z ↦ z % 3 ^ k` yields the entire
base range `Finset.range (3 ^ k)`. -/
theorem forcedParitySlice_image_mod_three_pow {k h u : ℕ} (hu : u < 2 ^ h) :
    (forcedParitySlice k h u).image (fun z => z % 3 ^ k) = Finset.range (3 ^ k) := by
  have hsub : (forcedParitySlice k h u).image (fun z => z % 3 ^ k) ⊆ Finset.range (3 ^ k) := by
    intro z₀ hz₀
    obtain ⟨z, _, rfl⟩ := mem_image.mp hz₀
    exact mem_range.mpr (Nat.mod_lt z (by positivity))
  have hcard : ((forcedParitySlice k h u).image (fun z => z % 3 ^ k)).card =
      (Finset.range (3 ^ k)).card := by
    rw [card_image_of_injOn (forcedParitySlice_injOn_mod_three_pow k h u),
      forcedParitySlice_card hu, card_range]
  exact eq_of_subset_of_card_le hsub (by omega)

/-- **Theorem B.1(3) — Exact Forced-Parity Slice Bijection.**
For every `u < 2 ^ h`, `z ↦ z % 3 ^ k` is a bijection from `forcedParitySlice k h u` onto
`Finset.range (3 ^ k)`. -/
theorem forcedParitySlice_bijOn_mod_three_pow {k h u : ℕ} (hu : u < 2 ^ h) :
    Set.BijOn (fun z => z % 3 ^ k)
      (forcedParitySlice k h u : Set ℕ) (Finset.range (3 ^ k) : Set ℕ) := by
  refine ⟨?_, forcedParitySlice_injOn_mod_three_pow k h u, ?_⟩
  · intro z _
    rw [mem_coe, mem_range]
    exact Nat.mod_lt z (by positivity)
  · intro z₀ hz₀
    rw [mem_coe, ← forcedParitySlice_image_mod_three_pow hu, mem_image] at hz₀
    obtain ⟨z, hz, rfl⟩ := hz₀
    exact ⟨z, hz, rfl⟩

/-- Boolean `h`-step parity word `ω ∈ {false, true}^h` along `T₁`. -/
def parityBoolVector (z h : ℕ) : Fin h → Bool :=
  fun i => decide (T₁^[(i : ℕ)] z % 2 = 1)

/-- Forced-parity-word `z`-box slice for `ω : Fin h → Bool`. -/
def forcedParityWordSlice (k h : ℕ) (ω : Fin h → Bool) : Finset ℕ :=
  (Finset.range (3 ^ k * 2 ^ h)).filter (fun z => parityBoolVector z h = ω)

lemma parityBoolVector_injOn_range (h : ℕ) :
    Set.InjOn (fun u => parityBoolVector u h) (Finset.range (2 ^ h) : Set ℕ) := by
  intro u₁ hu₁ u₂ hu₂ heq
  rw [mem_coe, mem_range] at hu₁ hu₂
  refine Affine.eq_of_parity_eq hu₁ hu₂ fun i hi => ?_
  have hfi := congrFun heq ⟨i, hi⟩
  dsimp [parityBoolVector] at hfi
  rcases Nat.mod_two_eq_zero_or_one (T₁^[i] u₁) with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one (T₁^[i] u₂) with h2 | h2 <;>
    simp [h1, h2] at hfi ⊢

lemma image_parityBoolVector_range (h : ℕ) :
    (Finset.range (2 ^ h)).image (fun u => parityBoolVector u h) = Finset.univ := by
  refine eq_of_subset_of_card_le (subset_univ _) ?_
  rw [card_univ, card_image_of_injOn (parityBoolVector_injOn_range h), card_range]
  simp

lemma parityBoolVector_eq_iff_mod_eq {z h u : ℕ} (hu : u < 2 ^ h) :
    parityBoolVector z h = parityBoolVector u h ↔ z % 2 ^ h = u := by
  have hmod_z : parityBoolVector (z % 2 ^ h) h = parityBoolVector z h := by
    funext i
    dsimp [parityBoolVector]
    have hpv := Collatz.parityVector_eq_of_modEq (k := h) (Nat.mod_modEq z (2 ^ h))
    have hfi := congrFun hpv i
    dsimp [Collatz.parityVector] at hfi
    rw [hfi]
  rw [← hmod_z]
  constructor
  · intro heq
    exact parityBoolVector_injOn_range h
      (mem_coe.mpr (mem_range.mpr (Nat.mod_lt z (by positivity))))
      (mem_coe.mpr (mem_range.mpr hu)) heq
  · intro heq
    rw [heq]

/-- Every parity word `ω : Fin h → Bool` is realized by a unique residue `u < 2 ^ h`, identifying
`forcedParityWordSlice k h ω` with `forcedParitySlice k h u`. -/
theorem existsUnique_residue_of_parityBoolVector (h : ℕ) (ω : Fin h → Bool) :
    ∃! u : ℕ, u < 2 ^ h ∧ parityBoolVector u h = ω := by
  have hmem : ω ∈ (Finset.range (2 ^ h)).image (fun u => parityBoolVector u h) := by
    rw [image_parityBoolVector_range]
    exact mem_univ ω
  obtain ⟨u, hu_range, rfl⟩ := mem_image.mp hmem
  have hu_lt : u < 2 ^ h := mem_range.mp hu_range
  refine ⟨u, ⟨hu_lt, rfl⟩, ?_⟩
  rintro u' ⟨hu'_lt, hu'_eq⟩
  exact parityBoolVector_injOn_range h
    (mem_coe.mpr (mem_range.mpr hu'_lt)) (mem_coe.mpr hu_range) hu'_eq

lemma forcedParityWordSlice_eq_forcedParitySlice {k h u : ℕ} (hu : u < 2 ^ h) :
    forcedParityWordSlice k h (parityBoolVector u h) = forcedParitySlice k h u := by
  unfold forcedParityWordSlice forcedParitySlice
  refine filter_congr fun z _ => ?_
  exact parityBoolVector_eq_iff_mod_eq hu

/-- Every parity-word `z`-box slice `forcedParityWordSlice k h ω` (`ω : Fin h → Bool`) has exact
cardinality `3 ^ k` and projects bijectively onto `Finset.range (3 ^ k)` under `z ↦ z % 3 ^ k`. -/
theorem forcedParityWordSlice_bijOn_mod_three_pow (k h : ℕ) (ω : Fin h → Bool) :
    (forcedParityWordSlice k h ω).card = 3 ^ k ∧
    Set.BijOn (fun z => z % 3 ^ k)
      (forcedParityWordSlice k h ω : Set ℕ) (Finset.range (3 ^ k) : Set ℕ) := by
  obtain ⟨u, ⟨hu_lt, rfl⟩, _⟩ := existsUnique_residue_of_parityBoolVector h ω
  rw [forcedParityWordSlice_eq_forcedParitySlice hu_lt]
  exact ⟨forcedParitySlice_card hu_lt, forcedParitySlice_bijOn_mod_three_pow hu_lt⟩

/-! ## Part 2: Theorem B.2 — Exact `3n + 1` ↔ `3n - 1` Complement Duality -/

/-- The mirror shortcut (`3n - 1`) map: `x / 2` for even `x`, `(3 * x - 1) / 2` for odd `x`. -/
def TMinus (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x - 1) / 2

/-- Number of odd inputs among the first `n` `TMinus`-steps from `x`. -/
def oddCountMinus (x n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun i => TMinus^[i] x % 2 = 1)).card

lemma TMinus_even {x : ℕ} (hx : x % 2 = 0) : TMinus x = x / 2 := by
  simp [TMinus, hx]

lemma TMinus_odd {x : ℕ} (hx : x % 2 = 1) : TMinus x = (3 * x - 1) / 2 := by
  simp [TMinus, hx]

@[simp]
lemma oddCountMinus_zero (x : ℕ) : oddCountMinus x 0 = 0 := by
  simp [oddCountMinus]

lemma oddCountMinus_succ (x i : ℕ) :
    oddCountMinus x (i + 1) = oddCountMinus x i + TMinus^[i] x % 2 := by
  unfold oddCountMinus
  rw [range_add_one, filter_insert]
  rcases Nat.mod_two_eq_zero_or_one (TMinus^[i] x) with h0 | h1
  · rw [if_neg (by omega), h0, Nat.add_zero]
  · rw [if_pos h1, card_insert_of_notMem (by simp), h1, Nat.add_comm]

lemma oddCountMinus_add (x a b : ℕ) :
    oddCountMinus x (a + b) = oddCountMinus x a + oddCountMinus (TMinus^[a] x) b := by
  induction b with
  | zero => simp
  | succ b ih =>
      rw [← Nat.add_assoc, oddCountMinus_succ, oddCountMinus_succ, ih,
        Nat.add_comm a b, Function.iterate_add_apply]
      omega

lemma TMinus_pos {x : ℕ} (hx : 1 ≤ x) : 1 ≤ TMinus x := by
  unfold TMinus
  split_ifs <;> omega

lemma TMinus_iterate_pos {x : ℕ} (i : ℕ) (hx : 1 ≤ x) : 1 ≤ TMinus^[i] x := by
  induction i with
  | zero => exact hx
  | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact TMinus_pos ih

/-- Joint inductive invariant for `3n + 1` ↔ `3n - 1` complement duality across `i ≤ R`. -/
lemma complement_duality_aux {R n : ℕ} (hn1 : 1 ≤ n) (hnR : n < 2 ^ R) :
    ∀ i ≤ R,
      T₁^[i] (2 ^ R - n) + TMinus^[i] n =
        2 ^ (R - i) * 3 ^ Cycles.oddCount (2 ^ R - n) i ∧
      Cycles.oddCount (2 ^ R - n) i = oddCountMinus n i := by
  intro i hi
  induction i with
  | zero =>
      simp only [Function.iterate_zero, id_eq, Nat.sub_zero, Affine.oddCount_zero, pow_zero,
        mul_one, oddCountMinus_zero, and_true]
      omega
  | succ i ih =>
      obtain ⟨hsum, hcnt⟩ := ih (by omega)
      set u : ℕ := T₁^[i] (2 ^ R - n)
      set v : ℕ := TMinus^[i] n
      set ki : ℕ := Cycles.oddCount (2 ^ R - n) i
      have hv_pos : 1 ≤ v := TMinus_iterate_pos i hn1
      have hpow_even : 2 ^ (R - i) * 3 ^ ki = 2 * (2 ^ (R - (i + 1)) * 3 ^ ki) := by
        have hsub : R - i = (R - (i + 1)) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      have hpar : u % 2 = v % 2 := by
        have huv : u + v = 2 * (2 ^ (R - (i + 1)) * 3 ^ ki) := hsum.trans hpow_even
        omega
      have hcnt_next : Cycles.oddCount (2 ^ R - n) (i + 1) = oddCountMinus n (i + 1) := by
        rw [Cycles.oddCount_succ, oddCountMinus_succ]
        change ki + u % 2 = oddCountMinus n i + v % 2
        rw [hcnt, hpar]
      refine ⟨?_, hcnt_next⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Cycles.oddCount_succ]
      change T₁ u + TMinus v = 2 ^ (R - (i + 1)) * 3 ^ (ki + u % 2)
      rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1
      · have hv0 : v % 2 = 0 := by omega
        rw [Cycles.T₁_even hu0, TMinus_even hv0, hu0]
        simp only [Nat.add_zero]
        have huv : u + v = 2 * (2 ^ (R - (i + 1)) * 3 ^ ki) := hsum.trans hpow_even
        generalize 2 ^ (R - (i + 1)) * 3 ^ ki = P at huv ⊢
        omega
      · have hv1 : v % 2 = 1 := by omega
        rw [Cycles.T₁_odd hu1, TMinus_odd hv1, hu1, pow_succ]
        have huv : u + v = 2 * (2 ^ (R - (i + 1)) * 3 ^ ki) := hsum.trans hpow_even
        have h2u : 2 * ((3 * u + 1) / 2) = 3 * u + 1 := by omega
        have h2v : 2 * ((3 * v - 1) / 2) = 3 * v - 1 := by omega
        have hmul2 : 2 * ((3 * u + 1) / 2 + (3 * v - 1) / 2) =
            2 * (2 ^ (R - (i + 1)) * (3 ^ ki * 3)) := by
          calc 2 * ((3 * u + 1) / 2 + (3 * v - 1) / 2)
              = 2 * ((3 * u + 1) / 2) + 2 * ((3 * v - 1) / 2) := by ring
            _ = (3 * u + 1) + (3 * v - 1) := by rw [h2u, h2v]
            _ = 3 * (u + v) := by omega
            _ = 3 * (2 * (2 ^ (R - (i + 1)) * 3 ^ ki)) := by rw [huv]
            _ = 2 * (2 ^ (R - (i + 1)) * (3 ^ ki * 3)) := by ring
        exact Nat.eq_of_mul_eq_mul_left (by norm_num) hmul2

/-- **Theorem B.2(a) — Exact Complement Sum Identity (`i ≤ R`).** -/
theorem complement_duality_sum {R n i : ℕ} (hn1 : 1 ≤ n) (hnR : n < 2 ^ R) (hi : i ≤ R) :
    T₁^[i] (2 ^ R - n) + TMinus^[i] n =
      2 ^ (R - i) * 3 ^ Cycles.oddCount (2 ^ R - n) i :=
  (complement_duality_aux hn1 hnR i hi).1

/-- **Theorem B.2(b) — Exact Complement Odd-Count Identity (`i ≤ R`).** -/
theorem complement_duality_oddCount {R n i : ℕ} (hn1 : 1 ≤ n) (hnR : n < 2 ^ R) (hi : i ≤ R) :
    Cycles.oddCount (2 ^ R - n) i = oddCountMinus n i :=
  (complement_duality_aux hn1 hnR i hi).2

/-- **Theorem B.2(c) — Exact Complement Parity Identity (`i < R`).** -/
theorem complement_duality_parity {R n i : ℕ} (hn1 : 1 ≤ n) (hnR : n < 2 ^ R) (hi : i < R) :
    T₁^[i] (2 ^ R - n) % 2 = TMinus^[i] n % 2 := by
  have hsum := complement_duality_sum hn1 hnR hi.le
  have hsub : R - i = (R - (i + 1)) + 1 := by omega
  have hsum_ev : (T₁^[i] (2 ^ R - n) + TMinus^[i] n) % 2 = 0 := by
    rw [hsum, hsub, pow_succ]
    have h2 : 2 ^ (R - (i + 1)) * 2 * 3 ^ Cycles.oddCount (2 ^ R - n) i =
        2 * (2 ^ (R - (i + 1)) * 3 ^ Cycles.oddCount (2 ^ R - n) i) := by ring
    rw [h2, Nat.mul_mod_right]
  omega

/-- **Theorem B.2(d) — Exact Top-Endpoint Multiplicity Duality (`k ≥ 1`).**
For `1 ≤ k`, `prefixMult R k (3 ^ k - 1)` equals the number of `1 ≤ n < 2 ^ R` reaching `1` in
`R` `TMinus`-steps with exactly `k` odd steps. -/
theorem prefixMult_top_eq_card_TMinus_one {R k : ℕ} (hk : 1 ≤ k) :
    prefixMult R k (3 ^ k - 1) =
      ((Finset.Ico 1 (2 ^ R)).filter (fun n => oddCountMinus n R = k ∧ TMinus^[R] n = 1)).card := by
  unfold prefixMult
  symm
  refine card_bij (fun n _ => 2 ^ R - n) ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn_Ico, hn_k, hn_T⟩ := mem_filter.mp hn
    obtain ⟨hn1, hnR⟩ := mem_Ico.mp hn_Ico
    have hsum := complement_duality_sum hn1 hnR (le_refl R)
    have hcnt := complement_duality_oddCount hn1 hnR (le_refl R)
    rw [Nat.sub_self, pow_zero, one_mul, hcnt, hn_k, hn_T] at hsum
    have h3k_pos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), hcnt.trans hn_k, by omega⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    have h1 := (mem_Ico.mp (mem_filter.mp hn₁).1).2
    have h2 := (mem_Ico.mp (mem_filter.mp hn₂).1).2
    omega
  · intro r hr
    obtain ⟨hr_range, hr_k, hr_T⟩ := mem_filter.mp hr
    have hr_lt : r < 2 ^ R := mem_range.mp hr_range
    have hr_pos : 1 ≤ r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      subst hr0
      rw [oddCount_zero_start] at hr_k
      omega
    set n : ℕ := 2 ^ R - r
    have hn1 : 1 ≤ n := by omega
    have hnR : n < 2 ^ R := by omega
    have hr_sub : 2 ^ R - n = r := by omega
    have hsum := complement_duality_sum hn1 hnR (le_refl R)
    have hcnt := complement_duality_oddCount hn1 hnR (le_refl R)
    rw [hr_sub, Nat.sub_self, pow_zero, one_mul, hr_k, hr_T] at hsum
    rw [hr_sub] at hcnt
    have h3k_pos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
    refine ⟨n, mem_filter.mpr ⟨mem_Ico.mpr ⟨hn1, hnR⟩, hcnt.symm.trans hr_k, by omega⟩, hr_sub⟩

/-! ## Part 3: Theorem B.3 — Unconditional Mod-27 Minimax Proof of Exponential Blowup -/

/-- Elementary backward step on the `TMinus` tree (`E`: `y ↦ 2y`; `O`: `y ↦ (2y + 1) / 3` when
`y % 3 = 1`). -/
inductive BackStep
  | E
  | O
  deriving DecidableEq, Repr

/-- Single backward `TMinus` step from `y`. -/
def applyStep (y : ℕ) : BackStep → Option ℕ
  | BackStep.E => some (2 * y)
  | BackStep.O => if y % 3 = 1 then some ((2 * y + 1) / 3) else none

/-- Left-to-right application of a list of backward steps starting from `y`. -/
def applyLetters : ℕ → List BackStep → Option ℕ
  | y, [] => some y
  | y, s :: ss =>
      match applyStep y s with
      | none => none
      | some y' => applyLetters y' ss

/-- Right-to-left application of backward steps (`evalLetters y ls = applyLetters y ls.reverse`),
convenient for peeling the outermost step at the generated integer `n`. -/
def evalLetters (y₀ : ℕ) : List BackStep → Option ℕ
  | [] => some y₀
  | s :: ss =>
      match evalLetters y₀ ss with
      | none => none
      | some y => applyStep y s

def countE : List BackStep → ℕ
  | [] => 0
  | BackStep.E :: ss => 1 + countE ss
  | BackStep.O :: ss => countE ss

def countO : List BackStep → ℕ
  | [] => 0
  | BackStep.E :: ss => countO ss
  | BackStep.O :: ss => 1 + countO ss

lemma applyLetters_append (y : ℕ) (xs ys : List BackStep) :
    applyLetters y (xs ++ ys) =
      match applyLetters y xs with
      | none => none
      | some y' => applyLetters y' ys := by
  induction xs generalizing y with
  | nil => rfl
  | cons s xs ih =>
      simp only [List.cons_append, applyLetters]
      cases applyStep y s with
      | none => rfl
      | some y' => exact ih y'

lemma evalLetters_append (y₀ : ℕ) (xs ys : List BackStep) :
    evalLetters y₀ (xs ++ ys) =
      match evalLetters y₀ ys with
      | none => none
      | some y => evalLetters y xs := by
  induction xs with
  | nil =>
      simp only [List.nil_append, evalLetters]
      cases evalLetters y₀ ys <;> rfl
  | cons s xs ih =>
      simp only [List.cons_append, evalLetters, ih]
      cases evalLetters y₀ ys <;> rfl

lemma applyLetters_eq_evalLetters_reverse (y : ℕ) (ls : List BackStep) :
    applyLetters y ls = evalLetters y ls.reverse := by
  induction ls generalizing y with
  | nil => rfl
  | cons s ls ih =>
      simp only [List.reverse_cons, evalLetters_append, evalLetters, applyLetters]
      cases applyStep y s with
      | none => rfl
      | some y' => exact ih y'

/-- Arithmetic properties of a single valid backward step `applyStep y s = some n` when `3 ≤ y`. -/
lemma applyStep_spec {y n : ℕ} {s : BackStep} (hy : 3 ≤ y) (h : applyStep y s = some n) :
    3 ≤ n ∧ TMinus n = y ∧
      (match s with
       | BackStep.E => n % 2 = 0 ∧ 6 ≤ n ∧ n = 2 * y
       | BackStep.O => n % 2 = 1 ∧ n < y) := by
  cases s with
  | E =>
      simp only [applyStep, Option.some.injEq] at h
      subst h
      have hev : (2 * y) % 2 = 0 := Nat.mul_mod_right 2 y
      refine ⟨by omega, ?_, hev, by omega, rfl⟩
      rw [TMinus_even hev, Nat.mul_div_right _ (by norm_num)]
  | O =>
      simp only [applyStep] at h
      split_ifs at h with hmod
      simp only [Option.some.injEq] at h
      subst h
      have hy4 : 4 ≤ y := by omega
      set q : ℕ := y / 3
      have hy_eq : y = 3 * q + 1 := by
        dsimp [q]
        have hdiv := (Nat.div_add_mod y 3).symm
        omega
      have hback_eq : (2 * y + 1) / 3 = 2 * q + 1 := by
        have hnum : 2 * y + 1 = 3 * (2 * q + 1) := by omega
        rw [hnum, Nat.mul_div_right _ (by norm_num)]
      have hodd : ((2 * y + 1) / 3) % 2 = 1 := by
        rw [hback_eq]
        omega
      refine ⟨by omega, ?_, hodd, by omega⟩
      rw [TMinus_odd hodd, hback_eq]
      omega

/-- Invariant of `evalLetters 4 ls = some n`: `3 ≤ n`, `n ≤ 4 * 2 ^ countE ls`, and `ls.length`
forward `TMinus` steps map `n` to `4` with `countO ls` odd steps. -/
lemma evalLetters_four_spec :
    ∀ (ls : List BackStep) {n : ℕ}, evalLetters 4 ls = some n →
      3 ≤ n ∧ n ≤ 4 * 2 ^ countE ls ∧
      TMinus^[ls.length] n = 4 ∧ oddCountMinus n ls.length = countO ls
  | [], n, h => by
      simp only [evalLetters, Option.some.injEq] at h
      subst h
      simp [countE, countO]
  | s :: ls, n, h => by
      simp only [evalLetters] at h
      cases hprev : evalLetters 4 ls with
      | none =>
          rw [hprev] at h
          cases h
      | some y =>
          rw [hprev] at h
          obtain ⟨hy3, hy_hi, hy_T, hy_cnt⟩ := evalLetters_four_spec ls hprev
          obtain ⟨hn3, hn_T, hs_info⟩ := applyStep_spec hy3 h
          have hiter : TMinus^[(s :: ls).length] n = 4 := by
            simp only [List.length_cons]
            rw [Function.iterate_succ_apply, hn_T, hy_T]
          have hcnt_step : oddCountMinus n (ls.length + 1) = n % 2 + oddCountMinus (TMinus n) ls.length := by
            have hadd := oddCountMinus_add n 1 ls.length
            rw [Nat.add_comm 1 ls.length] at hadd
            have hone : oddCountMinus n 1 = n % 2 := by
              rw [show (1 : ℕ) = 0 + 1 from rfl, oddCountMinus_succ, oddCountMinus_zero, zero_add]
              rfl
            rw [hone, Function.iterate_one] at hadd
            omega
          cases s with
          | E =>
              obtain ⟨hev, _, rfl⟩ := hs_info
              refine ⟨hn3, ?_, hiter, ?_⟩
              · simp only [countE]
                rw [Nat.add_comm 1 (countE ls), pow_add, pow_one]
                omega
              · simp only [List.length_cons, countO]
                rw [hcnt_step, hev, zero_add, hn_T, hy_cnt]
          | O =>
              obtain ⟨hodd, hlt⟩ := hs_info
              refine ⟨hn3, ?_, hiter, ?_⟩
              · simp only [countE]
                omega
              · simp only [List.length_cons, countO]
                rw [hcnt_step, hodd, hn_T, hy_cnt]

/-- **Global Injectivity of `evalLetters 4` on `List BackStep`.**
Because `[]` yields `4`, `E :: _` yields an even integer `≥ 6`, and `O :: _` yields an odd integer
`≥ 3`, and `TMinus` inverts both `E` and `O`, distinct letter lists never collide. -/
lemma evalLetters_four_injective :
    ∀ {ls₁ ls₂ : List BackStep} {n : ℕ},
      evalLetters 4 ls₁ = some n → evalLetters 4 ls₂ = some n → ls₁ = ls₂
  | [], [], _, _, _ => rfl
  | [], s₂ :: ls₂, n, h₁, h₂ => by
      exfalso
      simp only [evalLetters, Option.some.injEq] at h₁
      subst h₁
      simp only [evalLetters] at h₂
      cases hprev : evalLetters 4 ls₂ with
      | none => rw [hprev] at h₂; cases h₂
      | some y =>
          rw [hprev] at h₂
          have hy3 := (evalLetters_four_spec ls₂ hprev).1
          have hspec := (applyStep_spec hy3 h₂).2.2
          cases s₂ with
          | E => omega
          | O => omega
  | s₁ :: ls₁, [], n, h₁, h₂ => by
      exfalso
      simp only [evalLetters, Option.some.injEq] at h₂
      subst h₂
      simp only [evalLetters] at h₁
      cases hprev : evalLetters 4 ls₁ with
      | none => rw [hprev] at h₁; cases h₁
      | some y =>
          rw [hprev] at h₁
          have hy3 := (evalLetters_four_spec ls₁ hprev).1
          have hspec := (applyStep_spec hy3 h₁).2.2
          cases s₁ with
          | E => omega
          | O => omega
  | s₁ :: ls₁, s₂ :: ls₂, n, h₁, h₂ => by
      simp only [evalLetters] at h₁ h₂
      cases hp₁ : evalLetters 4 ls₁ with
      | none => rw [hp₁] at h₁; cases h₁
      | some y₁ =>
          rw [hp₁] at h₁
          cases hp₂ : evalLetters 4 ls₂ with
          | none => rw [hp₂] at h₂; cases h₂
          | some y₂ =>
              rw [hp₂] at h₂
              have hy₁3 := (evalLetters_four_spec ls₁ hp₁).1
              have hy₂3 := (evalLetters_four_spec ls₂ hp₂).1
              obtain ⟨_, hT₁, hs₁⟩ := applyStep_spec hy₁3 h₁
              obtain ⟨_, hT₂, hs₂⟩ := applyStep_spec hy₂3 h₂
              have hy_eq : y₁ = y₂ := hT₁.symm.trans hT₂
              subst hy_eq
              cases s₁ <;> cases s₂
              · congr 1
                exact evalLetters_four_injective hp₁ hp₂
              · exfalso; omega
              · exfalso; omega
              · congr 1
                exact evalLetters_four_injective hp₁ hp₂

/-- **Global Injectivity of `applyLetters 4` on `List BackStep`.** -/
theorem applyLetters_four_injective {ls₁ ls₂ : List BackStep} {n : ℕ}
    (h₁ : applyLetters 4 ls₁ = some n) (h₂ : applyLetters 4 ls₂ = some n) :
    ls₁ = ls₂ := by
  rw [applyLetters_eq_evalLetters_reverse] at h₁ h₂
  exact List.reverse_injective (evalLetters_four_injective h₁ h₂)

/-- The 6-word prefix-`E` macro-alphabet `S = {EE, EEO, EEOO, EOE, EOEO, EOOE}`
(`Δe = 2`, `Δk₀ ∈ {0, 1, 2}`). -/
inductive MacroWord
  | EE
  | EEO
  | EEOO
  | EOE
  | EOEO
  | EOOE
  deriving DecidableEq, Repr

/-- Underlying letter sequence of each macro-word. -/
def MacroWord.toLetters : MacroWord → List BackStep
  | MacroWord.EE => [BackStep.E, BackStep.E]
  | MacroWord.EEO => [BackStep.E, BackStep.E, BackStep.O]
  | MacroWord.EEOO => [BackStep.E, BackStep.E, BackStep.O, BackStep.O]
  | MacroWord.EOE => [BackStep.E, BackStep.O, BackStep.E]
  | MacroWord.EOEO => [BackStep.E, BackStep.O, BackStep.E, BackStep.O]
  | MacroWord.EOOE => [BackStep.E, BackStep.O, BackStep.O, BackStep.E]

/-- Concatenation of a list of macro-words into a `BackStep` sequence. -/
def concatMacros : List MacroWord → List BackStep
  | [] => []
  | w :: ws => w.toLetters ++ concatMacros ws

/-- Explicit one-macro prefix decoder proving unique decodability of `MacroWord`. -/
def popMacro : List BackStep → Option (MacroWord × List BackStep)
  | BackStep.E :: BackStep.E :: BackStep.O :: BackStep.O :: rest => some (MacroWord.EEOO, rest)
  | BackStep.E :: BackStep.E :: BackStep.O :: rest => some (MacroWord.EEO, rest)
  | BackStep.E :: BackStep.E :: rest => some (MacroWord.EE, rest)
  | BackStep.E :: BackStep.O :: BackStep.E :: BackStep.O :: rest => some (MacroWord.EOEO, rest)
  | BackStep.E :: BackStep.O :: BackStep.E :: rest => some (MacroWord.EOE, rest)
  | BackStep.E :: BackStep.O :: BackStep.O :: BackStep.E :: rest => some (MacroWord.EOOE, rest)
  | _ => none

lemma popMacro_concatMacros (w : MacroWord) (ws : List MacroWord) :
    popMacro (w.toLetters ++ concatMacros ws) = some (w, concatMacros ws) := by
  cases w <;> cases ws with
  | nil => rfl
  | cons w₂ tl => cases w₂ <;> rfl

/-- **Unique Decodability of the 6-Word Macro-Alphabet `S`.** -/
theorem concatMacros_injective : Function.Injective concatMacros := by
  intro ws₁
  induction ws₁ with
  | nil =>
      intro ws₂ h
      cases ws₂ with
      | nil => rfl
      | cons w₂ tl₂ =>
          cases w₂ <;> simp [concatMacros, MacroWord.toLetters] at h
  | cons w₁ tl₁ ih =>
      intro ws₂ h
      cases ws₂ with
      | nil =>
          cases w₁ <;> simp [concatMacros, MacroWord.toLetters] at h
      | cons w₂ tl₂ =>
          have hpop : popMacro (concatMacros (w₁ :: tl₁)) = popMacro (concatMacros (w₂ :: tl₂)) :=
            congrArg popMacro h
          simp only [concatMacros, popMacro_concatMacros, Option.some.injEq, Prod.mk.injEq] at hpop
          rcases hpop with ⟨rfl, hrest⟩
          rw [ih hrest]

lemma countE_concatMacros (ws : List MacroWord) :
    countE (concatMacros ws) = 2 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      have hw : countE w.toLetters = 2 := by
        cases w <;> rfl
      have hadd : ∀ xs ys : List BackStep, countE (xs ++ ys) = countE xs + countE ys := by
        intro xs ys
        induction xs with
        | nil => simp [countE]
        | cons s xs ihx => cases s <;> simp [countE, ihx, Nat.add_assoc]
      simp only [concatMacros, hadd, hw, ih, List.length_cons]
      ring

lemma countO_concatMacros_le (ws : List MacroWord) :
    countO (concatMacros ws) ≤ 2 * ws.length := by
  induction ws with
  | nil => simp [concatMacros, countO]
  | cons w ws ih =>
      have hw : countO w.toLetters ≤ 2 := by
        cases w <;> decide
      have hadd : ∀ xs ys : List BackStep, countO (xs ++ ys) = countO xs + countO ys := by
        intro xs ys
        induction xs with
        | nil => simp [countO]
        | cons s xs ihx => cases s <;> simp [countO, ihx, Nat.add_assoc]
      simp only [concatMacros, hadd, List.length_cons]
      omega

lemma length_eq_countE_add_countO (ls : List BackStep) :
    ls.length = countE ls + countO ls := by
  induction ls with
  | nil => rfl
  | cons s ls ih =>
      cases s <;> simp [countE, countO, ih] <;> omega

lemma countE_reverse (ls : List BackStep) : countE ls.reverse = countE ls := by
  have hadd : ∀ xs ys : List BackStep, countE (xs ++ ys) = countE xs + countE ys := by
    intro xs ys
    induction xs with
    | nil => simp [countE]
    | cons s xs ihx => cases s <;> simp [countE, ihx, Nat.add_assoc]
  induction ls with
  | nil => rfl
  | cons s ls ih =>
      cases s <;> simp [List.reverse_cons, hadd, countE, ih, Nat.add_comm]

lemma countO_reverse (ls : List BackStep) : countO ls.reverse = countO ls := by
  have hadd : ∀ xs ys : List BackStep, countO (xs ++ ys) = countO xs + countO ys := by
    intro xs ys
    induction xs with
    | nil => simp [countO]
    | cons s xs ihx => cases s <;> simp [countO, ihx, Nat.add_assoc]
  induction ls with
  | nil => rfl
  | cons s ls ih =>
      cases s <;> simp [List.reverse_cons, hadd, countO, ih, Nat.add_comm]

/-- `1` is an odd fixed point of `TMinus`: `TMinus^[d] 1 = 1` and `oddCountMinus 1 d = d`. -/
lemma TMinus_iterate_one_and_oddCount (d : ℕ) :
    TMinus^[d] 1 = 1 ∧ oddCountMinus 1 d = d := by
  induction d with
  | zero => simp
  | succ d ih =>
      obtain ⟨hT, hcnt⟩ := ih
      refine ⟨?_, ?_⟩
      · rw [Function.iterate_succ_apply', hT]
        rfl
      · rw [oddCountMinus_succ, hT, hcnt]

/-- All 6 macro-words in `S`. -/
def allMacros : Finset MacroWord :=
  {MacroWord.EE, MacroWord.EEO, MacroWord.EEOO, MacroWord.EOE, MacroWord.EOEO, MacroWord.EOOE}

/-- All length-`m` lists of macro-words. -/
def macroWordsOfLen : ℕ → Finset (List MacroWord)
  | 0 => {[]}
  | m + 1 => allMacros.biUnion (fun w => (macroWordsOfLen m).image (fun ws => w :: ws))

lemma length_of_mem_macroWordsOfLen :
    ∀ {m : ℕ} {ws : List MacroWord}, ws ∈ macroWordsOfLen m → ws.length = m
  | 0, ws, h => by
      rw [macroWordsOfLen, mem_singleton] at h
      subst h
      rfl
  | m + 1, ws, h => by
      rw [macroWordsOfLen, mem_biUnion] at h
      obtain ⟨w, _, hw_img⟩ := h
      obtain ⟨tl, htl, rfl⟩ := mem_image.mp hw_img
      simp [length_of_mem_macroWordsOfLen htl]

/-- The set of length-`m` macro-word sequences that are valid starting from `y`. -/
def validMacroWords (m y : ℕ) : Finset (List MacroWord) :=
  (macroWordsOfLen m).filter (fun ws => (applyLetters y (concatMacros ws)).isSome = true)

/-- **Padding & Injection from `validMacroWords m 4` into `prefixMult R k (3 ^ k - 1)`.**
For every `(R, k, m)` with `R - k = 2 * m + 2`, `k ≤ R`, and `2 * m + 1 ≤ k`, every
`ws ∈ validMacroWords m 4` generates a distinct `n ∈ [1, 2 ^ R)` reaching `1` in `R` `TMinus`-steps
with odd count `k`, hence `(validMacroWords m 4).card ≤ prefixMult R k (3 ^ k - 1)`. -/
theorem card_validMacroWords_le_prefixMult_top {R k m : ℕ}
    (hRk : R - k = 2 * m + 2) (hk_le : k ≤ R) (hk_ge : 2 * m + 1 ≤ k) :
    (validMacroWords m 4).card ≤ prefixMult R k (3 ^ k - 1) := by
  have hk1 : 1 ≤ k := by omega
  rw [prefixMult_top_eq_card_TMinus_one hk1]
  let evalOpt (ws : List MacroWord) : ℕ := (applyLetters 4 (concatMacros ws)).getD 0
  refine card_le_card_of_injOn evalOpt ?_ ?_
  · intro ws hws
    obtain ⟨hws_len_mem, hws_some⟩ := mem_filter.mp hws
    have hws_len : ws.length = m := length_of_mem_macroWordsOfLen hws_len_mem
    obtain ⟨n, hn_eq⟩ := Option.isSome_iff_exists.mp hws_some
    have heval_n : evalOpt ws = n := by
      dsimp [evalOpt]
      rw [hn_eq]
      rfl
    rw [heval_n]
    have hrev_eq : evalLetters 4 (concatMacros ws).reverse = some n := by
      rwa [← applyLetters_eq_evalLetters_reverse]
    obtain ⟨hn3, hn_hi, hn_T4, hn_cnt4⟩ := evalLetters_four_spec (concatMacros ws).reverse hrev_eq
    rw [countE_reverse] at hn_hi
    rw [List.length_reverse] at hn_T4
    rw [List.length_reverse, countO_reverse] at hn_cnt4
    have hcE : countE (concatMacros ws) = 2 * m := by
      rw [countE_concatMacros, hws_len]
    have hcO_le : countO (concatMacros ws) ≤ 2 * m := by
      have h := countO_concatMacros_le ws
      omega
    have hlen_ls : (concatMacros ws).length = 2 * m + countO (concatMacros ws) := by
      rw [length_eq_countE_add_countO, hcE]
    have hn_lt_2R : n < 2 ^ R := by
      rw [hcE] at hn_hi
      have h4_pow : 4 * 2 ^ (2 * m) = 2 ^ (2 * m + 2) := by
        rw [pow_add]
        norm_num
        ring
      have hpow_lt : 2 ^ (2 * m + 2) < 2 ^ R :=
        Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    set ls := concatMacros ws
    have hT_to_1 : TMinus^[ls.length + 2] n = 1 := by
      rw [Nat.add_comm, Function.iterate_add_apply, hn_T4]
      rfl
    have hcnt_to_1 : oddCountMinus n (ls.length + 2) = countO ls := by
      rw [oddCountMinus_add, hn_cnt4, hn_T4]
      have h4_cnt : oddCountMinus 4 2 = 0 := by decide
      rw [h4_cnt, Nat.add_zero]
    set d : ℕ := k - countO ls
    have hR_split : R = (ls.length + 2) + d := by
      dsimp [d]
      omega
    obtain ⟨h1_T, h1_cnt⟩ := TMinus_iterate_one_and_oddCount d
    have hTR : TMinus^[R] n = 1 := by
      rw [hR_split, Nat.add_comm, Function.iterate_add_apply, hT_to_1, h1_T]
    have hcntR : oddCountMinus n R = k := by
      rw [hR_split, oddCountMinus_add, hcnt_to_1, hT_to_1, h1_cnt]
      dsimp [d]
      omega
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, hn_lt_2R⟩, hcntR, hTR⟩
  · intro ws₁ hws₁ ws₂ hws₂ heq
    have hs₁ := (mem_filter.mp hws₁).2
    have hs₂ := (mem_filter.mp hws₂).2
    obtain ⟨n₁, hn₁⟩ := Option.isSome_iff_exists.mp hs₁
    obtain ⟨n₂, hn₂⟩ := Option.isSome_iff_exists.mp hs₂
    have he₁ : evalOpt ws₁ = n₁ := by dsimp [evalOpt]; rw [hn₁]; rfl
    have he₂ : evalOpt ws₂ = n₂ := by dsimp [evalOpt]; rw [hn₂]; rfl
    have hn12 : n₁ = n₂ := he₁.symm.trans (heq.trans he₂)
    subst hn12
    exact concatMacros_injective (applyLetters_four_injective hn₁ hn₂)

/-! ### Exact Mod-27 Minimax Operator & Kernel Eigenvector Certificate -/

/-- Projection `n ↦ n % 27` into `Fin 27`. -/
def fin27 (n : ℕ) : Fin 27 := ⟨n % 27, Nat.mod_lt n (by norm_num)⟩

/-- Minimum of three natural numbers. -/
def min3 (a b c : ℕ) : ℕ := min a (min b c)

/-- Mod-27 transition along `E` (`y ↦ 2 * y`). -/
def stepE27 (G : Fin 27 → ℕ) (c : Fin 27) : ℕ :=
  G (fin27 (2 * c.val))

/-- Mod-27 adversarial minimum over the three lifts of `O` (`y ↦ (2 * y + 1) / 3` when
`y % 3 = 1`). -/
def minLiftO (G : Fin 27 → ℕ) (c : Fin 27) : ℕ :=
  if c.val % 3 = 1 then
    let b := ((2 * c.val + 1) / 3) % 9
    min3 (G (fin27 b)) (G (fin27 (b + 9))) (G (fin27 (b + 18)))
  else
    0

/-- **The Mod-27 Two-Even-Step Minimax Operator `minimaxStep27`** over the 6-word prefix-`E`
macro-alphabet `S = {EE, EEO, EEOO, EOE, EOEO, EOOE}`. -/
def minimaxStep27 (V : Fin 27 → ℕ) : Fin 27 → ℕ :=
  let subO : Fin 27 → ℕ := fun c => V c + minLiftO V c
  let V1 : Fin 27 → ℕ := stepE27 subO
  let subOO : Fin 27 → ℕ := fun c => V c + minLiftO subO c
  let V2 : Fin 27 → ℕ := stepE27 subOO
  let subEO : Fin 27 → ℕ := fun c => V1 c + minLiftO (stepE27 V) c
  stepE27 (fun c => V2 c + minLiftO subEO c)

lemma min3_le_first (a b c : ℕ) : min3 a b c ≤ a := Nat.min_le_left _ _
lemma min3_le_second (a b c : ℕ) : min3 a b c ≤ b :=
  le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
lemma min3_le_third (a b c : ℕ) : min3 a b c ≤ c :=
  le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)

lemma min3_mono {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) :
    min3 a₁ b₁ c₁ ≤ min3 a₂ b₂ c₂ := by
  unfold min3
  omega

lemma mul_min_nat (k a b : ℕ) : k * min a b = min (k * a) (k * b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (Nat.mul_le_mul_left k h)]
  · rw [min_eq_right h, min_eq_right (Nat.mul_le_mul_left k h)]

lemma mul_min3 (k a b c : ℕ) :
    k * min3 a b c = min3 (k * a) (k * b) (k * c) := by
  unfold min3
  rw [mul_min_nat, mul_min_nat]

lemma stepE27_mono {G₁ G₂ : Fin 27 → ℕ} (h : ∀ c, G₁ c ≤ G₂ c) (c : Fin 27) :
    stepE27 G₁ c ≤ stepE27 G₂ c :=
  h _

lemma minLiftO_mono {G₁ G₂ : Fin 27 → ℕ} (h : ∀ c, G₁ c ≤ G₂ c) (c : Fin 27) :
    minLiftO G₁ c ≤ minLiftO G₂ c := by
  unfold minLiftO
  split_ifs
  · exact min3_mono (h _) (h _) (h _)
  · exact le_refl 0

/-- Componentwise monotonicity of `minimaxStep27`. -/
lemma minimaxStep27_mono {U V : Fin 27 → ℕ} (h : ∀ c, U c ≤ V c) (c : Fin 27) :
    minimaxStep27 U c ≤ minimaxStep27 V c := by
  unfold minimaxStep27
  have h_subO : ∀ d, U d + minLiftO U d ≤ V d + minLiftO V d :=
    fun d => Nat.add_le_add (h d) (minLiftO_mono h d)
  have h_V1 : ∀ d, stepE27 (fun x => U x + minLiftO U x) d ≤
      stepE27 (fun x => V x + minLiftO V x) d :=
    fun d => stepE27_mono h_subO d
  have h_subOO : ∀ d, U d + minLiftO (fun x => U x + minLiftO U x) d ≤
      V d + minLiftO (fun x => V x + minLiftO V x) d :=
    fun d => Nat.add_le_add (h d) (minLiftO_mono h_subO d)
  have h_V2 : ∀ d, stepE27 (fun x => U x + minLiftO (fun y => U y + minLiftO U y) x) d ≤
      stepE27 (fun x => V x + minLiftO (fun y => V y + minLiftO V y) x) d :=
    fun d => stepE27_mono h_subOO d
  have h_E : ∀ d, stepE27 U d ≤ stepE27 V d := fun d => stepE27_mono h d
  have h_subEO : ∀ d,
      stepE27 (fun x => U x + minLiftO U x) d + minLiftO (stepE27 U) d ≤
      stepE27 (fun x => V x + minLiftO V x) d + minLiftO (stepE27 V) d :=
    fun d => Nat.add_le_add (h_V1 d) (minLiftO_mono h_E d)
  exact stepE27_mono (fun d => Nat.add_le_add (h_V2 d) (minLiftO_mono h_subEO d)) c

lemma stepE27_mul (k : ℕ) (G : Fin 27 → ℕ) (c : Fin 27) :
    stepE27 (fun d => k * G d) c = k * stepE27 G c := rfl

lemma minLiftO_mul (k : ℕ) (G : Fin 27 → ℕ) (c : Fin 27) :
    minLiftO (fun d => k * G d) c = k * minLiftO G c := by
  unfold minLiftO
  split_ifs
  · exact (mul_min3 k _ _ _).symm
  · simp

/-- Exact degree-`1` homogeneity of `minimaxStep27` over `ℕ`. -/
lemma minimaxStep27_mul (k : ℕ) (V : Fin 27 → ℕ) (c : Fin 27) :
    minimaxStep27 (fun d => k * V d) c = k * minimaxStep27 V c := by
  unfold minimaxStep27
  have h_subO : (fun d => k * V d + minLiftO (fun x => k * V x) d) =
      (fun d => k * (V d + minLiftO V d)) := by
    funext d
    rw [minLiftO_mul, mul_add]
  have h_V1 : stepE27 (fun d => k * V d + minLiftO (fun x => k * V x) d) =
      (fun d => k * stepE27 (fun x => V x + minLiftO V x) d) := by
    funext d
    rw [h_subO, stepE27_mul]
  have h_subOO : (fun d => k * V d + minLiftO (fun x => k * V x + minLiftO (fun y => k * V y) x) d) =
      (fun d => k * (V d + minLiftO (fun x => V x + minLiftO V x) d)) := by
    funext d
    rw [h_subO, minLiftO_mul, mul_add]
  have h_V2 : stepE27 (fun d => k * V d + minLiftO (fun x => k * V x + minLiftO (fun y => k * V y) x) d) =
      (fun d => k * stepE27 (fun x => V x + minLiftO (fun y => V y + minLiftO V y) x) d) := by
    funext d
    rw [h_subOO, stepE27_mul]
  have h_E : stepE27 (fun d => k * V d) = (fun d => k * stepE27 V d) := by
    funext d
    exact stepE27_mul k V d
  have h_subEO : (fun d => stepE27 (fun x => k * V x + minLiftO (fun y => k * V y) x) d +
        minLiftO (stepE27 (fun x => k * V x)) d) =
      (fun d => k * (stepE27 (fun x => V x + minLiftO V x) d + minLiftO (stepE27 V) d)) := by
    funext d
    rw [h_V1, h_E, minLiftO_mul, mul_add]
  have h_top : (fun d =>
      stepE27 (fun x => k * V x + minLiftO (fun y => k * V y + minLiftO (fun z => k * V z) y) x) d +
        minLiftO (fun x => stepE27 (fun y => k * V y + minLiftO (fun z => k * V z) y) x +
          minLiftO (stepE27 (fun y => k * V y)) x) d) =
      (fun d => k * (stepE27 (fun x => V x + minLiftO (fun y => V y + minLiftO V y) x) d +
        minLiftO (fun x => stepE27 (fun y => V y + minLiftO V y) x +
          minLiftO (stepE27 V) x) d)) := by
    funext d
    rw [h_V2, h_subEO, minLiftO_mul, mul_add]
  rw [h_top, stepE27_mul]

/-- The three possible mod-27 lifts of `(2 * y + 1) / 3` when `y % 3 = 1`. -/
lemma backO_fin27_cases {y : ℕ} (hy : y % 3 = 1) :
    let b := ((2 * (fin27 y).val + 1) / 3) % 9
    fin27 ((2 * y + 1) / 3) = fin27 b ∨
    fin27 ((2 * y + 1) / 3) = fin27 (b + 9) ∨
    fin27 ((2 * y + 1) / 3) = fin27 (b + 18) := by
  set c : ℕ := y % 27
  set q : ℕ := y / 27
  have hy_eq : y = 27 * q + c := (Nat.div_add_mod y 27).symm
  have hc_mod3 : c % 3 = 1 := by omega
  have hc_div : 3 * ((2 * c + 1) / 3) = 2 * c + 1 :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (by omega))
  have hback : (2 * y + 1) / 3 = 18 * q + (2 * c + 1) / 3 := by
    have hnum : 2 * y + 1 = 3 * (18 * q + (2 * c + 1) / 3) := by omega
    rw [hnum, Nat.mul_div_right _ (by norm_num)]
  set u : ℕ := (2 * y + 1) / 3
  set b : ℕ := ((2 * c + 1) / 3) % 9
  have hu_mod9 : u % 9 = b := by
    dsimp [b]
    rw [hback]
    have h18 : 18 * q + (2 * c + 1) / 3 = (2 * c + 1) / 3 + 9 * (2 * q) := by ring
    rw [h18, Nat.add_mul_mod_self_left]
  have hu27_lt : u % 27 < 27 := Nat.mod_lt u (by norm_num)
  have hb_lt : b < 9 := Nat.mod_lt _ (by norm_num)
  have hu27_mod9 : (u % 27) % 9 = b := by omega
  have hcases : u % 27 = b ∨ u % 27 = b + 9 ∨ u % 27 = b + 18 := by omega
  rcases hcases with h0 | h1 | h2
  · left
    ext
    dsimp [fin27]
    change u % 27 = b % 27
    rw [h0, Nat.mod_eq_of_lt (by omega)]
  · right; left
    ext
    dsimp [fin27]
    change u % 27 = (b + 9) % 27
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  · right; right
    ext
    dsimp [fin27]
    change u % 27 = (b + 18) % 27
    rw [h2, Nat.mod_eq_of_lt (by omega)]

lemma stepE27_sound {G : Fin 27 → ℕ} {F : ℕ → ℕ}
    (hGF : ∀ z : ℕ, G (fin27 z) ≤ F z) (y : ℕ) :
    stepE27 G (fin27 y) ≤ F (2 * y) := by
  unfold stepE27
  have heq : fin27 (2 * (fin27 y).val) = fin27 (2 * y) := by
    ext
    dsimp [fin27]
    rw [Nat.mul_mod, Nat.mod_mod_of_dvd y (by norm_num : 27 ∣ 27), ← Nat.mul_mod]
  rw [heq]
  exact hGF (2 * y)

lemma minLiftO_sound {G : Fin 27 → ℕ} {F : ℕ → ℕ}
    (hGF : ∀ z : ℕ, G (fin27 z) ≤ F z) (y : ℕ) :
    minLiftO G (fin27 y) ≤ (if y % 3 = 1 then F ((2 * y + 1) / 3) else 0) := by
  unfold minLiftO
  have hmod3 : (fin27 y).val % 3 = y % 3 := by
    dsimp [fin27]
    omega
  rw [hmod3]
  split_ifs with hy
  · rcases backO_fin27_cases hy with h0 | h1 | h2
    · exact le_trans (min3_le_first _ _ _) (by rw [← h0]; exact hGF _)
    · exact le_trans (min3_le_second _ _ _) (by rw [← h1]; exact hGF _)
    · exact le_trans (min3_le_third _ _ _) (by rw [← h2]; exact hGF _)
  · exact le_refl 0

/-- Exact 1-macro-step continuation sum from `y` for a continuation weight `F : ℕ → ℕ`. -/
def macroStepCount (F : ℕ → ℕ) (y : ℕ) (w : MacroWord) : ℕ :=
  match applyLetters y w.toLetters with
  | none => 0
  | some y' => F y'

lemma card_validMacroWords_zero (y : ℕ) : (validMacroWords 0 y).card = 1 := by
  unfold validMacroWords macroWordsOfLen
  have h : (applyLetters y (concatMacros [])).isSome = true := rfl
  rw [filter_singleton, if_pos h, card_singleton]

lemma card_validMacroWords_succ (m y : ℕ) :
    (validMacroWords (m + 1) y).card =
      ∑ w ∈ allMacros, macroStepCount (fun y' => (validMacroWords m y').card) y w := by
  have hlhs : validMacroWords (m + 1) y =
      (allMacros.biUnion (fun w => (macroWordsOfLen m).image (fun ws => w :: ws))).filter
        (fun ws => (applyLetters y (concatMacros ws)).isSome = true) := rfl
  rw [hlhs]
  have hdisj : (allMacros : Set MacroWord).PairwiseDisjoint
      (fun w => ((macroWordsOfLen m).image (fun ws => w :: ws)).filter
        (fun ws => (applyLetters y (concatMacros ws)).isSome = true)) := by
    intro w₁ _ w₂ _ hne s hs₁ hs₂ ws hws
    have h₁ := mem_filter.mp (hs₁ hws)
    have h₂ := mem_filter.mp (hs₂ hws)
    obtain ⟨tl₁, _, heq₁⟩ := mem_image.mp h₁.1
    obtain ⟨tl₂, _, heq₂⟩ := mem_image.mp h₂.1
    have hcons : w₁ :: tl₁ = w₂ :: tl₂ := heq₁.trans heq₂.symm
    exact False.elim (hne (List.cons.inj hcons).1)
  have hfilt_biUnion :
      (allMacros.biUnion (fun w => (macroWordsOfLen m).image (fun ws => w :: ws))).filter
        (fun ws => (applyLetters y (concatMacros ws)).isSome = true) =
      allMacros.biUnion (fun w =>
        ((macroWordsOfLen m).image (fun ws => w :: ws)).filter
          (fun ws => (applyLetters y (concatMacros ws)).isSome = true)) := by
    ext ws
    simp only [mem_biUnion, mem_filter]
    exact ⟨fun ⟨⟨w, hw, hmem⟩, hp⟩ => ⟨w, hw, hmem, hp⟩,
      fun ⟨w, hw, hmem, hp⟩ => ⟨⟨w, hw, hmem⟩, hp⟩⟩
  rw [hfilt_biUnion, card_biUnion hdisj]
  refine sum_congr rfl fun w _ => ?_
  unfold macroStepCount
  cases hw : applyLetters y w.toLetters with
  | none =>
      rw [card_eq_zero, filter_eq_empty_iff]
      intro ws hws
      obtain ⟨tl, _, rfl⟩ := mem_image.mp hws
      simp [concatMacros, applyLetters_append, hw]
  | some y' =>
      have hinj : Set.InjOn (fun tl : List MacroWord => w :: tl) (macroWordsOfLen m : Set _) :=
        fun _ _ _ _ h => (List.cons.inj h).2
      have himg :
          ((macroWordsOfLen m).image (fun ws => w :: ws)).filter
            (fun ws => (applyLetters y (concatMacros ws)).isSome = true) =
          ((macroWordsOfLen m).filter
            (fun tl => (applyLetters y' (concatMacros tl)).isSome = true)).image
            (fun tl => w :: tl) := by
        ext ws
        simp only [mem_filter, mem_image]
        constructor
        · rintro ⟨⟨tl, htl, rfl⟩, hsome⟩
          simp only [concatMacros, applyLetters_append, hw] at hsome
          exact ⟨tl, ⟨htl, hsome⟩, rfl⟩
        · rintro ⟨tl, ⟨htl, hsome⟩, rfl⟩
          refine ⟨⟨tl, htl, rfl⟩, ?_⟩
          simpa [concatMacros, applyLetters_append, hw] using hsome
      rw [himg, card_image_of_injOn (hinj.mono (coe_subset.mpr (filter_subset _ _)))]
      rfl

/-- Soundness of one step of `minimaxStep27` against the exact 6-word sum over `allMacros`. -/
lemma minimaxStep27_sound {V : Fin 27 → ℕ} {F : ℕ → ℕ}
    (hVF : ∀ z : ℕ, V (fin27 z) ≤ F z) (y : ℕ) :
    minimaxStep27 V (fin27 y) ≤ ∑ w ∈ allMacros, macroStepCount F y w := by
  have hsum_all :
      ∑ w ∈ allMacros, macroStepCount F y w =
        macroStepCount F y MacroWord.EE +
        macroStepCount F y MacroWord.EEO +
        macroStepCount F y MacroWord.EEOO +
        macroStepCount F y MacroWord.EOE +
        macroStepCount F y MacroWord.EOEO +
        macroStepCount F y MacroWord.EOOE := by
    unfold allMacros
    simp [Nat.add_assoc]
  rw [hsum_all]
  let fO (G : ℕ → ℕ) (z : ℕ) : ℕ := if z % 3 = 1 then G ((2 * z + 1) / 3) else 0
  let fSubO (z : ℕ) : ℕ := F z + fO F z
  let fV1 (z : ℕ) : ℕ := fSubO (2 * z)
  let fSubOO (z : ℕ) : ℕ := F z + fO fSubO z
  let fV2 (z : ℕ) : ℕ := fSubOO (2 * z)
  let fSubEO (z : ℕ) : ℕ := fV1 z + fO (fun u => F (2 * u)) z
  have h_subO : ∀ z, V (fin27 z) + minLiftO V (fin27 z) ≤ fSubO z :=
    fun z => Nat.add_le_add (hVF z) (minLiftO_sound hVF z)
  have h_V1 : ∀ z, stepE27 (fun c => V c + minLiftO V c) (fin27 z) ≤ fV1 z :=
    fun z => stepE27_sound (F := fSubO) h_subO z
  have h_subOO : ∀ z,
      V (fin27 z) + minLiftO (fun c => V c + minLiftO V c) (fin27 z) ≤ fSubOO z :=
    fun z => Nat.add_le_add (hVF z) (minLiftO_sound h_subO z)
  have h_V2 : ∀ z,
      stepE27 (fun c => V c + minLiftO (fun d => V d + minLiftO V d) c) (fin27 z) ≤ fV2 z :=
    fun z => stepE27_sound (F := fSubOO) h_subOO z
  have h_E : ∀ z, stepE27 V (fin27 z) ≤ F (2 * z) :=
    fun z => stepE27_sound (F := F) hVF z
  have h_subEO : ∀ z,
      stepE27 (fun c => V c + minLiftO V c) (fin27 z) +
        minLiftO (stepE27 V) (fin27 z) ≤ fSubEO z :=
    fun z => Nat.add_le_add (h_V1 z) (minLiftO_sound (F := fun u => F (2 * u)) h_E z)
  have h_top : minimaxStep27 V (fin27 y) ≤ fV2 (2 * y) + fO fSubEO (2 * y) := by
    unfold minimaxStep27
    exact stepE27_sound (F := fun z => fV2 z + fO fSubEO z)
      (fun z => Nat.add_le_add (h_V2 z) (minLiftO_sound h_subEO z)) y
  have hexact :
      fV2 (2 * y) + fO fSubEO (2 * y) =
        macroStepCount F y MacroWord.EE +
        macroStepCount F y MacroWord.EEO +
        macroStepCount F y MacroWord.EEOO +
        macroStepCount F y MacroWord.EOE +
        macroStepCount F y MacroWord.EOEO +
        macroStepCount F y MacroWord.EOOE := by
    dsimp [fV2, fSubOO, fSubEO, fV1, fSubO, fO, macroStepCount, MacroWord.toLetters,
      applyLetters, applyStep]
    by_cases h1 : (2 * y) % 3 = 1 <;>
      by_cases h2 : (2 * (2 * y)) % 3 = 1 <;>
      by_cases h3 : ((2 * (2 * (2 * y)) + 1) / 3) % 3 = 1 <;>
      by_cases h4 : (2 * ((2 * (2 * y) + 1) / 3)) % 3 = 1 <;>
      by_cases h5 : ((2 * (2 * y) + 1) / 3) % 3 = 1 <;>
      simp [h1, h2, h3, h4, h5] <;> omega
  rwa [hexact] at h_top

/-- Iterated mod-27 minimax bound on `(validMacroWords m y).card`. -/
theorem minimaxStep27_iterate_le_validMacroWords (m y : ℕ) :
    (minimaxStep27^[m] (fun _ => 1)) (fin27 y) ≤ (validMacroWords m y).card := by
  induction m generalizing y with
  | zero =>
      rw [card_validMacroWords_zero]
      rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply', card_validMacroWords_succ]
      exact minimaxStep27_sound ih y

/-- Explicit mod-27 integer Collatz–Wielandt minimax eigenvector (`max = 500000`,
`W27 2 = 219617`, `W27 4 = 343413`). -/
def W27 : Fin 27 → ℕ
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 184964 | ⟨2, _⟩ => 219617
  | ⟨3, _⟩ => 0 | ⟨4, _⟩ => 343413 | ⟨5, _⟩ => 427716
  | ⟨6, _⟩ => 0 | ⟨7, _⟩ => 294794 | ⟨8, _⟩ => 407760
  | ⟨9, _⟩ => 0 | ⟨10, _⟩ => 190072 | ⟨11, _⟩ => 205905
  | ⟨12, _⟩ => 0 | ⟨13, _⟩ => 352915 | ⟨14, _⟩ => 347443
  | ⟨15, _⟩ => 0 | ⟨16, _⟩ => 431746 | ⟨17, _⟩ => 382300
  | ⟨18, _⟩ => 0 | ⟨19, _⟩ => 177388 | ⟨20, _⟩ => 269277
  | ⟨21, _⟩ => 0 | ⟨22, _⟩ => 329385 | ⟨23, _⟩ => 316798
  | ⟨24, _⟩ => 0 | ⟨25, _⟩ => 272934 | ⟨26, _⟩ => 500000
  | ⟨_ + 27, _⟩ => 0

/-- **Kernel-Verified Mod-27 Minimax Eigenvector Certificate (`18566 / 10000 > 16 / 9`).** -/
theorem W27_minimax_certificate :
    ∀ c : Fin 27, 18566 * W27 c ≤ 10000 * minimaxStep27 W27 c := by
  decide +kernel

theorem W27_le_max : ∀ c : Fin 27, W27 c ≤ 500000 := by
  decide +kernel

lemma W27_at_four : W27 (fin27 4) = 343413 := by
  decide +kernel

/-- Exact `ℕ` geometric lower bound for iterates of `minimaxStep27` on the all-ones vector. -/
lemma W27_pow_le_minimaxStep27_iterate (m : ℕ) (c : Fin 27) :
    18566 ^ m * W27 c ≤ 500000 * 10000 ^ m * (minimaxStep27^[m] (fun _ => 1) c) := by
  induction m generalizing c with
  | zero =>
      simpa using W27_le_max c
  | succ m ih =>
      have hstep_mono :
          minimaxStep27 (fun d => 18566 ^ m * W27 d) c ≤
            minimaxStep27 (fun d => (500000 * 10000 ^ m) * (minimaxStep27^[m] (fun _ => 1) d)) c :=
        minimaxStep27_mono ih c
      rw [minimaxStep27_mul, minimaxStep27_mul] at hstep_mono
      have hmul10000 :
          18566 ^ m * (10000 * minimaxStep27 W27 c) ≤
            500000 * 10000 ^ (m + 1) * (minimaxStep27^[m + 1] (fun _ => 1) c) := by
        have h1 := Nat.mul_le_mul_left 10000 hstep_mono
        rw [Function.iterate_succ_apply', pow_succ]
        linarith
      have hcert := Nat.mul_le_mul_left (18566 ^ m) (W27_minimax_certificate c)
      calc 18566 ^ (m + 1) * W27 c
          = 18566 ^ m * (18566 * W27 c) := by rw [pow_succ]; ring
        _ ≤ 18566 ^ m * (10000 * minimaxStep27 W27 c) := hcert
        _ ≤ 500000 * 10000 ^ (m + 1) * (minimaxStep27^[m + 1] (fun _ => 1) c) := hmul10000

/-- **Pure-`ℕ` Exponential Lower Bound on `prefixMult R k (3 ^ k - 1)`** across all `(R, k)`
satisfying `R - k = 2 * m + 2`, `k ≤ R`, and `2 * m + 1 ≤ k`. -/
theorem prefixMult_top_exp_lower_nat {R k m : ℕ}
    (hRk : R - k = 2 * m + 2) (hk_le : k ≤ R) (hk_ge : 2 * m + 1 ≤ k) :
    343413 * 18566 ^ m ≤ 500000 * 10000 ^ m * prefixMult R k (3 ^ k - 1) := by
  have h1 := W27_pow_le_minimaxStep27_iterate m (fin27 4)
  rw [W27_at_four, mul_comm (18566 ^ m) 343413] at h1
  have h2 := le_trans (minimaxStep27_iterate_le_validMacroWords m 4)
    (card_validMacroWords_le_prefixMult_top hRk hk_le hk_ge)
  exact le_trans h1 (Nat.mul_le_mul_left (500000 * 10000 ^ m) h2)

/-- **Theorem B.3(a) — Unconditional Exponential Blowup at Exact Central `k = R / 2`.**
For every `m : ℕ`, at `k = 2 * m + 2` and `R = 2 * k` (`H_R = (4 / 3) ^ k`),
`(prefixMult (2 * k) k (3 ^ k - 1) : ℝ) / (4 / 3) ^ k ≥ c₀ * γ ^ m`
with `c₀ = 343413 / (500000 * (16 / 9)) > 0` and
`γ = 18566 / (10000 * (16 / 9)) = 83547 / 80000 > 1`. -/
theorem central_prefixMult_div_HR_exp_lower (m : ℕ) :
    ((343413 : ℝ) / (500000 * ((16 : ℝ) / 9))) *
      (((18566 : ℝ) / (10000 * ((16 : ℝ) / 9))) ^ m) ≤
    (prefixMult (2 * (2 * m + 2)) (2 * m + 2) (3 ^ (2 * m + 2) - 1) : ℝ) /
      (((4 : ℝ) / 3) ^ (2 * m + 2)) := by
  set k : ℕ := 2 * m + 2
  have hnat := prefixMult_top_exp_lower_nat (R := 2 * k) (k := k) (m := m)
    (by omega) (by omega) (by omega)
  have hreal : (343413 : ℝ) * (18566 : ℝ) ^ m ≤
      (500000 : ℝ) * (10000 : ℝ) ^ m * (prefixMult (2 * k) k (3 ^ k - 1) : ℝ) := by
    exact_mod_cast hnat
  have h43_pow : (((4 : ℝ) / 3) ^ k) = ((16 : ℝ) / 9) * (((16 : ℝ) / 9) ^ m) := by
    have hk_eq : k = 2 * m + 2 := rfl
    rw [hk_eq, pow_add, pow_mul]
    norm_num
    ring
  have hden_pos : (0 : ℝ) < (500000 : ℝ) * (10000 : ℝ) ^ m * (((4 : ℝ) / 3) ^ k) := by
    positivity
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((4 : ℝ) / 3) ^ k)]
  have hdiv_pow :
      ((343413 : ℝ) / (500000 * ((16 : ℝ) / 9))) *
        (((18566 : ℝ) / (10000 * ((16 : ℝ) / 9))) ^ m) * (((4 : ℝ) / 3) ^ k) =
      ((343413 : ℝ) * (18566 : ℝ) ^ m) / ((500000 : ℝ) * (10000 : ℝ) ^ m) := by
    rw [h43_pow, div_pow, mul_pow]
    have h10_ne : ((10000 : ℝ) ^ m) ≠ 0 := by positivity
    have h16_ne : (((16 : ℝ) / 9) ^ m) ≠ 0 := by positivity
    field_simp [h10_ne, h16_ne]
  rw [hdiv_pow]
  have h5_pos : (0 : ℝ) < (500000 : ℝ) * (10000 : ℝ) ^ m := by positivity
  rw [div_le_iff₀ h5_pos]
  linarith

/-- Elementary Bernoulli inequality `1 + n * η ≤ (1 + η) ^ n` for `η ≥ 0`. -/
lemma one_add_mul_le_pow {η : ℝ} (hη : 0 ≤ η) (n : ℕ) :
    1 + (n : ℝ) * η ≤ (1 + η) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      push_cast
      have h1 : (1 + (n : ℝ) * η) * (1 + η) ≤ (1 + η) ^ n * (1 + η) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      have hnn : 0 ≤ (n : ℝ) * (η * η) := mul_nonneg (Nat.cast_nonneg n) (mul_nonneg hη hη)
      nlinarith

/-- Elementary super-polynomial growth of `(1 + δ) ^ m`: for every `r : ℕ` and `δ > 0`, there
exists `a > 0` such that `a * m ^ r ≤ (1 + δ) ^ m` for all `m : ℕ`. -/
lemma exists_pos_mul_pow_le_one_add_pow :
    ∀ (r : ℕ) {δ : ℝ}, 0 < δ → ∃ a : ℝ, 0 < a ∧ ∀ m : ℕ, a * (m : ℝ) ^ r ≤ (1 + δ) ^ m
  | 0, δ, hδ => by
      refine ⟨1, by norm_num, fun m => ?_⟩
      simp only [pow_zero, mul_one]
      exact one_le_pow₀ (by linarith)
  | r + 1, δ, hδ => by
      set η : ℝ := min (δ / 3) 1
      have hη_pos : 0 < η := lt_min (by linarith) (by norm_num)
      have hη_le_d3 : η ≤ δ / 3 := min_le_left _ _
      have hη_le_1 : η ≤ 1 := min_le_right _ _
      obtain ⟨a, ha_pos, ha_le⟩ := exists_pos_mul_pow_le_one_add_pow r hη_pos
      refine ⟨a * η, mul_pos ha_pos hη_pos, fun m => ?_⟩
      have h1 : a * (m : ℝ) ^ r ≤ (1 + η) ^ m := ha_le m
      have h2 : η * (m : ℝ) ≤ (1 + η) ^ m := by
        have hb := one_add_mul_le_pow hη_pos.le m
        linarith
      have hmul : (a * (m : ℝ) ^ r) * (η * (m : ℝ)) ≤ (1 + η) ^ m * (1 + η) ^ m :=
        mul_le_mul h1 h2 (mul_nonneg hη_pos.le (Nat.cast_nonneg m))
          (pow_nonneg (by linarith) m)
      have hsq : (1 + η) * (1 + η) ≤ 1 + δ := by
        have hη2 : η * η ≤ η := by nlinarith
        nlinarith
      have hpow_sq : (1 + η) ^ m * (1 + η) ^ m ≤ (1 + δ) ^ m := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hsq m
      calc (a * η) * (m : ℝ) ^ (r + 1)
          = (a * (m : ℝ) ^ r) * (η * (m : ℝ)) := by rw [pow_succ]; ring
        _ ≤ (1 + η) ^ m * (1 + η) ^ m := hmul
        _ ≤ (1 + δ) ^ m := hpow_sq

/-- **Theorem B.3(b) — Super-Polynomial Divergence of Normalized Central Multiplicity.**
For every polynomial degree `d : ℕ`, dividing `prefixMult (2 * k) k (3 ^ k - 1) / (4 / 3) ^ k`
(at `k = 2 * m + 2`, `R = 2 * k = 4 * m + 4`) by `R ^ d` tends to `+∞` as `m → ∞`. -/
theorem central_prefixMult_div_HR_superpoly_tendsto (d : ℕ) :
    Filter.Tendsto
      (fun m : ℕ =>
        ((prefixMult (2 * (2 * m + 2)) (2 * m + 2) (3 ^ (2 * m + 2) - 1) : ℝ) /
          (((4 : ℝ) / 3) ^ (2 * m + 2))) /
        (((2 * (2 * m + 2) : ℕ) : ℝ) ^ d))
      Filter.atTop Filter.atTop := by
  set c₀ : ℝ := (343413 : ℝ) / (500000 * ((16 : ℝ) / 9))
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; norm_num
  set δ : ℝ := (3547 : ℝ) / 80000
  have hδ_pos : 0 < δ := by dsimp [δ]; norm_num
  have hbase_eq : (18566 : ℝ) / (10000 * ((16 : ℝ) / 9)) = 1 + δ := by
    dsimp [δ]
    norm_num
  obtain ⟨a, ha_pos, ha_le⟩ := exists_pos_mul_pow_le_one_add_pow (d + 1) hδ_pos
  set κ : ℝ := (c₀ * a) / ((8 : ℝ) ^ d)
  have hκ_pos : 0 < κ := by positivity
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge (max (B / κ) 1)
  refine ⟨max M₀ 1, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hm_M₀ : M₀ ≤ m := le_trans (le_max_left _ _) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hR_le : ((2 * (2 * m + 2) : ℕ) : ℝ) ≤ 8 * (m : ℝ) := by
    have hnat : 2 * (2 * m + 2) ≤ 8 * m := by omega
    exact_mod_cast hnat
  have hR_pos : (0 : ℝ) < ((2 * (2 * m + 2) : ℕ) : ℝ) := by positivity
  have hRd_le : (((2 * (2 * m + 2) : ℕ) : ℝ) ^ d) ≤ ((8 : ℝ) ^ d) * ((m : ℝ) ^ d) := by
    calc (((2 * (2 * m + 2) : ℕ) : ℝ) ^ d)
        ≤ (8 * (m : ℝ)) ^ d := pow_le_pow_left₀ hR_pos.le hR_le d
      _ = ((8 : ℝ) ^ d) * ((m : ℝ) ^ d) := mul_pow 8 (m : ℝ) d
  have hexp := central_prefixMult_div_HR_exp_lower m
  rw [hbase_eq] at hexp
  have hnum_ge : c₀ * (a * (m : ℝ) ^ (d + 1)) ≤
      (prefixMult (2 * (2 * m + 2)) (2 * m + 2) (3 ^ (2 * m + 2) - 1) : ℝ) /
        (((4 : ℝ) / 3) ^ (2 * m + 2)) :=
    le_trans (mul_le_mul_of_nonneg_left (ha_le m) hc₀_pos.le) hexp
  have hRd_pos : (0 : ℝ) < (((2 * (2 * m + 2) : ℕ) : ℝ) ^ d) := pow_pos hR_pos d
  have hmd_pos : (0 : ℝ) < (m : ℝ) ^ d := pow_pos hm_pos d
  have h8d_pos : (0 : ℝ) < (8 : ℝ) ^ d := by positivity
  have hquot_ge :
      κ * (m : ℝ) ≤
        ((prefixMult (2 * (2 * m + 2)) (2 * m + 2) (3 ^ (2 * m + 2) - 1) : ℝ) /
          (((4 : ℝ) / 3) ^ (2 * m + 2))) /
        (((2 * (2 * m + 2) : ℕ) : ℝ) ^ d) := by
    have h1 : (c₀ * (a * (m : ℝ) ^ (d + 1))) / (((8 : ℝ) ^ d) * ((m : ℝ) ^ d)) ≤
        (c₀ * (a * (m : ℝ) ^ (d + 1))) / (((2 * (2 * m + 2) : ℕ) : ℝ) ^ d) :=
      div_le_div_of_nonneg_left (by positivity) hRd_pos hRd_le
    have h2 : (c₀ * (a * (m : ℝ) ^ (d + 1))) / (((2 * (2 * m + 2) : ℕ) : ℝ) ^ d) ≤
        ((prefixMult (2 * (2 * m + 2)) (2 * m + 2) (3 ^ (2 * m + 2) - 1) : ℝ) /
          (((4 : ℝ) / 3) ^ (2 * m + 2))) /
        (((2 * (2 * m + 2) : ℕ) : ℝ) ^ d) :=
      div_le_div_of_nonneg_right hnum_ge hRd_pos.le
    have hsimp : (c₀ * (a * (m : ℝ) ^ (d + 1))) / (((8 : ℝ) ^ d) * ((m : ℝ) ^ d)) =
        κ * (m : ℝ) := by
      dsimp [κ]
      rw [pow_succ]
      field_simp [h8d_pos.ne', hmd_pos.ne']
    rw [hsimp] at h1
    exact le_trans h1 h2
  have hB_le : B ≤ κ * (m : ℝ) := by
    have hBM : B / κ ≤ (m : ℝ) :=
      le_trans (le_max_left _ _) (le_trans hM₀ (by exact_mod_cast hm_M₀))
    have hmul := mul_le_mul_of_nonneg_left hBM hκ_pos.le
    rwa [mul_div_cancel₀ B hκ_pos.ne'] at hmul
  exact le_trans hB_le hquot_ge

/-- **Corollary — Pointwise Polynomial Bound Obstruction at `k = R / 2`.**
No polynomial `C * R ^ d` bounds `prefixMult (2 * k) k (3 ^ k - 1) / (4 / 3) ^ k` across all
central counts `k ≥ 1` (`R = 2 * k`). -/
theorem not_central_prefixMult_div_HR_le_poly (C : ℝ) (d : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧
      C * (((2 * k : ℕ) : ℝ) ^ d) <
        (prefixMult (2 * k) k (3 ^ k - 1) : ℝ) / (((4 : ℝ) / 3) ^ k) := by
  have ht := Filter.tendsto_atTop_atTop.mp (central_prefixMult_div_HR_superpoly_tendsto d) (C + 1)
  obtain ⟨m, hm⟩ := ht
  set k : ℕ := 2 * m + 2
  have hge := hm m (le_refl m)
  have hR_pos : (0 : ℝ) < (((2 * k : ℕ) : ℝ) ^ d) := by
    have : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k)
    exact pow_pos this d
  have hmul := (le_div_iff₀ hR_pos).mp hge
  refine ⟨k, by omega, ?_⟩
  nlinarith

/-! ## Part 4: Constructive `L^2` Cauchy–Schwarz & Markov Spike-Excision Transfer Bounds -/

/-- General finite Cauchy–Schwarz inequality `(∑_{x ∈ s} f x)^2 ≤ |s| * ∑_{x ∈ s} (f x)^2` over `ℝ`. -/
lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  set N : ℝ := (s.card : ℝ)
  set S₁ : ℝ := ∑ x ∈ s, f x
  have hN_pos : 0 < N := by
    dsimp [N]
    exact_mod_cast hne.card_pos
  have hnn : 0 ≤ ∑ x ∈ s, (N * f x - S₁) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hexpand :
      ∑ x ∈ s, (N * f x - S₁) ^ 2 = N * (N * (∑ x ∈ s, (f x) ^ 2) - S₁ ^ 2) := by
    have hpt : ∀ x ∈ s,
        (N * f x - S₁) ^ 2 = (N ^ 2 * (f x) ^ 2 + S₁ ^ 2) - (2 * N * S₁) * f x := by
      intro x _
      ring
    rw [sum_congr rfl hpt, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      sum_const, nsmul_eq_mul]
    change (N ^ 2 * ∑ x ∈ s, (f x) ^ 2 + N * S₁ ^ 2) - (2 * N * S₁) * S₁ = _
    ring
  rw [hexpand] at hnn
  have hdiff_nn : 0 ≤ N * (∑ x ∈ s, (f x) ^ 2) - S₁ ^ 2 :=
    nonneg_of_mul_nonneg_right hnn hN_pos
  linarith

/-- **Constructive Rescue 1 (`L^2` Cauchy–Schwarz Prefix Bound).**
For any bad subset `B ⊆ Finset.range (3 ^ k)`,
`(∑_{z₀ ∈ B} prefixMult R k z₀)^2 ≤ |B| * ∑_{z₀ < 3^k} (prefixMult R k z₀)^2`. -/
theorem sum_prefixMult_sq_cauchy_schwarz (R k : ℕ) {B : Finset ℕ}
    (hB : B ⊆ Finset.range (3 ^ k)) :
    (∑ z₀ ∈ B, (prefixMult R k z₀ : ℝ)) ^ 2 ≤
      (B.card : ℝ) * ∑ z₀ ∈ Finset.range (3 ^ k), (prefixMult R k z₀ : ℝ) ^ 2 := by
  have hcs := sq_sum_le_card_mul_sum_sq B (fun z₀ => (prefixMult R k z₀ : ℝ))
  have hmono : ∑ z₀ ∈ B, (prefixMult R k z₀ : ℝ) ^ 2 ≤
      ∑ z₀ ∈ Finset.range (3 ^ k), (prefixMult R k z₀ : ℝ) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg hB fun _ _ _ => sq_nonneg _
  exact le_trans hcs (mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg B.card))

/-- High-multiplicity spike set `{z₀ < 3 ^ k | τ < prefixMult R k z₀}`. -/
noncomputable def spikeSet (R k : ℕ) (τ : ℝ) : Finset ℕ :=
  open Classical in
  (Finset.range (3 ^ k)).filter (fun z₀ => τ < (prefixMult R k z₀ : ℝ))

/-- **`L^2` Markov Bound on the High-Multiplicity Spike Set.**
For any `τ > 0`, the total prefix mass supported on `spikeSet R k τ` is at most
`(1 / τ) * ∑_{z₀ < 3^k} (prefixMult R k z₀)^2`. -/
theorem prefixMult_spikeSet_sum_le (R k : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ∑ z₀ ∈ spikeSet R k τ, (prefixMult R k z₀ : ℝ) ≤
      (1 / τ) * ∑ z₀ ∈ Finset.range (3 ^ k), (prefixMult R k z₀ : ℝ) ^ 2 := by
  classical
  calc ∑ z₀ ∈ spikeSet R k τ, (prefixMult R k z₀ : ℝ)
      ≤ ∑ z₀ ∈ spikeSet R k τ, (1 / τ) * (prefixMult R k z₀ : ℝ) ^ 2 := by
        refine sum_le_sum fun z₀ hz₀ => ?_
        have hgt : τ < (prefixMult R k z₀ : ℝ) := (mem_filter.mp hz₀).2
        have hm_pos : 0 < (prefixMult R k z₀ : ℝ) := lt_trans hτ hgt
        have hmul : τ * (prefixMult R k z₀ : ℝ) ≤ (prefixMult R k z₀ : ℝ) ^ 2 := by
          nlinarith
        have hdiv := (le_div_iff₀' hτ).mpr hmul
        simpa [one_div, div_eq_inv_mul] using hdiv
    _ ≤ ∑ z₀ ∈ Finset.range (3 ^ k), (1 / τ) * (prefixMult R k z₀ : ℝ) ^ 2 := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => ?_
        positivity
    _ = (1 / τ) * ∑ z₀ ∈ Finset.range (3 ^ k), (prefixMult R k z₀ : ℝ) ^ 2 := by
        rw [← mul_sum]

/-- **Constructive Rescue 2 (Markov Spike-Excision Transfer Bound).**
For any threshold `τ > 0` and any subset `B ⊆ Finset.range (3 ^ k)`, excising `spikeSet R k τ`
bounds `∑_{z₀ ∈ B} prefixMult R k z₀ ≤ τ * |B| + (1 / τ) * ∑_{z₀ < 3^k} (prefixMult R k z₀)^2`. -/
theorem prefixMult_spike_excision_bound (R k : ℕ) {B : Finset ℕ}
    (hB : B ⊆ Finset.range (3 ^ k)) {τ : ℝ} (hτ : 0 < τ) :
    ∑ z₀ ∈ B, (prefixMult R k z₀ : ℝ) ≤
      τ * (B.card : ℝ) + (1 / τ) * ∑ z₀ ∈ Finset.range (3 ^ k), (prefixMult R k z₀ : ℝ) ^ 2 := by
  classical
  have hsplit :
      ∑ z₀ ∈ B, (prefixMult R k z₀ : ℝ) =
        (∑ z₀ ∈ B.filter (fun z₀ => (prefixMult R k z₀ : ℝ) ≤ τ), (prefixMult R k z₀ : ℝ)) +
        (∑ z₀ ∈ B.filter (fun z₀ => τ < (prefixMult R k z₀ : ℝ)), (prefixMult R k z₀ : ℝ)) := by
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun z₀ _ => ?_
    by_cases hle : (prefixMult R k z₀ : ℝ) ≤ τ
    · have hnot : ¬ τ < (prefixMult R k z₀ : ℝ) := not_lt.mpr hle
      simp [hle, hnot]
    · have hlt : τ < (prefixMult R k z₀ : ℝ) := lt_of_not_ge hle
      simp [hle, hlt]
  have hlow :
      ∑ z₀ ∈ B.filter (fun z₀ => (prefixMult R k z₀ : ℝ) ≤ τ), (prefixMult R k z₀ : ℝ) ≤
        τ * (B.card : ℝ) := by
    calc ∑ z₀ ∈ B.filter (fun z₀ => (prefixMult R k z₀ : ℝ) ≤ τ), (prefixMult R k z₀ : ℝ)
        ≤ ∑ _z₀ ∈ B.filter (fun z₀ => (prefixMult R k z₀ : ℝ) ≤ τ), τ :=
          sum_le_sum fun z₀ hz₀ => (mem_filter.mp hz₀).2
      _ = ((B.filter (fun z₀ => (prefixMult R k z₀ : ℝ) ≤ τ)).card : ℝ) * τ := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (B.card : ℝ) * τ := by
          refine mul_le_mul_of_nonneg_right ?_ hτ.le
          exact_mod_cast card_le_card (filter_subset _ _)
      _ = τ * (B.card : ℝ) := mul_comm _ _
  have hsub_spike :
      B.filter (fun z₀ => τ < (prefixMult R k z₀ : ℝ)) ⊆ spikeSet R k τ := by
    intro z₀ hz₀
    obtain ⟨hzB, hgt⟩ := mem_filter.mp hz₀
    exact mem_filter.mpr ⟨hB hzB, hgt⟩
  have hhigh :
      ∑ z₀ ∈ B.filter (fun z₀ => τ < (prefixMult R k z₀ : ℝ)), (prefixMult R k z₀ : ℝ) ≤
        (1 / τ) * ∑ z₀ ∈ Finset.range (3 ^ k), (prefixMult R k z₀ : ℝ) ^ 2 :=
    le_trans
      (sum_le_sum_of_subset_of_nonneg hsub_spike fun _ _ _ => Nat.cast_nonneg _)
      (prefixMult_spikeSet_sum_le R k hτ)
  linarith

/-! ### Exact `z`-Box Lifted Transfer Bounds Across Forced-Parity Subsets (`R + h = B`) -/

/-- Exact reduction of `∑_{z ∈ S} boxMult R h k z` on any subset `S ⊆ forcedParitySlice k h u` to
`∑_{z₀ ∈ S.image (· % 3^k)} prefixMult R k z₀` of equal cardinality. -/
lemma sum_boxMult_eq_sum_prefixMult_image (R h k u : ℕ) {S : Finset ℕ}
    (hS : S ⊆ forcedParitySlice k h u) :
    S.image (fun z => z % 3 ^ k) ⊆ Finset.range (3 ^ k) ∧
    (S.image (fun z => z % 3 ^ k)).card = S.card ∧
    ∑ z ∈ S, (boxMult R h k z : ℝ) =
      ∑ z₀ ∈ S.image (fun z => z % 3 ^ k), (prefixMult R k z₀ : ℝ) := by
  have hinj : Set.InjOn (fun z => z % 3 ^ k) (S : Set ℕ) :=
    (forcedParitySlice_injOn_mod_three_pow k h u).mono (coe_subset.mpr hS)
  refine ⟨?_, card_image_of_injOn hinj, ?_⟩
  · intro z₀ hz₀
    obtain ⟨z, _, rfl⟩ := mem_image.mp hz₀
    exact mem_range.mpr (Nat.mod_lt z (by positivity))
  · rw [sum_image hinj]
    refine sum_congr rfl fun z hz => ?_
    have hz_lt : z < 3 ^ k * 2 ^ h := mem_range.mp (mem_filter.mp (hS hz)).1
    rw [boxMult_eq_prefixMult hz_lt]

/-- **`z`-Box Lifted Cauchy–Schwarz Bound on a Single Forced-Parity Slice.** -/
theorem boxMult_slice_cauchy_schwarz (R h k u : ℕ) {S : Finset ℕ}
    (hS : S ⊆ forcedParitySlice k h u) :
    (∑ z ∈ S, (boxMult R h k z : ℝ)) ^ 2 ≤
      (S.card : ℝ) * ∑ z₀ ∈ Finset.range (3 ^ k), (prefixMult R k z₀ : ℝ) ^ 2 := by
  obtain ⟨himg_sub, himg_card, hsum_eq⟩ := sum_boxMult_eq_sum_prefixMult_image R h k u hS
  rw [hsum_eq, ← himg_card]
  exact sum_prefixMult_sq_cauchy_schwarz R k himg_sub

/-- **`z`-Box Lifted Spike-Excision Bound on a Single Forced-Parity Slice.** -/
theorem boxMult_slice_spike_excision_bound (R h k u : ℕ) {S : Finset ℕ}
    (hS : S ⊆ forcedParitySlice k h u) {τ : ℝ} (hτ : 0 < τ) :
    ∑ z ∈ S, (boxMult R h k z : ℝ) ≤
      τ * (S.card : ℝ) + (1 / τ) * ∑ z₀ ∈ Finset.range (3 ^ k), (prefixMult R k z₀ : ℝ) ^ 2 := by
  obtain ⟨himg_sub, himg_card, hsum_eq⟩ := sum_boxMult_eq_sum_prefixMult_image R h k u hS
  rw [hsum_eq, ← himg_card]
  exact prefixMult_spike_excision_bound R k himg_sub hτ

/-- **`z`-Box Lifted Spike-Excision Transfer Bound Across All `2 ^ h` Forced-Parity Residues.** -/
theorem boxMult_family_spike_excision_bound (R h k : ℕ) (B : ℕ → Finset ℕ)
    (hB : ∀ u < 2 ^ h, B u ⊆ forcedParitySlice k h u) {τ : ℝ} (hτ : 0 < τ) :
    ∑ u ∈ Finset.range (2 ^ h), ∑ z ∈ B u, (boxMult R h k z : ℝ) ≤
      τ * (∑ u ∈ Finset.range (2 ^ h), ((B u).card : ℝ)) +
        ((2 ^ h : ℕ) : ℝ) * (1 / τ) *
          ∑ z₀ ∈ Finset.range (3 ^ k), (prefixMult R k z₀ : ℝ) ^ 2 := by
  calc ∑ u ∈ Finset.range (2 ^ h), ∑ z ∈ B u, (boxMult R h k z : ℝ)
      ≤ ∑ u ∈ Finset.range (2 ^ h),
          (τ * ((B u).card : ℝ) +
            (1 / τ) * ∑ z₀ ∈ Finset.range (3 ^ k), (prefixMult R k z₀ : ℝ) ^ 2) :=
        sum_le_sum fun u hu => boxMult_slice_spike_excision_bound R h k u (hB u (mem_range.mp hu)) hτ
    _ = τ * (∑ u ∈ Finset.range (2 ^ h), ((B u).card : ℝ)) +
          ((2 ^ h : ℕ) : ℝ) * (1 / τ) *
            ∑ z₀ ∈ Finset.range (3 ^ k), (prefixMult R k z₀ : ℝ) ^ 2 := by
        rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
        ring

/-- **`z`-Box Lifted Cauchy–Schwarz Bound Across All `2 ^ h` Forced-Parity Residues.** -/
theorem boxMult_family_cauchy_schwarz (R h k : ℕ) (B : ℕ → Finset ℕ)
    (hB : ∀ u < 2 ^ h, B u ⊆ forcedParitySlice k h u) :
    (∑ u ∈ Finset.range (2 ^ h), ∑ z ∈ B u, (boxMult R h k z : ℝ)) ^ 2 ≤
      ((2 ^ h : ℕ) : ℝ) * (∑ u ∈ Finset.range (2 ^ h), ((B u).card : ℝ)) *
        ∑ z₀ ∈ Finset.range (3 ^ k), (prefixMult R k z₀ : ℝ) ^ 2 := by
  have h1 := sq_sum_le_card_mul_sum_sq (Finset.range (2 ^ h))
    (fun u => ∑ z ∈ B u, (boxMult R h k z : ℝ))
  rw [card_range] at h1
  have h2 :
      ∑ u ∈ Finset.range (2 ^ h), (∑ z ∈ B u, (boxMult R h k z : ℝ)) ^ 2 ≤
        (∑ u ∈ Finset.range (2 ^ h), ((B u).card : ℝ)) *
          ∑ z₀ ∈ Finset.range (3 ^ k), (prefixMult R k z₀ : ℝ) ^ 2 := by
    rw [sum_mul]
    exact sum_le_sum fun u hu => boxMult_slice_cauchy_schwarz R h k u (hB u (mem_range.mp hu))
  calc (∑ u ∈ Finset.range (2 ^ h), ∑ z ∈ B u, (boxMult R h k z : ℝ)) ^ 2
      ≤ ((2 ^ h : ℕ) : ℝ) *
          ∑ u ∈ Finset.range (2 ^ h), (∑ z ∈ B u, (boxMult R h k z : ℝ)) ^ 2 := h1
    _ ≤ ((2 ^ h : ℕ) : ℝ) *
          ((∑ u ∈ Finset.range (2 ^ h), ((B u).card : ℝ)) *
            ∑ z₀ ∈ Finset.range (3 ^ k), (prefixMult R k z₀ : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ = ((2 ^ h : ℕ) : ℝ) * (∑ u ∈ Finset.range (2 ^ h), ((B u).card : ℝ)) *
          ∑ z₀ ∈ Finset.range (3 ^ k), (prefixMult R k z₀ : ℝ) ^ 2 := by ring

/-- **`z`-Box Lifted Spike-Excision Transfer Bound Indexed Directly by Parity Words
`ω : Fin h → Bool` (`ω ∈ {0, 1}^h`).** -/
theorem boxMult_wordFamily_spike_excision_bound (R h k : ℕ)
    (B : (Fin h → Bool) → Finset ℕ)
    (hB : ∀ ω : Fin h → Bool, B ω ⊆ forcedParityWordSlice k h ω) {τ : ℝ} (hτ : 0 < τ) :
    ∑ ω : Fin h → Bool, ∑ z ∈ B ω, (boxMult R h k z : ℝ) ≤
      τ * (∑ ω : Fin h → Bool, ((B ω).card : ℝ)) +
        ((2 ^ h : ℕ) : ℝ) * (1 / τ) *
          ∑ z₀ ∈ Finset.range (3 ^ k), (prefixMult R k z₀ : ℝ) ^ 2 := by
  have hrew_lhs :
      (∑ ω : Fin h → Bool, ∑ z ∈ B ω, (boxMult R h k z : ℝ)) =
      ∑ u ∈ Finset.range (2 ^ h), ∑ z ∈ B (parityBoolVector u h), (boxMult R h k z : ℝ) := by
    rw [← image_parityBoolVector_range h, sum_image (parityBoolVector_injOn_range h)]
  have hrew_card :
      (∑ ω : Fin h → Bool, ((B ω).card : ℝ)) =
      ∑ u ∈ Finset.range (2 ^ h), ((B (parityBoolVector u h)).card : ℝ) := by
    rw [← image_parityBoolVector_range h, sum_image (parityBoolVector_injOn_range h)]
  rw [hrew_lhs, hrew_card]
  refine boxMult_family_spike_excision_bound R h k (fun u => B (parityBoolVector u h)) ?_ hτ
  intro u hu
  rw [← forcedParityWordSlice_eq_forcedParitySlice hu]
  exact hB (parityBoolVector u h)

/-- **`z`-Box Lifted Cauchy–Schwarz Bound Indexed Directly by Parity Words
`ω : Fin h → Bool` (`ω ∈ {0, 1}^h`).** -/
theorem boxMult_wordFamily_cauchy_schwarz (R h k : ℕ)
    (B : (Fin h → Bool) → Finset ℕ)
    (hB : ∀ ω : Fin h → Bool, B ω ⊆ forcedParityWordSlice k h ω) :
    (∑ ω : Fin h → Bool, ∑ z ∈ B ω, (boxMult R h k z : ℝ)) ^ 2 ≤
      ((2 ^ h : ℕ) : ℝ) * (∑ ω : Fin h → Bool, ((B ω).card : ℝ)) *
        ∑ z₀ ∈ Finset.range (3 ^ k), (prefixMult R k z₀ : ℝ) ^ 2 := by
  have hrew_lhs :
      (∑ ω : Fin h → Bool, ∑ z ∈ B ω, (boxMult R h k z : ℝ)) =
      ∑ u ∈ Finset.range (2 ^ h), ∑ z ∈ B (parityBoolVector u h), (boxMult R h k z : ℝ) := by
    rw [← image_parityBoolVector_range h, sum_image (parityBoolVector_injOn_range h)]
  have hrew_card :
      (∑ ω : Fin h → Bool, ((B ω).card : ℝ)) =
      ∑ u ∈ Finset.range (2 ^ h), ((B (parityBoolVector u h)).card : ℝ) := by
    rw [← image_parityBoolVector_range h, sum_image (parityBoolVector_injOn_range h)]
  rw [hrew_lhs, hrew_card]
  refine boxMult_family_cauchy_schwarz R h k (fun u => B (parityBoolVector u h)) ?_
  intro u hu
  rw [← forcedParityWordSlice_eq_forcedParitySlice hu]
  exact hB (parityBoolVector u h)

end PrefixMultiplicityBlowup
end Collatz
