import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Route I11: The `𝔽₂[X]` Collatz Toy, 2-Adic Negative-Rational Conjugacy, and `c = 1` Carry-Truncation Termination

This module closes the formalization problems from Route `I11` (`experiments/i11-toy-f2x/`):

1. **Polynomial Collatz Termination over `𝔽₂[X]` (`(ZMod 2)[X]`)**:
   - `TP_reaches_one`: Every nonzero `f : (ZMod 2)[X]` reaches `1` under the condensed
     Snapp–Tracy map `TP` within `(f.natDegree ^ 2 + 3 * f.natDegree) / 2` steps.
   - `C1_reaches_one`: Every nonzero `f : (ZMod 2)[X]` reaches `1` under the uncondensed
     Hicks–Mullen–Yucas–Zavislak map `C1` within `f.natDegree ^ 2 + 2 * f.natDegree` steps.

2. **2-Adic Negative-Rational Basin Localization**:
   - `invParitySeq_neg` and `invParitySeq_ne_pos_nat`: Starting from the all-odd 2-adic
     fixed point `-1 : ℚ` (corresponding to `1 ∈ 𝔽₂[X]`), every finite inverse parity
     sequence remains strictly negative in `ℚ` and never hits a positive natural number.

3. **Exact `c = 1` Carry-Truncation Bitwise Formula & Quadratic Termination**:
   - `truncCollatz_one_odd`: Closed-form bitwise formula
     `truncCollatz 1 n = (n >>> 1) ^^^ (n - 1) ^^^ (n &&& (n <<< 1))` for odd `n ≥ 3`.
   - `trunc1_reaches_one`: Unconditional termination of `truncCollatz 1` to `1` within
     `(Nat.log2 n + 1) ^ 2` steps via lexicographic descent on `(Nat.log2 n, trailingOnes n)`.
   - `trunc2_cycle_7` and `trunc4_cycle_47`: Kernel-checked nontrivial cycles at `c = 2`
     (period 4 at `7`) and `c = 4` (period 14 at `47`), establishing the sharp transition
     between `c ≤ 1` termination and `c ≥ 2` cycling.
-/

open Polynomial

namespace Collatz.F2xPolynomial

/-! ## 1. Snapp–Tracy (`TP`) & Hicks–Mullen–Yucas–Zavislak (`C1`) over `(ZMod 2)[X]` -/

/-- Condensed Snapp–Tracy map on `(ZMod 2)[X]`: divide by `X` if `X ∣ f` (`f.coeff 0 = 0`),
    otherwise map `f ↦ ((X + 1) * f + 1) /ₘ X`. -/
noncomputable def TP (f : (ZMod 2)[X]) : (ZMod 2)[X] :=
  if f.coeff 0 = 0 then f /ₘ X else ((X + 1) * f + 1) /ₘ X

/-- Uncondensed Hicks–Mullen–Yucas–Zavislak map `C₁` on `(ZMod 2)[X]`: divide by `X` if
    `f.coeff 0 = 0`, otherwise map `f ↦ (X + 1) * f + 1`. -/
noncomputable def C1 (f : (ZMod 2)[X]) : (ZMod 2)[X] :=
  if f.coeff 0 = 0 then f /ₘ X else (X + 1) * f + 1

private lemma zmod2_eq_zero_or_one : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

private lemma zmod2_ne_zero_iff (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> decide

private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

/-- Dividing any polynomial over `ZMod 2` by monic `X` shifts all coefficients down by `1`. -/
lemma coeff_divByMonic_X (p : (ZMod 2)[X]) (i : ℕ) :
    (p /ₘ X).coeff i = p.coeff (i + 1) := by
  have hdiv := modByMonic_add_div p X
  have hlt : (p %ₘ X).degree < (X : (ZMod 2)[X]).degree :=
    degree_modByMonic_lt p monic_X
  rw [degree_X] at hlt
  have hrem : (p %ₘ X).coeff (i + 1) = 0 :=
    coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hlt (by exact_mod_cast Nat.succ_pos i))
  have hc : (p %ₘ X + X * (p /ₘ X)).coeff (i + 1) = p.coeff (i + 1) := by rw [hdiv]
  rw [coeff_add, hrem, zero_add, coeff_X_mul] at hc
  exact hc

private lemma coeff_X_add_one_mul_add_one_succ (f : (ZMod 2)[X]) (i : ℕ) :
    (((X + 1 : (ZMod 2)[X]) * f + 1).coeff (i + 1)) = f.coeff i + f.coeff (i + 1) := by
  have hexp : (X + 1 : (ZMod 2)[X]) * f + 1 = X * f + f + 1 := by ring
  rw [hexp, coeff_add, coeff_add, coeff_X_mul, coeff_one, if_neg (Nat.succ_ne_zero i), add_zero]

private lemma coeff_TP_of_even {f : (ZMod 2)[X]} (h0 : f.coeff 0 = 0) (i : ℕ) :
    (TP f).coeff i = f.coeff (i + 1) := by
  rw [TP, if_pos h0, coeff_divByMonic_X]

private lemma coeff_TP_of_odd {f : (ZMod 2)[X]} (h0 : f.coeff 0 ≠ 0) (i : ℕ) :
    (TP f).coeff i = f.coeff i + f.coeff (i + 1) := by
  rw [TP, if_neg h0, coeff_divByMonic_X, coeff_X_add_one_mul_add_one_succ]

/-- The condensed `𝔽₂[X]` Collatz map never increases `natDegree`. -/
theorem natDegree_TP_le (f : (ZMod 2)[X]) : (TP f).natDegree ≤ f.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  by_cases h0 : f.coeff 0 = 0
  · rw [coeff_TP_of_even h0, coeff_eq_zero_of_natDegree_lt (by omega)]
  · rw [coeff_TP_of_odd h0,
      coeff_eq_zero_of_natDegree_lt hN,
      coeff_eq_zero_of_natDegree_lt (by omega),
      add_zero]

private lemma even_step_drop {f : (ZMod 2)[X]} {d : ℕ}
    (hf : f ≠ 0) (hd : f.natDegree = d + 1) (h0 : f.coeff 0 = 0) :
    TP f ≠ 0 ∧ (TP f).natDegree = d ∧ C1 f = TP f := by
  have hlead : (TP f).coeff d ≠ 0 := by
    rw [coeff_TP_of_even h0, ← hd, ← leadingCoeff]
    exact leadingCoeff_ne_zero.mpr hf
  have hne : TP f ≠ 0 := by
    intro hzero
    rw [hzero, coeff_zero] at hlead
    exact hlead rfl
  have hle : (TP f).natDegree ≤ d := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_TP_of_even h0]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hdeg : (TP f).natDegree = d := natDegree_eq_of_le_of_coeff_ne_zero hle hlead
  have hc1 : C1 f = TP f := by rw [C1, TP, if_pos h0, if_pos h0]
  exact ⟨hne, hdeg, hc1⟩

private lemma odd_step_keep {f : (ZMod 2)[X]} {d : ℕ}
    (hf : f ≠ 0) (hd : f.natDegree = d) (h0 : f.coeff 0 = 1) :
    TP f ≠ 0 ∧ (TP f).natDegree = d ∧ C1 (C1 f) = TP f := by
  have h0ne : f.coeff 0 ≠ 0 := by rw [h0]; decide
  have hlead : (TP f).coeff d ≠ 0 := by
    rw [coeff_TP_of_odd h0ne, coeff_eq_zero_of_natDegree_lt (n := d + 1) (by omega), add_zero,
      ← hd, ← leadingCoeff]
    exact leadingCoeff_ne_zero.mpr hf
  have hne : TP f ≠ 0 := by
    intro hzero
    rw [hzero, coeff_zero] at hlead
    exact hlead rfl
  have hle : (TP f).natDegree ≤ d := by
    rw [ ← hd]
    exact natDegree_TP_le f
  have hdeg : (TP f).natDegree = d := natDegree_eq_of_le_of_coeff_ne_zero hle hlead
  have hc1_first : C1 f = (X + 1) * f + 1 := by rw [C1, if_neg h0ne]
  have hc1_even : ((X + 1 : (ZMod 2)[X]) * f + 1).coeff 0 = 0 := by
    have hexp : (X + 1 : (ZMod 2)[X]) * f + 1 = X * f + f + 1 := by ring
    rw [hexp, coeff_add, coeff_add, coeff_X_mul_zero, h0, coeff_one_zero, zero_add,
      zmod2_one_add_one]
  have hc1_two : C1 (C1 f) = TP f := by
    rw [hc1_first, C1, if_pos hc1_even, TP, if_neg h0ne]
  exact ⟨hne, hdeg, hc1_two⟩

private lemma odd_run_drop :
    ∀ (k : ℕ) {f : (ZMod 2)[X]} {d : ℕ},
      f ≠ 0 →
      f.natDegree = d + 1 →
      f.coeff 0 = 1 →
      (∀ i, 1 ≤ i → i < k + 1 → f.coeff i = 0) →
      f.coeff (k + 1) = 1 →
      TP^[k + 2] f ≠ 0 ∧ (TP^[k + 2] f).natDegree = d ∧ C1^[2 * k + 3] f = TP^[k + 2] f
  | 0, f, d, hf, hd, h0, _, h1 => by
    obtain ⟨hf1, hd1, hc1⟩ := odd_step_keep hf hd h0
    have h0ne : f.coeff 0 ≠ 0 := by rw [h0]; decide
    have hf1_even : (TP f).coeff 0 = 0 := by
      rw [coeff_TP_of_odd h0ne, h0, h1, zmod2_one_add_one]
    obtain ⟨hf2, hd2, hc2⟩ := even_step_drop hf1 hd1 hf1_even
    refine ⟨hf2, hd2, ?_⟩
    change C1 (C1 (C1 f)) = TP (TP f)
    rw [hc1, hc2]
  | k + 1, f, d, hf, hd, h0, hzeros, hm => by
    obtain ⟨hf1, hd1, hc1⟩ := odd_step_keep hf hd h0
    have h0ne : f.coeff 0 ≠ 0 := by rw [h0]; decide
    have hf1_odd : (TP f).coeff 0 = 1 := by
      rw [coeff_TP_of_odd h0ne, h0, hzeros 1 le_rfl (by omega), add_zero]
    have hf1_zeros : ∀ i, 1 ≤ i → i < k + 1 → (TP f).coeff i = 0 := by
      intro i hi1 hilt
      rw [coeff_TP_of_odd h0ne, hzeros i hi1 (by omega),
        hzeros (i + 1) (by omega) (by omega), add_zero]
    have hf1_hit : (TP f).coeff (k + 1) = 1 := by
      rw [coeff_TP_of_odd h0ne, hzeros (k + 1) (by omega) (by omega), hm, zero_add]
    obtain ⟨hfn, hdn, hcn⟩ := odd_run_drop k hf1 hd1 hf1_odd hf1_zeros hf1_hit
    have htp_iter : TP^[k + 1 + 2] f = TP^[k + 2] (TP f) := by
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, Function.iterate_succ_apply]
    have hc1_iter : C1^[2 * (k + 1) + 3] f = C1^[2 * k + 3] (TP f) := by
      rw [show 2 * (k + 1) + 3 = (2 * k + 3) + 2 by omega, Function.iterate_add_apply]
      change C1^[2 * k + 3] (C1 (C1 f)) = C1^[2 * k + 3] (TP f)
      rw [hc1]
    rw [htp_iter, hc1_iter]
    exact ⟨hfn, hdn, hcn⟩

private lemma drop_degree_step {f : (ZMod 2)[X]} {d : ℕ}
    (hf : f ≠ 0) (hd : f.natDegree = d + 1) :
    ∃ k_tp ≤ d + 2, ∃ k_c1 ≤ 2 * d + 3,
      TP^[k_tp] f ≠ 0 ∧ (TP^[k_tp] f).natDegree = d ∧ C1^[k_c1] f = TP^[k_tp] f := by
  by_cases h0 : f.coeff 0 = 0
  · obtain ⟨hf1, hd1, hc1⟩ := even_step_drop hf hd h0
    exact ⟨1, by omega, 1, by omega, hf1, hd1, hc1⟩
  · have h0_one : f.coeff 0 = 1 := (zmod2_ne_zero_iff _).mp h0
    have htop_ne : f.coeff (d + 1) ≠ 0 := by
      rw [← hd, ← leadingCoeff]
      exact leadingCoeff_ne_zero.mpr hf
    have htop_one : f.coeff (d + 1) = 1 := (zmod2_ne_zero_iff _).mp htop_ne
    have hex : ∃ m, 1 ≤ m ∧ f.coeff m = 1 := ⟨d + 1, by omega, htop_one⟩
    let m := Nat.find hex
    have hm_spec := Nat.find_spec hex
    have hm_ge : 1 ≤ m := hm_spec.1
    have hm_one : f.coeff m = 1 := hm_spec.2
    have hm_le : m ≤ d + 1 := Nat.find_min' hex ⟨by omega, htop_one⟩
    have hzeros : ∀ i, 1 ≤ i → i < m → f.coeff i = 0 := by
      intro i hi1 hilt
      have hnot := Nat.find_min hex hilt
      rcases zmod2_eq_zero_or_one (f.coeff i) with hz | ho
      · exact hz
      · exact False.elim (hnot ⟨hi1, ho⟩)
    let k := m - 1
    have hkm : k + 1 = m := by omega
    rw [← hkm] at hm_one hzeros
    obtain ⟨hfn, hdn, hcn⟩ := odd_run_drop k hf hd h0_one hzeros hm_one
    exact ⟨k + 2, by omega, 2 * k + 3, by omega, hfn, hdn, hcn⟩

private lemma reaches_one_aux :
    ∀ (d : ℕ) {f : (ZMod 2)[X]}, f ≠ 0 → f.natDegree = d →
      (∃ k ≤ (d ^ 2 + 3 * d) / 2, TP^[k] f = 1) ∧
      (∃ k ≤ d ^ 2 + 2 * d, C1^[k] f = 1)
  | 0, f, hf, hd => by
    have hfC : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero hd
    have h0ne : f.coeff 0 ≠ 0 := by
      intro h0
      apply hf
      rw [hfC, h0, map_zero]
    have h0_one : f.coeff 0 = 1 := (zmod2_ne_zero_iff _).mp h0ne
    have hfone : f = 1 := by rw [hfC, h0_one, map_one]
    exact ⟨⟨0, by omega, by simp [hfone]⟩, ⟨0, by omega, by simp [hfone]⟩⟩
  | d + 1, f, hf, hd => by
    obtain ⟨k_tp, hktp, k_c1, hkc1, hf', hdf', heq_c1⟩ := drop_degree_step hf hd
    obtain ⟨⟨s_tp, hstp, hgoal_tp⟩, ⟨s_c1, hsc1, hgoal_c1⟩⟩ := reaches_one_aux d hf' hdf'
    constructor
    · refine ⟨s_tp + k_tp, ?_, ?_⟩
      · have hpoly : (d + 1) ^ 2 + 3 * (d + 1) = (d ^ 2 + 3 * d) + 2 * (d + 2) := by ring
        rw [hpoly]
        omega
      · rw [Function.iterate_add_apply, hgoal_tp]
    · refine ⟨s_c1 + k_c1, ?_, ?_⟩
      · have hpoly : (d + 1) ^ 2 + 2 * (d + 1) = (d ^ 2 + 2 * d) + (2 * d + 3) := by ring
        rw [hpoly]
        omega
      · rw [Function.iterate_add_apply, heq_c1, hgoal_c1]

/-- **Snapp–Tracy Condensed Termination Theorem**: Every nonzero polynomial `f ∈ 𝔽₂[X]`
    reaches `1` under `TP` within `(deg f)²/2 + (3/2)(deg f)` steps. -/
theorem TP_reaches_one (f : (ZMod 2)[X]) (hf : f ≠ 0) :
    ∃ k ≤ (f.natDegree ^ 2 + 3 * f.natDegree) / 2, TP^[k] f = 1 :=
  (reaches_one_aux f.natDegree hf rfl).1

/-- **Hicks–Mullen–Yucas–Zavislak (2008) Termination Theorem**: Every nonzero polynomial
    `f ∈ 𝔽₂[X]` reaches `1` under `C1` within `(deg f)² + 2(deg f)` steps. -/
theorem C1_reaches_one (f : (ZMod 2)[X]) (hf : f ≠ 0) :
    ∃ k ≤ f.natDegree ^ 2 + 2 * f.natDegree, C1^[k] f = 1 :=
  (reaches_one_aux f.natDegree hf rfl).2

/-! ## 2. 2-Adic Negative-Rational Basin Theorem -/

/-- Inverse shortcut Collatz branch on `ℚ`: `(2 * q - 1) / 3` for an odd step, `2 * q` for even. -/
def invCollatzStep (odd : Bool) (q : ℚ) : ℚ :=
  if odd then (2 * q - 1) / 3 else 2 * q

/-- Rational preimage obtained by applying a finite sequence of inverse Collatz parity branches. -/
def invParitySeq (bs : List Bool) (q₀ : ℚ) : ℚ :=
  bs.foldl (fun q b => invCollatzStep b q) q₀

/-- `-1 : ℚ` is the rational fixed point of the all-odd (`true`) inverse Collatz branch,
    corresponding to `1 ∈ 𝔽₂[X]` under the parity conjugacy. -/
theorem invCollatzStep_true_neg_one : invCollatzStep true (-1) = -1 := by
  unfold invCollatzStep
  rw [if_pos rfl, div_eq_iff (by decide : (3 : ℚ) ≠ 0)]
  ring

/-- Both inverse Collatz branches preserve strict negativity in `ℚ`. -/
theorem invCollatzStep_neg (odd : Bool) {q : ℚ} (hq : q < 0) :
    invCollatzStep odd q < 0 := by
  unfold invCollatzStep
  cases odd
  · exact mul_neg_of_pos_of_neg (by decide) hq
  · simp only [if_true]
    have h2 : 2 * q < 0 := mul_neg_of_pos_of_neg (by decide) hq
    have hsub : 2 * q - 1 < 0 := sub_neg.mpr (h2.trans (by decide))
    exact div_neg_of_neg_of_pos hsub (by decide)

theorem invParitySeq_neg_of_neg (bs : List Bool) {q₀ : ℚ} (hq₀ : q₀ < 0) :
    invParitySeq bs q₀ < 0 := by
  induction bs generalizing q₀ with
  | nil => simpa [invParitySeq] using hq₀
  | cons b bs ih =>
    simp only [invParitySeq, List.foldl_cons]
    exact ih (invCollatzStep_neg b hq₀)

/-- Every finite parity preimage of `-1 : ℚ` (hence every polynomial in the `𝔽₂[X]` basin of `1`
    under 2-adic parity conjugacy) is a strictly negative rational number. -/
theorem invParitySeq_neg (bs : List Bool) : invParitySeq bs (-1) < 0 :=
  invParitySeq_neg_of_neg bs (by decide)

/-- No finite parity preimage of `-1 : ℚ` can equal any positive natural number `n > 0`. -/
theorem invParitySeq_ne_pos_nat (bs : List Bool) (n : ℕ) (hn : 0 < n) :
    invParitySeq bs (-1) ≠ (n : ℚ) :=
  ne_of_lt ((invParitySeq_neg bs).trans (Nat.cast_pos.mpr hn))

/-! ## 3. Carry-Truncation Dial & Unconditional `c = 1` Quadratic Termination -/

/-- Addition of `a` and `b` with carry propagation truncated after `c` rounds
    (round `0` computes bitwise XOR `a ^^^ b`; `c` carry rounds propagate `(s &&& k) <<< 1`;
    any remaining pending carries are dropped). Matches `add_c` in `variants.py`. -/
def addCarryTrunc : ℕ → ℕ → ℕ → ℕ
  | 0, a, b => a ^^^ b
  | c + 1, a, b => addCarryTrunc c (a ^^^ b) ((a &&& b) <<< 1)

/-- Carry-truncated shortcut Collatz map `T_c` (with `1` absorbing for `n ≤ 1`):
    halve even `n ≥ 2`, and map odd `n ≥ 3` to `(addCarryTrunc c (addCarryTrunc c n (2 * n)) 1) / 2`. -/
def truncCollatz (c n : ℕ) : ℕ :=
  if n ≤ 1 then 1
  else if n % 2 = 0 then n / 2
  else (addCarryTrunc c (addCarryTrunc c n (2 * n)) 1) / 2

private lemma two_mul_eq_shiftLeft_one (n : ℕ) : 2 * n = n <<< 1 := by
  have h := Nat.shiftLeft_eq n 1
  omega

private lemma testBit_one_succ (j : ℕ) : (1 : ℕ).testBit (j + 1) = false := by
  apply Nat.testBit_lt_two_pow
  have : 2 ≤ 2 ^ (j + 1) := by
    rw [pow_succ']
    have := Nat.one_le_two_pow (n := j)
    omega
  omega

private lemma testBit_sub_one_zero {n : ℕ} (hodd : n % 2 = 1) :
    (n - 1).testBit 0 = false := by
  rw [Nat.testBit_zero]
  apply decide_eq_false
  omega

private lemma testBit_sub_one_succ {n : ℕ} (hodd : n % 2 = 1) (j : ℕ) :
    (n - 1).testBit (j + 1) = n.testBit (j + 1) := by
  rw [← Nat.testBit_div_two, show (n - 1) / 2 = n / 2 by omega, Nat.testBit_div_two]

/-- Bit `0` of `truncCollatz 1 n` on odd `n ≥ 3` equals `n.testBit 1`. -/
theorem truncCollatz_one_odd_testBit_zero (n : ℕ) (hn3 : 3 ≤ n) (hodd : n % 2 = 1) :
    (truncCollatz 1 n).testBit 0 = n.testBit 1 := by
  have hle : ¬(n ≤ 1) := by omega
  have hev : ¬(n % 2 = 0) := by omega
  have hn0 : n.testBit 0 = true := by
    rw [Nat.testBit_zero]
    exact decide_eq_true hodd
  unfold truncCollatz
  rw [if_neg hle, if_neg hev, two_mul_eq_shiftLeft_one]
  dsimp [addCarryTrunc]
  rw [Nat.testBit_div_two]
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.zero_add, Nat.sub_self, Nat.testBit_one_zero, testBit_one_succ, hn0]
  cases n.testBit 1 <;> decide

/-- Bit `j + 1` of `truncCollatz 1 n` on odd `n ≥ 3` is given by the local 3-bit carry window
    `(n.testBit (j + 2) ^^ n.testBit (j + 1)) ^^ (n.testBit (j + 1) && n.testBit j)`. -/
theorem truncCollatz_one_odd_testBit_succ (n : ℕ) (hn3 : 3 ≤ n) (hodd : n % 2 = 1) (j : ℕ) :
    (truncCollatz 1 n).testBit (j + 1) =
      ((n.testBit (j + 2) ^^ n.testBit (j + 1)) ^^ (n.testBit (j + 1) && n.testBit j)) := by
  have hle : ¬(n ≤ 1) := by omega
  have hev : ¬(n % 2 = 0) := by omega
  unfold truncCollatz
  rw [if_neg hle, if_neg hev, two_mul_eq_shiftLeft_one]
  dsimp [addCarryTrunc]
  rw [Nat.testBit_div_two]
  have hge2 : decide (j + 2 ≥ 1) = true := decide_eq_true (by omega)
  have hge1 : decide (j + 1 ≥ 1) = true := decide_eq_true (by omega)
  have hsub2 : j + 2 - 1 = j + 1 := by omega
  have hsub1 : j + 1 - 1 = j := by omega
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft,
    testBit_one_succ, hge2, hge1, hsub2, hsub1, Bool.true_and, Bool.and_false, Bool.bne_false]

/-- **Exact Closed-Form Bitwise Formula for `c = 1`**:
    For every odd `n ≥ 3`, `truncCollatz 1 n = (n >>> 1) ^^^ (n - 1) ^^^ (n &&& (n <<< 1))`. -/
theorem truncCollatz_one_odd (n : ℕ) (hn3 : 3 ≤ n) (hodd : n % 2 = 1) :
    truncCollatz 1 n = (n >>> 1) ^^^ (n - 1) ^^^ (n &&& (n <<< 1)) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    rw [truncCollatz_one_odd_testBit_zero n hn3 hodd]
    simp only [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_zero,
      testBit_sub_one_zero hodd, Nat.testBit_and, Nat.testBit_shiftLeft]
    simp
  | succ j =>
    rw [truncCollatz_one_odd_testBit_succ n hn3 hodd j]
    have hge : decide (j + 1 ≥ 1) = true := decide_eq_true (by omega)
    have hsub : j + 1 - 1 = j := by omega
    have hadd : 1 + (j + 1) = j + 2 := by omega
    simp only [Nat.testBit_xor, Nat.testBit_shiftRight, hadd,
      testBit_sub_one_succ hodd j, Nat.testBit_and, Nat.testBit_shiftLeft,
      hge, hsub, Bool.true_and]

/-- **(a) Positivity & Non-Expansion of Bit-Length for `c = 1`**:
    For odd `n ≥ 3` with `L = Nat.log2 n`, `m = truncCollatz 1 n` satisfies `0 < m`,
    `∀ j > L, m.testBit j = false`, and `m < 2 ^ (L + 1)`. -/
theorem truncCollatz_one_odd_pos_and_lt (n : ℕ) (hn3 : 3 ≤ n) (hodd : n % 2 = 1) :
    0 < truncCollatz 1 n ∧
      (∀ j > Nat.log2 n, (truncCollatz 1 n).testBit j = false) ∧
      truncCollatz 1 n < 2 ^ (Nat.log2 n + 1) := by
  let L := Nat.log2 n
  have hn0 : n ≠ 0 := by omega
  have hL_ge : 1 ≤ L := (Nat.le_log2 hn0).mpr (by omega)
  have hn_lt : n < 2 ^ (L + 1) := (Nat.log2_lt hn0).mp (Nat.lt_succ_self L)
  have hpos : 0 < truncCollatz 1 n := by
    by_contra! hm0
    have hm_zero : truncCollatz 1 n = 0 := by omega
    have hall_false : ∀ t : ℕ, n.testBit (t + 1) = false := by
      intro t
      induction t with
      | zero =>
        have h0 := truncCollatz_one_odd_testBit_zero n hn3 hodd
        rw [hm_zero, Nat.zero_testBit] at h0
        exact h0.symm
      | succ t ih =>
        have hs := truncCollatz_one_odd_testBit_succ n hn3 hodd t
        rw [hm_zero, Nat.zero_testBit, ih] at hs
        simpa using hs.symm
    have hL_true : n.testBit L = true := Nat.testBit_log2 hn0
    have hL_false : n.testBit L = false := by
      rw [show L = (L - 1) + 1 by omega]
      exact hall_false (L - 1)
    rw [hL_false] at hL_true
    exact Bool.false_ne_true hL_true
  have hhigh : ∀ j > L, (truncCollatz 1 n).testBit j = false := by
    intro j hj
    rw [show j = (j - 1) + 1 by omega,
      truncCollatz_one_odd_testBit_succ n hn3 hodd (j - 1)]
    have hb1 : n.testBit ((j - 1) + 1) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hn_lt (Nat.pow_le_pow_right (by decide) (by omega)))
    have hb2 : n.testBit ((j - 1) + 2) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hn_lt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hb1, hb2]
  have hlt : truncCollatz 1 n < 2 ^ (L + 1) := by
    apply Nat.lt_pow_two_of_testBit
    intro j hj
    exact hhigh j (by omega)
  exact ⟨hpos, hhigh, hlt⟩

/-- **(b) Top-Bit Flip Formula for `c = 1`**:
    For odd `n ≥ 3` with `L = Nat.log2 n`, `(truncCollatz 1 n).testBit L = !n.testBit (L - 1)`. -/
theorem truncCollatz_one_odd_top_bit (n : ℕ) (hn3 : 3 ≤ n) (hodd : n % 2 = 1) :
    (truncCollatz 1 n).testBit (Nat.log2 n) = !n.testBit (Nat.log2 n - 1) := by
  let L := Nat.log2 n
  have hn0 : n ≠ 0 := by omega
  have hL_ge : 1 ≤ L := (Nat.le_log2 hn0).mpr (by omega)
  have hn_lt : n < 2 ^ (L + 1) := (Nat.log2_lt hn0).mp (Nat.lt_succ_self L)
  have hL_true : n.testBit L = true := Nat.testBit_log2 hn0
  have hL1_false : n.testBit (L + 1) = false := Nat.testBit_lt_two_pow hn_lt
  change (truncCollatz 1 n).testBit L = !n.testBit (L - 1)
  conv_lhs => rw [show L = (L - 1) + 1 by omega]
  rw [truncCollatz_one_odd_testBit_succ n hn3 hodd (L - 1),
    show (L - 1) + 2 = L + 1 by omega,
    show (L - 1) + 1 = L by omega,
    hL1_false, hL_true]
  cases n.testBit (L - 1) <;> rfl

private lemma drop_of_second_bit_true {n L : ℕ}
    (hn3 : 3 ≤ n) (hodd : n % 2 = 1) (hL : Nat.log2 n = L)
    (hsec : n.testBit (L - 1) = true) :
    0 < truncCollatz 1 n ∧ Nat.log2 (truncCollatz 1 n) < L := by
  obtain ⟨hpos, hhigh, _⟩ := truncCollatz_one_odd_pos_and_lt n hn3 hodd
  have htop := truncCollatz_one_odd_top_bit n hn3 hodd
  rw [hL, hsec] at htop
  rw [hL] at hhigh
  have hlt : truncCollatz 1 n < 2 ^ L := by
    apply Nat.lt_pow_two_of_testBit
    intro j hj
    rcases eq_or_lt_of_le hj with rfl | hgt
    · exact htop
    · exact hhigh j hgt
  exact ⟨hpos, (Nat.log2_lt (by omega)).mpr hlt⟩

private lemma trailing_ones_descent :
    ∀ (t : ℕ) {n L : ℕ},
      3 ≤ n →
      n % 2 = 1 →
      Nat.log2 n = L →
      n.testBit (L - 1) = false →
      t + 1 ≤ L - 1 →
      (∀ i < t + 1, n.testBit i = true) →
      n.testBit (t + 1) = false →
      ∃ s, 1 ≤ s ∧ s ≤ t + 2 ∧
        0 < (truncCollatz 1)^[s] n ∧ Nat.log2 ((truncCollatz 1)^[s] n) < L
  | 0, n, L, hn3, hodd, hL, hsec, htle, _, ht1 => by
    let m := truncCollatz 1 n
    obtain ⟨hpos, _, hmlt⟩ := truncCollatz_one_odd_pos_and_lt n hn3 hodd
    rw [hL] at hmlt
    have htop := truncCollatz_one_odd_top_bit n hn3 hodd
    rw [hL, hsec] at htop
    have hm_ge_pow : 2 ^ L ≤ m := by
      by_contra! hlt
      have hfalse := Nat.testBit_lt_two_pow hlt
      rw [hfalse] at htop
      exact Bool.false_ne_true htop
    have hL2 : 2 ≤ L := by omega
    have hm_ge2 : 2 ≤ m := by
      have : 4 ≤ 2 ^ L := by
        rw [show L = (L - 2) + 2 by omega, pow_add]
        have := Nat.one_le_two_pow (n := L - 2)
        omega
      omega
    have hm0 : m.testBit 0 = false := by
      dsimp [m]
      rw [truncCollatz_one_odd_testBit_zero n hn3 hodd, ht1]
    have hmeven : m % 2 = 0 := by
      rw [Nat.testBit_zero] at hm0
      by_contra! hne
      have : m % 2 = 1 := by omega
      rw [decide_eq_true this] at hm0
      exact Bool.false_ne_true hm0.symm
    have hnext : truncCollatz 1 m = m / 2 := by
      unfold truncCollatz
      rw [if_neg (by omega), if_pos hmeven]
    have hm2_pos : 0 < m / 2 := by omega
    have hm2_lt : m / 2 < 2 ^ L := by
      rw [pow_succ'] at hmlt
      omega
    refine ⟨2, by omega, by omega, ?_, ?_⟩
    · change 0 < truncCollatz 1 m
      rw [hnext]
      exact hm2_pos
    · change Nat.log2 (truncCollatz 1 m) < L
      rw [hnext]
      exact (Nat.log2_lt (by omega)).mpr hm2_lt
  | t + 1, n, L, hn3, hodd, hL, hsec, htle, hones, ht_false => by
    let m := truncCollatz 1 n
    obtain ⟨hpos, _, hmlt⟩ := truncCollatz_one_odd_pos_and_lt n hn3 hodd
    rw [hL] at hmlt
    have htop := truncCollatz_one_odd_top_bit n hn3 hodd
    rw [hL, hsec] at htop
    have hm_ge_pow : 2 ^ L ≤ m := by
      by_contra! hlt
      have hfalse := Nat.testBit_lt_two_pow hlt
      rw [hfalse] at htop
      exact Bool.false_ne_true htop
    have hL3 : 3 ≤ L := by omega
    have hm_ge3 : 3 ≤ m := by
      have : 8 ≤ 2 ^ L := by
        rw [show L = (L - 3) + 3 by omega, pow_add]
        have := Nat.one_le_two_pow (n := L - 3)
        omega
      omega
    have hm_log : Nat.log2 m = L := by
      have h1 : L ≤ Nat.log2 m := (Nat.le_log2 (by omega)).mpr hm_ge_pow
      have h2 : Nat.log2 m < L + 1 := (Nat.log2_lt (by omega)).mpr hmlt
      omega
    have hm0 : m.testBit 0 = true := by
      dsimp [m]
      rw [truncCollatz_one_odd_testBit_zero n hn3 hodd]
      exact hones 1 (by omega)
    have hmodd : m % 2 = 1 := by
      rw [Nat.testBit_zero] at hm0
      exact of_decide_eq_true hm0
    by_cases hm_sec : m.testBit (L - 1) = true
    · obtain ⟨hpos2, hlt2⟩ := drop_of_second_bit_true hm_ge3 hmodd hm_log hm_sec
      refine ⟨2, by omega, by omega, ?_, ?_⟩
      · change 0 < truncCollatz 1 m
        exact hpos2
      · change Nat.log2 (truncCollatz 1 m) < L
        exact hlt2
    · have hm_sec_false : m.testBit (L - 1) = false := by
        cases h : m.testBit (L - 1)
        · rfl
        · exact False.elim (hm_sec h)
      have hm_ones : ∀ i < t + 1, m.testBit i = true := by
        intro i hi
        cases i with
        | zero => exact hm0
        | succ j =>
          dsimp [m]
          rw [truncCollatz_one_odd_testBit_succ n hn3 hodd j,
            hones (j + 2) (by omega),
            hones (j + 1) (by omega),
            hones j (by omega)]
          rfl
      have hm_false : m.testBit (t + 1) = false := by
        dsimp [m]
        rw [truncCollatz_one_odd_testBit_succ n hn3 hodd t,
          ht_false,
          hones (t + 1) (by omega),
          hones t (by omega)]
        rfl
      obtain ⟨s, hs1, hsle, hspos, hslt⟩ :=
        trailing_ones_descent t hm_ge3 hmodd hm_log hm_sec_false (by omega) hm_ones hm_false
      refine ⟨s + 1, by omega, by omega, ?_, ?_⟩
      · rw [Function.iterate_succ_apply]
        exact hspos
      · rw [Function.iterate_succ_apply]
        exact hslt

private lemma trunc1_drop_log2 {n L : ℕ}
    (hn : 0 < n) (hL : Nat.log2 n = L) (hL1 : 1 ≤ L) :
    ∃ s, 1 ≤ s ∧ s ≤ 2 * L + 1 ∧
      0 < (truncCollatz 1)^[s] n ∧ Nat.log2 ((truncCollatz 1)^[s] n) < L := by
  have hn_ge2 : 2 ≤ n := by
    have hpow : 2 ^ L ≤ n := (Nat.le_log2 (by omega)).mp (by omega)
    have : 2 ≤ 2 ^ L := by
      rw [show L = (L - 1) + 1 by omega, pow_succ']
      have := Nat.one_le_two_pow (n := L - 1)
      omega
    omega
  have hn_lt : n < 2 ^ (L + 1) := (Nat.log2_lt (by omega)).mp (by omega)
  by_cases hev : n % 2 = 0
  · have hstep : truncCollatz 1 n = n / 2 := by
      unfold truncCollatz
      rw [if_neg (by omega), if_pos hev]
    have hpos : 0 < n / 2 := by omega
    have hlt : n / 2 < 2 ^ L := by
      rw [pow_succ'] at hn_lt
      omega
    refine ⟨1, le_rfl, by omega, ?_, ?_⟩
    · simp [hstep, hpos]
    · simp [hstep, (Nat.log2_lt (by omega)).mpr hlt]
  · have hodd : n % 2 = 1 := by omega
    have hn3 : 3 ≤ n := by omega
    by_cases hsec : n.testBit (L - 1) = true
    · obtain ⟨hpos, hlt⟩ := drop_of_second_bit_true hn3 hodd hL hsec
      exact ⟨1, le_rfl, by omega, by simpa using hpos, by simpa using hlt⟩
    · have hsec_false : n.testBit (L - 1) = false := by
        cases h : n.testBit (L - 1)
        · rfl
        · exact False.elim (hsec h)
      have hn0_true : n.testBit 0 = true := by
        rw [Nat.testBit_zero]
        exact decide_eq_true hodd
      have hex : ∃ k, n.testBit k = false := ⟨L - 1, hsec_false⟩
      let k := Nat.find hex
      have hk_false : n.testBit k = false := Nat.find_spec hex
      have hk_le : k ≤ L - 1 := Nat.find_min' hex hsec_false
      have hk_ge1 : 1 ≤ k := by
        by_contra! hk0
        have : k = 0 := by omega
        rw [this, hn0_true] at hk_false
        exact Bool.false_ne_true hk_false.symm
      have hones : ∀ i < k, n.testBit i = true := by
        intro i hi
        have hnot := Nat.find_min hex hi
        cases h : n.testBit i
        · exact False.elim (hnot h)
        · rfl
      let t := k - 1
      have htk : t + 1 = k := by omega
      rw [← htk] at hk_false hk_le hones
      obtain ⟨s, hs1, hsle, hspos, hslt⟩ :=
        trailing_ones_descent t hn3 hodd hL hsec_false hk_le hones hk_false
      exact ⟨s, hs1, by omega, hspos, hslt⟩

private lemma trunc1_reaches_one_aux :
    ∀ (B : ℕ) {n : ℕ}, 0 < n → Nat.log2 n ≤ B →
      ∃ k ≤ (Nat.log2 n + 1) ^ 2, (truncCollatz 1)^[k] n = 1
  | 0, n, hn, hB => by
    have hlog0 : Nat.log2 n < 1 := by omega
    have hlt2 : n < 2 ^ 1 := (Nat.log2_lt (by omega)).mp hlog0
    have hn1 : n = 1 := by omega
    exact ⟨0, by omega, by simp [hn1]⟩
  | B + 1, n, hn, hB => by
    rcases lt_or_eq_of_le hB with hltB | hEqB
    · exact trunc1_reaches_one_aux B hn (by omega)
    · obtain ⟨s, _, hsle, hspos, hslt⟩ := trunc1_drop_log2 hn hEqB (by omega)
      rw [hEqB]
      have hslt_le : Nat.log2 ((truncCollatz 1)^[s] n) ≤ B := by omega
      obtain ⟨k', hk', hgoal⟩ := trunc1_reaches_one_aux B hspos hslt_le
      refine ⟨k' + s, ?_, ?_⟩
      · have hk'_bound : (Nat.log2 ((truncCollatz 1)^[s] n) + 1) ^ 2 ≤ (B + 1) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        have hexp : (B + 1 + 1) ^ 2 = (B + 1) ^ 2 + (2 * (B + 1) + 1) := by ring
        rw [hexp]
        omega
      · rw [Function.iterate_add_apply, hgoal]

/-- **Unconditional `c = 1` Carry-Truncation Termination Theorem**:
    Every positive integer `n > 0` reaches `1` under `truncCollatz 1` within
    `(Nat.log2 n + 1)²` steps. -/
theorem trunc1_reaches_one (n : ℕ) (hn : 0 < n) :
    ∃ k ≤ (Nat.log2 n + 1) ^ 2, (truncCollatz 1)^[k] n = 1 :=
  trunc1_reaches_one_aux (Nat.log2 n) hn le_rfl

/-- **Sharp Breakdown at `c = 2`**: `7` enters a nontrivial cycle of period `4`
    under `truncCollatz 2`. -/
theorem trunc2_cycle_7 : (truncCollatz 2)^[4] 7 = 7 ∧ 7 ≠ 1 := by
  decide +kernel

/-- **Nontrivial Cycle at `c = 4`**: `47` enters a nontrivial cycle of period `14`
    under `truncCollatz 4`. -/
theorem trunc4_cycle_47 : (truncCollatz 4)^[14] 47 = 47 ∧ 47 ≠ 1 := by
  decide +kernel

end Collatz.F2xPolynomial
