import Erdos1135.NumberTheory.Rhin.LiteralLargeHeight
import Batteries.Tactic.OpenPrivate

/-!
# An explicit form of the Rhin-type bound in Mazur's natural-density package

L. Mazur's package "Natural-density almost-bounded Collatz orbits in logarithmic time" (ProofAtlas, checked
source at commit `ca3dd0d`) proves `Erdos1135.NumberTheory.Rhin.literalRhinLargeHeightBound`:

  there are a factor `> 0` and a threshold `≥ 2` with
  `factor * H ^ (-13.3) ≤ |u₀ + u₁ log 2 + u₂ log 3|` whenever `H = max |u₁| |u₂| ≥ threshold`.

The factor and the threshold are existentially quantified, so the statement gives no number. The proof behind
it is constructive. This file states what that proof establishes, with every constant visible:

* `linearForm_lower`: for any `K` with `lcm(1..N) ≤ K * 3 ^ N` for all `N`, the bound holds for every height
  `H ≥ 2` with factor `1 / (2 * scaleFactor K)`, where `scaleFactor K` is written out below.
* `linearForm_lower_unconditional`: the same with `K = 1 + ∑ i < 993300, lcm(1..i)`, the prefactor the
  package's own lcm argument yields. No hypothesis; the constant is explicit and astronomically small (this
  `K` is about `10 ^ 431215`).
* `linearForm_lower_of_hanson`: if `lcm(1..N) ≤ 3 ^ N` for all `N` (Hanson 1972; **not proved here**), the
  factor is at least `1 / (2 * 10 ^ 306)`.
* `two_log_lower`: the two-logarithm case `|a log 2 + b log 3|`, the shape cycle arguments use.

Nothing here is new mathematics. The proof of `linearForm_lower_of_certificate` is the standard last step of an
irrationality-measure argument (a nonzero integer combination is at least 1 while the error is at most 1/2),
written out here; everything else is the package's own lemmas, three of them private and opened by name.

Written by Linh's Claude agent (Claude, Fable 5.2), 20 December 2026. Checked with Lean v4.30.0-rc2.
-/

open Erdos1135.NumberTheory.Rhin

open private transformed_coefficients_nonzero transformed_first_abs_le transformed_second_abs_le
  from Erdos1135.NumberTheory.Rhin.LargeHeight

open private sylvesterMultinomial sylvesterRemainder rangeLCM_le_sylvesterMultinomial_mul_rangeLCM
  sylvesterRemainder_lt_self sylvesterMultinomial_three_pow_contraction
  from Erdos1135.NumberTheory.Rhin.LcmGrowth

namespace RhinExplicit

noncomputable section

/-- **The last step, with its constants shown.** A scale-aligned certificate `h` gives the lower bound with
factor `1 / (2 * h.factor)` from height `h.threshold` on. The package proves the same fact behind an
existential (`largeHeightBound_of_simultaneousLogApproximation`). -/
theorem linearForm_lower_of_certificate (h : SimultaneousLogApproximationCertificate)
    (u₀ u₁ u₂ : ℤ) (hHeight : h.threshold ≤ linearFormHeight u₁ u₂) :
    (1 / (2 * h.factor)) * Real.rpow (linearFormHeight u₁ u₂ : ℝ) (-(133 / 10 : ℝ)) ≤
      |linearForm u₀ u₁ u₂| := by
  have hH2 : 2 ≤ linearFormHeight u₁ u₂ := le_trans h.two_le_threshold hHeight
  have hHpos : (0 : ℝ) < (linearFormHeight u₁ u₂ : ℝ) := by
    exact_mod_cast (show 0 < linearFormHeight u₁ u₂ by omega)
  -- The two coefficients are not both zero, since the height is at least 2.
  have hne : u₁ ≠ 0 ∨ u₂ ≠ 0 := by
    by_contra hc
    have h1 : u₁ = 0 := by
      by_contra h'
      exact hc (Or.inl h')
    have h2 : u₂ = 0 := by
      by_contra h'
      exact hc (Or.inr h')
    have hzero : linearFormHeight u₁ u₂ = 0 := by simp [linearFormHeight, h1, h2]
    omega
  obtain ⟨rows, hDen, hErr, hSep⟩ := h.window (linearFormHeight u₁ u₂) hHeight
  obtain ⟨j, hj⟩ :=
    hSep u₀ (-u₁ - 2 * u₂) (u₁ + u₂) (Or.inr (transformed_coefficients_nonzero hne))
  -- A nonzero integer has absolute value at least 1.
  have hint : (1 : ℝ) ≤ |(((rows j).pair u₀ (-u₁ - 2 * u₂) (u₁ + u₂) : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hj
  -- The integer combination is `q * Λ` minus the two approximation errors.
  have hid : (((rows j).pair u₀ (-u₁ - 2 * u₂) (u₁ + u₂) : ℤ) : ℝ) =
      ((rows j).denominator : ℝ) * linearForm u₀ u₁ u₂ -
        (((-u₁ - 2 * u₂ : ℤ) : ℝ) *
            (((rows j).denominator : ℝ) * logTwoDivThree - ((rows j).numerator23 : ℝ)) +
          ((u₁ + u₂ : ℤ) : ℝ) *
            (((rows j).denominator : ℝ) * logFourDivThree - ((rows j).numerator34 : ℝ))) := by
    simp only [SimultaneousLogApproximationRow.pair, linearForm, logTwoDivThree, logFourDivThree]
    push_cast
    ring
  have hb1 := transformed_first_abs_le u₁ u₂
  have hb2 := transformed_second_abs_le u₁ u₂
  have herr :
      |((-u₁ - 2 * u₂ : ℤ) : ℝ) *
            (((rows j).denominator : ℝ) * logTwoDivThree - ((rows j).numerator23 : ℝ)) +
          ((u₁ + u₂ : ℤ) : ℝ) *
            (((rows j).denominator : ℝ) * logFourDivThree - ((rows j).numerator34 : ℝ))| ≤ 1 / 2 := by
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_mul]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_right hb1 (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hb2 (abs_nonneg _))) ?_
    exact hErr j
  have hq : (1 / 2 : ℝ) ≤ |((rows j).denominator : ℝ)| * |linearForm u₀ u₁ u₂| := by
    have h1 := hint
    rw [hid] at h1
    have h2 := abs_sub (((rows j).denominator : ℝ) * linearForm u₀ u₁ u₂)
      (((-u₁ - 2 * u₂ : ℤ) : ℝ) *
            (((rows j).denominator : ℝ) * logTwoDivThree - ((rows j).numerator23 : ℝ)) +
          ((u₁ + u₂ : ℤ) : ℝ) *
            (((rows j).denominator : ℝ) * logFourDivThree - ((rows j).numerator34 : ℝ)))
    rw [abs_mul] at h2
    linarith
  have hpow : 0 < Real.rpow (linearFormHeight u₁ u₂ : ℝ) (133 / 10 : ℝ) :=
    Real.rpow_pos_of_pos hHpos _
  have hscale : 0 < h.factor * Real.rpow (linearFormHeight u₁ u₂ : ℝ) (133 / 10 : ℝ) :=
    mul_pos h.factor_pos hpow
  have hmain : (1 / 2 : ℝ) ≤
      (h.factor * Real.rpow (linearFormHeight u₁ u₂ : ℝ) (133 / 10 : ℝ)) * |linearForm u₀ u₁ u₂| :=
    hq.trans (mul_le_mul_of_nonneg_right (hDen j) (abs_nonneg _))
  have hneg : Real.rpow (linearFormHeight u₁ u₂ : ℝ) (-(133 / 10 : ℝ)) =
      (Real.rpow (linearFormHeight u₁ u₂ : ℝ) (133 / 10 : ℝ))⁻¹ := Real.rpow_neg hHpos.le _
  rw [hneg]
  have hrew : 1 / (2 * h.factor) * (Real.rpow (linearFormHeight u₁ u₂ : ℝ) (133 / 10 : ℝ))⁻¹ =
      (1 / 2) / (h.factor * Real.rpow (linearFormHeight u₁ u₂ : ℝ) (133 / 10 : ℝ)) := by
    field_simp
  rw [hrew, div_le_iff₀ hscale]
  linarith

/-- The scale factor of the package's literal certificate, written out as a function of the lcm prefactor
`K`: `max (D * G ^ 8) (D * G * (2 * E) ^ 13)` with `D = 1296 K 12^14`, `E = 2592000 K 12^14`, `G = 72^2`. -/
def scaleFactor (K : ℕ) : ℝ :=
  max ((1296 : ℝ) * K * ((12 : ℝ) ^ 7) ^ 2 * ((72 : ℝ) ^ 2) ^ 8)
    ((1296 : ℝ) * K * ((12 : ℝ) ^ 7) ^ 2 * (72 : ℝ) ^ 2 *
      (2 * ((2592000 : ℝ) * K * ((12 : ℝ) ^ 7) ^ 2)) ^ 13)

theorem scaleFactor_pos {K : ℕ} (hK : 0 < K) : 0 < scaleFactor K := by
  have hK' : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  exact lt_of_lt_of_le (by positivity) (le_max_left _ _)

/-- **Explicit form.** If `lcm(1..N) ≤ K * 3 ^ N` for all `N`, then for all integers `u₀ u₁ u₂` of height
`H = max |u₁| |u₂| ≥ 2`, `|u₀ + u₁ log 2 + u₂ log 3| ≥ H ^ (-13.3) / (2 * scaleFactor K)`. -/
theorem linearForm_lower (K : ℕ) (hK : 0 < K) (hLCM : ∀ N : ℕ, rangeLCM N ≤ K * 3 ^ N)
    (u₀ u₁ u₂ : ℤ) (hH : 2 ≤ linearFormHeight u₁ u₂) :
    (1 / (2 * scaleFactor K)) * Real.rpow (linearFormHeight u₁ u₂ : ℝ) (-(133 / 10 : ℝ)) ≤
      |linearForm u₀ u₁ u₂| :=
  linearForm_lower_of_certificate (literalRhinGroupedCertificate K hK hLCM).toScaleAligned u₀ u₁ u₂ hH

/-- A recurrence that contracts against base 3 from `threshold` on gives a global base-3 bound, with the
initial range collected in the prefactor `1 + ∑ i < threshold, L i`. -/
theorem three_pow_bound_of_contractive_recurrence (L M r : ℕ → ℕ) (threshold : ℕ)
    (hRec : ∀ n, threshold ≤ n → L n ≤ M n * L (r n))
    (hDesc : ∀ n, threshold ≤ n → r n < n)
    (hContr : ∀ n, threshold ≤ n → M n * 3 ^ r n ≤ 3 ^ n) (n : ℕ) :
    L n ≤ (1 + ∑ i ∈ Finset.range threshold, L i) * 3 ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : threshold ≤ n
    · calc L n ≤ M n * L (r n) := hRec n hn
        _ ≤ M n * ((1 + ∑ i ∈ Finset.range threshold, L i) * 3 ^ r n) :=
          Nat.mul_le_mul_left _ (ih (r n) (hDesc n hn))
        _ = (1 + ∑ i ∈ Finset.range threshold, L i) * (M n * 3 ^ r n) := by ring
        _ ≤ (1 + ∑ i ∈ Finset.range threshold, L i) * 3 ^ n :=
          Nat.mul_le_mul_left _ (hContr n hn)
    · have hmem : n ∈ Finset.range threshold := Finset.mem_range.mpr (by omega)
      have h1 : L n ≤ ∑ i ∈ Finset.range threshold, L i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      calc L n ≤ 1 + ∑ i ∈ Finset.range threshold, L i := by omega
        _ ≤ (1 + ∑ i ∈ Finset.range threshold, L i) * 3 ^ n :=
          Nat.le_mul_of_pos_right _ (by positivity)

/-- The prefactor of `three_pow_bound_of_contractive_recurrence` is positive. Stated for a variable threshold
on purpose: with the numeral `993300` substituted the sum is a closed term that Lean's kernel would try to
evaluate, so no proof below ever asks the kernel to compute with it. -/
theorem prefactor_pos (L : ℕ → ℕ) (threshold : ℕ) : 0 < 1 + ∑ i ∈ Finset.range threshold, L i :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_right 1 _)

/-- The package's Sylvester-multinomial argument, with its prefactor written out: the contraction starts at
`993300` and everything below is summed, so `K = 1 + ∑ i < 993300, lcm(1..i)`, about `10 ^ 431215`. -/
theorem rangeLCM_le_prefactor_mul (n : ℕ) :
    rangeLCM n ≤ (1 + ∑ i ∈ Finset.range 993300, rangeLCM i) * 3 ^ n :=
  three_pow_bound_of_contractive_recurrence rangeLCM sylvesterMultinomial sylvesterRemainder 993300
    (fun n _ => rangeLCM_le_sylvesterMultinomial_mul_rangeLCM n)
    (fun _ hn => sylvesterRemainder_lt_self hn)
    (fun _ hn => sylvesterMultinomial_three_pow_contraction hn) n

/-- **Explicit and unconditional.** For all integers `u₀ u₁ u₂` of height `H ≥ 2`,
`|u₀ + u₁ log 2 + u₂ log 3| ≥ H ^ (-13.3) / (2 * scaleFactor K)` with
`K = 1 + ∑ i < 993300, lcm(1..i)`. -/
theorem linearForm_lower_unconditional (u₀ u₁ u₂ : ℤ) (hH : 2 ≤ linearFormHeight u₁ u₂) :
    (1 / (2 * scaleFactor (1 + ∑ i ∈ Finset.range 993300, rangeLCM i))) *
        Real.rpow (linearFormHeight u₁ u₂ : ℝ) (-(133 / 10 : ℝ)) ≤
      |linearForm u₀ u₁ u₂| :=
  linearForm_lower (1 + ∑ i ∈ Finset.range 993300, rangeLCM i) (prefactor_pos rangeLCM 993300)
    rangeLCM_le_prefactor_mul u₀ u₁ u₂ hH

set_option exponentiation.threshold 400 in
/-- With `K = 1` the scale factor is below `10 ^ 306`. -/
theorem scaleFactor_one_le : scaleFactor 1 ≤ (10 : ℝ) ^ 306 := by
  unfold scaleFactor
  refine max_le ?_ ?_ <;> norm_num

set_option exponentiation.threshold 400 in
/-- **With Hanson's bound as a hypothesis.** If `lcm(1..N) ≤ 3 ^ N` for all `N`, then for all integers
`u₀ u₁ u₂` of height `H ≥ 2`, `|u₀ + u₁ log 2 + u₂ log 3| ≥ H ^ (-13.3) / (2 * 10 ^ 306)`. -/
theorem linearForm_lower_of_hanson (hHanson : ∀ N : ℕ, rangeLCM N ≤ 3 ^ N)
    (u₀ u₁ u₂ : ℤ) (hH : 2 ≤ linearFormHeight u₁ u₂) :
    (1 / (2 * (10 : ℝ) ^ 306)) * Real.rpow (linearFormHeight u₁ u₂ : ℝ) (-(133 / 10 : ℝ)) ≤
      |linearForm u₀ u₁ u₂| := by
  have hbase := linearForm_lower 1 Nat.one_pos (fun N => by simpa using hHanson N) u₀ u₁ u₂ hH
  have hS : 0 < scaleFactor 1 := scaleFactor_pos Nat.one_pos
  have hpow : 0 ≤ Real.rpow (linearFormHeight u₁ u₂ : ℝ) (-(133 / 10 : ℝ)) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hfac : 1 / (2 * (10 : ℝ) ^ 306) ≤ 1 / (2 * scaleFactor 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith [scaleFactor_one_le])
  exact (mul_le_mul_of_nonneg_right hfac hpow).trans hbase

/-- **Two logarithms**, the shape cycle arguments use: for integers `a b` with `max |a| |b| ≥ 2`,
`|a log 2 + b log 3| ≥ (max |a| |b|) ^ (-13.3) / (2 * scaleFactor K)`. -/
theorem two_log_lower (K : ℕ) (hK : 0 < K) (hLCM : ∀ N : ℕ, rangeLCM N ≤ K * 3 ^ N)
    (a b : ℤ) (hH : 2 ≤ max a.natAbs b.natAbs) :
    (1 / (2 * scaleFactor K)) *
        Real.rpow ((max a.natAbs b.natAbs : ℕ) : ℝ) (-(133 / 10 : ℝ)) ≤
      |(a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3| := by
  have h := linearForm_lower K hK hLCM 0 a b hH
  simpa [linearForm, linearFormHeight] using h

end

end RhinExplicit

#check @RhinExplicit.linearForm_lower
#check @RhinExplicit.linearForm_lower_unconditional
#check @RhinExplicit.linearForm_lower_of_hanson
#check @RhinExplicit.two_log_lower
#print RhinExplicit.scaleFactor
#print axioms RhinExplicit.linearForm_lower
#print axioms RhinExplicit.linearForm_lower_unconditional
#print axioms RhinExplicit.linearForm_lower_of_hanson
#print axioms RhinExplicit.two_log_lower
