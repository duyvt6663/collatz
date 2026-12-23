import Collatz.TernaryDigits
import Mathlib.Combinatorics.Hall.Finite

/-!
# Finite Obstruction Through Ten Steps at Every Observation Date (`W1841` / `N4530` / `N4529`)

Machine-checked Lean 4 formalization of **`W1841`** (*"A finite obstruction through ten steps at
every observation date"*) and its **`W1826`–`W1841` Hall No-Return Packing Bridge** for open
frontier problems `N4530` / `N4529`:

1. **§1. Unconditional Asymptotic Tail Product & Exact Corrected-Phase Shift (`W1841` §2)**:
   - `tailProduct`, `correctedValue`, and exact multiplicative step recurrence
     `correctedValue (T₁ y) = (3 ^ (y % 2) / 2) * correctedValue y`, yielding
     `2 ^ t * correctedValue (T₁^[t] y) = 3 ^ (oddCount y t) * correctedValue y`.
   - `phase_localization_of_product_bound` (`W1841` Eq. (2)) at every observation date `t : ℕ`.

2. **§2. Exact Rational Interval Propagator & `decide +kernel` Run-Length Certificates (`W1841` §§2, 5)**:
   - GCD-free positive-fraction interval propagator mirroring `allowed(width, d)` and
     `direct(r, factors)` from `check_ten_steps.py`, with general soundness theorem
     `phase_chain_length_le_of_direct`.
   - Kernel-checked certificates for all six rows of `check_ten_steps.py`, including
     `(R = 3781/3200, D = 2 -> 1)`, `(R = 3781/3200, D = 7 -> 2)`, `(R = 3781/3200, D = 10 -> 87)`,
     `(R = 100/81, D = 7 -> 4)`, `(21037/19200, D = 18 -> 6)`, and `(17067/16000, D = 26 -> 62)`.

3. **§3. Unconditional Acyclicity of Unbounded Orbits & 87-Edge Component Certificate (`W1841` §1)**:
   - `UnboundedT₁`, equivalence with unboundedness under `T` and `¬ NoDivergentOrbits`,
     invariance along `T₁`-iterates, `no_positive_return_of_unboundedT₁`, and
     `component_bounded_of_walk_87`.

4. **§4. Finite Variable-Advance Total-Variation & Mean-Delay Inequalities (`W1841` Eqs. (1), (4))**:
   - Site-by-site matched-flow rank inequality `escapeMass ≤ h * (tvExcess + tailMass D)`,
     instantiating all boxed inequalities of `W1841` Eq. (1).
   - DAG maximal-path-stripping mean-delay inequality `mean_delay_lower_bound` (`W1841` Eq. (4))
     and `decide +kernel` block-frequency certificates `(s = 19, m_19 = 3)` and
     `(s = 84, m_84 = 13, s / m_s = 84 / 13)`.

5. **§5. `W1826`–`W1841` Hall No-Return Packing Bridge (`N4530`)**:
   - Set-difference no-return reduction `hall_defect_le_noReturn_packing`.
   - Exact min-max Hall Marriage delay assignment `exists_delay_tvExcess_le_noReturn` and complete
     `N4530` sandwich `escapeMass ≤ 87 * tvExcess ≤ 87 * P(E)`.
-/

namespace Collatz.TenStepObstruction

open Finset Classical
open Collatz.Cycles Collatz.Affine Collatz.TernaryDigits

/-! ## §1. Unconditional Asymptotic Tail Product & Exact Corrected-Phase Shift (`W1841` §2) -/

/-- The asymptotic odd-step correction product `A(y) = sup_{L ≥ 0} oddProduct y L`. -/
noncomputable def tailProduct (y : ℕ) : ℝ :=
  ⨆ L : ℕ, (oddProduct y L : ℝ)

/-- The corrected real trajectory value `F(y) = y * A(y)` (`W1841` §2). -/
noncomputable def correctedValue (y : ℕ) : ℝ :=
  (y : ℝ) * tailProduct y

/-- Membership of `x` in the ternary-periodic input band `⋃_{k ∈ ℤ} [3^k L, (25/24) 3^k L)`. -/
def InTernaryBand (L : ℝ) (x : ℕ) : Prop :=
  ∃ k : ℤ, L * (3 : ℝ) ^ k ≤ (x : ℝ) ∧ (x : ℝ) < (25 / 24 : ℝ) * L * (3 : ℝ) ^ k

/-- Concatenation of `oddProduct` across `a + b` steps along a `T₁`-trajectory. -/
theorem oddProduct_add (x a b : ℕ) :
    oddProduct x (a + b) = oddProduct x a * oddProduct (Collatz.T₁^[a] x) b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, oddProduct_succ, oddProduct_succ, ih, iterate_add']
    ring

/-- Segment products along any future tail `T₁^[t] x` are bounded by prefixes from `x`. -/
theorem oddProduct_iterate_le {x : ℕ} (hx : 0 < x) (t M : ℕ) :
    oddProduct (Collatz.T₁^[t] x) M ≤ oddProduct x (t + M) := by
  rw [oddProduct_add]
  have h1 : (1 : ℚ) ≤ oddProduct x t := one_le_oddProduct hx t
  have h2 : (0 : ℚ) ≤ oddProduct (Collatz.T₁^[t] x) M :=
    le_trans (by norm_num) (one_le_oddProduct (iterate_T₁_pos hx t) M)
  nlinarith

/-- `BddAbove` of `oddProduct` is preserved along forward iterates `T₁^[t] x`. -/
lemma bddAbove_oddProduct_iterate {x : ℕ} (hx : 0 < x)
    (hB : BddAbove (Set.range fun L : ℕ => (oddProduct x L : ℝ))) (t : ℕ) :
    BddAbove (Set.range fun L : ℕ => (oddProduct (Collatz.T₁^[t] x) L : ℝ)) := by
  rcases hB with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  rintro _ ⟨L, rfl⟩
  have hle : (oddProduct (Collatz.T₁^[t] x) L : ℝ) ≤ (oddProduct x (t + L) : ℝ) := by
    exact_mod_cast oddProduct_iterate_le hx t L
  exact le_trans hle (hM ⟨t + L, rfl⟩)

lemma bddAbove_of_forall_oddProduct_le {y : ℕ} {B : ℝ}
    (hB : ∀ L : ℕ, (oddProduct y L : ℝ) ≤ B) :
    BddAbove (Set.range fun L : ℕ => (oddProduct y L : ℝ)) := by
  refine ⟨B, ?_⟩
  rintro _ ⟨L, rfl⟩
  exact hB L

/-- For `y > 0` with `BddAbove`, `1 ≤ tailProduct y`. -/
theorem one_le_tailProduct {y : ℕ} (_hy : 0 < y)
    (hB : BddAbove (Set.range fun L : ℕ => (oddProduct y L : ℝ))) :
    1 ≤ tailProduct y := by
  unfold tailProduct
  have h0 : (oddProduct y 0 : ℝ) = 1 := by simp
  rw [← h0]
  exact le_ciSup hB 0

/-- Two-sided bound `1 ≤ tailProduct y ≤ B` from a uniform finite-segment bound `oddProduct y L ≤ B`. -/
theorem tailProduct_bounds_of_le {y : ℕ} {B : ℝ} (hy : 0 < y)
    (hB : ∀ L : ℕ, (oddProduct y L : ℝ) ≤ B) :
    1 ≤ tailProduct y ∧ tailProduct y ≤ B := by
  have hbdd := bddAbove_of_forall_oddProduct_le hB
  refine ⟨one_le_tailProduct hy hbdd, ?_⟩
  unfold tailProduct
  exact ciSup_le hB

private lemma mul_ciSup_of_pos_bddAbove {c : ℝ} {f : ℕ → ℝ} (hc : 0 < c)
    (hf : BddAbove (Set.range f)) :
    c * (⨆ L : ℕ, f L) = ⨆ L : ℕ, c * f L := by
  rcases hf with ⟨M, hM⟩
  have hf' : BddAbove (Set.range f) := ⟨M, hM⟩
  have hcf : BddAbove (Set.range fun L : ℕ => c * f L) := by
    refine ⟨c * M, ?_⟩
    rintro _ ⟨L, rfl⟩
    exact mul_le_mul_of_nonneg_left (hM ⟨L, rfl⟩) hc.le
  apply le_antisymm
  · have hdiv : (⨆ L : ℕ, f L) ≤ (⨆ L : ℕ, c * f L) / c := by
      refine ciSup_le fun L => ?_
      rw [le_div_iff₀ hc, mul_comm]
      exact le_ciSup hcf L
    rwa [le_div_iff₀ hc, mul_comm] at hdiv
  · refine ciSup_le fun L => ?_
    exact mul_le_mul_of_nonneg_left (le_ciSup hf' L) hc.le

/-- Exact one-step factorization of `tailProduct`: peeling the first step multiplies `tailProduct (T₁ y)`
by `1 + 1 / (3 y)` when `y` is odd and by `1` when `y` is even. -/
theorem tailProduct_step_eq {y : ℕ} (hy : 0 < y)
    (hB : BddAbove (Set.range fun L : ℕ => (oddProduct y L : ℝ))) :
    tailProduct y =
      (if y % 2 = 1 then (1 + 1 / (3 * (y : ℝ))) else 1) * tailProduct (Collatz.T₁ y) := by
  have hB1 : BddAbove (Set.range fun L : ℕ => (oddProduct (Collatz.T₁ y) L : ℝ)) := by
    simpa using bddAbove_oddProduct_iterate hy hB 1
  have hB_shift : BddAbove (Set.range fun L : ℕ => (oddProduct y (L + 1) : ℝ)) := by
    rcases hB with ⟨M, hM⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨L, rfl⟩
    exact hM ⟨L + 1, rfl⟩
  have hsup_shift : tailProduct y = ⨆ L : ℕ, (oddProduct y (L + 1) : ℝ) := by
    unfold tailProduct
    apply le_antisymm
    · refine ciSup_le fun L => ?_
      rcases L with _ | L
      · have hmono : (oddProduct y 0 : ℝ) ≤ (oddProduct y 1 : ℝ) := by
          exact_mod_cast oddProduct_mono hy (Nat.zero_le 1)
        exact le_trans hmono (le_ciSup hB_shift 0)
      · exact le_ciSup hB_shift L
    · refine ciSup_le fun L => le_ciSup hB (L + 1)
  let c : ℝ := if y % 2 = 1 then (1 + 1 / (3 * (y : ℝ))) else 1
  have hc_pos : 0 < c := by
    dsimp [c]
    split_ifs
    · have : (0 : ℝ) < y := by exact_mod_cast hy
      positivity
    · norm_num
  have hterm : ∀ L : ℕ, (oddProduct y (L + 1) : ℝ) = c * (oddProduct (Collatz.T₁ y) L : ℝ) := by
    intro L
    have hadd := oddProduct_add y 1 L
    rw [Nat.add_comm 1 L, Function.iterate_one] at hadd
    have h1 : oddProduct y 1 = if y % 2 = 1 then (1 + 1 / (3 * (y : ℚ))) else 1 := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, oddProduct_succ]
      simp
    rw [hadd, h1]
    push_cast
    dsimp [c]
    split_ifs <;> simp
  rw [hsup_shift]
  simp_rw [hterm]
  exact (mul_ciSup_of_pos_bddAbove hc_pos hB1).symm

/-- **Exact Multiplicative Recurrence on Even Steps (`W1841` §2).** -/
theorem correctedValue_T₁_even {y : ℕ} (hy : 0 < y)
    (hB : BddAbove (Set.range fun L : ℕ => (oddProduct y L : ℝ))) (hev : y % 2 = 0) :
    correctedValue (Collatz.T₁ y) = correctedValue y / 2 := by
  unfold correctedValue
  have hstep := tailProduct_step_eq hy hB
  rw [if_neg (by omega : ¬ y % 2 = 1), one_mul] at hstep
  rw [cast_T₁_even hev, ← hstep]
  ring

/-- **Exact Multiplicative Recurrence on Odd Steps (`W1841` §2).** -/
theorem correctedValue_T₁_odd {y : ℕ} (hy : 0 < y)
    (hB : BddAbove (Set.range fun L : ℕ => (oddProduct y L : ℝ))) (hodd : y % 2 = 1) :
    correctedValue (Collatz.T₁ y) = (3 / 2 : ℝ) * correctedValue y := by
  unfold correctedValue
  have hstep := tailProduct_step_eq hy hB
  rw [if_pos hodd] at hstep
  have hy_ne : (y : ℝ) ≠ 0 := by exact_mod_cast hy.ne'
  rw [cast_T₁_odd hodd, hstep]
  field_simp

/-- **Combined One-Step Corrected Recurrence (`W1841` §2): `F(T₁ y) = 3^{y mod 2} F(y) / 2`.** -/
theorem correctedValue_T₁ {y : ℕ} (hy : 0 < y)
    (hB : BddAbove (Set.range fun L : ℕ => (oddProduct y L : ℝ))) :
    correctedValue (Collatz.T₁ y) = ((3 : ℝ) ^ (y % 2) / 2) * correctedValue y := by
  rcases Nat.mod_two_eq_zero_or_one y with hev | hodd
  · rw [correctedValue_T₁_even hy hB hev, hev]
    ring
  · rw [correctedValue_T₁_odd hy hB hodd, hodd]
    norm_num

/-- **Exact `t`-Step Corrected Identity (`W1841` §2).**
For every `y > 0` with bounded `oddProduct` and every `t : ℕ`,
`2 ^ t * correctedValue (T₁^[t] y) = 3 ^ (oddCount y t) * correctedValue y`. -/
theorem two_pow_mul_correctedValue_iterate {y : ℕ} (hy : 0 < y)
    (hB : BddAbove (Set.range fun L : ℕ => (oddProduct y L : ℝ))) (t : ℕ) :
    (2 : ℝ) ^ t * correctedValue (Collatz.T₁^[t] y) =
      (3 : ℝ) ^ (oddCount y t) * correctedValue y := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep : Collatz.T₁^[t + 1] y = Collatz.T₁ (Collatz.T₁^[t] y) :=
      Function.iterate_succ_apply' Collatz.T₁ t y
    have hyt_pos : 0 < Collatz.T₁^[t] y := iterate_T₁_pos hy t
    have hBt := bddAbove_oddProduct_iterate hy hB t
    rw [hstep, correctedValue_T₁ hyt_pos hBt, oddCount_succ, pow_succ (2 : ℝ) t, pow_add (3 : ℝ)]
    calc
      (2 : ℝ) ^ t * 2 * ((3 : ℝ) ^ (Collatz.T₁^[t] y % 2) / 2 * correctedValue (Collatz.T₁^[t] y))
          = (3 : ℝ) ^ (Collatz.T₁^[t] y % 2) * ((2 : ℝ) ^ t * correctedValue (Collatz.T₁^[t] y)) := by
            ring
      _ = (3 : ℝ) ^ (Collatz.T₁^[t] y % 2) * ((3 : ℝ) ^ oddCount y t * correctedValue y) := by
            rw [ih]
      _ = (3 : ℝ) ^ oddCount y t * (3 : ℝ) ^ (Collatz.T₁^[t] y % 2) * correctedValue y := by
            ring

/-- **Phase Localization at Every Observation Date (`W1841` §2 Eq. (2)).**
If `x > 0` lies in `[3^k L, (25/24) 3^k L)` (`L > 0`) and `∀ M, (oddProduct x M : ℝ) ≤ B`,
then at every observation date `t : ℕ`, `2^t * correctedValue (T₁^[t] x) / L` lies in
`[3^m, ((25/24) * B) * 3^m)` for `m = oddCount x t + k`. -/
theorem phase_localization_of_product_bound {x : ℕ} {L B : ℝ}
    (hx : 0 < x) (hL : 0 < L) (hband : InTernaryBand L x)
    (hB : ∀ M : ℕ, (oddProduct x M : ℝ) ≤ B) (t : ℕ) :
    ∃ m : ℤ,
      (3 : ℝ) ^ m ≤ (2 : ℝ) ^ t * correctedValue (Collatz.T₁^[t] x) / L ∧
      (2 : ℝ) ^ t * correctedValue (Collatz.T₁^[t] x) / L < ((25 / 24 : ℝ) * B) * (3 : ℝ) ^ m := by
  obtain ⟨k, hk_lo, hk_hi⟩ := hband
  obtain ⟨htail_lo, htail_hi⟩ := tailProduct_bounds_of_le hx hB
  have hbdd := bddAbove_of_forall_oddProduct_le hB
  have hxR_pos : (0 : ℝ) < x := by exact_mod_cast hx
  have hB_pos : (0 : ℝ) < B := lt_of_lt_of_le zero_lt_one (le_trans htail_lo htail_hi)
  have hcorr_lo : L * (3 : ℝ) ^ k ≤ correctedValue x := by
    unfold correctedValue
    calc
      L * (3 : ℝ) ^ k = (L * (3 : ℝ) ^ k) * 1 := by ring
      _ ≤ (x : ℝ) * tailProduct x :=
        mul_le_mul hk_lo htail_lo zero_le_one hxR_pos.le
  have hcorr_hi : correctedValue x < ((25 / 24 : ℝ) * B) * (L * (3 : ℝ) ^ k) := by
    unfold correctedValue
    calc
      (x : ℝ) * tailProduct x ≤ (x : ℝ) * B :=
        mul_le_mul_of_nonneg_left htail_hi hxR_pos.le
      _ < ((25 / 24 : ℝ) * L * (3 : ℝ) ^ k) * B :=
        mul_lt_mul_of_pos_right hk_hi hB_pos
      _ = ((25 / 24 : ℝ) * B) * (L * (3 : ℝ) ^ k) := by ring
  let m : ℤ := (oddCount x t : ℤ) + k
  refine ⟨m, ?_, ?_⟩
  · rw [two_pow_mul_correctedValue_iterate hx hbdd t, le_div_iff₀ hL]
    have hm : (3 : ℝ) ^ m * L = (3 : ℝ) ^ oddCount x t * (L * (3 : ℝ) ^ k) := by
      dsimp [m]
      rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast]
      ring
    rw [hm]
    exact mul_le_mul_of_nonneg_left hcorr_lo (by positivity)
  · rw [two_pow_mul_correctedValue_iterate hx hbdd t, div_lt_iff₀ hL]
    have hm : ((25 / 24 : ℝ) * B) * (3 : ℝ) ^ m * L =
        (3 : ℝ) ^ oddCount x t * (((25 / 24 : ℝ) * B) * (L * (3 : ℝ) ^ k)) := by
      dsimp [m]
      rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast]
      ring
    rw [hm]
    exact mul_lt_mul_of_pos_left hcorr_hi (by positivity)

/-- **`W1841` Eq. (2) Phase Localization under `N2622` (`B = 11343 / 10000`, `R = 3781 / 3200`).** -/
theorem phase_localization_N2622 {x : ℕ} {L : ℝ}
    (hx : 0 < x) (hL : 0 < L) (hband : InTernaryBand L x)
    (hB : ∀ M : ℕ, (oddProduct x M : ℝ) ≤ 11343 / 10000) (t : ℕ) :
    ∃ m : ℤ,
      (3 : ℝ) ^ m ≤ (2 : ℝ) ^ t * correctedValue (Collatz.T₁^[t] x) / L ∧
      (2 : ℝ) ^ t * correctedValue (Collatz.T₁^[t] x) / L < (3781 / 3200 : ℝ) * (3 : ℝ) ^ m := by
  obtain ⟨m, hlo, hhi⟩ := phase_localization_of_product_bound hx hL hband hB t
  refine ⟨m, hlo, ?_⟩
  convert hhi using 2
  norm_num

/-- **Phase Localization under `N2630` (`B = 32 / 27`, `R = 100 / 81`).** -/
theorem phase_localization_N2630 {x : ℕ} {L : ℝ}
    (hx : 0 < x) (hL : 0 < L) (hband : InTernaryBand L x)
    (hB : ∀ M : ℕ, (oddProduct x M : ℝ) ≤ 32 / 27) (t : ℕ) :
    ∃ m : ℤ,
      (3 : ℝ) ^ m ≤ (2 : ℝ) ^ t * correctedValue (Collatz.T₁^[t] x) / L ∧
      (2 : ℝ) ^ t * correctedValue (Collatz.T₁^[t] x) / L < (100 / 81 : ℝ) * (3 : ℝ) ^ m := by
  obtain ⟨m, hlo, hhi⟩ := phase_localization_of_product_bound hx hL hband hB t
  refine ⟨m, hlo, ?_⟩
  convert hhi using 2
  norm_num

/-! ## §2. Exact Rational Interval Propagator & `decide +kernel` Run-Length Certificates -/

/-- Unreduced positive fraction `num / den` for fast GCD-free kernel arithmetic in `decide +kernel`. -/
structure PosFrac where
  num : ℕ
  den : ℕ
  deriving DecidableEq, Repr

namespace PosFrac

/-- Interpretation in `ℚ`. -/
def toRat (p : PosFrac) : ℚ := (p.num : ℚ) / (p.den : ℚ)

/-- Interpretation in `ℝ`. -/
noncomputable def toReal (p : PosFrac) : ℝ := (p.num : ℝ) / (p.den : ℝ)

/-- Cross-multiplied strict `<` test. -/
def lt (p q : PosFrac) : Bool := decide (p.num * q.den < q.num * p.den)

/-- Cross-multiplied equality test. -/
def eqFrac (p q : PosFrac) : Bool := decide (p.num * q.den = q.num * p.den)

/-- GCD-free multiplication. -/
def mul (p q : PosFrac) : PosFrac := ⟨p.num * q.num, p.den * q.den⟩

/-- GCD-free division. -/
def divFrac (p q : PosFrac) : PosFrac := ⟨p.num * q.den, p.den * q.num⟩

/-- Maximum of two positive fractions. -/
def maxFrac (p q : PosFrac) : PosFrac := if lt p q then q else p

/-- Minimum of two positive fractions. -/
def minFrac (p q : PosFrac) : PosFrac := if lt p q then p else q

lemma toReal_pos {p : PosFrac} (hnum : 0 < p.num) (hden : 0 < p.den) : 0 < p.toReal := by
  unfold toReal
  have hn : (0 : ℝ) < p.num := by exact_mod_cast hnum
  have hd : (0 : ℝ) < p.den := by exact_mod_cast hden
  exact div_pos hn hd

lemma mul_den_pos {p q : PosFrac} (hp : 0 < p.den) (hq : 0 < q.den) : 0 < (mul p q).den :=
  Nat.mul_pos hp hq

lemma maxFrac_den_pos {p q : PosFrac} (hp : 0 < p.den) (hq : 0 < q.den) :
    0 < (maxFrac p q).den := by
  unfold maxFrac; split_ifs <;> assumption

lemma minFrac_den_pos {p q : PosFrac} (hp : 0 < p.den) (hq : 0 < q.den) :
    0 < (minFrac p q).den := by
  unfold minFrac; split_ifs <;> assumption

lemma toReal_mul (p q : PosFrac) : (mul p q).toReal = p.toReal * q.toReal := by
  unfold toReal mul
  push_cast
  exact (div_mul_div_comm (p.num : ℝ) (p.den : ℝ) (q.num : ℝ) (q.den : ℝ)).symm

lemma lt_iff_toReal_lt {p q : PosFrac} (hp : 0 < p.den) (hq : 0 < q.den) :
    lt p q = true ↔ p.toReal < q.toReal := by
  unfold lt toReal
  rw [decide_eq_true_eq]
  have hpR : (0 : ℝ) < p.den := by exact_mod_cast hp
  have hqR : (0 : ℝ) < q.den := by exact_mod_cast hq
  rw [div_lt_div_iff₀ hpR hqR]
  exact_mod_cast Iff.rfl

lemma eqFrac_iff_toReal_eq {p q : PosFrac} (hp : 0 < p.den) (hq : 0 < q.den) :
    eqFrac p q = true ↔ p.toReal = q.toReal := by
  unfold eqFrac toReal
  rw [decide_eq_true_eq]
  have hpR : (p.den : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hqR : (q.den : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [div_eq_div_iff hpR hqR]
  exact_mod_cast Iff.rfl

lemma toReal_maxFrac {p q : PosFrac} (hp : 0 < p.den) (hq : 0 < q.den) :
    (maxFrac p q).toReal = max p.toReal q.toReal := by
  unfold maxFrac
  by_cases h : lt p q = true
  · rw [if_pos h]
    have hlt := (lt_iff_toReal_lt hp hq).mp h
    exact (max_eq_right hlt.le).symm
  · rw [if_neg h]
    have hnlt : ¬ p.toReal < q.toReal := fun h' => h ((lt_iff_toReal_lt hp hq).mpr h')
    exact (max_eq_left (le_of_not_gt hnlt)).symm

lemma toReal_minFrac {p q : PosFrac} (hp : 0 < p.den) (hq : 0 < q.den) :
    (minFrac p q).toReal = min p.toReal q.toReal := by
  unfold minFrac
  by_cases h : lt p q = true
  · rw [if_pos h]
    have hlt := (lt_iff_toReal_lt hp hq).mp h
    exact (min_eq_left hlt.le).symm
  · rw [if_neg h]
    have hnlt : ¬ p.toReal < q.toReal := fun h' => h ((lt_iff_toReal_lt hp hq).mpr h')
    exact (min_eq_right (le_of_not_gt hnlt)).symm

end PosFrac

/-- Search helper finding the least `k` with `target ≤ 3 ^ k`. -/
def findPowThreeAux (target k : ℕ) : ℕ → ℕ
  | 0 => k
  | fuel + 1 => if target ≤ 3 ^ k then k else findPowThreeAux target (k + 1) fuel

/-- Smallest exponent `k : ℕ` such that `2 ^ j ≤ 3 ^ k` (so `3 ^ k / 2 ^ j ∈ [1, 3)`). -/
def minPowThreeExp (j : ℕ) : ℕ :=
  findPowThreeAux (2 ^ j) 0 j

private lemma findPowThreeAux_spec (target k fuel : ℕ)
    (hlo : k = 0 ∨ 3 ^ (k - 1) < target) (hhi : target ≤ 3 ^ (k + fuel)) :
    let r := findPowThreeAux target k fuel
    (r = 0 ∨ 3 ^ (r - 1) < target) ∧ target ≤ 3 ^ r := by
  induction fuel generalizing k with
  | zero =>
    simp only [findPowThreeAux, Nat.add_zero] at hhi ⊢
    exact ⟨hlo, hhi⟩
  | succ fuel ih =>
    unfold findPowThreeAux
    by_cases hle : target ≤ 3 ^ k
    · rw [if_pos hle]
      exact ⟨hlo, hle⟩
    · rw [if_neg hle]
      have hlt : 3 ^ k < target := Nat.lt_of_not_ge hle
      refine ih (k + 1) (Or.inr (by simpa using hlt)) ?_
      simpa [Nat.add_right_comm, Nat.add_assoc] using hhi

private lemma two_pow_le_three_pow (j : ℕ) : 2 ^ j ≤ 3 ^ j :=
  Nat.pow_le_pow_left (by norm_num) j

lemma minPowThreeExp_spec_pos {j : ℕ} (hj : 1 ≤ j) :
    let r := minPowThreeExp j
    1 ≤ r ∧ 3 ^ (r - 1) < 2 ^ j ∧ 2 ^ j ≤ 3 ^ r := by
  have hspec := findPowThreeAux_spec (2 ^ j) 0 j (Or.inl rfl) (by simpa using two_pow_le_three_pow j)
  change (minPowThreeExp j = 0 ∨ 3 ^ (minPowThreeExp j - 1) < 2 ^ j) ∧
    2 ^ j ≤ 3 ^ minPowThreeExp j at hspec
  have h2 : 2 ≤ 2 ^ j := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num : 0 < 2) hj
  rcases hspec.1 with hr0 | hlt
  · exfalso
    have h3 : 2 ^ j ≤ 1 := by simpa [hr0] using hspec.2
    omega
  · have hr1 : 1 ≤ minPowThreeExp j := by
      by_contra h0
      have hr0 : minPowThreeExp j = 0 := by omega
      have h3 : 2 ^ j ≤ 1 := by simpa [hr0] using hspec.2
      omega
    exact ⟨hr1, hlt, hspec.2⟩

/-- Candidate moves `(j, u)` at lag `j ≥ 1` matching `allowed(width, d)` in `check_ten_steps.py`. -/
def allowedMovesAt (width : PosFrac) (j : ℕ) : List (ℕ × PosFrac) :=
  let r := minPowThreeExp j
  let fHi : PosFrac := ⟨3 ^ r, 2 ^ j⟩
  let fLo : PosFrac := ⟨3 ^ (r - 1), 2 ^ j⟩
  let invW : PosFrac := ⟨width.den, width.num⟩
  let l1 := if PosFrac.lt invW fHi && PosFrac.lt fHi width then [(j, fHi)] else []
  let l2 := if PosFrac.lt invW fLo && PosFrac.lt fLo width then [(j, fLo)] else []
  l1 ++ l2

/-- All allowed `(lag, factor)` transitions for `1 ≤ j ≤ D`, mirroring `allowed(width, d)`. -/
def allowedMoves (width : PosFrac) (D : ℕ) : List (ℕ × PosFrac) :=
  (List.range' 1 D).foldr (fun j acc => allowedMovesAt width j ++ acc) []

/-- Rational presentation of `allowedMoves` (`(lag, factor : ℚ)`). -/
def allowedMovesRat (width : PosFrac) (D : ℕ) : List (ℕ × ℚ) :=
  (allowedMoves width D).map fun (j, f) => (j, f.toRat)

private lemma mem_foldr_append {α β : Type*} (g : α → List β) (xs : List α) (y : β) :
    y ∈ xs.foldr (fun x acc => g x ++ acc) [] ↔ ∃ x ∈ xs, y ∈ g x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, List.mem_append, List.mem_cons, ih]
    constructor
    · rintro (hy | ⟨x', hx', hy⟩)
      · exact ⟨x, Or.inl rfl, hy⟩
      · exact ⟨x', Or.inr hx', hy⟩
    · rintro ⟨x', rfl | hx', hy⟩
      · exact Or.inl hy
      · exact Or.inr ⟨x', hx', hy⟩

lemma allowedMoves_pos {width : PosFrac} {D : ℕ} {p : ℕ × PosFrac}
    (hp : p ∈ allowedMoves width D) : 0 < p.2.num ∧ 0 < p.2.den := by
  unfold allowedMoves at hp
  rw [mem_foldr_append] at hp
  rcases hp with ⟨j, _, hjmem⟩
  unfold allowedMovesAt at hjmem
  dsimp only at hjmem
  rcases List.mem_append.mp hjmem with h1 | h2
  · split_ifs at h1
    · rw [List.mem_singleton] at h1
      subst h1
      exact ⟨pow_pos (by norm_num) _, pow_pos (by norm_num) _⟩
    · cases h1
  · split_ifs at h2
    · rw [List.mem_singleton] at h2
      subst h2
      exact ⟨pow_pos (by norm_num) _, pow_pos (by norm_num) _⟩
    · cases h2

/-- Completeness of `allowedMoves`: for `1 < width ≤ 3` and `1 ≤ d ≤ D`, ANY integer power `3 ^ m`
such that `1 / width < 3 ^ m / 2 ^ d < width` produces a factor in `(allowedMoves width D).map Prod.snd`. -/
lemma exists_mem_allowedMoves_of_zpow_bounds {width : PosFrac} {D d : ℕ} {m : ℤ}
    (hwnum : 0 < width.num) (hwden : 0 < width.den)
    (hw1 : 1 < width.toReal) (hw3 : width.toReal ≤ 3)
    (hd1 : 1 ≤ d) (hdD : d ≤ D)
    (hlo : 1 / width.toReal < (3 : ℝ) ^ m / (2 : ℝ) ^ d)
    (hhi : (3 : ℝ) ^ m / (2 : ℝ) ^ d < width.toReal) :
    ∃ f ∈ (allowedMoves width D).map Prod.snd, f.toReal = (3 : ℝ) ^ m / (2 : ℝ) ^ d := by
  obtain ⟨hr1, h3lo, h3hi⟩ := minPowThreeExp_spec_pos hd1
  let r := minPowThreeExp d
  change 1 ≤ r at hr1
  change 3 ^ (r - 1) < 2 ^ d at h3lo
  change 2 ^ d ≤ 3 ^ r at h3hi
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have h3loR : (3 : ℝ) ^ (r - 1) < (2 : ℝ) ^ d := by exact_mod_cast h3lo
  have h3hiR : (2 : ℝ) ^ d ≤ (3 : ℝ) ^ r := by exact_mod_cast h3hi
  have hm_le : m ≤ (r : ℤ) := by
    by_contra hgt
    have hm1 : (r : ℤ) + 1 ≤ m := by omega
    have hpow : (3 : ℝ) ^ ((r : ℤ) + 1) ≤ (3 : ℝ) ^ m :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hm1
    rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast] at hpow
    have hge3 : (3 : ℝ) ≤ (3 : ℝ) ^ m / (2 : ℝ) ^ d := by
      rw [le_div_iff₀ h2d_pos]
      nlinarith
    linarith
  have hm_ge : (r : ℤ) - 1 ≤ m := by
    by_contra hlt
    have hm2 : m ≤ ((r - 1 : ℕ) : ℤ) - 1 := by omega
    have hpow : (3 : ℝ) ^ m ≤ (3 : ℝ) ^ (((r - 1 : ℕ) : ℤ) - 1) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hm2
    rw [zpow_sub_one₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast] at hpow
    have hlt_third : (3 : ℝ) ^ m / (2 : ℝ) ^ d < 1 / 3 := by
      rw [div_lt_iff₀ h2d_pos]
      nlinarith
    have hinv_ge : (1 / 3 : ℝ) ≤ 1 / width.toReal :=
      one_div_le_one_div_of_le (by linarith) hw3
    linarith
  have hd_mem : d ∈ List.range' 1 D := by
    rw [List.mem_range']
    exact ⟨d - 1, by omega, by omega⟩
  have hinv_eq : (PosFrac.mk width.den width.num).toReal = 1 / width.toReal := by
    unfold PosFrac.toReal
    field_simp
  rcases (by omega : m = (r : ℤ) ∨ m = ((r - 1 : ℕ) : ℤ)) with rfl | rfl
  · let fHi : PosFrac := ⟨3 ^ r, 2 ^ d⟩
    have hf_eq : fHi.toReal = (3 : ℝ) ^ (r : ℤ) / (2 : ℝ) ^ d := by
      dsimp [fHi, PosFrac.toReal]
      rw [zpow_natCast]
      push_cast
      rfl
    have hlt1 : PosFrac.lt ⟨width.den, width.num⟩ fHi = true := by
      rw [PosFrac.lt_iff_toReal_lt hwnum (pow_pos (by norm_num) d), hinv_eq, hf_eq]
      exact hlo
    have hlt2 : PosFrac.lt fHi width = true := by
      rw [PosFrac.lt_iff_toReal_lt (pow_pos (by norm_num) d) hwden, hf_eq]
      exact hhi
    refine ⟨fHi, List.mem_map.mpr ⟨(d, fHi), ?_, rfl⟩, hf_eq⟩
    unfold allowedMoves
    rw [mem_foldr_append]
    refine ⟨d, hd_mem, ?_⟩
    unfold allowedMovesAt
    change (d, fHi) ∈
      (if PosFrac.lt ⟨width.den, width.num⟩ fHi && PosFrac.lt fHi width then [(d, fHi)] else []) ++ _
    rw [hlt1, hlt2]
    simp
  · let fLo : PosFrac := ⟨3 ^ (r - 1), 2 ^ d⟩
    have hf_eq : fLo.toReal = (3 : ℝ) ^ ((r - 1 : ℕ) : ℤ) / (2 : ℝ) ^ d := by
      dsimp [fLo, PosFrac.toReal]
      rw [zpow_natCast]
      push_cast
      rfl
    have hlt1 : PosFrac.lt ⟨width.den, width.num⟩ fLo = true := by
      rw [PosFrac.lt_iff_toReal_lt hwnum (pow_pos (by norm_num) d), hinv_eq, hf_eq]
      exact hlo
    have hlt2 : PosFrac.lt fLo width = true := by
      rw [PosFrac.lt_iff_toReal_lt (pow_pos (by norm_num) d) hwden, hf_eq]
      exact hhi
    refine ⟨fLo, List.mem_map.mpr ⟨(d, fLo), ?_, rfl⟩, hf_eq⟩
    unfold allowedMoves
    rw [mem_foldr_append]
    refine ⟨d, hd_mem, ?_⟩
    unfold allowedMovesAt
    apply List.mem_append_right
    change (d, fLo) ∈
      if PosFrac.lt ⟨width.den, width.num⟩ fLo && PosFrac.lt fLo width then [(d, fLo)] else []
    rw [hlt1, hlt2]
    simp

/-- Propagate one interval `(a, b)` under all factors in `factors`, clipping to `[1, r)`. -/
def propagateInterval (r : PosFrac) (a b : PosFrac) : List PosFrac → List (PosFrac × PosFrac)
  | [] => []
  | f :: fs =>
    let left := PosFrac.maxFrac ⟨1, 1⟩ (PosFrac.mul a f)
    let right := PosFrac.minFrac r (PosFrac.mul b f)
    let rest := propagateInterval r a b fs
    if PosFrac.lt left right then (left, right) :: rest else rest

/-- One forward step of `direct(r, factors)` from `check_ten_steps.py`. -/
def directStep (r : PosFrac) (factors : List PosFrac) :
    List (PosFrac × PosFrac) → List (PosFrac × PosFrac)
  | [] => []
  | (a, b) :: rest => propagateInterval r a b factors ++ directStep r factors rest

/-- Main loop of `direct(r, factors)` starting at `n = 1` (`now = [(1, r)]`). -/
def directLoop (r : PosFrac) (factors : List PosFrac) :
    ℕ → ℕ → List (PosFrac × PosFrac) → Option ℕ
  | 0, _, _ => none
  | fuel + 1, n, now =>
    let next := directStep r factors now
    if next.isEmpty then some n
    else directLoop r factors fuel (n + 1) next

/-- Computable maximum vertex count of any directed phase chain in `[1, r)` with lags `1 ≤ d ≤ D`. -/
def directMaxVertices (r : PosFrac) (D : ℕ) (fuel : ℕ := 500) : Option ℕ :=
  let factors := (allowedMoves r D).map Prod.snd
  directLoop r factors fuel 1 [(⟨1, 1⟩, r)]

private lemma mem_propagateInterval {r a b f : PosFrac} {factors : List PosFrac}
    (hf : f ∈ factors)
    (hlt : PosFrac.lt (PosFrac.maxFrac ⟨1, 1⟩ (PosFrac.mul a f))
            (PosFrac.minFrac r (PosFrac.mul b f)) = true) :
    (PosFrac.maxFrac ⟨1, 1⟩ (PosFrac.mul a f),
     PosFrac.minFrac r (PosFrac.mul b f)) ∈ propagateInterval r a b factors := by
  induction factors with
  | nil => cases hf
  | cons g gs ih =>
    unfold propagateInterval
    dsimp only
    rcases List.mem_cons.mp hf with rfl | hmem
    · rw [if_pos hlt]
      exact List.mem_cons_self
    · split_ifs
      · exact List.mem_cons_of_mem _ (ih hmem)
      · exact ih hmem

private lemma propagateInterval_den_pos {r a b : PosFrac} {factors : List PosFrac}
    (hr : 0 < r.den) (ha : 0 < a.den) (hb : 0 < b.den)
    (hfac : ∀ f ∈ factors, 0 < f.num ∧ 0 < f.den) :
    ∀ p ∈ propagateInterval r a b factors, 0 < p.1.den ∧ 0 < p.2.den := by
  induction factors with
  | nil => intro p hp; cases hp
  | cons f fs ih =>
    intro p hp
    unfold propagateInterval at hp
    dsimp only at hp
    have hf := hfac f List.mem_cons_self
    have hfs : ∀ g ∈ fs, 0 < g.num ∧ 0 < g.den :=
      fun g hg => hfac g (List.mem_cons_of_mem _ hg)
    split_ifs at hp
    · rcases List.mem_cons.mp hp with rfl | hrest
      · exact ⟨PosFrac.maxFrac_den_pos Nat.one_pos (PosFrac.mul_den_pos ha hf.2),
               PosFrac.minFrac_den_pos hr (PosFrac.mul_den_pos hb hf.2)⟩
      · exact ih hfs p hrest
    · exact ih hfs p hp

private lemma directStep_den_pos {r : PosFrac} {factors : List PosFrac}
    {now : List (PosFrac × PosFrac)}
    (hr : 0 < r.den) (hfac : ∀ f ∈ factors, 0 < f.num ∧ 0 < f.den)
    (hnow : ∀ p ∈ now, 0 < p.1.den ∧ 0 < p.2.den) :
    ∀ p ∈ directStep r factors now, 0 < p.1.den ∧ 0 < p.2.den := by
  induction now with
  | nil => intro p hp; cases hp
  | cons ab rest ih =>
    intro p hp
    unfold directStep at hp
    have hab := hnow ab List.mem_cons_self
    rcases List.mem_append.mp hp with h1 | h2
    · exact propagateInterval_den_pos hr hab.1 hab.2 hfac p h1
    · exact ih (fun q hq => hnow q (List.mem_cons_of_mem _ hq)) p h2

private lemma mem_directStep_of_step {r a b f : PosFrac} {factors : List PosFrac}
    {now : List (PosFrac × PosFrac)} {q q' : ℝ}
    (hr : 0 < r.den) (hab_mem : (a, b) ∈ now) (hf_mem : f ∈ factors)
    (ha_den : 0 < a.den) (hb_den : 0 < b.den) (hf_pos : 0 < f.num ∧ 0 < f.den)
    (hq_lo : a.toReal ≤ q) (hq_hi : q < b.toReal)
    (hq'_lo : 1 ≤ q') (hq'_hi : q' < r.toReal)
    (hstep : q' = q * f.toReal) :
    ∃ p ∈ directStep r factors now, p.1.toReal ≤ q' ∧ q' < p.2.toReal := by
  let left := PosFrac.maxFrac ⟨1, 1⟩ (PosFrac.mul a f)
  let right := PosFrac.minFrac r (PosFrac.mul b f)
  have hfR_pos : 0 < f.toReal := PosFrac.toReal_pos hf_pos.1 hf_pos.2
  have h1_real : (PosFrac.mk 1 1).toReal = 1 := by unfold PosFrac.toReal; norm_num
  have hleft_den : 0 < left.den :=
    PosFrac.maxFrac_den_pos Nat.one_pos (PosFrac.mul_den_pos ha_den hf_pos.2)
  have hright_den : 0 < right.den :=
    PosFrac.minFrac_den_pos hr (PosFrac.mul_den_pos hb_den hf_pos.2)
  have hleft_real : left.toReal = max 1 (a.toReal * f.toReal) := by
    dsimp [left]
    rw [PosFrac.toReal_maxFrac Nat.one_pos (PosFrac.mul_den_pos ha_den hf_pos.2),
      h1_real, PosFrac.toReal_mul]
  have hright_real : right.toReal = min r.toReal (b.toReal * f.toReal) := by
    dsimp [right]
    rw [PosFrac.toReal_minFrac hr (PosFrac.mul_den_pos hb_den hf_pos.2), PosFrac.toReal_mul]
  have hleft_le : left.toReal ≤ q' := by
    rw [hleft_real, max_le_iff]
    exact ⟨hq'_lo, by rw [hstep]; exact mul_le_mul_of_nonneg_right hq_lo hfR_pos.le⟩
  have hq'_lt : q' < right.toReal := by
    rw [hright_real, lt_min_iff]
    exact ⟨hq'_hi, by rw [hstep]; exact mul_lt_mul_of_pos_right hq_hi hfR_pos⟩
  have hlt_bool : PosFrac.lt left right = true :=
    (PosFrac.lt_iff_toReal_lt hleft_den hright_den).mpr (lt_of_le_of_lt hleft_le hq'_lt)
  have hmem_prop : (left, right) ∈ propagateInterval r a b factors :=
    mem_propagateInterval hf_mem hlt_bool
  have hmem_step : (left, right) ∈ directStep r factors now := by
    induction now with
    | nil => cases hab_mem
    | cons hd tl ih =>
      unfold directStep
      rcases List.mem_cons.mp hab_mem with rfl | htl
      · exact List.mem_append_left _ hmem_prop
      · exact List.mem_append_right _ (ih htl)
  exact ⟨(left, right), hmem_step, hleft_le, hq'_lt⟩

private lemma directLoop_sound {r : PosFrac} {factors : List PosFrac} :
    ∀ (fuel n : ℕ) (now : List (PosFrac × PosFrac)) (h : ℕ),
      directLoop r factors fuel n now = some h →
      1 ≤ n →
      n ≤ h ∧ (directStep r factors)^[h - n + 1] now = [] := by
  intro fuel
  induction fuel with
  | zero =>
    intro n now h hloop
    simp [directLoop] at hloop
  | succ fuel ih =>
    intro n now h hloop hn1
    unfold directLoop at hloop
    dsimp only at hloop
    by_cases hemp : (directStep r factors now).isEmpty = true
    · rw [if_pos hemp] at hloop
      injection hloop with hnh
      subst hnh
      refine ⟨le_rfl, ?_⟩
      rw [Nat.sub_self, Nat.zero_add, Function.iterate_one]
      exact List.isEmpty_iff.mp hemp
    · rw [if_neg hemp] at hloop
      obtain ⟨hle, hiter⟩ := ih (n + 1) (directStep r factors now) h hloop (by omega)
      refine ⟨by omega, ?_⟩
      have hexp : h - n + 1 = (h - (n + 1) + 1) + 1 := by omega
      rw [hexp, Function.iterate_succ_apply]
      exact hiter

/-- **General Soundness of `directMaxVertices` (`W1841` §2).**
If `directMaxVertices r D fuel = some h` (with `1 < r ≤ 3`), then `1 ≤ h` and any directed walk
`v 0 → v 1 → … → v n` (`n` edges, `n + 1` vertices) of lags `1 ≤ d ≤ D` whose vertices have
phases in `[1, r)` modulo powers of `3` at observation date `t` satisfies `n + 1 ≤ h`. -/
theorem phase_chain_length_le_of_direct {r : PosFrac} {D fuel h : ℕ}
    (hr_num : 0 < r.num) (hr_den : 0 < r.den)
    (hr1 : 1 < r.toReal) (hr3 : r.toReal ≤ 3)
    (hcert : directMaxVertices r D fuel = some h) :
    1 ≤ h ∧
      ∀ {L : ℝ} (_hL : 0 < L) (t n : ℕ) (v : ℕ → ℕ),
        (∀ k ≤ n, 0 < v k ∧
          BddAbove (Set.range fun M : ℕ => (oddProduct (v k) M : ℝ)) ∧
          ∃ m : ℤ,
            (3 : ℝ) ^ m ≤ (2 : ℝ) ^ t * correctedValue (v k) / L ∧
            (2 : ℝ) ^ t * correctedValue (v k) / L < r.toReal * (3 : ℝ) ^ m) →
        (∀ k < n, ∃ d : ℕ, 1 ≤ d ∧ d ≤ D ∧ v (k + 1) = Collatz.T₁^[d] (v k)) →
        n + 1 ≤ h := by
  let factors := (allowedMoves r D).map Prod.snd
  obtain ⟨hh1, hiter_empty⟩ := directLoop_sound fuel 1 [(⟨1, 1⟩, r)] h hcert le_rfl
  rw [show h - 1 + 1 = h by omega] at hiter_empty
  refine ⟨hh1, ?_⟩
  intro L hL t n v hv hedg
  have hfac_pos : ∀ f ∈ factors, 0 < f.num ∧ 0 < f.den := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨p, hp, rfl⟩
    exact allowedMoves_pos hp
  have hq_exists : ∀ k ≤ n, ∃ (q : ℝ) (m : ℤ),
      1 ≤ q ∧ q < r.toReal ∧ (2 : ℝ) ^ t * correctedValue (v k) / L = q * (3 : ℝ) ^ m := by
    intro k hk
    obtain ⟨_, _, m, hlo, hhi⟩ := hv k hk
    let q : ℝ := ((2 : ℝ) ^ t * correctedValue (v k) / L) * (3 : ℝ) ^ (-m)
    have h3neg_pos : (0 : ℝ) < (3 : ℝ) ^ (-m) := zpow_pos (by norm_num) (-m)
    refine ⟨q, m, ?_, ?_, ?_⟩
    · dsimp [q]
      have := mul_le_mul_of_nonneg_right hlo h3neg_pos.le
      rwa [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), add_neg_cancel, zpow_zero] at this
    · dsimp [q]
      have := mul_lt_mul_of_pos_right hhi h3neg_pos
      rwa [mul_assoc, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), add_neg_cancel,
        zpow_zero, mul_one] at this
    · dsimp [q]
      rw [mul_assoc, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), neg_add_cancel, zpow_zero, mul_one]
  have hreach : ∀ k ≤ n,
      (∀ p ∈ (directStep r factors)^[k] [(⟨1, 1⟩, r)], 0 < p.1.den ∧ 0 < p.2.den) ∧
      ∃ (q : ℝ) (m : ℤ),
        1 ≤ q ∧ q < r.toReal ∧
        (2 : ℝ) ^ t * correctedValue (v k) / L = q * (3 : ℝ) ^ m ∧
        ∃ p ∈ (directStep r factors)^[k] [(⟨1, 1⟩, r)], p.1.toReal ≤ q ∧ q < p.2.toReal := by
    intro k
    induction k with
    | zero =>
      intro hk
      obtain ⟨q, m, hq1, hqr, hqeq⟩ := hq_exists 0 hk
      refine ⟨?_, q, m, hq1, hqr, hqeq, (⟨1, 1⟩, r), List.mem_singleton.mpr rfl, ?_, hqr⟩
      · intro p hp
        rw [Function.iterate_zero_apply, List.mem_singleton] at hp
        subst hp
        exact ⟨Nat.one_pos, hr_den⟩
      · unfold PosFrac.toReal; norm_num; exact hq1
    | succ k ih =>
      intro hk
      obtain ⟨hden_k, qk, mk, hqk1, hqkr, hqk_eq, pk, hpk_mem, hpk_lo, hpk_hi⟩ :=
        ih (by omega)
      obtain ⟨qnext, mnext, hqn1, hqnr, hqn_eq⟩ := hq_exists (k + 1) hk
      obtain ⟨d, hd1, hdD, hv_step⟩ := hedg k (by omega)
      obtain ⟨hvk_pos, hvk_bdd, _⟩ := hv k (by omega)
      have hrec := two_pow_mul_correctedValue_iterate hvk_pos hvk_bdd d
      rw [← hv_step] at hrec
      let exp3 : ℤ := (oddCount (v k) d : ℤ) + mk - mnext
      have hratio : qnext = qk * ((3 : ℝ) ^ exp3 / (2 : ℝ) ^ d) := by
        have h2d_ne : (2 : ℝ) ^ d ≠ 0 := by positivity
        have hL_ne : L ≠ 0 := hL.ne'
        have h3mn_ne : (3 : ℝ) ^ mnext ≠ 0 := (zpow_pos (by norm_num) mnext).ne'
        have lhs_eq :
            ((2 : ℝ) ^ t * correctedValue (v (k + 1)) / L) * (2 : ℝ) ^ d =
              (3 : ℝ) ^ oddCount (v k) d * ((2 : ℝ) ^ t * correctedValue (v k) / L) := by
          field_simp
          linarith [mul_comm ((2 : ℝ) ^ t) ((2 : ℝ) ^ d),
            congrArg (fun u => (2 : ℝ) ^ t * u) hrec]
        rw [hqn_eq, hqk_eq] at lhs_eq
        have hexp : (3 : ℝ) ^ exp3 =
            (3 : ℝ) ^ oddCount (v k) d * (3 : ℝ) ^ mk / (3 : ℝ) ^ mnext := by
          dsimp [exp3]
          rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0),
            zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast]
        rw [hexp]
        field_simp at lhs_eq ⊢
        linarith
      have hfac_lo : 1 / r.toReal < (3 : ℝ) ^ exp3 / (2 : ℝ) ^ d := by
        have hr_pos : 0 < r.toReal := by linarith
        have hf_pos : 0 < (3 : ℝ) ^ exp3 / (2 : ℝ) ^ d := by positivity
        rw [div_lt_iff₀ hr_pos]
        calc
          1 ≤ qnext := hqn1
          _ = ((3 : ℝ) ^ exp3 / (2 : ℝ) ^ d) * qk := by rw [hratio]; ring
          _ < ((3 : ℝ) ^ exp3 / (2 : ℝ) ^ d) * r.toReal := mul_lt_mul_of_pos_left hqkr hf_pos
      have hfac_hi : (3 : ℝ) ^ exp3 / (2 : ℝ) ^ d < r.toReal := by
        have hf_pos : 0 < (3 : ℝ) ^ exp3 / (2 : ℝ) ^ d := by positivity
        calc
          (3 : ℝ) ^ exp3 / (2 : ℝ) ^ d = 1 * ((3 : ℝ) ^ exp3 / (2 : ℝ) ^ d) := by ring
          _ ≤ qk * ((3 : ℝ) ^ exp3 / (2 : ℝ) ^ d) := mul_le_mul_of_nonneg_right hqk1 hf_pos.le
          _ = qnext := hratio.symm
          _ < r.toReal := hqnr
      obtain ⟨f, hf_mem, hf_real⟩ :=
        exists_mem_allowedMoves_of_zpow_bounds hr_num hr_den hr1 hr3 hd1 hdD hfac_lo hfac_hi
      have hiter_succ :
          (directStep r factors)^[k + 1] [(⟨1, 1⟩, r)] =
            directStep r factors ((directStep r factors)^[k] [(⟨1, 1⟩, r)]) :=
        Function.iterate_succ_apply' (directStep r factors) k _
      refine ⟨?_, qnext, mnext, hqn1, hqnr, hqn_eq, ?_⟩
      · rw [hiter_succ]
        exact directStep_den_pos hr_den hfac_pos hden_k
      · rw [hiter_succ]
        have hpk_den := hden_k pk hpk_mem
        exact mem_directStep_of_step hr_den hpk_mem hf_mem hpk_den.1 hpk_den.2
          (hfac_pos f hf_mem) hpk_lo hpk_hi hqn1 hqnr (by rw [hratio, hf_real])
  by_contra hgt
  have hle_n : h ≤ n := by omega
  obtain ⟨_, _, _, _, _, _, p, hp_mem, _⟩ := hreach h hle_n
  rw [hiter_empty] at hp_mem
  cases hp_mem

/-- **`W1841` Eq. (3) Certificate**: under `R = 3781 / 3200` and `D = 10`, the allowed transitions
are exclusively `(3, 9 / 8)` and `(8, 243 / 256)`. -/
theorem allowedMoves_N2622_ten :
    allowedMovesRat ⟨3781, 3200⟩ 10 = [(3, 9 / 8), (8, 243 / 256)] := by
  decide +kernel

/-- **`W1841` §§1, 2, 5 Certificate (`R = 3781 / 3200, D = 2 -> 1`)**: no 1- or 2-step arrow exists. -/
theorem directMaxVertices_N2622_two :
    directMaxVertices ⟨3781, 3200⟩ 2 500 = some 1 := by
  decide +kernel

/-- **`W1841` §§1, 2, 5 Certificate (`R = 3781 / 3200, D = 7 -> 2`)**: at most 2 vertices (1 edge). -/
theorem directMaxVertices_N2622_seven :
    directMaxVertices ⟨3781, 3200⟩ 7 500 = some 2 := by
  decide +kernel

/-- **`W1841` §§1, 2, 5 Main Ten-Step Certificate (`R = 3781 / 3200, D = 10 -> 87`)**:
at most 87 vertices (86 edges); no 87-edge directed walk exists. -/
theorem directMaxVertices_N2622_ten :
    directMaxVertices ⟨3781, 3200⟩ 10 500 = some 87 := by
  decide +kernel

/-- **`W1841` §5 Looser `N2630` Certificate (`R = (25/24)*(32/27) = 100 / 81, D = 7 -> 4`)**. -/
theorem directMaxVertices_N2630_seven :
    (25 / 24 : ℚ) * (32 / 27) = 100 / 81 ∧
      directMaxVertices ⟨100, 81⟩ 7 500 = some 4 := by
  refine ⟨by norm_num, ?_⟩
  decide +kernel

/-- **`W1841` §5 Extra Row 5 Certificate (`(25/24)*(105185/100000) = 21037 / 19200, D = 18 -> 6`)**. -/
theorem directMaxVertices_extra_eighteen :
    (25 / 24 : ℚ) * (105185 / 100000) = 21037 / 19200 ∧
      directMaxVertices ⟨21037, 19200⟩ 18 500 = some 6 := by
  refine ⟨by norm_num, ?_⟩
  decide +kernel

/-- **`W1841` §5 Extra Row 6 Certificate (`(25/24)*(102402/100000) = 17067 / 16000, D = 26 -> 62`)**. -/
theorem directMaxVertices_extra_twentysix :
    (25 / 24 : ℚ) * (102402 / 100000) = 17067 / 16000 ∧
      directMaxVertices ⟨17067, 16000⟩ 26 500 = some 62 := by
  refine ⟨by norm_num, ?_⟩
  decide +kernel

/-! ## §3. Unconditional Acyclicity of Unbounded Orbits & 87-Edge Component Certificate -/

/-- A starting integer `x` has an unbounded ("escaping") `T₁`-trajectory. -/
def UnboundedT₁ (x : ℕ) : Prop :=
  ∀ M : ℕ, ∃ k : ℕ, M < Collatz.T₁^[k] x

/-- `UnboundedT₁ x` is equivalent to the negation of `T₁`-orbit boundedness. -/
theorem unboundedT₁_iff_not_bounded (x : ℕ) :
    UnboundedT₁ x ↔ ¬ ∃ M : ℕ, ∀ k : ℕ, Collatz.T₁^[k] x ≤ M := by
  simp only [UnboundedT₁, not_exists, not_forall, not_le]

private lemma iterate_T_eq_or_three_mul_add_one (x : ℕ) :
    ∀ j : ℕ, (∃ k : ℕ, Collatz.T^[j] x = Collatz.T₁^[k] x) ∨
      (∃ k : ℕ, Collatz.T₁^[k] x % 2 = 1 ∧ Collatz.T^[j] x = 3 * Collatz.T₁^[k] x + 1)
  | 0 => Or.inl ⟨0, rfl⟩
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    rcases iterate_T_eq_or_three_mul_add_one x j with ⟨k, hk⟩ | ⟨k, hodd, hk⟩
    · rw [hk]
      rcases Nat.mod_two_eq_zero_or_one (Collatz.T₁^[k] x) with hev | hodd
      · left
        refine ⟨k + 1, ?_⟩
        rw [Function.iterate_succ_apply']
        simp [Collatz.T, Collatz.T₁, hev]
      · right
        exact ⟨k, hodd, by simp [Collatz.T, hodd]⟩
    · left
      refine ⟨k + 1, ?_⟩
      rw [hk, Function.iterate_succ_apply']
      have hev : (3 * Collatz.T₁^[k] x + 1) % 2 = 0 := by omega
      simp [Collatz.T, Collatz.T₁, hev, hodd]

/-- `UnboundedT₁ x` is equivalent to unboundedness under the unaccelerated Collatz map `T`. -/
theorem unboundedT₁_iff_not_bounded_T (x : ℕ) :
    UnboundedT₁ x ↔ ¬ ∃ B : ℕ, ∀ j : ℕ, Collatz.T^[j] x ≤ B := by
  rw [unboundedT₁_iff_not_bounded]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨M, hM⟩
    refine ⟨3 * M + 1, fun j => ?_⟩
    rcases iterate_T_eq_or_three_mul_add_one x j with ⟨k, hk⟩ | ⟨k, _, hk⟩
    · have := hM k; omega
    · have := hM k; omega
  · rintro ⟨B, hB⟩
    refine ⟨B, fun k => ?_⟩
    obtain ⟨j, _, hj⟩ := exists_iterate_T_eq_iterate_T₁ k x
    rw [← hj]
    exact hB j

/-- `Collatz.NoDivergentOrbits` holds if and only if no positive integer satisfies `UnboundedT₁`. -/
theorem noDivergentOrbits_iff_forall_not_unboundedT₁ :
    Collatz.NoDivergentOrbits ↔ ∀ x : ℕ, 0 < x → ¬ UnboundedT₁ x := by
  unfold Collatz.NoDivergentOrbits
  refine forall_congr' fun x => imp_congr_right fun _ => ?_
  rw [unboundedT₁_iff_not_bounded_T, not_not]

/-- Escape status is invariant along every forward step `y ↦ T₁^[d] y`. -/
theorem unboundedT₁_iterate_iff (y d : ℕ) :
    UnboundedT₁ (Collatz.T₁^[d] y) ↔ UnboundedT₁ y := by
  constructor
  · intro hunb M
    obtain ⟨k, hk⟩ := hunb M
    refine ⟨k + d, ?_⟩
    rwa [Function.iterate_add_apply]
  · intro hunb M
    let M' := max M ((Finset.range d).sup fun j => Collatz.T₁^[j] y)
    obtain ⟨n, hn⟩ := hunb M'
    have hdn : d ≤ n := by
      by_contra hlt
      have hmem : n ∈ Finset.range d := Finset.mem_range.mpr (Nat.lt_of_not_ge hlt)
      have hle : Collatz.T₁^[n] y ≤ M' :=
        le_trans (Finset.le_sup (f := fun j => Collatz.T₁^[j] y) hmem) (le_max_right _ _)
      omega
    refine ⟨n - d, ?_⟩
    have heq : Collatz.T₁^[n - d] (Collatz.T₁^[d] y) = Collatz.T₁^[n] y := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hdn]
    rw [heq]
    exact lt_of_le_of_lt (le_max_left _ _) hn

/-- **Unconditional Acyclicity of Unbounded Orbits (`W1841` §§2, 4).**
An unbounded `T₁`-trajectory never returns to itself after `d > 0` steps. -/
theorem no_positive_return_of_unboundedT₁ {y d : ℕ} (hunb : UnboundedT₁ y) (hd : 0 < d) :
    Collatz.T₁^[d] y ≠ y := by
  intro hper
  let M := (Finset.range d).sup fun r => Collatz.T₁^[r] y
  obtain ⟨k, hk⟩ := hunb M
  have hdiv : k = k % d + d * (k / d) := by
    have := Nat.div_add_mod k d
    omega
  have hval : Collatz.T₁^[k] y = Collatz.T₁^[k % d] y := by
    conv_lhs => rw [hdiv]
    rw [Function.iterate_add_apply, iterate_mul_eq hper]
  have hmem : k % d ∈ Finset.range d := Finset.mem_range.mpr (Nat.mod_lt k hd)
  have hle : Collatz.T₁^[k] y ≤ M := by
    rw [hval]
    exact Finset.le_sup (f := fun r => Collatz.T₁^[r] y) hmem
  omega

/-- Undirected `D`-step reachability on an occupied site set `O`, ignoring arrow orientation. -/
inductive ShortStepConn (D : ℕ) (O : Set ℕ) : ℕ → ℕ → Prop
  | refl {u : ℕ} (hu : u ∈ O) : ShortStepConn D O u u
  | forward {u v w : ℕ} (huv : ShortStepConn D O u v) (hw : w ∈ O)
      {d : ℕ} (hd1 : 1 ≤ d) (hdD : d ≤ D) (hstep : w = Collatz.T₁^[d] v) :
      ShortStepConn D O u w
  | backward {u v w : ℕ} (huv : ShortStepConn D O u v) (hw : w ∈ O)
      {d : ℕ} (hd1 : 1 ≤ d) (hdD : d ≤ D) (hstep : v = Collatz.T₁^[d] w) :
      ShortStepConn D O u w

/-- Two sites in the same undirected `D`-step connected component have identical escape status. -/
theorem unboundedT₁_iff_of_shortStepConn {D : ℕ} {O : Set ℕ} {u v : ℕ}
    (hconn : ShortStepConn D O u v) :
    UnboundedT₁ u ↔ UnboundedT₁ v := by
  induction hconn with
  | refl _ => exact Iff.rfl
  | forward _ _ _ _ hstep ih =>
    rw [ih, hstep, unboundedT₁_iterate_iff]
  | backward _ _ _ _ hstep ih =>
    rw [ih, hstep, unboundedT₁_iterate_iff]

/-- **`W1841` §1 — 87-Edge Connected-Component Boundedness Certificate.**
Let `X` be any family of positive trajectories in `[3^k L, (25/24) 3^k L)` (`L > 0`) satisfying
the conditional `N2622` escape product bound `UnboundedT₁ x → ∀ M, oddProduct x M ≤ 11343 / 10000`,
and let `O` be the occupied sites `{T₁^[t] x | x ∈ X}` at any observation date `t : ℕ`.
If an undirected `10`-step connected component of `O` contains a directed walk of `87` edges
(`88` visited sites in `O`), then **every** trajectory `x ∈ X` represented anywhere in that
connected component is bounded (under both `T₁` and `T`). -/
theorem component_bounded_of_walk_87 {L : ℝ} (hL : 0 < L) {X : Set ℕ} (t : ℕ)
    (hpos : ∀ x ∈ X, 0 < x)
    (hband : ∀ x ∈ X, InTernaryBand L x)
    (hprod : ∀ x ∈ X, UnboundedT₁ x → ∀ M : ℕ, (oddProduct x M : ℝ) ≤ 11343 / 10000)
    (w : ℕ → ℕ)
    (hw_occ : ∀ r ≤ 87, w r ∈ (fun x => Collatz.T₁^[t] x) '' X)
    (hw_edges : ∀ r < 87, ∃ d : ℕ, 1 ≤ d ∧ d ≤ 10 ∧ w (r + 1) = Collatz.T₁^[d] (w r))
    {x : ℕ} (_hx : x ∈ X)
    (hconn : ShortStepConn 10 ((fun z => Collatz.T₁^[t] z) '' X) (Collatz.T₁^[t] x) (w 0)) :
    (∃ M : ℕ, ∀ k : ℕ, Collatz.T₁^[k] x ≤ M) ∧
      (∃ B : ℕ, ∀ j : ℕ, Collatz.T^[j] x ≤ B) := by
  suffices hnot : ¬ UnboundedT₁ x by
    exact ⟨not_not.mp ((unboundedT₁_iff_not_bounded x).not.mp hnot),
           not_not.mp ((unboundedT₁_iff_not_bounded_T x).not.mp hnot)⟩
  intro hunb_x
  have hunb_tx : UnboundedT₁ (Collatz.T₁^[t] x) := (unboundedT₁_iterate_iff x t).mpr hunb_x
  have hunb_w0 : UnboundedT₁ (w 0) := (unboundedT₁_iff_of_shortStepConn hconn).mp hunb_tx
  have hunb_w : ∀ r ≤ 87, UnboundedT₁ (w r) := by
    intro r
    induction r with
    | zero => intro _; exact hunb_w0
    | succ r ih =>
      intro hr
      obtain ⟨d, _, _, hstep⟩ := hw_edges r (by omega)
      rw [hstep, unboundedT₁_iterate_iff]
      exact ih (by omega)
  have hr_real : (PosFrac.mk 3781 3200).toReal = (3781 / 3200 : ℝ) := by
    unfold PosFrac.toReal; norm_num
  obtain ⟨_, hsound⟩ := phase_chain_length_le_of_direct
    (r := ⟨3781, 3200⟩) (D := 10) (fuel := 500) (h := 87)
    (by norm_num) (by norm_num)
    (by rw [hr_real]; norm_num) (by rw [hr_real]; norm_num)
    directMaxVertices_N2622_ten
  have hle87 : 87 + 1 ≤ 87 := by
    refine hsound hL t 87 w ?_ hw_edges
    intro r hr
    rcases hw_occ r hr with ⟨xr, hxr_mem, hxr_eq⟩
    dsimp at hxr_eq
    have hunb_xr : UnboundedT₁ xr := by
      have : UnboundedT₁ (Collatz.T₁^[t] xr) := by rw [hxr_eq]; exact hunb_w r hr
      exact (unboundedT₁_iterate_iff xr t).mp this
    have hxr_pos : 0 < xr := hpos xr hxr_mem
    have hxr_B : ∀ M : ℕ, (oddProduct xr M : ℝ) ≤ 11343 / 10000 := hprod xr hxr_mem hunb_xr
    have hxr_bdd := bddAbove_of_forall_oddProduct_le hxr_B
    refine ⟨?_, ?_, ?_⟩
    · rw [← hxr_eq]; exact iterate_T₁_pos hxr_pos t
    · rw [← hxr_eq]; exact bddAbove_oddProduct_iterate hxr_pos hxr_bdd t
    · rw [← hxr_eq, hr_real]
      exact phase_localization_N2622 hxr_pos hL (hband xr hxr_mem) hxr_B t
  omega

/-! ## §4. Finite Variable-Advance Total-Variation & Mean-Delay Inequalities (`W1841` §§1, 3, 4) -/

/-- Histogram mass `P(v)` at observation date `t` for weighted copies `(i ∈ S)`. -/
noncomputable def histP {ι : Type*} (S : Finset ι) (w : ι → ℝ) (x : ι → ℕ) (t : ℕ) (v : ℕ) : ℝ :=
  ∑ i ∈ S.filter (fun i => Collatz.T₁^[t] (x i) = v), w i

/-- Shifted histogram mass `Q(v)` after individual advances `d i` from date `t`. -/
noncomputable def histQ {ι : Type*} (S : Finset ι) (w : ι → ℝ) (x : ι → ℕ) (t : ℕ) (d : ι → ℕ)
    (v : ℕ) : ℝ :=
  ∑ i ∈ S.filter (fun i => Collatz.T₁^[t + d i] (x i) = v), w i

/-- Finite support of sites touched by `P` or `Q`. -/
noncomputable def activeSites {ι : Type*} (S : Finset ι) (x : ι → ℕ) (t : ℕ) (d : ι → ℕ) :
    Finset ℕ :=
  S.image (fun i => Collatz.T₁^[t] (x i)) ∪ S.image (fun i => Collatz.T₁^[t + d i] (x i))

/-- Total-variation excess `V = ∑_v max(P(v) - Q(v), 0) = (1/2) ∑_v |P(v) - Q(v)|`. -/
noncomputable def tvExcess {ι : Type*} (S : Finset ι) (w : ι → ℝ) (x : ι → ℕ) (t : ℕ)
    (d : ι → ℕ) : ℝ :=
  ∑ v ∈ activeSites S x t d, max (histP S w x t v - histQ S w x t d v) 0

/-- Total escaping mass `p = ∑_{i ∈ S, UnboundedT₁ (x i)} w i`. -/
noncomputable def escapeMass {ι : Type*} (S : Finset ι) (w : ι → ℝ) (x : ι → ℕ) : ℝ :=
  ∑ i ∈ S.filter (fun i => UnboundedT₁ (x i)), w i

/-- Tail escaping mass `r_D = ∑_{i ∈ S, UnboundedT₁ (x i) ∧ D < d i} w i`. -/
noncomputable def tailMass {ι : Type*} (S : Finset ι) (w : ι → ℝ) (x : ι → ℕ) (d : ι → ℕ)
    (D : ℕ) : ℝ :=
  ∑ i ∈ S.filter (fun i => UnboundedT₁ (x i) ∧ D < d i), w i

/-- Delay-weighted escaping mass `∑_{i ∈ S, UnboundedT₁ (x i)} d_i * w_i` (`E[d · 1_escape]`). -/
noncomputable def escapeDelayMass {ι : Type*} (S : Finset ι) (w : ι → ℝ) (x : ι → ℕ)
    (d : ι → ℕ) : ℝ :=
  ∑ i ∈ S.filter (fun i => UnboundedT₁ (x i)), (d i : ℝ) * w i

private lemma sum_fiberwise_eq {ι : Type*} (A : Finset ι) (V : Finset ℕ) (g : ι → ℕ)
    (f : ι → ℝ) (hmap : ∀ i ∈ A, g i ∈ V) :
    ∑ v ∈ V, (∑ i ∈ A.filter (fun i => g i = v), f i) = ∑ i ∈ A, f i :=
  Finset.sum_fiberwise_of_maps_to hmap f

lemma histP_eq_zero_of_not_mem_activeSites {ι : Type*} {S : Finset ι} {w : ι → ℝ}
    {x : ι → ℕ} {t : ℕ} {d : ι → ℕ} {v : ℕ} (hv : v ∉ activeSites S x t d) :
    histP S w x t v = 0 := by
  unfold histP
  refine Finset.sum_eq_zero fun i hi => ?_
  rcases Finset.mem_filter.mp hi with ⟨hiS, rfl⟩
  exfalso
  apply hv
  unfold activeSites
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hiS)

lemma histQ_eq_zero_of_not_mem_activeSites {ι : Type*} {S : Finset ι} {w : ι → ℝ}
    {x : ι → ℕ} {t : ℕ} {d : ι → ℕ} {v : ℕ} (hv : v ∉ activeSites S x t d) :
    histQ S w x t d v = 0 := by
  unfold histQ
  refine Finset.sum_eq_zero fun i hi => ?_
  rcases Finset.mem_filter.mp hi with ⟨hiS, rfl⟩
  exfalso
  apply hv
  unfold activeSites
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hiS)

/-- **Exact Total-Variation `L¹` Identity (`2 * TV = ∑_v |P(v) - Q(v)|`).** -/
theorem two_mul_tvExcess_eq_sum_abs {ι : Type*} (S : Finset ι) (w : ι → ℝ) (x : ι → ℕ)
    (t : ℕ) (d : ι → ℕ) :
    2 * tvExcess S w x t d =
      ∑ v ∈ activeSites S x t d, |histP S w x t v - histQ S w x t d v| := by
  have hsumP : ∑ v ∈ activeSites S x t d, histP S w x t v = ∑ i ∈ S, w i := by
    refine sum_fiberwise_eq S (activeSites S x t d) (fun i => Collatz.T₁^[t] (x i)) w ?_
    intro i hi
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
  have hsumQ : ∑ v ∈ activeSites S x t d, histQ S w x t d v = ∑ i ∈ S, w i := by
    refine sum_fiberwise_eq S (activeSites S x t d) (fun i => Collatz.T₁^[t + d i] (x i)) w ?_
    intro i hi
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
  have hpoint : ∀ u : ℝ, 2 * max u 0 = |u| + u := by
    intro u
    rcases le_total 0 u with hu | hu
    · rw [max_eq_left hu, abs_of_nonneg hu]; ring
    · rw [max_eq_right hu, abs_of_nonpos hu]; ring
  unfold tvExcess
  rw [Finset.mul_sum]
  have hcongr :
      ∑ v ∈ activeSites S x t d, 2 * max (histP S w x t v - histQ S w x t d v) 0 =
        ∑ v ∈ activeSites S x t d,
          (|histP S w x t v - histQ S w x t d v| + (histP S w x t v - histQ S w x t d v)) := by
    refine Finset.sum_congr rfl fun v _ => hpoint _
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsumP, hsumQ]
  ring

/-- Infinite-sum (`tsum`) total-variation identity `2 * TV = ∑'_{v : ℕ} |P(v) - Q(v)|`. -/
theorem two_mul_tvExcess_eq_tsum_abs {ι : Type*} (S : Finset ι) (w : ι → ℝ) (x : ι → ℕ)
    (t : ℕ) (d : ι → ℕ) :
    2 * tvExcess S w x t d = ∑' v : ℕ, |histP S w x t v - histQ S w x t d v| := by
  rw [two_mul_tvExcess_eq_sum_abs]
  symm
  refine tsum_eq_sum fun v hv => ?_
  rw [histP_eq_zero_of_not_mem_activeSites hv, histQ_eq_zero_of_not_mem_activeSites hv]
  simp

/-- Existence of a `k`-edge directed walk in `(V, rel)` ending at `v`. -/
private def hasWalkEdges (V : Finset ℕ) (rel : ℕ → ℕ → Prop) : ℕ → ℕ → Prop
  | 0, v => v ∈ V
  | k + 1, v => v ∈ V ∧ ∃ u ∈ V, hasWalkEdges V rel k u ∧ rel u v

private lemma exists_seq_of_hasWalkEdges {V : Finset ℕ} {rel : ℕ → ℕ → Prop} :
    ∀ (k : ℕ) {v : ℕ}, hasWalkEdges V rel k v →
      ∃ g : ℕ → ℕ, g k = v ∧ (∀ r ≤ k, g r ∈ V) ∧ (∀ r < k, rel (g r) (g (r + 1)))
  | 0, v, hv =>
    ⟨fun _ => v, rfl, fun _ _ => hv, fun _ hr => by omega⟩
  | k + 1, v, ⟨hv, u, _, hwalk, hrel⟩ => by
    obtain ⟨g, hgk, hgV, hgrel⟩ := exists_seq_of_hasWalkEdges k hwalk
    let g' : ℕ → ℕ := fun r => if r ≤ k then g r else v
    refine ⟨g', by simp [g'], ?_, ?_⟩
    · intro r hr
      dsimp [g']
      split_ifs with hle
      · exact hgV r hle
      · exact hv
    · intro r hr
      dsimp [g']
      by_cases hlt : r < k
      · rw [if_pos (by omega), if_pos (by omega)]
        exact hgrel r hlt
      · have hrk : r = k := by omega
        subst hrk
        rw [if_pos le_rfl, if_neg (by omega), hgk]
        exact hrel

/-- Longest incoming walk vertex-count rank `∈ [1, h]` when no `h`-edge walk exists in `(V, rel)`. -/
private noncomputable def dagRank (V : Finset ℕ) (rel : ℕ → ℕ → Prop) (h : ℕ) (v : ℕ) : ℕ :=
  if hv : (Finset.filter (fun k => hasWalkEdges V rel k v) (Finset.range h)).Nonempty then
    1 + (Finset.filter (fun k => hasWalkEdges V rel k v) (Finset.range h)).max' hv
  else 1

private lemma dagRank_bounds_and_step {V : Finset ℕ} {rel : ℕ → ℕ → Prop} {h : ℕ}
    (hh1 : 1 ≤ h) (hno : ∀ v ∈ V, ¬ hasWalkEdges V rel h v) :
    (∀ v ∈ V, 1 ≤ dagRank V rel h v ∧ dagRank V rel h v ≤ h) ∧
    (∀ u ∈ V, ∀ v ∈ V, rel u v → dagRank V rel h u + 1 ≤ dagRank V rel h v) := by
  have hnonempty : ∀ v ∈ V,
      (Finset.filter (fun k => hasWalkEdges V rel k v) (Finset.range h)).Nonempty := by
    intro v hv
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hv⟩⟩
  refine ⟨?_, ?_⟩
  · intro v hv
    have hne := hnonempty v hv
    unfold dagRank
    rw [dif_pos hne]
    have hmem := Finset.max'_mem _ hne
    have hlt : (Finset.filter (fun k => hasWalkEdges V rel k v) (Finset.range h)).max' hne < h :=
      Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
    omega
  · intro u hu v hv hrel
    have hne_u := hnonempty u hu
    have hne_v := hnonempty v hv
    let ku := (Finset.filter (fun k => hasWalkEdges V rel k u) (Finset.range h)).max' hne_u
    have hku_mem := Finset.max'_mem _ hne_u
    have hku_lt : ku < h := Finset.mem_range.mp (Finset.mem_filter.mp hku_mem).1
    have hku_walk : hasWalkEdges V rel ku u := (Finset.mem_filter.mp hku_mem).2
    have hnext_walk : hasWalkEdges V rel (ku + 1) v := ⟨hv, u, hu, hku_walk, hrel⟩
    have hnext_lt : ku + 1 < h := by
      by_contra hge
      have heq : ku + 1 = h := by omega
      rw [heq] at hnext_walk
      exact hno v hv hnext_walk
    have hnext_mem : ku + 1 ∈
        Finset.filter (fun k => hasWalkEdges V rel k v) (Finset.range h) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnext_lt, hnext_walk⟩
    have hle_max : ku + 1 ≤
        (Finset.filter (fun k => hasWalkEdges V rel k v) (Finset.range h)).max' hne_v :=
      Finset.le_max' _ (ku + 1) hnext_mem
    unfold dagRank
    rw [dif_pos hne_u, dif_pos hne_v]
    change (1 + ku) + 1 ≤ 1 + _
    omega

/-- **Master Run-Length to Unmatched-Mass Inequality (`W1841` §3).**
If `1 ≤ h` and no directed walk of `h` edges (`h + 1` vertices) exists on date-`t` occupied
escaping sites using steps `1 ≤ j ≤ D`, then `escapeMass ≤ h * (tvExcess + tailMass D)`. -/
theorem escapeMass_le_mul_tvExcess_add_tailMass {ι : Type*}
    (S : Finset ι) (w : ι → ℝ) (x : ι → ℕ) (t D h : ℕ) (d : ι → ℕ)
    (hh1 : 1 ≤ h)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hd1 : ∀ i ∈ S, 1 ≤ d i)
    (hno_walk :
      ¬ ∃ g : ℕ → ℕ,
          (∀ r ≤ h, ∃ i ∈ S, UnboundedT₁ (x i) ∧ g r = Collatz.T₁^[t] (x i)) ∧
          (∀ r < h, ∃ j : ℕ, 1 ≤ j ∧ j ≤ D ∧ g (r + 1) = Collatz.T₁^[j] (g r))) :
    escapeMass S w x ≤ (h : ℝ) * (tvExcess S w x t d + tailMass S w x d D) := by
  let y : ι → ℕ := fun i => Collatz.T₁^[t] (x i)
  let z : ι → ℕ := fun i => Collatz.T₁^[t + d i] (x i)
  have hz_eq : ∀ i, z i = Collatz.T₁^[d i] (y i) := by
    intro i
    dsimp [y, z]
    rw [Nat.add_comm t (d i), Function.iterate_add_apply]
  let S_esc := S.filter (fun i => UnboundedT₁ (x i))
  let V_esc := S_esc.image y
  let S_matched := S_esc.filter (fun i => z i ∈ V_esc)
  let S_D := S_matched.filter (fun i => d i ≤ D)
  have hy_esc : ∀ i, UnboundedT₁ (y i) ↔ UnboundedT₁ (x i) :=
    fun i => unboundedT₁_iterate_iff (x i) t
  have hz_esc : ∀ i, UnboundedT₁ (z i) ↔ UnboundedT₁ (x i) :=
    fun i => unboundedT₁_iterate_iff (x i) (t + d i)
  have hy_mem_V : ∀ i ∈ S_esc, y i ∈ V_esc :=
    fun i hi => Finset.mem_image_of_mem y hi
  have hV_esc_unb : ∀ v ∈ V_esc, UnboundedT₁ v := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
    exact (hy_esc i).mpr (Finset.mem_filter.mp hi).2
  have hP_nonneg : ∀ v, 0 ≤ histP S w x t v :=
    fun v => Finset.sum_nonneg fun i hi => hw i (Finset.mem_filter.mp hi).1
  have hQ_nonneg : ∀ v, 0 ≤ histQ S w x t d v :=
    fun v => Finset.sum_nonneg fun i hi => hw i (Finset.mem_filter.mp hi).1
  have hP_zero_of_not_mem_V : ∀ v, UnboundedT₁ v → v ∉ V_esc → histP S w x t v = 0 := by
    intro v hv_unb hv_not
    unfold histP
    refine Finset.sum_eq_zero fun i hi => ?_
    rcases Finset.mem_filter.mp hi with ⟨hiS, hiy⟩
    exfalso
    apply hv_not
    have hiesc : UnboundedT₁ (x i) := (hy_esc i).mp (by dsimp [y]; rwa [hiy])
    rw [← hiy]
    exact Finset.mem_image_of_mem y (Finset.mem_filter.mpr ⟨hiS, hiesc⟩)
  have hP_esc : ∀ v ∈ V_esc, histP S w x t v = ∑ i ∈ S_esc.filter (fun i => y i = v), w i := by
    intro v hv
    have hvesc := hV_esc_unb v hv
    unfold histP
    congr 1
    ext i
    simp only [Finset.mem_filter, S_esc, y]
    exact ⟨fun ⟨hiS, heq⟩ => ⟨⟨hiS, (hy_esc i).mp (by dsimp [y]; rwa [heq])⟩, heq⟩,
           fun ⟨⟨hiS, _⟩, heq⟩ => ⟨hiS, heq⟩⟩
  have hQ_esc : ∀ v ∈ V_esc, histQ S w x t d v = ∑ i ∈ S_matched.filter (fun i => z i = v), w i := by
    intro v hv
    have hvesc := hV_esc_unb v hv
    unfold histQ
    congr 1
    ext i
    simp only [Finset.mem_filter, S_matched, S_esc, z]
    constructor
    · rintro ⟨hiS, rfl⟩
      exact ⟨⟨⟨hiS, (hz_esc i).mp hvesc⟩, hv⟩, rfl⟩
    · rintro ⟨⟨⟨hiS, _⟩, _⟩, heq⟩
      exact ⟨hiS, heq⟩
  let α : ℕ → ℝ := fun v =>
    if histQ S w x t d v = 0 then 0
    else min (histP S w x t v) (histQ S w x t d v) / histQ S w x t d v
  let f : ι → ℝ := fun i => α (z i) * w i
  have hα_bounds : ∀ v, 0 ≤ α v ∧ α v ≤ 1 := by
    intro v
    dsimp [α]
    by_cases hQ0 : histQ S w x t d v = 0
    · rw [if_pos hQ0]; norm_num
    · rw [if_neg hQ0]
      have hQ_pos : 0 < histQ S w x t d v := lt_of_le_of_ne (hQ_nonneg v) (Ne.symm hQ0)
      have hmin_nonneg : 0 ≤ min (histP S w x t v) (histQ S w x t d v) :=
        le_min (hP_nonneg v) (hQ_nonneg v)
      refine ⟨div_nonneg hmin_nonneg hQ_pos.le, ?_⟩
      rw [div_le_one hQ_pos]
      exact min_le_right _ _
  have hf_bounds : ∀ i ∈ S, 0 ≤ f i ∧ f i ≤ w i := by
    intro i hi
    have hwi := hw i hi
    obtain ⟨hα0, hα1⟩ := hα_bounds (z i)
    exact ⟨mul_nonneg hα0 hwi, by simpa using mul_le_mul_of_nonneg_right hα1 hwi⟩
  have hf_zero_outside : ∀ i ∈ S_esc, z i ∉ V_esc → f i = 0 := by
    intro i hi hnot
    have hzunb : UnboundedT₁ (z i) := (hz_esc i).mpr (Finset.mem_filter.mp hi).2
    have hP0 : histP S w x t (z i) = 0 := hP_zero_of_not_mem_V (z i) hzunb hnot
    have hα0 : α (z i) = 0 := by
      dsimp [α]
      split_ifs with hQ0
      · rfl
      · rw [hP0, min_eq_left (hQ_nonneg (z i)), zero_div]
    dsimp [f]
    rw [hα0, zero_mul]
  have hin_matched_eq : ∀ v ∈ V_esc,
      ∑ i ∈ S_matched.filter (fun i => z i = v), f i =
        min (histP S w x t v) (histQ S w x t d v) := by
    intro v hv
    have hcongr : ∑ i ∈ S_matched.filter (fun i => z i = v), f i =
        ∑ i ∈ S_matched.filter (fun i => z i = v), α v * w i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      dsimp [f]
      rw [(Finset.mem_filter.mp hi).2]
    rw [hcongr, ← Finset.mul_sum, ← hQ_esc v hv]
    dsimp [α]
    by_cases hQ0 : histQ S w x t d v = 0
    · rw [if_pos hQ0, hQ0, zero_mul, min_eq_right (hP_nonneg v)]
    · rw [if_neg hQ0, div_mul_cancel₀ _ hQ0]
  have hsum_P_Vesc : ∑ v ∈ V_esc, histP S w x t v = escapeMass S w x := by
    rw [Finset.sum_congr rfl (fun v hv => hP_esc v hv)]
    exact sum_fiberwise_eq S_esc V_esc y w hy_mem_V
  have hsum_f_matched : ∑ i ∈ S_matched, f i =
      ∑ v ∈ V_esc, min (histP S w x t v) (histQ S w x t d v) := by
    have hmap : ∀ i ∈ S_matched, z i ∈ V_esc := fun i hi => (Finset.mem_filter.mp hi).2
    rw [← sum_fiberwise_eq S_matched V_esc z f hmap]
    exact Finset.sum_congr rfl fun v hv => hin_matched_eq v hv
  have hp_min_eq : ∀ a b : ℝ, a - min a b = max (a - b) 0 := by
    intro a b
    rcases le_total a b with hab | hab
    · rw [min_eq_left hab, sub_self, max_eq_right (by linarith)]
    · rw [min_eq_right hab, max_eq_left (by linarith)]
  have hf_matched_lower : escapeMass S w x - tvExcess S w x t d ≤ ∑ i ∈ S_matched, f i := by
    have hdiff : escapeMass S w x - ∑ i ∈ S_matched, f i =
        ∑ v ∈ V_esc, max (histP S w x t v - histQ S w x t d v) 0 := by
      rw [← hsum_P_Vesc, hsum_f_matched, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ => hp_min_eq _ _
    have hsub : V_esc ⊆ activeSites S x t d := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem y (Finset.mem_filter.mp hi).1)
    have hle_tv : ∑ v ∈ V_esc, max (histP S w x t v - histQ S w x t d v) 0 ≤
        tvExcess S w x t d :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_max_right _ _
    linarith
  have hf_D_lower :
      escapeMass S w x - tvExcess S w x t d - tailMass S w x d D ≤ ∑ i ∈ S_D, f i := by
    have hsplit : ∑ i ∈ S_matched, f i =
        (∑ i ∈ S_D, f i) + ∑ i ∈ S_matched.filter (fun i => ¬ d i ≤ D), f i :=
      (Finset.sum_filter_add_sum_filter_not S_matched (fun i => d i ≤ D) f).symm
    have htail_le :
        ∑ i ∈ S_matched.filter (fun i => ¬ d i ≤ D), f i ≤ tailMass S w x d D := by
      unfold tailMass
      calc
        ∑ i ∈ S_matched.filter (fun i => ¬ d i ≤ D), f i ≤
            ∑ i ∈ S_matched.filter (fun i => ¬ d i ≤ D), w i :=
          Finset.sum_le_sum fun i hi =>
            (hf_bounds i (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1).1).2
        _ ≤ ∑ i ∈ S.filter (fun i => UnboundedT₁ (x i) ∧ D < d i), w i := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i hi _ =>
            hw i (Finset.mem_filter.mp hi).1
          intro i hi
          rcases Finset.mem_filter.mp hi with ⟨hiM, hnot⟩
          rcases Finset.mem_filter.mp (Finset.mem_filter.mp hiM).1 with ⟨hiS, hiesc⟩
          exact Finset.mem_filter.mpr ⟨hiS, hiesc, by omega⟩
    linarith
  let rel : ℕ → ℕ → Prop := fun u v => ∃ i ∈ S_D, y i = u ∧ z i = v
  have hno_rel : ∀ v ∈ V_esc, ¬ hasWalkEdges V_esc rel h v := by
    intro v _ hwalk
    obtain ⟨g, _, hgV, hgrel⟩ := exists_seq_of_hasWalkEdges h hwalk
    apply hno_walk
    refine ⟨g, ?_, ?_⟩
    · intro r hr
      rcases Finset.mem_image.mp (hgV r hr) with ⟨i, hi, hiy⟩
      rcases Finset.mem_filter.mp hi with ⟨hiS, hiesc⟩
      exact ⟨i, hiS, hiesc, hiy.symm⟩
    · intro r hr
      rcases hgrel r hr with ⟨i, hiSD, hgy, hgz⟩
      rcases Finset.mem_filter.mp hiSD with ⟨hiM, hiD⟩
      have hiS := (Finset.mem_filter.mp (Finset.mem_filter.mp hiM).1).1
      exact ⟨d i, hd1 i hiS, hiD, by rw [← hgz, ← hgy]; exact hz_eq i⟩
  obtain ⟨hrk_bounds, hrk_step⟩ := dagRank_bounds_and_step hh1 hno_rel
  let rk := dagRank V_esc rel h
  let in_D : ℕ → ℝ := fun v => ∑ i ∈ S_D.filter (fun i => z i = v), f i
  let out_D : ℕ → ℝ := fun v => ∑ i ∈ S_D.filter (fun i => y i = v), f i
  have hSD_S : ∀ i ∈ S_D, i ∈ S :=
    fun i hi => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1).1
  have hSD_y_V : ∀ i ∈ S_D, y i ∈ V_esc :=
    fun i hi => hy_mem_V i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
  have hSD_z_V : ∀ i ∈ S_D, z i ∈ V_esc :=
    fun i hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
  have hin_D_le : ∀ v ∈ V_esc, in_D v ≤ histP S w x t v := by
    intro v hv
    calc
      in_D v ≤ ∑ i ∈ S_matched.filter (fun i => z i = v), f i := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i hi _ =>
          (hf_bounds i (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1).1).1
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiSD, hiz⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiSD).1, hiz⟩
      _ = min (histP S w x t v) (histQ S w x t d v) := hin_matched_eq v hv
      _ ≤ histP S w x t v := min_le_left _ _
  have hout_D_le : ∀ v ∈ V_esc, out_D v ≤ histP S w x t v := by
    intro v hv
    rw [hP_esc v hv]
    calc
      out_D v ≤ ∑ i ∈ S_esc.filter (fun i => y i = v), f i := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i hi _ =>
          (hf_bounds i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1).1
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiSD, hiy⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hiSD).1).1, hiy⟩
      _ ≤ ∑ i ∈ S_esc.filter (fun i => y i = v), w i :=
        Finset.sum_le_sum fun i hi =>
          (hf_bounds i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1).2
  have hsum_out_D : ∑ v ∈ V_esc, out_D v = ∑ i ∈ S_D, f i :=
    sum_fiberwise_eq S_D V_esc y f hSD_y_V
  have htele_z : ∑ i ∈ S_D, ((rk (z i) : ℝ) - 1) * f i =
      ∑ v ∈ V_esc, ((rk v : ℝ) - 1) * in_D v := by
    rw [← sum_fiberwise_eq S_D V_esc z (fun i => ((rk (z i) : ℝ) - 1) * f i) hSD_z_V]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]
  have htele_y : ∑ i ∈ S_D, ((rk (y i) : ℝ) - 1) * f i =
      ∑ v ∈ V_esc, ((rk v : ℝ) - 1) * out_D v := by
    rw [← sum_fiberwise_eq S_D V_esc y (fun i => ((rk (y i) : ℝ) - 1) * f i) hSD_y_V]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]
  have hf_D_upper : ∑ i ∈ S_D, f i ≤ ((h : ℝ) - 1) * (escapeMass S w x - ∑ i ∈ S_D, f i) := by
    calc
      ∑ i ∈ S_D, f i ≤ ∑ i ∈ S_D, (((rk (z i) : ℝ) - 1) - ((rk (y i) : ℝ) - 1)) * f i := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hstep_i : rk (y i) + 1 ≤ rk (z i) :=
          hrk_step (y i) (hSD_y_V i hi) (z i) (hSD_z_V i hi) ⟨i, hi, rfl, rfl⟩
        have h1_le : (1 : ℝ) ≤ ((rk (z i) : ℝ) - 1) - ((rk (y i) : ℝ) - 1) := by
          have hcast : ((rk (y i) : ℝ) + 1) ≤ (rk (z i) : ℝ) := by exact_mod_cast hstep_i
          linarith
        have hfi_nonneg : 0 ≤ f i := (hf_bounds i (hSD_S i hi)).1
        simpa using mul_le_mul_of_nonneg_right h1_le hfi_nonneg
      _ = (∑ i ∈ S_D, ((rk (z i) : ℝ) - 1) * f i) -
            (∑ i ∈ S_D, ((rk (y i) : ℝ) - 1) * f i) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ v ∈ V_esc, ((rk v : ℝ) - 1) * (in_D v - out_D v) := by
        rw [htele_z, htele_y, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ => by ring
      _ ≤ ∑ v ∈ V_esc, ((h : ℝ) - 1) * (histP S w x t v - out_D v) := by
        refine Finset.sum_le_sum fun v hv => ?_
        obtain ⟨hrk1, hrkh⟩ := hrk_bounds v hv
        have hrk_nonneg : (0 : ℝ) ≤ (rk v : ℝ) - 1 := by
          have : (1 : ℝ) ≤ rk v := by exact_mod_cast hrk1
          linarith
        have hrk_le_h : (rk v : ℝ) - 1 ≤ (h : ℝ) - 1 := by
          have : (rk v : ℝ) ≤ h := by exact_mod_cast hrkh
          linarith
        have hin_le := hin_D_le v hv
        have hout_nonneg : 0 ≤ histP S w x t v - out_D v := sub_nonneg.mpr (hout_D_le v hv)
        calc
          ((rk v : ℝ) - 1) * (in_D v - out_D v) ≤
              ((rk v : ℝ) - 1) * (histP S w x t v - out_D v) :=
            mul_le_mul_of_nonneg_left (by linarith) hrk_nonneg
          _ ≤ ((h : ℝ) - 1) * (histP S w x t v - out_D v) :=
            mul_le_mul_of_nonneg_right hrk_le_h hout_nonneg
      _ = ((h : ℝ) - 1) * (escapeMass S w x - ∑ i ∈ S_D, f i) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum_P_Vesc, hsum_out_D]
  have hhR_pos : (1 : ℝ) ≤ h := by exact_mod_cast hh1
  nlinarith

/-- General combination of `phase_localization_of_product_bound`, `phase_chain_length_le_of_direct`,
and `escapeMass_le_mul_tvExcess_add_tailMass` for any product bound `B` and `direct` certificate. -/
theorem escapeMass_le_of_direct_and_product_bound {ι : Type*}
    (S : Finset ι) (w : ι → ℝ) (x : ι → ℕ) (t D fuel h : ℕ) (d : ι → ℕ)
    {L B : ℝ} {r : PosFrac}
    (hL : 0 < L)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hx_pos : ∀ i ∈ S, UnboundedT₁ (x i) → 0 < x i)
    (hband : ∀ i ∈ S, UnboundedT₁ (x i) → InTernaryBand L (x i))
    (hprod : ∀ i ∈ S, UnboundedT₁ (x i) → ∀ M : ℕ, (oddProduct (x i) M : ℝ) ≤ B)
    (hd1 : ∀ i ∈ S, 1 ≤ d i)
    (hr_num : 0 < r.num) (hr_den : 0 < r.den)
    (hr_eq : r.toReal = (25 / 24 : ℝ) * B)
    (hr1 : 1 < r.toReal) (hr3 : r.toReal ≤ 3)
    (hcert : directMaxVertices r D fuel = some h) :
    escapeMass S w x ≤ (h : ℝ) * (tvExcess S w x t d + tailMass S w x d D) := by
  obtain ⟨hh1, hchain⟩ := phase_chain_length_le_of_direct hr_num hr_den hr1 hr3 hcert
  refine escapeMass_le_mul_tvExcess_add_tailMass S w x t D h d hh1 hw hd1 ?_
  rintro ⟨g, hg_occ, hg_edg⟩
  have hlen : h + 1 ≤ h := by
    refine hchain hL t h g ?_ hg_edg
    intro k hk
    rcases hg_occ k hk with ⟨i, hiS, hiesc, hgy⟩
    have hipos := hx_pos i hiS hiesc
    have hiB := hprod i hiS hiesc
    have hibdd := bddAbove_of_forall_oddProduct_le hiB
    refine ⟨?_, ?_, ?_⟩
    · rw [hgy]; exact iterate_T₁_pos hipos t
    · rw [hgy]; exact bddAbove_oddProduct_iterate hipos hibdd t
    · rw [hgy, hr_eq]
      exact phase_localization_of_product_bound hipos hL (hband i hiS hiesc) hiB t
  omega

/-- **`W1841` §1 Eq. (1), First Boxed Inequality (`D = 2, h = 1`): `escapeMass ≤ TV + tailMass 2`.** -/
theorem escapeMass_le_tvExcess_add_tailMass_two {ι : Type*}
    (S : Finset ι) (w : ι → ℝ) (x : ι → ℕ) (t : ℕ) (d : ι → ℕ) {L : ℝ}
    (hL : 0 < L)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hx_pos : ∀ i ∈ S, UnboundedT₁ (x i) → 0 < x i)
    (hband : ∀ i ∈ S, UnboundedT₁ (x i) → InTernaryBand L (x i))
    (hprod : ∀ i ∈ S, UnboundedT₁ (x i) → ∀ M : ℕ, (oddProduct (x i) M : ℝ) ≤ 11343 / 10000)
    (hd1 : ∀ i ∈ S, 1 ≤ d i) :
    escapeMass S w x ≤ tvExcess S w x t d + tailMass S w x d 2 := by
  have hr : (PosFrac.mk 3781 3200).toReal = (25 / 24 : ℝ) * (11343 / 10000) := by
    unfold PosFrac.toReal; norm_num
  have h := escapeMass_le_of_direct_and_product_bound S w x t 2 500 1 d
    hL hw hx_pos hband hprod hd1 (r := ⟨3781, 3200⟩)
    (by norm_num) (by norm_num) hr (by rw [hr]; norm_num) (by rw [hr]; norm_num)
    directMaxVertices_N2622_two
  simpa using h

/-- **`W1841` §1 Eq. (1), Second Boxed Inequality (`D = 7, h = 2`): `escapeMass ≤ 2 * (TV + tailMass 7)`.** -/
theorem escapeMass_le_two_mul_tvExcess_add_tailMass_seven {ι : Type*}
    (S : Finset ι) (w : ι → ℝ) (x : ι → ℕ) (t : ℕ) (d : ι → ℕ) {L : ℝ}
    (hL : 0 < L)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hx_pos : ∀ i ∈ S, UnboundedT₁ (x i) → 0 < x i)
    (hband : ∀ i ∈ S, UnboundedT₁ (x i) → InTernaryBand L (x i))
    (hprod : ∀ i ∈ S, UnboundedT₁ (x i) → ∀ M : ℕ, (oddProduct (x i) M : ℝ) ≤ 11343 / 10000)
    (hd1 : ∀ i ∈ S, 1 ≤ d i) :
    escapeMass S w x ≤ 2 * (tvExcess S w x t d + tailMass S w x d 7) := by
  have hr : (PosFrac.mk 3781 3200).toReal = (25 / 24 : ℝ) * (11343 / 10000) := by
    unfold PosFrac.toReal; norm_num
  have h := escapeMass_le_of_direct_and_product_bound S w x t 7 500 2 d
    hL hw hx_pos hband hprod hd1 (r := ⟨3781, 3200⟩)
    (by norm_num) (by norm_num) hr (by rw [hr]; norm_num) (by rw [hr]; norm_num)
    directMaxVertices_N2622_seven
  simpa using h

/-- **Looser `N2630` Seven-Step Inequality (`B = 32 / 27, D = 7, h = 4`): `escapeMass ≤ 4 * (TV + tailMass 7)`.** -/
theorem escapeMass_le_four_mul_tvExcess_add_tailMass_seven_N2630 {ι : Type*}
    (S : Finset ι) (w : ι → ℝ) (x : ι → ℕ) (t : ℕ) (d : ι → ℕ) {L : ℝ}
    (hL : 0 < L)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hx_pos : ∀ i ∈ S, UnboundedT₁ (x i) → 0 < x i)
    (hband : ∀ i ∈ S, UnboundedT₁ (x i) → InTernaryBand L (x i))
    (hprod : ∀ i ∈ S, UnboundedT₁ (x i) → ∀ M : ℕ, (oddProduct (x i) M : ℝ) ≤ 32 / 27)
    (hd1 : ∀ i ∈ S, 1 ≤ d i) :
    escapeMass S w x ≤ 4 * (tvExcess S w x t d + tailMass S w x d 7) := by
  have hr : (PosFrac.mk 100 81).toReal = (25 / 24 : ℝ) * (32 / 27) := by
    unfold PosFrac.toReal; norm_num
  have h := escapeMass_le_of_direct_and_product_bound S w x t 7 500 4 d
    hL hw hx_pos hband hprod hd1 (r := ⟨100, 81⟩)
    (by norm_num) (by norm_num) hr (by rw [hr]; norm_num) (by rw [hr]; norm_num)
    directMaxVertices_N2630_seven.2
  simpa using h

/-- **`W1841` §1 Eq. (1), Third Boxed Inequality (`D = 10, h = 87`): `escapeMass ≤ 87 * (TV + tailMass 10)`.** -/
theorem escapeMass_le_87_mul_tvExcess_add_tailMass_ten {ι : Type*}
    (S : Finset ι) (w : ι → ℝ) (x : ι → ℕ) (t : ℕ) (d : ι → ℕ) {L : ℝ}
    (hL : 0 < L)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hx_pos : ∀ i ∈ S, UnboundedT₁ (x i) → 0 < x i)
    (hband : ∀ i ∈ S, UnboundedT₁ (x i) → InTernaryBand L (x i))
    (hprod : ∀ i ∈ S, UnboundedT₁ (x i) → ∀ M : ℕ, (oddProduct (x i) M : ℝ) ≤ 11343 / 10000)
    (hd1 : ∀ i ∈ S, 1 ≤ d i) :
    escapeMass S w x ≤ 87 * (tvExcess S w x t d + tailMass S w x d 10) := by
  have hr : (PosFrac.mk 3781 3200).toReal = (25 / 24 : ℝ) * (11343 / 10000) := by
    unfold PosFrac.toReal; norm_num
  have h := escapeMass_le_of_direct_and_product_bound S w x t 10 500 87 d
    hL hw hx_pos hband hprod hd1 (r := ⟨3781, 3200⟩)
    (by norm_num) (by norm_num) hr (by rw [hr]; norm_num) (by rw [hr]; norm_num)
    directMaxVertices_N2622_ten
  simpa using h

/-- **`W1841` §1 / `N4530` Ten-Step Bounded-Advance Corollary (`p ≤ 87 V`)**:
whenever every advance satisfies `1 ≤ d i ≤ 10`, `escapeMass ≤ 87 * tvExcess`. -/
theorem escapeMass_le_87_mul_tvExcess_of_le_ten {ι : Type*}
    (S : Finset ι) (w : ι → ℝ) (x : ι → ℕ) (t : ℕ) (d : ι → ℕ) {L : ℝ}
    (hL : 0 < L)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hx_pos : ∀ i ∈ S, UnboundedT₁ (x i) → 0 < x i)
    (hband : ∀ i ∈ S, UnboundedT₁ (x i) → InTernaryBand L (x i))
    (hprod : ∀ i ∈ S, UnboundedT₁ (x i) → ∀ M : ℕ, (oddProduct (x i) M : ℝ) ≤ 11343 / 10000)
    (hd1 : ∀ i ∈ S, 1 ≤ d i)
    (hd10 : ∀ i ∈ S, d i ≤ 10) :
    escapeMass S w x ≤ 87 * tvExcess S w x t d := by
  have htail0 : tailMass S w x d 10 = 0 := by
    unfold tailMass
    refine Finset.sum_eq_zero fun i hi => ?_
    rcases Finset.mem_filter.mp hi with ⟨hiS, _, hgt⟩
    have := hd10 i hiS
    omega
  have h := escapeMass_le_87_mul_tvExcess_add_tailMass_ten S w x t d hL hw hx_pos hband hprod hd1
  rwa [htail0, add_zero] at h

/-! ### §4B. `W1841` §4 Eq. (4) — Mean-Delay Lower Bound & `(s = 84, m_84 = 13)` Certificate -/

/-- Block-frequency bound `m_s`: for every real phase `u > 0`, at most `m_s` indices `0 ≤ j < s`
place `u / 2 ^ j` inside `[1, R)` modulo integer powers of `3`. -/
def HasBlockHitBound (R : ℝ) (s m_s : ℕ) : Prop :=
  ∀ u : ℝ, 0 < u →
    ((Finset.range s).filter fun j =>
      ∃ k : ℤ, 1 ≤ (u / (2 : ℝ) ^ j) * (3 : ℝ) ^ k ∧
               (u / (2 : ℝ) ^ j) * (3 : ℝ) ^ k < R).card ≤ m_s

private inductive IsEdgeWalk {ι : Type*} (V : Finset ℕ) (E : Finset ι) (src dst : ι → ℕ) :
    List ι → ℕ → ℕ → Prop
  | nil {v : ℕ} (hv : v ∈ V) : IsEdgeWalk V E src dst [] v v
  | cons {e : ι} {es : List ι} {u w : ℕ} (he : e ∈ E) (hsrc_e : src e = u)
      (htl : IsEdgeWalk V E src dst es (dst e) w) :
      IsEdgeWalk V E src dst (e :: es) u w

private lemma isEdgeWalk_endpoints_mem {ι : Type*} {V : Finset ℕ} {E : Finset ι}
    {src dst : ι → ℕ} (hsrc : ∀ i ∈ E, src i ∈ V)
    {es : List ι} {u w : ℕ} (hw : IsEdgeWalk V E src dst es u w) :
    u ∈ V ∧ w ∈ V := by
  induction hw with
  | nil hv => exact ⟨hv, hv⟩
  | cons he hsrc_e _ ih => exact ⟨hsrc_e ▸ hsrc _ he, ih.2⟩

private lemma isEdgeWalk_mono {ι : Type*} {V : Finset ℕ} {E₁ E₂ : Finset ι}
    {src dst : ι → ℕ} (hsub : E₁ ⊆ E₂)
    {es : List ι} {u w : ℕ} (hw : IsEdgeWalk V E₁ src dst es u w) :
    IsEdgeWalk V E₂ src dst es u w := by
  induction hw with
  | nil hv => exact .nil hv
  | cons he hsrc_e _ ih => exact .cons (hsub he) hsrc_e ih

private lemma isEdgeWalk_append {ι : Type*} {V : Finset ℕ} {E : Finset ι}
    {src dst : ι → ℕ} {es₁ es₂ : List ι} {u v w : ℕ}
    (hw₁ : IsEdgeWalk V E src dst es₁ u v) (hw₂ : IsEdgeWalk V E src dst es₂ v w) :
    IsEdgeWalk V E src dst (es₁ ++ es₂) u w := by
  induction hw₁ with
  | nil _ => simpa using hw₂
  | cons he hsrc_e _ ih => exact .cons he hsrc_e (ih hw₂)

private lemma isEdgeWalk_mem_E {ι : Type*} {V : Finset ℕ} {E : Finset ι}
    {src dst : ι → ℕ} {es : List ι} {u w : ℕ}
    (hw : IsEdgeWalk V E src dst es u w) : ∀ e ∈ es, e ∈ E := by
  induction hw with
  | nil _ => intro e he; cases he
  | cons he _ _ ih =>
    intro e' he'
    rcases List.mem_cons.mp he' with rfl | htl
    · exact he
    · exact ih e' htl

private lemma isEdgeWalk_verts_eq {ι : Type*} {V : Finset ℕ} {E : Finset ι}
    {src dst : ι → ℕ} {es : List ι} {u w : ℕ}
    (hw : IsEdgeWalk V E src dst es u w) :
    u :: es.map dst = es.map src ++ [w] := by
  induction hw with
  | nil _ => rfl
  | cons _ hsrc_e _ ih =>
    simp only [List.map_cons, List.cons_append]
    rw [← hsrc_e, ih]

private lemma isEdgeWalk_nodup_and_rk {ι : Type*} {V : Finset ℕ} {E : Finset ι}
    {src dst : ι → ℕ} {rk : ℕ → ℕ} (hrk : ∀ i ∈ E, rk (src i) < rk (dst i))
    {es : List ι} {u w : ℕ} (hw : IsEdgeWalk V E src dst es u w) :
    (∀ v ∈ es.map dst, rk u < rk v) ∧ (u :: es.map dst).Nodup ∧ es.Nodup := by
  induction hw with
  | nil _ =>
    exact ⟨fun _ h => by simp at h, ⟨List.nodup_singleton _, List.nodup_nil⟩⟩
  | @cons e' es' u' _ he hsrc_e _ ih =>
    obtain ⟨hgt_tl, hnodup_v, hnodup_e⟩ := ih
    have hstep_rk : rk u' < rk (dst e') := hsrc_e ▸ hrk e' he
    have hgt_all : ∀ v ∈ (e' :: es').map dst, rk u' < rk v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hmem
      · exact hstep_rk
      · exact lt_trans hstep_rk (hgt_tl v hmem)
    refine ⟨hgt_all, ?_, ?_⟩
    · exact List.nodup_cons.mpr ⟨fun hmem => lt_irrefl _ (hgt_all u' hmem), hnodup_v⟩
    · refine List.nodup_cons.mpr ⟨fun hmem => ?_, hnodup_e⟩
      have hdst_mem : dst e' ∈ List.map dst es' := List.mem_map_of_mem hmem
      exact lt_irrefl _ (hgt_tl (dst e') hdst_mem)

private lemma injOn_of_nodup_map {α β : Type*} {g : α → β} {l : List α}
    (hnodup : (l.map g).Nodup) : ∀ a ∈ l, ∀ b ∈ l, g a = g b → a = b := by
  induction l with
  | nil => intro a ha; cases ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨hx_not, hxs⟩ := hnodup
    intro a ha b hb heq
    rcases List.mem_cons.mp ha with rfl | ha_tl <;>
      rcases List.mem_cons.mp hb with rfl | hb_tl
    · rfl
    · exfalso; apply hx_not; rw [heq]; exact List.mem_map_of_mem hb_tl
    · exfalso; apply hx_not; rw [← heq]; exact List.mem_map_of_mem ha_tl
    · exact ih hxs a ha_tl b hb_tl heq

private lemma exists_maximal_walk {ι : Type*} (V : Finset ℕ) (E_pos : Finset ι)
    (src dst : ι → ℕ) (rk : ℕ → ℕ)
    (hsrc : ∀ i ∈ E_pos, src i ∈ V) (hdst : ∀ i ∈ E_pos, dst i ∈ V)
    (hrk : ∀ i ∈ E_pos, rk (src i) < rk (dst i))
    (hne : E_pos.Nonempty) :
    ∃ (es : List ι) (u w : ℕ),
      es ≠ [] ∧
      IsEdgeWalk V E_pos src dst es u w ∧
      (∀ i ∈ E_pos, dst i ≠ u) ∧
      (∀ i ∈ E_pos, src i ≠ w) := by
  let B := V.sup rk
  have hle_B : ∀ v ∈ V, rk v ≤ B := fun v hv => Finset.le_sup (f := rk) hv
  have hfwd : ∀ (rem : ℕ) (v : ℕ), v ∈ V → B - rk v ≤ rem →
      ∃ (es : List ι) (w : ℕ), IsEdgeWalk V E_pos src dst es v w ∧ ∀ i ∈ E_pos, src i ≠ w := by
    intro rem
    induction rem with
    | zero =>
      intro v hv hrem
      refine ⟨[], v, .nil hv, ?_⟩
      intro i hi hsrc_i
      have hdst_V := hdst i hi
      have h1 : rk (dst i) ≤ B := hle_B (dst i) hdst_V
      have h2 : rk v < rk (dst i) := hsrc_i ▸ hrk i hi
      omega
    | succ rem ih =>
      intro v hv hrem
      by_cases hex : ∃ e ∈ E_pos, src e = v
      · rcases hex with ⟨e, he, hse⟩
        have hdst_V := hdst e he
        have h1 : rk (dst e) ≤ B := hle_B (dst e) hdst_V
        have h2 : rk v < rk (dst e) := hse ▸ hrk e he
        obtain ⟨es', w, hw', hmax⟩ := ih (dst e) hdst_V (by omega)
        exact ⟨e :: es', w, .cons he hse hw', hmax⟩
      · refine ⟨[], v, .nil hv, ?_⟩
        intro i hi hsi
        exact hex ⟨i, hi, hsi⟩
  have hbwd : ∀ (rem : ℕ) (v : ℕ), v ∈ V → rk v ≤ rem →
      ∃ (es : List ι) (u : ℕ), IsEdgeWalk V E_pos src dst es u v ∧ ∀ i ∈ E_pos, dst i ≠ u := by
    intro rem
    induction rem with
    | zero =>
      intro v hv hrem
      refine ⟨[], v, .nil hv, ?_⟩
      intro i hi hdi
      have h2 : rk (src i) < rk v := hdi ▸ hrk i hi
      omega
    | succ rem ih =>
      intro v hv hrem
      by_cases hex : ∃ e ∈ E_pos, dst e = v
      · rcases hex with ⟨e, he, hde⟩
        have hsrc_V := hsrc e he
        have h2 : rk (src e) < rk v := hde ▸ hrk e he
        obtain ⟨es', u, hw', hmin⟩ := ih (src e) hsrc_V (by omega)
        have hsingle : IsEdgeWalk V E_pos src dst [e] (src e) v :=
          .cons he rfl (by rw [hde]; exact .nil hv)
        exact ⟨es' ++ [e], u, isEdgeWalk_append hw' hsingle, hmin⟩
      · refine ⟨[], v, .nil hv, ?_⟩
        intro i hi hdi
        exact hex ⟨i, hi, hdi⟩
  rcases hne with ⟨e₀, he₀⟩
  obtain ⟨es_b, u, hwb, hmin_u⟩ := hbwd (rk (src e₀)) (src e₀) (hsrc e₀ he₀) le_rfl
  obtain ⟨es_f, w, hwf, hmax_w⟩ := hfwd (B - rk (dst e₀)) (dst e₀) (hdst e₀ he₀) le_rfl
  refine ⟨es_b ++ (e₀ :: es_f), u, w, ?_, isEdgeWalk_append hwb (.cons he₀ rfl hwf), hmin_u, hmax_w⟩
  intro hemp
  have : e₀ ∈ es_b ++ (e₀ :: es_f) := List.mem_append_right _ List.mem_cons_self
  rw [hemp] at this
  cases this

/-- Abstract DAG flow-cost lower bound proved by greedy maximal-path stripping (`W1841` §4). -/
private lemma dag_flow_cost_lower_bound {ι : Type*}
    (V : Finset ℕ) (E : Finset ι) (src dst : ι → ℕ) (rk : ℕ → ℕ) (c : ι → ℝ) (α β : ℝ)
    (hsrc : ∀ i ∈ E, src i ∈ V) (hdst : ∀ i ∈ E, dst i ∈ V)
    (hrk : ∀ i ∈ E, rk (src i) < rk (dst i))
    (hαβ : α ≤ β)
    (hwalk_cost : ∀ (es : List ι) (u w : ℕ),
      IsEdgeWalk V E src dst es u w → α * ((es.length + 1 : ℕ) : ℝ) - β ≤ (es.map c).sum) :
    ∀ (f : ι → ℝ) (P : ℕ → ℝ),
      (∀ i ∈ E, 0 ≤ f i) →
      (∀ v ∈ V, (∑ i ∈ E.filter (fun i => dst i = v), f i) ≤ P v) →
      (∀ v ∈ V, (∑ i ∈ E.filter (fun i => src i = v), f i) ≤ P v) →
      α * (∑ v ∈ V, P v) -
          β * (∑ v ∈ V, (P v - ∑ i ∈ E.filter (fun i => dst i = v), f i)) ≤
        ∑ i ∈ E, c i * f i := by
  classical
  suffices hmain : ∀ (m : ℕ) (f : ι → ℝ) (P : ℕ → ℝ),
      (E.filter (fun i => 0 < f i)).card = m →
      (∀ i ∈ E, 0 ≤ f i) →
      (∀ v ∈ V, (∑ i ∈ E.filter (fun i => dst i = v), f i) ≤ P v) →
      (∀ v ∈ V, (∑ i ∈ E.filter (fun i => src i = v), f i) ≤ P v) →
      α * (∑ v ∈ V, P v) -
          β * (∑ v ∈ V, (P v - ∑ i ∈ E.filter (fun i => dst i = v), f i)) ≤
        ∑ i ∈ E, c i * f i by
    intro f P hf hin hout
    exact hmain _ f P rfl hf hin hout
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro f P hcard hf hin hout
    let E_pos := E.filter (fun i => 0 < f i)
    have hf_zero_of_not_pos : ∀ i ∈ E, i ∉ E_pos → f i = 0 := by
      intro i hi hnot
      have h0 := hf i hi
      by_contra hne
      apply hnot
      exact Finset.mem_filter.mpr ⟨hi, lt_of_le_of_ne h0 (Ne.symm hne)⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hf0 : ∀ i ∈ E, f i = 0 := by
        intro i hi
        refine hf_zero_of_not_pos i hi ?_
        have hemp : E_pos = ∅ := Finset.card_eq_zero.mp hcard
        rw [hemp]
        exact Finset.notMem_empty i
      have hin0 : ∀ v ∈ V, (∑ i ∈ E.filter (fun i => dst i = v), f i) = 0 :=
        fun v _ => Finset.sum_eq_zero fun i hi => hf0 i (Finset.mem_filter.mp hi).1
      have hP_nonneg : 0 ≤ ∑ v ∈ V, P v := by
        refine Finset.sum_nonneg fun v hv => ?_
        have := hin v hv
        rw [hin0 v hv] at this
        exact this
      have hsum_in : ∑ v ∈ V, (P v - ∑ i ∈ E.filter (fun i => dst i = v), f i) = ∑ v ∈ V, P v := by
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [hin0 v hv, sub_zero]
      have hsum_c : ∑ i ∈ E, c i * f i = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hf0 i hi, mul_zero]
      rw [hsum_in, hsum_c]
      nlinarith
    · have hne : E_pos.Nonempty := Finset.card_pos.mp (hcard ▸ hm_pos)
      have hsrc_pos : ∀ i ∈ E_pos, src i ∈ V := fun i hi => hsrc i (Finset.mem_filter.mp hi).1
      have hdst_pos : ∀ i ∈ E_pos, dst i ∈ V := fun i hi => hdst i (Finset.mem_filter.mp hi).1
      have hrk_pos : ∀ i ∈ E_pos, rk (src i) < rk (dst i) :=
        fun i hi => hrk i (Finset.mem_filter.mp hi).1
      obtain ⟨es, u, w, hes_ne, hwalk_pos, hno_in_u, hno_out_w⟩ :=
        exists_maximal_walk V E_pos src dst rk hsrc_pos hdst_pos hrk_pos hne
      have hwalk_E : IsEdgeWalk V E src dst es u w :=
        isEdgeWalk_mono (Finset.filter_subset _ _) hwalk_pos
      have hes_mem_pos : ∀ e ∈ es, e ∈ E_pos := isEdgeWalk_mem_E hwalk_pos
      have hes_mem_E : ∀ e ∈ es, e ∈ E := isEdgeWalk_mem_E hwalk_E
      obtain ⟨_, hnodup_verts, hnodup_es⟩ := isEdgeWalk_nodup_and_rk hrk hwalk_E
      have hverts_eq := isEdgeWalk_verts_eq hwalk_E
      obtain ⟨hu_V, hw_V⟩ := isEdgeWalk_endpoints_mem hsrc hwalk_E
      -- Pick bottleneck edge e_min ∈ es minimizing f
      have hes_fin_ne : es.toFinset.Nonempty := by
        rcases List.exists_cons_of_ne_nil hes_ne with ⟨hd, tl, hcons⟩
        refine ⟨hd, List.mem_toFinset.mpr ?_⟩
        rw [hcons]; exact List.mem_cons_self
      obtain ⟨e_min, he_min_fin, he_min_le⟩ := es.toFinset.exists_min_image f hes_fin_ne
      have he_min_es : e_min ∈ es := List.mem_toFinset.mp he_min_fin
      let μ := f e_min
      have hμ_pos : 0 < μ := (Finset.mem_filter.mp (hes_mem_pos e_min he_min_es)).2
      have hμ_le : ∀ e ∈ es, μ ≤ f e := fun e he => he_min_le e (List.mem_toFinset.mpr he)
      let verts := u :: es.map dst
      have hverts_V : ∀ v ∈ verts, v ∈ V := by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hmem
        · exact hu_V
        · rcases List.mem_map.mp hmem with ⟨e, he, rfl⟩
          exact hdst e (hes_mem_E e he)
      let f' : ι → ℝ := fun i => if i ∈ es then f i - μ else f i
      let P' : ℕ → ℝ := fun v => if v ∈ verts then P v - μ else P v
      have hf'_nonneg : ∀ i ∈ E, 0 ≤ f' i := by
        intro i hi
        dsimp [f']
        split_ifs with hmem
        · linarith [hμ_le i hmem]
        · exact hf i hi
      -- Strictly fewer positive-flow edges in f'
      have hcard_lt : (E.filter (fun i => 0 < f' i)).card < m := by
        rw [← hcard]
        refine Finset.card_lt_card ⟨?_, ?_⟩
        · intro i hi
          rcases Finset.mem_filter.mp hi with ⟨hiE, hfi'_pos⟩
          refine Finset.mem_filter.mpr ⟨hiE, ?_⟩
          dsimp [f'] at hfi'_pos
          split_ifs at hfi'_pos
          · linarith
          · exact hfi'_pos
        · intro hsub_rev
          have hmem : e_min ∈ E.filter (fun i => 0 < f' i) :=
            hsub_rev (hes_mem_pos e_min he_min_es)
          have hpos' : 0 < f' e_min := (Finset.mem_filter.mp hmem).2
          dsimp [f', μ] at hpos'
          rw [if_pos he_min_es, sub_self] at hpos'
          exact lt_irrefl 0 hpos'
      -- Exact incoming and outgoing sum shifts
      have hnodup_dst : (es.map dst).Nodup := (List.nodup_cons.mp hnodup_verts).2
      have hu_not_dst : u ∉ es.map dst := (List.nodup_cons.mp hnodup_verts).1
      have hnodup_src_w : (es.map src ++ [w]).Nodup := hverts_eq ▸ hnodup_verts
      have hnodup_src : (es.map src).Nodup := (List.nodup_append.mp hnodup_src_w).1
      have hw_not_src : w ∉ es.map src := by
        intro hmem
        exact (List.nodup_append.mp hnodup_src_w).2.2 _ hmem w (List.mem_singleton.mpr rfl) rfl
      have hshift_fiber : ∀ (g : ι → ℕ), (es.map g).Nodup → ∀ v : ℕ,
          ∑ i ∈ E.filter (fun i => g i = v), f' i =
            if v ∈ es.map g then (∑ i ∈ E.filter (fun i => g i = v), f i) - μ
            else ∑ i ∈ E.filter (fun i => g i = v), f i := by
        intro g hgnodup v
        by_cases hv_mem : v ∈ es.map g
        · rw [if_pos hv_mem]
          rcases List.mem_map.mp hv_mem with ⟨e_v, he_v_es, rfl⟩
          have he_v_filt : e_v ∈ E.filter (fun i => g i = g e_v) :=
            Finset.mem_filter.mpr ⟨hes_mem_E e_v he_v_es, rfl⟩
          have hinj := injOn_of_nodup_map hgnodup
          rw [← Finset.add_sum_erase _ f' he_v_filt, ← Finset.add_sum_erase _ f he_v_filt]
          have herase_eq :
              ∑ i ∈ (E.filter (fun i => g i = g e_v)).erase e_v, f' i =
                ∑ i ∈ (E.filter (fun i => g i = g e_v)).erase e_v, f i := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rcases Finset.mem_erase.mp hi with ⟨hne_ev, hi_filt⟩
            have hgi : g i = g e_v := (Finset.mem_filter.mp hi_filt).2
            have hi_not_es : i ∉ es := fun hi_es => hne_ev (hinj i hi_es e_v he_v_es hgi)
            dsimp [f']
            rw [if_neg hi_not_es]
          rw [herase_eq]
          dsimp [f']
          rw [if_pos he_v_es]
          ring
        · rw [if_neg hv_mem]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hgi : g i = v := (Finset.mem_filter.mp hi).2
          have hi_not_es : i ∉ es := fun hi_es => hv_mem (hgi ▸ List.mem_map_of_mem hi_es)
          dsimp [f']
          rw [if_neg hi_not_es]
      have hin_shift := hshift_fiber dst hnodup_dst
      have hout_shift := hshift_fiber src hnodup_src
      have hin_u_zero : ∑ i ∈ E.filter (fun i => dst i = u), f i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rcases Finset.mem_filter.mp hi with ⟨hiE, hdi⟩
        exact hf_zero_of_not_pos i hiE fun hipos => hno_in_u i hipos hdi
      have hout_w_zero : ∑ i ∈ E.filter (fun i => src i = w), f i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rcases Finset.mem_filter.mp hi with ⟨hiE, hsi⟩
        exact hf_zero_of_not_pos i hiE fun hipos => hno_out_w i hipos hsi
      have hu_mem_src : u ∈ es.map src := by
        cases hwalk_E with
        | nil _ => exact False.elim (hes_ne rfl)
        | cons _ hsrc_e _ => simp [hsrc_e]
      have hw_mem_dst : w ∈ es.map dst := by
        have hw_rhs : w ∈ u :: es.map dst := by
          rw [hverts_eq]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
        rcases List.mem_cons.mp hw_rhs with rfl | hmem
        · exact False.elim (hw_not_src hu_mem_src)
        · exact hmem
      have hin'_le : ∀ v ∈ V, (∑ i ∈ E.filter (fun i => dst i = v), f' i) ≤ P' v := by
        intro v hv
        rw [hin_shift v]
        dsimp [P', verts]
        by_cases hvd : v ∈ es.map dst
        · rw [if_pos hvd, if_pos (List.mem_cons_of_mem u hvd)]
          linarith [hin v hv]
        · rw [if_neg hvd]
          by_cases hvu : v = u
          · subst hvu
            rw [if_pos List.mem_cons_self, hin_u_zero]
            have hout_u_nonneg : 0 ≤ ∑ i ∈ E.filter (fun i => src i = v), f' i :=
              Finset.sum_nonneg fun i hi => hf'_nonneg i (Finset.mem_filter.mp hi).1
            rw [hout_shift v, if_pos hu_mem_src] at hout_u_nonneg
            linarith [hout v hv]
          · have hv_not : v ∉ u :: es.map dst := by
              simp [List.mem_cons, hvu, hvd]
            rw [if_neg hv_not]
            exact hin v hv
      have hout'_le : ∀ v ∈ V, (∑ i ∈ E.filter (fun i => src i = v), f' i) ≤ P' v := by
        intro v hv
        rw [hout_shift v]
        dsimp [P']
        have hmem_iff : v ∈ verts ↔ v ∈ es.map src ∨ v = w := by
          change v ∈ u :: es.map dst ↔ _
          rw [hverts_eq, List.mem_append, List.mem_singleton]
        by_cases hvs : v ∈ es.map src
        · rw [if_pos hvs, if_pos (hmem_iff.mpr (Or.inl hvs))]
          linarith [hout v hv]
        · rw [if_neg hvs]
          by_cases hvw : v = w
          · subst hvw
            rw [if_pos (hmem_iff.mpr (Or.inr rfl)), hout_w_zero]
            have hin_w_nonneg : 0 ≤ ∑ i ∈ E.filter (fun i => dst i = v), f' i :=
              Finset.sum_nonneg fun i hi => hf'_nonneg i (Finset.mem_filter.mp hi).1
            rw [hin_shift v, if_pos hw_mem_dst] at hin_w_nonneg
            linarith [hin v hv]
          · rw [if_neg (fun hm => (hmem_iff.mp hm).elim hvs hvw)]
            exact hout v hv
      -- Apply IH to (f', P')
      have hIH := ih _ hcard_lt f' P' rfl hf'_nonneg hin'_le hout'_le
      -- Relate the three sums of (f', P') to (f, P)
      have hverts_sub : verts.toFinset ⊆ V := by
        intro v hv; exact hverts_V v (List.mem_toFinset.mp hv)
      have hverts_card : verts.toFinset.card = es.length + 1 := by
        rw [List.toFinset_card_of_nodup hnodup_verts]
        dsimp [verts]
        simp
      have hsum_P' : ∑ v ∈ V, P' v = (∑ v ∈ V, P v) - ((es.length + 1 : ℕ) : ℝ) * μ := by
        have hrew : ∀ v ∈ V, P' v = P v - (if v ∈ verts.toFinset then μ else 0) := by
          intro v _
          dsimp [P']
          by_cases hm : v ∈ verts
          · rw [if_pos hm, if_pos (List.mem_toFinset.mpr hm)]
          · rw [if_neg hm, if_neg (by simpa using hm), sub_zero]
        rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_ite_mem,
          Finset.inter_eq_right.mpr hverts_sub, Finset.sum_const, hverts_card, nsmul_eq_mul]
      have hsum_diff' :
          ∑ v ∈ V, (P' v - ∑ i ∈ E.filter (fun i => dst i = v), f' i) =
            (∑ v ∈ V, (P v - ∑ i ∈ E.filter (fun i => dst i = v), f i)) - μ := by
        have hrew : ∀ v ∈ V,
            P' v - ∑ i ∈ E.filter (fun i => dst i = v), f' i =
              (P v - ∑ i ∈ E.filter (fun i => dst i = v), f i) -
                (if v = u then μ else 0) := by
          intro v _
          rw [hin_shift v]
          dsimp [P', verts]
          by_cases hvu : v = u
          · subst hvu
            rw [if_pos List.mem_cons_self, if_neg hu_not_dst, if_pos rfl]
            ring
          · rw [if_neg hvu]
            by_cases hvd : v ∈ es.map dst
            · rw [if_pos (List.mem_cons_of_mem u hvd), if_pos hvd]; ring
            · have hv_not : v ∉ u :: es.map dst := by simp [List.mem_cons, hvu, hvd]
              rw [if_neg hv_not, if_neg hvd]; ring
        rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_ite_eq' V u]
        rw [if_pos hu_V]
      have hsum_c' : ∑ i ∈ E, c i * f' i = (∑ i ∈ E, c i * f i) - (es.map c).sum * μ := by
        have hes_sub : es.toFinset ⊆ E := by
          intro e he; exact hes_mem_E e (List.mem_toFinset.mp he)
        have hrew : ∀ i ∈ E, c i * f' i = c i * f i - (if i ∈ es.toFinset then c i * μ else 0) := by
          intro i _
          dsimp [f']
          by_cases hm : i ∈ es
          · rw [if_pos hm, if_pos (List.mem_toFinset.mpr hm)]; ring
          · rw [if_neg hm, if_neg (by simpa using hm)]; ring
        rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, ← Finset.sum_filter]
        have hfilt_eq : E.filter (fun i => i ∈ es.toFinset) = es.toFinset := by
          ext i
          simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨hes_sub h, h⟩⟩
        rw [hfilt_eq, ← Finset.sum_mul, List.sum_toFinset _ hnodup_es]
      have hpath_ineq := hwalk_cost es u w hwalk_E
      have hpath_mul : (α * ((es.length + 1 : ℕ) : ℝ) - β) * μ ≤ (es.map c).sum * μ :=
        mul_le_mul_of_nonneg_right hpath_ineq hμ_pos.le
      rw [hsum_P', hsum_diff', hsum_c'] at hIH
      linarith

/-- Cumulative arrival dates `[0, d e_0, d e_0 + d e_1, …]` along an edge list `es`. -/
private def walkDates {ι : Type*} (d : ι → ℕ) : List ι → List ℕ
  | [] => [0]
  | e :: es => 0 :: (walkDates d es).map (fun s => d e + s)

private lemma walkDates_spec {ι : Type*} (d : ι → ℕ) (hd_pos : ∀ e, 1 ≤ d e) :
    ∀ (es : List ι),
      (walkDates d es).length = es.length + 1 ∧
      (walkDates d es).Nodup ∧
      (∀ s ∈ walkDates d es, s ≤ (es.map d).sum)
  | [] => ⟨rfl, List.nodup_singleton 0, fun s hs => by simp [walkDates] at hs; omega⟩
  | e :: es => by
    obtain ⟨hlen, hnodup, hle⟩ := walkDates_spec d hd_pos es
    have hde : 1 ≤ d e := hd_pos e
    refine ⟨by simp [walkDates, hlen], ?_, ?_⟩
    · unfold walkDates
      refine List.nodup_cons.mpr ⟨?_, hnodup.map (add_right_injective (d e))⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨s, _, hs_eq⟩
      omega
    · intro s hs
      unfold walkDates at hs
      rcases List.mem_cons.mp hs with rfl | hmem
      · exact Nat.zero_le _
      · rcases List.mem_map.mp hmem with ⟨s', hs', rfl⟩
        have := hle s' hs'
        simp only [List.map_cons, List.sum_cons]
        omega

private lemma walkDates_vertices_hit {ι : Type*} {V : Finset ℕ} {E : Finset ι}
    {src dst : ι → ℕ} {d : ι → ℕ}
    (hsrc : ∀ e ∈ E, src e ∈ V)
    (hstep : ∀ e ∈ E, dst e = Collatz.T₁^[d e] (src e))
    {es : List ι} {u w : ℕ} (hw : IsEdgeWalk V E src dst es u w) :
    ∀ a ∈ walkDates d es, Collatz.T₁^[a] u ∈ V := by
  induction hw with
  | nil hv =>
    intro a ha
    simp only [walkDates, List.mem_singleton] at ha
    subst ha
    exact hv
  | @cons e' es' u' _ he hsrc_e _ ih =>
    intro a ha
    unfold walkDates at ha
    rcases List.mem_cons.mp ha with rfl | hmem
    · simpa [← hsrc_e] using hsrc e' he
    · rcases List.mem_map.mp hmem with ⟨a', ha', rfl⟩
      have hdst_eq : dst e' = Collatz.T₁^[d e'] u' := by
        rw [hstep e' he, hsrc_e]
      have hiter : Collatz.T₁^[d e' + a'] u' = Collatz.T₁^[a'] (dst e') := by
        rw [hdst_eq, Nat.add_comm, Function.iterate_add_apply]
      rw [hiter]
      exact ih a' ha'

/-- **`W1841` §4 Eq. (4) — Mean-Delay Lower Bound Without a Population Limit.**
For any block size `s ≥ 1` and universal block-hit bound `HasBlockHitBound ((25/24) * B) s m_s`
(`m_s ≥ 1`), arbitrary positive integer advances `d i ≥ 1` satisfy:
`((s : ℝ) / m_s) * escapeMass S w x - s * tvExcess S w x t d ≤ escapeDelayMass S w x d`. -/
theorem mean_delay_lower_bound {ι : Type*}
    (S : Finset ι) (w : ι → ℝ) (x : ι → ℕ) (t : ℕ) (d : ι → ℕ)
    {L B : ℝ} {s m_s : ℕ}
    (hs1 : 1 ≤ s) (hm1 : 1 ≤ m_s)
    (hL : 0 < L)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hx_pos : ∀ i ∈ S, UnboundedT₁ (x i) → 0 < x i)
    (hband : ∀ i ∈ S, UnboundedT₁ (x i) → InTernaryBand L (x i))
    (hprod : ∀ i ∈ S, UnboundedT₁ (x i) → ∀ M : ℕ, (oddProduct (x i) M : ℝ) ≤ B)
    (hd1 : ∀ i ∈ S, 1 ≤ d i)
    (hblock : HasBlockHitBound ((25 / 24 : ℝ) * B) s m_s) :
    ((s : ℝ) / (m_s : ℝ)) * escapeMass S w x - (s : ℝ) * tvExcess S w x t d ≤
      escapeDelayMass S w x d := by
  let R : ℝ := (25 / 24 : ℝ) * B
  let y : ι → ℕ := fun i => Collatz.T₁^[t] (x i)
  let z : ι → ℕ := fun i => Collatz.T₁^[t + d i] (x i)
  have hz_eq : ∀ i, z i = Collatz.T₁^[d i] (y i) := by
    intro i
    dsimp [y, z]
    rw [Nat.add_comm t (d i), Function.iterate_add_apply]
  let S_esc := S.filter (fun i => UnboundedT₁ (x i))
  let V_esc := S_esc.image y
  let S_matched := S_esc.filter (fun i => z i ∈ V_esc)
  have hy_esc : ∀ i, UnboundedT₁ (y i) ↔ UnboundedT₁ (x i) :=
    fun i => unboundedT₁_iterate_iff (x i) t
  have hz_esc : ∀ i, UnboundedT₁ (z i) ↔ UnboundedT₁ (x i) :=
    fun i => unboundedT₁_iterate_iff (x i) (t + d i)
  have hy_mem_V : ∀ i ∈ S_esc, y i ∈ V_esc :=
    fun i hi => Finset.mem_image_of_mem y hi
  have hSM_S : ∀ i ∈ S_matched, i ∈ S :=
    fun i hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
  have hSM_y_V : ∀ i ∈ S_matched, y i ∈ V_esc :=
    fun i hi => hy_mem_V i (Finset.mem_filter.mp hi).1
  have hSM_z_V : ∀ i ∈ S_matched, z i ∈ V_esc :=
    fun i hi => (Finset.mem_filter.mp hi).2
  have hV_esc_unb : ∀ v ∈ V_esc, UnboundedT₁ v := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
    exact (hy_esc i).mpr (Finset.mem_filter.mp hi).2
  have hV_phase : ∀ v ∈ V_esc,
      0 < v ∧
      BddAbove (Set.range fun M : ℕ => (oddProduct v M : ℝ)) ∧
      ∃ m : ℤ,
        (3 : ℝ) ^ m ≤ (2 : ℝ) ^ t * correctedValue v / L ∧
        (2 : ℝ) ^ t * correctedValue v / L < R * (3 : ℝ) ^ m := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
    rcases Finset.mem_filter.mp hi with ⟨hiS, hiesc⟩
    have hipos := hx_pos i hiS hiesc
    have hiB := hprod i hiS hiesc
    have hibdd := bddAbove_of_forall_oddProduct_le hiB
    exact ⟨iterate_T₁_pos hipos t, bddAbove_oddProduct_iterate hipos hibdd t,
      phase_localization_of_product_bound hipos hL (hband i hiS hiesc) hiB t⟩
  -- Acyclicity & topological rank on `(V_esc, S_matched)` via `no_positive_return_of_unboundedT₁`
  let rel : ℕ → ℕ → Prop := fun u v => ∃ i ∈ S_matched, y i = u ∧ z i = v
  let h_acyc : ℕ := V_esc.card + 1
  have hno_rel : ∀ v ∈ V_esc, ¬ hasWalkEdges V_esc rel h_acyc v := by
    intro v _ hwalk
    obtain ⟨g, _, hgV, hgrel⟩ := exists_seq_of_hasWalkEdges h_acyc hwalk
    have hpos_advance : ∀ (k a : ℕ), 1 ≤ k → a + k ≤ h_acyc →
        ∃ D_step : ℕ, 1 ≤ D_step ∧ g (a + k) = Collatz.T₁^[D_step] (g a) := by
      intro k
      induction k with
      | zero => intro _ hk; omega
      | succ k ih =>
        intro a hk1 hak
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · rcases hgrel a (by omega) with ⟨i, hiM, hgy, hgz⟩
          exact ⟨d i, hd1 i (hSM_S i hiM), by rw [Nat.add_one, ← hgz, ← hgy, hz_eq i]⟩
        · obtain ⟨D₁, hD₁, hg₁⟩ := ih a hk_pos (by omega)
          rcases hgrel (a + k) (by omega) with ⟨i, hiM, hgy, hgz⟩
          refine ⟨d i + D₁, by omega, ?_⟩
          rw [show a + (k + 1) = (a + k) + 1 by omega, ← hgz, hz_eq i, hgy, hg₁,
            Function.iterate_add_apply]
    have hinj : Set.InjOn g ↑(Finset.range h_acyc) := by
      intro a ha b hb hab
      have ha_lt : a < h_acyc := Finset.mem_range.mp ha
      have hb_lt : b < h_acyc := Finset.mem_range.mp hb
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · obtain ⟨D_step, hD_pos, hstep_eq⟩ :=
          hpos_advance (b - a) a (by omega) (by rw [Nat.add_sub_of_le hlt.le]; omega)
        rw [Nat.add_sub_of_le hlt.le] at hstep_eq
        have hunb : UnboundedT₁ (g a) := hV_esc_unb (g a) (hgV a (by omega))
        exact False.elim (no_positive_return_of_unboundedT₁ hunb (by omega) (hstep_eq.symm.trans hab.symm))
      · rfl
      · obtain ⟨D_step, hD_pos, hstep_eq⟩ :=
          hpos_advance (a - b) b (by omega) (by rw [Nat.add_sub_of_le hgt.le]; omega)
        rw [Nat.add_sub_of_le hgt.le] at hstep_eq
        have hunb : UnboundedT₁ (g b) := hV_esc_unb (g b) (hgV b (by omega))
        exact False.elim (no_positive_return_of_unboundedT₁ hunb (by omega) (hstep_eq.symm.trans hab))
    have hsub : (Finset.range h_acyc).image g ⊆ V_esc := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
      exact hgV a (Nat.le_of_lt (Finset.mem_range.mp ha))
    have hcard_img : ((Finset.range h_acyc).image g).card = h_acyc := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have hcard_le : ((Finset.range h_acyc).image g).card ≤ V_esc.card :=
      Finset.card_le_card hsub
    omega
  obtain ⟨_, hrk_step⟩ := dagRank_bounds_and_step (by omega : 1 ≤ h_acyc) hno_rel
  let rk : ℕ → ℕ := dagRank V_esc rel h_acyc
  have hrk_lt : ∀ i ∈ S_matched, rk (y i) < rk (z i) := by
    intro i hi
    have := hrk_step (y i) (hSM_y_V i hi) (z i) (hSM_z_V i hi) ⟨i, hi, rfl, rfl⟩
    dsimp [rk]
    omega
  -- Per-walk block-counting bound `((s : ℝ) / m_s) * (es.length + 1) - s ≤ (es.map c).sum`
  let c : ι → ℝ := fun i => (d i : ℝ)
  have hwalk_cost : ∀ (es : List ι) (u v_end : ℕ),
      IsEdgeWalk V_esc S_matched y z es u v_end →
      ((s : ℝ) / (m_s : ℝ)) * ((es.length + 1 : ℕ) : ℝ) - (s : ℝ) ≤ (es.map c).sum := by
    intro es u v_end hwalk
    obtain ⟨hu_V, _⟩ := isEdgeWalk_endpoints_mem hSM_y_V hwalk
    obtain ⟨hu_pos, hu_bdd, _⟩ := hV_phase u hu_V
    let d_clamped : ι → ℕ := fun i => if i ∈ S then d i else 1
    have hd_clamped_pos : ∀ i, 1 ≤ d_clamped i := by
      intro i; dsimp [d_clamped]; split_ifs with hi
      · exact hd1 i hi
      · exact le_rfl
    have hstep_clamped : ∀ e ∈ S_matched, z e = Collatz.T₁^[d_clamped e] (y e) := by
      intro e he
      dsimp [d_clamped]
      rw [if_pos (hSM_S e he)]
      exact hz_eq e
    obtain ⟨wd_len, wd_nodup, wd_le⟩ := walkDates_spec d_clamped hd_clamped_pos es
    have wd_hit := walkDates_vertices_hit hSM_y_V hstep_clamped hwalk
    let L_sum : ℕ := (es.map d_clamped).sum
    have hL_sum_eq : (L_sum : ℝ) = (es.map c).sum := by
      have hes_S : ∀ e ∈ es, e ∈ S := fun e he => hSM_S e (isEdgeWalk_mem_E hwalk e he)
      have hmap_eq : es.map d_clamped = es.map d := by
        refine List.map_congr_left fun e he => ?_
        dsimp [d_clamped]
        rw [if_pos (hes_S e he)]
      have hcast_sum : ∀ l : List ι, (((l.map d).sum : ℕ) : ℝ) = (l.map c).sum := by
        intro l
        induction l with
        | nil => simp
        | cons hd tl ih => simp [c, ih]
      dsimp [L_sum]
      rw [hmap_eq]
      exact hcast_sum es
    let A : Finset ℕ := (walkDates d_clamped es).toFinset
    have hA_card : A.card = es.length + 1 := by
      rw [List.toFinset_card_of_nodup wd_nodup, wd_len]
    have hA_blocks : ∀ a ∈ A, a / s ∈ Finset.range (L_sum / s + 1) := by
      intro a ha
      have ha_le : a ≤ L_sum := wd_le a (List.mem_toFinset.mp ha)
      have hdiv_le : a / s ≤ L_sum / s := Nat.div_le_div_right ha_le
      exact Finset.mem_range.mpr (by omega)
    have htail_ge_one : 1 ≤ tailProduct u := by
      have h0 : (1 : ℝ) ≤ (oddProduct u 0 : ℝ) := by simp [oddProduct]
      exact le_ciSup_of_le hu_bdd 0 h0
    have hu_corr_pos : 0 < correctedValue u := by
      unfold correctedValue
      have huR : (0 : ℝ) < u := by exact_mod_cast hu_pos
      exact mul_pos huR (lt_of_lt_of_le zero_lt_one htail_ge_one)
    let u_phase : ℝ := (2 : ℝ) ^ t * correctedValue u / L
    have hu_phase_pos : 0 < u_phase := div_pos (mul_pos (by positivity) hu_corr_pos) hL
    have hfiber_le : ∀ q ∈ Finset.range (L_sum / s + 1),
        (A.filter fun a => a / s = q).card ≤ m_s := by
      intro q _
      let u_q : ℝ := u_phase / (2 : ℝ) ^ (q * s)
      have hu_q_pos : 0 < u_q := div_pos hu_phase_pos (by positivity)
      let H_q := (Finset.range s).filter fun j =>
        ∃ k : ℤ, 1 ≤ (u_q / (2 : ℝ) ^ j) * (3 : ℝ) ^ k ∧
                 (u_q / (2 : ℝ) ^ j) * (3 : ℝ) ^ k < R
      have hHq_card : H_q.card ≤ m_s := hblock u_q hu_q_pos
      have hinj_mod : Set.InjOn (fun a => a % s) ↑(A.filter fun a => a / s = q) := by
        intro a₁ ha₁ a₂ ha₂ hmod
        dsimp at hmod
        have hq₁ : a₁ / s = q := (Finset.mem_filter.mp ha₁).2
        have hq₂ : a₂ / s = q := (Finset.mem_filter.mp ha₂).2
        have heq₁ := Nat.div_add_mod a₁ s
        have heq₂ := Nat.div_add_mod a₂ s
        rw [hq₁, hmod] at heq₁
        rw [hq₂] at heq₂
        exact heq₁.symm.trans heq₂
      have hsub_mod : (A.filter fun a => a / s = q).image (fun a => a % s) ⊆ H_q := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨a, ha_filt, rfl⟩
        rcases Finset.mem_filter.mp ha_filt with ⟨ha_A, ha_div⟩
        have ha_mem : a ∈ walkDates d_clamped es := List.mem_toFinset.mp ha_A
        have hva_V : Collatz.T₁^[a] u ∈ V_esc := wd_hit a ha_mem
        obtain ⟨_, _, m, hlo, hhi⟩ := hV_phase (Collatz.T₁^[a] u) hva_V
        have hrec := two_pow_mul_correctedValue_iterate hu_pos hu_bdd a
        have ha_decomp : q * s + a % s = a := by
          have := Nat.div_add_mod a s
          rw [ha_div, Nat.mul_comm s q] at this
          exact this
        have hphase_eq :
            (2 : ℝ) ^ t * correctedValue (Collatz.T₁^[a] u) / L =
              (u_q / (2 : ℝ) ^ (a % s)) * (3 : ℝ) ^ oddCount u a := by
          dsimp [u_q, u_phase]
          have h2a_pos : (2 : ℝ) ^ a ≠ 0 := by positivity
          have h2pow_eq : (2 : ℝ) ^ (q * s) * (2 : ℝ) ^ (a % s) = (2 : ℝ) ^ a := by
            rw [← pow_add, ha_decomp]
          calc
            (2 : ℝ) ^ t * correctedValue (Collatz.T₁^[a] u) / L =
                (2 : ℝ) ^ t * ((2 : ℝ) ^ a * correctedValue (Collatz.T₁^[a] u) / (2 : ℝ) ^ a) / L := by
              rw [mul_div_cancel_left₀ _ h2a_pos]
            _ = (2 : ℝ) ^ t * ((3 : ℝ) ^ oddCount u a * correctedValue u / (2 : ℝ) ^ a) / L := by
              rw [hrec]
            _ = (((2 : ℝ) ^ t * correctedValue u / L) / ((2 : ℝ) ^ (q * s) * (2 : ℝ) ^ (a % s))) *
                  (3 : ℝ) ^ oddCount u a := by
              rw [h2pow_eq]; ring
            _ = (((2 : ℝ) ^ t * correctedValue u / L) / (2 : ℝ) ^ (q * s) / (2 : ℝ) ^ (a % s)) *
                  (3 : ℝ) ^ oddCount u a := by
              rw [div_div, div_div, div_div]
        rw [hphase_eq] at hlo hhi
        let k_exp : ℤ := (oddCount u a : ℤ) - m
        have h3neg_pos : (0 : ℝ) < (3 : ℝ) ^ (-m) := zpow_pos (by norm_num) (-m)
        have hrem_lt : a % s < s := Nat.mod_lt a hs1
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrem_lt, k_exp, ?_, ?_⟩
        · have h1 := mul_le_mul_of_nonneg_right hlo h3neg_pos.le
          rw [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), add_neg_cancel, zpow_zero] at h1
          have h2 : (u_q / (2 : ℝ) ^ (a % s)) * (3 : ℝ) ^ oddCount u a * (3 : ℝ) ^ (-m) =
              (u_q / (2 : ℝ) ^ (a % s)) * (3 : ℝ) ^ k_exp := by
            dsimp [k_exp]
            rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast]
            ring
          rwa [← h2]
        · have h1 := mul_lt_mul_of_pos_right hhi h3neg_pos
          rw [mul_assoc R, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), add_neg_cancel,
            zpow_zero, mul_one] at h1
          have h2 : (u_q / (2 : ℝ) ^ (a % s)) * (3 : ℝ) ^ oddCount u a * (3 : ℝ) ^ (-m) =
              (u_q / (2 : ℝ) ^ (a % s)) * (3 : ℝ) ^ k_exp := by
            dsimp [k_exp]
            rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast]
            ring
          rwa [← h2]
      calc
        (A.filter fun a => a / s = q).card =
            ((A.filter fun a => a / s = q).image (fun a => a % s)).card :=
          (Finset.card_image_of_injOn hinj_mod).symm
        _ ≤ H_q.card := Finset.card_le_card hsub_mod
        _ ≤ m_s := hHq_card
    have hcard_total : es.length + 1 ≤ (L_sum / s + 1) * m_s := by
      rw [← hA_card, Finset.card_eq_sum_card_fiberwise hA_blocks]
      calc
        ∑ q ∈ Finset.range (L_sum / s + 1), (A.filter fun a => a / s = q).card ≤
            ∑ _q ∈ Finset.range (L_sum / s + 1), m_s :=
          Finset.sum_le_sum hfiber_le
        _ = (L_sum / s + 1) * m_s := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hmul_nat : s * (es.length + 1) ≤ (L_sum + s) * m_s := by
      have hdiv_mul : s * (L_sum / s) ≤ L_sum := Nat.mul_div_le L_sum s
      calc
        s * (es.length + 1) ≤ s * ((L_sum / s + 1) * m_s) :=
          Nat.mul_le_mul_left s hcard_total
        _ = (s * (L_sum / s) + s) * m_s := by ring
        _ ≤ (L_sum + s) * m_s :=
          Nat.mul_le_mul_right m_s (Nat.add_le_add_right hdiv_mul s)
    have hmul_real : (s : ℝ) * ((es.length + 1 : ℕ) : ℝ) ≤ ((L_sum : ℝ) + (s : ℝ)) * (m_s : ℝ) := by
      exact_mod_cast hmul_nat
    have hmR_pos : (0 : ℝ) < (m_s : ℝ) := by exact_mod_cast hm1
    rw [← hL_sum_eq]
    rw [div_mul_eq_mul_div, sub_le_iff_le_add, div_le_iff₀ hmR_pos]
    linarith
  -- Site-by-site matched flow `f` on `S_matched`
  have hP_nonneg : ∀ v, 0 ≤ histP S w x t v :=
    fun v => Finset.sum_nonneg fun i hi => hw i (Finset.mem_filter.mp hi).1
  have hQ_nonneg : ∀ v, 0 ≤ histQ S w x t d v :=
    fun v => Finset.sum_nonneg fun i hi => hw i (Finset.mem_filter.mp hi).1
  have hP_esc : ∀ v ∈ V_esc, histP S w x t v = ∑ i ∈ S_esc.filter (fun i => y i = v), w i := by
    intro v hv
    have hvesc := hV_esc_unb v hv
    unfold histP
    congr 1
    ext i
    simp only [Finset.mem_filter, S_esc, y]
    exact ⟨fun ⟨hiS, heq⟩ => ⟨⟨hiS, (hy_esc i).mp (by dsimp [y]; rwa [heq])⟩, heq⟩,
           fun ⟨⟨hiS, _⟩, heq⟩ => ⟨hiS, heq⟩⟩
  have hQ_esc : ∀ v ∈ V_esc, histQ S w x t d v = ∑ i ∈ S_matched.filter (fun i => z i = v), w i := by
    intro v hv
    have hvesc := hV_esc_unb v hv
    unfold histQ
    congr 1
    ext i
    simp only [Finset.mem_filter, S_matched, S_esc, z]
    constructor
    · rintro ⟨hiS, rfl⟩
      exact ⟨⟨⟨hiS, (hz_esc i).mp hvesc⟩, hv⟩, rfl⟩
    · rintro ⟨⟨⟨hiS, _⟩, _⟩, heq⟩
      exact ⟨hiS, heq⟩
  let α_cap : ℕ → ℝ := fun v =>
    if histQ S w x t d v = 0 then 0
    else min (histP S w x t v) (histQ S w x t d v) / histQ S w x t d v
  let f : ι → ℝ := fun i => α_cap (z i) * w i
  have hα_bounds : ∀ v, 0 ≤ α_cap v ∧ α_cap v ≤ 1 := by
    intro v
    dsimp [α_cap]
    by_cases hQ0 : histQ S w x t d v = 0
    · rw [if_pos hQ0]; norm_num
    · rw [if_neg hQ0]
      have hQ_pos : 0 < histQ S w x t d v := lt_of_le_of_ne (hQ_nonneg v) (Ne.symm hQ0)
      have hmin_nonneg : 0 ≤ min (histP S w x t v) (histQ S w x t d v) :=
        le_min (hP_nonneg v) (hQ_nonneg v)
      exact ⟨div_nonneg hmin_nonneg hQ_pos.le, (div_le_one hQ_pos).mpr (min_le_right _ _)⟩
  have hf_bounds : ∀ i ∈ S, 0 ≤ f i ∧ f i ≤ w i := by
    intro i hi
    have hwi := hw i hi
    obtain ⟨hα0, hα1⟩ := hα_bounds (z i)
    exact ⟨mul_nonneg hα0 hwi, by simpa using mul_le_mul_of_nonneg_right hα1 hwi⟩
  have hin_matched_eq : ∀ v ∈ V_esc,
      ∑ i ∈ S_matched.filter (fun i => z i = v), f i =
        min (histP S w x t v) (histQ S w x t d v) := by
    intro v hv
    have hcongr : ∑ i ∈ S_matched.filter (fun i => z i = v), f i =
        ∑ i ∈ S_matched.filter (fun i => z i = v), α_cap v * w i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      dsimp [f]
      rw [(Finset.mem_filter.mp hi).2]
    rw [hcongr, ← Finset.mul_sum, ← hQ_esc v hv]
    dsimp [α_cap]
    by_cases hQ0 : histQ S w x t d v = 0
    · rw [if_pos hQ0, hQ0, zero_mul, min_eq_right (hP_nonneg v)]
    · rw [if_neg hQ0, div_mul_cancel₀ _ hQ0]
  have hin_le : ∀ v ∈ V_esc,
      (∑ i ∈ S_matched.filter (fun i => z i = v), f i) ≤ histP S w x t v := by
    intro v hv
    rw [hin_matched_eq v hv]
    exact min_le_left _ _
  have hout_le : ∀ v ∈ V_esc,
      (∑ i ∈ S_matched.filter (fun i => y i = v), f i) ≤ histP S w x t v := by
    intro v hv
    rw [hP_esc v hv]
    calc
      ∑ i ∈ S_matched.filter (fun i => y i = v), f i ≤
          ∑ i ∈ S_esc.filter (fun i => y i = v), f i := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i hi _ =>
          (hf_bounds i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1).1
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiM, hiy⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiM).1, hiy⟩
      _ ≤ ∑ i ∈ S_esc.filter (fun i => y i = v), w i :=
        Finset.sum_le_sum fun i hi =>
          (hf_bounds i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1).2
  have hαβ : (s : ℝ) / (m_s : ℝ) ≤ (s : ℝ) :=
    div_le_self (Nat.cast_nonneg s) (by exact_mod_cast hm1)
  have hdag := dag_flow_cost_lower_bound V_esc S_matched y z rk c
    ((s : ℝ) / (m_s : ℝ)) (s : ℝ) hSM_y_V hSM_z_V hrk_lt hαβ hwalk_cost
    f (histP S w x t) (fun i hi => (hf_bounds i (hSM_S i hi)).1) hin_le hout_le
  have hsum_P_Vesc : ∑ v ∈ V_esc, histP S w x t v = escapeMass S w x := by
    rw [Finset.sum_congr rfl (fun v hv => hP_esc v hv)]
    exact sum_fiberwise_eq S_esc V_esc y w hy_mem_V
  have hdiff_le_tv :
      ∑ v ∈ V_esc, (histP S w x t v - ∑ i ∈ S_matched.filter (fun i => z i = v), f i) ≤
        tvExcess S w x t d := by
    have hp_min_eq : ∀ a b : ℝ, a - min a b = max (a - b) 0 := by
      intro a b
      rcases le_total a b with hab | hab
      · rw [min_eq_left hab, sub_self, max_eq_right (by linarith)]
      · rw [min_eq_right hab, max_eq_left (by linarith)]
    have hcongr :
        ∑ v ∈ V_esc, (histP S w x t v - ∑ i ∈ S_matched.filter (fun i => z i = v), f i) =
          ∑ v ∈ V_esc, max (histP S w x t v - histQ S w x t d v) 0 := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [hin_matched_eq v hv, hp_min_eq]
    rw [hcongr]
    have hsub : V_esc ⊆ activeSites S x t d := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem y (Finset.mem_filter.mp hi).1)
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_max_right _ _
  have hcost_le_delay : ∑ i ∈ S_matched, c i * f i ≤ escapeDelayMass S w x d := by
    unfold escapeDelayMass
    calc
      ∑ i ∈ S_matched, c i * f i ≤ ∑ i ∈ S_matched, (d i : ℝ) * w i := by
        refine Finset.sum_le_sum fun i hi => ?_
        exact mul_le_mul_of_nonneg_left (hf_bounds i (hSM_S i hi)).2 (Nat.cast_nonneg (d i))
      _ ≤ ∑ i ∈ S_esc, (d i : ℝ) * w i := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ => ?_
        exact mul_nonneg (Nat.cast_nonneg (d i)) (hw i (Finset.mem_filter.mp hi).1)
  have hs_nonneg : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hmul_tv :
      (s : ℝ) * ∑ v ∈ V_esc, (histP S w x t v - ∑ i ∈ S_matched.filter (fun i => z i = v), f i) ≤
        (s : ℝ) * tvExcess S w x t d :=
    mul_le_mul_of_nonneg_left hdiff_le_tv hs_nonneg
  rw [hsum_P_Vesc] at hdag
  linarith

/-! #### GCD-Free Breakpoint Partition Checker for `HasBlockHitBound` (`decide +kernel`) -/

/-- Reduced ternary phase factor `3 ^ (minPowThreeExp j) / 2 ^ j ∈ [1, 3)` for `j : ℕ`. -/
def red3PowTwo (j : ℕ) : PosFrac :=
  ⟨3 ^ minPowThreeExp j, 2 ^ j⟩

private lemma red3PowTwo_spec (j : ℕ) :
    0 < (red3PowTwo j).num ∧
    0 < (red3PowTwo j).den ∧
    1 ≤ (red3PowTwo j).toReal ∧
    (red3PowTwo j).toReal < 3 ∧
    (red3PowTwo j).toReal = (3 : ℝ) ^ (minPowThreeExp j : ℤ) / (2 : ℝ) ^ j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · have h0 : minPowThreeExp 0 = 0 := rfl
    unfold red3PowTwo PosFrac.toReal
    rw [h0]
    norm_num
  · obtain ⟨hr1, h3lo, h3hi⟩ := minPowThreeExp_spec_pos hj_pos
    let r := minPowThreeExp j
    change 1 ≤ r at hr1
    change 3 ^ (r - 1) < 2 ^ j at h3lo
    change 2 ^ j ≤ 3 ^ r at h3hi
    have hnum_pos : 0 < 3 ^ r := pow_pos (by norm_num) r
    have hden_pos : 0 < 2 ^ j := pow_pos (by norm_num) j
    have h2jR_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have h3hiR : (2 : ℝ) ^ j ≤ (3 : ℝ) ^ r := by exact_mod_cast h3hi
    have h3_lt : 3 ^ r < 3 * 2 ^ j := by
      have hr_eq : r = (r - 1) + 1 := by omega
      calc
        3 ^ r = 3 ^ ((r - 1) + 1) := by rw [← hr_eq]
        _ = 3 * 3 ^ (r - 1) := by ring
        _ < 3 * 2 ^ j := Nat.mul_lt_mul_of_pos_left h3lo (by norm_num)
    have h3_ltR : (3 : ℝ) ^ r < 3 * (2 : ℝ) ^ j := by exact_mod_cast h3_lt
    refine ⟨hnum_pos, hden_pos, ?_, ?_, ?_⟩
    · unfold red3PowTwo PosFrac.toReal
      push_cast
      exact (one_le_div h2jR_pos).mpr h3hiR
    · unfold red3PowTwo PosFrac.toReal
      push_cast
      exact (div_lt_iff₀ h2jR_pos).mpr h3_ltR
    · unfold red3PowTwo PosFrac.toReal
      rw [zpow_natCast]
      push_cast
      rfl

/-- Exact test whether some `u' ∈ [p, q)` (`1 ≤ p < q ≤ 3`) can land in `[1, R)` mod `3^ℤ`
when multiplied by `f ∈ [1, 3)` (`1 < R ≤ 3`). -/
def intervalMayHit (R p q f : PosFrac) : Bool :=
  PosFrac.lt (PosFrac.mul p f) R ||
    (PosFrac.lt ⟨3, 1⟩ (PosFrac.mul q f) &&
     PosFrac.lt (PosFrac.mul p f) (PosFrac.mul ⟨3, 1⟩ R))

/-- Pure `Nat`-recursive count of indices `0 ≤ j < s` with `intervalMayHit R p q (red3PowTwo j)`. -/
def countHitsAux (R p q : PosFrac) : ℕ → ℕ
  | 0 => 0
  | j + 1 => countHitsAux R p q j + (if intervalMayHit R p q (red3PowTwo j) then 1 else 0)

/-- Sorted deduplicated insertion into a list of `PosFrac`s. -/
def insertSortedFrac (x : PosFrac) : List PosFrac → List PosFrac
  | [] => [x]
  | y :: ys =>
    if PosFrac.lt x y then x :: y :: ys
    else if PosFrac.eqFrac x y then y :: ys
    else y :: insertSortedFrac x ys

/-- Insert `x` only if `1 < x < 3`. -/
def insertIfInOneThree (x : PosFrac) (acc : List PosFrac) : List PosFrac :=
  if PosFrac.lt ⟨1, 1⟩ x && PosFrac.lt x ⟨3, 1⟩ then insertSortedFrac x acc else acc

/-- Accumulate critical phase breakpoints `{R / f_j, 3 / f_j, 3 R / f_j} ∩ (1, 3)` for `0 ≤ j < s`. -/
def addBreakpointsAux (R : PosFrac) : ℕ → List PosFrac → List PosFrac
  | 0, acc => acc
  | j + 1, acc =>
    let f := red3PowTwo j
    let acc1 := insertIfInOneThree (PosFrac.divFrac R f) acc
    let acc2 := insertIfInOneThree (PosFrac.divFrac ⟨3, 1⟩ f) acc1
    let acc3 := insertIfInOneThree (PosFrac.divFrac (PosFrac.mul ⟨3, 1⟩ R) f) acc2
    addBreakpointsAux R j acc3

/-- Full sorted breakpoint partition of `[1, 3]` for `(R, s)`. -/
def makeBreakpoints (R : PosFrac) (s : ℕ) : List PosFrac :=
  addBreakpointsAux R s [⟨1, 1⟩, ⟨3, 1⟩]

/-- Verify that a breakpoint chain is strictly increasing, ends at `3`, has positive denominators,
and satisfies `countHitsAux R p q s ≤ m_s` on every subinterval `[p, q)`. -/
def checkChain (R : PosFrac) (s m_s : ℕ) : List PosFrac → Bool
  | [] => false
  | [last] => decide (0 < last.den) && PosFrac.eqFrac last ⟨3, 1⟩
  | p :: q :: rest =>
    decide (0 < p.den) &&
    decide (0 < q.den) &&
    PosFrac.lt p q &&
    decide (countHitsAux R p q s ≤ m_s) &&
    checkChain R s m_s (q :: rest)

/-- Pure `Bool` certificate for `HasBlockHitBound R.toReal s m_s`, suitable for `decide +kernel`. -/
def checkPartitionBound (R : PosFrac) (s m_s : ℕ) : Bool :=
  match makeBreakpoints R s with
  | [] => false
  | first :: rest =>
    decide (0 < first.den) &&
    PosFrac.eqFrac first ⟨1, 1⟩ &&
    checkChain R s m_s (first :: rest)

private lemma exists_rescale_into_one_three {u : ℝ} (hu : 0 < u) :
    ∃ c : ℤ, 1 ≤ u * (3 : ℝ) ^ c ∧ u * (3 : ℝ) ^ c < 3 := by
  have hnat_lt_pow3 : ∀ n : ℕ, (n : ℝ) < (3 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)
      push_cast
      rw [pow_succ]
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / u)
  have h1_lt : 1 / u < (3 : ℝ) ^ N := lt_trans hN (hnat_lt_pow3 N)
  have hv1 : 1 ≤ u * (3 : ℝ) ^ N := by
    have := (div_lt_iff₀ hu).mp h1_lt
    linarith
  let v : ℝ := u * (3 : ℝ) ^ N
  obtain ⟨M, hM⟩ := exists_nat_gt v
  have hvM : v < (3 : ℝ) ^ M := lt_trans hM (hnat_lt_pow3 M)
  have hex_k : ∀ (m : ℕ), 1 ≤ v → v < (3 : ℝ) ^ m →
      ∃ k : ℕ, (3 : ℝ) ^ k ≤ v ∧ v < (3 : ℝ) ^ (k + 1) := by
    intro m
    induction m with
    | zero =>
      intro hlo hhi
      norm_num at hhi
      linarith
    | succ m ih =>
      intro hlo hhi
      by_cases hlt : v < (3 : ℝ) ^ m
      · exact ih hlo hlt
      · exact ⟨m, le_of_not_gt hlt, hhi⟩
  obtain ⟨k, hk_lo, hk_hi⟩ := hex_k M hv1 hvM
  refine ⟨(N : ℤ) - (k : ℤ), ?_, ?_⟩
  · have h3neg : (0 : ℝ) < (3 : ℝ) ^ (-(k : ℤ)) := zpow_pos (by norm_num) _
    have hmul := mul_le_mul_of_nonneg_right hk_lo h3neg.le
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), add_neg_cancel, zpow_zero] at hmul
    have hrew : v * (3 : ℝ) ^ (-(k : ℤ)) = u * (3 : ℝ) ^ ((N : ℤ) - (k : ℤ)) := by
      dsimp [v]
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast]
      ring
    rwa [← hrew]
  · have h3neg : (0 : ℝ) < (3 : ℝ) ^ (-(k : ℤ)) := zpow_pos (by norm_num) _
    have hmul := mul_lt_mul_of_pos_right hk_hi h3neg
    have hrhs : (3 : ℝ) ^ (k + 1) * (3 : ℝ) ^ (-(k : ℤ)) = 3 := by
      rw [pow_succ, mul_comm ((3 : ℝ) ^ k) 3, mul_assoc, ← zpow_natCast,
        ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), add_neg_cancel, zpow_zero, mul_one]
    rw [hrhs] at hmul
    have hrew : v * (3 : ℝ) ^ (-(k : ℤ)) = u * (3 : ℝ) ^ ((N : ℤ) - (k : ℤ)) := by
      dsimp [v]
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast]
      ring
    rwa [← hrew]

private lemma checkChain_head_le_three {R : PosFrac} {s m_s : ℕ} :
    ∀ (a : PosFrac) (bs : List PosFrac),
      checkChain R s m_s (a :: bs) = true → a.toReal ≤ 3
  | a, [], h => by
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at h
    have heq := (PosFrac.eqFrac_iff_toReal_eq h.1 Nat.one_pos).mp h.2
    rw [heq]
    unfold PosFrac.toReal
    norm_num
  | a, b :: bs, h => by
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨ha_den, hb_den⟩, hlt⟩, _⟩, hrest⟩ := h
    have hab : a.toReal < b.toReal := (PosFrac.lt_iff_toReal_lt ha_den hb_den).mp hlt
    have hb3 : b.toReal ≤ 3 := checkChain_head_le_three b bs hrest
    linarith

private lemma checkChain_find_subinterval {R : PosFrac} {s m_s : ℕ} {u' : ℝ} :
    ∀ (a : PosFrac) (bs : List PosFrac),
      checkChain R s m_s (a :: bs) = true →
      1 ≤ a.toReal →
      a.toReal ≤ u' →
      u' < 3 →
      ∃ p q : PosFrac,
        0 < p.den ∧ 0 < q.den ∧
        1 ≤ p.toReal ∧ q.toReal ≤ 3 ∧
        p.toReal ≤ u' ∧ u' < q.toReal ∧
        countHitsAux R p q s ≤ m_s
  | a, [], h, _, hau, hu3 => by
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at h
    have heq := (PosFrac.eqFrac_iff_toReal_eq h.1 Nat.one_pos).mp h.2
    have h3 : (PosFrac.mk 3 1).toReal = 3 := by unfold PosFrac.toReal; norm_num
    linarith
  | p, q :: rest, h, hp1, hpu, hu3 => by
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hp_den, hq_den⟩, hlt⟩, hcnt⟩, hrest⟩ := h
    have hpq : p.toReal < q.toReal := (PosFrac.lt_iff_toReal_lt hp_den hq_den).mp hlt
    by_cases huq : u' < q.toReal
    · exact ⟨p, q, hp_den, hq_den, hp1, checkChain_head_le_three q rest hrest, hpu, huq, hcnt⟩
    · exact checkChain_find_subinterval q rest hrest (by linarith) (le_of_not_gt huq) hu3

private lemma card_filter_le_countHitsAux (R p q : PosFrac) (P : ℕ → Prop) [DecidablePred P] :
    ∀ (n : ℕ),
      (∀ j < n, P j → intervalMayHit R p q (red3PowTwo j) = true) →
      ((Finset.range n).filter P).card ≤ countHitsAux R p q n
  | 0, _ => by simp [countHitsAux]
  | n + 1, himp => by
    rw [Finset.range_add_one, Finset.filter_insert]
    have hih := card_filter_le_countHitsAux R p q P n (fun j hj => himp j (by omega))
    unfold countHitsAux
    by_cases hPn : P n
    · rw [if_pos hPn, Finset.card_insert_of_notMem (by simp), if_pos (himp n (by omega) hPn)]
      omega
    · rw [if_neg hPn]
      omega

/-- **Soundness of `checkPartitionBound`.**
Whenever `checkPartitionBound R s m_s = true` (with `1 < R.toReal ≤ 3`), the universal block-hit
bound `HasBlockHitBound R.toReal s m_s` holds for all real phases `u > 0`. -/
theorem hasBlockHitBound_of_checkPartitionBound {R : PosFrac} {s m_s : ℕ}
    (hR_den : 0 < R.den) (_hR1 : 1 < R.toReal) (hR3 : R.toReal ≤ 3)
    (hcert : checkPartitionBound R s m_s = true) :
    HasBlockHitBound R.toReal s m_s := by
  intro u hu
  obtain ⟨c, hu'_lo, hu'_hi⟩ := exists_rescale_into_one_three hu
  let u' : ℝ := u * (3 : ℝ) ^ c
  change 1 ≤ u' at hu'_lo
  change u' < 3 at hu'_hi
  unfold checkPartitionBound at hcert
  rcases hpts : makeBreakpoints R s with _ | ⟨first, rest⟩
  · rw [hpts] at hcert; cases hcert
  · rw [hpts] at hcert
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
    obtain ⟨⟨hfirst_den, hfirst_eq_b⟩, hchain⟩ := hcert
    have hfirst_eq : first.toReal = 1 := by
      have := (PosFrac.eqFrac_iff_toReal_eq hfirst_den Nat.one_pos).mp hfirst_eq_b
      rw [this]; unfold PosFrac.toReal; norm_num
    obtain ⟨p, q, hp_den, hq_den, hp1, hq3, hpu, huq, hcnt_le⟩ :=
      checkChain_find_subinterval first rest hchain (by linarith) (by linarith) hu'_hi
    refine le_trans (card_filter_le_countHitsAux R p q _ s ?_) hcnt_le
    intro j _ hhit
    rcases hhit with ⟨k, hk_lo, hk_hi⟩
    obtain ⟨hf_num, hf_den, hf1, hf3, hf_eq⟩ := red3PowTwo_spec j
    let f := red3PowTwo j
    let r_j := minPowThreeExp j
    let m : ℤ := k - c - (r_j : ℤ)
    have hprod_eq : (u / (2 : ℝ) ^ j) * (3 : ℝ) ^ k = (u' * f.toReal) * (3 : ℝ) ^ m := by
      dsimp [u', f, m, r_j]
      rw [hf_eq]
      have hexp : (3 : ℝ) ^ c * (3 : ℝ) ^ (minPowThreeExp j : ℤ) *
          (3 : ℝ) ^ (k - c - (minPowThreeExp j : ℤ)) = (3 : ℝ) ^ k := by
        rw [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
        congr 1
        omega
      calc
        (u / (2 : ℝ) ^ j) * (3 : ℝ) ^ k =
            (u / (2 : ℝ) ^ j) * ((3 : ℝ) ^ c * (3 : ℝ) ^ (minPowThreeExp j : ℤ) *
              (3 : ℝ) ^ (k - c - (minPowThreeExp j : ℤ))) := by
          rw [hexp]
        _ = (u * (3 : ℝ) ^ c * ((3 : ℝ) ^ (minPowThreeExp j : ℤ) / (2 : ℝ) ^ j)) *
              (3 : ℝ) ^ (k - c - (minPowThreeExp j : ℤ)) := by
          ring
    rw [hprod_eq] at hk_lo hk_hi
    have hw_lo : 1 ≤ u' * f.toReal := by nlinarith
    have hw_hi : u' * f.toReal < 9 := by nlinarith
    have hf_pos : 0 < f.toReal := lt_of_lt_of_le zero_lt_one hf1
    have hpf_le : p.toReal * f.toReal ≤ u' * f.toReal :=
      mul_le_mul_of_nonneg_right hpu hf_pos.le
    have hqf_gt : u' * f.toReal < q.toReal * f.toReal :=
      mul_lt_mul_of_pos_right huq hf_pos
    have hm_not_ge1 : ¬ (1 : ℤ) ≤ m := by
      intro hm1
      have h3m : (3 : ℝ) ^ (1 : ℤ) ≤ (3 : ℝ) ^ m :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hm1
      norm_num at h3m
      nlinarith [hR3]
    have hm_not_le_neg2 : ¬ m ≤ (-2 : ℤ) := by
      intro hm2
      have h3m : (3 : ℝ) ^ m ≤ (3 : ℝ) ^ (-2 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hm2
      have h3m_pos : (0 : ℝ) < (3 : ℝ) ^ m := zpow_pos (by norm_num) m
      norm_num at h3m
      nlinarith
    have hm_cases : m = 0 ∨ m = -1 := by omega
    unfold intervalMayHit
    rw [Bool.or_eq_true]
    rcases hm_cases with hm0 | hm1
    · left
      rw [hm0, zpow_zero, mul_one] at hk_hi
      rw [PosFrac.lt_iff_toReal_lt (PosFrac.mul_den_pos hp_den hf_den) hR_den, PosFrac.toReal_mul]
      linarith
    · right
      have h3neg1 : (3 : ℝ) ^ (-1 : ℤ) = 1 / 3 := by norm_num
      rw [hm1, h3neg1] at hk_lo hk_hi
      rw [Bool.and_eq_true,
        PosFrac.lt_iff_toReal_lt Nat.one_pos (PosFrac.mul_den_pos hq_den hf_den),
        PosFrac.lt_iff_toReal_lt (PosFrac.mul_den_pos hp_den hf_den)
          (PosFrac.mul_den_pos Nat.one_pos hR_den),
        PosFrac.toReal_mul, PosFrac.toReal_mul, PosFrac.toReal_mul]
      have h3_real : (PosFrac.mk 3 1).toReal = 3 := by unfold PosFrac.toReal; norm_num
      rw [h3_real]
      exact ⟨by linarith, by linarith⟩

/-- **Kernel Certificate (`s = 19, m_19 = 3`, slope `19 / 3 ≈ 6.3333`) for `R = 3781 / 3200`.** -/
theorem checkPartitionBound_N2622_19_3 :
    checkPartitionBound ⟨3781, 3200⟩ 19 3 = true := by
  decide +kernel

/-- **`HasBlockHitBound (3781 / 3200) 19 3`.** -/
theorem hasBlockHitBound_N2622_19_3 :
    HasBlockHitBound (3781 / 3200 : ℝ) 19 3 := by
  have hr : (PosFrac.mk 3781 3200).toReal = (3781 / 3200 : ℝ) := by
    unfold PosFrac.toReal; norm_num
  rw [← hr]
  exact hasBlockHitBound_of_checkPartitionBound (by norm_num)
    (by rw [hr]; norm_num) (by rw [hr]; norm_num) checkPartitionBound_N2622_19_3

/-- **Kernel Certificate (`s = 84, m_84 = 13`, slope `84 / 13 ≈ 6.461538`) for `R = 3781 / 3200`.** -/
theorem checkPartitionBound_N2622_84_13 :
    checkPartitionBound ⟨3781, 3200⟩ 84 13 = true := by
  decide +kernel

/-- **`HasBlockHitBound (3781 / 3200) 84 13`.** -/
theorem hasBlockHitBound_N2622_84_13 :
    HasBlockHitBound (3781 / 3200 : ℝ) 84 13 := by
  have hr : (PosFrac.mk 3781 3200).toReal = (3781 / 3200 : ℝ) := by
    unfold PosFrac.toReal; norm_num
  rw [← hr]
  exact hasBlockHitBound_of_checkPartitionBound (by norm_num)
    (by rw [hr]; norm_num) (by rw [hr]; norm_num) checkPartitionBound_N2622_84_13

/-- **Explicit `N2622` Mean-Delay Lower Bound (`s = 84, m_84 = 13`, `W1841` §4 Eq. (4)):**
`(84 / 13) * escapeMass - 84 * tvExcess ≤ escapeDelayMass` for arbitrary positive advances `d i ≥ 1`. -/
theorem mean_delay_lower_bound_N2622_84_13 {ι : Type*}
    (S : Finset ι) (w : ι → ℝ) (x : ι → ℕ) (t : ℕ) (d : ι → ℕ) {L : ℝ}
    (hL : 0 < L)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hx_pos : ∀ i ∈ S, UnboundedT₁ (x i) → 0 < x i)
    (hband : ∀ i ∈ S, UnboundedT₁ (x i) → InTernaryBand L (x i))
    (hprod : ∀ i ∈ S, UnboundedT₁ (x i) → ∀ M : ℕ, (oddProduct (x i) M : ℝ) ≤ 11343 / 10000)
    (hd1 : ∀ i ∈ S, 1 ≤ d i) :
    (84 / 13 : ℝ) * escapeMass S w x - 84 * tvExcess S w x t d ≤
      escapeDelayMass S w x d := by
  have hblock : HasBlockHitBound ((25 / 24 : ℝ) * (11343 / 10000)) 84 13 := by
    convert hasBlockHitBound_N2622_84_13 using 1
    norm_num
  have h := mean_delay_lower_bound S w x t d (s := 84) (m_s := 13)
    (by norm_num) (by norm_num) hL hw hx_pos hband hprod hd1 hblock
  simpa using h

/-! ## §5. `W1826`–`W1841` Hall No-Return Packing Bridge (`N4530`) -/

/-- Admissible `D`-step no-return site set `E` (`W1826` / `N4530`):
no site `u ∈ E` maps into `E` in `1 ≤ j ≤ D` steps of `T₁` (including `1..D` self-returns). -/
def IsNoReturnSet (D : ℕ) (E : Finset ℕ) : Prop :=
  ∀ u ∈ E, ∀ j : ℕ, 1 ≤ j → j ≤ D → Collatz.T₁^[j] u ∉ E

/-- The `D`-step forward neighborhood `N_D⁺(U) = {T₁^[j] u | u ∈ U, 1 ≤ j ≤ D}`. -/
def forwardNeighborhood (D : ℕ) (U : Finset ℕ) : Finset ℕ :=
  U.biUnion fun u => (Finset.Icc 1 D).image fun j => Collatz.T₁^[j] u

lemma mem_forwardNeighborhood_iff {D : ℕ} {U : Finset ℕ} {v : ℕ} :
    v ∈ forwardNeighborhood D U ↔ ∃ u ∈ U, ∃ j : ℕ, 1 ≤ j ∧ j ≤ D ∧ Collatz.T₁^[j] u = v := by
  unfold forwardNeighborhood
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨u, hu, j, ⟨hj1, hjD⟩, hju⟩
    exact ⟨u, hu, j, hj1, hjD, hju⟩
  · rintro ⟨u, hu, j, hj1, hjD, hju⟩
    exact ⟨u, hu, j, ⟨hj1, hjD⟩, hju⟩

/-- **Pure Set-Difference Hall-Defect to No-Return Packing Reduction (`W1826`–`W1841`).**
For ANY finite site set `U : Finset ℕ` and nonnegative site weight `P : ℕ → ℝ`, the difference
`E := U \ forwardNeighborhood D U` is automatically a `D`-step no-return set (`IsNoReturnSet D E`)
satisfying `∑_{v ∈ U} P v - ∑_{v ∈ forwardNeighborhood D U} P v ≤ ∑_{v ∈ E} P v`. -/
theorem hall_defect_le_noReturn_packing (D : ℕ) (U : Finset ℕ) (P : ℕ → ℝ)
    (hP : ∀ v, 0 ≤ P v) :
    let E := U \ forwardNeighborhood D U
    IsNoReturnSet D E ∧
    E ⊆ U ∧
    (∑ v ∈ U, P v) - (∑ v ∈ forwardNeighborhood D U, P v) ≤ ∑ v ∈ E, P v := by
  intro E
  refine ⟨?_, Finset.sdiff_subset, ?_⟩
  · intro u hu j hj1 hjD hmem
    have huU : u ∈ U := (Finset.mem_sdiff.mp hu).1
    have hfwd : Collatz.T₁^[j] u ∈ forwardNeighborhood D U :=
      mem_forwardNeighborhood_iff.mpr ⟨u, huU, j, hj1, hjD, rfl⟩
    exact (Finset.mem_sdiff.mp hmem).2 hfwd
  · let N := forwardNeighborhood D U
    have hsplit : ∀ A B : Finset ℕ,
        ∑ v ∈ A, P v = (∑ v ∈ A \ B, P v) + ∑ v ∈ A ∩ B, P v := by
      intro A B
      have h := (Finset.sum_filter_add_sum_filter_not A (fun v => v ∈ B) P).symm
      have h1 : A.filter (fun v => v ∈ B) = A ∩ B := by ext v; simp
      have h2 : A.filter (fun v => v ∉ B) = A \ B := by ext v; simp
      rw [h1, h2] at h
      linarith
    have hU_split := hsplit U N
    have hN_split := hsplit N U
    have hinter : ∑ v ∈ N ∩ U, P v = ∑ v ∈ U ∩ N, P v := by
      rw [Finset.inter_comm]
    have hrem_nonneg : 0 ≤ ∑ v ∈ N \ U, P v :=
      Finset.sum_nonneg fun v _ => hP v
    dsimp [E]
    change (∑ v ∈ U, P v) - (∑ v ∈ N, P v) ≤ ∑ v ∈ U \ N, P v
    linarith

/-- Unweighted copy count at date `t` inside a site set `U`. -/
def setCountP {ι : Type*} (S : Finset ι) (x : ι → ℕ) (t : ℕ) (U : Finset ℕ) : ℕ :=
  (S.filter fun i => Collatz.T₁^[t] (x i) ∈ U).card

/-- Exact Hall defect `δ = max_{U ⊆ y(S)} (count_P(U) - count_P(forwardNeighborhood D U))`. -/
noncomputable def hallDefect {ι : Type*} (S : Finset ι) (x : ι → ℕ) (t D : ℕ) : ℕ :=
  ((S.image fun i => Collatz.T₁^[t] (x i)).powerset).sup
    fun U => setCountP S x t U - setCountP S x t (forwardNeighborhood D U)

lemma setCountP_cast_eq_sum_histP {ι : Type*} (S : Finset ι) (x : ι → ℕ) (t : ℕ)
    (U : Finset ℕ) :
    (setCountP S x t U : ℝ) = ∑ v ∈ U, histP S (fun _ => 1) x t v := by
  let y : ι → ℕ := fun i => Collatz.T₁^[t] (x i)
  have hfib :
      ∑ v ∈ U, (∑ _i ∈ (S.filter fun i => y i ∈ U).filter (fun i => y i = v), (1 : ℝ)) =
        ∑ _i ∈ S.filter (fun i => y i ∈ U), (1 : ℝ) :=
    sum_fiberwise_eq (S.filter fun i => y i ∈ U) U y (fun _ => 1)
      (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hcongr : ∀ v ∈ U,
      (∑ _i ∈ (S.filter fun i => y i ∈ U).filter (fun i => y i = v), (1 : ℝ)) =
        histP S (fun _ => 1) x t v := by
    intro v hv
    unfold histP
    congr 1
    ext i
    simp only [Finset.mem_filter, y]
    exact ⟨fun ⟨⟨hiS, _⟩, heq⟩ => ⟨hiS, heq⟩, fun ⟨hiS, heq⟩ => ⟨⟨hiS, heq ▸ hv⟩, heq⟩⟩
  rw [Finset.sum_congr rfl hcongr] at hfib
  rw [hfib, Finset.sum_const, nsmul_eq_mul, mul_one]
  rfl

/-- **Universal Hall-Defect Lower Bound:** for EVERY delay assignment `d` with `1 ≤ d i ≤ D`,
`(hallDefect S x t D : ℝ) ≤ tvExcess S (fun _ => 1) x t d`. -/
theorem hallDefect_le_tvExcess {ι : Type*} (S : Finset ι) (x : ι → ℕ) (t D : ℕ) (d : ι → ℕ)
    (hd1 : ∀ i ∈ S, 1 ≤ d i) (hdD : ∀ i ∈ S, d i ≤ D) :
    (hallDefect S x t D : ℝ) ≤ tvExcess S (fun _ => 1) x t d := by
  let y : ι → ℕ := fun i => Collatz.T₁^[t] (x i)
  let z : ι → ℕ := fun i => Collatz.T₁^[t + d i] (x i)
  have hz_eq : ∀ i, z i = Collatz.T₁^[d i] (y i) := by
    intro i; dsimp [y, z]; rw [Nat.add_comm t (d i), Function.iterate_add_apply]
  -- Symmetric TV identity `tvExcess = ∑_{v ∈ activeSites} max(Q v - P v, 0)`
  have htv_symm :
      tvExcess S (fun _ => 1) x t d =
        ∑ v ∈ activeSites S x t d,
          max (histQ S (fun _ => 1) x t d v - histP S (fun _ => 1) x t v) 0 := by
    have hsumP : ∑ v ∈ activeSites S x t d, histP S (fun _ => 1) x t v = (S.card : ℝ) := by
      have h := sum_fiberwise_eq S (activeSites S x t d) y (fun _ => (1 : ℝ))
        (fun i hi => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
      simpa [histP, y] using h
    have hsumQ : ∑ v ∈ activeSites S x t d, histQ S (fun _ => 1) x t d v = (S.card : ℝ) := by
      have h := sum_fiberwise_eq S (activeSites S x t d) z (fun _ => (1 : ℝ))
        (fun i hi => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))
      simpa [histQ, z] using h
    have hpoint : ∀ u : ℝ, 2 * max u 0 = |u| + u := by
      intro u
      rcases le_total 0 u with hu | hu
      · rw [max_eq_left hu, abs_of_nonneg hu]; ring
      · rw [max_eq_right hu, abs_of_nonpos hu]; ring
    have h2 :
        2 * ∑ v ∈ activeSites S x t d,
            max (histQ S (fun _ => 1) x t d v - histP S (fun _ => 1) x t v) 0 =
          2 * tvExcess S (fun _ => 1) x t d := by
      rw [two_mul_tvExcess_eq_sum_abs, Finset.mul_sum]
      have hcongr :
          ∑ v ∈ activeSites S x t d,
              2 * max (histQ S (fun _ => 1) x t d v - histP S (fun _ => 1) x t v) 0 =
            ∑ v ∈ activeSites S x t d,
              (|histP S (fun _ => 1) x t v - histQ S (fun _ => 1) x t d v| +
               (histQ S (fun _ => 1) x t d v - histP S (fun _ => 1) x t v)) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [hpoint, abs_sub_comm]
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsumQ, hsumP]
      ring
    linarith
  have hne : ((S.image y).powerset).Nonempty := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  obtain ⟨U, _, hU_sup⟩ :=
    Finset.exists_mem_eq_sup _ hne (fun U => setCountP S x t U - setCountP S x t (forwardNeighborhood D U))
  change hallDefect S x t D = setCountP S x t U - setCountP S x t (forwardNeighborhood D U) at hU_sup
  rw [hU_sup]
  let N := forwardNeighborhood D U
  have hPU_le_QN : setCountP S x t U ≤ (S.filter fun i => z i ∈ N).card := by
    refine Finset.card_le_card fun i hi => ?_
    rcases Finset.mem_filter.mp hi with ⟨hiS, hiy⟩
    refine Finset.mem_filter.mpr ⟨hiS, ?_⟩
    rw [hz_eq i]
    exact mem_forwardNeighborhood_iff.mpr ⟨y i, hiy, d i, hd1 i hiS, hdD i hiS, rfl⟩
  have hQN_eq : ((S.filter fun i => z i ∈ N).card : ℝ) =
      ∑ v ∈ N, histQ S (fun _ => 1) x t d v := by
    have hfib :
        ∑ v ∈ N, (∑ _i ∈ (S.filter fun i => z i ∈ N).filter (fun i => z i = v), (1 : ℝ)) =
          ∑ _i ∈ S.filter (fun i => z i ∈ N), (1 : ℝ) :=
      sum_fiberwise_eq (S.filter fun i => z i ∈ N) N z (fun _ => 1)
        (fun _ hi => (Finset.mem_filter.mp hi).2)
    have hcongr : ∀ v ∈ N,
        (∑ _i ∈ (S.filter fun i => z i ∈ N).filter (fun i => z i = v), (1 : ℝ)) =
          histQ S (fun _ => 1) x t d v := by
      intro v hv
      unfold histQ
      congr 1
      ext i
      simp only [Finset.mem_filter, z]
      exact ⟨fun ⟨⟨hiS, _⟩, heq⟩ => ⟨hiS, heq⟩, fun ⟨hiS, heq⟩ => ⟨⟨hiS, heq ▸ hv⟩, heq⟩⟩
    rw [Finset.sum_congr rfl hcongr] at hfib
    rw [hfib, Finset.sum_const, nsmul_eq_mul, mul_one]
  by_cases hle : setCountP S x t N ≤ setCountP S x t U
  · rw [Nat.cast_sub hle]
    have hPU_R : (setCountP S x t U : ℝ) ≤ ∑ v ∈ N, histQ S (fun _ => 1) x t d v := by
      rw [← hQN_eq]; exact_mod_cast hPU_le_QN
    rw [setCountP_cast_eq_sum_histP S x t N]
    calc
      (setCountP S x t U : ℝ) - ∑ v ∈ N, histP S (fun _ => 1) x t v ≤
          (∑ v ∈ N, histQ S (fun _ => 1) x t d v) - ∑ v ∈ N, histP S (fun _ => 1) x t v := by
        linarith
      _ = ∑ v ∈ N, (histQ S (fun _ => 1) x t d v - histP S (fun _ => 1) x t v) := by
        rw [← Finset.sum_sub_distrib]
      _ ≤ ∑ v ∈ N, max (histQ S (fun _ => 1) x t d v - histP S (fun _ => 1) x t v) 0 :=
        Finset.sum_le_sum fun _ _ => le_max_left _ _
      _ = ∑ v ∈ N ∩ activeSites S x t d,
            max (histQ S (fun _ => 1) x t d v - histP S (fun _ => 1) x t v) 0 := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left fun v hvN hnot => ?_
        have hnot_act : v ∉ activeSites S x t d := fun hact => hnot (Finset.mem_inter.mpr ⟨hvN, hact⟩)
        rw [histP_eq_zero_of_not_mem_activeSites hnot_act,
          histQ_eq_zero_of_not_mem_activeSites hnot_act]
        simp
      _ ≤ ∑ v ∈ activeSites S x t d,
            max (histQ S (fun _ => 1) x t d v - histP S (fun _ => 1) x t v) 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => le_max_right _ _
      _ = tvExcess S (fun _ => 1) x t d := htv_symm.symm
  · have h0 : setCountP S x t U - setCountP S x t N = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [h0, Nat.cast_zero]
    exact Finset.sum_nonneg fun _ _ => le_max_right _ _

/-- **Hall Marriage Optimal Delay & Admissible No-Return Packing Theorem (`W1826`–`W1841`).**
For any finite unweighted copy set `S` at observation date `t` and horizon `D ≥ 1`, there exist:
1. a deterministic delay assignment `d : ι → ℕ` with `∀ i ∈ S, 1 ≤ d i ∧ d i ≤ D`, and
2. an admissible `D`-step no-return set `E ⊆ S.image (fun i => T₁^[t] (x i))` (`IsNoReturnSet D E`)
such that `d` achieves the exact min-max Hall defect `tvExcess = hallDefect` and
`tvExcess S (fun _ => 1) x t d ≤ ∑ v ∈ E, histP S (fun _ => 1) x t v`. -/
theorem exists_delay_tvExcess_le_noReturn {ι : Type*} (S : Finset ι) (x : ι → ℕ) (t D : ℕ)
    (hD1 : 1 ≤ D) :
    ∃ (d : ι → ℕ) (E : Finset ℕ),
      (∀ i ∈ S, 1 ≤ d i ∧ d i ≤ D) ∧
      E ⊆ S.image (fun i => Collatz.T₁^[t] (x i)) ∧
      IsNoReturnSet D E ∧
      tvExcess S (fun _ => 1) x t d = (hallDefect S x t D : ℝ) ∧
      tvExcess S (fun _ => 1) x t d ≤ ∑ v ∈ E, histP S (fun _ => 1) x t v := by
  classical
  let y : ι → ℕ := fun i => Collatz.T₁^[t] (x i)
  let V_P : Finset ℕ := S.image y
  let δ : ℕ := hallDefect S x t D
  -- Extract the maximizing subset `U_* ⊆ V_P` and its no-return difference `E := U_* \ N⁺(U_*)`
  have hne_pow : V_P.powerset.Nonempty := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  obtain ⟨U_star, hU_star_pow, hU_star_eq⟩ :=
    Finset.exists_mem_eq_sup _ hne_pow
      (fun U => setCountP S x t U - setCountP S x t (forwardNeighborhood D U))
  change δ = setCountP S x t U_star - setCountP S x t (forwardNeighborhood D U_star) at hU_star_eq
  have hU_star_sub : U_star ⊆ V_P := Finset.mem_powerset.mp hU_star_pow
  let E : Finset ℕ := U_star \ forwardNeighborhood D U_star
  have hP_nonneg : ∀ v, 0 ≤ histP S (fun _ => 1) x t v :=
    fun _ => Finset.sum_nonneg fun _ _ => zero_le_one
  obtain ⟨hE_noRet, hE_sub_U, hE_ineq⟩ :=
    hall_defect_le_noReturn_packing D U_star (histP S (fun _ => 1) x t) hP_nonneg
  have hE_sub_VP : E ⊆ V_P := Finset.Subset.trans hE_sub_U hU_star_sub
  have hδ_le_PE : (δ : ℝ) ≤ ∑ v ∈ E, histP S (fun _ => 1) x t v := by
    by_cases hle : setCountP S x t (forwardNeighborhood D U_star) ≤ setCountP S x t U_star
    · rw [hU_star_eq, Nat.cast_sub hle, setCountP_cast_eq_sum_histP, setCountP_cast_eq_sum_histP]
      exact hE_ineq
    · have h0 : δ = 0 := by rw [hU_star_eq]; exact Nat.sub_eq_zero_of_le (by omega)
      rw [h0, Nat.cast_zero]
      exact Finset.sum_nonneg fun v _ => hP_nonneg v
  -- Build the Hall Marriage bipartite graph between `X := {i // i ∈ S}` and `Y := X ⊕ Fin δ`
  let X := {i // i ∈ S}
  let Y := X ⊕ Fin δ
  let N_hall : X → Finset Y := fun a =>
    ((Finset.univ : Finset X).filter fun b =>
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ D ∧ Collatz.T₁^[j] (y a.1) = y b.1).image Sum.inl ∪
    (Finset.univ : Finset (Fin δ)).image Sum.inr
  have hHall_cond : ∀ A : Finset X, A.card ≤ (A.biUnion N_hall).card := by
    intro A
    by_cases hA : A.Nonempty
    · rcases hA with ⟨a₀, ha₀⟩
      let U : Finset ℕ := A.image fun a => y a.1
      have hU_pow : U ∈ V_P.powerset := by
        refine Finset.mem_powerset.mpr fun v hv => ?_
        rcases Finset.mem_image.mp hv with ⟨a, _, rfl⟩
        exact Finset.mem_image_of_mem y a.2
      have hdef_U : setCountP S x t U - setCountP S x t (forwardNeighborhood D U) ≤ δ :=
        Finset.le_sup (f := fun W => setCountP S x t W - setCountP S x t (forwardNeighborhood D W)) hU_pow
      have hPU_le : setCountP S x t U ≤ setCountP S x t (forwardNeighborhood D U) + δ := by
        omega
      have hA_le_PU : A.card ≤ setCountP S x t U := by
        have hinj_val : Function.Injective (fun a : X => a.1) := Subtype.val_injective
        rw [← Finset.card_image_of_injective A hinj_val]
        refine Finset.card_le_card fun i hi => ?_
        rcases Finset.mem_image.mp hi with ⟨a, haA, rfl⟩
        exact Finset.mem_filter.mpr ⟨a.2, Finset.mem_image_of_mem (fun b : X => y b.1) haA⟩
      let B_fwd : Finset X := (Finset.univ : Finset X).filter fun b =>
        y b.1 ∈ forwardNeighborhood D U
      have hBfwd_card : B_fwd.card = setCountP S x t (forwardNeighborhood D U) := by
        have hinj_val : Function.Injective (fun b : X => b.1) := Subtype.val_injective
        rw [← Finset.card_image_of_injective B_fwd hinj_val]
        congr 1
        ext i
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, B_fwd]
        exact ⟨fun ⟨b, hb, hbi⟩ => ⟨hbi ▸ b.2, hbi ▸ hb⟩,
               fun ⟨hiS, hiN⟩ => ⟨⟨i, hiS⟩, hiN, rfl⟩⟩
      have hdisj : Disjoint (B_fwd.image (Sum.inl : X → Y))
          ((Finset.univ : Finset (Fin δ)).image (Sum.inr : Fin δ → Y)) := by
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        rcases Finset.mem_image.mp hs1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hs2 with ⟨_, _, hcontra⟩
        cases hcontra
      have hsub_union :
          B_fwd.image (Sum.inl : X → Y) ∪
            (Finset.univ : Finset (Fin δ)).image (Sum.inr : Fin δ → Y) ⊆ A.biUnion N_hall := by
        intro s hs
        rcases Finset.mem_union.mp hs with hsL | hsR
        · rcases Finset.mem_image.mp hsL with ⟨b, hb, rfl⟩
          have hyb : y b.1 ∈ forwardNeighborhood D U := (Finset.mem_filter.mp hb).2
          rcases mem_forwardNeighborhood_iff.mp hyb with ⟨u, huU, j, hj1, hjD, hju⟩
          rcases Finset.mem_image.mp huU with ⟨a, haA, rfl⟩
          refine Finset.mem_biUnion.mpr ⟨a, haA, Finset.mem_union_left _ ?_⟩
          refine Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_⟩, rfl⟩
          exact ⟨j, hj1, hjD, hju⟩
        · exact Finset.mem_biUnion.mpr ⟨a₀, ha₀, Finset.mem_union_right _ hsR⟩
      have hunion_card :
          (B_fwd.image (Sum.inl : X → Y) ∪
            (Finset.univ : Finset (Fin δ)).image (Sum.inr : Fin δ → Y)).card =
            setCountP S x t (forwardNeighborhood D U) + δ := by
        rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective,
          hBfwd_card, Finset.card_univ, Fintype.card_fin]
      calc
        A.card ≤ setCountP S x t U := hA_le_PU
        _ ≤ setCountP S x t (forwardNeighborhood D U) + δ := hPU_le
        _ = (B_fwd.image (Sum.inl : X → Y) ∪
              (Finset.univ : Finset (Fin δ)).image (Sum.inr : Fin δ → Y)).card :=
          hunion_card.symm
        _ ≤ (A.biUnion N_hall).card := Finset.card_le_card hsub_union
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
      exact Nat.zero_le _
  obtain ⟨ϕ, hϕ_inj, hϕ_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' N_hall).mp hHall_cond
  -- Extract the delay assignment `d : ι → ℕ` from the Hall matching `ϕ`
  have hex_delay : ∀ (a b : X), ϕ a = Sum.inl b →
      ∃ j : ℕ, (1 ≤ j ∧ j ≤ D) ∧ Collatz.T₁^[j] (y a.1) = y b.1 := by
    intro a b hϕab
    have hmem := hϕ_mem a
    rw [hϕab] at hmem
    rcases Finset.mem_union.mp hmem with hL | hR
    · rcases Finset.mem_image.mp hL with ⟨b', hb', heq⟩
      cases heq
      rcases (Finset.mem_filter.mp hb').2 with ⟨j, hj1, hjD, hju⟩
      exact ⟨j, ⟨hj1, hjD⟩, hju⟩
    · rcases Finset.mem_image.mp hR with ⟨_, _, hcontra⟩
      cases hcontra
  let hasMatch : ι → Prop := fun i =>
    ∃ j : ℕ, (1 ≤ j ∧ j ≤ D) ∧ ∃ (hi : i ∈ S) (b : X),
      ϕ ⟨i, hi⟩ = Sum.inl b ∧ Collatz.T₁^[j] (y i) = y b.1
  let d : ι → ℕ := fun i =>
    if h : hasMatch i then Classical.choose h else 1
  have hd_bounds : ∀ i ∈ S, 1 ≤ d i ∧ d i ≤ D := by
    intro i _
    dsimp only [d]
    split_ifs with h
    · exact (Classical.choose_spec h).1
    · exact ⟨le_rfl, hD1⟩
  let z : ι → ℕ := fun i => Collatz.T₁^[t + d i] (x i)
  have hd_step : ∀ (a b : X), ϕ a = Sum.inl b → z a.1 = y b.1 := by
    intro a b hmatch
    obtain ⟨j₀, hj₀_bounds, hj₀_step⟩ := hex_delay a b hmatch
    have hm : hasMatch a.1 := ⟨j₀, hj₀_bounds, a.2, b, hmatch, hj₀_step⟩
    have hda : d a.1 = Classical.choose hm := dif_pos hm
    obtain ⟨_, hi', b', hmatch', hstep'⟩ := Classical.choose_spec hm
    have ha_eq : (⟨a.1, hi'⟩ : X) = a := Subtype.ext rfl
    rw [ha_eq] at hmatch'
    have hbb : Sum.inl b = (Sum.inl b' : Y) := hmatch.symm.trans hmatch'
    cases hbb
    dsimp [z, y] at hstep' ⊢
    rw [Nat.add_comm t (d a.1), Function.iterate_add_apply, hda, hstep']
  -- Count unmatched `P`-slots to prove `tvExcess S (fun _ => 1) x t d ≤ δ`
  have hcard_filter_split : ∀ (A : Finset X) (p : X → Prop) [DecidablePred p],
      (A.filter p).card + (A.filter fun u => ¬ p u).card = A.card := by
    intro A p _
    have hdisj : Disjoint (A.filter p) (A.filter fun u => ¬ p u) :=
      Finset.disjoint_left.mpr fun u h1 h2 =>
        (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : A.filter p ∪ A.filter (fun u => ¬ p u) = A := by
      ext u
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases hpu : p u <;> simp [hpu]
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  let X_matched : Finset X := Finset.univ.filter fun a => ∃ b : X, ϕ a = Sum.inl b
  let X_dummy : Finset X := Finset.univ.filter fun a => ¬ ∃ b : X, ϕ a = Sum.inl b
  let B_matched : Finset X := Finset.univ.filter fun b => ∃ a : X, ϕ a = Sum.inl b
  let B_unmatched : Finset X := Finset.univ.filter fun b => ¬ ∃ a : X, ϕ a = Sum.inl b
  have hX_split : X_matched.card + X_dummy.card = (Finset.univ : Finset X).card :=
    hcard_filter_split Finset.univ _
  have hB_split : B_matched.card + B_unmatched.card = (Finset.univ : Finset X).card :=
    hcard_filter_split Finset.univ _
  have hMB_eq : B_matched.card = X_matched.card := by
    have himg_eq : B_matched.image (Sum.inl : X → Y) = X_matched.image ϕ := by
      ext s
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        B_matched, X_matched]
      constructor
      · rintro ⟨b, ⟨a, hab⟩, rfl⟩
        exact ⟨a, ⟨b, hab⟩, hab⟩
      · rintro ⟨a, ⟨b, hab⟩, rfl⟩
        exact ⟨b, ⟨a, hab⟩, hab.symm⟩
    have h1 := Finset.card_image_of_injective B_matched (Sum.inl_injective : Function.Injective (Sum.inl : X → Y))
    have h2 := Finset.card_image_of_injective X_matched hϕ_inj
    rw [← h1, himg_eq, h2]
  have hdummy_le : X_dummy.card ≤ δ := by
    rw [← Finset.card_image_of_injective X_dummy hϕ_inj]
    have hsub : X_dummy.image ϕ ⊆ (Finset.univ : Finset (Fin δ)).image (Sum.inr : Fin δ → Y) := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨a, ha, rfl⟩
      have hnot := (Finset.mem_filter.mp ha).2
      cases hmatch : ϕ a with
      | inl b => exact False.elim (hnot ⟨b, hmatch⟩)
      | inr r => exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
    calc
      (X_dummy.image ϕ).card ≤ ((Finset.univ : Finset (Fin δ)).image (Sum.inr : Fin δ → Y)).card :=
        Finset.card_le_card hsub
      _ = δ := by
        rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  have hunmatched_le : B_unmatched.card ≤ δ := by omega
  have hpoint_le : ∀ v ∈ activeSites S x t d,
      max (histP S (fun _ => 1) x t v - histQ S (fun _ => 1) x t d v) 0 ≤
        ((B_unmatched.filter fun b => y b.1 = v).card : ℝ) := by
    intro v _
    have hPv : histP S (fun _ => 1) x t v =
        (((Finset.univ : Finset X).filter fun b => y b.1 = v).card : ℝ) := by
      unfold histP
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      rw [← Finset.card_image_of_injective _ (Subtype.val_injective : Function.Injective (fun b : X => b.1))]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, y]
      exact ⟨fun ⟨hiS, heq⟩ => ⟨⟨i, hiS⟩, heq, rfl⟩,
             fun ⟨b, heq, hbi⟩ => ⟨hbi ▸ b.2, hbi ▸ heq⟩⟩
    have hQv : histQ S (fun _ => 1) x t d v =
        (((Finset.univ : Finset X).filter fun a => z a.1 = v).card : ℝ) := by
      unfold histQ
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      rw [← Finset.card_image_of_injective _ (Subtype.val_injective : Function.Injective (fun a : X => a.1))]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, z]
      exact ⟨fun ⟨hiS, heq⟩ => ⟨⟨i, hiS⟩, heq, rfl⟩,
             fun ⟨a, heq, hai⟩ => ⟨hai ▸ a.2, hai ▸ heq⟩⟩
    have hsplit_v :
        ((Finset.univ : Finset X).filter fun b => y b.1 = v).card =
          (B_matched.filter fun b => y b.1 = v).card +
          (B_unmatched.filter fun b => y b.1 = v).card := by
      have h1 := hcard_filter_split
        ((Finset.univ : Finset X).filter fun b => y b.1 = v)
        (fun b => ∃ a : X, ϕ a = Sum.inl b)
      have hL_eq :
          ((Finset.univ : Finset X).filter fun b => y b.1 = v).filter
              (fun b => ∃ a : X, ϕ a = Sum.inl b) =
            B_matched.filter (fun b => y b.1 = v) := by
        ext b; simp [B_matched, and_comm]
      have hR_eq :
          ((Finset.univ : Finset X).filter fun b => y b.1 = v).filter
              (fun b => ¬ ∃ a : X, ϕ a = Sum.inl b) =
            B_unmatched.filter (fun b => y b.1 = v) := by
        ext b; simp [B_unmatched, and_comm]
      rw [hL_eq, hR_eq] at h1
      exact h1.symm
    have hmatched_le_Q :
        (B_matched.filter fun b => y b.1 = v).card ≤
          ((Finset.univ : Finset X).filter fun a => z a.1 = v).card := by
      rw [← Finset.card_image_of_injective _ (Sum.inl_injective : Function.Injective (Sum.inl : X → Y)),
        ← Finset.card_image_of_injective _ hϕ_inj]
      refine Finset.card_le_card fun s hs => ?_
      rcases Finset.mem_image.mp hs with ⟨b, hb_filt, rfl⟩
      rcases Finset.mem_filter.mp hb_filt with ⟨hb_M, hyb⟩
      rcases (Finset.mem_filter.mp hb_M).2 with ⟨a, hab⟩
      refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩, hab⟩
      rw [hd_step a b hab, hyb]
    rw [hPv, hQv, hsplit_v]
    push_cast
    have hle_R :
        ((B_matched.filter fun b => y b.1 = v).card : ℝ) ≤
          (((Finset.univ : Finset X).filter fun a => z a.1 = v).card : ℝ) := by
      exact_mod_cast hmatched_le_Q
    have hnonneg_U : (0 : ℝ) ≤ ((B_unmatched.filter fun b => y b.1 = v).card : ℝ) :=
      Nat.cast_nonneg _
    exact max_le (by linarith) hnonneg_U
  have htv_le : tvExcess S (fun _ => 1) x t d ≤ (δ : ℝ) := by
    unfold tvExcess
    have hsum_unmatched :
        ∑ v ∈ activeSites S x t d, (B_unmatched.filter fun b => y b.1 = v).card =
          B_unmatched.card := by
      symm
      refine Finset.card_eq_sum_card_fiberwise fun b _ => ?_
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem y b.2)
    calc
      ∑ v ∈ activeSites S x t d,
          max (histP S (fun _ => 1) x t v - histQ S (fun _ => 1) x t d v) 0 ≤
        ∑ v ∈ activeSites S x t d, ((B_unmatched.filter fun b => y b.1 = v).card : ℝ) :=
        Finset.sum_le_sum hpoint_le
      _ = (B_unmatched.card : ℝ) := by
        rw [← Nat.cast_sum, hsum_unmatched]
      _ ≤ (δ : ℝ) := by exact_mod_cast hunmatched_le
  have htv_ge : (δ : ℝ) ≤ tvExcess S (fun _ => 1) x t d :=
    hallDefect_le_tvExcess S x t D d (fun i hi => (hd_bounds i hi).1) (fun i hi => (hd_bounds i hi).2)
  have htv_eq : tvExcess S (fun _ => 1) x t d = (δ : ℝ) := le_antisymm htv_le htv_ge
  exact ⟨d, E, hd_bounds, hE_sub_VP, hE_noRet, htv_eq, htv_eq ▸ hδ_le_PE⟩

/-- **Complete `N4530` / `W1841` / `W1826` Ten-Step No-Return Sandwich.**
For any finite unweighted copy set `S` at observation date `t` whose escaping trajectories start
in the ternary band `[3^k L, (25/24) 3^k L)` (`L > 0`) and satisfy the `N2622` product bound
`11343 / 10000`, there exist a deterministic 10-step delay assignment `d : ι → {1..10}` and an
admissible 10-step no-return set `E ⊆ y(S)` (`IsNoReturnSet 10 E`) such that:
1. `tvExcess S (fun _ => 1) x t d = hallDefect S x t 10 ≤ ∑_{v ∈ E} P(v)`, and
2. `escapeMass S (fun _ => 1) x ≤ 87 * tvExcess S (fun _ => 1) x t d ≤ 87 * ∑_{v ∈ E} P(v)`. -/
theorem n4530_ten_step_noReturn_sandwich {ι : Type*}
    (S : Finset ι) (x : ι → ℕ) (t : ℕ) {L : ℝ}
    (hL : 0 < L)
    (hx_pos : ∀ i ∈ S, UnboundedT₁ (x i) → 0 < x i)
    (hband : ∀ i ∈ S, UnboundedT₁ (x i) → InTernaryBand L (x i))
    (hprod : ∀ i ∈ S, UnboundedT₁ (x i) → ∀ M : ℕ, (oddProduct (x i) M : ℝ) ≤ 11343 / 10000) :
    ∃ (d : ι → ℕ) (E : Finset ℕ),
      (∀ i ∈ S, 1 ≤ d i ∧ d i ≤ 10) ∧
      E ⊆ S.image (fun i => Collatz.T₁^[t] (x i)) ∧
      IsNoReturnSet 10 E ∧
      tvExcess S (fun _ => 1) x t d = (hallDefect S x t 10 : ℝ) ∧
      tvExcess S (fun _ => 1) x t d ≤ ∑ v ∈ E, histP S (fun _ => 1) x t v ∧
      escapeMass S (fun _ => 1) x ≤ 87 * tvExcess S (fun _ => 1) x t d ∧
      87 * tvExcess S (fun _ => 1) x t d ≤ 87 * (∑ v ∈ E, histP S (fun _ => 1) x t v) := by
  obtain ⟨d, E, hd, hE_sub, hE_noRet, htv_eq, htv_le⟩ :=
    exists_delay_tvExcess_le_noReturn S x t 10 (by norm_num)
  have hesc_le : escapeMass S (fun _ => 1) x ≤ 87 * tvExcess S (fun _ => 1) x t d :=
    escapeMass_le_87_mul_tvExcess_of_le_ten S (fun _ => 1) x t d hL
      (fun _ _ => zero_le_one) hx_pos hband hprod
      (fun i hi => (hd i hi).1) (fun i hi => (hd i hi).2)
  exact ⟨d, E, hd, hE_sub, hE_noRet, htv_eq, htv_le, hesc_le,
    mul_le_mul_of_nonneg_left htv_le (by norm_num)⟩

end Collatz.TenStepObstruction


