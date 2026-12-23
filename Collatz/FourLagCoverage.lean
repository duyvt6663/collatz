import Collatz.Statements
import Collatz.Cycles

/-!
# Three-Lag and Four-Lag Ordered-Coverage Ceilings (`W1735` & `#13159` / `#13161` on `N4403`)

This module formalizes the mathematical results of `W1735` (*"One fixed rival rule forces over one fifth of
positions to pass and classifies the next lag, yet three lags cover under 58.5 percent"*) together with the
4-lag extension (`#13159` / `#13161` on Research Crafter step `N4403`) and 3-adic start invariance:

1. **Syracuse Step Valuations, 3-Adic Height `h₃`, Base `zBase`, and 3-Adic Start Invariance**:
   * Exact step equation `2 ^ q m j * r m j = 3 * r m (j - 1) + 1`, shortcut orbit alignment
     `T₁^[evenSum m N] m = r m N`, and lower bound `3 ^ N * m ≤ 2 ^ evenSum m N * r m N`.
   * Exact 3-adic height `h₃ y = padicValNat 3 (y + 1)` and base `zBase y` satisfying
     `3 ^ h₃ y * (zBase y + 1) = 2 ^ h₃ y * (y + 1)` in both `ℕ` and `ℚ`, with `r (zBase y) (h₃ y) = y`.
   * **3-Adic Start Invariance (`syracuse_mod_three_pow_eq_of_valWord`)**: any two starts `m₁, m₂`
     sharing valuations `q · 1, …, q · j` satisfy `r m₁ j ≡ r m₂ j [MOD 3 ^ j]`, and whenever
     `h₃ (r m₁ j) < j`, `h₃ (r m₁ j) = h₃ (r m₂ j)` and
     `zBase (r m₁ j) ≡ zBase (r m₂ j) [MOD 3 ^ (j - h₃ (r m₁ j))]`.

2. **Strengthened 4-Lag Ordered-Coverage Ceiling via the 101-State `(x mod 81, mask)` Potential Invariant**:
   * Defines `threeLagCovered m N` and `fourLagCovered m N` (`threeLagCovered m N ⊆ fourLagCovered m N ⊆ Icc 1 N`)
     and proves full 3-adic start invariance of both covered sets (`threeLagCovered_eq_of_valWord`,
     `fourLagCovered_eq_of_valWord`).
   * Certifies `#13159`'s exact 101-state Bellman-Ford max-excess potential `pot : Fin 81 → Fin 16 → Option ℤ`
     in the Lean kernel (`decide +kernel`) across all `101 × 58 = 5,858` mod-54 reduced transitions, proving
     `(threeLagCovered m N).card ≤ (fourLagCovered m N).card` and
     `(fourLagCovered m N).card + N ≤ evenSum m N` for every odd `m` and every `N : ℕ`.
   * Proves sharpness on `{1, 2}` valuation words (`card_fourLagCovered_eq_of_val_le_two`,
     `card_threeLagCovered_eq_of_val_le_two`).

3. **Unconditional `< 0.585 N` Least-Counterexample Ceiling (`W1735` §1 — Zero Unproved Hypotheses)**:
   * Proves `verifiedBelow_16384 : Collatz.VerifiedBelow 16384` self-contained via a 12-level binary descent
     certificate checked by `decide +kernel`.
   * Deduces unconditionally that at any least Collatz counterexample `m` and any `N > 0`,
     `200 * (evenSum m N - N) < 117 * N`, `200 * (fourLagCovered m N).card < 117 * N`, and
     `((fourLagCovered m N).card : ℚ) < (585 / 1000 : ℚ) * N` (likewise for `threeLagCovered`).

4. **Policy Pressure, Linear-Recurrence `> N / 5` & `> N / 4` Thresholds, and `#13161` Lag-3 Witness Certificates**:
   * Certifies `W1735`'s `pressure()` inequalities via `decide +kernel` and proves the `N`-step linear potential
     transfer theorems forcing `N < 5 * s` (`s > N / 5`) and, at zero budget, `N < 4 * s` (`s > N / 4`).
   * Proves exact Syracuse predecessor theorems for all excluded lag-1, lag-2, and lag-3 residue classes, and
     certifies `#13161`'s five lag-3 residual tables and `< 2.051` / `< 3.285` asymptotic pass ratios in the kernel.
-/

namespace Collatz.FourLagCoverage

open Finset Collatz.Cycles

/-!
====================================================================================================
## Section 1 — Syracuse Valuations, 3-Adic Height `h₃`, Base `zBase`, and 3-Adic Start Invariance
====================================================================================================
-/

/-- Elementary `padicValNat` zero criterion from `Nat.maxPowDvdDiv_of_not_dvd`. -/
lemma padicValNat_eq_zero_of_not_dvd {p n : ℕ} (h : ¬ p ∣ n) : padicValNat p n = 0 :=
  congrArg Prod.fst (Nat.maxPowDvdDiv_of_not_dvd (p := p) (n := n) h)

/-- `p ^ (padicValNat p n + 1)` never divides a nonzero `n` when `1 < p`. -/
lemma not_pow_succ_padicValNat_dvd {p n : ℕ} (hp : 1 < p) (hn : n ≠ 0) :
    ¬ p ^ (padicValNat p n + 1) ∣ n := by
  rintro ⟨c, hc⟩
  have hc0 : c ≠ 0 := by
    intro h0
    simp [h0] at hc
    exact hn hc
  have hval := padicValNat_base_pow_mul hp hc0 (padicValNat p n + 1)
  rw [← hc] at hval
  omega

/-- Removing `p ^ padicValNat p n` from `n ≠ 0` leaves a quotient indivisible by `p`. -/
lemma not_dvd_div_pow_padicValNat {p n : ℕ} (hp : 1 < p) (hn : n ≠ 0) :
    ¬ p ∣ (n / p ^ padicValNat p n) := by
  rintro ⟨c, hc⟩
  apply not_pow_succ_padicValNat_dvd hp hn
  refine ⟨c, ?_⟩
  have hdvd : p ^ padicValNat p n ∣ n := pow_padicValNat_dvd
  calc n = p ^ padicValNat p n * (n / p ^ padicValNat p n) := (Nat.mul_div_cancel' hdvd).symm
    _ = p ^ padicValNat p n * (p * c) := by rw [hc]
    _ = p ^ (padicValNat p n + 1) * c := by rw [pow_succ, mul_assoc]

/-- Exact divisibility characterization of `padicValNat p n` for `1 < p` and `n ≠ 0`. -/
lemma padicValNat_eq_iff {p n k : ℕ} (hp : 1 < p) (hn : n ≠ 0) :
    padicValNat p n = k ↔ (p ^ k ∣ n ∧ ¬ p ^ (k + 1) ∣ n) := by
  constructor
  · rintro rfl
    exact ⟨pow_padicValNat_dvd, not_pow_succ_padicValNat_dvd hp hn⟩
  · rintro ⟨hdvd, hndvd⟩
    by_contra hne
    rcases lt_trichotomy (padicValNat p n) k with hlt | heq | hgt
    · have hle : padicValNat p n + 1 ≤ k := by omega
      have hpow : p ^ (padicValNat p n + 1) ∣ p ^ k := Nat.pow_dvd_pow p hle
      exact not_pow_succ_padicValNat_dvd hp hn (dvd_trans hpow hdvd)
    · exact hne heq
    · have hle : k + 1 ≤ padicValNat p n := by omega
      have hpow : p ^ (k + 1) ∣ p ^ padicValNat p n := Nat.pow_dvd_pow p hle
      exact hndvd (dvd_trans hpow pow_padicValNat_dvd)

/-- Exact Syracuse step equation `2 ^ ν₂(3x + 1) * syracuse x = 3x + 1`. -/
lemma two_pow_padicValNat_mul_syracuse (x : ℕ) :
    2 ^ padicValNat 2 (3 * x + 1) * Collatz.syracuse x = 3 * x + 1 := by
  unfold Collatz.syracuse
  exact Nat.mul_div_cancel' pow_padicValNat_dvd

/-- `syracuse x` is always odd and positive. -/
lemma syracuse_odd (x : ℕ) : Collatz.syracuse x % 2 = 1 := by
  unfold Collatz.syracuse
  have hnd : ¬ 2 ∣ ((3 * x + 1) / 2 ^ padicValNat 2 (3 * x + 1)) :=
    not_dvd_div_pow_padicValNat (by norm_num) (by omega)
  omega

lemma syracuse_pos (x : ℕ) : 0 < Collatz.syracuse x := by
  have hodd := syracuse_odd x
  omega

/-- `syracuse x` is never divisible by `3`. -/
lemma syracuse_mod_three_ne_zero (x : ℕ) : Collatz.syracuse x % 3 ≠ 0 := by
  intro h0
  have heq := two_pow_padicValNat_mul_syracuse x
  have hdvd : 3 ∣ 2 ^ padicValNat 2 (3 * x + 1) * Collatz.syracuse x :=
    dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _
  rw [heq] at hdvd
  omega

/-- For odd `x`, `3 * x + 1` is even, so `1 ≤ padicValNat 2 (3 * x + 1)`. -/
lemma one_le_padicValNat_three_mul_add_one {x : ℕ} (hx : x % 2 = 1) :
    1 ≤ padicValNat 2 (3 * x + 1) := by
  by_contra hlt
  have h0 : padicValNat 2 (3 * x + 1) = 0 := by omega
  have heq := two_pow_padicValNat_mul_syracuse x
  rw [h0, pow_zero, one_mul] at heq
  have hsodd := syracuse_odd x
  omega

/-- Pure halving run under the shortcut map `T₁`. -/
lemma iterate_T₁_two_pow_mul (k z : ℕ) : Collatz.T₁^[k] (2 ^ k * z) = z := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hev : (2 ^ (k + 1) * z) % 2 = 0 := by
      rw [pow_succ, mul_comm (2 ^ k) 2, mul_assoc]; omega
    have hstep : Collatz.T₁ (2 ^ (k + 1) * z) = 2 ^ k * z := by
      rw [T₁_even hev, pow_succ, mul_comm (2 ^ k) 2, mul_assoc,
        Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    rw [Function.iterate_succ_apply, hstep, ih]

/-- For odd `x`, executing `padicValNat 2 (3 * x + 1)` steps of `T₁` yields `syracuse x`. -/
lemma iterate_T₁_padicValNat_eq_syracuse {x : ℕ} (hx : x % 2 = 1) :
    Collatz.T₁^[padicValNat 2 (3 * x + 1)] x = Collatz.syracuse x := by
  have hq : 1 ≤ padicValNat 2 (3 * x + 1) := one_le_padicValNat_three_mul_add_one hx
  obtain ⟨m, hm⟩ : ∃ m, padicValNat 2 (3 * x + 1) = m + 1 := ⟨padicValNat 2 (3 * x + 1) - 1, by omega⟩
  rw [hm, Function.iterate_succ_apply]
  have heq := two_pow_padicValNat_mul_syracuse x
  rw [hm, pow_succ, mul_comm (2 ^ m) 2, mul_assoc] at heq
  have hT1 : Collatz.T₁ x = 2 ^ m * Collatz.syracuse x := by
    rw [T₁_odd hx, ← heq, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  rw [hT1, iterate_T₁_two_pow_mul]

/-- The `j`-th Syracuse iterate `r m j = syracuse^[j] m`. -/
def r (m j : ℕ) : ℕ := Collatz.syracuse^[j] m

/-- The `j`-th Syracuse 2-adic step valuation `q m j = ν₂(3 * r m (j - 1) + 1)` (for `j ≥ 1`). -/
def q (m j : ℕ) : ℕ := padicValNat 2 (3 * r m (j - 1) + 1)

/-- Total shortcut steps `E = ∑_{j=1}^N q_j` across the first `N` Syracuse steps. -/
def evenSum (m N : ℕ) : ℕ := ∑ j ∈ Finset.Icc 1 N, q m j

@[simp] lemma r_zero (m : ℕ) : r m 0 = m := rfl

lemma r_succ (m j : ℕ) : r m (j + 1) = Collatz.syracuse (r m j) :=
  Function.iterate_succ_apply' Collatz.syracuse j m

lemma q_succ (m j : ℕ) : q m (j + 1) = padicValNat 2 (3 * r m j + 1) := rfl

@[simp] lemma evenSum_zero (m : ℕ) : evenSum m 0 = 0 := by
  simp [evenSum]

lemma evenSum_succ (m N : ℕ) : evenSum m (N + 1) = evenSum m N + q m (N + 1) := by
  unfold evenSum
  have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp), add_comm]

lemma r_odd {m : ℕ} (hm : m % 2 = 1) (j : ℕ) : r m j % 2 = 1 := by
  induction j with
  | zero => exact hm
  | succ j _ => rw [r_succ]; exact syracuse_odd _

lemma r_pos {m : ℕ} (hm : m % 2 = 1) (j : ℕ) : 0 < r m j := by
  have := r_odd hm j
  omega

lemma r_mod_three_ne_zero (m : ℕ) {j : ℕ} (hj : 1 ≤ j) : r m j % 3 ≠ 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [r_succ]
  exact syracuse_mod_three_ne_zero _

lemma one_le_q {m : ℕ} (hm : m % 2 = 1) {j : ℕ} (hj : 1 ≤ j) : 1 ≤ q m j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [q_succ]
  exact one_le_padicValNat_three_mul_add_one (r_odd hm k)

lemma two_pow_q_mul_r (m : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    2 ^ q m j * r m j = 3 * r m (j - 1) + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simpa [q_succ, r_succ] using two_pow_padicValNat_mul_syracuse (r m k)

lemma two_pow_q_succ_mul_r_succ (m j : ℕ) :
    2 ^ q m (j + 1) * r m (j + 1) = 3 * r m j + 1 :=
  two_pow_q_mul_r m (by omega : 1 ≤ j + 1)

lemma N_le_evenSum {m : ℕ} (hm : m % 2 = 1) (N : ℕ) : N ≤ evenSum m N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [evenSum_succ]
    have hq := one_le_q hm (by omega : 1 ≤ N + 1)
    omega

/-- `T₁^[evenSum m N] m = r m N` for every odd `m` and `N : ℕ`. -/
theorem iterate_T₁_evenSum {m : ℕ} (hm : m % 2 = 1) (N : ℕ) :
    Collatz.T₁^[evenSum m N] m = r m N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [evenSum_succ, add_comm (evenSum m N), Function.iterate_add_apply, ih, q_succ, r_succ]
    exact iterate_T₁_padicValNat_eq_syracuse (r_odd hm N)

/-- `3 ^ N * m ≤ 2 ^ evenSum m N * r m N` for every `m` and `N : ℕ`. -/
theorem three_pow_mul_le_two_pow_evenSum_mul_r (m N : ℕ) :
    3 ^ N * m ≤ 2 ^ evenSum m N * r m N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [evenSum_succ, Nat.pow_add 2, mul_assoc, two_pow_q_succ_mul_r_succ]
    calc 3 ^ (N + 1) * m = 3 * (3 ^ N * m) := by rw [pow_succ]; ring
      _ ≤ 3 * (2 ^ evenSum m N * r m N) := Nat.mul_le_mul_left 3 ih
      _ ≤ 2 ^ evenSum m N * (3 * r m N + 1) := by
          have : 1 ≤ 2 ^ evenSum m N := Nat.one_le_pow _ 2 (by norm_num)
          nlinarith

/-- The 3-adic height `h₃(y) = ν₃(y + 1)`. -/
def h₃ (y : ℕ) : ℕ := padicValNat 3 (y + 1)

/-- The normalized base `zBase(y) = ((y + 1) / 3 ^ h₃(y)) * 2 ^ h₃(y) - 1`. -/
def zBase (y : ℕ) : ℕ := ((y + 1) / 3 ^ h₃ y) * 2 ^ h₃ y - 1

lemma one_le_div_three_pow_h₃ (y : ℕ) : 1 ≤ (y + 1) / 3 ^ h₃ y := by
  have hdvd : 3 ^ h₃ y ∣ (y + 1) := pow_padicValNat_dvd
  have hmul := Nat.mul_div_cancel' hdvd
  refine Nat.pos_of_ne_zero fun h0 => ?_
  rw [h0, mul_zero] at hmul
  omega

/-- Exact `ℕ` identity `3 ^ h₃(y) * (zBase(y) + 1) = 2 ^ h₃(y) * (y + 1)`. -/
theorem three_pow_h₃_mul_zBase_add_one (y : ℕ) :
    3 ^ h₃ y * (zBase y + 1) = 2 ^ h₃ y * (y + 1) := by
  unfold zBase
  have h1 : 1 ≤ (y + 1) / 3 ^ h₃ y := one_le_div_three_pow_h₃ y
  have h2 : 1 ≤ 2 ^ h₃ y := Nat.one_le_pow _ 2 (by norm_num)
  have hpos : 1 ≤ ((y + 1) / 3 ^ h₃ y) * 2 ^ h₃ y := Nat.mul_le_mul h1 h2
  rw [Nat.sub_add_cancel hpos]
  have hdvd : 3 ^ h₃ y ∣ (y + 1) := pow_padicValNat_dvd
  calc 3 ^ h₃ y * (((y + 1) / 3 ^ h₃ y) * 2 ^ h₃ y)
      = (3 ^ h₃ y * ((y + 1) / 3 ^ h₃ y)) * 2 ^ h₃ y := by ring
    _ = (y + 1) * 2 ^ h₃ y := by rw [Nat.mul_div_cancel' hdvd]
    _ = 2 ^ h₃ y * (y + 1) := by ring

/-- Exact `ℚ` identity `(3 : ℚ) ^ h₃(y) * (zBase(y) + 1) = 2 ^ h₃(y) * (y + 1)`. -/
theorem three_pow_h₃_mul_zBase_add_one_rat (y : ℕ) :
    (3 : ℚ) ^ h₃ y * ((zBase y : ℚ) + 1) = (2 : ℚ) ^ h₃ y * ((y : ℚ) + 1) := by
  exact_mod_cast three_pow_h₃_mul_zBase_add_one y

/-- `zBase y` is never `2 (mod 3)`. -/
lemma zBase_mod_three_ne_two (y : ℕ) : zBase y % 3 ≠ 2 := by
  intro hmod
  have hdvd3 : 3 ∣ (zBase y + 1) := by omega
  have h1 : 1 ≤ ((y + 1) / 3 ^ h₃ y) * 2 ^ h₃ y :=
    Nat.mul_le_mul (one_le_div_three_pow_h₃ y) (Nat.one_le_pow _ 2 (by norm_num))
  have hz1 : zBase y + 1 = ((y + 1) / 3 ^ h₃ y) * 2 ^ h₃ y := by
    unfold zBase
    exact Nat.sub_add_cancel h1
  rw [hz1] at hdvd3
  have hcop : Nat.Coprime 3 (2 ^ h₃ y) := Nat.Coprime.pow_right _ (by decide)
  have hdvdq : 3 ∣ ((y + 1) / 3 ^ h₃ y) := hcop.dvd_of_dvd_mul_right hdvd3
  exact not_dvd_div_pow_padicValNat (p := 3) (n := y + 1) (by norm_num) (by omega) hdvdq

/-- For odd `y`, `zBase y` is odd. -/
lemma zBase_odd {y : ℕ} (hy : y % 2 = 1) : zBase y % 2 = 1 := by
  have heq := three_pow_h₃_mul_zBase_add_one y
  have hev : 2 ∣ 2 ^ h₃ y * (y + 1) := dvd_mul_of_dvd_right (by omega) _
  rw [← heq] at hev
  have hcop : Nat.Coprime 2 (3 ^ h₃ y) := Nat.Coprime.pow_right _ (by decide)
  have hdvd : 2 ∣ (zBase y + 1) := hcop.dvd_of_dvd_mul_left hev
  omega

/-- For odd `y` with `1 ≤ h₃ y`, `zBase y ≡ 3 (mod 4)`. -/
lemma zBase_mod_four_eq_three_of_h₃_pos {y : ℕ} (hy : y % 2 = 1) (hh : 1 ≤ h₃ y) :
    zBase y % 4 = 3 := by
  have heq := three_pow_h₃_mul_zBase_add_one y
  obtain ⟨k, hk⟩ : ∃ k, h₃ y = k + 1 := ⟨h₃ y - 1, by omega⟩
  have hdvd4 : 4 ∣ 2 ^ h₃ y * (y + 1) := by
    rw [hk, pow_succ]
    obtain ⟨c, hc⟩ : 2 ∣ (y + 1) := by omega
    refine ⟨2 ^ k * c, ?_⟩
    rw [hc]
    ring
  rw [← heq] at hdvd4
  have hcop : Nat.Coprime 4 (3 ^ h₃ y) := Nat.Coprime.pow_right _ (by decide)
  have hdvd : 4 ∣ (zBase y + 1) := hcop.dvd_of_dvd_mul_left hdvd4
  omega

/-- Starting from `zBase y` (for odd `y`), `h₃ y` consecutive `q = 1` Syracuse steps reach `y`. -/
theorem r_zBase_h₃_eq {y : ℕ} (hy : y % 2 = 1) : r (zBase y) (h₃ y) = y := by
  have haux : ∀ k z : ℕ, 3 ^ k * (z + 1) = 2 ^ k * (y + 1) → r z k = y := by
    intro k
    induction k with
    | zero =>
      intro z hzy
      simp at hzy
      simpa using hzy
    | succ k ih =>
      intro z hzy
      have hzodd : z % 2 = 1 := by
        have hev : 2 ∣ 2 ^ (k + 1) * (y + 1) := by
          rw [pow_succ]; exact ⟨2 ^ k * (y + 1), by ring⟩
        rw [← hzy] at hev
        have hcop : Nat.Coprime 2 (3 ^ (k + 1)) := Nat.Coprime.pow_right _ (by decide)
        have hdvd := hcop.dvd_of_dvd_mul_left hev
        omega
      let z' := (3 * z + 1) / 2
      have h2z' : 2 * z' = 3 * z + 1 := by dsimp [z']; omega
      have h2z'1 : 2 * (z' + 1) = 3 * (z + 1) := by omega
      have hwk : 2 * (3 ^ k * (z' + 1)) = 2 * (2 ^ k * (y + 1)) := by
        calc 2 * (3 ^ k * (z' + 1)) = 3 ^ k * (2 * (z' + 1)) := by ring
          _ = 3 ^ k * (3 * (z + 1)) := by rw [h2z'1]
          _ = 3 ^ (k + 1) * (z + 1) := by rw [pow_succ]; ring
          _ = 2 ^ (k + 1) * (y + 1) := hzy
          _ = 2 * (2 ^ k * (y + 1)) := by rw [pow_succ]; ring
      have hwk' : 3 ^ k * (z' + 1) = 2 ^ k * (y + 1) :=
        Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) hwk
      have hz'odd : z' % 2 = 1 := by
        have hev : 2 ∣ 2 ^ k * (y + 1) := dvd_mul_of_dvd_right (by omega) _
        rw [← hwk'] at hev
        have hcop : Nat.Coprime 2 (3 ^ k) := Nat.Coprime.pow_right _ (by decide)
        have hdvd := hcop.dvd_of_dvd_mul_left hev
        omega
      have hpad : padicValNat 2 (3 * z + 1) = 1 := by
        rw [padicValNat_eq_iff (by norm_num) (by omega)]
        refine ⟨by omega, ?_⟩
        rw [show (2 : ℕ) ^ (1 + 1) = 4 from rfl, ← h2z']
        omega
      have hsyr : Collatz.syracuse z = z' := by
        unfold Collatz.syracuse
        rw [hpad, pow_one]
      have hstep : r z (k + 1) = r (Collatz.syracuse z) k := by
        unfold r
        exact Function.iterate_succ_apply Collatz.syracuse k z
      rw [hstep, hsyr]
      exact ih z' hwk'
  exact haux (h₃ y) (zBase y) (three_pow_h₃_mul_zBase_add_one y)

/-- **3-Adic Start Invariance (`syracuse_mod_three_pow_eq_of_valWord`).**
If two starts `m₁, m₂` share the same 2-adic Syracuse valuations on steps `1, …, j`, then
`r m₁ j ≡ r m₂ j [MOD 3 ^ j]`. -/
theorem syracuse_mod_three_pow_eq_of_valWord {m₁ m₂ j : ℕ}
    (hq : ∀ i ∈ Finset.Icc 1 j, q m₁ i = q m₂ i) :
    r m₁ j ≡ r m₂ j [MOD 3 ^ j] := by
  induction j with
  | zero =>
    simp [Nat.ModEq, Nat.mod_one]
  | succ j ih =>
    have hprev : r m₁ j ≡ r m₂ j [MOD 3 ^ j] :=
      ih fun i hi => hq i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
        le_trans (Finset.mem_Icc.mp hi).2 (Nat.le_succ j)⟩)
    have hmul3 : 3 * r m₁ j ≡ 3 * r m₂ j [MOD 3 ^ (j + 1)] := by
      rw [Nat.ModEq] at hprev ⊢
      rw [pow_succ, mul_comm (3 ^ j) 3, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hprev]
    have hlin : 3 * r m₁ j + 1 ≡ 3 * r m₂ j + 1 [MOD 3 ^ (j + 1)] :=
      hmul3.add_right 1
    have hqj : q m₁ (j + 1) = q m₂ (j + 1) :=
      hq (j + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hprod : 2 ^ q m₁ (j + 1) * r m₁ (j + 1) ≡ 2 ^ q m₁ (j + 1) * r m₂ (j + 1) [MOD 3 ^ (j + 1)] := by
      have e1 := two_pow_q_succ_mul_r_succ m₁ j
      have e2 := two_pow_q_succ_mul_r_succ m₂ j
      rw [← hqj] at e2
      rwa [e1, e2]
    have hcop : Nat.Coprime (3 ^ (j + 1)) (2 ^ q m₁ (j + 1)) :=
      Nat.Coprime.pow _ _ (by decide)
    exact Nat.ModEq.cancel_left_of_coprime hcop hprod

/-- Remainder form of `syracuse_mod_three_pow_eq_of_valWord`. -/
theorem r_mod_three_pow_eq_of_valWord {m₁ m₂ j : ℕ}
    (hq : ∀ i ∈ Finset.Icc 1 j, q m₁ i = q m₂ i) :
    r m₁ j % 3 ^ j = r m₂ j % 3 ^ j :=
  syracuse_mod_three_pow_eq_of_valWord hq

/-- Congruence `y₁ ≡ y₂ [MOD 3 ^ j]` with `h₃ y₁ < j` preserves `h₃` and `zBase mod 3 ^ (j - h₃ y₁)`. -/
lemma h₃_and_zBase_eq_of_modEq {y₁ y₂ j : ℕ} (hmod : y₁ ≡ y₂ [MOD 3 ^ j]) (hlt : h₃ y₁ < j) :
    h₃ y₁ = h₃ y₂ ∧ zBase y₁ ≡ zBase y₂ [MOD 3 ^ (j - h₃ y₁)] := by
  have hmod1 : y₁ + 1 ≡ y₂ + 1 [MOD 3 ^ j] := hmod.add_right 1
  have hle : h₃ y₁ + 1 ≤ j := by omega
  have hdvd_pow : 3 ^ (h₃ y₁ + 1) ∣ 3 ^ j := Nat.pow_dvd_pow 3 hle
  have hmod_h1 : y₁ + 1 ≡ y₂ + 1 [MOD 3 ^ (h₃ y₁ + 1)] := Nat.ModEq.of_dvd hdvd_pow hmod1
  have hdvd_h : 3 ^ h₃ y₁ ∣ (y₁ + 1) := pow_padicValNat_dvd
  have hndvd_h1 : ¬ 3 ^ (h₃ y₁ + 1) ∣ (y₁ + 1) :=
    not_pow_succ_padicValNat_dvd (by norm_num) (by omega)
  have hdvd_y2 : 3 ^ h₃ y₁ ∣ (y₂ + 1) := by
    have hmod_h : y₁ + 1 ≡ y₂ + 1 [MOD 3 ^ h₃ y₁] :=
      Nat.ModEq.of_dvd (Nat.pow_dvd_pow 3 (Nat.le_succ (h₃ y₁))) hmod_h1
    exact (Nat.ModEq.dvd_iff hmod_h dvd_rfl).mp hdvd_h
  have hndvd_y2 : ¬ 3 ^ (h₃ y₁ + 1) ∣ (y₂ + 1) := by
    intro hd
    exact hndvd_h1 ((Nat.ModEq.dvd_iff hmod_h1 dvd_rfl).mpr hd)
  have hh_eq : h₃ y₁ = h₃ y₂ := by
    symm
    unfold h₃
    exact (padicValNat_eq_iff (by norm_num) (by omega)).mpr ⟨hdvd_y2, hndvd_y2⟩
  refine ⟨hh_eq, ?_⟩
  let h := h₃ y₁
  let s₁ := (y₁ + 1) / 3 ^ h
  let s₂ := (y₂ + 1) / 3 ^ h
  have hy1 : 3 ^ h * s₁ = y₁ + 1 := Nat.mul_div_cancel' hdvd_h
  have hy2 : 3 ^ h * s₂ = y₂ + 1 := Nat.mul_div_cancel' hdvd_y2
  have hj_split : 3 ^ j = 3 ^ h * 3 ^ (j - h) := by
    rw [← pow_add, show h + (j - h) = j by omega]
  have hs_mod : s₁ ≡ s₂ [MOD 3 ^ (j - h)] := by
    rw [Nat.ModEq] at hmod1 ⊢
    rw [← hy1, ← hy2, hj_split, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmod1
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ h) hmod1
  have hz_add : zBase y₁ + 1 ≡ zBase y₂ + 1 [MOD 3 ^ (j - h)] := by
    have hz1 : zBase y₁ + 1 = s₁ * 2 ^ h := by
      unfold zBase
      exact Nat.sub_add_cancel (Nat.mul_le_mul (one_le_div_three_pow_h₃ y₁)
        (Nat.one_le_pow _ 2 (by norm_num)))
    have hz2 : zBase y₂ + 1 = s₂ * 2 ^ h := by
      unfold zBase
      rw [← hh_eq]
      have hs2_pos : 1 ≤ s₂ := by
        refine Nat.pos_of_ne_zero fun h0 => ?_
        rw [h0, mul_zero] at hy2
        omega
      exact Nat.sub_add_cancel (Nat.mul_le_mul hs2_pos (Nat.one_le_pow _ 2 (by norm_num)))
    rw [hz1, hz2]
    exact hs_mod.mul_right (2 ^ h)
  exact Nat.ModEq.add_right_cancel' 1 hz_add

/-- **Height Start-Invariance Corollary**: if `m₁, m₂` share valuations `1..j` and `h₃ (r m₁ j) < j`,
then `h₃ (r m₁ j) = h₃ (r m₂ j)`. -/
theorem h₃_eq_of_valWord_of_lt {m₁ m₂ j : ℕ}
    (hq : ∀ i ∈ Finset.Icc 1 j, q m₁ i = q m₂ i) (hlt : h₃ (r m₁ j) < j) :
    h₃ (r m₁ j) = h₃ (r m₂ j) :=
  (h₃_and_zBase_eq_of_modEq (syracuse_mod_three_pow_eq_of_valWord hq) hlt).1

/-- **Base `zBase` Start-Invariance Corollary**: if `m₁, m₂` share valuations `1..j` and `h₃ (r m₁ j) < j`,
then `zBase (r m₁ j) ≡ zBase (r m₂ j) [MOD 3 ^ (j - h₃ (r m₁ j))]`. -/
theorem zBase_modEq_of_valWord_of_lt {m₁ m₂ j : ℕ}
    (hq : ∀ i ∈ Finset.Icc 1 j, q m₁ i = q m₂ i) (hlt : h₃ (r m₁ j) < j) :
    zBase (r m₁ j) ≡ zBase (r m₂ j) [MOD 3 ^ (j - h₃ (r m₁ j))] :=
  (h₃_and_zBase_eq_of_modEq (syracuse_mod_three_pow_eq_of_valWord hq) hlt).2

/-!
====================================================================================================
## Section 2 — 3-Lag & 4-Lag Ordered-Coverage Ceilings via the 101-State `(x mod 81, mask)` Potential
====================================================================================================
-/

/-- 3-lag rule indicator (`t ∈ {0, 1, 2}`) parameterized by `z81 = zBase(y) % 81`. -/
def isThreeLagHitZ (z81 t : ℕ) : Bool :=
  match t with
  | 0 => true
  | 1 => decide (z81 % 9 ≠ 4)
  | 2 => decide (z81 % 27 ≠ 10 ∧ z81 % 27 ≠ 13)
  | _ => false

/-- 4-lag rule indicator (`t ∈ {0, 1, 2, 3}`, matching `#13159` & `#13161`) parameterized by
`z81 = zBase(y) % 81` and `hPos = decide (1 ≤ h₃(y))`. -/
def isFourLagHitZ (z81 : ℕ) (hPos : Bool) (t : ℕ) : Bool :=
  match t with
  | 0 => true
  | 1 => decide (z81 % 9 ≠ 4)
  | 2 => decide (z81 % 27 ≠ 10 ∧ z81 % 27 ≠ 13)
  | 3 =>
      decide (z81 % 81 ≠ 10 ∧ z81 % 81 ≠ 28 ∧ z81 % 81 ≠ 40 ∧ z81 % 81 ≠ 76) &&
      !(hPos && decide (z81 % 81 = 25 ∨ z81 % 81 = 30))
  | _ => false

/-- Positive positions in `{1, …, j}` covered at column `j` by the 3-lag comparisons `h, h+1, h+2` (`W1735`). -/
def colThreeLag (m j : ℕ) : Finset ℕ :=
  (Finset.Icc 1 j).filter fun p =>
    ∃ t ∈ Finset.range 3, p + h₃ (r m j) + t = j ∧ isThreeLagHitZ (zBase (r m j) % 81) t = true

/-- Positive positions in `{1, …, j}` covered at column `j` by the 4-lag comparisons `h, h+1, h+2, h+3`
(`#13159` / `#13161`). -/
def colFourLag (m j : ℕ) : Finset ℕ :=
  (Finset.Icc 1 j).filter fun p =>
    ∃ t ∈ Finset.range 4, p + h₃ (r m j) + t = j ∧
      isFourLagHitZ (zBase (r m j) % 81) (decide (1 ≤ h₃ (r m j))) t = true

/-- Union of 3-lag covered positions across columns `j = 1, …, N`. -/
def threeLagCovered (m N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).biUnion (colThreeLag m)

/-- Union of 4-lag covered positions across columns `j = 1, …, N`. -/
def fourLagCovered (m N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).biUnion (colFourLag m)

@[simp] lemma threeLagCovered_zero (m : ℕ) : threeLagCovered m 0 = ∅ := by
  simp [threeLagCovered]

@[simp] lemma fourLagCovered_zero (m : ℕ) : fourLagCovered m 0 = ∅ := by
  simp [fourLagCovered]

lemma fourLagCovered_succ (m N : ℕ) :
    fourLagCovered m (N + 1) = fourLagCovered m N ∪ colFourLag m (N + 1) := by
  ext p
  simp only [fourLagCovered, Finset.mem_biUnion, Finset.mem_union, Finset.mem_Icc]
  constructor
  · rintro ⟨j, ⟨hj1, hjN1⟩, hpj⟩
    rcases eq_or_ne j (N + 1) with rfl | hne
    · exact Or.inr hpj
    · exact Or.inl ⟨j, ⟨hj1, by omega⟩, hpj⟩
  · rintro (⟨j, ⟨hj1, hjN⟩, hpj⟩ | hpN1)
    · exact ⟨j, ⟨hj1, by omega⟩, hpj⟩
    · exact ⟨N + 1, ⟨by omega, le_rfl⟩, hpN1⟩

lemma threeLagCovered_subset_Icc (m N : ℕ) : threeLagCovered m N ⊆ Finset.Icc 1 N := by
  intro p hp
  rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hpj⟩
  have hjN := (Finset.mem_Icc.mp hj).2
  have hp1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hpj).1
  exact Finset.mem_Icc.mpr ⟨hp1.1, le_trans hp1.2 hjN⟩

lemma fourLagCovered_subset_Icc (m N : ℕ) : fourLagCovered m N ⊆ Finset.Icc 1 N := by
  intro p hp
  rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hpj⟩
  have hjN := (Finset.mem_Icc.mp hj).2
  have hp1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hpj).1
  exact Finset.mem_Icc.mpr ⟨hp1.1, le_trans hp1.2 hjN⟩

lemma isThreeLagHitZ_imp_isFourLagHitZ (z81 : ℕ) (hPos : Bool) {t : ℕ} (ht : t < 3) :
    isThreeLagHitZ z81 t = true → isFourLagHitZ z81 hPos t = true := by
  rcases t with _ | _ | _ | t
  · intro _; rfl
  · exact id
  · exact id
  · omega

lemma colThreeLag_subset_colFourLag (m j : ℕ) : colThreeLag m j ⊆ colFourLag m j := by
  intro p hp
  obtain ⟨hpIcc, t, ht3_mem, heq, hhit⟩ := Finset.mem_filter.mp hp
  have ht3 : t < 3 := Finset.mem_range.mp ht3_mem
  refine Finset.mem_filter.mpr ⟨hpIcc, t, Finset.mem_range.mpr (by omega), heq, ?_⟩
  exact isThreeLagHitZ_imp_isFourLagHitZ _ _ ht3 hhit

/-- `threeLagCovered m N` is always a subset of `fourLagCovered m N`. -/
theorem threeLagCovered_subset_fourLagCovered (m N : ℕ) :
    threeLagCovered m N ⊆ fourLagCovered m N := by
  intro p hp
  rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hpj⟩
  exact Finset.mem_biUnion.mpr ⟨j, hj, colThreeLag_subset_colFourLag m j hpj⟩

/-- `(threeLagCovered m N).card ≤ (fourLagCovered m N).card`. -/
theorem card_threeLagCovered_le_card_fourLagCovered (m N : ℕ) :
    (threeLagCovered m N).card ≤ (fourLagCovered m N).card :=
  Finset.card_le_card (threeLagCovered_subset_fourLagCovered m N)

lemma card_colFourLag_le_four (m j : ℕ) : (colFourLag m j).card ≤ 4 := by
  have hsub : colFourLag m j ⊆ (Finset.range 4).image (fun t => j - (h₃ (r m j) + t)) := by
    intro p hp
    obtain ⟨_, t, ht_mem, heq, _⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_image.mpr ⟨t, ht_mem, ?_⟩
    omega
  exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))

/-- Columnwise 3-adic start invariance for both 3-lag and 4-lag sets. -/
lemma colLag_eq_of_valWord {m₁ m₂ j : ℕ}
    (hq : ∀ i ∈ Finset.Icc 1 j, q m₁ i = q m₂ i) :
    colThreeLag m₁ j = colThreeLag m₂ j ∧ colFourLag m₁ j = colFourLag m₂ j := by
  have hfour_sub : ∀ a b : ℕ, (∀ i ∈ Finset.Icc 1 j, q a i = q b i) →
      colFourLag a j ⊆ colFourLag b j := by
    intro a b hab p hp
    obtain ⟨hpIcc, t, ht4_mem, heq, hhit⟩ := Finset.mem_filter.mp hp
    have ht4 : t < 4 := Finset.mem_range.mp ht4_mem
    have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hpIcc).1
    have hhlt : h₃ (r a j) < j := by omega
    obtain ⟨hheq, hzmod⟩ := h₃_and_zBase_eq_of_modEq (syracuse_mod_three_pow_eq_of_valWord hab) hhlt
    refine Finset.mem_filter.mpr ⟨hpIcc, t, ht4_mem, by rwa [← hheq], ?_⟩
    rw [← hheq]
    have ht_le : t + 1 ≤ j - h₃ (r a j) := by omega
    have hdvd_t : 3 ^ (t + 1) ∣ 3 ^ (j - h₃ (r a j)) := Nat.pow_dvd_pow 3 ht_le
    have hz_t : zBase (r a j) % 3 ^ (t + 1) = zBase (r b j) % 3 ^ (t + 1) :=
      Nat.ModEq.of_dvd hdvd_t hzmod
    rcases t with _ | _ | _ | _ | t
    · exact hhit
    · have h9 : (zBase (r a j) % 81) % 9 = (zBase (r b j) % 81) % 9 := by
        rw [Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 81), Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 81)]
        simpa using hz_t
      simpa [isFourLagHitZ, h9] using hhit
    · have h27 : (zBase (r a j) % 81) % 27 = (zBase (r b j) % 81) % 27 := by
        rw [Nat.mod_mod_of_dvd _ (by decide : 27 ∣ 81), Nat.mod_mod_of_dvd _ (by decide : 27 ∣ 81)]
        simpa using hz_t
      simpa [isFourLagHitZ, h27] using hhit
    · have h81 : zBase (r a j) % 81 = zBase (r b j) % 81 := by
        simpa using hz_t
      simpa [isFourLagHitZ, h81] using hhit
    · omega
  have hthree_sub : ∀ a b : ℕ, (∀ i ∈ Finset.Icc 1 j, q a i = q b i) →
      colThreeLag a j ⊆ colThreeLag b j := by
    intro a b hab p hp
    obtain ⟨hpIcc, t, ht3_mem, heq, hhit⟩ := Finset.mem_filter.mp hp
    have ht3 : t < 3 := Finset.mem_range.mp ht3_mem
    have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hpIcc).1
    have hhlt : h₃ (r a j) < j := by omega
    obtain ⟨hheq, hzmod⟩ := h₃_and_zBase_eq_of_modEq (syracuse_mod_three_pow_eq_of_valWord hab) hhlt
    refine Finset.mem_filter.mpr ⟨hpIcc, t, ht3_mem, by rwa [← hheq], ?_⟩
    have ht_le : t + 1 ≤ j - h₃ (r a j) := by omega
    have hdvd_t : 3 ^ (t + 1) ∣ 3 ^ (j - h₃ (r a j)) := Nat.pow_dvd_pow 3 ht_le
    have hz_t : zBase (r a j) % 3 ^ (t + 1) = zBase (r b j) % 3 ^ (t + 1) :=
      Nat.ModEq.of_dvd hdvd_t hzmod
    rcases t with _ | _ | _ | t
    · exact hhit
    · have h9 : (zBase (r a j) % 81) % 9 = (zBase (r b j) % 81) % 9 := by
        rw [Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 81), Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 81)]
        simpa using hz_t
      simpa [isThreeLagHitZ, h9] using hhit
    · have h27 : (zBase (r a j) % 81) % 27 = (zBase (r b j) % 81) % 27 := by
        rw [Nat.mod_mod_of_dvd _ (by decide : 27 ∣ 81), Nat.mod_mod_of_dvd _ (by decide : 27 ∣ 81)]
        simpa using hz_t
      simpa [isThreeLagHitZ, h27] using hhit
    · omega
  have hq_symm : ∀ i ∈ Finset.Icc 1 j, q m₂ i = q m₁ i := fun i hi => (hq i hi).symm
  exact ⟨Finset.Subset.antisymm (hthree_sub m₁ m₂ hq) (hthree_sub m₂ m₁ hq_symm),
    Finset.Subset.antisymm (hfour_sub m₁ m₂ hq) (hfour_sub m₂ m₁ hq_symm)⟩

/-- **Full 3-Adic Start Invariance of `threeLagCovered`.** -/
theorem threeLagCovered_eq_of_valWord {m₁ m₂ N : ℕ}
    (hq : ∀ j ∈ Finset.Icc 1 N, q m₁ j = q m₂ j) :
    threeLagCovered m₁ N = threeLagCovered m₂ N := by
  unfold threeLagCovered
  refine Finset.biUnion_congr rfl fun j hj => ?_
  have hjN := (Finset.mem_Icc.mp hj).2
  exact (colLag_eq_of_valWord fun i hi =>
    hq i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, le_trans (Finset.mem_Icc.mp hi).2 hjN⟩)).1

/-- **Full 3-Adic Start Invariance of `fourLagCovered`.** -/
theorem fourLagCovered_eq_of_valWord {m₁ m₂ N : ℕ}
    (hq : ∀ j ∈ Finset.Icc 1 N, q m₁ j = q m₂ j) :
    fourLagCovered m₁ N = fourLagCovered m₂ N := by
  unfold fourLagCovered
  refine Finset.biUnion_congr rfl fun j hj => ?_
  have hjN := (Finset.mem_Icc.mp hj).2
  exact (colLag_eq_of_valWord fun i hi =>
    hq i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, le_trans (Finset.mem_Icc.mp hi).2 hjN⟩)).2

/-! ### Exact 101-State `(x mod 81, mask)` Potential Invariant & In-Kernel Verification -/

/-- `2 ^ (-q) mod 81` for `1 ≤ q ≤ 108` using `ord₈₁(2) = 54` (`2 ^ 108 ≡ 1 mod 81`). -/
def inv2Mod81 (q : ℕ) : ℕ := (2 ^ (108 - q)) % 81

/-- Truncated 3-adic valuation `ν₃(n)` when `n % 81 ≠ 0` (so `ν₃(n) ∈ {0, 1, 2, 3}`). -/
def v3Below4 (n : ℕ) : ℕ :=
  if n % 3 ≠ 0 then 0
  else if n % 9 ≠ 0 then 1
  else if n % 27 ≠ 0 then 2
  else 3

/-- Single bit contribution at offset `b` when bit `b` is set in `A` and clear in `sh`. -/
def gainBitAt (A sh b : ℕ) : ℕ :=
  if A.testBit b && !sh.testBit b then 1 else 0

/-- Number of newly set bits in `0..7` of `A` not masked by `sh = mask <<< 1`. -/
def gainBits (A sh : ℕ) : ℕ :=
  gainBitAt A sh 0 + gainBitAt A sh 1 + gainBitAt A sh 2 + gainBitAt A sh 3 +
  gainBitAt A sh 4 + gainBitAt A sh 5 + gainBitAt A sh 6 + gainBitAt A sh 7

/-- Exact 4-bit column bitmask `A` at height `h ∈ {0, 1}` and `z81 = zBase % 81`. -/
def exactLagMask (z81 h : ℕ) (hPos : Bool) : ℕ :=
  (if isFourLagHitZ z81 hPos 0 then 1 <<< h else 0) |||
  (if isFourLagHitZ z81 hPos 1 then 1 <<< (h + 1) else 0) |||
  (if isFourLagHitZ z81 hPos 2 then 1 <<< (h + 2) else 0) |||
  (if isFourLagHitZ z81 hPos 3 then 1 <<< (h + 3) else 0)

/-- One transition of `#13159`'s `(x mod 81, mask)` 4-lag relaxation automaton for `1 ≤ q ≤ 58`,
returning `(next_x, next_mask, step_excess_weight)`. -/
def autoStepNat (x mask q : ℕ) : ℕ × ℕ × ℤ :=
  let y := ((3 * x + 1) * inv2Mod81 q) % 81
  let sh := mask <<< 1
  if q == 1 then
    (y, sh &&& 15, 0)
  else if q == 2 || q == 4 then
    let A := exactLagMask y 0 false
    let gain := gainBits A sh
    (y, (sh ||| A) &&& 15, (gain : ℤ) - ((q : ℤ) - 1))
  else if q == 3 then
    let z81 := ((x + 80) * 61) % 81
    let A := exactLagMask z81 1 true
    let gain := gainBits A sh
    (y, (sh ||| A) &&& 15, (gain : ℤ) - 2)
  else
    if y == 80 then
      (y, sh &&& 15, 4 - ((q : ℤ) - 1))
    else
      let h := v3Below4 (y + 1)
      let A := 15 <<< h
      let gain := gainBits A sh
      (y, (sh ||| A) &&& 15, (gain : ℤ) - ((q : ℤ) - 1))

/-- Exact Bellman-Ford max-excess potential table (`some d` with `d ≤ 0` on all 101 reachable states,
`none` on all 1,195 unreachable states). Uses `Nat.beq` (`==`) for fast C++ kernel reduction. -/
def potNat (x mask : ℕ) : Option ℤ :=
  if x < 81 && mask < 16 then
    if x % 3 != 0 && mask == (if x % 3 == 1 then 15 else 14) then
      some 0
    else if (x == 4 && mask == 13) || (x == 8 && mask == 12) ||
        (x == 10 && (mask == 3 || mask == 11)) || (x == 13 && (mask == 9 || mask == 13)) ||
        (x == 17 && mask == 12) || (x == 20 && (mask == 2 || mask == 10)) ||
        (x == 22 && mask == 13) || (x == 26 && (mask == 8 || mask == 12)) ||
        (x == 28 && mask == 7) || (x == 31 && mask == 13) || (x == 35 && mask == 12) ||
        (x == 37 && mask == 11) || (x == 40 && (mask == 1 || mask == 9 || mask == 13)) ||
        (x == 44 && mask == 12) || (x == 47 && mask == 10) || (x == 49 && mask == 13) ||
        (x == 53 && (mask == 8 || mask == 12)) || (x == 56 && mask == 6) ||
        (x == 58 && mask == 13) || (x == 62 && mask == 12) || (x == 64 && mask == 11) ||
        (x == 67 && (mask == 9 || mask == 13)) || (x == 71 && (mask == 4 || mask == 12)) ||
        (x == 74 && mask == 10) || (x == 76 && (mask == 5 || mask == 13)) ||
        (x == 80 && (mask == 0 || mask == 8 || mask == 12)) then
      some 0
    else if (x == 26 && mask == 10) || (x == 40 && mask == 5) ||
        (x == 80 && (mask == 4 || mask == 10)) then
      some (-12)
    else if (x == 10 && mask == 7) || (x == 20 && mask == 6) then
      some (-13)
    else if x == 53 && mask == 10 then
      some (-14)
    else if x == 80 && mask == 6 then
      some (-42)
    else if x == 80 && mask == 2 then
      some (-48)
    else
      none
  else
    none

/-- Exported potential function `pot : Fin 81 → Fin 16 → Option ℤ` on `(x mod 81, mask)`. -/
def pot (x : Fin 81) (mask : Fin 16) : Option ℤ :=
  potNat x.val mask.val

/-- Initial column-1 mask: `15` (`0b1111`) if `x % 3 = 1`, `14` (`0b1110`) otherwise. -/
def initMaskNat (x : ℕ) : ℕ := if x % 3 == 1 then 15 else 14

private def countReachMasks (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => (if (potNat x m).isSome then 1 else 0) + countReachMasks x m

private def countReachStates : ℕ → ℕ
  | 0 => 0
  | x + 1 => countReachMasks x 16 + countReachStates x

/-- Exactly `101` states in `Fin 81 × Fin 16` have `pot x mask ≠ none`. -/
theorem pot_reachable_card_eq_101 : countReachStates 81 = 101 := by decide +kernel

private def checkInitLoop : ℕ → Bool
  | 0 => true
  | x + 1 =>
      (if x % 3 != 0 then decide (potNat x (initMaskNat x) = some 0) else true) &&
      checkInitLoop x

private def checkQsLoop (x mask : ℕ) (d : ℤ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
      let q := k + 1
      let step := autoStepNat x mask q
      (match potNat step.1 step.2.1 with
        | some d' => decide (step.1 < 81 ∧ step.2.1 < 16 ∧ d + step.2.2 ≤ d')
        | none => false) &&
      checkQsLoop x mask d k

private def checkMasksLoop (x : ℕ) : ℕ → Bool
  | 0 => true
  | m + 1 =>
      (match potNat x m with
        | some d => decide (d ≤ 0) && checkQsLoop x m d 58
        | none => true) &&
      checkMasksLoop x m

private def checkAllStatesLoop : ℕ → Bool
  | 0 => true
  | x + 1 => checkMasksLoop x 16 && checkAllStatesLoop x

/-- **In-Kernel Bellman-Ford Potential Certificate (`decide +kernel`).**
Verifies all 54 initial states (`pot = some 0`) and all `101 × 58 = 5,858` transitions (`d ≤ 0` and
`d + w ≤ d'`). -/
theorem pot_valid_certificate :
    checkInitLoop 81 = true ∧ checkAllStatesLoop 81 = true := by decide +kernel

private lemma pot_init_spec {x : ℕ} (hx : x < 81) (h3 : x % 3 ≠ 0) :
    potNat x (initMaskNat x) = some 0 := by
  have hall : ∀ n ≤ 81, checkInitLoop n = true → ∀ y < n, y % 3 ≠ 0 →
      potNat y (initMaskNat y) = some 0 := by
    intro n
    induction n with
    | zero => intro _ _ y hy; omega
    | succ n ih =>
      intro hn hloop y hy hy3
      simp only [checkInitLoop, Bool.and_eq_true] at hloop
      rcases eq_or_ne y n with rfl | hne
      · have hcond : (y % 3 != 0) = true := by simp [hy3]
        rw [hcond] at hloop
        exact of_decide_eq_true hloop.1
      · exact ih (by omega) hloop.2 y (by omega) hy3
  exact hall 81 le_rfl pot_valid_certificate.1 x hx h3

private lemma pot_step_spec {x mask : ℕ} {d : ℤ}
    (hx : x < 81) (hm : mask < 16) (hpot : potNat x mask = some d) :
    d ≤ 0 ∧ ∀ q, 1 ≤ q → q ≤ 58 →
      let step := autoStepNat x mask q
      step.1 < 81 ∧ step.2.1 < 16 ∧ ∃ d', potNat step.1 step.2.1 = some d' ∧ d + step.2.2 ≤ d' := by
  have hqs_lem : ∀ k : ℕ, checkQsLoop x mask d k = true →
      ∀ q, 1 ≤ q → q ≤ k →
        let step := autoStepNat x mask q
        step.1 < 81 ∧ step.2.1 < 16 ∧ ∃ d', potNat step.1 step.2.1 = some d' ∧ d + step.2.2 ≤ d' := by
    intro k
    induction k with
    | zero => intro _ q h1 hk; omega
    | succ k ih =>
      intro hloop q h1 hqk
      simp only [checkQsLoop, Bool.and_eq_true] at hloop
      rcases eq_or_ne q (k + 1) with rfl | hne
      · cases hpn : potNat (autoStepNat x mask (k + 1)).1 (autoStepNat x mask (k + 1)).2.1 with
        | none => rw [hpn] at hloop; simp at hloop
        | some d' =>
          rw [hpn] at hloop
          obtain ⟨hs1, hs2, hle⟩ := of_decide_eq_true hloop.1
          exact ⟨hs1, hs2, d', hpn, hle⟩
      · exact ih hloop.2 q h1 (by omega)
  have hmasks_lem : ∀ m ≤ 16, checkMasksLoop x m = true →
      ∀ mask' < m, ∀ d₀, potNat x mask' = some d₀ →
        d₀ ≤ 0 ∧ checkQsLoop x mask' d₀ 58 = true := by
    intro m
    induction m with
    | zero => intro _ _ mask' hm'; omega
    | succ m ih =>
      intro hm16 hloop mask' hlt d₀ hp0
      simp only [checkMasksLoop, Bool.and_eq_true] at hloop
      rcases eq_or_ne mask' m with rfl | hne
      · rw [hp0, Bool.and_eq_true, decide_eq_true_eq] at hloop
        exact hloop.1
      · exact ih (by omega) hloop.2 mask' (by omega) d₀ hp0
  have hstates_lem : ∀ n ≤ 81, checkAllStatesLoop n = true →
      ∀ x' < n, checkMasksLoop x' 16 = true := by
    intro n
    induction n with
    | zero => intro _ _ x' hx'; omega
    | succ n ih =>
      intro hn hloop x' hx'
      simp only [checkAllStatesLoop, Bool.and_eq_true] at hloop
      rcases eq_or_ne x' n with rfl | hne
      · exact hloop.1
      · exact ih (by omega) hloop.2 x' (by omega)
  have hcm := hstates_lem 81 le_rfl pot_valid_certificate.2 x hx
  obtain ⟨hd0, hcqs⟩ := hmasks_lem 16 le_rfl hcm mask hm d hpot
  exact ⟨hd0, hqs_lem 58 hcqs⟩

/-! ### Bitmask Superset Lemma & Mod-81 Syracuse Transition Exactness -/

private lemma testBit_nmask_lt4 :
    ∀ A < 256, ∀ mask < 16, ∀ b < 4,
      (((mask <<< 1) ||| A) &&& 15).testBit b = ((mask <<< 1).testBit b || A.testBit b) := by
  decide +kernel

private lemma testBit_exactLagMask :
    ∀ z81 < 81, ∀ h < 2, ∀ hPos : Bool, ∀ b < 8,
      (exactLagMask z81 h hPos).testBit b =
        (decide (h ≤ b ∧ b < h + 4) && isFourLagHitZ z81 hPos (b - h)) := by
  decide +kernel

private lemma exactLagMask_lt_256 :
    ∀ z81 < 81, ∀ h < 2, ∀ hPos : Bool, exactLagMask z81 h hPos < 256 := by
  decide +kernel

private lemma testBit_15_shiftLeft :
    ∀ h < 4, ∀ b < 8, (15 <<< h).testBit b = decide (h ≤ b ∧ b < h + 4) := by
  decide +kernel

private lemma gainBits_eq_card_filter (A sh : ℕ) :
    gainBits A sh = ((Finset.range 8).filter (fun b => A.testBit b && !sh.testBit b)).card := by
  rw [Finset.card_filter]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  unfold gainBits gainBitAt
  rfl

/-- Set of positions in `{1, …, j}` activated by bitmask `A` (`p = j - b`). -/
def addedSet (j A : ℕ) : Finset ℕ :=
  (Finset.Icc 1 j).filter fun p => A.testBit (j - p)

/-- Unified mask-shift and popcount-gain invariant for any 8-bit column mask `A < 256` at column `j ≥ 2`. -/
lemma step_superset_of_bitmask {j A mask : ℕ} {S : Finset ℕ}
    (hj : 2 ≤ j) (hA : A < 256) (hmask : mask < 16)
    (hinv : ∀ b < 4, mask.testBit b = true → (j - 1 ≤ b ∨ (j - 1) - b ∈ S)) :
    let S' := S ∪ addedSet j A
    let nmask := ((mask <<< 1) ||| A) &&& 15
    (∀ b < 4, nmask.testBit b = true → (j ≤ b ∨ j - b ∈ S')) ∧
    S'.card ≤ S.card + gainBits A (mask <<< 1) := by
  intro S' nmask
  constructor
  · intro b hb htb
    have htb' : ((mask <<< 1).testBit b || A.testBit b) = true := by
      rw [← testBit_nmask_lt4 A hA mask hmask b hb]
      exact htb
    rw [Bool.or_eq_true] at htb'
    rcases htb' with hsh | hAb
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hsh
      obtain ⟨hb1, hmb⟩ := hsh
      have hprev := hinv (b - 1) (by omega) hmb
      rcases hprev with hle | hmem
      · exact Or.inl (by omega)
      · right
        have heq : (j - 1) - (b - 1) = j - b := by omega
        rw [heq] at hmem
        exact Finset.mem_union_left _ hmem
    · by_cases hjb : j ≤ b
      · exact Or.inl hjb
      · right
        refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩)
        have heq : j - (j - b) = b := by omega
        rwa [heq]
  · rw [gainBits_eq_card_filter]
    have hunion : S' = S ∪ (addedSet j A \ S) := Finset.union_sdiff_self_eq_union.symm
    have hcard_le : S'.card ≤ S.card + (addedSet j A \ S).card := by
      rw [hunion]
      exact Finset.card_union_le S (addedSet j A \ S)
    refine le_trans hcard_le (Nat.add_le_add_left ?_ _)
    have himg : (addedSet j A \ S).image (fun p => j - p) ⊆
        (Finset.range 8).filter (fun b => A.testBit b && !(mask <<< 1).testBit b) := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨p, hp, rfl⟩
      obtain ⟨hp_add, hp_notS⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hpIcc, hAtb⟩ := Finset.mem_filter.mp hp_add
      obtain ⟨hp1, hpj⟩ := Finset.mem_Icc.mp hpIcc
      have hblt8 : j - p < 8 := by
        by_contra hge
        have hpow : A < 2 ^ (j - p) :=
          lt_of_lt_of_le (show A < 2 ^ 8 from hA)
            (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega))
        rw [Nat.testBit_lt_two_pow hpow] at hAtb
        contradiction
      have hnot_sh : (mask <<< 1).testBit (j - p) = false := by
        by_cases h0 : j - p = 0
        · rw [h0, Nat.testBit_shiftLeft]; simp
        · by_cases hle4 : j - p ≤ 4
          · rw [Nat.testBit_shiftLeft]
            have hge1 : j - p ≥ 1 := by omega
            simp only [hge1, decide_true, Bool.true_and]
            by_contra htrue
            have hmt : mask.testBit (j - p - 1) = true := by
              cases h : mask.testBit (j - p - 1)
              · exact False.elim (htrue (by simp [h]))
              · rfl
            rcases hinv (j - p - 1) (by omega) hmt with hle | hmem
            · omega
            · have heq : (j - 1) - (j - p - 1) = p := by omega
              rw [heq] at hmem
              exact hp_notS hmem
          · have hsh32 : mask <<< 1 < 2 ^ 5 := by
              rw [Nat.shiftLeft_eq]
              omega
            have hpow : mask <<< 1 < 2 ^ (j - p) :=
              lt_of_lt_of_le hsh32 (Nat.pow_le_pow_right (by norm_num) (by omega))
            exact Nat.testBit_lt_two_pow hpow
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hblt8, ?_⟩
      simp [hAtb, hnot_sh]
    have hinj : Set.InjOn (fun p => j - p) ↑(addedSet j A \ S) := by
      intro p₁ hp₁ p₂ hp₂ heq
      dsimp at heq
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp₁).1).1).2
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp₂).1).1).2
      omega
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card himg

/-- Mod-54 valuation reduction: maps `q > 58` to `5 + (q - 5) % 54 ∈ [5, 58]`. -/
def reduceQ (q : ℕ) : ℕ := if q ≤ 58 then q else 5 + (q - 5) % 54

lemma two_pow_54_mod_81 : 2 ^ 54 % 81 = 1 := by decide +kernel
lemma two_pow_108_mod_81 : 2 ^ 108 % 81 = 1 := by decide +kernel

lemma reduceQ_props {q : ℕ} (hq : 1 ≤ q) :
    1 ≤ reduceQ q ∧ reduceQ q ≤ 58 ∧ reduceQ q ≤ q ∧
    (q = 1 ↔ reduceQ q = 1) ∧ (q = 2 ↔ reduceQ q = 2) ∧
    (q = 3 ↔ reduceQ q = 3) ∧ (q = 4 ↔ reduceQ q = 4) ∧
    (5 ≤ q ↔ 5 ≤ reduceQ q) ∧ 2 ^ q % 81 = 2 ^ reduceQ q % 81 := by
  unfold reduceQ
  split_ifs with hle
  · refine ⟨hq, hle, le_rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, rfl⟩
  · have hmod_lt : (q - 5) % 54 < 54 := Nat.mod_lt _ (by norm_num)
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
    have hsplit : q = (5 + (q - 5) % 54) + 54 * ((q - 5) / 54) := by
      have := Nat.div_add_mod (q - 5) 54
      omega
    conv_lhs => rw [hsplit]
    rw [pow_add, pow_mul, Nat.mul_mod]
    have h1 : (2 ^ 54) ^ ((q - 5) / 54) % 81 = 1 := by
      induction (q - 5) / 54 with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ, Nat.mul_mod, ih, two_pow_54_mod_81]
    rw [h1, mul_one, Nat.mod_mod]

lemma mod81_step_eq {x y q : ℕ} (hq1 : 1 ≤ q) (heq : 2 ^ q * y = 3 * x + 1) :
    y % 81 = ((3 * (x % 81) + 1) * inv2Mod81 (reduceQ q)) % 81 := by
  obtain ⟨hq'1, hq'58, _, _, _, _, _, _, hpow⟩ := reduceQ_props hq1
  let q' := reduceQ q
  have h108 : q' + (108 - q') = 108 := by omega
  have hinv : (2 ^ q * 2 ^ (108 - q')) % 81 = 1 := by
    rw [Nat.mul_mod, hpow, ← Nat.mul_mod, ← pow_add, h108, two_pow_108_mod_81]
  have lhs_eq : ((2 ^ q * y) * 2 ^ (108 - q')) % 81 = y % 81 := by
    calc ((2 ^ q * y) * 2 ^ (108 - q')) % 81
        = ((2 ^ q * 2 ^ (108 - q')) * y) % 81 := by ring_nf
      _ = (((2 ^ q * 2 ^ (108 - q')) % 81) * (y % 81)) % 81 := Nat.mul_mod _ _ 81
      _ = (1 * (y % 81)) % 81 := by rw [hinv]
      _ = y % 81 := by simp
  rw [← lhs_eq, heq]
  unfold inv2Mod81
  change ((3 * x + 1) * 2 ^ (108 - q')) % 81 = ((3 * (x % 81) + 1) * (2 ^ (108 - q') % 81)) % 81
  rw [Nat.mul_mod (3 * x + 1) _ 81, Nat.mul_mod (3 * (x % 81) + 1) _ 81, Nat.mod_mod]
  rw [Nat.add_mod (3 * x), Nat.mul_mod 3 x, Nat.add_mod (3 * (x % 81)), Nat.mul_mod 3 (x % 81),
    Nat.mod_mod]

/-- Column `j ≥ 2` with `q m j = 1` covers a subset of column `j - 1`. -/
lemma colFourLag_subset_prev_of_q_eq_one {m j : ℕ} (hj : 2 ≤ j) (hq1 : q m j = 1) :
    colFourLag m j ⊆ colFourLag m (j - 1) := by
  have heq := two_pow_q_mul_r m (by omega : 1 ≤ j)
  rw [hq1, pow_one] at heq
  have hrel : 2 * (r m j + 1) = 3 * (r m (j - 1) + 1) := by omega
  have hh_succ : h₃ (r m j) = h₃ (r m (j - 1)) + 1 := by
    have hdvd : 3 ^ h₃ (r m (j - 1)) ∣ (r m (j - 1) + 1) := pow_padicValNat_dvd
    have hndvd : ¬ 3 ^ (h₃ (r m (j - 1)) + 1) ∣ (r m (j - 1) + 1) :=
      not_pow_succ_padicValNat_dvd (by norm_num) (by omega)
    have hdvd' : 3 ^ (h₃ (r m (j - 1)) + 1) ∣ (r m j + 1) := by
      have hd2 : 3 ^ (h₃ (r m (j - 1)) + 1) ∣ 2 * (r m j + 1) := by
        rw [hrel, pow_succ, mul_comm (3 ^ _) 3]
        exact mul_dvd_mul_left 3 hdvd
      have hcop : Nat.Coprime (3 ^ (h₃ (r m (j - 1)) + 1)) 2 := Nat.Coprime.pow_left _ (by decide)
      exact hcop.dvd_of_dvd_mul_left hd2
    have hndvd' : ¬ 3 ^ (h₃ (r m (j - 1)) + 2) ∣ (r m j + 1) := by
      intro hd
      have hd2 : 3 * 3 ^ (h₃ (r m (j - 1)) + 1) ∣ 3 * (r m (j - 1) + 1) := by
        rw [← hrel]
        have : 3 * 3 ^ (h₃ (r m (j - 1)) + 1) = 3 ^ (h₃ (r m (j - 1)) + 2) := by
          ring
        rw [this]
        exact dvd_mul_of_dvd_right hd 2
      exact hndvd ((mul_dvd_mul_iff_left (by norm_num : (3 : ℕ) ≠ 0)).mp hd2)
    unfold h₃
    exact (padicValNat_eq_iff (by norm_num) (by omega)).mpr ⟨hdvd', hndvd'⟩
  have hz_eq : zBase (r m j) = zBase (r m (j - 1)) := by
    have e1 := three_pow_h₃_mul_zBase_add_one (r m j)
    have e2 := three_pow_h₃_mul_zBase_add_one (r m (j - 1))
    rw [hh_succ] at e1
    have h3mul : 3 * (3 ^ h₃ (r m (j - 1)) * (zBase (r m j) + 1)) =
        3 * (3 ^ h₃ (r m (j - 1)) * (zBase (r m (j - 1)) + 1)) := by
      calc 3 * (3 ^ h₃ (r m (j - 1)) * (zBase (r m j) + 1))
          = 3 ^ (h₃ (r m (j - 1)) + 1) * (zBase (r m j) + 1) := by rw [pow_succ]; ring
        _ = 2 ^ (h₃ (r m (j - 1)) + 1) * (r m j + 1) := e1
        _ = 2 ^ h₃ (r m (j - 1)) * (2 * (r m j + 1)) := by rw [pow_succ]; ring
        _ = 2 ^ h₃ (r m (j - 1)) * (3 * (r m (j - 1) + 1)) := by rw [hrel]
        _ = 3 * (2 ^ h₃ (r m (j - 1)) * (r m (j - 1) + 1)) := by ring
        _ = 3 * (3 ^ h₃ (r m (j - 1)) * (zBase (r m (j - 1)) + 1)) := by rw [← e2]
    have hcancel := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 * 3 ^ h₃ (r m (j - 1)))
      (by simpa [mul_assoc] using h3mul)
    omega
  intro p hp
  obtain ⟨hpIcc, t, ht4_mem, heq_p, hhit⟩ := Finset.mem_filter.mp hp
  have ht4 : t < 4 := Finset.mem_range.mp ht4_mem
  obtain ⟨hp1, _⟩ := Finset.mem_Icc.mp hpIcc
  rw [hh_succ] at heq_p
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp1, by omega⟩, t, ht4_mem, by omega, ?_⟩
  rw [hz_eq] at hhit
  rcases t with _ | _ | _ | _ | t
  · exact hhit
  · exact hhit
  · exact hhit
  · simp only [isFourLagHitZ, hh_succ, Bool.and_eq_true, Bool.not_eq_true'] at hhit ⊢
    refine ⟨hhit.1, ?_⟩
    cases hpos : decide (1 ≤ h₃ (r m (j - 1)))
    · rfl
    · have h1 : decide (1 ≤ h₃ (r m (j - 1)) + 1) = true := decide_eq_true (by omega)
      simpa [h1] using hhit.2
  · omega

/-- For even `q m j` (`q ∈ {2, 4}`, or any even `q`), `r m j % 3 = 1`, `h₃ (r m j) = 0`, and
`zBase (r m j) = r m j`. -/
lemma h₃_and_zBase_of_q_even {m j : ℕ} (hj : 1 ≤ j) (hq_ev : q m j % 2 = 0) :
    r m j % 3 = 1 ∧ h₃ (r m j) = 0 ∧ zBase (r m j) = r m j := by
  have heq := two_pow_q_mul_r m hj
  have h2pow : 2 ^ q m j % 3 = 1 := by
    have hk : ∀ k, 2 ^ (2 * k) % 3 = 1 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [Nat.mul_succ, pow_add]; omega
    rw [show q m j = 2 * (q m j / 2) by omega]
    exact hk _
  have hrmod3 : r m j % 3 = 1 := by
    have hmod : (2 ^ q m j * r m j) % 3 = (3 * r m (j - 1) + 1) % 3 := by rw [heq]
    rw [Nat.mul_mod, h2pow] at hmod
    omega
  have hh0 : h₃ (r m j) = 0 := by
    unfold h₃
    exact padicValNat_eq_zero_of_not_dvd (by omega)
  have hz : zBase (r m j) = r m j := by
    unfold zBase
    rw [hh0, pow_zero, pow_zero, Nat.div_one, mul_one, Nat.add_sub_cancel]
  exact ⟨hrmod3, hh0, hz⟩

/-- For `j ≥ 2` and `q m j = 3`, `h₃ (r m j) = 1` and
`zBase (r m j) % 81 = (((r m (j - 1) % 81) + 80) * 61) % 81`. -/
lemma h₃_and_zBase_of_q_eq_three {m j : ℕ} (hj : 2 ≤ j) (hq3 : q m j = 3) :
    h₃ (r m j) = 1 ∧ zBase (r m j) % 81 = (((r m (j - 1) % 81) + 80) * 61) % 81 := by
  have heq := two_pow_q_mul_r m (by omega : 1 ≤ j)
  rw [hq3] at heq
  have h8 : 8 * (r m j + 1) = 3 * (r m (j - 1) + 3) := by omega
  have hr_ne0 : r m (j - 1) % 3 ≠ 0 := r_mod_three_ne_zero m (by omega : 1 ≤ j - 1)
  have hdvd3 : 3 ∣ (r m j + 1) := by
    have hd : 3 ∣ 8 * (r m j + 1) := ⟨r m (j - 1) + 3, h8⟩
    exact (by decide : Nat.Coprime 3 8).dvd_of_dvd_mul_left hd
  have hndvd9 : ¬ 9 ∣ (r m j + 1) := by
    intro hd9
    have hd9' : 9 ∣ 3 * (r m (j - 1) + 3) := by
      rw [← h8]; exact dvd_mul_of_dvd_right hd9 8
    omega
  have hh1 : h₃ (r m j) = 1 := by
    unfold h₃
    exact (padicValNat_eq_iff (by norm_num) (by omega)).mpr ⟨by simpa using hdvd3, by simpa using hndvd9⟩
  refine ⟨hh1, ?_⟩
  have hz_id := three_pow_h₃_mul_zBase_add_one (r m j)
  rw [hh1, pow_one, pow_one] at hz_id
  have h4z : 4 * zBase (r m j) + 1 = r m (j - 1) := by omega
  have h61 : zBase (r m j) + 81 * (3 * zBase (r m j) + 61) = (r m (j - 1) + 80) * 61 := by
    rw [← h4z]; ring
  have hmod : (zBase (r m j) + 81 * (3 * zBase (r m j) + 61)) % 81 = zBase (r m j) % 81 :=
    Nat.add_mul_mod_self_left _ 81 _
  rw [← hmod, h61, Nat.mul_mod (r m (j - 1) + 80) 61 81,
    Nat.mul_mod ((r m (j - 1) % 81) + 80) 61 81]
  rw [Nat.add_mod (r m (j - 1)) 80 81, Nat.add_mod (r m (j - 1) % 81) 80 81, Nat.mod_mod]

/-- **Main 4-Lag Ordered-Coverage Ceiling Theorem (`#13159` & `W1735`).**
For every odd integer `m` and every `N : ℕ`, `(fourLagCovered m N).card + N ≤ evenSum m N`. -/
theorem card_fourLagCovered_le_evenExcess {m : ℕ} (hm : m % 2 = 1) (N : ℕ) :
    (fourLagCovered m N).card + N ≤ evenSum m N := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp
  · have hind : ∀ j : ℕ, 1 ≤ j →
        ∃ (S : Finset ℕ) (mask : ℕ) (d : ℤ),
          fourLagCovered m j ⊆ S ∧
          mask < 16 ∧
          (∀ b < 4, mask.testBit b = true → (j ≤ b ∨ j - b ∈ S)) ∧
          potNat (r m j % 81) mask = some d ∧
          (S.card : ℤ) - ((evenSum m j : ℤ) - (j : ℤ)) ≤ d := by
      intro j hj1
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      clear hj1
      induction k with
      | zero =>
        let x₁ := r m 1 % 81
        have hx1_lt : x₁ < 81 := Nat.mod_lt _ (by norm_num)
        have hr1_ne0 : r m 1 % 3 ≠ 0 := r_mod_three_ne_zero m le_rfl
        have hx1_ne0 : x₁ % 3 ≠ 0 := by
          dsimp [x₁]
          rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 81)]
          exact hr1_ne0
        have hpot1 := pot_init_spec hx1_lt hx1_ne0
        have hcov1 : fourLagCovered m 1 = colFourLag m 1 := by
          unfold fourLagCovered
          simp
        by_cases hx1_mod : r m 1 % 3 = 1
        · have hx1_eq1 : x₁ % 3 = 1 := by
            dsimp [x₁]; rwa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 81)]
          have hinit_m : initMaskNat x₁ = 15 := by simp [initMaskNat, hx1_eq1]
          rw [hinit_m] at hpot1
          have hq1_ge2 : 2 ≤ q m 1 := by
            have hq1_pos := one_le_q hm (le_rfl : 1 ≤ 1)
            by_contra hlt2
            have hq1_eq1 : q m 1 = 1 := by omega
            have heq := two_pow_q_mul_r m (le_rfl : 1 ≤ 1)
            rw [hq1_eq1, pow_one] at heq
            omega
          have he1 : evenSum m 1 = q m 1 := by
            rw [show (1 : ℕ) = 0 + 1 from rfl, evenSum_succ, evenSum_zero, zero_add]
          refine ⟨{1}, 15, 0, ?_, by norm_num, ?_, hpot1, ?_⟩
          · rw [hcov1]
            intro p hp
            have hp1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
            exact Finset.mem_singleton.mpr (by omega)
          · intro b _ _
            by_cases hb0 : b = 0
            · right; subst hb0; simp
            · left; omega
          · rw [he1, Finset.card_singleton]
            omega
        · have hr1_eq2 : r m 1 % 3 = 2 := by omega
          have hx1_eq2 : x₁ % 3 = 2 := by
            dsimp [x₁]; rwa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 81)]
          have hinit_m : initMaskNat x₁ = 14 := by simp [initMaskNat, hx1_eq2]
          rw [hinit_m] at hpot1
          have hq1_ge1 : 1 ≤ q m 1 := one_le_q hm (le_rfl : 1 ≤ 1)
          have he1 : evenSum m 1 = q m 1 := by
            rw [show (1 : ℕ) = 0 + 1 from rfl, evenSum_succ, evenSum_zero, zero_add]
          have hcol_empty : colFourLag m 1 = ∅ := by
            apply Finset.eq_empty_of_forall_notMem
            intro p hp
            obtain ⟨hpIcc, t, _, heq_p, _⟩ := Finset.mem_filter.mp hp
            have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hpIcc).1
            have hh1_pos : 1 ≤ h₃ (r m 1) := by
              by_contra h0
              have hh0 : h₃ (r m 1) = 0 := by omega
              have heq3 := three_pow_h₃_mul_zBase_add_one (r m 1)
              rw [hh0] at heq3
              have hzn := zBase_mod_three_ne_two (r m 1)
              simp at heq3
              omega
            omega
          refine ⟨∅, 14, 0, ?_, by norm_num, ?_, hpot1, ?_⟩
          · rw [hcov1, hcol_empty]
          · intro b _ htb
            by_cases hb0 : b = 0
            · subst hb0; simp at htb
            · left; omega
          · rw [he1, Finset.card_empty]
            omega
      | succ k ih =>
        obtain ⟨S, mask, d, hsubS, hmask16, hinv, hpot, hexc⟩ := ih
        let j := k + 2
        have hj2 : 2 ≤ j := by dsimp [j]; omega
        let x := r m (k + 1) % 81
        let y := r m j % 81
        let qj := q m j
        have hqj1 : 1 ≤ qj := one_le_q hm (by omega : 1 ≤ j)
        let q' := reduceQ qj
        obtain ⟨hq'1, hq'58, hq'le, hq1_iff, hq2_iff, hq3_iff, hq4_iff, hq5_iff, _⟩ :=
          reduceQ_props hqj1
        have hx81 : x < 81 := Nat.mod_lt _ (by norm_num)
        obtain ⟨_, hstep_all⟩ := pot_step_spec hx81 hmask16 hpot
        obtain ⟨_, hnmask_lt, d', hpot', hd_step⟩ := hstep_all q' hq'1 hq'58
        have hy_eq : y = ((3 * x + 1) * inv2Mod81 q') % 81 :=
          mod81_step_eq hqj1 (two_pow_q_succ_mul_r_succ m (k + 1))
        have he_succ : evenSum m j = evenSum m (k + 1) + qj := evenSum_succ m (k + 1)
        have hcov_succ : fourLagCovered m j = fourLagCovered m (k + 1) ∪ colFourLag m j :=
          fourLagCovered_succ m (k + 1)
        -- Split across the branches of `autoStepNat x mask q'`
        by_cases h1 : qj = 1
        · have hq'eq1 : q' = 1 := hq1_iff.mp h1
          have hauto : autoStepNat x mask q' = (y, (mask <<< 1) &&& 15, 0) := by
            simp [autoStepNat, hq'eq1, hy_eq]
          rw [hauto] at hpot' hd_step hnmask_lt
          obtain ⟨hinv', hcard'⟩ := step_superset_of_bitmask (j := j) (A := 0) hj2
            (by norm_num) hmask16 (by simpa [j] using hinv)
          have hadded0 : addedSet j 0 = ∅ := by
            apply Finset.eq_empty_of_forall_notMem
            intro p hp
            have := (Finset.mem_filter.mp hp).2
            simp at this
          have hgain0 : gainBits 0 (mask <<< 1) = 0 := by simp [gainBits, gainBitAt]
          rw [hadded0, Finset.union_empty] at hinv' hcard'
          have hor0 : ((mask <<< 1) ||| 0) &&& 15 = (mask <<< 1) &&& 15 := by simp
          rw [hor0] at hinv'
          have hcol_sub : colFourLag m j ⊆ S := by
            have := colFourLag_subset_prev_of_q_eq_one hj2 h1
            have hprev_sub : colFourLag m (k + 1) ⊆ fourLagCovered m (k + 1) := by
              intro p hp
              exact Finset.mem_biUnion.mpr ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hp⟩
            exact Finset.Subset.trans (by simpa [j] using this) (Finset.Subset.trans hprev_sub hsubS)
          refine ⟨S, (mask <<< 1) &&& 15, d', ?_, hnmask_lt, hinv', hpot', ?_⟩
          · rw [hcov_succ]
            exact Finset.union_subset hsubS hcol_sub
          · rw [he_succ, show qj = 1 from h1]
            dsimp [j] at *
            omega
        · by_cases h24 : qj = 2 ∨ qj = 4
          · have hq'eq : q' = qj := by
              dsimp [q']
              rcases h24 with h2 | h4
              · exact (hq2_iff.mp h2).trans h2.symm
              · exact (hq4_iff.mp h4).trans h4.symm
            have hq'_24 : (q' == 2 || q' == 4) = true := by
              rw [hq'eq]
              rcases h24 with h2 | h4
              · simp [h2]
              · simp [h4]
            have hq'_ne1 : (q' == 1) = false := by
              rw [hq'eq]
              rcases h24 with h2 | h4
              · simp [h2]
              · simp [h4]
            have hqj_eq_q' : qj = q' := hq'eq.symm
            let A := exactLagMask y 0 false
            have hauto : autoStepNat x mask q' =
                (y, ((mask <<< 1) ||| A) &&& 15, (gainBits A (mask <<< 1) : ℤ) - ((q' : ℤ) - 1)) := by
              simp [autoStepNat, hq'_ne1, hq'_24, hy_eq, A]
            rw [hauto] at hpot' hd_step hnmask_lt
            have hy81 : y < 81 := Nat.mod_lt _ (by norm_num)
            have hA256 : A < 256 := exactLagMask_lt_256 y hy81 0 (by norm_num) false
            obtain ⟨hinv', hcard'⟩ := step_superset_of_bitmask (j := j) (A := A) hj2
              hA256 hmask16 (by simpa [j] using hinv)
            have hq_ev : qj % 2 = 0 := by rcases h24 with h2 | h4 <;> omega
            obtain ⟨_, hh0, hz_eq⟩ := h₃_and_zBase_of_q_even (m := m) (j := j) (by omega) hq_ev
            have hcol_sub : colFourLag m j ⊆ addedSet j A := by
              intro p hp
              obtain ⟨hpIcc, t, ht4_mem, heq_p, hhit⟩ := Finset.mem_filter.mp hp
              have ht4 : t < 4 := Finset.mem_range.mp ht4_mem
              rw [hh0] at heq_p
              rw [hh0, hz_eq] at hhit
              have hd0 : decide (1 ≤ 0) = false := rfl
              rw [hd0] at hhit
              change isFourLagHitZ y false t = true at hhit
              refine Finset.mem_filter.mpr ⟨hpIcc, ?_⟩
              have hjp : j - p = t := by omega
              rw [hjp]
              have htb := testBit_exactLagMask y hy81 0 (by norm_num) false t (by omega)
              dsimp [A]
              rw [htb]
              have hcond0 : decide (0 ≤ t ∧ t < 0 + 4) = true := decide_eq_true (by omega)
              rw [hcond0, Nat.sub_zero, Bool.true_and]
              exact hhit
            refine ⟨S ∪ addedSet j A, ((mask <<< 1) ||| A) &&& 15, d', ?_, hnmask_lt, hinv', hpot', ?_⟩
            · rw [hcov_succ]
              exact Finset.union_subset_union hsubS hcol_sub
            · rw [he_succ, hqj_eq_q']
              dsimp [j] at *
              omega
          · by_cases h3 : qj = 3
            · have hq'3 : q' = 3 := hq3_iff.mp h3
              let z81 := ((x + 80) * 61) % 81
              let A := exactLagMask z81 1 true
              have hauto : autoStepNat x mask q' =
                  (y, ((mask <<< 1) ||| A) &&& 15, (gainBits A (mask <<< 1) : ℤ) - 2) := by
                simp [autoStepNat, hq'3, hy_eq, z81, A]
              rw [hauto] at hpot' hd_step hnmask_lt
              have hz81_lt : z81 < 81 := Nat.mod_lt _ (by norm_num)
              have hA256 : A < 256 := exactLagMask_lt_256 z81 hz81_lt 1 (by norm_num) true
              obtain ⟨hinv', hcard'⟩ := step_superset_of_bitmask (j := j) (A := A) hj2
                hA256 hmask16 (by simpa [j] using hinv)
              obtain ⟨hh1, hz_mod81⟩ := h₃_and_zBase_of_q_eq_three (m := m) (j := j) hj2 h3
              have hz_eq_z81 : zBase (r m j) % 81 = z81 := by
                simpa [j, x, z81] using hz_mod81
              have hcol_sub : colFourLag m j ⊆ addedSet j A := by
                intro p hp
                obtain ⟨hpIcc, t, ht4_mem, heq_p, hhit⟩ := Finset.mem_filter.mp hp
                have ht4 : t < 4 := Finset.mem_range.mp ht4_mem
                rw [hh1] at heq_p
                rw [hh1, hz_eq_z81] at hhit
                have hd1 : decide (1 ≤ 1) = true := rfl
                rw [hd1] at hhit
                refine Finset.mem_filter.mpr ⟨hpIcc, ?_⟩
                have hjp : j - p = 1 + t := by omega
                rw [hjp]
                have htb := testBit_exactLagMask z81 hz81_lt 1 (by norm_num) true (1 + t) (by omega)
                dsimp [A]
                rw [htb]
                have hsub1 : 1 + t - 1 = t := by omega
                have hcond : decide (1 ≤ 1 + t ∧ 1 + t < 1 + 4) = true := decide_eq_true (by omega)
                rw [hcond, hsub1, Bool.true_and]
                exact hhit
              refine ⟨S ∪ addedSet j A, ((mask <<< 1) ||| A) &&& 15, d', ?_, hnmask_lt, hinv', hpot', ?_⟩
              · rw [hcov_succ]
                exact Finset.union_subset_union hsubS hcol_sub
              · rw [he_succ, show qj = 3 from h3]
                dsimp [j] at *
                omega
            · -- Remaining branch: `5 ≤ qj` (and hence `5 ≤ q'`)
              have h5 : 5 ≤ qj := by omega
              have hq'5 : 5 ≤ q' := hq5_iff.mp h5
              have hne1 : (q' == 1) = false := by simp; omega
              have hne24 : (q' == 2 || q' == 4) = false := by simp; omega
              have hne3 : (q' == 3) = false := by simp; omega
              by_cases hy80 : y = 80
              · have hauto : autoStepNat x mask q' =
                    (y, (mask <<< 1) &&& 15, 4 - ((q' : ℤ) - 1)) := by
                  simp [autoStepNat, hne1, hne24, hne3, ← hy_eq, hy80]
                rw [hauto] at hpot' hd_step hnmask_lt
                obtain ⟨hinv0, _⟩ := step_superset_of_bitmask (j := j) (A := 0) hj2
                  (by norm_num) hmask16 (by simpa [j] using hinv)
                have hadded0 : addedSet j 0 = ∅ := by
                  apply Finset.eq_empty_of_forall_notMem
                  intro p hp
                  have := (Finset.mem_filter.mp hp).2
                  simp at this
                rw [hadded0, Finset.union_empty, show ((mask <<< 1) ||| 0) &&& 15 = (mask <<< 1) &&& 15 by simp]
                  at hinv0
                have hcard_union : (S ∪ colFourLag m j).card ≤ S.card + 4 :=
                  le_trans (Finset.card_union_le S _)
                    (Nat.add_le_add_left (card_colFourLag_le_four m j) _)
                refine ⟨S ∪ colFourLag m j, (mask <<< 1) &&& 15, d', ?_, hnmask_lt, ?_, hpot', ?_⟩
                · rw [hcov_succ]
                  exact Finset.union_subset_union_left hsubS
                · intro b hb htb
                  rcases hinv0 b hb htb with hle | hmem
                  · exact Or.inl hle
                  · exact Or.inr (Finset.mem_union_left _ hmem)
                · rw [he_succ]
                  dsimp [j] at *
                  omega
              · have hy80_b : (y == 80) = false := by simp [hy80]
                let h := v3Below4 (y + 1)
                let A := 15 <<< h
                have hauto : autoStepNat x mask q' =
                    (y, ((mask <<< 1) ||| A) &&& 15,
                      (gainBits A (mask <<< 1) : ℤ) - ((q' : ℤ) - 1)) := by
                  simp [autoStepNat, hne1, hne24, hne3, ← hy_eq, hy80_b, h, A]
                rw [hauto] at hpot' hd_step hnmask_lt
                have hy_lt81 : y < 81 := Nat.mod_lt _ (by norm_num)
                have hh_lt4 : h < 4 := by
                  unfold h v3Below4
                  split_ifs <;> norm_num
                have hA256 : A < 256 := by
                  dsimp [A]
                  rw [Nat.shiftLeft_eq]
                  have : 2 ^ h ≤ 8 := by
                    have : h ≤ 3 := by omega
                    calc 2 ^ h ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) this
                      _ = 8 := by norm_num
                  omega
                obtain ⟨hinv', hcard'⟩ := step_superset_of_bitmask (j := j) (A := A) hj2
                  hA256 hmask16 (by simpa [j] using hinv)
                have hh_true : h₃ (r m j) = h := by
                  have hnot81 : ¬ 81 ∣ (r m j + 1) := by
                    intro hd81
                    have : (r m j + 1) % 81 = 0 := Nat.mod_eq_zero_of_dvd hd81
                    dsimp [y] at hy80 hy_lt81
                    omega
                  have hh_le3 : h₃ (r m j) < 4 := by
                    by_contra hge4
                    have hdpow : 81 ∣ 3 ^ h₃ (r m j) := by
                      change 3 ^ 4 ∣ 3 ^ h₃ (r m j)
                      exact Nat.pow_dvd_pow 3 (by omega)
                    exact hnot81 (dvd_trans hdpow pow_padicValNat_dvd)
                  have hmod81 : r m j ≡ y [MOD 3 ^ 4] := by
                    dsimp [y]
                    change r m j % 81 = (r m j % 81) % 81
                    rw [Nat.mod_mod]
                  have hheq_y : h₃ (r m j) = h₃ y := (h₃_and_zBase_eq_of_modEq hmod81 hh_le3).1
                  rw [hheq_y]
                  unfold h v3Below4 h₃
                  split_ifs with c3 c9 c27
                  · exact padicValNat_eq_zero_of_not_dvd (by omega)
                  · exact (padicValNat_eq_iff (by norm_num) (by omega)).mpr
                      ⟨by omega, by show ¬ 9 ∣ (y + 1); omega⟩
                  · exact (padicValNat_eq_iff (by norm_num) (by omega)).mpr
                      ⟨by show 9 ∣ (y + 1); omega, by show ¬ 27 ∣ (y + 1); omega⟩
                  · refine (padicValNat_eq_iff (by norm_num) (by omega)).mpr ⟨by show 27 ∣ (y + 1); omega, ?_⟩
                    show ¬ 81 ∣ (y + 1)
                    omega
                have hcol_sub : colFourLag m j ⊆ addedSet j A := by
                  intro p hp
                  obtain ⟨hpIcc, t, ht4_mem, heq_p, _⟩ := Finset.mem_filter.mp hp
                  have ht4 : t < 4 := Finset.mem_range.mp ht4_mem
                  rw [hh_true] at heq_p
                  refine Finset.mem_filter.mpr ⟨hpIcc, ?_⟩
                  have hjp : j - p = h + t := by omega
                  rw [hjp]
                  have htb := testBit_15_shiftLeft h hh_lt4 (h + t) (by omega)
                  dsimp [A]
                  rw [htb]
                  simp; omega
                refine ⟨S ∪ addedSet j A, ((mask <<< 1) ||| A) &&& 15, d', ?_, hnmask_lt, hinv', hpot', ?_⟩
                · rw [hcov_succ]
                  exact Finset.union_subset_union hsubS hcol_sub
                · rw [he_succ]
                  dsimp [j] at *
                  omega
    obtain ⟨S, mask, d, hsubS, hmask16, _, hpot, hexc⟩ := hind N hNpos
    have hd_le0 : d ≤ 0 :=
      (pot_step_spec (Nat.mod_lt _ (by norm_num)) hmask16 hpot).1
    have hcard_le : (fourLagCovered m N).card ≤ S.card := Finset.card_le_card hsubS
    omega

/-- **3-Lag Ordered-Coverage Ceiling Corollary (`W1735` §1 & §6).**
For every odd integer `m` and every `N : ℕ`, `(threeLagCovered m N).card + N ≤ evenSum m N`. -/
theorem card_threeLagCovered_le_evenExcess {m : ℕ} (hm : m % 2 = 1) (N : ℕ) :
    (threeLagCovered m N).card + N ≤ evenSum m N :=
  le_trans (Nat.add_le_add_right (card_threeLagCovered_le_card_fourLagCovered m N) N)
    (card_fourLagCovered_le_evenExcess hm N)

/-! ### Sharpness on `{1, 2}` Valuation Words (`W1735` §6) -/

/-- Every column `j ∈ Icc 1 N` with `q m j = 2` covers diagonal position `j` in `threeLagCovered m N`. -/
lemma filter_q_eq_two_subset_threeLagCovered (m N : ℕ) :
    (Finset.Icc 1 N).filter (fun j => q m j = 2) ⊆ threeLagCovered m N := by
  intro j hj
  obtain ⟨hjIcc, hq2⟩ := Finset.mem_filter.mp hj
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hjIcc).1
  obtain ⟨_, hh0, _⟩ := h₃_and_zBase_of_q_even hj1 (by rw [hq2])
  refine Finset.mem_biUnion.mpr ⟨j, hjIcc, ?_⟩
  refine Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hj1, le_rfl⟩, 0, Finset.mem_range.mpr (by norm_num), ?_, rfl⟩
  rw [hh0]; omega

/-- When `q m j ≤ 2` for all `j ∈ Icc 1 N` (with `m` odd), `evenSum m N = N + #{j : q m j = 2}`. -/
lemma evenSum_eq_add_card_val_two {m N : ℕ} (hm : m % 2 = 1)
    (hle2 : ∀ j ∈ Finset.Icc 1 N, q m j ≤ 2) :
    evenSum m N = N + ((Finset.Icc 1 N).filter (fun j => q m j = 2)).card := by
  unfold evenSum
  rw [Finset.card_filter]
  have hsum : ∑ j ∈ Finset.Icc 1 N, q m j =
      ∑ j ∈ Finset.Icc 1 N, (1 + if q m j = 2 then 1 else 0) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have h1 : 1 ≤ q m j := one_le_q hm (Finset.mem_Icc.mp hj).1
    have h2 : q m j ≤ 2 := hle2 j hj
    split_ifs <;> omega
  rw [hsum, Finset.sum_add_distrib]
  simp

/-- **Sharpness of `fourLagCovered` on `{1, 2}` Valuation Words (`W1735` §6).**
For every odd `m` (including multiples of `3`) and `N : ℕ`, if `q m j ≤ 2` for all `j ∈ Icc 1 N`,
then `(fourLagCovered m N).card = evenSum m N - N` and
`fourLagCovered m N = (Icc 1 N).filter (fun j => q m j = 2)`. -/
theorem card_fourLagCovered_eq_of_val_le_two {m N : ℕ} (hm : m % 2 = 1)
    (hle2 : ∀ j ∈ Finset.Icc 1 N, q m j ≤ 2) :
    (fourLagCovered m N).card = evenSum m N - N := by
  have hsub := Finset.Subset.trans (filter_q_eq_two_subset_threeLagCovered m N)
    (threeLagCovered_subset_fourLagCovered m N)
  have hlow : ((Finset.Icc 1 N).filter (fun j => q m j = 2)).card ≤ (fourLagCovered m N).card :=
    Finset.card_le_card hsub
  have hesum := evenSum_eq_add_card_val_two hm hle2
  have hup := card_fourLagCovered_le_evenExcess hm N
  omega

/-- **Sharpness of `threeLagCovered` on `{1, 2}` Valuation Words (`W1735` §6).** -/
theorem card_threeLagCovered_eq_of_val_le_two {m N : ℕ} (hm : m % 2 = 1)
    (hle2 : ∀ j ∈ Finset.Icc 1 N, q m j ≤ 2) :
    (threeLagCovered m N).card = evenSum m N - N := by
  have hlow : ((Finset.Icc 1 N).filter (fun j => q m j = 2)).card ≤ (threeLagCovered m N).card :=
    Finset.card_le_card (filter_q_eq_two_subset_threeLagCovered m N)
  have hesum := evenSum_eq_add_card_val_two hm hle2
  have hup := card_threeLagCovered_le_evenExcess hm N
  omega

/-- Exact set characterization `fourLagCovered m N = {j ∈ Icc 1 N | q m j = 2}` on `{1, 2}` words. -/
theorem fourLagCovered_eq_filter_of_val_le_two {m N : ℕ} (hm : m % 2 = 1)
    (hle2 : ∀ j ∈ Finset.Icc 1 N, q m j ≤ 2) :
    fourLagCovered m N = (Finset.Icc 1 N).filter (fun j => q m j = 2) := by
  have hsub := Finset.Subset.trans (filter_q_eq_two_subset_threeLagCovered m N)
    (threeLagCovered_subset_fourLagCovered m N)
  have hcard := card_fourLagCovered_eq_of_val_le_two hm hle2
  have hesum := evenSum_eq_add_card_val_two hm hle2
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

/-- Exact set characterization `threeLagCovered m N = {j ∈ Icc 1 N | q m j = 2}` on `{1, 2}` words. -/
theorem threeLagCovered_eq_filter_of_val_le_two {m N : ℕ} (hm : m % 2 = 1)
    (hle2 : ∀ j ∈ Finset.Icc 1 N, q m j ≤ 2) :
    threeLagCovered m N = (Finset.Icc 1 N).filter (fun j => q m j = 2) := by
  have hsub := filter_q_eq_two_subset_threeLagCovered m N
  have hcard := card_threeLagCovered_eq_of_val_le_two hm hle2
  have hesum := evenSum_eq_add_card_val_two hm hle2
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

/-!
====================================================================================================
## Section 3 — Self-Contained `VerifiedBelow 16384` & Unconditional `< 0.585 N` Ceiling (`W1735` §1)
====================================================================================================
-/

private def dropsWithin (x z : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
      let z' := Collatz.T₁ z
      decide (z' < x) || dropsWithin x z' fuel

private lemma dropsWithin_spec {x z fuel : ℕ} (h : dropsWithin x z fuel = true) :
    ∃ i : ℕ, 0 < i ∧ Collatz.T₁^[i] z < x := by
  induction fuel generalizing z with
  | zero => simp [dropsWithin] at h
  | succ fuel ih =>
    simp only [dropsWithin, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with hlt | hrec
    · exact ⟨1, by norm_num, by simpa using hlt⟩
    · obtain ⟨i, hi, hlt⟩ := ih hrec
      refine ⟨i + 1, by omega, ?_⟩
      rwa [Function.iterate_succ_apply]

private def allDropsMod4_3 (lo : ℕ) : ℕ → Bool
  | 0 => dropsWithin (4 * lo + 3) (4 * lo + 3) 110
  | d + 1 => allDropsMod4_3 lo d && allDropsMod4_3 (lo + 2 ^ d) d

private lemma allDropsMod4_3_spec {lo d : ℕ} (h : allDropsMod4_3 lo d = true)
    {k : ℕ} (hlo : lo ≤ k) (hhi : k < lo + 2 ^ d) :
    dropsWithin (4 * k + 3) (4 * k + 3) 110 = true := by
  induction d generalizing lo with
  | zero =>
    have hk : k = lo := by simp at hhi; omega
    subst hk
    exact h
  | succ d ih =>
    simp only [allDropsMod4_3, Bool.and_eq_true] at h
    by_cases hmid : k < lo + 2 ^ d
    · exact ih h.1 hlo hmid
    · exact ih h.2 (by omega) (by rw [pow_succ] at hhi; omega)

private theorem drops_mod4_3_below_16384 : allDropsMod4_3 0 12 = true := by decide +kernel

/-- **Self-Contained Kernel Verification `Collatz.VerifiedBelow 16384`.** -/
theorem verifiedBelow_16384 : Collatz.VerifiedBelow 16384 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn0 hn16384
    by_cases hn1 : n = 1
    · subst hn1; exact ⟨0, rfl⟩
    · rcases Nat.mod_two_eq_zero_or_one n with hev | hodd
      · have hhalf_pos : 0 < n / 2 := by omega
        have hhalf_lt : n / 2 < n := by omega
        obtain ⟨k, hk⟩ := ih (n / 2) hhalf_lt hhalf_pos (by omega)
        refine ⟨k + 1, ?_⟩
        rw [Function.iterate_succ_apply, Collatz.T, if_pos hev, hk]
      · by_cases hmod4 : n % 4 = 1
        · have hT1 : Collatz.T₁ n = (3 * n + 1) / 2 := T₁_odd hodd
          have hev1 : ((3 * n + 1) / 2) % 2 = 0 := by omega
          have hT2 : Collatz.T₁^[2] n = (3 * n + 1) / 4 := by
            change Collatz.T₁ (Collatz.T₁ n) = (3 * n + 1) / 4
            rw [hT1, T₁_even hev1]
            omega
          have hpos2 : 0 < Collatz.T₁^[2] n := by rw [hT2]; omega
          have hlt2 : Collatz.T₁^[2] n < n := by rw [hT2]; omega
          obtain ⟨k, hk⟩ := ih _ hlt2 hpos2 (by omega)
          obtain ⟨j, _, hj⟩ := exists_iterate_T_eq_iterate_T₁ 2 n
          exact ⟨k + j, by rw [Function.iterate_add_apply, hj, hk]⟩
        · have hmod4_3 : n % 4 = 3 := by omega
          let k := n / 4
          have hnk : n = 4 * k + 3 := by dsimp [k]; omega
          have hk_lt : k < 0 + 2 ^ 12 := by dsimp [k]; omega
          have hdrop := allDropsMod4_3_spec drops_mod4_3_below_16384 (Nat.zero_le k) hk_lt
          rw [← hnk] at hdrop
          obtain ⟨i, _, hlt_i⟩ := dropsWithin_spec hdrop
          have hpos_i : 0 < Collatz.T₁^[i] n := iterate_T₁_pos hn0 i
          obtain ⟨t, ht⟩ := ih _ hlt_i hpos_i (by omega)
          obtain ⟨j, _, hj⟩ := exists_iterate_T_eq_iterate_T₁ i n
          exact ⟨t + j, by rw [Function.iterate_add_apply, hj, ht]⟩

/-- Predicate asserting that `m` is the least positive integer not reaching `1` under `Collatz.T`. -/
def IsLeastCounterexample (m : ℕ) : Prop :=
  0 < m ∧ ¬ Collatz.ReachesOne m ∧ Collatz.VerifiedBelow m

/-- Every least Collatz counterexample is odd. -/
theorem leastCounterexample_odd {m : ℕ} (h : IsLeastCounterexample m) : m % 2 = 1 := by
  obtain ⟨hm0, hnot, hmin⟩ := h
  rcases Nat.mod_two_eq_zero_or_one m with hev | hodd
  · exfalso
    obtain ⟨k, hk⟩ := hmin (m / 2) (by omega) (by omega)
    exact hnot ⟨k + 1, by rw [Function.iterate_succ_apply, Collatz.T, if_pos hev, hk]⟩
  · exact hodd

/-- Every least Collatz counterexample satisfies `16384 ≤ m`. -/
theorem leastCounterexample_ge_16384 {m : ℕ} (h : IsLeastCounterexample m) : 16384 ≤ m := by
  obtain ⟨hm0, hnot, _⟩ := h
  by_contra hlt
  exact hnot (verifiedBelow_16384 m hm0 (by omega))

/-- Along the Syracuse orbit of a least Collatz counterexample `m`, no iterate `r m j` reaches `1`. -/
theorem leastCounterexample_r_not_reachesOne {m : ℕ} (h : IsLeastCounterexample m) (j : ℕ) :
    ¬ Collatz.ReachesOne (r m j) := by
  have hm_odd := leastCounterexample_odd h
  rw [← iterate_T₁_evenSum hm_odd j]
  obtain ⟨t, _, ht⟩ := exists_iterate_T_eq_iterate_T₁ (evenSum m j) m
  rintro ⟨k, hk⟩
  exact h.2.1 ⟨k + t, by rw [Function.iterate_add_apply, ht, hk]⟩

/-- Along the Syracuse orbit of a least Collatz counterexample `m`, `m ≤ r m j` for all `j : ℕ`. -/
theorem leastCounterexample_le_r {m : ℕ} (h : IsLeastCounterexample m) (j : ℕ) :
    m ≤ r m j := by
  have hr_pos := r_pos (leastCounterexample_odd h) j
  have hr_not := leastCounterexample_r_not_reachesOne h j
  by_contra hlt
  exact hr_not (h.2.2 (r m j) hr_pos (by omega))

/-- Along the Syracuse orbit of a least Collatz counterexample `m`, `16384 ≤ r m j` for all `j : ℕ`. -/
theorem leastCounterexample_16384_le_r {m : ℕ} (h : IsLeastCounterexample m) (j : ℕ) :
    16384 ≤ r m j :=
  le_trans (leastCounterexample_ge_16384 h) (leastCounterexample_le_r h j)

/-- Exact product bound `16384 ^ N * 2 ^ evenSum m N ≤ 49153 ^ N` at any least Collatz counterexample. -/
theorem pow_16384_mul_two_pow_evenSum_le {m : ℕ} (h : IsLeastCounterexample m) (N : ℕ) :
    16384 ^ N * 2 ^ evenSum m N ≤ 49153 ^ N := by
  have hprod : ∀ k : ℕ, 16384 ^ k * 2 ^ evenSum m k * r m k ≤ 49153 ^ k * m := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h16384 : 16384 ≤ r m k := leastCounterexample_16384_le_r h k
      have hstep : 16384 * (2 ^ q m (k + 1) * r m (k + 1)) ≤ 49153 * r m k := by
        rw [two_pow_q_succ_mul_r_succ]
        omega
      calc 16384 ^ (k + 1) * 2 ^ evenSum m (k + 1) * r m (k + 1)
          = (16384 ^ k * 2 ^ evenSum m k) * (16384 * (2 ^ q m (k + 1) * r m (k + 1))) := by
              rw [evenSum_succ, pow_succ, Nat.pow_add 2]; ring
        _ ≤ (16384 ^ k * 2 ^ evenSum m k) * (49153 * r m k) :=
              Nat.mul_le_mul_left _ hstep
        _ = 49153 * (16384 ^ k * 2 ^ evenSum m k * r m k) := by ring
        _ ≤ 49153 * (49153 ^ k * m) := Nat.mul_le_mul_left 49153 ih
        _ = 49153 ^ (k + 1) * m := by rw [pow_succ]; ring
  have hm_le : m ≤ r m N := leastCounterexample_le_r h N
  have hr_pos : 0 < r m N := r_pos (leastCounterexample_odd h) N
  have hle : (16384 ^ N * 2 ^ evenSum m N) * r m N ≤ 49153 ^ N * r m N :=
    le_trans (hprod N) (Nat.mul_le_mul_left _ hm_le)
  exact Nat.le_of_mul_le_mul_right hle hr_pos

/-- Exact integer inequality `(49153 / 16384) ^ 200 < 2 ^ 317` certified in the Lean kernel. -/
theorem pow_49153_200_lt : 49153 ^ 200 < 2 ^ 317 * 16384 ^ 200 := by decide +kernel

/-- **Unconditional Least-Counterexample Valuation Excess Ceiling (`200 * (E - N) < 117 * N`).**
Holds for every least Collatz counterexample `m` and **every** `N > 0` (no `200 ∣ N` assumption needed!). -/
theorem leastCounterexample_evenExcess_lt {m N : ℕ} (h : IsLeastCounterexample m) (hN : 0 < N) :
    200 * (evenSum m N - N) < 117 * N := by
  have hbase := pow_16384_mul_two_pow_evenSum_le h N
  have hpow200 : (16384 ^ N * 2 ^ evenSum m N) ^ 200 ≤ (49153 ^ N) ^ 200 :=
    Nat.pow_le_pow_left hbase 200
  have hltN : (49153 ^ 200) ^ N < (2 ^ 317 * 16384 ^ 200) ^ N :=
    Nat.pow_lt_pow_left pow_49153_200_lt (by omega : N ≠ 0)
  have hlhs : (16384 ^ N * 2 ^ evenSum m N) ^ 200 =
      2 ^ (200 * evenSum m N) * 16384 ^ (200 * N) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
    ring
  have hmid : (49153 ^ N) ^ 200 = (49153 ^ 200) ^ N := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hrhs : (2 ^ 317 * 16384 ^ 200) ^ N =
      2 ^ (317 * N) * 16384 ^ (200 * N) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
  rw [hlhs, hmid] at hpow200
  rw [hrhs] at hltN
  have hcomb : 2 ^ (200 * evenSum m N) * 16384 ^ (200 * N) <
      2 ^ (317 * N) * 16384 ^ (200 * N) := lt_of_le_of_lt hpow200 hltN
  have hpow2 : 2 ^ (200 * evenSum m N) < 2 ^ (317 * N) :=
    lt_of_mul_lt_mul_right hcomb (Nat.zero_le _)
  have hexp : 200 * evenSum m N < 317 * N :=
    (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow2
  have hNle : N ≤ evenSum m N := N_le_evenSum (leastCounterexample_odd h) N
  omega

/-- Immediate `+ 200` corollary form mentioned in the specification. -/
theorem leastCounterexample_evenExcess_lt_add_200 {m N : ℕ} (h : IsLeastCounterexample m) (hN : 0 < N) :
    200 * (evenSum m N - N) < 117 * N + 200 :=
  lt_trans (leastCounterexample_evenExcess_lt h hN) (by omega)

/-- **Unconditional `< 0.585 N` 4-Lag Ordered-Coverage Ceiling in `ℕ` (`#13159` & `W1735` §1).** -/
theorem leastCounterexample_fourLagCovered_lt_nat {m N : ℕ} (h : IsLeastCounterexample m) (hN : 0 < N) :
    200 * (fourLagCovered m N).card < 117 * N := by
  have hcov := card_fourLagCovered_le_evenExcess (leastCounterexample_odd h) N
  have hexc := leastCounterexample_evenExcess_lt h hN
  omega

/-- **Unconditional `< 0.585 N` 3-Lag Ordered-Coverage Ceiling in `ℕ` (`W1735` §1).** -/
theorem leastCounterexample_threeLagCovered_lt_nat {m N : ℕ} (h : IsLeastCounterexample m) (hN : 0 < N) :
    200 * (threeLagCovered m N).card < 117 * N :=
  lt_of_le_of_lt (Nat.mul_le_mul_left 200 (card_threeLagCovered_le_card_fourLagCovered m N))
    (leastCounterexample_fourLagCovered_lt_nat h hN)

/-- **Unconditional `< (585 / 1000) * N` 4-Lag Ordered-Coverage Ceiling in `ℚ` (`#13159` & `W1735` §1).** -/
theorem leastCounterexample_fourLagCovered_lt_585_rat {m N : ℕ}
    (h : IsLeastCounterexample m) (hN : 0 < N) :
    ((fourLagCovered m N).card : ℚ) < (585 / 1000 : ℚ) * (N : ℚ) := by
  have hnat := leastCounterexample_fourLagCovered_lt_nat h hN
  have hrat : (200 : ℚ) * ((fourLagCovered m N).card : ℚ) < (117 : ℚ) * (N : ℚ) := by
    exact_mod_cast hnat
  linarith

/-- **Unconditional `< (585 / 1000) * N` 3-Lag Ordered-Coverage Ceiling in `ℚ` (`W1735` §1).** -/
theorem leastCounterexample_threeLagCovered_lt_585_rat {m N : ℕ}
    (h : IsLeastCounterexample m) (hN : 0 < N) :
    ((threeLagCovered m N).card : ℚ) < (585 / 1000 : ℚ) * (N : ℚ) := by
  have hnat := leastCounterexample_threeLagCovered_lt_nat h hN
  have hrat : (200 : ℚ) * ((threeLagCovered m N).card : ℚ) < (117 : ℚ) * (N : ℚ) := by
    exact_mod_cast hnat
  linarith

/-!
====================================================================================================
## Section 4 — `W1735` §3 Policy Pressure, Linear-Recurrence `> N/5` & `> N/4` Thresholds,
##             and All Lag-1 / Lag-2 / Lag-3 (`#13161`) Witness Certificates
====================================================================================================
-/

/-- **In-Kernel Rational Certificates for `W1735` §3 `pressure()` (`decide +kernel`).** -/
theorem w1735_pressure_certificates :
    ((3 / 4 : ℚ) * (32768 / 49153 : ℚ) ^ 2 > (3333 / 10000 : ℚ)) ∧
    (let B : ℚ := 3333 / 10000
     let H0 : ℚ := 1315 / 1000
     let c : ℚ := 48 / 1000
     let lam : ℚ := 4 / 5
     let H : ℚ := B * (H0 + (15 / 16 : ℚ) * c / lam)
     (32 / 100 : ℚ) + (3 / 4 : ℚ) * c / lam < lam * H) ∧
    ((4 / 5 : ℚ) / (3333 / 10000 : ℚ) < (2401 / 1000 : ℚ)) ∧
    ((2401 / 1000 : ℚ) * (4 / 5 : ℚ) ^ 4 < 1) ∧
    ((32 / 100 : ℚ) < (731 / 1000 : ℚ) * (3333 / 10000 : ℚ) * (1315 / 1000 : ℚ)) ∧
    ((2401 / 1000 : ℚ) * (731 / 1000 : ℚ) ^ 3 < 1) := by
  decide +kernel

/-- **`W1735` §3 Linear Transfer Theorem (`> N / 5` Passing Positions under Budget `≤ 0.6`).**
Along any `N`-step ordered schedule (`N > 0`) satisfying `W1735` §3's weight inequalities with
non-descent `W N ≤ W 0` (e.g. `(r_N / m) ^ 2 = W 0 / W N ≥ 1` at a least failure) and `Z (N + 1) = 0`,
strictly more than `N / 5` positions pass (`N < 5 * s`). -/
theorem w1735_linear_transfer_gt_one_fifth {N : ℕ} (hN : 0 < N)
    (W M Z : ℕ → ℚ) (pass : ℕ → Bool)
    (hW_pos : ∀ i ≤ N, 0 < W i)
    (hZ_nonneg : ∀ i ≤ N + 1, 0 ≤ Z i)
    (hZN1 : Z (N + 1) = 0)
    (hM_bounds : ∀ i ∈ Finset.Icc 1 N,
      (3333 / 10000 : ℚ) * W (i - 1) < M i ∧ M i ≤ (4 / 5 : ℚ) * W i)
    (hZ_bound : ∀ i ∈ Finset.Icc 1 N,
      Z i ≤ (3 / 4 : ℚ) * W i - (15 / 16 : ℚ) * M i)
    (hnonpass : ∀ i ∈ Finset.Icc 1 N, pass i = false →
      (1315 / 1000 : ℚ) * M i ≤ (32 / 100 : ℚ) * W i + (48 / 1000 : ℚ) * Z (i + 1))
    (hno_descent : W N ≤ W 0) :
    N < 5 * ((Finset.Icc 1 N).filter (fun i => pass i = true)).card := by
  let B : ℚ := 3333 / 10000
  let H : ℚ := B * (1315 / 1000 + (15 / 16 : ℚ) * (48 / 1000) / (4 / 5))
  let F : ℕ → ℚ := fun i => H * W i + ((48 / 1000 : ℚ) / (4 / 5)) * Z (i + 1)
  have hH_pos : 0 < H := by norm_num [H, B]
  have hF_pos : ∀ i ≤ N, 0 < F i := by
    intro i hi
    have h1 := hW_pos i hi
    have h2 := hZ_nonneg (i + 1) (by omega)
    dsimp [F]
    nlinarith
  have hstep_all : ∀ i ∈ Finset.Icc 1 N, F (i - 1) < (2401 / 1000 : ℚ) * F i := by
    intro i hi
    obtain ⟨hM_lo, hM_hi⟩ := hM_bounds i hi
    have hZi := hZ_bound i hi
    have hWi : 0 < W i := hW_pos i (Finset.mem_Icc.mp hi).2
    have hZnext : 0 ≤ Z (i + 1) := hZ_nonneg (i + 1) (by have := (Finset.mem_Icc.mp hi).2; omega)
    have hsub : i - 1 + 1 = i := by have := (Finset.mem_Icc.mp hi).1; omega
    dsimp [F, H, B]
    rw [hsub]
    linarith
  have hstep_fail : ∀ i ∈ Finset.Icc 1 N, pass i = false → F (i - 1) < (4 / 5 : ℚ) * F i := by
    intro i hi hpf
    obtain ⟨hM_lo, _⟩ := hM_bounds i hi
    have hZi := hZ_bound i hi
    have hnp := hnonpass i hi hpf
    have hWi : 0 < W i := hW_pos i (Finset.mem_Icc.mp hi).2
    have hsub : i - 1 + 1 = i := by have := (Finset.mem_Icc.mp hi).1; omega
    dsimp [F, H, B]
    rw [hsub]
    linarith
  -- Inductively telescope `F 0` against `F k` across `1 ≤ k ≤ N`
  have htele : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      let sk := ((Finset.Icc 1 k).filter (fun i => pass i = true)).card
      F 0 < (4 / 5 : ℚ) ^ (k - sk) * (2401 / 1000 : ℚ) ^ sk * F k := by
    intro k hk1
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    clear hk1
    induction m with
    | zero =>
      intro hmN
      have h1mem : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hmN⟩
      dsimp only
      cases hp1 : pass 1
      · have hfilt0 : (Finset.Icc 1 1).filter (fun i => pass i = true) = ∅ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
          rintro ⟨⟨h1, h2⟩, hpass⟩
          have hi1 : i = 1 := by omega
          rw [hi1, hp1] at hpass
          contradiction
        rw [hfilt0, Finset.card_empty]
        simpa using hstep_fail 1 h1mem hp1
      · have hfilt1 : (Finset.Icc 1 1).filter (fun i => pass i = true) = {1} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
          constructor
          · intro h; omega
          · rintro rfl; exact ⟨⟨le_rfl, le_rfl⟩, hp1⟩
        rw [hfilt1, Finset.card_singleton]
        simpa using hstep_all 1 h1mem
    | succ m ih =>
      intro hmN
      have hprev := ih (by omega)
      let sm := ((Finset.Icc 1 (m + 1)).filter (fun i => pass i = true)).card
      change F 0 < (4 / 5 : ℚ) ^ (m + 1 - sm) * (2401 / 1000 : ℚ) ^ sm * F (m + 1) at hprev
      have hsm_le : sm ≤ m + 1 := le_trans (Finset.card_filter_le _ _) (by simp)
      have hmem2 : m + 2 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hmN⟩
      have hIcc_ins : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hmult_pos : 0 < (4 / 5 : ℚ) ^ (m + 1 - sm) * (2401 / 1000 : ℚ) ^ sm := by positivity
      cases hp2 : pass (m + 2)
      · have hcard_eq : ((Finset.Icc 1 (m + 2)).filter (fun i => pass i = true)).card = sm := by
          rw [hIcc_ins, Finset.filter_insert, if_neg (by simp [hp2])]
        have hst := hstep_fail (m + 2) hmem2 hp2
        have hsub_eq : m + 2 - sm = (m + 1 - sm) + 1 := by omega
        simp only [hcard_eq]
        calc F 0 < (4 / 5 : ℚ) ^ (m + 1 - sm) * (2401 / 1000 : ℚ) ^ sm * F (m + 1) := hprev
          _ < (4 / 5 : ℚ) ^ (m + 1 - sm) * (2401 / 1000 : ℚ) ^ sm * ((4 / 5 : ℚ) * F (m + 2)) :=
              mul_lt_mul_of_pos_left (by simpa using hst) hmult_pos
          _ = (4 / 5 : ℚ) ^ (m + 2 - sm) * (2401 / 1000 : ℚ) ^ sm * F (m + 2) := by
              rw [hsub_eq, pow_succ]; ring
      · have hcard_eq : ((Finset.Icc 1 (m + 2)).filter (fun i => pass i = true)).card = sm + 1 := by
          rw [hIcc_ins, Finset.filter_insert, if_pos hp2,
            Finset.card_insert_of_notMem (by simp)]
        have hst := hstep_all (m + 2) hmem2
        have hsub_eq : m + 2 - (sm + 1) = m + 1 - sm := by omega
        simp only [hcard_eq]
        calc F 0 < (4 / 5 : ℚ) ^ (m + 1 - sm) * (2401 / 1000 : ℚ) ^ sm * F (m + 1) := hprev
          _ < (4 / 5 : ℚ) ^ (m + 1 - sm) * (2401 / 1000 : ℚ) ^ sm * ((2401 / 1000 : ℚ) * F (m + 2)) :=
              mul_lt_mul_of_pos_left (by simpa using hst) hmult_pos
          _ = (4 / 5 : ℚ) ^ (m + 2 - (sm + 1)) * (2401 / 1000 : ℚ) ^ (sm + 1) * F (m + 2) := by
              rw [hsub_eq, pow_succ]; ring
  let s := ((Finset.Icc 1 N).filter (fun i => pass i = true)).card
  have hFN : F 0 < (4 / 5 : ℚ) ^ (N - s) * (2401 / 1000 : ℚ) ^ s * F N := htele N hN le_rfl
  by_contra hle5
  have h5s : 5 * s ≤ N := by omega
  have hpow_le : (4 / 5 : ℚ) ^ (N - s) ≤ (4 / 5 : ℚ) ^ (4 * s) := by
    have hge : 4 * s ≤ N - s := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
    rw [hd, pow_add]
    have hd1 : (4 / 5 : ℚ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hp0 : 0 ≤ (4 / 5 : ℚ) ^ (4 * s) := by positivity
    nlinarith
  have hprod_le1 : (4 / 5 : ℚ) ^ (N - s) * (2401 / 1000 : ℚ) ^ s ≤ 1 := by
    calc (4 / 5 : ℚ) ^ (N - s) * (2401 / 1000 : ℚ) ^ s
        ≤ (4 / 5 : ℚ) ^ (4 * s) * (2401 / 1000 : ℚ) ^ s :=
          mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = ((2401 / 1000 : ℚ) * (4 / 5 : ℚ) ^ 4) ^ s := by
          rw [mul_pow, ← pow_mul, mul_comm]
      _ ≤ 1 := pow_le_one₀ (by norm_num) (le_of_lt w1735_pressure_certificates.2.2.2.1)
  have hFN_pos : 0 < F N := hF_pos N le_rfl
  have hF0_lt_FN : F 0 < F N :=
    lt_of_lt_of_le hFN (by simpa using mul_le_mul_of_nonneg_right hprod_le1 (le_of_lt hFN_pos))
  have hF0_ge : H * W 0 ≤ F 0 := by
    dsimp [F]
    have := hZ_nonneg 1 (by omega)
    linarith
  have hFN_eq : F N = H * W N := by
    dsimp [F]; rw [hZN1]; ring
  rw [hFN_eq] at hF0_lt_FN
  have hW_lt : H * W 0 < H * W N := lt_of_le_of_lt hF0_ge hF0_lt_FN
  nlinarith

/-- **`W1735` §3 Zero-Budget Linear Transfer Theorem (`> N / 4` Passing Positions when `c = 0`).** -/
theorem w1735_linear_transfer_zero_budget_gt_one_fourth {N : ℕ} (hN : 0 < N)
    (W M : ℕ → ℚ) (pass : ℕ → Bool)
    (hW_pos : ∀ i ≤ N, 0 < W i)
    (hM_bounds : ∀ i ∈ Finset.Icc 1 N,
      (3333 / 10000 : ℚ) * W (i - 1) < M i ∧ M i ≤ (4 / 5 : ℚ) * W i)
    (hnonpass : ∀ i ∈ Finset.Icc 1 N, pass i = false →
      (1315 / 1000 : ℚ) * M i ≤ (32 / 100 : ℚ) * W i)
    (hno_descent : W N ≤ W 0) :
    N < 4 * ((Finset.Icc 1 N).filter (fun i => pass i = true)).card := by
  have hstep_all : ∀ i ∈ Finset.Icc 1 N, W (i - 1) < (2401 / 1000 : ℚ) * W i := by
    intro i hi
    obtain ⟨hM_lo, hM_hi⟩ := hM_bounds i hi
    have hWi : 0 < W i := hW_pos i (Finset.mem_Icc.mp hi).2
    linarith
  have hstep_fail : ∀ i ∈ Finset.Icc 1 N, pass i = false → W (i - 1) < (731 / 1000 : ℚ) * W i := by
    intro i hi hpf
    obtain ⟨hM_lo, _⟩ := hM_bounds i hi
    have hnp := hnonpass i hi hpf
    have hWi : 0 < W i := hW_pos i (Finset.mem_Icc.mp hi).2
    linarith
  have htele : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      let sk := ((Finset.Icc 1 k).filter (fun i => pass i = true)).card
      W 0 < (731 / 1000 : ℚ) ^ (k - sk) * (2401 / 1000 : ℚ) ^ sk * W k := by
    intro k hk1
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    clear hk1
    induction m with
    | zero =>
      intro hmN
      have h1mem : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hmN⟩
      dsimp only
      cases hp1 : pass 1
      · have hfilt0 : (Finset.Icc 1 1).filter (fun i => pass i = true) = ∅ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
          rintro ⟨⟨h1, h2⟩, hpass⟩
          have hi1 : i = 1 := by omega
          rw [hi1, hp1] at hpass
          contradiction
        rw [hfilt0, Finset.card_empty]
        simpa using hstep_fail 1 h1mem hp1
      · have hfilt1 : (Finset.Icc 1 1).filter (fun i => pass i = true) = {1} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
          constructor
          · intro h; omega
          · rintro rfl; exact ⟨⟨le_rfl, le_rfl⟩, hp1⟩
        rw [hfilt1, Finset.card_singleton]
        simpa using hstep_all 1 h1mem
    | succ m ih =>
      intro hmN
      have hprev := ih (by omega)
      let sm := ((Finset.Icc 1 (m + 1)).filter (fun i => pass i = true)).card
      change W 0 < (731 / 1000 : ℚ) ^ (m + 1 - sm) * (2401 / 1000 : ℚ) ^ sm * W (m + 1) at hprev
      have hsm_le : sm ≤ m + 1 := le_trans (Finset.card_filter_le _ _) (by simp)
      have hmem2 : m + 2 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hmN⟩
      have hIcc_ins : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hmult_pos : 0 < (731 / 1000 : ℚ) ^ (m + 1 - sm) * (2401 / 1000 : ℚ) ^ sm := by positivity
      cases hp2 : pass (m + 2)
      · have hcard_eq : ((Finset.Icc 1 (m + 2)).filter (fun i => pass i = true)).card = sm := by
          rw [hIcc_ins, Finset.filter_insert, if_neg (by simp [hp2])]
        have hst := hstep_fail (m + 2) hmem2 hp2
        have hsub_eq : m + 2 - sm = (m + 1 - sm) + 1 := by omega
        simp only [hcard_eq]
        calc W 0 < (731 / 1000 : ℚ) ^ (m + 1 - sm) * (2401 / 1000 : ℚ) ^ sm * W (m + 1) := hprev
          _ < (731 / 1000 : ℚ) ^ (m + 1 - sm) * (2401 / 1000 : ℚ) ^ sm * ((731 / 1000 : ℚ) * W (m + 2)) :=
              mul_lt_mul_of_pos_left (by simpa using hst) hmult_pos
          _ = (731 / 1000 : ℚ) ^ (m + 2 - sm) * (2401 / 1000 : ℚ) ^ sm * W (m + 2) := by
              rw [hsub_eq, pow_succ]; ring
      · have hcard_eq : ((Finset.Icc 1 (m + 2)).filter (fun i => pass i = true)).card = sm + 1 := by
          rw [hIcc_ins, Finset.filter_insert, if_pos hp2,
            Finset.card_insert_of_notMem (by simp)]
        have hst := hstep_all (m + 2) hmem2
        have hsub_eq : m + 2 - (sm + 1) = m + 1 - sm := by omega
        simp only [hcard_eq]
        calc W 0 < (731 / 1000 : ℚ) ^ (m + 1 - sm) * (2401 / 1000 : ℚ) ^ sm * W (m + 1) := hprev
          _ < (731 / 1000 : ℚ) ^ (m + 1 - sm) * (2401 / 1000 : ℚ) ^ sm * ((2401 / 1000 : ℚ) * W (m + 2)) :=
              mul_lt_mul_of_pos_left (by simpa using hst) hmult_pos
          _ = (731 / 1000 : ℚ) ^ (m + 2 - (sm + 1)) * (2401 / 1000 : ℚ) ^ (sm + 1) * W (m + 2) := by
              rw [hsub_eq, pow_succ]; ring
  let s := ((Finset.Icc 1 N).filter (fun i => pass i = true)).card
  have hWN : W 0 < (731 / 1000 : ℚ) ^ (N - s) * (2401 / 1000 : ℚ) ^ s * W N := htele N hN le_rfl
  by_contra hle4
  have h4s : 4 * s ≤ N := by omega
  have hpow_le : (731 / 1000 : ℚ) ^ (N - s) ≤ (731 / 1000 : ℚ) ^ (3 * s) := by
    have hge : 3 * s ≤ N - s := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
    rw [hd, pow_add]
    have hd1 : (731 / 1000 : ℚ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hp0 : 0 ≤ (731 / 1000 : ℚ) ^ (3 * s) := by positivity
    nlinarith
  have hprod_le1 : (731 / 1000 : ℚ) ^ (N - s) * (2401 / 1000 : ℚ) ^ s ≤ 1 := by
    calc (731 / 1000 : ℚ) ^ (N - s) * (2401 / 1000 : ℚ) ^ s
        ≤ (731 / 1000 : ℚ) ^ (3 * s) * (2401 / 1000 : ℚ) ^ s :=
          mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = ((2401 / 1000 : ℚ) * (731 / 1000 : ℚ) ^ 3) ^ s := by
          rw [mul_pow, ← pow_mul, mul_comm]
      _ ≤ 1 := pow_le_one₀ (by norm_num) (le_of_lt w1735_pressure_certificates.2.2.2.2.2)
  have hWN_pos : 0 < W N := hW_pos N le_rfl
  have hW0_lt_WN : W 0 < W N :=
    lt_of_lt_of_le hWN (by simpa using mul_le_mul_of_nonneg_right hprod_le1 (le_of_lt hWN_pos))
  linarith

/-! ### Exact Syracuse Predecessor Witnesses & `#13161` Lag-3 Residual Certificates -/

private lemma syracuse_step_of_eq {u w q₀ : ℕ} (hw : w % 2 = 1) (heq : 3 * u + 1 = 2 ^ q₀ * w) :
    padicValNat 2 (3 * u + 1) = q₀ ∧ Collatz.syracuse u = w := by
  have hpad : padicValNat 2 (3 * u + 1) = q₀ := by
    rw [heq, padicValNat_base_pow_mul (by norm_num) (by omega),
      padicValNat_eq_zero_of_not_dvd (by omega), zero_add]
  refine ⟨hpad, ?_⟩
  unfold Collatz.syracuse
  rw [hpad, heq, Nat.mul_div_cancel_left w (by positivity : 0 < 2 ^ q₀)]

/-- **Lag-1 Witness (`W1735` §§4–5, `z % 9 = 4`)**: `v = (4z - 1) / 3` is an odd middle (`v % 3 = 2`)
reaching `z` in `1` Syracuse step with valuation `[2]`. -/
theorem lag1_predecessor_of_mod9_eq_4 {z : ℕ} (hz_odd : z % 2 = 1) (hz9 : z % 9 = 4) :
    let v := (4 * z - 1) / 3
    v % 2 = 1 ∧ v % 3 = 2 ∧ q v 1 = 2 ∧ r v 1 = z := by
  intro v
  have hv_eq : 3 * v + 1 = 2 ^ 2 * z := by dsimp [v]; omega
  obtain ⟨hq1, hs1⟩ := syracuse_step_of_eq hz_odd hv_eq
  exact ⟨by dsimp [v]; omega, by dsimp [v]; omega, hq1, hs1⟩

/-- **Lag-2 Witness (`W1735` §5, `z % 27 = 13` and `z % 27 = 10`)**: produces odd middles `v % 3 = 2`
reaching `z` in `2` Syracuse steps via valuation words `[1, 2]` and `[2, 2]`. -/
theorem lag2_predecessors_of_mod27 {z : ℕ} (hz_odd : z % 2 = 1) :
    (z % 27 = 13 →
      let v := (8 * z - 5) / 9
      v % 2 = 1 ∧ v % 3 = 2 ∧ q v 1 = 1 ∧ q v 2 = 2 ∧ r v 2 = z) ∧
    (z % 27 = 10 →
      let v := (16 * z - 7) / 9
      v % 2 = 1 ∧ v % 3 = 2 ∧ q v 1 = 2 ∧ q v 2 = 2 ∧ r v 2 = z) := by
  constructor
  · intro hz27 v
    let u := (4 * z - 1) / 3
    have hu_odd : u % 2 = 1 := by dsimp [u]; omega
    have hv_eq : 3 * v + 1 = 2 ^ 1 * u := by dsimp [v, u]; omega
    have hu_eq : 3 * u + 1 = 2 ^ 2 * z := by dsimp [u]; omega
    obtain ⟨hq1, hs1⟩ := syracuse_step_of_eq hu_odd hv_eq
    obtain ⟨hq2, hs2⟩ := syracuse_step_of_eq hz_odd hu_eq
    have hr1 : r v 1 = u := hs1
    have hq2' : q v 2 = 2 := by rw [show (2 : ℕ) = 1 + 1 from rfl, q_succ, hr1, hq2]
    have hr2' : r v 2 = z := by rw [show (2 : ℕ) = 1 + 1 from rfl, r_succ, hr1, hs2]
    exact ⟨by dsimp [v]; omega, by dsimp [v]; omega, hq1, hq2', hr2'⟩
  · intro hz27 v
    let u := (4 * z - 1) / 3
    have hu_odd : u % 2 = 1 := by dsimp [u]; omega
    have hv_eq : 3 * v + 1 = 2 ^ 2 * u := by dsimp [v, u]; omega
    have hu_eq : 3 * u + 1 = 2 ^ 2 * z := by dsimp [u]; omega
    obtain ⟨hq1, hs1⟩ := syracuse_step_of_eq hu_odd hv_eq
    obtain ⟨hq2, hs2⟩ := syracuse_step_of_eq hz_odd hu_eq
    have hr1 : r v 1 = u := hs1
    have hq2' : q v 2 = 2 := by rw [show (2 : ℕ) = 1 + 1 from rfl, q_succ, hr1, hq2]
    have hr2' : r v 2 = z := by rw [show (2 : ℕ) = 1 + 1 from rfl, r_succ, hr1, hs2]
    exact ⟨by dsimp [v]; omega, by dsimp [v]; omega, hq1, hq2', hr2'⟩

/-- **Lag-3 Base Witnesses (`#13159` & `#13161`, `z % 81 ∈ {40, 10, 76, 28}`)**: produces odd middles
`v % 3 = 2` reaching `z` in `3` Syracuse steps via `[1, 1, 2]`, `[1, 2, 2]`, `[2, 1, 2]`, and `[2, 2, 2]`. -/
theorem lag3_base_predecessors_of_mod81 {z : ℕ} (hz_odd : z % 2 = 1) :
    (z % 81 = 40 → let v := (16 * z - 19) / 27; v % 2 = 1 ∧ v % 3 = 2 ∧ r v 3 = z) ∧
    (z % 81 = 10 → let v := (32 * z - 23) / 27; v % 2 = 1 ∧ v % 3 = 2 ∧ r v 3 = z) ∧
    (z % 81 = 76 → let v := (32 * z - 29) / 27; v % 2 = 1 ∧ v % 3 = 2 ∧ r v 3 = z) ∧
    (z % 81 = 28 → let v := (64 * z - 37) / 27; v % 2 = 1 ∧ v % 3 = 2 ∧ r v 3 = z) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hz81 v
    let m := z / 162
    have hz_eq : z = 162 * m + 121 := by dsimp [m]; omega
    have hv_eq : v = 96 * m + 71 := by dsimp [v]; rw [hz_eq]; omega
    let u₁ := 144 * m + 107
    let u₂ := 216 * m + 161
    have hu1_odd : u₁ % 2 = 1 := by dsimp [u₁]; omega
    have hu2_odd : u₂ % 2 = 1 := by dsimp [u₂]; omega
    obtain ⟨_, hs1⟩ := syracuse_step_of_eq (u := v) (q₀ := 1) hu1_odd
      (by rw [hv_eq]; dsimp [u₁]; omega)
    obtain ⟨_, hs2⟩ := syracuse_step_of_eq (u := u₁) (q₀ := 1) hu2_odd
      (by dsimp [u₁, u₂]; omega)
    obtain ⟨_, hs3⟩ := syracuse_step_of_eq (u := u₂) (q₀ := 2) hz_odd
      (by rw [hz_eq]; dsimp [u₂]; omega)
    have hr3 : r v 3 = z := by
      change Collatz.syracuse (Collatz.syracuse (Collatz.syracuse v)) = z
      rw [hs1, hs2, hs3]
    exact ⟨by rw [hv_eq]; omega, by rw [hv_eq]; omega, hr3⟩
  · intro hz81 v
    let m := z / 162
    have hz_eq : z = 162 * m + 91 := by dsimp [m]; omega
    have hv_eq : v = 192 * m + 107 := by dsimp [v]; rw [hz_eq]; omega
    let u₁ := 288 * m + 161
    let u₂ := 216 * m + 121
    have hu1_odd : u₁ % 2 = 1 := by dsimp [u₁]; omega
    have hu2_odd : u₂ % 2 = 1 := by dsimp [u₂]; omega
    obtain ⟨_, hs1⟩ := syracuse_step_of_eq (u := v) (q₀ := 1) hu1_odd
      (by rw [hv_eq]; dsimp [u₁]; omega)
    obtain ⟨_, hs2⟩ := syracuse_step_of_eq (u := u₁) (q₀ := 2) hu2_odd
      (by dsimp [u₁, u₂]; omega)
    obtain ⟨_, hs3⟩ := syracuse_step_of_eq (u := u₂) (q₀ := 2) hz_odd
      (by rw [hz_eq]; dsimp [u₂]; omega)
    have hr3 : r v 3 = z := by
      change Collatz.syracuse (Collatz.syracuse (Collatz.syracuse v)) = z
      rw [hs1, hs2, hs3]
    exact ⟨by rw [hv_eq]; omega, by rw [hv_eq]; omega, hr3⟩
  · intro hz81 v
    let m := z / 162
    have hz_eq : z = 162 * m + 157 := by dsimp [m]; omega
    have hv_eq : v = 192 * m + 185 := by dsimp [v]; rw [hz_eq]; omega
    let u₁ := 144 * m + 139
    let u₂ := 216 * m + 209
    have hu1_odd : u₁ % 2 = 1 := by dsimp [u₁]; omega
    have hu2_odd : u₂ % 2 = 1 := by dsimp [u₂]; omega
    obtain ⟨_, hs1⟩ := syracuse_step_of_eq (u := v) (q₀ := 2) hu1_odd
      (by rw [hv_eq]; dsimp [u₁]; omega)
    obtain ⟨_, hs2⟩ := syracuse_step_of_eq (u := u₁) (q₀ := 1) hu2_odd
      (by dsimp [u₁, u₂]; omega)
    obtain ⟨_, hs3⟩ := syracuse_step_of_eq (u := u₂) (q₀ := 2) hz_odd
      (by rw [hz_eq]; dsimp [u₂]; omega)
    have hr3 : r v 3 = z := by
      change Collatz.syracuse (Collatz.syracuse (Collatz.syracuse v)) = z
      rw [hs1, hs2, hs3]
    exact ⟨by rw [hv_eq]; omega, by rw [hv_eq]; omega, hr3⟩
  · intro hz81 v
    let m := z / 162
    have hz_eq : z = 162 * m + 109 := by dsimp [m]; omega
    have hv_eq : v = 384 * m + 257 := by dsimp [v]; rw [hz_eq]; omega
    let u₁ := 288 * m + 193
    let u₂ := 216 * m + 145
    have hu1_odd : u₁ % 2 = 1 := by dsimp [u₁]; omega
    have hu2_odd : u₂ % 2 = 1 := by dsimp [u₂]; omega
    obtain ⟨_, hs1⟩ := syracuse_step_of_eq (u := v) (q₀ := 2) hu1_odd
      (by rw [hv_eq]; dsimp [u₁]; omega)
    obtain ⟨_, hs2⟩ := syracuse_step_of_eq (u := u₁) (q₀ := 2) hu2_odd
      (by dsimp [u₁, u₂]; omega)
    obtain ⟨_, hs3⟩ := syracuse_step_of_eq (u := u₂) (q₀ := 2) hz_odd
      (by rw [hz_eq]; dsimp [u₂]; omega)
    have hr3 : r v 3 = z := by
      change Collatz.syracuse (Collatz.syracuse (Collatz.syracuse v)) = z
      rw [hs1, hs2, hs3]
    exact ⟨by rw [hv_eq]; omega, by rw [hv_eq]; omega, hr3⟩

/-- **Lag-3 `Tz`-Witnesses (`#13161`, `1 ≤ h₃` so `z % 4 = 3`, `z % 81 ∈ {30, 25}`)**: produces odd
middles `v ≥ 107` (`v % 3 = 2`) reaching `Tz = (3z + 1) / 2` in `4` Syracuse steps via `[1, 1, 2, 3]`
and `[1, 2, 1, 3]`. -/
theorem lag3_Tz_predecessors_of_mod81 {z : ℕ} (hz4 : z % 4 = 3) :
    let tz := (3 * z + 1) / 2
    (z % 81 = 30 → let v := (128 * tz - 73) / 81; 107 ≤ v ∧ v % 2 = 1 ∧ v % 3 = 2 ∧ r v 4 = tz) ∧
    (z % 81 = 25 → let v := (128 * tz - 85) / 81; 107 ≤ v ∧ v % 2 = 1 ∧ v % 3 = 2 ∧ r v 4 = tz) := by
  intro tz
  have htz_odd : tz % 2 = 1 := by dsimp [tz]; omega
  constructor
  · intro hz81 v
    let m := z / 324
    have hz_eq : z = 324 * m + 111 := by dsimp [m]; omega
    have htz_eq : tz = 486 * m + 167 := by dsimp [tz]; rw [hz_eq]; omega
    have hv_eq : v = 768 * m + 263 := by dsimp [v]; rw [htz_eq]; omega
    let u₁ := 1152 * m + 395
    let u₂ := 1728 * m + 593
    let u₃ := 1296 * m + 445
    have hu1_odd : u₁ % 2 = 1 := by dsimp [u₁]; omega
    have hu2_odd : u₂ % 2 = 1 := by dsimp [u₂]; omega
    have hu3_odd : u₃ % 2 = 1 := by dsimp [u₃]; omega
    obtain ⟨_, hs1⟩ := syracuse_step_of_eq (u := v) (q₀ := 1) hu1_odd
      (by rw [hv_eq]; dsimp [u₁]; omega)
    obtain ⟨_, hs2⟩ := syracuse_step_of_eq (u := u₁) (q₀ := 1) hu2_odd
      (by dsimp [u₁, u₂]; omega)
    obtain ⟨_, hs3⟩ := syracuse_step_of_eq (u := u₂) (q₀ := 2) hu3_odd
      (by dsimp [u₂, u₃]; omega)
    obtain ⟨_, hs4⟩ := syracuse_step_of_eq (u := u₃) (q₀ := 3) htz_odd
      (by rw [htz_eq]; dsimp [u₃]; omega)
    have hr4 : r v 4 = tz := by
      change Collatz.syracuse (Collatz.syracuse (Collatz.syracuse (Collatz.syracuse v))) = tz
      rw [hs1, hs2, hs3, hs4]
    exact ⟨by rw [hv_eq]; omega, by rw [hv_eq]; omega, by rw [hv_eq]; omega, hr4⟩
  · intro hz81 v
    let m := z / 324
    have hz_eq : z = 324 * m + 187 := by dsimp [m]; omega
    have htz_eq : tz = 486 * m + 281 := by dsimp [tz]; rw [hz_eq]; omega
    have hv_eq : v = 768 * m + 443 := by dsimp [v]; rw [htz_eq]; omega
    let u₁ := 1152 * m + 665
    let u₂ := 864 * m + 499
    let u₃ := 1296 * m + 749
    have hu1_odd : u₁ % 2 = 1 := by dsimp [u₁]; omega
    have hu2_odd : u₂ % 2 = 1 := by dsimp [u₂]; omega
    have hu3_odd : u₃ % 2 = 1 := by dsimp [u₃]; omega
    obtain ⟨_, hs1⟩ := syracuse_step_of_eq (u := v) (q₀ := 1) hu1_odd
      (by rw [hv_eq]; dsimp [u₁]; omega)
    obtain ⟨_, hs2⟩ := syracuse_step_of_eq (u := u₁) (q₀ := 2) hu2_odd
      (by dsimp [u₁, u₂]; omega)
    obtain ⟨_, hs3⟩ := syracuse_step_of_eq (u := u₂) (q₀ := 1) hu3_odd
      (by dsimp [u₂, u₃]; omega)
    obtain ⟨_, hs4⟩ := syracuse_step_of_eq (u := u₃) (q₀ := 3) htz_odd
      (by rw [htz_eq]; dsimp [u₃]; omega)
    have hr4 : r v 4 = tz := by
      change Collatz.syracuse (Collatz.syracuse (Collatz.syracuse (Collatz.syracuse v))) = tz
      rw [hs1, hs2, hs3, hs4]
    exact ⟨by rw [hv_eq]; omega, by rw [hv_eq]; omega, by rw [hv_eq]; omega, hr4⟩

/-! ### In-Kernel Residual & Asymptotic Ratio Certificates for `#13161`'s Five Lag-3 Witnesses -/

private def reachesMInEvens (m x e f : ℕ) : ℕ → Bool
  | 0 => decide (x = m ∧ e = f)
  | fuel + 1 =>
      if x > m && e ≤ f then
        if x % 2 == 0 then
          reachesMInEvens m (x / 2) (e + 1) f fuel
        else
          reachesMInEvens m ((3 * x - m) / 2) e f fuel
      else
        decide (x = m ∧ e = f)

private def collectRowBs (m cap b : ℕ) (f : ℕ) : ℕ → List ℕ
  | 0 => []
  | steps + 1 =>
      if b ≤ cap then
        let rest := collectRowBs m cap (b + m) f steps
        if reachesMInEvens m b 0 f 60 then b :: rest else rest
      else
        []

/-- Fast congruence-stepped residual list `row_bs(m, L, f)` from `W1735` §4 & `#13161`. -/
def rowBs (m L f : ℕ) : List ℕ :=
  let rem := (L <<< f) % m
  let startB := if rem == 0 then m else m + rem
  collectRowBs m (m <<< f) startB f ((1 <<< f) + 1)

private def sumWeightedCounts (m L : ℕ) : ℕ → ℚ
  | 0 => 0
  | f + 1 =>
      ((rowBs m L f).length : ℚ) / ((4 : ℚ) ^ f) + sumWeightedCounts m L f

/-- Check one `#13161` lag-3 witness `(z81, e_exp, b_exp)` at both `s = 3` (`m = 27`) and `s = 2` (`m = 9`). -/
def checkLag3Witness (z81 eExp bExp : ℕ) : Bool :=
  let L3 := 8 * (z81 + 1)
  let L2 := 4 * (z81 + 1)
  let zeroBefore := (List.range eExp).all (fun f => (rowBs 27 L3 f).isEmpty)
  let singletonAtE := decide (rowBs 27 L3 eExp = [bExp])
  let b3 : ℚ := ((2048 / 2047 : ℚ) ^ 2) * ((4 : ℚ) ^ eExp) *
    ((1 / 512 : ℚ) + sumWeightedCounts 27 L3 10)
  let b2 : ℚ := (4 / 9 : ℚ) * ((2048 / 2047 : ℚ) ^ 2) * ((4 : ℚ) ^ eExp) *
    ((1 / 512 : ℚ) + sumWeightedCounts 9 L2 10)
  zeroBefore && singletonAtE && decide (b3 < (2051 / 1000 : ℚ) ∧ b2 < (3285 / 1000 : ℚ))

/-- **In-Kernel Residual & Pass-Threshold Certificate for All Five `#13161` Lag-3 Witnesses (`decide +kernel`).**
Certifies `122` (`z ≡ 10`, `e = 2, b = 55`), `212` (`z ≡ 76`, `e = 2, b = 61`),
`222` (`z ≡ 28`, `e = 3, b = 101`), `1123` (`z ≡ 30`, `e = 3, b = 67`), and
`1213` (`z ≡ 25`, `e = 3, b = 71`), together with all three `W1735` §2 pass inequalities. -/
theorem lag3_five_witnesses_residual_certificate :
    checkLag3Witness 10 2 55 = true ∧
    checkLag3Witness 76 2 61 = true ∧
    checkLag3Witness 28 3 101 = true ∧
    checkLag3Witness 30 3 67 = true ∧
    checkLag3Witness 25 3 71 = true ∧
    ((31 / 100 : ℚ) * ((2051 / 1000 : ℚ) - 1) < 1) ∧
    ((48 / 1000 : ℚ) * (3285 / 1000 : ℚ) < 1) ∧
    ((1 : ℚ) / (2051 / 1000 : ℚ) > (5 / 1000 : ℚ)) := by
  decide +kernel

end Collatz.FourLagCoverage
