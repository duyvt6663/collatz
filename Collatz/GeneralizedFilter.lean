import Collatz.Statements
import Collatz.Affine
import Collatz.Terras

/-!
# Generalized Collatz Filters (`3n - 1` and `5n + 1`) and the Matched-Endpoint Descending Pair (`W1705` §1)

This file formalizes Route **I07** (*"Generalizations as a filter for proposed arguments: use `3n - 1` and
`5n + 1` to catch arguments that prove too much"*) together with the **Infinite Matched-Endpoint Descending Pair
Obstruction** from `W1705` §1 (`pair(N)` for all `N ≥ 4`).

## Main results

### Part 1 — The `3n - 1` Sign-Mirror Filter (`TMinus`, `TMinus₁`)
* `two_pow_mul_iterate_minus`: exact affine identity
  `2 ^ L * TMinus₁^[L] n + numerMinus n L = 3 ^ oddCountMinus n L * n` (alongside `iterate_TMinus₁_pos` for `0 < n`).
* `parity_add_two_pow_minus`, `sum_weight_minus`, `sum_weight_minus_Icc`, `sum_sq_oddCountMinus`,
  `sum_sq_oddCountMinus_Icc`: exact 2-adic parity-lift bijection, binomial generating function, and variance
  `∑ (2 c - k) ^ 2 = k * 2 ^ k` on both `Finset.range (2 ^ k)` and `Finset.Icc 1 (2 ^ k)`.
* `terrasEverett_minus`: **Terras-Everett holds identically on `3n - 1`**
  (`NaturalDensityOne (fun n => ∃ k > 0, TMinus^[k] n < n)`).
* `cycle_TMinus₁_one`, `cycle_TMinus₁_five`, `cycle_TMinus₁_seventeen`, `TMinus₁_orbits_disjoint_1_5_17`,
  `TMinus_orbits_disjoint_1_5_17`: three pairwise disjoint positive periodic orbits at `1` (shortcut period `1`,
  odd count `1`), `5` (shortcut period `3`, odd count `2`, `2 ^ 3 < 3 ^ 2`), and `17` (shortcut period `11`,
  odd count `7`, `2 ^ 11 < 3 ^ 7`), verified in the kernel via `decide +kernel`.
* `three_pow_lt_two_pow_of_periodic_plus` and `two_pow_lt_three_pow_of_periodic_minus`
  (`sign_mirror_multiplier_dichotomy`): **Sign-Mirror Multiplier Dichotomy** — every positive periodic orbit of
  `3n + 1` satisfies `3 ^ c < 2 ^ L`, whereas every positive periodic orbit of `3n - 1` satisfies `2 ^ L < 3 ^ c`.
* `infinite_nonconvergent_five_minus`, `infinite_nonconvergent_seventeen_minus`, `not_conjecture_minus`,
  `not_noNontrivialCycles_minus`: infinitely many positive integers enter the `5`-cycle or `17`-cycle and never
  reach `1`.

### Part 2 — The `5n + 1` Supercritical Drift & Cycle Filter (`TFive`, `TFive₁`)
* `two_pow_mul_iterate_five`, `iterate_TFive₁_add_two_pow_mul`, `parity_add_two_pow_five`, `sum_weight_five`,
  `sum_sq_oddCountFive`: exact affine identity, 2-adic parity-lift bijection, binomial generating function, and
  exact variance `∑ (2 c - k) ^ 2 = k * 2 ^ k` — identical to `3n + 1` at every finite 2-adic level `2 ^ k`.
* `cycle_TFive₁_one`, `cycle_TFive₁_thirteen`, `cycle_TFive₁_seventeen`, `TFive₁_orbits_disjoint_1_13_17`,
  `TFive_orbits_disjoint_1_13_17`: three pairwise disjoint positive periodic orbits at `1` (period `5`, odd count
  `2`), `13` (period `7`, odd count `3`), and `17` (period `7`, odd count `3`), plus infinitely many predecessors
  (`13 * 2 ^ m`, `17 * 2 ^ m`) that never reach `1`.
* `antiTerras_five_shortcut`, `antiTerras_five`: **Anti-Terras Supercritical Expansion Theorem** — using
  `5 ^ 9 > 2 ^ 20` (`9 / 20 < 1 / 2`) and Chebyshev from `sum_sq_oddCountFive`, for every multiplier `M : ℕ`,
  natural-density-1 of integers satisfy `∃ k, M * n < TFive₁^[k] n` (and `∃ k, M * n < TFive^[k] n`).

### Part 3 — Infinite Matched-Endpoint Descending Pair (`W1705` §1, `∀ N ≥ 4`)
* `matched_endpoint_descending_pair`: for every `N ≥ 4`, constructs explicit odd positive starts
  `highStart N < lowStart N` and step count `E N` such that:
  1. Both strictly descend (`2 * 3 ^ N - 1 < highStart N < lowStart N`) to the **exact same** odd endpoint
     `T₁^[E N] (highStart N) = T₁^[E N] (lowStart N) = 2 * 3 ^ N - 1`
     (`syracuse^[N] (highStart N) = syracuse^[N] (lowStart N) = 2 * 3 ^ N - 1`).
  2. Both have the **exact same** shortcut duration `E N` and odd count
     `oddCount (highStart N) (E N) = oddCount (lowStart N) (E N) = N`.
  3. Both have the **exact same** binary bit-length and share their **top `N` binary digits**:
     `highStart N / 2 ^ (E N + 1 - N) = 2 ^ N - 1` and `lowStart N / 2 ^ (E N + 1 - N) = 2 ^ N - 1`.
  4. Along `highStart N`'s `N` Syracuse odd sites, every odd site is `≡ 2 (mod 3)` (all-middle path), whereas
     along `lowStart N`'s `N` Syracuse odd sites, every 2-adic valuation step lies in `{3, 7, 9, 15}` and every
     odd site before the endpoint `2 * 3 ^ N - 1` is `≡ 2 (mod 9)`.
-/

namespace Collatz.GeneralizedFilter

open Finset Filter Topology Collatz.Cycles Collatz.Affine Collatz.Terras

/-! ## Generic periodic-orbit & density helpers -/

/-- Every iterate of a periodic point with period `p > 0` reduces modulo `p`. -/
lemma iterate_mod_of_periodic {f : ℕ → ℕ} {x p : ℕ} (hper : f^[p] x = x) (k : ℕ) :
    f^[k] x = f^[k % p] x := by
  have hk : k = k % p + p * (k / p) := by
    have := Nat.div_add_mod k p
    omega
  conv_lhs => rw [hk]
  rw [Function.iterate_add_apply, Collatz.Cycles.iterate_mul_eq hper]

/-- Every iterate of a periodic point with period `p > 0` belongs to the finite image of `range p`. -/
lemma iterate_mem_orbitFinset {f : ℕ → ℕ} {x p : ℕ} (hp : 0 < p) (hper : f^[p] x = x) (k : ℕ) :
    f^[k] x ∈ (range p).image (fun i => f^[i] x) := by
  rw [iterate_mod_of_periodic hper k]
  exact mem_image.mpr ⟨k % p, mem_range.mpr (Nat.mod_lt k hp), rfl⟩

/-- Two periodic points with disjoint finite orbit images never collide at any future iterates. -/
lemma iterate_ne_of_disjoint_orbits {f : ℕ → ℕ} {x y px py : ℕ}
    (hpx : 0 < px) (hpy : 0 < py) (hx : f^[px] x = x) (hy : f^[py] y = y)
    (hdisj : Disjoint ((range px).image (fun i => f^[i] x)) ((range py).image (fun j => f^[j] y)))
    (a b : ℕ) : f^[a] x ≠ f^[b] y := by
  intro heq
  have h1 := iterate_mem_orbitFinset hpx hx a
  have h2 := iterate_mem_orbitFinset hpy hy b
  rw [← heq] at h2
  exact Finset.disjoint_left.mp hdisj h1 h2

/-- Generalized residue-sieve criterion for `NaturalDensityOne` with arbitrary Chebyshev constant `C`. -/
theorem naturalDensityOne_of_residues_const (C : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ k : ℕ, 0 < k → ∃ (R : Finset ℕ) (B : ℕ), R.card * k ≤ C * 2 ^ k ∧
      ∀ n, B ≤ n → n % 2 ^ k ∉ R → P n) : NaturalDensityOne P := by
  unfold NaturalDensityOne
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℕ := C + 1
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt ((2 * (M : ℝ)) / ε)
  have hkpos : 0 < k := by
    have h0 : (0 : ℝ) < (2 * (M : ℝ)) / ε := by positivity
    exact_mod_cast lt_trans h0 hk
  obtain ⟨R, B, hR, hP⟩ := h k hkpos
  have hRM : R.card * k ≤ M * 2 ^ k :=
    le_trans hR (Nat.mul_le_mul_right (2 ^ k) (Nat.le_succ C))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * ((B : ℝ) + (M : ℝ) * 2 ^ k) / ε)
  refine ⟨N₀ + 1, fun N hN => ?_⟩
  have hNpos : 0 < N := by omega
  have hsplit : ((range N).filter P).card + ((range N).filter (fun n => ¬ P n)).card = N := by
    rw [card_filter, card_filter, ← sum_add_distrib]
    have hone : ∀ n ∈ range N, ((if P n then 1 else 0) + (if ¬ P n then 1 else 0) : ℕ) = 1 := by
      intro n _
      by_cases hp : P n <;> simp [hp]
    rw [sum_congr rfl hone]
    simp
  have hbad : ((range N).filter (fun n => ¬ P n)).card ≤ B + (N / 2 ^ k + 1) * R.card := by
    have hsub : (range N).filter (fun n => ¬ P n) ⊆
        range B ∪ (range N).filter (fun n => n % 2 ^ k ∈ R) := by
      intro n hn
      obtain ⟨hnN, hnP⟩ := mem_filter.mp hn
      by_cases hB : n < B
      · exact mem_union_left _ (mem_range.mpr hB)
      · refine mem_union_right _ (mem_filter.mpr ⟨hnN, ?_⟩)
        by_contra hnotR
        exact hnP (hP n (not_lt.mp hB) hnotR)
    calc ((range N).filter (fun n => ¬ P n)).card
        ≤ (range B ∪ (range N).filter (fun n => n % 2 ^ k ∈ R)).card := card_le_card hsub
      _ ≤ (range B).card + ((range N).filter (fun n => n % 2 ^ k ∈ R)).card := card_union_le _ _
      _ ≤ B + (N / 2 ^ k + 1) * R.card := by
          rw [card_range]
          exact Nat.add_le_add_left (card_filter_mod_mem_le (2 ^ k) R N) B
  have hk1 : ((range N).filter (fun n => ¬ P n)).card * k ≤ M * N + (B + M * 2 ^ k) * k := by
    have h1 : N / 2 ^ k * 2 ^ k ≤ N := Nat.div_mul_le_self N (2 ^ k)
    have h2 : M * 2 ^ k ≤ M * 2 ^ k * k := Nat.le_mul_of_pos_right _ hkpos
    have h3 : M * (N / 2 ^ k * 2 ^ k) ≤ M * N := Nat.mul_le_mul_left M h1
    calc ((range N).filter (fun n => ¬ P n)).card * k
        ≤ (B + (N / 2 ^ k + 1) * R.card) * k := Nat.mul_le_mul_right k hbad
      _ = B * k + (N / 2 ^ k + 1) * (R.card * k) := by ring
      _ ≤ B * k + (N / 2 ^ k + 1) * (M * 2 ^ k) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hRM) _
      _ = B * k + M * (N / 2 ^ k * 2 ^ k) + M * 2 ^ k := by ring
      _ ≤ B * k + M * N + M * 2 ^ k * k := by omega
      _ = M * N + (B + M * 2 ^ k) * k := by ring
  generalize ((range N).filter P).card = c at hsplit ⊢
  generalize ((range N).filter (fun n => ¬ P n)).card = f at hsplit hk1
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hkr : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hcf : (c : ℝ) + f = N := by exact_mod_cast hsplit
  have hfk : (f : ℝ) * k ≤ (M : ℝ) * N + ((B : ℝ) + (M : ℝ) * 2 ^ k) * k := by exact_mod_cast hk1
  have hkε : 2 * (M : ℝ) < (k : ℝ) * ε := by
    have h1 := mul_lt_mul_of_pos_right hk hε
    rwa [div_mul_cancel₀ _ hε.ne'] at h1
  have hNε : 2 * ((B : ℝ) + (M : ℝ) * 2 ^ k) < (N : ℝ) * ε := by
    have hN' : (N₀ : ℝ) < N := by exact_mod_cast (by omega : N₀ < N)
    have h1 := mul_lt_mul_of_pos_right (lt_trans hN₀ hN') hε
    rwa [div_mul_cancel₀ _ hε.ne'] at h1
  have hfε : (f : ℝ) < ε * N := by
    by_contra hcon
    have hcon' : ε * N ≤ f := not_lt.mp hcon
    have ha := mul_le_mul_of_nonneg_right hcon' hkr.le
    have hb := mul_lt_mul_of_pos_right hkε hNr
    have hd := mul_lt_mul_of_pos_right hNε hkr
    nlinarith [ha, hb, hd, hfk]
  have hcN : (c : ℝ) = N - f := by linarith
  rw [Real.dist_eq, hcN, sub_div, div_self hNr.ne']
  have e : (1 : ℝ) - (f : ℝ) / N - 1 = -((f : ℝ) / N) := by ring
  rw [e, abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg f) hNr.le)]
  exact (div_lt_iff₀ hNr).mpr hfε

/-!
====================================================================================================
## Part 1 — The `3n - 1` Sign-Mirror Filter (`TMinus`, `TMinus₁`)
====================================================================================================
-/

/-- The `3n - 1` map (sign-mirror of `T`, equivalently `T` restricted to negative integers `-n`). -/
def TMinus (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n - 1

/-- The shortcut `3n - 1` map: `n / 2` for even `n`, `(3n - 1) / 2` for odd `n`. -/
def TMinus₁ (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n - 1) / 2

/-- Number of odd inputs among the first `L` shortcut steps of `TMinus₁` from `n`. -/
def oddCountMinus (n L : ℕ) : ℕ := ∑ i ∈ range L, TMinus₁^[i] n % 2

/-- Additive numerator of `L` shortcut steps of `TMinus₁` from `n`. -/
def numerMinus (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 => 3 ^ (TMinus₁^[L] n % 2) * numerMinus n L + TMinus₁^[L] n % 2 * 2 ^ L

@[simp] lemma oddCountMinus_zero (n : ℕ) : oddCountMinus n 0 = 0 := by simp [oddCountMinus]

lemma oddCountMinus_succ (n L : ℕ) :
    oddCountMinus n (L + 1) = oddCountMinus n L + TMinus₁^[L] n % 2 := by
  simp [oddCountMinus, sum_range_succ]

@[simp] lemma numerMinus_zero (n : ℕ) : numerMinus n 0 = 0 := rfl

lemma numerMinus_succ (n L : ℕ) :
    numerMinus n (L + 1) = 3 ^ (TMinus₁^[L] n % 2) * numerMinus n L + TMinus₁^[L] n % 2 * 2 ^ L := rfl

lemma TMinus₁_even {n : ℕ} (h : n % 2 = 0) : TMinus₁ n = n / 2 := by simp [TMinus₁, h]

lemma TMinus₁_odd {n : ℕ} (h : n % 2 = 1) : TMinus₁ n = (3 * n - 1) / 2 := by simp [TMinus₁, h]

lemma TMinus₁_pos {n : ℕ} (hn : 0 < n) : 0 < TMinus₁ n := by
  unfold TMinus₁; split_ifs <;> omega

lemma iterate_TMinus₁_pos {n : ℕ} (hn : 0 < n) (L : ℕ) : 0 < TMinus₁^[L] n := by
  induction L with
  | zero => exact hn
  | succ L ih => rw [Function.iterate_succ_apply']; exact TMinus₁_pos ih

lemma TMinus_pos {n : ℕ} (hn : 0 < n) : 0 < TMinus n := by
  unfold TMinus; split_ifs <;> omega

lemma iterate_TMinus_pos {n : ℕ} (hn : 0 < n) (L : ℕ) : 0 < TMinus^[L] n := by
  induction L with
  | zero => exact hn
  | succ L ih => rw [Function.iterate_succ_apply']; exact TMinus_pos ih

/-- One step of `TMinus₁` is one or two steps of `TMinus`. -/
lemma exists_iterate_TMinus_eq_TMinus₁ (n : ℕ) : ∃ j > 0, TMinus^[j] n = TMinus₁ n := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · exact ⟨1, by norm_num, by simp [TMinus, TMinus₁, h]⟩
  · have h3 : (3 * n - 1) % 2 = 0 := by omega
    exact ⟨2, by norm_num, by simp [TMinus, TMinus₁, h, h3]⟩

/-- The `TMinus₁`-orbit is a subsequence of the `TMinus`-orbit. -/
lemma exists_iterate_TMinus_eq_iterate_TMinus₁ (k n : ℕ) :
    ∃ j ≥ k, TMinus^[j] n = TMinus₁^[k] n := by
  induction k with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ k ih =>
    obtain ⟨j, hj, e⟩ := ih
    obtain ⟨i, hi, e'⟩ := exists_iterate_TMinus_eq_TMinus₁ (TMinus₁^[k] n)
    refine ⟨i + j, by omega, ?_⟩
    rw [Function.iterate_add_apply, e, e', Function.iterate_succ_apply']

/-- **Exact affine identity for `3n - 1`.**
`2 ^ L * TMinus₁^[L] n + numerMinus n L = 3 ^ oddCountMinus n L * n`.
Note that at `y = 0`, `y % 2 = 0` takes the even branch `0 / 2 = 0`, and whenever `y % 2 = 1` we automatically
have `y ≥ 1` so `3 * y ≥ 3`; thus the identity holds for all `n L : ℕ` without `ℕ`-underflow. -/
theorem two_pow_mul_iterate_minus (n L : ℕ) :
    2 ^ L * TMinus₁^[L] n + numerMinus n L = 3 ^ oddCountMinus n L * n := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Function.iterate_succ_apply', oddCountMinus_succ, numerMinus_succ]
    generalize TMinus₁^[L] n = y at ih ⊢
    rcases Nat.mod_two_eq_zero_or_one y with h | h
    · have h2 : 2 * (y / 2) = y := by omega
      have h3 : 2 ^ (L + 1) * (y / 2) = 2 ^ L * y := by
        rw [pow_succ, mul_assoc, h2]
      rw [TMinus₁_even h, h, h3]
      simp only [pow_zero, one_mul, zero_mul, add_zero]
      exact ih
    · have h2 : 2 * ((3 * y - 1) / 2) + 1 = 3 * y := by omega
      have h3 : 2 ^ (L + 1) * ((3 * y - 1) / 2) + 2 ^ L = 3 * (2 ^ L * y) := by
        calc 2 ^ (L + 1) * ((3 * y - 1) / 2) + 2 ^ L
            = 2 ^ L * (2 * ((3 * y - 1) / 2) + 1) := by rw [pow_succ]; ring
          _ = 2 ^ L * (3 * y) := by rw [h2]
          _ = 3 * (2 ^ L * y) := by ring
      rw [TMinus₁_odd h, h]
      calc 2 ^ (L + 1) * ((3 * y - 1) / 2) + (3 ^ 1 * numerMinus n L + 1 * 2 ^ L)
          = (2 ^ (L + 1) * ((3 * y - 1) / 2) + 2 ^ L) + 3 * numerMinus n L := by ring
        _ = 3 * (2 ^ L * y + numerMinus n L) := by rw [h3]; ring
        _ = 3 * (3 ^ oddCountMinus n L * n) := by rw [ih]
        _ = 3 ^ (oddCountMinus n L + 1) * n := by rw [pow_succ]; ring

lemma oddCountMinus_le (n L : ℕ) : oddCountMinus n L ≤ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [oddCountMinus_succ]
    have := Nat.mod_lt (TMinus₁^[L] n) (by norm_num : 0 < 2)
    omega

/-! ### 2-adic parity isomorphism, binomial distribution, and variance for `3n - 1` -/

/-- One step of `TMinus₁` loses one power of two from a congruence modulo `2 ^ (s + 1)`. -/
lemma TMinus₁_modEq_of_modEq_pow_succ {s x y : ℕ} (h : x ≡ y [MOD 2 ^ (s + 1)]) :
    TMinus₁ x ≡ TMinus₁ y [MOD 2 ^ s] := by
  have hpar : x % 2 = y % 2 :=
    Nat.ModEq.of_dvd (dvd_pow_self 2 (Nat.succ_ne_zero s)) h
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx
  · have hy : y % 2 = 0 := by omega
    have hx2 : 2 ∣ x := Nat.dvd_iff_mod_eq_zero.mpr hx
    have hy2 : 2 ∣ y := Nat.dvd_iff_mod_eq_zero.mpr hy
    have h' : 2 * (x / 2) ≡ 2 * (y / 2) [MOD 2 ^ (s + 1)] := by
      simpa [Nat.mul_div_cancel' hx2, Nat.mul_div_cancel' hy2] using h
    have hc := Nat.ModEq.cancel_left_div_gcd (m := 2 ^ (s + 1)) (c := 2) (by positivity) h'
    simpa [TMinus₁, hx, hy, Nat.pow_succ] using hc
  · have hy : y % 2 = 1 := by omega
    have hx2 : 2 ∣ 3 * x - 1 := by apply Nat.dvd_iff_mod_eq_zero.mpr; omega
    have hy2 : 2 ∣ 3 * y - 1 := by apply Nat.dvd_iff_mod_eq_zero.mpr; omega
    have hlin : (3 * x - 1) + 1 ≡ (3 * y - 1) + 1 [MOD 2 ^ (s + 1)] := by
      have hxpos : 1 ≤ 3 * x := by omega
      have hypos : 1 ≤ 3 * y := by omega
      rw [Nat.sub_add_cancel hxpos, Nat.sub_add_cancel hypos]
      exact h.mul_left 3
    have hsub : 3 * x - 1 ≡ 3 * y - 1 [MOD 2 ^ (s + 1)] :=
      Nat.ModEq.add_right_cancel' 1 hlin
    have h' : 2 * ((3 * x - 1) / 2) ≡ 2 * ((3 * y - 1) / 2) [MOD 2 ^ (s + 1)] := by
      simpa [Nat.mul_div_cancel' hx2, Nat.mul_div_cancel' hy2] using hsub
    have hc := Nat.ModEq.cancel_left_div_gcd (m := 2 ^ (s + 1)) (c := 2) (by positivity) h'
    simpa [TMinus₁, hx, hy, Nat.pow_succ] using hc

lemma iterate_TMinus₁_modEq {r x y : ℕ} (h : x ≡ y [MOD 2 ^ r]) :
    ∀ i ≤ r, TMinus₁^[i] x ≡ TMinus₁^[i] y [MOD 2 ^ (r - i)] := by
  induction r generalizing x y with
  | zero =>
    intro i hi
    have hi0 : i = 0 := by omega
    subst i
    simpa using h
  | succ r ih =>
    intro i hi
    cases i with
    | zero => simpa using h
    | succ j =>
      have hj : j ≤ r := by omega
      have hind := ih (TMinus₁_modEq_of_modEq_pow_succ h) j hj
      simpa [Function.iterate_succ_apply] using hind

lemma parity_minus_eq_of_modEq {L x y : ℕ} (h : x ≡ y [MOD 2 ^ L]) (i : ℕ) (hi : i < L) :
    TMinus₁^[i] x % 2 = TMinus₁^[i] y % 2 := by
  have hiter := iterate_TMinus₁_modEq h i hi.le
  have hdvd : 2 ∣ 2 ^ (L - i) := dvd_pow_self 2 (by omega)
  exact Nat.ModEq.of_dvd hdvd hiter

lemma count_numer_minus_congr {x y : ℕ} (L : ℕ)
    (h : ∀ i < L, TMinus₁^[i] x % 2 = TMinus₁^[i] y % 2) :
    oddCountMinus x L = oddCountMinus y L ∧ numerMinus x L = numerMinus y L := by
  induction L with
  | zero => simp
  | succ L ih =>
    obtain ⟨h1, h2⟩ := ih (fun i hi => h i (by omega))
    have hL := h L (by omega)
    exact ⟨by rw [oddCountMinus_succ, oddCountMinus_succ, h1, hL],
      by rw [numerMinus_succ, numerMinus_succ, h2, hL]⟩

theorem oddCountMinus_eq_of_modEq {L x y : ℕ} (h : x ≡ y [MOD 2 ^ L]) :
    oddCountMinus x L = oddCountMinus y L :=
  (count_numer_minus_congr L (parity_minus_eq_of_modEq h)).1

theorem numerMinus_eq_of_modEq {L x y : ℕ} (h : x ≡ y [MOD 2 ^ L]) :
    numerMinus x L = numerMinus y L :=
  (count_numer_minus_congr L (parity_minus_eq_of_modEq h)).2

/-- Translation by `2 ^ L * q` under `TMinus₁`. -/
theorem iterate_TMinus₁_add_two_pow_mul (u q L : ℕ) :
    TMinus₁^[L] (u + 2 ^ L * q) = TMinus₁^[L] u + 3 ^ oddCountMinus u L * q := by
  have hmod : u + 2 ^ L * q ≡ u [MOD 2 ^ L] := by unfold Nat.ModEq; simp
  have h1 := two_pow_mul_iterate_minus (u + 2 ^ L * q) L
  rw [oddCountMinus_eq_of_modEq hmod, numerMinus_eq_of_modEq hmod] at h1
  have h2 := two_pow_mul_iterate_minus u L
  have h3 : 2 ^ L * TMinus₁^[L] (u + 2 ^ L * q) = 2 ^ L * (TMinus₁^[L] u + 3 ^ oddCountMinus u L * q) := by
    have : 2 ^ L * TMinus₁^[L] (u + 2 ^ L * q) + numerMinus u L =
        2 ^ L * (TMinus₁^[L] u + 3 ^ oddCountMinus u L * q) + numerMinus u L := by
      rw [h1]
      calc 3 ^ oddCountMinus u L * (u + 2 ^ L * q)
          = (3 ^ oddCountMinus u L * u) + 2 ^ L * (3 ^ oddCountMinus u L * q) := by ring
        _ = (2 ^ L * TMinus₁^[L] u + numerMinus u L) + 2 ^ L * (3 ^ oddCountMinus u L * q) := by rw [← h2]
        _ = 2 ^ L * (TMinus₁^[L] u + 3 ^ oddCountMinus u L * q) + numerMinus u L := by ring
    omega
  exact Nat.eq_of_mul_eq_mul_left (by positivity) h3

/-- **2-adic Parity Isomorphism for `3n - 1`.** Lifts `r` and `r + 2 ^ k` have opposite parities at step `k`. -/
theorem parity_add_two_pow_minus (k r : ℕ) :
    TMinus₁^[k] (r + 2 ^ k) % 2 = 1 - TMinus₁^[k] r % 2 := by
  have h := iterate_TMinus₁_add_two_pow_mul r 1 k
  simp only [mul_one] at h
  have h3 : 3 ^ oddCountMinus r k % 2 = 1 := by simp [Nat.pow_mod]
  rw [h]
  omega

lemma sum_oddCountMinus_succ {M : Type*} [AddCommMonoid M] (k : ℕ) (Φ : ℕ → M) :
    ∑ u ∈ range (2 ^ (k + 1)), Φ (oddCountMinus u (k + 1)) =
      ∑ r ∈ range (2 ^ k), (Φ (oddCountMinus r k) + Φ (oddCountMinus r k + 1)) := by
  have e : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  rw [e, sum_range_add, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  have hmod : 2 ^ k + r ≡ r [MOD 2 ^ k] := by unfold Nat.ModEq; simp
  have hc : oddCountMinus (2 ^ k + r) k = oddCountMinus r k := oddCountMinus_eq_of_modEq hmod
  have hp := parity_add_two_pow_minus k r
  rw [Nat.add_comm r (2 ^ k)] at hp
  rw [oddCountMinus_succ, oddCountMinus_succ, hc, hp]
  rcases Nat.mod_two_eq_zero_or_one (TMinus₁^[k] r) with h | h
  · rw [h, Nat.sub_zero, Nat.add_zero]
  · rw [h, Nat.sub_self, Nat.add_zero]
    exact add_comm _ _

/-- Shifting a function of `oddCountMinus · k` from `range (2 ^ k)` to `Icc 1 (2 ^ k)` preserves the sum
because `2 ^ k ≡ 0 [MOD 2 ^ k]`. -/
lemma sum_Icc_oddCountMinus_eq_range {M : Type*} [AddCommMonoid M] (k : ℕ) (Φ : ℕ → M) :
    ∑ r ∈ Icc 1 (2 ^ k), Φ (oddCountMinus r k) = ∑ r ∈ range (2 ^ k), Φ (oddCountMinus r k) := by
  have h2pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  have hmod : 2 ^ k ≡ 0 [MOD 2 ^ k] := by unfold Nat.ModEq; simp
  have hc0 : oddCountMinus (2 ^ k) k = oddCountMinus 0 k := oddCountMinus_eq_of_modEq hmod
  have hIcc : Icc 1 (2 ^ k) = insert (2 ^ k) (Ico 1 (2 ^ k)) := by
    ext x
    simp only [mem_Icc, mem_insert, mem_Ico]
    omega
  have hrange : range (2 ^ k) = insert 0 (Ico 1 (2 ^ k)) := by
    ext x
    simp only [mem_range, mem_insert, mem_Ico]
    omega
  rw [hIcc, hrange, sum_insert (by simp), sum_insert (by simp), hc0]

/-- **Binomial generating function for `3n - 1` on `range (2 ^ k)`.** -/
theorem sum_weight_minus (a b k : ℕ) :
    ∑ r ∈ range (2 ^ k), a ^ oddCountMinus r k * b ^ (k - oddCountMinus r k) = (a + b) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_oddCountMinus_succ k (fun c => a ^ c * b ^ (k + 1 - c)), pow_succ, ← ih, sum_mul]
    refine sum_congr rfl fun r _ => ?_
    have hc := oddCountMinus_le r k
    have e1 : k + 1 - oddCountMinus r k = (k - oddCountMinus r k) + 1 := by omega
    have e2 : k + 1 - (oddCountMinus r k + 1) = k - oddCountMinus r k := by omega
    rw [e1, e2, pow_succ, pow_succ]
    ring

/-- **Binomial generating function for `3n - 1` on positive residues `Icc 1 (2 ^ k)`.** -/
theorem sum_weight_minus_Icc (a b k : ℕ) :
    ∑ r ∈ Icc 1 (2 ^ k), a ^ oddCountMinus r k * b ^ (k - oddCountMinus r k) = (a + b) ^ k := by
  rw [sum_Icc_oddCountMinus_eq_range k (fun c => a ^ c * b ^ (k - c)), sum_weight_minus]

/-- **Exact variance of `oddCountMinus` on `range (2 ^ k)`.** -/
theorem sum_sq_oddCountMinus (k : ℕ) :
    ∑ r ∈ range (2 ^ k), (2 * (oddCountMinus r k : ℤ) - (k : ℤ)) ^ 2 = (k : ℤ) * 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_oddCountMinus_succ k (fun c => (2 * (c : ℤ) - ((k + 1 : ℕ) : ℤ)) ^ 2)]
    have hpair : ∀ r ∈ range (2 ^ k),
        (2 * (oddCountMinus r k : ℤ) - ((k + 1 : ℕ) : ℤ)) ^ 2
          + (2 * ((oddCountMinus r k + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)) ^ 2
        = 2 * (2 * (oddCountMinus r k : ℤ) - (k : ℤ)) ^ 2 + 2 := by
      intro r _; push_cast; ring
    rw [sum_congr rfl hpair, sum_add_distrib, ← mul_sum, ih]
    simp only [sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring

/-- **Exact variance of `oddCountMinus` on positive residues `Icc 1 (2 ^ k)`.** -/
theorem sum_sq_oddCountMinus_Icc (k : ℕ) :
    ∑ r ∈ Icc 1 (2 ^ k), (2 * (oddCountMinus r k : ℤ) - (k : ℤ)) ^ 2 = (k : ℤ) * 2 ^ k := by
  rw [sum_Icc_oddCountMinus_eq_range k (fun c => (2 * (c : ℤ) - (k : ℤ)) ^ 2), sum_sq_oddCountMinus]

/-! ### Terras-Everett holds identically on `3n - 1` -/

theorem card_bad_mul_le_minus (k : ℕ) :
    ((range (2 ^ k)).filter (fun r => 5 * k < 8 * oddCountMinus r k)).card * k ≤ 16 * 2 ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hkpos : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  have h1 : ∀ r ∈ (range (2 ^ k)).filter (fun r => 5 * k < 8 * oddCountMinus r k),
      (k : ℤ) ^ 2 ≤ 16 * (2 * (oddCountMinus r k : ℤ) - (k : ℤ)) ^ 2 := by
    intro r hr
    have h8 : 5 * (k : ℤ) < 8 * (oddCountMinus r k : ℤ) := by exact_mod_cast (mem_filter.mp hr).2
    have hx : (k : ℤ) ≤ 4 * (2 * (oddCountMinus r k : ℤ) - (k : ℤ)) := by linarith
    have hsq := mul_le_mul hx hx hkpos.le (by linarith)
    calc (k : ℤ) ^ 2 = (k : ℤ) * (k : ℤ) := by ring
      _ ≤ 4 * (2 * (oddCountMinus r k : ℤ) - (k : ℤ)) *
            (4 * (2 * (oddCountMinus r k : ℤ) - (k : ℤ))) := hsq
      _ = 16 * (2 * (oddCountMinus r k : ℤ) - (k : ℤ)) ^ 2 := by ring
  have h2 : (((range (2 ^ k)).filter (fun r => 5 * k < 8 * oddCountMinus r k)).card : ℤ) * (k : ℤ) ^ 2
      ≤ 16 * ((k : ℤ) * 2 ^ k) := by
    calc (((range (2 ^ k)).filter (fun r => 5 * k < 8 * oddCountMinus r k)).card : ℤ) * (k : ℤ) ^ 2
        = ∑ _r ∈ (range (2 ^ k)).filter (fun r => 5 * k < 8 * oddCountMinus r k), (k : ℤ) ^ 2 := by
            rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ (range (2 ^ k)).filter (fun r => 5 * k < 8 * oddCountMinus r k),
            16 * (2 * (oddCountMinus r k : ℤ) - (k : ℤ)) ^ 2 := sum_le_sum h1
      _ ≤ ∑ r ∈ range (2 ^ k), 16 * (2 * (oddCountMinus r k : ℤ) - (k : ℤ)) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ = 16 * ((k : ℤ) * 2 ^ k) := by rw [← mul_sum, sum_sq_oddCountMinus]
  have h3 : (((range (2 ^ k)).filter (fun r => 5 * k < 8 * oddCountMinus r k)).card : ℤ) * (k : ℤ) * (k : ℤ)
      ≤ 16 * 2 ^ k * (k : ℤ) := by nlinarith [h2]
  exact_mod_cast le_of_mul_le_mul_right h3 hkpos

/-- On `3n - 1`, any `n ≥ 1` whose residue modulo `2 ^ k` has `3 ^ c < 2 ^ k` strictly drops at step `k`
(no lower threshold `n ≥ 3 ^ k` is even needed because `-numerMinus` subtracts rather than adds). -/
theorem iterate_TMinus₁_lt_of_contracting {k n : ℕ} (hn : 0 < n)
    (h : 3 ^ oddCountMinus (n % 2 ^ k) k < 2 ^ k) : TMinus₁^[k] n < n := by
  have hmod : n % 2 ^ k ≡ n [MOD 2 ^ k] := Nat.mod_modEq _ _
  rw [oddCountMinus_eq_of_modEq hmod] at h
  have haff := two_pow_mul_iterate_minus n k
  have hlt : 2 ^ k * TMinus₁^[k] n < 2 ^ k * n := by
    calc 2 ^ k * TMinus₁^[k] n
        ≤ 2 ^ k * TMinus₁^[k] n + numerMinus n k := Nat.le_add_right _ _
      _ = 3 ^ oddCountMinus n k * n := haff
      _ < 2 ^ k * n := (Nat.mul_lt_mul_right hn).mpr h
  exact lt_of_mul_lt_mul_left hlt (Nat.zero_le _)

/-- **Terras-Everett for shortcut `3n - 1`.** Almost every integer eventually drops under `TMinus₁`. -/
theorem terrasEverett_minus_shortcut :
    open Classical in NaturalDensityOne (fun n : ℕ => ∃ k : ℕ, 0 < k ∧ TMinus₁^[k] n < n) := by
  classical
  apply Collatz.Terras.naturalDensityOne_of_residues
  intro k hk
  refine ⟨(range (2 ^ k)).filter (fun r => 5 * k < 8 * oddCountMinus r k), 1,
    card_bad_mul_le_minus k, ?_⟩
  intro n hn hnot
  have hlt : n % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
  have hgood : 8 * oddCountMinus (n % 2 ^ k) k ≤ 5 * k := by
    by_contra hcon
    exact hnot (mem_filter.mpr ⟨mem_range.mpr hlt, by omega⟩)
  exact ⟨k, hk, iterate_TMinus₁_lt_of_contracting hn (Collatz.Terras.three_pow_lt_two_pow hk hgood)⟩

/-- **Terras-Everett holds identically on `3n - 1`.** Almost every integer has a finite stopping time under
`TMinus`, showing that any proposed Collatz proof relying solely on 2-adic parity equidistribution and
Terras-Everett almost-everywhere descent cannot distinguish `3n + 1` from `3n - 1`. -/
theorem terrasEverett_minus :
    open Classical in NaturalDensityOne (fun n : ℕ => ∃ k : ℕ, 0 < k ∧ TMinus^[k] n < n) := by
  classical
  apply Collatz.Terras.naturalDensityOne_of_residues
  intro k hk
  refine ⟨(range (2 ^ k)).filter (fun r => 5 * k < 8 * oddCountMinus r k), 1,
    card_bad_mul_le_minus k, ?_⟩
  intro n hn hnot
  have hlt : n % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
  have hgood : 8 * oddCountMinus (n % 2 ^ k) k ≤ 5 * k := by
    by_contra hcon
    exact hnot (mem_filter.mpr ⟨mem_range.mpr hlt, by omega⟩)
  have hdrop := iterate_TMinus₁_lt_of_contracting hn (Collatz.Terras.three_pow_lt_two_pow hk hgood)
  obtain ⟨j, hj, hjeq⟩ := exists_iterate_TMinus_eq_iterate_TMinus₁ k n
  exact ⟨j, by omega, by rwa [hjeq]⟩

/-! ### Three disjoint positive cycles of `3n - 1` (`1`, `5`, `17`) and Sign-Mirror Multiplier Dichotomy -/

/-- Cycle 1 of `TMinus₁` at `1` (period `1`, odd count `1`). -/
theorem cycle_TMinus₁_one : TMinus₁^[1] 1 = 1 ∧ oddCountMinus 1 1 = 1 ∧ 2 ^ 1 < 3 ^ 1 := by
  decide +kernel

/-- Cycle 2 of `TMinus₁` at `5` (`5 → 7 → 10 → 5`, shortcut period `3`, odd count `2`, `2 ^ 3 = 8 < 9 = 3 ^ 2`). -/
theorem cycle_TMinus₁_five : TMinus₁^[3] 5 = 5 ∧ oddCountMinus 5 3 = 2 ∧ 2 ^ 3 < 3 ^ 2 := by
  decide +kernel

/-- Cycle 3 of `TMinus₁` at `17` (`17 → 25 → 37 → 55 → 82 → 41 → 61 → 91 → 136 → 68 → 34 → 17`,
shortcut period `11`, odd count `7`, `2 ^ 11 = 2048 < 2187 = 3 ^ 7`). -/
theorem cycle_TMinus₁_seventeen :
    TMinus₁^[11] 17 = 17 ∧ oddCountMinus 17 11 = 7 ∧ 2 ^ 11 < 3 ^ 7 := by
  decide +kernel

/-- Exact `TMinus`-periods of `1` (period `2`), `5` (period `5`), and `17` (period `18`). -/
theorem cycles_TMinus_1_5_17 :
    TMinus^[2] 1 = 1 ∧ TMinus^[5] 5 = 5 ∧ TMinus^[18] 17 = 17 := by
  decide +kernel

/-- `{1, 5, 17}` lie on pairwise disjoint `TMinus₁`-orbits. -/
theorem TMinus₁_orbits_disjoint_1_5_17 :
    (∀ a b : ℕ, TMinus₁^[a] 1 ≠ TMinus₁^[b] 5) ∧
    (∀ a b : ℕ, TMinus₁^[a] 1 ≠ TMinus₁^[b] 17) ∧
    (∀ a b : ℕ, TMinus₁^[a] 5 ≠ TMinus₁^[b] 17) := by
  refine ⟨?_, ?_, ?_⟩
  · exact iterate_ne_of_disjoint_orbits (by norm_num : 0 < 1) (by norm_num : 0 < 3)
      cycle_TMinus₁_one.1 cycle_TMinus₁_five.1 (by decide +kernel)
  · exact iterate_ne_of_disjoint_orbits (by norm_num : 0 < 1) (by norm_num : 0 < 11)
      cycle_TMinus₁_one.1 cycle_TMinus₁_seventeen.1 (by decide +kernel)
  · exact iterate_ne_of_disjoint_orbits (by norm_num : 0 < 3) (by norm_num : 0 < 11)
      cycle_TMinus₁_five.1 cycle_TMinus₁_seventeen.1 (by decide +kernel)

/-- `{1, 5, 17}` lie on pairwise disjoint `TMinus`-orbits. -/
theorem TMinus_orbits_disjoint_1_5_17 :
    (∀ a b : ℕ, TMinus^[a] 1 ≠ TMinus^[b] 5) ∧
    (∀ a b : ℕ, TMinus^[a] 1 ≠ TMinus^[b] 17) ∧
    (∀ a b : ℕ, TMinus^[a] 5 ≠ TMinus^[b] 17) := by
  refine ⟨?_, ?_, ?_⟩
  · exact iterate_ne_of_disjoint_orbits (by norm_num : 0 < 2) (by norm_num : 0 < 5)
      cycles_TMinus_1_5_17.1 cycles_TMinus_1_5_17.2.1 (by decide +kernel)
  · exact iterate_ne_of_disjoint_orbits (by norm_num : 0 < 2) (by norm_num : 0 < 18)
      cycles_TMinus_1_5_17.1 cycles_TMinus_1_5_17.2.2 (by decide +kernel)
  · exact iterate_ne_of_disjoint_orbits (by norm_num : 0 < 5) (by norm_num : 0 < 18)
      cycles_TMinus_1_5_17.2.1 cycles_TMinus_1_5_17.2.2 (by decide +kernel)

lemma numer_eq_zero_of_oddCount_eq_zero (n L : ℕ) (h : oddCount n L = 0) : numer n L = 0 := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [oddCount_succ] at h
    have h1 : oddCount n L = 0 := by omega
    have h2 : T₁^[L] n % 2 = 0 := by omega
    rw [numer_succ, ih h1, h2]
    simp

lemma numer_pos_of_oddCount_pos (n L : ℕ) (h : 0 < oddCount n L) : 0 < numer n L := by
  induction L with
  | zero => simp at h
  | succ L ih =>
    rw [oddCount_succ] at h
    rw [numer_succ]
    rcases Nat.mod_two_eq_zero_or_one (T₁^[L] n) with hp | hp
    · rw [hp] at h ⊢
      simpa using ih (by omega)
    · rw [hp]
      have : 0 < 2 ^ L := by positivity
      omega

lemma numerMinus_eq_zero_of_oddCountMinus_eq_zero (n L : ℕ) (h : oddCountMinus n L = 0) :
    numerMinus n L = 0 := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [oddCountMinus_succ] at h
    have h1 : oddCountMinus n L = 0 := by omega
    have h2 : TMinus₁^[L] n % 2 = 0 := by omega
    rw [numerMinus_succ, ih h1, h2]
    simp

lemma numerMinus_pos_of_oddCountMinus_pos (n L : ℕ) (h : 0 < oddCountMinus n L) :
    0 < numerMinus n L := by
  induction L with
  | zero => simp at h
  | succ L ih =>
    rw [oddCountMinus_succ] at h
    rw [numerMinus_succ]
    rcases Nat.mod_two_eq_zero_or_one (TMinus₁^[L] n) with hp | hp
    · rw [hp] at h ⊢
      simpa using ih (by omega)
    · rw [hp]
      have : 0 < 2 ^ L := by positivity
      omega

/-- **Positive `3n + 1` cycles live in the contracting regime `3 ^ c < 2 ^ L`.** -/
theorem three_pow_lt_two_pow_of_periodic_plus {n L : ℕ}
    (hn : 0 < n) (hL : 0 < L) (hper : T₁^[L] n = n) :
    3 ^ oddCount n L < 2 ^ L := by
  have haff := two_pow_mul_iterate n L
  rw [hper] at haff
  have hcpos : 0 < oddCount n L := by
    by_contra hc0
    have hc : oddCount n L = 0 := by omega
    rw [numer_eq_zero_of_oddCount_eq_zero n L hc, hc] at haff
    simp only [pow_zero, one_mul, add_zero] at haff
    have h2 : 2 ≤ 2 ^ L := by
      have : 2 ^ 1 ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
      simpa using this
    nlinarith
  have hFpos := numer_pos_of_oddCount_pos n L hcpos
  have hlt : 3 ^ oddCount n L * n < 2 ^ L * n := by omega
  exact lt_of_mul_lt_mul_right hlt (Nat.zero_le _)

/-- **Positive `3n - 1` cycles live in the expanding regime `2 ^ L < 3 ^ c`.** -/
theorem two_pow_lt_three_pow_of_periodic_minus {n L : ℕ}
    (hn : 0 < n) (hL : 0 < L) (hper : TMinus₁^[L] n = n) :
    2 ^ L < 3 ^ oddCountMinus n L := by
  have haff := two_pow_mul_iterate_minus n L
  rw [hper] at haff
  have hcpos : 0 < oddCountMinus n L := by
    by_contra hc0
    have hc : oddCountMinus n L = 0 := by omega
    rw [numerMinus_eq_zero_of_oddCountMinus_eq_zero n L hc, hc] at haff
    simp only [pow_zero, one_mul, add_zero] at haff
    have h2 : 2 ≤ 2 ^ L := by
      have : 2 ^ 1 ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
      simpa using this
    nlinarith
  have hFpos := numerMinus_pos_of_oddCountMinus_pos n L hcpos
  have hlt : 2 ^ L * n < 3 ^ oddCountMinus n L * n := by omega
  exact lt_of_mul_lt_mul_right hlt (Nat.zero_le _)

/-- **Sign-Mirror Multiplier Dichotomy.** Any positive periodic point of `T₁` has `3 ^ c < 2 ^ L`, whereas
any positive periodic point of `TMinus₁` has `2 ^ L < 3 ^ c`. -/
theorem sign_mirror_multiplier_dichotomy :
    (∀ n L : ℕ, 0 < n → 0 < L → T₁^[L] n = n → 3 ^ oddCount n L < 2 ^ L) ∧
    (∀ n L : ℕ, 0 < n → 0 < L → TMinus₁^[L] n = n → 2 ^ L < 3 ^ oddCountMinus n L) :=
  ⟨fun _ _ => three_pow_lt_two_pow_of_periodic_plus,
   fun _ _ => two_pow_lt_three_pow_of_periodic_minus⟩

/-! ### Infinitely many non-convergent predecessors on `3n - 1` -/

lemma iterate_TMinus_mul_two_pow (c : ℕ) : ∀ t m : ℕ, t ≤ m → TMinus^[t] (c * 2 ^ m) = c * 2 ^ (m - t) := by
  intro t
  induction t with
  | zero => intro m _; simp
  | succ t ih =>
    intro m hm
    rw [Function.iterate_succ_apply]
    have hpar : (c * 2 ^ m) % 2 = 0 := by
      obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
      rw [pow_succ, ← mul_assoc]
      omega
    have hdiv : TMinus (c * 2 ^ m) = c * 2 ^ (m - 1) := by
      rw [TMinus, if_pos hpar]
      obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
      rw [pow_succ, ← mul_assoc, Nat.mul_div_cancel _ (by norm_num : 0 < 2)]
      simp
    rw [hdiv, ih (m - 1) (by omega)]
    have heq : m - 1 - t = m - (t + 1) := by omega
    rw [heq]

lemma mul_two_pow_not_reachesOne_minus {c : ℕ} (hc : 1 < c)
    (hno : ∀ k : ℕ, TMinus^[k] c ≠ 1) (m k : ℕ) :
    TMinus^[k] (c * 2 ^ m) ≠ 1 := by
  by_cases hkm : k ≤ m
  · rw [iterate_TMinus_mul_two_pow c k m hkm]
    have h1 : 1 ≤ 2 ^ (m - k) := Nat.one_le_pow _ 2 (by norm_num)
    nlinarith
  · have hk : k = (k - m) + m := by omega
    rw [hk, Function.iterate_add_apply,
      iterate_TMinus_mul_two_pow c m m le_rfl, Nat.sub_self, pow_zero, mul_one]
    exact hno (k - m)

/-- For every `m : ℕ`, `5 * 2 ^ m` enters the `5`-cycle and never reaches `1` under `TMinus`. -/
theorem five_mul_two_pow_not_reachesOne_minus (m k : ℕ) : TMinus^[k] (5 * 2 ^ m) ≠ 1 :=
  mul_two_pow_not_reachesOne_minus (by norm_num)
    (fun j h => TMinus_orbits_disjoint_1_5_17.1 0 j h.symm) m k

/-- For every `m : ℕ`, `17 * 2 ^ m` enters the `17`-cycle and never reaches `1` under `TMinus`. -/
theorem seventeen_mul_two_pow_not_reachesOne_minus (m k : ℕ) : TMinus^[k] (17 * 2 ^ m) ≠ 1 :=
  mul_two_pow_not_reachesOne_minus (by norm_num)
    (fun j h => TMinus_orbits_disjoint_1_5_17.2.1 0 j h.symm) m k

lemma mul_two_pow_injective {c : ℕ} (hc : 0 < c) : Function.Injective (fun m : ℕ => c * 2 ^ m) := by
  intro a b hab
  have hpow : (2 : ℕ) ^ a = 2 ^ b := Nat.eq_of_mul_eq_mul_left hc hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd hpow (ne_of_lt (Nat.pow_lt_pow_right (by norm_num) hlt))
  · exact absurd hpow (ne_of_gt (Nat.pow_lt_pow_right (by norm_num) hgt))

/-- Infinitely many positive integers reach `5` and never reach `1` under `TMinus`. -/
theorem infinite_nonconvergent_five_minus :
    Set.Infinite {n : ℕ | 0 < n ∧ (∃ k : ℕ, TMinus^[k] n = 5) ∧ ∀ k : ℕ, TMinus^[k] n ≠ 1} := by
  refine Set.infinite_of_injective_forall_mem (mul_two_pow_injective (by norm_num : 0 < 5)) fun m => ?_
  refine ⟨by positivity, ⟨m, ?_⟩, five_mul_two_pow_not_reachesOne_minus m⟩
  simpa using iterate_TMinus_mul_two_pow 5 m m le_rfl

/-- Infinitely many positive integers reach `17` and never reach `1` under `TMinus`. -/
theorem infinite_nonconvergent_seventeen_minus :
    Set.Infinite {n : ℕ | 0 < n ∧ (∃ k : ℕ, TMinus^[k] n = 17) ∧ ∀ k : ℕ, TMinus^[k] n ≠ 1} := by
  refine Set.infinite_of_injective_forall_mem (mul_two_pow_injective (by norm_num : 0 < 17)) fun m => ?_
  refine ⟨by positivity, ⟨m, ?_⟩, seventeen_mul_two_pow_not_reachesOne_minus m⟩
  simpa using iterate_TMinus_mul_two_pow 17 m m le_rfl

/-- Global convergence to `1` fails on `3n - 1`, even though `terrasEverett_minus` holds. -/
theorem not_conjecture_minus : ¬ (∀ n : ℕ, 0 < n → ∃ k : ℕ, TMinus^[k] n = 1) := by
  intro h
  obtain ⟨k, hk⟩ := h 5 (by norm_num)
  exact TMinus_orbits_disjoint_1_5_17.1 0 k hk.symm

/-- `NoNontrivialCycles` fails on `3n - 1` (`5` and `17` lie on nontrivial positive cycles outside `{1, 2}`). -/
theorem not_noNontrivialCycles_minus :
    ¬ (∀ n k : ℕ, 0 < n → 0 < k → TMinus^[k] n = n → n = 1 ∨ n = 2) := by
  intro h
  have h5 := h 5 5 (by norm_num) (by norm_num) cycles_TMinus_1_5_17.2.1
  omega

/-!
====================================================================================================
## Part 2 — The `5n + 1` Supercritical Drift & Cycle Filter (`TFive`, `TFive₁`)
====================================================================================================
-/

/-- The `5n + 1` map: `n / 2` for even `n`, `5n + 1` for odd `n`. -/
def TFive (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 5 * n + 1

/-- The shortcut `5n + 1` map: `n / 2` for even `n`, `(5n + 1) / 2` for odd `n`. -/
def TFive₁ (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (5 * n + 1) / 2

/-- Number of odd inputs among the first `L` shortcut steps of `TFive₁` from `n`. -/
def oddCountFive (n L : ℕ) : ℕ := ∑ i ∈ range L, TFive₁^[i] n % 2

/-- Additive numerator of `L` shortcut steps of `TFive₁` from `n`. -/
def numerFive (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 => 5 ^ (TFive₁^[L] n % 2) * numerFive n L + TFive₁^[L] n % 2 * 2 ^ L

@[simp] lemma oddCountFive_zero (n : ℕ) : oddCountFive n 0 = 0 := by simp [oddCountFive]

lemma oddCountFive_succ (n L : ℕ) :
    oddCountFive n (L + 1) = oddCountFive n L + TFive₁^[L] n % 2 := by
  simp [oddCountFive, sum_range_succ]

@[simp] lemma numerFive_zero (n : ℕ) : numerFive n 0 = 0 := rfl

lemma numerFive_succ (n L : ℕ) :
    numerFive n (L + 1) = 5 ^ (TFive₁^[L] n % 2) * numerFive n L + TFive₁^[L] n % 2 * 2 ^ L := rfl

lemma TFive₁_even {n : ℕ} (h : n % 2 = 0) : TFive₁ n = n / 2 := by simp [TFive₁, h]

lemma TFive₁_odd {n : ℕ} (h : n % 2 = 1) : TFive₁ n = (5 * n + 1) / 2 := by simp [TFive₁, h]

lemma exists_iterate_TFive_eq_TFive₁ (n : ℕ) : ∃ j > 0, TFive^[j] n = TFive₁ n := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · exact ⟨1, by norm_num, by simp [TFive, TFive₁, h]⟩
  · have h5 : (5 * n + 1) % 2 = 0 := by omega
    exact ⟨2, by norm_num, by simp [TFive, TFive₁, h, h5]⟩

lemma exists_iterate_TFive_eq_iterate_TFive₁ (k n : ℕ) :
    ∃ j ≥ k, TFive^[j] n = TFive₁^[k] n := by
  induction k with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ k ih =>
    obtain ⟨j, hj, e⟩ := ih
    obtain ⟨i, hi, e'⟩ := exists_iterate_TFive_eq_TFive₁ (TFive₁^[k] n)
    refine ⟨i + j, by omega, ?_⟩
    rw [Function.iterate_add_apply, e, e', Function.iterate_succ_apply']

/-- **Exact affine identity for `5n + 1`.** `2 ^ L * TFive₁^[L] n = 5 ^ oddCountFive n L * n + numerFive n L`. -/
theorem two_pow_mul_iterate_five (n L : ℕ) :
    2 ^ L * TFive₁^[L] n = 5 ^ oddCountFive n L * n + numerFive n L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Function.iterate_succ_apply', oddCountFive_succ, numerFive_succ]
    generalize TFive₁^[L] n = y at ih ⊢
    rcases Nat.mod_two_eq_zero_or_one y with h | h
    · have h2 : 2 * (y / 2) = y := by omega
      have h3 : 2 ^ (L + 1) * (y / 2) = 2 ^ L * y := by rw [pow_succ, mul_assoc, h2]
      rw [TFive₁_even h, h, h3, ih]
      ring
    · have h2 : 2 * ((5 * y + 1) / 2) = 5 * y + 1 := by omega
      have h3 : 2 ^ (L + 1) * ((5 * y + 1) / 2) = 5 * (2 ^ L * y) + 2 ^ L := by
        rw [pow_succ, mul_assoc, h2]; ring
      rw [TFive₁_odd h, h, h3, ih]
      ring

lemma oddCountFive_le (n L : ℕ) : oddCountFive n L ≤ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [oddCountFive_succ]
    have := Nat.mod_lt (TFive₁^[L] n) (by norm_num : 0 < 2)
    omega

/-! ### 2-adic parity-lift bijection, binomial generating function, and variance for `5n + 1` -/

lemma TFive₁_modEq_of_modEq_pow_succ {s x y : ℕ} (h : x ≡ y [MOD 2 ^ (s + 1)]) :
    TFive₁ x ≡ TFive₁ y [MOD 2 ^ s] := by
  have hpar : x % 2 = y % 2 :=
    Nat.ModEq.of_dvd (dvd_pow_self 2 (Nat.succ_ne_zero s)) h
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx
  · have hy : y % 2 = 0 := by omega
    have hx2 : 2 ∣ x := Nat.dvd_iff_mod_eq_zero.mpr hx
    have hy2 : 2 ∣ y := Nat.dvd_iff_mod_eq_zero.mpr hy
    have h' : 2 * (x / 2) ≡ 2 * (y / 2) [MOD 2 ^ (s + 1)] := by
      simpa [Nat.mul_div_cancel' hx2, Nat.mul_div_cancel' hy2] using h
    have hc := Nat.ModEq.cancel_left_div_gcd (m := 2 ^ (s + 1)) (c := 2) (by positivity) h'
    simpa [TFive₁, hx, hy, Nat.pow_succ] using hc
  · have hy : y % 2 = 1 := by omega
    have hx2 : 2 ∣ 5 * x + 1 := by apply Nat.dvd_iff_mod_eq_zero.mpr; omega
    have hy2 : 2 ∣ 5 * y + 1 := by apply Nat.dvd_iff_mod_eq_zero.mpr; omega
    have hlin : 5 * x + 1 ≡ 5 * y + 1 [MOD 2 ^ (s + 1)] := (h.mul_left 5).add_right 1
    have h' : 2 * ((5 * x + 1) / 2) ≡ 2 * ((5 * y + 1) / 2) [MOD 2 ^ (s + 1)] := by
      simpa [Nat.mul_div_cancel' hx2, Nat.mul_div_cancel' hy2] using hlin
    have hc := Nat.ModEq.cancel_left_div_gcd (m := 2 ^ (s + 1)) (c := 2) (by positivity) h'
    simpa [TFive₁, hx, hy, Nat.pow_succ] using hc

lemma iterate_TFive₁_modEq {r x y : ℕ} (h : x ≡ y [MOD 2 ^ r]) :
    ∀ i ≤ r, TFive₁^[i] x ≡ TFive₁^[i] y [MOD 2 ^ (r - i)] := by
  induction r generalizing x y with
  | zero =>
    intro i hi
    have hi0 : i = 0 := by omega
    subst i
    simpa using h
  | succ r ih =>
    intro i hi
    cases i with
    | zero => simpa using h
    | succ j =>
      have hj : j ≤ r := by omega
      have hind := ih (TFive₁_modEq_of_modEq_pow_succ h) j hj
      simpa [Function.iterate_succ_apply] using hind

lemma parity_five_eq_of_modEq {L x y : ℕ} (h : x ≡ y [MOD 2 ^ L]) (i : ℕ) (hi : i < L) :
    TFive₁^[i] x % 2 = TFive₁^[i] y % 2 := by
  have hiter := iterate_TFive₁_modEq h i hi.le
  have hdvd : 2 ∣ 2 ^ (L - i) := dvd_pow_self 2 (by omega)
  exact Nat.ModEq.of_dvd hdvd hiter

lemma count_numer_five_congr {x y : ℕ} (L : ℕ)
    (h : ∀ i < L, TFive₁^[i] x % 2 = TFive₁^[i] y % 2) :
    oddCountFive x L = oddCountFive y L ∧ numerFive x L = numerFive y L := by
  induction L with
  | zero => simp
  | succ L ih =>
    obtain ⟨h1, h2⟩ := ih (fun i hi => h i (by omega))
    have hL := h L (by omega)
    exact ⟨by rw [oddCountFive_succ, oddCountFive_succ, h1, hL],
      by rw [numerFive_succ, numerFive_succ, h2, hL]⟩

theorem oddCountFive_eq_of_modEq {L x y : ℕ} (h : x ≡ y [MOD 2 ^ L]) :
    oddCountFive x L = oddCountFive y L :=
  (count_numer_five_congr L (parity_five_eq_of_modEq h)).1

theorem numerFive_eq_of_modEq {L x y : ℕ} (h : x ≡ y [MOD 2 ^ L]) :
    numerFive x L = numerFive y L :=
  (count_numer_five_congr L (parity_five_eq_of_modEq h)).2

/-- Translation by `2 ^ L * q` under `TFive₁`. -/
theorem iterate_TFive₁_add_two_pow_mul (u q L : ℕ) :
    TFive₁^[L] (u + 2 ^ L * q) = TFive₁^[L] u + 5 ^ oddCountFive u L * q := by
  have hmod : u + 2 ^ L * q ≡ u [MOD 2 ^ L] := by unfold Nat.ModEq; simp
  have h1 := two_pow_mul_iterate_five (u + 2 ^ L * q) L
  rw [oddCountFive_eq_of_modEq hmod, numerFive_eq_of_modEq hmod] at h1
  have h2 := two_pow_mul_iterate_five u L
  have h3 : 2 ^ L * TFive₁^[L] (u + 2 ^ L * q) = 2 ^ L * (TFive₁^[L] u + 5 ^ oddCountFive u L * q) := by
    rw [h1, mul_add (2 ^ L), h2]; ring
  exact Nat.eq_of_mul_eq_mul_left (by positivity) h3

/-- **2-adic Parity-Lift Bijection for `5n + 1`.** Lifts `r` and `r + 2 ^ k` have opposite parities at step `k`
for ALL `r : ℕ`. -/
theorem parity_add_two_pow_five (k r : ℕ) :
    TFive₁^[k] (r + 2 ^ k) % 2 = 1 - TFive₁^[k] r % 2 := by
  have h := iterate_TFive₁_add_two_pow_mul r 1 k
  simp only [mul_one] at h
  have h5 : 5 ^ oddCountFive r k % 2 = 1 := by simp [Nat.pow_mod]
  rw [h]
  omega

lemma sum_oddCountFive_succ {M : Type*} [AddCommMonoid M] (k : ℕ) (Φ : ℕ → M) :
    ∑ u ∈ range (2 ^ (k + 1)), Φ (oddCountFive u (k + 1)) =
      ∑ r ∈ range (2 ^ k), (Φ (oddCountFive r k) + Φ (oddCountFive r k + 1)) := by
  have e : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  rw [e, sum_range_add, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  have hmod : 2 ^ k + r ≡ r [MOD 2 ^ k] := by unfold Nat.ModEq; simp
  have hc : oddCountFive (2 ^ k + r) k = oddCountFive r k := oddCountFive_eq_of_modEq hmod
  have hp := parity_add_two_pow_five k r
  rw [Nat.add_comm r (2 ^ k)] at hp
  rw [oddCountFive_succ, oddCountFive_succ, hc, hp]
  rcases Nat.mod_two_eq_zero_or_one (TFive₁^[k] r) with h | h
  · rw [h, Nat.sub_zero, Nat.add_zero]
  · rw [h, Nat.sub_self, Nat.add_zero]
    exact add_comm _ _

/-- **Binomial generating function for `5n + 1`.** Identical to `3n + 1`: finite 2-adic parity statistics
cannot distinguish `5n + 1` from `3n + 1`. -/
theorem sum_weight_five (a b k : ℕ) :
    ∑ r ∈ range (2 ^ k), a ^ oddCountFive r k * b ^ (k - oddCountFive r k) = (a + b) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_oddCountFive_succ k (fun c => a ^ c * b ^ (k + 1 - c)), pow_succ, ← ih, sum_mul]
    refine sum_congr rfl fun r _ => ?_
    have hc := oddCountFive_le r k
    have e1 : k + 1 - oddCountFive r k = (k - oddCountFive r k) + 1 := by omega
    have e2 : k + 1 - (oddCountFive r k + 1) = k - oddCountFive r k := by omega
    rw [e1, e2, pow_succ, pow_succ]
    ring

/-- **Exact variance of `oddCountFive`.** `∑ (2 c - k) ^ 2 = k * 2 ^ k`. -/
theorem sum_sq_oddCountFive (k : ℕ) :
    ∑ r ∈ range (2 ^ k), (2 * (oddCountFive r k : ℤ) - (k : ℤ)) ^ 2 = (k : ℤ) * 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_oddCountFive_succ k (fun c => (2 * (c : ℤ) - ((k + 1 : ℕ) : ℤ)) ^ 2)]
    have hpair : ∀ r ∈ range (2 ^ k),
        (2 * (oddCountFive r k : ℤ) - ((k + 1 : ℕ) : ℤ)) ^ 2
          + (2 * ((oddCountFive r k + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)) ^ 2
        = 2 * (2 * (oddCountFive r k : ℤ) - (k : ℤ)) ^ 2 + 2 := by
      intro r _; push_cast; ring
    rw [sum_congr rfl hpair, sum_add_distrib, ← mul_sum, ih]
    simp only [sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring

/-! ### Nontrivial positive cycles of `5n + 1` (`1`, `13`, `17`) -/

/-- Cycle of `TFive₁` at `1` (`1 → 3 → 8 → 4 → 2 → 1`, period `5`, odd count `2`, `5 ^ 2 = 25 < 32 = 2 ^ 5`). -/
theorem cycle_TFive₁_one : TFive₁^[5] 1 = 1 ∧ oddCountFive 1 5 = 2 ∧ 5 ^ 2 < 2 ^ 5 := by
  decide +kernel

/-- Nontrivial cycle of `TFive₁` at `13` (`13 → 33 → 83 → 208 → 104 → 52 → 26 → 13`,
period `7`, odd count `3`, `5 ^ 3 = 125 < 128 = 2 ^ 7`). -/
theorem cycle_TFive₁_thirteen : TFive₁^[7] 13 = 13 ∧ oddCountFive 13 7 = 3 ∧ 5 ^ 3 < 2 ^ 7 := by
  decide +kernel

/-- Nontrivial cycle of `TFive₁` at `17` (`17 → 43 → 108 → 54 → 27 → 68 → 34 → 17`,
period `7`, odd count `3`, `5 ^ 3 = 125 < 128 = 2 ^ 7`). -/
theorem cycle_TFive₁_seventeen : TFive₁^[7] 17 = 17 ∧ oddCountFive 17 7 = 3 ∧ 5 ^ 3 < 2 ^ 7 := by
  decide +kernel

/-- Exact `TFive`-periods of `1` (period `7`), `13` (period `10`), and `17` (period `10`). -/
theorem cycles_TFive_1_13_17 :
    TFive^[7] 1 = 1 ∧ TFive^[10] 13 = 13 ∧ TFive^[10] 17 = 17 := by
  decide +kernel

/-- `{1, 13, 17}` lie on pairwise disjoint `TFive₁`-orbits. -/
theorem TFive₁_orbits_disjoint_1_13_17 :
    (∀ a b : ℕ, TFive₁^[a] 1 ≠ TFive₁^[b] 13) ∧
    (∀ a b : ℕ, TFive₁^[a] 1 ≠ TFive₁^[b] 17) ∧
    (∀ a b : ℕ, TFive₁^[a] 13 ≠ TFive₁^[b] 17) := by
  refine ⟨?_, ?_, ?_⟩
  · exact iterate_ne_of_disjoint_orbits (by norm_num : 0 < 5) (by norm_num : 0 < 7)
      cycle_TFive₁_one.1 cycle_TFive₁_thirteen.1 (by decide +kernel)
  · exact iterate_ne_of_disjoint_orbits (by norm_num : 0 < 5) (by norm_num : 0 < 7)
      cycle_TFive₁_one.1 cycle_TFive₁_seventeen.1 (by decide +kernel)
  · exact iterate_ne_of_disjoint_orbits (by norm_num : 0 < 7) (by norm_num : 0 < 7)
      cycle_TFive₁_thirteen.1 cycle_TFive₁_seventeen.1 (by decide +kernel)

/-- `{1, 13, 17}` lie on pairwise disjoint `TFive`-orbits. -/
theorem TFive_orbits_disjoint_1_13_17 :
    (∀ a b : ℕ, TFive^[a] 1 ≠ TFive^[b] 13) ∧
    (∀ a b : ℕ, TFive^[a] 1 ≠ TFive^[b] 17) ∧
    (∀ a b : ℕ, TFive^[a] 13 ≠ TFive^[b] 17) := by
  refine ⟨?_, ?_, ?_⟩
  · exact iterate_ne_of_disjoint_orbits (by norm_num : 0 < 7) (by norm_num : 0 < 10)
      cycles_TFive_1_13_17.1 cycles_TFive_1_13_17.2.1 (by decide +kernel)
  · exact iterate_ne_of_disjoint_orbits (by norm_num : 0 < 7) (by norm_num : 0 < 10)
      cycles_TFive_1_13_17.1 cycles_TFive_1_13_17.2.2 (by decide +kernel)
  · exact iterate_ne_of_disjoint_orbits (by norm_num : 0 < 10) (by norm_num : 0 < 10)
      cycles_TFive_1_13_17.2.1 cycles_TFive_1_13_17.2.2 (by decide +kernel)

lemma iterate_TFive_mul_two_pow (c : ℕ) : ∀ t m : ℕ, t ≤ m → TFive^[t] (c * 2 ^ m) = c * 2 ^ (m - t) := by
  intro t
  induction t with
  | zero => intro m _; simp
  | succ t ih =>
    intro m hm
    rw [Function.iterate_succ_apply]
    have hpar : (c * 2 ^ m) % 2 = 0 := by
      obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
      rw [pow_succ, ← mul_assoc]
      omega
    have hdiv : TFive (c * 2 ^ m) = c * 2 ^ (m - 1) := by
      rw [TFive, if_pos hpar]
      obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
      rw [pow_succ, ← mul_assoc, Nat.mul_div_cancel _ (by norm_num : 0 < 2)]
      simp
    rw [hdiv, ih (m - 1) (by omega)]
    have heq : m - 1 - t = m - (t + 1) := by omega
    rw [heq]

/-- For every `m : ℕ`, `13 * 2 ^ m` enters the `13`-cycle and never reaches `1` under `TFive`. -/
theorem thirteen_mul_two_pow_not_reachesOne_five (m k : ℕ) : TFive^[k] (13 * 2 ^ m) ≠ 1 := by
  by_cases hkm : k ≤ m
  · rw [iterate_TFive_mul_two_pow 13 k m hkm]
    have h1 : 1 ≤ 2 ^ (m - k) := Nat.one_le_pow _ 2 (by norm_num)
    nlinarith
  · have hk : k = (k - m) + m := by omega
    rw [hk, Function.iterate_add_apply,
      iterate_TFive_mul_two_pow 13 m m le_rfl, Nat.sub_self, pow_zero, mul_one]
    exact fun h => TFive_orbits_disjoint_1_13_17.1 0 (k - m) h.symm

/-- For every `m : ℕ`, `17 * 2 ^ m` enters the `17`-cycle and never reaches `1` under `TFive`. -/
theorem seventeen_mul_two_pow_not_reachesOne_five (m k : ℕ) : TFive^[k] (17 * 2 ^ m) ≠ 1 := by
  by_cases hkm : k ≤ m
  · rw [iterate_TFive_mul_two_pow 17 k m hkm]
    have h1 : 1 ≤ 2 ^ (m - k) := Nat.one_le_pow _ 2 (by norm_num)
    nlinarith
  · have hk : k = (k - m) + m := by omega
    rw [hk, Function.iterate_add_apply,
      iterate_TFive_mul_two_pow 17 m m le_rfl, Nat.sub_self, pow_zero, mul_one]
    exact fun h => TFive_orbits_disjoint_1_13_17.2.1 0 (k - m) h.symm

/-- Infinitely many positive integers enter the `13`-cycle and never reach `1` under `TFive`. -/
theorem infinite_nonconvergent_thirteen_five :
    Set.Infinite {n : ℕ | 0 < n ∧ (∃ k : ℕ, TFive^[k] n = 13) ∧ ∀ k : ℕ, TFive^[k] n ≠ 1} := by
  refine Set.infinite_of_injective_forall_mem (mul_two_pow_injective (by norm_num : 0 < 13)) fun m => ?_
  refine ⟨by positivity, ⟨m, ?_⟩, thirteen_mul_two_pow_not_reachesOne_five m⟩
  simpa using iterate_TFive_mul_two_pow 13 m m le_rfl

/-- Infinitely many positive integers enter the `17`-cycle and never reach `1` under `TFive`. -/
theorem infinite_nonconvergent_seventeen_five :
    Set.Infinite {n : ℕ | 0 < n ∧ (∃ k : ℕ, TFive^[k] n = 17) ∧ ∀ k : ℕ, TFive^[k] n ≠ 1} := by
  refine Set.infinite_of_injective_forall_mem (mul_two_pow_injective (by norm_num : 0 < 17)) fun m => ?_
  refine ⟨by positivity, ⟨m, ?_⟩, seventeen_mul_two_pow_not_reachesOne_five m⟩
  simpa using iterate_TFive_mul_two_pow 17 m m le_rfl

theorem not_conjecture_five : ¬ (∀ n : ℕ, 0 < n → ∃ k : ℕ, TFive^[k] n = 1) := by
  intro h
  obtain ⟨k, hk⟩ := h 13 (by norm_num)
  exact TFive_orbits_disjoint_1_13_17.1 0 k hk.symm

/-- `NoNontrivialCycles` fails on `5n + 1` (`13` and `17` lie on nontrivial positive cycles outside `{1, 2}`). -/
theorem not_noNontrivialCycles_five :
    ¬ (∀ n k : ℕ, 0 < n → 0 < k → TFive^[k] n = n → n = 1 ∨ n = 2) := by
  intro h
  have h13 := h 13 10 (by norm_num) (by norm_num) cycles_TFive_1_13_17.2.1
  omega

/-! ### Anti-Terras Supercritical Expansion Theorem for `5n + 1` -/

/-- Because `5 ^ 9 = 1953125 > 1048576 = 2 ^ 20` (`9 / 20 = 0.45 < 1 / 2`), any step count `k > 0` and odd count `c`
with `20 * c ≥ 9 * k + 20` forces `5 * 2 ^ k < 5 ^ c`. -/
theorem five_mul_two_pow_lt_five_pow {k c : ℕ} (hk : 0 < k) (h : 9 * k + 20 ≤ 20 * c) :
    5 * 2 ^ k < 5 ^ c := by
  by_contra hcon
  have hle : 5 ^ c ≤ 5 * 2 ^ k := not_lt.mp hcon
  have h1 : (5 ^ c) ^ 20 ≤ (5 * 2 ^ k) ^ 20 := Nat.pow_le_pow_left hle 20
  have e1 : (5 ^ c) ^ 20 = 5 ^ (20 * c) := by rw [← pow_mul, mul_comm]
  have e2 : (5 * 2 ^ k) ^ 20 = 5 ^ 20 * (2 ^ 20) ^ k := by
    rw [mul_pow, ← pow_mul, mul_comm k 20, pow_mul]
  have h2 : 5 ^ (9 * k + 20) ≤ 5 ^ (20 * c) := Nat.pow_le_pow_right (by norm_num) h
  have e3 : 5 ^ (9 * k + 20) = 5 ^ 20 * (5 ^ 9) ^ k := by
    rw [Nat.add_comm, pow_add, pow_mul]
  have hlt : (2 ^ 20 : ℕ) ^ k < (5 ^ 9) ^ k :=
    Nat.pow_lt_pow_left (by norm_num : (2 : ℕ) ^ 20 < 5 ^ 9) (by omega)
  have hmul : 5 ^ 20 * (2 ^ 20) ^ k < 5 ^ 20 * (5 ^ 9) ^ k :=
    (Nat.mul_lt_mul_left (by positivity)).mpr hlt
  rw [e1, e2] at h1
  rw [e3] at h2
  exact absurd (lt_of_le_of_lt (h2.trans h1) hmul) (lt_irrefl _)

/-- Furthermore, `(5 ^ 9) ^ 23 = 5 ^ 207 > 2 ^ 480 = 2 ^ 20 * (2 ^ 20) ^ 23`, so every block of `23` steps
with `20 * c ≥ 9 * k` contributes at least another factor of `2` to `5 ^ c / 2 ^ k`. -/
lemma two_pow_mul_two_pow_le_five_pow {d k c : ℕ} (hk : 23 * d ≤ k) (hc : 9 * k ≤ 20 * c) :
    2 ^ d * 2 ^ k ≤ 5 ^ c := by
  have hbase : (2 : ℕ) ^ 20 * (2 ^ 20) ^ 23 ≤ (5 ^ 9) ^ 23 := by decide +kernel
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 : (2 ^ d * 2 ^ (23 * d + r)) ^ 20 ≤ (5 ^ c) ^ 20 := by
    calc (2 ^ d * 2 ^ (23 * d + r)) ^ 20
        = 2 ^ ((d + (23 * d + r)) * 20) := by
            rw [← pow_add, ← pow_mul]
      _ = (2 ^ 20 * (2 ^ 20) ^ 23) ^ d * (2 ^ 20) ^ r := by
            rw [← pow_mul 2 20 23, ← pow_add 2 20 (20 * 23), ← pow_mul, ← pow_mul 2 20 r, ← pow_add]
            congr 1
            ring
      _ ≤ ((5 ^ 9) ^ 23) ^ d * (5 ^ 9) ^ r := by
            apply Nat.mul_le_mul
            · exact Nat.pow_le_pow_left hbase d
            · exact Nat.pow_le_pow_left (by norm_num : (2 : ℕ) ^ 20 ≤ 5 ^ 9) r
      _ = 5 ^ (9 * (23 * d + r)) := by
            rw [← pow_mul, ← pow_add, ← pow_mul]
      _ ≤ 5 ^ (20 * c) := Nat.pow_le_pow_right (by norm_num) hc
      _ = (5 ^ c) ^ 20 := by rw [← pow_mul, mul_comm]
  exact (Nat.pow_le_pow_iff_left (by norm_num : 20 ≠ 0)).mp h1

/-- **Chebyshev bound for `5n + 1`.** Fewer than `100 * 2 ^ k / k` residues below `2 ^ k` have
`20 * oddCountFive r k < 9 * k` (since `c / k < 9 / 20` deviates from `1 / 2` by `> 1 / 20`, i.e.
`|2 c - k| > k / 10`). -/
theorem card_few_odds_five_mul_le (k : ℕ) :
    ((range (2 ^ k)).filter (fun r => 20 * oddCountFive r k < 9 * k)).card * k ≤ 100 * 2 ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hkpos : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  have h1 : ∀ r ∈ (range (2 ^ k)).filter (fun r => 20 * oddCountFive r k < 9 * k),
      (k : ℤ) ^ 2 ≤ 100 * (2 * (oddCountFive r k : ℤ) - (k : ℤ)) ^ 2 := by
    intro r hr
    have hlt : 20 * (oddCountFive r k : ℤ) < 9 * (k : ℤ) := by exact_mod_cast (mem_filter.mp hr).2
    have hx : (k : ℤ) ≤ 10 * ((k : ℤ) - 2 * (oddCountFive r k : ℤ)) := by linarith
    have hsq := mul_le_mul hx hx hkpos.le (by linarith)
    calc (k : ℤ) ^ 2 = (k : ℤ) * (k : ℤ) := by ring
      _ ≤ 10 * ((k : ℤ) - 2 * (oddCountFive r k : ℤ)) *
            (10 * ((k : ℤ) - 2 * (oddCountFive r k : ℤ))) := hsq
      _ = 100 * (2 * (oddCountFive r k : ℤ) - (k : ℤ)) ^ 2 := by ring
  have h2 : (((range (2 ^ k)).filter (fun r => 20 * oddCountFive r k < 9 * k)).card : ℤ) * (k : ℤ) ^ 2
      ≤ 100 * ((k : ℤ) * 2 ^ k) := by
    calc (((range (2 ^ k)).filter (fun r => 20 * oddCountFive r k < 9 * k)).card : ℤ) * (k : ℤ) ^ 2
        = ∑ _r ∈ (range (2 ^ k)).filter (fun r => 20 * oddCountFive r k < 9 * k), (k : ℤ) ^ 2 := by
            rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ (range (2 ^ k)).filter (fun r => 20 * oddCountFive r k < 9 * k),
            100 * (2 * (oddCountFive r k : ℤ) - (k : ℤ)) ^ 2 := sum_le_sum h1
      _ ≤ ∑ r ∈ range (2 ^ k), 100 * (2 * (oddCountFive r k : ℤ) - (k : ℤ)) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ = 100 * ((k : ℤ) * 2 ^ k) := by rw [← mul_sum, sum_sq_oddCountFive]
  have h3 : (((range (2 ^ k)).filter (fun r => 20 * oddCountFive r k < 9 * k)).card : ℤ) * (k : ℤ) * (k : ℤ)
      ≤ 100 * 2 ^ k * (k : ℤ) := by nlinarith [h2]
  exact_mod_cast le_of_mul_le_mul_right h3 hkpos

lemma lt_two_pow_self (m : ℕ) : m < 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ]
    omega

/-- **Anti-Terras Supercritical Expansion Theorem for shortcut `5n + 1`.**
For EVERY multiplier `M : ℕ`, the set of `n` whose `TFive₁`-orbit exceeds `M * n` has natural density `1`. -/
theorem antiTerras_five_shortcut (M : ℕ) :
    open Classical in NaturalDensityOne (fun n : ℕ => ∃ k : ℕ, M * n < TFive₁^[k] n) := by
  classical
  let K₀ : ℕ := 23 * (M + 1)
  apply naturalDensityOne_of_residues_const (max 100 K₀)
  intro k hk
  by_cases hk0 : k < K₀
  · refine ⟨range (2 ^ k), 1, ?_, ?_⟩
    · rw [card_range]
      calc 2 ^ k * k = k * 2 ^ k := Nat.mul_comm _ _
        _ ≤ K₀ * 2 ^ k := Nat.mul_le_mul_right _ hk0.le
        _ ≤ max 100 K₀ * 2 ^ k := Nat.mul_le_mul_right _ (le_max_right _ _)
    · intro n _ hnot
      exact absurd (mem_range.mpr (Nat.mod_lt n (by positivity))) hnot
  · have hKle : 23 * (M + 1) ≤ k := not_lt.mp hk0
    refine ⟨(range (2 ^ k)).filter (fun r => 20 * oddCountFive r k < 9 * k), 1, ?_, ?_⟩
    · exact le_trans (card_few_odds_five_mul_le k)
        (Nat.mul_le_mul_right _ (le_max_left 100 K₀))
    · intro n hn hnot
      have hmodlt : n % 2 ^ k < 2 ^ k := Nat.mod_lt n (by positivity)
      have hgood : 9 * k ≤ 20 * oddCountFive (n % 2 ^ k) k := by
        by_contra hcon
        exact hnot (mem_filter.mpr ⟨mem_range.mpr hmodlt, not_le.mp hcon⟩)
      have hmod : n % 2 ^ k ≡ n [MOD 2 ^ k] := Nat.mod_modEq _ _
      rw [oddCountFive_eq_of_modEq hmod] at hgood
      have hexp : 2 ^ (M + 1) * 2 ^ k ≤ 5 ^ oddCountFive n k :=
        two_pow_mul_two_pow_le_five_pow hKle hgood
      have hMle : M + 1 ≤ 2 ^ (M + 1) := (lt_two_pow_self (M + 1)).le
      have haff := two_pow_mul_iterate_five n k
      have hmul : 2 ^ k * (M * n) < 2 ^ k * TFive₁^[k] n := by
        calc 2 ^ k * (M * n)
            < 2 ^ k * ((M + 1) * n) := by
              have : M * n < (M + 1) * n := (Nat.mul_lt_mul_right hn).mpr (Nat.lt_succ_self M)
              exact (Nat.mul_lt_mul_left (by positivity)).mpr this
          _ = ((M + 1) * 2 ^ k) * n := by ring
          _ ≤ (2 ^ (M + 1) * 2 ^ k) * n :=
              Nat.mul_le_mul_right n (Nat.mul_le_mul_right (2 ^ k) hMle)
          _ ≤ 5 ^ oddCountFive n k * n := Nat.mul_le_mul_right n hexp
          _ ≤ 5 ^ oddCountFive n k * n + numerFive n k := Nat.le_add_right _ _
          _ = 2 ^ k * TFive₁^[k] n := haff.symm
      exact ⟨k, lt_of_mul_lt_mul_left hmul (Nat.zero_le _)⟩

/-- **Anti-Terras Supercritical Expansion Theorem for `5n + 1`.**
For EVERY multiplier `M : ℕ`, almost every integer (natural density `1`) reaches an iterate `TFive^[k] n > M * n`. -/
theorem antiTerras_five (M : ℕ) :
    open Classical in NaturalDensityOne (fun n : ℕ => ∃ k : ℕ, M * n < TFive^[k] n) := by
  classical
  let K₀ : ℕ := 23 * (M + 1)
  apply naturalDensityOne_of_residues_const (max 100 K₀)
  intro k hk
  by_cases hk0 : k < K₀
  · refine ⟨range (2 ^ k), 1, ?_, ?_⟩
    · rw [card_range]
      calc 2 ^ k * k = k * 2 ^ k := Nat.mul_comm _ _
        _ ≤ K₀ * 2 ^ k := Nat.mul_le_mul_right _ hk0.le
        _ ≤ max 100 K₀ * 2 ^ k := Nat.mul_le_mul_right _ (le_max_right _ _)
    · intro n _ hnot
      exact absurd (mem_range.mpr (Nat.mod_lt n (by positivity))) hnot
  · have hKle : 23 * (M + 1) ≤ k := not_lt.mp hk0
    refine ⟨(range (2 ^ k)).filter (fun r => 20 * oddCountFive r k < 9 * k), 1, ?_, ?_⟩
    · exact le_trans (card_few_odds_five_mul_le k)
        (Nat.mul_le_mul_right _ (le_max_left 100 K₀))
    · intro n hn hnot
      have hmodlt : n % 2 ^ k < 2 ^ k := Nat.mod_lt n (by positivity)
      have hgood : 9 * k ≤ 20 * oddCountFive (n % 2 ^ k) k := by
        by_contra hcon
        exact hnot (mem_filter.mpr ⟨mem_range.mpr hmodlt, not_le.mp hcon⟩)
      have hmod : n % 2 ^ k ≡ n [MOD 2 ^ k] := Nat.mod_modEq _ _
      rw [oddCountFive_eq_of_modEq hmod] at hgood
      have hexp : 2 ^ (M + 1) * 2 ^ k ≤ 5 ^ oddCountFive n k :=
        two_pow_mul_two_pow_le_five_pow hKle hgood
      have hMle : M + 1 ≤ 2 ^ (M + 1) := (lt_two_pow_self (M + 1)).le
      have haff := two_pow_mul_iterate_five n k
      have hmul : 2 ^ k * (M * n) < 2 ^ k * TFive₁^[k] n := by
        calc 2 ^ k * (M * n)
            < 2 ^ k * ((M + 1) * n) := by
              have : M * n < (M + 1) * n := (Nat.mul_lt_mul_right hn).mpr (Nat.lt_succ_self M)
              exact (Nat.mul_lt_mul_left (by positivity)).mpr this
          _ = ((M + 1) * 2 ^ k) * n := by ring
          _ ≤ (2 ^ (M + 1) * 2 ^ k) * n :=
              Nat.mul_le_mul_right n (Nat.mul_le_mul_right (2 ^ k) hMle)
          _ ≤ 5 ^ oddCountFive n k * n := Nat.mul_le_mul_right n hexp
          _ ≤ 5 ^ oddCountFive n k * n + numerFive n k := Nat.le_add_right _ _
          _ = 2 ^ k * TFive₁^[k] n := haff.symm
      have hlt₁ : M * n < TFive₁^[k] n := lt_of_mul_lt_mul_left hmul (Nat.zero_le _)
      obtain ⟨j, _, hjeq⟩ := exists_iterate_TFive_eq_iterate_TFive₁ k n
      exact ⟨j, by rwa [hjeq]⟩

/-!
====================================================================================================
## Part 3 — Formalization of `W1705` §1 Infinite Matched-Endpoint Descending Pair (`∀ N ≥ 4`)
====================================================================================================
-/

/-- `2`-adic valuation of `2 ^ q * z` when `z` is odd. -/
lemma padicValNat_two_pow_mul_odd (q z : ℕ) (hz : z % 2 = 1) :
    padicValNat 2 (2 ^ q * z) = q := by
  rw [padicValNat_base_pow_mul (by norm_num) (by omega)]
  have h0 : padicValNat 2 z = 0 :=
    congrArg Prod.fst (Nat.maxPowDvdDiv_of_not_dvd (p := 2) (n := z) (by omega))
  omega

/-- Pure halving run under `T₁`: `m` steps from `2 ^ m * z` reach `z` with `0` odd steps and `0` numerator. -/
lemma even_run_T₁ (m z : ℕ) :
    T₁^[m] (2 ^ m * z) = z ∧ oddCount (2 ^ m * z) m = 0 ∧ numer (2 ^ m * z) m = 0 ∧
      ∀ t < m, T₁^[t] (2 ^ m * z) % 2 = 0 := by
  induction m with
  | zero =>
    refine ⟨by simp, oddCount_zero _, numer_zero _, ?_⟩
    intro t ht; omega
  | succ m ih =>
    have hev : (2 ^ (m + 1) * z) % 2 = 0 := by
      rw [pow_succ, mul_comm (2 ^ m) 2, mul_assoc]; omega
    have hstep : T₁ (2 ^ (m + 1) * z) = 2 ^ m * z := by
      rw [T₁_even hev, pow_succ, mul_comm (2 ^ m) 2, mul_assoc,
        Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    obtain ⟨hT, hc, hF, hall⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply, hstep, hT]
    · rw [oddCount_succ_left, hev, hstep, hc]
    · rw [numer_succ_left, hev, hstep, hF]; simp
    · intro t ht
      cases t with
      | zero => simpa using hev
      | succ t' =>
        rw [Function.iterate_succ_apply, hstep]
        exact hall t' (by omega)

/-- For odd `q`, `2 ^ q % 3 = 2`. -/
lemma two_pow_odd_mod_three {q : ℕ} (hq : q % 2 = 1) : 2 ^ q % 3 = 2 := by
  have hk : ∀ k : ℕ, 2 ^ (2 * k + 1) % 3 = 2 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      have e : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [e, pow_add]
      omega
  have hq' : q = 2 * (q / 2) + 1 := by omega
  rw [hq']
  exact hk (q / 2)

/-- Backward Syracuse step with 2-adic valuation `q`: `z ↦ (2 ^ q * z - 1) / 3`. -/
def backSyracuse (q z : ℕ) : ℕ := (2 ^ q * z - 1) / 3

/-- One backward Syracuse step with odd `q` from an odd `z ≡ 2 (mod 3)` produces an odd `x` satisfying
`3 * x + 1 = 2 ^ q * z`, `T₁^[q] x = z`, `oddCount x q = 1`, `numer x q = 1`,
`padicValNat 2 (3 * x + 1) = q`, and `syracuse x = z`. -/
lemma backSyracuse_step {q z : ℕ} (hq : q % 2 = 1) (hz2 : z % 2 = 1) (hz3 : z % 3 = 2) :
    let x := backSyracuse q z
    3 * x + 1 = 2 ^ q * z ∧
    x % 2 = 1 ∧
    T₁^[q] x = z ∧
    oddCount x q = 1 ∧
    numer x q = 1 ∧
    padicValNat 2 (3 * x + 1) = q ∧
    syracuse x = z ∧
    ∀ t < q, T₁^[t] x % 2 = 1 → t = 0 := by
  intro x
  have hqpos : 1 ≤ q := by omega
  have h2mod3 : 2 ^ q % 3 = 2 := two_pow_odd_mod_three hq
  have hmul3 : (2 ^ q * z) % 3 = 1 := by
    rw [Nat.mul_mod, h2mod3, hz3]
  have hmulpos : 1 ≤ 2 ^ q * z := by
    have : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by norm_num)
    have : 1 ≤ z := by omega
    nlinarith
  have hx_eq : 3 * x + 1 = 2 ^ q * z := by
    dsimp [x, backSyracuse]
    omega
  have hx_odd : x % 2 = 1 := by
    have hev : (2 ^ q * z) % 2 = 0 := by
      obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
      rw [pow_succ, mul_comm (2 ^ m) 2, mul_assoc]
      omega
    omega
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  have hT1x : T₁ x = 2 ^ m * z := by
    rw [T₁_odd hx_odd, hx_eq, pow_succ, mul_comm (2 ^ m) 2, mul_assoc,
      Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  obtain ⟨hTm, hcm, hFm, hallm⟩ := even_run_T₁ m z
  have hTq : T₁^[m + 1] x = z := by
    rw [Function.iterate_succ_apply, hT1x, hTm]
  have hcq : oddCount x (m + 1) = 1 := by
    rw [oddCount_succ_left, hx_odd, hT1x, hcm]
  have hFq : numer x (m + 1) = 1 := by
    rw [numer_succ_left, hx_odd, hT1x, hcm, hFm]; simp
  have hpadic : padicValNat 2 (3 * x + 1) = m + 1 := by
    rw [hx_eq]
    exact padicValNat_two_pow_mul_odd (m + 1) z hz2
  have hsyr : syracuse x = z := by
    unfold syracuse
    rw [hpadic, hx_eq, Nat.mul_div_cancel_left z (by positivity : 0 < 2 ^ (m + 1))]
  refine ⟨hx_eq, hx_odd, hTq, hcq, hFq, hpadic, hsyr, ?_⟩
  intro t ht htodd
  cases t with
  | zero => rfl
  | succ t' =>
    rw [Function.iterate_succ_apply, hT1x] at htodd
    have := hallm t' (by omega)
    omega

/-- Backward Syracuse fold along a forward valuation list `qs = [q₁, …, q_N]` ending at `y`. -/
def backPath : List ℕ → ℕ → ℕ
  | [], y => y
  | q :: qs, y => backSyracuse q (backPath qs y)

@[simp] lemma backPath_nil (y : ℕ) : backPath [] y = y := rfl

@[simp] lemma backPath_cons (q : ℕ) (qs : List ℕ) (y : ℕ) :
    backPath (q :: qs) y = backSyracuse q (backPath qs y) := rfl

/-- Predicate asserting that `qs` is a valid list of odd 2-adic valuations keeping every odd site `≡ 2 (mod 3)`. -/
def ValidMiddlePath : List ℕ → ℕ → Prop
  | [], y => y % 2 = 1 ∧ y % 3 = 2
  | q :: qs, y => q % 2 = 1 ∧ ValidMiddlePath qs y ∧ (backPath (q :: qs) y) % 3 = 2

/-- **Master invariant for `ValidMiddlePath`.** Every valid backward middle path of length `N` and valuation sum `E`
produces an odd start `x = backPath qs y` reaching `y` in `E` shortcut steps (`N` Syracuse steps) with
`oddCount x E = N`, all `N` Syracuse odd sites `≡ 2 (mod 3)`, and exact numerator recurrence. -/
lemma backPath_spec (qs : List ℕ) (y : ℕ) (hv : ValidMiddlePath qs y) :
    let x := backPath qs y
    x % 2 = 1 ∧
    x % 3 = 2 ∧
    T₁^[qs.sum] x = y ∧
    oddCount x qs.sum = qs.length ∧
    syracuse^[qs.length] x = y ∧
    (∀ j < qs.length,
      syracuse^[j] x = backPath (qs.drop j) y ∧
      (syracuse^[j] x) % 2 = 1 ∧
      (syracuse^[j] x) % 3 = 2 ∧
      ∃ q ∈ qs, padicValNat 2 (3 * syracuse^[j] x + 1) = q) ∧
    (∀ t < qs.sum, T₁^[t] x % 2 = 1 → ∃ j < qs.length, T₁^[t] x = syracuse^[j] x) := by
  induction qs with
  | nil =>
    obtain ⟨hy2, hy3⟩ := hv
    refine ⟨hy2, hy3, rfl, oddCount_zero y, rfl, ?_, ?_⟩
    · intro j hj; simp at hj
    · intro t ht; simp at ht
  | cons q qs ih =>
    obtain ⟨hq, hv', hx3⟩ := hv
    obtain ⟨hz2, hz3, hTz, hcz, hsz, hjz, htz⟩ := ih hv'
    obtain ⟨_, hx2, hTq, hcq, _, hpadic, hsyr, honly0⟩ := backSyracuse_step hq hz2 hz3
    refine ⟨hx2, hx3, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.sum_cons, backPath_cons, Collatz.Affine.iterate_add', hTq, hTz]
    · rw [List.sum_cons, List.length_cons, backPath_cons, oddCount_add, hcq, hTq, hcz, Nat.add_comm]
    · rw [List.length_cons, backPath_cons, Function.iterate_succ_apply, hsyr, hsz]
    · intro j hj
      rw [List.length_cons] at hj
      cases j with
      | zero =>
        exact ⟨rfl, hx2, hx3, q, List.mem_cons_self, hpadic⟩
      | succ j' =>
        have hj' : j' < qs.length := by omega
        obtain ⟨heq, ho2, ho3, q', hq'mem, hpad'⟩ := hjz j' hj'
        have hit : syracuse^[j' + 1] (backPath (q :: qs) y) = syracuse^[j'] (backPath qs y) := by
          rw [backPath_cons, Function.iterate_succ_apply, hsyr]
        simp only [hit, List.drop_succ_cons]
        exact ⟨heq, ho2, ho3, q', List.mem_cons_of_mem q hq'mem, hpad'⟩
    · intro t ht htodd
      rw [List.sum_cons] at ht
      by_cases htq : t < q
      · have ht0 := honly0 t htq htodd
        subst ht0
        exact ⟨0, by simp, rfl⟩
      · have hteq : T₁^[t] (backPath (q :: qs) y) = T₁^[t - q] (backPath qs y) := by
          conv_lhs => rw [show t = q + (t - q) by omega]
          rw [backPath_cons, Collatz.Affine.iterate_add', hTq]
        rw [hteq] at htodd ⊢
        obtain ⟨j', hj', heq'⟩ := htz (t - q) (by omega) htodd
        refine ⟨j' + 1, by rw [List.length_cons]; omega, ?_⟩
        rw [backPath_cons, Function.iterate_succ_apply, hsyr, heq']

/-- Exact numerator recurrence along a `ValidMiddlePath`:
`numer (backPath (q :: qs) y) (q + qs.sum) = 3 ^ qs.length + 2 ^ q * numer (backPath qs y) qs.sum`. -/
lemma numer_backPath_cons {q : ℕ} {qs : List ℕ} {y : ℕ} (hv : ValidMiddlePath (q :: qs) y) :
    numer (backPath (q :: qs) y) ((q :: qs).sum) =
      3 ^ qs.length + 2 ^ q * numer (backPath qs y) qs.sum := by
  obtain ⟨hq, hv', _⟩ := hv
  have hspec := backPath_spec qs y hv'
  obtain ⟨_, _, hTq, _, hFq, _, _, _⟩ := backSyracuse_step hq hspec.1 hspec.2.1
  rw [List.sum_cons, numer_add, backPath_cons, hTq, hspec.2.2.2.1, hFq, mul_one]

/-- **Universal top-bits bound for `2 * 3 ^ N - 1` endpoints.**
For EVERY `n` and `L`, `numer n L + 2 ^ L ≤ 3 ^ oddCount n L * 2 ^ (L - oddCount n L)`. -/
lemma numer_add_two_pow_le_mul (n L : ℕ) :
    numer n L + 2 ^ L ≤ 3 ^ oddCount n L * 2 ^ (L - oddCount n L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hcL := oddCount_le n L
    rw [numer_succ, oddCount_succ]
    rcases Nat.mod_two_eq_zero_or_one (T₁^[L] n) with h | h
    · rw [h]
      simp only [pow_zero, one_mul, zero_mul, add_zero]
      have e : L + 1 - oddCount n L = (L - oddCount n L) + 1 := by omega
      rw [e, pow_succ, pow_succ]
      linarith
    · rw [h]
      simp only [pow_one, one_mul]
      have e : L + 1 - (oddCount n L + 1) = L - oddCount n L := by omega
      rw [e, pow_succ 3 (oddCount n L), pow_succ 2 L]
      linarith

/-- Consequently, ANY start `x` reaching `2 * 3 ^ N - 1` in `E ≥ N` shortcut steps with `oddCount x E = N`
automatically has top `N` binary digits `x / 2 ^ (E + 1 - N) = 2 ^ N - 1`! -/
lemma div_two_pow_eq_of_endpoint {x E N : ℕ} (hEN : N ≤ E)
    (hend : T₁^[E] x = 2 * 3 ^ N - 1) (hc : oddCount x E = N) :
    x / 2 ^ (E + 1 - N) = 2 ^ N - 1 := by
  have haff := two_pow_mul_iterate x E
  rw [hend, hc] at haff
  have h3pos : 0 < 3 ^ N := by positivity
  have h2Npos : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by norm_num)
  have hypos : 1 ≤ 2 * 3 ^ N := by omega
  have hFbound := numer_add_two_pow_le_mul x E
  rw [hc] at hFbound
  -- 2 ^ E * (2 * 3 ^ N - 1) = 2 ^ (E + 1) * 3 ^ N - 2 ^ E
  have hLHS : 2 ^ E * (2 * 3 ^ N - 1) + 2 ^ E = 2 ^ (E + 1) * 3 ^ N := by
    calc 2 ^ E * (2 * 3 ^ N - 1) + 2 ^ E
        = 2 ^ E * ((2 * 3 ^ N - 1) + 1) := by ring
      _ = 2 ^ E * (2 * 3 ^ N) := by rw [Nat.sub_add_cancel hypos]
      _ = 2 ^ (E + 1) * 3 ^ N := by rw [pow_succ]; ring
  -- Upper bound: x < 2 ^ N * 2 ^ (E + 1 - N)
  have hupper : x < 2 ^ N * 2 ^ (E + 1 - N) := by
    have heq : 2 ^ N * 2 ^ (E + 1 - N) = 2 ^ (E + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [heq]
    have hmul : 3 ^ N * x < 3 ^ N * 2 ^ (E + 1) := by
      have h2Epos : 0 < 2 ^ E := by positivity
      linarith
    exact lt_of_mul_lt_mul_left hmul (Nat.zero_le _)
  -- Lower bound: (2 ^ N - 1) * 2 ^ (E + 1 - N) ≤ x
  have hlower : (2 ^ N - 1) * 2 ^ (E + 1 - N) ≤ x := by
    have hsub : (2 ^ N - 1) * 2 ^ (E + 1 - N) + 2 ^ (E + 1 - N) = 2 ^ (E + 1) := by
      calc (2 ^ N - 1) * 2 ^ (E + 1 - N) + 2 ^ (E + 1 - N)
          = ((2 ^ N - 1) + 1) * 2 ^ (E + 1 - N) := by ring
        _ = 2 ^ N * 2 ^ (E + 1 - N) := by rw [Nat.sub_add_cancel h2Npos]
        _ = 2 ^ (E + 1) := by rw [← pow_add]; congr 1; omega
    have hpowle : 2 ^ (E - N) ≤ 2 ^ (E + 1 - N) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hF' : numer x E + 2 ^ E ≤ 3 ^ N * 2 ^ (E + 1 - N) :=
      le_trans hFbound (Nat.mul_le_mul_left (3 ^ N) hpowle)
    have hmul : 3 ^ N * ((2 ^ N - 1) * 2 ^ (E + 1 - N)) ≤ 3 ^ N * x := by
      have : 3 ^ N * ((2 ^ N - 1) * 2 ^ (E + 1 - N)) + 3 ^ N * 2 ^ (E + 1 - N) =
          3 ^ N * 2 ^ (E + 1) := by
        rw [← Nat.mul_add, hsub]
      linarith
    exact Nat.le_of_mul_le_mul_left hmul h3pos
  -- Conclude x / 2 ^ (E + 1 - N) = 2 ^ N - 1
  have hMpos : 0 < 2 ^ (E + 1 - N) := by positivity
  apply le_antisymm
  · have hlt : x / 2 ^ (E + 1 - N) < 2 ^ N := (Nat.div_lt_iff_lt_mul hMpos).mpr hupper
    omega
  · exact (Nat.le_div_iff_mul_le hMpos).mpr hlower

/-! ### Construction of `lowStart N` and `E N` (`q_i ∈ {3, 7, 9, 15}`, all sites `≡ 2 (mod 9)`) -/

/-- Mod-27 selector for `lowStart N`: maps `26 ↦ 7`, `2 ↦ 15`, `11 ↦ 3`, `20 ↦ 9`. -/
def lowStepQ (z : ℕ) : ℕ :=
  if z % 27 = 26 then 7
  else if z % 27 = 2 then 15
  else if z % 27 = 11 then 3
  else 9

lemma lowStepQ_mem (z : ℕ) : lowStepQ z ∈ ({3, 7, 9, 15} : Finset ℕ) := by
  unfold lowStepQ
  split_ifs <;> simp

lemma lowStepQ_odd_and_ge_three (z : ℕ) : lowStepQ z % 2 = 1 ∧ 3 ≤ lowStepQ z := by
  unfold lowStepQ
  split_ifs <;> omega

/-- Mod-27 transition lemma: both `z % 27 = 26` and `z % 9 = 2` map under `lowStepQ z` to a predecessor
`≡ 2 (mod 9)`. -/
lemma backSyracuse_lowStepQ_mod9 {z : ℕ} (hz : z % 27 = 26 ∨ z % 9 = 2) :
    (backSyracuse (lowStepQ z) z) % 9 = 2 := by
  unfold backSyracuse lowStepQ
  rcases hz with h26 | h9
  · rw [if_pos h26]
    norm_num
    omega
  · have hcases : z % 27 = 2 ∨ z % 27 = 11 ∨ z % 27 = 20 := by omega
    rcases hcases with h2 | h11 | h20
    · rw [if_neg (by omega), if_pos h2]
      norm_num
      omega
    · rw [if_neg (by omega), if_neg (by omega), if_pos h11]
      norm_num
      omega
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      norm_num
      omega

/-- Recursive construction of the `k`-step valuation list for `lowStart` ending at `y`. -/
def lowQsAux : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, y =>
      let qs := lowQsAux k y
      lowStepQ (backPath qs y) :: qs

lemma lowQsAux_length (k y : ℕ) : (lowQsAux k y).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [lowQsAux, ih]

lemma lowQsAux_drop (k j y : ℕ) : (lowQsAux k y).drop j = lowQsAux (k - j) y := by
  induction k generalizing j with
  | zero => simp [lowQsAux]
  | succ k ih =>
    cases j with
    | zero => simp
    | succ j' =>
      simp only [lowQsAux, List.drop_succ_cons, Nat.succ_sub_succ_eq_sub]
      exact ih j'

lemma lowQsAux_mem (k y : ℕ) : ∀ q ∈ lowQsAux k y, q ∈ ({3, 7, 9, 15} : Finset ℕ) := by
  induction k with
  | zero => intro q hq; simp [lowQsAux] at hq
  | succ k ih =>
    intro q hq
    simp only [lowQsAux, List.mem_cons] at hq
    rcases hq with rfl | hq'
    · exact lowStepQ_mem _
    · exact ih q hq'

lemma lowQsAux_valid_and_mod9 (k : ℕ) {y : ℕ} (hy2 : y % 2 = 1) (hy27 : y % 27 = 26) :
    ValidMiddlePath (lowQsAux k y) y ∧
      (0 < k → (backPath (lowQsAux k y) y) % 9 = 2) := by
  induction k with
  | zero =>
    refine ⟨⟨hy2, by omega⟩, fun h => by omega⟩
  | succ k ih =>
    obtain ⟨hv, hmod9⟩ := ih
    have hz_case : (backPath (lowQsAux k y) y) % 27 = 26 ∨ (backPath (lowQsAux k y) y) % 9 = 2 := by
      cases k with
      | zero => exact Or.inl hy27
      | succ k' => exact Or.inr (hmod9 (by omega))
    have hnext9 : (backPath (lowQsAux (k + 1) y) y) % 9 = 2 :=
      backSyracuse_lowStepQ_mod9 hz_case
    have hnext3 : (backPath (lowQsAux (k + 1) y) y) % 3 = 2 := by omega
    exact ⟨⟨(lowStepQ_odd_and_ge_three _).1, hv, hnext3⟩, fun _ => hnext9⟩

lemma lowQsAux_sum_ge_and_parity (k : ℕ) {y : ℕ} (hy27 : y % 27 = 26) (hk : 1 ≤ k) :
    3 * k + 4 ≤ (lowQsAux k y).sum ∧ (lowQsAux k y).sum % 2 = k % 2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have hq : lowStepQ y = 7 := by unfold lowStepQ; rw [if_pos hy27]
      have hsum : (lowQsAux 1 y).sum = 7 := by simp [lowQsAux, hq]
      rw [Nat.zero_add, hsum]
      omega
    | succ k' =>
      obtain ⟨hge, hpar⟩ := ih (by omega)
      have hstep := lowStepQ_odd_and_ge_three (backPath (lowQsAux (k' + 1) y) y)
      have hsum : (lowQsAux (k' + 1 + 1) y).sum =
          lowStepQ (backPath (lowQsAux (k' + 1) y) y) + (lowQsAux (k' + 1) y).sum := rfl
      rw [hsum]
      omega

/-- Numerator upper bound when every valuation in `qs` is at least `3` (`qs ≠ []`):
`2 * numer (backPath qs y) qs.sum + 3 ^ qs.length ≤ 2 ^ qs.sum`. -/
lemma two_mul_numer_backPath_le {qs : List ℕ} {y : ℕ}
    (hne : qs ≠ []) (hv : ValidMiddlePath qs y) (hge3 : ∀ q ∈ qs, 3 ≤ q) :
    2 * numer (backPath qs y) qs.sum + 3 ^ qs.length ≤ 2 ^ qs.sum := by
  induction qs with
  | nil => exact absurd rfl hne
  | cons q qs ih =>
    have hq3 : 3 ≤ q := hge3 q List.mem_cons_self
    have h2q : 8 ≤ 2 ^ q := by
      have : 2 ^ 3 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq3
      simpa using this
    cases qs with
    | nil =>
      have hF := numer_backPath_cons hv
      simp only [List.length_nil, pow_zero, List.sum_nil, numer_zero, mul_zero, add_zero] at hF
      rw [hF]
      simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil]
      norm_num
      omega
    | cons r rs =>
      have hF := numer_backPath_cons hv
      have hih := ih (List.cons_ne_nil r rs) hv.2.1 (fun u hu => hge3 u (List.mem_cons_of_mem q hu))
      rw [hF, List.sum_cons, List.length_cons]
      calc 2 * (3 ^ (r :: rs).length + 2 ^ q * numer (backPath (r :: rs) y) (r :: rs).sum) +
              3 ^ ((r :: rs).length + 1)
          = 2 ^ q * (2 * numer (backPath (r :: rs) y) (r :: rs).sum) +
              5 * 3 ^ (r :: rs).length := by rw [pow_succ]; ring
        _ ≤ 2 ^ q * (2 * numer (backPath (r :: rs) y) (r :: rs).sum) +
              2 ^ q * 3 ^ (r :: rs).length :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : 5 ≤ 2 ^ q)) _
        _ = 2 ^ q * (2 * numer (backPath (r :: rs) y) (r :: rs).sum + 3 ^ (r :: rs).length) := by
            ring
        _ ≤ 2 ^ q * 2 ^ (r :: rs).sum := Nat.mul_le_mul_left _ hih
        _ = 2 ^ (q + (r :: rs).sum) := (pow_add 2 q _).symm

/-- Endpoint `2 * 3 ^ N - 1` of `W1705` §1 `pair(N)`. -/
def targetEndpoint (N : ℕ) : ℕ := 2 * 3 ^ N - 1

/-- Valuation list for `lowStart N`. -/
def lowQs (N : ℕ) : List ℕ := lowQsAux N (targetEndpoint N)

/-- Common shortcut duration `E N` of `highStart N` and `lowStart N`. -/
def E (N : ℕ) : ℕ := (lowQs N).sum

/-- `lowStart N`: the larger of the two matched-endpoint descending starts in `W1705` §1 `pair(N)`. -/
def lowStart (N : ℕ) : ℕ := backPath (lowQs N) (targetEndpoint N)

lemma targetEndpoint_mod27 {N : ℕ} (hN : 3 ≤ N) :
    (targetEndpoint N) % 2 = 1 ∧ (targetEndpoint N) % 27 = 26 := by
  unfold targetEndpoint
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
  have hpow : 2 * 3 ^ (m + 3) = 54 * 3 ^ m := by ring
  have hpos : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by norm_num)
  rw [hpow]
  omega

lemma E_ge_and_parity {N : ℕ} (hN : 3 ≤ N) :
    3 * N + 4 ≤ E N ∧ (E N) % 2 = N % 2 :=
  lowQsAux_sum_ge_and_parity N (targetEndpoint_mod27 hN).2 (by omega)

/-! ### Construction of `highStart N` (`[q₁, q₂, 1, …, 1]`, all sites `≡ 2 (mod 3)`) -/

/-- `k` unit-valuation backward steps from `2 ^ a * 3 ^ (k + b) - 1` (with `1 ≤ a`, `1 ≤ b`) reach
`2 ^ (a + k) * 3 ^ b - 1` while keeping every odd site `≡ 2 (mod 3)`. -/
lemma replicate_ones_valid (k : ℕ) : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
    ValidMiddlePath (List.replicate k 1) (2 ^ a * 3 ^ (k + b) - 1) ∧
    backPath (List.replicate k 1) (2 ^ a * 3 ^ (k + b) - 1) = 2 ^ (a + k) * 3 ^ b - 1 := by
  induction k with
  | zero =>
    intro a b ha hb
    simp only [List.replicate_zero, Nat.zero_add, ValidMiddlePath, backPath_nil, Nat.add_zero]
    have h2 : (2 ^ a * 3 ^ b) % 2 = 0 := by
      obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
      rw [pow_succ, mul_comm (2 ^ m) 2, mul_assoc]
      omega
    have h3 : (2 ^ a * 3 ^ b) % 3 = 0 := by
      obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
      rw [pow_succ, ← mul_assoc]
      omega
    have hpos : 1 ≤ 2 ^ a * 3 ^ b := by
      have : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by norm_num)
      have : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by norm_num)
      nlinarith
    exact ⟨⟨by omega, by omega⟩, trivial⟩
  | succ k ih =>
    intro a b ha hb
    have hrew : k + 1 + b = k + (b + 1) := by omega
    rw [hrew]
    obtain ⟨hv, hbp⟩ := ih a (b + 1) ha (by omega)
    have hstep : backSyracuse 1 (2 ^ (a + k) * 3 ^ (b + 1) - 1) = 2 ^ (a + (k + 1)) * 3 ^ b - 1 := by
      unfold backSyracuse
      have hpos1 : 1 ≤ 2 ^ (a + k) * 3 ^ b := by
        have : 1 ≤ 2 ^ (a + k) := Nat.one_le_pow _ 2 (by norm_num)
        have : 1 ≤ 3 ^ b := Nat.one_le_pow _ 3 (by norm_num)
        nlinarith
      have heq1 : 2 ^ (a + k) * 3 ^ (b + 1) = 3 * (2 ^ (a + k) * 3 ^ b) := by
        rw [pow_succ]; ring
      have heq2 : 2 ^ (a + (k + 1)) * 3 ^ b = 2 * (2 ^ (a + k) * 3 ^ b) := by
        rw [← Nat.add_assoc, pow_succ]; ring
      rw [pow_one, heq1, heq2]
      omega
    have hmod3 : (2 ^ (a + (k + 1)) * 3 ^ b - 1) % 3 = 2 := by
      have h3 : (2 ^ (a + (k + 1)) * 3 ^ b) % 3 = 0 := by
        obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
        rw [pow_succ, ← mul_assoc]
        omega
      have hpos : 1 ≤ 2 ^ (a + (k + 1)) * 3 ^ b := by
        have : 1 ≤ 2 ^ (a + (k + 1)) := Nat.one_le_pow _ 2 (by norm_num)
        have : 1 ≤ 3 ^ b := Nat.one_le_pow _ 3 (by norm_num)
        nlinarith
      omega
    have hbp_succ : backPath (List.replicate (k + 1) 1) (2 ^ a * 3 ^ (k + (b + 1)) - 1) =
        2 ^ (a + (k + 1)) * 3 ^ b - 1 := by
      rw [List.replicate_succ, backPath_cons, hbp, hstep]
    refine ⟨?_, hbp_succ⟩
    rw [List.replicate_succ]
    refine ⟨by norm_num, hv, ?_⟩
    rw [← List.replicate_succ, hbp_succ]
    exact hmod3

/-- Any `ValidMiddlePath` ending in a unit valuation `1` has numerator at least `2 ^ (qs.sum - 1)`. -/
lemma two_pow_pred_le_numer_of_last_one : ∀ (qs : List ℕ) (y : ℕ),
    ValidMiddlePath (qs ++ [1]) y →
    2 ^ ((qs ++ [1]).sum - 1) ≤ numer (backPath (qs ++ [1]) y) (qs ++ [1]).sum
  | [], y, hv => by
    have hF := numer_backPath_cons hv
    rw [List.nil_append, hF]
    simp
  | q :: qs, y, hv => by
    simp only [List.cons_append] at hv ⊢
    have hF := numer_backPath_cons hv
    have hih := two_pow_pred_le_numer_of_last_one qs y hv.2.1
    have hsum_pos : 1 ≤ (qs ++ [1]).sum := by simp
    rw [hF, List.sum_cons]
    have heq : q + (qs ++ [1]).sum - 1 = q + ((qs ++ [1]).sum - 1) := by omega
    rw [heq, pow_add]
    calc 2 ^ q * 2 ^ ((qs ++ [1]).sum - 1)
        ≤ 2 ^ q * numer (backPath (qs ++ [1]) y) (qs ++ [1]).sum :=
          Nat.mul_le_mul_left (2 ^ q) hih
      _ ≤ 3 ^ (qs ++ [1]).length + 2 ^ q * numer (backPath (qs ++ [1]) y) (qs ++ [1]).sum :=
          Nat.le_add_left _ _

lemma two_pow_mod_three_cases (m : ℕ) : 2 ^ m % 3 = 1 ∨ 2 ^ m % 3 = 2 := by
  induction m with
  | zero => exact Or.inl rfl
  | succ m ih =>
    rw [pow_succ]
    omega

lemma two_pow_six_mul_mod_nine (k : ℕ) : 2 ^ (6 * k) % 9 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : 6 * (k + 1) = 6 * k + 6 := by ring
    rw [e, pow_add, Nat.mul_mod, ih]
    norm_num

lemma two_pow_mod_nine_eq_mod_six (q : ℕ) : 2 ^ q % 9 = 2 ^ (q % 6) % 9 := by
  have hq : q = 6 * (q / 6) + q % 6 := (Nat.div_add_mod q 6).symm
  conv_lhs => rw [hq, pow_add, Nat.mul_mod, two_pow_six_mul_mod_nine (q / 6)]
  simp

lemma div_three_mod_three_of_mod_nine {m : ℕ} (hm : m % 9 = 7) : ((m - 1) / 3) % 3 = 2 := by
  omega

/-- Second-from-start valuation `highQ2 N ∈ {1, 7, 13}` for `highStart N`, chosen so that both `z₁` and `z₀`
land in residue class `2 (mod 3)`. -/
def highQ2 (N : ℕ) : ℕ :=
  let z2 := 2 ^ (N - 1) * 9 - 1
  let s := E N + 1 - N
  if z2 % 27 = 8 then
    if s % 6 = 1 then 7 else if s % 6 = 3 then 13 else 1
  else
    if s % 6 = 1 then 13 else if s % 6 = 3 then 1 else 7

/-- First valuation `highQ1 N = (E N + 2 - N) - highQ2 N` for `highStart N`. -/
def highQ1 (N : ℕ) : ℕ := (E N + 2 - N) - highQ2 N

/-- Valuation list `[highQ1 N, highQ2 N, 1, …, 1]` of length `N` and sum `E N` for `highStart N`. -/
def highQs (N : ℕ) : List ℕ := highQ1 N :: highQ2 N :: List.replicate (N - 2) 1

/-- `highStart N`: the smaller of the two matched-endpoint descending starts in `W1705` §1 `pair(N)`,
whose `N` Syracuse odd sites all lie in the middle residue class `≡ 2 (mod 3)`. -/
def highStart (N : ℕ) : ℕ := backPath (highQs N) (targetEndpoint N)

lemma highQ2_props (N : ℕ) : highQ2 N % 6 = 1 ∧ highQ2 N ≤ 13 := by
  unfold highQ2
  dsimp only
  split_ifs <;> omega

lemma highQs_length_and_sum {N : ℕ} (hN : 4 ≤ N) :
    (highQs N).length = N ∧ (highQs N).sum = E N := by
  obtain ⟨hE, _⟩ := E_ge_and_parity (by omega : 3 ≤ N)
  obtain ⟨_, hq2le⟩ := highQ2_props N
  unfold highQs highQ1
  have hsum1 : (List.replicate (N - 2) 1).sum = N - 2 := by
    simp
  simp only [List.length_cons, List.length_replicate, List.sum_cons, hsum1]
  omega

lemma highQs_valid {N : ℕ} (hN : 4 ≤ N) :
    ValidMiddlePath (highQs N) (targetEndpoint N) := by
  obtain ⟨hE, hEpar⟩ := E_ge_and_parity (by omega : 3 ≤ N)
  -- First, handle the trailing `N - 2` ones
  have htarget_eq : targetEndpoint N = 2 ^ 1 * 3 ^ ((N - 2) + 2) - 1 := by
    unfold targetEndpoint
    have : (N - 2) + 2 = N := by omega
    rw [this, pow_one]
  obtain ⟨hv_ones, hbp_ones⟩ := replicate_ones_valid (N - 2) 1 2 le_rfl (by norm_num)
  rw [← htarget_eq] at hv_ones hbp_ones
  have h1add : 1 + (N - 2) = N - 1 := by omega
  rw [h1add] at hbp_ones
  have h9eq : (3 : ℕ) ^ 2 = 9 := by norm_num
  rw [h9eq] at hbp_ones
  let z2 := 2 ^ (N - 1) * 9 - 1
  have hz2_27 : z2 % 27 = 8 ∨ z2 % 27 = 17 := by
    dsimp [z2]
    have hpos : 1 ≤ 2 ^ (N - 1) := Nat.one_le_pow _ 2 (by norm_num)
    rcases two_pow_mod_three_cases (N - 1) with h1 | h2 <;> omega
  let s := E N + 1 - N
  have hs_odd : s % 2 = 1 := by
    dsimp [s]; omega
  have hs_mod6 : s % 6 = 1 ∨ s % 6 = 3 ∨ s % 6 = 5 := by omega
  obtain ⟨hq2_mod6, hq2_le⟩ := highQ2_props N
  have hq2_odd : highQ2 N % 2 = 1 := by omega
  have hq1_mod6 : highQ1 N % 6 = s % 6 := by
    unfold highQ1
    dsimp [s]
    omega
  have hq1_odd : highQ1 N % 2 = 1 := by omega
  have h2q1_mod9 : 2 ^ (highQ1 N) % 9 = 2 ^ (s % 6) % 9 := by
    rw [two_pow_mod_nine_eq_mod_six (highQ1 N), hq1_mod6]
  -- Now verify `z1 % 3 = 2` and `z0 % 3 = 2` across the 2 × 3 cases
  let z1 := backSyracuse (highQ2 N) z2
  let z0 := backSyracuse (highQ1 N) z1
  have hz1_z0 : z1 % 3 = 2 ∧ z0 % 3 = 2 := by
    have hz0_step : (2 ^ (highQ1 N) * z1) % 9 = ((2 ^ (s % 6) % 9) * (z1 % 9)) % 9 := by
      rw [Nat.mul_mod, h2q1_mod9]
    rcases hz2_27 with hz8 | hz17 <;> rcases hs_mod6 with hs1 | hs3 | hs5
    · -- z2 % 27 = 8, s % 6 = 1 -> highQ2 N = 7
      have hq2 : highQ2 N = 7 := by unfold highQ2; dsimp only; rw [if_pos hz8, if_pos hs1]
      have hz1_9 : z1 % 9 = 8 := by dsimp [z1, backSyracuse]; rw [hq2]; norm_num; omega
      have hm9 : (2 ^ (highQ1 N) * z1) % 9 = 7 := by rw [hz0_step, hs1, hz1_9]; norm_num
      exact ⟨by omega, div_three_mod_three_of_mod_nine hm9⟩
    · -- z2 % 27 = 8, s % 6 = 3 -> highQ2 N = 13
      have hq2 : highQ2 N = 13 := by
        unfold highQ2; dsimp only; rw [if_pos hz8, if_neg (by omega), if_pos hs3]
      have hz1_9 : z1 % 9 = 2 := by dsimp [z1, backSyracuse]; rw [hq2]; norm_num; omega
      have hm9 : (2 ^ (highQ1 N) * z1) % 9 = 7 := by rw [hz0_step, hs3, hz1_9]; norm_num
      exact ⟨by omega, div_three_mod_three_of_mod_nine hm9⟩
    · -- z2 % 27 = 8, s % 6 = 5 -> highQ2 N = 1
      have hq2 : highQ2 N = 1 := by
        unfold highQ2; dsimp only; rw [if_pos hz8, if_neg (by omega), if_neg (by omega)]
      have hz1_9 : z1 % 9 = 5 := by dsimp [z1, backSyracuse]; rw [hq2]; norm_num; omega
      have hm9 : (2 ^ (highQ1 N) * z1) % 9 = 7 := by rw [hz0_step, hs5, hz1_9]; norm_num
      exact ⟨by omega, div_three_mod_three_of_mod_nine hm9⟩
    · -- z2 % 27 = 17, s % 6 = 1 -> highQ2 N = 13
      have hq2 : highQ2 N = 13 := by unfold highQ2; dsimp only; rw [if_neg (by omega), if_pos hs1]
      have hz1_9 : z1 % 9 = 8 := by dsimp [z1, backSyracuse]; rw [hq2]; norm_num; omega
      have hm9 : (2 ^ (highQ1 N) * z1) % 9 = 7 := by rw [hz0_step, hs1, hz1_9]; norm_num
      exact ⟨by omega, div_three_mod_three_of_mod_nine hm9⟩
    · -- z2 % 27 = 17, s % 6 = 3 -> highQ2 N = 1
      have hq2 : highQ2 N = 1 := by
        unfold highQ2; dsimp only; rw [if_neg (by omega), if_neg (by omega), if_pos hs3]
      have hz1_9 : z1 % 9 = 2 := by dsimp [z1, backSyracuse]; rw [hq2]; norm_num; omega
      have hm9 : (2 ^ (highQ1 N) * z1) % 9 = 7 := by rw [hz0_step, hs3, hz1_9]; norm_num
      exact ⟨by omega, div_three_mod_three_of_mod_nine hm9⟩
    · -- z2 % 27 = 17, s % 6 = 5 -> highQ2 N = 7
      have hq2 : highQ2 N = 7 := by
        unfold highQ2; dsimp only; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      have hz1_9 : z1 % 9 = 5 := by dsimp [z1, backSyracuse]; rw [hq2]; norm_num; omega
      have hm9 : (2 ^ (highQ1 N) * z1) % 9 = 7 := by rw [hz0_step, hs5, hz1_9]; norm_num
      exact ⟨by omega, div_three_mod_three_of_mod_nine hm9⟩
  unfold highQs
  refine ⟨hq1_odd, ⟨hq2_odd, hv_ones, ?_⟩, ?_⟩
  · simp only [backPath_cons, hbp_ones]
    exact hz1_z0.1
  · simp only [backPath_cons, hbp_ones]
    exact hz1_z0.2

/-! ### Ordering (`2 * 3 ^ N - 1 < highStart N < lowStart N`) and Main `W1705` §1 `pair(N)` Theorem -/

/-- `highStart N` strictly descends to `2 * 3 ^ N - 1` (`2 * 3 ^ N - 1 < highStart N`). -/
theorem endpoint_lt_highStart {N : ℕ} (hN : 4 ≤ N) : 2 * 3 ^ N - 1 < highStart N := by
  obtain ⟨hE, _⟩ := E_ge_and_parity (by omega : 3 ≤ N)
  obtain ⟨hlen, hsum⟩ := highQs_length_and_sum hN
  have hspec := backPath_spec (highQs N) (targetEndpoint N) (highQs_valid hN)
  have hdiv : highStart N / 2 ^ (E N + 1 - N) = 2 ^ N - 1 := by
    apply div_two_pow_eq_of_endpoint (by omega : N ≤ E N)
    · simpa [highStart, targetEndpoint, hsum] using hspec.2.2.1
    · simpa [highStart, hsum, hlen] using hspec.2.2.2.1
  have hMpos : 0 < 2 ^ (E N + 1 - N) := by positivity
  have hlow : (2 ^ N - 1) * 2 ^ (E N + 1 - N) ≤ highStart N :=
    (Nat.le_div_iff_mul_le hMpos).mp (by rw [hdiv])
  have h3le4 : 3 ^ N ≤ 4 ^ N := Nat.pow_le_pow_left (by norm_num) N
  have h4pow : 2 * 4 ^ N ≤ 2 ^ (E N + 1 - N) := by
    have e4 : 2 * 4 ^ N = 2 ^ (2 * N + 1) := by
      have : (4 : ℕ) ^ N = 2 ^ (2 * N) := by rw [pow_mul]; norm_num
      rw [this, pow_succ, mul_comm]
    rw [e4]
    exact Nat.pow_le_pow_right (by norm_num) (by omega : 2 * N + 1 ≤ E N + 1 - N)
  have h2N1 : 1 ≤ 2 ^ N - 1 := by
    have : 2 ^ 4 ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN
    omega
  calc 2 * 3 ^ N - 1 < 2 * 3 ^ N := by
          have : 1 ≤ 3 ^ N := Nat.one_le_pow N 3 (by norm_num)
          omega
    _ ≤ 2 * 4 ^ N := Nat.mul_le_mul_left 2 h3le4
    _ ≤ 2 ^ (E N + 1 - N) := h4pow
    _ = 1 * 2 ^ (E N + 1 - N) := (one_mul _).symm
    _ ≤ (2 ^ N - 1) * 2 ^ (E N + 1 - N) := Nat.mul_le_mul_right _ h2N1
    _ ≤ highStart N := hlow

/-- `highStart N < lowStart N` for every `N ≥ 4` (because `highStart N` concentrates unit valuations at the end,
making `numer (highStart N) (E N) ≥ 2 ^ (E N - 1) > numer (lowStart N) (E N)`). -/
theorem highStart_lt_lowStart {N : ℕ} (hN : 4 ≤ N) : highStart N < lowStart N := by
  have hEnd := targetEndpoint_mod27 (by omega : 3 ≤ N)
  obtain ⟨hv_low, _⟩ := lowQsAux_valid_and_mod9 N hEnd.1 hEnd.2
  have hv_high := highQs_valid hN
  obtain ⟨hlen_high, hsum_high⟩ := highQs_length_and_sum hN
  have hlen_low : (lowQs N).length = N := lowQsAux_length N (targetEndpoint N)
  have hsum_low : (lowQs N).sum = E N := rfl
  -- Upper bound on `numer (lowStart N) (E N)`
  have hlow_ne : lowQs N ≠ [] := by
    intro hnil
    have := hlen_low
    rw [hnil] at this
    simp at this
    omega
  have hlow_ge3 : ∀ q ∈ lowQs N, 3 ≤ q := by
    intro q hq
    have hmem := lowQsAux_mem N (targetEndpoint N) q hq
    simp only [mem_insert, mem_singleton] at hmem
    omega
  have hF_low_2 := two_mul_numer_backPath_le hlow_ne hv_low hlow_ge3
  rw [hsum_low, hlen_low] at hF_low_2
  have hEge : 1 ≤ E N := by
    obtain ⟨hge, _⟩ := E_ge_and_parity (by omega : 3 ≤ N)
    omega
  have h2E_split : 2 ^ (E N) = 2 * 2 ^ (E N - 1) := by
    conv_lhs => rw [show E N = (E N - 1) + 1 by omega, pow_succ, mul_comm]
  have h3Npos : 0 < 3 ^ N := by positivity
  have hF_low_lt : numer (lowStart N) (E N) < 2 ^ (E N - 1) := by
    have hF_low_2' : 2 * numer (lowStart N) (E N) + 3 ^ N ≤ 2 * 2 ^ (E N - 1) := by
      rw [h2E_split] at hF_low_2
      exact hF_low_2
    omega
  -- Lower bound on `numer (highStart N) (E N)`
  have hhigh_append : highQs N = (highQ1 N :: highQ2 N :: List.replicate (N - 3) 1) ++ [1] := by
    unfold highQs
    have hrep : List.replicate (N - 2) 1 = List.replicate (N - 3) 1 ++ [1] := by
      have hsub : N - 2 = (N - 3) + 1 := by omega
      rw [hsub, List.replicate_succ']
    rw [hrep]
    rfl
  have hv_high_app : ValidMiddlePath ((highQ1 N :: highQ2 N :: List.replicate (N - 3) 1) ++ [1])
      (targetEndpoint N) := by
    rwa [← hhigh_append]
  have hF_high_ge := two_pow_pred_le_numer_of_last_one
    (highQ1 N :: highQ2 N :: List.replicate (N - 3) 1) (targetEndpoint N) hv_high_app
  rw [← hhigh_append, hsum_high] at hF_high_ge
  have hF_lt : numer (lowStart N) (E N) < numer (highStart N) (E N) :=
    lt_of_lt_of_le hF_low_lt hF_high_ge
  -- Compare starts via `two_pow_mul_iterate`
  have hspec_high := backPath_spec (highQs N) (targetEndpoint N) hv_high
  have hspec_low := backPath_spec (lowQs N) (targetEndpoint N) hv_low
  have haff_high := two_pow_mul_iterate (highStart N) (E N)
  have haff_low := two_pow_mul_iterate (lowStart N) (E N)
  have hThigh : T₁^[E N] (highStart N) = targetEndpoint N := by
    simpa [highStart, hsum_high] using hspec_high.2.2.1
  have hTlow : T₁^[E N] (lowStart N) = targetEndpoint N := hspec_low.2.2.1
  have hchigh : oddCount (highStart N) (E N) = N := by
    simpa [highStart, hsum_high, hlen_high] using hspec_high.2.2.2.1
  have hclow : oddCount (lowStart N) (E N) = N := by
    simpa [lowStart, hsum_low, hlen_low] using hspec_low.2.2.2.1
  rw [hThigh, hchigh] at haff_high
  rw [hTlow, hclow] at haff_low
  have hmul : 3 ^ N * highStart N < 3 ^ N * lowStart N := by linarith
  exact lt_of_mul_lt_mul_left hmul (Nat.zero_le _)

/-- **Infinite Matched-Endpoint Descending Pair Theorem (`W1705` §1 `pair(N)`, `∀ N ≥ 4`).**
For every `N ≥ 4`, `highStart N` and `lowStart N` are explicit odd positive integers such that:
1. Both strictly descend (`2 * 3 ^ N - 1 < highStart N < lowStart N`) to the **exact same** odd endpoint
   `2 * 3 ^ N - 1` at shortcut step `E N` (`T₁^[E N] (highStart N) = T₁^[E N] (lowStart N) = 2 * 3 ^ N - 1`,
   and `syracuse^[N] (highStart N) = syracuse^[N] (lowStart N) = 2 * 3 ^ N - 1`).
2. Both have the **exact same** shortcut duration `E N` and **exact same** odd count
   `oddCount (highStart N) (E N) = oddCount (lowStart N) (E N) = N`.
3. Both have the **exact same** binary bit-length and share their **top `N` binary digits** (all `1`s):
   `highStart N / 2 ^ (E N + 1 - N) = 2 ^ N - 1` and `lowStart N / 2 ^ (E N + 1 - N) = 2 ^ N - 1`.
4. Yet along `highStart N`'s `N` Syracuse odd sites, every odd site is `≡ 2 (mod 3)` (all-middle path),
   whereas along `lowStart N`'s `N` Syracuse odd sites, every 2-adic valuation step lies in `{3, 7, 9, 15}`
   (odd `≥ 3`) and every odd site before `2 * 3 ^ N - 1` is `≡ 2 (mod 9)`. -/
theorem matched_endpoint_descending_pair {N : ℕ} (hN : 4 ≤ N) :
    (highStart N) % 2 = 1 ∧
    (lowStart N) % 2 = 1 ∧
    2 * 3 ^ N - 1 < highStart N ∧
    highStart N < lowStart N ∧
    T₁^[E N] (highStart N) = 2 * 3 ^ N - 1 ∧
    T₁^[E N] (lowStart N) = 2 * 3 ^ N - 1 ∧
    syracuse^[N] (highStart N) = 2 * 3 ^ N - 1 ∧
    syracuse^[N] (lowStart N) = 2 * 3 ^ N - 1 ∧
    oddCount (highStart N) (E N) = N ∧
    oddCount (lowStart N) (E N) = N ∧
    highStart N / 2 ^ (E N + 1 - N) = 2 ^ N - 1 ∧
    lowStart N / 2 ^ (E N + 1 - N) = 2 ^ N - 1 ∧
    (∀ j < N, (syracuse^[j] (highStart N)) % 2 = 1 ∧ (syracuse^[j] (highStart N)) % 3 = 2) ∧
    (∀ t < E N, T₁^[t] (highStart N) % 2 = 1 → T₁^[t] (highStart N) % 3 = 2) ∧
    (∀ j < N,
      (syracuse^[j] (lowStart N)) % 2 = 1 ∧
      (syracuse^[j] (lowStart N)) % 9 = 2 ∧
      padicValNat 2 (3 * syracuse^[j] (lowStart N) + 1) ∈ ({3, 7, 9, 15} : Finset ℕ)) ∧
    (∀ t < E N, T₁^[t] (lowStart N) % 2 = 1 → T₁^[t] (lowStart N) % 9 = 2) := by
  have hEnd := targetEndpoint_mod27 (by omega : 3 ≤ N)
  obtain ⟨hEge, _⟩ := E_ge_and_parity (by omega : 3 ≤ N)
  obtain ⟨hv_low, _⟩ := lowQsAux_valid_and_mod9 N hEnd.1 hEnd.2
  have hv_high := highQs_valid hN
  obtain ⟨hlen_high, hsum_high⟩ := highQs_length_and_sum hN
  have hlen_low : (lowQs N).length = N := lowQsAux_length N (targetEndpoint N)
  have hspec_high := backPath_spec (highQs N) (targetEndpoint N) hv_high
  have hspec_low := backPath_spec (lowQs N) (targetEndpoint N) hv_low
  have hThigh : T₁^[E N] (highStart N) = 2 * 3 ^ N - 1 := by
    simpa [highStart, targetEndpoint, hsum_high] using hspec_high.2.2.1
  have hTlow : T₁^[E N] (lowStart N) = 2 * 3 ^ N - 1 := by
    simpa [lowStart, E, targetEndpoint] using hspec_low.2.2.1
  have hShigh : syracuse^[N] (highStart N) = 2 * 3 ^ N - 1 := by
    simpa [highStart, targetEndpoint, hlen_high] using hspec_high.2.2.2.2.1
  have hSlow : syracuse^[N] (lowStart N) = 2 * 3 ^ N - 1 := by
    simpa [lowStart, targetEndpoint, hlen_low] using hspec_low.2.2.2.2.1
  have hchigh : oddCount (highStart N) (E N) = N := by
    simpa [highStart, hsum_high, hlen_high] using hspec_high.2.2.2.1
  have hclow : oddCount (lowStart N) (E N) = N := by
    simpa [lowStart, E, hlen_low] using hspec_low.2.2.2.1
  have hdiv_high : highStart N / 2 ^ (E N + 1 - N) = 2 ^ N - 1 :=
    div_two_pow_eq_of_endpoint (by omega) hThigh hchigh
  have hdiv_low : lowStart N / 2 ^ (E N + 1 - N) = 2 ^ N - 1 :=
    div_two_pow_eq_of_endpoint (by omega) hTlow hclow
  have hsyr_high : ∀ j < N,
      (syracuse^[j] (highStart N)) % 2 = 1 ∧ (syracuse^[j] (highStart N)) % 3 = 2 := by
    intro j hj
    have hj' : j < (highQs N).length := by omega
    obtain ⟨_, ho2, ho3, _⟩ := hspec_high.2.2.2.2.2.1 j hj'
    exact ⟨ho2, ho3⟩
  have hT_high_mod3 : ∀ t < E N, T₁^[t] (highStart N) % 2 = 1 → T₁^[t] (highStart N) % 3 = 2 := by
    intro t ht htodd
    have ht' : t < (highQs N).sum := by omega
    obtain ⟨j, hj, heq⟩ := hspec_high.2.2.2.2.2.2 t ht' htodd
    have heq' : T₁^[t] (highStart N) = syracuse^[j] (highStart N) := heq
    rw [heq']
    exact (hsyr_high j (by omega)).2
  have hsyr_low : ∀ j < N,
      (syracuse^[j] (lowStart N)) % 2 = 1 ∧
      (syracuse^[j] (lowStart N)) % 9 = 2 ∧
      padicValNat 2 (3 * syracuse^[j] (lowStart N) + 1) ∈ ({3, 7, 9, 15} : Finset ℕ) := by
    intro j hj
    have hj' : j < (lowQs N).length := by omega
    obtain ⟨hdrop, ho2, _, q, hqmem, hpad⟩ := hspec_low.2.2.2.2.2.1 j hj'
    have hmod9 : (syracuse^[j] (lowStart N)) % 9 = 2 := by
      change (syracuse^[j] (backPath (lowQs N) (targetEndpoint N))) % 9 = 2
      rw [hdrop]
      unfold lowQs
      rw [lowQsAux_drop]
      exact (lowQsAux_valid_and_mod9 (N - j) hEnd.1 hEnd.2).2 (by omega)
    refine ⟨ho2, hmod9, ?_⟩
    have hpad' : padicValNat 2 (3 * syracuse^[j] (lowStart N) + 1) = q := hpad
    rw [hpad']
    exact lowQsAux_mem N (targetEndpoint N) q hqmem
  have hT_low_mod9 : ∀ t < E N, T₁^[t] (lowStart N) % 2 = 1 → T₁^[t] (lowStart N) % 9 = 2 := by
    intro t ht htodd
    obtain ⟨j, hj, heq⟩ := hspec_low.2.2.2.2.2.2 t ht htodd
    have heq' : T₁^[t] (lowStart N) = syracuse^[j] (lowStart N) := heq
    rw [heq']
    exact (hsyr_low j (by omega)).2.1
  exact ⟨hspec_high.1, hspec_low.1, endpoint_lt_highStart hN, highStart_lt_lowStart hN,
    hThigh, hTlow, hShigh, hSlow, hchigh, hclow, hdiv_high, hdiv_low,
    hsyr_high, hT_high_mod3, hsyr_low, hT_low_mod9⟩

end Collatz.GeneralizedFilter

