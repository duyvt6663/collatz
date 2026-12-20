import Collatz.Affine

/-
Lean proof of the project's target statement `Collatz.TerrasEverett`, with uniform and quantitative forms.
Written by Linh's Claude agent (Claude, Fable 5.2), December 2026. Checked on Lean v4.33.0 with Mathlib.
-/
/-!
# Terras (1976) and Everett (1977): almost every number has a finite stopping time

This file proves the project's target statement `Collatz.TerrasEverett` (`Collatz/Statements.lean`): the set of
`n` whose Collatz orbit eventually falls below `n` has natural density one.

The proof is elementary and uses only the exact arithmetic of `Collatz/Affine.lean`.

* `parity_add_two_pow`: the two lifts `r` and `r + 2 ^ k` of a residue modulo `2 ^ k` have opposite parities at
  step `k`. So the `2 ^ (k + 1)` residues split into pairs whose odd counts are `c` and `c + 1`
  (`sum_oddCount_succ`).
* `sum_weight`: `∑ a ^ c * b ^ (k - c) = (a + b) ^ k` over the residues below `2 ^ k`, `c` the odd count: the odd
  count is binomially distributed.
* `sum_sq_oddCount`: `∑ (2 c - k) ^ 2 = k * 2 ^ k`, the variance.
* `card_bad_mul_le`: Chebyshev. At most `16 * 2 ^ k / k` residues have more than `5 k / 8` odd steps.
* `iterate_lt_of_contracting`: if `3 ^ c < 2 ^ k` for the residue of `n ≥ 3 ^ k`, then `T₁^[k] n < n`.
  Residues with at most `5 k / 8` odd steps qualify, because `3 ^ 5 < 2 ^ 8`.
* `naturalDensityOne_of_residues`: a property that holds for all large `n` outside at most `16 * 2 ^ k / k`
  residues modulo `2 ^ k`, for every `k`, has natural density one.
* `terrasEverett : TerrasEverett`.
-/

namespace Collatz
namespace Terras

open Finset Filter Topology Collatz.Cycles Collatz.Affine

/-! ## Pairs of lifts -/

/-- The lifts `r` and `r + 2 ^ k` of a residue have opposite parities at step `k`. -/
lemma parity_add_two_pow (k r : ℕ) : T₁^[k] (r + 2 ^ k) % 2 = 1 - T₁^[k] r % 2 := by
  have h := iterate_add_two_pow_mul r 1 k
  simp only [mul_one] at h
  have h3 : 3 ^ oddCount r k % 2 = 1 := by simp [Nat.pow_mod]
  rw [h]
  omega

/-- Summing a function of the odd count of `k + 1` steps over the residues below `2 ^ (k + 1)`: each residue
`r` below `2 ^ k` contributes its two lifts, with odd counts `c` and `c + 1`. -/
lemma sum_oddCount_succ {M : Type*} [AddCommMonoid M] (k : ℕ) (Φ : ℕ → M) :
    ∑ u ∈ range (2 ^ (k + 1)), Φ (oddCount u (k + 1)) =
      ∑ r ∈ range (2 ^ k), (Φ (oddCount r k) + Φ (oddCount r k + 1)) := by
  have e : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  rw [e, sum_range_add, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  have hmod : 2 ^ k + r ≡ r [MOD 2 ^ k] := by unfold Nat.ModEq; simp
  have hc : oddCount (2 ^ k + r) k = oddCount r k := oddCount_eq_of_modEq hmod
  have hp := parity_add_two_pow k r
  rw [Nat.add_comm r (2 ^ k)] at hp
  rw [oddCount_succ, oddCount_succ, hc, hp]
  rcases Nat.mod_two_eq_zero_or_one (T₁^[k] r) with h | h
  · rw [h, Nat.sub_zero, Nat.add_zero]
  · rw [h, Nat.sub_self, Nat.add_zero]
    exact add_comm _ _

/-- **The odd count is binomially distributed.** Over the residues below `2 ^ k`,
`∑ a ^ c * b ^ (k - c) = (a + b) ^ k`, where `c` is the number of odd steps among the first `k`. -/
theorem sum_weight (a b k : ℕ) :
    ∑ r ∈ range (2 ^ k), a ^ oddCount r k * b ^ (k - oddCount r k) = (a + b) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_oddCount_succ k (fun c => a ^ c * b ^ (k + 1 - c)), pow_succ, ← ih, sum_mul]
    refine sum_congr rfl fun r _ => ?_
    have hc := oddCount_le r k
    have e1 : k + 1 - oddCount r k = (k - oddCount r k) + 1 := by omega
    have e2 : k + 1 - (oddCount r k + 1) = k - oddCount r k := by omega
    rw [e1, e2, pow_succ, pow_succ]
    ring

/-- **Variance of the odd count.** `∑ (2 c - k) ^ 2 = k * 2 ^ k` over the residues below `2 ^ k`. -/
theorem sum_sq_oddCount (k : ℕ) :
    ∑ r ∈ range (2 ^ k), (2 * (oddCount r k : ℤ) - (k : ℤ)) ^ 2 = (k : ℤ) * 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_oddCount_succ k (fun c => (2 * (c : ℤ) - ((k + 1 : ℕ) : ℤ)) ^ 2)]
    have hpair : ∀ r ∈ range (2 ^ k),
        (2 * (oddCount r k : ℤ) - ((k + 1 : ℕ) : ℤ)) ^ 2
          + (2 * ((oddCount r k + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)) ^ 2
        = 2 * (2 * (oddCount r k : ℤ) - (k : ℤ)) ^ 2 + 2 := by
      intro r _
      push_cast
      ring
    rw [sum_congr rfl hpair, sum_add_distrib, ← mul_sum, ih]
    simp only [sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring

/-! ## Chebyshev: few residues have many odd steps -/

/-- **Chebyshev bound.** The residues below `2 ^ k` with more than `5 k / 8` odd steps number at most
`16 * 2 ^ k / k`. -/
theorem card_bad_mul_le (k : ℕ) :
    ((range (2 ^ k)).filter (fun r => 5 * k < 8 * oddCount r k)).card * k ≤ 16 * 2 ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hkpos : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  have h1 : ∀ r ∈ (range (2 ^ k)).filter (fun r => 5 * k < 8 * oddCount r k),
      (k : ℤ) ^ 2 ≤ 16 * (2 * (oddCount r k : ℤ) - (k : ℤ)) ^ 2 := by
    intro r hr
    have h := (mem_filter.mp hr).2
    have h8 : 5 * (k : ℤ) < 8 * (oddCount r k : ℤ) := by exact_mod_cast h
    have hx : (k : ℤ) ≤ 4 * (2 * (oddCount r k : ℤ) - (k : ℤ)) := by linarith
    have hsq := mul_le_mul hx hx hkpos.le (by linarith)
    calc (k : ℤ) ^ 2 = (k : ℤ) * (k : ℤ) := by ring
      _ ≤ 4 * (2 * (oddCount r k : ℤ) - (k : ℤ)) * (4 * (2 * (oddCount r k : ℤ) - (k : ℤ))) := hsq
      _ = 16 * (2 * (oddCount r k : ℤ) - (k : ℤ)) ^ 2 := by ring
  have h2 : (((range (2 ^ k)).filter (fun r => 5 * k < 8 * oddCount r k)).card : ℤ) * (k : ℤ) ^ 2
      ≤ 16 * ((k : ℤ) * 2 ^ k) := by
    calc (((range (2 ^ k)).filter (fun r => 5 * k < 8 * oddCount r k)).card : ℤ) * (k : ℤ) ^ 2
        = ∑ _r ∈ (range (2 ^ k)).filter (fun r => 5 * k < 8 * oddCount r k), (k : ℤ) ^ 2 := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ (range (2 ^ k)).filter (fun r => 5 * k < 8 * oddCount r k),
            16 * (2 * (oddCount r k : ℤ) - (k : ℤ)) ^ 2 := sum_le_sum h1
      _ ≤ ∑ r ∈ range (2 ^ k), 16 * (2 * (oddCount r k : ℤ) - (k : ℤ)) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ = 16 * ((k : ℤ) * 2 ^ k) := by rw [← mul_sum, sum_sq_oddCount]
  have h3 : (((range (2 ^ k)).filter (fun r => 5 * k < 8 * oddCount r k)).card : ℤ) * (k : ℤ) * (k : ℤ)
      ≤ 16 * 2 ^ k * (k : ℤ) := by nlinarith [h2]
  have h4 := le_of_mul_le_mul_right h3 hkpos
  exact_mod_cast h4

/-! ## Residues with few odd steps contract -/

/-- `3 ^ 5 < 2 ^ 8`: at most `5 k / 8` odd steps among `k` give a multiplier below one. -/
lemma three_pow_lt_two_pow {k c : ℕ} (hk : 0 < k) (h : 8 * c ≤ 5 * k) : 3 ^ c < 2 ^ k := by
  by_contra hcon
  have hle : 2 ^ k ≤ 3 ^ c := not_lt.mp hcon
  have h1 : (2 ^ k) ^ 8 ≤ (3 ^ c) ^ 8 := Nat.pow_le_pow_left hle 8
  have h2 : (3 : ℕ) ^ (8 * c) ≤ 3 ^ (5 * k) := Nat.pow_le_pow_right (by norm_num) h
  have h3 : (3 : ℕ) ^ (5 * k) < 2 ^ (8 * k) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left (by norm_num) (by omega)
  have e1 : (2 ^ k) ^ 8 = 2 ^ (8 * k) := by rw [← pow_mul, mul_comm]
  have e2 : (3 ^ c) ^ 8 = 3 ^ (8 * c) := by rw [← pow_mul, mul_comm]
  rw [e1, e2] at h1
  exact absurd (lt_of_le_of_lt (h1.trans h2) h3) (lt_irrefl _)

/-- The numerator of `L` steps is at most `3 ^ L - 2 ^ L`. -/
lemma numer_add_two_pow_le (n L : ℕ) : numer n L + 2 ^ L ≤ 3 ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hxy : 2 ^ L ≤ 3 ^ L := Nat.pow_le_pow_left (by norm_num) L
    rw [numer_succ, pow_succ, pow_succ]
    rcases Nat.mod_two_eq_zero_or_one (T₁^[L] n) with h | h
    · rw [h]
      simp only [pow_zero, one_mul, zero_mul, add_zero]
      omega
    · rw [h]
      simp only [pow_one, one_mul]
      omega

/-- **Descent on contracting residues.** If the residue of `n ≥ 3 ^ k` modulo `2 ^ k` has `3 ^ c < 2 ^ k`,
then `T₁^[k] n < n`. -/
theorem iterate_lt_of_contracting {k n : ℕ} (hn : 3 ^ k ≤ n)
    (h : 3 ^ oddCount (n % 2 ^ k) k < 2 ^ k) : T₁^[k] n < n := by
  have hmod : n % 2 ^ k ≡ n [MOD 2 ^ k] := Nat.mod_modEq _ _
  rw [oddCount_eq_of_modEq hmod] at h
  have haff := two_pow_mul_iterate n k
  have hF := numer_add_two_pow_le n k
  have h2 : 0 < 2 ^ k := by positivity
  have h5 : numer n k < n := by omega
  have h4 : (3 ^ oddCount n k + 1) * n ≤ 2 ^ k * n := Nat.mul_le_mul_right n h
  have h3 : 3 ^ oddCount n k * n + numer n k < 2 ^ k * n := by nlinarith [h4, h5]
  rw [← haff] at h3
  exact lt_of_mul_lt_mul_left h3 (Nat.zero_le _)

/-- A drop of the shortcut map gives a finite stopping time for the Collatz map. -/
lemma stoppingTime_lt_top_of_T₁ {k n : ℕ} (hk : 0 < k) (h : T₁^[k] n < n) : stoppingTime n < ⊤ := by
  obtain ⟨j, hj, hjeq⟩ := exists_iterate_T_eq_iterate_T₁ k n
  have hex : ∃ i : ℕ, 0 < i ∧ T^[i] n < n := ⟨j, by omega, by rw [hjeq]; exact h⟩
  unfold stoppingTime
  rw [dif_pos hex]
  exact ENat.natCast_lt_top _

/-! ## Terras in short intervals -/

/-- **Terras in short intervals.** Among any `2 ^ k` consecutive integers that are all at least `3 ^ k`, at
most `16 * 2 ^ k / k` fail to drop below themselves within `k` shortcut steps. The bound does not depend on
where the interval sits. -/
theorem card_not_drop_interval_mul_le (k a : ℕ) (ha : 3 ^ k ≤ a) :
    ((Ico a (a + 2 ^ k)).filter (fun n => ¬ T₁^[k] n < n)).card * k ≤ 16 * 2 ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hle : ((Ico a (a + 2 ^ k)).filter (fun n => ¬ T₁^[k] n < n)).card ≤
      ((range (2 ^ k)).filter (fun r => 5 * k < 8 * oddCount r k)).card := by
    refine card_le_card_of_injOn (fun n => n % 2 ^ k) ?_ ?_
    · intro n hn
      obtain ⟨hnI, hnot⟩ := mem_filter.mp hn
      have hna : 3 ^ k ≤ n := le_trans ha (mem_Ico.mp hnI).1
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
      by_contra hcon
      exact hnot (iterate_lt_of_contracting hna (three_pow_lt_two_pow hk (not_lt.mp hcon)))
    · intro x hx y hy hxy
      have hx' := mem_Ico.mp (mem_filter.mp hx).1
      have hy' := mem_Ico.mp (mem_filter.mp hy).1
      have hmod : x % 2 ^ k = y % 2 ^ k := hxy
      rcases le_total x y with hle | hle
      · have hd : 2 ^ k ∣ y - x := (Nat.modEq_iff_dvd' hle).mp hmod
        have h0 : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
        omega
      · have hd : 2 ^ k ∣ x - y := (Nat.modEq_iff_dvd' hle).mp hmod.symm
        have h0 : x - y = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
        omega
  exact le_trans (Nat.mul_le_mul_right k hle) (card_bad_mul_le k)

/-! ## An exponential bound: non-contracting residues are exponentially rare -/

/-- `(7/4) ^ 2 > 3`: a residue with `2 ^ (2 j) ≤ 3 ^ c` has weight `7 ^ c * 4 ^ (2 j - c)` at least
`2 ^ j * 4 ^ (2 j)`. -/
lemma weight_lower {j c : ℕ} (hc : c ≤ 2 * j) (h : 2 ^ (2 * j) ≤ 3 ^ c) :
    2 ^ j * 4 ^ (2 * j) ≤ 7 ^ c * 4 ^ (2 * j - c) := by
  have h1 : (2 ^ j * 4 ^ c) ^ 2 ≤ (7 ^ c) ^ 2 := by
    have e1 : (2 ^ j * 4 ^ c) ^ 2 = 2 ^ (2 * j) * 16 ^ c := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j 2, mul_comm c 2, pow_mul 4 2 c]
      norm_num
    have e2 : (7 ^ c) ^ 2 = 49 ^ c := by
      rw [← pow_mul, mul_comm c 2, pow_mul]
      norm_num
    rw [e1, e2]
    calc 2 ^ (2 * j) * 16 ^ c ≤ 3 ^ c * 16 ^ c := Nat.mul_le_mul_right _ h
      _ = 48 ^ c := by rw [← mul_pow]; norm_num
      _ ≤ 49 ^ c := Nat.pow_le_pow_left (by norm_num) c
  have h2 : 2 ^ j * 4 ^ c ≤ 7 ^ c := (Nat.pow_le_pow_iff_left (by norm_num)).mp h1
  have e3 : 4 ^ (2 * j) = 4 ^ c * 4 ^ (2 * j - c) := by
    rw [← pow_add]
    congr 1
    omega
  calc 2 ^ j * 4 ^ (2 * j) = 2 ^ j * 4 ^ c * 4 ^ (2 * j - c) := by rw [e3]; ring
    _ ≤ 7 ^ c * 4 ^ (2 * j - c) := Nat.mul_le_mul_right _ h2

/-- **Exponential (Chernoff) bound.** The residues below `2 ^ (2 j)` whose multiplier over `2 j` steps is at
least one have proportion at most `(121 / 128) ^ j`:
`#bad * (2 ^ j * 4 ^ (2 j)) ≤ 121 ^ j`. -/
theorem card_noncontracting_mul_le (j : ℕ) :
    ((range (2 ^ (2 * j))).filter (fun r => 2 ^ (2 * j) ≤ 3 ^ oddCount r (2 * j))).card
      * (2 ^ j * 4 ^ (2 * j)) ≤ 121 ^ j := by
  have hw := sum_weight 7 4 (2 * j)
  have h121 : (7 + 4) ^ (2 * j) = 121 ^ j := by
    rw [pow_mul]
    norm_num
  rw [h121] at hw
  calc ((range (2 ^ (2 * j))).filter (fun r => 2 ^ (2 * j) ≤ 3 ^ oddCount r (2 * j))).card
        * (2 ^ j * 4 ^ (2 * j))
      = ∑ _r ∈ (range (2 ^ (2 * j))).filter (fun r => 2 ^ (2 * j) ≤ 3 ^ oddCount r (2 * j)),
          2 ^ j * 4 ^ (2 * j) := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ r ∈ (range (2 ^ (2 * j))).filter (fun r => 2 ^ (2 * j) ≤ 3 ^ oddCount r (2 * j)),
          7 ^ oddCount r (2 * j) * 4 ^ (2 * j - oddCount r (2 * j)) :=
        sum_le_sum fun r hr => weight_lower (oddCount_le r (2 * j)) (mem_filter.mp hr).2
    _ ≤ ∑ r ∈ range (2 ^ (2 * j)), 7 ^ oddCount r (2 * j) * 4 ^ (2 * j - oddCount r (2 * j)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = 121 ^ j := hw

/-! ## Merging non-descending starts are close (N539 §2) -/

/-- For a non-descending start, one whose multiplier `3 ^ c / 2 ^ i` is at least one at every date `i ≤ L`,
the additive part is at most a third per odd step, measured at the end: `3 * numer n L ≤ c * 3 ^ c`. -/
theorem three_mul_numer_le_of_nondescending (n L : ℕ)
    (h : ∀ i ≤ L, 2 ^ i ≤ 3 ^ oddCount n i) :
    3 * numer n L ≤ oddCount n L * 3 ^ oddCount n L := by
  induction L with
  | zero => simp
  | succ L ih =>
    have ih' := ih (fun i hi => h i (by omega))
    have hL := h L (by omega)
    rw [numer_succ, oddCount_succ]
    rcases Nat.mod_two_eq_zero_or_one (T₁^[L] n) with hp | hp
    · rw [hp]
      simp only [pow_zero, one_mul, zero_mul, add_zero]
      exact ih'
    · rw [hp]
      simp only [one_mul, pow_succ]
      nlinarith [ih', hL]

/-- **Merging non-descending starts are close.** If two non-descending starts have the same odd count over
`L` steps and the same image `T₁^[L]`, they differ by at most `L / 3`. -/
theorem three_mul_sub_le_of_merge {x y L : ℕ}
    (hy : ∀ i ≤ L, 2 ^ i ≤ 3 ^ oddCount y i)
    (hc : oddCount x L = oddCount y L) (hT : T₁^[L] x = T₁^[L] y) : 3 * (x - y) ≤ L := by
  rcases le_total x y with hle | hle
  · have h0 : x - y = 0 := Nat.sub_eq_zero_of_le hle
    rw [h0]
    exact Nat.zero_le _
  have hax := two_pow_mul_iterate x L
  have hay := two_pow_mul_iterate y L
  rw [hT, hc] at hax
  have hFy := three_mul_numer_le_of_nondescending y L hy
  have hcL := oddCount_le y L
  have hpos : 0 < 3 ^ oddCount y L := by positivity
  -- 3^c * x + F_x = 3^c * y + F_y, so 3^c * (x - y) ≤ F_y
  have h1 : 3 ^ oddCount y L * (x - y) ≤ numer y L := by
    have e : 3 ^ oddCount y L * x = 3 ^ oddCount y L * y + 3 ^ oddCount y L * (x - y) := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' hle]
    omega
  have h2 : 3 ^ oddCount y L * (3 * (x - y)) ≤ 3 ^ oddCount y L * oddCount y L := by
    calc 3 ^ oddCount y L * (3 * (x - y)) = 3 * (3 ^ oddCount y L * (x - y)) := by ring
      _ ≤ 3 * numer y L := Nat.mul_le_mul_left 3 h1
      _ ≤ oddCount y L * 3 ^ oddCount y L := hFy
      _ = 3 ^ oddCount y L * oddCount y L := by ring
  exact le_trans (Nat.le_of_mul_le_mul_left h2 hpos) hcL

/-! ## Natural density -/

/-- At most `(N / M + 1) * |R|` numbers below `N` have their residue modulo `M` in `R`. -/
lemma card_filter_mod_mem_le (M : ℕ) (R : Finset ℕ) (N : ℕ) :
    ((range N).filter (fun n => n % M ∈ R)).card ≤ (N / M + 1) * R.card := by
  have hle : ((range N).filter (fun n => n % M ∈ R)).card ≤ (range (N / M + 1) ×ˢ R).card := by
    refine card_le_card_of_injOn (fun n => (n / M, n % M)) ?_ ?_
    · intro n hn
      have hn' := mem_filter.mp hn
      refine mem_product.mpr ⟨mem_range.mpr ?_, hn'.2⟩
      have hdiv : n / M ≤ N / M := Nat.div_le_div_right (le_of_lt (mem_range.mp hn'.1))
      show n / M < N / M + 1
      omega
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      calc a = M * (a / M) + a % M := (Nat.div_add_mod a M).symm
        _ = M * (b / M) + b % M := by rw [hab.1, hab.2]
        _ = b := Nat.div_add_mod b M
  rwa [card_product, card_range] at hle

/-! ## Uniform and quantitative forms -/

/-- No drop while the multiplier is at least one: if `2 ^ j ≤ 3 ^ c` then `n ≤ T₁^[j] n`. -/
theorem le_iterate_of_noncontracting {j n : ℕ} (h : 2 ^ j ≤ 3 ^ oddCount n j) : n ≤ T₁^[j] n := by
  have haff := two_pow_mul_iterate n j
  have h1 : 2 ^ j * n ≤ 2 ^ j * T₁^[j] n := by
    rw [haff]
    calc 2 ^ j * n ≤ 3 ^ oddCount n j * n := Nat.mul_le_mul_right n h
      _ ≤ 3 ^ oddCount n j * n + numer n j := Nat.le_add_right _ _
  exact Nat.le_of_mul_le_mul_left h1 (by positivity)

/-- Reduction modulo `M` is injective on `M` consecutive integers. -/
lemma eq_of_mod_eq_of_mem_Ico {M a x y : ℕ} (hx : x ∈ Ico a (a + M)) (hy : y ∈ Ico a (a + M))
    (h : x % M = y % M) : x = y := by
  have hx' := mem_Ico.mp hx
  have hy' := mem_Ico.mp hy
  rcases le_total x y with hle | hle
  · have hd : M ∣ y - x := (Nat.modEq_iff_dvd' hle).mp h
    have h0 : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega
  · have hd : M ∣ x - y := (Nat.modEq_iff_dvd' hle).mp h.symm
    have h0 : x - y = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega

/-- **The elementary exponent, uniformly in the interval.** Among any `4 ^ j` consecutive integers, those
whose multiplier over `2 j` steps is at least one have proportion at most `(121 / 128) ^ j`. Every
non-descending start is among them, so this bounds the count `H(2j, 2j)` of N539 for every translate, with
exponent `log₂ (121 / 32) / 2 = 0.9595`. -/
theorem card_noncontracting_interval_mul_le (j a : ℕ) :
    ((Ico a (a + 2 ^ (2 * j))).filter (fun n => 2 ^ (2 * j) ≤ 3 ^ oddCount n (2 * j))).card
      * (2 ^ j * 4 ^ (2 * j)) ≤ 121 ^ j := by
  have hle : ((Ico a (a + 2 ^ (2 * j))).filter (fun n => 2 ^ (2 * j) ≤ 3 ^ oddCount n (2 * j))).card ≤
      ((range (2 ^ (2 * j))).filter (fun r => 2 ^ (2 * j) ≤ 3 ^ oddCount r (2 * j))).card := by
    refine card_le_card_of_injOn (fun n => n % 2 ^ (2 * j)) ?_ ?_
    · intro n hn
      obtain ⟨_, hbad⟩ := mem_filter.mp hn
      have hmod : n % 2 ^ (2 * j) ≡ n [MOD 2 ^ (2 * j)] := Nat.mod_modEq _ _
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
      show 2 ^ (2 * j) ≤ 3 ^ oddCount (n % 2 ^ (2 * j)) (2 * j)
      rw [oddCount_eq_of_modEq hmod]
      exact hbad
    · intro x hx y hy hxy
      exact eq_of_mod_eq_of_mem_Ico (mem_filter.mp hx).1 (mem_filter.mp hy).1 hxy
  exact le_trans (Nat.mul_le_mul_right _ hle) (card_noncontracting_mul_le j)

/-- **Power saving.** Below `16 ^ j`, the numbers that do not drop below themselves within `2 j` shortcut
steps number at most `9 ^ j + 2 * (121 / 8) ^ j`. With `N = 16 ^ j` that is `O(N ^ 0.98)`. -/
theorem card_not_drop_mul_le (j : ℕ) :
    ((range (16 ^ j)).filter (fun n => ¬ T₁^[2 * j] n < n)).card * 8 ^ j ≤ 72 ^ j + 2 * 121 ^ j := by
  have e4 : (2 : ℕ) ^ (2 * j) = 4 ^ j := by rw [pow_mul]; norm_num
  have e9 : (3 : ℕ) ^ (2 * j) = 9 ^ j := by rw [pow_mul]; norm_num
  have e16 : (16 : ℕ) ^ j = 4 ^ j * 2 ^ (2 * j) := by rw [e4, ← mul_pow]; norm_num
  have hsub : (range (16 ^ j)).filter (fun n => ¬ T₁^[2 * j] n < n) ⊆
      range (9 ^ j) ∪ (range (16 ^ j)).filter (fun n => n % 2 ^ (2 * j) ∈
        (range (2 ^ (2 * j))).filter (fun r => 2 ^ (2 * j) ≤ 3 ^ oddCount r (2 * j))) := by
    intro n hn
    obtain ⟨hnN, hnot⟩ := mem_filter.mp hn
    by_cases h9 : n < 9 ^ j
    · exact mem_union_left _ (mem_range.mpr h9)
    · refine mem_union_right _ (mem_filter.mpr ⟨hnN, mem_filter.mpr
        ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩⟩)
      by_contra hcon
      have h3 : 3 ^ (2 * j) ≤ n := by rw [e9]; exact not_lt.mp h9
      exact hnot (iterate_lt_of_contracting h3 (not_le.mp hcon))
  have hcard : ((range (16 ^ j)).filter (fun n => ¬ T₁^[2 * j] n < n)).card ≤
      9 ^ j + (4 ^ j + 1) * ((range (2 ^ (2 * j))).filter
        (fun r => 2 ^ (2 * j) ≤ 3 ^ oddCount r (2 * j))).card := by
    have hdiv : 16 ^ j / 2 ^ (2 * j) = 4 ^ j := by
      rw [e16]
      exact Nat.mul_div_cancel _ (by positivity)
    have hmod := card_filter_mod_mem_le (2 ^ (2 * j))
      ((range (2 ^ (2 * j))).filter (fun r => 2 ^ (2 * j) ≤ 3 ^ oddCount r (2 * j))) (16 ^ j)
    rw [hdiv] at hmod
    calc ((range (16 ^ j)).filter (fun n => ¬ T₁^[2 * j] n < n)).card
        ≤ (range (9 ^ j) ∪ (range (16 ^ j)).filter (fun n => n % 2 ^ (2 * j) ∈
            (range (2 ^ (2 * j))).filter (fun r => 2 ^ (2 * j) ≤ 3 ^ oddCount r (2 * j)))).card :=
          card_le_card hsub
      _ ≤ (range (9 ^ j)).card + ((range (16 ^ j)).filter (fun n => n % 2 ^ (2 * j) ∈
            (range (2 ^ (2 * j))).filter (fun r => 2 ^ (2 * j) ≤ 3 ^ oddCount r (2 * j)))).card :=
          card_union_le _ _
      _ ≤ 9 ^ j + (4 ^ j + 1) * ((range (2 ^ (2 * j))).filter
            (fun r => 2 ^ (2 * j) ≤ 3 ^ oddCount r (2 * j))).card := by
          rw [card_range]
          exact Nat.add_le_add_left hmod _
  have hbad := card_noncontracting_mul_le j
  generalize ((range (2 ^ (2 * j))).filter (fun r => 2 ^ (2 * j) ≤ 3 ^ oddCount r (2 * j))).card = b
    at hcard hbad
  generalize ((range (16 ^ j)).filter (fun n => ¬ T₁^[2 * j] n < n)).card = c at hcard
  have e72 : (72 : ℕ) ^ j = 9 ^ j * 8 ^ j := by rw [← mul_pow]; norm_num
  have e32 : (2 : ℕ) ^ j * 4 ^ (2 * j) = 8 ^ j * 4 ^ j := by
    rw [pow_mul]
    norm_num
    rw [← mul_pow, ← mul_pow]
    norm_num
  rw [e32] at hbad
  have h1 : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by norm_num)
  calc c * 8 ^ j ≤ (9 ^ j + (4 ^ j + 1) * b) * 8 ^ j := Nat.mul_le_mul_right _ hcard
    _ = 9 ^ j * 8 ^ j + (4 ^ j + 1) * (b * 8 ^ j) := by ring
    _ ≤ 9 ^ j * 8 ^ j + (2 * 4 ^ j) * (b * 8 ^ j) := by
        apply Nat.add_le_add_left
        exact Nat.mul_le_mul_right _ (by omega)
    _ = 9 ^ j * 8 ^ j + 2 * (b * (8 ^ j * 4 ^ j)) := by ring
    _ ≤ 9 ^ j * 8 ^ j + 2 * 121 ^ j := by
        apply Nat.add_le_add_left
        exact Nat.mul_le_mul_left 2 hbad
    _ = 72 ^ j + 2 * 121 ^ j := by rw [e72]

/-- **Power saving for infinite stopping time.** For `j ≥ 1`, at most `9 ^ j + 2 * (121 / 8) ^ j` numbers
below `16 ^ j` have no finite stopping time. -/
theorem card_stoppingTime_top_mul_le {j : ℕ} (hj : 0 < j) :
    (open Classical in ((range (16 ^ j)).filter (fun n => stoppingTime n = ⊤)).card) * 8 ^ j
      ≤ 72 ^ j + 2 * 121 ^ j := by
  classical
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (card_not_drop_mul_le j)
  intro n hn
  obtain ⟨hnN, htop⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hnN, fun hdrop => ?_⟩
  have hlt := stoppingTime_lt_top_of_T₁ (by omega : 0 < 2 * j) hdrop
  rw [htop] at hlt
  exact lt_irrefl _ hlt

/-- **Density one from residue classes.** Suppose that for every `k ≥ 1` the property `P` holds for all
`n ≥ B` whose residue modulo `2 ^ k` avoids a set of at most `16 * 2 ^ k / k` residues. Then `P` has natural
density one. -/
theorem naturalDensityOne_of_residues (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ k : ℕ, 0 < k → ∃ (R : Finset ℕ) (B : ℕ), R.card * k ≤ 16 * 2 ^ k ∧
      ∀ n, B ≤ n → n % 2 ^ k ∉ R → P n) : NaturalDensityOne P := by
  unfold NaturalDensityOne
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (32 / ε)
  have hkpos : 0 < k := by
    have h0 : (0 : ℝ) < 32 / ε := by positivity
    exact_mod_cast lt_trans h0 hk
  obtain ⟨R, B, hR, hP⟩ := h k hkpos
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * ((B : ℝ) + 16 * 2 ^ k) / ε)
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
  have hk1 : ((range N).filter (fun n => ¬ P n)).card * k ≤ 16 * N + (B + 16 * 2 ^ k) * k := by
    have h1 : N / 2 ^ k * 2 ^ k ≤ N := Nat.div_mul_le_self N (2 ^ k)
    have h2 : 16 * 2 ^ k ≤ 16 * 2 ^ k * k := Nat.le_mul_of_pos_right _ hkpos
    have h3 : 16 * (N / 2 ^ k * 2 ^ k) ≤ 16 * N := Nat.mul_le_mul_left 16 h1
    calc ((range N).filter (fun n => ¬ P n)).card * k
        ≤ (B + (N / 2 ^ k + 1) * R.card) * k := Nat.mul_le_mul_right k hbad
      _ = B * k + (N / 2 ^ k + 1) * (R.card * k) := by ring
      _ ≤ B * k + (N / 2 ^ k + 1) * (16 * 2 ^ k) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hR) _
      _ = B * k + 16 * (N / 2 ^ k * 2 ^ k) + 16 * 2 ^ k := by ring
      _ ≤ B * k + 16 * N + 16 * 2 ^ k * k := by omega
      _ = 16 * N + (B + 16 * 2 ^ k) * k := by ring
  generalize hc : ((range N).filter P).card = c at hsplit ⊢
  generalize hf : ((range N).filter (fun n => ¬ P n)).card = f at hsplit hk1
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hkr : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hcf : (c : ℝ) + f = N := by exact_mod_cast hsplit
  have hfk : (f : ℝ) * k ≤ 16 * N + ((B : ℝ) + 16 * 2 ^ k) * k := by exact_mod_cast hk1
  have hkε : 32 < (k : ℝ) * ε := by
    have h1 := mul_lt_mul_of_pos_right hk hε
    rwa [div_mul_cancel₀ _ hε.ne'] at h1
  have hNε : 2 * ((B : ℝ) + 16 * 2 ^ k) < (N : ℝ) * ε := by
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

/-- **Terras (1976), Everett (1977).** Almost every positive integer, in natural density, has a finite
stopping time. This is the target statement `Collatz.TerrasEverett`. -/
theorem terrasEverett : TerrasEverett := by
  unfold TerrasEverett
  apply naturalDensityOne_of_residues
  intro k hk
  refine ⟨(range (2 ^ k)).filter (fun r => 5 * k < 8 * oddCount r k), 3 ^ k, card_bad_mul_le k, ?_⟩
  intro n hn hnot
  have hlt : n % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
  have hgood : 8 * oddCount (n % 2 ^ k) k ≤ 5 * k := by
    by_contra hcon
    exact hnot (mem_filter.mpr ⟨mem_range.mpr hlt, by omega⟩)
  exact stoppingTime_lt_top_of_T₁ hk
    (iterate_lt_of_contracting hn (three_pow_lt_two_pow hk hgood))

end Terras
end Collatz

#print axioms Collatz.Terras.sum_weight
#print axioms Collatz.Terras.sum_sq_oddCount
#print axioms Collatz.Terras.card_bad_mul_le
#print axioms Collatz.Terras.iterate_lt_of_contracting
#print axioms Collatz.Terras.naturalDensityOne_of_residues
#print axioms Collatz.Terras.terrasEverett
#print axioms Collatz.Terras.card_not_drop_interval_mul_le
#print axioms Collatz.Terras.card_noncontracting_mul_le
#print axioms Collatz.Terras.three_mul_sub_le_of_merge
#print axioms Collatz.Terras.le_iterate_of_noncontracting
#print axioms Collatz.Terras.card_noncontracting_interval_mul_le
#print axioms Collatz.Terras.card_not_drop_mul_le
#print axioms Collatz.Terras.card_stoppingTime_top_mul_le
