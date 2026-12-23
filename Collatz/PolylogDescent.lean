import Collatz.Records
import Mathlib.Data.Nat.Log

/-!
# Unconditional polylogarithmic almost-all descent and the Abelian density bridge

This module connects `Collatz.Records.typical_height_walk` (the Hoeffding record-walk bound of N2442 §§1–2)
directly to the frozen target definitions in `Collatz/Statements.lean` (`orbitMin`, `NaturalDensityOne`,
`LogDensityOne`, `Tao`), with **zero** external hypotheses.

## Main results

1. **Exact `T`-step vs `T₁`-step comparison and orbit-minimum bounds:**
   * `exists_iterate_T_le_two_mul`: every `k`-step shortcut iterate `T₁^[k] n` equals `T^[j] n` for some
     `j ≤ 2 * k` (refining `Collatz.Cycles.exists_iterate_T_eq_iterate_T₁`).
   * `orbitMin_le_iterate_T`, `orbitMin_le_iterate_T₁`: `orbitMin n` is bounded above by every iterate of `T`
     and every iterate of `T₁`.

2. **Polylogarithmic almost-all descent in logarithmic time (`u = 3 log b`):**
   * Specializing `Collatz.Records.typical_height_walk b u` to `u = 3 * Real.log b` makes
     `Real.exp (2 * u) = b ^ 6`, beating the `O(b ^ 5)` record-test union-bound factor by `1 / b`.
     For `2 ^ (b - 1) ≤ N < 2 ^ b`, discarding `x < 2 ^ (b / 2)` (`O(N / b)`) and `failSomeRecordTest b (9 * b) u`
     (`O(N / b)`) leaves `1 - O(1 / log N)` of all starts `x < N`, each reaching a shortcut record `τ ≤ 9 * b`
     (hence an ordinary `T`-step `j ≤ 2 * τ ≤ 18 * b ≤ 55 * log x`) with value
     `T^[j] x < 2 ^ (1200 * log b) + 3 * b ≤ b ^ 832 + 3 * b < (log x) ^ 840`.
   * `naturalDensityOne_polylog_logTime`: natural density `1` of `n` reach `< (log n) ^ 840` within
     `55 * log n` steps of `T` (improving Claim `C09`'s `436 * log n` step constant).
   * `naturalDensityOne_orbitMin_polylog`: `NaturalDensityOne (fun n => (orbitMin n : ℝ) < (Real.log n) ^ 840)`.

3. **Korenblum (1994) / Allouche (1979) power descent for every `c > 0`:**
   * `korenblum_power_descent_logTime`, `korenblum_power_descent`: for every `c > 0`, almost every `n` (in
     natural density) drops below `n ^ c` within `55 * log n` steps of `T`, so `orbitMin n < n ^ c`.

4. **Abelian bridge (`NaturalDensityOne → LogDensityOne`) and Claim `C09 → C05` (`Tao`):**
   * `logDensityOne_of_naturalDensityOne`: dyadic-block summation proof that every property of natural density `1`
     has logarithmic density `1`.
   * `logDensityOne_stoppingTime`, `logDensityOne_orbitMin_polylog`, `logDensityOne_orbitMin_rpow`: unconditional
     logarithmic-density-one corollaries.
   * `tao_of_naturalDensity_descent`: if `orbitMin n < f n` has natural density `1` for every `f → ∞`, then
     `Collatz.Tao` holds (Claim `C09 → C05`).
-/

namespace Collatz
namespace PolylogDescent

open Finset Filter Topology Collatz.Cycles Collatz.Terras Collatz.Records

/-! ## 1. Exact `T`-step vs `T₁`-step bound and `orbitMin` inequalities -/

/-- One step of the shortcut map `T₁` is `1` step of `T` on even `n` and `2` steps of `T` on odd `n`. -/
lemma exists_iterate_T_le_two_eq_T₁ (n : ℕ) : ∃ j, 1 ≤ j ∧ j ≤ 2 ∧ T^[j] n = T₁ n := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · exact ⟨1, le_rfl, by norm_num, by simp [T, T₁, h]⟩
  · have h3 : (3 * n + 1) % 2 = 0 := by omega
    exact ⟨2, by norm_num, le_rfl, by simp [T, T₁, h, h3]⟩

/-- **Exact `T`-step bound for shortcut iterates.** Every `k`-step iterate of `T₁` is realized by `j ≤ 2 * k`
steps of `T`. -/
theorem exists_iterate_T_le_two_mul : ∀ k n : ℕ, ∃ j ≤ 2 * k, T^[j] n = T₁^[k] n := by
  intro k n
  induction k with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ k ih =>
    obtain ⟨j, hj, e⟩ := ih
    obtain ⟨i, _, hi, e'⟩ := exists_iterate_T_le_two_eq_T₁ (T₁^[k] n)
    refine ⟨i + j, by omega, ?_⟩
    rw [Function.iterate_add_apply, e, e', Function.iterate_succ_apply']

/-- The orbit minimum `orbitMin n` is bounded above by every `T`-iterate `T^[k] n`. -/
theorem orbitMin_le_iterate_T (n k : ℕ) : orbitMin n ≤ T^[k] n :=
  csInf_le (OrderBot.bddBelow _) ⟨k, rfl⟩

/-- The orbit minimum `orbitMin n` is bounded above by every shortcut iterate `T₁^[k] n`. -/
theorem orbitMin_le_iterate_T₁ (n k : ℕ) : orbitMin n ≤ T₁^[k] n := by
  obtain ⟨j, _, hj⟩ := exists_iterate_T_le_two_mul k n
  rw [← hj]
  exact orbitMin_le_iterate_T n j

/-! ## 2. General natural-density utilities -/

/-- Partition of `range N` into elements satisfying `P` and elements satisfying `¬ P`. -/
lemma card_filter_add_card_filter_not (N : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((range N).filter P).card + ((range N).filter (fun n => ¬ P n)).card = N := by
  rw [card_filter, card_filter, ← sum_add_distrib]
  have hone : ∀ n ∈ range N, ((if P n then 1 else 0) + (if ¬ P n then 1 else 0) : ℕ) = 1 := by
    intro n _
    by_cases hp : P n <;> simp [hp]
  rw [sum_congr rfl hone]
  simp

/-- `NaturalDensityOne P` holds if and only if the proportion of `n < N` failing `P` tends to `0`. -/
theorem naturalDensityOne_iff_compl_tendsto_zero (P : ℕ → Prop) [DecidablePred P] :
    NaturalDensityOne P ↔
      Tendsto (fun N : ℕ => (((range N).filter (fun n => ¬ P n)).card : ℝ) / N) atTop (nhds 0) := by
  unfold NaturalDensityOne
  rw [Metric.tendsto_atTop, Metric.tendsto_atTop]
  constructor <;> intro h ε hε
  · obtain ⟨N₀, hN₀⟩ := h ε hε
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
    have hsp : (((range N).filter P).card : ℝ) +
        (((range N).filter (fun n => ¬ P n)).card : ℝ) = N := by
      exact_mod_cast card_filter_add_card_filter_not N P
    have hd := hN₀ N (le_trans (le_max_left _ _) hN)
    rw [Real.dist_eq] at hd ⊢
    have e : (((range N).filter P).card : ℝ) / N - 1 =
        -((((range N).filter (fun n => ¬ P n)).card : ℝ) / N) := by
      have hc : (((range N).filter P).card : ℝ) =
          N - ((range N).filter (fun n => ¬ P n)).card := by linarith
      rw [hc, sub_div, div_self hNr.ne']
      ring
    rw [e, abs_neg] at hd
    simpa only [sub_zero] using hd
  · obtain ⟨N₀, hN₀⟩ := h ε hε
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
    have hsp : (((range N).filter P).card : ℝ) +
        (((range N).filter (fun n => ¬ P n)).card : ℝ) = N := by
      exact_mod_cast card_filter_add_card_filter_not N P
    have hd := hN₀ N (le_trans (le_max_left _ _) hN)
    rw [Real.dist_eq] at hd ⊢
    have e : (((range N).filter P).card : ℝ) / N - 1 =
        -((((range N).filter (fun n => ¬ P n)).card : ℝ) / N) := by
      have hc : (((range N).filter P).card : ℝ) =
          N - ((range N).filter (fun n => ¬ P n)).card := by linarith
      rw [hc, sub_div, div_self hNr.ne']
      ring
    rw [e, abs_neg]
    simpa only [sub_zero] using hd

/-- Eventual implication preserves `NaturalDensityOne`. -/
theorem naturalDensityOne_of_eventually_imp {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (hP : NaturalDensityOne P) (himp : ∃ M₀ : ℕ, ∀ n ≥ M₀, P n → Q n) :
    NaturalDensityOne Q := by
  rw [naturalDensityOne_iff_compl_tendsto_zero] at hP ⊢
  obtain ⟨M₀, hM₀⟩ := himp
  rw [Metric.tendsto_atTop] at hP ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hP (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * (M₀ : ℝ) / ε)
  refine ⟨max (max N₁ (N₂ + 1)) 1, fun N hN => ?_⟩
  have hN_ge1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN_geN1 : N₁ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
  have hN_gtN2 : N₂ < N := lt_of_lt_of_le (Nat.lt_succ_self N₂)
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN))
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN_ge1
  have hsub : (range N).filter (fun n => ¬ Q n) ⊆
      range M₀ ∪ (range N).filter (fun n => ¬ P n) := by
    intro n hn
    obtain ⟨hnN, hnQ⟩ := mem_filter.mp hn
    by_cases hM : n < M₀
    · exact mem_union_left _ (mem_range.mpr hM)
    · exact mem_union_right _ (mem_filter.mpr ⟨hnN, fun hp => hnQ (hM₀ n (not_lt.mp hM) hp)⟩)
  have hcard : ((range N).filter (fun n => ¬ Q n)).card ≤
      M₀ + ((range N).filter (fun n => ¬ P n)).card := by
    calc ((range N).filter (fun n => ¬ Q n)).card
        ≤ (range M₀ ∪ (range N).filter (fun n => ¬ P n)).card := card_le_card hsub
      _ ≤ (range M₀).card + ((range N).filter (fun n => ¬ P n)).card := card_union_le _ _
      _ = M₀ + ((range N).filter (fun n => ¬ P n)).card := by rw [card_range]
  have hcard_r : (((range N).filter (fun n => ¬ Q n)).card : ℝ) / N ≤
      (M₀ : ℝ) / N + (((range N).filter (fun n => ¬ P n)).card : ℝ) / N := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) hNr.le
  have hdP := hN₁ N hN_geN1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hNr.le)] at hdP
  have hdM : (M₀ : ℝ) / N < ε / 2 := by
    rw [div_lt_iff₀ hNr]
    have h1 : 2 * (M₀ : ℝ) / ε < N := lt_trans hN₂ (by exact_mod_cast hN_gtN2)
    have h2 := mul_lt_mul_of_pos_right h1 hε
    rw [div_mul_cancel₀ _ hε.ne'] at h2
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hNr.le)]
  linarith

/-! ## 3. Polylogarithmic almost-all descent in logarithmic time -/

lemma two_mul_add_two_le_two_pow (k : ℕ) (hk : 3 ≤ k) : 2 * k + 2 ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hk with h3 | hgt
    · have hk2 : k = 2 := by omega
      subst hk2
      norm_num
    · have ih' := ih (by omega)
      have h2 : 2 ≤ 2 ^ k :=
        le_trans (by norm_num : 2 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [pow_succ]
      omega

/-- For `b ≥ 8`, `b * 2 ^ (b / 2) ≤ 2 ^ (b - 1)`, so discarding `x < 2 ^ (b / 2)` from `[0, N)` with
`2 ^ (b - 1) ≤ N` discards at most `N / b` starts. -/
lemma mul_two_pow_half_le (b : ℕ) (hb : 8 ≤ b) : b * 2 ^ (b / 2) ≤ 2 ^ (b - 1) := by
  have hk : 3 ≤ b - 1 - b / 2 := by omega
  have hb_le : b ≤ 2 * (b - 1 - b / 2) + 2 := by omega
  calc b * 2 ^ (b / 2)
      ≤ (2 * (b - 1 - b / 2) + 2) * 2 ^ (b / 2) := Nat.mul_le_mul_right _ hb_le
    _ ≤ 2 ^ (b - 1 - b / 2) * 2 ^ (b / 2) :=
        Nat.mul_le_mul_right _ (two_mul_add_two_le_two_pow _ hk)
    _ = 2 ^ ((b - 1 - b / 2) + b / 2) := by rw [← pow_add]
    _ = 2 ^ (b - 1) := by congr 1; omega

/-- At `u = 3 * log b` (`b ≥ 4`), at most `20000 * 2 ^ b / b` starts below `2 ^ b` fail a record test up to
date `9 * b`. -/
lemma card_failSomeRecordTest_three_log_le {b : ℕ} (hb : 4 ≤ b) :
    ((failSomeRecordTest b (9 * b) (3 * Real.log (b : ℝ))).card : ℝ) * (b : ℝ)
      ≤ 20000 * (2 : ℝ) ^ b := by
  have hlog2 : (693 / 1000 : ℝ) < Real.log 2 := lt_trans (by norm_num) log_two_gt
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast (by omega : 2 ≤ b)
  have hb0 : (0 : ℝ) < b := by positivity
  have hlogb : Real.log 2 ≤ Real.log (b : ℝ) := Real.log_le_log (by norm_num) hb2
  have hu : 1 ≤ 3 * Real.log (b : ℝ) := by linarith
  have hwalk := (typical_height_walk b (3 * Real.log (b : ℝ)) hu).1
  have hexp : Real.exp (2 * (3 * Real.log (b : ℝ))) = (b : ℝ) ^ 6 := by
    calc Real.exp (2 * (3 * Real.log (b : ℝ)))
        = Real.exp (Real.log ((b : ℝ) ^ 6)) := by rw [Real.log_pow]; ring_nf
      _ = (b : ℝ) ^ 6 := Real.exp_log (pow_pos hb0 6)
  rw [hexp] at hwalk
  have hb4 : (4 : ℝ) ≤ b := by exact_mod_cast hb
  have hpoly : 2 * (b : ℝ) * ((9 * b + 1) ^ 3 * (9 * b + 4)) ≤ 20000 * (b : ℝ) ^ 5 := by
    have e1 : 9 * (b : ℝ) + 1 ≤ 10 * b := by linarith
    have e2 : 9 * (b : ℝ) + 4 ≤ 10 * b := by linarith
    have p1 : (9 * (b : ℝ) + 1) ^ 3 ≤ (10 * (b : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) e1 3
    have p2 : (9 * (b : ℝ) + 1) ^ 3 * (9 * b + 4) ≤ (10 * (b : ℝ)) ^ 3 * (10 * b) :=
      mul_le_mul p1 e2 (by positivity) (by positivity)
    calc 2 * (b : ℝ) * ((9 * b + 1) ^ 3 * (9 * b + 4))
        ≤ 2 * (b : ℝ) * ((10 * (b : ℝ)) ^ 3 * (10 * b)) :=
          mul_le_mul_of_nonneg_left p2 (by positivity)
      _ = 20000 * (b : ℝ) ^ 5 := by ring
  have hcomb : ((failSomeRecordTest b (9 * b) (3 * Real.log (b : ℝ))).card : ℝ) * (b : ℝ) *
      (b : ℝ) ^ 5 ≤ (20000 * (2 : ℝ) ^ b) * (b : ℝ) ^ 5 := by
    calc ((failSomeRecordTest b (9 * b) (3 * Real.log (b : ℝ))).card : ℝ) * (b : ℝ) * (b : ℝ) ^ 5
        = ((failSomeRecordTest b (9 * b) (3 * Real.log (b : ℝ))).card : ℝ) * (b : ℝ) ^ 6 := by ring
      _ ≤ 2 * (b : ℝ) * ((9 * b + 1) ^ 3 * (9 * b + 4)) * (2 : ℝ) ^ b := hwalk
      _ ≤ (20000 * (b : ℝ) ^ 5) * (2 : ℝ) ^ b :=
          mul_le_mul_of_nonneg_right hpoly (by positivity)
      _ = (20000 * (2 : ℝ) ^ b) * (b : ℝ) ^ 5 := by ring
  exact le_of_mul_le_mul_right hcomb (pow_pos hb0 5)

/-- **Pointwise polylogarithmic descent on a dyadic box.** Every `x ∈ [2 ^ (b / 2), 2 ^ b)` outside
`failSomeRecordTest b (9 * b) (3 * log b)` (with `b ≥ 30` and `b > 3 ^ 106`) reaches `< (log x) ^ 840`
within `55 * log x` steps of `T`. -/
lemma polylog_descent_of_good {b x : ℕ} (hb30 : 30 ≤ b) (hb_large : 3 * (3 : ℝ) ^ 105 < (b : ℝ))
    (hx_lo : 2 ^ (b / 2) ≤ x) (hx_hi : x < 2 ^ b)
    (hgood : x ∉ failSomeRecordTest b (9 * b) (3 * Real.log (b : ℝ))) :
    ∃ j : ℕ, (j : ℝ) ≤ 55 * Real.log (x : ℝ) ∧ (T^[j] x : ℝ) < (Real.log (x : ℝ)) ^ 840 := by
  have hlog2_lo : (693 / 1000 : ℝ) < Real.log 2 := lt_trans (by norm_num) log_two_gt
  have hlog2_hi : Real.log 2 < 6932 / 10000 := lt_trans log_two_lt (by norm_num)
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast (by omega : 2 ≤ b)
  have hb0 : (0 : ℝ) < b := by positivity
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by linarith)
  have hlogb_ge : Real.log 2 ≤ Real.log (b : ℝ) := Real.log_le_log (by norm_num) hb2
  have hu : 1 ≤ 3 * Real.log (b : ℝ) := by linarith
  obtain ⟨τ, hτ, _, _, _, _, hval⟩ :=
    (typical_height_walk b (3 * Real.log (b : ℝ)) hu).2 x hx_hi hgood
  obtain ⟨j, hjτ, hj_eq⟩ := exists_iterate_T_le_two_mul τ x
  have hj_le : (j : ℝ) ≤ 18 * (b : ℝ) := by
    have hj18 : j ≤ 18 * b := by omega
    exact_mod_cast hj18
  have hx_lo_r : (2 : ℝ) ^ (b / 2) ≤ (x : ℝ) := by exact_mod_cast hx_lo
  have hlogx_ge : ((b / 2 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (x : ℝ) := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (b / 2)) hx_lo_r
    rwa [Real.log_pow] at h1
  have hk15 : (15 : ℝ) ≤ ((b / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 15 ≤ b / 2)
  have hb_half : (b : ℝ) ≤ 2 * ((b / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : b ≤ 2 * (b / 2) + 1)
  have hlogx_num : (693 / 1000 : ℝ) * ((b / 2 : ℕ) : ℝ) ≤ Real.log (x : ℝ) := by
    nlinarith
  have hj_step : (j : ℝ) ≤ 55 * Real.log (x : ℝ) := by linarith
  have hb_lt_3logx : (b : ℝ) < 3 * Real.log (x : ℝ) := by linarith
  have hlogx_large : (3 : ℝ) ^ 105 < Real.log (x : ℝ) := by linarith
  have hlogx_ge1 : 1 ≤ Real.log (x : ℝ) := by
    have h3pos : (1 : ℝ) ≤ (3 : ℝ) ^ 105 := one_le_pow₀ (by norm_num)
    linarith
  have hrpow_le : (2 : ℝ) ^ (400 * (3 * Real.log (b : ℝ))) ≤ (b : ℝ) ^ 832 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hexp_le : Real.log 2 * (400 * (3 * Real.log (b : ℝ))) ≤ Real.log ((b : ℝ) ^ 832) := by
      rw [Real.log_pow]
      push_cast
      nlinarith
    calc Real.exp (Real.log 2 * (400 * (3 * Real.log (b : ℝ))))
        ≤ Real.exp (Real.log ((b : ℝ) ^ 832)) := Real.exp_le_exp.mpr hexp_le
      _ = (b : ℝ) ^ 832 := Real.exp_log (pow_pos hb0 832)
  have habsorb : (b : ℝ) ^ 832 + 3 * (b : ℝ) ≤ (Real.log (x : ℝ)) ^ 840 := by
    set L := Real.log (x : ℝ)
    have h1 : (b : ℝ) ^ 832 ≤ (3 : ℝ) ^ 832 * L ^ 832 := by
      calc (b : ℝ) ^ 832 ≤ (3 * L) ^ 832 := pow_le_pow_left₀ hb0.le hb_lt_3logx.le 832
        _ = (3 : ℝ) ^ 832 * L ^ 832 := mul_pow 3 L 832
    have h2 : 3 * (b : ℝ) ≤ (3 : ℝ) ^ 832 * L ^ 832 := by
      have h39 : (9 : ℝ) ≤ (3 : ℝ) ^ 832 := by
        calc (9 : ℝ) = (3 : ℝ) ^ 2 := by norm_num
          _ ≤ (3 : ℝ) ^ 832 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      have hLL : L ≤ L ^ 832 := by
        calc L = L ^ 1 := (pow_one L).symm
          _ ≤ L ^ 832 := pow_le_pow_right₀ hlogx_ge1 (by norm_num)
      have h9L : 9 * L ≤ (3 : ℝ) ^ 832 * L ^ 832 :=
        mul_le_mul h39 hLL (by linarith) (by positivity)
      have h3b : 3 * (b : ℝ) ≤ 9 * L := by linarith
      exact h3b.trans h9L
    have h3 : 2 * (3 : ℝ) ^ 832 ≤ L ^ 8 := by
      calc 2 * (3 : ℝ) ^ 832
          ≤ (3 : ℝ) ^ 8 * (3 : ℝ) ^ 832 :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (3 : ℝ) ^ (8 + 832) := (pow_add 3 8 832).symm
        _ = ((3 : ℝ) ^ 105) ^ 8 := by rw [← pow_mul]
        _ ≤ L ^ 8 := pow_le_pow_left₀ (by positivity) hlogx_large.le 8
    calc (b : ℝ) ^ 832 + 3 * (b : ℝ)
        ≤ (3 : ℝ) ^ 832 * L ^ 832 + (3 : ℝ) ^ 832 * L ^ 832 := add_le_add h1 h2
      _ = (2 * (3 : ℝ) ^ 832) * L ^ 832 := by rw [← two_mul, mul_assoc]
      _ ≤ L ^ 8 * L ^ 832 := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = L ^ 840 := by rw [← pow_add]
  refine ⟨j, hj_step, ?_⟩
  rw [hj_eq]
  linarith

/-- **Unconditional polylogarithmic descent in logarithmic time.** Almost every natural number `n` (in natural
density) reaches `< (log n) ^ 840` within `55 * log n` steps of the Collatz map `T`. -/
theorem naturalDensityOne_polylog_logTime :
    open Classical in
    NaturalDensityOne (fun n => ∃ j : ℕ, (j : ℝ) ≤ 55 * Real.log (n : ℝ) ∧
      (T^[j] n : ℝ) < (Real.log (n : ℝ)) ^ (840 : ℕ)) := by
  classical
  set P : ℕ → Prop := fun n => ∃ j : ℕ, (j : ℝ) ≤ 55 * Real.log (n : ℝ) ∧
    (T^[j] n : ℝ) < (Real.log (n : ℝ)) ^ (840 : ℕ)
  rw [naturalDensityOne_iff_compl_tendsto_zero]
  rw [Metric.tendsto_atTop]
  intro ε hε
  set B_real : ℝ := max 30 (max (40002 / ε) (3 * (3 : ℝ) ^ 105))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.exp (B_real * Real.log 2) + 2)
  refine ⟨N₀, fun N hN => ?_⟩
  have hN_gt_exp : Real.exp (B_real * Real.log 2) + 2 < (N : ℝ) :=
    lt_of_lt_of_le hN₀ (by exact_mod_cast hN)
  have hN_ge2 : 2 ≤ N := by
    have hpos : (0 : ℝ) < Real.exp (B_real * Real.log 2) := Real.exp_pos _
    have h2 : (2 : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast h2.le
  have hNr : (0 : ℝ) < N := by positivity
  set b : ℕ := Nat.log 2 N + 1
  have hb_pos : 1 ≤ b := Nat.le_add_left 1 _
  have hpow_lo : 2 ^ (b - 1) ≤ N := by
    have h1 : b - 1 = Nat.log 2 N := by omega
    rw [h1]
    exact Nat.pow_log_le_self 2 (by omega)
  have hpow_hi : N < 2 ^ b := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
  have hb_gt_B : B_real < (b : ℝ) := by
    have hexp_lt : Real.exp (B_real * Real.log 2) < Real.exp ((b : ℝ) * Real.log 2) := by
      calc Real.exp (B_real * Real.log 2)
          < (N : ℝ) := by linarith
        _ < (2 : ℝ) ^ b := by exact_mod_cast hpow_hi
        _ = Real.exp (Real.log ((2 : ℝ) ^ b)) := (Real.exp_log (by positivity)).symm
        _ = Real.exp ((b : ℝ) * Real.log 2) := by rw [Real.log_pow]
    have hmul := Real.exp_lt_exp.mp hexp_lt
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact lt_of_mul_lt_mul_right hmul hl2.le
  have hb30_r : (30 : ℝ) < (b : ℝ) := lt_of_le_of_lt (le_max_left _ _) hb_gt_B
  have hb30 : 30 ≤ b := by
    have h : 30 < b := by exact_mod_cast hb30_r
    omega
  have hb_eps : 40002 / ε < (b : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hb_gt_B
  have hb_large : 3 * (3 : ℝ) ^ 105 < (b : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hb_gt_B
  have hbr_pos : (0 : ℝ) < b := by positivity
  have hsub : (range N).filter (fun n => ¬ P n) ⊆
      range (2 ^ (b / 2)) ∪ failSomeRecordTest b (9 * b) (3 * Real.log (b : ℝ)) := by
    intro x hx
    obtain ⟨hxN, hxP⟩ := mem_filter.mp hx
    have hxlt : x < N := mem_range.mp hxN
    by_cases hsmall : x < 2 ^ (b / 2)
    · exact mem_union_left _ (mem_range.mpr hsmall)
    · refine mem_union_right _ ?_
      by_contra hgood
      exact hxP (polylog_descent_of_good hb30 hb_large (not_lt.mp hsmall)
        (lt_trans hxlt hpow_hi) hgood)
  have hcard : (((range N).filter (fun n => ¬ P n)).card : ℝ) ≤
      (2 : ℝ) ^ (b / 2) + ((failSomeRecordTest b (9 * b) (3 * Real.log (b : ℝ))).card : ℝ) := by
    have hc : ((range N).filter (fun n => ¬ P n)).card ≤
        2 ^ (b / 2) + (failSomeRecordTest b (9 * b) (3 * Real.log (b : ℝ))).card := by
      calc ((range N).filter (fun n => ¬ P n)).card
          ≤ (range (2 ^ (b / 2)) ∪
              failSomeRecordTest b (9 * b) (3 * Real.log (b : ℝ))).card := card_le_card hsub
        _ ≤ (range (2 ^ (b / 2))).card +
              (failSomeRecordTest b (9 * b) (3 * Real.log (b : ℝ))).card := card_union_le _ _
        _ = 2 ^ (b / 2) +
              (failSomeRecordTest b (9 * b) (3 * Real.log (b : ℝ))).card := by rw [card_range]
    exact_mod_cast hc
  have hsmall_bound : (2 : ℝ) ^ (b / 2) * (b : ℝ) ≤ (N : ℝ) := by
    have hnat : b * 2 ^ (b / 2) ≤ N :=
      le_trans (mul_two_pow_half_le b (by omega)) hpow_lo
    have hr : (b : ℝ) * (2 : ℝ) ^ (b / 2) ≤ (N : ℝ) := by exact_mod_cast hnat
    linarith
  have hfail_bound :
      ((failSomeRecordTest b (9 * b) (3 * Real.log (b : ℝ))).card : ℝ) * (b : ℝ)
        ≤ 40000 * (N : ℝ) := by
    have h1 := card_failSomeRecordTest_three_log_le (by omega : 4 ≤ b)
    have h2pow : (2 : ℝ) ^ b ≤ 2 * (N : ℝ) := by
      have heq : 2 ^ b = 2 * 2 ^ (b - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hb_pos]
      have hnat : 2 ^ b ≤ 2 * N := by
        rw [heq]
        exact Nat.mul_le_mul_left 2 hpow_lo
      exact_mod_cast hnat
    linarith
  have htot_mul : (((range N).filter (fun n => ¬ P n)).card : ℝ) * (b : ℝ) ≤ 40001 * (N : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right hcard hbr_pos.le
    linarith
  have hdiv_lt : (((range N).filter (fun n => ¬ P n)).card : ℝ) / (N : ℝ) < ε := by
    rw [div_lt_iff₀ hNr]
    have h1 : 40002 < ε * (b : ℝ) := by
      have hm := mul_lt_mul_of_pos_left hb_eps hε
      rwa [ mul_div_cancel₀ _ hε.ne'] at hm
    have h2 : 40001 * (N : ℝ) < ε * (b : ℝ) * (N : ℝ) := by
      nlinarith
    have h3 : (((range N).filter (fun n => ¬ P n)).card : ℝ) * (b : ℝ) <
        (ε * (N : ℝ)) * (b : ℝ) := by
      linarith
    exact lt_of_mul_lt_mul_right h3 hbr_pos.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hNr.le)]
  exact hdiv_lt

/-- **Unconditional polylogarithmic bound on `orbitMin`.** Almost every `n` (in natural density) satisfies
`orbitMin n < (log n) ^ 840`. -/
theorem naturalDensityOne_orbitMin_polylog :
    open Classical in
    NaturalDensityOne (fun n => (orbitMin n : ℝ) < (Real.log (n : ℝ)) ^ 840) := by
  classical
  refine naturalDensityOne_of_eventually_imp naturalDensityOne_polylog_logTime ⟨0, ?_⟩
  rintro n _ ⟨j, _, hj⟩
  have hle : (orbitMin n : ℝ) ≤ (T^[j] n : ℝ) := by exact_mod_cast orbitMin_le_iterate_T n j
  exact lt_of_le_of_lt hle hj

/-! ## 4. Korenblum (1994) / Allouche (1979) power descent for every `c > 0` -/

/-- For every `c > 0` and all sufficiently large `n : ℕ`, `(log n) ^ 840 < n ^ c`. -/
lemma eventually_log_pow_lt_rpow (c : ℝ) (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, (Real.log (n : ℝ)) ^ 840 < (n : ℝ) ^ c := by
  obtain ⟨M, hM_def⟩ : ∃ M : ℝ, M = (1680 / c) ^ 840 := ⟨_, rfl⟩
  have hM_pos : 0 < M := by rw [hM_def]; positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 2 (Real.exp (2 * M / c)))
  refine ⟨N₀, fun n hn => ?_⟩
  have hn_gt : max 2 (Real.exp (2 * M / c)) < (n : ℝ) :=
    lt_of_lt_of_le hN₀ (by exact_mod_cast hn)
  have hn_gt2 : (2 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn_gt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hM_le_exp : M ≤ Real.exp ((c / 2) * Real.log (n : ℝ)) := by
    have hexp_lt : Real.exp (2 * M / c) < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn_gt
    have hlog_lt : 2 * M / c < Real.log (n : ℝ) := by
      have h1 := Real.log_lt_log (Real.exp_pos _) hexp_lt
      rwa [Real.log_exp] at h1
    have hMc : M < (c / 2) * Real.log (n : ℝ) := by
      have h1 := mul_lt_mul_of_pos_left hlog_lt hc
      have e : c * (2 * M / c) = 2 * M := mul_div_cancel₀ _ hc.ne'
      rw [e] at h1
      linarith
    have h1 : M ≤ Real.exp M := by
      have := Real.add_one_le_exp M
      linarith
    exact h1.trans (Real.exp_le_exp.mpr hMc.le)
  have hlog_lt : Real.log (n : ℝ) < (1680 / c) * Real.exp ((c / 1680) * Real.log (n : ℝ)) := by
    have h1 := Real.add_one_le_exp ((c / 1680) * Real.log (n : ℝ))
    have h2 : (c / 1680) * Real.log (n : ℝ) < Real.exp ((c / 1680) * Real.log (n : ℝ)) := by
      linarith
    have h3 := mul_lt_mul_of_pos_left h2 (by positivity : (0 : ℝ) < 1680 / c)
    have e : (1680 / c) * ((c / 1680) * Real.log (n : ℝ)) = Real.log (n : ℝ) := by
      field_simp
    rwa [e] at h3
  calc (Real.log (n : ℝ)) ^ 840
      < ((1680 / c) * Real.exp ((c / 1680) * Real.log (n : ℝ))) ^ 840 :=
        pow_lt_pow_left₀ hlog_lt hlog_pos.le (by norm_num)
    _ = M * Real.exp ((c / 2) * Real.log (n : ℝ)) := by
        rw [mul_pow, ← hM_def, ← Real.exp_nat_mul]
        congr 2
        push_cast
        ring
    _ ≤ Real.exp ((c / 2) * Real.log (n : ℝ)) * Real.exp ((c / 2) * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hM_le_exp (Real.exp_pos _).le
    _ = Real.exp (Real.log (n : ℝ) * c) := by
        rw [← Real.exp_add]
        congr 1
        ring
    _ = (n : ℝ) ^ c := (Real.rpow_def_of_pos hn_pos c).symm

/-- **Logarithmic-time Korenblum / Allouche power descent.** For every `c > 0`, natural density `1` of all
natural numbers `n` drop below `n ^ c` within `55 * log n` steps of `T`. -/
theorem korenblum_power_descent_logTime (c : ℝ) (hc : 0 < c) :
    open Classical in
    NaturalDensityOne (fun n => ∃ j : ℕ, (j : ℝ) ≤ 55 * Real.log (n : ℝ) ∧
      (T^[j] n : ℝ) < (n : ℝ) ^ c) := by
  classical
  obtain ⟨N₀, hN₀⟩ := eventually_log_pow_lt_rpow c hc
  refine naturalDensityOne_of_eventually_imp naturalDensityOne_polylog_logTime ⟨N₀, ?_⟩
  rintro n hn ⟨j, hj1, hj2⟩
  exact ⟨j, hj1, lt_trans hj2 (hN₀ n hn)⟩

/-- **Korenblum (1994) / Allouche (1979) power descent.** For every `c > 0`, almost every `n` (in natural
density) satisfies `orbitMin n < n ^ c`. -/
theorem korenblum_power_descent (c : ℝ) (hc : 0 < c) :
    open Classical in
    NaturalDensityOne (fun n => (orbitMin n : ℝ) < (n : ℝ) ^ c) := by
  classical
  obtain ⟨N₀, hN₀⟩ := eventually_log_pow_lt_rpow c hc
  refine naturalDensityOne_of_eventually_imp naturalDensityOne_orbitMin_polylog ⟨N₀, ?_⟩
  intro n hn hlt
  exact lt_trans hlt (hN₀ n hn)

/-! ## 5. Abelian bridge (`NaturalDensityOne → LogDensityOne`) and Claim `C09 → C05` (`Tao`) -/

lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have hs := Finset.sum_sdiff (f := f) (subset_union_left (s₁ := s) (s₂ := t))
  have h1 : ∑ x ∈ (s ∪ t) \ s, f x ≤ ∑ x ∈ t, f x := by
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => hf x)
    intro x hx
    rcases mem_union.mp (mem_sdiff.mp hx).1 with hxs | hxt
    · exact False.elim ((mem_sdiff.mp hx).2 hxs)
    · exact hxt
  linarith

lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    (u : Finset α) (g : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ u.biUnion g, f x ≤ ∑ a ∈ u, ∑ x ∈ g a, f x := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    rw [biUnion_insert, sum_insert ha]
    exact (sum_union_le_of_nonneg _ _ f hf).trans (add_le_add le_rfl ih)

/-- `(range N).filter (0 < ·) = Ico 1 N`. -/
lemma filter_pos_range_eq_Ico (N : ℕ) :
    (range N).filter (fun n => 0 < n) = Ico 1 N := by
  ext n
  simp only [mem_filter, mem_range, mem_Ico]
  omega

/-- Lower bound `log N ≤ ∑_{1 ≤ n < N} 1 / n` for `N ≥ 1`, by telescoping `log (n + 1) - log n ≤ 1 / n`. -/
lemma log_le_harmonic (N : ℕ) (hN : 1 ≤ N) :
    Real.log (N : ℝ) ≤ ∑ n ∈ Ico 1 N, (1 : ℝ) / n := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases eq_or_lt_of_le hN with h0 | hgt
    · have hN0 : N = 0 := by omega
      subst hN0
      simp
    · have hN1 : 1 ≤ N := by omega
      have ih' := ih hN1
      rw [sum_Ico_succ_top hN1]
      have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
      have hstep : Real.log ((N + 1 : ℕ) : ℝ) - Real.log (N : ℝ) ≤ (1 : ℝ) / N := by
        rw [← Real.log_div (by positivity) hNr.ne']
        have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) / N := by positivity
        have hlog := Real.log_le_sub_one_of_pos hpos
        have e : ((N + 1 : ℕ) : ℝ) / N - 1 = (1 : ℝ) / N := by
          push_cast
          field_simp
          ring
        linarith
      linarith

/-- Upper bound `∑_{1 ≤ n ≤ N} 1 / n ≤ log N + 1` for `N ≥ 1`, by telescoping
`1 / (n + 1) ≤ log (n + 1) - log n`. -/
lemma harmonic_succ_le_log_add_one (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Ico 1 (N + 1), (1 : ℝ) / n ≤ Real.log (N : ℝ) + 1 := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases eq_or_lt_of_le hN with h0 | hgt
    · have hN0 : N = 0 := by omega
      subst hN0
      simp
    · have hN1 : 1 ≤ N := by omega
      have ih' := ih hN1
      rw [sum_Ico_succ_top (by omega : 1 ≤ N + 1)]
      have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
      have hstep : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ≤
          Real.log ((N + 1 : ℕ) : ℝ) - Real.log (N : ℝ) := by
        have hpos : (0 : ℝ) < (N : ℝ) / ((N + 1 : ℕ) : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos hpos
        rw [Real.log_div hNr.ne' (by positivity)] at hlog
        have e : (N : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((N + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp
          ring
        linarith
      linarith

lemma harmonic_le_log_add_one (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Ico 1 N, (1 : ℝ) / n ≤ Real.log (N : ℝ) + 1 := by
  have hsub : Ico 1 N ⊆ Ico 1 (N + 1) := Ico_subset_Ico_right (Nat.le_succ N)
  have hle : ∑ n ∈ Ico 1 N, (1 : ℝ) / n ≤ ∑ n ∈ Ico 1 (N + 1), (1 : ℝ) / n :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  exact hle.trans (harmonic_succ_le_log_add_one N hN)

/-- The normalized harmonic sum `(∑_{0 < n < N} 1 / n) / log N` tends to `1`. -/
theorem tendsto_harmonic_div_log :
    Tendsto (fun N : ℕ => (∑ n ∈ (range N).filter (fun n => 0 < n), (1 : ℝ) / n) / Real.log N)
      atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 3 (Real.exp (1 / ε)))
  refine ⟨N₀, fun N hN => ?_⟩
  have hN_gt : max 3 (Real.exp (1 / ε)) < (N : ℝ) :=
    lt_of_lt_of_le hN₀ (by exact_mod_cast hN)
  have hN_gt3 : (3 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN_gt
  have hN1 : 1 ≤ N := by
    have h : 3 < N := by exact_mod_cast hN_gt3
    omega
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  rw [filter_pos_range_eq_Ico]
  have hlo := log_le_harmonic N hN1
  have hhi := harmonic_le_log_add_one N hN1
  have hd_lo : 1 ≤ (∑ n ∈ Ico 1 N, (1 : ℝ) / n) / Real.log (N : ℝ) := by
    rw [le_div_iff₀ hlog_pos, one_mul]
    exact hlo
  have hd_hi : (∑ n ∈ Ico 1 N, (1 : ℝ) / n) / Real.log (N : ℝ) ≤ 1 + 1 / Real.log (N : ℝ) := by
    rw [div_le_iff₀ hlog_pos]
    calc ∑ n ∈ Ico 1 N, (1 : ℝ) / n
        ≤ Real.log (N : ℝ) + 1 := hhi
      _ = (1 + 1 / Real.log (N : ℝ)) * Real.log (N : ℝ) := by
          rw [add_mul, one_mul, div_mul_cancel₀ _ hlog_pos.ne']
  have hinv_lt : 1 / Real.log (N : ℝ) < ε := by
    rw [div_lt_iff₀ hlog_pos]
    have hexp_lt : Real.exp (1 / ε) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN_gt
    have h1 := Real.log_lt_log (Real.exp_pos _) hexp_lt
    rw [Real.log_exp, div_lt_iff₀ hε] at h1
    linarith
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith

/-- If `P` has natural density `1`, the reciprocal sum over `0 < n < N` failing `P` is `o(log N)`, proved by
partitioning `[2 ^ k₀, N)` into dyadic blocks `[2 ^ k, 2 ^ (k + 1))`. -/
lemma tendsto_bad_reciprocal_div_log (P : ℕ → Prop) [DecidablePred P] (hP : NaturalDensityOne P) :
    Tendsto
      (fun N : ℕ =>
        (∑ n ∈ (range N).filter (fun n => 0 < n ∧ ¬ P n), (1 : ℝ) / n) / Real.log N)
      atTop (nhds 0) := by
  set Q : ℕ → Prop := fun n => ¬ P n
  have hQ : Tendsto (fun m : ℕ => (((range m).filter Q).card : ℝ) / m) atTop (nhds 0) :=
    (naturalDensityOne_iff_compl_tendsto_zero P).mp hP
  rw [Metric.tendsto_atTop] at hQ ⊢
  intro ε hε
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set δ : ℝ := ε * Real.log 2 / 8
  have hδ : 0 < δ := by positivity
  obtain ⟨M₀, hM₀⟩ := hQ δ hδ
  set k₀ : ℕ := Nat.log 2 M₀ + 1
  have hM₀_lt : M₀ < 2 ^ k₀ := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) M₀
  set C₀ : ℝ := ∑ n ∈ Ico (1 : ℕ) (2 ^ k₀), (1 : ℝ) / n
  have hC₀_nonneg : 0 ≤ C₀ := sum_nonneg (fun _ _ => by positivity)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max (2 ^ k₀ : ℝ) (max 3 (Real.exp (2 * (C₀ + 1) / ε))))
  refine ⟨N₁, fun N hN => ?_⟩
  have hN_gt : max (2 ^ k₀ : ℝ) (max 3 (Real.exp (2 * (C₀ + 1) / ε))) < (N : ℝ) :=
    lt_of_lt_of_le hN₁ (by exact_mod_cast hN)
  have hN_gtk0_r : (2 ^ k₀ : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN_gt
  have hN_gt3 : (3 : ℝ) < (N : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hN_gt
  have hN_gt_exp : Real.exp (2 * (C₀ + 1) / ε) < (N : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hN_gt
  have hN_pos : 0 < N := by
    have h : 3 < N := by exact_mod_cast hN_gt3
    omega
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  set K : ℕ := Nat.log 2 N + 1
  have hN_lt_2K : N < 2 ^ K := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
  have h2K1_le_N : 2 ^ (K - 1) ≤ N := by
    have e : K - 1 = Nat.log 2 N := by omega
    rw [e]
    exact Nat.pow_log_le_self 2 (by omega)
  have hsub : (range N).filter (fun n => 0 < n ∧ Q n) ⊆
      Ico 1 (2 ^ k₀) ∪ (Ico k₀ K).biUnion (fun k => (Ico (2 ^ k) (2 ^ (k + 1))).filter Q) := by
    intro n hn
    obtain ⟨hnN, hn0, hnQ⟩ := mem_filter.mp hn
    have hnltN : n < N := mem_range.mp hnN
    by_cases hsmall : n < 2 ^ k₀
    · exact mem_union_left _ (mem_Ico.mpr ⟨hn0, hsmall⟩)
    · refine mem_union_right _ (mem_biUnion.mpr ⟨Nat.log 2 n, ?_, ?_⟩)
      · refine mem_Ico.mpr ⟨Nat.le_log_of_pow_le (by norm_num) (not_lt.mp hsmall), ?_⟩
        by_contra hge
        have h1 : 2 ^ K ≤ 2 ^ Nat.log 2 n :=
          Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
        have h2 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
        omega
      · exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega),
          Nat.lt_pow_succ_log_self (by norm_num) n⟩, hnQ⟩
  have hblock : ∀ k ∈ Ico k₀ K,
      ∑ n ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter Q, (1 : ℝ) / n ≤ 2 * δ := by
    intro k hk
    have hk0 : k₀ ≤ k := (mem_Ico.mp hk).1
    have hM_le : M₀ ≤ 2 ^ (k + 1) := by
      have h1 : 2 ^ k₀ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h2k1_pos : (0 : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by positivity
    have hterm_le : ∀ n ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter Q,
        (1 : ℝ) / n ≤ 1 / (2 : ℝ) ^ k := by
      intro n hn
      have h2kn : 2 ^ k ≤ n := (mem_Ico.mp (mem_filter.mp hn).1).1
      have h2kn_r : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast h2kn
      exact one_div_le_one_div_of_le h2k_pos h2kn_r
    have hcard_sub : ((Ico (2 ^ k) (2 ^ (k + 1))).filter Q).card ≤
        ((range (2 ^ (k + 1))).filter Q).card := by
      refine card_le_card fun n hn => ?_
      obtain ⟨hnI, hnQ⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp hnI).2, hnQ⟩
    have hdM := hM₀ (2 ^ (k + 1)) hM_le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) h2k1_pos.le)] at hdM
    have hcard_δ : (((range (2 ^ (k + 1))).filter Q).card : ℝ) ≤
        δ * ((2 ^ (k + 1) : ℕ) : ℝ) :=
      ((div_lt_iff₀ h2k1_pos).mp hdM).le
    calc ∑ n ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter Q, (1 : ℝ) / n
        ≤ ∑ _n ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter Q, (1 / (2 : ℝ) ^ k) :=
          sum_le_sum hterm_le
      _ = (((Ico (2 ^ k) (2 ^ (k + 1))).filter Q).card : ℝ) * (1 / (2 : ℝ) ^ k) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (((range (2 ^ (k + 1))).filter Q).card : ℝ) * (1 / (2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_sub) (by positivity)
      _ ≤ (δ * ((2 ^ (k + 1) : ℕ) : ℝ)) * (1 / (2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_right hcard_δ (by positivity)
      _ = 2 * δ := by
          push_cast
          rw [pow_succ]
          field_simp
  have hK_bound : ((Ico k₀ K).card : ℝ) ≤ 2 * Real.log (N : ℝ) / Real.log 2 := by
    have hcardK : (Ico k₀ K).card ≤ K := by
      rw [Nat.card_Ico]
      omega
    have h2K1_r : (2 : ℝ) ^ (K - 1) ≤ (N : ℝ) := by exact_mod_cast h2K1_le_N
    have hK1_log : ((K - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (K - 1)) h2K1_r
      rwa [Real.log_pow] at h1
    have hlog2_le_logN : Real.log 2 ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num) (by linarith)
    have hK_eq : (K : ℝ) = ((K - 1 : ℕ) : ℝ) + 1 := by
      have hK1 : 1 ≤ K := Nat.le_add_left 1 _
      exact_mod_cast (Nat.sub_add_cancel hK1).symm
    have hK_mul : (K : ℝ) * Real.log 2 ≤ 2 * Real.log (N : ℝ) := by
      rw [hK_eq]
      linarith
    have hK_div : (K : ℝ) ≤ 2 * Real.log (N : ℝ) / Real.log 2 :=
      (le_div_iff₀ hl2).mpr hK_mul
    exact (show (((Ico k₀ K).card : ℕ) : ℝ) ≤ (K : ℝ) by exact_mod_cast hcardK).trans hK_div
  have hsum_le : ∑ n ∈ (range N).filter (fun n => 0 < n ∧ Q n), (1 : ℝ) / n ≤
      C₀ + (ε / 2) * Real.log (N : ℝ) := by
    have hnn : ∀ n : ℕ, 0 ≤ (1 : ℝ) / n := fun _ => by positivity
    calc ∑ n ∈ (range N).filter (fun n => 0 < n ∧ Q n), (1 : ℝ) / n
        ≤ ∑ n ∈ Ico (1 : ℕ) (2 ^ k₀) ∪
            (Ico k₀ K).biUnion (fun k => (Ico (2 ^ k) (2 ^ (k + 1))).filter Q), (1 : ℝ) / n :=
          sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hnn x)
      _ ≤ C₀ + ∑ n ∈ (Ico k₀ K).biUnion (fun k => (Ico (2 ^ k) (2 ^ (k + 1))).filter Q),
            (1 : ℝ) / n := sum_union_le_of_nonneg _ _ _ hnn
      _ ≤ C₀ + ∑ k ∈ Ico k₀ K, ∑ n ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter Q, (1 : ℝ) / n :=
          add_le_add le_rfl (sum_biUnion_le_of_nonneg _ _ _ hnn)
      _ ≤ C₀ + ∑ _k ∈ Ico k₀ K, (2 * δ) :=
          add_le_add le_rfl (sum_le_sum hblock)
      _ = C₀ + ((Ico k₀ K).card : ℝ) * (2 * δ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ C₀ + (2 * Real.log (N : ℝ) / Real.log 2) * (2 * δ) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hK_bound (by positivity))
      _ = C₀ + (ε / 2) * Real.log (N : ℝ) := by
          have e : (2 * Real.log (N : ℝ) / Real.log 2) * (2 * (ε * Real.log 2 / 8)) =
              (ε / 2) * Real.log (N : ℝ) := by
            field_simp
            ring
          exact congrArg (C₀ + ·) e
  have hC₀_div : C₀ / Real.log (N : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hlogN_pos]
    have h1 := Real.log_lt_log (Real.exp_pos _) hN_gt_exp
    rw [Real.log_exp, div_lt_iff₀ hε] at h1
    nlinarith
  have hnonneg : 0 ≤ (∑ n ∈ (range N).filter (fun n => 0 < n ∧ Q n), (1 : ℝ) / n) /
      Real.log (N : ℝ) :=
    div_nonneg (sum_nonneg (fun _ _ => by positivity)) hlogN_pos.le
  have hdiv_le : (∑ n ∈ (range N).filter (fun n => 0 < n ∧ Q n), (1 : ℝ) / n) /
      Real.log (N : ℝ) ≤ C₀ / Real.log (N : ℝ) + ε / 2 := by
    calc (∑ n ∈ (range N).filter (fun n => 0 < n ∧ Q n), (1 : ℝ) / n) / Real.log (N : ℝ)
        ≤ (C₀ + (ε / 2) * Real.log (N : ℝ)) / Real.log (N : ℝ) :=
          div_le_div_of_nonneg_right hsum_le hlogN_pos.le
      _ = C₀ / Real.log (N : ℝ) + ε / 2 := by
          rw [add_div, mul_div_cancel_right₀ _ hlogN_pos.ne']
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

/-- **Abelian bridge.** Every predicate on `ℕ` of natural density `1` also has logarithmic density `1`. -/
theorem logDensityOne_of_naturalDensityOne (P : ℕ → Prop) [DecidablePred P]
    (h : NaturalDensityOne P) : LogDensityOne P := by
  unfold LogDensityOne
  have hsplit : ∀ N : ℕ,
      (∑ n ∈ (range N).filter (fun n => 0 < n ∧ P n), (1 : ℝ) / n) / Real.log N =
        (∑ n ∈ (range N).filter (fun n => 0 < n), (1 : ℝ) / n) / Real.log N -
          (∑ n ∈ (range N).filter (fun n => 0 < n ∧ ¬ P n), (1 : ℝ) / n) / Real.log N := by
    intro N
    rw [← sub_div]
    congr 1
    have hsum : ∑ n ∈ (range N).filter (fun n => 0 < n ∧ P n), (1 : ℝ) / n +
        ∑ n ∈ (range N).filter (fun n => 0 < n ∧ ¬ P n), (1 : ℝ) / n =
        ∑ n ∈ (range N).filter (fun n => 0 < n), (1 : ℝ) / n := by
      rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun n _ => ?_
      by_cases hn : 0 < n <;> by_cases hp : P n <;> simp [hn, hp]
    linarith
  simp_rw [hsplit]
  simpa using tendsto_harmonic_div_log.sub (tendsto_bad_reciprocal_div_log P h)

/-- Unconditional logarithmic density `1` for finite stopping time (from `Collatz.Terras.terrasEverett`). -/
theorem logDensityOne_stoppingTime :
    open Classical in LogDensityOne (fun n => stoppingTime n < ⊤) := by
  classical
  convert logDensityOne_of_naturalDensityOne _ terrasEverett

/-- Unconditional logarithmic density `1` for polylogarithmic orbit minimum `orbitMin n < (log n) ^ 840`. -/
theorem logDensityOne_orbitMin_polylog :
    open Classical in LogDensityOne (fun n => (orbitMin n : ℝ) < (Real.log (n : ℝ)) ^ 840) := by
  classical
  convert logDensityOne_of_naturalDensityOne _ naturalDensityOne_orbitMin_polylog

/-- Unconditional logarithmic density `1` for power-descent orbit minimum `orbitMin n < n ^ c` (`c > 0`). -/
theorem logDensityOne_orbitMin_rpow (c : ℝ) (hc : 0 < c) :
    open Classical in LogDensityOne (fun n => (orbitMin n : ℝ) < (n : ℝ) ^ c) := by
  classical
  convert logDensityOne_of_naturalDensityOne _ (korenblum_power_descent c hc)

/-- **Claim `C09 → C05`.** Natural-density almost-all descent below any function tending to infinity implies
Tao's logarithmic-density theorem `Collatz.Tao`. -/
theorem tao_of_naturalDensity_descent :
    (∀ f : ℕ → ℝ, Tendsto f atTop atTop →
      open Classical in NaturalDensityOne fun n => (orbitMin n : ℝ) < f n) → Tao := by
  intro h f hf
  classical
  convert logDensityOne_of_naturalDensityOne _ (h f hf)

end PolylogDescent
end Collatz

#print axioms Collatz.PolylogDescent.exists_iterate_T_le_two_mul
#print axioms Collatz.PolylogDescent.orbitMin_le_iterate_T
#print axioms Collatz.PolylogDescent.orbitMin_le_iterate_T₁
#print axioms Collatz.PolylogDescent.naturalDensityOne_polylog_logTime
#print axioms Collatz.PolylogDescent.naturalDensityOne_orbitMin_polylog
#print axioms Collatz.PolylogDescent.korenblum_power_descent_logTime
#print axioms Collatz.PolylogDescent.korenblum_power_descent
#print axioms Collatz.PolylogDescent.logDensityOne_of_naturalDensityOne
#print axioms Collatz.PolylogDescent.logDensityOne_stoppingTime
#print axioms Collatz.PolylogDescent.logDensityOne_orbitMin_polylog
#print axioms Collatz.PolylogDescent.logDensityOne_orbitMin_rpow
#print axioms Collatz.PolylogDescent.tao_of_naturalDensity_descent
