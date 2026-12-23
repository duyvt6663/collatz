import Collatz.Cycles
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Ordered-Schedule Score Descent and Matched-Pair Horizon Obstruction (`W1705`)

Machine-checked Lean 4.33.1 formalization of Research Crafter **`W1705`** (*"A low ordered score
forces exponential descent, yet matched descending paths can score exactly two and N"*, Solver 10 ·
TK437 · L234, connected to `N4080`, `N4353`, `W1694`, `W1685`, and `W1588`).

## Main Results

1. **§2 Infinite-Series Ordered-Schedule Score Model & Dyadic Decomposition**:
   - Connects `Collatz.T₁`, `Collatz.T`, `Collatz.syracuse`, `Collatz.Cycles.oddCount`, `oddPart`,
     and `stepVal`, proving the **Unique Arrival Age Theorem** (`unique_arrival_age_iff`, `W1705`
     §2 line 23) and **Exact Age Uniqueness** (`unique_age_of_same_site_and_oddCount`).
   - Formalizes the full infinite-series revised inverse-square weight model (`wRev u = u^{-2}`,
     `a₁ = 0.005`, `a₂ = 0.31`, `g = 0.08`, `η = 0.005`), arbitrary displaced-match policies
     (`Policy`), exact/common comparison groups `G`, `A`, displaced pressure `R`, `MiddlePasses`,
     `PositionPasses`, and `orderedScore`.
   - Proves the exact dyadic family weights `(M, D) ∈ {(1, 1/4), (1/4, 1), (0, 5/4)} · (16/15) t^{-2}`
     (`dyadicFamily_masses`, `W1705` §3 line 62) and the universal odd-part decomposition
     (`tsum_oddPart_decomp`).

2. **§3 Exact Short-Observation Characterizations, `C_1` Descent, & Endpoint-`1` Zero Score**:
   - `positionPasses_at_diag_iff`: when `j_i = i`, position `i` passes iff `r_i ≡ 2 (mod 3)`,
     independently of the policy `pol`.
   - `positionPasses_at_one_step_iff`: when `j_i = i + 1`, position `i` passes iff
     `r_{i+1} ≡ 4` or `8 (mod 9)`, independently of the policy `pol`.
   - `sum_stepVal_ge_two_mul_sub_C1` & `one_step_endpoint_ratio_le`: exact `C_1` valuation lower
     bound `∑ q_i ≥ 2N - C_1` and `(r_N : ℝ) / m ≤ (22 / 7)^N * 2^(C_1 - 2N)`.
   - `terminal_one_endpointSchedule_score_zero`: whenever `syracuse^[N] m = 1`, observing all
     positions at the endpoint (`endpointSchedule N`) gives `orderedScore = 0` for every policy.

3. **§4 Arbitrary Ordered-Schedule Lyapunov Descent & Collatz Conjecture Equivalence**:
   - `obsStarts_middle_sandwich` (`0.303 W_{i-1} < M_i ≤ 0.8 W_i`), laminar failure nesting,
     displaced-rival uniqueness, and `nonpassing_removal_inequality`
     (`M_i ≤ a D_i + g ∑_{d=0}^{300} R_{i+d, d} + η W_i`).
   - `Q_shift_identity`, `F_step_lt_lam_of_not_passes` (`F_{i-1} < 0.999 F_i`),
     `F_step_lt_cap` (`F_{i-1} < 2.9 F_i`), `lyapunov_ratio_bound`, and our pure-rational Taylor
     certificate `exp_1066_gt_2900_div_999` (`∑_{k=0}^{10} (1066 / 1000)^k / k! > 2900 / 999`)
     closing the §4 micro-gap between `ln(2.9) < 1.065` and `-ln(0.999) = 0.0010005...` in `ℚ`.
   - `low_orderedScore_exponential_descent`: any ordered schedule of score `≤ N / 2000` from odd
     `m` forces either `y ∈ {1, 5}` or `y / m < exp(-N / 4300)` (with `y / t < exp(-N / 31000)`
     for all `10 * i ≤ 4 * N` and odd `t ∈ U_i`).
   - `collatz_conjecture_iff_exists_low_orderedScore`: for **every** fixed policy `pol`,
     `Collatz.Conjecture` is **unconditionally equivalent** to existence, for each odd `m ≥ 7`, of
     some `N ≥ 1` and `sched : OrderedSchedule N` with `2000 * orderedScore pol m sched ≤ N`.

4. **§§5–6 All-Odd Ascent Lemma & Sharp `N ≥ 3` Matched-Descending-Pair Obstruction (`2` vs `N`)**:
   - `shifted_recurrence_sandwich`, `shifted_interval_bound_all` (`2^f v ≤ u < 2^f (v + 1)`), and
     `all_odd_ascent_middlePasses_and_half_weight`.
   - Sharp threshold strengthening from `W1705`'s `N ≥ 4` down to **`N ≥ 3`**
     (`matched_pair_horizon_obstruction`, plus `matched_pair_fails_at_N_eq_two` showing `N = 2`,
     `y = 17 ≢ -1 (mod 27)` fails): symbolic pair `(lowStart N, highStart N)` sharing oddness,
     endpoint `y = 2 · 3^N - 1`, shortcut duration `E`, odd count `N`, odd parity of every odd-step
     valuation, bit length `E + 1`, and leading `N` bits `2^N - 1`, yet having policy-independent
     minimum ordered scores **exactly `2` and `N`** (and both scoring **`N`** under `endpointSchedule N`).

5. **§7 In-Kernel `decide +kernel` Replay Certificates (`W1705` Exact Replay + Wave-10 Sharpenings)**:
   - `old_winner_certificate` (+ symbolic `old_params_start_two_passes_bounds`),
     `constants_certificate` (+ `w1685_singleton_displaced_match`),
     `one_step_residue_certificate`, `shifted_bounds_certificate`,
     `matched_pair_N3_concrete_certificate` (`L = 65856341`, `B_* = 64312661`, `E = 25`, `y = 53`),
     and `pair_replay_3_to_25_certificate`.
-/

namespace Collatz.OrderedScoreObstruction

open Collatz Collatz.Cycles
open scoped BigOperators Classical

/-! ## Section 1 (§2): Shortcut/Syracuse Primitives, Arrival Uniqueness & Inverse-Square Score Model -/

/-- Odd part `o(u) = u / 2^{ν_2(u)}` of a natural number `u` (`W1705` §2 line 17). -/
def oddPart (u : ℕ) : ℕ := u / 2 ^ padicValNat 2 u

/-- Number of shortcut (`T₁`) steps `q = ν_2(3t + 1)` from an odd state `t` to `syracuse t`
(`W1705` §2 line 17). -/
def stepVal (t : ℕ) : ℕ := padicValNat 2 (3 * t + 1)

lemma two_pow_padicValNat_mul_oddPart (u : ℕ) :
    2 ^ padicValNat 2 u * oddPart u = u :=
  Nat.mul_div_cancel' pow_padicValNat_dvd

lemma oddPart_pos {u : ℕ} (hu : 0 < u) : 0 < oddPart u := by
  by_contra h0
  have heq : oddPart u = 0 := by omega
  have hmul := two_pow_padicValNat_mul_oddPart u
  rw [heq, mul_zero] at hmul
  omega

lemma oddPart_mod_two {u : ℕ} (hu : 0 < u) : oddPart u % 2 = 1 := by
  by_contra hne
  have hdvd2 : 2 ∣ oddPart u := Nat.dvd_of_mod_eq_zero (by omega)
  rcases hdvd2 with ⟨q, hq⟩
  have hmul := two_pow_padicValNat_mul_oddPart u
  have hdvd_succ : 2 ^ (padicValNat 2 u + 1) ∣ u := by
    refine ⟨q, ?_⟩
    rw [pow_succ, mul_assoc, ← hq, hmul]
  have hle : padicValNat 2 u + 1 ≤ padicValNat 2 u :=
    (Nat.pow_dvd_iff_le_padicValNat (by decide) (Nat.ne_of_gt hu)).mp hdvd_succ
  omega

lemma padicValNat_two_pow_mul_of_odd {t : ℕ} (ht : t % 2 = 1) (e : ℕ) :
    padicValNat 2 (2 ^ e * t) = e := by
  have ht_pos : 0 < t := by omega
  have hpos : 0 < 2 ^ e * t := by positivity
  apply le_antisymm
  · by_contra hgt
    have hle : e + 1 ≤ padicValNat 2 (2 ^ e * t) := by omega
    have hdvd : 2 ^ (e + 1) ∣ 2 ^ e * t :=
      (Nat.pow_dvd_iff_le_padicValNat (by decide) (Nat.ne_of_gt hpos)).mpr hle
    rw [pow_succ] at hdvd
    have hdvd_t : 2 ∣ t := Nat.dvd_of_mul_dvd_mul_left (by positivity) hdvd
    omega
  · exact (Nat.pow_dvd_iff_le_padicValNat (by decide) (Nat.ne_of_gt hpos)).mp ⟨t, rfl⟩

lemma oddPart_two_pow_mul_of_odd {t : ℕ} (ht : t % 2 = 1) (e : ℕ) :
    oddPart (2 ^ e * t) = t := by
  unfold oddPart
  rw [padicValNat_two_pow_mul_of_odd ht e]
  exact Nat.mul_div_right t (by positivity)

lemma oddPart_of_odd {t : ℕ} (ht : t % 2 = 1) : oddPart t = t := by
  simpa using oddPart_two_pow_mul_of_odd ht 0

lemma padicValNat_of_odd {t : ℕ} (ht : t % 2 = 1) : padicValNat 2 t = 0 := by
  simpa using padicValNat_two_pow_mul_of_odd ht 0

lemma syracuse_eq_oddPart (t : ℕ) : syracuse t = oddPart (3 * t + 1) := rfl

lemma stepVal_pos_of_odd {t : ℕ} (ht : t % 2 = 1) : 1 ≤ stepVal t := by
  unfold stepVal
  have hdvd : 2 ^ 1 ∣ 3 * t + 1 := by
    rw [pow_one]
    exact Nat.dvd_of_mod_eq_zero (by omega)
  exact (Nat.pow_dvd_iff_le_padicValNat (by decide) (by omega)).mp hdvd

lemma two_pow_stepVal_mul_syracuse (t : ℕ) :
    2 ^ stepVal t * syracuse t = 3 * t + 1 :=
  two_pow_padicValNat_mul_oddPart (3 * t + 1)

lemma syracuse_pos (t : ℕ) : 0 < syracuse t :=
  oddPart_pos (by omega : 0 < 3 * t + 1)

lemma syracuse_mod_two (t : ℕ) : syracuse t % 2 = 1 :=
  oddPart_mod_two (by omega : 0 < 3 * t + 1)

lemma syracuse_mod_three_ne_zero (t : ℕ) : syracuse t % 3 ≠ 0 := by
  intro h0
  have hdvd : 3 ∣ 2 ^ stepVal t * syracuse t :=
    dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _
  rw [two_pow_stepVal_mul_syracuse] at hdvd
  omega

lemma iterate_syracuse_mod_two {m : ℕ} (hm : m % 2 = 1) (k : ℕ) :
    syracuse^[k] m % 2 = 1 := by
  induction k with
  | zero => exact hm
  | succ k _ =>
    rw [Function.iterate_succ_apply']
    exact syracuse_mod_two _

lemma iterate_syracuse_pos {m : ℕ} (hm : m % 2 = 1) (k : ℕ) :
    0 < syracuse^[k] m := by
  have hodd := iterate_syracuse_mod_two hm k
  omega

lemma iterate_syracuse_mod_three_ne_zero (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    syracuse^[k] m % 3 ≠ 0 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Function.iterate_succ_apply']
  exact syracuse_mod_three_ne_zero _

lemma syracuse_eq_of_three_mul_add_one {t y q : ℕ} (hy : y % 2 = 1)
    (heq : 3 * t + 1 = 2 ^ q * y) :
    syracuse t = y ∧ stepVal t = q := by
  unfold syracuse stepVal
  rw [heq, padicValNat_two_pow_mul_of_odd hy q]
  exact ⟨Nat.mul_div_right y (by positivity), rfl⟩

/-- `k` pure even halvings under `T₁` divide `2^e * x` by `2^k` and contribute `0` odd departures. -/
lemma iterate_T₁_two_pow_mul (x : ℕ) :
    ∀ {e k : ℕ}, k ≤ e →
      T₁^[k] (2 ^ e * x) = 2 ^ (e - k) * x ∧ oddCount (2 ^ e * x) k = 0 := by
  intro e k
  induction k generalizing e with
  | zero =>
    intro _
    simp [oddCount]
  | succ k ih =>
    intro hle
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    have h1 : T₁ (2 ^ (e' + 1) * x) = 2 ^ e' * x := by
      have hev : (2 ^ (e' + 1) * x) % 2 = 0 := by
        rw [pow_succ', mul_assoc]; omega
      rw [T₁_even hev, pow_succ', mul_assoc, Nat.mul_div_right _ (by decide)]
    have hk_le : k ≤ e' := by omega
    obtain ⟨hit, hodd⟩ := ih hk_le
    have hsub : e' + 1 - (k + 1) = e' - k := by omega
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply, h1, hit, hsub]
    · unfold oddCount
      rw [Finset.sum_range_succ', Function.iterate_zero_apply]
      have hev0 : (2 ^ (e' + 1) * x) % 2 = 0 := by
        rw [pow_succ', mul_assoc]; omega
      have htail : (∑ i ∈ Finset.range k, T₁^[i + 1] (2 ^ (e' + 1) * x) % 2) =
          oddCount (2 ^ e' * x) k := by
        unfold oddCount
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [Function.iterate_succ_apply, h1]
      rw [hev0, add_zero, htail, hodd]

/-- Additivity of `oddCount` along `T₁` composition `m + n`. -/
lemma oddCount_add (u m n : ℕ) :
    oddCount u (m + n) = oddCount u m + oddCount (T₁^[m] u) n := by
  unfold oddCount
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [add_comm m i, Function.iterate_add_apply]

lemma oddCount_mono (u : ℕ) {m n : ℕ} (h : m ≤ n) :
    oddCount u m ≤ oddCount u n := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  rw [oddCount_add]
  omega

/-- From an odd `t`, `T₁` takes `1` odd step to `2^(stepVal t - 1) * syracuse t` followed by
`stepVal t - 1` even halving steps to `syracuse t`. -/
lemma iterate_T₁_within_stepVal_of_odd {t : ℕ} (ht : t % 2 = 1) :
    (∀ s : ℕ, 1 ≤ s → s < stepVal t →
      T₁^[s] t = 2 ^ (stepVal t - s) * syracuse t ∧
        T₁^[s] t % 2 = 0 ∧ oddCount t s = 1) ∧
    (T₁^[stepVal t] t = syracuse t ∧ oddCount t (stepVal t) = 1) := by
  have hq : 1 ≤ stepVal t := stepVal_pos_of_odd ht
  have h1 : T₁ t = 2 ^ (stepVal t - 1) * syracuse t := by
    rw [T₁_odd ht]
    have hmul := two_pow_stepVal_mul_syracuse t
    have hpow : 2 ^ stepVal t = 2 * 2 ^ (stepVal t - 1) := by
      conv_lhs => rw [show stepVal t = (stepVal t - 1) + 1 by omega, pow_succ']
    rw [← hmul, hpow, mul_assoc]
    exact Nat.mul_div_right _ (by decide)
  have hodd1 : oddCount t 1 = 1 := by
    simp [oddCount, ht]
  constructor
  · intro s hs1 hslt
    have hle : s - 1 ≤ stepVal t - 1 := by omega
    obtain ⟨hit, hcnt⟩ := iterate_T₁_two_pow_mul (syracuse t) hle
    have hs_eq : s = 1 + (s - 1) := by omega
    have hit_s : T₁^[s] t = 2 ^ (stepVal t - s) * syracuse t := by
      rw [hs_eq, add_comm 1 (s - 1), Function.iterate_add_apply, Function.iterate_one, h1, hit]
      congr 2
      omega
    have hev_s : T₁^[s] t % 2 = 0 := by
      rw [hit_s]
      have hpos_exp : stepVal t - s = (stepVal t - s - 1) + 1 := by omega
      rw [hpos_exp, pow_succ', mul_assoc]
      omega
    have hcnt_s : oddCount t s = 1 := by
      rw [hs_eq, oddCount_add, hodd1, Function.iterate_one, h1, hcnt]
    exact ⟨hit_s, hev_s, hcnt_s⟩
  · have hle : stepVal t - 1 ≤ stepVal t - 1 := le_rfl
    obtain ⟨hit, hcnt⟩ := iterate_T₁_two_pow_mul (syracuse t) hle
    have hq_eq : stepVal t = 1 + (stepVal t - 1) := by omega
    refine ⟨?_, ?_⟩
    · rw [hq_eq, add_comm 1 (stepVal t - 1), Function.iterate_add_apply, Function.iterate_one,
        h1, hit, Nat.sub_self, pow_zero, one_mul]
    · rw [hq_eq, oddCount_add, hodd1, Function.iterate_one, h1, hcnt]

/-- Exact `T₁`-age at which `u > 0` completes `k` Syracuse steps from `oddPart u`. -/
def arrivalAge (u k : ℕ) : ℕ :=
  padicValNat 2 u + ∑ s ∈ Finset.range k, stepVal (syracuse^[s] (oddPart u))

lemma arrivalAge_zero (u : ℕ) : arrivalAge u 0 = padicValNat 2 u := by
  simp [arrivalAge]

lemma arrivalAge_succ (u k : ℕ) :
    arrivalAge u (k + 1) = arrivalAge u k + stepVal (syracuse^[k] (oddPart u)) := by
  unfold arrivalAge
  rw [Finset.sum_range_succ, add_assoc]

lemma arrivalAge_strictMono {u : ℕ} (hu : 0 < u) :
    StrictMono (arrivalAge u) := by
  refine strictMono_nat_of_lt_succ ?_
  intro k
  rw [arrivalAge_succ]
  have hodd : syracuse^[k] (oddPart u) % 2 = 1 :=
    iterate_syracuse_mod_two (oddPart_mod_two hu) k
  have hpos : 1 ≤ stepVal (syracuse^[k] (oddPart u)) := stepVal_pos_of_odd hodd
  omega

/-- At `arrivalAge u k`, `T₁` lands on `syracuse^[k] (oddPart u)` with `oddCount = k`, while at
strictly intermediate ages `arrivalAge u k < n < arrivalAge u (k + 1)`, `T₁^[n] u` is even. -/
lemma iterate_T₁_arrivalAge_spec {u : ℕ} (hu : 0 < u) :
    (∀ n < padicValNat 2 u, T₁^[n] u % 2 = 0 ∧ oddCount u n = 0) ∧
    (∀ k : ℕ,
      T₁^[arrivalAge u k] u = syracuse^[k] (oddPart u) ∧
      oddCount u (arrivalAge u k) = k ∧
      ∀ n : ℕ, arrivalAge u k < n → n < arrivalAge u (k + 1) →
        T₁^[n] u % 2 = 0 ∧ oddCount u n = k + 1) := by
  have hdecomp := (two_pow_padicValNat_mul_oddPart u).symm
  constructor
  · intro n hn
    obtain ⟨hit, hcnt⟩ := iterate_T₁_two_pow_mul (oddPart u) (le_of_lt hn)
    rw [← hdecomp] at hit hcnt
    have hev : T₁^[n] u % 2 = 0 := by
      rw [hit]
      have hexp : padicValNat 2 u - n = (padicValNat 2 u - n - 1) + 1 := by omega
      rw [hexp, pow_succ', mul_assoc]
      omega
    exact ⟨hev, hcnt⟩
  · intro k
    induction k with
    | zero =>
      rw [arrivalAge_zero, Function.iterate_zero_apply]
      obtain ⟨hit0, hcnt0⟩ := iterate_T₁_two_pow_mul (oddPart u) (le_rfl : padicValNat 2 u ≤ _)
      rw [← hdecomp, Nat.sub_self, pow_zero, one_mul] at hit0
      rw [← hdecomp] at hcnt0
      refine ⟨hit0, hcnt0, ?_⟩
      intro n hgt hlt
      rw [arrivalAge_succ, arrivalAge_zero, Function.iterate_zero_apply] at hlt
      have hodd0 : oddPart u % 2 = 1 := oddPart_mod_two hu
      have hstep := (iterate_T₁_within_stepVal_of_odd hodd0).1 (n - padicValNat 2 u)
        (by omega) (by omega)
      have hn_eq : n = padicValNat 2 u + (n - padicValNat 2 u) := by omega
      have hit_n : T₁^[n] u = T₁^[n - padicValNat 2 u] (oddPart u) := by
        conv_lhs => rw [hn_eq, add_comm (padicValNat 2 u)]
        rw [Function.iterate_add_apply, hit0]
      have hcnt_n : oddCount u n = 1 := by
        rw [hn_eq, oddCount_add, hcnt0, hit0, zero_add, hstep.2.2]
      rw [hit_n]
      exact ⟨hstep.2.1, hcnt_n⟩
    | succ k ih =>
      obtain ⟨hit_k, hcnt_k, _⟩ := ih
      have hodd_k : syracuse^[k] (oddPart u) % 2 = 1 :=
        iterate_syracuse_mod_two (oddPart_mod_two hu) k
      have hstep_end := (iterate_T₁_within_stepVal_of_odd hodd_k).2
      have hit_k1 : T₁^[arrivalAge u (k + 1)] u = syracuse^[k + 1] (oddPart u) := by
        rw [arrivalAge_succ, add_comm (arrivalAge u k), Function.iterate_add_apply,
          hit_k, hstep_end.1, Function.iterate_succ_apply']
      have hcnt_k1 : oddCount u (arrivalAge u (k + 1)) = k + 1 := by
        rw [arrivalAge_succ, oddCount_add, hcnt_k, hit_k, hstep_end.2]
      refine ⟨hit_k1, hcnt_k1, ?_⟩
      intro n hgt hlt
      rw [arrivalAge_succ] at hlt
      have hodd_k1 : syracuse^[k + 1] (oddPart u) % 2 = 1 :=
        iterate_syracuse_mod_two (oddPart_mod_two hu) (k + 1)
      have hmid := (iterate_T₁_within_stepVal_of_odd hodd_k1).1
        (n - arrivalAge u (k + 1)) (by omega) (by omega)
      have hn_eq : n = arrivalAge u (k + 1) + (n - arrivalAge u (k + 1)) := by omega
      have hit_n : T₁^[n] u = T₁^[n - arrivalAge u (k + 1)] (syracuse^[k + 1] (oddPart u)) := by
        conv_lhs => rw [hn_eq, add_comm (arrivalAge u (k + 1))]
        rw [Function.iterate_add_apply, hit_k1]
      have hcnt_n : oddCount u n = k + 2 := by
        rw [hn_eq, oddCount_add, hcnt_k1, hit_k1, hmid.2.2]
      rw [hit_n]
      exact ⟨hmid.2.1, hcnt_n⟩

/-- **Unique Arrival Age Theorem (`W1705` §2 line 23)**: for any `u > 0`, any odd count `k : ℕ`,
and any odd target `z`, `T₁^[n] u = z` with `oddCount u n = k` holds if and only if
`syracuse^[k] (oddPart u) = z` and `n = arrivalAge u k`. -/
theorem unique_arrival_age_iff {u : ℕ} (hu : 0 < u) {z : ℕ} (hz : z % 2 = 1) (k n : ℕ) :
    (T₁^[n] u = z ∧ oddCount u n = k) ↔
      (syracuse^[k] (oddPart u) = z ∧ n = arrivalAge u k) := by
  have hspec := iterate_T₁_arrivalAge_spec hu
  constructor
  · rintro ⟨hit, hcnt⟩
    rcases lt_trichotomy n (arrivalAge u k) with hlt | rfl | hgt
    · -- If `n < arrivalAge u k`, either `n < arrivalAge u 0`, or `arrivalAge u s ≤ n < arrivalAge u (s+1)` for some `s < k`
      exfalso
      by_cases hn0 : n < arrivalAge u 0
      · rw [arrivalAge_zero] at hn0
        have hev := (hspec.1 n hn0).1
        rw [hit] at hev
        omega
      · -- Since `arrivalAge u 0 ≤ n < arrivalAge u k`, note `k ≥ 1` and `n ≤ arrivalAge u (k - 1)` or between `k - 1` and `k`
        have hk1 : 1 ≤ k := by
          by_contra hk0
          have hk_eq : k = 0 := by omega
          subst hk_eq
          exact hn0 hlt
        by_cases hle_prev : n ≤ arrivalAge u (k - 1)
        · have hcnt_le : oddCount u n ≤ oddCount u (arrivalAge u (k - 1)) :=
            oddCount_mono u hle_prev
          rw [(hspec.2 (k - 1)).2.1, hcnt] at hcnt_le
          omega
        · have hmid := (hspec.2 (k - 1)).2.2 n (by omega)
            (by simpa [show k - 1 + 1 = k by omega] using hlt)
          rw [hit] at hmid
          omega
    · exact ⟨hit.symm.trans (hspec.2 k).1 |>.symm, rfl⟩
    · -- If `n > arrivalAge u k`, `n ≥ arrivalAge u k + 1` gives `oddCount u n ≥ k + 1`
      exfalso
      have hodd_at : T₁^[arrivalAge u k] u % 2 = 1 := by
        rw [(hspec.2 k).1]
        exact iterate_syracuse_mod_two (oddPart_mod_two hu) k
      have hcnt_succ : oddCount u (arrivalAge u k + 1) = k + 1 := by
        rw [oddCount_succ, (hspec.2 k).2.1, hodd_at]
      have hle : arrivalAge u k + 1 ≤ n := by omega
      have hmono := oddCount_mono u hle
      rw [hcnt_succ, hcnt] at hmono
      omega
  · rintro ⟨hsyr, rfl⟩
    exact ⟨(hspec.2 k).1.trans hsyr, (hspec.2 k).2.1⟩

/-- **Exact Age Uniqueness at Arbitrary Positive Sites**: no positive start `u > 0` can hit the
same site `T₁^[m₁] u = T₁^[m₂] u` at two different ages `m₁ ≠ m₂` with the same `oddCount`. -/
theorem unique_age_of_same_site_and_oddCount {u : ℕ} (hu : 0 < u) {m₁ m₂ : ℕ}
    (hsite : T₁^[m₁] u = T₁^[m₂] u) (hcnt : oddCount u m₁ = oddCount u m₂) :
    m₁ = m₂ := by
  suffices h : ∀ a b : ℕ, a < b → T₁^[a] u = T₁^[b] u → oddCount u a = oddCount u b → False by
    rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
    · exact False.elim (h m₁ m₂ hlt hsite hcnt)
    · exact heq
    · exact False.elim (h m₂ m₁ hgt hsite.symm hcnt.symm)
  intro a b hlt hs hc
  have hd : 1 ≤ b - a := by omega
  have hadd : b = a + (b - a) := by omega
  have hcnt_diff : oddCount (T₁^[a] u) (b - a) = 0 := by
    have h1 := oddCount_add u a (b - a)
    rw [← hadd, hc] at h1
    omega
  -- If `oddCount z d = 0` for `z > 0` and `d ≥ 1`, then `T₁^[d] z < z`!
  have hstrict_drop : ∀ (d : ℕ), 1 ≤ d → ∀ (z : ℕ), 0 < z → oddCount z d = 0 → T₁^[d] z < z := by
    intro d
    induction d with
    | zero => intro hd0; omega
    | succ d ih =>
      intro _ z hz hcz
      have hz_ev : z % 2 = 0 := by
        have hle := oddCount_mono z (show 1 ≤ d + 1 by omega)
        rw [hcz] at hle
        have h1 : oddCount z 1 = z % 2 := by simp [oddCount]
        omega
      have hTz_lt : T₁ z < z := by
        rw [T₁_even hz_ev]
        omega
      have hTz_pos : 0 < T₁ z := T₁_pos hz
      cases d with
      | zero => simpa using hTz_lt
      | succ d' =>
        have hcz' : oddCount (T₁ z) (d' + 1) = 0 := by
          have hsplit := oddCount_add z 1 (d' + 1)
          rw [show 1 + (d' + 1) = d' + 1 + 1 by omega, hcz, Function.iterate_one] at hsplit
          have h1 : oddCount z 1 = 0 := by simp [oddCount, hz_ev]
          omega
        have hlt' := ih (by omega) (T₁ z) hTz_pos hcz'
        rw [Function.iterate_succ_apply]
        exact lt_trans hlt' hTz_lt
  have hz_pos : 0 < T₁^[a] u := iterate_T₁_pos hu a
  have hdrop := hstrict_drop (b - a) hd (T₁^[a] u) hz_pos hcnt_diff
  rw [← Function.iterate_add_apply, add_comm (b - a) a, ← hadd, ← hs] at hdrop
  exact lt_irrefl _ hdrop

/-! ### 1.2 Revised Inverse-Square Weights, Telescoping Tail, & Dyadic Family Masses -/

/-- Revised inverse-square weight `w(u) = u^{-2}` for `u ≥ 1`, `0` at `u = 0`
(`W1705` §2 line 55). -/
noncomputable def wRev (u : ℕ) : ℝ :=
  if 0 < u then ((u : ℝ) ^ 2)⁻¹ else 0

lemma wRev_nonneg (u : ℕ) : 0 ≤ wRev u := by
  unfold wRev
  split_ifs <;> positivity

lemma wRev_zero : wRev 0 = 0 := by simp [wRev]

lemma wRev_of_pos {u : ℕ} (hu : 0 < u) : wRev u = ((u : ℝ) ^ 2)⁻¹ :=
  if_pos hu

lemma wRev_pos {u : ℕ} (hu : 0 < u) : 0 < wRev u := by
  rw [wRev_of_pos hu]
  positivity

lemma wRev_two_pow_mul {t : ℕ} (ht : 0 < t) (e : ℕ) :
    wRev (2 ^ e * t) = (1 / 4 : ℝ) ^ e * wRev t := by
  have hpos : 0 < 2 ^ e * t := by positivity
  rw [wRev_of_pos hpos, wRev_of_pos ht]
  push_cast
  have h4 : (1 / 4 : ℝ) ^ e = (((2 : ℝ) ^ e) ^ 2)⁻¹ := by
    rw [one_div, inv_pow, ← pow_mul, mul_comm e 2, pow_mul]
    norm_num
  rw [h4, mul_pow, mul_inv]

/-- Elementary telescoping step `((u : ℝ)^2)⁻¹ ≤ (u - 1)⁻¹ - u⁻¹` for `u ≥ 2`. -/
lemma wRev_le_inv_sub_inv {u : ℕ} (hu : 2 ≤ u) :
    wRev u ≤ 1 / ((u - 1 : ℕ) : ℝ) - 1 / (u : ℝ) := by
  rw [wRev_of_pos (by omega)]
  have hu1_pos : (0 : ℝ) < ((u - 1 : ℕ) : ℝ) := by
    have : 1 ≤ u - 1 := by omega
    positivity
  have hu_pos : (0 : ℝ) < (u : ℝ) := by positivity
  have hcast : ((u - 1 : ℕ) : ℝ) + 1 = (u : ℝ) := by
    exact_mod_cast (show (u - 1) + 1 = u by omega)
  have hdiff :
      1 / ((u - 1 : ℕ) : ℝ) - 1 / (u : ℝ) =
        1 / (((u - 1 : ℕ) : ℝ) * (u : ℝ)) := by
    field_simp
    linarith
  rw [hdiff, one_div]
  refine inv_anti₀ (by positivity) ?_
  nlinarith

/-- Finite telescoping tail bound `∑_{u = K + 1}^{K + d} u^{-2} ≤ 1 / K` for `K ≥ 1`. -/
lemma sum_wRev_Icc_gt_le {K : ℕ} (hK : 1 ≤ K) (d : ℕ) :
    ∑ u ∈ Finset.Icc (K + 1) (K + d), wRev u ≤ 1 / (K : ℝ) - 1 / ((K + d : ℕ) : ℝ) := by
  induction d with
  | zero =>
    have hempty : Finset.Icc (K + 1) (K + 0) = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty]
    simp
  | succ d ih =>
    have hins : Finset.Icc (K + 1) (K + (d + 1)) =
        insert (K + d + 1) (Finset.Icc (K + 1) (K + d)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : K + d + 1 ∉ Finset.Icc (K + 1) (K + d) := by
      simp only [Finset.mem_Icc]; omega
    rw [hins, Finset.sum_insert hnot]
    have hstep := wRev_le_inv_sub_inv (u := K + d + 1) (by omega)
    have hsub : K + d + 1 - 1 = K + d := by omega
    rw [hsub] at hstep
    have hcast : ((K + (d + 1) : ℕ) : ℝ) = ((K + d + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show K + (d + 1) = K + d + 1 by omega)
    rw [hcast]
    linarith

/-- Global summability of `wRev` (`∑' u, u^{-2} ≤ 2`). -/
theorem summable_wRev : Summable wRev := by
  refine summable_of_sum_le wRev_nonneg (c := (2 : ℝ)) ?_
  intro F
  let M := F.sup id
  have hsub : F ⊆ Finset.range (M + 2) := by
    intro u hu
    rw [Finset.mem_range]
    have hle : u ≤ M := Finset.le_sup (f := id) hu
    omega
  calc
    ∑ u ∈ F, wRev u
        ≤ ∑ u ∈ Finset.range (M + 2), wRev u :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => wRev_nonneg _)
    _ = wRev 0 + wRev 1 + ∑ u ∈ Finset.Icc 2 (1 + M), wRev u := by
          have hsplit : Finset.range (M + 2) = insert 0 (insert 1 (Finset.Icc 2 (1 + M))) := by
            ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hsplit, Finset.sum_insert (by simp [Finset.mem_Icc]),
            Finset.sum_insert (by simp [Finset.mem_Icc])]
          ring
    _ ≤ 0 + 1 + (1 / (1 : ℝ) - 1 / ((1 + M : ℕ) : ℝ)) := by
          have h0 : wRev 0 = 0 := wRev_zero
          have h1 : wRev 1 = 1 := by simp [wRev]
          have htail := sum_wRev_Icc_gt_le (K := 1) le_rfl M
          linarith
    _ ≤ 2 := by
          have hpos : (0 : ℝ) ≤ 1 / ((1 + M : ℕ) : ℝ) := by positivity
          linarith

/-- **Inverse-Square Tail Bound (`W1705` §3 line 89)**: for every `K ≥ 1`,
`∑'_{u > K} u^{-2} ≤ 1 / K` (at `K = 100`, `≤ 1 / 100`). -/
theorem tsum_wRev_gt_le {K : ℕ} (hK : 1 ≤ K) :
    (∑' u : ℕ, if K < u then wRev u else 0) ≤ 1 / (K : ℝ) := by
  refine Real.tsum_le_of_sum_le
    (fun u => by split_ifs <;> [exact wRev_nonneg u; exact le_rfl]) ?_
  intro F
  let M := F.sup id
  have hsub : F.filter (fun u => K < u) ⊆ Finset.Icc (K + 1) (K + M) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    have hle : u ≤ M := Finset.le_sup (f := id) hu.1
    rw [Finset.mem_Icc]
    omega
  rw [← Finset.sum_filter]
  calc
    ∑ u ∈ F.filter (fun u => K < u), wRev u
        ≤ ∑ u ∈ Finset.Icc (K + 1) (K + M), wRev u :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => wRev_nonneg _)
    _ ≤ 1 / (K : ℝ) - 1 / ((K + M : ℕ) : ℝ) := sum_wRev_Icc_gt_le hK M
    _ ≤ 1 / (K : ℝ) := by
          have hpos : (0 : ℝ) ≤ 1 / ((K + M : ℕ) : ℝ) := by positivity
          linarith

/-- Set-indicator inverse-square weight `1_S(u) * wRev u`, encapsulating `Decidable` inside the
definition so infinite-series rewrites unify instantaneously. -/
noncomputable def indW (S : Set ℕ) (u : ℕ) : ℝ :=
  if u ∈ S then wRev u else 0

lemma indW_of_mem {S : Set ℕ} {u : ℕ} (h : u ∈ S) : indW S u = wRev u := if_pos h

lemma indW_of_not_mem {S : Set ℕ} {u : ℕ} (h : u ∉ S) : indW S u = 0 := if_neg h

lemma indW_zero (S : Set ℕ) : indW S 0 = 0 := by
  unfold indW; split_ifs <;> simp [wRev_zero]

lemma indW_nonneg (S : Set ℕ) (u : ℕ) : 0 ≤ indW S u := by
  unfold indW; split_ifs <;> [exact wRev_nonneg u; exact le_rfl]

lemma indW_le_wRev (S : Set ℕ) (u : ℕ) : indW S u ≤ wRev u := by
  unfold indW; split_ifs <;> [exact le_rfl; exact wRev_nonneg u]

lemma summable_indW (S : Set ℕ) : Summable (indW S) :=
  Summable.of_nonneg_of_le (indW_nonneg S) (indW_le_wRev S) summable_wRev

/-- Middle (`u ≡ 2 mod 3`) subset of `S`. -/
def middleSub (S : Set ℕ) : Set ℕ := {u : ℕ | u ∈ S ∧ u % 3 = 2}

/-- Nonmiddle (`u ≢ 2 mod 3`) subset of `S`. -/
def otherSub (S : Set ℕ) : Set ℕ := {u : ℕ | u ∈ S ∧ u % 3 ≠ 2}

/-- Total inverse-square weight `W(S)` of a subset `S : Set ℕ` (`W1705` §2 line 23). -/
noncomputable def mass (S : Set ℕ) : ℝ :=
  ∑' u : ℕ, indW S u

/-- Middle (`u ≡ 2 mod 3`) inverse-square weight `M(S)` (`W1705` §2 line 23). -/
noncomputable def middleMass (S : Set ℕ) : ℝ :=
  mass (middleSub S)

/-- Nonmiddle (`u ≢ 2 mod 3`) inverse-square weight `D(S)` (`W1705` §2 line 23). -/
noncomputable def otherMass (S : Set ℕ) : ℝ :=
  mass (otherSub S)

lemma mass_nonneg (S : Set ℕ) : 0 ≤ mass S :=
  tsum_nonneg (indW_nonneg S)

lemma middleMass_nonneg (S : Set ℕ) : 0 ≤ middleMass S :=
  mass_nonneg (middleSub S)

lemma otherMass_nonneg (S : Set ℕ) : 0 ≤ otherMass S :=
  mass_nonneg (otherSub S)

lemma mass_empty : mass (∅ : Set ℕ) = 0 := by
  unfold mass
  convert tsum_zero with u
  exact indW_of_not_mem (Set.notMem_empty u)

lemma middleMass_empty : middleMass (∅ : Set ℕ) = 0 := by
  unfold middleMass
  have h : middleSub (∅ : Set ℕ) = ∅ := by ext u; simp [middleSub]
  rw [h, mass_empty]

lemma mass_mono {S₁ S₂ : Set ℕ} (h : S₁ ⊆ S₂) : mass S₁ ≤ mass S₂ :=
  Summable.tsum_le_tsum
    (fun u => by
      by_cases h1 : u ∈ S₁
      · rw [indW_of_mem h1, indW_of_mem (h h1)]
      · rw [indW_of_not_mem h1]; exact indW_nonneg S₂ u)
    (summable_indW S₁) (summable_indW S₂)

lemma middleMass_mono {S₁ S₂ : Set ℕ} (h : S₁ ⊆ S₂) : middleMass S₁ ≤ middleMass S₂ :=
  mass_mono (fun _ hu => ⟨h hu.1, hu.2⟩)

lemma otherMass_mono {S₁ S₂ : Set ℕ} (h : S₁ ⊆ S₂) : otherMass S₁ ≤ otherMass S₂ :=
  mass_mono (fun _ hu => ⟨h hu.1, hu.2⟩)

lemma mass_eq_middleMass_add_otherMass (S : Set ℕ) :
    mass S = middleMass S + otherMass S := by
  unfold middleMass otherMass mass
  rw [← (summable_indW (middleSub S)).tsum_add (summable_indW (otherSub S))]
  congr 1
  ext u
  by_cases hu : u ∈ S
  · by_cases hm : u % 3 = 2
    · have hm1 : u ∈ middleSub S := ⟨hu, hm⟩
      have hm2 : u ∉ otherSub S := fun h => h.2 hm
      rw [indW_of_mem hu, indW_of_mem hm1, indW_of_not_mem hm2, add_zero]
    · have hm1 : u ∉ middleSub S := fun h => hm h.2
      have hm2 : u ∈ otherSub S := ⟨hu, hm⟩
      rw [indW_of_mem hu, indW_of_not_mem hm1, indW_of_mem hm2, zero_add]
  · have hm1 : u ∉ middleSub S := fun h => hu h.1
    have hm2 : u ∉ otherSub S := fun h => hu h.1
    rw [indW_of_not_mem hu, indW_of_not_mem hm1, indW_of_not_mem hm2, add_zero]

lemma mass_union_le (S₁ S₂ : Set ℕ) :
    mass (S₁ ∪ S₂) ≤ mass S₁ + mass S₂ := by
  unfold mass
  rw [← (summable_indW S₁).tsum_add (summable_indW S₂)]
  refine Summable.tsum_le_tsum ?_ (summable_indW (S₁ ∪ S₂))
    ((summable_indW S₁).add (summable_indW S₂))
  intro u
  by_cases ha : u ∈ S₁
  · have hu : u ∈ S₁ ∪ S₂ := Or.inl ha
    rw [indW_of_mem hu, indW_of_mem ha]
    linarith [indW_nonneg S₂ u]
  · by_cases hb : u ∈ S₂
    · have hu : u ∈ S₁ ∪ S₂ := Or.inr hb
      rw [indW_of_mem hu, indW_of_not_mem ha, indW_of_mem hb, zero_add]
    · have hu : u ∉ S₁ ∪ S₂ := fun h => h.elim ha hb
      rw [indW_of_not_mem hu, indW_of_not_mem ha, indW_of_not_mem hb, add_zero]

lemma middleMass_union_le (S₁ S₂ : Set ℕ) :
    middleMass (S₁ ∪ S₂) ≤ middleMass S₁ + middleMass S₂ := by
  unfold middleMass
  have heq : middleSub (S₁ ∪ S₂) = middleSub S₁ ∪ middleSub S₂ := by
    ext u; simp only [middleSub, Set.mem_union, Set.mem_ofPred]; tauto
  rw [heq]
  exact mass_union_le (middleSub S₁) (middleSub S₂)

/-- Reindex any series `∑' b, f b` along an injective parameterization `g : α → β` covering its support. -/
lemma tsum_eq_of_injective_cover {α β : Type*} (f : β → ℝ) {g : α → β}
    (hg : Function.Injective g) (hcov : ∀ b, f b ≠ 0 → b ∈ Set.range g) :
    (∑' b : β, f b) = ∑' a : α, f (g a) :=
  (hg.tsum_eq (fun b hb => hcov b (Function.mem_support.mp hb))).symm

lemma mass_eq_tsum_of_injective {α : Type*} {S : Set ℕ} {g : α → ℕ}
    (hg : Function.Injective g) (hcov : ∀ u ∈ S, u ∈ Set.range g) :
    mass S = ∑' a : α, indW S (g a) := by
  unfold mass
  refine tsum_eq_of_injective_cover (indW S) hg ?_
  intro u hne
  by_cases hm : u ∈ S
  · exact hcov u hm
  · exact False.elim (hne (indW_of_not_mem hm))

lemma middleMass_singleton {v : ℕ} (hv : v % 3 = 2) :
    middleMass ({v} : Set ℕ) = wRev v := by
  unfold middleMass
  have hinj : Function.Injective (fun _ : Unit => v) := fun _ _ _ => rfl
  rw [mass_eq_tsum_of_injective hinj (fun u hu => ⟨(), hu.1.symm⟩), tsum_fintype]
  have hmem : v ∈ middleSub ({v} : Set ℕ) := ⟨rfl, hv⟩
  simp [indW_of_mem hmem]

lemma otherMass_singleton_of_mod_eq_two {v : ℕ} (hv : v % 3 = 2) :
    otherMass ({v} : Set ℕ) = 0 := by
  unfold otherMass
  have hempty : otherSub ({v} : Set ℕ) = ∅ := by
    ext u
    simp only [otherSub, Set.mem_singleton_iff, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
    rintro ⟨rfl, hne⟩
    exact hne hv
  rw [hempty, mass_empty]

lemma le_middleMass_of_mem {S : Set ℕ} {v : ℕ} (hvS : v ∈ S) (hvm : v % 3 = 2) :
    wRev v ≤ middleMass S := by
  rw [← middleMass_singleton hvm]
  exact middleMass_mono (Set.singleton_subset_iff.mpr hvS)

lemma le_otherMass_finset {S : Set ℕ} (F : Finset ℕ)
    (hsub : ∀ u ∈ F, u ∈ S ∧ u % 3 ≠ 2) :
    ∑ u ∈ F, wRev u ≤ otherMass S := by
  unfold otherMass mass
  have hle : ∑ u ∈ F, wRev u = ∑ u ∈ F, indW (otherSub S) u := by
    refine Finset.sum_congr rfl ?_
    intro u hu
    exact (indW_of_mem (hsub u hu)).symm
  rw [hle]
  exact (summable_indW (otherSub S)).sum_le_tsum F (fun u _ => indW_nonneg _ u)

/-- **Universal Odd-Part Dyadic Series Decomposition**: every nonnegative summable series `h` on `ℕ`
with `h 0 = 0` decomposes uniquely over odd bases `t` and dyadic exponents `e : ℕ` (`u = 2^e * t`). -/
theorem tsum_oddPart_decomp {h : ℕ → ℝ} (h_nn : ∀ u, 0 ≤ h u) (h0 : h 0 = 0)
    (h_sum : Summable h) :
    Summable (fun t : ℕ => if t % 2 = 1 then ∑' e : ℕ, h (2 ^ e * t) else 0) ∧
      (∑' u : ℕ, h u) = ∑' t : ℕ, if t % 2 = 1 then ∑' e : ℕ, h (2 ^ e * t) else 0 := by
  have h_dyad_sum : ∀ t : ℕ, t % 2 = 1 → Summable (fun e : ℕ => h (2 ^ e * t)) := by
    intro t ht
    have hinj : Function.Injective (fun e : ℕ => 2 ^ e * t) := by
      intro e₁ e₂ heq
      have h1 := padicValNat_two_pow_mul_of_odd ht e₁
      have h2 := padicValNat_two_pow_mul_of_odd ht e₂
      dsimp only at heq
      rw [← h1, ← h2, heq]
    exact h_sum.comp_injective hinj
  -- First prove every finite partial sum over odd `t ∈ T` is `≤ ∑' u, h u`
  have hfin_le : ∀ T : Finset ℕ,
      ∑ t ∈ T, (if t % 2 = 1 then ∑' e : ℕ, h (2 ^ e * t) else 0) ≤ ∑' u : ℕ, h u := by
    intro T
    let T_odd := T.filter (fun t => t % 2 = 1)
    rw [← Finset.sum_filter]
    change ∑ t ∈ T_odd, (∑' e : ℕ, h (2 ^ e * t)) ≤ ∑' u : ℕ, h u
    rw [← Summable.tsum_finsetSum (fun t ht => h_dyad_sum t (Finset.mem_filter.mp ht).2)]
    refine Real.tsum_le_of_sum_le
      (fun e => Finset.sum_nonneg (fun t _ => h_nn _)) ?_
    intro E_set
    let φ : ℕ × ℕ → ℕ := fun p => 2 ^ p.1 * p.2
    have hφ_inj : Set.InjOn φ ↑(E_set ×ˢ T_odd) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have ht₁ : p₁.2 % 2 = 1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).2).2
      have ht₂ : p₂.2 % 2 = 1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).2).2
      have ho₁ := oddPart_two_pow_mul_of_odd ht₁ p₁.1
      have ho₂ := oddPart_two_pow_mul_of_odd ht₂ p₂.1
      have hv₁ := padicValNat_two_pow_mul_of_odd ht₁ p₁.1
      have hv₂ := padicValNat_two_pow_mul_of_odd ht₂ p₂.1
      dsimp only [φ] at heq
      have h2_eq : p₁.2 = p₂.2 := by rw [← ho₁, heq, ho₂]
      have h1_eq : p₁.1 = p₂.1 := by rw [← hv₁, heq, hv₂]
      exact Prod.ext h1_eq h2_eq
    have hprod_sum :
        ∑ e ∈ E_set, ∑ t ∈ T_odd, h (2 ^ e * t) =
          ∑ u ∈ (E_set ×ˢ T_odd).image φ, h u := by
      rw [Finset.sum_image hφ_inj, Finset.sum_product]
    rw [hprod_sum]
    exact h_sum.sum_le_tsum _ (fun u _ => h_nn u)
  have houter_sum :
      Summable (fun t : ℕ => if t % 2 = 1 then ∑' e : ℕ, h (2 ^ e * t) else 0) :=
    summable_of_sum_le
      (fun t => by split_ifs <;> [exact tsum_nonneg (fun _ => h_nn _); exact le_rfl])
      hfin_le
  refine ⟨houter_sum, le_antisymm ?_ (Real.tsum_le_of_sum_le
    (fun t => by split_ifs <;> [exact tsum_nonneg (fun _ => h_nn _); exact le_rfl]) hfin_le)⟩
  refine Real.tsum_le_of_sum_le h_nn ?_
  intro F
  let F_pos := F.filter (fun u => 0 < u)
  have hF_eq : ∑ u ∈ F, h u = ∑ u ∈ F_pos, h u := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ F) ?_
    intro u hu hnot
    have hnot_pos : ¬ 0 < u := fun hp => hnot (Finset.mem_filter.mpr ⟨hu, hp⟩)
    have hu0 : u = 0 := by omega
    rw [hu0, h0]
  rw [hF_eq]
  let T_fin := F_pos.image oddPart
  let E_max := F_pos.sup (padicValNat 2)
  let Rect := Finset.range (E_max + 1) ×ˢ T_fin
  let φ : ℕ × ℕ → ℕ := fun p => 2 ^ p.1 * p.2
  have hsub_img : F_pos ⊆ Rect.image φ := by
    intro u hu
    rw [Finset.mem_image]
    refine ⟨(padicValNat 2 u, oddPart u), ?_, two_pow_padicValNat_mul_oddPart u⟩
    rw [Finset.mem_product, Finset.mem_range]
    have hle : padicValNat 2 u ≤ E_max := Finset.le_sup (f := padicValNat 2) hu
    exact ⟨by omega, Finset.mem_image_of_mem oddPart hu⟩
  calc
    ∑ u ∈ F_pos, h u
        ≤ ∑ u ∈ Rect.image φ, h u :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun _ _ _ => h_nn _)
    _ ≤ ∑ p ∈ Rect, h (φ p) := Finset.sum_image_le_of_nonneg (fun _ _ => h_nn _)
    _ = ∑ t ∈ T_fin, ∑ e ∈ Finset.range (E_max + 1), h (2 ^ e * t) := by
          rw [Finset.sum_product, Finset.sum_comm]
    _ ≤ ∑ t ∈ T_fin, (if t % 2 = 1 then ∑' e : ℕ, h (2 ^ e * t) else 0) := by
          refine Finset.sum_le_sum ?_
          intro t ht
          rw [Finset.mem_image] at ht
          rcases ht with ⟨u, hu, rfl⟩
          have ht_odd : oddPart u % 2 = 1 := oddPart_mod_two (Finset.mem_filter.mp hu).2
          rw [if_pos ht_odd]
          exact (h_dyad_sum _ ht_odd).sum_le_tsum _ (fun _ _ => h_nn _)
    _ ≤ ∑' t : ℕ, if t % 2 = 1 then ∑' e : ℕ, h (2 ^ e * t) else 0 :=
          houter_sum.sum_le_tsum T_fin
            (fun t _ => by split_ifs <;> [exact tsum_nonneg (fun _ => h_nn _); exact le_rfl])

/-- Dyadic family `{2^e * t | e : ℕ} = {u > 0 | oddPart u = t}` of an odd positive `t`
(`W1705` §3 line 62). -/
def dyadicFamily (t : ℕ) : Set ℕ :=
  {u : ℕ | 0 < u ∧ oddPart u = t}

lemma two_pow_mul_mem_dyadicFamily {t : ℕ} (ht : t % 2 = 1) (e : ℕ) :
    2 ^ e * t ∈ dyadicFamily t := by
  have ht_pos : 0 < t := by omega
  exact ⟨by positivity, oddPart_two_pow_mul_of_odd ht e⟩

/-- **Exact Dyadic Family Weights (`W1705` §3 line 62)**: for any odd `t`, the total mass of
`dyadicFamily t` is `(4 / 3) * wRev t = (5 / 4) * (16 / 15) * wRev t`, and `(M, D)` in units
`(16 / 15) * wRev t` is `(1, 1/4)`, `(1/4, 1)`, or `(0, 5/4)` according as `t ≡ 2, 1, 0 (mod 3)`. -/
theorem dyadicFamily_masses {t : ℕ} (ht : t % 2 = 1) :
    mass (dyadicFamily t) = (4 / 3 : ℝ) * wRev t ∧
    (t % 3 = 2 →
      middleMass (dyadicFamily t) = (16 / 15 : ℝ) * wRev t ∧
      otherMass (dyadicFamily t) = (1 / 4 : ℝ) * ((16 / 15 : ℝ) * wRev t)) ∧
    (t % 3 = 1 →
      middleMass (dyadicFamily t) = (1 / 4 : ℝ) * ((16 / 15 : ℝ) * wRev t) ∧
      otherMass (dyadicFamily t) = (16 / 15 : ℝ) * wRev t) ∧
    (t % 3 = 0 →
      middleMass (dyadicFamily t) = 0 ∧
      otherMass (dyadicFamily t) = (5 / 4 : ℝ) * ((16 / 15 : ℝ) * wRev t)) := by
  have ht_pos : 0 < t := by omega
  let g0 : ℕ → ℕ := fun e => 2 ^ e * t
  have hg0_inj : Function.Injective g0 := by
    intro e₁ e₂ heq
    have h1 := padicValNat_two_pow_mul_of_odd ht e₁
    have h2 := padicValNat_two_pow_mul_of_odd ht e₂
    dsimp only [g0] at heq
    rw [← h1, ← h2, heq]
  have hmass : mass (dyadicFamily t) = (4 / 3 : ℝ) * wRev t := by
    rw [mass_eq_tsum_of_injective hg0_inj (fun u hu => by
      rcases hu with ⟨_, rfl⟩
      exact ⟨padicValNat 2 u, two_pow_padicValNat_mul_oddPart u⟩)]
    have hterm : (fun e : ℕ => indW (dyadicFamily t) (g0 e)) =
        fun e : ℕ => wRev t * (1 / 4 : ℝ) ^ e := by
      ext e
      rw [indW_of_mem (two_pow_mul_mem_dyadicFamily ht e), wRev_two_pow_mul ht_pos e, mul_comm]
    rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have hpow3 : ∀ s : ℕ, 2 ^ (2 * s) % 3 = 1 ∧ 2 ^ (2 * s + 1) % 3 = 2 := by
    intro s
    induction s with
    | zero => decide
    | succ s ih =>
      have h1 : 2 ^ (2 * (s + 1)) = 4 * 2 ^ (2 * s) := by
        rw [show 2 * (s + 1) = 2 * s + 2 by omega, pow_add]; ring
      have h2 : 2 ^ (2 * (s + 1) + 1) = 2 * 2 ^ (2 * (s + 1)) := by rw [pow_succ']
      omega
  have htot_split := mass_eq_middleMass_add_otherMass (dyadicFamily t)
  refine ⟨hmass, ?_, ?_, ?_⟩
  · intro ht3
    have hmid : middleMass (dyadicFamily t) = (16 / 15 : ℝ) * wRev t := by
      unfold middleMass
      let ge : ℕ → ℕ := fun s => 2 ^ (2 * s) * t
      have hge_inj : Function.Injective ge := by
        intro s₁ s₂ heq
        have := hg0_inj heq
        omega
      rw [mass_eq_tsum_of_injective hge_inj (fun u hu => by
        obtain ⟨⟨_, ho⟩, hmod3⟩ := hu
        have hu_eq : 2 ^ padicValNat 2 u * t = u := by
          rw [← ho]; exact two_pow_padicValNat_mul_oddPart u
        rcases Nat.even_or_odd' (padicValNat 2 u) with ⟨s, hs | hs⟩
        · exact ⟨s, by dsimp only [ge]; rw [← hs, hu_eq]⟩
        · exfalso
          have hp2 := (hpow3 s).2
          have hbad : (2 ^ (2 * s + 1) * t) % 3 = 1 := by
            rw [Nat.mul_mod, hp2, ht3]
          rw [← hs, hu_eq] at hbad
          omega)]
      have hterm : (fun s : ℕ => indW (middleSub (dyadicFamily t)) (ge s)) =
          fun s : ℕ => wRev t * (1 / 16 : ℝ) ^ s := by
        ext s
        have hmod : (ge s) % 3 = 2 := by
          dsimp only [ge]; rw [Nat.mul_mod, (hpow3 s).1, ht3]
        have hmem_s : ge s ∈ middleSub (dyadicFamily t) :=
          ⟨two_pow_mul_mem_dyadicFamily ht (2 * s), hmod⟩
        rw [indW_of_mem hmem_s]
        dsimp only [ge]
        rw [wRev_two_pow_mul ht_pos (2 * s), pow_mul]
        norm_num
        ring
      rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    exact ⟨hmid, by linarith⟩
  · intro ht3
    have hmid : middleMass (dyadicFamily t) = (1 / 4 : ℝ) * ((16 / 15 : ℝ) * wRev t) := by
      unfold middleMass
      let go : ℕ → ℕ := fun s => 2 ^ (2 * s + 1) * t
      have hgo_inj : Function.Injective go := by
        intro s₁ s₂ heq
        have := hg0_inj heq
        omega
      rw [mass_eq_tsum_of_injective hgo_inj (fun u hu => by
        obtain ⟨⟨_, ho⟩, hmod3⟩ := hu
        have hu_eq : 2 ^ padicValNat 2 u * t = u := by
          rw [← ho]; exact two_pow_padicValNat_mul_oddPart u
        rcases Nat.even_or_odd' (padicValNat 2 u) with ⟨s, hs | hs⟩
        · exfalso
          have hp1 := (hpow3 s).1
          have hbad : (2 ^ (2 * s) * t) % 3 = 1 := by
            rw [Nat.mul_mod, hp1, ht3]
          rw [← hs, hu_eq] at hbad
          omega
        · exact ⟨s, by dsimp only [go]; rw [← hs, hu_eq]⟩)]
      have hterm : (fun s : ℕ => indW (middleSub (dyadicFamily t)) (go s)) =
          fun s : ℕ => ((1 / 4 : ℝ) * wRev t) * (1 / 16 : ℝ) ^ s := by
        ext s
        have hmod : (go s) % 3 = 2 := by
          dsimp only [go]; rw [Nat.mul_mod, (hpow3 s).2, ht3]
        have hmem_s : go s ∈ middleSub (dyadicFamily t) :=
          ⟨two_pow_mul_mem_dyadicFamily ht (2 * s + 1), hmod⟩
        rw [indW_of_mem hmem_s]
        dsimp only [go]
        rw [wRev_two_pow_mul ht_pos (2 * s + 1), pow_succ, pow_mul]
        norm_num
        ring
      rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    exact ⟨hmid, by linarith⟩
  · intro ht3
    have hmid : middleMass (dyadicFamily t) = 0 := by
      unfold middleMass
      have hempty : middleSub (dyadicFamily t) = ∅ := by
        ext u
        simp only [middleSub, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, ho⟩, hmod3⟩
        have hu_eq : 2 ^ padicValNat 2 u * t = u := by
          rw [← ho]; exact two_pow_padicValNat_mul_oddPart u
        have h0 : u % 3 = 0 := by
          rw [← hu_eq, Nat.mul_mod, ht3, mul_zero]; rfl
        omega
      rw [hempty, mass_empty]
    exact ⟨hmid, by linarith⟩

/-- Series formula for `mass`, `middleMass`, and `otherMass` of any odd-part-invariant set
`{u > 0 | P (oddPart u)}`. -/
lemma oddPart_set_masses (P : ℕ → Prop) :
    let S : Set ℕ := {u : ℕ | 0 < u ∧ P (oddPart u)}
    Summable (fun t : ℕ => if t % 2 = 1 ∧ P t then (4 / 3 : ℝ) * wRev t else 0) ∧
    mass S = (∑' t : ℕ, if t % 2 = 1 ∧ P t then (4 / 3 : ℝ) * wRev t else 0) ∧
    middleMass S = (∑' t : ℕ, if t % 2 = 1 ∧ P t then middleMass (dyadicFamily t) else 0) ∧
    otherMass S = (∑' t : ℕ, if t % 2 = 1 ∧ P t then otherMass (dyadicFamily t) else 0) := by
  intro S
  have h1 := tsum_oddPart_decomp (indW_nonneg S) (indW_zero S) (summable_indW S)
  have h1_term :
      (fun t : ℕ => if t % 2 = 1 then ∑' e : ℕ, indW S (2 ^ e * t) else 0) =
        (fun t : ℕ => if t % 2 = 1 ∧ P t then (4 / 3 : ℝ) * wRev t else 0) := by
    ext t
    by_cases ht : t % 2 = 1
    · have ht_pos : 0 < t := by omega
      by_cases hP : P t
      · rw [if_pos ht, if_pos ⟨ht, hP⟩]
        have heq : (fun e : ℕ => indW S (2 ^ e * t)) =
            fun e : ℕ => wRev t * (1 / 4 : ℝ) ^ e := by
          ext e
          have hmem : 2 ^ e * t ∈ S :=
            ⟨by positivity, by rw [oddPart_two_pow_mul_of_odd ht e]; exact hP⟩
          rw [indW_of_mem hmem, wRev_two_pow_mul ht_pos e, mul_comm]
        rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        ring
      · rw [if_pos ht, if_neg (by tauto)]
        convert tsum_zero with e
        refine indW_of_not_mem fun hm => hP ?_
        have ho := hm.2
        rw [oddPart_two_pow_mul_of_odd ht e] at ho
        exact ho
    · simp [ht]
  have h2 := tsum_oddPart_decomp
    (indW_nonneg (middleSub S)) (indW_zero (middleSub S)) (summable_indW (middleSub S))
  have h2_term :
      (fun t : ℕ => if t % 2 = 1 then ∑' e : ℕ, indW (middleSub S) (2 ^ e * t) else 0) =
        (fun t : ℕ => if t % 2 = 1 ∧ P t then middleMass (dyadicFamily t) else 0) := by
    ext t
    by_cases ht : t % 2 = 1
    · have ht_pos : 0 < t := by omega
      let g0 : ℕ → ℕ := fun e => 2 ^ e * t
      have hg0_inj : Function.Injective g0 := by
        intro e₁ e₂ heq
        have hv1 := padicValNat_two_pow_mul_of_odd ht e₁
        have hv2 := padicValNat_two_pow_mul_of_odd ht e₂
        dsimp only [g0] at heq
        rw [← hv1, ← hv2, heq]
      by_cases hP : P t
      · rw [if_pos ht, if_pos ⟨ht, hP⟩]
        unfold middleMass
        rw [mass_eq_tsum_of_injective hg0_inj (fun u hu => by
          obtain ⟨⟨_, rfl⟩, _⟩ := hu
          exact ⟨padicValNat 2 u, two_pow_padicValNat_mul_oddPart u⟩)]
        congr 1; ext e
        have hmemS : 2 ^ e * t ∈ S :=
          ⟨by positivity, by rw [oddPart_two_pow_mul_of_odd ht e]; exact hP⟩
        have hmemD : 2 ^ e * t ∈ dyadicFamily t := two_pow_mul_mem_dyadicFamily ht e
        by_cases hm2 : (2 ^ e * t) % 3 = 2
        · have hmS : g0 e ∈ middleSub S := ⟨hmemS, hm2⟩
          have hmD : g0 e ∈ middleSub (dyadicFamily t) := ⟨hmemD, hm2⟩
          rw [indW_of_mem hmS, indW_of_mem hmD]
        · rw [indW_of_not_mem (fun h => hm2 h.2), indW_of_not_mem (fun h => hm2 h.2)]
      · rw [if_pos ht, if_neg (by tauto)]
        convert tsum_zero with e
        refine indW_of_not_mem fun hm => hP ?_
        have ho := hm.1.2
        rw [oddPart_two_pow_mul_of_odd ht e] at ho
        exact ho
    · simp [ht]
  have h3 := tsum_oddPart_decomp
    (indW_nonneg (otherSub S)) (indW_zero (otherSub S)) (summable_indW (otherSub S))
  have h3_term :
      (fun t : ℕ => if t % 2 = 1 then ∑' e : ℕ, indW (otherSub S) (2 ^ e * t) else 0) =
        (fun t : ℕ => if t % 2 = 1 ∧ P t then otherMass (dyadicFamily t) else 0) := by
    ext t
    by_cases ht : t % 2 = 1
    · have ht_pos : 0 < t := by omega
      let g0 : ℕ → ℕ := fun e => 2 ^ e * t
      have hg0_inj : Function.Injective g0 := by
        intro e₁ e₂ heq
        have hv1 := padicValNat_two_pow_mul_of_odd ht e₁
        have hv2 := padicValNat_two_pow_mul_of_odd ht e₂
        dsimp only [g0] at heq
        rw [← hv1, ← hv2, heq]
      by_cases hP : P t
      · rw [if_pos ht, if_pos ⟨ht, hP⟩]
        unfold otherMass
        rw [mass_eq_tsum_of_injective hg0_inj (fun u hu => by
          obtain ⟨⟨_, rfl⟩, _⟩ := hu
          exact ⟨padicValNat 2 u, two_pow_padicValNat_mul_oddPart u⟩)]
        congr 1; ext e
        have hmemS : 2 ^ e * t ∈ S :=
          ⟨by positivity, by rw [oddPart_two_pow_mul_of_odd ht e]; exact hP⟩
        have hmemD : 2 ^ e * t ∈ dyadicFamily t := two_pow_mul_mem_dyadicFamily ht e
        by_cases hm2 : (2 ^ e * t) % 3 ≠ 2
        · have hmS : g0 e ∈ otherSub S := ⟨hmemS, hm2⟩
          have hmD : g0 e ∈ otherSub (dyadicFamily t) := ⟨hmemD, hm2⟩
          rw [indW_of_mem hmS, indW_of_mem hmD]
        · rw [indW_of_not_mem (fun h => hm2 h.2), indW_of_not_mem (fun h => hm2 h.2)]
      · rw [if_pos ht, if_neg (by tauto)]
        convert tsum_zero with e
        refine indW_of_not_mem fun hm => hP ?_
        have ho := hm.1.2
        rw [oddPart_two_pow_mul_of_odd ht e] at ho
        exact ho
    · simp [ht]
  rw [h1_term] at h1
  rw [h2_term] at h2
  rw [h3_term] at h3
  exact ⟨h1.1, h1.2, h2.2, h3.2⟩

/-! ### 1.3 Revised Parameters, Ordered Observation Schedules, Policies, and `orderedScore` -/

/-- Revised test parameter `a₁ = 0.005` (`W1705` §2 line 55). -/
noncomputable def a₁_param : ℝ := 5 / 1000

/-- Revised test parameter `a₂ = 0.31` (`W1705` §2 line 55). -/
noncomputable def a₂_param : ℝ := 31 / 100

/-- Combined parameter `a = a₁ + a₂ = 0.315` (`W1705` §4 line 105). -/
noncomputable def a_param : ℝ := a₁_param + a₂_param

/-- Displaced-pressure weight `g = 0.08` (`W1705` §2 line 55). -/
noncomputable def g_param : ℝ := 8 / 100

/-- Passing-fraction threshold `η = 0.005` (`W1705` §2 line 55). -/
noncomputable def η_param : ℝ := 5 / 1000

/-- An ordered observation schedule of horizon `N` (`W1705` §2 Eq. (20)):
`0 = j_0 ≤ j_1 ≤ ... ≤ j_N = N` with `i ≤ j_i` for `0 ≤ i ≤ N`. -/
structure OrderedSchedule (N : ℕ) where
  j : ℕ → ℕ
  j_zero : j 0 = 0
  j_end : j N = N
  mono : ∀ {a b : ℕ}, a ≤ b → b ≤ N → j a ≤ j b
  ge_self : ∀ i ≤ N, i ≤ j i

lemma OrderedSchedule.le_horizon {N : ℕ} (sched : OrderedSchedule N) {i : ℕ} (hi : i ≤ N) :
    sched.j i ≤ N := by
  calc
    sched.j i ≤ sched.j N := sched.mono hi le_rfl
    _ = N := sched.j_end

/-- Diagonal observation schedule `j_i = i` (`0 ≤ i ≤ N`). -/
def diagSchedule (N : ℕ) : OrderedSchedule N where
  j := fun i => min i N
  j_zero := by simp
  j_end := by simp
  mono := fun hab hb => by omega
  ge_self := fun i hi => by omega

/-- All-at-endpoint observation schedule `j_0 = 0`, `j_i = N` for `1 ≤ i ≤ N`
(`W1705` §1 line 11 & §3 line 86). -/
def endpointSchedule (N : ℕ) : OrderedSchedule N where
  j := fun i => if i = 0 then 0 else N
  j_zero := rfl
  j_end := by cases N <;> simp
  mono := by
    intro a b hab hb
    split_ifs <;> omega
  ge_self := by
    intro i hi
    split_ifs <;> omega

/-- A valid displaced-match budget policy `p_u(d, l) ≥ 0` supported on `0 ≤ d ≤ 300` with total
at most `1` for each nonmiddle `u` (`W1705` §2 line 25). -/
structure Policy where
  p : ℕ → ℕ → ℤ → ℝ
  nonneg : ∀ u d l, 0 ≤ p u d l
  zero_gt_300 : ∀ u d l, 300 < d → p u d l = 0
  summable_l : ∀ u d, Summable (fun l : ℤ => p u d l)
  sum_le_one : ∀ u : ℕ, 0 < u → u % 3 ≠ 2 →
    (∑ d ∈ Finset.Icc 0 300, ∑' l : ℤ, p u d l) ≤ 1

/-- Canonical zero-budget policy `p_u(d, l) = 0`. -/
noncomputable def zeroPolicy : Policy where
  p := fun _ _ _ => 0
  nonneg := fun _ _ _ => le_rfl
  zero_gt_300 := fun _ _ _ _ => rfl
  summable_l := fun _ _ => summable_zero
  sum_le_one := fun _ _ _ => by simp

/-- Starts observed at position `i` (`W1705` §2 line 23):
`U_i = {u ≥ 1 : S^{j_i - i}(o(u)) = r_{j_i}}` where `r_s = S^s(m)`. -/
def obsStarts {N : ℕ} (m : ℕ) (sched : OrderedSchedule N) (i : ℕ) : Set ℕ :=
  {u : ℕ | 0 < u ∧ syracuse^[sched.j i - i] (oddPart u) = syracuse^[sched.j i] m}

/-- Exact comparison group `G = {u > 0 : T₁^[n] u = z ∧ oddCount u n = k}` (`W1705` §2 Eq. (29)). -/
def exactGroup (z k n : ℕ) : Set ℕ :=
  {u : ℕ | 0 < u ∧ T₁^[n] u = z ∧ oddCount u n = k}

/-- Common Syracuse comparison group `A = {u > 0 : S^k(o(u)) = S^k(o(v))}` (`W1705` §2 Eq. (30)). -/
def commonGroup (v k : ℕ) : Set ℕ :=
  {u : ℕ | 0 < u ∧ syracuse^[k] (oddPart u) = syracuse^[k] (oddPart v)}

/-- Displaced-match indicator `n + l ≥ 0, T₁^[n + l] u = z, K_{n + l}(u) = k - d`
(`W1705` §2 Eq. (32)). -/
def displacedMatch (u d n z k : ℕ) (l : ℤ) : Prop :=
  ∃ m : ℕ, (n : ℤ) + l = (m : ℤ) ∧ T₁^[m] u = z ∧ (oddCount u m : ℤ) = (k : ℤ) - (d : ℤ)

/-- Displaced rival pressure `R` at `(n, z, k)` under policy `pol` (`W1705` §2 Eq. (31–32)). -/
noncomputable def displacedPressure (pol : Policy) (n z k : ℕ) : ℝ :=
  ∑' u : ℕ,
    if 0 < u ∧ u % 3 ≠ 2 then
      wRev u * ∑ d ∈ Finset.Icc 0 300,
        ∑' l : ℤ, if displacedMatch u d n z k l then pol.p u d l else 0
    else 0

lemma displacedPressure_nonneg (pol : Policy) (n z k : ℕ) :
    0 ≤ displacedPressure pol n z k := by
  unfold displacedPressure
  refine tsum_nonneg ?_
  intro u
  split_ifs
  · refine mul_nonneg (wRev_nonneg u) (Finset.sum_nonneg fun d _ => tsum_nonneg fun l => ?_)
    split_ifs <;> [exact pol.nonneg u d l; exact le_rfl]
  · exact le_rfl

lemma summable_displaced_inner (pol : Policy) (u d n z k : ℕ) :
    Summable (fun l : ℤ => if displacedMatch u d n z k l then pol.p u d l else 0) :=
  Summable.of_nonneg_of_le
    (fun l => by split_ifs <;> [exact pol.nonneg u d l; exact le_rfl])
    (fun l => by split_ifs <;> [exact le_rfl; exact pol.nonneg u d l])
    (pol.summable_l u d)

/-- Any set `S : Set ℕ` containing every nonmiddle `u` that ever has a displaced match to
`(n, z, k)` bounds `displacedPressure pol n z k ≤ otherMass S ≤ mass S`. -/
lemma displacedPressure_le_otherMass_of_cover (pol : Policy) (n z k : ℕ) (S : Set ℕ)
    (hcov : ∀ u d l, 0 < u → u % 3 ≠ 2 → d ∈ Finset.Icc 0 300 →
      displacedMatch u d n z k l → u ∈ S) :
    displacedPressure pol n z k ≤ otherMass S := by
  unfold displacedPressure otherMass mass
  refine Summable.tsum_le_tsum ?_
    (Summable.of_nonneg_of_le
      (fun u => by
        split_ifs
        · exact mul_nonneg (wRev_nonneg u) (Finset.sum_nonneg fun d _ =>
            tsum_nonneg fun l => by split_ifs <;> [exact pol.nonneg u d l; exact le_rfl])
        · exact le_rfl)
      (fun u => by
        split_ifs with hu
        · calc
            wRev u * ∑ d ∈ Finset.Icc 0 300,
                ∑' l : ℤ, (if displacedMatch u d n z k l then pol.p u d l else 0)
                ≤ wRev u * ∑ d ∈ Finset.Icc 0 300, ∑' l : ℤ, pol.p u d l := by
                  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ => ?_) (wRev_nonneg u)
                  exact Summable.tsum_le_tsum
                    (fun l => by split_ifs <;> [exact le_rfl; exact pol.nonneg u d l])
                    (summable_displaced_inner pol u d n z k) (pol.summable_l u d)
            _ ≤ wRev u * 1 :=
                  mul_le_mul_of_nonneg_left (pol.sum_le_one u hu.1 hu.2) (wRev_nonneg u)
            _ = wRev u := mul_one _
        · exact wRev_nonneg u)
      summable_wRev)
    (summable_indW (otherSub S))
  intro u
  by_cases hu : 0 < u ∧ u % 3 ≠ 2
  · rw [if_pos hu]
    by_cases huS : u ∈ S
    · have hu_oth : u ∈ otherSub S := ⟨huS, hu.2⟩
      rw [indW_of_mem hu_oth]
      calc
        wRev u * ∑ d ∈ Finset.Icc 0 300,
            ∑' l : ℤ, (if displacedMatch u d n z k l then pol.p u d l else 0)
            ≤ wRev u * ∑ d ∈ Finset.Icc 0 300, ∑' l : ℤ, pol.p u d l := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ => ?_) (wRev_nonneg u)
              exact Summable.tsum_le_tsum
                (fun l => by split_ifs <;> [exact le_rfl; exact pol.nonneg u d l])
                (summable_displaced_inner pol u d n z k) (pol.summable_l u d)
        _ ≤ wRev u * 1 := mul_le_mul_of_nonneg_left (pol.sum_le_one u hu.1 hu.2) (wRev_nonneg u)
        _ = wRev u := mul_one _
    · rw [indW_of_not_mem (fun h => huS h.1)]
      have hzero : ∑ d ∈ Finset.Icc 0 300,
          ∑' l : ℤ, (if displacedMatch u d n z k l then pol.p u d l else 0) = 0 := by
        refine Finset.sum_eq_zero fun d hd => ?_
        convert tsum_zero with l
        by_cases hm : displacedMatch u d n z k l
        · exact False.elim (huS (hcov u d l hu.1 hu.2 hd hm))
        · simp [hm]
      rw [hzero, mul_zero]
  · rw [if_neg hu]
    exact indW_nonneg _ u

/-- A proposed middle `v` passes at position `i` (`W1705` §2 Eq. (39)) if `v ∈ U_i`, `v ≡ 2 (mod 3)`,
and at every age `0 ≤ n ≤ arrivalAge v (j_i - i)` both comparison tests hold strictly. -/
def MiddlePasses {N : ℕ} (pol : Policy) (m : ℕ) (sched : OrderedSchedule N) (i v : ℕ) : Prop :=
  v ∈ obsStarts m sched i ∧
  v % 3 = 2 ∧
  ∀ n ≤ arrivalAge v (sched.j i - i),
    let z := T₁^[n] v
    let k := oddCount v n
    a₁_param * otherMass (exactGroup z k n) + g_param * displacedPressure pol n z k <
      middleMass (exactGroup z k n) ∧
    a₂_param * otherMass (commonGroup v k) < middleMass (commonGroup v k)

/-- Position `i` passes (`W1705` §2 line 42) if its passing middles exceed `η W_i` in weight. -/
def PositionPasses {N : ℕ} (pol : Policy) (m : ℕ) (sched : OrderedSchedule N) (i : ℕ) : Prop :=
  η_param * mass (obsStarts m sched i) <
    middleMass {v : ℕ | MiddlePasses pol m sched i v}

/-- The ordered score (`W1705` §2 line 42) counts passing positions `i ∈ {1, ..., N}`. -/
noncomputable def orderedScore {N : ℕ} (pol : Policy) (m : ℕ) (sched : OrderedSchedule N) : ℕ :=
  ((Finset.Icc 1 N).filter (PositionPasses pol m sched)).card

/-! ## Section 2 (§3): Short-Observation Characterizations, `C_1` Bound & Terminal-`1` Zero Score -/

/-- **Exact Diagonal Observation Rule (`j_i = i`, `W1705` §3 line 64)**: when `sched.j i = i`,
position `i` passes if and only if `syracuse^[i] m % 3 = 2`, independently of `pol`! -/
theorem positionPasses_at_diag_iff {N : ℕ} (pol : Policy) {m : ℕ} (hm : m % 2 = 1)
    (sched : OrderedSchedule N) {i : ℕ} (hji : sched.j i = i) :
    PositionPasses pol m sched i ↔ syracuse^[i] m % 3 = 2 := by
  let r := syracuse^[i] m
  have hr_odd : r % 2 = 1 := iterate_syracuse_mod_two hm i
  have hr_pos : 0 < r := iterate_syracuse_pos hm i
  have hU_eq : obsStarts m sched i = dyadicFamily r := by
    ext u
    simp [obsStarts, dyadicFamily, hji, r]
  have hfam := dyadicFamily_masses hr_odd
  constructor
  · intro hpass
    by_contra hnot2
    -- Every middle `v ∈ U_i` fails the `A`-test at age `n = 0` (`commonGroup v 0 = dyadicFamily r`)
    have hempty : {v : ℕ | MiddlePasses pol m sched i v} = ∅ := by
      ext v
      simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
      intro hmp
      obtain ⟨hvU, _, hall⟩ := hmp
      rw [hU_eq] at hvU
      have h0 := (hall 0 (Nat.zero_le _)).2
      have hodd0 : oddCount v 0 = 0 := by simp [oddCount]
      have hA_eq : commonGroup v 0 = dyadicFamily r := by
        ext u
        simp [commonGroup, dyadicFamily, hvU.2]
      rw [hodd0, hA_eq] at h0
      have hwr := wRev_pos hr_pos
      unfold a₂_param at h0
      have hmod3 : r % 3 = 1 ∨ r % 3 = 0 := by omega
      rcases hmod3 with h1 | h0_mod
      · obtain ⟨hM, hD⟩ := hfam.2.2.1 h1
        rw [hM, hD] at h0
        nlinarith
      · obtain ⟨hM, hD⟩ := hfam.2.2.2 h0_mod
        rw [hM, hD] at h0
        nlinarith
    unfold PositionPasses at hpass
    rw [hempty, middleMass_empty] at hpass
    have hnn : 0 ≤ η_param * mass (obsStarts m sched i) :=
      mul_nonneg (by unfold η_param; norm_num) (mass_nonneg _)
    linarith
  · intro hr2
    -- Witness `v = r` (`arrivalAge r 0 = 0`) passes at `n = 0` and supplies `3/4` of `W_i`
    have hr_in_U : r ∈ obsStarts m sched i := by
      rw [hU_eq]
      exact ⟨hr_pos, oddPart_of_odd hr_odd⟩
    have harr0 : arrivalAge r (sched.j i - i) = 0 := by
      rw [hji, Nat.sub_self, arrivalAge_zero, padicValNat_of_odd hr_odd]
    have hr_mp : MiddlePasses pol m sched i r := by
      refine ⟨hr_in_U, hr2, ?_⟩
      intro n hn
      rw [harr0] at hn
      have hn0 : n = 0 := by omega
      subst hn0
      have hodd0 : oddCount r 0 = 0 := by simp [oddCount]
      have hG_eq : exactGroup r 0 0 = ({r} : Set ℕ) := by
        ext u
        simp only [exactGroup, Function.iterate_zero_apply, oddCount, Finset.range_zero,
          Finset.sum_empty, and_true, Set.mem_ofPred, Set.mem_singleton_iff]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hr_pos, h⟩⟩
      have hD_G : otherMass ({r} : Set ℕ) = 0 := otherMass_singleton_of_mod_eq_two hr2
      have hM_G : middleMass ({r} : Set ℕ) = wRev r := middleMass_singleton hr2
      have hR_le : displacedPressure pol 0 r 0 ≤ (4 / 3 : ℝ) * wRev r := by
        calc
          displacedPressure pol 0 r 0
              ≤ otherMass (dyadicFamily r) := by
                refine displacedPressure_le_otherMass_of_cover pol 0 r 0 (dyadicFamily r) ?_
                intro u d l hu_pos _ _ hdm
                rcases hdm with ⟨m_age, _, hsite, hcnt_z⟩
                have hd0 : d = 0 := by omega
                have hcnt0 : oddCount u m_age = 0 := by omega
                have hiff := (unique_arrival_age_iff hu_pos hr_odd 0 m_age).mp ⟨hsite, hcnt0⟩
                exact ⟨hu_pos, by simpa using hiff.1⟩
          _ ≤ mass (dyadicFamily r) := by
                have := mass_eq_middleMass_add_otherMass (dyadicFamily r)
                have := middleMass_nonneg (dyadicFamily r)
                linarith
          _ = (4 / 3 : ℝ) * wRev r := hfam.1
      have hA_eq : commonGroup r 0 = dyadicFamily r := by
        ext u
        simp [commonGroup, dyadicFamily, oddPart_of_odd hr_odd]
      obtain ⟨hM_A, hD_A⟩ := hfam.2.1 hr2
      have hwr := wRev_pos hr_pos
      refine ⟨?_, ?_⟩
      · simp only [Function.iterate_zero_apply, hodd0, hG_eq, hD_G, hM_G]
        unfold a₁_param g_param
        linarith
      · simp only [hodd0, hA_eq, hM_A, hD_A]
        unfold a₂_param
        nlinarith
    unfold PositionPasses
    have hM_ge : wRev r ≤ middleMass {v : ℕ | MiddlePasses pol m sched i v} :=
      le_middleMass_of_mem hr_mp hr2
    rw [hU_eq, hfam.1]
    have hwr := wRev_pos hr_pos
    unfold η_param
    linarith

/-- Exponent offset `b ∈ {1, 2}` for the odd Syracuse predecessors of `y` (`3 ∤ y`, `y` odd):
`b = 1` when `y % 3 = 2`, `b = 2` when `y % 3 = 1` (`W1705` §3 line 72). -/
def oneStepBaseExp (y : ℕ) : ℕ := if y % 3 = 2 then 1 else 2

/-- `s`-th odd Syracuse predecessor `t_s = (2^{b + 2s} y - 1) / 3` of an odd `y` (`3 ∤ y`)
(`W1705` §3 Eq. (69)). -/
def oneStepPred (y s : ℕ) : ℕ :=
  (2 ^ (oneStepBaseExp y + 2 * s) * y - 1) / 3

/-- Complete algebraic characterization of the odd Syracuse predecessors `syracuse t = y` for odd
`y` not divisible by `3` (`W1705` §3 lines 66–75 & `one_step()` lines 277–287). -/
theorem oneStepPred_characterization {y : ℕ} (hy_odd : y % 2 = 1) (hy3 : y % 3 ≠ 0) :
    ((oneStepPred y 0 % 3 = 2) ↔ (y % 9 = 4 ∨ y % 9 = 8)) ∧
    (∀ s : ℕ,
      oneStepPred y s % 2 = 1 ∧
      syracuse (oneStepPred y s) = y ∧
      stepVal (oneStepPred y s) = oneStepBaseExp y + 2 * s ∧
      oneStepPred y (s + 1) = 4 * oneStepPred y s + 1 ∧
      oneStepPred y (s + 1) % 3 = (oneStepPred y s + 1) % 3 ∧
      4 ^ s * oneStepPred y 0 ≤ oneStepPred y s) ∧
    (∀ t : ℕ, t % 2 = 1 → (syracuse t = y ↔ ∃ s : ℕ, t = oneStepPred y s)) := by
  have hy_pos : 0 < y := by omega
  have hpow_even : ∀ s : ℕ, 2 ^ (2 * s) % 3 = 1 ∧ 2 ^ (2 * s + 1) % 3 = 2 := by
    intro s
    induction s with
    | zero => decide
    | succ s ih =>
      have h1 : 2 ^ (2 * (s + 1)) = 4 * 2 ^ (2 * s) := by
        rw [show 2 * (s + 1) = 2 * s + 2 by omega, pow_add]; ring
      have h2 : 2 ^ (2 * (s + 1) + 1) = 2 * 2 ^ (2 * (s + 1)) := by rw [pow_succ']
      omega
  have hdiv3 : ∀ s : ℕ, 3 * oneStepPred y s + 1 = 2 ^ (oneStepBaseExp y + 2 * s) * y := by
    intro s
    unfold oneStepPred oneStepBaseExp
    by_cases hy2 : y % 3 = 2
    · rw [if_pos hy2]
      have hmod : (2 ^ (1 + 2 * s) * y) % 3 = 1 := by
        have hp := (hpow_even s).2
        rw [show 1 + 2 * s = 2 * s + 1 by omega, Nat.mul_mod, hp, hy2]
      have hpos_p : 0 < 2 ^ (1 + 2 * s) * y := by positivity
      omega
    · rw [if_neg hy2]
      have hy1 : y % 3 = 1 := by omega
      have hmod : (2 ^ (2 + 2 * s) * y) % 3 = 1 := by
        have hp := (hpow_even (s + 1)).1
        rw [show 2 + 2 * s = 2 * (s + 1) by omega, Nat.mul_mod, hp, hy1]
      have hpos_p : 0 < 2 ^ (2 + 2 * s) * y := by positivity
      omega
  have hge_pow_all : ∀ k : ℕ, 4 ^ k * oneStepPred y 0 ≤ oneStepPred y k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hrec_k : oneStepPred y (k + 1) = 4 * oneStepPred y k + 1 := by
        have hk := hdiv3 k
        have hk1 := hdiv3 (k + 1)
        have hpow4 : 2 ^ (oneStepBaseExp y + 2 * (k + 1)) * y =
            4 * (2 ^ (oneStepBaseExp y + 2 * k) * y) := by
          rw [show oneStepBaseExp y + 2 * (k + 1) = (oneStepBaseExp y + 2 * k) + 2 by omega,
            pow_add]
          ring
        rw [hpow4, ← hk] at hk1
        omega
      calc
        4 ^ (k + 1) * oneStepPred y 0
            = 4 * (4 ^ k * oneStepPred y 0) := by ring
        _ ≤ 4 * oneStepPred y k := Nat.mul_le_mul_left 4 ih
        _ ≤ 4 * oneStepPred y k + 1 := Nat.le_succ _
        _ = oneStepPred y (k + 1) := hrec_k.symm
  refine ⟨?_, ?_, ?_⟩
  · -- `(t_0 % 3 = 2) ↔ (y % 9 = 4 ∨ y % 9 = 8)`
    have h0 := hdiv3 0
    unfold oneStepBaseExp at h0
    by_cases hy2 : y % 3 = 2
    · rw [if_pos hy2] at h0
      simp only [Nat.mul_zero, Nat.add_zero, pow_one] at h0
      omega
    · rw [if_neg hy2] at h0
      simp only [Nat.mul_zero, Nat.add_zero] at h0
      omega
  · intro s
    have h3s := hdiv3 s
    have h3s1 := hdiv3 (s + 1)
    have hb_ge1 : 1 ≤ oneStepBaseExp y + 2 * s := by
      unfold oneStepBaseExp; split_ifs <;> omega
    have hrhs_even : (2 ^ (oneStepBaseExp y + 2 * s) * y) % 2 = 0 := by
      have hexp : oneStepBaseExp y + 2 * s = (oneStepBaseExp y + 2 * s - 1) + 1 := by omega
      rw [hexp, pow_succ', mul_assoc]; omega
    have ht_odd : oneStepPred y s % 2 = 1 := by omega
    obtain ⟨hsyr, hval⟩ := syracuse_eq_of_three_mul_add_one hy_odd h3s
    have hrec : oneStepPred y (s + 1) = 4 * oneStepPred y s + 1 := by
      have hpow4 : 2 ^ (oneStepBaseExp y + 2 * (s + 1)) * y =
          4 * (2 ^ (oneStepBaseExp y + 2 * s) * y) := by
        rw [show oneStepBaseExp y + 2 * (s + 1) = (oneStepBaseExp y + 2 * s) + 2 by omega,
          pow_add]
        ring
      rw [hpow4, ← h3s] at h3s1
      omega
    have hmod_step : oneStepPred y (s + 1) % 3 = (oneStepPred y s + 1) % 3 := by
      rw [hrec]; omega
    exact ⟨ht_odd, hsyr, hval, hrec, hmod_step, hge_pow_all s⟩
  · intro t ht_odd
    constructor
    · intro hsyr
      have hmul := two_pow_stepVal_mul_syracuse t
      rw [hsyr] at hmul
      let q := stepVal t
      have hq_pos : 1 ≤ q := stepVal_pos_of_odd ht_odd
      have hmod1 : (2 ^ q * y) % 3 = 1 := by rw [hmul]; omega
      rcases Nat.even_or_odd' q with ⟨s, hq_ev | hq_od⟩
      · have hs1 : 1 ≤ s := by omega
        have hp := (hpow_even s).1
        have hy1 : y % 3 = 1 := by
          rw [hq_ev, Nat.mul_mod, hp, one_mul, Nat.mod_mod] at hmod1
          exact hmod1
        have hb2 : oneStepBaseExp y = 2 := by
          unfold oneStepBaseExp; rw [if_neg (by omega)]
        refine ⟨s - 1, ?_⟩
        have h3 := hdiv3 (s - 1)
        rw [hb2, show 2 + 2 * (s - 1) = q by omega, hmul] at h3
        omega
      · have hp := (hpow_even s).2
        have hy2 : y % 3 = 2 := by
          rw [hq_od, Nat.mul_mod, hp] at hmod1
          have : y % 3 < 3 := Nat.mod_lt y (by decide)
          omega
        have hb1 : oneStepBaseExp y = 1 := by
          unfold oneStepBaseExp; rw [if_pos hy2]
        refine ⟨s, ?_⟩
        have h3 := hdiv3 s
        rw [hb1, show 1 + 2 * s = q by omega, hmul] at h3
        omega
    · rintro ⟨s, rfl⟩
      exact ( syracuse_eq_of_three_mul_add_one hy_odd (hdiv3 s) ).1

/-- **Exact One-Step Lookahead Rule (`j_i = i + 1`, `W1705` §3 lines 66–83)**: when
`sched.j i = i + 1`, position `i` passes if and only if `syracuse^[i + 1] m % 9 ∈ {4, 8}`,
independently of `pol`! -/
theorem positionPasses_at_one_step_iff {N : ℕ} (pol : Policy) {m : ℕ} (hm : m % 2 = 1)
    (sched : OrderedSchedule N) {i : ℕ} (hji : sched.j i = i + 1) :
    PositionPasses pol m sched i ↔
      (syracuse^[i + 1] m % 9 = 4 ∨ syracuse^[i + 1] m % 9 = 8) := by
  let y := syracuse^[i + 1] m
  have hy_odd : y % 2 = 1 := iterate_syracuse_mod_two hm (i + 1)
  have hy3 : y % 3 ≠ 0 := iterate_syracuse_mod_three_ne_zero m (by omega : 1 ≤ i + 1)
  have hy_pos : 0 < y := by omega
  have hchar := oneStepPred_characterization hy_odd hy3
  let t0 := oneStepPred y 0
  have ht0_odd : t0 % 2 = 1 := (hchar.2.1 0).1
  have ht0_pos : 0 < t0 := by omega
  have hsub1 : sched.j i - i = 1 := by omega
  have hU_eq : obsStarts m sched i = {u : ℕ | 0 < u ∧ syracuse (oddPart u) = y} := by
    ext u
    simp [obsStarts, hji, y]
  -- Injectivity and range of `s ↦ oneStepPred y s`
  have hpred_strict : StrictMono (oneStepPred y) := by
    refine strictMono_nat_of_lt_succ fun s => ?_
    rw [(hchar.2.1 s).2.2.2.1]
    have hs_pos : 0 < oneStepPred y s := by have := (hchar.2.1 s).1; omega
    omega
  have hpred_inj : Function.Injective (oneStepPred y) := hpred_strict.injective
  have hdecomp := oddPart_set_masses (fun t => syracuse t = y)
  dsimp only at hdecomp
  rw [← hU_eq] at hdecomp
  -- Reindex `mass`, `middleMass`, and `otherMass` of `U_i` over `s : ℕ`
  have hmass_s : mass (obsStarts m sched i) =
      ∑' s : ℕ, (4 / 3 : ℝ) * wRev (oneStepPred y s) := by
    rw [hdecomp.2.1]
    refine (tsum_eq_of_injective_cover _ hpred_inj fun t hne => ?_).trans ?_
    · by_cases hm_t : t % 2 = 1 ∧ syracuse t = y
      · exact ⟨_, ((hchar.2.2 t hm_t.1).mp hm_t.2).choose_spec.symm⟩
      · rw [if_neg hm_t] at hne; exact False.elim (hne rfl)
    · congr 1; ext s
      rw [if_pos ⟨(hchar.2.1 s).1, (hchar.2.1 s).2.1⟩]
  have hmid_s : middleMass (obsStarts m sched i) =
      ∑' s : ℕ, middleMass (dyadicFamily (oneStepPred y s)) := by
    rw [hdecomp.2.2.1]
    refine (tsum_eq_of_injective_cover _ hpred_inj fun t hne => ?_).trans ?_
    · by_cases hm_t : t % 2 = 1 ∧ syracuse t = y
      · exact ⟨_, ((hchar.2.2 t hm_t.1).mp hm_t.2).choose_spec.symm⟩
      · rw [if_neg hm_t] at hne; exact False.elim (hne rfl)
    · congr 1; ext s
      rw [if_pos ⟨(hchar.2.1 s).1, (hchar.2.1 s).2.1⟩]
  have hoth_s : otherMass (obsStarts m sched i) =
      ∑' s : ℕ, otherMass (dyadicFamily (oneStepPred y s)) := by
    rw [hdecomp.2.2.2]
    refine (tsum_eq_of_injective_cover _ hpred_inj fun t hne => ?_).trans ?_
    · by_cases hm_t : t % 2 = 1 ∧ syracuse t = y
      · exact ⟨_, ((hchar.2.2 t hm_t.1).mp hm_t.2).choose_spec.symm⟩
      · rw [if_neg hm_t] at hne; exact False.elim (hne rfl)
    · congr 1; ext s
      rw [if_pos ⟨(hchar.2.1 s).1, (hchar.2.1 s).2.1⟩]
  -- Pointwise decay `wRev (oneStepPred y s) ≤ (1 / 16)^s * wRev t0`
  have hw_decay : ∀ s : ℕ, wRev (oneStepPred y s) ≤ (1 / 16 : ℝ) ^ s * wRev t0 := by
    intro s
    have hge : 4 ^ s * t0 ≤ oneStepPred y s := (hchar.2.1 s).2.2.2.2.2
    have hts_pos : 0 < oneStepPred y s := by have := (hchar.2.1 s).1; omega
    rw [wRev_of_pos hts_pos, wRev_of_pos ht0_pos]
    have h16 : (1 / 16 : ℝ) ^ s * ((t0 : ℝ) ^ 2)⁻¹ = (((4 : ℝ) ^ s * (t0 : ℝ)) ^ 2)⁻¹ := by
      rw [mul_pow, mul_inv, one_div, inv_pow, ← pow_mul, mul_comm s 2, pow_mul]
      norm_num
    rw [h16]
    refine inv_anti₀ (by positivity) ?_
    have hge_r : (4 : ℝ) ^ s * (t0 : ℝ) ≤ (oneStepPred y s : ℝ) := by exact_mod_cast hge
    nlinarith [show (0 : ℝ) < (4 : ℝ) ^ s * (t0 : ℝ) by positivity]
  have hsum_mass_s : Summable (fun s : ℕ => (4 / 3 : ℝ) * wRev (oneStepPred y s)) :=
    Summable.of_nonneg_of_le
      (fun s => mul_nonneg (by norm_num) (wRev_nonneg _))
      (fun s => mul_le_mul_of_nonneg_left (hw_decay s) (by norm_num))
      (((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right (wRev t0)).mul_left _)
  have hW_upper : mass (obsStarts m sched i) ≤ (4 / 3 : ℝ) * ((16 / 15 : ℝ) * wRev t0) := by
    rw [hmass_s]
    calc
      (∑' s : ℕ, (4 / 3 : ℝ) * wRev (oneStepPred y s))
          ≤ ∑' s : ℕ, ((4 / 3 : ℝ) * wRev t0) * (1 / 16 : ℝ) ^ s := by
            refine Summable.tsum_le_tsum (fun s => ?_) hsum_mass_s
              ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
            linarith [hw_decay s]
      _ = ((4 / 3 : ℝ) * wRev t0) * (1 - 1 / 16 : ℝ)⁻¹ :=
            by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = (4 / 3 : ℝ) * ((16 / 15 : ℝ) * wRev t0) := by ring
  -- Residue progression `oneStepPred y s % 3 = (t0 + s) % 3`
  have hmod3_s : ∀ s : ℕ, oneStepPred y s % 3 = (t0 + s) % 3 := by
    intro s
    induction s with
    | zero => simp [t0]
    | succ s ih =>
      rw [(hchar.2.1 s).2.2.2.2.1]
      omega
  rw [← hchar.1]
  constructor
  · intro hpass
    by_contra hnot2
    -- Every middle `v ∈ U_i` fails the `A`-test at its arrival age `arrivalAge v 1`,
    -- where `commonGroup v 1 = obsStarts m sched i`!
    have hfail_U : middleMass (obsStarts m sched i) ≤ a₂_param * otherMass (obsStarts m sched i) := by
      have hsum_mid : Summable (fun s : ℕ => middleMass (dyadicFamily (oneStepPred y s))) :=
        Summable.of_nonneg_of_le (fun _ => middleMass_nonneg _)
          (fun s => by
            have := mass_eq_middleMass_add_otherMass (dyadicFamily (oneStepPred y s))
            have := otherMass_nonneg (dyadicFamily (oneStepPred y s))
            have hm := (dyadicFamily_masses (hchar.2.1 s).1).1
            linarith)
          hsum_mass_s
      have hsum_oth : Summable (fun s : ℕ => otherMass (dyadicFamily (oneStepPred y s))) :=
        Summable.of_nonneg_of_le (fun _ => otherMass_nonneg _)
          (fun s => by
            have := mass_eq_middleMass_add_otherMass (dyadicFamily (oneStepPred y s))
            have := middleMass_nonneg (dyadicFamily (oneStepPred y s))
            have hm := (dyadicFamily_masses (hchar.2.1 s).1).1
            linarith)
          hsum_mass_s
      suffices hdiff :
          middleMass (obsStarts m sched i) - a₂_param * otherMass (obsStarts m sched i) ≤ 0 by
        linarith
      rw [hmid_s, hoth_s, ← tsum_mul_left, ← hsum_mid.tsum_sub (hsum_oth.mul_left a₂_param)]
      let f_diff : ℕ → ℝ := fun s =>
        middleMass (dyadicFamily (oneStepPred y s)) -
          a₂_param * otherMass (dyadicFamily (oneStepPred y s))
      have hf_sum : Summable f_diff := hsum_mid.sub (hsum_oth.mul_left a₂_param)
      rw [hf_sum.tsum_eq_zero_add]
      -- Initial `s = 0` deficit is at least `-0.06 * (16/15) * wRev t0`
      let unit0 : ℝ := (16 / 15 : ℝ) * wRev t0
      have hwr0 := wRev_pos ht0_pos
      have hunit0_pos : 0 < unit0 := by dsimp only [unit0]; positivity
      have h1m_pos : (0 : ℝ) < 1 - a₂_param / 4 := by unfold a₂_param; norm_num
      have hf0 : f_diff 0 ≤ -(6 / 100 : ℝ) * unit0 := by
        dsimp only [f_diff]
        change middleMass (dyadicFamily t0) - a₂_param * otherMass (dyadicFamily t0) ≤ _
        have hfam0 := dyadicFamily_masses ht0_odd
        unfold a₂_param
        have h01 : t0 % 3 = 1 ∨ t0 % 3 = 0 := by omega
        rcases h01 with h1 | h0_mod
        · rw [(hfam0.2.2.1 h1).1, (hfam0.2.2.1 h1).2]; dsimp only [unit0]; linarith
        · rw [(hfam0.2.2.2 h0_mod).1, (hfam0.2.2.2 h0_mod).2]; dsimp only [unit0]; linarith
      let s₀ : ℕ := if t0 % 3 = 1 then 0 else 1
      let env : ℕ → ℝ := fun k =>
        if k % 3 = s₀ then (1 - a₂_param / 4) * unit0 * (1 / 16 : ℝ) ^ (k + 1) else 0
      have henv_nn : ∀ k : ℕ, 0 ≤ env k := by
        intro k
        dsimp only [env]
        split_ifs
        · exact mul_nonneg (mul_nonneg (le_of_lt h1m_pos) (le_of_lt hunit0_pos)) (by positivity)
        · exact le_rfl
      have hf_succ_le : ∀ k : ℕ, f_diff (k + 1) ≤ env k := by
        intro k
        dsimp only [f_diff, env]
        have hfam_k := dyadicFamily_masses (hchar.2.1 (k + 1)).1
        have hms := hmod3_s (k + 1)
        by_cases hm2 : oneStepPred y (k + 1) % 3 = 2
        · have hk_mod : k % 3 = s₀ := by
            dsimp only [s₀]
            have h01 : t0 % 3 = 1 ∨ t0 % 3 = 0 := by omega
            rcases h01 with h1 | h0_mod <;> [rw [if_pos h1]; rw [if_neg (by omega)]] <;> omega
          rw [if_pos hk_mod, (hfam_k.2.1 hm2).1, (hfam_k.2.1 hm2).2]
          have hdec := hw_decay (k + 1)
          have hcoeff_pos : (0 : ℝ) < (1 - a₂_param / 4) * (16 / 15 : ℝ) :=
            mul_pos h1m_pos (by norm_num)
          dsimp only [unit0]
          nlinarith
        · have hnonpos :
              middleMass (dyadicFamily (oneStepPred y (k + 1))) -
                a₂_param * otherMass (dyadicFamily (oneStepPred y (k + 1))) ≤ 0 := by
            have hwr_nn := wRev_nonneg (oneStepPred y (k + 1))
            unfold a₂_param
            have h01 : oneStepPred y (k + 1) % 3 = 1 ∨ oneStepPred y (k + 1) % 3 = 0 := by omega
            rcases h01 with h1 | h0_mod
            · rw [(hfam_k.2.2.1 h1).1, (hfam_k.2.2.1 h1).2]; linarith
            · rw [(hfam_k.2.2.2 h0_mod).1, (hfam_k.2.2.2 h0_mod).2]; linarith
          exact le_trans hnonpos (henv_nn k)
      have henv_sum : Summable env :=
        Summable.of_nonneg_of_le henv_nn
          (fun k => by
            dsimp only [env, Function.comp_apply]
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (mul_nonneg (le_of_lt h1m_pos) (le_of_lt hunit0_pos))
                (pow_nonneg (by norm_num) _))
          (((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
            Nat.succ_injective).mul_left ((1 - a₂_param / 4) * unit0))
      have htail_le_env : (∑' k : ℕ, f_diff (k + 1)) ≤ ∑' k : ℕ, env k :=
        Summable.tsum_le_tsum hf_succ_le (hf_sum.comp_injective Nat.succ_injective) henv_sum
      -- Evaluate `∑' k, env k` along the arithmetic progression `m ↦ 3 * m + s₀`
      let g3 : ℕ → ℕ := fun m => 3 * m + s₀
      have hg3_inj : Function.Injective g3 := by
        intro m₁ m₂ heq; dsimp only [g3] at heq; omega
      have hs₀_lt : s₀ < 3 := by dsimp only [s₀]; split_ifs <;> omega
      have henv_supp : Function.support env ⊆ Set.range g3 := by
        intro k hk
        rw [Function.mem_support] at hk
        by_cases hmod : k % 3 = s₀
        · exact ⟨k / 3, by dsimp only [g3]; omega⟩
        · dsimp only [env] at hk; rw [if_neg hmod] at hk; exact False.elim (hk rfl)
      have henv_eval :
          (∑' k : ℕ, env k) =
            ((1 - a₂_param / 4) * unit0 * (1 / 16 : ℝ) ^ (s₀ + 1)) *
              (1 - 1 / 4096 : ℝ)⁻¹ := by
        rw [← hg3_inj.tsum_eq henv_supp]
        have hterm :
            (fun m : ℕ => env (g3 m)) =
              fun m : ℕ =>
                ((1 - a₂_param / 4) * unit0 * (1 / 16 : ℝ) ^ (s₀ + 1)) *
                  (1 / 4096 : ℝ) ^ m := by
          ext m
          dsimp only [env, g3]
          have hmod : (3 * m + s₀) % 3 = s₀ := by omega
          rw [if_pos hmod, show 3 * m + s₀ + 1 = (s₀ + 1) + 3 * m by omega, pow_add, pow_mul]
          norm_num
          ring
        rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      have hs₀_pow : (1 / 16 : ℝ) ^ (s₀ + 1) ≤ 1 / 16 := by
        dsimp only [s₀]
        split_ifs <;> norm_num
      have henv_lt : (∑' k : ℕ, env k) < (6 / 100 : ℝ) * unit0 := by
        rw [henv_eval]
        unfold a₂_param
        have hbase :
            ((1 - (31 / 100 : ℝ) / 4) * unit0 * (1 / 16 : ℝ) ^ (s₀ + 1)) *
                (1 - 1 / 4096 : ℝ)⁻¹ ≤
              ((1 - (31 / 100 : ℝ) / 4) * unit0 * (1 / 16 : ℝ)) *
                (1 - 1 / 4096 : ℝ)⁻¹ := by
          nlinarith
        nlinarith
      linarith
    -- Every middle `v ∈ U_i` reaches arrival age `arrivalAge v 1` where `commonGroup v 1 = U_i`
    have hempty : {v : ℕ | MiddlePasses pol m sched i v} = ∅ := by
      ext v
      simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
      intro hmp
      obtain ⟨hvU, _, hall⟩ := hmp
      have hv_pos : 0 < v := hvU.1
      have hsyr_v : syracuse (oddPart v) = y := by
        rw [hU_eq] at hvU; exact hvU.2
      have h_at_arr := (hall (arrivalAge v 1) (by rw [hsub1])).2
      have hcnt1 : oddCount v (arrivalAge v 1) = 1 :=
        ((iterate_T₁_arrivalAge_spec hv_pos).2 1).2.1
      have hA1 : commonGroup v 1 = obsStarts m sched i := by
        rw [hU_eq]
        ext u
        simp [commonGroup, hsyr_v]
      rw [hcnt1, hA1] at h_at_arr
      linarith
    unfold PositionPasses at hpass
    rw [hempty, middleMass_empty] at hpass
    have hnn : 0 ≤ η_param * mass (obsStarts m sched i) :=
      mul_nonneg (by unfold η_param; norm_num) (mass_nonneg _)
    linarith
  · intro ht0_2
    -- Witness `v = t0 = oneStepPred y 0` passes through `arrivalAge t0 1 = stepVal t0`
    have h0_spec := hchar.2.1 0
    have hsyr_t0 : syracuse t0 = y := h0_spec.2.1
    have hval_t0 : stepVal t0 = oneStepBaseExp y := by simpa using h0_spec.2.2.1
    have ht0_in_U : t0 ∈ obsStarts m sched i := by
      rw [hU_eq]
      exact ⟨ht0_pos, by rw [oddPart_of_odd ht0_odd]; exact hsyr_t0⟩
    have harr_t0 : arrivalAge t0 (sched.j i - i) = stepVal t0 := by
      rw [hsub1, arrivalAge_succ, arrivalAge_zero, padicValNat_of_odd ht0_odd,
        oddPart_of_odd ht0_odd, Function.iterate_zero_apply, zero_add]
    have hy_ge_t0 : (3 : ℝ) * (t0 : ℝ) ≤ 4 * (y : ℝ) := by
      have hmul := two_pow_stepVal_mul_syracuse t0
      rw [hsyr_t0, hval_t0] at hmul
      have hb_le2 : 2 ^ oneStepBaseExp y ≤ 4 := by
        unfold oneStepBaseExp; split_ifs <;> norm_num
      have hnat : 3 * t0 ≤ 4 * y := by
        have : 2 ^ oneStepBaseExp y * y ≤ 4 * y := Nat.mul_le_mul_right y hb_le2
        omega
      exact_mod_cast hnat
    -- Helper: zero odd departures in `m_age` steps means `u = 2^m_age * T₁^[m_age] u`
    have heq_pow_of_cnt0 : ∀ (m_age u : ℕ), oddCount u m_age = 0 → u = 2 ^ m_age * T₁^[m_age] u := by
      intro m_age
      induction m_age with
      | zero => intro u _; simp
      | succ ma ih =>
        intro u hcnt
        have hu_ev : u % 2 = 0 := by
          have h1 : oddCount u 1 ≤ oddCount u (ma + 1) := oddCount_mono u (by omega)
          rw [hcnt] at h1
          have : oddCount u 1 = u % 2 := by simp [oddCount]
          omega
        have hTu : u = 2 * T₁ u := by rw [T₁_even hu_ev]; omega
        have hcnt' : oddCount (T₁ u) ma = 0 := by
          have hadd := oddCount_add u 1 ma
          rw [show 1 + ma = ma + 1 by omega, hcnt, Function.iterate_one] at hadd
          have : oddCount u 1 = 0 := by simp [oddCount, hu_ev]
          omega
        have hrec := ih (T₁ u) hcnt'
        rw [Function.iterate_succ_apply, pow_succ', mul_assoc, ← hrec, ← hTu]
    -- Helper: mass of `{2^e * z | e : ℕ}` for `0 < z` is `(4 / 3) * wRev z`
    have hdyad_mult_mass : ∀ {z : ℕ}, 0 < z →
        mass {x : ℕ | ∃ e : ℕ, x = 2 ^ e * z} = (4 / 3 : ℝ) * wRev z := by
      intro z hz_pos
      let gz : ℕ → ℕ := fun e => 2 ^ e * z
      have hgz_strict : StrictMono gz := by
        refine strictMono_nat_of_lt_succ fun e => ?_
        dsimp only [gz]
        rw [pow_succ', mul_assoc]
        have : 0 < 2 ^ e * z := by positivity
        omega
      rw [mass_eq_tsum_of_injective hgz_strict.injective (fun u hu => by
        rcases hu with ⟨e, rfl⟩; exact ⟨e, rfl⟩)]
      have hterm :
          (fun e : ℕ => indW {x : ℕ | ∃ e' : ℕ, x = 2 ^ e' * z} (gz e)) =
            fun e : ℕ => wRev z * (1 / 4 : ℝ) ^ e := by
        ext e
        have hmem : gz e ∈ {x : ℕ | ∃ e' : ℕ, x = 2 ^ e' * z} := ⟨e, rfl⟩
        rw [indW_of_mem hmem, wRev_two_pow_mul hz_pos e, mul_comm]
      rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    have hfam0 := dyadicFamily_masses ht0_odd
    have hwr0_pos := wRev_pos ht0_pos
    have ht0_mp : MiddlePasses pol m sched i t0 := by
      refine ⟨ht0_in_U, ht0_2, ?_⟩
      intro n hn
      rw [harr_t0] at hn
      cases n with
      | zero =>
        have hodd0 : oddCount t0 0 = 0 := by simp [oddCount]
        have hG_eq : exactGroup t0 0 0 = ({t0} : Set ℕ) := by
          ext u
          simp only [exactGroup, Function.iterate_zero_apply, oddCount, Finset.range_zero,
            Finset.sum_empty, and_true, Set.mem_ofPred, Set.mem_singleton_iff]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ ht0_pos, h⟩⟩
        have hD_G : otherMass ({t0} : Set ℕ) = 0 := otherMass_singleton_of_mod_eq_two ht0_2
        have hM_G : middleMass ({t0} : Set ℕ) = wRev t0 := middleMass_singleton ht0_2
        have hR_le : displacedPressure pol 0 t0 0 ≤ (4 / 3 : ℝ) * wRev t0 := by
          calc
            displacedPressure pol 0 t0 0
                ≤ otherMass (dyadicFamily t0) := by
                  refine displacedPressure_le_otherMass_of_cover pol 0 t0 0 (dyadicFamily t0) ?_
                  intro u d l hu_pos _ _ hdm
                  rcases hdm with ⟨m_age, _, hsite, hcnt_z⟩
                  have hcnt0 : oddCount u m_age = 0 := by omega
                  have hiff := (unique_arrival_age_iff hu_pos ht0_odd 0 m_age).mp ⟨hsite, hcnt0⟩
                  exact ⟨hu_pos, by simpa using hiff.1⟩
            _ ≤ mass (dyadicFamily t0) := by
                  have := mass_eq_middleMass_add_otherMass (dyadicFamily t0)
                  have := middleMass_nonneg (dyadicFamily t0)
                  linarith
            _ = (4 / 3 : ℝ) * wRev t0 := hfam0.1
        have hA_eq : commonGroup t0 0 = dyadicFamily t0 := by
          ext u; simp [commonGroup, dyadicFamily, oddPart_of_odd ht0_odd]
        obtain ⟨hM_A, hD_A⟩ := hfam0.2.1 ht0_2
        refine ⟨?_, ?_⟩
        · simp only [Function.iterate_zero_apply, hodd0, hG_eq, hD_G, hM_G]
          unfold a₁_param g_param
          linarith
        · simp only [hodd0, hA_eq, hM_A, hD_A]
          unfold a₂_param
          nlinarith
      | succ n' =>
        let n1 := n' + 1
        have hn1_pos : 1 ≤ n1 := by omega
        have hn1_le : n1 ≤ stepVal t0 := hn
        let z := T₁^[n1] t0
        have hz_spec : z = 2 ^ (stepVal t0 - n1) * y ∧ oddCount t0 n1 = 1 := by
          have hw := iterate_T₁_within_stepVal_of_odd ht0_odd
          by_cases hlt : n1 < stepVal t0
          · obtain ⟨hz1, _, hc1⟩ := hw.1 n1 hn1_pos hlt
            rw [hsyr_t0] at hz1
            exact ⟨hz1, hc1⟩
          · have heq_n : n1 = stepVal t0 := by omega
            dsimp only [z]
            rw [heq_n, hw.2.1, hw.2.2, hsyr_t0, Nat.sub_self, pow_zero, one_mul]
            exact ⟨rfl, rfl⟩
        have hz_ge_y : y ≤ z := by
          rw [hz_spec.1]
          have : 1 ≤ 2 ^ (stepVal t0 - n1) := Nat.one_le_pow _ _ (by decide)
          exact le_mul_of_one_le_left (Nat.zero_le y) this
        have hz_pos : 0 < z := by omega
        have hwz_le : wRev z ≤ (16 / 9 : ℝ) * wRev t0 := by
          rw [wRev_of_pos hz_pos, wRev_of_pos ht0_pos]
          have hz_ge_t0 : (3 : ℝ) * (t0 : ℝ) ≤ 4 * (z : ℝ) := by
            have hyz : (y : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_ge_y
            linarith
          have h169 : (16 / 9 : ℝ) * ((t0 : ℝ) ^ 2)⁻¹ = (((3 / 4 : ℝ) * (t0 : ℝ)) ^ 2)⁻¹ := by
            field_simp; ring
          rw [h169]
          refine inv_anti₀ (by positivity) ?_
          nlinarith [show (0 : ℝ) < (t0 : ℝ) by positivity]
        -- Continuing `stepVal t0 - n1` steps from `z` reaches `y` with `0` odd steps
        have hz_to_y :
            T₁^[stepVal t0 - n1] z = y ∧ oddCount z (stepVal t0 - n1) = 0 := by
          rw [hz_spec.1]
          obtain ⟨hit, hcnt⟩ := iterate_T₁_two_pow_mul y (le_rfl : stepVal t0 - n1 ≤ _)
          rw [Nat.sub_self, pow_zero, one_mul] at hit
          exact ⟨hit, hcnt⟩
        -- Any `(u, m_age)` reaching `z` with `1` odd departure belongs to `U_i`
        have hreach1_mem_U :
            ∀ {u m_age : ℕ}, 0 < u → T₁^[m_age] u = z → oddCount u m_age = 1 →
              u ∈ obsStarts m sched i := by
          intro u m_age hu_pos hsite hcnt
          have hit_y : T₁^[m_age + (stepVal t0 - n1)] u = y := by
            rw [add_comm m_age, Function.iterate_add_apply, hsite, hz_to_y.1]
          have hcnt_y : oddCount u (m_age + (stepVal t0 - n1)) = 1 := by
            rw [oddCount_add, hcnt, hsite, hz_to_y.2]
          have hiff := (unique_arrival_age_iff hu_pos hy_odd 1 _).mp ⟨hit_y, hcnt_y⟩
          rw [hU_eq]
          exact ⟨hu_pos, by simpa using hiff.1⟩
        have hG_sub_U : exactGroup z 1 n1 ⊆ obsStarts m sched i := by
          intro u hu
          exact hreach1_mem_U hu.1 hu.2.1 hu.2.2
        have ht0_in_G : t0 ∈ exactGroup z 1 n1 := ⟨ht0_pos, rfl, hz_spec.2⟩
        have hM_G_ge : wRev t0 ≤ middleMass (exactGroup z 1 n1) :=
          le_middleMass_of_mem ht0_in_G ht0_2
        have hD_G_le : otherMass (exactGroup z 1 n1) ≤ (4 / 3 : ℝ) * ((16 / 15 : ℝ) * wRev t0) := by
          calc
            otherMass (exactGroup z 1 n1)
                ≤ otherMass (obsStarts m sched i) := otherMass_mono hG_sub_U
            _ ≤ mass (obsStarts m sched i) := by
                  have := mass_eq_middleMass_add_otherMass (obsStarts m sched i)
                  have := middleMass_nonneg (obsStarts m sched i)
                  linarith
            _ ≤ (4 / 3 : ℝ) * ((16 / 15 : ℝ) * wRev t0) := hW_upper
        have hR_le :
            displacedPressure pol n1 z 1 ≤
              (4 / 3 : ℝ) * ((16 / 15 : ℝ) * wRev t0) +
                (4 / 3 : ℝ) * ((16 / 9 : ℝ) * wRev t0) := by
          let S_mult : Set ℕ := {x : ℕ | ∃ e : ℕ, x = 2 ^ e * z}
          calc
            displacedPressure pol n1 z 1
                ≤ otherMass (obsStarts m sched i ∪ S_mult) := by
                  refine displacedPressure_le_otherMass_of_cover pol n1 z 1 _ ?_
                  intro u d l hu_pos _ _ hdm
                  rcases hdm with ⟨m_age, _, hsite, hcnt_z⟩
                  have hd_cases : d = 0 ∨ d = 1 := by omega
                  rcases hd_cases with rfl | rfl
                  · left
                    exact hreach1_mem_U hu_pos hsite (by omega)
                  · right
                    have hc0 : oddCount u m_age = 0 := by omega
                    exact ⟨m_age, by rw [← hsite]; exact heq_pow_of_cnt0 m_age u hc0⟩
            _ ≤ mass (obsStarts m sched i ∪ S_mult) := by
                  have := mass_eq_middleMass_add_otherMass (obsStarts m sched i ∪ S_mult)
                  have := middleMass_nonneg (obsStarts m sched i ∪ S_mult)
                  linarith
            _ ≤ mass (obsStarts m sched i) + mass S_mult := mass_union_le _ _
            _ = mass (obsStarts m sched i) + (4 / 3 : ℝ) * wRev z := by
                  rw [hdyad_mult_mass hz_pos]
            _ ≤ (4 / 3 : ℝ) * ((16 / 15 : ℝ) * wRev t0) +
                  (4 / 3 : ℝ) * ((16 / 9 : ℝ) * wRev t0) := by
                  linarith
        have hA1_eq : commonGroup t0 1 = obsStarts m sched i := by
          rw [hU_eq]
          ext u
          simp [commonGroup, oddPart_of_odd ht0_odd, hsyr_t0]
        have hM_A1_ge : wRev t0 ≤ middleMass (obsStarts m sched i) :=
          le_middleMass_of_mem ht0_in_U ht0_2
        have hD_A1_le :
            otherMass (obsStarts m sched i) ≤ (4 / 3 : ℝ) * ((16 / 15 : ℝ) * wRev t0) := by
          have := mass_eq_middleMass_add_otherMass (obsStarts m sched i)
          have := middleMass_nonneg (obsStarts m sched i)
          linarith
        change
          a₁_param * otherMass (exactGroup z (oddCount t0 n1) n1) +
              g_param * displacedPressure pol n1 z (oddCount t0 n1) <
            middleMass (exactGroup z (oddCount t0 n1) n1) ∧
          a₂_param * otherMass (commonGroup t0 (oddCount t0 n1)) <
            middleMass (commonGroup t0 (oddCount t0 n1))
        rw [hz_spec.2, hA1_eq]
        unfold a₁_param g_param a₂_param
        exact ⟨by linarith, by linarith⟩
    unfold PositionPasses
    have hM_pass_ge : wRev t0 ≤ middleMass {v : ℕ | MiddlePasses pol m sched i v} :=
      le_middleMass_of_mem ht0_mp ht0_2
    unfold η_param
    linarith

/-! ### 2.2 Optimal One-Step Lookahead Schedule (`C_1`), Valuation Bound, & Terminal-`1` Zero Score -/

/-- Exact modulo-3 and modulo-9 valuation laws along an odd Syracuse trajectory (`W1705` §3 line 84):
`r_i % 3 = 2 ↔ q_i % 2 = 1`, and when `r_i % 3 = 2`,
`(r_{i+1} % 9 = 4 ∨ r_{i+1} % 9 = 8) ↔ (q_{i+1} % 6 = 1 ∨ q_{i+1} % 6 = 2)`. -/
theorem stepVal_parity_and_mod_six_iff {t : ℕ} (ht : t % 2 = 1) :
    (syracuse t % 3 = 2 ↔ stepVal t % 2 = 1) ∧
    (syracuse t % 3 = 2 →
      ((syracuse (syracuse t) % 9 = 4 ∨ syracuse (syracuse t) % 9 = 8) ↔
        (stepVal (syracuse t) % 6 = 1 ∨ stepVal (syracuse t) % 6 = 2))) := by
  have hpow2_3 : ∀ q : ℕ, (2 ^ q % 3 = 2 ↔ q % 2 = 1) ∧ (q % 2 = 0 → 2 ^ q % 3 = 1) := by
    intro q
    induction q with
    | zero => decide
    | succ q ih =>
      rw [pow_succ']
      omega
  have hpow2_9 : ∀ q : ℕ,
      2 ^ (6 * (q / 6) + q % 6) % 9 = 2 ^ (q % 6) % 9 := by
    intro q
    have h6 : ∀ k : ℕ, 2 ^ (6 * k) % 9 = 1 := by
      intro k
      induction k with
      | zero => decide
      | succ k ih =>
        rw [show 6 * (k + 1) = 6 * k + 6 by omega, pow_add]
        have : 2 ^ 6 % 9 = 1 := by decide
        omega
    rw [pow_add, Nat.mul_mod, h6 (q / 6), one_mul, Nat.mod_mod]
  constructor
  · have hmul := two_pow_stepVal_mul_syracuse t
    have hmod : (2 ^ stepVal t * syracuse t) % 3 = 1 := by rw [hmul]; omega
    have hne0 := syracuse_mod_three_ne_zero t
    rcases hpow2_3 (stepVal t) with ⟨hodd_iff, hev_imp⟩
    by_cases hq : stepVal t % 2 = 1
    · have hp2 : 2 ^ stepVal t % 3 = 2 := hodd_iff.mpr hq
      have hs2 : syracuse t % 3 = 2 := by
        rw [Nat.mul_mod, hp2] at hmod
        have : syracuse t % 3 < 3 := Nat.mod_lt _ (by decide)
        omega
      exact ⟨fun _ => hq, fun _ => hs2⟩
    · have hp1 : 2 ^ stepVal t % 3 = 1 := hev_imp (by omega)
      have hs1 : syracuse t % 3 = 1 := by
        rw [Nat.mul_mod, hp1, one_mul, Nat.mod_mod] at hmod
        exact hmod
      exact ⟨fun h => by omega, fun h => by omega⟩
  · intro hs2
    let r1 := syracuse t
    let r2 := syracuse r1
    let q2 := stepVal r1
    have hmul2 : 2 ^ q2 * r2 = 3 * r1 + 1 := two_pow_stepVal_mul_syracuse r1
    have hmod9 : (2 ^ q2 * r2) % 9 = 7 := by
      rw [hmul2]
      have : r1 = 3 * (r1 / 3) + 2 := by omega
      omega
    have hq2_eq : q2 = 6 * (q2 / 6) + q2 % 6 := (Nat.div_add_mod q2 6).symm
    have hp9 : 2 ^ q2 % 9 = 2 ^ (q2 % 6) % 9 := by
      conv_lhs => rw [hq2_eq]
      exact hpow2_9 q2
    have hprod9 : ((2 ^ (q2 % 6) % 9) * (r2 % 9)) % 9 = 7 := by
      rw [← hp9, ← Nat.mul_mod, hmod9]
    have htable : ∀ a < 6, ∀ b < 9, ((2 ^ a % 9) * b) % 9 = 7 →
        ((b = 4 ∨ b = 8) ↔ (a = 1 ∨ a = 2)) := by
      decide
    exact htable (q2 % 6) (Nat.mod_lt _ (by decide)) (r2 % 9) (Nat.mod_lt _ (by decide)) hprod9

/-- Greedy optimal short-lookahead schedule (`j_i ∈ {i, i + 1}` for `1 ≤ i < N`, `j_N = N`,
`W1705` §3 line 84): chooses `j_i = i` when `r_i % 3 ≠ 2`, else `j_i = i + 1`. -/
def oneStepOptSchedule (m N : ℕ) : OrderedSchedule N where
  j := fun i =>
    if i = 0 then 0
    else if N ≤ i then N
    else if syracuse^[i] m % 3 = 2 then i + 1 else i
  j_zero := rfl
  j_end := by cases N <;> simp
  mono := by
    intro a b hab hb
    by_cases ha0 : a = 0
    · subst ha0; simp
    · rw [if_neg ha0, if_neg (by omega : b ≠ 0)]
      by_cases haN : N ≤ a
      · rw [if_pos haN, if_pos (by omega)]
      · rw [if_neg haN]
        by_cases hbN : N ≤ b
        · rw [if_pos hbN]; split_ifs <;> omega
        · rw [if_neg hbN]
          by_cases heq : a = b
          · subst heq; exact le_rfl
          · split_ifs <;> omega
  ge_self := by
    intro i hi
    split_ifs <;> omega

/-- Exact combinatorial count `C_1` (`W1705` §3 line 84): counts `i = N` if `q_N` is odd, plus
every `1 ≤ i < N` with `q_i` odd and `q_{i+1} % 6 ∈ {1, 2}`. -/
def shortLookaheadMinCount (m N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun i =>
    if i < N then
      stepVal (syracuse^[i - 1] m) % 2 = 1 ∧
        (stepVal (syracuse^[i] m) % 6 = 1 ∨ stepVal (syracuse^[i] m) % 6 = 2)
    else
      stepVal (syracuse^[i - 1] m) % 2 = 1)).card

/-- **`C_1` Optimality and `2N - C_1` Valuation Lower Bound (`W1705` §3 line 84)**:
for every policy `pol`, `oneStepOptSchedule m N` achieves `orderedScore = C_1`, every ordered
schedule with `j_i ≤ i + 1` has `orderedScore ≥ C_1`, and `C_1 + ∑_{i=1}^N q_i ≥ 2 * N`! -/
theorem sum_stepVal_ge_two_mul_sub_C1 {m N : ℕ} (hm : m % 2 = 1) (hN : 1 ≤ N) (pol : Policy) :
    orderedScore pol m (oneStepOptSchedule m N) = shortLookaheadMinCount m N ∧
    (∀ sched : OrderedSchedule N,
      (∀ i ∈ Finset.Icc 1 N, sched.j i ≤ i + 1) →
      shortLookaheadMinCount m N ≤ orderedScore pol m sched) ∧
    2 * N ≤ shortLookaheadMinCount m N +
      ∑ i ∈ Finset.Icc 1 N, stepVal (syracuse^[i - 1] m) := by
  let P_min : ℕ → Prop := fun i =>
    if i < N then
      stepVal (syracuse^[i - 1] m) % 2 = 1 ∧
        (stepVal (syracuse^[i] m) % 6 = 1 ∨ stepVal (syracuse^[i] m) % 6 = 2)
    else
      stepVal (syracuse^[i - 1] m) % 2 = 1
  -- Equivalence between `PositionPasses pol m (oneStepOptSchedule m N) i` and `P_min i` on `[1, N]`
  have hopt_iff : ∀ i ∈ Finset.Icc 1 N,
      PositionPasses pol m (oneStepOptSchedule m N) i ↔ P_min i := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hri_prev_odd : syracuse^[i - 1] m % 2 = 1 := iterate_syracuse_mod_two hm (i - 1)
    have hri_eq : syracuse (syracuse^[i - 1] m) = syracuse^[i] m := by
      rw [(Function.iterate_succ_apply' syracuse (i - 1) m).symm]
      congr 2
      omega
    have hri_next_eq : syracuse (syracuse^[i] m) = syracuse^[i + 1] m :=
      (Function.iterate_succ_apply' syracuse i m).symm
    have hlaw := stepVal_parity_and_mod_six_iff hri_prev_odd
    rw [hri_eq] at hlaw
    by_cases hlt : i < N
    · change _ ↔ if i < N then _ else _
      rw [if_pos hlt]
      by_cases hr2 : syracuse^[i] m % 3 = 2
      · have hj : (oneStepOptSchedule m N).j i = i + 1 := by
          unfold oneStepOptSchedule; dsimp only
          rw [if_neg (by omega), if_neg (by omega), if_pos hr2]
        rw [positionPasses_at_one_step_iff pol hm _ hj, ← hri_next_eq, hlaw.2 hr2]
        exact ⟨fun h => ⟨hlaw.1.mp hr2, h⟩, fun h => h.2⟩
      · have hj : (oneStepOptSchedule m N).j i = i := by
          unfold oneStepOptSchedule; dsimp only
          rw [if_neg (by omega), if_neg (by omega), if_neg hr2]
        rw [positionPasses_at_diag_iff pol hm _ hj]
        exact ⟨fun h => False.elim (hr2 h), fun h => False.elim (hr2 (hlaw.1.mpr h.1))⟩
    · have hiN : i = N := by omega
      rw [hiN] at hlaw ⊢
      change _ ↔ if N < N then _ else _
      rw [if_neg (lt_irrefl N)]
      have hjN : (oneStepOptSchedule m N).j N = N := (oneStepOptSchedule m N).j_end
      rw [positionPasses_at_diag_iff pol hm _ hjN, hlaw.1]
  have hscore_eq : orderedScore pol m (oneStepOptSchedule m N) = shortLookaheadMinCount m N := by
    unfold orderedScore shortLookaheadMinCount
    congr 1
    ext i
    simp only [Finset.mem_filter]
    exact and_congr_right fun hi => hopt_iff i hi
  refine ⟨hscore_eq, ?_, ?_⟩
  · -- Lower bound for every short-lookahead schedule
    intro sched hshort
    unfold shortLookaheadMinCount orderedScore
    refine Finset.card_le_card ?_
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    obtain ⟨hi_mem, hPi⟩ := hi
    refine ⟨hi_mem, ?_⟩
    have hge : i ≤ sched.j i := sched.ge_self i (Finset.mem_Icc.mp hi_mem).2
    have hle1 : sched.j i ≤ i + 1 := hshort i hi_mem
    have hi_bounds : 1 ≤ i ∧ i ≤ N := Finset.mem_Icc.mp hi_mem
    have hri_prev_odd : syracuse^[i - 1] m % 2 = 1 := iterate_syracuse_mod_two hm (i - 1)
    have hri_eq : syracuse (syracuse^[i - 1] m) = syracuse^[i] m := by
      rw [(Function.iterate_succ_apply' syracuse (i - 1) m).symm]
      congr 2
      omega
    have hlaw := stepVal_parity_and_mod_six_iff hri_prev_odd
    rw [hri_eq] at hlaw
    by_cases hlt : i < N
    · rw [if_pos hlt] at hPi
      have hr2 : syracuse^[i] m % 3 = 2 := hlaw.1.mpr hPi.1
      have hcases : sched.j i = i ∨ sched.j i = i + 1 := by omega
      rcases hcases with hj0 | hj1
      · exact (positionPasses_at_diag_iff pol hm sched hj0).mpr hr2
      · rw [positionPasses_at_one_step_iff pol hm sched hj1, Function.iterate_succ_apply']
        exact (hlaw.2 hr2).mpr hPi.2
    · have hiN : i = N := by have := (Finset.mem_Icc.mp hi_mem).2; omega
      rw [hiN] at hPi hlaw ⊢
      rw [if_neg (lt_irrefl N)] at hPi
      exact (positionPasses_at_diag_iff pol hm sched sched.j_end).mpr (hlaw.1.mpr hPi)
  · -- Pointwise pairing inequality `q_i + c_i + shortfall i ≥ 2 + surplus i`
    let q_fn : ℕ → ℕ := fun i => stepVal (syracuse^[i - 1] m)
    let c_fn : ℕ → ℕ := fun i => if P_min i then 1 else 0
    let sh_fn : ℕ → ℕ := fun i => if q_fn i = 1 ∧ ¬ P_min i then 1 else 0
    let su_fn : ℕ → ℕ := fun i => if 3 ≤ q_fn i then 1 else 0
    have hq_pos : ∀ i ∈ Finset.Icc 1 N, 1 ≤ q_fn i := by
      intro i _
      exact stepVal_pos_of_odd (iterate_syracuse_mod_two hm (i - 1))
    have hpt : ∀ i ∈ Finset.Icc 1 N, 2 + su_fn i ≤ q_fn i + c_fn i + sh_fn i := by
      intro i hi
      have h1 := hq_pos i hi
      dsimp only [c_fn, sh_fn, su_fn]
      by_cases hq1 : q_fn i = 1
      · by_cases hP : P_min i <;> simp [hq1, hP]
      · by_cases hq3 : 3 ≤ q_fn i
        · by_cases hP : P_min i
          · simp [hq1, hq3, hP]; omega
          · simp [hq1, hq3, hP]
        · have hq2 : q_fn i = 2 := by omega
          by_cases hP : P_min i <;> simp [hq2, hP]
    have hsh_N : sh_fn N = 0 := by
      have hPN : P_min N ↔ q_fn N % 2 = 1 := by
        dsimp only [P_min, q_fn]
        rw [if_neg (lt_irrefl N)]
      dsimp only [sh_fn]
      split_ifs with h
      · exfalso
        have hodd : q_fn N % 2 = 1 := by omega
        exact h.2 (hPN.mpr hodd)
      · rfl
    have hsh_succ : ∀ i : ℕ, 1 ≤ i → i < N → sh_fn i ≤ su_fn (i + 1) := by
      intro i hi1 hilt
      have hPi : P_min i ↔
          (q_fn i % 2 = 1 ∧
            (stepVal (syracuse^[i] m) % 6 = 1 ∨ stepVal (syracuse^[i] m) % 6 = 2)) := by
        dsimp only [P_min, q_fn]
        rw [if_pos hilt]
      dsimp only [sh_fn, su_fn]
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        dsimp only [q_fn] at h2
        rw [show i + 1 - 1 = i by omega] at h2
        have hq_next_pos : 1 ≤ stepVal (syracuse^[i] m) :=
          stepVal_pos_of_odd (iterate_syracuse_mod_two hm i)
        have hlt3 : stepVal (syracuse^[i] m) = 1 ∨ stepVal (syracuse^[i] m) = 2 := by omega
        have hodd1 : q_fn i % 2 = 1 := by omega
        rcases hlt3 with h_eq1 | h_eq2
        · exact h1.2 (hPi.mpr ⟨hodd1, Or.inl (by omega)⟩)
        · exact h1.2 (hPi.mpr ⟨hodd1, Or.inr (by omega)⟩)
      · omega
      · exact le_rfl
    have hsh_le_su :
        ∑ i ∈ Finset.Icc 1 N, sh_fn i ≤ ∑ j ∈ Finset.Icc 1 N, su_fn j := by
      have hsplit_sh :
          ∑ i ∈ Finset.Icc 1 N, sh_fn i =
            (∑ i ∈ Finset.Icc 1 (N - 1), sh_fn i) + sh_fn N := by
        have hins : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : N ∉ Finset.Icc 1 (N - 1) := by simp only [Finset.mem_Icc]; omega
        rw [hins, Finset.sum_insert hnot, add_comm]
      rw [hsplit_sh, hsh_N, add_zero]
      calc
        ∑ i ∈ Finset.Icc 1 (N - 1), sh_fn i
            ≤ ∑ i ∈ Finset.Icc 1 (N - 1), su_fn (i + 1) := by
              refine Finset.sum_le_sum fun i hi => ?_
              rw [Finset.mem_Icc] at hi
              exact hsh_succ i hi.1 (by omega)
        _ = ∑ j ∈ (Finset.Icc 1 (N - 1)).image (· + 1), su_fn j := by
              rw [Finset.sum_image (fun a _ b _ h => by omega)]
        _ ≤ ∑ j ∈ Finset.Icc 1 N, su_fn j := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
              intro j hj
              rw [Finset.mem_image] at hj
              rcases hj with ⟨i, hi, rfl⟩
              rw [Finset.mem_Icc] at hi ⊢
              omega
    have hsum_pt := Finset.sum_le_sum hpt
    have hsum_2 : ∑ _i ∈ Finset.Icc 1 N, (2 : ℕ) = 2 * N := by
      rw [Finset.sum_const, Nat.card_Icc, show N + 1 - 1 = N by omega, smul_eq_mul, mul_comm]
    have hsum_c : ∑ i ∈ Finset.Icc 1 N, c_fn i = shortLookaheadMinCount m N := by
      unfold shortLookaheadMinCount
      rw [Finset.card_filter]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      hsum_2, hsum_c] at hsum_pt
    change _ ≤ _ + ∑ i ∈ Finset.Icc 1 N, q_fn i
    omega

/-- Small odd states `1, 3, 5` trap Syracuse iterates inside `{1, 3, 5}` (`< 7`), so any trajectory
reaching `≥ 7` has all earlier odd states `≥ 7` (`W1705` §3 line 84 & §4 line 97). -/
lemma iterate_syracuse_ge_seven_of_future_ge_seven {t : ℕ} (ht : t % 2 = 1) {k : ℕ}
    (hge : 7 ≤ syracuse^[k] t) : 7 ≤ t := by
  by_contra hlt
  have hsmall : t = 1 ∨ t = 3 ∨ t = 5 := by omega
  have htrap : ∀ d : ℕ, ∀ x : ℕ, (x = 1 ∨ x = 3 ∨ x = 5) →
      (syracuse^[d] x = 1 ∨ syracuse^[d] x = 3 ∨ syracuse^[d] x = 5) := by
    intro d
    induction d with
    | zero => intro x hx; simpa using hx
    | succ d ih =>
      intro x hx
      rw [Function.iterate_succ_apply]
      have hsx : syracuse x = 1 ∨ syracuse x = 3 ∨ syracuse x = 5 := by
        have hs1 : syracuse 1 = 1 := (syracuse_eq_of_three_mul_add_one (q := 2) (by decide) (by decide)).1
        have hs3 : syracuse 3 = 5 := (syracuse_eq_of_three_mul_add_one (q := 1) (by decide) (by decide)).1
        have hs5 : syracuse 5 = 1 := (syracuse_eq_of_three_mul_add_one (q := 4) (by decide) (by decide)).1
        rcases hx with rfl | rfl | rfl <;> [rw [hs1]; rw [hs3]; rw [hs5]] <;> decide
      exact ih (syracuse x) hsx
  rcases htrap k t hsmall with h1 | h3 | h5 <;> omega

/-- **One-Step Lookahead Endpoint Ratio Bound (`W1705` §3 line 84)**: if `m` is odd, `N ≥ 1`, and
`syracuse^[N] m ≥ 7`, then `(syracuse^[N] m : ℝ) / m ≤ (22 / 7)^N * 2^(C_1 - 2N)`. -/
theorem one_step_endpoint_ratio_le {m N : ℕ} (hm : m % 2 = 1) (hN : 1 ≤ N)
    (hrN : 7 ≤ syracuse^[N] m) :
    (syracuse^[N] m : ℝ) / (m : ℝ) ≤
      (22 / 7 : ℝ) ^ N * (2 : ℝ) ^ ((shortLookaheadMinCount m N : ℤ) - (2 * N : ℤ)) := by
  -- Every intermediate odd state `r_s` (`s < N`) satisfies `7 ≤ r_s`, so `7 * 2^{q_{s+1}} * r_{s+1} ≤ 22 * r_s`
  have hprod :
      ∀ k ≤ N,
        7 ^ k * 2 ^ (∑ i ∈ Finset.Icc 1 k, stepVal (syracuse^[i - 1] m)) * syracuse^[k] m ≤
          22 ^ k * m := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk1
      have hprev := ih (by omega)
      have hrk_odd : syracuse^[k] m % 2 = 1 := iterate_syracuse_mod_two hm k
      have hrk_ge7 : 7 ≤ syracuse^[k] m := by
        refine iterate_syracuse_ge_seven_of_future_ge_seven hrk_odd (k := N - k) ?_
        rw [← Function.iterate_add_apply, show N - k + k = N by omega]
        exact hrN
      have hstep_eq : 2 ^ stepVal (syracuse^[k] m) * syracuse^[k + 1] m = 3 * syracuse^[k] m + 1 := by
        rw [Function.iterate_succ_apply']
        exact two_pow_stepVal_mul_syracuse _
      have hstep_ineq : 7 * (2 ^ stepVal (syracuse^[k] m) * syracuse^[k + 1] m) ≤ 22 * syracuse^[k] m := by
        rw [hstep_eq]; omega
      have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
      rw [hins, Finset.sum_insert hnot, show k + 1 - 1 = k by omega]
      let S_k := ∑ i ∈ Finset.Icc 1 k, stepVal (syracuse^[i - 1] m)
      let P_k := 7 ^ k * 2 ^ S_k
      have hpow_2 : 2 ^ (stepVal (syracuse^[k] m) + S_k) = 2 ^ stepVal (syracuse^[k] m) * 2 ^ S_k :=
        pow_add 2 _ S_k
      calc
        7 ^ (k + 1) * 2 ^ (stepVal (syracuse^[k] m) + S_k) * syracuse^[k + 1] m
            = P_k * (7 * (2 ^ stepVal (syracuse^[k] m) * syracuse^[k + 1] m)) := by
              rw [hpow_2]; dsimp only [P_k]; ring
        _ ≤ P_k * (22 * syracuse^[k] m) := Nat.mul_le_mul_left P_k hstep_ineq
        _ = 22 * (P_k * syracuse^[k] m) := by ring
        _ ≤ 22 * (22 ^ k * m) := Nat.mul_le_mul_left 22 hprev
        _ = 22 ^ (k + 1) * m := by ring
  have hN_ineq := hprod N le_rfl
  have hC1 := (sum_stepVal_ge_two_mul_sub_C1 hm hN zeroPolicy).2.2
  let Q_sum := ∑ i ∈ Finset.Icc 1 N, stepVal (syracuse^[i - 1] m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 0 < m := by omega
    positivity
  have hreal_prod :
      (7 : ℝ) ^ N * (2 : ℝ) ^ Q_sum * (syracuse^[N] m : ℝ) ≤ (22 : ℝ) ^ N * (m : ℝ) := by
    exact_mod_cast hN_ineq
  have hratio_Q :
      (syracuse^[N] m : ℝ) / (m : ℝ) ≤ (22 / 7 : ℝ) ^ N * (2 : ℝ) ^ (-(Q_sum : ℤ)) := by
    rw [zpow_neg, zpow_natCast, div_pow]
    have hden_pos : (0 : ℝ) < (7 : ℝ) ^ N * (2 : ℝ) ^ Q_sum := by positivity
    rw [div_le_iff₀ hm_pos]
    calc
      (syracuse^[N] m : ℝ)
          ≤ ((22 : ℝ) ^ N * (m : ℝ)) / ((7 : ℝ) ^ N * (2 : ℝ) ^ Q_sum) := by
            rw [le_div_iff₀ hden_pos]
            linarith
      _ = (22 : ℝ) ^ N / (7 : ℝ) ^ N * ((2 : ℝ) ^ Q_sum)⁻¹ * (m : ℝ) := by
            field_simp
  refine le_trans hratio_Q ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine zpow_le_zpow_right₀ (by norm_num) ?_
  omega

/-- **Terminal `1` Zero-Score Theorem (`W1705` §1 line 11 & §3 lines 86–93)**:
whenever an odd start `m` reaches `syracuse^[N] m = 1` (`N ≥ 1`), observing all positions at the
endpoint (`endpointSchedule N`) produces **`orderedScore pol m (endpointSchedule N) = 0`** for
**every** policy `pol`! -/
theorem terminal_one_endpointSchedule_score_zero {m N : ℕ} (hm : m % 2 = 1) (hN : 1 ≤ N)
    (h1 : syracuse^[N] m = 1) (pol : Policy) :
    orderedScore pol m (endpointSchedule N) = 0 := by
  let F100 : Finset ℕ := (Finset.Icc (1 : ℕ) 100).filter (fun u => u % 3 = 2)
  have hrat :
      (∑ u ∈ F100, ((u : ℚ) ^ 2)⁻¹) + (1 / 100 : ℚ) <
        (31 / 100 : ℚ) * (1 + 1 / 16 + 1 / 9 : ℚ) := by
    decide +kernel
  have hreal_const :
      (∑ u ∈ F100, ((u : ℝ) ^ 2)⁻¹) + (1 / 100 : ℝ) <
        (31 / 100 : ℝ) * (1 + 1 / 16 + 1 / 9 : ℝ) := by
    have hcast :
        (((∑ u ∈ F100, ((u : ℚ) ^ 2)⁻¹) + (1 / 100 : ℚ) : ℚ) : ℝ) <
          (((31 / 100 : ℚ) * (1 + 1 / 16 + 1 / 9 : ℚ) : ℚ) : ℝ) :=
      Rat.cast_lt.mpr hrat
    push_cast at hcast
    exact hcast
  have hmid_univ :
      middleMass (Set.univ : Set ℕ) ≤
        (∑ u ∈ F100, ((u : ℝ) ^ 2)⁻¹) + (1 / 100 : ℝ) := by
    let S_le : Set ℕ := {u : ℕ | u ≤ 100 ∧ u % 3 = 2}
    let S_gt : Set ℕ := {u : ℕ | 100 < u ∧ u % 3 = 2}
    have huniv_sub : middleSub (Set.univ : Set ℕ) ⊆ S_le ∪ S_gt := by
      intro u hu
      by_cases hle : u ≤ 100
      · exact Or.inl ⟨hle, hu.2⟩
      · exact Or.inr ⟨by omega, hu.2⟩
    have h1_le : middleMass (Set.univ : Set ℕ) ≤ mass S_le + mass S_gt :=
      le_trans (mass_mono huniv_sub) (mass_union_le S_le S_gt)
    have hhead : mass S_le = ∑ u ∈ F100, ((u : ℝ) ^ 2)⁻¹ := by
      unfold mass
      rw [tsum_eq_sum (s := Finset.Icc (1 : ℕ) 100)]
      · dsimp only [F100]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.mem_Icc] at hu
        by_cases hm2 : u % 3 = 2
        · have hmS : u ∈ S_le := ⟨hu.2, hm2⟩
          rw [if_pos hm2, indW_of_mem hmS, wRev_of_pos (by omega)]
        · rw [if_neg hm2, indW_of_not_mem (fun h => hm2 h.2)]
      · intro u hu
        rw [Finset.mem_Icc] at hu
        by_cases hu0 : u = 0
        · subst hu0; exact indW_zero S_le
        · exact indW_of_not_mem (fun h => hu ⟨by omega, h.1⟩)
    have htail : mass S_gt ≤ 1 / (100 : ℝ) := by
      let S_all_gt : Set ℕ := {u : ℕ | 100 < u}
      calc
        mass S_gt ≤ mass S_all_gt := mass_mono (fun _ h => h.1)
        _ = ∑' u : ℕ, if 100 < u then wRev u else 0 := by
              unfold mass indW
              congr 1; ext u
              by_cases h : 100 < u <;> simp [S_all_gt, h]
        _ ≤ 1 / (100 : ℝ) := by simpa using tsum_wRev_gt_le (K := 100) (by decide)
    linarith
  have hsyr1 : ∀ d : ℕ, syracuse^[d] 1 = 1 := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [Function.iterate_succ_apply', ih]
      exact (syracuse_eq_of_three_mul_add_one (q := 2) (by decide) (by decide)).1
  have hsyr3 : ∀ d : ℕ, 2 ≤ d → syracuse^[d] 3 = 1 := by
    intro d hd
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
    have hs3 : syracuse 3 = 5 :=
      (syracuse_eq_of_three_mul_add_one (q := 1) (by decide) (by decide)).1
    have hs5 : syracuse 5 = 1 :=
      (syracuse_eq_of_three_mul_add_one (q := 4) (by decide) (by decide)).1
    rw [show d' + 2 = d' + 1 + 1 by omega, Function.iterate_succ_apply,
      Function.iterate_succ_apply, hs3, hs5, hsyr1]
  unfold orderedScore
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi
  rw [Finset.mem_Icc] at hi
  have hj_eq : (endpointSchedule N).j i = N := by
    unfold endpointSchedule; dsimp only; rw [if_neg (by omega)]
  by_cases hiN : i = N
  · subst hiN
    rw [positionPasses_at_diag_iff pol hm _ hj_eq, h1]
    decide
  · by_cases hiN1 : i + 1 = N
    · have hj1 : (endpointSchedule N).j i = i + 1 := by rw [hj_eq, hiN1]
      rw [positionPasses_at_one_step_iff pol hm _ hj1, hiN1, h1]
      decide
    · intro hpass
      let k := N - i
      have hk2 : 2 ≤ k := by omega
      have hsub_eq : (endpointSchedule N).j i - i = k := by rw [hj_eq]
      have hempty : {v : ℕ | MiddlePasses pol m (endpointSchedule N) i v} = ∅ := by
        ext v
        simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
        intro hmp
        obtain ⟨hvU, _, hall⟩ := hmp
        have hv_pos : 0 < v := hvU.1
        have hsyr_v : syracuse^[k] (oddPart v) = 1 := by
          have := hvU.2
          rw [hsub_eq, hj_eq, h1] at this
          exact this
        have h_at_arr := (hall (arrivalAge v k) (by rw [hsub_eq])).2
        have hcnt_k : oddCount v (arrivalAge v k) = k :=
          ((iterate_T₁_arrivalAge_spec hv_pos).2 k).2.1
        rw [hcnt_k] at h_at_arr
        have h134 : ∀ u ∈ ({1, 3, 4} : Finset ℕ), u ∈ commonGroup v k ∧ u % 3 ≠ 2 := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · refine ⟨⟨by decide, ?_⟩, by decide⟩
            rw [hsyr_v, oddPart_of_odd (by decide)]
            exact hsyr1 k
          · refine ⟨⟨by decide, ?_⟩, by decide⟩
            rw [hsyr_v, oddPart_of_odd (by decide)]
            exact hsyr3 k hk2
          · refine ⟨⟨by decide, ?_⟩, by decide⟩
            have ho4 : oddPart 4 = 1 := oddPart_two_pow_mul_of_odd (t := 1) (by decide) 2
            rw [hsyr_v, ho4]
            exact hsyr1 k
        have hD_ge : 1 + 1 / 9 + 1 / 16 ≤ otherMass (commonGroup v k) := by
          have hfin := le_otherMass_finset (S := commonGroup v k) ({1, 3, 4} : Finset ℕ) h134
          have hsum134 :
              ∑ u ∈ ({1, 3, 4} : Finset ℕ), wRev u = 1 + 1 / 9 + 1 / 16 := by
            simp [wRev]
            norm_num
          linarith
        have hM_le : middleMass (commonGroup v k) ≤ middleMass (Set.univ : Set ℕ) :=
          middleMass_mono (Set.subset_univ _)
        unfold a₂_param at h_at_arr
        linarith
      unfold PositionPasses at hpass
      rw [hempty, middleMass_empty] at hpass
      have hnn : 0 ≤ η_param * mass (obsStarts m (endpointSchedule N) i) :=
        mul_nonneg (by unfold η_param; norm_num) (mass_nonneg _)
      linarith

/-! ## Section 3 (§4): Arbitrary Ordered-Schedule Lyapunov Descent & Collatz Equivalence -/

/-- Sandwich constants and Lyapunov parameters (`W1705` §4 lines 97 & 113). -/
noncomputable def B_param : ℝ := 303 / 1000
noncomputable def P_param : ℝ := 4 / 5
noncomputable def lam_param : ℝ := 999 / 1000
noncomputable def cap_param : ℝ := 29 / 10
noncomputable def H_param : ℝ :=
  B_param * (1 + a_param + g_param * lam_param ^ (-300 : ℤ))

/-- When `syracuse^[N] m ≥ 7` and `i ≤ N`, every odd member of `obsStarts m sched i` is `≥ 7`
(`W1705` §4 line 97). -/
lemma obsStarts_odd_ge_seven {N : ℕ} {m : ℕ} (sched : OrderedSchedule N)
    {i : ℕ} (hi : i ≤ N) (hy : 7 ≤ syracuse^[N] m)
    {t : ℕ} (ht_odd : t % 2 = 1) (htU : t ∈ obsStarts m sched i) :
    7 ≤ t := by
  have hj_le : sched.j i ≤ N := sched.le_horizon hi
  have hsyr_t : syracuse^[sched.j i - i] t = syracuse^[sched.j i] m := by
    have h := htU.2
    rw [oddPart_of_odd ht_odd] at h
    exact h
  have hreach_N : syracuse^[(N - sched.j i) + (sched.j i - i)] t = syracuse^[N] m := by
    rw [Function.iterate_add_apply, hsyr_t, ← Function.iterate_add_apply,
      show N - sched.j i + sched.j i = N by omega]
  refine iterate_syracuse_ge_seven_of_future_ge_seven ht_odd
    (k := (N - sched.j i) + (sched.j i - i)) ?_
  rw [hreach_N]
  exact hy

/-- Every `obsStarts m sched i` (`i ≤ N`, `m` odd) has strictly positive total mass (`r_i ∈ U_i`). -/
lemma obsStarts_mass_pos {N : ℕ} {m : ℕ} (hm : m % 2 = 1) (sched : OrderedSchedule N)
    {i : ℕ} (hi : i ≤ N) :
    0 < mass (obsStarts m sched i) := by
  let ri := syracuse^[i] m
  have hri_odd : ri % 2 = 1 := iterate_syracuse_mod_two hm i
  have hri_pos : 0 < ri := iterate_syracuse_pos hm i
  have hge : i ≤ sched.j i := sched.ge_self i hi
  have hri_mem : ri ∈ obsStarts m sched i := by
    refine ⟨hri_pos, ?_⟩
    rw [oddPart_of_odd hri_odd]
    dsimp only [ri]
    rw [← Function.iterate_add_apply, show sched.j i - i + i = sched.j i by omega]
  have hsub : ({ri} : Set ℕ) ⊆ obsStarts m sched i := Set.singleton_subset_iff.mpr hri_mem
  have hsing : wRev ri ≤ mass ({ri} : Set ℕ) := by
    unfold mass
    have h1 : ∑ u ∈ ({ri} : Finset ℕ), indW ({ri} : Set ℕ) u = wRev ri := by
      simp [indW_of_mem (Set.mem_singleton ri)]
    rw [← h1]
    exact (summable_indW _).sum_le_tsum _ (fun u _ => indW_nonneg _ u)
  exact lt_of_lt_of_le (wRev_pos hri_pos) (le_trans hsing (mass_mono hsub))

/-- **Middle-Weight Sandwich (`W1705` §4 Eq. (100))**: if `m` is odd, `syracuse^[N] m ≥ 7`, and
`1 ≤ i ≤ N`, then `B W_{i-1} < M_i ≤ P W_i` (`0.303 W_{i-1} < M_i ≤ 0.8 W_i`). -/
theorem obsStarts_middle_sandwich {N : ℕ} {m : ℕ} (hm : m % 2 = 1) (sched : OrderedSchedule N)
    {i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ N) (hy : 7 ≤ syracuse^[N] m) :
    B_param * mass (obsStarts m sched (i - 1)) < middleMass (obsStarts m sched i) ∧
      middleMass (obsStarts m sched i) ≤ P_param * mass (obsStarts m sched i) := by
  -- Upper bound `M_i ≤ (4 / 5) * W_i` via dyadic family decomposition
  have hupper : middleMass (obsStarts m sched i) ≤ P_param * mass (obsStarts m sched i) := by
    let Pi : ℕ → Prop := fun t => syracuse^[sched.j i - i] t = syracuse^[sched.j i] m
    have hdecomp := oddPart_set_masses Pi
    have hU_eq : obsStarts m sched i = {u : ℕ | 0 < u ∧ Pi (oddPart u)} := rfl
    have hmid_eq :
        middleMass (obsStarts m sched i) =
          ∑' t : ℕ, if t % 2 = 1 ∧ Pi t then middleMass (dyadicFamily t) else 0 := by
      rw [hU_eq]; convert hdecomp.2.2.1
    have hmass_eq :
        mass (obsStarts m sched i) =
          ∑' t : ℕ, if t % 2 = 1 ∧ Pi t then (4 / 3 : ℝ) * wRev t else 0 := by
      rw [hU_eq]; convert hdecomp.2.1
    have hdom_sum :
        Summable (fun t : ℕ => if t % 2 = 1 ∧ Pi t then (4 / 3 : ℝ) * wRev t else 0) := by
      convert hdecomp.1
    rw [hmid_eq, hmass_eq, ← tsum_mul_left]
    have hmid_sum :
        Summable (fun t : ℕ => if t % 2 = 1 ∧ Pi t then middleMass (dyadicFamily t) else 0) := by
      refine Summable.of_nonneg_of_le
        (fun t => by split_ifs <;> [exact middleMass_nonneg _; exact le_rfl])
        (fun t => ?_) hdom_sum
      split_ifs with ht
      · have htot := mass_eq_middleMass_add_otherMass (dyadicFamily t)
        have hoth := otherMass_nonneg (dyadicFamily t)
        have hfam := (dyadicFamily_masses ht.1).1
        linarith
      · exact le_rfl
    refine Summable.tsum_le_tsum (fun t => ?_) hmid_sum (hdom_sum.mul_left P_param)
    by_cases ht : t % 2 = 1 ∧ Pi t
    · rw [if_pos ht, if_pos ht]
      have hfam := dyadicFamily_masses ht.1
      have hwr := wRev_nonneg t
      unfold P_param
      have hmod : t % 3 = 2 ∨ t % 3 = 1 ∨ t % 3 = 0 := by omega
      rcases hmod with h2 | h1 | h0
      · rw [(hfam.2.1 h2).1]; linarith
      · rw [(hfam.2.2.1 h1).1]; linarith
      · rw [(hfam.2.2.2 h0).1]; linarith
    · simp [ht]
  -- Lower bound `0.303 * W_{i-1} < M_i` via injective map `t ↦ T₁ t` from odd `t ∈ U_{i-1}`
  refine ⟨?_, hupper⟩
  let Pprev : ℕ → Prop := fun t =>
    syracuse^[sched.j (i - 1) - (i - 1)] t = syracuse^[sched.j (i - 1)] m
  have hdecomp_prev := oddPart_set_masses Pprev
  have hUprev_eq : obsStarts m sched (i - 1) = {u : ℕ | 0 < u ∧ Pprev (oddPart u)} := rfl
  -- Every odd `t` with `Pprev t` maps via `T₁` into `middleSub (obsStarts m sched i)` with `7 ≤ t`
  have hT₁_maps :
      ∀ {t : ℕ}, t % 2 = 1 → Pprev t →
        T₁ t ∈ middleSub (obsStarts m sched i) ∧ (49 / 121 : ℝ) * wRev t ≤ wRev (T₁ t) := by
    intro t ht_odd hPt
    have ht_pos : 0 < t := by omega
    have ht_in_prev : t ∈ obsStarts m sched (i - 1) := by
      refine ⟨ht_pos, ?_⟩
      rw [oddPart_of_odd ht_odd]
      exact hPt
    have ht_ge7 : 7 ≤ t :=
      obsStarts_odd_ge_seven sched (by omega) hy ht_odd ht_in_prev
    have h2T : 2 * T₁ t = 3 * t + 1 := by
      rw [T₁_odd ht_odd]
      omega
    have hT_pos : 0 < T₁ t := by omega
    have hT_mod3 : T₁ t % 3 = 2 := by omega
    have hq_pos : 1 ≤ stepVal t := stepVal_pos_of_odd ht_odd
    have hT_eq_pow : T₁ t = 2 ^ (stepVal t - 1) * syracuse t := by
      have hmul := two_pow_stepVal_mul_syracuse t
      have hpow : 2 ^ stepVal t = 2 * 2 ^ (stepVal t - 1) := by
        conv_lhs => rw [show stepVal t = (stepVal t - 1) + 1 by omega, pow_succ']
      rw [← h2T, hpow, mul_assoc] at hmul
      omega
    have hoT : oddPart (T₁ t) = syracuse t := by
      rw [hT_eq_pow]
      exact oddPart_two_pow_mul_of_odd (syracuse_mod_two t) (stepVal t - 1)
    have hj_prev_ge : i - 1 ≤ sched.j (i - 1) := sched.ge_self (i - 1) (by omega)
    have hj_mono : sched.j (i - 1) ≤ sched.j i := sched.mono (by omega) hiN
    have hj_i_ge : i ≤ sched.j i := sched.ge_self i hiN
    have hsyr_T : syracuse^[sched.j i - i] (oddPart (T₁ t)) = syracuse^[sched.j i] m := by
      rw [hoT]
      by_cases hzero_gap : sched.j (i - 1) = i - 1
      · -- Then `sched.j (i - 1) = i - 1`, so `hPt` says `t = syracuse^[i - 1] m`,
        -- hence `syracuse t = syracuse^[i] m`!
        have ht_eq : t = syracuse^[i - 1] m := by
          dsimp only [Pprev] at hPt
          rw [hzero_gap, Nat.sub_self, Function.iterate_zero_apply] at hPt
          exact hPt
        rw [ht_eq, ← Function.iterate_succ_apply' syracuse (i - 1) m,
          show (i - 1).succ = i by omega,
          ← Function.iterate_add_apply, show sched.j i - i + i = sched.j i by omega]
      · -- Here `1 ≤ sched.j (i - 1) - (i - 1)`, so `syracuse^[k - 1] (syracuse t) = r_{j_{i-1}}`
        have hk1 : 1 ≤ sched.j (i - 1) - (i - 1) := by omega
        have hstep1 :
            syracuse^[sched.j (i - 1) - (i - 1) - 1] (syracuse t) =
              syracuse^[sched.j (i - 1)] m := by
          rw [← Function.iterate_succ_apply syracuse (sched.j (i - 1) - (i - 1) - 1) t,
            show (sched.j (i - 1) - (i - 1) - 1).succ = sched.j (i - 1) - (i - 1) by omega]
          exact hPt
        have hexp_eq :
            sched.j i - i =
              (sched.j i - sched.j (i - 1)) + (sched.j (i - 1) - (i - 1) - 1) := by
          omega
        rw [hexp_eq, Function.iterate_add_apply, hstep1, ← Function.iterate_add_apply,
          show sched.j i - sched.j (i - 1) + sched.j (i - 1) = sched.j i by omega]
    have hw_bound : (49 / 121 : ℝ) * wRev t ≤ wRev (T₁ t) := by
      rw [wRev_of_pos ht_pos, wRev_of_pos hT_pos]
      have h7_11 : 7 * T₁ t ≤ 11 * t := by omega
      have hreal_le : (T₁ t : ℝ) ≤ (11 / 7 : ℝ) * (t : ℝ) := by
        have hcast : (7 : ℝ) * (T₁ t : ℝ) ≤ (11 : ℝ) * (t : ℝ) := by exact_mod_cast h7_11
        linarith
      have hrewrite : (49 / 121 : ℝ) * ((t : ℝ) ^ 2)⁻¹ = (((11 / 7 : ℝ) * (t : ℝ)) ^ 2)⁻¹ := by
        field_simp; ring
      rw [hrewrite]
      refine inv_anti₀ (by positivity) ?_
      nlinarith [show (0 : ℝ) < (T₁ t : ℝ) by positivity]
    exact ⟨⟨⟨hT_pos, hsyr_T⟩, hT_mod3⟩, hw_bound⟩
  -- Bound `∑'_{t} (if t % 2 = 1 ∧ Pprev t then (49 / 121) * wRev t else 0) ≤ middleMass U_i`
  have hseries_le :
      (49 / 121 : ℝ) * ((3 / 4 : ℝ) * mass (obsStarts m sched (i - 1))) ≤
        middleMass (obsStarts m sched i) := by
    have hsum_odd :
        (3 / 4 : ℝ) * mass (obsStarts m sched (i - 1)) =
          ∑' t : ℕ, if t % 2 = 1 ∧ Pprev t then wRev t else 0 := by
      rw [hUprev_eq, hdecomp_prev.2.1, ← tsum_mul_left]
      congr 1; ext t
      split_ifs <;> ring
    rw [hsum_odd, ← tsum_mul_left]
    refine Real.tsum_le_of_sum_le
      (fun t => mul_nonneg (by norm_num) (by split_ifs <;> [exact wRev_nonneg t; exact le_rfl])) ?_
    intro F
    let F_odd := F.filter (fun t => t % 2 = 1 ∧ Pprev t)
    have hF_eq :
        ∑ t ∈ F, (49 / 121 : ℝ) * (if t % 2 = 1 ∧ Pprev t then wRev t else 0) =
          ∑ t ∈ F_odd, (49 / 121 : ℝ) * wRev t := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> ring
    rw [hF_eq]
    have hT_inj : Set.InjOn T₁ ↑F_odd := by
      intro t₁ ht₁ t₂ ht₂ heq
      have ho₁ : t₁ % 2 = 1 := (Finset.mem_filter.mp ht₁).2.1
      have ho₂ : t₂ % 2 = 1 := (Finset.mem_filter.mp ht₂).2.1
      rw [T₁_odd ho₁, T₁_odd ho₂] at heq
      omega
    calc
      ∑ t ∈ F_odd, (49 / 121 : ℝ) * wRev t
          ≤ ∑ t ∈ F_odd, wRev (T₁ t) := by
            refine Finset.sum_le_sum fun t ht => ?_
            obtain ⟨ht_odd, hPt⟩ := (Finset.mem_filter.mp ht).2
            exact (hT₁_maps ht_odd hPt).2
      _ = ∑ v ∈ F_odd.image T₁, wRev v := (Finset.sum_image hT_inj).symm
      _ = ∑ v ∈ F_odd.image T₁, indW (middleSub (obsStarts m sched i)) v := by
            refine Finset.sum_congr rfl fun v hv => ?_
            rw [Finset.mem_image] at hv
            rcases hv with ⟨t, ht, rfl⟩
            obtain ⟨ht_odd, hPt⟩ := (Finset.mem_filter.mp ht).2
            exact (indW_of_mem (hT₁_maps ht_odd hPt).1).symm
      _ ≤ middleMass (obsStarts m sched i) :=
            (summable_indW _).sum_le_tsum _ (fun v _ => indW_nonneg _ v)
  have hW_pos : 0 < mass (obsStarts m sched (i - 1)) :=
    obsStarts_mass_pos hm sched (by omega)
  unfold B_param
  linarith

/-! ### 3.2 Laminar Failure Nesting, Displaced-Rival Uniqueness, & Removal Inequality -/

/-- Displaced policy mass `R_{r, d}` (`W1705` §4 line 105), equal to `0` outside `1 ≤ r ≤ N`. -/
noncomputable def schedDisplacedMass {N : ℕ} (pol : Policy) (m : ℕ) (sched : OrderedSchedule N)
    (r d : ℕ) : ℝ :=
  if 1 ≤ r ∧ r ≤ N then
    ∑' u : ℕ, if u ∈ otherSub (obsStarts m sched r) then wRev u * (∑' l : ℤ, pol.p u d l) else 0
  else 0

lemma schedDisplacedMass_nonneg {N : ℕ} (pol : Policy) (m : ℕ) (sched : OrderedSchedule N)
    (r d : ℕ) :
    0 ≤ schedDisplacedMass pol m sched r d := by
  unfold schedDisplacedMass
  split_ifs
  · refine tsum_nonneg fun u => ?_
    split_ifs
    · exact mul_nonneg (wRev_nonneg u) (tsum_nonneg fun l => pol.nonneg u d l)
    · exact le_rfl
  · exact le_rfl

lemma summable_schedDisplaced_term {N : ℕ} (pol : Policy) (m : ℕ) (sched : OrderedSchedule N)
    (r d : ℕ) :
    Summable (fun u : ℕ =>
      if u ∈ otherSub (obsStarts m sched r) then wRev u * (∑' l : ℤ, pol.p u d l) else 0) := by
  refine Summable.of_nonneg_of_le
    (fun u => by
      split_ifs
      · exact mul_nonneg (wRev_nonneg u) (tsum_nonneg fun l => pol.nonneg u d l)
      · exact le_rfl)
    (fun u => ?_)
    (summable_indW (otherSub (obsStarts m sched r)))
  by_cases hu : u ∈ otherSub (obsStarts m sched r)
  · rw [if_pos hu, indW_of_mem hu]
    have hle1 : (∑' l : ℤ, pol.p u d l) ≤ 1 := by
      by_cases hd : d ≤ 300
      · have hmem : d ∈ Finset.Icc 0 300 := Finset.mem_Icc.mpr ⟨Nat.zero_le d, hd⟩
        calc
          (∑' l : ℤ, pol.p u d l)
              ≤ ∑ d' ∈ Finset.Icc 0 300, ∑' l : ℤ, pol.p u d' l :=
                Finset.single_le_sum (fun d' _ => tsum_nonneg fun l => pol.nonneg u d' l) hmem
          _ ≤ 1 := pol.sum_le_one u hu.1.1 hu.2
      · have h0 : (fun l : ℤ => pol.p u d l) = fun _ => 0 := by
          ext l; exact pol.zero_gt_300 u d l (by omega)
        rw [h0, tsum_zero]
        norm_num
    calc
      wRev u * (∑' l : ℤ, pol.p u d l) ≤ wRev u * 1 :=
        mul_le_mul_of_nonneg_left hle1 (wRev_nonneg u)
      _ = wRev u := mul_one _
  · rw [if_neg hu, indW_of_not_mem hu]

lemma summable_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Summable (f i)) :
    Summable (fun u : ℕ => ∑ i ∈ s, f i u) := by
  classical
  revert hf
  refine Finset.induction_on s ?_ (fun a t ha ih hft => ?_)
  · intro _
    simp only [Finset.sum_empty]
    exact summable_zero
  · simp only [Finset.sum_insert ha]
    exact (hft a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hft i (Finset.mem_insert_of_mem hi))

/-- Total budget bound `∑_{d=0}^{300} R_{r, d} ≤ D_r` (`W1705` §4 line 105). -/
lemma sum_schedDisplacedMass_le_otherMass {N : ℕ} (pol : Policy) (m : ℕ)
    (sched : OrderedSchedule N) (r : ℕ) :
    ∑ d ∈ Finset.Icc (0 : ℕ) 300, schedDisplacedMass pol m sched r d ≤
      otherMass (obsStarts m sched r) := by
  unfold schedDisplacedMass
  by_cases hr : 1 ≤ r ∧ r ≤ N
  · simp only [if_pos hr]
    rw [← Summable.tsum_finsetSum (fun d _ => summable_schedDisplaced_term pol m sched r d)]
    unfold otherMass mass
    refine Summable.tsum_le_tsum (fun u => ?_)
      (summable_finset_sum_real _ fun d _ => summable_schedDisplaced_term pol m sched r d)
      (summable_indW (otherSub (obsStarts m sched r)))
    by_cases hu : u ∈ otherSub (obsStarts m sched r)
    · simp only [if_pos hu, indW_of_mem hu, ← Finset.mul_sum]
      calc
        wRev u * ∑ d ∈ Finset.Icc 0 300, ∑' l : ℤ, pol.p u d l
            ≤ wRev u * 1 :=
              mul_le_mul_of_nonneg_left (pol.sum_le_one u hu.1.1 hu.2) (wRev_nonneg u)
        _ = wRev u := mul_one _
    · simp [if_neg hu, indW_of_not_mem hu]
  · simp only [if_neg hr, Finset.sum_const_zero]
    exact otherMass_nonneg _

/-- Finite laminar extraction: given `F : Finset α` and `G : α → Set ℕ` such that any two
intersecting `G x, G y` (`x, y ∈ F`) satisfy `G x ⊆ G y` or `G y ⊆ G x`, there exists a subset
`M ⊆ F` whose sets `G x` (`x ∈ M`) are pairwise disjoint and cover every `G z` (`z ∈ F`). -/
lemma exists_disjoint_maximal_subfinset {α : Type*} [DecidableEq α]
    (F : Finset α) (G : α → Set ℕ)
    (hlaminar : ∀ x ∈ F, ∀ y ∈ F, (G x ∩ G y).Nonempty → G x ⊆ G y ∨ G y ⊆ G x) :
    ∃ M ⊆ F,
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → Disjoint (G x) (G y)) ∧
      (∀ z ∈ F, ∃ x ∈ M, G z ⊆ G x) := by
  revert hlaminar
  refine Finset.induction_on F ?_ (fun a F _ ih hlaminar => ?_)
  · intro _
    exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
  · have hlam_F : ∀ x ∈ F, ∀ y ∈ F, (G x ∩ G y).Nonempty → G x ⊆ G y ∨ G y ⊆ G x :=
      fun x hx y hy hne =>
        hlaminar x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hne
    obtain ⟨M, hMF, hdisj, hcov⟩ := ih hlam_F
    by_cases hsub_a : ∃ x ∈ M, G a ⊆ G x
    · refine ⟨M, Finset.Subset.trans hMF (Finset.subset_insert a F), hdisj, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzF
      · exact hsub_a
      · exact hcov z hzF
    · let M_keep := M.filter (fun x => ¬ G x ⊆ G a)
      let M' := insert a M_keep
      have hM'_sub : M' ⊆ insert a F := by
        intro x hx
        rcases Finset.mem_insert.mp hx with hx_eq | hx_keep
        · rw [hx_eq]; exact Finset.mem_insert_self a F
        · exact Finset.mem_insert_of_mem (hMF (Finset.mem_filter.mp hx_keep).1)
      have ha_disj : ∀ x ∈ M_keep, Disjoint (G a) (G x) := by
        intro x hx
        obtain ⟨hxM, hnot_sub⟩ := Finset.mem_filter.mp hx
        rw [Set.disjoint_iff_inter_eq_empty]
        by_contra hne_empty
        have hnonempty : (G a ∩ G x).Nonempty := Set.nonempty_iff_ne_empty.mpr hne_empty
        have hlam_ax := hlaminar a (Finset.mem_insert_self a F)
          x (Finset.mem_insert_of_mem (hMF hxM)) hnonempty
        rcases hlam_ax with h1 | h2
        · exact hsub_a ⟨x, hxM, h1⟩
        · exact hnot_sub h2
      refine ⟨M', hM'_sub, ?_, ?_⟩
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with hx_eq | hx_keep
        · rw [hx_eq]
          rcases Finset.mem_insert.mp hy with hy_eq | hy_keep
          · exact False.elim (hxy (hx_eq.trans hy_eq.symm))
          · exact ha_disj y hy_keep
        · rcases Finset.mem_insert.mp hy with hy_eq | hy_keep
          · rw [hy_eq]; exact (ha_disj x hx_keep).symm
          · exact hdisj x (Finset.mem_filter.mp hx_keep).1 y (Finset.mem_filter.mp hy_keep).1 hxy
      · intro z hz
        rcases Finset.mem_insert.mp hz with hz_eq | hzF
        · rw [hz_eq]; exact ⟨a, Finset.mem_insert_self a M_keep, Set.Subset.refl _⟩
        · obtain ⟨x, hxM, hzx⟩ := hcov z hzF
          by_cases hxa : G x ⊆ G a
          · exact ⟨a, Finset.mem_insert_self a M_keep, Set.Subset.trans hzx hxa⟩
          · exact ⟨x, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxM, hxa⟩), hzx⟩

/-- Sum of `mass (G x)` over pairwise disjoint subsets `G x ⊆ S` (`x ∈ M`) is at most `mass S`. -/
lemma sum_mass_disjoint_le {α : Type*} [DecidableEq α]
    (M : Finset α) (G : α → Set ℕ) (S : Set ℕ)
    (hsub : ∀ x ∈ M, G x ⊆ S)
    (hdisj : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → Disjoint (G x) (G y)) :
    ∑ x ∈ M, mass (G x) ≤ mass S := by
  unfold mass
  rw [← Summable.tsum_finsetSum (fun x _ => summable_indW (G x))]
  refine Summable.tsum_le_tsum (fun u => ?_)
    (summable_finset_sum_real _ fun x _ => summable_indW (G x))
    (summable_indW S)
  by_cases hex : ∃ x ∈ M, u ∈ G x
  · rcases hex with ⟨x₀, hx₀M, hu_x₀⟩
    have huS : u ∈ S := hsub x₀ hx₀M hu_x₀
    rw [indW_of_mem huS, Finset.sum_eq_single x₀]
    · rw [indW_of_mem hu_x₀]
    · intro y hyM hyx
      refine indW_of_not_mem fun huy => ?_
      exact Set.disjoint_left.mp (hdisj x₀ hx₀M y hyM hyx.symm) hu_x₀ huy
    · intro hnot; exact False.elim (hnot hx₀M)
  · rw [Finset.sum_eq_zero fun x hxM => indW_of_not_mem (fun hu => hex ⟨x, hxM, hu⟩)]
    exact indW_nonneg S u

/-- **Non-Passing Removal Inequality (`W1705` §4 Eq. (108))**: if `1 ≤ i ≤ N` and position `i`
does NOT pass (`¬ PositionPasses pol m sched i`), then
`M_i ≤ a D_i + g ∑_{d=0}^{300} R_{i+d, d} + η W_i`. -/
theorem nonpassing_removal_inequality {N : ℕ} (pol : Policy) {m : ℕ} (hm : m % 2 = 1)
    (sched : OrderedSchedule N) {i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ N)
    (hnot_pass : ¬ PositionPasses pol m sched i) :
    middleMass (obsStarts m sched i) ≤
      a_param * otherMass (obsStarts m sched i) +
        g_param * (∑ d ∈ Finset.Icc 0 300, schedDisplacedMass pol m sched (i + d) d) +
        η_param * mass (obsStarts m sched i) := by
  have hpass_le :
      middleMass {v : ℕ | MiddlePasses pol m sched i v} ≤
        η_param * mass (obsStarts m sched i) := by
    unfold PositionPasses at hnot_pass
    linarith
  have hj_le_N : sched.j i ≤ N := sched.le_horizon hiN
  have hj_ge_i : i ≤ sched.j i := sched.ge_self i hiN
  let k_obs := sched.j i - i
  let r_obs := syracuse^[sched.j i] m
  have hr_obs_odd : r_obs % 2 = 1 := iterate_syracuse_mod_two hm (sched.j i)
  -- Suffices to bound every finite partial sum of `middleMass (obsStarts m sched i)`
  change (∑' v : ℕ, indW (middleSub (obsStarts m sched i)) v) ≤ _
  refine Real.tsum_le_of_sum_le (indW_nonneg _) ?_
  intro F
  let F_mid := F.filter (fun v => v ∈ obsStarts m sched i ∧ v % 3 = 2)
  have hF_split_mid :
      ∑ v ∈ F, indW (middleSub (obsStarts m sched i)) v = ∑ v ∈ F_mid, wRev v := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ obsStarts m sched i ∧ v % 3 = 2
    · rw [if_pos hv, indW_of_mem hv]
    · rw [if_neg hv, indW_of_not_mem hv]
  rw [hF_split_mid]
  let F_pass := F_mid.filter (fun v => MiddlePasses pol m sched i v)
  let F_fail := F_mid.filter (fun v => ¬ MiddlePasses pol m sched i v)
  have hmid_part :
      ∑ v ∈ F_mid, wRev v = (∑ v ∈ F_pass, wRev v) + (∑ v ∈ F_fail, wRev v) :=
    (Finset.sum_filter_add_sum_filter_not F_mid (fun v => MiddlePasses pol m sched i v) wRev).symm
  rw [hmid_part]
  -- 1. Passing middles contribute `≤ η W_i`
  have hsum_pass : ∑ v ∈ F_pass, wRev v ≤ η_param * mass (obsStarts m sched i) := by
    calc
      ∑ v ∈ F_pass, wRev v
          = ∑ v ∈ F_pass, indW (middleSub {v : ℕ | MiddlePasses pol m sched i v}) v := by
            refine Finset.sum_congr rfl fun v hv => ?_
            obtain ⟨hv_mid, hv_mp⟩ := Finset.mem_filter.mp hv
            have hm2 : v % 3 = 2 := (Finset.mem_filter.mp hv_mid).2.2
            exact (indW_of_mem (S := middleSub {v : ℕ | MiddlePasses pol m sched i v})
              ⟨hv_mp, hm2⟩).symm
      _ ≤ middleMass {v : ℕ | MiddlePasses pol m sched i v} :=
            (summable_indW _).sum_le_tsum _ (fun v _ => indW_nonneg _ v)
      _ ≤ η_param * mass (obsStarts m sched i) := hpass_le
  -- 2. Split `F_fail` into `A`-test failures `F_A` and pure `G`-test failures `F_G`
  let FailA : ℕ → Prop := fun v =>
    ∃ n ≤ arrivalAge v k_obs,
      middleMass (commonGroup v (oddCount v n)) ≤ a₂_param * otherMass (commonGroup v (oddCount v n))
  let F_A := F_fail.filter FailA
  let F_G := F_fail.filter (fun v => ¬ FailA v)
  have hfail_part :
      ∑ v ∈ F_fail, wRev v = (∑ v ∈ F_A, wRev v) + (∑ v ∈ F_G, wRev v) :=
    (Finset.sum_filter_add_sum_filter_not F_fail FailA wRev).symm
  -- 2a. Bound `∑ v ∈ F_A, wRev v ≤ a₂_param * otherMass (obsStarts m sched i)`
  have hsum_A : ∑ v ∈ F_A, wRev v ≤ a₂_param * otherMass (obsStarts m sched i) := by
    let nA : ℕ → ℕ := fun v => if h : FailA v then Classical.choose h else 0
    let kA : ℕ → ℕ := fun v => oddCount v (nA v)
    let GA : ℕ → Set ℕ := fun v => commonGroup v (kA v)
    have hnA_spec : ∀ v ∈ F_A,
        nA v ≤ arrivalAge v k_obs ∧
        kA v ≤ k_obs ∧
        v ∈ GA v ∧
        GA v ⊆ obsStarts m sched i ∧
        middleMass (GA v) ≤ a₂_param * otherMass (GA v) := by
      intro v hv
      obtain ⟨hv_fail, hFA⟩ := Finset.mem_filter.mp hv
      obtain ⟨hvU, _⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hv_fail).1).2
      have hv_pos : 0 < v := hvU.1
      have hn_le : nA v ≤ arrivalAge v k_obs := by
        dsimp only [nA]; rw [dif_pos hFA]; exact (Classical.choose_spec hFA).1
      have hineq : middleMass (GA v) ≤ a₂_param * otherMass (GA v) := by
        dsimp only [GA, kA, nA]; rw [dif_pos hFA]; exact (Classical.choose_spec hFA).2
      have hk_le : kA v ≤ k_obs := by
        have h1 := oddCount_mono v hn_le
        rw [((iterate_T₁_arrivalAge_spec hv_pos).2 k_obs).2.1] at h1
        exact h1
      have hv_self : v ∈ GA v := ⟨hv_pos, rfl⟩
      have hGA_sub : GA v ⊆ obsStarts m sched i := by
        intro u ⟨hu_pos, hu_eq⟩
        refine ⟨hu_pos, ?_⟩
        change syracuse^[k_obs] (oddPart u) = r_obs
        have hv_obs : syracuse^[k_obs] (oddPart v) = r_obs := hvU.2
        have hexp : k_obs = (k_obs - kA v) + kA v := by omega
        rw [hexp, Function.iterate_add_apply, hu_eq, ← Function.iterate_add_apply, ← hexp, hv_obs]
      exact ⟨hn_le, hk_le, hv_self, hGA_sub, hineq⟩
    have hlaminar_A : ∀ x ∈ F_A, ∀ y ∈ F_A, (GA x ∩ GA y).Nonempty → GA x ⊆ GA y ∨ GA y ⊆ GA x := by
      intro x _ y _ ⟨u, hux, huy⟩
      by_cases hkle : kA x ≤ kA y
      · left
        intro w ⟨hw_pos, hwx⟩
        refine ⟨hw_pos, ?_⟩
        have hexp : kA y = (kA y - kA x) + kA x := by omega
        rw [hexp, Function.iterate_add_apply, hwx, ← hux.2, ← Function.iterate_add_apply, ← hexp, huy.2]
      · right
        intro w ⟨hw_pos, hwy⟩
        refine ⟨hw_pos, ?_⟩
        have hexp : kA x = (kA x - kA y) + kA y := by omega
        rw [hexp, Function.iterate_add_apply, hwy, ← huy.2, ← Function.iterate_add_apply, ← hexp, hux.2]
    obtain ⟨M_A, hMA_sub, hMA_disj, hMA_cov⟩ := exists_disjoint_maximal_subfinset F_A GA hlaminar_A
    calc
      ∑ v ∈ F_A, wRev v
          ≤ ∑ x ∈ M_A, middleMass (GA x) := by
            -- `F_A ⊆ ⋃_{x ∈ M_A} middleSub (GA x)` pairwise disjoint!
            have hF_A_sub : ∀ v ∈ F_A, ∃ x ∈ M_A, v ∈ middleSub (GA x) := by
              intro v hv
              obtain ⟨x, hxM, hvx⟩ := hMA_cov v hv
              have hv_self := (hnA_spec v hv).2.2.1
              have hvm2 : v % 3 = 2 :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1).2.2
              exact ⟨x, hxM, hvx hv_self, hvm2⟩
            calc
              ∑ v ∈ F_A, wRev v
                  ≤ ∑ v ∈ F_A, ∑ x ∈ M_A, indW (middleSub (GA x)) v := by
                    refine Finset.sum_le_sum fun v hv => ?_
                    obtain ⟨x₀, hx₀M, hv_x₀⟩ := hF_A_sub v hv
                    rw [← indW_of_mem hv_x₀]
                    exact Finset.single_le_sum (f := fun x => indW (middleSub (GA x)) v)
                      (fun x _ => indW_nonneg _ v) hx₀M
              _ = ∑ x ∈ M_A, ∑ v ∈ F_A, indW (middleSub (GA x)) v := Finset.sum_comm
              _ ≤ ∑ x ∈ M_A, middleMass (GA x) := by
                    refine Finset.sum_le_sum fun x _ => ?_
                    exact (summable_indW _).sum_le_tsum F_A (fun v _ => indW_nonneg _ v)
      _ ≤ ∑ x ∈ M_A, a₂_param * otherMass (GA x) :=
            Finset.sum_le_sum fun x hx => (hnA_spec x (hMA_sub hx)).2.2.2.2
      _ = a₂_param * ∑ x ∈ M_A, otherMass (GA x) := (Finset.mul_sum _ _ _).symm
      _ ≤ a₂_param * otherMass (obsStarts m sched i) := by
            refine mul_le_mul_of_nonneg_left ?_ (by unfold a₂_param; norm_num)
            exact sum_mass_disjoint_le M_A (fun x => otherSub (GA x))
              (otherSub (obsStarts m sched i))
              (fun x hx _ hu => ⟨(hnA_spec x (hMA_sub hx)).2.2.2.1 hu.1, hu.2⟩)
              (fun x hx y hy hxy =>
                Set.disjoint_of_subset (fun _ h => h.1) (fun _ h => h.1) (hMA_disj x hx y hy hxy))
  -- 2b. Bound `∑ v ∈ F_G, wRev v ≤ a₁ * otherMass U_i + g * ∑_{d=0}^{300} R_{i+d, d}`
  have hsum_G :
      ∑ v ∈ F_G, wRev v ≤
        a₁_param * otherMass (obsStarts m sched i) +
          g_param * (∑ d ∈ Finset.Icc 0 300, schedDisplacedMass pol m sched (i + d) d) := by
    have hex_G : ∀ v ∈ F_G,
        ∃ n ≤ arrivalAge v k_obs,
          middleMass (exactGroup (T₁^[n] v) (oddCount v n) n) ≤
            a₁_param * otherMass (exactGroup (T₁^[n] v) (oddCount v n) n) +
              g_param * displacedPressure pol n (T₁^[n] v) (oddCount v n) := by
      intro v hv
      obtain ⟨hv_fail, hnotFA⟩ := Finset.mem_filter.mp hv
      obtain ⟨hv_mid, hnotMP⟩ := Finset.mem_filter.mp hv_fail
      obtain ⟨hvU, hvm2⟩ := (Finset.mem_filter.mp hv_mid).2
      by_contra hno_G
      apply hnotMP
      refine ⟨hvU, hvm2, fun n hn_le => ⟨?_, ?_⟩⟩
      · exact lt_of_not_ge fun hG_le => hno_G ⟨n, hn_le, hG_le⟩
      · exact lt_of_not_ge fun hA_le => hnotFA ⟨n, hn_le, hA_le⟩
    let nG : ℕ → ℕ := fun v => if h : v ∈ F_G then Classical.choose (hex_G v h) else 0
    let zG : ℕ → ℕ := fun v => T₁^[nG v] v
    let kG : ℕ → ℕ := fun v => oddCount v (nG v)
    let GG : ℕ → Set ℕ := fun v => exactGroup (zG v) (kG v) (nG v)
    -- Continuation properties for every `v ∈ F_G`
    have hnG_spec : ∀ v ∈ F_G,
        nG v ≤ arrivalAge v k_obs ∧
        kG v ≤ k_obs ∧
        v ∈ GG v ∧
        T₁^[arrivalAge v k_obs - nG v] (zG v) = r_obs ∧
        oddCount (zG v) (arrivalAge v k_obs - nG v) = k_obs - kG v ∧
        GG v ⊆ obsStarts m sched i ∧
        middleMass (GG v) ≤
          a₁_param * otherMass (GG v) + g_param * displacedPressure pol (nG v) (zG v) (kG v) := by
      intro v hv
      obtain ⟨hvU, _⟩ :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1).2
      have hv_pos : 0 < v := hvU.1
      have hn_le : nG v ≤ arrivalAge v k_obs := by
        dsimp only [nG]; rw [dif_pos hv]; exact (Classical.choose_spec (hex_G v hv)).1
      have hineq :
          middleMass (GG v) ≤
            a₁_param * otherMass (GG v) + g_param * displacedPressure pol (nG v) (zG v) (kG v) := by
        dsimp only [GG, zG, kG, nG]; rw [dif_pos hv]; exact (Classical.choose_spec (hex_G v hv)).2
      have harr_spec := (iterate_T₁_arrivalAge_spec hv_pos).2 k_obs
      have hv_obs : syracuse^[k_obs] (oddPart v) = r_obs := hvU.2
      have hk_le : kG v ≤ k_obs := by
        have h1 := oddCount_mono v hn_le
        rw [harr_spec.2.1] at h1
        exact h1
      have hv_self : v ∈ GG v := ⟨hv_pos, rfl, rfl⟩
      have hrem_eq : arrivalAge v k_obs = nG v + (arrivalAge v k_obs - nG v) := by omega
      have hz_to_r : T₁^[arrivalAge v k_obs - nG v] (zG v) = r_obs := by
        dsimp only [zG]
        rw [← Function.iterate_add_apply, add_comm _ (nG v), ← hrem_eq, harr_spec.1, hv_obs]
      have hz_cnt : oddCount (zG v) (arrivalAge v k_obs - nG v) = k_obs - kG v := by
        have hadd := oddCount_add v (nG v) (arrivalAge v k_obs - nG v)
        rw [← hrem_eq, harr_spec.2.1] at hadd
        dsimp only [kG, zG] at hadd ⊢
        omega
      have hGG_sub : GG v ⊆ obsStarts m sched i := by
        intro u ⟨hu_pos, hu_site, hu_cnt⟩
        have hit_r : T₁^[nG v + (arrivalAge v k_obs - nG v)] u = r_obs := by
          rw [add_comm (nG v), Function.iterate_add_apply, hu_site, hz_to_r]
        have hcnt_r : oddCount u (nG v + (arrivalAge v k_obs - nG v)) = k_obs := by
          rw [oddCount_add, hu_cnt, hu_site, hz_cnt]
          omega
        have hiff := (unique_arrival_age_iff hu_pos hr_obs_odd k_obs _).mp ⟨hit_r, hcnt_r⟩
        exact ⟨hu_pos, hiff.1⟩
      exact ⟨hn_le, hk_le, hv_self, hz_to_r, hz_cnt, hGG_sub, hineq⟩
    -- Laminarity of `GG`
    have hlaminar_G : ∀ x ∈ F_G, ∀ y ∈ F_G, (GG x ∩ GG y).Nonempty → GG x ⊆ GG y ∨ GG y ⊆ GG x := by
      intro x _ y _ ⟨u, hux, huy⟩
      by_cases hnle : nG x ≤ nG y
      · left
        let Δ := nG y - nG x
        have hn_add : nG y = nG x + Δ := by omega
        have hz_step : T₁^[Δ] (zG x) = zG y := by
          rw [← hux.2.1, ← Function.iterate_add_apply, add_comm Δ, ← hn_add, huy.2.1]
        have hk_step : kG x + oddCount (zG x) Δ = kG y := by
          have hadd := oddCount_add u (nG x) Δ
          rw [← hn_add, huy.2.2, hux.2.2, hux.2.1] at hadd
          exact hadd.symm
        intro w ⟨hw_pos, hwx_site, hwx_cnt⟩
        refine ⟨hw_pos, ?_, ?_⟩
        · rw [hn_add, add_comm (nG x), Function.iterate_add_apply, hwx_site, hz_step]
        · rw [hn_add, oddCount_add, hwx_cnt, hwx_site, hk_step]
      · right
        let Δ := nG x - nG y
        have hn_add : nG x = nG y + Δ := by omega
        have hz_step : T₁^[Δ] (zG y) = zG x := by
          rw [← huy.2.1, ← Function.iterate_add_apply, add_comm Δ, ← hn_add, hux.2.1]
        have hk_step : kG y + oddCount (zG y) Δ = kG x := by
          have hadd := oddCount_add u (nG y) Δ
          rw [← hn_add, hux.2.2, huy.2.2, huy.2.1] at hadd
          exact hadd.symm
        intro w ⟨hw_pos, hwy_site, hwy_cnt⟩
        refine ⟨hw_pos, ?_, ?_⟩
        · rw [hn_add, add_comm (nG y), Function.iterate_add_apply, hwy_site, hz_step]
        · rw [hn_add, oddCount_add, hwy_cnt, hwy_site, hk_step]
    obtain ⟨M_G, hMG_sub, hMG_disj, hMG_cov⟩ := exists_disjoint_maximal_subfinset F_G GG hlaminar_G
    -- Key Rival Uniqueness & `U_{i+d}` Membership across disjoint maximal `G`-groups (`W1705` §4 line 111)
    have hrival_mem : ∀ x ∈ M_G, ∀ u d l,
        0 < u → u % 3 ≠ 2 →
        displacedMatch u d (nG x) (zG x) (kG x) l →
        1 ≤ i + d ∧ i + d ≤ N ∧ u ∈ otherSub (obsStarts m sched (i + d)) := by
      intro x hxM u d l hu_pos hu_oth ⟨m_age, hm_eq, hsite, hcnt_z⟩
      have hspec := hnG_spec x (hMG_sub hxM)
      have hk_le : kG x ≤ k_obs := hspec.2.1
      have hd_le_k : d ≤ kG x := by omega
      have hid_le_ji : i + d ≤ sched.j i := by omega
      have hid_le_N : i + d ≤ N := by omega
      have hji_le_jid : sched.j i ≤ sched.j (i + d) := sched.mono (by omega) hid_le_N
      let rem := arrivalAge x k_obs - nG x
      have hit_r : T₁^[m_age + rem] u = r_obs := by
        rw [add_comm m_age, Function.iterate_add_apply, hsite, hspec.2.2.2.1]
      have hcnt_r : oddCount u (m_age + rem) = sched.j i - (i + d) := by
        rw [oddCount_add, hsite, hspec.2.2.2.2.1]
        omega
      have hiff := (unique_arrival_age_iff hu_pos hr_obs_odd (sched.j i - (i + d)) _).mp
        ⟨hit_r, hcnt_r⟩
      have hsyr_id :
          syracuse^[sched.j (i + d) - (i + d)] (oddPart u) = syracuse^[sched.j (i + d)] m := by
        have hexp :
            sched.j (i + d) - (i + d) =
              (sched.j (i + d) - sched.j i) + (sched.j i - (i + d)) := by omega
        rw [hexp, Function.iterate_add_apply, hiff.1]
        dsimp only [r_obs]
        rw [← Function.iterate_add_apply,
          show sched.j (i + d) - sched.j i + sched.j i = sched.j (i + d) by omega]
      exact ⟨by omega, hid_le_N, ⟨hu_pos, hsyr_id⟩, hu_oth⟩
    have hrival_unique : ∀ x ∈ M_G, ∀ y ∈ M_G, x ≠ y → ∀ u d l,
        displacedMatch u d (nG x) (zG x) (kG x) l →
        displacedMatch u d (nG y) (zG y) (kG y) l → False := by
      intro x hxM y hyM hxy u d l ⟨mx, hmx_eq, hmx_site, hmx_cnt⟩ ⟨my, hmy_eq, hmy_site, hmy_cnt⟩
      -- Symmetric in `x, y`: WLOG check `nG x ≤ nG y` vs `nG y ≤ nG x`
      have hcontra :
          ∀ a b : ℕ, a ∈ M_G → b ∈ M_G → a ≠ b → nG a ≤ nG b →
            ∀ ma mb : ℕ,
              (nG a : ℤ) + l = (ma : ℤ) → T₁^[ma] u = zG a → (oddCount u ma : ℤ) = (kG a : ℤ) - (d : ℤ) →
              (nG b : ℤ) + l = (mb : ℤ) → T₁^[mb] u = zG b → (oddCount u mb : ℤ) = (kG b : ℤ) - (d : ℤ) →
              False := by
        intro a b haM hbM hab hnab ma mb hma_eq hma_site hma_cnt hmb_eq hmb_site hmb_cnt
        let Δ := nG b - nG a
        have hn_add : nG b = nG a + Δ := by omega
        have hm_add : mb = ma + Δ := by omega
        have hz_step : T₁^[Δ] (zG a) = zG b := by
          rw [← hma_site, ← Function.iterate_add_apply, add_comm Δ, ← hm_add, hmb_site]
        have hk_step : kG a + oddCount (zG a) Δ = kG b := by
          have hadd := oddCount_add u ma Δ
          rw [← hm_add, hma_site] at hadd
          have hadd_z : (oddCount u mb : ℤ) = (oddCount u ma : ℤ) + (oddCount (zG a) Δ : ℤ) := by
            exact_mod_cast hadd
          omega
        have ha_self : a ∈ GG a := (hnG_spec a (hMG_sub haM)).2.2.1
        have ha_in_b : a ∈ GG b := by
          refine ⟨ha_self.1, ?_, ?_⟩
          · rw [hn_add, add_comm (nG a), Function.iterate_add_apply, ha_self.2.1, hz_step]
          · rw [hn_add, oddCount_add, ha_self.2.2, ha_self.2.1, hk_step]
        exact Set.disjoint_left.mp (hMG_disj a haM b hbM hab) ha_self ha_in_b
      by_cases hle : nG x ≤ nG y
      · exact hcontra x y hxM hyM hxy hle mx my hmx_eq hmx_site hmx_cnt hmy_eq hmy_site hmy_cnt
      · exact hcontra y x hyM hxM hxy.symm (by omega) my mx hmy_eq hmy_site hmy_cnt hmx_eq hmx_site hmx_cnt
    -- Bound `∑ x ∈ M_G, displacedPressure pol (nG x) (zG x) (kG x) ≤ ∑_{d=0}^{300} R_{i+d, d}`
    have hsum_disp :
        ∑ x ∈ M_G, displacedPressure pol (nG x) (zG x) (kG x) ≤
          ∑ d ∈ Finset.Icc 0 300, schedDisplacedMass pol m sched (i + d) d := by
      have hdisp_sum_x : ∀ x : ℕ,
          Summable (fun u : ℕ =>
            if 0 < u ∧ u % 3 ≠ 2 then
              wRev u * ∑ d ∈ Finset.Icc 0 300,
                ∑' l : ℤ, if displacedMatch u d (nG x) (zG x) (kG x) l then pol.p u d l else 0
            else 0) := by
        intro x
        refine Summable.of_nonneg_of_le
          (fun u => by
            split_ifs
            · exact mul_nonneg (wRev_nonneg u) (Finset.sum_nonneg fun d _ =>
                tsum_nonneg fun l => by split_ifs <;> [exact pol.nonneg u d l; exact le_rfl])
            · exact le_rfl)
          (fun u => by
            split_ifs with hu
            · calc
                wRev u * ∑ d ∈ Finset.Icc 0 300,
                    ∑' l : ℤ, (if displacedMatch u d (nG x) (zG x) (kG x) l then pol.p u d l else 0)
                    ≤ wRev u * ∑ d ∈ Finset.Icc 0 300, ∑' l : ℤ, pol.p u d l := by
                      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ => ?_) (wRev_nonneg u)
                      exact Summable.tsum_le_tsum
                        (fun l => by split_ifs <;> [exact le_rfl; exact pol.nonneg u d l])
                        (summable_displaced_inner pol u d (nG x) (zG x) (kG x))
                        (pol.summable_l u d)
                _ ≤ wRev u * 1 :=
                      mul_le_mul_of_nonneg_left (pol.sum_le_one u hu.1 hu.2) (wRev_nonneg u)
                _ = wRev u := mul_one _
            · exact wRev_nonneg u)
          summable_wRev
      -- Rewrite RHS `∑_{d=0}^{300} R_{i+d, d}` as a single `tsum` over `u : ℕ`
      let rhsTerm : ℕ → ℕ → ℝ := fun d u =>
        if 1 ≤ i + d ∧ i + d ≤ N then
          if u ∈ otherSub (obsStarts m sched (i + d)) then
            wRev u * (∑' l : ℤ, pol.p u d l)
          else 0
        else 0
      have hterm_d : ∀ d : ℕ, Summable (rhsTerm d) := by
        intro d
        dsimp only [rhsTerm]
        by_cases hid : 1 ≤ i + d ∧ i + d ≤ N
        · simp only [if_pos hid]
          exact summable_schedDisplaced_term pol m sched (i + d) d
        · simp only [if_neg hid]
          exact summable_zero
      have hrhs_tsum :
          ∑ d ∈ Finset.Icc (0 : ℕ) 300, schedDisplacedMass pol m sched (i + d) d =
            ∑' u : ℕ, ∑ d ∈ Finset.Icc (0 : ℕ) 300, rhsTerm d u := by
        symm
        rw [Summable.tsum_finsetSum (fun d _ => hterm_d d)]
        refine Finset.sum_congr rfl fun d _ => ?_
        unfold schedDisplacedMass
        dsimp only [rhsTerm]
        by_cases hid : 1 ≤ i + d ∧ i + d ≤ N
        · simp [if_pos hid]
        · simp [if_neg hid]
      unfold displacedPressure
      rw [← Summable.tsum_finsetSum (fun x _ => hdisp_sum_x x), hrhs_tsum]
      refine Summable.tsum_le_tsum (fun u => ?_)
        (summable_finset_sum_real _ fun x _ => hdisp_sum_x x)
        (summable_finset_sum_real _ fun d _ => hterm_d d)
      by_cases hu : 0 < u ∧ u % 3 ≠ 2
      · simp only [if_pos hu, ← Finset.mul_sum]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_le_sum fun d _ => ?_
        dsimp only [rhsTerm]
        by_cases hex_match : ∃ x ∈ M_G, ∃ l : ℤ, displacedMatch u d (nG x) (zG x) (kG x) l
        · rcases hex_match with ⟨x₀, hx₀M, l₀, hdm₀⟩
          obtain ⟨hid1, hidN, hu_mem⟩ := hrival_mem x₀ hx₀M u d l₀ hu.1 hu.2 hdm₀
          rw [if_pos ⟨hid1, hidN⟩, if_pos hu_mem]
          refine mul_le_mul_of_nonneg_left ?_ (wRev_nonneg u)
          let dispL : ℕ → ℤ → ℝ := fun x l =>
            if displacedMatch u d (nG x) (zG x) (kG x) l then pol.p u d l else 0
          have hdispL_sum : ∀ x : ℕ, Summable (dispL x) :=
            fun x => summable_displaced_inner pol u d (nG x) (zG x) (kG x)
          change ∑ x ∈ M_G, (∑' l : ℤ, dispL x l) ≤ ∑' l : ℤ, pol.p u d l
          rw [← Summable.tsum_finsetSum (fun x _ => hdispL_sum x)]
          have hfin_l_sum : Summable (fun l : ℤ => ∑ x ∈ M_G, dispL x l) := by
            refine Finset.induction_on M_G summable_zero (fun a t ha ih => ?_)
            simp only [Finset.sum_insert ha]
            exact (hdispL_sum a).add ih
          refine Summable.tsum_le_tsum (fun l => ?_) hfin_l_sum (pol.summable_l u d)
          by_cases hex_l : ∃ x ∈ M_G, displacedMatch u d (nG x) (zG x) (kG x) l
          · rcases hex_l with ⟨x₁, hx₁M, hdm₁⟩
            rw [Finset.sum_eq_single x₁]
            · dsimp only [dispL]; rw [if_pos hdm₁]
            · intro y hyM hyx₁
              dsimp only [dispL]
              rw [if_neg (fun hdm_y => hrival_unique x₁ hx₁M y hyM hyx₁.symm u d l hdm₁ hdm_y)]
            · intro hnot; exact False.elim (hnot hx₁M)
          · rw [Finset.sum_eq_zero fun x hxM => by
              dsimp only [dispL]; exact if_neg (fun hdm => hex_l ⟨x, hxM, hdm⟩)]
            exact pol.nonneg u d l
        · have hlhs0 :
              ∑ x ∈ M_G,
                (∑' l : ℤ, if displacedMatch u d (nG x) (zG x) (kG x) l then pol.p u d l else 0) =
                  0 := by
            refine Finset.sum_eq_zero fun x hxM => ?_
            convert tsum_zero with l
            exact if_neg (fun hdm => hex_match ⟨x, hxM, l, hdm⟩)
          rw [hlhs0, mul_zero]
          split_ifs
          · exact mul_nonneg (wRev_nonneg u) (tsum_nonneg fun l => pol.nonneg u d l)
          · exact le_rfl
          · exact le_rfl
      · simp only [if_neg hu, Finset.sum_const_zero]
        refine Finset.sum_nonneg fun d _ => ?_
        dsimp only [rhsTerm]
        split_ifs
        · exact mul_nonneg (wRev_nonneg u) (tsum_nonneg fun l => pol.nonneg u d l)
        · exact le_rfl
        · exact le_rfl
    -- Assemble `∑ v ∈ F_G, wRev v` bound via `M_G`
    calc
      ∑ v ∈ F_G, wRev v
          ≤ ∑ x ∈ M_G, middleMass (GG x) := by
            have hFG_sub : ∀ v ∈ F_G, ∃ x ∈ M_G, v ∈ middleSub (GG x) := by
              intro v hv
              obtain ⟨x, hxM, hvx⟩ := hMG_cov v hv
              have hv_self := (hnG_spec v hv).2.2.1
              have hvm2 : v % 3 = 2 :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1).2.2
              exact ⟨x, hxM, hvx hv_self, hvm2⟩
            calc
              ∑ v ∈ F_G, wRev v
                  ≤ ∑ v ∈ F_G, ∑ x ∈ M_G, indW (middleSub (GG x)) v := by
                    refine Finset.sum_le_sum fun v hv => ?_
                    obtain ⟨x₀, hx₀M, hv_x₀⟩ := hFG_sub v hv
                    rw [← indW_of_mem hv_x₀]
                    exact Finset.single_le_sum (f := fun x => indW (middleSub (GG x)) v)
                      (fun x _ => indW_nonneg _ v) hx₀M
              _ = ∑ x ∈ M_G, ∑ v ∈ F_G, indW (middleSub (GG x)) v := Finset.sum_comm
              _ ≤ ∑ x ∈ M_G, middleMass (GG x) :=
                    Finset.sum_le_sum fun x _ =>
                      (summable_indW _).sum_le_tsum F_G (fun v _ => indW_nonneg _ v)
      _ ≤ ∑ x ∈ M_G,
            (a₁_param * otherMass (GG x) + g_param * displacedPressure pol (nG x) (zG x) (kG x)) :=
            Finset.sum_le_sum fun x hx => (hnG_spec x (hMG_sub hx)).2.2.2.2.2.2
      _ = a₁_param * (∑ x ∈ M_G, otherMass (GG x)) +
            g_param * (∑ x ∈ M_G, displacedPressure pol (nG x) (zG x) (kG x)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ a₁_param * otherMass (obsStarts m sched i) +
            g_param * (∑ d ∈ Finset.Icc 0 300, schedDisplacedMass pol m sched (i + d) d) := by
            refine add_le_add
              (mul_le_mul_of_nonneg_left ?_ (by unfold a₁_param; norm_num))
              (mul_le_mul_of_nonneg_left hsum_disp (by unfold g_param; norm_num))
            exact sum_mass_disjoint_le M_G (fun x => otherSub (GG x))
              (otherSub (obsStarts m sched i))
              (fun x hx _ hu => ⟨(hnG_spec x (hMG_sub hx)).2.2.2.2.2.1 hu.1, hu.2⟩)
              (fun x hx y hy hxy =>
                Set.disjoint_of_subset (fun _ h => h.1) (fun _ h => h.1) (hMG_disj x hx y hy hxy))
  rw [hfail_part]
  unfold a_param
  linarith

/-! ### 3.3 Lyapunov Shift Identity, Exponential Descent, & Collatz Conjecture Equivalence -/

/-- Displaced queue `Q_i = ∑_{d=1}^{300} ∑_{t=1}^d λ^{t - d - 1} R_{i+t, d}` (`W1705` §4 Eq. (116)). -/
noncomputable def lyapunovQ {N : ℕ} (pol : Policy) (m : ℕ) (sched : OrderedSchedule N)
    (i : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc (1 : ℕ) 300,
    ∑ t ∈ Finset.Icc (1 : ℕ) d,
      lam_param ^ ((t : ℤ) - (d : ℤ) - 1) * schedDisplacedMass pol m sched (i + t) d

/-- Lyapunov potential `F_i = H W_i + g Q_i` (`W1705` §4 Eq. (117)). -/
noncomputable def lyapunovF {N : ℕ} (pol : Policy) (m : ℕ) (sched : OrderedSchedule N)
    (i : ℕ) : ℝ :=
  H_param * mass (obsStarts m sched i) + g_param * lyapunovQ pol m sched i

lemma lyapunovQ_nonneg {N : ℕ} (pol : Policy) (m : ℕ) (sched : OrderedSchedule N) (i : ℕ) :
    0 ≤ lyapunovQ pol m sched i := by
  unfold lyapunovQ
  refine Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun t _ => ?_
  refine mul_nonneg ?_ (schedDisplacedMass_nonneg pol m sched (i + t) d)
  have hlam : (0 : ℝ) < lam_param := by unfold lam_param; norm_num
  exact zpow_nonneg (le_of_lt hlam) _

lemma H_param_pos : 0 < H_param := by
  unfold H_param B_param a_param a₁_param a₂_param g_param lam_param
  positivity

lemma lyapunovF_pos {N : ℕ} (pol : Policy) {m : ℕ} (hm : m % 2 = 1) (sched : OrderedSchedule N)
    {i : ℕ} (hi : i ≤ N) :
    0 < lyapunovF pol m sched i := by
  unfold lyapunovF
  have h1 : 0 < H_param * mass (obsStarts m sched i) :=
    mul_pos H_param_pos (obsStarts_mass_pos hm sched hi)
  have h2 : 0 ≤ g_param * lyapunovQ pol m sched i :=
    mul_nonneg (by unfold g_param; norm_num) (lyapunovQ_nonneg pol m sched i)
  linarith

lemma lyapunovQ_at_horizon {N : ℕ} (pol : Policy) (m : ℕ) (sched : OrderedSchedule N) :
    lyapunovQ pol m sched N = 0 := by
  unfold lyapunovQ
  refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun t ht => ?_
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have hzero : schedDisplacedMass pol m sched (N + t) d = 0 := by
    unfold schedDisplacedMass
    rw [if_neg (by omega)]
  rw [hzero, mul_zero]

/-- **Queue Shift Identity (`W1705` §4 Eq. (123–124))**: for every `1 ≤ i`,
`Q_{i-1} = λ Q_i + ∑_{d=1}^{300} λ^{-d} R_{i, d} - ∑_{d=1}^{300} R_{i+d, d}`. -/
theorem Q_shift_identity {N : ℕ} (pol : Policy) (m : ℕ) (sched : OrderedSchedule N)
    {i : ℕ} (hi1 : 1 ≤ i) :
    lyapunovQ pol m sched (i - 1) =
      lam_param * lyapunovQ pol m sched i +
        (∑ d ∈ Finset.Icc (1 : ℕ) 300, lam_param ^ (-(d : ℤ)) * schedDisplacedMass pol m sched i d) -
        (∑ d ∈ Finset.Icc (1 : ℕ) 300, schedDisplacedMass pol m sched (i + d) d) := by
  unfold lyapunovQ
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hlam_ne : lam_param ≠ 0 := by unfold lam_param; norm_num
  -- Split LHS `∑_{t=1}^d` at `t = 1` vs `2 ≤ t ≤ d`, and RHS `λ * ∑_{t=1}^d` at `1 ≤ t ≤ d - 1` vs `t = d`
  have hlhs_split :
      ∑ t ∈ Finset.Icc (1 : ℕ) d,
          lam_param ^ ((t : ℤ) - (d : ℤ) - 1) * schedDisplacedMass pol m sched (i - 1 + t) d =
        lam_param ^ (-(d : ℤ)) * schedDisplacedMass pol m sched i d +
          ∑ s ∈ Finset.Icc (1 : ℕ) (d - 1),
            lam_param ^ ((s : ℤ) - (d : ℤ)) * schedDisplacedMass pol m sched (i + s) d := by
    have hins : Finset.Icc (1 : ℕ) d = insert (1 : ℕ) (Finset.Icc (2 : ℕ) d) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (1 : ℕ) ∉ Finset.Icc (2 : ℕ) d := by simp only [Finset.mem_Icc]; omega
    rw [hins, Finset.sum_insert hnot]
    have h1 :
        lam_param ^ (((1 : ℕ) : ℤ) - (d : ℤ) - 1) * schedDisplacedMass pol m sched (i - 1 + 1) d =
          lam_param ^ (-(d : ℤ)) * schedDisplacedMass pol m sched i d := by
      rw [show i - 1 + 1 = i by omega]
      congr 2
      omega
    rw [h1]
    congr 1
    have himg : Finset.Icc (2 : ℕ) d = (Finset.Icc (1 : ℕ) (d - 1)).image (· + 1) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_image]
      constructor
      · intro hx; exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨s, hs, rfl⟩; omega
    rw [himg, Finset.sum_image (fun a _ b _ h => by omega)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [show i - 1 + (s + 1) = i + s by omega]
    congr 2
    push_cast
    ring
  have hrhs_split :
      lam_param *
          ∑ t ∈ Finset.Icc (1 : ℕ) d,
            lam_param ^ ((t : ℤ) - (d : ℤ) - 1) * schedDisplacedMass pol m sched (i + t) d =
        (∑ s ∈ Finset.Icc (1 : ℕ) (d - 1),
            lam_param ^ ((s : ℤ) - (d : ℤ)) * schedDisplacedMass pol m sched (i + s) d) +
          schedDisplacedMass pol m sched (i + d) d := by
    rw [Finset.mul_sum]
    have hins : Finset.Icc (1 : ℕ) d = insert d (Finset.Icc (1 : ℕ) (d - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : d ∉ Finset.Icc (1 : ℕ) (d - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hins, Finset.sum_insert hnot, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [← mul_assoc]
      congr 1
      have hpow1 : lam_param * lam_param ^ ((s : ℤ) - (d : ℤ) - 1) =
          lam_param ^ ((1 : ℤ) + ((s : ℤ) - (d : ℤ) - 1)) := by
        conv_lhs => arg 1; rw [← zpow_one lam_param]
        rw [← zpow_add₀ hlam_ne]
      rw [hpow1]
      congr 1
      ring
    · rw [← mul_assoc]
      have hpow0 : lam_param * lam_param ^ ((d : ℤ) - (d : ℤ) - 1) = 1 := by
        have h1 : lam_param * lam_param ^ ((d : ℤ) - (d : ℤ) - 1) =
            lam_param ^ ((1 : ℤ) + ((d : ℤ) - (d : ℤ) - 1)) := by
          conv_lhs => arg 1; rw [← zpow_one lam_param]
          rw [← zpow_add₀ hlam_ne]
        rw [h1]
        have : (1 : ℤ) + ((d : ℤ) - (d : ℤ) - 1) = 0 := by ring
        rw [this, zpow_zero]
      rw [hpow0, one_mul]
  rw [hlhs_split, hrhs_split]
  ring

/-- Weighted displaced sum `∑_{d=0}^{300} λ^{-d} R_{i, d} ≤ λ^{-300} D_i` (`W1705` §4 line 127). -/
lemma weighted_schedDisplacedMass_le {N : ℕ} (pol : Policy) (m : ℕ) (sched : OrderedSchedule N)
    (i : ℕ) :
    schedDisplacedMass pol m sched i 0 +
        (∑ d ∈ Finset.Icc (1 : ℕ) 300, lam_param ^ (-(d : ℤ)) * schedDisplacedMass pol m sched i d) ≤
      lam_param ^ (-300 : ℤ) * otherMass (obsStarts m sched i) := by
  have hins : Finset.Icc (0 : ℕ) 300 = insert (0 : ℕ) (Finset.Icc (1 : ℕ) 300) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : (0 : ℕ) ∉ Finset.Icc (1 : ℕ) 300 := by simp [Finset.mem_Icc]
  have hlhs_eq :
      schedDisplacedMass pol m sched i 0 +
          (∑ d ∈ Finset.Icc (1 : ℕ) 300, lam_param ^ (-(d : ℤ)) * schedDisplacedMass pol m sched i d) =
        ∑ d ∈ Finset.Icc (0 : ℕ) 300, lam_param ^ (-(d : ℤ)) * schedDisplacedMass pol m sched i d := by
    rw [hins, Finset.sum_insert hnot]
    simp
  rw [hlhs_eq]
  have hlam_pos : (0 : ℝ) < lam_param := by unfold lam_param; norm_num
  have hlam_le1 : lam_param ≤ 1 := by unfold lam_param; norm_num
  calc
    ∑ d ∈ Finset.Icc (0 : ℕ) 300, lam_param ^ (-(d : ℤ)) * schedDisplacedMass pol m sched i d
        ≤ ∑ d ∈ Finset.Icc (0 : ℕ) 300, lam_param ^ (-300 : ℤ) * schedDisplacedMass pol m sched i d := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd300 : d ≤ 300 := (Finset.mem_Icc.mp hd).2
          refine mul_le_mul_of_nonneg_right ?_ (schedDisplacedMass_nonneg pol m sched i d)
          exact zpow_le_zpow_right_of_le_one₀ hlam_pos hlam_le1 (by omega)
    _ = lam_param ^ (-300 : ℤ) * ∑ d ∈ Finset.Icc (0 : ℕ) 300, schedDisplacedMass pol m sched i d :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ lam_param ^ (-300 : ℤ) * otherMass (obsStarts m sched i) :=
          mul_le_mul_of_nonneg_left
            (sum_schedDisplacedMass_le_otherMass pol m sched i)
            (zpow_nonneg (le_of_lt hlam_pos) _)

/-- Exact rational arithmetic certificate for the three Lyapunov constant inequalities in
`W1705` `constants()` (lines 248–250):
`λ H > a + η + g λ^{-300}` and `P / B + g λ^{-300} / H < 2.9`! -/
lemma lyapunov_constants_bounds :
    a_param + η_param + g_param * lam_param ^ (-300 : ℤ) < lam_param * H_param ∧
      P_param / B_param + (g_param * lam_param ^ (-300 : ℤ)) / H_param < cap_param := by
  have hq :
      let B : ℚ := 303 / 1000
      let P : ℚ := 4 / 5
      let a : ℚ := 5 / 1000 + 31 / 100
      let g : ℚ := 8 / 100
      let eta : ℚ := 5 / 1000
      let lam : ℚ := 999 / 1000
      let inv_lam300 : ℚ := (1000 / 999 : ℚ) ^ (300 : ℕ)
      let H : ℚ := B * (1 + a + g * inv_lam300)
      a + eta + g * inv_lam300 < lam * H ∧
        P / B + (g * inv_lam300) / H < (29 / 10 : ℚ) := by
    decide +kernel
  have hzpow : lam_param ^ (-300 : ℤ) = ((1000 / 999 : ℝ) ^ (300 : ℕ)) := by
    unfold lam_param
    norm_num
    rw [← inv_pow]
    norm_num
  have h1 : (((5 / 1000 + 31 / 100 : ℚ) + 5 / 1000 +
      (8 / 100) * (1000 / 999 : ℚ) ^ (300 : ℕ) : ℚ) : ℝ) <
      (((999 / 1000 : ℚ) * ((303 / 1000 : ℚ) *
        (1 + (5 / 1000 + 31 / 100) + (8 / 100) * (1000 / 999 : ℚ) ^ (300 : ℕ))) : ℚ) : ℝ) :=
    Rat.cast_lt.mpr hq.1
  have h2 : ((((4 / 5 : ℚ) / (303 / 1000) +
      ((8 / 100) * (1000 / 999 : ℚ) ^ (300 : ℕ)) /
        ((303 / 1000 : ℚ) * (1 + (5 / 1000 + 31 / 100) +
          (8 / 100) * (1000 / 999 : ℚ) ^ (300 : ℕ))) : ℚ)) : ℝ) <
      (((29 / 10 : ℚ)) : ℝ) :=
    Rat.cast_lt.mpr hq.2
  unfold H_param B_param P_param a_param a₁_param a₂_param g_param η_param cap_param
  rw [hzpow]
  unfold lam_param
  push_cast at h1 h2
  exact ⟨h1, h2⟩

/-- **Non-Passing Lyapunov Contraction (`W1705` §4 line 127)**: if `m` is odd,
`syracuse^[N] m ≥ 7`, `1 ≤ i ≤ N`, and `¬ PositionPasses pol m sched i`, then
`F_{i-1} < 0.999 * F_i`! -/
theorem F_step_lt_lam_of_not_passes {N : ℕ} (pol : Policy) {m : ℕ} (hm : m % 2 = 1)
    (sched : OrderedSchedule N) {i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ N)
    (hy : 7 ≤ syracuse^[N] m) (hnot : ¬ PositionPasses pol m sched i) :
    lyapunovF pol m sched (i - 1) < lam_param * lyapunovF pol m sched i := by
  have hsand := (obsStarts_middle_sandwich hm sched hi1 hiN hy).1
  have hrem := nonpassing_removal_inequality pol hm sched hi1 hiN hnot
  have hQ := Q_shift_identity pol m sched hi1
  have hw_disp := weighted_schedDisplacedMass_le pol m sched i
  have hW_split := mass_eq_middleMass_add_otherMass (obsStarts m sched i)
  have hWi_pos : 0 < mass (obsStarts m sched i) := obsStarts_mass_pos hm sched hiN
  have hc_lt := lyapunov_constants_bounds.1
  -- Double-`D_i` cancellation (`W1705` §4 line 127):
  -- `H W_{i-1} = B W_{i-1} + (a + g λ^{-300}) B W_{i-1} < M_i + (a + g λ^{-300}) M_i`
  have hpos_coeff : 0 < 1 + a_param + g_param * lam_param ^ (-300 : ℤ) := by
    unfold a_param a₁_param a₂_param g_param lam_param
    positivity
  have hHW_lt :
      H_param * mass (obsStarts m sched (i - 1)) <
        (1 + a_param + g_param * lam_param ^ (-300 : ℤ)) * middleMass (obsStarts m sched i) := by
    unfold H_param
    nlinarith
  have hins0 : Finset.Icc (0 : ℕ) 300 = insert (0 : ℕ) (Finset.Icc (1 : ℕ) 300) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot0 : (0 : ℕ) ∉ Finset.Icc (1 : ℕ) 300 := by simp [Finset.mem_Icc]
  have hR_split :
      ∑ d ∈ Finset.Icc (0 : ℕ) 300, schedDisplacedMass pol m sched (i + d) d =
        schedDisplacedMass pol m sched i 0 +
          ∑ d ∈ Finset.Icc (1 : ℕ) 300, schedDisplacedMass pol m sched (i + d) d := by
    rw [hins0, Finset.sum_insert hnot0, add_zero]
  have hg_pos : (0 : ℝ) < g_param := by unfold g_param; norm_num
  have hF_le :
      lyapunovF pol m sched (i - 1) ≤
        (a_param + η_param + g_param * lam_param ^ (-300 : ℤ)) * mass (obsStarts m sched i) +
          g_param * (lam_param * lyapunovQ pol m sched i) := by
    unfold lyapunovF
    rw [hQ]
    rw [hR_split] at hrem
    have hHM :
        H_param * mass (obsStarts m sched (i - 1)) <
          middleMass (obsStarts m sched i) +
            (a_param + g_param * lam_param ^ (-300 : ℤ)) * middleMass (obsStarts m sched i) := by
      linarith
    have hg_w :
        g_param * (schedDisplacedMass pol m sched i 0 +
            ∑ d ∈ Finset.Icc (1 : ℕ) 300, lam_param ^ (-(d : ℤ)) * schedDisplacedMass pol m sched i d) ≤
          g_param * (lam_param ^ (-300 : ℤ) * otherMass (obsStarts m sched i)) :=
      mul_le_mul_of_nonneg_left hw_disp (le_of_lt hg_pos)
    have hdist :
        (a_param + η_param + g_param * lam_param ^ (-300 : ℤ)) * mass (obsStarts m sched i) =
          η_param * mass (obsStarts m sched i) +
            a_param * otherMass (obsStarts m sched i) +
            g_param * (lam_param ^ (-300 : ℤ) * otherMass (obsStarts m sched i)) +
            (a_param + g_param * lam_param ^ (-300 : ℤ)) * middleMass (obsStarts m sched i) := by
      conv_lhs =>
        rw [show a_param + η_param + g_param * lam_param ^ (-300 : ℤ) =
          η_param + (a_param + g_param * lam_param ^ (-300 : ℤ)) by ring, add_mul]
        arg 2; rw [hW_split]
      ring
    have hg_Q_dist :
        g_param * (lam_param * lyapunovQ pol m sched i +
            (∑ d ∈ Finset.Icc (1 : ℕ) 300, lam_param ^ (-(d : ℤ)) * schedDisplacedMass pol m sched i d) -
            (∑ d ∈ Finset.Icc (1 : ℕ) 300, schedDisplacedMass pol m sched (i + d) d)) =
          g_param * (lam_param * lyapunovQ pol m sched i) +
            g_param * (∑ d ∈ Finset.Icc (1 : ℕ) 300, lam_param ^ (-(d : ℤ)) * schedDisplacedMass pol m sched i d) -
            g_param * (∑ d ∈ Finset.Icc (1 : ℕ) 300, schedDisplacedMass pol m sched (i + d) d) := by
      ring
    have hg_rem_dist :
        g_param * (schedDisplacedMass pol m sched i 0 +
            ∑ d ∈ Finset.Icc (1 : ℕ) 300, schedDisplacedMass pol m sched (i + d) d) =
          g_param * schedDisplacedMass pol m sched i 0 +
            g_param * ∑ d ∈ Finset.Icc (1 : ℕ) 300, schedDisplacedMass pol m sched (i + d) d := by
      ring
    linarith
  unfold lyapunovF
  have hQ_nn := lyapunovQ_nonneg pol m sched i
  nlinarith

/-- **Universal One-Step Lyapunov Cap (`W1705` §4 line 127)**: if `m` is odd,
`syracuse^[N] m ≥ 7`, and `1 ≤ i ≤ N`, then `F_{i-1} < 2.9 * F_i`! -/
theorem F_step_lt_cap {N : ℕ} (pol : Policy) {m : ℕ} (hm : m % 2 = 1)
    (sched : OrderedSchedule N) {i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ N)
    (hy : 7 ≤ syracuse^[N] m) :
    lyapunovF pol m sched (i - 1) < cap_param * lyapunovF pol m sched i := by
  obtain ⟨hsand_l, hsand_u⟩ := obsStarts_middle_sandwich hm sched hi1 hiN hy
  have hQ := Q_shift_identity pol m sched hi1
  have hw_disp := weighted_schedDisplacedMass_le pol m sched i
  have hW_split := mass_eq_middleMass_add_otherMass (obsStarts m sched i)
  have hH_pos := H_param_pos
  have hB_pos : (0 : ℝ) < B_param := by unfold B_param; norm_num
  have hg_pos : (0 : ℝ) < g_param := by unfold g_param; norm_num
  have hc_cap := lyapunov_constants_bounds.2
  have hFi_pos := lyapunovF_pos pol hm sched hiN
  -- `W_{i-1} < (P / B) W_i`, so `H W_{i-1} < (P / B) * (H W_i)`
  have hW_ratio : B_param * mass (obsStarts m sched (i - 1)) < P_param * mass (obsStarts m sched i) :=
    lt_of_lt_of_le hsand_l hsand_u
  have hHW_step :
      H_param * mass (obsStarts m sched (i - 1)) <
        (P_param / B_param) * (H_param * mass (obsStarts m sched i)) := by
    have hdiv : mass (obsStarts m sched (i - 1)) < (P_param / B_param) * mass (obsStarts m sched i) := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hB_pos]
      linarith
    nlinarith
  -- `Q_{i-1} ≤ λ Q_i + λ^{-300} W_i` since `R_{i,0} ≥ 0`, `R_{i+d,d} ≥ 0`, `D_i ≤ W_i`
  have hR0_nn : 0 ≤ schedDisplacedMass pol m sched i 0 := schedDisplacedMass_nonneg pol m sched i 0
  have hR_tail_nn : 0 ≤ ∑ d ∈ Finset.Icc (1 : ℕ) 300, schedDisplacedMass pol m sched (i + d) d :=
    Finset.sum_nonneg fun d _ => schedDisplacedMass_nonneg pol m sched (i + d) d
  have hD_le_W : otherMass (obsStarts m sched i) ≤ mass (obsStarts m sched i) := by
    linarith [middleMass_nonneg (obsStarts m sched i)]
  have hlam300_pos : (0 : ℝ) < lam_param ^ (-300 : ℤ) := by
    unfold lam_param; positivity
  have hQ_step :
      lyapunovQ pol m sched (i - 1) ≤
        lam_param * lyapunovQ pol m sched i +
          lam_param ^ (-300 : ℤ) * mass (obsStarts m sched i) := by
    have h1 :
        ∑ d ∈ Finset.Icc (1 : ℕ) 300, lam_param ^ (-(d : ℤ)) * schedDisplacedMass pol m sched i d ≤
          lam_param ^ (-300 : ℤ) * mass (obsStarts m sched i) := by
      have h2 :
          lam_param ^ (-300 : ℤ) * otherMass (obsStarts m sched i) ≤
            lam_param ^ (-300 : ℤ) * mass (obsStarts m sched i) :=
        mul_le_mul_of_nonneg_left hD_le_W (le_of_lt hlam300_pos)
      linarith
    linarith
  let c := P_param / B_param + (g_param * lam_param ^ (-300 : ℤ)) / H_param
  have hlam_le_c : lam_param ≤ c := by
    dsimp only [c]
    have hPB : (1 : ℝ) ≤ P_param / B_param := by unfold P_param B_param; norm_num
    have hpos_term : 0 ≤ (g_param * lam_param ^ (-300 : ℤ)) / H_param := by positivity
    have hlam_le1 : lam_param ≤ 1 := by unfold lam_param; norm_num
    linarith
  have hQ_nn := lyapunovQ_nonneg pol m sched i
  have hF_lt_c : lyapunovF pol m sched (i - 1) < c * lyapunovF pol m sched i := by
    unfold lyapunovF
    have hg_Q :
        g_param * lyapunovQ pol m sched (i - 1) ≤
          g_param * (lam_param * lyapunovQ pol m sched i) +
            g_param * (lam_param ^ (-300 : ℤ) * mass (obsStarts m sched i)) := by
      have := mul_le_mul_of_nonneg_left hQ_step (le_of_lt hg_pos)
      linarith
    have hlam_Q :
        g_param * (lam_param * lyapunovQ pol m sched i) ≤
          c * (g_param * lyapunovQ pol m sched i) := by
      have h1 : lam_param * (g_param * lyapunovQ pol m sched i) ≤
          c * (g_param * lyapunovQ pol m sched i) :=
        mul_le_mul_of_nonneg_right hlam_le_c (mul_nonneg (le_of_lt hg_pos) hQ_nn)
      linarith
    have hcancel :
        ((g_param * lam_param ^ (-300 : ℤ)) / H_param) * (H_param * mass (obsStarts m sched i)) =
          g_param * (lam_param ^ (-300 : ℤ) * mass (obsStarts m sched i)) := by
      field_simp [ne_of_gt hH_pos]
    have hc_dist :
        c * (H_param * mass (obsStarts m sched i) + g_param * lyapunovQ pol m sched i) =
          (P_param / B_param) * (H_param * mass (obsStarts m sched i)) +
            ((g_param * lam_param ^ (-300 : ℤ)) / H_param) * (H_param * mass (obsStarts m sched i)) +
            c * (g_param * lyapunovQ pol m sched i) := by
      dsimp only [c]; ring
    linarith
  exact lt_trans hF_lt_c (mul_lt_mul_of_pos_right hc_cap hFi_pos)

/-- Count `s_i` of passing positions strictly after `i` (`i < r ≤ N`, `W1705` §4 line 129). -/
noncomputable def suffixScore {N : ℕ} (pol : Policy) (m : ℕ) (sched : OrderedSchedule N)
    (i : ℕ) : ℕ :=
  ((Finset.Icc (i + 1) N).filter (PositionPasses pol m sched)).card

lemma suffixScore_zero_eq_orderedScore {N : ℕ} (pol : Policy) (m : ℕ) (sched : OrderedSchedule N) :
    suffixScore pol m sched 0 = orderedScore pol m sched := rfl

lemma suffixScore_le_orderedScore {N : ℕ} (pol : Policy) (m : ℕ) (sched : OrderedSchedule N)
    (i : ℕ) :
    suffixScore pol m sched i ≤ orderedScore pol m sched := by
  unfold suffixScore orderedScore
  refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
  intro r hr
  rw [Finset.mem_Icc] at hr ⊢
  omega

/-- **Lyapunov Ratio Bound (`W1705` §4 Eq. (131–133))**: if `m` is odd and `y = syracuse^[N] m ≥ 7`,
then for every `0 ≤ i ≤ N`, with `s_i = suffixScore pol m sched i`:
`y^2 * ∑'_{t ∈ U_i, t odd} t^{-2} ≤ F_i / F_N ≤ 0.999^(N - i - s_i) * 2.9^(s_i)`. -/
theorem lyapunov_ratio_bound {N : ℕ} (pol : Policy) {m : ℕ} (hm : m % 2 = 1)
    (sched : OrderedSchedule N) (hy : 7 ≤ syracuse^[N] m) {i : ℕ} (hiN : i ≤ N) :
    let y := syracuse^[N] m
    let s := suffixScore pol m sched i
    (y : ℝ) ^ 2 *
        (∑' t : ℕ, if t % 2 = 1 ∧ t ∈ obsStarts m sched i then wRev t else 0) ≤
      lyapunovF pol m sched i / lyapunovF pol m sched N ∧
    lyapunovF pol m sched i / lyapunovF pol m sched N ≤
      lam_param ^ (N - i - s) * cap_param ^ s := by
  intro y s
  have hy_odd : y % 2 = 1 := iterate_syracuse_mod_two hm N
  have hy_pos : 0 < y := by omega
  -- Evaluate `F_N = H * (4 / 3) * wRev y`
  have hU_N : obsStarts m sched N = dyadicFamily y := by
    ext u
    simp [obsStarts, dyadicFamily, sched.j_end, y]
  have hFN_eq : lyapunovF pol m sched N = H_param * ((4 / 3 : ℝ) * wRev y) := by
    unfold lyapunovF
    rw [lyapunovQ_at_horizon, mul_zero, add_zero, hU_N, (dyadicFamily_masses hy_odd).1]
  have hFN_pos : 0 < lyapunovF pol m sched N := lyapunovF_pos pol hm sched le_rfl
  constructor
  · -- Lower side: `y^2 * ∑'_{t odd, t ∈ U_i} wRev t = (3 / 4) * mass U_i / wRev y ≤ F_i / F_N`
    let Pi : ℕ → Prop := fun t => syracuse^[sched.j i - i] t = syracuse^[sched.j i] m
    have hdecomp := oddPart_set_masses Pi
    have hsum_odd :
        (∑' t : ℕ, if t % 2 = 1 ∧ t ∈ obsStarts m sched i then wRev t else 0) =
          (3 / 4 : ℝ) * mass (obsStarts m sched i) := by
      have hterm :
          (fun t : ℕ => if t % 2 = 1 ∧ t ∈ obsStarts m sched i then wRev t else 0) =
            fun t : ℕ => (3 / 4 : ℝ) * (if t % 2 = 1 ∧ Pi t then (4 / 3 : ℝ) * wRev t else 0) := by
        ext t
        by_cases ht : t % 2 = 1
        · have ht_pos : 0 < t := by omega
          have hmem_iff : t ∈ obsStarts m sched i ↔ Pi t := by
            simp [obsStarts, Pi, ht_pos, oddPart_of_odd ht]
          by_cases hP : Pi t
          · rw [if_pos ⟨ht, hmem_iff.mpr hP⟩, if_pos ⟨ht, hP⟩]; ring
          · rw [if_neg (by tauto), if_neg (by tauto)]; ring
        · simp [ht]
      have hmass_eq :
          (∑' t : ℕ, if t % 2 = 1 ∧ Pi t then (4 / 3 : ℝ) * wRev t else 0) =
            mass (obsStarts m sched i) := by
        rw [show obsStarts m sched i = {u : ℕ | 0 < u ∧ Pi (oddPart u)} from rfl]
        convert hdecomp.2.1.symm
      rw [hterm, tsum_mul_left, hmass_eq]
    rw [hsum_odd, le_div_iff₀ hFN_pos, hFN_eq]
    have hwy : (y : ℝ) ^ 2 * wRev y = 1 := by
      rw [wRev_of_pos hy_pos]
      exact mul_inv_cancel₀ (by positivity)
    have hprod_eq :
        (y : ℝ) ^ 2 * ((3 / 4 : ℝ) * mass (obsStarts m sched i)) *
            (H_param * ((4 / 3 : ℝ) * wRev y)) =
          H_param * mass (obsStarts m sched i) * ((y : ℝ) ^ 2 * wRev y) := by
      ring
    rw [hprod_eq, hwy, mul_one]
    unfold lyapunovF
    have hQ_nn : 0 ≤ g_param * lyapunovQ pol m sched i :=
      mul_nonneg (by unfold g_param; norm_num) (lyapunovQ_nonneg pol m sched i)
    linarith
  · -- Upper side: induction on `d = N - i` (`i = N - d`)
    rw [div_le_iff₀ hFN_pos]
    suffices hind : ∀ d ≤ N,
        let idx := N - d
        let sd := suffixScore pol m sched idx
        lyapunovF pol m sched idx ≤
          lam_param ^ (d - sd) * cap_param ^ sd * lyapunovF pol m sched N by
      have h := hind (N - i) (by omega)
      have hidx : N - (N - i) = i := by omega
      dsimp only at h
      rw [hidx] at h
      exact h
    intro d
    induction d with
    | zero =>
      intro _
      have hs0 : suffixScore pol m sched N = 0 := by
        unfold suffixScore
        have hempty : Finset.Icc (N + 1) N = ∅ := by
          ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [hempty]
        simp
      simp [hs0]
    | succ d ih =>
      intro hd1
      have hprev := ih (by omega)
      dsimp only at hprev ⊢
      let cur := N - d
      have hcur1 : 1 ≤ cur := by omega
      have hcurN : cur ≤ N := by omega
      have hprev_idx : N - (d + 1) = cur - 1 := by omega
      rw [hprev_idx]
      -- Compare `suffixScore (cur - 1)` with `suffixScore cur`
      have hIcc_split : Finset.Icc cur N = insert cur (Finset.Icc (cur + 1) N) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hcur_not : cur ∉ Finset.Icc (cur + 1) N := by simp only [Finset.mem_Icc]; omega
      have hsub_plus1 : cur - 1 + 1 = cur := by omega
      have hsd_le : suffixScore pol m sched cur ≤ d := by
        unfold suffixScore
        calc
          ((Finset.Icc (cur + 1) N).filter (PositionPasses pol m sched)).card
              ≤ (Finset.Icc (cur + 1) N).card := Finset.card_filter_le _ _
          _ = d := by rw [Nat.card_Icc]; omega
      by_cases hpass : PositionPasses pol m sched cur
      · have hs_step : suffixScore pol m sched (cur - 1) = suffixScore pol m sched cur + 1 := by
          unfold suffixScore
          rw [hsub_plus1, hIcc_split, Finset.filter_insert, if_pos hpass,
            Finset.card_insert_of_notMem (by simp [hcur_not])]
        rw [hs_step, show d + 1 - (suffixScore pol m sched cur + 1) = d - suffixScore pol m sched cur by omega]
        have hstep := F_step_lt_cap pol hm sched hcur1 hcurN hy
        have hcap_pos : (0 : ℝ) < cap_param := by unfold cap_param; norm_num
        calc
          lyapunovF pol m sched (cur - 1)
              ≤ cap_param * lyapunovF pol m sched cur := le_of_lt hstep
          _ ≤ cap_param *
                (lam_param ^ (d - suffixScore pol m sched cur) *
                  cap_param ^ suffixScore pol m sched cur * lyapunovF pol m sched N) :=
                mul_le_mul_of_nonneg_left hprev (le_of_lt hcap_pos)
          _ = lam_param ^ (d - suffixScore pol m sched cur) *
                cap_param ^ (suffixScore pol m sched cur + 1) * lyapunovF pol m sched N := by
                rw [pow_succ]; ring
      · have hs_step : suffixScore pol m sched (cur - 1) = suffixScore pol m sched cur := by
          unfold suffixScore
          rw [hsub_plus1, hIcc_split, Finset.filter_insert, if_neg hpass]
        rw [hs_step,
          show d + 1 - suffixScore pol m sched cur = (d - suffixScore pol m sched cur) + 1 by omega]
        have hstep := F_step_lt_lam_of_not_passes pol hm sched hcur1 hcurN hy hpass
        have hlam_pos : (0 : ℝ) < lam_param := by unfold lam_param; norm_num
        calc
          lyapunovF pol m sched (cur - 1)
              ≤ lam_param * lyapunovF pol m sched cur := le_of_lt hstep
          _ ≤ lam_param *
                (lam_param ^ (d - suffixScore pol m sched cur) *
                  cap_param ^ suffixScore pol m sched cur * lyapunovF pol m sched N) :=
                mul_le_mul_of_nonneg_left hprev (le_of_lt hlam_pos)
          _ = lam_param ^ ((d - suffixScore pol m sched cur) + 1) *
                cap_param ^ suffixScore pol m sched cur * lyapunovF pol m sched N := by
                rw [pow_succ]; ring

/-- **Wave-10 Pure-Rational Taylor Certificate Closing the §4 Micro-Gap**:
`∑_{k=0}^{10} (1066 / 1000)^k / k! > 2900 / 999 = 2.9 / 0.999` in exact `ℚ` (`decide +kernel`),
certifying `cap_param / lam_param < Real.exp (1066 / 1000)` directly without any `5 × 10^{-7}`
gap between `ln(2.9) < 1.065` and `-ln(0.999) = 0.0010005...`! -/
theorem exp_1066_gt_2900_div_999 :
    (2900 / 999 : ℚ) <
      ∑ k ∈ Finset.range 11, (1066 / 1000 : ℚ) ^ k / (Nat.factorial k : ℚ) ∧
    cap_param / lam_param < Real.exp (1066 / 1000 : ℝ) ∧
    lam_param < Real.exp (-(1 / 1000 : ℝ)) := by
  have hrat :
      (2900 / 999 : ℚ) <
        ∑ k ∈ Finset.range 11, (1066 / 1000 : ℚ) ^ k / (Nat.factorial k : ℚ) := by
    decide +kernel
  have hcast :
      (((2900 / 999 : ℚ)) : ℝ) <
        (((∑ k ∈ Finset.range 11, (1066 / 1000 : ℚ) ^ k / (Nat.factorial k : ℚ) : ℚ)) : ℝ) :=
    Rat.cast_lt.mpr hrat
  push_cast at hcast
  have hsum_le :
      (∑ k ∈ Finset.range 11, (1066 / 1000 : ℝ) ^ k / (Nat.factorial k : ℝ)) ≤
        Real.exp (1066 / 1000 : ℝ) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 11
  have hcap_div : cap_param / lam_param = (2900 / 999 : ℝ) := by
    unfold cap_param lam_param
    norm_num
  have hlam_exp : lam_param < Real.exp (-(1 / 1000 : ℝ)) := by
    have h1 := Real.one_sub_lt_exp_neg (x := (1 / 1000 : ℝ)) (by norm_num)
    unfold lam_param
    linarith
  exact ⟨hrat, by linarith, hlam_exp⟩

/-- **Low Ordered Score Forces Exponential Descent (`W1705` §1 line 11 & §4 Eq. (139–140))**:
for any odd start `m` (`m ≥ 7` or any odd `m`), any `N ≥ 1`, any policy `pol`, and any
`sched : OrderedSchedule N` with `2000 * orderedScore pol m sched ≤ N`, the endpoint
`y = syracuse^[N] m` either satisfies `y = 1 ∨ y = 5`, or satisfies **both**
`(y : ℝ) / m < Real.exp (-(N : ℝ) / 4300)` **and**
`(y : ℝ) / t < Real.exp (-(N : ℝ) / 31000)` for every `i` with `10 * i ≤ 4 * N` and every odd
`t ∈ obsStarts m sched i`! -/
theorem low_orderedScore_exponential_descent {N : ℕ} (pol : Policy) {m : ℕ}
    (hm : m % 2 = 1) (hN : 1 ≤ N) (sched : OrderedSchedule N)
    (hscore : 2000 * orderedScore pol m sched ≤ N) :
    let y := syracuse^[N] m
    (y = 1 ∨ y = 5) ∨
      ((y : ℝ) / (m : ℝ) < Real.exp (-(N : ℝ) / 4300) ∧
        ∀ i : ℕ, 10 * i ≤ 4 * N →
          ∀ t : ℕ, t % 2 = 1 → t ∈ obsStarts m sched i →
            (y : ℝ) / (t : ℝ) < Real.exp (-(N : ℝ) / 31000)) := by
  intro y
  have hy_odd : y % 2 = 1 := iterate_syracuse_mod_two hm N
  have hy_not3 : y % 3 ≠ 0 := iterate_syracuse_mod_three_ne_zero m hN
  by_cases hy7 : y < 7
  · left
    omega
  · right
    replace hy7 : 7 ≤ y := by omega
    obtain ⟨_, hcap_exp, hlam_exp⟩ := exp_1066_gt_2900_div_999
    -- Helper: for any `i` with `10 * i ≤ 4 * N` and any odd `t ∈ U_i`,
    -- `(y / t)^2 < lam^(N - i) * exp(1.066 * s_i) < exp(-(N - i)/1000 + 1.066 * s_i)`
    have hcore :
        ∀ (i : ℕ) (hi_4 : 10 * i ≤ 4 * N) {t : ℕ}, t % 2 = 1 → t ∈ obsStarts m sched i →
          ((y : ℝ) / (t : ℝ)) ^ 2 <
            Real.exp (-((N - i : ℕ) : ℝ) / 1000 +
              (1066 / 1000 : ℝ) * (orderedScore pol m sched : ℝ)) := by
      intro i hi_4 t ht_odd htU
      have hiN : i ≤ N := by omega
      have hNi_pos : 1 ≤ N - i := by omega
      have ht_pos : 0 < t := by omega
      have hlyap := lyapunov_ratio_bound pol hm sched hy7 hiN
      let s := suffixScore pol m sched i
      have hs_le_score : s ≤ orderedScore pol m sched := suffixScore_le_orderedScore pol m sched i
      have hs_le_Ni : s ≤ N - i := by
        dsimp only [s]
        unfold suffixScore
        calc
          ((Finset.Icc (i + 1) N).filter (PositionPasses pol m sched)).card
              ≤ (Finset.Icc (i + 1) N).card := Finset.card_filter_le _ _
          _ = N - i := by rw [Nat.card_Icc]; omega
      -- Single term `wRev t ≤ ∑'_{t' odd, t' ∈ U_i} wRev t'`
      have hsingle_le :
          wRev t ≤ ∑' t' : ℕ, if t' % 2 = 1 ∧ t' ∈ obsStarts m sched i then wRev t' else 0 := by
        have hsum_s :
            Summable (fun t' : ℕ => if t' % 2 = 1 ∧ t' ∈ obsStarts m sched i then wRev t' else 0) :=
          Summable.of_nonneg_of_le
            (fun t' => by split_ifs <;> [exact wRev_nonneg t'; exact le_rfl])
            (fun t' => by split_ifs <;> [exact le_rfl; exact wRev_nonneg t'])
            summable_wRev
        have h1 :
            ∑ t' ∈ ({t} : Finset ℕ),
                (if t' % 2 = 1 ∧ t' ∈ obsStarts m sched i then wRev t' else 0) = wRev t := by
          simp [ht_odd, htU]
        rw [← h1]
        exact hsum_s.sum_le_tsum _ (fun t' _ => by split_ifs <;> [exact wRev_nonneg t'; exact le_rfl])
      have hsq_le :
          ((y : ℝ) / (t : ℝ)) ^ 2 ≤ lam_param ^ (N - i - s) * cap_param ^ s := by
        have hyt : ((y : ℝ) / (t : ℝ)) ^ 2 = (y : ℝ) ^ 2 * wRev t := by
          rw [wRev_of_pos ht_pos, div_pow, div_eq_mul_inv]
        rw [hyt]
        exact le_trans (mul_le_mul_of_nonneg_left hsingle_le (by positivity))
          (le_trans hlyap.1 hlyap.2)
      -- Rewrite `lam^(N - i - s) * cap^s = lam^(N - i) * (cap / lam)^s`
      have hlam_pos : (0 : ℝ) < lam_param := by unfold lam_param; norm_num
      have hprod_rewrite :
          lam_param ^ (N - i - s) * cap_param ^ s =
            lam_param ^ (N - i) * (cap_param / lam_param) ^ s := by
        have hpow_split : lam_param ^ (N - i) = lam_param ^ (N - i - s) * lam_param ^ s := by
          rw [← pow_add, show N - i - s + s = N - i by omega]
        rw [hpow_split, div_pow]
        have hne : lam_param ^ s ≠ 0 := pow_ne_zero s (ne_of_gt hlam_pos)
        field_simp [hne]
      rw [hprod_rewrite] at hsq_le
      have hlam_pow_lt :
          lam_param ^ (N - i) < (Real.exp (-(1 / 1000 : ℝ))) ^ (N - i) :=
        pow_lt_pow_left₀ hlam_exp (le_of_lt hlam_pos) (by omega : N - i ≠ 0)
      have hratio_pow_le :
          (cap_param / lam_param) ^ s ≤ (Real.exp (1066 / 1000 : ℝ)) ^ s :=
        pow_le_pow_left₀ (by unfold cap_param lam_param; positivity) (le_of_lt hcap_exp) s
      have hstrict :
          lam_param ^ (N - i) * (cap_param / lam_param) ^ s <
            (Real.exp (-(1 / 1000 : ℝ))) ^ (N - i) * (Real.exp (1066 / 1000 : ℝ)) ^ s := by
        calc
          lam_param ^ (N - i) * (cap_param / lam_param) ^ s
              ≤ lam_param ^ (N - i) * (Real.exp (1066 / 1000 : ℝ)) ^ s :=
                mul_le_mul_of_nonneg_left hratio_pow_le (pow_nonneg (le_of_lt hlam_pos) _)
          _ < (Real.exp (-(1 / 1000 : ℝ))) ^ (N - i) * (Real.exp (1066 / 1000 : ℝ)) ^ s :=
                mul_lt_mul_of_pos_right hlam_pow_lt (by positivity)
      have hexp_combine :
          (Real.exp (-(1 / 1000 : ℝ))) ^ (N - i) * (Real.exp (1066 / 1000 : ℝ)) ^ s =
            Real.exp (-((N - i : ℕ) : ℝ) / 1000 + (1066 / 1000 : ℝ) * (s : ℝ)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring
      have hexp_mono :
          Real.exp (-((N - i : ℕ) : ℝ) / 1000 + (1066 / 1000 : ℝ) * (s : ℝ)) ≤
            Real.exp (-((N - i : ℕ) : ℝ) / 1000 +
              (1066 / 1000 : ℝ) * (orderedScore pol m sched : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hs_cast : (s : ℝ) ≤ (orderedScore pol m sched : ℝ) := by exact_mod_cast hs_le_score
        linarith
      exact lt_of_le_of_lt hsq_le (lt_of_lt_of_le (by rwa [hexp_combine] at hstrict) hexp_mono)
    have hscore_real : (2000 : ℝ) * (orderedScore pol m sched : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hscore
    have hN_pos_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    refine ⟨?_, ?_⟩
    · -- `i = 0`, `t = m ∈ U_0`: `(y / m) < exp(-N / 4300)`
      have hm_in_U0 : m ∈ obsStarts m sched 0 := by
        refine ⟨by omega, ?_⟩
        rw [oddPart_of_odd hm, sched.j_zero]
      have hsq0 := hcore 0 (by omega) hm hm_in_U0
      rw [Nat.sub_zero] at hsq0
      have hexp_4300 :
          Real.exp (-(N : ℝ) / 1000 + (1066 / 1000 : ℝ) * (orderedScore pol m sched : ℝ)) <
            (Real.exp (-(N : ℝ) / 4300)) ^ 2 := by
        rw [← Real.exp_nat_mul]
        refine Real.exp_lt_exp.mpr ?_
        push_cast
        linarith
      have hsq_lt := lt_trans hsq0 hexp_4300
      by_contra hge
      replace hge : Real.exp (-(N : ℝ) / 4300) ≤ (y : ℝ) / (m : ℝ) := le_of_not_gt hge
      have hexp_nn : 0 ≤ Real.exp (-(N : ℝ) / 4300) := le_of_lt (Real.exp_pos _)
      nlinarith
    · -- General `10 * i ≤ 4 * N` and odd `t ∈ U_i`: `(y / t) < exp(-N / 31000)`
      intro i hi_4 t ht_odd htU
      have hiN : i ≤ N := by omega
      have hsq_i := hcore i hi_4 ht_odd htU
      have hNi_cast : ((N - i : ℕ) : ℝ) = (N : ℝ) - (i : ℝ) := Nat.cast_sub hiN
      have hi_4_r : (10 : ℝ) * (i : ℝ) ≤ (4 : ℝ) * (N : ℝ) := by exact_mod_cast hi_4
      have hexp_31000 :
          Real.exp (-((N - i : ℕ) : ℝ) / 1000 +
              (1066 / 1000 : ℝ) * (orderedScore pol m sched : ℝ)) <
            (Real.exp (-(N : ℝ) / 31000)) ^ 2 := by
        rw [← Real.exp_nat_mul]
        refine Real.exp_lt_exp.mpr ?_
        rw [hNi_cast]
        push_cast
        linarith
      have hsq_lt := lt_trans hsq_i hexp_31000
      by_contra hge
      replace hge : Real.exp (-(N : ℝ) / 31000) ≤ (y : ℝ) / (t : ℝ) := le_of_not_gt hge
      have hexp_nn : 0 ≤ Real.exp (-(N : ℝ) / 31000) := le_of_lt (Real.exp_pos _)
      nlinarith

/-- Relationship between standard Collatz map `T` and `syracuse` on odd integers:
`T^[1 + stepVal t] t = syracuse t`, and for odd `m`, `ReachesOne m ↔ ∃ N ≥ 1, syracuse^[N] m = 1`. -/
lemma reachesOne_iff_exists_syracuse_eq_one {m : ℕ} (hm : m % 2 = 1) :
    ReachesOne m ↔ ∃ N : ℕ, 1 ≤ N ∧ syracuse^[N] m = 1 := by
  have hT_halving : ∀ (x e : ℕ), T^[e] (2 ^ e * x) = x := by
    intro x e
    induction e with
    | zero => simp
    | succ e ih =>
      have h1 : T (2 ^ (e + 1) * x) = 2 ^ e * x := by
        unfold T
        have hev : (2 ^ (e + 1) * x) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
        rw [if_pos hev, pow_succ', mul_assoc, Nat.mul_div_right _ (by decide)]
      rw [Function.iterate_succ_apply, h1, ih]
  have hT_within : ∀ {t : ℕ}, t % 2 = 1 →
      (T^[1 + stepVal t] t = syracuse t) ∧
      (1 < t → ∀ r < 1 + stepVal t, T^[r] t ≠ 1) := by
    intro t ht
    have h1 : T t = 2 ^ stepVal t * syracuse t := by
      unfold T
      rw [if_neg (by omega), ← two_pow_stepVal_mul_syracuse t]
    constructor
    · rw [add_comm 1 (stepVal t), Function.iterate_add_apply, Function.iterate_one, h1,
        hT_halving (syracuse t) (stepVal t)]
    · intro ht1 r hr
      cases r with
      | zero => simp; omega
      | succ r' =>
        rw [Function.iterate_succ_apply, h1]
        -- `r' < stepVal t`, so `T^[r'] (2 ^ stepVal t * syracuse t) = 2 ^ (stepVal t - r') * syracuse t`, which is even!
        have hr'_lt : r' < stepVal t := by omega
        have hpart : ∀ (a b : ℕ), b ≤ a → T^[b] (2 ^ a * syracuse t) = 2 ^ (a - b) * syracuse t := by
          intro a b
          induction b generalizing a with
          | zero => intro _; simp
          | succ b ih =>
            intro hba
            have hstep : T (2 ^ a * syracuse t) = 2 ^ (a - 1) * syracuse t := by
              have ha1 : a = (a - 1) + 1 := by omega
              unfold T
              have hev : (2 ^ a * syracuse t) % 2 = 0 := by
                rw [ha1, pow_succ', mul_assoc]; omega
              rw [if_pos hev]
              conv_lhs => rw [ha1, pow_succ', mul_assoc]
              exact Nat.mul_div_right _ (by decide)
            rw [Function.iterate_succ_apply, hstep, ih (a - 1) (by omega)]
            congr 2
            omega
        rw [hpart (stepVal t) r' (le_of_lt hr'_lt)]
        have hexp : stepVal t - r' = (stepVal t - r' - 1) + 1 := by omega
        rw [hexp, pow_succ', mul_assoc]
        omega
  constructor
  · rintro ⟨K, hK⟩
    -- Strong induction on `K`
    suffices hind : ∀ (K : ℕ) {t : ℕ}, t % 2 = 1 → T^[K] t = 1 → ∃ N : ℕ, 1 ≤ N ∧ syracuse^[N] t = 1 by
      exact hind K hm hK
    intro K
    induction K using Nat.strong_induction_on with
    | h K ih =>
      intro t ht hKt
      by_cases ht1 : t = 1
      · subst ht1
        refine ⟨1, le_rfl, ?_⟩
        simpa using (syracuse_eq_of_three_mul_add_one (q := 2) (by decide) (by decide)).1
      · have hgt1 : 1 < t := by omega
        have hw := hT_within ht
        have hK_ge : 1 + stepVal t ≤ K := by
          by_contra hlt
          exact hw.2 hgt1 K (by omega) hKt
        have hq_pos : 1 ≤ stepVal t := stepVal_pos_of_odd ht
        have hrem_eq : K = (K - (1 + stepVal t)) + (1 + stepVal t) := by omega
        rw [hrem_eq, Function.iterate_add_apply, hw.1] at hKt
        obtain ⟨N', hN'1, hN'_eq⟩ :=
          ih (K - (1 + stepVal t)) (by omega) (syracuse_mod_two t) hKt
        refine ⟨N' + 1, by omega, ?_⟩
        rw [Function.iterate_succ_apply, hN'_eq]
  · rintro ⟨N, _, hN_eq⟩
    suffices hind : ∀ (N : ℕ) {t : ℕ}, t % 2 = 1 → syracuse^[N] t = 1 → ReachesOne t by
      exact hind N hm hN_eq
    intro N
    induction N with
    | zero =>
      intro t _ h0
      rw [Function.iterate_zero_apply] at h0
      exact ⟨0, by simp [h0]⟩
    | succ N ih =>
      intro t ht hsucc
      rw [Function.iterate_succ_apply] at hsucc
      obtain ⟨K', hK'⟩ := ih (syracuse_mod_two t) hsucc
      refine ⟨K' + (1 + stepVal t), ?_⟩
      rw [Function.iterate_add_apply, (hT_within ht).1, hK']

/-- **Collatz Conjecture Equivalence via Ordered-Schedule Score (`W1705` §1 line 11 & §4 line 143)**:
for **every** fixed displaced-match policy `pol : Policy`, `Collatz.Conjecture` holds if and only
if every odd start `m ≥ 7` admits some horizon `N ≥ 1` and ordered observation schedule
`sched : OrderedSchedule N` of score `orderedScore pol m sched ≤ N / 2000`
(`2000 * orderedScore pol m sched ≤ N`)! -/
theorem collatz_conjecture_iff_exists_low_orderedScore (pol : Policy) :
    Collatz.Conjecture ↔
      ∀ m : ℕ, m % 2 = 1 → 7 ≤ m →
        ∃ N : ℕ, 1 ≤ N ∧ ∃ sched : OrderedSchedule N, 2000 * orderedScore pol m sched ≤ N := by
  constructor
  · intro hConj m hm _
    have hreach : ReachesOne m := hConj m (by omega)
    obtain ⟨N, hN1, hsyr1⟩ := (reachesOne_iff_exists_syracuse_eq_one hm).mp hreach
    refine ⟨N, hN1, endpointSchedule N, ?_⟩
    rw [terminal_one_endpointSchedule_score_zero hm hN1 hsyr1 pol]
    omega
  · intro hex
    -- First establish `ReachesOne m` for all odd `m` by strong induction on `m`
    have hodd_reaches : ∀ m : ℕ, m % 2 = 1 → ReachesOne m := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro hm
        by_cases hm7 : m < 7
        · have hcases : m = 1 ∨ m = 3 ∨ m = 5 := by omega
          rcases hcases with rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨7, by decide +kernel⟩
          · exact ⟨5, by decide +kernel⟩
        · replace hm7 : 7 ≤ m := by omega
          obtain ⟨N, hN1, sched, hscore⟩ := hex m hm hm7
          let y := syracuse^[N] m
          have hy_odd : y % 2 = 1 := iterate_syracuse_mod_two hm N
          have hy_lt_m : y < m := by
            rcases low_orderedScore_exponential_descent pol hm hN1 sched hscore with
              (hy1 | hy5) | ⟨hratio, _⟩
            · dsimp only [y]; omega
            · dsimp only [y]; omega
            · have hexp_lt1 : Real.exp (-(N : ℝ) / 4300) < 1 := by
                rw [← Real.exp_zero]
                refine Real.exp_lt_exp.mpr ?_
                have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
                linarith
              have hm_pos_r : (0 : ℝ) < (m : ℝ) := by positivity
              have hy_div_lt1 : (y : ℝ) / (m : ℝ) < 1 := lt_trans hratio hexp_lt1
              have hy_lt_r : (y : ℝ) < (m : ℝ) := (div_lt_one hm_pos_r).mp hy_div_lt1
              exact_mod_cast hy_lt_r
          have hy_reaches : ReachesOne y := ih y hy_lt_m hy_odd
          obtain ⟨N', _, hsyr_y⟩ := (reachesOne_iff_exists_syracuse_eq_one hy_odd).mp hy_reaches
          refine (reachesOne_iff_exists_syracuse_eq_one hm).mpr ⟨N' + N, by omega, ?_⟩
          rw [Function.iterate_add_apply]
          exact hsyr_y
    -- Extend from odd `oddPart n` to arbitrary `n > 0` via `padicValNat 2 n` halvings of `T`
    intro n hn
    have ho_odd : oddPart n % 2 = 1 := oddPart_mod_two hn
    obtain ⟨K, hK⟩ := hodd_reaches (oddPart n) ho_odd
    have hT_halv : ∀ (x e : ℕ), T^[e] (2 ^ e * x) = x := by
      intro x e
      induction e with
      | zero => simp
      | succ e ih =>
        have h1 : T (2 ^ (e + 1) * x) = 2 ^ e * x := by
          unfold T
          have hev : (2 ^ (e + 1) * x) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
          rw [if_pos hev, pow_succ', mul_assoc, Nat.mul_div_right _ (by decide)]
        rw [Function.iterate_succ_apply, h1, ih]
    have hinit : T^[padicValNat 2 n] n = oddPart n := by
      have h := hT_halv (oddPart n) (padicValNat 2 n)
      rw [two_pow_padicValNat_mul_oddPart n] at h
      exact h
    refine ⟨K + padicValNat 2 n, ?_⟩
    rw [Function.iterate_add_apply, hinit, hK]

/-! ## Section 4 (§5): Shifted Recurrence Sandwich & All-Odd Ascent Passing at Every Depth -/

/-- Universal `ℕ` shifted recurrence sandwich (`W1705` §5 Eq. (151–159), `W1588`):
for **every** `u m : ℕ`, with `k = oddCount u m` (`k ≤ m`),
`3^k * (u + 1) ≤ 2^m * (T₁^[m] u + 1) ≤ 3^k * (u + 2^(m - k))`! -/
theorem shifted_recurrence_sandwich (u m : ℕ) :
    oddCount u m ≤ m ∧
    3 ^ oddCount u m * (u + 1) ≤ 2 ^ m * (T₁^[m] u + 1) ∧
    2 ^ m * (T₁^[m] u + 1) ≤ 3 ^ oddCount u m * (u + 2 ^ (m - oddCount u m)) := by
  induction m generalizing u with
  | zero =>
    simp [oddCount]
  | succ m ih =>
    have hstep_cnt : oddCount u (m + 1) = u % 2 + oddCount (T₁ u) m := by
      have h := oddCount_add u 1 m
      rw [show 1 + m = m + 1 by omega, Function.iterate_one] at h
      have h1 : oddCount u 1 = u % 2 := by simp [oddCount]
      omega
    obtain ⟨hkle, hlow, hhigh⟩ := ih (T₁ u)
    rw [Function.iterate_succ_apply]
    rcases Nat.mod_two_eq_zero_or_one u with hev | hod
    · -- Even departure `u = 2 * T₁ u`
      have h2T : 2 * T₁ u = u := by rw [T₁_even hev]; omega
      have hcnt : oddCount u (m + 1) = oddCount (T₁ u) m := by omega
      rw [hcnt]
      have hsub : m + 1 - oddCount (T₁ u) m = (m - oddCount (T₁ u) m) + 1 := by omega
      refine ⟨by omega, ?_, ?_⟩
      · calc
          3 ^ oddCount (T₁ u) m * (u + 1)
              ≤ 3 ^ oddCount (T₁ u) m * (2 * (T₁ u + 1)) :=
                Nat.mul_le_mul_left _ (by omega)
          _ = 2 * (3 ^ oddCount (T₁ u) m * (T₁ u + 1)) := by ring
          _ ≤ 2 * (2 ^ m * (T₁^[m] (T₁ u) + 1)) := Nat.mul_le_mul_left 2 hlow
          _ = 2 ^ (m + 1) * (T₁^[m] (T₁ u) + 1) := by rw [pow_succ']; ring
      · rw [hsub]
        calc
          2 ^ (m + 1) * (T₁^[m] (T₁ u) + 1)
              = 2 * (2 ^ m * (T₁^[m] (T₁ u) + 1)) := by rw [pow_succ']; ring
          _ ≤ 2 * (3 ^ oddCount (T₁ u) m * (T₁ u + 2 ^ (m - oddCount (T₁ u) m))) :=
                Nat.mul_le_mul_left 2 hhigh
          _ = 3 ^ oddCount (T₁ u) m * (2 * T₁ u + 2 * 2 ^ (m - oddCount (T₁ u) m)) := by ring
          _ = 3 ^ oddCount (T₁ u) m * (u + 2 ^ (m - oddCount (T₁ u) m + 1)) := by
                rw [h2T, pow_succ']
    · -- Odd departure `2 * (T₁ u + 1) = 3 * (u + 1)`
      have h2T : 2 * T₁ u = 3 * u + 1 := by rw [T₁_odd hod]; omega
      have hcnt : oddCount u (m + 1) = oddCount (T₁ u) m + 1 := by omega
      rw [hcnt]
      have hsub : m + 1 - (oddCount (T₁ u) m + 1) = m - oddCount (T₁ u) m := by omega
      refine ⟨by omega, ?_, ?_⟩
      · calc
          3 ^ (oddCount (T₁ u) m + 1) * (u + 1)
              = 3 ^ oddCount (T₁ u) m * (3 * (u + 1)) := by rw [pow_succ]; ring
          _ = 3 ^ oddCount (T₁ u) m * (2 * (T₁ u + 1)) := by congr 1; omega
          _ = 2 * (3 ^ oddCount (T₁ u) m * (T₁ u + 1)) := by ring
          _ ≤ 2 * (2 ^ m * (T₁^[m] (T₁ u) + 1)) := Nat.mul_le_mul_left 2 hlow
          _ = 2 ^ (m + 1) * (T₁^[m] (T₁ u) + 1) := by rw [pow_succ']; ring
      · rw [hsub]
        have h1pow : 1 ≤ 2 ^ (m - oddCount (T₁ u) m) := Nat.one_le_pow _ _ (by decide)
        calc
          2 ^ (m + 1) * (T₁^[m] (T₁ u) + 1)
              = 2 * (2 ^ m * (T₁^[m] (T₁ u) + 1)) := by rw [pow_succ']; ring
          _ ≤ 2 * (3 ^ oddCount (T₁ u) m * (T₁ u + 2 ^ (m - oddCount (T₁ u) m))) :=
                Nat.mul_le_mul_left 2 hhigh
          _ = 3 ^ oddCount (T₁ u) m * (2 * T₁ u + 2 * 2 ^ (m - oddCount (T₁ u) m)) := by ring
          _ ≤ 3 ^ oddCount (T₁ u) m * (3 * u + 3 * 2 ^ (m - oddCount (T₁ u) m)) :=
                Nat.mul_le_mul_left _ (by omega)
          _ = 3 ^ (oddCount (T₁ u) m + 1) * (u + 2 ^ (m - oddCount (T₁ u) m)) := by
                rw [pow_succ]; ring

/-- Along an all-odd `T₁`-segment `v, T₁ v, ..., T₁^[h] v` (`∀ j ≤ h, T₁^[j] v % 2 = 1`),
every `k ≤ h` satisfies `2^k * (T₁^[k] v + 1) = 3^k * (v + 1)`, `3^k * v ≤ 2^k * T₁^[k] v`,
`oddCount v k = k`, `syracuse^[k] v = T₁^[k] v`, and `arrivalAge v k = k`. -/
lemma all_odd_chain_identities {v h : ℕ} (hall : ∀ j ≤ h, T₁^[j] v % 2 = 1) :
    ∀ k ≤ h,
      2 ^ k * (T₁^[k] v + 1) = 3 ^ k * (v + 1) ∧
      3 ^ k * v ≤ 2 ^ k * T₁^[k] v ∧
      oddCount v k = k ∧
      syracuse^[k] v = T₁^[k] v ∧
      arrivalAge v k = k := by
  intro k
  induction k with
  | zero =>
    intro _
    have hv_odd : v % 2 = 1 := by simpa using hall 0 (Nat.zero_le h)
    simp [oddCount, arrivalAge_zero, padicValNat_of_odd hv_odd]
  | succ k ih =>
    intro hk1
    obtain ⟨heq_k, hge_k, hcnt_k, hsyr_k, harr_k⟩ := ih (by omega)
    have hzk_odd : T₁^[k] v % 2 = 1 := hall k (by omega)
    have hzk1_odd : T₁^[k + 1] v % 2 = 1 := hall (k + 1) hk1
    have hstep_2 : 2 * T₁ (T₁^[k] v) = 3 * T₁^[k] v + 1 := by
      rw [T₁_odd hzk_odd]; omega
    have h3_step : 3 * T₁^[k] v + 1 = 2 ^ 1 * T₁^[k + 1] v := by
      rw [pow_one, Function.iterate_succ_apply', ← hstep_2]
    obtain ⟨hsyr_step, hval_step⟩ := syracuse_eq_of_three_mul_add_one hzk1_odd h3_step
    have hv_odd : v % 2 = 1 := by simpa using hall 0 (Nat.zero_le h)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', pow_succ, pow_succ]
      calc
        2 ^ k * 2 * (T₁ (T₁^[k] v) + 1)
            = 2 ^ k * (2 * T₁ (T₁^[k] v) + 2) := by ring
        _ = 2 ^ k * (3 * (T₁^[k] v + 1)) := by congr 1; omega
        _ = (2 ^ k * (T₁^[k] v + 1)) * 3 := by ring
        _ = 3 ^ k * (v + 1) * 3 := by rw [heq_k]
        _ = 3 ^ k * 3 * (v + 1) := by ring
    · rw [Function.iterate_succ_apply', pow_succ, pow_succ]
      calc
        3 ^ k * 3 * v = 3 * (3 ^ k * v) := by ring
        _ ≤ 3 * (2 ^ k * T₁^[k] v) := Nat.mul_le_mul_left 3 hge_k
        _ = 2 ^ k * (3 * T₁^[k] v) := by ring
        _ ≤ 2 ^ k * (3 * T₁^[k] v + 1) := Nat.mul_le_mul_left (2 ^ k) (Nat.le_succ _)
        _ = 2 ^ k * 2 * T₁ (T₁^[k] v) := by rw [← hstep_2]; ring
    · rw [oddCount_succ, hcnt_k, hzk_odd]
    · rw [Function.iterate_succ_apply', hsyr_k, hsyr_step]
    · rw [arrivalAge_succ, harr_k, oddPart_of_odd hv_odd, hsyr_k, hval_step]

/-- **Shifted Interval Bound (`W1705` §5 Eq. (159) & `shifted_bounds()` lines 290–306)**:
whenever `2^k * (z + 1) = 3^k * (v + 1)` and `T₁^[m] u = z` with `oddCount u m = k`, writing
`f = m - k` gives **`2^f * v ≤ u ∧ u < 2^f * (v + 1)`** (and `u = v` when `m = k`)! -/
theorem shifted_interval_bound_all {u m z k v : ℕ}
    (hv_rel : 2 ^ k * (z + 1) = 3 ^ k * (v + 1))
    (hsite : T₁^[m] u = z) (hcnt : oddCount u m = k) :
    2 ^ (m - k) * v ≤ u ∧ u < 2 ^ (m - k) * (v + 1) := by
  obtain ⟨hkle, hlow, hhigh⟩ := shifted_recurrence_sandwich u m
  rw [hcnt] at hkle
  rw [hsite, hcnt] at hlow hhigh
  have h3_pos : 0 < 3 ^ k := by positivity
  have hpow_split : 2 ^ m * (z + 1) = 3 ^ k * (2 ^ (m - k) * (v + 1)) := by
    conv_lhs => rw [show m = (m - k) + k by omega, pow_add]
    rw [mul_assoc, hv_rel]
    ring
  rw [hpow_split] at hlow hhigh
  have hu_upper : u + 1 ≤ 2 ^ (m - k) * (v + 1) :=
    Nat.le_of_mul_le_mul_left hlow h3_pos
  have hu_lower_aux : 2 ^ (m - k) * (v + 1) ≤ u + 2 ^ (m - k) :=
    Nat.le_of_mul_le_mul_left hhigh h3_pos
  have hdist : 2 ^ (m - k) * (v + 1) = 2 ^ (m - k) * v + 2 ^ (m - k) := by ring
  rw [hdist] at hu_lower_aux
  exact ⟨by omega, by omega⟩

/-- Dyadic interval weight bound (`W1705` §5 line 162): for `v > 0` and any `f : ℕ`,
`∑ u ∈ Finset.Ico (2^f * v) (2^f * (v + 1)), wRev u ≤ (1 / 2)^f * wRev v`. -/
lemma sum_wRev_dyadic_interval_le {v : ℕ} (hv : 0 < v) (f : ℕ) :
    ∑ u ∈ Finset.Ico (2 ^ f * v) (2 ^ f * (v + 1)), wRev u ≤ (1 / 2 : ℝ) ^ f * wRev v := by
  have hcard : (Finset.Ico (2 ^ f * v) (2 ^ f * (v + 1))).card = 2 ^ f := by
    rw [Nat.card_Ico, show 2 ^ f * (v + 1) = 2 ^ f * v + 2 ^ f by ring,
      Nat.add_sub_cancel_left]
  calc
    ∑ u ∈ Finset.Ico (2 ^ f * v) (2 ^ f * (v + 1)), wRev u
        ≤ ∑ _u ∈ Finset.Ico (2 ^ f * v) (2 ^ f * (v + 1)), wRev (2 ^ f * v) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hge : 2 ^ f * v ≤ u := (Finset.mem_Ico.mp hu).1
          have hpos_low : 0 < 2 ^ f * v := by positivity
          have hpos_u : 0 < u := lt_of_lt_of_le hpos_low hge
          rw [wRev_of_pos hpos_u, wRev_of_pos hpos_low]
          refine inv_anti₀ (by positivity) ?_
          have hge_r : ((2 ^ f * v : ℕ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast hge
          nlinarith [show (0 : ℝ) < ((2 ^ f * v : ℕ) : ℝ) by positivity]
    _ = ((Finset.Ico (2 ^ f * v) (2 ^ f * (v + 1))).card : ℝ) * wRev (2 ^ f * v) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = (2 : ℝ) ^ f * ((1 / 4 : ℝ) ^ f * wRev v) := by
          rw [hcard, Nat.cast_pow, Nat.cast_ofNat, wRev_two_pow_mul hv f]
    _ = (1 / 2 : ℝ) ^ f * wRev v := by
          rw [← mul_assoc, ← mul_pow]
          norm_num

/-- Any set `S : Set ℕ` whose elements each belong to `Finset.Ico (2^(φ u) * v) (2^(φ u) * (v + 1))`
for some index `φ u : ℕ` (`v > 0`) satisfies `mass S ≤ 2 * wRev v` (`W1705` §5 line 162). -/
lemma mass_le_two_mul_wRev_of_dyadic_intervals {S : Set ℕ} {v : ℕ} (hv : 0 < v) (φ : ℕ → ℕ)
    (hcov : ∀ u ∈ S, 2 ^ (φ u) * v ≤ u ∧ u < 2 ^ (φ u) * (v + 1)) :
    mass S ≤ 2 * wRev v := by
  unfold mass
  refine Real.tsum_le_of_sum_le (indW_nonneg S) ?_
  intro F
  let F_S := F.filter (fun u => u ∈ S)
  have hF_eq : ∑ u ∈ F, indW S u = ∑ u ∈ F_S, wRev u := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : u ∈ S
    · rw [if_pos hu, indW_of_mem hu]
    · rw [if_neg hu, indW_of_not_mem hu]
  rw [hF_eq]
  let M_f := F_S.sup φ
  let U_f := (Finset.range (M_f + 1)).biUnion (fun f => Finset.Ico (2 ^ f * v) (2 ^ f * (v + 1)))
  have hsub : F_S ⊆ U_f := by
    intro u hu
    have huS : u ∈ S := (Finset.mem_filter.mp hu).2
    have hle : φ u ≤ M_f := Finset.le_sup (f := φ) hu
    rw [Finset.mem_biUnion]
    exact ⟨φ u, Finset.mem_range.mpr (by omega), Finset.mem_Ico.mpr (hcov u huS)⟩
  have hgeom : Summable (fun f : ℕ => wRev v * (1 / 2 : ℝ) ^ f) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (wRev v)
  have hbi_le : ∀ s : Finset ℕ,
      ∑ u ∈ s.biUnion (fun f => Finset.Ico (2 ^ f * v) (2 ^ f * (v + 1))), wRev u ≤
        ∑ f ∈ s, ∑ u ∈ Finset.Ico (2 ^ f * v) (2 ^ f * (v + 1)), wRev u := by
    intro s
    refine Finset.induction_on s (by simp) (fun a t ha ih => ?_)
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    let A := Finset.Ico (2 ^ a * v) (2 ^ a * (v + 1))
    let B := t.biUnion (fun f => Finset.Ico (2 ^ f * v) (2 ^ f * (v + 1)))
    have hunion : A ∪ B = A ∪ (B \ A) := (Finset.union_sdiff_self_eq_union).symm
    have hsum_u : ∑ u ∈ A ∪ B, wRev u ≤ ∑ u ∈ A, wRev u + ∑ u ∈ B, wRev u := by
      rw [hunion, Finset.sum_union Finset.disjoint_sdiff]
      have hsdiff : ∑ u ∈ B \ A, wRev u ≤ ∑ u ∈ B, wRev u :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => wRev_nonneg _)
      linarith
    linarith
  calc
    ∑ u ∈ F_S, wRev u
        ≤ ∑ u ∈ U_f, wRev u :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => wRev_nonneg _)
    _ ≤ ∑ f ∈ Finset.range (M_f + 1),
          ∑ u ∈ Finset.Ico (2 ^ f * v) (2 ^ f * (v + 1)), wRev u :=
          hbi_le (Finset.range (M_f + 1))
    _ ≤ ∑ f ∈ Finset.range (M_f + 1), wRev v * (1 / 2 : ℝ) ^ f := by
          refine Finset.sum_le_sum fun f _ => ?_
          linarith [sum_wRev_dyadic_interval_le hv f]
    _ ≤ ∑' f : ℕ, wRev v * (1 / 2 : ℝ) ^ f :=
          hgeom.sum_le_tsum _ (fun f _ => mul_nonneg (wRev_nonneg v) (by positivity))
    _ = wRev v * (1 - 1 / 2 : ℝ)⁻¹ :=
          by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = 2 * wRev v := by ring

/-- **All-Odd Ascent Passing Lemma (`W1705` §5 lines 147–168)**:
if `v` is an odd middle (`v % 3 = 2`, `v % 2 = 1`) and `v, T₁ v, ..., T₁^[h] v` are all odd
(`∀ j ≤ h, T₁^[j] v % 2 = 1`), then for **every** policy `pol`, at any ordered schedule position
`i` with `v ∈ obsStarts m sched i` and `sched.j i - i = h`:
1. `MiddlePasses pol m sched i v` holds (with `mass (commonGroup v k) ≤ 2 * wRev v` and
   `displacedPressure pol k (T₁^[k] v) k ≤ (18 / 5) * wRev v` at every `0 ≤ k ≤ h`);
2. `wRev v ≥ (1 / 2) * mass (obsStarts m sched i)` (`v` alone supplies at least half the total
   observation weight);
3. `PositionPasses pol m sched i` holds unconditionally! -/
theorem all_odd_ascent_middlePasses_and_half_weight {N : ℕ} (pol : Policy) (m : ℕ)
    (sched : OrderedSchedule N) {i v h : ℕ}
    (hv_odd : v % 2 = 1) (hv_mid : v % 3 = 2)
    (hall_odd : ∀ j ≤ h, T₁^[j] v % 2 = 1)
    (hvU : v ∈ obsStarts m sched i) (hh : sched.j i - i = h) :
    (∀ k ≤ h,
      mass (commonGroup v k) ≤ 2 * wRev v ∧
      displacedPressure pol k (T₁^[k] v) k ≤ (18 / 5 : ℝ) * wRev v) ∧
    MiddlePasses pol m sched i v ∧
    mass (obsStarts m sched i) ≤ 2 * middleMass {v' : ℕ | MiddlePasses pol m sched i v'} ∧
    PositionPasses pol m sched i := by
  have hv_pos : 0 < v := by omega
  have hwv_pos : 0 < wRev v := wRev_pos hv_pos
  have hchain := all_odd_chain_identities hall_odd
  -- Bound `mass (commonGroup v k) ≤ 2 * wRev v` and `displacedPressure pol k (T₁^[k] v) k ≤ (18 / 5) * wRev v`
  have hbounds :
      ∀ k ≤ h,
        mass (commonGroup v k) ≤ 2 * wRev v ∧
        displacedPressure pol k (T₁^[k] v) k ≤ (18 / 5 : ℝ) * wRev v := by
    intro k hk
    obtain ⟨hv_rel_k, _, _, hsyr_k, _⟩ := hchain k hk
    have hzk_odd : T₁^[k] v % 2 = 1 := hall_odd k hk
    -- 1. `mass (commonGroup v k) ≤ 2 * wRev v`
    have hA_le : mass (commonGroup v k) ≤ 2 * wRev v := by
      refine mass_le_two_mul_wRev_of_dyadic_intervals hv_pos
        (fun u => arrivalAge u k - k) ?_
      intro u ⟨hu_pos, hu_syr⟩
      rw [oddPart_of_odd hv_odd, hsyr_k] at hu_syr
      obtain ⟨hit_u, hcnt_u⟩ :=
        (unique_arrival_age_iff hu_pos hzk_odd k (arrivalAge u k)).mpr ⟨hu_syr, rfl⟩
      exact shifted_interval_bound_all hv_rel_k hit_u hcnt_u
    -- 2. `displacedPressure pol k (T₁^[k] v) k ≤ (18 / 5) * wRev v`
    have hR_le : displacedPressure pol k (T₁^[k] v) k ≤ (18 / 5 : ℝ) * wRev v := by
      let z := T₁^[k] v
      let termD : ℕ → ℕ → ℝ := fun d u =>
        if 0 < u ∧ u % 3 ≠ 2 then
          wRev u * ∑' l : ℤ, if displacedMatch u d k z k l then pol.p u d l else 0
        else 0
      have htermD_sum : ∀ d : ℕ, Summable (termD d) := by
        intro d
        refine Summable.of_nonneg_of_le
          (fun u => by
            dsimp only [termD]
            split_ifs
            · exact mul_nonneg (wRev_nonneg u)
                (tsum_nonneg fun l => by split_ifs <;> [exact pol.nonneg u d l; exact le_rfl])
            · exact le_rfl)
          (fun u => by
            dsimp only [termD]
            split_ifs with hu
            · calc
                wRev u * ∑' l : ℤ, (if displacedMatch u d k z k l then pol.p u d l else 0)
                    ≤ wRev u * ∑' l : ℤ, pol.p u d l := by
                      refine mul_le_mul_of_nonneg_left ?_ (wRev_nonneg u)
                      exact Summable.tsum_le_tsum
                        (fun l => by split_ifs <;> [exact le_rfl; exact pol.nonneg u d l])
                        (summable_displaced_inner pol u d k z k) (pol.summable_l u d)
                _ ≤ wRev u * 1 := by
                      refine mul_le_mul_of_nonneg_left ?_ (wRev_nonneg u)
                      by_cases hd300 : d ≤ 300
                      · exact le_trans
                          (Finset.single_le_sum
                            (fun d' _ => tsum_nonneg fun l => pol.nonneg u d' l)
                            (Finset.mem_Icc.mpr ⟨Nat.zero_le d, hd300⟩))
                          (pol.sum_le_one u hu.1 hu.2)
                      · have h0 : (fun l : ℤ => pol.p u d l) = fun _ => 0 := by
                          ext l; exact pol.zero_gt_300 u d l (by omega)
                        rw [h0, tsum_zero]; norm_num
                _ = wRev u := mul_one _
            · exact wRev_nonneg u)
          summable_wRev
      have hswap :
          displacedPressure pol k z k =
            ∑ d ∈ Finset.Icc (0 : ℕ) 300, ∑' u : ℕ, termD d u := by
        unfold displacedPressure
        rw [← Summable.tsum_finsetSum (fun d _ => htermD_sum d)]
        congr 1; ext u
        dsimp only [termD]
        by_cases hu : 0 < u ∧ u % 3 ≠ 2
        · simp [if_pos hu, Finset.mul_sum]
        · simp [if_neg hu]
      -- Bound each `d`-slice `∑' u, termD d u ≤ (2 * wRev v) * (4 / 9)^d`
      have hd_slice : ∀ d ∈ Finset.Icc (0 : ℕ) 300,
          (∑' u : ℕ, termD d u) ≤ (2 * wRev v) * (4 / 9 : ℝ) ^ d := by
        intro d hd_mem
        have hd300 : d ≤ 300 := (Finset.mem_Icc.mp hd_mem).2
        by_cases hdk : d ≤ k
        · let vd := T₁^[d] v
          have hvd_odd_all : ∀ j ≤ k - d, T₁^[j] vd % 2 = 1 := by
            intro j hj
            dsimp only [vd]
            rw [← Function.iterate_add_apply]
            exact hall_odd (j + d) (by omega)
          have hvd_rel := (all_odd_chain_identities hvd_odd_all (k - d) le_rfl).1
          have hvd_z : T₁^[k - d] vd = z := by
            dsimp only [vd, z]
            rw [← Function.iterate_add_apply, show k - d + d = k by omega]
          rw [hvd_z] at hvd_rel
          have hvd_ge : 3 ^ d * v ≤ 2 ^ d * vd := (hchain d (by omega)).2.1
          have hvd_pos : 0 < vd := by
            have := hall_odd d (by omega); dsimp only [vd]; omega
          have hw_vd : wRev vd ≤ (4 / 9 : ℝ) ^ d * wRev v := by
            rw [wRev_of_pos hvd_pos, wRev_of_pos hv_pos]
            have hge_r : (3 : ℝ) ^ d * (v : ℝ) ≤ (2 : ℝ) ^ d * (vd : ℝ) := by
              exact_mod_cast hvd_ge
            have h49 : (4 / 9 : ℝ) ^ d * ((v : ℝ) ^ 2)⁻¹ =
                ((((3 : ℝ) ^ d * (v : ℝ)) / (2 : ℝ) ^ d) ^ 2)⁻¹ := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, show (9 : ℝ) = 3 ^ 2 by norm_num,
                div_pow, pow_right_comm (2 : ℝ) 2 d, pow_right_comm (3 : ℝ) 2 d]
              field_simp
            rw [h49]
            refine inv_anti₀ (by positivity) ?_
            have hdiv_le : ((3 : ℝ) ^ d * (v : ℝ)) / (2 : ℝ) ^ d ≤ (vd : ℝ) := by
              rw [div_le_iff₀ (by positivity)]; linarith
            nlinarith [show (0 : ℝ) < ((3 : ℝ) ^ d * (v : ℝ)) / (2 : ℝ) ^ d by positivity]
          let Sd : Set ℕ := {u : ℕ | 0 < u ∧ u % 3 ≠ 2 ∧ ∃ l : ℤ, displacedMatch u d k z k l}
          have hterm_le_Sd : ∀ u : ℕ, termD d u ≤ indW Sd u := by
            intro u
            dsimp only [termD]
            by_cases hu : 0 < u ∧ u % 3 ≠ 2
            · rw [if_pos hu]
              by_cases hex : ∃ l : ℤ, displacedMatch u d k z k l
              · rw [indW_of_mem (S := Sd) ⟨hu.1, hu.2, hex⟩]
                calc
                  wRev u * ∑' l : ℤ, (if displacedMatch u d k z k l then pol.p u d l else 0)
                      ≤ wRev u * ∑' l : ℤ, pol.p u d l := by
                        refine mul_le_mul_of_nonneg_left ?_ (wRev_nonneg u)
                        exact Summable.tsum_le_tsum
                          (fun l => by split_ifs <;> [exact le_rfl; exact pol.nonneg u d l])
                          (summable_displaced_inner pol u d k z k) (pol.summable_l u d)
                  _ ≤ wRev u * 1 := by
                        refine mul_le_mul_of_nonneg_left ?_ (wRev_nonneg u)
                        exact le_trans
                          (Finset.single_le_sum
                            (fun d' _ => tsum_nonneg fun l => pol.nonneg u d' l)
                            (Finset.mem_Icc.mpr ⟨Nat.zero_le d, hd300⟩))
                          (pol.sum_le_one u hu.1 hu.2)
                  _ = wRev u := mul_one _
              · rw [indW_of_not_mem (fun h => hex h.2.2)]
                have h0 :
                    (∑' l : ℤ, if displacedMatch u d k z k l then pol.p u d l else 0) = 0 := by
                  convert tsum_zero with l
                  exact if_neg (fun hm => hex ⟨l, hm⟩)
                rw [h0, mul_zero]
            · rw [if_neg hu]; exact indW_nonneg Sd u
          have hSd_mass : mass Sd ≤ 2 * wRev vd := by
            let mWit : ℕ → ℕ := fun u =>
              if h : ∃ l : ℤ, displacedMatch u d k z k l then
                Classical.choose (Classical.choose_spec h)
              else 0
            refine mass_le_two_mul_wRev_of_dyadic_intervals hvd_pos
              (fun u => mWit u - (k - d)) ?_
            intro u ⟨_, _, hex⟩
            have hm_spec := Classical.choose_spec (Classical.choose_spec hex)
            have hm_eq : mWit u = Classical.choose (Classical.choose_spec hex) := by
              dsimp only [mWit]; rw [dif_pos hex]
            rw [← hm_eq] at hm_spec
            have hcnt_kd : oddCount u (mWit u) = k - d := by omega
            exact shifted_interval_bound_all hvd_rel hm_spec.2.1 hcnt_kd
          calc
            (∑' u : ℕ, termD d u) ≤ mass Sd :=
              Summable.tsum_le_tsum hterm_le_Sd (htermD_sum d) (summable_indW Sd)
            _ ≤ 2 * wRev vd := hSd_mass
            _ ≤ (2 * wRev v) * (4 / 9 : ℝ) ^ d := by linarith
        · -- `k < d`: impossible to have `oddCount u m_age = k - d < 0`
          have hzero : (∑' u : ℕ, termD d u) = 0 := by
            convert tsum_zero with u
            dsimp only [termD]
            split_ifs with hu
            · have h0 :
                  (∑' l : ℤ, if displacedMatch u d k z k l then pol.p u d l else 0) = 0 := by
                convert tsum_zero with l
                refine if_neg ?_
                rintro ⟨m_age, _, _, hcnt_z⟩
                omega
              rw [h0, mul_zero]
            · rfl
          rw [hzero]
          positivity
      rw [hswap]
      have hgeom49 : Summable (fun d : ℕ => (2 * wRev v) * (4 / 9 : ℝ) ^ d) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (2 * wRev v)
      calc
        ∑ d ∈ Finset.Icc (0 : ℕ) 300, ∑' u : ℕ, termD d u
            ≤ ∑ d ∈ Finset.Icc (0 : ℕ) 300, (2 * wRev v) * (4 / 9 : ℝ) ^ d :=
              Finset.sum_le_sum hd_slice
        _ ≤ ∑' d : ℕ, (2 * wRev v) * (4 / 9 : ℝ) ^ d :=
              hgeom49.sum_le_tsum _ (fun d _ => mul_nonneg (by positivity) (by positivity))
        _ = (2 * wRev v) * (1 - 4 / 9 : ℝ)⁻¹ :=
              by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        _ = (18 / 5 : ℝ) * wRev v := by ring
    exact ⟨hA_le, hR_le⟩
  -- Prove `MiddlePasses pol m sched i v`
  have hv_mp : MiddlePasses pol m sched i v := by
    refine ⟨hvU, hv_mid, ?_⟩
    intro n hn_le
    rw [hh, (hchain h le_rfl).2.2.2.2] at hn_le
    obtain ⟨hv_rel_n, _, hcnt_n, _, _⟩ := hchain n hn_le
    obtain ⟨hA_n, hR_n⟩ := hbounds n hn_le
    -- At `f = 0` (`m = n`), `exactGroup (T₁^[n] v) n n = {v}`!
    have hG_sing : exactGroup (T₁^[n] v) n n = ({v} : Set ℕ) := by
      ext u
      simp only [exactGroup, Set.mem_ofPred, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, hsite, hcnt_u⟩
        have hint := shifted_interval_bound_all hv_rel_n hsite hcnt_u
        rw [Nat.sub_self, pow_zero, one_mul, one_mul] at hint
        omega
      · rintro rfl
        exact ⟨hv_pos, rfl, hcnt_n⟩
    have hv_in_A : v ∈ commonGroup v n := ⟨hv_pos, rfl⟩
    have hM_A_ge : wRev v ≤ middleMass (commonGroup v n) := le_middleMass_of_mem hv_in_A hv_mid
    have hD_A_le : otherMass (commonGroup v n) ≤ 2 * wRev v := by
      have := mass_eq_middleMass_add_otherMass (commonGroup v n)
      have := middleMass_nonneg (commonGroup v n)
      linarith
    change
      a₁_param * otherMass (exactGroup (T₁^[n] v) (oddCount v n) n) +
          g_param * displacedPressure pol n (T₁^[n] v) (oddCount v n) <
        middleMass (exactGroup (T₁^[n] v) (oddCount v n) n) ∧
      a₂_param * otherMass (commonGroup v (oddCount v n)) <
        middleMass (commonGroup v (oddCount v n))
    rw [hcnt_n, hG_sing, otherMass_singleton_of_mod_eq_two hv_mid, middleMass_singleton hv_mid]
    unfold a₁_param g_param a₂_param
    exact ⟨by linarith, by linarith⟩
  -- At `k = h`, `obsStarts m sched i = commonGroup v h`, so `mass U_i ≤ 2 * wRev v ≤ 2 * M_pass`
  have hv_syr_h : syracuse^[h] (oddPart v) = syracuse^[sched.j i] m := by
    rw [← hh]; exact hvU.2
  have hU_eq_A : obsStarts m sched i = commonGroup v h := by
    ext u
    simp only [obsStarts, commonGroup, Set.mem_ofPred, hh, hv_syr_h]
  have hM_pass_ge : wRev v ≤ middleMass {v' : ℕ | MiddlePasses pol m sched i v'} :=
    le_middleMass_of_mem hv_mp hv_mid
  have hW_le_2 : mass (obsStarts m sched i) ≤ 2 * wRev v := by
    rw [hU_eq_A]
    exact (hbounds h le_rfl).1
  have hhalf :
      mass (obsStarts m sched i) ≤ 2 * middleMass {v' : ℕ | MiddlePasses pol m sched i v'} :=
    le_trans hW_le_2 (by linarith)
  have hpass : PositionPasses pol m sched i := by
    unfold PositionPasses η_param
    linarith
  exact ⟨hbounds, hv_mp, hhalf, hpass⟩

/-! ## Section 5 (§6): Matched-Descending-Pair Obstruction (`2` vs `N` for All `N ≥ 3`, Failing at `N = 2`) -/

/-- Common odd endpoint `y = 2 · 3^N - 1` (`W1705` §6 line 172). -/
def matchedEndpoint (N : ℕ) : ℕ := 2 * 3 ^ N - 1

/-- **Sharpness at `N = 2` (Wave-10 Referee Audit §3)**: at `N = 2`, `matchedEndpoint 2 = 17`
satisfies `17 % 27 ≠ 26` and admits **no** backward valuation `d ∈ {3, 7, 9, 15}` with
`(2^d * 17) % 27 = 7` (moreover scores `2` and `N = 2` would coincide). -/
theorem matched_pair_fails_at_N_eq_two :
    matchedEndpoint 2 = 17 ∧
    matchedEndpoint 2 % 27 ≠ 26 ∧
    ∀ d ∈ ({3, 7, 9, 15} : Finset ℕ), (2 ^ d * matchedEndpoint 2) % 27 ≠ 7 := by
  decide +kernel

/-- Unique mod-27 lift exponent `q ∈ {3, 9, 15}` solving `(2^q * z) % 27 = 7` for `z ≡ 2 (mod 9)`
(`W1705` §6 line 172). -/
def lowLiftVal (z : ℕ) : ℕ :=
  if z % 27 = 11 then 3
  else if z % 27 = 20 then 9
  else 15

/-- Backward valuation at reverse step `s` (`q_N = 7` at `s = 0`, `lowLiftVal` for `s ≥ 1`). -/
def lowBackVal (s z : ℕ) : ℕ :=
  if s = 0 then 7 else lowLiftVal z

/-- Backward odd trajectory `lowBackNode N s = r_{N - s}` (`0 ≤ s ≤ N`, `W1705` §6 Eq. (175)). -/
def lowBackNode (N : ℕ) : ℕ → ℕ
  | 0 => matchedEndpoint N
  | s + 1 =>
      let z := lowBackNode N s
      (2 ^ lowBackVal s z * z - 1) / 3

/-- Cumulative backward valuation sum `E_s = ∑_{r=0}^{s-1} q_{N - r}`. -/
def lowBackDur (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => lowBackDur N s + lowBackVal s (lowBackNode N s)

/-- First matched start `L = r_0 = lowBackNode N N` (`W1705` §6 line 178). -/
def lowStart (N : ℕ) : ℕ := lowBackNode N N

/-- Common shortcut duration `E = lowBackDur N N` (`W1705` §6 line 178). -/
def matchedDuration (N : ℕ) : ℕ := lowBackDur N N

/-- First odd successor `w_* = 3 · 2^N - 1` of the high-scoring start (`W1705` §6 Eq. (185)). -/
def highPeakStart (N : ℕ) : ℕ := 3 * 2 ^ N - 1

/-- Second matched start `B_* = (2^{E - N + 1} w_* - 1) / 3` (`W1705` §6 Eq. (185)). -/
def highStart (N : ℕ) : ℕ :=
  (2 ^ (matchedDuration N - N + 1) * highPeakStart N - 1) / 3

lemma matchedEndpoint_props {N : ℕ} (hN : 3 ≤ N) :
    matchedEndpoint N % 2 = 1 ∧
    matchedEndpoint N % 27 = 26 ∧
    matchedEndpoint N % 9 = 8 ∧
    matchedEndpoint N % 3 = 2 := by
  have h3_odd : ∀ k : ℕ, 3 ^ k % 2 = 1 := by
    intro k; induction k with | zero => decide | succ k ih => rw [pow_succ]; omega
  have hpos3 : 0 < 3 ^ N := by positivity
  have hod : matchedEndpoint N % 2 = 1 := by
    unfold matchedEndpoint; have := h3_odd N; omega
  have h27 : matchedEndpoint N % 27 = 26 := by
    unfold matchedEndpoint
    have hsplit : 3 ^ N = 27 * 3 ^ (N - 3) := by
      conv_lhs => rw [show N = 3 + (N - 3) by omega, pow_add]
      norm_num
    rw [hsplit]
    have : 0 < 3 ^ (N - 3) := by positivity
    omega
  exact ⟨hod, h27, by omega, by omega⟩

lemma lowLiftVal_spec {z : ℕ} (hz_odd : z % 2 = 1) (hz9 : z % 9 = 2) :
    lowLiftVal z ∈ ({3, 9, 15} : Finset ℕ) ∧
    (2 ^ lowLiftVal z * z) % 27 = 7 ∧
    (∀ q ∈ ({3, 9, 15} : Finset ℕ), (2 ^ q * z) % 27 = 7 ↔ q = lowLiftVal z) ∧
    let prev := (2 ^ lowLiftVal z * z - 1) / 3
    3 * prev + 1 = 2 ^ lowLiftVal z * z ∧
    prev % 2 = 1 ∧
    prev % 9 = 2 ∧
    syracuse prev = z ∧
    stepVal prev = lowLiftVal z := by
  have hcases27 : z % 27 ∈ ({2, 11, 20} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h27_table :
      ∀ r ∈ ({2, 11, 20} : Finset ℕ),
        let q0 := if r = 11 then 3 else if r = 20 then 9 else 15
        q0 ∈ ({3, 9, 15} : Finset ℕ) ∧
        ((2 ^ q0 % 27) * r) % 27 = 7 ∧
        ∀ q ∈ ({3, 9, 15} : Finset ℕ), ((2 ^ q % 27) * r) % 27 = 7 ↔ q = q0 := by
    decide
  have htab := h27_table (z % 27) hcases27
  have hq0_eq : (if z % 27 = 11 then 3 else if z % 27 = 20 then 9 else 15) = lowLiftVal z := rfl
  dsimp only at htab
  rw [hq0_eq] at htab
  have hmod27 : (2 ^ lowLiftVal z * z) % 27 = 7 := by
    rw [Nat.mul_mod, htab.2.1]
  have huniq : ∀ q ∈ ({3, 9, 15} : Finset ℕ), (2 ^ q * z) % 27 = 7 ↔ q = lowLiftVal z := by
    intro q hq
    rw [Nat.mul_mod]
    exact htab.2.2 q hq
  refine ⟨htab.1, hmod27, huniq, ?_⟩
  intro prev
  have hq_ge3 : 3 ≤ lowLiftVal z := by
    unfold lowLiftVal; split_ifs <;> decide
  have hz_pos : 0 < z := by omega
  have hprod_pos : 0 < 2 ^ lowLiftVal z * z := by positivity
  have h3prev : 3 * prev + 1 = 2 ^ lowLiftVal z * z := by
    dsimp only [prev]; omega
  have hrhs_ev : (2 ^ lowLiftVal z * z) % 2 = 0 := by
    rw [show lowLiftVal z = (lowLiftVal z - 1) + 1 by omega, pow_succ', mul_assoc]; omega
  have hprev_odd : prev % 2 = 1 := by omega
  have hprev_9 : prev % 9 = 2 := by omega
  obtain ⟨hsyr, hval⟩ := syracuse_eq_of_three_mul_add_one hz_odd h3prev
  exact ⟨h3prev, hprev_odd, hprev_9, hsyr, hval⟩

/-- Complete backward invariant of `lowBackNode N s` and exact defect recurrence
`3 * D_{s+1} = 2 ^ q_s * D_s + 1` for all `N ≥ 3`. -/
lemma lowBackNode_spec {N : ℕ} (hN : 3 ≤ N) :
    (∀ s : ℕ,
      lowBackNode N s % 2 = 1 ∧
      (1 ≤ s → lowBackNode N s % 9 = 2) ∧
      syracuse (lowBackNode N (s + 1)) = lowBackNode N s ∧
      stepVal (lowBackNode N (s + 1)) = lowBackVal s (lowBackNode N s) ∧
      lowBackVal s (lowBackNode N s) % 2 = 1 ∧
      3 ≤ lowBackVal s (lowBackNode N s)) ∧
    (∀ s ≤ N,
      lowBackNode N s < 2 ^ (lowBackDur N s + 1) * 3 ^ (N - s)) ∧
    (∀ s : ℕ, 1 ≤ s → s ≤ N →
      32 * 3 ^ s * (2 ^ (lowBackDur N s + 1) * 3 ^ (N - s) - lowBackNode N s) + 7 * 3 ^ s ≤
        39 * 2 ^ lowBackDur N s) := by
  obtain ⟨hy_odd, hy27, _, _⟩ := matchedEndpoint_props hN
  have hnode_all :
      ∀ s : ℕ,
        lowBackNode N s % 2 = 1 ∧
        (1 ≤ s → lowBackNode N s % 9 = 2) ∧
        syracuse (lowBackNode N (s + 1)) = lowBackNode N s ∧
        stepVal (lowBackNode N (s + 1)) = lowBackVal s (lowBackNode N s) ∧
        lowBackVal s (lowBackNode N s) % 2 = 1 ∧
        3 ≤ lowBackVal s (lowBackNode N s) := by
    intro s
    induction s with
    | zero =>
      have hv0 : lowBackVal 0 (lowBackNode N 0) = 7 := rfl
      have hmod7 : (128 * matchedEndpoint N) % 27 = 7 := by omega
      have h3_1 : 3 * lowBackNode N 1 + 1 = 2 ^ 7 * matchedEndpoint N := by
        show 3 * ((128 * matchedEndpoint N - 1) / 3) + 1 = 128 * matchedEndpoint N
        omega
      obtain ⟨hsyr1, hval1⟩ := syracuse_eq_of_three_mul_add_one hy_odd h3_1
      rw [hv0]
      exact ⟨hy_odd, fun h => by omega, hsyr1, hval1, by decide, by decide⟩
    | succ s ih =>
      -- We know `z = lowBackNode N (s + 1)` has `z % 2 = 1` and `z % 9 = 2`!
      have hz_odd : lowBackNode N (s + 1) % 2 = 1 := by
        cases s with
        | zero =>
          change lowBackNode N 1 % 2 = 1
          have hmod7 : (128 * matchedEndpoint N) % 27 = 7 := by omega
          have h3_1 : 3 * lowBackNode N 1 + 1 = 128 * matchedEndpoint N := by
            show 3 * ((128 * matchedEndpoint N - 1) / 3) + 1 = 128 * matchedEndpoint N
            omega
          omega
        | succ s' =>
          have hz'_odd := ih.1
          have hz'_9 := ih.2.1 (by omega)
          exact (lowLiftVal_spec hz'_odd hz'_9).2.2.2.2.1
      have hz_9 : lowBackNode N (s + 1) % 9 = 2 := by
        cases s with
        | zero =>
          change lowBackNode N 1 % 9 = 2
          have hmod7 : (128 * matchedEndpoint N) % 27 = 7 := by omega
          have h3_1 : 3 * lowBackNode N 1 + 1 = 128 * matchedEndpoint N := by
            show 3 * ((128 * matchedEndpoint N - 1) / 3) + 1 = 128 * matchedEndpoint N
            omega
          omega
        | succ s' =>
          have hz'_odd := ih.1
          have hz'_9 := ih.2.1 (by omega)
          exact (lowLiftVal_spec hz'_odd hz'_9).2.2.2.2.2.1
      have hlift := lowLiftVal_spec hz_odd hz_9
      have hv_eq : lowBackVal (s + 1) (lowBackNode N (s + 1)) =
          lowLiftVal (lowBackNode N (s + 1)) := rfl
      have hnext_eq :
          lowBackNode N (s + 2) =
            (2 ^ lowLiftVal (lowBackNode N (s + 1)) * lowBackNode N (s + 1) - 1) / 3 := rfl
      have hq_mem := hlift.1
      have hq_props : lowLiftVal (lowBackNode N (s + 1)) % 2 = 1 ∧
          3 ≤ lowLiftVal (lowBackNode N (s + 1)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
        rcases hq_mem with h3 | h9 | h15 <;> omega
      rw [hv_eq, hnext_eq]
      exact ⟨hz_odd, fun _ => hz_9, hlift.2.2.2.2.2.2.1, hlift.2.2.2.2.2.2.2,
        hq_props.1, hq_props.2⟩
  -- Exact step equation `3 * lowBackNode N (s + 1) + 1 = 2 ^ q_s * lowBackNode N s`
  have h3_eq : ∀ s : ℕ,
      3 * lowBackNode N (s + 1) + 1 =
        2 ^ lowBackVal s (lowBackNode N s) * lowBackNode N s := by
    intro s
    have hsp := hnode_all s
    have hmul := (two_pow_stepVal_mul_syracuse (lowBackNode N (s + 1))).symm
    rwa [hsp.2.2.1, hsp.2.2.2.1] at hmul
  -- Upper bound `lowBackNode N s < 2 ^ (lowBackDur N s + 1) * 3 ^ (N - s)` for `s ≤ N`
  have hlt_bound : ∀ s ≤ N,
      lowBackNode N s < 2 ^ (lowBackDur N s + 1) * 3 ^ (N - s) := by
    intro s
    induction s with
    | zero =>
      intro _
      change 2 * 3 ^ N - 1 < 2 ^ 1 * 3 ^ N
      have : 0 < 3 ^ N := by positivity
      omega
    | succ s ih =>
      intro hs1
      have hprev := ih (by omega)
      have h3 := h3_eq s
      let q := lowBackVal s (lowBackNode N s)
      have hq_pos : 1 ≤ 2 ^ q := Nat.one_le_pow _ _ (by decide)
      have hdur : lowBackDur N (s + 1) + 1 = (lowBackDur N s + 1) + q := by
        show lowBackDur N s + q + 1 = (lowBackDur N s + 1) + q; omega
      have hpow3 : 3 ^ (N - s) = 3 * 3 ^ (N - (s + 1)) := by
        conv_lhs => rw [show N - s = (N - (s + 1)) + 1 by omega, pow_succ']
      have hmul :
          2 ^ q * lowBackNode N s ≤
            2 ^ q * (2 ^ (lowBackDur N s + 1) * 3 ^ (N - s) - 1) :=
        Nat.mul_le_mul_left (2 ^ q) (by omega)
      have hrhs_id :
          2 ^ q * (2 ^ (lowBackDur N s + 1) * 3 ^ (N - s)) =
            3 * (2 ^ (lowBackDur N (s + 1) + 1) * 3 ^ (N - (s + 1))) := by
        rw [hdur, pow_add, hpow3]; ring
      have hpos_p : 0 < 2 ^ (lowBackDur N s + 1) * 3 ^ (N - s) := by positivity
      have hsub_mul :
          2 ^ q * (2 ^ (lowBackDur N s + 1) * 3 ^ (N - s) - 1) + 2 ^ q =
            2 ^ q * (2 ^ (lowBackDur N s + 1) * 3 ^ (N - s)) := by
        rw [Nat.mul_sub_left_distrib, mul_one,
          Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hpos_p)]
      have hsum_le :
          3 * lowBackNode N (s + 1) + 1 + 2 ^ q ≤
            3 * (2 ^ (lowBackDur N (s + 1) + 1) * 3 ^ (N - (s + 1))) := by
        rw [h3, ← hrhs_id, ← hsub_mul]
        exact Nat.add_le_add_right hmul (2 ^ q)
      omega
  -- Defect bound `32 * 3^s * D_s + 7 * 3^s ≤ 39 * 2^(E_s)` for `1 ≤ s ≤ N`
  have hdefect : ∀ s : ℕ, 1 ≤ s → s ≤ N →
      32 * 3 ^ s * (2 ^ (lowBackDur N s + 1) * 3 ^ (N - s) - lowBackNode N s) + 7 * 3 ^ s ≤
        39 * 2 ^ lowBackDur N s := by
    intro s hs1
    induction s with
    | zero => omega
    | succ s ih =>
      intro hsN
      cases s with
      | zero =>
        -- `s + 1 = 1`: `E_1 = 7`, `3 * z_1 + 1 = 128 * (2 * 3^N - 1)`, so `D_1 = 43`!
        have h3_0 := h3_eq 0
        have hv0 : lowBackVal 0 (lowBackNode N 0) = 7 := rfl
        have hdur1 : lowBackDur N 1 = 7 := rfl
        have hz0 : lowBackNode N 0 = 2 * 3 ^ N - 1 := rfl
        rw [hv0, hz0] at h3_0
        change 3 * lowBackNode N 1 + 1 = 128 * (2 * 3 ^ N - 1) at h3_0
        have hpow3N : 3 ^ N = 3 * 3 ^ (N - 1) := by
          conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
        have h3_z1 : 3 * lowBackNode N 1 = 256 * (3 * 3 ^ (N - 1)) - 129 := by
          rw [← hpow3N]
          have : 0 < 3 ^ N := by positivity
          omega
        have hD1 : 2 ^ (lowBackDur N 1 + 1) * 3 ^ (N - 1) - lowBackNode N 1 = 43 := by
          rw [hdur1]
          change 256 * 3 ^ (N - 1) - lowBackNode N 1 = 43
          omega
        rw [hD1, hdur1]
        decide
      | succ s' =>
        let m := s' + 1
        have hm1 : 1 ≤ m := by omega
        have hprev := ih hm1 (by omega)
        let D_m := 2 ^ (lowBackDur N m + 1) * 3 ^ (N - m) - lowBackNode N m
        let D_next := 2 ^ (lowBackDur N (m + 1) + 1) * 3 ^ (N - (m + 1)) - lowBackNode N (m + 1)
        let q := lowBackVal m (lowBackNode N m)
        have hq_ge3 : 3 ≤ q := (hnode_all m).2.2.2.2.2
        have h2q_ge8 : 8 ≤ 2 ^ q := by
          calc
            8 = 2 ^ 3 := by decide
            _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq_ge3
        -- Exact recurrence `3 * D_next = 2 ^ q * D_m + 1`!
        have hD_rec : 3 * D_next = 2 ^ q * D_m + 1 := by
          have h3_m := h3_eq m
          have hlt_m := hlt_bound m (by omega)
          have hlt_next := hlt_bound (m + 1) hsN
          have hdur_m : lowBackDur N (m + 1) + 1 = (lowBackDur N m + 1) + q := by
            show lowBackDur N m + q + 1 = (lowBackDur N m + 1) + q; omega
          have hpow3_m : 3 ^ (N - m) = 3 * 3 ^ (N - (m + 1)) := by
            conv_lhs => rw [show N - m = (N - (m + 1)) + 1 by omega, pow_succ']
          have htop :
              3 * (2 ^ (lowBackDur N (m + 1) + 1) * 3 ^ (N - (m + 1))) =
                2 ^ q * (2 ^ (lowBackDur N m + 1) * 3 ^ (N - m)) := by
            rw [hdur_m, pow_add, hpow3_m]; ring
          dsimp only [D_m, D_next, q] at htop h3_m ⊢
          rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, htop]
          omega
        change 32 * 3 ^ (m + 1) * D_next + 7 * 3 ^ (m + 1) ≤ 39 * 2 ^ lowBackDur N (m + 1)
        have hdur_eq : 2 ^ lowBackDur N (m + 1) = 2 ^ q * 2 ^ lowBackDur N m := by
          show 2 ^ (lowBackDur N m + q) = 2 ^ q * 2 ^ lowBackDur N m
          rw [pow_add, mul_comm]
        calc
          32 * 3 ^ (m + 1) * D_next + 7 * 3 ^ (m + 1)
              = 32 * 3 ^ m * (3 * D_next) + 21 * 3 ^ m := by rw [pow_succ]; ring
          _ = 32 * 3 ^ m * (2 ^ q * D_m + 1) + 21 * 3 ^ m := by rw [hD_rec]
          _ = 2 ^ q * (32 * 3 ^ m * D_m) + 53 * 3 ^ m := by ring
          _ ≤ 2 ^ q * (32 * 3 ^ m * D_m) + 56 * 3 ^ m := by
                have : 0 < 3 ^ m := by positivity
                omega
          _ ≤ 2 ^ q * (32 * 3 ^ m * D_m) + 2 ^ q * (7 * 3 ^ m) := by
                have h56 : 56 * 3 ^ m = 8 * (7 * 3 ^ m) := by ring
                rw [h56]
                exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h2q_ge8) _
          _ = 2 ^ q * (32 * 3 ^ m * D_m + 7 * 3 ^ m) := by ring
          _ ≤ 2 ^ q * (39 * 2 ^ lowBackDur N m) := Nat.mul_le_mul_left (2 ^ q) hprev
          _ = 39 * 2 ^ lowBackDur N (m + 1) := by rw [hdur_eq]; ring
  exact ⟨hnode_all, hlt_bound, hdefect⟩

/-- Forward Syracuse trajectory of `lowStart N` for `N ≥ 3`:
`syracuse^[i] (lowStart N) = lowBackNode N (N - i)` for `0 ≤ i ≤ N`, reaching `matchedEndpoint N`
at `i = N` in `matchedDuration N` shortcut steps with all valuations odd! -/
lemma lowStart_trajectory_spec {N : ℕ} (hN : 3 ≤ N) :
    lowStart N % 2 = 1 ∧
    (∀ i ≤ N, syracuse^[i] (lowStart N) = lowBackNode N (N - i)) ∧
    syracuse^[N] (lowStart N) = matchedEndpoint N ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ N →
      stepVal (syracuse^[i - 1] (lowStart N)) =
        lowBackVal (N - i) (lowBackNode N (N - i)) ∧
      stepVal (syracuse^[i - 1] (lowStart N)) % 2 = 1 ∧
      3 ≤ stepVal (syracuse^[i - 1] (lowStart N))) ∧
    (∑ i ∈ Finset.Icc 1 N, stepVal (syracuse^[i - 1] (lowStart N))) = matchedDuration N ∧
    3 * N + 4 ≤ matchedDuration N ∧
    (matchedDuration N - N + 1) % 2 = 1 := by
  obtain ⟨hnode, _, _⟩ := lowBackNode_spec hN
  have hL_odd : lowStart N % 2 = 1 := (hnode N).1
  have hit : ∀ i ≤ N, syracuse^[i] (lowStart N) = lowBackNode N (N - i) := by
    intro i
    induction i with
    | zero => intro _; simp [lowStart]
    | succ i ih =>
      intro hi1
      rw [Function.iterate_succ_apply', ih (by omega),
        show N - i = (N - (i + 1)) + 1 by omega, (hnode (N - (i + 1))).2.2.1]
  have hend : syracuse^[N] (lowStart N) = matchedEndpoint N := by
    rw [hit N le_rfl, Nat.sub_self]; rfl
  have hvals : ∀ i : ℕ, 1 ≤ i → i ≤ N →
      stepVal (syracuse^[i - 1] (lowStart N)) =
        lowBackVal (N - i) (lowBackNode N (N - i)) ∧
      stepVal (syracuse^[i - 1] (lowStart N)) % 2 = 1 ∧
      3 ≤ stepVal (syracuse^[i - 1] (lowStart N)) := by
    intro i hi1 hiN
    rw [hit (i - 1) (by omega), show N - (i - 1) = (N - i) + 1 by omega]
    exact ⟨(hnode (N - i)).2.2.2.1,
      by rw [(hnode (N - i)).2.2.2.1]; exact (hnode (N - i)).2.2.2.2.1,
      by rw [(hnode (N - i)).2.2.2.1]; exact (hnode (N - i)).2.2.2.2.2⟩
  -- Sum of stepVals equals `lowBackDur N N = matchedDuration N`
  have hdur_sum :
      ∀ k ≤ N,
        (∑ i ∈ Finset.Icc (N - k + 1) N, stepVal (syracuse^[i - 1] (lowStart N))) =
          lowBackDur N k ∧
        3 * k + (if 1 ≤ k then 4 else 0) ≤ lowBackDur N k ∧
        lowBackDur N k % 2 = k % 2 := by
    intro k
    induction k with
    | zero =>
      intro _
      have hempty : Finset.Icc (N + 1) N = ∅ := by
        ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [Nat.sub_zero, hempty]
      simp [lowBackDur]
    | succ k ih =>
      intro hk1
      obtain ⟨hsum_k, hge_k, hpar_k⟩ := ih (by omega)
      have hins : Finset.Icc (N - (k + 1) + 1) N =
          insert (N - k) (Finset.Icc (N - k + 1) N) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : N - k ∉ Finset.Icc (N - k + 1) N := by simp only [Finset.mem_Icc]; omega
      rw [hins, Finset.sum_insert hnot, hsum_k]
      have hvk := hvals (N - k) (by omega) (by omega)
      rw [show N - (N - k) = k by omega] at hvk
      rw [hvk.1]
      have hsum_eq : lowBackVal k (lowBackNode N k) + lowBackDur N k = lowBackDur N (k + 1) := by
        show lowBackVal k (lowBackNode N k) + lowBackDur N k =
          lowBackDur N k + lowBackVal k (lowBackNode N k)
        ring
      rw [hsum_eq]
      have hvk_odd : lowBackVal k (lowBackNode N k) % 2 = 1 := (hnode k).2.2.2.2.1
      have hvk_ge3 : 3 ≤ lowBackVal k (lowBackNode N k) := (hnode k).2.2.2.2.2
      refine ⟨rfl, ?_, ?_⟩
      · cases k with
        | zero =>
          show 3 * 1 + 4 ≤ 0 + lowBackVal 0 (lowBackNode N 0)
          have : lowBackVal 0 (lowBackNode N 0) = 7 := rfl
          omega
        | succ k' =>
          change 3 * (k' + 2) + 4 ≤ lowBackDur N (k' + 1) + lowBackVal (k' + 1) _
          rw [if_pos (by omega : 1 ≤ k' + 1)] at hge_k
          omega
      · change (lowBackDur N k + lowBackVal k (lowBackNode N k)) % 2 = (k + 1) % 2
        omega
  obtain ⟨hsumN, hgeN, hparN⟩ := hdur_sum N le_rfl
  rw [Nat.sub_self, zero_add] at hsumN
  rw [if_pos (by omega : 1 ≤ N)] at hgeN
  exact ⟨hL_odd, hit, hend, hvals, hsumN, hgeN,
    by unfold matchedDuration; omega⟩

/-- Forward Syracuse and all-odd `T₁` trajectory of `highStart N` (`B_*`) for `N ≥ 3`
(`W1705` §6 lines 183–189). -/
lemma highStart_trajectory_spec {N : ℕ} (hN : 3 ≤ N) :
    3 * highStart N + 1 = 2 ^ (matchedDuration N - N + 1) * highPeakStart N ∧
    highStart N % 2 = 1 ∧
    syracuse (highStart N) = highPeakStart N ∧
    stepVal (highStart N) = matchedDuration N - N + 1 ∧
    (∀ k ≤ N - 1,
      T₁^[k] (highPeakStart N) = 3 ^ (k + 1) * 2 ^ (N - k) - 1 ∧
      T₁^[k] (highPeakStart N) % 2 = 1 ∧
      T₁^[k] (highPeakStart N) % 3 = 2) ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ N →
      syracuse^[i] (highStart N) = 3 ^ i * 2 ^ (N - i + 1) - 1 ∧
      syracuse^[i] (highStart N) % 2 = 1 ∧
      syracuse^[i] (highStart N) % 3 = 2) ∧
    syracuse^[N] (highStart N) = matchedEndpoint N ∧
    (∀ i : ℕ, 2 ≤ i → i ≤ N → stepVal (syracuse^[i - 1] (highStart N)) = 1) ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ N → stepVal (syracuse^[i - 1] (highStart N)) % 2 = 1) ∧
    (∑ i ∈ Finset.Icc 1 N, stepVal (syracuse^[i - 1] (highStart N))) = matchedDuration N := by
  have hL_spec := lowStart_trajectory_spec hN
  have hdur_ge : 3 * N + 4 ≤ matchedDuration N := hL_spec.2.2.2.2.2.1
  have hq1_odd : (matchedDuration N - N + 1) % 2 = 1 := hL_spec.2.2.2.2.2.2
  have hq1_ge1 : 1 ≤ matchedDuration N - N + 1 := by omega
  have hw_odd : highPeakStart N % 2 = 1 := by
    unfold highPeakStart
    rw [show N = (N - 1) + 1 by omega, pow_succ']
    have : 0 < 2 ^ (N - 1) := by positivity
    omega
  have hw_mod3 : highPeakStart N % 3 = 2 := by
    unfold highPeakStart
    have : 0 < 2 ^ N := by positivity
    omega
  have hpow2_mod3 : 2 ^ (matchedDuration N - N + 1) % 3 = 2 := by
    have hq_split : matchedDuration N - N + 1 = 2 * ((matchedDuration N - N + 1) / 2) + 1 := by
      omega
    rw [hq_split, pow_add, pow_mul]
    have h4 : ∀ m : ℕ, (2 ^ 2) ^ m % 3 = 1 := by
      intro m; induction m with | zero => decide | succ m ih => rw [pow_succ]; omega
    rw [Nat.mul_mod, h4]
    decide
  have hprod_mod3 : (2 ^ (matchedDuration N - N + 1) * highPeakStart N) % 3 = 1 := by
    rw [Nat.mul_mod, hpow2_mod3, hw_mod3]
  have hprod_pos : 0 < 2 ^ (matchedDuration N - N + 1) * highPeakStart N := by
    have : 0 < highPeakStart N := by omega
    positivity
  have h3B : 3 * highStart N + 1 = 2 ^ (matchedDuration N - N + 1) * highPeakStart N := by
    unfold highStart; omega
  have hB_odd : highStart N % 2 = 1 := by
    have hev : (2 ^ (matchedDuration N - N + 1) * highPeakStart N) % 2 = 0 := by
      rw [show matchedDuration N - N + 1 = (matchedDuration N - N) + 1 by omega,
        pow_succ', mul_assoc]
      omega
    omega
  obtain ⟨hsyr_B, hval_B⟩ := syracuse_eq_of_three_mul_add_one hw_odd h3B
  -- All-odd `T₁` chain from `w_* = highPeakStart N`
  have hpeak_chain : ∀ k ≤ N - 1,
      T₁^[k] (highPeakStart N) = 3 ^ (k + 1) * 2 ^ (N - k) - 1 ∧
      T₁^[k] (highPeakStart N) % 2 = 1 ∧
      T₁^[k] (highPeakStart N) % 3 = 2 := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨by simp [highPeakStart], hw_odd, hw_mod3⟩
    | succ k ih =>
      intro hk1
      obtain ⟨heq_k, hod_k, _⟩ := ih (by omega)
      have hstep : T₁ (T₁^[k] (highPeakStart N)) = 3 ^ (k + 2) * 2 ^ (N - (k + 1)) - 1 := by
        rw [T₁_odd hod_k, heq_k]
        have hpos_k : 0 < 3 ^ (k + 1) * 2 ^ (N - k) := by positivity
        have hpow2 : 2 ^ (N - k) = 2 * 2 ^ (N - (k + 1)) := by
          conv_lhs => rw [show N - k = (N - (k + 1)) + 1 by omega, pow_succ']
        have h3_mul : 3 * (3 ^ (k + 1) * 2 ^ (N - k) - 1) + 1 =
            2 * (3 ^ (k + 2) * 2 ^ (N - (k + 1)) - 1) := by
          have hpos_next : 0 < 3 ^ (k + 2) * 2 ^ (N - (k + 1)) := by positivity
          have hid : 3 * (3 ^ (k + 1) * 2 ^ (N - k)) =
              2 * (3 ^ (k + 2) * 2 ^ (N - (k + 1))) := by
            rw [hpow2, show k + 2 = (k + 1) + 1 by omega, pow_succ]; ring
          rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, mul_one, mul_one, hid]
          omega
        rw [h3_mul, Nat.mul_div_right _ (by decide)]
      rw [Function.iterate_succ_apply', hstep]
      have hod_next : (3 ^ (k + 2) * 2 ^ (N - (k + 1)) - 1) % 2 = 1 := by
        have h2_p : 2 ^ (N - (k + 1)) = 2 * 2 ^ (N - (k + 1) - 1) := by
          conv_lhs => rw [show N - (k + 1) = (N - (k + 1) - 1) + 1 by omega, pow_succ']
        have hev_p : 3 ^ (k + 2) * 2 ^ (N - (k + 1)) =
            2 * (3 ^ (k + 2) * 2 ^ (N - (k + 1) - 1)) := by
          rw [h2_p]; ring
        rw [hev_p]
        have : 0 < 3 ^ (k + 2) * 2 ^ (N - (k + 1) - 1) := by positivity
        omega
      have hmod3_next : (3 ^ (k + 2) * 2 ^ (N - (k + 1)) - 1) % 3 = 2 := by
        have h3_p : 3 ^ (k + 2) * 2 ^ (N - (k + 1)) =
            3 * (3 ^ (k + 1) * 2 ^ (N - (k + 1))) := by
          rw [show k + 2 = (k + 1) + 1 by omega, pow_succ']; ring
        rw [h3_p]
        have : 0 < 3 ^ (k + 1) * 2 ^ (N - (k + 1)) := by positivity
        omega
      exact ⟨rfl, hod_next, hmod3_next⟩
  have hall_odd_peak : ∀ j ≤ N - 1, T₁^[j] (highPeakStart N) % 2 = 1 :=
    fun j hj => (hpeak_chain j hj).2.1
  have hchain_id := all_odd_chain_identities hall_odd_peak
  have hsyr_i : ∀ i : ℕ, 1 ≤ i → i ≤ N →
      syracuse^[i] (highStart N) = 3 ^ i * 2 ^ (N - i + 1) - 1 ∧
      syracuse^[i] (highStart N) % 2 = 1 ∧
      syracuse^[i] (highStart N) % 3 = 2 := by
    intro i hi1 hiN
    have hi_eq : i = (i - 1) + 1 := by omega
    have hit_eq : syracuse^[i] (highStart N) = T₁^[i - 1] (highPeakStart N) := by
      conv_lhs => rw [hi_eq]
      rw [Function.iterate_succ_apply, hsyr_B, (hchain_id (i - 1) (by omega)).2.2.2.1]
    rw [hit_eq]
    have hpc := hpeak_chain (i - 1) (by omega)
    rwa [show i - 1 + 1 = i by omega, show N - (i - 1) = N - i + 1 by omega] at hpc
  have hend_B : syracuse^[N] (highStart N) = matchedEndpoint N := by
    rw [(hsyr_i N (by omega) le_rfl).1, show N - N + 1 = 1 by omega, pow_one, mul_comm]
    rfl
  have hval_1 : ∀ i : ℕ, 2 ≤ i → i ≤ N → stepVal (syracuse^[i - 1] (highStart N)) = 1 := by
    intro i hi2 hiN
    have hs1 := (hsyr_i (i - 1) (by omega) (by omega)).1
    have hs2 := (hsyr_i i (by omega) hiN).1
    have hod2 := (hsyr_i i (by omega) hiN).2.1
    have h3_step : 3 * syracuse^[i - 1] (highStart N) + 1 = 2 ^ 1 * syracuse^[i] (highStart N) := by
      rw [hs1, hs2, pow_one]
      have hpos1 : 0 < 3 ^ (i - 1) * 2 ^ (N - (i - 1) + 1) := by positivity
      have hpos2 : 0 < 3 ^ i * 2 ^ (N - i + 1) := by positivity
      have hid : 3 * (3 ^ (i - 1) * 2 ^ (N - (i - 1) + 1)) =
          2 * (3 ^ i * 2 ^ (N - i + 1)) := by
        have h2_pow : 2 ^ (N - (i - 1) + 1) = 2 * 2 ^ (N - i + 1) := by
          conv_lhs => rw [show N - (i - 1) + 1 = (N - i + 1) + 1 by omega, pow_succ']
        have h3_pow : 3 ^ i = 3 * 3 ^ (i - 1) := by
          conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
        rw [h2_pow, h3_pow]
        ring
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, mul_one, mul_one, hid]
      omega
    exact (syracuse_eq_of_three_mul_add_one hod2 h3_step).2
  have hval_odd : ∀ i : ℕ, 1 ≤ i → i ≤ N → stepVal (syracuse^[i - 1] (highStart N)) % 2 = 1 := by
    intro i hi1 hiN
    by_cases hi_eq1 : i = 1
    · subst hi_eq1; simpa [hval_B] using hq1_odd
    · rw [hval_1 i (by omega) hiN]
  have hsum_B :
      (∑ i ∈ Finset.Icc 1 N, stepVal (syracuse^[i - 1] (highStart N))) = matchedDuration N := by
    have hins : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 N := by simp [Finset.mem_Icc]
    rw [hins, Finset.sum_insert hnot]
    have h1 : stepVal (syracuse^[1 - 1] (highStart N)) = matchedDuration N - N + 1 := by
      simpa using hval_B
    have htail : ∑ i ∈ Finset.Icc 2 N, stepVal (syracuse^[i - 1] (highStart N)) = N - 1 := by
      calc
        ∑ i ∈ Finset.Icc 2 N, stepVal (syracuse^[i - 1] (highStart N))
            = ∑ _i ∈ Finset.Icc 2 N, (1 : ℕ) :=
              Finset.sum_congr rfl fun i hi =>
                hval_1 i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
        _ = N - 1 := by rw [Finset.sum_const, Nat.card_Icc]; simp
    rw [h1, htail]
    omega
  exact ⟨h3B, hB_odd, hsyr_B, hval_B, hpeak_chain, hsyr_i, hend_B, hval_1, hval_odd, hsum_B⟩

/-- **Universal `N ≥ 3` Matched-Descending-Pair Obstruction (`W1705` §1 line 13 & §6, sharpened
from `N ≥ 4` to the exact threshold `N ≥ 3` per Wave-10 Referee Audit §3)**:
for **every** `N ≥ 3` (including `N = 3, y = 53`), `L = lowStart N` and `B_* = highStart N` satisfy:
1. **Matched Aggregate & Bitwise Invariants**: both are odd, take `E = matchedDuration N` shortcut
   steps with `N` odd departures and **every** odd-step valuation odd, land on the same endpoint
   `y = matchedEndpoint N = 2 · 3^N - 1`, both strictly descend (`y < Z - 2^(E + 1 - N) < B_* < L < Z`
   where `Z = 2^(E + 1)`), satisfy `(L - B_*) * 2^N < L`, and share `(E + 1)`-bit length and
   top `N` leading bits all `1` (`B_* / 2^(E + 1 - N) = L / 2^(E + 1 - N) = 2^N - 1`);
2. **Opposite Policy-Free Minimum Ordered Scores (`2` vs `N`)**:
   - For **every** policy `pol` and **every** `sched : OrderedSchedule N`,
     `2 ≤ orderedScore pol L sched` (positions `N - 1` and `N` are forced to pass), and
     `oneStepOptSchedule L N` achieves **`orderedScore pol L (oneStepOptSchedule L N) = 2`**;
   - For **every** policy `pol` and **every** `sched : OrderedSchedule N`,
     **`orderedScore pol B_* sched = N`** (every position `1, ..., N` passes);
3. **Identical Endpoint-Schedule Behavior**: under `endpointSchedule N` (`j_i = N`), `L` and `B_*`
   have identical observation sets `U_i` and **both score `N`** under every policy `pol`! -/
theorem matched_pair_horizon_obstruction {N : ℕ} (hN : 3 ≤ N) :
    let y := matchedEndpoint N
    let E := matchedDuration N
    let Z := 2 ^ (E + 1)
    let L := lowStart N
    let B := highStart N
    -- (1) Parity, shared endpoint, shared odd count & shortcut duration, odd valuations
    L % 2 = 1 ∧ B % 2 = 1 ∧
    syracuse^[N] L = y ∧ syracuse^[N] B = y ∧
    arrivalAge L N = E ∧ arrivalAge B N = E ∧
    T₁^[E] L = y ∧ oddCount L E = N ∧
    T₁^[E] B = y ∧ oddCount B E = N ∧
    (∀ i ∈ Finset.Icc 1 N,
      stepVal (syracuse^[i - 1] L) % 2 = 1 ∧ stepVal (syracuse^[i - 1] B) % 2 = 1) ∧
    -- (2) Strict descent, bit length `E + 1`, leading `N` bits `2^N - 1`, and relative gap `< 2^{-N}`
    y < Z - 2 ^ (E + 1 - N) ∧
    Z - 2 ^ (E + 1 - N) < B ∧
    B < L ∧
    L < Z ∧
    (L - B) * 2 ^ N < L ∧
    B / 2 ^ (E + 1 - N) = 2 ^ N - 1 ∧
    L / 2 ^ (E + 1 - N) = 2 ^ N - 1 ∧
    -- (3) Exact policy-free minimum scores `2` and `N`, plus common score `N` at `endpointSchedule N`
    (∀ pol : Policy,
      orderedScore pol L (oneStepOptSchedule L N) = 2 ∧
      (∀ sched : OrderedSchedule N, 2 ≤ orderedScore pol L sched) ∧
      (∀ sched : OrderedSchedule N, orderedScore pol B sched = N) ∧
      (∀ i ∈ Finset.Icc 1 N,
        obsStarts L (endpointSchedule N) i = obsStarts B (endpointSchedule N) i) ∧
      orderedScore pol L (endpointSchedule N) = N ∧
      orderedScore pol B (endpointSchedule N) = N) := by
  intro y E Z L B
  obtain ⟨hnode, hlt_back, hdef_back⟩ := lowBackNode_spec hN
  obtain ⟨hL_odd, hL_syr, hL_end, hL_vals, hL_sum, hE_ge, _⟩ := lowStart_trajectory_spec hN
  obtain ⟨h3B, hB_odd, hsyr_B1, _, hpeak_chain, hB_syr, hB_end, _, hB_val_odd, hB_sum⟩ :=
    highStart_trajectory_spec hN
  obtain ⟨hy_odd, _, hy9, hy3⟩ := matchedEndpoint_props hN
  -- `arrivalAge L N = E` and `arrivalAge B N = E`
  have hIcc_range : ∀ f : ℕ → ℕ, ∑ i ∈ Finset.Icc 1 N, f (i - 1) = ∑ s ∈ Finset.range N, f s := by
    intro f
    have himg : Finset.Icc 1 N = (Finset.range N).image (· + 1) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun hx => ⟨x - 1, by omega, by omega⟩, fun ⟨s, hs, hx⟩ => by omega⟩
    rw [himg, Finset.sum_image (fun a _ b _ h => by omega)]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp
  have harr_L : arrivalAge L N = E := by
    unfold arrivalAge
    rw [padicValNat_of_odd hL_odd, oddPart_of_odd hL_odd, zero_add, ← hIcc_range]
    exact hL_sum
  have harr_B : arrivalAge B N = E := by
    unfold arrivalAge
    rw [padicValNat_of_odd hB_odd, oddPart_of_odd hB_odd, zero_add, ← hIcc_range]
    exact hB_sum
  have hL_pos : 0 < L := by omega
  have hB_pos : 0 < B := by omega
  obtain ⟨hL_T₁, hL_cnt⟩ :=
    (unique_arrival_age_iff hL_pos hy_odd N E).mpr
      ⟨by rw [oddPart_of_odd hL_odd]; exact hL_end, harr_L.symm⟩
  obtain ⟨hB_T₁, hB_cnt⟩ :=
    (unique_arrival_age_iff hB_pos hy_odd N E).mpr
      ⟨by rw [oddPart_of_odd hB_odd]; exact hB_end, harr_B.symm⟩
  -- Bitwise and ordering bounds `y < Z - 2^(E+1-N) < B < L < Z` and `(L - B) * 2^N < L`
  have hZ_split : Z = 2 ^ N * 2 ^ (E + 1 - N) := by
    dsimp only [Z]
    rw [← pow_add, show N + (E + 1 - N) = E + 1 by omega]
  have hshift_ge : 2 ^ 11 ≤ 2 ^ (E + 1 - N) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h2N_ge8 : 8 ≤ 2 ^ N :=
    calc 8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) hN
  have hy_lt_shell : y < Z - 2 ^ (E + 1 - N) := by
    -- `3^N ≤ 8^N = 2^(3N)`, so `y < 2 * 2^(3N) = 2^(3N + 1) ≤ 2^E ≤ Z - 2^(E + 1 - N)`
    have h3_le_8 : ∀ k : ℕ, 3 ^ k ≤ 2 ^ (3 * k) := by
      intro k
      induction k with
      | zero => decide
      | succ k ih =>
        rw [pow_succ, show 3 * (k + 1) = 3 * k + 3 by omega, pow_add]
        have : 2 ^ 3 = 8 := by decide
        omega
    have hy_lt_2E : y < 2 ^ E := by
      dsimp only [y, matchedEndpoint]
      have h1 := h3_le_8 N
      have h2 : 2 * 2 ^ (3 * N) ≤ 2 ^ E := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have : 0 < 3 ^ N := by positivity
      omega
    have h2E_le : 2 ^ E ≤ Z - 2 ^ (E + 1 - N) := by
      have hZ_2E : Z = 2 * 2 ^ E := by dsimp only [Z]; rw [pow_succ']
      have hsub_le : 2 ^ (E + 1 - N) ≤ 2 ^ E :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact lt_of_lt_of_le hy_lt_2E h2E_le
  -- Exact identity `3 * B + 1 = 3 * Z - 2 ^ (E + 1 - N)`
  have h3B_Z : 3 * B + 1 + 2 ^ (E + 1 - N) = 3 * Z := by
    have h1 : 2 ^ (E - N + 1) * highPeakStart N + 2 ^ (E - N + 1) =
        2 ^ (E - N + 1) * (3 * 2 ^ N) := by
      unfold highPeakStart
      have hpos : 0 < 3 * 2 ^ N := by positivity
      rw [Nat.mul_sub_left_distrib, mul_one,
        Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hpos)]
    have h2 : 2 ^ (E - N + 1) * (3 * 2 ^ N) = 3 * Z := by
      rw [show E - N + 1 = E + 1 - N by omega, hZ_split]
      ring
    have h3B' : 3 * B + 1 = 2 ^ (E - N + 1) * highPeakStart N := h3B
    have hexp_eq : 2 ^ (E + 1 - N) = 2 ^ (E - N + 1) := by
      rw [show E + 1 - N = E - N + 1 by omega]
    rw [h3B', hexp_eq, h1, h2]
  have hshell_lt_B : Z - 2 ^ (E + 1 - N) < B := by
    have hle_Z : 2 ^ (E + 1 - N) ≤ Z := by
      rw [hZ_split]; exact le_mul_of_one_le_left (by positivity) (by omega)
    omega
  have hL_lt_Z : L < Z := by
    have h := hlt_back N le_rfl
    rw [Nat.sub_self, pow_zero, mul_one] at h
    exact h
  -- Defect comparison `Z - L < Z - B` via `64 * 3^N * (Z - L) < 39 * Z` and `39 * 3 * 2^N < 64 * 3^N`
  have h64_def : 64 * 3 ^ N * (Z - L) < 39 * Z := by
    have hd := hdef_back N (by omega) le_rfl
    rw [Nat.sub_self, pow_zero, mul_one] at hd
    change 32 * 3 ^ N * (Z - L) + 7 * 3 ^ N ≤ 39 * 2 ^ E at hd
    have hZ_2E : Z = 2 * 2 ^ E := by dsimp only [Z]; rw [pow_succ']
    have h3N_pos : 0 < 3 ^ N := by positivity
    have hmul2 : 64 * 3 ^ N * (Z - L) + 14 * 3 ^ N ≤ 39 * Z := by
      calc
        64 * 3 ^ N * (Z - L) + 14 * 3 ^ N
            = 2 * (32 * 3 ^ N * (Z - L) + 7 * 3 ^ N) := by ring
        _ ≤ 2 * (39 * 2 ^ E) := Nat.mul_le_mul_left 2 hd
        _ = 39 * Z := by rw [hZ_2E]; ring
    omega
  have h39_lt_64 : 39 * 3 * 2 ^ N < 64 * 3 ^ N := by
    have haux : ∀ d : ℕ, 39 * 3 * 2 ^ (3 + d) < 64 * 3 ^ (3 + d) := by
      intro d
      induction d with
      | zero => decide
      | succ d ih =>
        have hlhs : 39 * 3 * 2 ^ (3 + (d + 1)) = 2 * (39 * 3 * 2 ^ (3 + d)) := by
          rw [show 3 + (d + 1) = (3 + d) + 1 by omega, pow_succ]; ring
        have hrhs : 64 * 3 ^ (3 + (d + 1)) = 3 * (64 * 3 ^ (3 + d)) := by
          rw [show 3 + (d + 1) = (3 + d) + 1 by omega, pow_succ]; ring
        rw [hlhs, hrhs]
        omega
    simpa [show 3 + (N - 3) = N by omega] using haux (N - 3)
  have hZB_lower : Z < 3 * 2 ^ N * (Z - B) := by
    have h3ZB : 3 * (Z - B) = 2 ^ (E + 1 - N) + 1 := by omega
    calc
      Z = 2 ^ N * 2 ^ (E + 1 - N) := hZ_split
      _ < 2 ^ N * (2 ^ (E + 1 - N) + 1) :=
          Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by positivity)
      _ = 3 * 2 ^ N * (Z - B) := by rw [← h3ZB]; ring
  have hB_lt_L : B < L := by
    have hchain_def :
        64 * 3 ^ N * (Z - L) < 64 * 3 ^ N * (Z - B) := by
      calc
        64 * 3 ^ N * (Z - L)
            < 39 * Z := h64_def
        _ < 39 * (3 * 2 ^ N * (Z - B)) :=
              Nat.mul_lt_mul_of_pos_left hZB_lower (by decide)
        _ = (39 * 3 * 2 ^ N) * (Z - B) := by ring
        _ < (64 * 3 ^ N) * (Z - B) :=
              Nat.mul_lt_mul_of_pos_right h39_lt_64 (by omega)
    have hZL_lt_ZB : Z - L < Z - B := Nat.lt_of_mul_lt_mul_left hchain_def
    omega
  have hgap_lt : (L - B) * 2 ^ N < L := by
    have hLB_le : L - B ≤ Z - B - 1 := by omega
    have h3ZB : 3 * (Z - B) = 2 ^ (E + 1 - N) + 1 := by omega
    have h3ZB_m1 : 3 * (Z - B - 1) = 2 ^ (E + 1 - N) - 2 := by omega
    have h1 : 3 * ((L - B) * 2 ^ N) ≤ Z := by
      calc
        3 * ((L - B) * 2 ^ N)
            ≤ 3 * ((Z - B - 1) * 2 ^ N) :=
              Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right (2 ^ N) hLB_le)
        _ = 2 ^ N * (3 * (Z - B - 1)) := by ring
        _ = 2 ^ N * (2 ^ (E + 1 - N) - 2) := by rw [h3ZB_m1]
        _ ≤ 2 ^ N * 2 ^ (E + 1 - N) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = Z := hZ_split.symm
    have hZ_lt_3L : Z < 3 * L := by
      have hshell_ge : 2 ^ E ≤ Z - 2 ^ (E + 1 - N) := by
        have hZ_2E : Z = 2 * 2 ^ E := by dsimp only [Z]; rw [pow_succ']
        have hsub_le : 2 ^ (E + 1 - N) ≤ 2 ^ E :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hZ_2E : Z = 2 * 2 ^ E := by dsimp only [Z]; rw [pow_succ']
      omega
    omega
  -- Leading `N` bits `B / 2^(E + 1 - N) = L / 2^(E + 1 - N) = 2^N - 1`
  have htop_bits : ∀ x : ℕ, Z - 2 ^ (E + 1 - N) < x → x < Z →
      x / 2 ^ (E + 1 - N) = 2 ^ N - 1 := by
    intro x hlow_x hhigh_x
    have hlow_eq : Z - 2 ^ (E + 1 - N) = (2 ^ N - 1) * 2 ^ (E + 1 - N) := by
      rw [hZ_split, Nat.sub_one_mul]
    rw [hlow_eq] at hlow_x
    rw [hZ_split] at hhigh_x
    have hpow_pos : 0 < 2 ^ (E + 1 - N) := by positivity
    apply le_antisymm
    · exact Nat.le_sub_one_of_lt ((Nat.div_lt_iff_lt_mul hpow_pos).mpr hhigh_x)
    · exact (Nat.le_div_iff_mul_le hpow_pos).mpr (le_of_lt hlow_x)
  -- Score properties for `L` (`min = 2`), `B` (`= N`), and `endpointSchedule N` (`both = N`)
  have hL_odd' : L % 2 = 1 := hL_odd
  have hL_end' : syracuse^[N] L = y := hL_end
  have hB_end' : syracuse^[N] B = y := hB_end
  have hy9' : y % 9 = 8 := hy9
  have hy3' : y % 3 = 2 := hy3
  have hscores : ∀ pol : Policy,
      orderedScore pol L (oneStepOptSchedule L N) = 2 ∧
      (∀ sched : OrderedSchedule N, 2 ≤ orderedScore pol L sched) ∧
      (∀ sched : OrderedSchedule N, orderedScore pol B sched = N) ∧
      (∀ i ∈ Finset.Icc 1 N,
        obsStarts L (endpointSchedule N) i = obsStarts B (endpointSchedule N) i) ∧
      orderedScore pol L (endpointSchedule N) = N ∧
      orderedScore pol B (endpointSchedule N) = N := by
    intro pol
    -- 1. `orderedScore pol L (oneStepOptSchedule L N) = 2`: only `N - 1` and `N` pass!
    have hL_ri_9 : ∀ i : ℕ, 1 ≤ i → i < N → syracuse^[i] L % 9 = 2 := by
      intro i _ hilt
      change syracuse^[i] (lowStart N) % 9 = 2
      rw [hL_syr i (by omega)]
      exact (hnode (N - i)).2.1 (by omega)
    have hL_opt_2 : orderedScore pol L (oneStepOptSchedule L N) = 2 := by
      unfold orderedScore
      have hfilt :
          (Finset.Icc 1 N).filter (PositionPasses pol L (oneStepOptSchedule L N)) =
            ({N - 1, N} : Finset ℕ) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hi1, hiN⟩, hpass⟩
          by_cases hi_end : i = N - 1 ∨ i = N
          · exact hi_end
          · exfalso
            have hilt : i < N - 1 := by omega
            have hri_9 : syracuse^[i] L % 9 = 2 := hL_ri_9 i hi1 (by omega)
            have hri_3 : syracuse^[i] L % 3 = 2 := by omega
            have hj1 : (oneStepOptSchedule L N).j i = i + 1 := by
              unfold oneStepOptSchedule; dsimp only
              rw [if_neg (by omega), if_neg (by omega), if_pos hri_3]
            rw [positionPasses_at_one_step_iff pol hL_odd' _ hj1] at hpass
            have hnext9 : syracuse^[i + 1] L % 9 = 2 := hL_ri_9 (i + 1) (by omega) (by omega)
            omega
        · intro hcases
          rcases hcases with hi_eq | hi_eq
          · rw [hi_eq]
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            have hr_9 : syracuse^[N - 1] L % 9 = 2 := hL_ri_9 (N - 1) (by omega) (by omega)
            have hr_3 : syracuse^[N - 1] L % 3 = 2 := by omega
            have hj1 : (oneStepOptSchedule L N).j (N - 1) = (N - 1) + 1 := by
              unfold oneStepOptSchedule; dsimp only
              rw [if_neg (by omega), if_neg (by omega), if_pos hr_3]
            rw [positionPasses_at_one_step_iff pol hL_odd' _ hj1,
              show N - 1 + 1 = N by omega, hL_end']
            exact Or.inr hy9'
          · rw [hi_eq]
            refine ⟨⟨by omega, le_rfl⟩, ?_⟩
            rw [positionPasses_at_diag_iff pol hL_odd' _ (oneStepOptSchedule L N).j_end, hL_end']
            exact hy3'
      rw [hfilt, Finset.card_pair (by omega)]
    -- 2. Every `sched : OrderedSchedule N` forces positions `N - 1` and `N` to pass on `L`
    have hL_min_2 : ∀ sched : OrderedSchedule N, 2 ≤ orderedScore pol L sched := by
      intro sched
      unfold orderedScore
      have hpair_sub :
          ({N - 1, N} : Finset ℕ) ⊆ (Finset.Icc 1 N).filter (PositionPasses pol L sched) := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rw [Finset.mem_filter, Finset.mem_Icc]
        rcases hi with hi_eq | hi_eq
        · rw [hi_eq]
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          have hge : N - 1 ≤ sched.j (N - 1) := sched.ge_self (N - 1) (by omega)
          have hle : sched.j (N - 1) ≤ N := sched.le_horizon (by omega)
          have hcases : sched.j (N - 1) = N - 1 ∨ sched.j (N - 1) = (N - 1) + 1 := by omega
          rcases hcases with hj0 | hj1
          · rw [positionPasses_at_diag_iff pol hL_odd' sched hj0]
            have hr_9 : syracuse^[N - 1] L % 9 = 2 := hL_ri_9 (N - 1) (by omega) (by omega)
            omega
          · rw [positionPasses_at_one_step_iff pol hL_odd' sched hj1,
              show N - 1 + 1 = N by omega, hL_end']
            exact Or.inr hy9'
        · rw [hi_eq]
          refine ⟨⟨by omega, le_rfl⟩, ?_⟩
          rw [positionPasses_at_diag_iff pol hL_odd' sched sched.j_end, hL_end']
          exact hy3'
      calc
        2 = ({N - 1, N} : Finset ℕ).card := (Finset.card_pair (by omega)).symm
        _ ≤ ((Finset.Icc 1 N).filter (PositionPasses pol L sched)).card :=
            Finset.card_le_card hpair_sub
    -- 3. Every `sched : OrderedSchedule N` scores `N` on `B` by `all_odd_ascent_middlePasses_and_half_weight`
    have hB_all_N : ∀ sched : OrderedSchedule N, orderedScore pol B sched = N := by
      intro sched
      unfold orderedScore
      have hall_pass :
          (Finset.Icc 1 N).filter (PositionPasses pol B sched) = Finset.Icc 1 N := by
        rw [Finset.filter_eq_self]
        intro i hi
        obtain ⟨hi1, hiN⟩ := Finset.mem_Icc.mp hi
        let vi := syracuse^[i] B
        let h_depth := sched.j i - i
        have hji_ge : i ≤ sched.j i := sched.ge_self i hiN
        have hji_le : sched.j i ≤ N := sched.le_horizon hiN
        have hvi_spec := hB_syr i hi1 hiN
        have hvi_odd : vi % 2 = 1 := hvi_spec.2.1
        have hvi_mid : vi % 3 = 2 := hvi_spec.2.2
        have hvi_eq_peak : vi = T₁^[i - 1] (highPeakStart N) := by
          change syracuse^[i] (highStart N) = T₁^[i - 1] (highPeakStart N)
          rw [hvi_spec.1, (hpeak_chain (i - 1) (by omega)).1,
            show i - 1 + 1 = i by omega, show N - (i - 1) = N - i + 1 by omega]
        have hall_odd_vi : ∀ j ≤ h_depth, T₁^[j] vi % 2 = 1 := by
          intro j hj
          rw [hvi_eq_peak, ← Function.iterate_add_apply]
          exact (hpeak_chain (j + (i - 1)) (by omega)).2.1
        have hvi_in_U : vi ∈ obsStarts B sched i := by
          refine ⟨by omega, ?_⟩
          rw [oddPart_of_odd hvi_odd]
          change syracuse^[sched.j i - i] (syracuse^[i] B) = syracuse^[sched.j i] B
          rw [← Function.iterate_add_apply, show sched.j i - i + i = sched.j i by omega]
        exact (all_odd_ascent_middlePasses_and_half_weight pol B sched
          hvi_odd hvi_mid hall_odd_vi hvi_in_U rfl).2.2.2
      rw [hall_pass, Nat.card_Icc, show N + 1 - 1 = N by omega]
    -- 4. Under `endpointSchedule N`, `L` and `B` have identical `obsStarts`, `PositionPasses`, and score `N`
    have hend_U : ∀ i ∈ Finset.Icc 1 N,
        obsStarts L (endpointSchedule N) i = obsStarts B (endpointSchedule N) i := by
      intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hjN : (endpointSchedule N).j i = N := by
        unfold endpointSchedule; dsimp only; rw [if_neg (by omega)]
      ext u
      simp only [obsStarts, Set.mem_ofPred, hjN, hL_end', hB_end']
    have hend_pass : ∀ i ∈ Finset.Icc 1 N,
        PositionPasses pol L (endpointSchedule N) i ↔
          PositionPasses pol B (endpointSchedule N) i := by
      intro i hi
      have hU := hend_U i hi
      have hMP : ∀ v : ℕ,
          MiddlePasses pol L (endpointSchedule N) i v ↔
            MiddlePasses pol B (endpointSchedule N) i v := by
        intro v
        unfold MiddlePasses
        rw [hU]
      unfold PositionPasses
      rw [hU]
      have hset :
          {v : ℕ | MiddlePasses pol L (endpointSchedule N) i v} =
            {v : ℕ | MiddlePasses pol B (endpointSchedule N) i v} := by
        ext v; exact hMP v
      rw [hset]
    have hend_L_eq_B :
        orderedScore pol L (endpointSchedule N) = orderedScore pol B (endpointSchedule N) := by
      unfold orderedScore
      congr 1
      ext i
      simp only [Finset.mem_filter]
      exact and_congr_right fun hi => hend_pass i hi
    exact ⟨hL_opt_2, hL_min_2, hB_all_N, hend_U,
      hend_L_eq_B.trans (hB_all_N (endpointSchedule N)), hB_all_N (endpointSchedule N)⟩
  exact ⟨hL_odd, hB_odd, hL_end, hB_end, harr_L, harr_B, hL_T₁, hL_cnt, hB_T₁, hB_cnt,
    fun i hi => ⟨(hL_vals i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2).2.1,
      hB_val_odd i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2⟩,
    hy_lt_shell, hshell_lt_B, hB_lt_L, hL_lt_Z, hgap_lt,
    htop_bits B hshell_lt_B (lt_trans hB_lt_L hL_lt_Z),
    htop_bits L (lt_trans hshell_lt_B hB_lt_L) hL_lt_Z,
    hscores⟩

/-- Immediate `N ≥ 4` specialization as stated in `W1705` §6 line 172. -/
theorem matched_pair_horizon_obstruction_ge_four {N : ℕ} (hN : 4 ≤ N) :
    let E := matchedDuration N
    let L := lowStart N
    let B := highStart N
    syracuse^[N] L = matchedEndpoint N ∧
    syracuse^[N] B = matchedEndpoint N ∧
    B < L ∧ L < 2 ^ (E + 1) ∧ (L - B) * 2 ^ N < L ∧
    (∀ pol : Policy,
      orderedScore pol L (oneStepOptSchedule L N) = 2 ∧
      (∀ sched : OrderedSchedule N, 2 ≤ orderedScore pol L sched) ∧
      (∀ sched : OrderedSchedule N, orderedScore pol B sched = N)) := by
  rcases matched_pair_horizon_obstruction (N := N) (by omega) with
    ⟨_, _, hLsyr, hBsyr, _, _, _, _, _, _, _, _, _, hBltL, hLltZ, hgap, _, _, hsc⟩
  exact ⟨hLsyr, hBsyr, hBltL, hLltZ, hgap,
    fun pol => ⟨(hsc pol).1, (hsc pol).2.1, (hsc pol).2.2.1⟩⟩

/-! ## Section 6 (§7): In-Kernel `decide +kernel` Replay Certificates (`W1705` Exact Replay) -/

/-- Fast executable shortcut orbit tracker to `1` (`W1705` `old_winner()` lines 225–231):
returns `(reached_one, even_minus_odd_gap)` within `fuel` steps of `T₁`. -/
def shortcutGapToOne : ℕ → ℕ → ℤ → Bool × ℤ
  | 0, z, gap => (z == 1, gap)
  | fuel + 1, z, gap =>
      if z == 1 then (true, gap)
      else if z % 2 == 1 then shortcutGapToOne fuel ((3 * z + 1) / 2) (gap - 1)
      else shortcutGapToOne fuel (z / 2) (gap + 1)

/-- Executable accumulator over `1 ≤ u ≤ 256` (`u % 3 ≠ 2`) of integer upper bounds
`⌊10^{10} · u^{-3/2}⌋ + 1` (`W1705` `old_winner()` lines 218–234). -/
def oldWinnerAccum : ℕ → ℕ → ℕ → Bool → ℕ × ℕ × Bool
  | 0, tot, aln, ok => (tot, aln, ok)
  | u + 1, tot, aln, ok =>
      let cur := u + 1
      if cur % 3 == 2 then oldWinnerAccum u tot aln ok
      else
        let scale : ℕ := 10 ^ 10
        let upper := Nat.sqrt ((scale * scale) / (cur * cur * cur)) + 1
        let res := shortcutGapToOne 120 cur 0
        let aln' := if res.2 == 1 then aln + upper else aln
        oldWinnerAccum u (tot + upper) aln' (ok && res.1)

/-- **Old-Parameters Certificate (`W1705` §2 lines 44–50 & `old_winner()` lines 216–239)**:
certifies in-kernel (`decide +kernel`) that every nonmiddle `1 ≤ u ≤ 256` reaches `1` with
`D_all < 1.952`, `D(G) < 0.416`, `(0.416 / 4 + 1.952 / 8)^2 < 2^{-3}`, and `M(A) > 1.952 / 4`. -/
theorem old_winner_certificate :
    let res := oldWinnerAccum 256 0 0 true
    let scale : ℚ := 10 ^ 10
    res.2.2 = true ∧
    (res.1 : ℚ) / scale + 1 / 8 < 1952 / 1000 ∧
    (res.2.1 : ℚ) / scale + 1 / 8 < 416 / 1000 ∧
    ((416 / 1000 : ℚ) / 4 + (1952 / 1000) / 8) ^ 2 < 1 / 8 ∧
    (3535 / 10000 : ℚ) ^ 2 < 1 / 8 ∧
    (894 / 10000 : ℚ) ^ 2 < 1 / 125 ∧
    (3535 / 10000 : ℚ) * (8 / 7) + 894 / 10000 > (1952 / 1000) / 4 ∧
    (1 / 50 : ℚ) * 3 < 3535 / 10000 := by
  decide +kernel

/-- Symbolic `W1694` Old-Parameters Passing Theorem (`W1705` §2 lines 44–50):
for **every** `a₁ a₂ : ℝ` with `0 ≤ a₁`, `0 ≤ a₂`, `a₁ + a₂ = 1 / 4`, `g = 1 / 8`, `η = 1 / 50`,
and any `D_G < 0.416`, `0 ≤ R ≤ D_all < 1.952`, `W_i ≤ 3`, start `2` (`w_old 2 > 0.3535`,
`(w_old 2)^2 = 1 / 8`) strictly passes `G`, `A` (`k = 0` and `k ≥ 1`), and `η W_i`! -/
theorem old_params_start_two_passes_bounds {a₁ a₂ D_G R D_all W_i w2 w5 : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha_sum : a₁ + a₂ = 1 / 4)
    (hDG : D_G < 416 / 1000)
    (hR_le : R ≤ D_all) (hDall : D_all < 1952 / 1000)
    (hWi : W_i ≤ 3)
    (hw2_low : 3535 / 10000 < w2) (hw5_low : 894 / 10000 < w5) :
    a₁ * D_G + (1 / 8 : ℝ) * R < w2 ∧
    a₂ * 1 < w2 ∧
    a₂ * D_all < w2 * (8 / 7 : ℝ) + w5 ∧
    (1 / 50 : ℝ) * W_i < w2 := by
  have ha₁_le : a₁ ≤ 1 / 4 := by linarith
  have ha₂_le : a₂ ≤ 1 / 4 := by linarith
  have hG_lin : a₁ * D_G + (1 / 8 : ℝ) * R < (416 / 1000 : ℝ) / 4 + (1952 / 1000 : ℝ) / 8 := by
    nlinarith
  exact ⟨by linarith, by linarith, by nlinarith, by linarith⟩

/-- Fast executable `(T₁^[n] u, oddCount u n)` stepper for in-kernel singleton certificate. -/
def shortcutIterCount : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, z, k => (z, k)
  | n + 1, z, k =>
      if z % 2 == 1 then shortcutIterCount n ((3 * z + 1) / 2) (k + 1)
      else shortcutIterCount n (z / 2) k

lemma shortcutIterCount_spec (n z k : ℕ) :
    shortcutIterCount n z k = (T₁^[n] z, k + oddCount z n) := by
  induction n generalizing z k with
  | zero => simp [shortcutIterCount, oddCount]
  | succ n ih =>
    have hcnt1 : oddCount z (n + 1) = z % 2 + oddCount (T₁ z) n := by
      have h := oddCount_add z 1 n
      rw [show 1 + n = n + 1 by omega, Function.iterate_one] at h
      have h1 : oddCount z 1 = z % 2 := by simp [oddCount]
      omega
    unfold shortcutIterCount
    rcases Nat.mod_two_eq_zero_or_one z with hev | hod
    · have hb : (z % 2 == 1) = false := by simp [hev]
      rw [hb]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ ← T₁_even hev, ih, Function.iterate_succ_apply, hcnt1, hev, zero_add]
    · have hb : (z % 2 == 1) = true := by simp [hod]
      rw [hb]
      simp only [↓reduceIte]
      rw [← T₁_odd hod, ih, Function.iterate_succ_apply, hcnt1, hod, add_assoc]

/-- **Revised-Parameters & `W1685`/`W1694` Singleton Certificate (`W1705` `constants()` lines 242–268
+ Wave-10 Pure-Rational Taylor Tightening)**:
certifies in-kernel (`decide +kernel`) every constant inequality of `W1705` §§2–5, our `1.066`
pure-rational Taylor bound `> 2900 / 999`, and the exact `W1685` singleton match
`T₁^[430] 105211889663 = T₁^[2] 33639086703` with `oddCount = 271` vs `2` (`d = 269 ≤ 300`,
`g (v / t)^2 (4 / 3) > 1.043 > 1`)! -/
theorem constants_certificate :
    let B : ℚ := 303 / 1000
    let P : ℚ := 4 / 5
    let a1 : ℚ := 5 / 1000
    let a2 : ℚ := 31 / 100
    let g : ℚ := 8 / 100
    let eta : ℚ := 5 / 1000
    let a : ℚ := a1 + a2
    let lam : ℚ := 999 / 1000
    let cap : ℚ := 29 / 10
    let inv_lam300 : ℚ := (1000 / 999 : ℚ) ^ (300 : ℕ)
    let H : ℚ := B * (1 + a + g * inv_lam300)
    (3 / 4 : ℚ) * (14 / 22) ^ 2 > B ∧
    lam * H > a + eta + g * inv_lam300 ∧
    P / B + (g * inv_lam300) / H < cap ∧
    cap * lam ^ (1999 : ℕ) < 1 ∧
    (∑ k ∈ Finset.range 11, (1065 / 1000 : ℚ) ^ k / (Nat.factorial k : ℚ)) > cap ∧
    (∑ k ∈ Finset.range 11, (1066 / 1000 : ℚ) ^ k / (Nat.factorial k : ℚ)) > cap / lam ∧
    ((1 / 1000 : ℚ) - (1066 / 1000) / 2000) / 2 > 1 / 4300 ∧
    ((6 / 10000 : ℚ) - (1066 / 1000) / 2000) / 2 > 1 / 31000 ∧
    2 * a2 < 1 ∧ 2 * g / (1 - 4 / 9) < 1 ∧ 2 * eta < 1 ∧
    (shortcutIterCount 430 105211889663 0).1 = (shortcutIterCount 2 33639086703 0).1 ∧
    (shortcutIterCount 430 105211889663 0).2 = 271 ∧
    (shortcutIterCount 2 33639086703 0).2 = 2 ∧
    g * (105211889663 / 33639086703 : ℚ) ^ 2 * (4 / 3) > 1043 / 1000 ∧
    (1 - a2 / 4) * (1 / 16) / (1 - 1 / 4096) < a2 - 1 / 4 ∧
    a2 * (4 / 3) * (16 / 15) < 1 ∧
    (a1 + g) * ((4 / 3) * (16 / 15) + (4 / 3) * (16 / 9)) < 1 ∧
    eta * (4 / 3) * (16 / 15) < 1 := by
  decide +kernel

lemma shortcutIterCount_zero_spec (n z : ℕ) :
    (shortcutIterCount n z 0).1 = T₁^[n] z ∧ (shortcutIterCount n z 0).2 = oddCount z n := by
  rw [shortcutIterCount_spec, zero_add]
  exact ⟨rfl, rfl⟩

/-- Corollary translating `shortcutIterCount` in-kernel replay to `T₁` and `oddCount`. -/
theorem w1685_singleton_displaced_match :
    T₁^[430] 105211889663 = T₁^[2] 33639086703 ∧
    oddCount 105211889663 430 = 271 ∧
    oddCount 33639086703 2 = 2 := by
  have hcert :
      (shortcutIterCount 430 105211889663 0).1 = (shortcutIterCount 2 33639086703 0).1 ∧
      (shortcutIterCount 430 105211889663 0).2 = 271 ∧
      (shortcutIterCount 2 33639086703 0).2 = 2 := by
    decide +kernel
  have h1 := shortcutIterCount_zero_spec 430 105211889663
  have h2 := shortcutIterCount_zero_spec 2 33639086703
  exact ⟨(h1.1.symm.trans hcert.1).trans h2.1, h1.2.symm.trans hcert.2.1,
    h2.2.symm.trans hcert.2.2⟩

/-- Fast executable `(syracuse x, stepVal x)` checker for `one_step()` & `pair()` replay. -/
def fastOddStepAux : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, z, q => (z, q)
  | fuel + 1, z, q =>
      if z % 2 == 0 then fastOddStepAux fuel (z / 2) (q + 1)
      else (z, q)

def fastOddStep (x : ℕ) : ℕ × ℕ :=
  fastOddStepAux 512 (3 * x + 1) 0

/-- Executable `one_step()` checker (`W1705` lines 277–287) over odd `y ≤ Y` (`3 ∤ y`), `j = 0..8`. -/
def oneStepReplayCheck (Y : ℕ) : Bool :=
  (List.range (Y + 1)).all fun y =>
    if y == 0 || y % 2 == 0 || y % 3 == 0 then true
    else
      let b := if y % 3 == 2 then 1 else 2
      let t0 := (y * 2 ^ b - 1) / 3
      let ok_mod := ((t0 % 3 == 2) == (y % 9 == 4 || y % 9 == 8))
      let rec loop : ℕ → ℕ → ℕ → Bool
        | 0, _, _ => true
        | r + 1, j, t =>
            (fastOddStep t == (y, b + 2 * j)) && loop r (j + 1) (4 * t + 1)
      ok_mod && loop 9 0 t0

/-- **One-Step Residue Replay Certificate (`W1705` `one_step()` lines 277–287)**:
in-kernel `decide +kernel` replay across odd `y ≤ 600` (`3 ∤ y`) and `9` predecessor lifts each. -/
theorem one_step_residue_certificate :
    oneStepReplayCheck 600 = true := by
  decide +kernel

/-- Executable `shifted_bounds()` checker (`W1705` lines 290–306) over `1 ≤ u ≤ U` and `17` steps. -/
def shiftedBoundsReplayCheck (U : ℕ) : Bool :=
  let rec stepLoop : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
    | 0, _, _, _, _ => true
    | r + 1, u, z, k, f =>
        if z % 2 == 1 then
          let num := (z + 1) * 2 ^ k
          let den := 3 ^ k
          let ok_hit :=
            if num % den == 0 && (num / den) % 2 == 0 then
              let v := num / den - 1
              decide (v * 2 ^ f ≤ u ∧ u < (v + 1) * 2 ^ f)
            else true
          ok_hit && stepLoop r u ((3 * z + 1) / 2) (k + 1) f
        else
          stepLoop r u (z / 2) k (f + 1)
  (List.range U).all fun idx =>
    let u := idx + 1
    stepLoop 17 u u 0 0

/-- **Shifted-Interval Replay Certificate (`W1705` `shifted_bounds()` lines 290–306)**:
in-kernel `decide +kernel` replay over `1 ≤ u ≤ 512` across `17` shortcut steps. -/
theorem shifted_bounds_certificate :
    shiftedBoundsReplayCheck 512 = true := by
  decide +kernel

/-- **Concrete `N = 3` Sharp-Threshold Witness Theorem (Wave-10 Referee Audit §3)**:
at `N = 3` (`y = 53 ≡ -1 mod 27`), `lowStart 3 = 65856341` (`q = (9, 9, 7)`),
`highStart 3 = 64312661` (`q = (23, 1, 1)`), `E = 25`, `Z = 2^{26}`, top `3` bits `111_2 = 7`,
`(L - B_*) * 8 < L`, and distinct policy-free minimum ordered scores **`2` and `3`**! -/
theorem matched_pair_N3_concrete_certificate :
    matchedEndpoint 3 = 53 ∧
    matchedDuration 3 = 25 ∧
    lowStart 3 = 65856341 ∧
    highStart 3 = 64312661 ∧
    53 < 2 ^ 26 - 2 ^ 23 ∧
    2 ^ 26 - 2 ^ 23 < 64312661 ∧
    64312661 < 65856341 ∧
    65856341 < 2 ^ 26 ∧
    (65856341 - 64312661) * 8 < 65856341 ∧
    64312661 / 2 ^ 23 = 7 ∧
    65856341 / 2 ^ 23 = 7 ∧
    (∀ pol : Policy,
      orderedScore pol 65856341 (oneStepOptSchedule 65856341 3) = 2 ∧
      (∀ sched : OrderedSchedule 3, 2 ≤ orderedScore pol 65856341 sched) ∧
      (∀ sched : OrderedSchedule 3, orderedScore pol 64312661 sched = 3) ∧
      orderedScore pol 65856341 (endpointSchedule 3) = 3 ∧
      orderedScore pol 64312661 (endpointSchedule 3) = 3) := by
  have hnum :
      matchedEndpoint 3 = 53 ∧
      matchedDuration 3 = 25 ∧
      lowStart 3 = 65856341 ∧
      highStart 3 = 64312661 ∧
      53 < 2 ^ 26 - 2 ^ 23 ∧
      2 ^ 26 - 2 ^ 23 < 64312661 ∧
      64312661 < 65856341 ∧
      65856341 < 2 ^ 26 ∧
      (65856341 - 64312661) * 8 < 65856341 ∧
      64312661 / 2 ^ 23 = 7 ∧
      65856341 / 2 ^ 23 = 7 := by
    decide +kernel
  rcases matched_pair_horizon_obstruction (N := 3) le_rfl with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsc_all⟩
  refine ⟨hnum.1, hnum.2.1, hnum.2.2.1, hnum.2.2.2.1, hnum.2.2.2.2.1,
    hnum.2.2.2.2.2.1, hnum.2.2.2.2.2.2.1, hnum.2.2.2.2.2.2.2.1,
    hnum.2.2.2.2.2.2.2.2.1, hnum.2.2.2.2.2.2.2.2.2.1, hnum.2.2.2.2.2.2.2.2.2.2, ?_⟩
  intro pol
  have hsc := hsc_all pol
  rw [hnum.2.2.1, hnum.2.2.2.1] at hsc
  exact ⟨hsc.1, hsc.2.1, hsc.2.2.1, hsc.2.2.2.2.1, hsc.2.2.2.2.2⟩

/-- Executable `pair(N)` checker (`W1705` lines 309–341) verifying `lowStart N` and `highStart N`
bit lengths, leading `N` bits, relative gap `< 2^{-N}`, and short-lookahead costs `2` vs `N`. -/
def pairReplaySingle (N : ℕ) : Bool :=
  let y := matchedEndpoint N
  let E := matchedDuration N
  let low := lowStart N
  let high := highStart N
  let shift := E + 1 - N
  let ok_bits :=
    decide (high < low ∧ high / 2 ^ shift = 2 ^ N - 1 ∧ low / 2 ^ shift = 2 ^ N - 1 ∧
      (low - high) * 2 ^ N < low)
  let rec forwardCost : ℕ → ℕ → ℕ → ℕ → ℕ → Bool → ℕ × ℕ × ℕ × Bool
    | 0, z, steps, cost, _, ok => (z, steps, cost, ok)
    | r + 1, z, steps, cost, i, ok =>
        let step1 := fastOddStep z
        let z' := step1.1
        let a := step1.2
        let ok' := ok && decide (a % 2 = 1)
        let add_cost :=
          if i < N then
            let nxt := (fastOddStep z').1
            if z' % 3 == 2 && (nxt % 9 == 4 || nxt % 9 == 8) then 1 else 0
          else
            if z' % 3 == 2 then 1 else 0
        forwardCost r z' (steps + a) (cost + add_cost) (i + 1) ok'
  let resLow := forwardCost N low 0 0 1 true
  let resHigh := forwardCost N high 0 0 1 true
  ok_bits &&
    decide (resLow = (y, E, 2, true)) &&
    decide (resHigh = (y, E, N, true))

/-- **Matched-Pair Replay Certificate Across `3 ≤ N ≤ 25` (`W1705` `pair(N)` lines 309–359 +
Wave-10 `N = 3` Sharp-Threshold Extension)**:
in-kernel `decide +kernel` replay verifying every paired trajectory from `N = 3` through `N = 25`! -/
theorem pair_replay_3_to_25_certificate :
    ((List.range 23).all fun idx => pairReplaySingle (idx + 3)) = true := by
  decide +kernel

end Collatz.OrderedScoreObstruction

