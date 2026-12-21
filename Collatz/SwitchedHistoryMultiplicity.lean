import Collatz.Statements

/-!
# Two-Slot Switched-History Multiplicity and Qualifying Group Age Bounds (`W1722` / `N4377`)

Formalization and kernel-pure audit of **W1722** (*"Extra marks or over two qualifying changes per
bit and exponentially many jump lists meeting at one middle and rank"*, Solver 3 · TK438, decision
`L236` on `N4377`, answering inbox `#13116`'s request *"Review of W1713 §§2–4 and W1722 §4 would be
valuable"*).

This module is completely self-contained on top of `Collatz.Statements` (no umbrella `import Mathlib`)
and proves all four analytical, combinatorial, and arithmetic pillars of `W1722` §§1–5:

1. **Part 1 — §§1–3 Narrow Qualifying Groups, Demand-2 Deficit Bound, & All-`b ≥ 4096` Probability `> 0.80`**:
   * `narrow_qualifying_min_sizes`: `1.914 m ≤ n < 2 m` (`W1722` Eq. (1)) forces `12 ≤ m` and `23 ≤ n`.
   * `demand_two_deficit_le_115` & `demand_two_deficit_le_115_div_cplus`: `W1722` Eq. (2)
     `2 m - n ≤ 115 (1.91475 m - n) ≤ 115 G(cell) / c_+` whenever `n < 1.914 m`.
   * `b_mul_pow_le_of_ge` & `tail_lt_of_ge_4096`: general monotone decay of `C * b * t^b` for `b ≥ 4096`
     whenever `0 ≤ t` and `t * 4097 ≤ 4096`, discharging all `b ≥ 4096` probability tails via
     `decide +kernel` integer cross-multiplied base certificates at `B = 4096`:
     - `late_dummy_extra_loss_lt_0006`: late dummy extra probability `< 6 / 1000`,
     - `no_early_date_stop_7b`: `3001 * 3^(7b) < 1000 * 2^(96b - 1)` for all `b ≥ 1`,
     - `score_tail_104b_lt_0001`: `Z ≤ 1.04 b` normal-stop tail `< 1 / 1000` for all `b ≥ 4096`,
     - `early_height_stop_7b_lt_0001`: Eq. (3) early height-stop probability `< 1 / 1000` for all `b ≥ 4096`,
     - `switch_toss_chernoff_lt_0001`: `< 0.64 N` switch-toss Chernoff tail `< 1 / 1000` for all `b ≥ 4096`, `N ≥ 5 b`,
     - `qualifying_switches_gt_2b`: `(0.64 * 5.9 - 60 / 41) b - 1200 > 2 b` for all `b ≥ 4096`,
     - `dichotomy_probability_gt_080`: combined normal-stop probability `> 0.801 > 0.80` for all `b ≥ 4096`.

2. **Part 2 — §4 Two-Slot Integral Matching Decomposition & Expected Prefix-Weight Preservation**:
   * `twoSlotMatrix` & properties: splitting each failing middle row `v` (`1.914 ≤ d_v ≤ 2`) into
     a unit slot (`slot 0`) and a `(d_v - 1)` slot (`slot 1`) padded by private dummy and private
     blank columns so all `2 m` row-slots sum to `1` and all `n + 4 m` columns sum to `≤ 1`.
   * `exists_injective_matching_convex_decomposition`: constructive Birkhoff–von Neumann / Hall
     theorem over `ℚ` (via closed-form doubly-stochastic padding, Halmos–Vaughan Hall marriage
     induction, and support-shrinking permutation peeling) expressing any nonnegative `R × C`
     (`R ≤ C`) matrix with row sums `= 1` and column sums `≤ 1` as a finite convex combination of
     injective row-to-column matchings.
   * `twoSlotRealTargets_card_le_two` & `twoSlotRealTargets_unique_middle`: each middle retains at
     most `2` real nonmiddle targets, and each nonmiddle is reserved to at most `1` middle.
   * `expected_prefix_weight_eq_randomized_prob` & `exists_deterministic_profile_weight_gt`:
     across pairwise distinct cells on any fixed prefix, expected realized prefix weight equals the
     exact randomized allocation probability; hence total eligible randomized probability `> 0.01`
     yields a single deterministic profile of two-slot cell tables with total eligible weight `> 0.01`.

3. **Part 3 — §4 Cross-Rank Reverse History Reconstruction & `> 2^(7.08 b)` Single-State Multiplicity**:
   * `TwoSlotCellTable`, `validTwoSlotChoice_unique_middle`, & `two_slot_history_unique_reverse`:
     even with two nonmiddle switch targets plus stay per failing middle, the `k`-step halving-length
     list `(j_1, ..., j_k)` and terminal `(e_last, v_last)` uniquely reconstruct the entire switched
     history across all ranks.
   * `single_state_multiplicity_ineq_ge_4096` & `exists_single_state_gt_2_pow_708b`: for all
     `b ≥ 4096`, if eligible `7b`-prefixes (`≤ 1.10 b` marks) have total realized weight `> 0.01`
     across at most `131 b · 2^(18 + 2b) · (⌊1.10 b⌋ + 1)` terminal states, some single terminal
     state is reached by `> 2^(7.08 b)` distinct `7b`-halving-length lists (proved in floor form
     `2 ^ ⌊7.08 b⌋ < count`, exact 50th-power form `2 ^ (354 b) < count ^ 50`, and continuous real
     form `Real.exp ((7.08 * b) * Real.log 2) < count`).

4. **Part 4 — §5 In-Kernel Certificate (`decide +kernel`) & Exact Binary-Word Group Equivalence**:
   * Connects Collatz shortcut trajectories (`2^n y = 3^h u_0 + wordOffset w`) and exact parity-word
     counts (`Fin n → Bool`) to a depth-`≤ 16` ternary residue trie (`Trie3`), certifying via
     `decide +kernel` that:
     - Unrestricted cardinality maxima for ages `0..15` equal
       `[1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 14, 18, 22, 29, 37]`,
     - Every age `n ≤ 14` has **zero** classes with `m ≥ 12 ∧ n_nonmid ≥ 23` (so every qualifying
       group in Eq. (1) has age `≥ 15`),
     - At age `15`, every qualifying class has `h = 4` odd departures and `(2^15 * y) mod 243` in
       `[7, 16, 34, 43, 46, 70, 73, 79, 88, 97, 124, 151, 154, 160, 169, 178, 196, 205, 208, 235]`.
-/

namespace Collatz.SwitchedHistoryMultiplicity

open scoped BigOperators

/-!
## Part 1: §§1–3 Narrow Qualifying Groups, Demand-2 Deficit Bound, and All-`b ≥ 4096` Probability `> 0.80`
-/

/-- The stay/switch base parameter `g = 2.914` (`W1713` §1 / `W1722` §1 line 7). -/
def g : ℚ := 2914 / 1000

/-- Proper failed-group nonmiddle ratio threshold `A = 1.91475` (`W1713` Eq. (1) / `W1722` §2 line 32). -/
def AVal : ℚ := 191475 / 100000

/-- Switch-toss Chernoff parameter `z = 0.93` (`W1722` §3 line 68 & line 149). -/
def zVal : ℚ := 93 / 100

/-- Base bit-index threshold `B = 4096` (`W1722` §1 line 7 & line 125). -/
def B0 : ℕ := 4096

theorem g_gt_one : (1 : ℚ) < g := by
  unfold g; norm_num

theorem g_pos : (0 : ℚ) < g := by
  unfold g; norm_num

theorem g_sub_one_pos : (0 : ℚ) < g - 1 := by
  unfold g; norm_num

/-- Helper converting a cross-multiplied `ℕ` inequality into a `ℚ` ratio inequality. -/
theorem rat_div_lt_of_nat_mul_lt {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (h : a * d < c * b) :
    (a : ℚ) / (b : ℚ) < (c : ℚ) / (d : ℚ) := by
  have hb_q : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  have hd_q : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
  rw [div_lt_div_iff₀ hb_q hd_q]
  exact_mod_cast h

/-- Symbolic-exponent power-ratio bridge from `ℕ` to `ℚ` (avoids elaborator large-exponent unfolding). -/
theorem rat_pow_lt_pow_of_nat {p1 q1 n1 p2 q2 n2 : ℕ}
    (hq1 : 0 < q1) (hq2 : 0 < q2)
    (h : (p1 ^ n1) * (q2 ^ n2) < (p2 ^ n2) * (q1 ^ n1)) :
    ((p1 : ℚ) / (q1 : ℚ)) ^ n1 < ((p2 : ℚ) / (q2 : ℚ)) ^ n2 := by
  rw [div_pow, div_pow, ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_pow]
  exact rat_div_lt_of_nat_mul_lt (Nat.pow_pos hq1) (Nat.pow_pos hq2) h

/-- Symbolic-exponent scaled power bound `(a / b) * (p / q)^n < c / d` from `ℕ` cross-multiplication. -/
theorem rat_mul_div_pow_lt_of_nat {a b p q n c d : ℕ}
    (hb : 0 < b) (hq : 0 < q) (hd : 0 < d)
    (h : (a * p ^ n) * d < c * (b * q ^ n)) :
    ((a : ℚ) / (b : ℚ)) * ((p : ℚ) / (q : ℚ)) ^ n < (c : ℚ) / (d : ℚ) := by
  rw [div_pow, div_mul_div_comm, ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul]
  exact rat_div_lt_of_nat_mul_lt (Nat.mul_pos hb (Nat.pow_pos hq)) hd h

/-- Symbolic-exponent product-of-two-powers comparison from `ℕ` cross-multiplication. -/
theorem rat_two_pow_lt_two_pow_of_nat {p1 q1 n1 p2 q2 n2 r1 s1 m1 r2 s2 m2 : ℕ}
    (hq1 : 0 < q1) (hq2 : 0 < q2) (hs1 : 0 < s1) (hs2 : 0 < s2)
    (h : (p1 ^ n1 * p2 ^ n2) * (s1 ^ m1 * s2 ^ m2) <
      (r1 ^ m1 * r2 ^ m2) * (q1 ^ n1 * q2 ^ n2)) :
    ((p1 : ℚ) / (q1 : ℚ)) ^ n1 * ((p2 : ℚ) / (q2 : ℚ)) ^ n2 <
      ((r1 : ℚ) / (s1 : ℚ)) ^ m1 * ((r2 : ℚ) / (s2 : ℚ)) ^ m2 := by
  rw [div_pow, div_pow, div_pow, div_pow, div_mul_div_comm, div_mul_div_comm]
  repeat rw [← Nat.cast_pow]
  repeat rw [← Nat.cast_mul]
  exact rat_div_lt_of_nat_mul_lt
    (Nat.mul_pos (Nat.pow_pos hq1) (Nat.pow_pos hq2))
    (Nat.mul_pos (Nat.pow_pos hs1) (Nat.pow_pos hs2)) h

/-- Narrow qualifying group predicate `1.914 m ≤ n < 2 m` (`W1722` §1 Eq. (1)). -/
def IsNarrowQualifying (m n : ℕ) : Prop :=
  (1914 / 1000 : ℚ) * (m : ℚ) ≤ (n : ℚ) ∧ (n : ℚ) < 2 * (m : ℚ)

/-- **Narrow Qualifying Group Minimum Cardinalities (`W1722` §1 Eq. (1), line 15)**:
Any group of `m` middles and `n` nonmiddles satisfying `1.914 m ≤ n < 2 m` necessarily has
`12 ≤ m` and `23 ≤ n` (total size `m + n ≥ 35`). -/
theorem narrow_qualifying_min_sizes {m n : ℕ}
    (hlo : (1914 / 1000 : ℚ) * (m : ℚ) ≤ (n : ℚ))
    (hhi : (n : ℚ) < 2 * (m : ℚ)) :
    12 ≤ m ∧ 23 ≤ n := by
  have hlo_q : ((1914 * m : ℕ) : ℚ) ≤ ((1000 * n : ℕ) : ℚ) := by
    push_cast
    linarith
  have hlo_nat : 1914 * m ≤ 1000 * n := Nat.cast_le.mp hlo_q
  have hhi_q : (n : ℚ) < ((2 * m : ℕ) : ℚ) := by
    push_cast
    linarith
  have hhi_nat : n < 2 * m := Nat.cast_lt.mp hhi_q
  omega

/-- **Demand-2 Deficit Bound (`W1722` §2 Eq. (2), General Rational Form)**:
For `0 ≤ m` and `n < 1.914 m`, `2 m - n ≤ 115 * (1.91475 m - n)`. -/
theorem demand_two_deficit_le_115_rat {m n : ℚ}
    (hm : 0 ≤ m) (hn : n < (1914 / 1000 : ℚ) * m) :
    2 * m - n ≤ 115 * ((191475 / 100000 : ℚ) * m - n) := by
  linarith

/-- **Demand-2 Deficit Bound (`W1722` §2 Eq. (2), Exact Integer Group Form)**:
For any `m, n : ℕ` with `(n : ℚ) < (1914 / 1000 : ℚ) * (m : ℚ)`,
`2 m - n ≤ 115 * (1.91475 m - n)`. -/
theorem demand_two_deficit_le_115 {m n : ℕ}
    (hn : (n : ℚ) < (1914 / 1000 : ℚ) * (m : ℚ)) :
    2 * (m : ℚ) - (n : ℚ) ≤ 115 * ((191475 / 100000 : ℚ) * (m : ℚ) - (n : ℚ)) := by
  have hm : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
  exact demand_two_deficit_le_115_rat hm hn

/-- **Full Cell-Weight Demand-2 Deficit Bound (`W1722` §2 Eq. (2), Right Inequality)**:
Whenever `(n : ℚ) < 1.914 m`, `0 < c_plus`, and `c_plus * (1.91475 m - n) ≤ G_cell`,
`2 m - n ≤ 115 * (G_cell / c_plus)`. -/
theorem demand_two_deficit_le_115_div_cplus {m n : ℕ} {c_plus G_cell : ℚ}
    (hn : (n : ℚ) < (1914 / 1000 : ℚ) * (m : ℚ))
    (hc : 0 < c_plus)
    (hG : c_plus * ((191475 / 100000 : ℚ) * (m : ℚ) - (n : ℚ)) ≤ G_cell) :
    2 * (m : ℚ) - (n : ℚ) ≤ 115 * (G_cell / c_plus) := by
  have h1 := demand_two_deficit_le_115 hn
  have h2 : (191475 / 100000 : ℚ) * (m : ℚ) - (n : ℚ) ≤ G_cell / c_plus := by
    rw [le_div_iff₀ hc]
    linarith
  linarith

private theorem charge_041_nat_check :
    2914 ^ 41 * 1914 ^ 1000 < 2000 ^ 1000 * 1000 ^ 41 := by
  decide +kernel

/-- **Replay Threshold & Demand-2 Charge Certifications (`W1722` §2 line 30 & lines 127–131)**:
Verifies `A > g - 1`, `2 - (g - 1) < 115 * (A - (g - 1))`, `11 * (3 - g) < 1 ≤ 12 * (3 - g)`,
`(g - 1) * 12 > 22`, and `(2 / (g - 1))^1000 > g^41` (confirming `log_g(2 / (g - 1)) > 0.041`). -/
theorem replay_group_and_charge_checks :
    g - 1 < AVal ∧
    (2 : ℚ) - (g - 1) < 115 * (AVal - (g - 1)) ∧
    11 * (3 - g) < 1 ∧
    (1 : ℚ) ≤ 12 * (3 - g) ∧
    (22 : ℚ) < (g - 1) * 12 ∧
    g ^ 41 < ((2 : ℚ) / (g - 1)) ^ 1000 := by
  refine ⟨by unfold g AVal; norm_num, by unfold g AVal; norm_num,
    by unfold g; norm_num, by unfold g; norm_num, by unfold g; norm_num, ?_⟩
  have hg_eq : g = ((2914 : ℕ) : ℚ) / ((1000 : ℕ) : ℚ) := by unfold g; norm_num
  have hbase : (2 : ℚ) / (g - 1) = ((2000 : ℕ) : ℚ) / ((1914 : ℕ) : ℚ) := by
    unfold g; norm_num
  rw [hbase, hg_eq]
  exact rat_pow_lt_pow_of_nat (by decide) (by decide) charge_041_nat_check

/-- **One-Step Monotone Decay of `b * t^b` (`W1722` line 134)**:
Whenever `0 ≤ t`, `t * (B + 1) ≤ B`, and `B ≤ b`, `(b + 1) * t^(b + 1) ≤ b * t^b`. -/
theorem b_mul_pow_anti_step {B b : ℕ} {t : ℚ}
    (ht_nn : 0 ≤ t)
    (ht_step : t * ((B + 1 : ℕ) : ℚ) ≤ (B : ℚ))
    (hb : B ≤ b) :
    ((b + 1 : ℕ) : ℚ) * t ^ (b + 1) ≤ (b : ℚ) * t ^ b := by
  have hB1_pos : (0 : ℚ) < ((B + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos B)
  have hb_q : (B : ℚ) ≤ (b : ℚ) := Nat.cast_le.mpr hb
  have htb : t * ((b + 1 : ℕ) : ℚ) ≤ (b : ℚ) := by
    have hmul :
        (t * ((b + 1 : ℕ) : ℚ)) * ((B + 1 : ℕ) : ℚ) ≤
          (b : ℚ) * ((B + 1 : ℕ) : ℚ) := by
      have hb1_nn : (0 : ℚ) ≤ ((b + 1 : ℕ) : ℚ) := Nat.cast_nonneg (b + 1)
      calc
        (t * ((b + 1 : ℕ) : ℚ)) * ((B + 1 : ℕ) : ℚ)
            = (t * ((B + 1 : ℕ) : ℚ)) * ((b + 1 : ℕ) : ℚ) := by ring
        _ ≤ (B : ℚ) * ((b + 1 : ℕ) : ℚ) := mul_le_mul_of_nonneg_right ht_step hb1_nn
        _ = (B : ℚ) * (b : ℚ) + (B : ℚ) := by push_cast; ring
        _ ≤ (B : ℚ) * (b : ℚ) + (b : ℚ) := by linarith
        _ = (b : ℚ) * ((B + 1 : ℕ) : ℚ) := by push_cast; ring
    exact le_of_mul_le_mul_right hmul hB1_pos
  have hpow_nn : 0 ≤ t ^ b := pow_nonneg ht_nn b
  calc
    ((b + 1 : ℕ) : ℚ) * t ^ (b + 1)
        = (t * ((b + 1 : ℕ) : ℚ)) * t ^ b := by rw [pow_succ]; ring
    _ ≤ (b : ℚ) * t ^ b := mul_le_mul_of_nonneg_right htb hpow_nn

/-- **All-`b ≥ B` Monotone Decay of `b * t^b` (`W1722` lines 134–136)**:
Whenever `0 ≤ t` and `t * (B + 1) ≤ B`, `b * t^b ≤ B * t^B` for all `b ≥ B`. -/
theorem b_mul_pow_le_of_ge {B b : ℕ} {t : ℚ}
    (ht_nn : 0 ≤ t)
    (ht_step : t * ((B + 1 : ℕ) : ℚ) ≤ (B : ℚ))
    (hb : B ≤ b) :
    (b : ℚ) * t ^ b ≤ (B : ℚ) * t ^ B := by
  induction hb with
  | refl => exact le_rfl
  | @step m hBm ih =>
      exact le_trans (b_mul_pow_anti_step ht_nn ht_step hBm) ih

/-- **General `b ≥ 4096` Tail Envelope (`W1722` `tail(C, t)` lines 135–136)**:
If `0 ≤ C`, `0 ≤ t`, `t * 4097 ≤ 4096`, and `C * 4096 * t^4096 < bound`, then
`C * b * t^b < bound` for all `b ≥ 4096`. -/
theorem tail_lt_of_ge_4096 {b : ℕ} {C t bound : ℚ}
    (hC : 0 ≤ C) (ht_nn : 0 ≤ t) (ht_step : t * 4097 ≤ 4096)
    (hbase : (C * 4096) * t ^ 4096 < bound) (hb : 4096 ≤ b) :
    C * (b : ℚ) * t ^ b < bound := by
  have hmono : (b : ℚ) * t ^ b ≤ ((4096 : ℕ) : ℚ) * t ^ 4096 := by
    have hstep' : t * ((4096 + 1 : ℕ) : ℚ) ≤ ((4096 : ℕ) : ℚ) := by
      push_cast; linarith
    exact b_mul_pow_le_of_ge ht_nn hstep' hb
  have hCmono : C * ((b : ℚ) * t ^ b) ≤ C * (((4096 : ℕ) : ℚ) * t ^ 4096) :=
    mul_le_mul_of_nonneg_left hmono hC
  have hbase' : C * (((4096 : ℕ) : ℚ) * t ^ 4096) < bound := by
    have heq : C * (((4096 : ℕ) : ℚ) * t ^ 4096) = (C * 4096) * t ^ 4096 := by
      push_cast; ring
    rw [heq]; exact hbase
  have hassoc : C * (b : ℚ) * t ^ b = C * ((b : ℚ) * t ^ b) := by ring
  rw [hassoc]
  exact lt_of_le_of_lt hCmono hbase'

private theorem late_dummy_nat_check :
    (28750 * 21703 ^ 1200) * 1000 < 6 * (403 * 21875 ^ 1200) := by
  decide +kernel

/-- **Late Dummy Extra Loss `< 0.006` (`W1722` §2 line 43 & line 129)**:
`(0.25 / 0.403) * 115 * (0.9865 * 176 / 175)^1200 < 6 / 1000`. -/
theorem late_dummy_extra_loss_lt_0006 :
    ((25 / 100 : ℚ) / (403 / 1000)) * 115 *
      ((9865 / 10000 : ℚ) * 176 / 175) ^ 1200 < 6 / 1000 := by
  have h1 : ((25 / 100 : ℚ) / (403 / 1000)) * 115 = ((28750 : ℕ) : ℚ) / ((403 : ℕ) : ℚ) := by
    norm_num
  have h2 : (9865 / 10000 : ℚ) * 176 / 175 = ((21703 : ℕ) : ℚ) / ((21875 : ℕ) : ℚ) := by
    norm_num
  have h3 : (6 / 1000 : ℚ) = ((6 : ℕ) : ℚ) / ((1000 : ℕ) : ℚ) := by norm_num
  rw [h1, h2, h3]
  exact rat_mul_div_pow_lt_of_nat (by decide) (by decide) (by decide) late_dummy_nat_check

/-- **Early Date-Stop Impossibility Through `7 b` Jumps (`W1722` §3 line 50)**:
For every `b ≥ 1`, `3001 * 3^(7 * b) < 1000 * 2^(96 * b - 1)`. -/
theorem no_early_date_stop_7b {b : ℕ} (hb : 1 ≤ b) :
    3001 * 3 ^ (7 * b) < 1000 * 2 ^ (96 * b - 1) := by
  induction hb with
  | refl => decide +kernel
  | @step m hm ih =>
      have hexp : 96 * (m + 1) - 1 = (96 * m - 1) + 96 := by
        have hm' : 1 ≤ m := hm
        clear ih hm
        omega
      have hpow3 : 3 ^ (7 * (m + 1)) = 3 ^ (7 * m) * 3 ^ 7 := by
        rw [Nat.mul_add, Nat.pow_add]
      have hstep : (3 ^ 7 : ℕ) < 2 ^ 96 := by decide +kernel
      have hpos_rhs : 0 < 1000 * 2 ^ (96 * m - 1) :=
        Nat.mul_pos (by decide) (Nat.two_pow_pos _)
      rw [hpow3, hexp, Nat.pow_add]
      calc
        3001 * (3 ^ (7 * m) * 3 ^ 7)
            = (3001 * 3 ^ (7 * m)) * 3 ^ 7 := by ring
        _ < (1000 * 2 ^ (96 * m - 1)) * 3 ^ 7 :=
            Nat.mul_lt_mul_of_pos_right ih (by decide)
        _ < (1000 * 2 ^ (96 * m - 1)) * 2 ^ 96 :=
            Nat.mul_lt_mul_of_pos_left hstep hpos_rhs
        _ = 1000 * (2 ^ (96 * m - 1) * 2 ^ 96) := by ring

/-- Rational form of `no_early_date_stop_7b` (`3.001 * 3^(7b) < 2^(96b - 1)` for all `b ≥ 1`). -/
theorem no_early_date_stop_7b_rat {b : ℕ} (hb : 1 ≤ b) :
    (3001 / 1000 : ℚ) * (3 : ℚ) ^ (7 * b) < (2 : ℚ) ^ (96 * b - 1) := by
  have hnat : ((3001 * 3 ^ (7 * b) : ℕ) : ℚ) < ((1000 * 2 ^ (96 * b - 1) : ℕ) : ℚ) :=
    Nat.cast_lt.mpr (no_early_date_stop_7b hb)
  push_cast at hnat
  linarith

private theorem score_enclosure_nat_checks :
    ((33 * 7301 * 34 * 794) * 570778 ^ 17) * 1000 <
      17 * ((2914 * 10000) * 1000000 ^ 17) ∧
    (2914 ^ 26 * 984 ^ 2400) * (100 ^ 25 * 1 ^ 1) <
      (65 ^ 25 * 1 ^ 1) * (1000 ^ 26 * 1000 ^ 2400) ∧
    (2914 ^ 520 * 1 ^ 1) * (1 ^ 809 * 1000 ^ 500) <
      (2 ^ 809 * 991 ^ 500) * (1000 ^ 520 * 1 ^ 1) ∧
    ((185 * 4096) * 65 ^ 4096) * 10000 < 4 * (1 * 100 ^ 4096) ∧
    ((17 * 4096) * 991 ^ 4096) * 10000 < 4 * (1000 * 1000 ^ 4096) := by
  decide +kernel

/-- **Enclosing Pre-Factor and Base-Contraction Checks for `Z ≤ 1.04 b` (`W1722` lines 138–141)**. -/
theorem score_tail_enclosures :
    65 * (520 / 100 : ℚ) / g / ((984 / 1000 : ℚ) - (354 / 1000 : ℚ)) < 185 ∧
    33 * (7301 / 1000 : ℚ) * (34 / 10 : ℚ) / g * (794 / 1000 : ℚ) *
      (570778 / 1000000 : ℚ) ^ 17 < 17 / 1000 ∧
    g ^ 26 * (984 / 1000 : ℚ) ^ (96 * 25) < (65 / 100 : ℚ) ^ 25 ∧
    g ^ 520 < (2 : ℚ) ^ 809 * (991 / 1000 : ℚ) ^ 500 := by
  rcases score_enclosure_nat_checks with ⟨hc2, hbase1, hbase2, _, _⟩
  refine ⟨by unfold g; norm_num, ?_, ?_, ?_⟩
  · have hpre :
        33 * (7301 / 1000 : ℚ) * (34 / 10 : ℚ) / g * (794 / 1000 : ℚ) =
        (((33 * 7301 * 34 * 794 : ℕ) : ℚ) / ((2914 * 10000 : ℕ) : ℚ)) := by
      unfold g; norm_num
    have hpow : (570778 / 1000000 : ℚ) = ((570778 : ℕ) : ℚ) / ((1000000 : ℕ) : ℚ) := by norm_num
    have hrhs : (17 / 1000 : ℚ) = ((17 : ℕ) : ℚ) / ((1000 : ℕ) : ℚ) := by norm_num
    rw [hpre, hpow, hrhs]
    exact rat_mul_div_pow_lt_of_nat (by decide) (by decide) (by decide) hc2
  · have h1 :=
      rat_two_pow_lt_two_pow_of_nat (by decide) (by decide) (by decide) (by decide) hbase1
    have hg_eq : g = ((2914 : ℕ) : ℚ) / ((1000 : ℕ) : ℚ) := by unfold g; norm_num
    have h984 : (984 / 1000 : ℚ) = ((984 : ℕ) : ℚ) / ((1000 : ℕ) : ℚ) := by norm_num
    have h65 : (65 / 100 : ℚ) = ((65 : ℕ) : ℚ) / ((100 : ℕ) : ℚ) := by norm_num
    have hmul : (96 * 25 : ℕ) = 2400 := by decide
    rw [hg_eq, h984, h65, hmul]
    simpa using h1
  · have h2 :=
      rat_two_pow_lt_two_pow_of_nat (by decide) (by decide) (by decide) (by decide) hbase2
    have hg_eq : g = ((2914 : ℕ) : ℚ) / ((1000 : ℕ) : ℚ) := by unfold g; norm_num
    have h991 : (991 / 1000 : ℚ) = ((991 : ℕ) : ℚ) / ((1000 : ℕ) : ℚ) := by norm_num
    rw [hg_eq, h991]
    simpa using h2

/-- **Normal Stops with `Z ≤ 1.04 b` Have Probability `< 0.001` for All `b ≥ 4096`
(`W1722` §2 line 46 & lines 142–143)**:
Each of the two score-tail components (`185 b (0.65)^b` and `0.017 b (0.991)^b`) is `< 0.0004`,
and their combined sum is `< 0.0008 < 0.001` for every `b ≥ 4096`. -/
theorem score_tail_104b_lt_0001 {b : ℕ} (hb : 4096 ≤ b) :
    185 * (b : ℚ) * (65 / 100 : ℚ) ^ b < 4 / 10000 ∧
    (17 / 1000 : ℚ) * (b : ℚ) * (991 / 1000 : ℚ) ^ b < 4 / 10000 ∧
    185 * (b : ℚ) * (65 / 100 : ℚ) ^ b +
      (17 / 1000 : ℚ) * (b : ℚ) * (991 / 1000 : ℚ) ^ b < 1 / 1000 := by
  rcases score_enclosure_nat_checks with ⟨_, _, _, ht1, ht2⟩
  have h1 : 185 * (b : ℚ) * (65 / 100 : ℚ) ^ b < 4 / 10000 := by
    refine tail_lt_of_ge_4096 (by norm_num) (by norm_num) (by norm_num) ?_ hb
    have hpre : ((185 : ℚ) * 4096) = ((185 * 4096 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) := by norm_num
    have h65 : (65 / 100 : ℚ) = ((65 : ℕ) : ℚ) / ((100 : ℕ) : ℚ) := by norm_num
    have hrhs : (4 / 10000 : ℚ) = ((4 : ℕ) : ℚ) / ((10000 : ℕ) : ℚ) := by norm_num
    rw [hpre, h65, hrhs]
    exact rat_mul_div_pow_lt_of_nat (by decide) (by decide) (by decide) ht1
  have h2 : (17 / 1000 : ℚ) * (b : ℚ) * (991 / 1000 : ℚ) ^ b < 4 / 10000 := by
    refine tail_lt_of_ge_4096 (by norm_num) (by norm_num) (by norm_num) ?_ hb
    have hpre : ((17 / 1000 : ℚ) * 4096) = ((17 * 4096 : ℕ) : ℚ) / ((1000 : ℕ) : ℚ) := by norm_num
    have h991 : (991 / 1000 : ℚ) = ((991 : ℕ) : ℚ) / ((1000 : ℕ) : ℚ) := by norm_num
    have hrhs : (4 / 10000 : ℚ) = ((4 : ℕ) : ℚ) / ((10000 : ℕ) : ℚ) := by norm_num
    rw [hpre, h991, hrhs]
    exact rat_mul_div_pow_lt_of_nat (by decide) (by decide) (by decide) ht2
  exact ⟨h1, h2, by linarith⟩

private theorem early_height_nat_checks :
    (2914 ^ 11 * 3000 ^ 70) * (1000 ^ 10 * 1 ^ 1) <
      ((4 * 994) ^ 10 * 1 ^ 1) * (1000 ^ 11 * 2914 ^ 70) ∧
    ((2 * 4096) * 994 ^ 4096) * 10000 < 4 * (1000 * 1000 ^ 4096) := by
  decide +kernel

/-- **Early Height-Stop Enclosures (`W1722` §3 Eq. (3) & lines 144–147)**:
Certifies `4/3 + 16/9 < 3.4`, the Eq. (3) prefactor `< 0.002`, and
`g^11 * (3 / g)^70 < (4 * 0.994)^10`. -/
theorem early_height_stop_enclosures :
    (4 / 3 : ℚ) + 16 / 9 < 34 / 10 ∧
    33 * (3001 / 1000 : ℚ) ^ 2 * (34 / 10 : ℚ) /
      (g * (133 / 100 : ℚ) * (2 : ℚ) ^ 17) < 2 / 1000 ∧
    g ^ 11 * (3 / g) ^ 70 < (4 * (994 / 1000 : ℚ)) ^ 10 := by
  rcases early_height_nat_checks with ⟨hpow, _⟩
  refine ⟨by norm_num, by unfold g; norm_num, ?_⟩
  have h1 :=
    rat_two_pow_lt_two_pow_of_nat (by decide) (by decide) (by decide) (by decide) hpow
  have hg_eq : g = ((2914 : ℕ) : ℚ) / ((1000 : ℕ) : ℚ) := by unfold g; norm_num
  have h3g : (3 / g) = ((3000 : ℕ) : ℚ) / ((2914 : ℕ) : ℚ) := by unfold g; norm_num
  have h4994 : (4 : ℚ) * (994 / 1000 : ℚ) = ((4 * 994 : ℕ) : ℚ) / ((1000 : ℕ) : ℚ) := by norm_num
  rw [h3g, hg_eq, h4994]
  simpa using h1

/-- **Early Height-Stop Probability (`W1722` §3 Eq. (3)) `< 0.001` for All `b ≥ 4096`**:
For every `b ≥ 4096`, `0.002 * b * (0.994)^b < 0.0004 < 0.001`, and the 10th power of the full
displayed Eq. (3) expression is strictly `< (0.001)^10`. -/
theorem early_height_stop_7b_lt_0001 {b : ℕ} (hb : 4096 ≤ b) :
    (2 / 1000 : ℚ) * (b : ℚ) * (994 / 1000 : ℚ) ^ b < 4 / 10000 ∧
    (2 / 1000 : ℚ) * (b : ℚ) * (994 / 1000 : ℚ) ^ b < 1 / 1000 ∧
    (33 * (3001 / 1000 : ℚ) ^ 2 * (34 / 10 : ℚ) /
      (g * (133 / 100 : ℚ) * (2 : ℚ) ^ 17) * (b : ℚ)) ^ 10 *
      ((g ^ 11 * (3 / g) ^ 70) / (4 : ℚ) ^ 10) ^ b <
      (1 / 1000 : ℚ) ^ 10 := by
  rcases early_height_nat_checks with ⟨_, ht⟩
  rcases early_height_stop_enclosures with ⟨_, hpre, hbase10⟩
  have h4 : (2 / 1000 : ℚ) * (b : ℚ) * (994 / 1000 : ℚ) ^ b < 4 / 10000 := by
    refine tail_lt_of_ge_4096 (by norm_num) (by norm_num) (by norm_num) ?_ hb
    have hpre0 : ((2 / 1000 : ℚ) * 4096) = ((2 * 4096 : ℕ) : ℚ) / ((1000 : ℕ) : ℚ) := by norm_num
    have h994 : (994 / 1000 : ℚ) = ((994 : ℕ) : ℚ) / ((1000 : ℕ) : ℚ) := by norm_num
    have hrhs : (4 / 10000 : ℚ) = ((4 : ℕ) : ℚ) / ((10000 : ℕ) : ℚ) := by norm_num
    rw [hpre0, h994, hrhs]
    exact rat_mul_div_pow_lt_of_nat (by decide) (by decide) (by decide) ht
  have h1 : (2 / 1000 : ℚ) * (b : ℚ) * (994 / 1000 : ℚ) ^ b < 1 / 1000 := by linarith
  refine ⟨h4, h1, ?_⟩
  have hb_pos_nat : 0 < b := lt_of_lt_of_le (by decide : 0 < 4096) hb
  have hb_pos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb_pos_nat
  have hpre_nn :
      0 ≤ 33 * (3001 / 1000 : ℚ) ^ 2 * (34 / 10 : ℚ) /
        (g * (133 / 100 : ℚ) * (2 : ℚ) ^ 17) * (b : ℚ) := by
    have hg : 0 < g := g_pos
    positivity
  have hpre_lt :
      33 * (3001 / 1000 : ℚ) ^ 2 * (34 / 10 : ℚ) /
        (g * (133 / 100 : ℚ) * (2 : ℚ) ^ 17) * (b : ℚ) <
      (2 / 1000 : ℚ) * (b : ℚ) :=
    mul_lt_mul_of_pos_right hpre hb_pos
  have hpre10 :
      (33 * (3001 / 1000 : ℚ) ^ 2 * (34 / 10 : ℚ) /
        (g * (133 / 100 : ℚ) * (2 : ℚ) ^ 17) * (b : ℚ)) ^ 10 ≤
      ((2 / 1000 : ℚ) * (b : ℚ)) ^ 10 :=
    pow_le_pow_left₀ hpre_nn (le_of_lt hpre_lt) 10
  have hbase_div :
      (g ^ 11 * (3 / g) ^ 70) / (4 : ℚ) ^ 10 < ((994 / 1000 : ℚ) ^ 10) := by
    rw [div_lt_iff₀ (by positivity)]
    calc
      g ^ 11 * (3 / g) ^ 70 < (4 * (994 / 1000 : ℚ)) ^ 10 := hbase10
      _ = (994 / 1000 : ℚ) ^ 10 * (4 : ℚ) ^ 10 := by rw [mul_pow]; ring
  have hbase_nn : 0 ≤ (g ^ 11 * (3 / g) ^ 70) / (4 : ℚ) ^ 10 := by
    have hg : 0 < g := g_pos
    positivity
  have hpow_b :
      ((g ^ 11 * (3 / g) ^ 70) / (4 : ℚ) ^ 10) ^ b <
        (((994 / 1000 : ℚ) ^ 10) ^ b) :=
    pow_lt_pow_left₀ hbase_div hbase_nn (Nat.ne_of_gt hb_pos_nat)
  have hpre2_pos : 0 < ((2 / 1000 : ℚ) * (b : ℚ)) ^ 10 := by positivity
  have hcomm :
      (((994 / 1000 : ℚ) ^ 10) ^ b) = (((994 / 1000 : ℚ) ^ b) ^ 10) := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  calc
    (33 * (3001 / 1000 : ℚ) ^ 2 * (34 / 10 : ℚ) /
      (g * (133 / 100 : ℚ) * (2 : ℚ) ^ 17) * (b : ℚ)) ^ 10 *
      ((g ^ 11 * (3 / g) ^ 70) / (4 : ℚ) ^ 10) ^ b
        ≤ ((2 / 1000 : ℚ) * (b : ℚ)) ^ 10 *
          ((g ^ 11 * (3 / g) ^ 70) / (4 : ℚ) ^ 10) ^ b :=
          mul_le_mul_of_nonneg_right hpre10 (pow_nonneg hbase_nn b)
    _ < ((2 / 1000 : ℚ) * (b : ℚ)) ^ 10 * (((994 / 1000 : ℚ) ^ 10) ^ b) :=
          mul_lt_mul_of_pos_left hpow_b hpre2_pos
    _ = ((2 / 1000 : ℚ) * (b : ℚ) * (994 / 1000 : ℚ) ^ b) ^ 10 := by
          rw [hcomm, ← mul_pow]
    _ < (1 / 1000 : ℚ) ^ 10 :=
          pow_lt_pow_left₀ h1 (by positivity) (by norm_num)

private theorem chernoff_nat_checks :
    (278002 ^ 25 * 1 ^ 1) * (10000 ^ 25 * 100 ^ 16) <
      (9994 ^ 25 * 93 ^ 16) * (291400 ^ 25 * 1 ^ 1) ∧
    (1 * 9994 ^ (5 * 4096)) * 1000 < 1 * (1 * 10000 ^ (5 * 4096)) := by
  decide +kernel

/-- **Switch-Toss MGF Base Contraction (`W1722` §3 Eq. line 71 & line 150)**:
`((1 + (g - 1) * 0.93) / g)^25 < 0.9994^25 * 0.93^16`. -/
theorem switch_toss_mgf_step :
    ((1 + (g - 1) * zVal) / g) ^ 25 < (9994 / 10000 : ℚ) ^ 25 * zVal ^ 16 := by
  rcases chernoff_nat_checks with ⟨hmgf, _⟩
  have h1 :=
    rat_two_pow_lt_two_pow_of_nat (by decide) (by decide) (by decide) (by decide) hmgf
  have hbase : (1 + (g - 1) * zVal) / g = ((278002 : ℕ) : ℚ) / ((291400 : ℕ) : ℚ) := by
    unfold g zVal; norm_num
  have h9994 : (9994 / 10000 : ℚ) = ((9994 : ℕ) : ℚ) / ((10000 : ℕ) : ℚ) := by norm_num
  have hz : zVal = ((93 : ℕ) : ℚ) / ((100 : ℕ) : ℚ) := by unfold zVal; norm_num
  rw [hbase, h9994, hz]
  simpa using h1

/-- **Switch-Toss Chernoff Tail `< 0.001` for All `b ≥ 4096`, `N ≥ 5 b`
(`W1722` §3 lines 68–73 & lines 149–151)**:
In particular, since `⌈5.9 b⌉ ≥ 5 b`, fewer than `0.64 N` switches among the first `N` tosses
has Chernoff upper bound `< (0.9994)^N < 0.001`. -/
theorem switch_toss_chernoff_lt_0001 {b N : ℕ} (hb : 4096 ≤ b) (hN : 5 * b ≤ N) :
    (9994 / 10000 : ℚ) ^ N < 1 / 1000 ∧
    ((1 + (g - 1) * zVal) / g) ^ (25 * N) < zVal ^ (16 * N) * (1 / 1000 : ℚ) ^ 25 := by
  rcases chernoff_nat_checks with ⟨_, hbase⟩
  have h5_4096 : 5 * 4096 ≤ N := le_trans (Nat.mul_le_mul_left 5 hb) hN
  have hbase_q : (9994 / 10000 : ℚ) ^ (5 * 4096) < 1 / 1000 := by
    have h0 := rat_mul_div_pow_lt_of_nat (by decide) (by decide) (by decide) hbase
    have h9994 : (9994 / 10000 : ℚ) = ((9994 : ℕ) : ℚ) / ((10000 : ℕ) : ℚ) := by norm_num
    have hrhs : (1 / 1000 : ℚ) = ((1 : ℕ) : ℚ) / ((1000 : ℕ) : ℚ) := by norm_num
    rw [h9994, hrhs]
    simpa using h0
  have hmono : (9994 / 10000 : ℚ) ^ N ≤ (9994 / 10000 : ℚ) ^ (5 * 4096) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h5_4096
  have h1 : (9994 / 10000 : ℚ) ^ N < 1 / 1000 := lt_of_le_of_lt hmono hbase_q
  refine ⟨h1, ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le (by decide : 0 < 5 * 4096) h5_4096
  have hstep_nn : 0 ≤ ((1 + (g - 1) * zVal) / g) ^ 25 := by
    unfold g zVal; positivity
  have hpowN :
      (((1 + (g - 1) * zVal) / g) ^ 25) ^ N <
        ((9994 / 10000 : ℚ) ^ 25 * zVal ^ 16) ^ N :=
    pow_lt_pow_left₀ switch_toss_mgf_step hstep_nn (Nat.ne_of_gt hN_pos)
  have hz_pos : 0 < zVal ^ (16 * N) :=
    pow_pos (by unfold zVal; norm_num) (16 * N)
  have h9994_nn : 0 ≤ (9994 / 10000 : ℚ) ^ N :=
    pow_nonneg (by norm_num) N
  have htail25 : ((9994 / 10000 : ℚ) ^ N) ^ 25 < (1 / 1000 : ℚ) ^ 25 :=
    pow_lt_pow_left₀ h1 h9994_nn (by decide)
  have hcomm25 : (((9994 / 10000 : ℚ) ^ 25) ^ N) = (((9994 / 10000 : ℚ) ^ N) ^ 25) := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  calc
    ((1 + (g - 1) * zVal) / g) ^ (25 * N)
        = (((1 + (g - 1) * zVal) / g) ^ 25) ^ N := by rw [pow_mul]
    _ < ((9994 / 10000 : ℚ) ^ 25 * zVal ^ 16) ^ N := hpowN
    _ = zVal ^ (16 * N) * ((9994 / 10000 : ℚ) ^ N) ^ 25 := by
        rw [mul_pow, hcomm25, ← pow_mul zVal 16 N, mul_comm]
    _ < zVal ^ (16 * N) * (1 / 1000 : ℚ) ^ 25 :=
        mul_lt_mul_of_pos_left htail25 hz_pos

/-- `⌈5.9 b⌉ ≥ 5 b` for all `b : ℕ`, connecting `N = ⌈5.9 b⌉` in `W1722` §3 line 68 to `N ≥ 5 b`. -/
theorem five_mul_le_ceil_59b (b : ℕ) :
    5 * b ≤ Nat.ceil ((59 / 10 : ℚ) * (b : ℚ)) := by
  have hq : ((5 * b : ℕ) : ℚ) ≤ (59 / 10 : ℚ) * (b : ℚ) := by
    have hb : (0 : ℚ) ≤ (b : ℚ) := Nat.cast_nonneg b
    push_cast
    linarith
  exact Nat.cast_le.mp (le_trans hq (Nat.le_ceil _))

/-- **Qualifying Switches Lower Bound `> 2 b` for All `b ≥ 4096` (`W1722` §3 line 78 & line 132)**:
`((0.64 * 5.9) - 60 / 41) * b - 1200 > 2 * b` for all `b ≥ 4096`. -/
theorem qualifying_switches_gt_2b {b : ℕ} (hb : 4096 ≤ b) :
    2 * (b : ℚ) < ((64 / 100 : ℚ) * (59 / 10 : ℚ) - 60 / 41) * (b : ℚ) - 1200 := by
  have hb_q : (4096 : ℚ) ≤ (b : ℚ) := Nat.cast_le.mpr hb
  linarith

/-- Symbolic five-exclusion budget inequality `1 - 0.19 - 0.006 - 3 * 0.001 = 0.801 > 0.80`. -/
theorem five_exclusion_budget_gt_080 {e1 e2 e3 e4 e5 : ℚ}
    (h1 : e1 ≤ 19 / 100) (h2 : e2 < 6 / 1000)
    (h3 : e3 < 1 / 1000) (h4 : e4 < 1 / 1000) (h5 : e5 < 1 / 1000) :
    (80 / 100 : ℚ) < 1 - e1 - e2 - e3 - e4 - e5 := by
  linarith

/-- **Combined Normal-Stop Dichotomy Probability `> 0.80` for All `b ≥ 4096`
(`W1722` §1 lines 17–21, §3 line 81, & line 152)**:
Subtracting the early abort bound (`≤ 0.19`), late dummy extra loss (`< 0.006`), `Z ≤ 1.04 b`
score tail (`< 0.001`), early `7b` height-stop tail (`< 0.001`), and switch-toss Chernoff tail
(`< 0.001`) leaves probability strictly exceeding `0.801 > 0.80`. -/
theorem dichotomy_probability_gt_080 {b N : ℕ} {earlyCost : ℚ}
    (hb : 4096 ≤ b) (hN : 5 * b ≤ N) (hearly : earlyCost ≤ 19 / 100) :
    (80 / 100 : ℚ) <
      1 - earlyCost -
        (((25 / 100 : ℚ) / (403 / 1000)) * 115 *
          ((9865 / 10000 : ℚ) * 176 / 175) ^ 1200) -
        (185 * (b : ℚ) * (65 / 100 : ℚ) ^ b +
          (17 / 1000 : ℚ) * (b : ℚ) * (991 / 1000 : ℚ) ^ b) -
        ((2 / 1000 : ℚ) * (b : ℚ) * (994 / 1000 : ℚ) ^ b) -
        ((9994 / 10000 : ℚ) ^ N) :=
  five_exclusion_budget_gt_080
    hearly
    late_dummy_extra_loss_lt_0006
    (score_tail_104b_lt_0001 hb).2.2
    (early_height_stop_7b_lt_0001 hb).2.1
    (switch_toss_chernoff_lt_0001 hb hN).1

/-!
## Part 2: §4 Two-Slot Integral Matching Decomposition and Expected Prefix-Weight Preservation
-/

/-- Row-slot 0 (`2 * v`, unit slot of demand `1`) for failing middle `v : Fin m`. -/
def slot0 {m : ℕ} (v : Fin m) : Fin (2 * m) :=
  ⟨2 * v.1, by omega⟩

/-- Row-slot 1 (`2 * v + 1`, secondary slot of demand `d_v - 1`) for failing middle `v : Fin m`. -/
def slot1 {m : ℕ} (v : Fin m) : Fin (2 * m) :=
  ⟨2 * v.1 + 1, by omega⟩

/-- Real nonmiddle column index `u < n` inside `Fin (n + 4 * m)`. -/
def realCol {m n : ℕ} (u : Fin n) : Fin (n + 4 * m) :=
  ⟨u.1, by omega⟩

/-- Private dummy column for `(v, slot 0)` at index `n + 4 * v` (`W1722` line 218). -/
def dummyCol0 {m n : ℕ} (v : Fin m) : Fin (n + 4 * m) :=
  ⟨n + 4 * v.1, by omega⟩

/-- Private dummy column for `(v, slot 1)` at index `n + 4 * v + 1` (`W1722` line 218). -/
def dummyCol1 {m n : ℕ} (v : Fin m) : Fin (n + 4 * m) :=
  ⟨n + 4 * v.1 + 1, by omega⟩

/-- Private blank column for `(v, slot 0)` at index `n + 4 * v + 2` (`W1722` line 210). -/
def blankCol0 {m n : ℕ} (v : Fin m) : Fin (n + 4 * m) :=
  ⟨n + 4 * v.1 + 2, by omega⟩

/-- Private blank column for `(v, slot 1)` at index `n + 4 * v + 3` (`W1722` line 210). -/
def blankCol1 {m n : ℕ} (v : Fin m) : Fin (n + 4 * m) :=
  ⟨n + 4 * v.1 + 3, by omega⟩

theorem slot0_ne_slot1 {m : ℕ} (v : Fin m) : slot0 v ≠ slot1 v := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [slot0, slot1] at hv
  omega

/-- Sum over `Fin (2 * m)` splits into pairs `(slot0 v, slot1 v)` over `v : Fin m`. -/
theorem sum_fin_two_mul :
    ∀ (m : ℕ) (f : Fin (2 * m) → ℚ),
      ∑ r : Fin (2 * m), f r = ∑ v : Fin m, (f (slot0 v) + f (slot1 v))
  | 0, _ => by simp
  | m + 1, f => by
      have hcast : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
      let e : Fin (2 * m + 1 + 1) ≃ Fin (2 * (m + 1)) := finCongr hcast.symm
      rw [← Equiv.sum_comp e f]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hih := sum_fin_two_mul m (fun r : Fin (2 * m) => f ⟨r.1, by omega⟩)
      have hpre :
          (∑ x : Fin (2 * m), f (e x.castSucc.castSucc)) =
            ∑ r : Fin (2 * m), f ⟨r.1, by omega⟩ := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rfl
      rw [hpre, hih, Fin.sum_univ_castSucc]
      have hsum_m :
          (∑ v : Fin m, (f ⟨(slot0 v).1, by omega⟩ + f ⟨(slot1 v).1, by omega⟩)) =
            ∑ v : Fin m, (f (slot0 v.castSucc) + f (slot1 v.castSucc)) := by
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rfl
      rw [hsum_m]
      have hl0 : f (e (Fin.last (2 * m)).castSucc) = f (slot0 (Fin.last m)) := by
        apply congrArg f
        ext
        dsimp [e, slot0]
      have hl1 : f (e (Fin.last (2 * m + 1))) = f (slot1 (Fin.last m)) := by
        apply congrArg f
        ext
        dsimp [e, slot1]
      rw [hl0, hl1, add_assoc]

/-- Row-to-middle projection `r ↦ r / 2` from `Fin (2 * m)` to `Fin m`. -/
def slotMid {m : ℕ} (r : Fin (2 * m)) : Fin m :=
  ⟨r.1 / 2, by omega⟩

/-- **§4 Two-Slot Row-Expansion Matrix (`W1722` §4 lines 87–88 & lines 204–220)**:
Splits each failing middle `v : Fin m` (`1 ≤ d_v ≤ 2`, `(∑_u alloc_{v,u}) + dummy_v = d_v`)
proportionally into `slot 0` (unit active demand `1`, blank `0`) and `slot 1` (active demand
`d_v - 1`, private blank `2 - d_v`) across `n` real nonmiddle columns, `2 m` private dummy
columns, and `2 m` private blank columns. -/
def twoSlotMatrix (m n : ℕ) (d : Fin m → ℚ)
    (alloc : Fin m → Fin n → ℚ) (dummy : Fin m → ℚ)
    (r : Fin (2 * m)) (c : Fin (n + 4 * m)) : ℚ :=
  if r.1 % 2 = 0 then
    if hc : c.1 < n then
      (1 / d (slotMid r)) * alloc (slotMid r) ⟨c.1, hc⟩
    else if c.1 = n + 4 * (slotMid r).1 then
      (1 / d (slotMid r)) * dummy (slotMid r)
    else 0
  else
    if hc : c.1 < n then
      ((d (slotMid r) - 1) / d (slotMid r)) * alloc (slotMid r) ⟨c.1, hc⟩
    else if c.1 = n + 4 * (slotMid r).1 + 1 then
      ((d (slotMid r) - 1) / d (slotMid r)) * dummy (slotMid r)
    else if c.1 = n + 4 * (slotMid r).1 + 3 then
      2 - d (slotMid r)
    else 0

theorem slotMid_slot0 {m : ℕ} (v : Fin m) : slotMid (slot0 v) = v := by
  ext; dsimp [slotMid, slot0]; omega

theorem slotMid_slot1 {m : ℕ} (v : Fin m) : slotMid (slot1 v) = v := by
  ext; dsimp [slotMid, slot1]; omega

theorem twoSlotMatrix_nonneg {m n : ℕ} {d : Fin m → ℚ}
    {alloc : Fin m → Fin n → ℚ} {dummy : Fin m → ℚ}
    (hd1 : ∀ v, 1 ≤ d v) (hd2 : ∀ v, d v ≤ 2)
    (halloc : ∀ v u, 0 ≤ alloc v u) (hdummy : ∀ v, 0 ≤ dummy v)
    (r : Fin (2 * m)) (c : Fin (n + 4 * m)) :
    0 ≤ twoSlotMatrix m n d alloc dummy r c := by
  unfold twoSlotMatrix
  have hdv_pos : 0 < d (slotMid r) := lt_of_lt_of_le zero_lt_one (hd1 (slotMid r))
  have hdv_sub : 0 ≤ d (slotMid r) - 1 := sub_nonneg.mpr (hd1 (slotMid r))
  have h2_sub : 0 ≤ 2 - d (slotMid r) := sub_nonneg.mpr (hd2 (slotMid r))
  by_cases hpar : r.1 % 2 = 0
  · rw [if_pos hpar]
    by_cases hc : c.1 < n
    · rw [dif_pos hc]
      exact mul_nonneg (by positivity) (halloc (slotMid r) ⟨c.1, hc⟩)
    · rw [dif_neg hc]
      split_ifs
      · exact mul_nonneg (by positivity) (hdummy (slotMid r))
      · exact le_rfl
  · rw [if_neg hpar]
    by_cases hc : c.1 < n
    · rw [dif_pos hc]
      exact mul_nonneg (div_nonneg hdv_sub (le_of_lt hdv_pos)) (halloc (slotMid r) ⟨c.1, hc⟩)
    · rw [dif_neg hc]
      split_ifs
      · exact mul_nonneg (div_nonneg hdv_sub (le_of_lt hdv_pos)) (hdummy (slotMid r))
      · exact h2_sub
      · exact le_rfl

/-- **Two-Slot Real Nonmiddle Marginal Identity (`W1722` §4 line 89)**:
For every failing middle `v` and real nonmiddle `u`, the sum of its `slot 0` and `slot 1`
allocations to `u` equals the original allocation `alloc v u`. -/
theorem twoSlotMatrix_real_marginal {m n : ℕ} {d : Fin m → ℚ}
    {alloc : Fin m → Fin n → ℚ} {dummy : Fin m → ℚ}
    (hd1 : ∀ v, 1 ≤ d v) (v : Fin m) (u : Fin n) :
    twoSlotMatrix m n d alloc dummy (slot0 v) (realCol u) +
      twoSlotMatrix m n d alloc dummy (slot1 v) (realCol u) =
    alloc v u := by
  unfold twoSlotMatrix
  have hpar0 : (slot0 v).1 % 2 = 0 := by dsimp [slot0]; omega
  have hpar1 : ¬ ((slot1 v).1 % 2 = 0) := by dsimp [slot1]; omega
  have hu : (realCol (m := m) u).1 < n := u.2
  rw [if_pos hpar0, dif_pos hu, if_neg hpar1, dif_pos hu, slotMid_slot0, slotMid_slot1]
  have hu_eq : (⟨(realCol (m := m) u).1, hu⟩ : Fin n) = u := Fin.ext rfl
  rw [hu_eq]
  have hdv_ne : d v ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (hd1 v))
  field_simp [hdv_ne]
  ring

/-- **Two-Slot Row-Sum Normalization (`W1722` §4 lines 87–88)**:
Every one of the `2 * m` row-slots has total allocation equal to `1`. -/
theorem twoSlotMatrix_row_sum_eq_one {m n : ℕ} {d : Fin m → ℚ}
    {alloc : Fin m → Fin n → ℚ} {dummy : Fin m → ℚ}
    (hd1 : ∀ v, 1 ≤ d v)
    (hrow : ∀ v, (∑ u : Fin n, alloc v u) + dummy v = d v)
    (r : Fin (2 * m)) :
    ∑ c : Fin (n + 4 * m), twoSlotMatrix m n d alloc dummy r c = 1 := by
  rw [Fin.sum_univ_add]
  let v : Fin m := slotMid r
  have hdv_ne : d v ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (hd1 v))
  by_cases hpar : r.1 % 2 = 0
  · have hreal :
        (∑ u : Fin n, twoSlotMatrix m n d alloc dummy r (Fin.castAdd (4 * m) u)) =
          (1 / d v) * ∑ u : Fin n, alloc v u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      unfold twoSlotMatrix
      have hu : (Fin.castAdd (4 * m) u).1 < n := u.2
      rw [if_pos hpar, dif_pos hu]
      rfl
    have hextra :
        (∑ k : Fin (4 * m), twoSlotMatrix m n d alloc dummy r (Fin.natAdd n k)) =
          (1 / d v) * dummy v := by
      let k0 : Fin (4 * m) := ⟨4 * v.1, by omega⟩
      rw [Finset.sum_eq_single k0]
      · unfold twoSlotMatrix
        have hnot : ¬ ((Fin.natAdd n k0).1 < n) := by dsimp [Fin.natAdd, k0]; omega
        have heq : (Fin.natAdd n k0).1 = n + 4 * (slotMid r).1 := rfl
        rw [if_pos hpar, dif_neg hnot, if_pos heq]
      · intro k _ hkne
        unfold twoSlotMatrix
        have hnot : ¬ ((Fin.natAdd n k).1 < n) := by dsimp [Fin.natAdd]; omega
        have hne : (Fin.natAdd n k).1 ≠ n + 4 * (slotMid r).1 := by
          intro hEq
          apply hkne
          ext
          dsimp [Fin.natAdd] at hEq
          dsimp [k0, v]
          omega
        rw [if_pos hpar, dif_neg hnot, if_neg hne]
      · intro hk0
        exact False.elim (hk0 (Finset.mem_univ k0))
    rw [hreal, hextra, ← mul_add, hrow v]
    field_simp [hdv_ne]
  · have hreal :
        (∑ u : Fin n, twoSlotMatrix m n d alloc dummy r (Fin.castAdd (4 * m) u)) =
          ((d v - 1) / d v) * ∑ u : Fin n, alloc v u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      unfold twoSlotMatrix
      have hu : (Fin.castAdd (4 * m) u).1 < n := u.2
      rw [if_neg hpar, dif_pos hu]
      rfl
    let k1 : Fin (4 * m) := ⟨4 * v.1 + 1, by omega⟩
    let k3 : Fin (4 * m) := ⟨4 * v.1 + 3, by omega⟩
    have hk13 : k1 ≠ k3 := by
      intro hEq
      have := congrArg Fin.val hEq
      dsimp [k1, k3] at this
      omega
    have hextra :
        (∑ k : Fin (4 * m), twoSlotMatrix m n d alloc dummy r (Fin.natAdd n k)) =
          ((d v - 1) / d v) * dummy v + (2 - d v) := by
      have hsub : ({k1, k3} : Finset (Fin (4 * m))) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hk13]
        have eval1 :
            twoSlotMatrix m n d alloc dummy r (Fin.natAdd n k1) =
              ((d v - 1) / d v) * dummy v := by
          unfold twoSlotMatrix
          have hnot : ¬ ((Fin.natAdd n k1).1 < n) := by dsimp [Fin.natAdd, k1]; omega
          have heq1 : (Fin.natAdd n k1).1 = n + 4 * (slotMid r).1 + 1 := by
            dsimp [Fin.natAdd, k1, v]; omega
          rw [if_neg hpar, dif_neg hnot, if_pos heq1]
        have eval3 :
            twoSlotMatrix m n d alloc dummy r (Fin.natAdd n k3) = 2 - d v := by
          unfold twoSlotMatrix
          have hnot : ¬ ((Fin.natAdd n k3).1 < n) := by dsimp [Fin.natAdd, k3]; omega
          have hne1 : (Fin.natAdd n k3).1 ≠ n + 4 * (slotMid r).1 + 1 := by
            dsimp [Fin.natAdd, k3, v]; omega
          have heq3 : (Fin.natAdd n k3).1 = n + 4 * (slotMid r).1 + 3 := by
            dsimp [Fin.natAdd, k3, v]; omega
          rw [if_neg hpar, dif_neg hnot, if_neg hne1, if_pos heq3]
        rw [eval1, eval3]
      · intro k _ hk_not
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
        rcases hk_not with ⟨hne1, hne3⟩
        unfold twoSlotMatrix
        have hnot : ¬ ((Fin.natAdd n k).1 < n) := by dsimp [Fin.natAdd]; omega
        have hne1' : (Fin.natAdd n k).1 ≠ n + 4 * (slotMid r).1 + 1 := by
          intro hEq; apply hne1; ext; dsimp [Fin.natAdd] at hEq; dsimp [k1, v]; omega
        have hne3' : (Fin.natAdd n k).1 ≠ n + 4 * (slotMid r).1 + 3 := by
          intro hEq; apply hne3; ext; dsimp [Fin.natAdd] at hEq; dsimp [k3, v]; omega
        rw [if_neg hpar, dif_neg hnot, if_neg hne1', if_neg hne3']
    rw [hreal, hextra, ← add_assoc, ← mul_add, hrow v]
    field_simp [hdv_ne]
    ring

/-- **Two-Slot Column-Capacity Bound (`W1722` §4 line 88)**:
Every column in `Fin (n + 4 * m)` (real nonmiddles, private dummies, and private blanks) has
column sum at most `1`. -/
theorem twoSlotMatrix_col_sum_le_one {m n : ℕ} {d : Fin m → ℚ}
    {alloc : Fin m → Fin n → ℚ} {dummy : Fin m → ℚ}
    (hd1 : ∀ v, 1 ≤ d v) (hd2 : ∀ v, d v ≤ 2)
    (halloc : ∀ v u, 0 ≤ alloc v u)
    (hrow : ∀ v, (∑ u : Fin n, alloc v u) + dummy v = d v)
    (hcol : ∀ u : Fin n, ∑ v : Fin m, alloc v u ≤ 1)
    (c : Fin (n + 4 * m)) :
    ∑ r : Fin (2 * m), twoSlotMatrix m n d alloc dummy r c ≤ 1 := by
  by_cases hc : c.1 < n
  · rw [sum_fin_two_mul]
    let u : Fin n := ⟨c.1, hc⟩
    have hcu : c = realCol u := Fin.ext rfl
    rw [hcu]
    have hmarg :
        (∑ v : Fin m,
          (twoSlotMatrix m n d alloc dummy (slot0 v) (realCol u) +
            twoSlotMatrix m n d alloc dummy (slot1 v) (realCol u))) =
        ∑ v : Fin m, alloc v u := by
      refine Finset.sum_congr rfl (fun v _ => ?_)
      exact twoSlotMatrix_real_marginal hd1 v u
    rw [hmarg]
    exact hcol u
  · let k : ℕ := c.1 - n
    have hk_lt : k < 4 * m := by dsimp [k]; omega
    let v0 : Fin m := ⟨k / 4, by omega⟩
    have hdummy_le : dummy v0 ≤ d v0 := by
      have hsum_nn : 0 ≤ ∑ u : Fin n, alloc v0 u :=
        Finset.sum_nonneg (fun u _ => halloc v0 u)
      linarith [hrow v0]
    have hdv_pos : 0 < d v0 := lt_of_lt_of_le zero_lt_one (hd1 v0)
    have hrem : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hrem with hr0 | hr1 | hr2 | hr3
    · rw [Finset.sum_eq_single (slot0 v0)]
      · unfold twoSlotMatrix
        have hpar : (slot0 v0).1 % 2 = 0 := by dsimp [slot0]; omega
        rw [if_pos hpar, dif_neg hc, slotMid_slot0]
        have heq : c.1 = n + 4 * v0.1 := by dsimp [v0, k] at *; omega
        rw [if_pos heq, one_div_mul_eq_div, div_le_one hdv_pos]
        exact hdummy_le
      · intro r _ hrne
        unfold twoSlotMatrix
        by_cases hpar : r.1 % 2 = 0
        · rw [if_pos hpar, dif_neg hc]
          have hne : c.1 ≠ n + 4 * (slotMid r).1 := by
            intro hEq; apply hrne; ext; dsimp [slot0, slotMid, v0, k] at *; omega
          rw [if_neg hne]
        · rw [if_neg hpar, dif_neg hc]
          have hne1 : c.1 ≠ n + 4 * (slotMid r).1 + 1 := by dsimp [slotMid, k] at *; omega
          have hne3 : c.1 ≠ n + 4 * (slotMid r).1 + 3 := by dsimp [slotMid, k] at *; omega
          rw [if_neg hne1, if_neg hne3]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    · rw [Finset.sum_eq_single (slot1 v0)]
      · unfold twoSlotMatrix
        have hpar : ¬ ((slot1 v0).1 % 2 = 0) := by dsimp [slot1]; omega
        rw [if_neg hpar, dif_neg hc, slotMid_slot1]
        have heq1 : c.1 = n + 4 * v0.1 + 1 := by dsimp [v0, k] at *; omega
        rw [if_pos heq1]
        have hsub_nn : 0 ≤ d v0 - 1 := sub_nonneg.mpr (hd1 v0)
        have h1 : ((d v0 - 1) / d v0) * dummy v0 ≤ ((d v0 - 1) / d v0) * d v0 :=
          mul_le_mul_of_nonneg_left hdummy_le (div_nonneg hsub_nn (le_of_lt hdv_pos))
        have h2 : ((d v0 - 1) / d v0) * d v0 = d v0 - 1 := div_mul_cancel₀ _ (ne_of_gt hdv_pos)
        linarith [hd2 v0]
      · intro r _ hrne
        unfold twoSlotMatrix
        by_cases hpar : r.1 % 2 = 0
        · rw [if_pos hpar, dif_neg hc]
          have hne : c.1 ≠ n + 4 * (slotMid r).1 := by dsimp [slotMid, k] at *; omega
          rw [if_neg hne]
        · rw [if_neg hpar, dif_neg hc]
          have hne1 : c.1 ≠ n + 4 * (slotMid r).1 + 1 := by
            intro hEq; apply hrne; ext; dsimp [slot1, slotMid, v0, k] at *; omega
          have hne3 : c.1 ≠ n + 4 * (slotMid r).1 + 3 := by dsimp [slotMid, k] at *; omega
          rw [if_neg hne1, if_neg hne3]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    · have hzero : ∀ r : Fin (2 * m), twoSlotMatrix m n d alloc dummy r c = 0 := by
        intro r
        unfold twoSlotMatrix
        have hne0 : c.1 ≠ n + 4 * (slotMid r).1 := by dsimp [slotMid, k] at *; omega
        have hne1 : c.1 ≠ n + 4 * (slotMid r).1 + 1 := by dsimp [slotMid, k] at *; omega
        have hne3 : c.1 ≠ n + 4 * (slotMid r).1 + 3 := by dsimp [slotMid, k] at *; omega
        by_cases hpar : r.1 % 2 = 0
        · rw [if_pos hpar, dif_neg hc, if_neg hne0]
        · rw [if_neg hpar, dif_neg hc, if_neg hne1, if_neg hne3]
      rw [Finset.sum_eq_zero (fun r _ => hzero r)]
      exact zero_le_one
    · rw [Finset.sum_eq_single (slot1 v0)]
      · unfold twoSlotMatrix
        have hpar : ¬ ((slot1 v0).1 % 2 = 0) := by dsimp [slot1]; omega
        rw [if_neg hpar, dif_neg hc, slotMid_slot1]
        have hne1 : c.1 ≠ n + 4 * v0.1 + 1 := by dsimp [v0, k] at *; omega
        have heq3 : c.1 = n + 4 * v0.1 + 3 := by dsimp [v0, k] at *; omega
        rw [if_neg hne1, if_pos heq3]
        linarith [hd1 v0]
      · intro r _ hrne
        unfold twoSlotMatrix
        by_cases hpar : r.1 % 2 = 0
        · rw [if_pos hpar, dif_neg hc]
          have hne0 : c.1 ≠ n + 4 * (slotMid r).1 := by dsimp [slotMid, k] at *; omega
          rw [if_neg hne0]
        · rw [if_neg hpar, dif_neg hc]
          have hne1 : c.1 ≠ n + 4 * (slotMid r).1 + 1 := by dsimp [slotMid, k] at *; omega
          have hne3 : c.1 ≠ n + 4 * (slotMid r).1 + 3 := by
            intro hEq; apply hrne; ext; dsimp [slot1, slotMid, v0, k] at *; omega
          rw [if_neg hne1, if_neg hne3]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))

/-- **Two-Slot Total Private Dummy Sum Equals Cell Deficit (`W1722` line 220)**:
For every failing middle `v`, its two private dummy columns carry total mass `dummy v`. -/
theorem twoSlotMatrix_dummy_marginal {m n : ℕ} {d : Fin m → ℚ}
    {alloc : Fin m → Fin n → ℚ} {dummy : Fin m → ℚ}
    (hd1 : ∀ v, 1 ≤ d v) (v : Fin m) :
    twoSlotMatrix m n d alloc dummy (slot0 v) (dummyCol0 v) +
      twoSlotMatrix m n d alloc dummy (slot1 v) (dummyCol1 v) =
    dummy v := by
  unfold twoSlotMatrix
  have hpar0 : (slot0 v).1 % 2 = 0 := by dsimp [slot0]; omega
  have hpar1 : ¬ ((slot1 v).1 % 2 = 0) := by dsimp [slot1]; omega
  have hnot0 : ¬ ((dummyCol0 (n := n) v).1 < n) := by dsimp [dummyCol0]; omega
  have hnot1 : ¬ ((dummyCol1 (n := n) v).1 < n) := by dsimp [dummyCol1]; omega
  rw [if_pos hpar0, dif_neg hnot0, if_neg hpar1, dif_neg hnot1, slotMid_slot0, slotMid_slot1]
  have heq0 : (dummyCol0 (n := n) v).1 = n + 4 * v.1 := rfl
  have heq1 : (dummyCol1 (n := n) v).1 = n + 4 * v.1 + 1 := rfl
  rw [if_pos heq0, if_pos heq1]
  have hdv_ne : d v ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (hd1 v))
  field_simp [hdv_ne]
  ring

/-- **Closed-Form Doubly-Stochastic Extension (`R ≤ C`, `W1722` lines 166–177)**:
Pads any nonnegative `R × C` rational matrix `M` (`R ≤ C`, row sums `= 1`, column sums `≤ 1`)
to a `C × C` doubly-stochastic nonnegative rational matrix `W` extending `M` on the first `R` rows
by distributing each column deficit `1 - ∑_r M_{r,c}` uniformly across the `C - R` extra rows. -/
theorem exists_doubly_stochastic_extension
    {R C : ℕ} (hRC : R ≤ C)
    (M : Fin R → Fin C → ℚ)
    (hM_nn : ∀ r c, 0 ≤ M r c)
    (hM_row : ∀ r, ∑ c : Fin C, M r c = 1)
    (hM_col : ∀ c, ∑ r : Fin R, M r c ≤ 1) :
    ∃ W : Fin C → Fin C → ℚ,
      (∀ i j, 0 ≤ W i j) ∧
      (∀ i : Fin C, ∑ j : Fin C, W i j = 1) ∧
      (∀ j : Fin C, ∑ i : Fin C, W i j = 1) ∧
      (∀ (r : Fin R) (j : Fin C), W (Fin.castLE hRC r) j = M r j) := by
  let hole : Fin C → ℚ := fun j => 1 - ∑ r : Fin R, M r j
  have hhole_nn : ∀ j, 0 ≤ hole j := fun j => sub_nonneg.mpr (hM_col j)
  have hhole_sum : ∑ j : Fin C, hole j = ((C - R : ℕ) : ℚ) := by
    dsimp [hole]
    rw [Finset.sum_sub_distrib]
    have hsum1 : (∑ _j : Fin C, (1 : ℚ)) = (C : ℚ) := by simp
    have hsumM : (∑ j : Fin C, ∑ r : Fin R, M r j) = (R : ℚ) := by
      rw [Finset.sum_comm]
      simp [hM_row]
    rw [hsum1, hsumM, Nat.cast_sub hRC]
  by_cases hEq : R = C
  · subst hEq
    refine ⟨M, hM_nn, hM_row, ?_, ?_⟩
    · intro j
      have hzero : ∑ j' : Fin R, hole j' = 0 := by simpa using hhole_sum
      have hj0 : hole j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => hhole_nn j')).mp hzero j (Finset.mem_univ j)
      dsimp [hole] at hj0
      linarith
    · intro r j
      rfl
  · have hlt : R < C := lt_of_le_of_ne hRC hEq
    have hdiff_pos : (0 : ℚ) < ((C - R : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
    let W : Fin C → Fin C → ℚ := fun i j =>
      if hi : i.1 < R then M ⟨i.1, hi⟩ j else hole j / ((C - R : ℕ) : ℚ)
    refine ⟨W, ?_, ?_, ?_, ?_⟩
    · intro i j
      dsimp [W]
      split_ifs with hi
      · exact hM_nn ⟨i.1, hi⟩ j
      · exact div_nonneg (hhole_nn j) (le_of_lt hdiff_pos)
    · intro i
      dsimp [W]
      by_cases hi : i.1 < R
      · simp only [hi, ↓reduceDIte]
        exact hM_row ⟨i.1, hi⟩
      · simp only [hi, ↓reduceDIte, div_eq_mul_inv, ← Finset.sum_mul]
        rw [hhole_sum, mul_inv_cancel₀ (ne_of_gt hdiff_pos)]
    · intro j
      have hsplit : R + (C - R) = C := Nat.add_sub_of_le hRC
      let e : Fin (R + (C - R)) ≃ Fin C := finCongr hsplit
      rw [← Equiv.sum_comp e (fun i => W i j), Fin.sum_univ_add]
      have htop :
          (∑ r : Fin R, W (e (Fin.castAdd (C - R) r)) j) = ∑ r : Fin R, M r j := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        dsimp [W, e]
        exact dif_pos r.2
      have hbot :
          (∑ k : Fin (C - R), W (e (Fin.natAdd R k)) j) = hole j := by
        have hconst :
            ∀ k : Fin (C - R), W (e (Fin.natAdd R k)) j = hole j / ((C - R : ℕ) : ℚ) := by
          intro k
          dsimp [W, e, Fin.natAdd]
          have hnot : ¬ (R + k.1 < R) := by omega
          exact dif_neg hnot
        simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_div_cancel₀ (hole j) (ne_of_gt hdiff_pos)
      rw [htop, hbot]
      dsimp [hole]
      ring
    · intro r j
      dsimp [W, Fin.castLE]
      exact dif_pos r.2

/-- Neighborhood of `A ⊆ Fin C` inside `U ⊆ Fin C` under relation `rel`. -/
private def hallNhbd {C : ℕ} (rel : Fin C → Fin C → Prop) [DecidableRel rel]
    (U A : Finset (Fin C)) : Finset (Fin C) :=
  U.filter (fun b => ∃ a ∈ A, rel a b)

/-- **Self-Contained Halmos–Vaughan Proof of Hall's Marriage Theorem on `Fin C`**:
If `1 ≤ C` and every subset `A ⊆ S` has `A.card ≤ (hallNhbd rel T A).card`, then there is an
injection on `S` mapping every `a ∈ S` to `f a ∈ T` with `rel a (f a)`. -/
theorem hall_marriage_fin {C : ℕ} (hC : 1 ≤ C)
    (rel : Fin C → Fin C → Prop) [DecidableRel rel] :
    ∀ (n : ℕ) (S T : Finset (Fin C)),
      S.card = n →
      (∀ A ⊆ S, A.card ≤ (hallNhbd rel T A).card) →
      ∃ f : Fin C → Fin C,
        (∀ a ∈ S, f a ∈ T ∧ rel a (f a)) ∧
        Set.InjOn f (S : Set (Fin C)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro S T hScard hHall
      by_cases hn0 : n = 0
      · subst hn0
        have hSempty : S = ∅ := Finset.card_eq_zero.mp hScard
        subst hSempty
        refine ⟨fun _ => ⟨0, by omega⟩, ?_, ?_⟩
        · intro a ha; simp at ha
        · intro a ha; simp at ha
      · have hS_pos : 0 < S.card := by omega
        by_cases hcrit :
            ∃ A, A ⊆ S ∧ A.Nonempty ∧ A ≠ S ∧ (hallNhbd rel T A).card ≤ A.card
        · rcases hcrit with ⟨A0, hA0_sub, hA0_ne, hA0_ne_S, hA0_le⟩
          let T1 := hallNhbd rel T A0
          have hT1_card : T1.card = A0.card :=
            le_antisymm hA0_le (hHall A0 hA0_sub)
          have hA0_pos : 0 < A0.card := Finset.Nonempty.card_pos hA0_ne
          have hA0_ssub : A0 ⊂ S := lt_of_le_of_ne hA0_sub hA0_ne_S
          have hA0_lt : A0.card < n := by
            rw [← hScard]; exact Finset.card_lt_card hA0_ssub
          have hHall1 : ∀ B ⊆ A0, B.card ≤ (hallNhbd rel T1 B).card := by
            intro B hB
            have heq : hallNhbd rel T1 B = hallNhbd rel T B := by
              ext b
              simp only [hallNhbd, T1, Finset.mem_filter]
              constructor
              · rintro ⟨⟨hbT, _⟩, hbB⟩
                exact ⟨hbT, hbB⟩
              · rintro ⟨hbT, ⟨a, haB, hrab⟩⟩
                exact ⟨⟨hbT, ⟨a, hB haB, hrab⟩⟩, ⟨a, haB, hrab⟩⟩
            rw [heq]
            exact hHall B (Finset.Subset.trans hB hA0_sub)
          obtain ⟨f1, hf1_mem, hf1_inj⟩ := ih A0.card hA0_lt A0 T1 rfl hHall1
          let S2 := S \ A0
          let T2 := T \ T1
          have hS2_card : S2.card = n - A0.card := by
            dsimp [S2]
            rw [Finset.card_sdiff_of_subset hA0_sub, hScard]
          have hS2_lt : S2.card < n := by omega
          have hHall2 : ∀ B ⊆ S2, B.card ≤ (hallNhbd rel T2 B).card := by
            intro B hB
            have hdisj : Disjoint B A0 :=
              Finset.disjoint_left.mpr (fun x hxB hxA0 =>
                (Finset.mem_sdiff.mp (hB hxB)).2 hxA0)
            have hBU_sub : B ∪ A0 ⊆ S :=
              Finset.union_subset (Finset.Subset.trans hB Finset.sdiff_subset) hA0_sub
            have hBU_card : (B ∪ A0).card = B.card + A0.card :=
              Finset.card_union_of_disjoint hdisj
            have hnhbd_sub : hallNhbd rel T (B ∪ A0) ⊆ hallNhbd rel T2 B ∪ T1 := by
              intro b hb
              simp only [hallNhbd, Finset.mem_filter, Finset.mem_union] at hb ⊢
              rcases hb with ⟨hbT, ⟨a, haBA, hrab⟩⟩
              by_cases hbT1 : b ∈ T1
              · exact Or.inr hbT1
              · left
                refine ⟨Finset.mem_sdiff.mpr ⟨hbT, hbT1⟩, ?_⟩
                rcases haBA with haB | haA0
                · exact ⟨a, haB, hrab⟩
                · exfalso
                  apply hbT1
                  simp only [T1, hallNhbd, Finset.mem_filter]
                  exact ⟨hbT, ⟨a, haA0, hrab⟩⟩
            have hcard_bound :
                B.card + A0.card ≤ (hallNhbd rel T2 B).card + A0.card := by
              calc
                B.card + A0.card
                    = (B ∪ A0).card := hBU_card.symm
                _ ≤ (hallNhbd rel T (B ∪ A0)).card := hHall (B ∪ A0) hBU_sub
                _ ≤ (hallNhbd rel T2 B ∪ T1).card := Finset.card_le_card hnhbd_sub
                _ ≤ (hallNhbd rel T2 B).card + T1.card := Finset.card_union_le _ _
                _ = (hallNhbd rel T2 B).card + A0.card := by rw [hT1_card]
            omega
          obtain ⟨f2, hf2_mem, hf2_inj⟩ := ih S2.card hS2_lt S2 T2 rfl hHall2
          let f : Fin C → Fin C := fun a => if a ∈ A0 then f1 a else f2 a
          refine ⟨f, ?_, ?_⟩
          · intro a haS
            dsimp [f]
            by_cases haA0 : a ∈ A0
            · simp only [haA0, ↓reduceIte]
              rcases hf1_mem a haA0 with ⟨hmem1, hrel1⟩
              exact ⟨(Finset.mem_filter.mp hmem1).1, hrel1⟩
            · simp only [haA0, ↓reduceIte]
              have haS2 : a ∈ S2 := Finset.mem_sdiff.mpr ⟨haS, haA0⟩
              rcases hf2_mem a haS2 with ⟨hmem2, hrel2⟩
              exact ⟨(Finset.mem_sdiff.mp hmem2).1, hrel2⟩
          · intro x hxS y hyS hxy
            dsimp [f] at hxy
            by_cases hxA0 : x ∈ A0 <;> by_cases hyA0 : y ∈ A0
            · simp only [hxA0, hyA0, ↓reduceIte] at hxy
              exact hf1_inj hxA0 hyA0 hxy
            · simp only [hxA0, hyA0, ↓reduceIte] at hxy
              have hxT1 : f1 x ∈ T1 := (hf1_mem x hxA0).1
              have hyT2 : f2 y ∈ T2 := (hf2_mem y (Finset.mem_sdiff.mpr ⟨hyS, hyA0⟩)).1
              rw [← hxy] at hyT2
              exact False.elim ((Finset.mem_sdiff.mp hyT2).2 hxT1)
            · simp only [hxA0, hyA0, ↓reduceIte] at hxy
              have hyT1 : f1 y ∈ T1 := (hf1_mem y hyA0).1
              have hxT2 : f2 x ∈ T2 := (hf2_mem x (Finset.mem_sdiff.mpr ⟨hxS, hxA0⟩)).1
              rw [hxy] at hxT2
              exact False.elim ((Finset.mem_sdiff.mp hxT2).2 hyT1)
            · simp only [hxA0, hyA0, ↓reduceIte] at hxy
              exact hf2_inj (Finset.mem_sdiff.mpr ⟨hxS, hxA0⟩)
                (Finset.mem_sdiff.mpr ⟨hyS, hyA0⟩) hxy
        · obtain ⟨a0, ha0S⟩ := Finset.card_pos.mp hS_pos
          have hsing : 1 ≤ (hallNhbd rel T {a0}).card := by
            simpa using hHall {a0} (Finset.singleton_subset_iff.mpr ha0S)
          obtain ⟨b0, hb0⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one hsing)
          have hb0T : b0 ∈ T := (Finset.mem_filter.mp hb0).1
          have hr0 : rel a0 b0 := by
            rcases (Finset.mem_filter.mp hb0).2 with ⟨a', ha', hr'⟩
            rw [Finset.mem_singleton] at ha'
            rwa [ha'] at hr'
          let S' := S.erase a0
          let T' := T.erase b0
          have hS'_card : S'.card = n - 1 := by
            dsimp [S']
            rw [Finset.card_erase_of_mem ha0S, hScard]
          have hS'_lt : S'.card < n := by omega
          have hHall' : ∀ A ⊆ S', A.card ≤ (hallNhbd rel T' A).card := by
            intro A hA
            by_cases hA_emp : A = ∅
            · subst hA_emp; simp
            · have hA_ne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA_emp
              have hA_sub_S : A ⊆ S := Finset.Subset.trans hA (Finset.erase_subset a0 S)
              have hA_ne_S : A ≠ S := by
                intro hEq
                have ha0A : a0 ∈ A := hEq ▸ ha0S
                exact (Finset.mem_erase.mp (hA ha0A)).1 rfl
              have hstrict : A.card < (hallNhbd rel T A).card := by
                by_contra hnot
                apply hcrit
                exact ⟨A, hA_sub_S, hA_ne, hA_ne_S, not_lt.mp hnot⟩
              have hsub_ins : hallNhbd rel T A ⊆ insert b0 (hallNhbd rel T' A) := by
                intro b hb
                simp only [hallNhbd, Finset.mem_filter, Finset.mem_insert] at hb ⊢
                by_cases hbb0 : b = b0
                · exact Or.inl hbb0
                · exact Or.inr ⟨Finset.mem_erase.mpr ⟨hbb0, hb.1⟩, hb.2⟩
              have hcard_ins :
                  (hallNhbd rel T A).card ≤ (hallNhbd rel T' A).card + 1 := by
                calc
                  (hallNhbd rel T A).card
                      ≤ (insert b0 (hallNhbd rel T' A)).card := Finset.card_le_card hsub_ins
                  _ ≤ (hallNhbd rel T' A).card + 1 := Finset.card_insert_le _ _
              omega
          obtain ⟨f', hf'_mem, hf'_inj⟩ := ih S'.card hS'_lt S' T' rfl hHall'
          let f : Fin C → Fin C := fun a => if a = a0 then b0 else f' a
          refine ⟨f, ?_, ?_⟩
          · intro a haS
            dsimp [f]
            by_cases ha : a = a0
            · subst ha
              simp only [↓reduceIte]
              exact ⟨hb0T, hr0⟩
            · simp only [ha, ↓reduceIte]
              rcases hf'_mem a (Finset.mem_erase.mpr ⟨ha, haS⟩) with ⟨hmem', hrel'⟩
              exact ⟨(Finset.mem_erase.mp hmem').2, hrel'⟩
          · intro x hxS y hyS hxy
            dsimp [f] at hxy
            by_cases hx : x = a0 <;> by_cases hy : y = a0
            · rw [hx, hy]
            · subst hx
              simp only [↓reduceIte, hy] at hxy
              have hyT' : f' y ∈ T' := (hf'_mem y (Finset.mem_erase.mpr ⟨hy, hyS⟩)).1
              exact False.elim ((Finset.mem_erase.mp hyT').1 hxy.symm)
            · subst hy
              simp only [hx, ↓reduceIte] at hxy
              have hxT' : f' x ∈ T' := (hf'_mem x (Finset.mem_erase.mpr ⟨hx, hxS⟩)).1
              exact False.elim ((Finset.mem_erase.mp hxT').1 hxy)
            · simp only [hx, hy, ↓reduceIte] at hxy
              exact hf'_inj (Finset.mem_erase.mpr ⟨hx, hxS⟩)
                (Finset.mem_erase.mpr ⟨hy, hyS⟩) hxy

/-- Every `C × C` (`1 ≤ C`) doubly-stochastic nonnegative rational matrix admits a permutation
`σ : Fin C → Fin C` whose entries `W i (σ i)` are all strictly positive. -/
theorem doubly_stochastic_has_positive_perm
    {C : ℕ} (hC : 1 ≤ C)
    (W : Fin C → Fin C → ℚ)
    (hW_nn : ∀ i j, 0 ≤ W i j)
    (hW_row : ∀ i, ∑ j : Fin C, W i j = 1)
    (hW_col : ∀ j, ∑ i : Fin C, W i j = 1) :
    ∃ σ : Fin C → Fin C,
      Function.Injective σ ∧ ∀ i : Fin C, 0 < W i (σ i) := by
  let rel : Fin C → Fin C → Prop := fun i j => 0 < W i j
  have hHall :
      ∀ A ⊆ (Finset.univ : Finset (Fin C)),
        A.card ≤ (hallNhbd rel Finset.univ A).card := by
    intro A _
    let N := hallNhbd rel Finset.univ A
    have hrow_N : ∀ i ∈ A, ∑ j ∈ N, W i j = 1 := by
      intro i hiA
      rw [← hW_row i]
      refine Finset.sum_subset (Finset.subset_univ N) (fun j _ hjNotN => ?_)
      have hnot_pos : ¬ (0 < W i j) := by
        intro hpos
        apply hjNotN
        change j ∈ Finset.univ.filter (fun b => ∃ a ∈ A, 0 < W a b)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨i, hiA, hpos⟩⟩
      linarith [hW_nn i j]
    have hle_q : (A.card : ℚ) ≤ (N.card : ℚ) := by
      calc
        (A.card : ℚ)
            = ∑ i ∈ A, (1 : ℚ) := by simp
        _ = ∑ i ∈ A, ∑ j ∈ N, W i j :=
            Finset.sum_congr rfl (fun i hi => (hrow_N i hi).symm)
        _ = ∑ j ∈ N, ∑ i ∈ A, W i j := Finset.sum_comm
        _ ≤ ∑ j ∈ N, ∑ i : Fin C, W i j := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            exact Finset.sum_le_univ_sum_of_nonneg (fun i => hW_nn i j)
        _ = ∑ _j ∈ N, (1 : ℚ) := Finset.sum_congr rfl (fun j _ => hW_col j)
        _ = (N.card : ℚ) := by simp
    exact Nat.cast_le.mp hle_q
  obtain ⟨σ, hσ_rel, hσ_injOn⟩ :=
    hall_marriage_fin hC rel C Finset.univ Finset.univ (by simp) hHall
  refine ⟨σ, ?_, ?_⟩
  · intro x y hxy
    exact hσ_injOn (Finset.mem_univ x) (Finset.mem_univ y) hxy
  · intro i
    exact (hσ_rel i (Finset.mem_univ i)).2

/-- Cardinality of the positive support `{(i, j) | 0 < W i j}` of a `C × C` matrix `W`. -/
private def posSupportCard {C : ℕ} (W : Fin C → Fin C → ℚ) : ℕ :=
  (Finset.univ.filter (fun p : Fin C × Fin C => 0 < W p.1 p.2)).card

/-- **Constructive Birkhoff–von Neumann Decomposition for Doubly-Stochastic `ℚ` Matrices**:
Every `C × C` (`1 ≤ C`) doubly-stochastic nonnegative rational matrix decomposes as a finite
convex combination of permutation matrices with strictly positive weights summing to `1`. -/
theorem birkhoff_von_neumann_doubly_stochastic
    {C : ℕ} (hC : 1 ≤ C) :
    ∀ (s : ℕ) (W : Fin C → Fin C → ℚ),
      posSupportCard W = s →
      (∀ i j, 0 ≤ W i j) →
      (∀ i, ∑ j : Fin C, W i j = 1) →
      (∀ j, ∑ i : Fin C, W i j = 1) →
      ∃ (K : ℕ) (w : Fin K → ℚ) (σ : Fin K → Fin C → Fin C),
        (∀ k, 0 < w k) ∧
        (∑ k : Fin K, w k = 1) ∧
        (∀ k, Function.Injective (σ k)) ∧
        (∀ i j, W i j = ∑ k : Fin K, if σ k i = j then w k else 0) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
      intro W hs hW_nn hW_row hW_col
      obtain ⟨σ0, hσ0_inj, hσ0_pos⟩ :=
        doubly_stochastic_has_positive_perm hC W hW_nn hW_row hW_col
      have hσ0_bij : Function.Bijective σ0 :=
        (Finite.injective_iff_bijective).mp hσ0_inj
      have huniv_ne : (Finset.univ : Finset (Fin C)).Nonempty :=
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      let a : ℚ := Finset.univ.inf' huniv_ne (fun i => W i (σ0 i))
      have ha_pos : 0 < a :=
        (Finset.lt_inf'_iff huniv_ne).mpr (fun i _ => hσ0_pos i)
      have ha_le : ∀ i : Fin C, a ≤ W i (σ0 i) :=
        fun i => Finset.inf'_le (fun i => W i (σ0 i)) (Finset.mem_univ i)
      obtain ⟨i0, _, hi0_eq⟩ :=
        Finset.exists_mem_eq_inf' huniv_ne (fun i => W i (σ0 i))
      have hi0_a : W i0 (σ0 i0) = a := hi0_eq.symm
      have ha_le_one : a ≤ 1 := by
        have h1 : W i0 (σ0 i0) ≤ ∑ j : Fin C, W i0 j :=
          Finset.single_le_sum (fun j _ => hW_nn i0 j) (Finset.mem_univ (σ0 i0))
        linarith [hi0_a, hW_row i0]
      by_cases ha1 : a = 1
      · refine ⟨1, fun _ => 1, fun _ => σ0, ?_, ?_, ?_, ?_⟩
        · intro _; exact zero_lt_one
        · simp
        · intro _; exact hσ0_inj
        · intro i j
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
          have hWi : W i (σ0 i) = 1 := by
            have hle1 : W i (σ0 i) ≤ 1 := by
              have h1 : W i (σ0 i) ≤ ∑ j' : Fin C, W i j' :=
                Finset.single_le_sum (fun j' _ => hW_nn i j') (Finset.mem_univ (σ0 i))
              linarith [hW_row i]
            have hge1 : 1 ≤ W i (σ0 i) := ha1 ▸ ha_le i
            linarith
          by_cases hij : σ0 i = j
          · subst hij
            simp [hWi]
          · simp only [hij, ↓reduceIte]
            have hrest : ∑ j' ∈ Finset.univ.erase (σ0 i), W i j' = 0 := by
              have hadd := Finset.add_sum_erase Finset.univ (fun j' => W i j') (Finset.mem_univ (σ0 i))
              linarith [hW_row i, hWi]
            exact (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => hW_nn i j')).mp hrest j
              (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
      · have ha_lt_one : a < 1 := lt_of_le_of_ne ha_le_one ha1
        have h1a_pos : 0 < 1 - a := sub_pos.mpr ha_lt_one
        have h1a_ne : 1 - a ≠ 0 := ne_of_gt h1a_pos
        let W' : Fin C → Fin C → ℚ := fun i j =>
          (W i j - if σ0 i = j then a else 0) / (1 - a)
        have hW'_nn : ∀ i j, 0 ≤ W' i j := by
          intro i j
          dsimp [W']
          apply div_nonneg _ (le_of_lt h1a_pos)
          split_ifs with hij
          · subst hij; exact sub_nonneg.mpr (ha_le i)
          · rw [sub_zero]; exact hW_nn i j
        have hW'_row : ∀ i, ∑ j : Fin C, W' i j = 1 := by
          intro i
          dsimp [W']
          simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, hW_row i]
          have hite : (∑ j : Fin C, if σ0 i = j then a else 0) = a := by simp
          rw [hite, mul_inv_cancel₀ h1a_ne]
        have hW'_col : ∀ j, ∑ i : Fin C, W' i j = 1 := by
          intro j
          dsimp [W']
          simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, hW_col j]
          obtain ⟨i_pre, hi_pre⟩ := hσ0_bij.2 j
          have hite : (∑ i : Fin C, if σ0 i = j then a else 0) = a := by
            rw [Finset.sum_eq_single i_pre]
            · simp [hi_pre]
            · intro i _ hine
              have hne : σ0 i ≠ j := fun hEq => hine (hσ0_inj (hEq.trans hi_pre.symm))
              simp [hne]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
          rw [hite, mul_inv_cancel₀ h1a_ne]
        have hsupp_lt : posSupportCard W' < s := by
          rw [← hs]
          unfold posSupportCard
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨(i0, σ0 i0), ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact hσ0_pos i0
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
              have hzero : W' i0 (σ0 i0) = 0 := by
                dsimp [W']
                rw [if_pos rfl, hi0_a, sub_self, zero_div]
              rw [hzero]
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            dsimp [W'] at hp
            have hnum_pos : 0 < W p.1 p.2 - (if σ0 p.1 = p.2 then a else 0) :=
              (div_pos_iff_of_pos_right h1a_pos).mp hp
            have hsub_nn : 0 ≤ (if σ0 p.1 = p.2 then a else 0) := by
              split_ifs <;> linarith
            linarith
        obtain ⟨K', w', σ', hw'_pos, hw'_sum, hσ'_inj, hW'_decomp⟩ :=
          ih (posSupportCard W') hsupp_lt W' rfl hW'_nn hW'_row hW'_col
        let w : Fin (K' + 1) → ℚ := Fin.cases a (fun k => (1 - a) * w' k)
        let σ : Fin (K' + 1) → Fin C → Fin C := Fin.cases σ0 σ'
        refine ⟨K' + 1, w, σ, ?_, ?_, ?_, ?_⟩
        · intro k
          refine Fin.cases ?_ ?_ k
          · exact ha_pos
          · intro k'; exact mul_pos h1a_pos (hw'_pos k')
        · rw [Fin.sum_univ_succ]
          have hw0 : w 0 = a := rfl
          have hws : ∀ k : Fin K', w k.succ = (1 - a) * w' k := fun _ => rfl
          simp only [hw0, hws, ← Finset.mul_sum, hw'_sum, mul_one]
          ring
        · intro k
          refine Fin.cases ?_ ?_ k
          · exact hσ0_inj
          · intro k'; exact hσ'_inj k'
        · intro i j
          rw [Fin.sum_univ_succ]
          have hhead : (if σ 0 i = j then w 0 else 0) = (if σ0 i = j then a else 0) := rfl
          have hstep :
              ∀ k : Fin K',
                (if σ k.succ i = j then w k.succ else 0) =
                  (if σ' k i = j then (1 - a) * w' k else 0) := fun _ => rfl
          rw [hhead]
          simp only [hstep]
          have htail :
              (∑ k : Fin K', if σ' k i = j then (1 - a) * w' k else 0) =
                (1 - a) * W' i j := by
            rw [hW'_decomp i j, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            split_ifs <;> ring
          rw [htail]
          dsimp [W']
          rw [mul_div_cancel₀ _ h1a_ne]
          ring

/-- **Birkhoff–von Neumann / Hall Convex Decomposition Theorem (`R ≤ C`, `W1722` §4 line 88)**:
Every nonnegative `R × C` rational matrix `M` (`R ≤ C`) with all row sums `= 1` and all column
sums `≤ 1` decomposes as a finite convex combination of injective row-to-column matchings
`σ_k : Fin R → Fin C` with positive weights `w_k > 0` summing to `1`. -/
theorem exists_injective_matching_convex_decomposition
    {R C : ℕ} (hRC : R ≤ C)
    (M : Fin R → Fin C → ℚ)
    (hM_nn : ∀ r c, 0 ≤ M r c)
    (hM_row : ∀ r, ∑ c : Fin C, M r c = 1)
    (hM_col : ∀ c, ∑ r : Fin R, M r c ≤ 1) :
    ∃ (K : ℕ) (w : Fin K → ℚ) (σ : Fin K → Fin R → Fin C),
      (∀ k, 0 < w k) ∧
      (∑ k : Fin K, w k = 1) ∧
      (∀ k, Function.Injective (σ k)) ∧
      (∀ r c, M r c = ∑ k : Fin K, if σ k r = c then w k else 0) := by
  by_cases hR0 : R = 0
  · subst hR0
    refine ⟨1, fun _ => 1, fun _ => Fin.elim0, ?_, ?_, ?_, ?_⟩
    · intro _; exact zero_lt_one
    · simp
    · intro _ r; exact Fin.elim0 r
    · intro r; exact Fin.elim0 r
  · have hC1 : 1 ≤ C := by omega
    obtain ⟨W, hW_nn, hW_row, hW_col, hW_ext⟩ :=
      exists_doubly_stochastic_extension hRC M hM_nn hM_row hM_col
    obtain ⟨K, w, σW, hw_pos, hw_sum, hσW_inj, hW_decomp⟩ :=
      birkhoff_von_neumann_doubly_stochastic hC1 (posSupportCard W) W rfl hW_nn hW_row hW_col
    refine ⟨K, w, fun k r => σW k (Fin.castLE hRC r), hw_pos, hw_sum, ?_, ?_⟩
    · intro k r1 r2 hEq
      exact Fin.castLE_injective hRC (hσW_inj k hEq)
    · intro r c
      rw [← hW_ext r c]
      exact hW_decomp (Fin.castLE hRC r) c

/-- Retained real nonmiddle targets (`u : Fin n`) assigned to failing middle `v : Fin m`
by an injective two-slot matching `σ : Fin (2 * m) → Fin (n + 4 * m)`. -/
def twoSlotRealTargets {m n : ℕ}
    (σ : Fin (2 * m) → Fin (n + 4 * m)) (v : Fin m) : Finset (Fin n) :=
  Finset.univ.filter (fun u : Fin n =>
    σ (slot0 v) = realCol u ∨ σ (slot1 v) = realCol u)

/-- **At Most Two Real Nonmiddle Targets per Failing Middle (`W1722` §1 line 24 & §4 line 87)**:
In any two-slot matching `σ`, each middle `v` retains at most `2` real nonmiddle targets. -/
theorem twoSlotRealTargets_card_le_two {m n : ℕ}
    (σ : Fin (2 * m) → Fin (n + 4 * m)) (v : Fin m) :
    (twoSlotRealTargets σ v).card ≤ 2 := by
  let S_cols : Finset (Fin (n + 4 * m)) := {σ (slot0 v), σ (slot1 v)}
  have hS_le : S_cols.card ≤ 2 := Finset.card_le_two
  have hinj : Function.Injective (realCol (m := m) (n := n)) := by
    intro u1 u2 hEq
    have hv : (realCol (m := m) u1).1 = (realCol (m := m) u2).1 := congrArg Fin.val hEq
    exact Fin.ext hv
  have himg_sub : (twoSlotRealTargets σ v).image (realCol (m := m)) ⊆ S_cols := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨u, hu, rfl⟩
    simp only [twoSlotRealTargets, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp only [S_cols, Finset.mem_insert, Finset.mem_singleton]
    rcases hu with h0 | h1
    · exact Or.inl h0.symm
    · exact Or.inr h1.symm
  calc
    (twoSlotRealTargets σ v).card
        = ((twoSlotRealTargets σ v).image (realCol (m := m))).card :=
          (Finset.card_image_of_injective _ hinj).symm
    _ ≤ S_cols.card := Finset.card_le_card himg_sub
    _ ≤ 2 := hS_le

/-- **Unique Source Middle per Nonmiddle Target (`W1722` §1 line 24 & §4 line 90)**:
In any injective two-slot matching `σ`, each real nonmiddle `u` is assigned to at most one
failing middle `v` (and slot 0 and slot 1 of `v` never collide on the same `u`). -/
theorem twoSlotRealTargets_unique_middle {m n : ℕ}
    {σ : Fin (2 * m) → Fin (n + 4 * m)} (hσ : Function.Injective σ)
    {v1 v2 : Fin m} {u : Fin n}
    (h1 : u ∈ twoSlotRealTargets σ v1)
    (h2 : u ∈ twoSlotRealTargets σ v2) :
    v1 = v2 := by
  simp only [twoSlotRealTargets, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  rcases h1 with h10 | h11 <;> rcases h2 with h20 | h21
  · have hEq := congrArg Fin.val (hσ (h10.trans h20.symm))
    dsimp [slot0] at hEq
    exact Fin.ext (by omega)
  · have hEq := congrArg Fin.val (hσ (h10.trans h21.symm))
    dsimp [slot0, slot1] at hEq
    omega
  · have hEq := congrArg Fin.val (hσ (h11.trans h20.symm))
    dsimp [slot0, slot1] at hEq
    omega
  · have hEq := congrArg Fin.val (hσ (h11.trans h21.symm))
    dsimp [slot1] at hEq
    exact Fin.ext (by omega)

/-- **Two-Slot Cell Convex Decomposition with Exact Real Nonmiddle Marginals (`W1722` §4 lines 87–89)**:
Any cell switch allocation `(alloc, dummy, d)` with `1 ≤ d_v ≤ 2`, `(∑_u alloc_{v,u}) + dummy_v = d_v`,
and `∑_v alloc_{v,u} ≤ 1` decomposes into a convex distribution `(w_k, σ_k)` of injective two-slot
matchings such that `∑_{k : u ∈ twoSlotRealTargets (σ_k) v} w_k = alloc_{v,u}` for every `(v, u)`. -/
theorem exists_two_slot_cell_decomposition
    {m n : ℕ} (d : Fin m → ℚ)
    (alloc : Fin m → Fin n → ℚ) (dummy : Fin m → ℚ)
    (hd1 : ∀ v, 1 ≤ d v) (hd2 : ∀ v, d v ≤ 2)
    (halloc : ∀ v u, 0 ≤ alloc v u) (hdummy : ∀ v, 0 ≤ dummy v)
    (hrow : ∀ v, (∑ u : Fin n, alloc v u) + dummy v = d v)
    (hcol : ∀ u : Fin n, ∑ v : Fin m, alloc v u ≤ 1) :
    ∃ (K : ℕ) (w : Fin K → ℚ) (σ : Fin K → Fin (2 * m) → Fin (n + 4 * m)),
      (∀ k, 0 < w k) ∧
      (∑ k : Fin K, w k = 1) ∧
      (∀ k, Function.Injective (σ k)) ∧
      (∀ v u,
        alloc v u =
          ∑ k : Fin K, if u ∈ twoSlotRealTargets (σ k) v then w k else 0) := by
  have hRC : 2 * m ≤ n + 4 * m := by omega
  let M := twoSlotMatrix m n d alloc dummy
  obtain ⟨K, w, σ, hw_pos, hw_sum, hσ_inj, hM_decomp⟩ :=
    exists_injective_matching_convex_decomposition hRC M
      (twoSlotMatrix_nonneg hd1 hd2 halloc hdummy)
      (twoSlotMatrix_row_sum_eq_one hd1 hrow)
      (twoSlotMatrix_col_sum_le_one hd1 hd2 halloc hrow hcol)
  refine ⟨K, w, σ, hw_pos, hw_sum, hσ_inj, ?_⟩
  intro v u
  rw [← twoSlotMatrix_real_marginal (alloc := alloc) (dummy := dummy) hd1 v u]
  dsimp [M] at hM_decomp
  rw [hM_decomp (slot0 v) (realCol u), hM_decomp (slot1 v) (realCol u), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hne : σ k (slot0 v) ≠ σ k (slot1 v) :=
    fun hEq => slot0_ne_slot1 v (hσ_inj k hEq)
  simp only [twoSlotRealTargets, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h0 : σ k (slot0 v) = realCol u
  · have h1 : σ k (slot1 v) ≠ realCol u := fun h => hne (h0.trans h.symm)
    simp [h0, h1]
  · by_cases h1 : σ k (slot1 v) = realCol u
    · simp [h0, h1]
    · simp [h0, h1]

/-- Realized switch weight `(g - 1) / (g * d_v)` satisfies `0 ≤ (g - 1) / (g * d_v) ≤ 1 / g`
whenever `g - 1 ≤ d_v` (`W1722` §4 line 88). -/
theorem realized_switch_weight_le_inv_g {dv : ℚ} (hd : g - 1 ≤ dv) :
    0 ≤ (g - 1) / (g * dv) ∧ (g - 1) / (g * dv) ≤ 1 / g := by
  have hg : 0 < g := g_pos
  have hg1 : 0 < g - 1 := g_sub_one_pos
  have hdv : 0 < dv := lt_of_lt_of_le hg1 hd
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (mul_pos hg hdv) hg]
  nlinarith

/-- Step action along a fixed switched-history prefix (`mark`, `stay` at failure, or `switch`
from failing middle `v` with demand `dv` and allocation `alloc_vu` to nonmiddle `u`). -/
inductive StepAction (m n : ℕ) where
  | mark : StepAction m n
  | stay : StepAction m n
  | switch (v : Fin m) (u : Fin n) (dv alloc_vu : ℚ) : StepAction m n

/-- Randomized step probability under the original `W1713` / `W1722` allocation:
`1` for a mark, `1 / g` for a stay at failure, and `((g - 1) / (g * d_v)) * alloc_{v,u}`
for switching from `v` to `u`. -/
def stepRandomizedProb {m n : ℕ} : StepAction m n → ℚ
  | .mark => 1
  | .stay => 1 / g
  | .switch _ _ dv alloc_vu => ((g - 1) / (g * dv)) * alloc_vu

/-- Realized step weight in a single two-slot matching `σ` (`W1722` §4 line 88):
`1` for a mark, `1 / g` for a stay at failure, and `(g - 1) / (g * d_v)` if `u` is one of `v`'s
retained real targets in `σ` (`0` otherwise). -/
def stepRealizedWeight {m n : ℕ}
    (σ : Fin (2 * m) → Fin (n + 4 * m)) : StepAction m n → ℚ
  | .mark => 1
  | .stay => 1 / g
  | .switch v u dv _ =>
      if u ∈ twoSlotRealTargets σ v then (g - 1) / (g * dv) else 0

/-- **Single-Cell Expected Step-Weight Identity (`W1722` §4 line 89)**:
Under any two-slot matching distribution `(w_k, σ_k)` satisfying `∑_k w_k = 1` and matching
marginal `alloc_{v,u}`, the expected realized step weight equals `stepRandomizedProb`. -/
theorem expected_step_weight_eq_randomized_prob
    {m n K : ℕ} (w : Fin K → ℚ)
    (σ : Fin K → Fin (2 * m) → Fin (n + 4 * m))
    (hw_sum : ∑ k : Fin K, w k = 1)
    (act : StepAction m n)
    (hmarg : ∀ v u dv alloc_vu, act = .switch v u dv alloc_vu →
      alloc_vu = ∑ k : Fin K, if u ∈ twoSlotRealTargets (σ k) v then w k else 0) :
    ∑ k : Fin K, w k * stepRealizedWeight (σ k) act = stepRandomizedProb act := by
  cases act with
  | mark =>
      simp [stepRealizedWeight, stepRandomizedProb, hw_sum]
  | stay =>
      simp [stepRealizedWeight, stepRandomizedProb, ← Finset.sum_mul, hw_sum]
  | switch v u dv alloc_vu =>
      simp only [stepRealizedWeight, stepRandomizedProb]
      rw [hmarg v u dv alloc_vu rfl, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      split_ifs <;> ring

/-- **Expected Prefix-Weight Identity Across Independent Cells (`W1722` §4 line 89)**:
For any prefix of length `L` visiting pairwise distinct cells `cellAt : Fin L → CellId`
(`Function.Injective cellAt`), if at each step `i : Fin L` the cell's distribution `w (cellAt i)`
has marginal expectation `∑_k w_{cellAt i, k} * stepWt i k = stepProb i`, then the expected
product of realized weights across all independent cell profiles `prof : (c : CellId) → Fin (K c)`
equals the exact randomized prefix probability `∏ i, stepProb i`. -/
theorem expected_prefix_weight_eq_randomized_prob
    {CellId : Type*} [Fintype CellId] [DecidableEq CellId]
    {K : CellId → ℕ}
    (w : ∀ c : CellId, Fin (K c) → ℚ)
    (hw_sum : ∀ c : CellId, ∑ k : Fin (K c), w c k = 1)
    {L : ℕ} (cellAt : Fin L → CellId) (hdistinct : Function.Injective cellAt)
    (stepWt : ∀ i : Fin L, Fin (K (cellAt i)) → ℚ)
    (stepProb : Fin L → ℚ)
    (hmarg : ∀ i : Fin L, ∑ k : Fin (K (cellAt i)), w (cellAt i) k * stepWt i k = stepProb i) :
    ∑ prof : (∀ c : CellId, Fin (K c)),
      (∏ c : CellId, w c (prof c)) * (∏ i : Fin L, stepWt i (prof (cellAt i))) =
    ∏ i : Fin L, stepProb i := by
  let fiber : CellId → Finset (Fin L) := fun c =>
    Finset.univ.filter (fun i : Fin L => cellAt i = c)
  let stepWtAt : Fin L → ∀ c : CellId, Fin (K c) → ℚ := fun i c k =>
    if h : cellAt i = c then stepWt i (h ▸ k) else 1
  let fac : ∀ c : CellId, Fin (K c) → ℚ := fun c k =>
    w c k * ∏ i ∈ fiber c, stepWtAt i c k
  have hprod_prof :
      ∀ prof : (∀ c : CellId, Fin (K c)),
        (∏ c : CellId, fac c (prof c)) =
          (∏ c : CellId, w c (prof c)) * (∏ i : Fin L, stepWt i (prof (cellAt i))) := by
    intro prof
    dsimp [fac]
    rw [Finset.prod_mul_distrib]
    congr 1
    have hfib :=
      Finset.prod_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Fin L)))
        (t := (Finset.univ : Finset CellId))
        (g := cellAt)
        (fun i _ => Finset.mem_univ (cellAt i))
        (fun i : Fin L => stepWt i (prof (cellAt i)))
    rw [← hfib]
    refine Finset.prod_congr rfl (fun c _ => ?_)
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have hic : cellAt i = c := (Finset.mem_filter.mp hi).2
    subst hic
    dsimp [stepWtAt]
    simp
  have hsum_cell :
      ∀ c : CellId,
        (∑ k : Fin (K c), fac c k) = ∏ i ∈ fiber c, stepProb i := by
    intro c
    by_cases hne : (fiber c).Nonempty
    · obtain ⟨i0, hi0⟩ := hne
      have hsing : fiber c = {i0} := by
        ext i
        simp only [Finset.mem_singleton]
        constructor
        · intro hi
          have hic : cellAt i = c := (Finset.mem_filter.mp hi).2
          have hi0c : cellAt i0 = c := (Finset.mem_filter.mp hi0).2
          exact hdistinct (hic.trans hi0c.symm)
        · rintro rfl; exact hi0
      have hi0c : cellAt i0 = c := (Finset.mem_filter.mp hi0).2
      subst hi0c
      have hfac_eq : ∀ k : Fin (K (cellAt i0)), fac (cellAt i0) k = w (cellAt i0) k * stepWt i0 k := by
        intro k
        dsimp [fac]
        rw [hsing, Finset.prod_singleton]
        dsimp [stepWtAt]
        simp
      simp only [hfac_eq, hsing, Finset.prod_singleton]
      exact hmarg i0
    · have hemp : fiber c = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      dsimp [fac]
      simp [hemp, hw_sum c]
  calc
    ∑ prof : (∀ c : CellId, Fin (K c)),
        (∏ c : CellId, w c (prof c)) * (∏ i : Fin L, stepWt i (prof (cellAt i)))
        = ∑ prof : (∀ c : CellId, Fin (K c)), ∏ c : CellId, fac c (prof c) := by
          refine Finset.sum_congr rfl (fun prof _ => (hprod_prof prof).symm)
    _ = ∏ c : CellId, ∑ k : Fin (K c), fac c k := (Fintype.prod_sum fac).symm
    _ = ∏ c : CellId, ∏ i ∈ fiber c, stepProb i :=
          Finset.prod_congr rfl (fun c _ => hsum_cell c)
    _ = ∏ i : Fin L, stepProb i := by
          exact Finset.prod_fiberwise_of_maps_to
            (fun i _ => Finset.mem_univ (cellAt i)) stepProb

/-- **Existence of a Deterministic Common Profile Exceeding Threshold `θ` (`W1722` §4 line 90)**:
If the expected total realized weight across independent cell realizations exceeds `θ`
(in particular `θ = 1 / 100` when total randomized probability of eligible prefixes is `> 0.01`),
then some single deterministic profile `prof₀` of two-slot cell tables achieves total realized
eligible weight `> θ`. -/
theorem exists_deterministic_profile_weight_gt
    {CellId : Type*} [Fintype CellId] [DecidableEq CellId]
    {K : CellId → ℕ}
    (w : ∀ c : CellId, Fin (K c) → ℚ)
    (hw_nn : ∀ c k, 0 ≤ w c k)
    (hw_sum : ∀ c : CellId, ∑ k : Fin (K c), w c k = 1)
    {Prefix : Type*} (Eligible : Finset Prefix)
    (realizedWeight : (∀ c : CellId, Fin (K c)) → Prefix → ℚ)
    (randProb : Prefix → ℚ)
    (hexp : ∀ π ∈ Eligible,
      ∑ prof : (∀ c : CellId, Fin (K c)),
        (∏ c : CellId, w c (prof c)) * realizedWeight prof π = randProb π)
    {θ : ℚ} (hgt : θ < ∑ π ∈ Eligible, randProb π) :
    ∃ prof₀ : (∀ c : CellId, Fin (K c)),
      θ < ∑ π ∈ Eligible, realizedWeight prof₀ π := by
  let P : (∀ c : CellId, Fin (K c)) → ℚ := fun prof => ∏ c : CellId, w c (prof c)
  have hP_nn : ∀ prof, 0 ≤ P prof :=
    fun prof => Finset.prod_nonneg (fun c _ => hw_nn c (prof c))
  have hP_sum : ∑ prof : (∀ c : CellId, Fin (K c)), P prof = 1 := by
    dsimp [P]
    rw [← Fintype.prod_sum w]
    simp [hw_sum]
  have htotal :
      ∑ prof : (∀ c : CellId, Fin (K c)),
        P prof * (∑ π ∈ Eligible, realizedWeight prof π) =
      ∑ π ∈ Eligible, randProb π := by
    calc
      ∑ prof : (∀ c : CellId, Fin (K c)),
          P prof * (∑ π ∈ Eligible, realizedWeight prof π)
          = ∑ prof : (∀ c : CellId, Fin (K c)),
              ∑ π ∈ Eligible, P prof * realizedWeight prof π := by
            refine Finset.sum_congr rfl (fun prof _ => Finset.mul_sum _ _ _)
      _ = ∑ π ∈ Eligible,
            ∑ prof : (∀ c : CellId, Fin (K c)), P prof * realizedWeight prof π :=
          Finset.sum_comm
      _ = ∑ π ∈ Eligible, randProb π :=
          Finset.sum_congr rfl (fun π hπ => hexp π hπ)
  by_contra hnone
  push Not at hnone
  have hle :
      ∑ prof : (∀ c : CellId, Fin (K c)),
        P prof * (∑ π ∈ Eligible, realizedWeight prof π) ≤ θ := by
    calc
      ∑ prof : (∀ c : CellId, Fin (K c)),
          P prof * (∑ π ∈ Eligible, realizedWeight prof π)
          ≤ ∑ prof : (∀ c : CellId, Fin (K c)), P prof * θ := by
            refine Finset.sum_le_sum (fun prof _ => ?_)
            exact mul_le_mul_of_nonneg_left (hnone prof) (hP_nn prof)
      _ = (∑ prof : (∀ c : CellId, Fin (K c)), P prof) * θ :=
          (Finset.sum_mul _ _ θ).symm
      _ = θ := by rw [hP_sum, one_mul]
  linarith [htotal, hgt, hle]

/-!
## Part 3: §4 Cross-Rank Reverse History Reconstruction and `> 2^(7.08 b)` Single-State Multiplicity
-/

/-- Realized two-slot cell table at a fixed `(date, rank)` cell (`W1722` §4 lines 87–93):
embeds the `m` failing middles and `n` real nonmiddles injectively and disjointly into `Endpoint`,
equipped with an injective two-slot matching `σ : Fin (2 * m) → Fin (n + 4 * m)`. -/
structure TwoSlotCellTable (Endpoint : Type*) where
  m : ℕ
  n : ℕ
  midOf : Fin m → Endpoint
  nonmidOf : Fin n → Endpoint
  midOf_inj : Function.Injective midOf
  nonmidOf_inj : Function.Injective nonmidOf
  disjoint_mid_nonmid : ∀ (v : Fin m) (u : Fin n), midOf v ≠ nonmidOf u
  σ : Fin (2 * m) → Fin (n + 4 * m)
  σ_inj : Function.Injective σ

/-- Set of retained real nonmiddle targets in `Endpoint` assigned to failing middle `v : Fin T.m`. -/
def TwoSlotCellTable.retainedTargets {Endpoint : Type*} [DecidableEq Endpoint]
    (T : TwoSlotCellTable Endpoint) (v : Fin T.m) : Finset Endpoint :=
  (twoSlotRealTargets T.σ v).image T.nonmidOf

/-- Each failing middle retains at most `2` real nonmiddle switch targets (`W1722` §4 line 87). -/
theorem TwoSlotCellTable.retainedTargets_card_le_two {Endpoint : Type*} [DecidableEq Endpoint]
    (T : TwoSlotCellTable Endpoint) (v : Fin T.m) :
    (T.retainedTargets v).card ≤ 2 := by
  dsimp [TwoSlotCellTable.retainedTargets]
  exact le_trans Finset.card_image_le (twoSlotRealTargets_card_le_two T.σ v)

/-- Valid deterministic two-slot transition `(v_mid ↦ u_chosen)` inside a cell table `T`
(`W1722` §4 lines 90–93):
`v_mid` is an incoming middle (never one of `T`'s nonmiddles), and either:
* `v_mid` is a passing middle (mark) with `u_chosen = v_mid`, or
* `v_mid = T.midOf v` is a failing middle that either stays (`u_chosen = v_mid`) or switches to
  one of `v`'s at most two retained real nonmiddle targets `u_chosen = T.nonmidOf u`. -/
def ValidTwoSlotChoice {Endpoint : Type*}
    (T : TwoSlotCellTable Endpoint) (v_mid u_chosen : Endpoint) : Prop :=
  (∀ u : Fin T.n, v_mid ≠ T.nonmidOf u) ∧
  (((¬ ∃ v : Fin T.m, T.midOf v = v_mid) ∧ u_chosen = v_mid) ∨
   (∃ v : Fin T.m, T.midOf v = v_mid ∧
     (u_chosen = v_mid ∨ ∃ u ∈ twoSlotRealTargets T.σ v, T.nonmidOf u = u_chosen)))

/-- **Single-Cell Reverse Uniqueness (`W1722` §4 lines 91–93)**:
Even though every failing middle has up to two switch targets plus stay, the chosen outgoing
endpoint `u_chosen` in a fixed realized cell table `T` uniquely determines the incoming middle `v_mid`. -/
theorem validTwoSlotChoice_unique_middle {Endpoint : Type*}
    {T : TwoSlotCellTable Endpoint} {v1 v2 u_chosen : Endpoint}
    (h1 : ValidTwoSlotChoice T v1 u_chosen)
    (h2 : ValidTwoSlotChoice T v2 u_chosen) :
    v1 = v2 := by
  rcases h1 with ⟨hv1_not_nm, h1_cases⟩
  rcases h2 with ⟨hv2_not_nm, h2_cases⟩
  by_cases hnm : ∃ u : Fin T.n, T.nonmidOf u = u_chosen
  · rcases hnm with ⟨u0, hu0⟩
    have hu_ne_v1 : u_chosen ≠ v1 := fun h => hv1_not_nm u0 (h.symm.trans hu0.symm)
    have hu_ne_v2 : u_chosen ≠ v2 := fun h => hv2_not_nm u0 (h.symm.trans hu0.symm)
    rcases h1_cases with ⟨_, hEq1⟩ | ⟨idx1, hmid1, hstay1 | ⟨u1, hu1_mem, hu1_eq⟩⟩
    · exact False.elim (hu_ne_v1 hEq1)
    · exact False.elim (hu_ne_v1 hstay1)
    · rcases h2_cases with ⟨_, hEq2⟩ | ⟨idx2, hmid2, hstay2 | ⟨u2, hu2_mem, hu2_eq⟩⟩
      · exact False.elim (hu_ne_v2 hEq2)
      · exact False.elim (hu_ne_v2 hstay2)
      · have hu12 : u1 = u2 := T.nonmidOf_inj (hu1_eq.trans hu2_eq.symm)
        subst hu12
        have hidx : idx1 = idx2 :=
          twoSlotRealTargets_unique_middle T.σ_inj hu1_mem hu2_mem
        rw [← hmid1, ← hmid2, hidx]
  · have h1_eq : u_chosen = v1 := by
      rcases h1_cases with ⟨_, hEq1⟩ | ⟨_, _, hstay1 | ⟨u1, _, hu1_eq⟩⟩
      · exact hEq1
      · exact hstay1
      · exact False.elim (hnm ⟨u1, hu1_eq⟩)
    have h2_eq : u_chosen = v2 := by
      rcases h2_cases with ⟨_, hEq2⟩ | ⟨_, _, hstay2 | ⟨u2, _, hu2_eq⟩⟩
      · exact hEq2
      · exact hstay2
      · exact False.elim (hnm ⟨u2, hu2_eq⟩)
    exact h1_eq.symm.trans h2_eq

/-- **Shortcut Jump Equation (`W1722` §4 lines 90–91)**:
For an odd input `t` (`t % 2 = 1`) with next middle `w = Collatz.T₁ t` and chosen source endpoint
`u = 2^j * t`, we have `3 * t + 1 = 2 * w`, `1 ≤ w`, and `2^j * (2 * w - 1) = 3 * u`. -/
theorem jump_step_identity {j t u w : ℕ}
    (ht_odd : t % 2 = 1) (hw : w = Collatz.T₁ t) (hu : u = 2 ^ j * t) :
    3 * t + 1 = 2 * w ∧ 1 ≤ w ∧ 2 ^ j * (2 * w - 1) = 3 * u := by
  have hT1 : Collatz.T₁ t = (3 * t + 1) / 2 := by
    unfold Collatz.T₁
    have hnot : ¬ (t % 2 = 0) := by omega
    rw [if_neg hnot]
  rw [hT1] at hw
  have h3t1 : 3 * t + 1 = 2 * w := by omega
  have hw1 : 1 ≤ w := by omega
  have hsub : 2 * w - 1 = 3 * t := by omega
  refine ⟨h3t1, hw1, ?_⟩
  rw [hsub, hu]
  ring

/-- **Reverse Jump Source Uniqueness (`W1722` §4 lines 90–91)**:
The halving length `j` and next middle `w` uniquely determine both the odd input `t` and the
previous chosen endpoint `u = 2^j * t`. -/
theorem jump_source_unique {j w t1 u1 t2 u2 : ℕ}
    (ht1 : t1 % 2 = 1) (hw1 : w = Collatz.T₁ t1) (hu1 : u1 = 2 ^ j * t1)
    (ht2 : t2 % 2 = 1) (hw2 : w = Collatz.T₁ t2) (hu2 : u2 = 2 ^ j * t2) :
    t1 = t2 ∧ u1 = u2 := by
  have h1 := (jump_step_identity ht1 hw1 hu1).1
  have h2 := (jump_step_identity ht2 hw2 hu2).1
  have ht : t1 = t2 := by omega
  subst ht
  exact ⟨rfl, hu1.trans hu2.symm⟩

/-- Multi-step switched history across ranks (`W1722` §4 lines 90–93):
`ValidTwoSlotHistory nextDate rankOf tableAt jumps trace term` records that the `k`-step halving
list `jumps = [j_1, ..., j_k]` produces step trace `trace = [(e_0, v_0, u_0), ..., (e_{k-1}, v_{k-1}, u_{k-1})]`
ending at terminal `(date, middle) = term`, where each choice `(v_prev ↦ u_prev)` is valid in
`tableAt e_prev (rankOf e_prev v_prev)` and preserves the allowed-group rank (`rankOf e_prev u_prev = rankOf e_prev v_prev`). -/
inductive ValidTwoSlotHistory {Date Rank : Type*}
    (nextDate : Date → ℕ → Date)
    (rankOf : Date → ℕ → Rank)
    (tableAt : Date → Rank → TwoSlotCellTable ℕ) :
    List ℕ → List (Date × ℕ × ℕ) → (Date × ℕ) → Prop
  | nil (term : Date × ℕ) :
      ValidTwoSlotHistory nextDate rankOf tableAt [] [] term
  | snoc {jumps : List ℕ} {trace : List (Date × ℕ × ℕ)}
      {e_prev e_next : Date} {v_prev u_prev t j v_next : ℕ}
      (hprev : ValidTwoSlotHistory nextDate rankOf tableAt jumps trace (e_prev, v_prev))
      (hchoice : ValidTwoSlotChoice (tableAt e_prev (rankOf e_prev v_prev)) v_prev u_prev)
      (hrank : rankOf e_prev u_prev = rankOf e_prev v_prev)
      (ht_odd : t % 2 = 1)
      (hu_eq : u_prev = 2 ^ j * t)
      (hv_next : v_next = Collatz.T₁ t)
      (he_next : e_next = nextDate e_prev j) :
      ValidTwoSlotHistory nextDate rankOf tableAt
        (jumps ++ [j]) (trace ++ [(e_prev, v_prev, u_prev)]) (e_next, v_next)

private theorem list_snoc_inj {α : Type*} {xs ys : List α} {x y : α}
    (h : xs ++ [x] = ys ++ [y]) : xs = ys ∧ x = y := by
  have hrev := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, List.cons.injEq] at hrev
  exact ⟨List.reverse_injective hrev.2, hrev.1⟩

/-- **Cross-Rank Reverse History Uniqueness Theorem (`W1722` §4 lines 90–93)**:
Given fixed realized two-slot cell tables `tableAt` across all dates and ranks and an injective
step-date clock `nextDate` (such as `e ↦ e + j + 1`), the halving-length list `jumps = [j_1, ..., j_k]`
and terminal `(e_last, v_last)` uniquely reconstruct the entire switched history `trace` in reverse. -/
theorem two_slot_history_unique_reverse {Date Rank : Type*}
    {nextDate : Date → ℕ → Date}
    (hdate_inj : ∀ (j : ℕ) (e1 e2 : Date), nextDate e1 j = nextDate e2 j → e1 = e2)
    {rankOf : Date → ℕ → Rank}
    {tableAt : Date → Rank → TwoSlotCellTable ℕ} :
    ∀ {jumps1 : List ℕ} {trace1 : List (Date × ℕ × ℕ)} {term1 : Date × ℕ},
      ValidTwoSlotHistory nextDate rankOf tableAt jumps1 trace1 term1 →
      ∀ {jumps2 : List ℕ} {trace2 : List (Date × ℕ × ℕ)} {term2 : Date × ℕ},
        ValidTwoSlotHistory nextDate rankOf tableAt jumps2 trace2 term2 →
        jumps1 = jumps2 →
        term1 = term2 →
        trace1 = trace2 := by
  intro jumps1 trace1 term1 h1
  induction h1 with
  | nil term1 =>
      intro jumps2 trace2 term2 h2 hj _
      cases h2 with
      | nil _ => rfl
      | snoc _ _ _ _ _ _ _ =>
          exfalso
          have hlen := congrArg List.length hj
          simp at hlen
  | @snoc j1 tr1 ep1 en1 vp1 up1 t1 ja vn1 hprev1 hch1 hrk1 hodd1 hu1 hvn1 hen1 ih =>
      intro jumps2 trace2 term2 h2 hj hterm
      cases h2 with
      | nil _ =>
          exfalso
          have hlen := congrArg List.length hj
          simp at hlen
      | @snoc j2 tr2 ep2 en2 vp2 up2 t2 jb vn2 hprev2 hch2 hrk2 hodd2 hu2 hvn2 hen2 =>
          rcases list_snoc_inj hj with ⟨hj_eq, hjab⟩
          subst hjab
          have hen_eq : en1 = en2 := congrArg Prod.fst hterm
          have hvn_eq : vn1 = vn2 := congrArg Prod.snd hterm
          have hep_eq : ep1 = ep2 := hdate_inj ja ep1 ep2 (hen1.symm.trans (hen_eq.trans hen2))
          subst hep_eq
          rcases jump_source_unique hodd1 hvn1 hu1 hodd2 (hvn_eq.trans hvn2) hu2 with ⟨_, hup_eq⟩
          subst hup_eq
          have hrk_eq : rankOf ep1 vp1 = rankOf ep1 up1 := hrk1.symm
          have hrk_eq2 : rankOf ep1 vp2 = rankOf ep1 up1 := hrk2.symm
          rw [hrk_eq] at hch1
          rw [hrk_eq2] at hch2
          have hvp_eq : vp1 = vp2 := validTwoSlotChoice_unique_middle hch1 hch2
          subst hvp_eq
          have htr_eq : tr1 = tr2 := ih hprev2 hj_eq rfl
          rw [htr_eq]

/-- Canonical shortcut date clock `nextShortcutDate e j = e + j + 1` (`j` even steps + `1` odd step)
is injective in `e` for every halving length `j`. -/
def nextShortcutDate (e j : ℕ) : ℕ := e + j + 1

theorem nextShortcutDate_injective (j e1 e2 : ℕ)
    (h : nextShortcutDate e1 j = nextShortcutDate e2 j) : e1 = e2 := by
  dsimp [nextShortcutDate] at h
  omega

/-- **Eligible `7b`-Prefix Failure Count Lower Bound (`W1722` §4 line 94)**:
Every `7b`-jump prefix with `r ≤ 1.10 b` marks has at least `⌈5.9 b⌉` failure steps. -/
theorem eligible_prefix_failures_ge_ceil_59b {b r : ℕ}
    (hr_le : r ≤ 7 * b) (hr_marks : (r : ℚ) ≤ (11 / 10 : ℚ) * (b : ℚ)) :
    Nat.ceil ((59 / 10 : ℚ) * (b : ℚ)) ≤ 7 * b - r := by
  refine Nat.ceil_le.mpr ?_
  rw [Nat.cast_sub hr_le, Nat.cast_mul, Nat.cast_ofNat]
  linarith

/-- Finite product bound: if all factors lie in `[0, 1]` and factors in `S_fail` are `≤ 1 / g`,
then the product is at most `(1 / g) ^ S_fail.card`. -/
theorem prod_le_inv_g_pow_card {L : ℕ} (wt : Fin L → ℚ) (S_fail : Finset (Fin L))
    (hnn : ∀ i, 0 ≤ wt i) (hle1 : ∀ i, wt i ≤ 1)
    (hfail : ∀ i ∈ S_fail, wt i ≤ 1 / g) :
    ∏ i : Fin L, wt i ≤ (1 / g) ^ S_fail.card := by
  let bound : Fin L → ℚ := fun i => if i ∈ S_fail then 1 / g else 1
  have hle_bound : ∀ i : Fin L, wt i ≤ bound i := by
    intro i
    dsimp [bound]
    split_ifs with hi
    · exact hfail i hi
    · exact hle1 i
  calc
    ∏ i : Fin L, wt i
        ≤ ∏ i : Fin L, bound i := Finset.prod_le_prod (fun i _ => hnn i) (fun i _ => hle_bound i)
    _ = (1 / g) ^ S_fail.card := by
        dsimp [bound]
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one,
          Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const]

/-- **Eligible `7b`-Prefix Realized Weight Bound (`W1722` §4 line 94)**:
Every eligible `7b`-jump prefix with `r := (Finset.univ \ S_fail).card ≤ 1.10 b` marks and
per-step realized weights in `[0, 1]` (`≤ 1 / g` on `S_fail`) has total realized weight at most
`(1 / g) ^ ⌈5.9 b⌉`. -/
theorem eligible_prefix_realized_weight_le {b : ℕ}
    (wt : Fin (7 * b) → ℚ) (S_fail : Finset (Fin (7 * b)))
    (hnn : ∀ i, 0 ≤ wt i) (hle1 : ∀ i, wt i ≤ 1)
    (hfail : ∀ i ∈ S_fail, wt i ≤ 1 / g)
    (hmarks : (((Finset.univ \ S_fail).card : ℕ) : ℚ) ≤ (11 / 10 : ℚ) * (b : ℚ)) :
    ∏ i : Fin (7 * b), wt i ≤ (1 / g) ^ (Nat.ceil ((59 / 10 : ℚ) * (b : ℚ))) := by
  let r : ℕ := (Finset.univ \ S_fail).card
  have hcard_add : S_fail.card + r = 7 * b := by
    dsimp [r]
    have hsub : S_fail ⊆ Finset.univ := Finset.subset_univ S_fail
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin]
    have hle : S_fail.card ≤ 7 * b := by
      have := Finset.card_le_univ S_fail
      rwa [Fintype.card_fin] at this
    omega
  have hr_le : r ≤ 7 * b := by omega
  have hfail_eq : S_fail.card = 7 * b - r := by omega
  have hceil_le : Nat.ceil ((59 / 10 : ℚ) * (b : ℚ)) ≤ S_fail.card := by
    rw [hfail_eq]
    exact eligible_prefix_failures_ge_ceil_59b hr_le hmarks
  have hinv_nn : (0 : ℚ) ≤ 1 / g := by unfold g; norm_num
  have hinv_le1 : (1 / g : ℚ) ≤ 1 := by unfold g; norm_num
  exact le_trans
    (prod_le_inv_g_pow_card wt S_fail hnn hle1 hfail)
    (pow_le_pow_of_le_one hinv_nn hinv_le1 hceil_le)

/-- Symbolic-exponent rational lower bound `(a / b) < (p / q)^n` from `ℕ` cross-multiplication. -/
theorem rat_lt_pow_of_nat {a b p q n : ℕ}
    (hb : 0 < b) (hq : 0 < q)
    (h : a * q ^ n < p ^ n * b) :
    (a : ℚ) / (b : ℚ) < ((p : ℚ) / (q : ℚ)) ^ n := by
  rw [div_pow, ← Nat.cast_pow, ← Nat.cast_pow]
  exact rat_div_lt_of_nat_mul_lt hb (Nat.pow_pos hq) h

private theorem multiplicity_nat_checks :
    (100 * 131 * 4096 * (11 * 4096 + 10) * 2 ^ 18) * 1000 ^ 4096 <
      1016 ^ 4096 * 10 ∧
    (2 ^ 454 * 1016 ^ 50) * (1000 ^ 295 * 1 ^ 1) <
      (2914 ^ 295 * 1 ^ 1) * (1 ^ 454 * 1000 ^ 50) := by
  decide +kernel

/-- Polynomial-vs-exponential dominance `100 * 131 * 2^18 * b * (1 + 1.1 b) < 1.016^b`
for all `b ≥ 4096` (`W1722` line 156). -/
theorem poly_lt_1016_pow_ge_4096 {b : ℕ} (hb : 4096 ≤ b) :
    100 * ((131 * b * 2 ^ 18 : ℕ) : ℚ) * (1 + (11 / 10 : ℚ) * (b : ℚ)) <
      (1016 / 1000 : ℚ) ^ b := by
  induction hb with
  | refl =>
      have hbase := multiplicity_nat_checks.1
      have hlhs :
          100 * ((131 * 4096 * 2 ^ 18 : ℕ) : ℚ) * (1 + (11 / 10 : ℚ) * ((4096 : ℕ) : ℚ)) =
          ((100 * 131 * 4096 * (11 * 4096 + 10) * 2 ^ 18 : ℕ) : ℚ) / ((10 : ℕ) : ℚ) := by
        norm_num
      have hrhs : (1016 / 1000 : ℚ) = ((1016 : ℕ) : ℚ) / ((1000 : ℕ) : ℚ) := by norm_num
      rw [hlhs, hrhs]
      exact rat_lt_pow_of_nat (by decide) (by decide) hbase
  | @step m hm ih =>
      have hm_q : (4096 : ℚ) ≤ (m : ℚ) := Nat.cast_le.mpr hm
      have hquad :
          ((m + 1 : ℕ) : ℚ) * (1 + (11 / 10 : ℚ) * ((m + 1 : ℕ) : ℚ)) ≤
            (1016 / 1000 : ℚ) * (m : ℚ) * (1 + (11 / 10 : ℚ) * (m : ℚ)) := by
        push_cast
        nlinarith [hm_q]
      have hC_pos : (0 : ℚ) < 100 * 131 * (2 : ℚ) ^ 18 := by norm_num
      have hstep_le :
          100 * ((131 * (m + 1) * 2 ^ 18 : ℕ) : ℚ) * (1 + (11 / 10 : ℚ) * ((m + 1 : ℕ) : ℚ)) ≤
            (1016 / 1000 : ℚ) *
              (100 * ((131 * m * 2 ^ 18 : ℕ) : ℚ) * (1 + (11 / 10 : ℚ) * (m : ℚ))) := by
        have h1 := mul_le_mul_of_nonneg_left hquad (le_of_lt hC_pos)
        have heqL :
            (100 * 131 * (2 : ℚ) ^ 18) *
              (((m + 1 : ℕ) : ℚ) * (1 + (11 / 10 : ℚ) * ((m + 1 : ℕ) : ℚ))) =
            100 * ((131 * (m + 1) * 2 ^ 18 : ℕ) : ℚ) *
              (1 + (11 / 10 : ℚ) * ((m + 1 : ℕ) : ℚ)) := by
          push_cast; ring
        have heqR :
            (100 * 131 * (2 : ℚ) ^ 18) *
              ((1016 / 1000 : ℚ) * (m : ℚ) * (1 + (11 / 10 : ℚ) * (m : ℚ))) =
            (1016 / 1000 : ℚ) *
              (100 * ((131 * m * 2 ^ 18 : ℕ) : ℚ) * (1 + (11 / 10 : ℚ) * (m : ℚ))) := by
          push_cast; ring
        linarith
      have hmul_lt :
          (1016 / 1000 : ℚ) *
            (100 * ((131 * m * 2 ^ 18 : ℕ) : ℚ) * (1 + (11 / 10 : ℚ) * (m : ℚ))) <
          (1016 / 1000 : ℚ) * (1016 / 1000 : ℚ) ^ m :=
        mul_lt_mul_of_pos_left ih (by norm_num)
      calc
        100 * ((131 * (m + 1) * 2 ^ 18 : ℕ) : ℚ) * (1 + (11 / 10 : ℚ) * ((m + 1 : ℕ) : ℚ))
            ≤ (1016 / 1000 : ℚ) *
                (100 * ((131 * m * 2 ^ 18 : ℕ) : ℚ) * (1 + (11 / 10 : ℚ) * (m : ℚ))) := hstep_le
        _ < (1016 / 1000 : ℚ) * (1016 / 1000 : ℚ) ^ m := hmul_lt
        _ = (1016 / 1000 : ℚ) ^ (m + 1) := by rw [pow_succ, mul_comm]

/-- Exact 50th-power base step `2^454 * 1.016^50 < g^295` (`9.08 + log_2(1.016) < 5.9 * log_2(g)`). -/
theorem two_454_mul_1016_50_lt_g_295 :
    (2 : ℚ) ^ 454 * (1016 / 1000 : ℚ) ^ 50 < g ^ 295 := by
  have h1 :=
    rat_two_pow_lt_two_pow_of_nat (by decide) (by decide) (by decide) (by decide)
      multiplicity_nat_checks.2
  have h2 : (((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = (2 : ℚ) := by norm_num
  have h1016 : (((1016 : ℕ) : ℚ) / ((1000 : ℕ) : ℚ)) = (1016 / 1000 : ℚ) := by norm_num
  have hg_eq : (((2914 : ℕ) : ℚ) / ((1000 : ℕ) : ℚ)) = g := by unfold g; norm_num
  have h11 : (((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = (1 : ℚ) := by norm_num
  rw [h2, h1016, hg_eq, h11, one_pow, mul_one] at h1
  exact h1

private theorem mul_454_split (b : ℕ) : 454 * b = (2 * b) * 50 + 354 * b := by
  omega

private theorem mul_295_le_50_ceil (b : ℕ) :
    295 * b ≤ 50 * Nat.ceil ((59 / 10 : ℚ) * (b : ℚ)) := by
  have hceil : (59 / 10 : ℚ) * (b : ℚ) ≤ (Nat.ceil ((59 / 10 : ℚ) * (b : ℚ)) : ℚ) :=
    Nat.le_ceil _
  have hq : ((295 * b : ℕ) : ℚ) ≤ ((50 * Nat.ceil ((59 / 10 : ℚ) * (b : ℚ)) : ℕ) : ℚ) := by
    push_cast
    linarith
  exact Nat.cast_le.mp hq

private theorem mul_50_floor_le_354 (b : ℕ) :
    50 * Nat.floor ((708 / 100 : ℚ) * (b : ℚ)) ≤ 354 * b := by
  have hnn : (0 : ℚ) ≤ (708 / 100 : ℚ) * (b : ℚ) :=
    mul_nonneg (by norm_num) (Nat.cast_nonneg b)
  have hfl : (Nat.floor ((708 / 100 : ℚ) * (b : ℚ)) : ℚ) ≤ (708 / 100 : ℚ) * (b : ℚ) :=
    Nat.floor_le hnn
  have hq : ((50 * Nat.floor ((708 / 100 : ℚ) * (b : ℚ)) : ℕ) : ℚ) ≤ ((354 * b : ℕ) : ℚ) := by
    push_cast
    linarith
  exact Nat.cast_le.mp hq

/-- **Exact 50th-Power Single-State Multiplicity Inequality for All `b ≥ 4096`
(`W1722` §4 lines 95–98 & replay lines 155–158)**:
Proves `(N_states_upper)^50 * 2^(354 * b) < (0.01 * g^⌈5.9 b⌉)^50` (note `354 / 50 = 7.08`). -/
theorem single_state_multiplicity_50th_pow_ge_4096 {b : ℕ} (hb : 4096 ≤ b) :
    (((131 * b * 2 ^ (18 + 2 * b) : ℕ) : ℚ) * (1 + (11 / 10 : ℚ) * (b : ℚ))) ^ 50 *
      (2 : ℚ) ^ (354 * b) <
    ((1 / 100 : ℚ) * g ^ (Nat.ceil ((59 / 10 : ℚ) * (b : ℚ)))) ^ 50 := by
  have hb_pos : 0 < b := lt_of_lt_of_le (by decide : 0 < 4096) hb
  have hpoly := poly_lt_1016_pow_ge_4096 hb
  have hpoly_nn :
      0 ≤ 100 * ((131 * b * 2 ^ 18 : ℕ) : ℚ) * (1 + (11 / 10 : ℚ) * (b : ℚ)) :=
    mul_nonneg
      (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (add_nonneg (by norm_num) (mul_nonneg (by norm_num) (Nat.cast_nonneg b)))
  have hpoly50 :
      (100 * ((131 * b * 2 ^ 18 : ℕ) : ℚ) * (1 + (11 / 10 : ℚ) * (b : ℚ))) ^ 50 <
        (((1016 / 1000 : ℚ) ^ b) ^ 50) :=
    pow_lt_pow_left₀ hpoly hpoly_nn (by decide)
  have hcomm1016 : (((1016 / 1000 : ℚ) ^ b) ^ 50) = (((1016 / 1000 : ℚ) ^ 50) ^ b) := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [hcomm1016] at hpoly50
  have hbase_nn : 0 ≤ (2 : ℚ) ^ 454 * (1016 / 1000 : ℚ) ^ 50 :=
    mul_nonneg
      (pow_nonneg (by norm_num) 454)
      (pow_nonneg (by norm_num) 50)
  have hbase_b :
      ((2 : ℚ) ^ 454 * (1016 / 1000 : ℚ) ^ 50) ^ b < (g ^ 295) ^ b :=
    pow_lt_pow_left₀ two_454_mul_1016_50_lt_g_295 hbase_nn (Nat.ne_of_gt hb_pos)
  have h2_454b_pos : 0 < (2 : ℚ) ^ (454 * b) := pow_pos (by norm_num) (454 * b)
  have hcomb :
      (100 * ((131 * b * 2 ^ 18 : ℕ) : ℚ) * (1 + (11 / 10 : ℚ) * (b : ℚ))) ^ 50 *
        (2 : ℚ) ^ (454 * b) <
      g ^ (295 * b) := by
    calc
      (100 * ((131 * b * 2 ^ 18 : ℕ) : ℚ) * (1 + (11 / 10 : ℚ) * (b : ℚ))) ^ 50 *
          (2 : ℚ) ^ (454 * b)
          < (((1016 / 1000 : ℚ) ^ 50) ^ b) * (2 : ℚ) ^ (454 * b) :=
            mul_lt_mul_of_pos_right hpoly50 h2_454b_pos
      _ = ((2 : ℚ) ^ 454 * (1016 / 1000 : ℚ) ^ 50) ^ b := by
            rw [mul_pow, ← pow_mul (2 : ℚ) 454 b, mul_comm]
      _ < (g ^ 295) ^ b := hbase_b
      _ = g ^ (295 * b) := (pow_mul g 295 b).symm
  let c : ℕ := Nat.ceil ((59 / 10 : ℚ) * (b : ℚ))
  have hg_pow_le : g ^ (295 * b) ≤ (g ^ c) ^ 50 := by
    have h1 : g ^ (295 * b) ≤ g ^ (50 * c) :=
      pow_le_pow_right₀ (le_of_lt g_gt_one) (mul_295_le_50_ceil b)
    rwa [Nat.mul_comm 50 c, pow_mul g c 50] at h1
  have hcomb' :
      (100 * ((131 * b * 2 ^ 18 : ℕ) : ℚ) * (1 + (11 / 10 : ℚ) * (b : ℚ))) ^ 50 *
        (2 : ℚ) ^ (454 * b) <
      (g ^ c) ^ 50 :=
    lt_of_lt_of_le hcomb hg_pow_le
  have hcast_18_2b :
      ((131 * b * 2 ^ (18 + 2 * b) : ℕ) : ℚ) =
        ((131 * b * 2 ^ 18 : ℕ) : ℚ) * (2 : ℚ) ^ (2 * b) := by
    rw [Nat.pow_add, ← Nat.mul_assoc, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hlhs_rewrite :
      (100 * ((131 * b * 2 ^ 18 : ℕ) : ℚ) * (1 + (11 / 10 : ℚ) * (b : ℚ))) ^ 50 *
        (2 : ℚ) ^ (454 * b) =
      (100 : ℚ) ^ 50 *
        ((((131 * b * 2 ^ (18 + 2 * b) : ℕ) : ℚ) * (1 + (11 / 10 : ℚ) * (b : ℚ))) ^ 50 *
          (2 : ℚ) ^ (354 * b)) := by
    rw [hcast_18_2b, mul_454_split b, pow_add, pow_mul]
    ring
  rw [hlhs_rewrite] at hcomb'
  have hinv100_pos : (0 : ℚ) < (1 / 100 : ℚ) ^ 50 := pow_pos (by norm_num) 50
  have hscaled := mul_lt_mul_of_pos_left hcomb' hinv100_pos
  have hcancel :
      (1 / 100 : ℚ) ^ 50 * ((100 : ℚ) ^ 50 *
        ((((131 * b * 2 ^ (18 + 2 * b) : ℕ) : ℚ) * (1 + (11 / 10 : ℚ) * (b : ℚ))) ^ 50 *
          (2 : ℚ) ^ (354 * b))) =
      (((131 * b * 2 ^ (18 + 2 * b) : ℕ) : ℚ) * (1 + (11 / 10 : ℚ) * (b : ℚ))) ^ 50 *
        (2 : ℚ) ^ (354 * b) := by
    rw [← mul_assoc, ← mul_pow]
    have h1 : (1 / 100 : ℚ) * 100 = 1 := by norm_num
    rw [h1, one_pow, one_mul]
  rw [hcancel, ← mul_pow] at hscaled
  exact hscaled

/-- **All-`b ≥ 4096` Floor Exponential Multiplicity Inequality (`W1722` §4 lines 95–98)**:
`((131 * b * 2^(18 + 2b)) * (1 + 1.10 b)) * 2^⌊7.08 b⌋ < 0.01 * g^⌈5.9 b⌉` for every `b ≥ 4096`. -/
theorem single_state_multiplicity_ineq_ge_4096 {b : ℕ} (hb : 4096 ≤ b) :
    ((131 * b * 2 ^ (18 + 2 * b) : ℕ) : ℚ) *
      (1 + (11 / 10 : ℚ) * (b : ℚ)) *
      (2 : ℚ) ^ (Nat.floor ((708 / 100 : ℚ) * (b : ℚ))) <
    (1 / 100 : ℚ) * g ^ (Nat.ceil ((59 / 10 : ℚ) * (b : ℚ))) := by
  let f : ℕ := Nat.floor ((708 / 100 : ℚ) * (b : ℚ))
  let U : ℚ := ((131 * b * 2 ^ (18 + 2 * b) : ℕ) : ℚ) * (1 + (11 / 10 : ℚ) * (b : ℚ))
  have hU50_nn : 0 ≤ U ^ 50 :=
    pow_nonneg
      (mul_nonneg (Nat.cast_nonneg _)
        (add_nonneg (by norm_num) (mul_nonneg (by norm_num) (Nat.cast_nonneg b))))
      50
  have hf_pow : ((2 : ℚ) ^ f) ^ 50 ≤ (2 : ℚ) ^ (354 * b) := by
    rw [← pow_mul, Nat.mul_comm f 50]
    exact pow_le_pow_right₀ (by norm_num) (mul_50_floor_le_354 b)
  have hpow50 :
      (U * (2 : ℚ) ^ f) ^ 50 <
        ((1 / 100 : ℚ) * g ^ (Nat.ceil ((59 / 10 : ℚ) * (b : ℚ)))) ^ 50 := by
    rw [mul_pow]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left hf_pow hU50_nn)
      (single_state_multiplicity_50th_pow_ge_4096 hb)
  have hrhs_nn : 0 ≤ (1 / 100 : ℚ) * g ^ (Nat.ceil ((59 / 10 : ℚ) * (b : ℚ))) :=
    mul_nonneg (by norm_num) (pow_nonneg (le_of_lt g_pos) _)
  exact lt_of_pow_lt_pow_left₀ 50 hrhs_nn hpow50

/-- **`> 2^(7.08 b)` Single-State Jump-List Multiplicity Theorem (`W1722` §1 line 23 & §4 lines 95–99)**:
For all `b ≥ 4096`, if a finite set `Eligible` of `7b`-prefixes has total realized weight `> 0.01`,
each prefix has realized weight `≤ (1 / g)^⌈5.9 b⌉`, the terminal states `(e, K_rem, u_mid, rank)`
number at most `131 * b * 2^(18 + 2b) * (⌊1.10 b⌋ + 1)`, and the halving-length list `jumpList` is
injective on every single terminal-state fiber (by `two_slot_history_unique_reverse`), then there
exists a single terminal state `s₀` reached by a set `J` of distinct halving-length lists satisfying:
1. `2 ^ ⌊7.08 * b⌋ < J.card`,
2. `2 ^ (354 * b) < J.card ^ 50` (exact `(2^(7.08 * b))^50 < J.card^50`),
3. `Real.exp (((708 / 100 : ℝ) * b) * Real.log 2) < (J.card : ℝ)` (continuous `2^(7.08 * b) < J.card`),
4. `((708 / 100 : ℝ) * b) * Real.log 2 < Real.log (J.card : ℝ)`. -/
theorem exists_single_state_gt_2_pow_708b
    {b : ℕ} (hb : 4096 ≤ b)
    {Hist State : Type*} [DecidableEq State] [DecidableEq (List ℕ)]
    (Eligible : Finset Hist)
    (termState : Hist → State)
    (jumpList : Hist → List ℕ)
    (wt : Hist → ℚ)
    (hwt_le : ∀ π ∈ Eligible, wt π ≤ (1 / g) ^ (Nat.ceil ((59 / 10 : ℚ) * (b : ℚ))))
    (htotal_gt : (1 / 100 : ℚ) < ∑ π ∈ Eligible, wt π)
    (hstates_le :
      (Eligible.image termState).card ≤
        131 * b * 2 ^ (18 + 2 * b) * (Nat.floor ((11 / 10 : ℚ) * (b : ℚ)) + 1))
    (hrev_inj :
      ∀ π1 ∈ Eligible, ∀ π2 ∈ Eligible,
        termState π1 = termState π2 → jumpList π1 = jumpList π2 → π1 = π2) :
    ∃ s₀ ∈ Eligible.image termState,
      let J := (Eligible.filter (fun π => termState π = s₀)).image jumpList
      2 ^ (Nat.floor ((708 / 100 : ℚ) * (b : ℚ))) < J.card ∧
      2 ^ (354 * b) < J.card ^ 50 ∧
      Real.exp (((708 / 100 : ℝ) * (b : ℝ)) * Real.log 2) < (J.card : ℝ) ∧
      ((708 / 100 : ℝ) * (b : ℝ)) * Real.log 2 < Real.log (J.card : ℝ) := by
  let States := Eligible.image termState
  let c : ℕ := Nat.ceil ((59 / 10 : ℚ) * (b : ℚ))
  let J_of : State → Finset (List ℕ) := fun s =>
    (Eligible.filter (fun π => termState π = s)).image jumpList
  have hElig_ne : Eligible.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    simp at htotal_gt
    norm_num at htotal_gt
  have hStates_ne : States.Nonempty := hElig_ne.image termState
  obtain ⟨s₀, hs₀_mem, hs₀_sup⟩ :=
    Finset.exists_mem_eq_sup' hStates_ne (fun s => (J_of s).card)
  let M : ℕ := (J_of s₀).card
  have hJ_le_M : ∀ s ∈ States, (J_of s).card ≤ M := by
    intro s hs
    dsimp [M]
    rw [← hs₀_sup]
    exact Finset.le_sup' (fun s => (J_of s).card) hs
  have hfiber_card :
      ∀ s : State, (Eligible.filter (fun π => termState π = s)).card = (J_of s).card := by
    intro s
    symm
    refine Finset.card_image_of_injOn ?_
    intro π1 h1 π2 h2 hEq
    have h1' := Finset.mem_filter.mp h1
    have h2' := Finset.mem_filter.mp h2
    exact hrev_inj π1 h1'.1 π2 h2'.1 (h1'.2.trans h2'.2.symm) hEq
  have hinv_nn : (0 : ℚ) ≤ (1 / g) ^ c := pow_nonneg (by unfold g; norm_num) c
  have hsum_le :
      ∑ π ∈ Eligible, wt π ≤ (States.card : ℚ) * (M : ℚ) * (1 / g) ^ c := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun π hπ => Finset.mem_image_of_mem termState hπ)]
    calc
      ∑ s ∈ States, ∑ π ∈ Eligible.filter (fun π => termState π = s), wt π
          ≤ ∑ s ∈ States,
              ∑ _π ∈ Eligible.filter (fun π => termState π = s), (1 / g) ^ c := by
            refine Finset.sum_le_sum (fun s _ => ?_)
            refine Finset.sum_le_sum (fun π hπ => hwt_le π (Finset.mem_filter.mp hπ).1)
      _ = ∑ s ∈ States, ((J_of s).card : ℚ) * (1 / g) ^ c := by
            refine Finset.sum_congr rfl (fun s _ => ?_)
            rw [Finset.sum_const, hfiber_card s, nsmul_eq_mul]
      _ ≤ ∑ _s ∈ States, (M : ℚ) * (1 / g) ^ c := by
            refine Finset.sum_le_sum (fun s hs => ?_)
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hJ_le_M s hs)) hinv_nn
      _ = (States.card : ℚ) * (M : ℚ) * (1 / g) ^ c := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hgc_pos : (0 : ℚ) < g ^ c := pow_pos g_pos c
  have hgc_lt : (1 / 100 : ℚ) * g ^ c < (States.card : ℚ) * (M : ℚ) := by
    have hmul := mul_lt_mul_of_pos_right (lt_of_lt_of_le htotal_gt hsum_le) hgc_pos
    have hcancel :
        (States.card : ℚ) * (M : ℚ) * (1 / g) ^ c * g ^ c =
          (States.card : ℚ) * (M : ℚ) := by
      rw [mul_assoc ((States.card : ℚ) * (M : ℚ)), ← mul_pow,
        one_div_mul_cancel (ne_of_gt g_pos), one_pow, mul_one]
    rwa [hcancel] at hmul
  let U : ℚ := ((131 * b * 2 ^ (18 + 2 * b) : ℕ) : ℚ) * (1 + (11 / 10 : ℚ) * (b : ℚ))
  have hb_pos : 0 < b := lt_of_lt_of_le (by decide : 0 < 4096) hb
  have hU_pos : 0 < U := by
    dsimp [U]
    have h1 : 0 < 131 * b * 2 ^ (18 + 2 * b) :=
      Nat.mul_pos (Nat.mul_pos (by decide) hb_pos) (Nat.two_pow_pos _)
    exact mul_pos (Nat.cast_pos.mpr h1)
      (add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg (by norm_num) (Nat.cast_nonneg b)))
  have hStates_le_U : (States.card : ℚ) ≤ U := by
    have h1 : (States.card : ℚ) ≤
        ((131 * b * 2 ^ (18 + 2 * b) * (Nat.floor ((11 / 10 : ℚ) * (b : ℚ)) + 1) : ℕ) : ℚ) :=
      Nat.cast_le.mpr hstates_le
    have hfl : (Nat.floor ((11 / 10 : ℚ) * (b : ℚ)) : ℚ) ≤ (11 / 10 : ℚ) * (b : ℚ) :=
      Nat.floor_le (mul_nonneg (by norm_num) (Nat.cast_nonneg b))
    have h2 :
        ((131 * b * 2 ^ (18 + 2 * b) * (Nat.floor ((11 / 10 : ℚ) * (b : ℚ)) + 1) : ℕ) : ℚ) ≤ U := by
      dsimp [U]
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      linarith
    exact le_trans h1 h2
  have hUM_gt : (1 / 100 : ℚ) * g ^ c < U * (M : ℚ) :=
    lt_of_lt_of_le hgc_lt (mul_le_mul_of_nonneg_right hStates_le_U (Nat.cast_nonneg M))
  -- (1) Floor inequality: 2 ^ ⌊7.08 b⌋ < M
  have hfloor_lt : 2 ^ (Nat.floor ((708 / 100 : ℚ) * (b : ℚ))) < M := by
    have hq_lt :
        U * (2 : ℚ) ^ (Nat.floor ((708 / 100 : ℚ) * (b : ℚ))) < U * (M : ℚ) := by
      have hineq := single_state_multiplicity_ineq_ge_4096 hb
      dsimp [U, c] at hUM_gt ⊢
      exact lt_trans hineq hUM_gt
    have hpow_q : (2 : ℚ) ^ (Nat.floor ((708 / 100 : ℚ) * (b : ℚ))) < (M : ℚ) :=
      lt_of_mul_lt_mul_left hq_lt (le_of_lt hU_pos)
    rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_pow] at hpow_q
    exact Nat.cast_lt.mp hpow_q
  -- (2) Exact 50th-power inequality: 2 ^ (354 * b) < M ^ 50
  have h50_lt : 2 ^ (354 * b) < M ^ 50 := by
    have hUM50 :
        ((1 / 100 : ℚ) * g ^ c) ^ 50 < (U * (M : ℚ)) ^ 50 :=
      pow_lt_pow_left₀ hUM_gt
        (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt g_pos) c))
        (by decide)
    have h50_ineq : U ^ 50 * (2 : ℚ) ^ (354 * b) < U ^ 50 * (M : ℚ) ^ 50 := by
      rw [mul_pow U (M : ℚ) 50] at hUM50
      exact lt_trans (single_state_multiplicity_50th_pow_ge_4096 hb) hUM50
    have hpow_q : (2 : ℚ) ^ (354 * b) < (M : ℚ) ^ 50 :=
      lt_of_mul_lt_mul_left h50_ineq (pow_nonneg (le_of_lt hU_pos) 50)
    rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_pow, ← Nat.cast_pow] at hpow_q
    exact Nat.cast_lt.mp hpow_q
  -- (3) & (4) Real exponential and logarithm bounds
  have hM_pos : 0 < M := lt_of_lt_of_le (Nat.two_pow_pos _) (le_of_lt hfloor_lt)
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hlog_lt : ((708 / 100 : ℝ) * (b : ℝ)) * Real.log 2 < Real.log (M : ℝ) := by
    have h50_real : ((2 : ℝ) ^ (354 * b)) < ((M : ℝ) ^ 50) := by
      have hcast : ((2 ^ (354 * b) : ℕ) : ℝ) < ((M ^ 50 : ℕ) : ℝ) := Nat.cast_lt.mpr h50_lt
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (354 * b) := pow_pos (by norm_num) (354 * b)
    have hlog50 := Real.log_lt_log h2_pos h50_real
    rw [Real.log_pow, Real.log_pow] at hlog50
    have h354 : ((354 * b : ℕ) : ℝ) = (50 : ℝ) * ((708 / 100 : ℝ) * (b : ℝ)) := by
      push_cast; ring
    have h50_cast : ((50 : ℕ) : ℝ) = (50 : ℝ) := by norm_num
    rw [h354, h50_cast] at hlog50
    linarith
  have hexp_lt : Real.exp (((708 / 100 : ℝ) * (b : ℝ)) * Real.log 2) < (M : ℝ) := by
    calc
      Real.exp (((708 / 100 : ℝ) * (b : ℝ)) * Real.log 2)
          < Real.exp (Real.log (M : ℝ)) := Real.exp_lt_exp.mpr hlog_lt
      _ = (M : ℝ) := Real.exp_log hM_real_pos
  exact ⟨s₀, hs₀_mem, hfloor_lt, h50_lt, hexp_lt, hlog_lt⟩

/-!
## Part 4: §5 In-Kernel Certificate (`decide +kernel`) and Exact Binary-Word Group Equivalence
-/

/-- Exact `2^n y = 3^h x₀ + z` affine step for `n` iterations of the shortcut Collatz map
`Collatz.T₁` (`W1722` §5 line 105 & line 230). -/
def orbitParityStep (d : ℕ) (x : ℕ) (hz : ℕ × ℕ) : ℕ × ℕ :=
  if x % 2 = 0 then hz else (hz.1 + 1, 3 * hz.2 + 2 ^ d)

/-- Exact `(h, z)` pair accumulated along `n` steps of `Collatz.T₁` starting at `x₀`. -/
def orbitHZ (x₀ : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | d + 1 => orbitParityStep d (Collatz.T₁^[d] x₀) (orbitHZ x₀ d)

/-- Multiset of all `2^n` `(h, z)` pairs across all binary parity words of age `n`, matching
`extend(0, 0, 0)` in `W1722` lines 233–240. -/
def wordHZ : ℕ → List (ℕ × ℕ)
  | 0 => [(0, 0)]
  | d + 1 =>
      wordHZ d ++ (wordHZ d).map (fun hz => (hz.1 + 1, 3 * hz.2 + 2 ^ d))

theorem wordHZ_length (n : ℕ) : (wordHZ n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ d ih =>
      simp only [wordHZ, List.length_append, List.length_map, ih, Nat.pow_succ]
      omega

/-- **Exact Shortcut Orbit Group Equation (`W1722` §5 line 105 & line 230)**:
For every starting integer `x₀` and age `n`, `(h, z) = orbitHZ x₀ n` belongs to `wordHZ n`,
satisfies `h ≤ n`, and obeys the exact affine law `2^n * T₁^[n](x₀) = 3^h * x₀ + z`. -/
theorem shortcut_orbit_affine_law (x₀ n : ℕ) :
    orbitHZ x₀ n ∈ wordHZ n ∧
    (orbitHZ x₀ n).1 ≤ n ∧
    2 ^ n * (Collatz.T₁^[n] x₀) =
      3 ^ (orbitHZ x₀ n).1 * x₀ + (orbitHZ x₀ n).2 := by
  induction n with
  | zero =>
      simp [orbitHZ, wordHZ]
  | succ d ih =>
      rcases ih with ⟨hmem, hh_le, hlaw⟩
      rw [Function.iterate_succ_apply']
      set xd := Collatz.T₁^[d] x₀
      dsimp [orbitHZ, orbitParityStep, wordHZ]
      by_cases hpar : xd % 2 = 0
      · rw [if_pos hpar]
        refine ⟨List.mem_append_left _ hmem, by omega, ?_⟩
        have hT1 : Collatz.T₁ xd = xd / 2 := by
          unfold Collatz.T₁; rw [if_pos hpar]
        have h2 : 2 * Collatz.T₁ xd = xd := by omega
        calc
          2 ^ (d + 1) * Collatz.T₁ xd
              = 2 ^ d * (2 * Collatz.T₁ xd) := by rw [Nat.pow_succ]; ring
          _ = 2 ^ d * xd := by rw [h2]
          _ = 3 ^ (orbitHZ x₀ d).1 * x₀ + (orbitHZ x₀ d).2 := hlaw
      · rw [if_neg hpar]
        refine ⟨List.mem_append_right _ (List.mem_map.mpr ⟨orbitHZ x₀ d, hmem, rfl⟩),
          by omega, ?_⟩
        have hT1 : Collatz.T₁ xd = (3 * xd + 1) / 2 := by
          unfold Collatz.T₁; rw [if_neg hpar]
        have h2 : 2 * Collatz.T₁ xd = 3 * xd + 1 := by omega
        calc
          2 ^ (d + 1) * Collatz.T₁ xd
              = 2 ^ d * (2 * Collatz.T₁ xd) := by rw [Nat.pow_succ]; ring
          _ = 3 * (2 ^ d * xd) + 2 ^ d := by rw [h2]; ring
          _ = 3 * (3 ^ (orbitHZ x₀ d).1 * x₀ + (orbitHZ x₀ d).2) + 2 ^ d := by rw [hlaw]
          _ = 3 ^ ((orbitHZ x₀ d).1 + 1) * x₀ + (3 * (orbitHZ x₀ d).2 + 2 ^ d) := by
                rw [Nat.pow_succ]; ring

/-- Exact count of elements in `xs : List (ℕ × ℕ)` matching `(h, r mod 3^(h + 1))`. -/
def listOffsetCount (xs : List (ℕ × ℕ)) (h r : ℕ) : ℕ :=
  (xs.filter (fun hz => (hz.1 == h) && (hz.2 % 3 ^ (h + 1) == r))).length

/-- Exact count of age-`n` parity words with `h` odd steps and `z mod 3^(h + 1) = r`. -/
def exactOffsetCount (n h r : ℕ) : ℕ :=
  listOffsetCount (wordHZ n) h r

/-- Exact middle count (`mid = 2`, i.e., `2 * 3^h + z ≡ u (mod 3^(h + 1))`) for class `(h, u)` at age `n`
(`W1722` lines 235–236). -/
def exactMiddleCount (n h u : ℕ) : ℕ :=
  exactOffsetCount n h ((u + 3 ^ h) % 3 ^ (h + 1))

/-- Exact nonmiddle count (`mid ∈ {0, 1}`, i.e., `z ≡ u` or `3^h + z ≡ u (mod 3^(h + 1))`)
for class `(h, u)` at age `n` (`W1722` lines 235–236 & line 241). -/
def exactNonmiddleCount (n h u : ℕ) : ℕ :=
  exactOffsetCount n h (u % 3 ^ (h + 1)) +
    exactOffsetCount n h ((u + 2 * 3 ^ h) % 3 ^ (h + 1))

/-- Least-significant-trit-first ternary residue trie of depth `≤ 16` for in-kernel DP (`W1722` §5). -/
inductive Trie3 where
  | empty : Trie3
  | leaf : ℕ → Trie3
  | node : Trie3 → Trie3 → Trie3 → Trie3

def natMax (a b : ℕ) : ℕ := if Nat.ble a b then b else a

theorem le_natMax_left (a b : ℕ) : a ≤ natMax a b := by
  unfold natMax
  by_cases h : Nat.ble a b = true
  · rw [if_pos h]; exact Nat.ble_eq.mp h
  · rw [if_neg h]

theorem le_natMax_right (a b : ℕ) : b ≤ natMax a b := by
  unfold natMax
  by_cases h : Nat.ble a b = true
  · rw [if_pos h]
  · rw [if_neg h]
    have hnot : ¬ (a ≤ b) := fun hab => h (Nat.ble_eq.mpr hab)
    omega

def mergeTrie : Trie3 → Trie3 → Trie3
  | .empty, t => t
  | t, .empty => t
  | .leaf a, .leaf b => .leaf (a + b)
  | .node a0 a1 a2, .node b0 b1 b2 =>
      .node (mergeTrie a0 b0) (mergeTrie a1 b1) (mergeTrie a2 b2)
  | t, _ => t

def addConstTrie : ℕ → Trie3 → Trie3
  | _, .empty => .empty
  | _, .leaf c => .leaf c
  | k, .node b0 b1 b2 =>
      if Nat.beq k 0 then .node b0 b1 b2
      else
        let q := k / 3
        let rem := k % 3
        if Nat.beq rem 0 then
          .node (addConstTrie q b0) (addConstTrie q b1) (addConstTrie q b2)
        else if Nat.beq rem 1 then
          .node (addConstTrie (q + 1) b2) (addConstTrie q b0) (addConstTrie q b1)
        else
          .node (addConstTrie (q + 1) b1) (addConstTrie (q + 1) b2) (addConstTrie q b0)

def stepOddTrie (twoPowD : ℕ) (t : Trie3) : Trie3 :=
  addConstTrie twoPowD (.node t .empty .empty)

def nextLayersGo : ℕ → List Trie3 → Trie3 → List Trie3
  | _, [], prevOdd => [prevOdd]
  | twoPowD, dist :: rest, prevOdd =>
      let cur := mergeTrie prevOdd dist
      let nxOdd := stepOddTrie twoPowD dist
      cur :: nextLayersGo twoPowD rest nxOdd

def nextLayers (twoPowD : ℕ) : List Trie3 → List Trie3
  | [] => []
  | dist0 :: rest =>
      dist0 :: nextLayersGo twoPowD rest (stepOddTrie twoPowD dist0)

def layersAt : ℕ → List Trie3
  | 0 => [.node (.leaf 1) .empty .empty]
  | d + 1 => nextLayers (2 ^ d) (layersAt d)

def leafVal : Trie3 → ℕ
  | .leaf c => c
  | _ => 0

def maxTrie : ℕ → Trie3 → ℕ
  | _, .empty => 0
  | 0, .node b0 b1 b2 =>
      let c0 := leafVal b0
      let c1 := leafVal b1
      let c2 := leafVal b2
      let tot := c0 + c1 + c2
      if Nat.blt 0 tot then tot else 0
  | rem + 1, .node b0 b1 b2 =>
      natMax (maxTrie rem b0) (natMax (maxTrie rem b1) (maxTrie rem b2))
  | _, _ => 0

def qualsTrie (h : ℕ) :
    ℕ → ℕ → ℕ → Trie3 → List (ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ)
  | _, _, _, .empty, acc => acc
  | 0, base, stride, .node b0 b1 b2, acc =>
      let c0 := leafVal b0
      let c1 := leafVal b1
      let c2 := leafVal b2
      let acc0 :=
        if Nat.ble 12 c1 && Nat.ble 23 (c0 + c2) then
          (c1, c0 + c2, h, base) :: acc
        else acc
      let acc1 :=
        if Nat.ble 12 c2 && Nat.ble 23 (c0 + c1) then
          (c2, c0 + c1, h, base + stride) :: acc0
        else acc0
      if Nat.ble 12 c0 && Nat.ble 23 (c1 + c2) then
        (c0, c1 + c2, h, base + 2 * stride) :: acc1
      else acc1
  | rem + 1, base, stride, .node b0 b1 b2, acc =>
      let s3 := 3 * stride
      let a0 := qualsTrie h rem base s3 b0 acc
      let a1 := qualsTrie h rem (base + stride) s3 b1 a0
      qualsTrie h rem (base + 2 * stride) s3 b2 a1
  | _, _, _, _, acc => acc

def maxLayersGo : ℕ → List Trie3 → ℕ
  | _, [] => 0
  | h, dist :: rest => natMax (maxTrie h dist) (maxLayersGo (h + 1) rest)

def qualsLayersGo : ℕ → List (ℕ × ℕ × ℕ × ℕ) → List Trie3 → List (ℕ × ℕ × ℕ × ℕ)
  | _, acc, [] => acc
  | h, acc, dist :: rest =>
      qualsLayersGo (h + 1) (qualsTrie h h 0 1 dist acc) rest

def maxAge (n : ℕ) : ℕ := maxLayersGo 0 (layersAt n)

def qualsAge (n : ℕ) : List (ℕ × ℕ × ℕ × ℕ) := qualsLayersGo 0 [] (layersAt n)

def insertNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if Nat.ble x y then x :: y :: ys else y :: insertNat x ys

def sortNats : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertNat x (sortNats xs)

theorem mem_insertNat_iff (x a : ℕ) (xs : List ℕ) :
    a ∈ insertNat x xs ↔ a = x ∨ a ∈ xs := by
  induction xs with
  | nil => simp [insertNat]
  | cons y ys ih =>
      dsimp [insertNat]
      by_cases h : Nat.ble x y = true
      · rw [if_pos h]; simp
      · rw [if_neg h]
        simp only [List.mem_cons, ih]
        tauto

theorem mem_sortNats_iff (a : ℕ) (xs : List ℕ) :
    a ∈ sortNats xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [sortNats]
  | cons x xs ih =>
      simp only [sortNats, mem_insertNat_iff, List.mem_cons, ih]

/-- Lookup at depth `d` and residue `x` in a ternary trie `Trie3`. -/
def trieLookup : ℕ → Trie3 → ℕ → ℕ
  | _, .empty, _ => 0
  | 0, .leaf c, _ => c
  | d + 1, .node b0 b1 b2, x =>
      if x % 3 = 0 then trieLookup d b0 (x / 3)
      else if x % 3 = 1 then trieLookup d b1 (x / 3)
      else trieLookup d b2 (x / 3)
  | _, _, _ => 0

theorem trieLookup_empty (d x : ℕ) : trieLookup d .empty x = 0 := by
  cases d <;> rfl

theorem maxTrie_empty (rem : ℕ) : maxTrie rem .empty = 0 := by
  cases rem <;> rfl

theorem qualsTrie_empty (h rem base stride : ℕ) (acc : List (ℕ × ℕ × ℕ × ℕ)) :
    qualsTrie h rem base stride .empty acc = acc := by
  cases rem <;> rfl

private theorem mod_mul_three_mod_three (A x : ℕ) :
    (x % (A * 3)) % 3 = x % 3 := by
  conv_rhs => rw [← Nat.div_add_mod x (A * 3)]
  have heq : (A * 3) * (x / (A * 3)) + x % (A * 3) = x % (A * 3) + 3 * (A * (x / (A * 3))) := by
    ring
  rw [heq, Nat.add_mul_mod_self_left]

private theorem mod_mul_three_div_three {A : ℕ} (hA : 0 < A) (x : ℕ) :
    (x % (A * 3)) / 3 = (x / 3) % A := by
  have hr_lt : x % (A * 3) < A * 3 := Nat.mod_lt x (Nat.mul_pos hA (by decide))
  have hdiv_lt : (x % (A * 3)) / 3 < A := by omega
  conv_rhs => rw [← Nat.div_add_mod x (A * 3)]
  have heq : (A * 3) * (x / (A * 3)) + x % (A * 3) = x % (A * 3) + 3 * (A * (x / (A * 3))) := by
    ring
  rw [heq, Nat.add_mul_div_left _ _ (by decide : 0 < 3), Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hdiv_lt]

/-- Depth-`d` structural well-formedness of a ternary trie. -/
inductive TrieWF : ℕ → Trie3 → Prop
  | empty (d : ℕ) : TrieWF d .empty
  | leaf (c : ℕ) : TrieWF 0 (.leaf c)
  | node {d : ℕ} {b0 b1 b2 : Trie3} :
      TrieWF d b0 → TrieWF d b1 → TrieWF d b2 → TrieWF (d + 1) (.node b0 b1 b2)

theorem leafVal_eq_trieLookup {t : Trie3} (hwf : TrieWF 0 t) (x : ℕ) :
    leafVal t = trieLookup 0 t x := by
  cases hwf <;> rfl

theorem trieLookup_mod {d : ℕ} {t : Trie3} (hwf : TrieWF d t) :
    ∀ x : ℕ, trieLookup d t (x % 3 ^ d) = trieLookup d t x := by
  induction hwf with
  | empty d =>
      intro x; simp [trieLookup_empty]
  | leaf _ =>
      intro _; rfl
  | @node d b0 b1 b2 _ _ _ ih0 ih1 ih2 =>
      intro x
      have hpow : 3 ^ (d + 1) = 3 ^ d * 3 := Nat.pow_succ 3 d
      have hrem_eq : (x % 3 ^ (d + 1)) % 3 = x % 3 := by
        rw [hpow]; exact mod_mul_three_mod_three (3 ^ d) x
      have hquo_eq : (x % 3 ^ (d + 1)) / 3 = (x / 3) % 3 ^ d := by
        rw [hpow]; exact mod_mul_three_div_three (Nat.pow_pos (by decide)) x
      dsimp [trieLookup]
      rw [hrem_eq, hquo_eq]
      split_ifs
      · exact ih0 (x / 3)
      · exact ih1 (x / 3)
      · exact ih2 (x / 3)

theorem mergeTrie_wf_and_lookup {d : ℕ} {t1 : Trie3} (hw1 : TrieWF d t1) :
    ∀ {t2 : Trie3}, TrieWF d t2 →
      TrieWF d (mergeTrie t1 t2) ∧
      ∀ x : ℕ, trieLookup d (mergeTrie t1 t2) x = trieLookup d t1 x + trieLookup d t2 x := by
  induction hw1 with
  | empty d =>
      intro t2 hw2
      cases hw2 <;> refine ⟨by constructor <;> assumption, fun _ => by simp [mergeTrie, trieLookup, trieLookup_empty]⟩
  | leaf a =>
      intro t2 hw2
      cases hw2 with
      | empty _ => refine ⟨TrieWF.leaf a, fun _ => by simp [mergeTrie, trieLookup]⟩
      | leaf b => refine ⟨TrieWF.leaf (a + b), fun _ => rfl⟩
  | @node d a0 a1 a2 ha0 ha1 ha2 ih0 ih1 ih2 =>
      intro t2 hw2
      cases hw2 with
      | empty _ =>
          refine ⟨TrieWF.node ha0 ha1 ha2, fun _ => by simp [mergeTrie, trieLookup]⟩
      | node hb0 hb1 hb2 =>
          rcases ih0 hb0 with ⟨hm0, hl0⟩
          rcases ih1 hb1 with ⟨hm1, hl1⟩
          rcases ih2 hb2 with ⟨hm2, hl2⟩
          refine ⟨TrieWF.node hm0 hm1 hm2, fun x => ?_⟩
          dsimp [mergeTrie, trieLookup]
          split_ifs
          · exact hl0 (x / 3)
          · exact hl1 (x / 3)
          · exact hl2 (x / 3)

theorem addConstTrie_wf {d : ℕ} {t : Trie3} (hw : TrieWF d t) :
    ∀ k : ℕ, TrieWF d (addConstTrie k t) := by
  induction hw with
  | empty d => intro _; exact TrieWF.empty d
  | leaf c => intro _; exact TrieWF.leaf c
  | node h0 h1 h2 ih0 ih1 ih2 =>
      intro k
      dsimp [addConstTrie]
      split_ifs
      · exact TrieWF.node h0 h1 h2
      · exact TrieWF.node (ih0 _) (ih1 _) (ih2 _)
      · exact TrieWF.node (ih2 _) (ih0 _) (ih1 _)
      · exact TrieWF.node (ih1 _) (ih2 _) (ih0 _)

theorem trieLookup_addConstTrie {d : ℕ} {t : Trie3} (hw : TrieWF d t) :
    ∀ k x : ℕ, trieLookup d (addConstTrie k t) (x + k) = trieLookup d t x := by
  induction hw with
  | empty d =>
      intro k x; simp [addConstTrie, trieLookup_empty]
  | leaf _ =>
      intro _ _; rfl
  | @node d b0 b1 b2 _ _ _ ih0 ih1 ih2 =>
      intro k x
      dsimp [addConstTrie]
      by_cases hk0 : Nat.beq k 0 = true
      · rw [if_pos hk0]
        have hk : k = 0 := Nat.beq_eq.mp hk0
        subst hk
        simp
      · rw [if_neg hk0]
        by_cases hr0 : Nat.beq (k % 3) 0 = true
        · rw [if_pos hr0]
          have hk_mod : k % 3 = 0 := Nat.beq_eq.mp hr0
          dsimp [trieLookup]
          have hrem : (x + k) % 3 = x % 3 := by omega
          have hquo : (x + k) / 3 = x / 3 + k / 3 := by omega
          rw [hrem, hquo]
          split_ifs
          · exact ih0 (k / 3) (x / 3)
          · exact ih1 (k / 3) (x / 3)
          · exact ih2 (k / 3) (x / 3)
        · rw [if_neg hr0]
          have hk_not0 : k % 3 ≠ 0 := fun h => hr0 (Nat.beq_eq.mpr h)
          by_cases hr1 : Nat.beq (k % 3) 1 = true
          · rw [if_pos hr1]
            have hk_mod : k % 3 = 1 := Nat.beq_eq.mp hr1
            dsimp [trieLookup]
            by_cases hx0 : x % 3 = 0
            · have h1 : (x + k) % 3 = 1 := by omega
              have hq : (x + k) / 3 = x / 3 + k / 3 := by omega
              simp only [hx0, h1, hq, ↓reduceIte, Nat.one_ne_zero]
              exact ih0 (k / 3) (x / 3)
            · by_cases hx1 : x % 3 = 1
              · have h2 : (x + k) % 3 = 2 := by omega
                have hq : (x + k) / 3 = x / 3 + k / 3 := by omega
                have h20 : (2 : ℕ) ≠ 0 := by decide
                have h21 : (2 : ℕ) ≠ 1 := by decide
                simp only [hx1, h2, hq, h20, h21, ↓reduceIte]
                exact ih1 (k / 3) (x / 3)
              · have h0' : (x + k) % 3 = 0 := by omega
                have hq : (x + k) / 3 = x / 3 + (k / 3 + 1) := by omega
                simp only [hx0, hx1, h0', hq, ↓reduceIte]
                exact ih2 (k / 3 + 1) (x / 3)
          · rw [if_neg hr1]
            have hk_not1 : k % 3 ≠ 1 := fun h => hr1 (Nat.beq_eq.mpr h)
            have hk_mod : k % 3 = 2 := by omega
            dsimp [trieLookup]
            by_cases hx0 : x % 3 = 0
            · have h2 : (x + k) % 3 = 2 := by omega
              have hq : (x + k) / 3 = x / 3 + k / 3 := by omega
              have h20 : (2 : ℕ) ≠ 0 := by decide
              have h21 : (2 : ℕ) ≠ 1 := by decide
              simp only [hx0, h2, hq, h20, h21, ↓reduceIte]
              exact ih0 (k / 3) (x / 3)
            · by_cases hx1 : x % 3 = 1
              · have h0' : (x + k) % 3 = 0 := by omega
                have hq : (x + k) / 3 = x / 3 + (k / 3 + 1) := by omega
                simp only [hx1, h0', hq, ↓reduceIte]
                exact ih1 (k / 3 + 1) (x / 3)
              · have h1' : (x + k) % 3 = 1 := by omega
                have hq : (x + k) / 3 = x / 3 + (k / 3 + 1) := by omega
                simp only [hx0, hx1, h1', hq, Nat.one_ne_zero, ↓reduceIte]
                exact ih2 (k / 3 + 1) (x / 3)

theorem stepOddTrie_wf {d : ℕ} {t : Trie3} (hw : TrieWF d t) (twoPowD : ℕ) :
    TrieWF (d + 1) (stepOddTrie twoPowD t) :=
  addConstTrie_wf (TrieWF.node hw (TrieWF.empty d) (TrieWF.empty d)) twoPowD

private theorem listOffsetCount_append (xs ys : List (ℕ × ℕ)) (h r : ℕ) :
    listOffsetCount (xs ++ ys) h r = listOffsetCount xs h r + listOffsetCount ys h r := by
  simp [listOffsetCount, List.filter_append]

private theorem listOffsetCount_map_odd_zero (xs : List (ℕ × ℕ)) (twoPowD r : ℕ) :
    listOffsetCount (xs.map (fun hz => (hz.1 + 1, 3 * hz.2 + twoPowD))) 0 r = 0 := by
  unfold listOffsetCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro p hp
  rcases List.mem_map.mp hp with ⟨hz, _, rfl⟩
  simp

private theorem mul_three_add_mod_eq (A z t : ℕ) :
    (3 * z + t) % (A * 3) = (3 * (z % A) + t) % (A * 3) := by
  conv_lhs => rw [← Nat.div_add_mod z A]
  have heq :
      3 * (A * (z / A) + z % A) + t =
        (3 * (z % A) + t) + (A * 3) * (z / A) := by
    ring
  rw [heq, Nat.add_mul_mod_self_left]

private theorem mul_three_add_mod_inj {A r1 r2 t : ℕ}
    (hr1 : r1 < A) (hr2 : r2 < A)
    (h : (3 * r1 + t) % (A * 3) = (3 * r2 + t) % (A * 3)) :
    r1 = r2 := by
  have hA_pos : 0 < A := lt_of_le_of_lt (Nat.zero_le r1) hr1
  have hM_pos : 0 < A * 3 := Nat.mul_pos hA_pos (by decide)
  let s : ℕ := t % (A * 3)
  have hs_le : s ≤ A * 3 := le_of_lt (Nat.mod_lt t hM_pos)
  let c : ℕ := A * 3 - s
  have hshift : ∀ r < A, ((3 * r + t) % (A * 3) + c) % (A * 3) = 3 * r := by
    intro r hr
    rw [Nat.mod_add_mod]
    have hdiv := Nat.div_add_mod t (A * 3)
    have hsum :
        3 * r + t + c = 3 * r + (A * 3) * (t / (A * 3) + 1) := by
      have hsc : s + c = A * 3 := Nat.add_sub_of_le hs_le
      calc
        3 * r + t + c
            = 3 * r + ((A * 3) * (t / (A * 3)) + s) + c := by rw [hdiv]
        _ = 3 * r + (A * 3) * (t / (A * 3)) + (s + c) := by ring
        _ = 3 * r + (A * 3) * (t / (A * 3) + 1) := by rw [hsc]; ring
    rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have h3 : 3 * r1 = 3 * r2 := by
    have h1 := hshift r1 hr1
    have h2 := hshift r2 hr2
    rw [h] at h1
    exact h1.symm.trans h2
  omega

private theorem stepOddTrie_lookup_eq_map {h : ℕ} {t : Trie3}
    (hw : TrieWF (h + 1) t) (xs : List (ℕ × ℕ)) (twoPowD : ℕ)
    (hspec : ∀ r < 3 ^ (h + 1), trieLookup (h + 1) t r = listOffsetCount xs h r) :
    ∀ y < 3 ^ (h + 2),
      trieLookup (h + 2) (stepOddTrie twoPowD t) y =
        listOffsetCount (xs.map (fun hz => (hz.1 + 1, 3 * hz.2 + twoPowD))) (h + 1) y := by
  intro y hy
  have hw_odd : TrieWF (h + 2) (stepOddTrie twoPowD t) := stepOddTrie_wf hw twoPowD
  let A : ℕ := 3 ^ (h + 1)
  have hA_pos : 0 < A := Nat.pow_pos (by decide)
  have hpow : 3 ^ (h + 2) = A * 3 := Nat.pow_succ 3 (h + 1)
  have hM_pos : 0 < 3 ^ (h + 2) := Nat.pow_pos (by decide)
  let s : ℕ := twoPowD % 3 ^ (h + 2)
  have hs_le : s ≤ 3 ^ (h + 2) := le_of_lt (Nat.mod_lt _ hM_pos)
  let x : ℕ := y + (3 ^ (h + 2) - s)
  have hxk_mod : (x + twoPowD) % 3 ^ (h + 2) = y := by
    have hdiv := Nat.div_add_mod twoPowD (3 ^ (h + 2))
    have hcs : (3 ^ (h + 2) - s) + s = 3 ^ (h + 2) := Nat.sub_add_cancel hs_le
    have h1 : x + twoPowD = y + 3 ^ (h + 2) * (twoPowD / 3 ^ (h + 2) + 1) := by
      dsimp [x]
      calc
        y + (3 ^ (h + 2) - s) + twoPowD
            = y + (3 ^ (h + 2) - s) + (3 ^ (h + 2) * (twoPowD / 3 ^ (h + 2)) + s) := by
              rw [hdiv]
        _ = y + ((3 ^ (h + 2) - s) + s) + 3 ^ (h + 2) * (twoPowD / 3 ^ (h + 2)) := by ring
        _ = y + 3 ^ (h + 2) * (twoPowD / 3 ^ (h + 2) + 1) := by rw [hcs]; ring
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
  have hlookup :
      trieLookup (h + 2) (stepOddTrie twoPowD t) y =
        trieLookup (h + 2) (.node t .empty .empty) x := by
    rw [← hxk_mod, trieLookup_mod hw_odd]
    exact trieLookup_addConstTrie (TrieWF.node hw (TrieWF.empty _) (TrieWF.empty _)) twoPowD x
  rw [hlookup]
  dsimp [trieLookup]
  by_cases hx3 : x % 3 = 0
  · rw [if_pos hx3]
    rw [← trieLookup_mod hw (x / 3)]
    have hq_lt : (x / 3) % A < A := Nat.mod_lt _ hA_pos
    rw [hspec ((x / 3) % A) hq_lt]
    unfold listOffsetCount
    rw [List.filter_map, List.length_map]
    congr 1
    refine List.filter_congr (fun hz _ => ?_)
    dsimp [Function.comp]
    by_cases hh : hz.1 = h
    · have hb1 : (hz.1 + 1 == h + 1) = true := beq_iff_eq.mpr (by omega)
      have hb2 : (hz.1 == h) = true := beq_iff_eq.mpr hh
      rw [hb1, hb2, Bool.true_and, Bool.true_and]
      have hx_eq : 3 * (x / 3) = x := by omega
      have hy_eq : y = (3 * ((x / 3) % A) + twoPowD) % (A * 3) := by
        calc
          y = (x + twoPowD) % (A * 3) := by rw [← hpow, hxk_mod]
          _ = (3 * (x / 3) + twoPowD) % (A * 3) := by rw [hx_eq]
          _ = (3 * ((x / 3) % A) + twoPowD) % (A * 3) := mul_three_add_mod_eq A (x / 3) twoPowD
      have hiff :
          hz.2 % A = (x / 3) % A ↔ (3 * hz.2 + twoPowD) % 3 ^ (h + 2) = y := by
        rw [hpow, hy_eq, mul_three_add_mod_eq A hz.2 twoPowD]
        constructor
        · intro heq; rw [heq]
        · intro heq
          exact mul_three_add_mod_inj (Nat.mod_lt _ hA_pos) hq_lt heq
      by_cases hL : hz.2 % A = (x / 3) % A
      · have hR : (3 * hz.2 + twoPowD) % 3 ^ (h + 2) = y := hiff.mp hL
        rw [beq_iff_eq.mpr hL, beq_iff_eq.mpr hR]
      · have hR : (3 * hz.2 + twoPowD) % 3 ^ (h + 2) ≠ y := fun hr => hL (hiff.mpr hr)
        rw [beq_eq_false_iff_ne.mpr hL, beq_eq_false_iff_ne.mpr hR]
    · have hb1 : (hz.1 + 1 == h + 1) = false := beq_eq_false_iff_ne.mpr (by omega)
      have hb2 : (hz.1 == h) = false := beq_eq_false_iff_ne.mpr hh
      rw [hb1, hb2, Bool.false_and, Bool.false_and]
  · rw [if_neg hx3]
    simp only [ite_self]
    symm
    unfold listOffsetCount
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro p hp
    rcases List.mem_map.mp hp with ⟨hz, _, rfl⟩
    rw [Bool.not_eq_true]
    by_cases hh : hz.1 + 1 = h + 1
    · apply Bool.and_eq_false_iff.mpr
      right
      apply beq_eq_false_iff_ne.mpr
      intro hmod
      apply hx3
      have hy_mod3 : y % 3 = (x + twoPowD) % 3 := by
        rw [← hxk_mod, hpow]
        exact mod_mul_three_mod_three A (x + twoPowD)
      have hsum_mod3 : ((3 * hz.2 + twoPowD) % 3 ^ (h + 2)) % 3 = (3 * hz.2 + twoPowD) % 3 := by
        rw [hpow]
        exact mod_mul_three_mod_three A (3 * hz.2 + twoPowD)
      rw [hmod] at hsum_mod3
      omega
    · apply Bool.and_eq_false_iff.mpr
      left
      exact beq_eq_false_iff_ne.mpr hh

private theorem nextLayersGo_spec :
    ∀ (rest : List Trie3) (h0 : ℕ) (prevOdd : Trie3) (twoPowD : ℕ) (xs : List (ℕ × ℕ)),
      TrieWF (h0 + 1) prevOdd →
      (∀ (i : ℕ), i < rest.length → TrieWF (h0 + 1 + i) (rest.getD i .empty)) →
      (∀ r < 3 ^ (h0 + 1),
        trieLookup (h0 + 1) prevOdd r =
          listOffsetCount (xs.map (fun hz => (hz.1 + 1, 3 * hz.2 + twoPowD))) h0 r) →
      (∀ (i : ℕ), i < rest.length →
        ∀ r < 3 ^ (h0 + 1 + i),
          trieLookup (h0 + 1 + i) (rest.getD i .empty) r = listOffsetCount xs (h0 + i) r) →
      (∀ i, i > rest.length → ∀ r, listOffsetCount xs (h0 + i - 1) r = 0) →
      (nextLayersGo twoPowD rest prevOdd).length = rest.length + 1 ∧
      (∀ (j : ℕ), j < rest.length + 1 →
        TrieWF (h0 + 1 + j) ((nextLayersGo twoPowD rest prevOdd).getD j .empty)) ∧
      (∀ (j : ℕ), j < rest.length + 1 →
        ∀ r < 3 ^ (h0 + 1 + j),
          trieLookup (h0 + 1 + j) ((nextLayersGo twoPowD rest prevOdd).getD j .empty) r =
            listOffsetCount
              (xs ++ xs.map (fun hz => (hz.1 + 1, 3 * hz.2 + twoPowD))) (h0 + j) r)
  | [], h0, prevOdd, twoPowD, xs, hwf_prev, _, hprev_spec, _, hout_zero => by
      refine ⟨rfl, ?_, ?_⟩
      · intro j hj
        simp at hj
        subst hj
        simpa [nextLayersGo] using hwf_prev
      · intro j hj r hr
        simp at hj
        subst hj
        simp only [nextLayersGo, List.getD_cons_zero, Nat.add_zero] at hr ⊢
        rw [listOffsetCount_append, hprev_spec r hr]
        have hz0 : listOffsetCount xs h0 r = 0 := by
          simpa using hout_zero 1 (by simp) r
        omega
  | dist :: rest, h0, prevOdd, twoPowD, xs, hwf_prev, hwf_rest, hprev_spec, hrest_spec, hout_zero => by
      have hwf_dist : TrieWF (h0 + 1) dist := by
        simpa using hwf_rest 0 (by simp)
      rcases mergeTrie_wf_and_lookup hwf_prev hwf_dist with ⟨hwf_cur, hcur_lookup⟩
      have hwf_nx : TrieWF ((h0 + 1) + 1) (stepOddTrie twoPowD dist) :=
        stepOddTrie_wf hwf_dist twoPowD
      have hdist_spec : ∀ r < 3 ^ (h0 + 1), trieLookup (h0 + 1) dist r = listOffsetCount xs h0 r := by
        intro r hr
        simpa using hrest_spec 0 (by simp) r hr
      have hnx_spec := stepOddTrie_lookup_eq_map hwf_dist xs twoPowD hdist_spec
      have hwf_rest' : ∀ i < rest.length, TrieWF ((h0 + 1) + 1 + i) (rest.getD i .empty) := by
        intro i hi
        have h1 := hwf_rest (i + 1) (by simp; omega)
        have heq : h0 + 1 + (i + 1) = (h0 + 1) + 1 + i := by omega
        rw [← heq]
        simpa using h1
      have hrest_spec' :
          ∀ i < rest.length, ∀ r < 3 ^ ((h0 + 1) + 1 + i),
            trieLookup ((h0 + 1) + 1 + i) (rest.getD i .empty) r =
              listOffsetCount xs ((h0 + 1) + i) r := by
        intro i hi r hr
        have heq1 : (h0 + 1) + 1 + i = h0 + 1 + (i + 1) := by omega
        have heq2 : (h0 + 1) + i = h0 + (i + 1) := by omega
        rw [heq1] at hr ⊢
        rw [heq2]
        simpa using hrest_spec (i + 1) (by simp; omega) r hr
      have hout_zero' : ∀ i > rest.length, ∀ r, listOffsetCount xs ((h0 + 1) + i - 1) r = 0 := by
        intro i hi r
        have heq : (h0 + 1) + i - 1 = h0 + (i + 1) - 1 := by omega
        rw [heq]
        exact hout_zero (i + 1) (by simp; omega) r
      rcases nextLayersGo_spec rest (h0 + 1) (stepOddTrie twoPowD dist) twoPowD xs
          hwf_nx hwf_rest' hnx_spec hrest_spec' hout_zero' with ⟨hlen_ih, hwf_ih, hspec_ih⟩
      refine ⟨by simp [nextLayersGo, hlen_ih], ?_, ?_⟩
      · intro j hj
        cases j with
        | zero =>
            simpa [nextLayersGo] using hwf_cur
        | succ j' =>
            have hj' : j' < rest.length + 1 := by simp at hj; omega
            have h1 := hwf_ih j' hj'
            have heq : (h0 + 1) + 1 + j' = h0 + 1 + (j' + 1) := by omega
            rw [heq] at h1
            simpa [nextLayersGo] using h1
      · intro j hj r hr
        cases j with
        | zero =>
            simp only [nextLayersGo, List.getD_cons_zero, Nat.add_zero] at hr ⊢
            rw [hcur_lookup r, hprev_spec r hr, hdist_spec r hr, listOffsetCount_append]
            omega
        | succ j' =>
            have hj' : j' < rest.length + 1 := by simp at hj; omega
            have heq1 : h0 + 1 + (j' + 1) = (h0 + 1) + 1 + j' := by omega
            have heq2 : h0 + (j' + 1) = (h0 + 1) + j' := by omega
            rw [heq1] at hr
            have h1 := hspec_ih j' hj' r hr
            rw [← heq1, ← heq2] at h1
            simpa [nextLayersGo] using h1

private theorem wordHZ_out_of_range :
    ∀ (n h : ℕ), n < h → ∀ r, listOffsetCount (wordHZ n) h r = 0 := by
  intro n
  induction n with
  | zero =>
      intro h hh r
      unfold listOffsetCount wordHZ
      have hne : (0 == h) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp [hne]
  | succ d ih =>
      intro h hh r
      dsimp [wordHZ]
      rw [listOffsetCount_append, ih h (by omega) r, zero_add]
      cases h with
      | zero => omega
      | succ h' =>
          unfold listOffsetCount
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro p hp
          rcases List.mem_map.mp hp with ⟨hz, hmem, rfl⟩
          have hle : hz.1 ≤ d := by
            by_contra hgt
            have hcnt := ih hz.1 (by omega) (hz.2 % 3 ^ (hz.1 + 1))
            unfold listOffsetCount at hcnt
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at hcnt
            have := hcnt hz hmem
            simp at this
          have hne : (hz.1 + 1 == h' + 1) = false := beq_eq_false_iff_ne.mpr (by omega)
          simp [hne]

/-- **Master `Trie3` Layer Equivalence Theorem (`W1722` §5 lines 231–240)**:
For every age `n`, `layersAt n` has length `n + 1`, every layer `h ≤ n` is a well-formed trie
of depth `h + 1`, and `trieLookup (h + 1) ((layersAt n).getD h .empty) r = exactOffsetCount n h r`
for every `r < 3^(h + 1)`. -/
theorem layersAt_spec (n : ℕ) :
    (layersAt n).length = n + 1 ∧
    (∀ h ≤ n, TrieWF (h + 1) ((layersAt n).getD h .empty)) ∧
    (∀ h ≤ n, ∀ r < 3 ^ (h + 1),
      trieLookup (h + 1) ((layersAt n).getD h .empty) r = exactOffsetCount n h r) := by
  induction n with
  | zero =>
      refine ⟨rfl, ?_, ?_⟩
      · intro h hh
        have hh0 : h = 0 := by omega
        subst hh0
        exact TrieWF.node (TrieWF.leaf 1) (TrieWF.empty 0) (TrieWF.empty 0)
      · intro h hh r hr
        have hh0 : h = 0 := by omega
        subst hh0
        have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
        rcases hr3 with rfl | rfl | rfl <;> rfl
  | succ d ih =>
      rcases ih with ⟨hlen, hwf, hspec⟩
      cases hlayers : layersAt d with
      | nil =>
          rw [hlayers] at hlen; simp at hlen
      | cons dist0 rest =>
          rw [hlayers] at hlen hwf hspec
          have hrest_len : rest.length = d := by simp at hlen; omega
          have hwf0 : TrieWF 1 dist0 := by simpa using hwf 0 (by omega)
          have hspec0 : ∀ r < 3 ^ 1, trieLookup 1 dist0 r = listOffsetCount (wordHZ d) 0 r := by
            intro r hr
            simpa [exactOffsetCount] using hspec 0 (by omega) r hr
          have hwf_nx0 : TrieWF 2 (stepOddTrie (2 ^ d) dist0) := stepOddTrie_wf hwf0 (2 ^ d)
          have hnx0_spec := stepOddTrie_lookup_eq_map hwf0 (wordHZ d) (2 ^ d) hspec0
          have hwf_rest : ∀ i < rest.length, TrieWF (1 + 1 + i) (rest.getD i .empty) := by
            intro i hi
            have h1 := hwf (i + 1) (by omega)
            have heq : i + 1 + 1 = 1 + 1 + i := by omega
            rw [← heq]
            simpa using h1
          have hrest_spec :
              ∀ i < rest.length, ∀ r < 3 ^ (1 + 1 + i),
                trieLookup (1 + 1 + i) (rest.getD i .empty) r =
                  listOffsetCount (wordHZ d) (1 + i) r := by
            intro i hi r hr
            have heq1 : 1 + 1 + i = i + 1 + 1 := by omega
            have heq2 : 1 + i = i + 1 := by omega
            rw [heq1] at hr ⊢
            rw [heq2]
            simpa [exactOffsetCount] using hspec (i + 1) (by omega) r hr
          have hout_zero : ∀ i > rest.length, ∀ r, listOffsetCount (wordHZ d) (1 + i - 1) r = 0 := by
            intro i hi r
            exact wordHZ_out_of_range d (1 + i - 1) (by omega) r
          rcases nextLayersGo_spec rest 1 (stepOddTrie (2 ^ d) dist0) (2 ^ d) (wordHZ d)
              hwf_nx0 hwf_rest hnx0_spec hrest_spec hout_zero with ⟨hlen_go, hwf_go, hspec_go⟩
          simp only [layersAt, hlayers, nextLayers]
          refine ⟨by simp [hlen_go, hrest_len], ?_, ?_⟩
          · intro h hh
            cases h with
            | zero => simpa using hwf0
            | succ j =>
                have hj : j < rest.length + 1 := by omega
                have h1 := hwf_go j hj
                have heq : 1 + 1 + j = j + 1 + 1 := by omega
                rw [heq] at h1
                simpa using h1
          · intro h hh r hr
            cases h with
            | zero =>
                unfold exactOffsetCount
                dsimp [wordHZ]
                rw [List.getD_cons_zero, listOffsetCount_append, listOffsetCount_map_odd_zero,
                  Nat.add_zero]
                exact hspec0 r hr
            | succ j =>
                unfold exactOffsetCount
                have hj : j < rest.length + 1 := by omega
                have heq1 : j + 1 + 1 = 1 + 1 + j := by omega
                have heq2 : j + 1 = 1 + j := by omega
                rw [heq1] at hr
                have h1 := hspec_go j hj r hr
                rw [← heq1, ← heq2] at h1
                simpa [wordHZ] using h1

theorem maxTrie_ge_sum_three {rem : ℕ} {t : Trie3} (hw : TrieWF (rem + 1) t) :
    ∀ r < 3 ^ rem,
      trieLookup (rem + 1) t r +
        trieLookup (rem + 1) t (r + 3 ^ rem) +
        trieLookup (rem + 1) t (r + 2 * 3 ^ rem) ≤
      maxTrie rem t := by
  induction rem generalizing t with
  | zero =>
      intro r hr
      have hr0 : r = 0 := by omega
      subst hr0
      cases hw with
      | empty _ => simp [trieLookup_empty, maxTrie_empty]
      | node h0 h1 h2 =>
          dsimp [trieLookup, maxTrie]
          rw [← leafVal_eq_trieLookup h0 0, ← leafVal_eq_trieLookup h1 0,
            ← leafVal_eq_trieLookup h2 0]
          set tot := leafVal _ + leafVal _ + leafVal _
          by_cases hpos : Nat.blt 0 tot = true
          · rw [if_pos hpos]
          · rw [if_neg hpos]
            have hnot : ¬ (0 < tot) := fun h => hpos (Nat.blt_eq.mpr h)
            omega
  | succ rem' ih =>
      intro r hr
      cases hw with
      | empty _ => simp [trieLookup_empty, maxTrie_empty]
      | node h0 h1 h2 =>
          have hpow : 3 ^ (rem' + 1) = 3 ^ rem' * 3 := Nat.pow_succ 3 rem'
          have hqr : r / 3 < 3 ^ rem' := by rw [hpow] at hr; omega
          have hrem1 : (r + 3 ^ (rem' + 1)) % 3 = r % 3 := by rw [hpow]; omega
          have hrem2 : (r + 2 * 3 ^ (rem' + 1)) % 3 = r % 3 := by rw [hpow]; omega
          have hquo1 : (r + 3 ^ (rem' + 1)) / 3 = r / 3 + 3 ^ rem' := by rw [hpow]; omega
          have hquo2 : (r + 2 * 3 ^ (rem' + 1)) / 3 = r / 3 + 2 * 3 ^ rem' := by rw [hpow]; omega
          dsimp [trieLookup, maxTrie]
          rw [hrem1, hrem2, hquo1, hquo2]
          by_cases hr0 : r % 3 = 0
          · simp only [hr0, ↓reduceIte]
            exact le_trans (ih h0 (r / 3) hqr) (le_natMax_left _ _)
          · by_cases hr1 : r % 3 = 1
            · simp only [hr1, ↓reduceIte]
              exact le_trans (ih h1 (r / 3) hqr)
                (le_trans (le_natMax_left _ _) (le_natMax_right _ _))
            · simp only [hr0, hr1, ↓reduceIte]
              exact le_trans (ih h2 (r / 3) hqr)
                (le_trans (le_natMax_right _ _) (le_natMax_right _ _))

private theorem maxLayersGo_ge_getD :
    ∀ (layers : List Trie3) (h0 i : ℕ),
      i < layers.length →
      maxTrie (h0 + i) (layers.getD i .empty) ≤ maxLayersGo h0 layers
  | [], _, _, hi => by simp at hi
  | dist :: rest, h0, 0, _ => by
      simpa [maxLayersGo] using le_natMax_left (maxTrie h0 dist) (maxLayersGo (h0 + 1) rest)
  | dist :: rest, h0, i + 1, hi => by
      have hi' : i < rest.length := by simp at hi; omega
      have h1 := maxLayersGo_ge_getD rest (h0 + 1) i hi'
      have heq : h0 + 1 + i = h0 + (i + 1) := by omega
      rw [heq] at h1
      exact le_trans h1 (le_natMax_right (maxTrie h0 dist) (maxLayersGo (h0 + 1) rest))

/-- **Exact Unrestricted Group-Size Bound via `maxAge n` (`W1722` §5 lines 241–242)**:
For every age `n`, odd count `h ≤ n`, and endpoint residue `u < 3^(h + 1)`,
`exactMiddleCount n h u + exactNonmiddleCount n h u ≤ maxAge n`. -/
theorem exact_group_size_le_maxAge (n h u : ℕ) (hh : h ≤ n) (hu : u < 3 ^ (h + 1)) :
    exactMiddleCount n h u + exactNonmiddleCount n h u ≤ maxAge n := by
  rcases layersAt_spec n with ⟨hlen, hwf, hspec⟩
  have hpow : 3 ^ (h + 1) = 3 ^ h * 3 := Nat.pow_succ 3 h
  let r : ℕ := u % 3 ^ h
  let k : ℕ := u / 3 ^ h
  have hr_lt : r < 3 ^ h := Nat.mod_lt u (Nat.pow_pos (by decide))
  have hk_lt3 : k < 3 := Nat.div_lt_of_lt_mul (by rwa [hpow] at hu)
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by
    generalize k = k0 at hk_lt3 ⊢
    omega
  have hu_eq : u = r + k * 3 ^ h := by
    have := Nat.div_add_mod u (3 ^ h)
    dsimp [r, k]; linarith
  have hsum_eq :
      exactMiddleCount n h u + exactNonmiddleCount n h u =
        exactOffsetCount n h r +
          exactOffsetCount n h (r + 3 ^ h) +
          exactOffsetCount n h (r + 2 * 3 ^ h) := by
    unfold exactMiddleCount exactNonmiddleCount
    rw [Nat.mod_eq_of_lt hu]
    rcases hk_cases with hk0 | hk1 | hk2
    · have hu0 : u = r := by rw [hu_eq, hk0]; ring
      have hm1 : (u + 3 ^ h) % 3 ^ (h + 1) = r + 3 ^ h := by
        rw [hu0, Nat.mod_eq_of_lt (by rw [hpow]; omega)]
      have hm2 : (u + 2 * 3 ^ h) % 3 ^ (h + 1) = r + 2 * 3 ^ h := by
        rw [hu0, Nat.mod_eq_of_lt (by rw [hpow]; omega)]
      rw [hm1, hm2, hu0]; omega
    · have hu1 : u = r + 3 ^ h := by rw [hu_eq, hk1]; ring
      have hm1 : (u + 3 ^ h) % 3 ^ (h + 1) = r + 2 * 3 ^ h := by
        rw [hu1]
        have heq : r + 3 ^ h + 3 ^ h = r + 2 * 3 ^ h := by ring
        rw [heq, Nat.mod_eq_of_lt (by rw [hpow]; omega)]
      have hm2 : (u + 2 * 3 ^ h) % 3 ^ (h + 1) = r := by
        rw [hu1, hpow]
        have heq : r + 3 ^ h + 2 * 3 ^ h = r + (3 ^ h * 3) * 1 := by ring
        have hr3 : r < 3 ^ h * 3 := by omega
        rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr3]
      rw [hm1, hm2, hu1]; omega
    · have hu2 : u = r + 2 * 3 ^ h := by rw [hu_eq, hk2]
      have hm1 : (u + 3 ^ h) % 3 ^ (h + 1) = r := by
        rw [hu2, hpow]
        have heq : r + 2 * 3 ^ h + 3 ^ h = r + (3 ^ h * 3) * 1 := by ring
        have hr3 : r < 3 ^ h * 3 := by omega
        rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr3]
      have hm2 : (u + 2 * 3 ^ h) % 3 ^ (h + 1) = r + 3 ^ h := by
        rw [hu2, hpow]
        have heq : r + 2 * 3 ^ h + 2 * 3 ^ h = (r + 3 ^ h) + (3 ^ h * 3) * 1 := by ring
        have hr3 : r + 3 ^ h < 3 ^ h * 3 := by omega
        rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr3]
      rw [hm1, hm2, hu2]; omega
  rw [hsum_eq,
    ← hspec h hh r (by rw [hpow]; omega),
    ← hspec h hh (r + 3 ^ h) (by rw [hpow]; omega),
    ← hspec h hh (r + 2 * 3 ^ h) (by rw [hpow]; omega)]
  exact le_trans
    (maxTrie_ge_sum_three (hwf h hh) r hr_lt)
    (by
      unfold maxAge
      have hh_lt : h < (layersAt n).length := by rw [hlen]; omega
      have h1 := maxLayersGo_ge_getD (layersAt n) 0 h hh_lt
      simpa using h1)

private theorem mem_ite_cons {α : Type*} (cond : Bool) (x z : α) (xs : List α)
    (hz : z ∈ xs) : z ∈ (if cond then x :: xs else xs) := by
  by_cases hc : cond = true
  · rw [if_pos hc]; exact List.mem_cons_of_mem x hz
  · rw [if_neg hc]; exact hz

private theorem mem_qualsTrie_acc {h : ℕ} :
    ∀ (rem base stride : ℕ) (t : Trie3) (acc : List (ℕ × ℕ × ℕ × ℕ)) {z : ℕ × ℕ × ℕ × ℕ},
      z ∈ acc → z ∈ qualsTrie h rem base stride t acc
  | rem, base, stride, .empty, acc, _, hz => by
      rw [qualsTrie_empty]; exact hz
  | 0, _, _, .leaf _, _, _, hz => hz
  | 0, base, stride, .node b0 b1 b2, acc, _, hz => by
      dsimp [qualsTrie]
      exact mem_ite_cons _ _ _ _ (mem_ite_cons _ _ _ _ (mem_ite_cons _ _ _ _ hz))
  | _ + 1, _, _, .leaf _, _, _, hz => hz
  | rem + 1, base, stride, .node b0 b1 b2, acc, _, hz => by
      dsimp [qualsTrie]
      exact mem_qualsTrie_acc rem _ _ b2 _
        (mem_qualsTrie_acc rem _ _ b1 _
          (mem_qualsTrie_acc rem _ _ b0 _ hz))

private theorem qualsTrie_complete {h : ℕ} :
    ∀ {rem : ℕ} {t : Trie3},
      TrieWF (rem + 1) t →
      ∀ (base stride : ℕ) (acc : List (ℕ × ℕ × ℕ × ℕ)) (u : ℕ),
        u < 3 ^ (rem + 1) →
        12 ≤ trieLookup (rem + 1) t ((u + 3 ^ rem) % 3 ^ (rem + 1)) →
        23 ≤ trieLookup (rem + 1) t u +
          trieLookup (rem + 1) t ((u + 2 * 3 ^ rem) % 3 ^ (rem + 1)) →
        (trieLookup (rem + 1) t ((u + 3 ^ rem) % 3 ^ (rem + 1)),
         trieLookup (rem + 1) t u +
           trieLookup (rem + 1) t ((u + 2 * 3 ^ rem) % 3 ^ (rem + 1)),
         h, base + stride * u) ∈ qualsTrie h rem base stride t acc := by
  intro rem t hw
  induction rem generalizing t with
  | zero =>
      intro base stride acc u hu hm hn
      cases hw with
      | empty _ =>
          rw [trieLookup_empty] at hm; omega
      | @node _ b0 b1 b2 h0 h1 h2 =>
          have hc0 : trieLookup 0 b0 0 = leafVal b0 := (leafVal_eq_trieLookup h0 0).symm
          have hc1 : trieLookup 0 b1 0 = leafVal b1 := (leafVal_eq_trieLookup h1 0).symm
          have hc2 : trieLookup 0 b2 0 = leafVal b2 := (leafVal_eq_trieLookup h2 0).symm
          have hu_cases : u = 0 ∨ u = 1 ∨ u = 2 := by omega
          rcases hu_cases with rfl | rfl | rfl
          · dsimp [qualsTrie, trieLookup] at hm hn ⊢
            rw [hc1] at hm ⊢
            rw [hc0, hc2] at hn ⊢
            have hcond : (Nat.ble 12 (leafVal b1) && Nat.ble 23 (leafVal b0 + leafVal b2)) = true := by
              rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]
              exact ⟨hm, hn⟩
            refine mem_ite_cons _ _ _ _ (mem_ite_cons _ _ _ _ ?_)
            rw [if_pos hcond]
            exact List.mem_cons_self
          · dsimp [qualsTrie, trieLookup] at hm hn ⊢
            rw [hc2] at hm ⊢
            rw [hc1, hc0] at hn ⊢
            rw [Nat.mul_one, Nat.add_comm (leafVal b1) (leafVal b0)]
            have hn' : 23 ≤ leafVal b0 + leafVal b1 := by omega
            have hcond : (Nat.ble 12 (leafVal b2) && Nat.ble 23 (leafVal b0 + leafVal b1)) = true := by
              rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]
              exact ⟨hm, hn'⟩
            refine mem_ite_cons _ _ _ _ ?_
            rw [if_pos hcond]
            exact List.mem_cons_self
          · dsimp [qualsTrie, trieLookup] at hm hn ⊢
            rw [hc0] at hm ⊢
            rw [hc2, hc1] at hn ⊢
            rw [Nat.mul_comm stride 2, Nat.add_comm (leafVal b2) (leafVal b1)]
            have hn' : 23 ≤ leafVal b1 + leafVal b2 := by omega
            have hcond : (Nat.ble 12 (leafVal b0) && Nat.ble 23 (leafVal b1 + leafVal b2)) = true := by
              rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]
              exact ⟨hm, hn'⟩
            rw [if_pos hcond]
            exact List.mem_cons_self
  | succ rem' ih =>
      intro base stride acc u hu hm hn
      cases hw with
      | empty _ =>
          rw [trieLookup_empty] at hm; omega
      | @node _ b0 b1 b2 h0 h1 h2 =>
          let A : ℕ := 3 ^ (rem' + 1)
          have hA_pos : 0 < A := Nat.pow_pos (by decide)
          have hpow1 : A = 3 ^ rem' * 3 := Nat.pow_succ 3 rem'
          have hpow2 : 3 ^ (rem' + 2) = A * 3 := Nat.pow_succ 3 (rem' + 1)
          let qu : ℕ := u / 3
          have hqu_lt : qu < A := by dsimp [qu]; rw [hpow2] at hu; omega
          have hm1_rem : ((u + A) % (A * 3)) % 3 = u % 3 := by
            rw [mod_mul_three_mod_three, hpow1]; omega
          have hm1_quo : ((u + A) % (A * 3)) / 3 = (qu + 3 ^ rem') % A := by
            rw [mod_mul_three_div_three hA_pos]
            have hdiv : (u + A) / 3 = qu + 3 ^ rem' := by dsimp [qu]; rw [hpow1]; omega
            rw [hdiv]
          have hm2_rem : ((u + 2 * A) % (A * 3)) % 3 = u % 3 := by
            rw [mod_mul_three_mod_three, hpow1]; omega
          have hm2_quo : ((u + 2 * A) % (A * 3)) / 3 = (qu + 2 * 3 ^ rem') % A := by
            rw [mod_mul_three_div_three hA_pos]
            have hdiv : (u + 2 * A) / 3 = qu + 2 * 3 ^ rem' := by dsimp [qu]; rw [hpow1]; omega
            rw [hdiv]
          change 12 ≤ trieLookup (rem' + 2) (.node b0 b1 b2) ((u + A) % 3 ^ (rem' + 2)) at hm
          change 23 ≤ trieLookup (rem' + 2) (.node b0 b1 b2) u +
            trieLookup (rem' + 2) (.node b0 b1 b2) ((u + 2 * A) % 3 ^ (rem' + 2)) at hn
          change (trieLookup (rem' + 2) (.node b0 b1 b2) ((u + A) % 3 ^ (rem' + 2)),
            trieLookup (rem' + 2) (.node b0 b1 b2) u +
              trieLookup (rem' + 2) (.node b0 b1 b2) ((u + 2 * A) % 3 ^ (rem' + 2)),
            h, base + stride * u) ∈ qualsTrie h (rem' + 1) base stride (.node b0 b1 b2) acc
          rw [hpow2] at hm hn ⊢
          dsimp only [trieLookup, qualsTrie] at hm hn ⊢
          rw [hm1_rem, hm1_quo] at hm ⊢
          rw [hm2_rem, hm2_quo] at hn ⊢
          by_cases hu0 : u % 3 = 0
          · simp only [hu0, ↓reduceIte] at hm hn ⊢
            have hbase_eq : base + stride * u = base + (3 * stride) * qu := by
              have : u = 3 * qu := by dsimp [qu]; omega
              rw [this]; ring
            rw [hbase_eq]
            exact mem_qualsTrie_acc rem' _ _ _ _
              (mem_qualsTrie_acc rem' _ _ _ _
                (ih h0 base (3 * stride) acc qu hqu_lt hm hn))
          · by_cases hu1 : u % 3 = 1
            · simp only [hu1, ↓reduceIte] at hm hn ⊢
              have hbase_eq : base + stride * u = (base + stride) + (3 * stride) * qu := by
                have : u = 3 * qu + 1 := by dsimp [qu]; omega
                rw [this]; ring
              rw [hbase_eq]
              exact mem_qualsTrie_acc rem' _ _ _ _
                (ih h1 (base + stride) (3 * stride) _ qu hqu_lt hm hn)
            · simp only [hu0, hu1, ↓reduceIte] at hm hn ⊢
              have hbase_eq : base + stride * u = (base + 2 * stride) + (3 * stride) * qu := by
                have : u = 3 * qu + 2 := by dsimp [qu]; omega
                rw [this]; ring
              rw [hbase_eq]
              exact ih h2 (base + 2 * stride) (3 * stride) _ qu hqu_lt hm hn

private theorem mem_qualsLayersGo_acc :
    ∀ (layers : List Trie3) (h0 : ℕ) (acc : List (ℕ × ℕ × ℕ × ℕ)) {z : ℕ × ℕ × ℕ × ℕ},
      z ∈ acc → z ∈ qualsLayersGo h0 acc layers
  | [], _, _, _, hz => hz
  | dist :: rest, h0, acc, _, hz =>
      mem_qualsLayersGo_acc rest (h0 + 1) _
        (mem_qualsTrie_acc h0 0 1 dist acc hz)

private theorem mem_qualsLayersGo_getD :
    ∀ (layers : List Trie3) (h0 i : ℕ) (acc : List (ℕ × ℕ × ℕ × ℕ)) {z : ℕ × ℕ × ℕ × ℕ},
      i < layers.length →
      (∀ acc', z ∈ qualsTrie (h0 + i) (h0 + i) 0 1 (layers.getD i .empty) acc') →
      z ∈ qualsLayersGo h0 acc layers
  | [], _, _, _, _, hi, _ => by simp at hi
  | dist :: rest, h0, 0, acc, _, _, hz => by
      dsimp [qualsLayersGo]
      exact mem_qualsLayersGo_acc rest (h0 + 1) _ (by simpa using hz acc)
  | dist :: rest, h0, i + 1, acc, _, hi, hz => by
      dsimp [qualsLayersGo]
      have hi' : i < rest.length := by simp at hi; omega
      refine mem_qualsLayersGo_getD rest (h0 + 1) i _ hi' (fun acc' => ?_)
      have heq : h0 + 1 + i = h0 + (i + 1) := by omega
      rw [heq]
      simpa using hz acc'

/-- **Completeness of `qualsAge n` (`W1722` §5 line 242)**:
Every qualifying `(h, u)` class at age `n` (`h ≤ n`, `u < 3^(h + 1)`, `12 ≤ exactMiddleCount n h u`,
`23 ≤ exactNonmiddleCount n h u`) appears in `qualsAge n`. -/
theorem mem_qualsAge_of_qualifying {n h u : ℕ}
    (hh : h ≤ n) (hu : u < 3 ^ (h + 1))
    (hm : 12 ≤ exactMiddleCount n h u)
    (hn : 23 ≤ exactNonmiddleCount n h u) :
    (exactMiddleCount n h u, exactNonmiddleCount n h u, h, u) ∈ qualsAge n := by
  rcases layersAt_spec n with ⟨hlen, hwf, hspec⟩
  unfold qualsAge
  have hh_lt : h < (layersAt n).length := by rw [hlen]; omega
  refine mem_qualsLayersGo_getD (layersAt n) 0 h [] hh_lt (fun acc' => ?_)
  simp only [Nat.zero_add]
  have hm_eq :
      exactMiddleCount n h u =
        trieLookup (h + 1) ((layersAt n).getD h .empty) ((u + 3 ^ h) % 3 ^ (h + 1)) :=
    (hspec h hh _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))).symm
  have hn_eq :
      exactNonmiddleCount n h u =
        trieLookup (h + 1) ((layersAt n).getD h .empty) u +
          trieLookup (h + 1) ((layersAt n).getD h .empty) ((u + 2 * 3 ^ h) % 3 ^ (h + 1)) := by
    unfold exactNonmiddleCount
    rw [Nat.mod_eq_of_lt hu,
      ← hspec h hh u hu,
      ← hspec h hh _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))]
  rw [hm_eq] at hm ⊢
  rw [hn_eq] at hn ⊢
  have h1 := qualsTrie_complete (h := h) (hwf h hh) 0 1 acc' u hu hm hn
  simpa using h1

/-- **§5 In-Kernel Certificate 1 (`decide +kernel`, `W1722` §5 lines 107–108 & line 245)**:
The unrestricted cardinality maxima for ages `0..15` equal
`[1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 14, 18, 22, 29, 37]`. -/
theorem unrestricted_age_envelope_0_to_15 :
    (List.range 16).map maxAge =
      [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 14, 18, 22, 29, 37] := by
  decide +kernel

/-- **§5 In-Kernel Certificate 2 (`decide +kernel`, `W1722` §5 line 111 & line 246)**:
Every age `n ≤ 14` has **zero** qualifying classes (`m ≥ 12 ∧ n_nonmid ≥ 23`). -/
theorem zero_qualifying_classes_up_to_age_14_cert :
    ((List.range 15).all (fun n => (qualsAge n).isEmpty)) = true := by
  decide +kernel

/-- **§5 In-Kernel Certificate 3 (`decide +kernel`, `W1722` §5 lines 113–117 & lines 247–248)**:
At age `15`, there are exactly `20` qualifying classes, every one has `h = 4` odd departures, and
their endpoint residues `(2^15 * y) mod 243` are `[7, 16, 34, 43, 46, 70, 73, 79, 88, 97, 124, 151, 154, 160, 169, 178, 196, 205, 208, 235]`. -/
theorem age_15_qualifying_classes_cert :
    (qualsAge 15).length = 20 ∧
    ((qualsAge 15).all (fun x => x.2.2.1 == 4)) = true ∧
    sortNats ((qualsAge 15).map (fun x => x.2.2.2)) =
      [7, 16, 34, 43, 46, 70, 73, 79, 88, 97, 124, 151, 154, 160, 169, 178, 196, 205, 208, 235] := by
  decide +kernel

/-- **Semantic Corollary 1 (`W1722` §5 lines 107–108)**:
For every age `n ≤ 14`, every `(h, u)` class (`h ≤ n`, `u < 3^(h + 1)`) has total unrestricted size
`exactMiddleCount n h u + exactNonmiddleCount n h u ≤ 29`. -/
theorem unrestricted_group_size_le_29_of_le_14 {n h u : ℕ}
    (hn : n ≤ 14) (hh : h ≤ n) (hu : u < 3 ^ (h + 1)) :
    exactMiddleCount n h u + exactNonmiddleCount n h u ≤ 29 := by
  have hmax_le : maxAge n ≤ 29 := by
    have hget := congrArg (fun l => l.getD n 0) unrestricted_age_envelope_0_to_15
    have hcases :
        n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨
        n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp [List.range, List.range.loop] at hget
      omega
  exact le_trans (exact_group_size_le_maxAge n h u hh hu) hmax_le

/-- **Semantic Corollary 2 (`W1722` §5 line 111)**:
No `(h, u)` group of age `n ≤ 14` can have `12 ≤ exactMiddleCount n h u` and
`23 ≤ exactNonmiddleCount n h u`. -/
theorem no_qualifying_group_of_age_le_14 {n h u : ℕ}
    (hn : n ≤ 14) (hh : h ≤ n) (hu : u < 3 ^ (h + 1)) :
    ¬ (12 ≤ exactMiddleCount n h u ∧ 23 ≤ exactNonmiddleCount n h u) := by
  rintro ⟨hm, hnonmid⟩
  have hmem := mem_qualsAge_of_qualifying hh hu hm hnonmid
  have hall := List.all_eq_true.mp zero_qualifying_classes_up_to_age_14_cert
  have hn_mem : n ∈ List.range 15 := List.mem_range.mpr (by omega)
  have hemp : qualsAge n = [] := List.isEmpty_iff.mp (hall n hn_mem)
  rw [hemp] at hmem
  cases hmem

/-- **Semantic Corollary 3 (`W1722` §5 line 111)**:
Every qualifying group (`1.914 m ≤ n_nonmid < 2 m`, or even `m ≥ 12 ∧ n_nonmid ≥ 23`) has age `n ≥ 15`. -/
theorem qualifying_group_age_ge_15 {n h u : ℕ}
    (hh : h ≤ n) (hu : u < 3 ^ (h + 1))
    (hm : 12 ≤ exactMiddleCount n h u)
    (hnonmid : 23 ≤ exactNonmiddleCount n h u) :
    15 ≤ n := by
  by_contra hlt
  exact no_qualifying_group_of_age_le_14 (by omega) hh hu ⟨hm, hnonmid⟩

/-- **Semantic Corollary 4 (`W1722` §5 lines 113–117)**:
Every qualifying `(h, u)` group at age `15` (`h ≤ 15`, `u < 3^(h + 1)`, `12 ≤ exactMiddleCount 15 h u`,
`23 ≤ exactNonmiddleCount 15 h u`) has `h = 4` odd departures and `u` (i.e. `(2^15 * y) mod 243`) in
`[7, 16, 34, 43, 46, 70, 73, 79, 88, 97, 124, 151, 154, 160, 169, 178, 196, 205, 208, 235]`. -/
theorem age_15_qualifying_group_h_eq_4_and_mod_243 {h u : ℕ}
    (hh : h ≤ 15) (hu : u < 3 ^ (h + 1))
    (hm : 12 ≤ exactMiddleCount 15 h u)
    (hnonmid : 23 ≤ exactNonmiddleCount 15 h u) :
    h = 4 ∧
    u ∈ ([7, 16, 34, 43, 46, 70, 73, 79, 88, 97, 124,
          151, 154, 160, 169, 178, 196, 205, 208, 235] : List ℕ) := by
  have hmem := mem_qualsAge_of_qualifying hh hu hm hnonmid
  rcases age_15_qualifying_classes_cert with ⟨_, hall4, hres⟩
  have hh4_bool := (List.all_eq_true.mp hall4) _ hmem
  have hh4 : h = 4 := beq_iff_eq.mp hh4_bool
  have hu_map : u ∈ (qualsAge 15).map (fun x => x.2.2.2) :=
    List.mem_map.mpr ⟨(exactMiddleCount 15 h u, exactNonmiddleCount 15 h u, h, u), hmem, rfl⟩
  have hu_sort : u ∈ sortNats ((qualsAge 15).map (fun x => x.2.2.2)) :=
    (mem_sortNats_iff u _).mpr hu_map
  rw [hres] at hu_sort
  exact ⟨hh4, hu_sort⟩

end Collatz.SwitchedHistoryMultiplicity
