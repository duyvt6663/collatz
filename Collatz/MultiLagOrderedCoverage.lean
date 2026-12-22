import Collatz.FourLagCoverage
import Collatz.MultiLagKernel
import Collatz.RiseCapsShort.ChainA120
import Collatz.RiseCapsShort.ChainB119
import Collatz.RiseCapsShort.ChainC118
/-
  Collatz/MultiLagOrderedCoverage.lean

  Formalization of Collaborator Note `#13191` (`TK455 · EIGHT ordered slots verified separately`)
  on Research Crafter step `N4403` (building on `W1735` and `Collatz.FourLagCoverage`):

  1. Certified Pass Keys (`496` `(t, z mod 3^(t+1))` base keys / `1,272` `(h, t, zMod)` triples
     for `1 ≤ t ≤ 7`, `h ≤ 2`; `270` base keys / `681` triples for `1 ≤ t ≤ 6`, `h ≤ 2`):
     every certified pass key is verified in the Lean kernel (`decide +kernel`) via a concrete
     odd-middle Syracuse witness `(v, qs)` (`v ≥ 16384`, `v % 2 = 1`, `v % 3 = 2`) satisfying
     `W1735` §4's exact rational middle-dominance and odd-competitor bounds at every step with
     positive valuation excess.
  2. Ordered `D`-Lag Coverage Schedule (`IsOrderedLagSchedule`), trailing `q = 1` shift invariance
     (`unit_step_shifts_h₃_preserves_zBase_and_pos`), and 3-adic valuation-word start invariance
     (`isOrderedLagSchedule_iff_of_valWord`).
  3. Age-`b` Suffix-Dominated Potential Automaton (`orderedLagSchedule_bound_of_validPot`) and
     9-chunk in-kernel verification (`decide +kernel`) of the `4,374`-unit (`41,553` reachable
     states, `D = 7, H = 2, K = 4, J = 9`) potential table:
     - `sevenLag_ordered_card_le`: `4 * card ≤ 5 * (evenSum m N - N) + 3` for all odd `m` and `N`.
     - `leastCounterexample_sevenLag_ordered_lt_73125_rat`: `(card : ℚ) < 0.73125 * N + 1`
       unconditionally at any least Collatz counterexample `m` and `N > 0`.
     - `leastCounterexample_evenExcess_400_lt` (`400 * (evenSum m N - N) < 234 * N`) and
       `eightLag_rat_ceiling_of_card_le` (`(card : ℚ) < 0.78 * N + 1` from `3 * card ≤ 4 * (E - N) + 3`).
-/

namespace Collatz.MultiLagOrderedCoverage

open Finset Collatz.FourLagCoverage

/-! ## Core Branchless Kernel Helpers -/

lemma bIf_eq_if {α : Type} (c : Bool) (t f : α) : bIf c t f = if c = true then t else f := by
  cases c <;> rfl

lemma le_natMax_left (a b : ℕ) : a ≤ natMax a b := by
  unfold natMax; rw [bIf_eq_if]; split_ifs with h
  · exact Nat.le_of_ble_eq_true h
  · exact le_rfl

lemma le_natMax_right (a b : ℕ) : b ≤ natMax a b := by
  unfold natMax; rw [bIf_eq_if]; split_ifs with h
  · exact le_rfl
  · rw [Nat.ble_eq] at h; omega

lemma natMax_le {a b c : ℕ} (ha : a ≤ c) (hb : b ≤ c) : natMax a b ≤ c := by
  unfold natMax; rw [bIf_eq_if]; split_ifs <;> assumption

/-! ## Section 1 — `W1735` §4 Row Dominances & Certified Pass Keys -/

/-- Exact Collatz row test from `W1735` §4: starting at `x`, tests whether `x` reaches `m` in at
most `fuel` steps (`x ↦ x / 2` when `x` is even, `x ↦ (3x - m) / 2` when `x > m` is odd) using
exactly `remE` even halving steps. -/
def reachesMInEvenSteps (m : ℕ) : ℕ → ℕ → ℕ → Bool
  | x, remE, 0 => Nat.beq x m && Nat.beq remE 0
  | x, remE, fuel + 1 =>
      if m < x then
        if x % 2 = 0 then
          if 1 ≤ remE then reachesMInEvenSteps m (x / 2) (remE - 1) fuel else false
        else
          reachesMInEvenSteps m ((3 * x - m) / 2) remE fuel
      else
        Nat.beq x m && Nat.beq remE 0

lemma reachesMInEvenSteps_eq_false_of_gt_cap {m : ℕ} (hm : m % 2 = 1) :
    ∀ fuel x remE, m * 2 ^ remE < x → reachesMInEvenSteps m x remE fuel = false
  | 0, x, remE, hgt => by
      have hm1 : 1 ≤ 2 ^ remE := Nat.one_le_pow _ 2 (by norm_num)
      have hmx : m < x := lt_of_le_of_lt (by nlinarith) hgt
      simp [reachesMInEvenSteps, Nat.beq_eq, Nat.ne_of_gt hmx]
  | fuel + 1, x, remE, hgt => by
      have hm1 : 1 ≤ 2 ^ remE := Nat.one_le_pow _ 2 (by norm_num)
      have hmx : m < x := lt_of_le_of_lt (by nlinarith) hgt
      unfold reachesMInEvenSteps
      rw [if_pos hmx]
      split_ifs with hev hrem
      · obtain ⟨k, rfl⟩ : ∃ k, remE = k + 1 := ⟨remE - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        apply reachesMInEvenSteps_eq_false_of_gt_cap hm fuel (x / 2) k
        rw [pow_succ, ← mul_assoc] at hgt
        omega
      · rfl
      · apply reachesMInEvenSteps_eq_false_of_gt_cap hm fuel ((3 * x - m) / 2) remE
        omega

lemma reachesMCap_eq_reachesMInEvenSteps {m : ℕ} (hm : m % 2 = 1) :
    ∀ fuel x remE, reachesMCap m x (m * 2 ^ remE) remE fuel = reachesMInEvenSteps m x remE fuel
  | 0, x, remE => rfl
  | fuel + 1, x, remE => by
      unfold reachesMCap reachesMInEvenSteps
      simp only [bIf_eq_if, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
      by_cases hmx : m < x
      · rw [if_pos hmx]
        by_cases hle : x ≤ m * 2 ^ remE
        · have hcond : m + 1 ≤ x ∧ x ≤ m * 2 ^ remE := ⟨by omega, hle⟩
          rw [if_pos hcond]
          split_ifs with hev hrem
          · obtain ⟨k, rfl⟩ : ∃ k, remE = k + 1 := ⟨remE - 1, by omega⟩
            simp only [Nat.add_sub_cancel]
            have hdiv : (m * 2 ^ (k + 1)) / 2 = m * 2 ^ k := by
              rw [pow_succ, ← mul_assoc, Nat.mul_div_cancel _ (by norm_num : 0 < 2)]
            rw [hdiv]
            exact reachesMCap_eq_reachesMInEvenSteps hm fuel (x / 2) k
          · rfl
          · exact reachesMCap_eq_reachesMInEvenSteps hm fuel ((3 * x - m) / 2) remE
        · have hcond : ¬ (m + 1 ≤ x ∧ x ≤ m * 2 ^ remE) := by omega
          rw [if_neg hcond]
          have hfalse : (Nat.beq x m && Nat.beq remE 0) = false := by
            simp [Nat.beq_eq, Nat.ne_of_gt hmx]
          rw [hfalse]
          have hgt : m * 2 ^ remE < x := by omega
          split_ifs with hev hrem
          · obtain ⟨k, rfl⟩ : ∃ k, remE = k + 1 := ⟨remE - 1, by omega⟩
            simp only [Nat.add_sub_cancel]
            symm
            apply reachesMInEvenSteps_eq_false_of_gt_cap hm fuel (x / 2) k
            rw [pow_succ, ← mul_assoc] at hgt; omega
          · rfl
          · symm
            apply reachesMInEvenSteps_eq_false_of_gt_cap hm fuel ((3 * x - m) / 2) remE
            omega
      · have hcond : ¬ (m + 1 ≤ x ∧ x ≤ m * 2 ^ remE) := by omega
        rw [if_neg hcond, if_neg hmx]

/-- Canonical `W1735` §4 row counter scanning `b ∈ {b0, b0 + m, …, cap}` and returning
`(c_tot, c_nonmid, c_odd_zero)` at even-step count `f`. -/
def scanRowW1735 (m Lf3m f cap : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | _, ct, cnm, coz, 0 => (ct, cnm, coz)
  | b, ct, cnm, coz, steps + 1 =>
      if b ≤ cap then
        if reachesMInEvenSteps m b f 30 = true then
          let uMod3 := ((Lf3m - b) / m) % 3
          let cnm' := if uMod3 = 2 then cnm else cnm + 1
          let coz' := if b % 2 = 1 ∧ uMod3 = 0 then coz + 1 else coz
          scanRowW1735 m Lf3m f cap (b + m) (ct + 1) cnm' coz' steps
        else
          scanRowW1735 m Lf3m f cap (b + m) ct cnm coz steps
      else
        (ct, cnm, coz)

def w1735RowDetail (t L f : ℕ) : ℕ × ℕ × ℕ :=
  let m := 3 ^ t
  let p2 := 2 ^ f
  let Lf := L * p2
  let rem := Lf % m
  let b0 := if rem = 0 then m else m + rem
  let cap := m * p2
  scanRowW1735 m (3 * cap + Lf) f cap b0 0 0 0 (p2 + 1)

def w1735RowTot (t L f : ℕ) : ℕ := (w1735RowDetail t L f).1
def w1735RowNonMid (t L f : ℕ) : ℕ := (w1735RowDetail t L f).2.1
def w1735RowOddZero (t L f : ℕ) : ℕ := (w1735RowDetail t L f).2.2

/-- Exact `W1735` §4 rational non-middle dominance ratio `D_b / M`. -/
def w1735Db (t L ec F : ℕ) : ℚ :=
  let vm : ℚ := (16384 : ℚ) / (2 : ℚ) ^ ec
  (vm / (vm - 1)) ^ 2 * (4 : ℚ) ^ ec *
    ((1 : ℚ) / (2 : ℚ) ^ (F - 1) + ∑ f ∈ Finset.range F, (w1735RowNonMid t L f : ℚ) / (4 : ℚ) ^ f)

/-- Exact `W1735` §4 rational divisible-by-3 odd-competitor ratio `Z_{odd, 3 ∣ u} / w(v)`. -/
def w1735Zb (td L ec F : ℕ) : ℚ :=
  let vm1 : ℚ := ((16384 : ℚ) / (2 : ℚ) ^ ec) * (3 / 2 : ℚ)
  (4 / 9 : ℚ) * (vm1 / (vm1 - 1)) ^ 2 * (4 : ℚ) ^ ec *
    ((1 : ℚ) / (2 : ℚ) ^ (F - 1) + ∑ f ∈ Finset.range F, (w1735RowOddZero td L f : ℚ) / (4 : ℚ) ^ f)

/-! ### Fast Kernel Evaluators for `w1735Db` and `w1735Zb` and Exact Equivalences -/

lemma scanRowNmFast_eq {m Lf3m f : ℕ} (hm : m % 2 = 1) :
    ∀ steps b ct cnm coz,
      scanRowNmFast m Lf3m f (m * 2 ^ f) b ct cnm steps =
        ((scanRowW1735 m Lf3m f (m * 2 ^ f) b ct cnm coz steps).1,
         (scanRowW1735 m Lf3m f (m * 2 ^ f) b ct cnm coz steps).2.1)
  | 0, _, _, _, _ => rfl
  | steps + 1, b, ct, cnm, coz => by
      unfold scanRowNmFast scanRowW1735
      rw [reachesMCap_eq_reachesMInEvenSteps hm 30 b f]
      simp only [bIf_eq_if, Nat.ble_eq, Nat.beq_eq]
      split_ifs <;> first | rfl | apply scanRowNmFast_eq hm steps

lemma scanRowOzFast_eq {m Lf3m f : ℕ} (hm : m % 2 = 1) :
    ∀ steps b ct cnm coz,
      scanRowOzFast m Lf3m f (m * 2 ^ f) b coz steps =
        (scanRowW1735 m Lf3m f (m * 2 ^ f) b ct cnm coz steps).2.2
  | 0, _, _, _, _ => rfl
  | steps + 1, b, ct, cnm, coz => by
      unfold scanRowOzFast scanRowW1735
      rw [reachesMCap_eq_reachesMInEvenSteps hm 30 b f]
      simp only [bIf_eq_if, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
      split_ifs <;> first | rfl | apply scanRowOzFast_eq hm steps

lemma three_pow_odd (t : ℕ) : (3 ^ t) % 2 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [pow_succ]; omega

lemma evalRowsNm_eq (t L ec F : ℕ) (hF : 1 ≤ F) :
    ∀ k ≤ F,
      (evalRowsNm t L ec F k).1 = (if ec < k then w1735RowTot t L ec else 0) ∧
      ((evalRowsNm t L ec F k).2 : ℚ) / (4 : ℚ) ^ (F - 1) =
        (1 : ℚ) / (2 : ℚ) ^ (F - 1) + ∑ f ∈ Finset.range k, (w1735RowNonMid t L f : ℚ) / (4 : ℚ) ^ f := by
  intro k
  induction k with
  | zero =>
      intro _
      constructor
      · simp [evalRowsNm]
      · simp only [evalRowsNm, Finset.range_zero, Finset.sum_empty, add_zero, Nat.cast_pow, Nat.cast_ofNat]
        have h4 : (4 : ℚ) ^ (F - 1) = (2 : ℚ) ^ (F - 1) * (2 : ℚ) ^ (F - 1) := by
          rw [← mul_pow]; norm_num
        have h2ne : (2 : ℚ) ^ (F - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
        rw [h4, div_mul_eq_div_div, div_self h2ne]
  | succ k ih =>
      intro hkF
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hr : scanRowNmFast (3 ^ t) (3 * (3 ^ t * 2 ^ k) + L * 2 ^ k) k (3 ^ t * 2 ^ k)
          (bIf (Nat.beq ((L * 2 ^ k) % 3 ^ t) 0) (3 ^ t) (3 ^ t + (L * 2 ^ k) % 3 ^ t)) 0 0 (2 ^ k + 1) =
          (w1735RowTot t L k, w1735RowNonMid t L k) := by
        unfold w1735RowTot w1735RowNonMid w1735RowDetail
        dsimp only []
        simp only [bIf_eq_if, Nat.beq_eq]
        exact scanRowNmFast_eq (three_pow_odd t) (2 ^ k + 1) _ 0 0 0
      unfold evalRowsNm
      dsimp only
      rw [hr]
      constructor
      · simp only [bIf_eq_if, Nat.beq_eq, ih1]
        by_cases hfk : k = ec
        · subst hfk; simp
        · rw [if_neg hfk]
          by_cases hlt : ec < k
          · have hlt2 : ec < k + 1 := by omega
            simp [hlt, hlt2]
          · have hlt2 : ¬ ec < k + 1 := by omega
            simp [hlt, hlt2]
      · rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
          add_div, ih2, add_assoc]
        congr 1
        have hsub : (F - 1 - k) + k = F - 1 := by omega
        have h4split : (4 : ℚ) ^ (F - 1) = (4 : ℚ) ^ k * (4 : ℚ) ^ (F - 1 - k) := by
          rw [← pow_add, add_comm, hsub]
        have h4ne : (4 : ℚ) ^ (F - 1 - k) ≠ 0 := pow_ne_zero _ (by norm_num)
        dsimp only []
        rw [h4split, mul_div_mul_right _ _ h4ne]

lemma evalRowsOz_eq (td L F : ℕ) (hF : 1 ≤ F) :
    ∀ k ≤ F,
      (evalRowsOz td L F k : ℚ) / (4 : ℚ) ^ (F - 1) =
        (1 : ℚ) / (2 : ℚ) ^ (F - 1) + ∑ f ∈ Finset.range k, (w1735RowOddZero td L f : ℚ) / (4 : ℚ) ^ f := by
  intro k
  induction k with
  | zero =>
      intro _
      simp only [evalRowsOz, Finset.range_zero, Finset.sum_empty, add_zero, Nat.cast_pow, Nat.cast_ofNat]
      have h4 : (4 : ℚ) ^ (F - 1) = (2 : ℚ) ^ (F - 1) * (2 : ℚ) ^ (F - 1) := by
        rw [← mul_pow]; norm_num
      have h2ne : (2 : ℚ) ^ (F - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [h4, div_mul_eq_div_div, div_self h2ne]
  | succ k ih =>
      intro hkF
      have ih2 := ih (by omega)
      have hr : scanRowOzFast (3 ^ td) (3 * (3 ^ td * 2 ^ k) + L * 2 ^ k) k (3 ^ td * 2 ^ k)
          (bIf (Nat.beq ((L * 2 ^ k) % 3 ^ td) 0) (3 ^ td) (3 ^ td + (L * 2 ^ k) % 3 ^ td)) 0 (2 ^ k + 1) =
          w1735RowOddZero td L k := by
        unfold w1735RowOddZero w1735RowDetail
        dsimp only []
        simp only [bIf_eq_if, Nat.beq_eq]
        exact scanRowOzFast_eq (three_pow_odd td) (2 ^ k + 1) _ 0 0 0
      unfold evalRowsOz
      dsimp only
      rw [hr, Finset.sum_range_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        add_div, ih2, add_assoc]
      congr 1
      have hsub : (F - 1 - k) + k = F - 1 := by omega
      have h4split : (4 : ℚ) ^ (F - 1) = (4 : ℚ) ^ k * (4 : ℚ) ^ (F - 1 - k) := by
        rw [← pow_add, add_comm, hsub]
      have h4ne : (4 : ℚ) ^ (F - 1 - k) ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [h4split, mul_div_mul_right _ _ h4ne]

lemma checkNmTuple_sound {t L ec F : ℕ} (h : checkNmTuple t L ec F = true) :
    1 ≤ ec ∧ ec < F ∧ F ≤ 12 ∧
    w1735RowTot t L ec = 1 ∧
    (31 / 100 : ℚ) * w1735Db t L ec F < 1 ∧
    (5 / 1000 : ℚ) < (1 : ℚ) / (1 + w1735Db t L ec F) := by
  unfold checkNmTuple at h
  dsimp only [] at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨⟨_ht1, hec1⟩, hecF⟩, hF12⟩, ⟨htot, h31⟩, h199⟩
  obtain ⟨hev1, hev2⟩ := evalRowsNm_eq t L ec F (by omega) F le_rfl
  rw [if_pos (by omega : ec < F)] at hev1
  have htot' : w1735RowTot t L ec = 1 := by omega
  let mult := 2 ^ (30 - 2 * F)
  let den := (2 ^ (14 - ec) - 1) ^ 2
  have h2ge : 2 ≤ 2 ^ (14 - ec) := by
    have h1 : 1 ≤ 14 - ec := by omega
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (14 - ec) := Nat.pow_le_pow_right (by norm_num) h1
  have hden_pos_nat : 0 < den := by
    dsimp [den]
    have : 1 ≤ 2 ^ (14 - ec) - 1 := by omega
    exact Nat.pow_pos (by omega)
  have hden_pos : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden_pos_nat
  have hdb_eq : w1735Db t L ec F = ((mult * (evalRowsNm t L ec F F).2 : ℕ) : ℚ) / (den : ℚ) := by
    unfold w1735Db
    dsimp only []
    rw [← hev2]
    have hvm : (16384 : ℚ) / (2 : ℚ) ^ ec = ((2 ^ (14 - ec) : ℕ) : ℚ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      have h14 : (16384 : ℚ) = (2 : ℚ) ^ (14 - ec) * (2 : ℚ) ^ ec := by
        rw [← pow_add, show 14 - ec + ec = 14 from by omega]; norm_num
      rw [h14, mul_div_cancel_right₀ _ (pow_ne_zero _ (by norm_num))]
    have hvm_sub : ((2 ^ (14 - ec) : ℕ) : ℚ) - 1 = ((2 ^ (14 - ec) - 1 : ℕ) : ℚ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hvm, hvm_sub]
    have hden_q : (den : ℚ) = (((2 ^ (14 - ec) - 1 : ℕ) : ℚ)) ^ 2 := by
      dsimp [den]; push_cast; ring
    rw [hden_q]
    have hvm_ne : (((2 ^ (14 - ec) - 1 : ℕ) : ℚ)) ≠ 0 := by
      have : (0 : ℚ) < ((2 ^ (14 - ec) - 1 : ℕ) : ℚ) := by
        exact_mod_cast (show 0 < 2 ^ (14 - ec) - 1 by omega)
      linarith
    have hfac : ((((2 ^ (14 - ec) : ℕ) : ℚ) / (((2 ^ (14 - ec) - 1 : ℕ) : ℚ))) ^ 2 * (4 : ℚ) ^ ec) /
        (4 : ℚ) ^ (F - 1) = (mult : ℚ) / (((2 ^ (14 - ec) - 1 : ℕ) : ℚ)) ^ 2 := by
      have h4ne : (4 : ℚ) ^ (F - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      dsimp [mult]
      field_simp [hvm_ne, h4ne]
      push_cast
      have h4_2 : (4 : ℚ) = (2 : ℚ) ^ 2 := by norm_num
      rw [h4_2, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega
    calc ((((2 ^ (14 - ec) : ℕ) : ℚ) / ((2 ^ (14 - ec) - 1 : ℕ) : ℚ)) ^ 2 * (4 : ℚ) ^ ec *
          (((evalRowsNm t L ec F F).2 : ℚ) / (4 : ℚ) ^ (F - 1)))
        = (((((2 ^ (14 - ec) : ℕ) : ℚ) / ((2 ^ (14 - ec) - 1 : ℕ) : ℚ)) ^ 2 * (4 : ℚ) ^ ec) /
            (4 : ℚ) ^ (F - 1)) * ((evalRowsNm t L ec F F).2 : ℚ) := by ring
      _ = ((mult : ℚ) / (((2 ^ (14 - ec) - 1 : ℕ) : ℚ)) ^ 2) * ((evalRowsNm t L ec F F).2 : ℚ) := by
            rw [hfac]
      _ = ((mult * (evalRowsNm t L ec F F).2 : ℕ) : ℚ) / (((2 ^ (14 - ec) - 1 : ℕ) : ℚ)) ^ 2 := by
            push_cast; ring
  have hdb_nonneg : 0 ≤ w1735Db t L ec F := by
    rw [hdb_eq]
    exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hden_pos)
  have h31_q : (31 : ℚ) * ((mult * (evalRowsNm t L ec F F).2 : ℕ) : ℚ) < (100 : ℚ) * (den : ℚ) := by
    have hnat : 31 * (mult * (evalRowsNm t L ec F F).2) < 100 * den := by
      dsimp [mult, den] at h31 ⊢; rw [mul_assoc] at h31; omega
    exact_mod_cast hnat
  have h199_q : ((mult * (evalRowsNm t L ec F F).2 : ℕ) : ℚ) < (199 : ℚ) * (den : ℚ) := by
    have hnat : mult * (evalRowsNm t L ec F F).2 < 199 * den := by
      dsimp [mult, den] at h199 ⊢; omega
    exact_mod_cast hnat
  refine ⟨hec1, by omega, hF12, htot', ?_, ?_⟩
  · rw [hdb_eq]
    rw [mul_div_assoc', div_lt_iff₀ hden_pos]
    linarith
  · have h1db_pos : 0 < 1 + w1735Db t L ec F := by linarith
    rw [lt_div_iff₀ h1db_pos]
    have hdb_lt_199 : w1735Db t L ec F < 199 := by
      rw [hdb_eq, div_lt_iff₀ hden_pos]
      linarith
    linarith

lemma checkOzTuple_sound {td L ec F : ℕ} (h : checkOzTuple td L ec F = true) :
    1 ≤ ec ∧ ec < F ∧ F ≤ 12 ∧ (48 / 1000 : ℚ) * w1735Zb td L ec F < 1 := by
  unfold checkOzTuple at h
  dsimp only [] at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  rcases h with ⟨⟨⟨hec1, hecF⟩, hF12⟩, h48⟩
  have hev := evalRowsOz_eq td L F (by omega) F le_rfl
  let mult := 2 ^ (30 - 2 * F)
  let den := (3 * 2 ^ (13 - ec) - 1) ^ 2
  have h13 : 1 ≤ 2 ^ (13 - ec) := Nat.one_le_pow _ 2 (by norm_num)
  have hden_pos_nat : 0 < den := by
    dsimp [den]
    exact Nat.pow_pos (by omega)
  have hden_pos : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden_pos_nat
  have hzb_eq : w1735Zb td L ec F = ((mult * evalRowsOz td L F F : ℕ) : ℚ) / (den : ℚ) := by
    unfold w1735Zb
    dsimp only []
    rw [← hev]
    have hvm1 : ((16384 : ℚ) / (2 : ℚ) ^ ec) * (3 / 2 : ℚ) = ((3 * 2 ^ (13 - ec) : ℕ) : ℚ) := by
      push_cast
      have h14 : (16384 : ℚ) = (2 : ℚ) ^ (13 - ec) * (2 : ℚ) * (2 : ℚ) ^ ec := by
        rw [mul_assoc, ← pow_succ', ← pow_add, show 13 - ec + (ec + 1) = 14 from by omega]; norm_num
      rw [h14]
      have h2ne : (2 : ℚ) ^ ec ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [h2ne]
    have hvm1_sub : ((3 * 2 ^ (13 - ec) : ℕ) : ℚ) - 1 = ((3 * 2 ^ (13 - ec) - 1 : ℕ) : ℚ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hvm1, hvm1_sub]
    have hden_q : (den : ℚ) = (((3 * 2 ^ (13 - ec) - 1 : ℕ) : ℚ)) ^ 2 := by
      dsimp [den]; push_cast; ring
    rw [hden_q]
    have hfac : ((4 / 9 : ℚ) * (((3 * 2 ^ (13 - ec) : ℕ) : ℚ) / ((3 * 2 ^ (13 - ec) - 1 : ℕ) : ℚ)) ^ 2 *
        (4 : ℚ) ^ ec) / (4 : ℚ) ^ (F - 1) = (mult : ℚ) / (((3 * 2 ^ (13 - ec) - 1 : ℕ) : ℚ)) ^ 2 := by
      have hvm1_ne : (((3 * 2 ^ (13 - ec) - 1 : ℕ) : ℚ)) ≠ 0 := by
        have : (0 : ℚ) < ((3 * 2 ^ (13 - ec) - 1 : ℕ) : ℚ) := by
          exact_mod_cast (show 0 < 3 * 2 ^ (13 - ec) - 1 by omega)
        linarith
      have h4ne : (4 : ℚ) ^ (F - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      dsimp [mult]
      field_simp [hvm1_ne, h4ne]
      push_cast
      have h4_2 : (4 : ℚ) = (2 : ℚ) ^ 2 := by norm_num
      have hcancel : (4 : ℚ) * (3 * (2 : ℚ) ^ (13 - ec)) ^ 2 = (9 : ℚ) * (2 : ℚ) ^ (2 * (13 - ec) + 2) := by
        have hp : ((2 : ℚ) ^ (13 - ec)) ^ 2 = (2 : ℚ) ^ (2 * (13 - ec)) := by
          rw [← pow_mul, mul_comm]
        calc (4 : ℚ) * (3 * (2 : ℚ) ^ (13 - ec)) ^ 2
            = (9 : ℚ) * ((2 : ℚ) ^ 2 * ((2 : ℚ) ^ (13 - ec)) ^ 2) := by ring
          _ = (9 : ℚ) * (2 : ℚ) ^ (2 * (13 - ec) + 2) := by rw [hp, ← pow_add, add_comm]
      have hexp : (2 : ℚ) ^ (2 * (13 - ec) + 2) * (2 : ℚ) ^ (2 * ec) =
          (2 : ℚ) ^ (30 - 2 * F) * (2 : ℚ) ^ (2 * (F - 1)) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [h4_2, ← pow_mul, ← pow_mul]
      calc (4 : ℚ) * (3 * (2 : ℚ) ^ (13 - ec)) ^ 2 * (2 : ℚ) ^ (2 * ec)
          = (9 : ℚ) * ((2 : ℚ) ^ (2 * (13 - ec) + 2) * (2 : ℚ) ^ (2 * ec)) := by rw [hcancel]; ring
        _ = (9 : ℚ) * (2 : ℚ) ^ (2 * (F - 1)) * (2 : ℚ) ^ (30 - 2 * F) := by rw [hexp]; ring
    calc (4 / 9 : ℚ) * (((3 * 2 ^ (13 - ec) : ℕ) : ℚ) / ((3 * 2 ^ (13 - ec) - 1 : ℕ) : ℚ)) ^ 2 *
          (4 : ℚ) ^ ec * ((evalRowsOz td L F F : ℚ) / (4 : ℚ) ^ (F - 1))
        = (((4 / 9 : ℚ) * (((3 * 2 ^ (13 - ec) : ℕ) : ℚ) / ((3 * 2 ^ (13 - ec) - 1 : ℕ) : ℚ)) ^ 2 *
            (4 : ℚ) ^ ec) / (4 : ℚ) ^ (F - 1)) * (evalRowsOz td L F F : ℚ) := by ring
      _ = ((mult : ℚ) / (((3 * 2 ^ (13 - ec) - 1 : ℕ) : ℚ)) ^ 2) * (evalRowsOz td L F F : ℚ) := by
            rw [hfac]
      _ = ((mult * evalRowsOz td L F F : ℕ) : ℚ) / (((3 * 2 ^ (13 - ec) - 1 : ℕ) : ℚ)) ^ 2 := by
            push_cast; ring
  have h48_q : (48 : ℚ) * ((mult * evalRowsOz td L F F : ℕ) : ℚ) < (1000 : ℚ) * (den : ℚ) := by
    have hnat : 48 * (mult * evalRowsOz td L F F) < 1000 * den := by
      dsimp [mult, den] at h48 ⊢; rw [mul_assoc] at h48; omega
    exact_mod_cast hnat
  refine ⟨hec1, by omega, hF12, ?_⟩
  rw [hzb_eq, mul_div_assoc', div_lt_iff₀ hden_pos]
  linarith


/-! ### Section 1b — Certified Pass-Key Table (`496` Base Keys / `1,272` Triples) & Witness Soundness -/

lemma ble_eq_false_of_gt {a b : ℕ} (h : b < a) : Nat.ble a b = false := by
  cases h1 : Nat.ble a b
  · rfl
  · have := Nat.le_of_ble_eq_true h1; omega

lemma sel3_valid {α : Type} (P : ℕ → α → Prop) (c0 c1 c2 : α)
    (h0 : P 0 c0) (h1 : P 1 c1) (h2 : P 2 c2) {idx : ℕ} (hidx : idx < 3) :
    P idx (sel3 c0 c1 c2 idx) := by
  unfold sel3
  simp only [bIf_eq_if, Nat.ble_eq]
  rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 by omega) with rfl | rfl | rfl <;> simp [*]

lemma sel9_valid {α : Type} (P : ℕ → α → Prop) (c0 c1 c2 c3 c4 c5 c6 c7 c8 : α)
    (h0 : P 0 c0) (h1 : P 1 c1) (h2 : P 2 c2) (h3 : P 3 c3) (h4 : P 4 c4)
    (h5 : P 5 c5) (h6 : P 6 c6) (h7 : P 7 c7) (h8 : P 8 c8)
    {idx : ℕ} (hidx : idx < 9) :
    P idx (sel9 c0 c1 c2 c3 c4 c5 c6 c7 c8 idx) := by
  unfold sel9
  simp only [bIf_eq_if, Nat.ble_eq]
  rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨
      idx = 5 ∨ idx = 6 ∨ idx = 7 ∨ idx = 8 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [*]

theorem certifiedPassKey_bounds {h t zMod : ℕ} (hk : isCertifiedPassKey h t zMod = true) :
    h ≤ 2 ∧ 1 ≤ t ∧ t ≤ 7 ∧ zMod < 3 ^ (t + 1) ∧ minHTable t zMod ≤ h := by
  unfold isCertifiedPassKey at hk
  simp only [Bool.and_eq_true, Nat.ble_eq] at hk
  rcases hk with ⟨⟨⟨⟨hh, ht1⟩, ht7⟩, hz⟩, hmh⟩
  exact ⟨hh, ht1, ht7, by omega, hmh⟩

/-- Monotonicity of certified pass keys in 3-adic height `h ≤ 2` (trailing `q = 1` steps). -/
theorem certifiedPassKey_monotone_h {h₁ h₂ t zMod : ℕ}
    (hk : isCertifiedPassKey h₁ t zMod = true) (hle : h₁ ≤ h₂) (hh₂ : h₂ ≤ 2) :
    isCertifiedPassKey h₂ t zMod = true := by
  obtain ⟨_, ht1, ht7, hz, hmh⟩ := certifiedPassKey_bounds hk
  unfold isCertifiedPassKey
  simp only [Bool.and_eq_true, Nat.ble_eq]
  refine ⟨⟨⟨⟨hh₂, ht1⟩, ht7⟩, by omega⟩, by omega⟩

lemma split3Cap_spec : ∀ rem n, n = 3 ^ (split3Cap n rem).1 * (split3Cap n rem).2
  | 0, n => by simp [split3Cap]
  | rem + 1, n => by
      unfold split3Cap
      rw [bIf_eq_if]
      split_ifs with h0
      · rw [Nat.beq_eq] at h0
        have ih := split3Cap_spec rem (n / 3)
        dsimp only
        rw [pow_succ, mul_right_comm, ← ih]
        omega
      · simp

lemma split3Cap_le : ∀ rem n, (split3Cap n rem).1 ≤ rem
  | 0, _ => by simp [split3Cap]
  | rem + 1, n => by
      unfold split3Cap; rw [bIf_eq_if]; split_ifs
      · have := split3Cap_le rem (n / 3); dsimp only; omega
      · simp

lemma split3Cap_not_dvd_of_lt :
    ∀ rem n, n ≠ 0 → (split3Cap n rem).1 < rem → (split3Cap n rem).2 % 3 ≠ 0
  | 0, _, _, hlt => by simp [split3Cap] at hlt
  | rem + 1, n, hn, hlt => by
      unfold split3Cap at hlt ⊢
      rw [bIf_eq_if] at hlt ⊢
      split_ifs at hlt ⊢ with h0
      · rw [Nat.beq_eq] at h0
        dsimp only at hlt ⊢
        exact split3Cap_not_dvd_of_lt rem (n / 3) (by omega) (by omega)
      · rw [Nat.beq_eq] at h0
        exact h0

lemma split3Cap_sound {y cap : ℕ} (hmod : (split3Cap (y + 1) cap).2 % 3 ≠ 0) :
    h₃ y = (split3Cap (y + 1) cap).1 ∧
    zBase y = (split3Cap (y + 1) cap).2 * 2 ^ (split3Cap (y + 1) cap).1 - 1 := by
  set h := (split3Cap (y + 1) cap).1
  set s := (split3Cap (y + 1) cap).2
  have hspec : y + 1 = 3 ^ h * s := split3Cap_spec cap (y + 1)
  have hh_eq : h₃ y = h := by
    unfold h₃
    rw [Collatz.FourLagCoverage.padicValNat_eq_iff (by norm_num) (by omega)]
    refine ⟨⟨s, hspec⟩, ?_⟩
    rintro ⟨c, hc⟩
    rw [hspec, pow_succ, mul_assoc] at hc
    have h3pos : 0 < 3 ^ h := Nat.pow_pos (by norm_num)
    have hs_eq : s = 3 * c := Nat.eq_of_mul_eq_mul_left h3pos hc
    omega
  refine ⟨hh_eq, ?_⟩
  unfold zBase
  rw [hh_eq, hspec, Nat.mul_div_cancel_left s (Nat.pow_pos (by norm_num))]

lemma syracuse_step_of_div {x q₀ : ℕ} (_hq₀ : 1 ≤ q₀)
    (hmod : (3 * x + 1) % 2 ^ q₀ = 0) (hodd : ((3 * x + 1) / 2 ^ q₀) % 2 = 1) :
    padicValNat 2 (3 * x + 1) = q₀ ∧ Collatz.syracuse x = (3 * x + 1) / 2 ^ q₀ := by
  set w := (3 * x + 1) / 2 ^ q₀
  have heq : 3 * x + 1 = 2 ^ q₀ * w := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)).symm
  have hpad : padicValNat 2 (3 * x + 1) = q₀ := by
    rw [heq, padicValNat_base_pow_mul (by norm_num) (by omega),
      Collatz.FourLagCoverage.padicValNat_eq_zero_of_not_dvd (by omega), zero_add]
  refine ⟨hpad, ?_⟩
  unfold Collatz.syracuse
  rw [hpad]

/-- Exact `W1735` §4 middle-dominance and odd-competitor bounds at step `j` along `v`'s Syracuse orbit. -/
def W1735StepProp (v j : ℕ) : Prop :=
  0 < evenSum v j - j →
    let ec := evenSum v j - j
    let yj := r v j
    let hj := h₃ yj
    let zj := zBase yj
    hj < j ∧
    let tj := j - hj
    let lv := ((zj + 1) * 2 ^ tj) % 3 ^ (tj + 1)
    let ld := ((zj + 1) * 2 ^ (tj - 1)) % 3 ^ tj
    (∃ Fn, ec < Fn ∧ Fn ≤ 12 ∧
      w1735RowTot tj lv ec = 1 ∧
      (31 / 100 : ℚ) * w1735Db tj lv ec Fn < 1 ∧
      (5 / 1000 : ℚ) < (1 : ℚ) / (1 + w1735Db tj lv ec Fn)) ∧
    (∃ Foz, ec < Foz ∧ Foz ≤ 12 ∧
      (48 / 1000 : ℚ) * w1735Zb (tj - 1) ld ec Foz < 1)

/-- Full `W1735` §4 odd-middle Syracuse witness property for a certified pass key `(h, t, zMod)`. -/
def W1735WitnessProp (h t zMod : ℕ) : Prop :=
  ∃ (v : ℕ) (qs : List ℕ),
    16384 ≤ v ∧ v % 2 = 1 ∧ v % 3 = 2 ∧
    qs.length = h + t ∧ 1 ≤ t ∧
    (∀ i : Fin qs.length, q v (i.1 + 1) = qs.get i) ∧
    h₃ (r v qs.length) = h ∧
    zBase (r v qs.length) % 3 ^ (t + 1) = zMod ∧
    (∀ j ∈ Finset.Icc 1 qs.length, W1735StepProp v j)

lemma lookupCertBST_valid {f : ℕ → ℕ → ℕ → ℕ → Bool} {tr : CertBST}
    (hok : checkAllCertBST f tr = true) {k a b c d : ℕ}
    (hlook : lookupCertBST k tr = some (a, b, c, d)) :
    f a b c d = true := by
  induction tr with
  | nil => simp [lookupCertBST] at hlook
  | node idx a0 b0 c0 d0 l r ihl ihr =>
      unfold checkAllCertBST at hok
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨⟨hf0, hl⟩, hr⟩
      unfold lookupCertBST at hlook
      simp only [bIf_eq_if] at hlook
      split_ifs at hlook with heq hlt
      · injection hlook with htup
        rcases Prod.mk.inj htup with ⟨rfl, h1⟩
        rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact hf0
      · exact ihl hl hlook
      · exact ihr hr hlook

lemma checkWitnessStep_sound {nmTree ozTree : CertBST}
    (hnm : checkAllCertBST checkNmTuple nmTree = true)
    (hoz : checkAllCertBST checkOzTuple ozTree = true)
    {v j' nmIdx ozIdx : ℕ}
    (hok : checkWitnessStep nmTree ozTree j' (r v j') (evenSum v j' - j') nmIdx ozIdx = true) :
    W1735StepProp v j' := by
  intro hec_pos
  unfold checkWitnessStep at hok
  rw [bIf_eq_if, if_neg (by simp [Nat.beq_eq]; omega)] at hok
  dsimp only [] at hok
  simp only [Bool.and_eq_true, Nat.ble_eq] at hok
  rcases hok with ⟨⟨hsmod, hhj_lt⟩, hmatch⟩
  obtain ⟨hh3, hzB⟩ := split3Cap_sound (y := r v j') (cap := 12) (by omega)
  have hpos_z : 1 ≤ (split3Cap (r v j' + 1) 12).2 * 2 ^ (split3Cap (r v j' + 1) 12).1 := by
    have hsp := split3Cap_spec 12 (r v j' + 1)
    have hs1 : 1 ≤ (split3Cap (r v j' + 1) 12).2 := by
      by_contra h0
      have hs0 : (split3Cap (r v j' + 1) 12).2 = 0 := by omega
      rw [hs0, mul_zero] at hsp; omega
    exact Nat.mul_le_mul hs1 (Nat.one_le_pow _ 2 (by norm_num))
  have hzB1 : zBase (r v j') + 1 =
      (split3Cap (r v j' + 1) 12).2 * 2 ^ (split3Cap (r v j' + 1) 12).1 := by
    rw [hzB, Nat.sub_add_cancel hpos_z]
  cases hlnm : lookupCertBST nmIdx nmTree with
  | none => simp [hlnm] at hmatch
  | some tupNm =>
      rcases tupNm with ⟨tn, ln, ecn, Fn⟩
      cases hloz : lookupCertBST ozIdx ozTree with
      | none => simp [hlnm, hloz] at hmatch
      | some tupOz =>
          rcases tupOz with ⟨toz, loz, ecoz, Foz⟩
          simp only [hlnm, hloz, Bool.and_eq_true, Nat.beq_eq] at hmatch
          rcases hmatch with ⟨⟨⟨⟨⟨htn, hln⟩, hecn⟩, htoz⟩, hloz_eq⟩, hecoz⟩
          have hnm_ok := checkNmTuple_sound (lookupCertBST_valid hnm hlnm)
          have hoz_ok := checkOzTuple_sound (lookupCertBST_valid hoz hloz)
          dsimp only []
          refine ⟨by rw [hh3]; omega, ?_, ?_⟩
          · refine ⟨Fn, ?_, hnm_ok.2.2.1, ?_, ?_, ?_⟩
            · rw [← hecn]; exact hnm_ok.2.1
            · rw [hzB1, hh3, ← hln, ← htn, ← hecn]; exact hnm_ok.2.2.2.1
            · rw [hzB1, hh3, ← hln, ← htn, ← hecn]; exact hnm_ok.2.2.2.2.1
            · rw [hzB1, hh3, ← hln, ← htn, ← hecn]; exact hnm_ok.2.2.2.2.2
          · refine ⟨Foz, ?_, hoz_ok.2.2.1, ?_⟩
            · rw [← hecoz]; exact hoz_ok.2.1
            · rw [hzB1, hh3, ← hloz_eq, ← htoz, ← hecoz]; exact hoz_ok.2.2.2

lemma checkWitnessLoop_sound {nmTree ozTree : CertBST}
    (hnm : checkAllCertBST checkNmTuple nmTree = true)
    (hoz : checkAllCertBST checkOzTuple ozTree = true)
    (v : ℕ) (hv_odd : v % 2 = 1) :
    ∀ (steps : List (ℕ × ℕ × ℕ)) (j len y : ℕ),
      checkWitnessLoop nmTree ozTree j (r v j) (evenSum v j - j) steps = some (len, y) →
      len = j + steps.length ∧
      y = r v len ∧
      (∀ i : Fin steps.length, q v (j + i.1 + 1) = (steps.get i).1) ∧
      (∀ k ∈ Finset.Icc (j + 1) len, W1735StepProp v k) := by
  intro steps
  induction steps with
  | nil =>
      intro j len y hloop
      simp only [checkWitnessLoop, Option.some.injEq, Prod.mk.injEq] at hloop
      rcases hloop with ⟨rfl, rfl⟩
      refine ⟨by simp, rfl, fun i => Fin.elim0 i, ?_⟩
      intro k hk
      simp only [Finset.mem_Icc] at hk
      omega
  | cons hd rest ih =>
      rcases hd with ⟨q0, nmIdx, ozIdx⟩
      intro j len y hloop
      unfold checkWitnessLoop at hloop
      simp only [bIf_eq_if, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hloop
      split_ifs at hloop with hq0 hstep hstepOk
      obtain ⟨hpad, hsyr⟩ := syracuse_step_of_div hq0 hstep.1 hstep.2
      have hqj1 : q v (j + 1) = q0 := by
        rw [Collatz.FourLagCoverage.q_succ]; exact hpad
      have hrj1 : r v (j + 1) = (3 * r v j + 1) / 2 ^ q0 := by
        rw [Collatz.FourLagCoverage.r_succ]; exact hsyr
      have hj_le_ev : j ≤ evenSum v j := Collatz.FourLagCoverage.N_le_evenSum hv_odd j
      have hec1 : evenSum v j - j + (q0 - 1) = evenSum v (j + 1) - (j + 1) := by
        rw [Collatz.FourLagCoverage.evenSum_succ, hqj1]; omega
      rw [← hrj1, hec1] at hloop hstepOk
      obtain ⟨hlen, hy, hqs_rest, hsteps_rest⟩ := ih (j + 1) len y hloop
      have hw1 : W1735StepProp v (j + 1) := checkWitnessStep_sound hnm hoz hstepOk
      refine ⟨by simp [hlen]; omega, hy, ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero =>
            simp only [Fin.val_zero, add_zero, List.get_eq_getElem, List.getElem_cons_zero]
            exact hqj1
        | succ i' =>
            simp only [Fin.val_succ, List.get_eq_getElem, List.getElem_cons_succ]
            have hi' := hqs_rest i'
            simp only [List.get_eq_getElem] at hi'
            rw [show j + (i'.1 + 1) + 1 = j + 1 + i'.1 + 1 from by omega]
            exact hi'
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        rcases eq_or_lt_of_le hk.1 with rfl | hgt
        · exact hw1
        · exact hsteps_rest k (Finset.mem_Icc.mpr ⟨by omega, hk.2⟩)

lemma checkOnePassKey_sound {nmTree ozTree : CertBST} {witTree : WitBST}
    (hnm : checkAllCertBST checkNmTuple nmTree = true)
    (hoz : checkAllCertBST checkOzTuple ozTree = true)
    {h t zMod : ℕ} (hk : isCertifiedPassKey h t zMod = true)
    (hok : checkOnePassKey nmTree ozTree witTree h t zMod = true) :
    W1735WitnessProp h t zMod := by
  obtain ⟨_, ht1, _, _, _⟩ := certifiedPassKey_bounds hk
  unfold checkOnePassKey at hok
  rw [bIf_eq_if, if_pos hk] at hok
  cases hlw : lookupWitBST (t * 8192 + zMod) witTree with
  | none => simp [hlw] at hok
  | some w =>
      rcases w with ⟨v, lastNm, lastOz, baseSteps⟩
      simp only [hlw, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hok
      rcases hok with ⟨⟨⟨hv16, hv_odd⟩, hv_mod3⟩, hloop_match⟩
      set fullSteps := baseSteps ++ appendUnitSteps lastNm lastOz (h - minHTable t zMod)
      cases hl : checkWitnessLoop nmTree ozTree 0 v 0 fullSteps with
      | none => simp [fullSteps, hl] at hloop_match
      | some res =>
          rcases res with ⟨len, y⟩
          simp only [fullSteps, hl, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hloop_match
          rcases hloop_match with ⟨⟨⟨hs_mod, h_eq⟩, hlen_eq⟩, hz_eq⟩
          have hloop0 : checkWitnessLoop nmTree ozTree 0 (r v 0) (evenSum v 0 - 0) fullSteps =
              some (len, y) := by
            simpa using hl
          obtain ⟨hlen_steps, hy_eq, hqs_all, hsteps_all⟩ :=
            checkWitnessLoop_sound hnm hoz v hv_odd fullSteps 0 len y hloop0
          obtain ⟨hh3_y, hzB_y⟩ := split3Cap_sound (y := y) (cap := 12) (by omega)
          let qs : List ℕ := fullSteps.map Prod.fst
          refine ⟨v, qs, hv16, hv_odd, hv_mod3, ?_, ht1, ?_, ?_, ?_, ?_⟩
          · simp [qs]; omega
          · intro i
            have hi_len : i.1 < fullSteps.length := by simpa [qs] using i.2
            have hq_i := hqs_all ⟨i.1, hi_len⟩
            simp only [zero_add] at hq_i
            rw [hq_i]
            simp [qs]
          · have hqs_len : qs.length = len := by simp [qs]; omega
            rw [hqs_len, ← hy_eq, hh3_y, h_eq]
          · have hqs_len : qs.length = len := by simp [qs]; omega
            rw [hqs_len, ← hy_eq, hzB_y, hz_eq]
          · intro j hj
            have hqs_len : qs.length = len := by simp [qs]; omega
            rw [hqs_len] at hj
            exact hsteps_all j hj

lemma checkRange_sound {f : ℕ → Bool} :
    ∀ {n : ℕ}, checkRange f n = true → ∀ k < n, f k = true
  | 0, _, _, hk => by omega
  | n + 1, hok, k, hk => by
      unfold checkRange at hok
      simp only [Bool.and_eq_true] at hok
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
      · exact hok.1
      · exact checkRange_sound hok.2 k hlt

lemma checkAllPassKeys_sound {nmTree ozTree : CertBST} {witTree : WitBST}
    (hnm : checkAllCertBST checkNmTuple nmTree = true)
    (hoz : checkAllCertBST checkOzTuple ozTree = true)
    (hall : checkAllPassKeys nmTree ozTree witTree = true) :
    ∀ {h t zMod : ℕ}, isCertifiedPassKey h t zMod = true → W1735WitnessProp h t zMod := by
  intro h t zMod hk
  obtain ⟨hh2, ht1, ht7, hz, _⟩ := certifiedPassKey_bounds hk
  have hh_ok := checkRange_sound hall h (by omega)
  have ht_ok := checkRange_sound hh_ok t (by omega)
  rw [bIf_eq_if, if_pos (Nat.ble_eq.mpr ht1)] at ht_ok
  have hz_ok := checkRange_sound ht_ok zMod hz
  exact checkOnePassKey_sound hnm hoz hk hz_ok

private lemma nm_certs_ok : checkAllCertBST checkNmTuple nmBST = true := by
  have hpiv := nmPivots_ok
  unfold nmBST
  simp only [checkAllCertBST, nmSub0_ok, nmSub1_ok, nmSub2_ok, nmSub3_ok, Bool.and_true]
  simp only [Bool.and_eq_true] at hpiv ⊢
  exact ⟨⟨hpiv.1.1, hpiv.1.2⟩, hpiv.2⟩

private lemma oz_certs_ok : checkAllCertBST checkOzTuple ozBST = true := by
  unfold ozBST
  simp only [checkAllCertBST, ozSub0_ok, ozSub1_ok, Bool.and_true]
  exact ozPivot_ok

/-- **In-Kernel Soundness of All `1,272` Certified Pass Keys (`496` Base Keys, `W1735` §4 & `#13191`).**
Every `(h, t, zMod)` with `isCertifiedPassKey h t zMod = true` admits a concrete odd-middle
Syracuse start `v ≥ 16384` (`v % 2 = 1`, `v % 3 = 2`) and valuation word `qs` of length `h + t`
whose orbit reaches `(h₃ = h, zBase % 3 ^ (t + 1) = zMod)` while satisfying `W1735` §4's exact
rational middle-dominance and odd-competitor inequalities at every positive-excess step. -/
theorem certifiedPassKey_exists_w1735_witness :
    ∀ {h t zMod : ℕ}, isCertifiedPassKey h t zMod = true → W1735WitnessProp h t zMod :=
  checkAllPassKeys_sound nm_certs_ok oz_certs_ok pass_keys_all_ok

/-! ## Section 2 — Ordered `D`-Lag Coverage Schedule, Trailing-1 Invariance & 3-Adic Start Invariance -/

def isAllowedLag (D H y lag : ℕ) : Bool :=
  let h := h₃ y
  Nat.ble h lag && Nat.ble (lag + 1) (h + D) &&
  !(Nat.ble (h + 1) lag && Nat.ble h H &&
    isCertifiedPassKey h (lag - h) (zBase y % 3 ^ (lag - h + 1)))

def IsOrderedLagSchedule (D H m N : ℕ) (sel : ℕ → Finset ℕ) : Prop :=
  (∀ j ∈ Finset.Icc 1 N, q m j = 1 → sel j = ∅) ∧
  (∀ j ∈ Finset.Icc 1 N, ∀ p ∈ sel j,
    1 ≤ p ∧ p ≤ j ∧ isAllowedLag D H (r m j) (j - p) = true) ∧
  (∀ j₁ ∈ Finset.Icc 1 N, ∀ j₂ ∈ Finset.Icc 1 N, j₁ < j₂ →
    ∀ p₁ ∈ sel j₁, ∀ p₂ ∈ sel j₂, p₁ < p₂)

def orderedCoveredSet (N : ℕ) (sel : ℕ → Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).biUnion sel

theorem orderedCoveredSet_subset_Icc {D H m N : ℕ} {sel : ℕ → Finset ℕ}
    (hsel : IsOrderedLagSchedule D H m N sel) :
    orderedCoveredSet N sel ⊆ Finset.Icc 1 N := by
  intro p hp
  unfold orderedCoveredSet at hp
  rw [Finset.mem_biUnion] at hp
  obtain ⟨j, hj, hpj⟩ := hp
  obtain ⟨hp1, hp_le_j, _⟩ := hsel.2.1 j hj p hpj
  have hjN := (Finset.mem_Icc.mp hj).2
  exact Finset.mem_Icc.mpr ⟨hp1, le_trans hp_le_j hjN⟩

theorem orderedCoveredSet_card_eq_sum {D H m N : ℕ} {sel : ℕ → Finset ℕ}
    (hsel : IsOrderedLagSchedule D H m N sel) :
    (orderedCoveredSet N sel).card = ∑ j ∈ Finset.Icc 1 N, (sel j).card := by
  unfold orderedCoveredSet
  apply Finset.card_biUnion
  intro j₁ hj₁ j₂ hj₂ hne
  change Disjoint (sel j₁) (sel j₂)
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hsel.2.2 j₁ hj₁ j₂ hj₂ hlt p hp₁ p hp₂; omega
  · have := hsel.2.2 j₂ hj₂ j₁ hj₁ hgt p hp₂ p hp₁; omega

theorem unit_step_shifts_h₃_preserves_zBase_and_pos {m j : ℕ}
    (hm : m % 2 = 1) (hq1 : q m (j + 1) = 1) :
    h₃ (r m (j + 1)) = h₃ (r m j) + 1 ∧
    zBase (r m (j + 1)) = zBase (r m j) ∧
    (∀ t : ℕ, (j + 1) - (h₃ (r m (j + 1)) + t) = j - (h₃ (r m j) + t)) := by
  have hstep := Collatz.FourLagCoverage.two_pow_q_succ_mul_r_succ m j
  rw [hq1, pow_one] at hstep
  have h2eq : 2 * (r m (j + 1) + 1) = 3 * (r m j + 1) := by omega
  set h := h₃ (r m j)
  set s := (r m j + 1) / 3 ^ h
  have hdvd_h : 3 ^ h ∣ (r m j + 1) := pow_padicValNat_dvd
  have hrm_eq : r m j + 1 = 3 ^ h * s := (Nat.mul_div_cancel' hdvd_h).symm
  have hs_not3 : ¬ 3 ∣ s :=
    Collatz.FourLagCoverage.not_dvd_div_pow_padicValNat (by norm_num) (by omega)
  have hrm_odd : r m j % 2 = 1 := Collatz.FourLagCoverage.r_odd hm j
  have hev_rhs : 2 ∣ 3 ^ h * s := by rw [← hrm_eq]; omega
  have hcop23 : Nat.Coprime 2 (3 ^ h) := Nat.Coprime.pow_right _ (by decide)
  obtain ⟨c, hc⟩ : 2 ∣ s := hcop23.dvd_of_dvd_mul_left hev_rhs
  have hnext_eq : r m (j + 1) + 1 = 3 ^ (h + 1) * c := by
    have hmul2 : 2 * (r m (j + 1) + 1) = 2 * (3 ^ (h + 1) * c) := by
      rw [h2eq, hrm_eq, hc, pow_succ]; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) hmul2
  have hc_not3 : ¬ 3 ∣ c := fun hd => hs_not3 (by rw [hc]; exact dvd_mul_of_dvd_right hd 2)
  have hh_next : h₃ (r m (j + 1)) = h + 1 := by
    unfold h₃
    rw [Collatz.FourLagCoverage.padicValNat_eq_iff (by norm_num) (by omega)]
    refine ⟨⟨c, hnext_eq⟩, ?_⟩
    rintro ⟨d, hd⟩
    rw [hnext_eq, pow_succ (3 : ℕ) (h + 1), mul_assoc] at hd
    have h3pos : 0 < 3 ^ (h + 1) := Nat.pow_pos (by norm_num)
    have hc_eq : c = 3 * d := Nat.eq_of_mul_eq_mul_left h3pos hd
    exact hc_not3 ⟨d, hc_eq⟩
  refine ⟨hh_next, ?_, fun t => by rw [hh_next]; omega⟩
  unfold zBase
  rw [hh_next, hnext_eq, Nat.mul_div_cancel_left c (Nat.pow_pos (by norm_num))]
  change c * 2 ^ (h + 1) - 1 = s * 2 ^ h - 1
  rw [hc, pow_succ]; ring_nf

lemma isAllowedLag_eq_of_valWord {D H m₁ m₂ j lag : ℕ}
    (hlag : lag < j)
    (hq : ∀ i ∈ Finset.Icc 1 j, q m₁ i = q m₂ i)
    (hallow : isAllowedLag D H (r m₁ j) lag = true) :
    isAllowedLag D H (r m₂ j) lag = true := by
  have hmod := Collatz.FourLagCoverage.syracuse_mod_three_pow_eq_of_valWord hq
  have hh_le : h₃ (r m₁ j) ≤ lag := by
    unfold isAllowedLag at hallow
    simp only [Bool.and_eq_true, Nat.ble_eq] at hallow
    exact hallow.1.1
  have hh_lt_j : h₃ (r m₁ j) < j := lt_of_le_of_lt hh_le hlag
  obtain ⟨hh_eq, hz_mod⟩ := Collatz.FourLagCoverage.h₃_and_zBase_eq_of_modEq hmod hh_lt_j
  suffices heq : isAllowedLag D H (r m₂ j) lag = isAllowedLag D H (r m₁ j) lag by
    rw [heq]; exact hallow
  unfold isAllowedLag
  dsimp only []
  rw [← hh_eq]
  by_cases hgt : h₃ (r m₁ j) + 1 ≤ lag
  · have hexp_le : lag - h₃ (r m₁ j) + 1 ≤ j - h₃ (r m₁ j) := by omega
    have hdvd : 3 ^ (lag - h₃ (r m₁ j) + 1) ∣ 3 ^ (j - h₃ (r m₁ j)) :=
      Nat.pow_dvd_pow 3 hexp_le
    have hz_eq : zBase (r m₁ j) % 3 ^ (lag - h₃ (r m₁ j) + 1) =
        zBase (r m₂ j) % 3 ^ (lag - h₃ (r m₁ j) + 1) :=
      Nat.ModEq.of_dvd hdvd hz_mod
    rw [hz_eq]
  · have hble : Nat.ble (h₃ (r m₁ j) + 1) lag = false := ble_eq_false_of_gt (by omega)
    simp [hble]

theorem isOrderedLagSchedule_iff_of_valWord {D H m₁ m₂ N : ℕ} {sel : ℕ → Finset ℕ}
    (hq : ∀ j ∈ Finset.Icc 1 N, q m₁ j = q m₂ j) :
    IsOrderedLagSchedule D H m₁ N sel ↔ IsOrderedLagSchedule D H m₂ N sel := by
  have hdir : ∀ a b : ℕ, (∀ j ∈ Finset.Icc 1 N, q a j = q b j) →
      IsOrderedLagSchedule D H a N sel → IsOrderedLagSchedule D H b N sel := by
    intro a b hab hs
    refine ⟨?_, ?_, hs.2.2⟩
    · intro j hj hqb
      exact hs.1 j hj (by rw [hab j hj]; exact hqb)
    · intro j hj p hp
      obtain ⟨hp1, hpj, hal⟩ := hs.2.1 j hj p hp
      have hjN := (Finset.mem_Icc.mp hj).2
      have hqj : ∀ i ∈ Finset.Icc 1 j, q a i = q b i := fun i hi =>
        hab i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, le_trans (Finset.mem_Icc.mp hi).2 hjN⟩)
      refine ⟨hp1, hpj, isAllowedLag_eq_of_valWord (by omega) hqj hal⟩
  exact ⟨hdir m₁ m₂ hq, hdir m₂ m₁ fun j hj => (hq j hj).symm⟩

/-! ## Section 3 — Stratified `Tree729`, Reverse-Age Packing & Age-`b` Potential Automaton (`#13191`) -/

lemma lookupPair3_valid {f : ℕ → ℕ → Bool} {base : ℕ} {p : Pair3}
    (hok : checkPair3 f base p = true) {r3 : ℕ} (hr : r3 < 3) (hmod : r3 % 3 ≠ 0) :
    f (base + r3) (lookupPair3 p r3) = true := by
  cases p with
  | pair u1 u2 =>
      unfold checkPair3 at hok
      simp only [Bool.and_eq_true] at hok
      unfold lookupPair3
      rcases (show r3 = 1 ∨ r3 = 2 by omega) with rfl | rfl
      · simp [bIf_eq_if, Nat.beq_eq, hok.1]
      · simp [bIf_eq_if, Nat.beq_eq, hok.2]

lemma lookupNode9_valid {f : ℕ → ℕ → Bool} {base : ℕ} {n : Node9}
    (hok : checkNode9 f base n = true) {r9 : ℕ} (hr : r9 < 9) (hmod : r9 % 3 ≠ 0) :
    f (base + r9) (lookupNode9 n r9) = true := by
  cases n with
  | mk c0 c1 c2 =>
      unfold checkNode9 at hok
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨⟨h0, h1⟩, h2⟩
      unfold lookupNode9
      have hsel := sel3_valid (fun idx c => checkPair3 f (base + 3 * idx) c = true) c0 c1 c2
        (by simpa using h0) (by simpa using h1) (by simpa using h2) (by omega : r9 / 3 < 3)
      have hp := lookupPair3_valid hsel (r3 := r9 % 3) (by omega) (by omega)
      rw [show base + 3 * (r9 / 3) + r9 % 3 = base + r9 from by omega] at hp
      exact hp

lemma lookupNode81_valid {f : ℕ → ℕ → Bool} {base : ℕ} {n : Node81}
    (hok : checkNode81 f base n = true) {r81 : ℕ} (hr : r81 < 81) (hmod : r81 % 3 ≠ 0) :
    f (base + r81) (lookupNode81 n r81) = true := by
  cases n with
  | mk c0 c1 c2 c3 c4 c5 c6 c7 c8 =>
      unfold checkNode81 at hok
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      unfold lookupNode81
      have hsel := sel9_valid (fun idx c => checkNode9 f (base + 9 * idx) c = true)
        c0 c1 c2 c3 c4 c5 c6 c7 c8
        (by simpa using h0) (by simpa using h1) (by simpa using h2)
        (by simpa using h3) (by simpa using h4) (by simpa using h5)
        (by simpa using h6) (by simpa using h7) (by simpa using h8)
        (by omega : r81 / 9 < 9)
      have hn := lookupNode9_valid hsel (r9 := r81 % 9) (by omega) (by omega)
      rw [show base + 9 * (r81 / 9) + r81 % 9 = base + r81 from by omega] at hn
      exact hn

lemma lookupTree729_valid {f : ℕ → ℕ → Bool} {base : ℕ} {tr : Tree729}
    (hok : checkTree729 f base tr = true) {r729 : ℕ} (hr : r729 < 729) (hmod : r729 % 3 ≠ 0) :
    f (base + r729) (lookupTree729 tr r729) = true := by
  cases tr with
  | mk c0 c1 c2 c3 c4 c5 c6 c7 c8 =>
      unfold checkTree729 at hok
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      unfold lookupTree729
      have hsel := sel9_valid (fun idx c => checkNode81 f (base + 81 * idx) c = true)
        c0 c1 c2 c3 c4 c5 c6 c7 c8
        (by simpa using h0) (by simpa using h1) (by simpa using h2)
        (by simpa using h3) (by simpa using h4) (by simpa using h5)
        (by simpa using h6) (by simpa using h7) (by simpa using h8)
        (by omega : r729 / 81 < 9)
      have hn := lookupNode81_valid hsel (r81 := r729 % 81) (by omega) (by omega)
      rw [show base + 81 * (r729 / 81) + r729 % 81 = base + r729 from by omega] at hn
      exact hn

lemma codeRev_self (J packed : ℕ) : codeRev J packed J = packed % 64 := by
  simp [codeRev]

lemma codeRev_pred_self {J : ℕ} (hJ : 1 ≤ J) (packed : ℕ) :
    codeRev J packed (J - 1) = (packed / 64) % 64 := by
  unfold codeRev
  rw [show J - (J - 1) = 1 from by omega, pow_one]

lemma codeRev_div64 {k b : ℕ} (hb : b ≤ k) (packed : ℕ) :
    codeRev (k + 1) packed b = codeRev k (packed / 64) b := by
  unfold codeRev
  rw [show k + 1 - b = (k - b) + 1 from by omega, pow_succ', Nat.div_div_eq_div_mul]

lemma le_minNat {c a b : ℕ} (ha : c ≤ a) (hb : c ≤ b) : c ≤ minNat a b := by
  unfold minNat; rw [bIf_eq_if]; split_ifs <;> assumption

lemma checkAgesCap_sound :
    ∀ k packed, checkAgesCap packed k = true → ∀ b ≤ k, codeRev k packed b ≤ 56
  | 0, packed, hok, b, hb => by
      have hb0 : b = 0 := by omega
      subst hb0
      unfold checkAgesCap at hok
      rw [codeRev_self]
      exact Nat.le_of_ble_eq_true hok
  | k + 1, packed, hok, b, hb => by
      unfold checkAgesCap at hok
      simp only [Bool.and_eq_true, Nat.ble_eq] at hok
      rcases eq_or_lt_of_le hb with rfl | hlt
      · rw [codeRev_self]; exact hok.1
      · rw [codeRev_div64 (by omega)]
        exact checkAgesCap_sound k (packed / 64) hok.2 b (by omega)

lemma le_unitMaxGainRev (D K : ℕ) :
    ∀ k packed, ∀ b ≤ k, codeRev k packed b ≠ 0 →
      codeRev k packed b + K * minNat D (b + 1) ≤ unitMaxGainRev D K k packed
  | 0, packed, b, hb, hne => by
      have hb0 : b = 0 := by omega
      subst hb0
      unfold unitMaxGainRev
      rw [codeRev_self] at hne ⊢
      rw [bIf_eq_if, if_neg (by simp [Nat.beq_eq, hne])]
  | k + 1, packed, b, hb, hne => by
      unfold unitMaxGainRev
      rcases eq_or_lt_of_le hb with rfl | hlt
      · rw [codeRev_self] at hne ⊢
        refine le_trans ?_ (le_natMax_left _ _)
        rw [bIf_eq_if, if_neg (by simp [Nat.beq_eq, hne])]
      · rw [codeRev_div64 (by omega)] at hne ⊢
        exact le_trans (le_unitMaxGainRev D K k (packed / 64) b (by omega) hne) (le_natMax_right _ _)

lemma checkQ1RevTail_sound :
    ∀ k srcRem dstRem, checkQ1RevTail k srcRem dstRem = true →
      ∀ b < k, codeRev k srcRem b ≠ 0 →
        1 ≤ codeRev k dstRem (b + 1) ∧ codeRev k srcRem b ≤ codeRev k dstRem (b + 1)
  | 0, _, _, _, _, hb, _ => by omega
  | k + 1, srcRem, dstRem, hok, b, hb, hne => by
      unfold checkQ1RevTail at hok
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at hok
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hb) with rfl | hlt
      · rw [codeRev_div64 le_rfl, codeRev_self] at hne ⊢
        rw [codeRev_self]
        rcases hok.1 with h0 | hle
        · exact absurd h0 hne
        · exact ⟨by omega, hle⟩
      · rw [codeRev_div64 (k := k) (b := b) (by omega)] at hne
        rw [codeRev_div64 (k := k) (b := b) (by omega),
            codeRev_div64 (k := k) (b := b + 1) (by omega)]
        exact checkQ1RevTail_sound k (srcRem / 64) (dstRem / 64) hok.2 b hlt hne

lemma checkQ1Rev_sound {J src dst : ℕ} (hJ : 1 ≤ J) (hok : checkQ1Rev J src dst = true)
    {b : ℕ} (hb : b ≤ J) (hne : codeRev J src b ≠ 0) :
    1 ≤ codeRev J dst (min J (b + 1)) ∧ codeRev J src b ≤ codeRev J dst (min J (b + 1)) := by
  unfold checkQ1Rev at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at hok
  rcases hok with ⟨⟨hJ_ok, hJm1_ok⟩, htail⟩
  by_cases hbJ : b = J
  · subst hbJ
    rw [Nat.min_eq_left (by omega)]
    rw [codeRev_self] at hne
    rw [codeRev_self, codeRev_self]
    rcases hJ_ok with h0 | hle
    · exact absurd h0 hne
    · exact ⟨by omega, hle⟩
  · by_cases hbJm1 : b = J - 1
    · subst hbJm1
      rw [show min J (J - 1 + 1) = J from by omega]
      rw [codeRev_pred_self hJ] at hne
      rw [codeRev_pred_self hJ, codeRev_self]
      rcases hJm1_ok with h0 | hle
      · exact absurd h0 hne
      · exact ⟨by omega, hle⟩
    · obtain ⟨k, hk⟩ : ∃ k, J = k + 1 := ⟨J - 1, by omega⟩
      subst hk
      have hbk : b < k := by omega
      rw [show min (k + 1) (b + 1) = b + 1 from by omega]
      rw [codeRev_div64 (k := k) (b := b) (by omega)] at hne
      rw [codeRev_div64 (k := k) (b := b) (by omega),
          codeRev_div64 (k := k) (b := b + 1) (by omega)]
      simp only [Nat.add_sub_cancel] at htail
      exact checkQ1RevTail_sound k (src / 64) (dst / 64) htail b hbk hne

lemma checkHighHRevTail_sound (qCost : ℕ) :
    ∀ k srcRem dstRem, checkHighHRevTail qCost k srcRem dstRem = true →
      ∀ b < k, codeRev k srcRem b ≠ 0 →
        1 ≤ codeRev k dstRem (b + 1) ∧ codeRev k srcRem b ≤ codeRev k dstRem (b + 1) + qCost
  | 0, _, _, _, _, hb, _ => by omega
  | k + 1, srcRem, dstRem, hok, b, hb, hne => by
      unfold checkHighHRevTail at hok
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at hok
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hb) with rfl | hlt
      · rw [codeRev_div64 le_rfl, codeRev_self] at hne ⊢
        rw [codeRev_self]
        rcases hok.1 with h0 | ⟨hdc1, hle⟩
        · exact absurd h0 hne
        · exact ⟨hdc1, hle⟩
      · rw [codeRev_div64 (k := k) (b := b) (by omega)] at hne
        rw [codeRev_div64 (k := k) (b := b) (by omega),
            codeRev_div64 (k := k) (b := b + 1) (by omega)]
        exact checkHighHRevTail_sound qCost k (srcRem / 64) (dstRem / 64) hok.2 b hlt hne

lemma checkHighHRev_sound {D J K qCost src dst : ℕ} (hJ : 1 ≤ J)
    (hok : checkHighHRev D J K qCost src dst = true)
    {b : ℕ} (hb : b ≤ J) (hne : codeRev J src b ≠ 0) :
    (J ≤ b + 1 → 1 ≤ codeRev J dst J ∧ codeRev J src b + D * K ≤ codeRev J dst J + qCost) ∧
    (b + 1 < J → 1 ≤ codeRev J dst (b + 1) ∧ codeRev J src b ≤ codeRev J dst (b + 1) + qCost) := by
  unfold checkHighHRev at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at hok
  rcases hok with ⟨hJ_ok, htail⟩
  constructor
  · intro hge
    have hsc_le : codeRev J src b ≤ natMax (src % 64) ((src / 64) % 64) := by
      rcases (show b = J ∨ b = J - 1 by omega) with rfl | rfl
      · rw [codeRev_self]; exact le_natMax_left _ _
      · rw [codeRev_pred_self hJ]; exact le_natMax_right _ _
    have hmax_pos : 0 < natMax (src % 64) ((src / 64) % 64) := by omega
    rcases hJ_ok with h0 | ⟨hdc1, hle⟩
    · omega
    · rw [codeRev_self]
      exact ⟨hdc1, by omega⟩
  · intro hlt
    obtain ⟨k, hk⟩ : ∃ k, J = k + 1 := ⟨J - 1, by omega⟩
    subst hk
    rw [codeRev_div64 (k := k) (b := b) (by omega)] at hne
    rw [codeRev_div64 (k := k) (b := b) (by omega),
        codeRev_div64 (k := k) (b := b + 1) (by omega)]
    simp only [Nat.add_sub_cancel] at htail
    exact checkHighHRevTail_sound qCost k (src / 64) (dst / 64) htail b (by omega) hne

lemma allowLagBool_eq_isAllowedLag {D H y zf lag : ℕ}
    (hD : D ≤ 8) (hH : H ≤ 2)
    (hzf : h₃ y ≤ H → zf ≡ zBase y [MOD 3 ^ (D + H - h₃ y)]) :
    allowLagBool D H (h₃ y) zf lag = isAllowedLag D H y lag := by
  unfold allowLagBool isAllowedLag isCertifiedPassKey
  dsimp only []
  by_cases h1 : h₃ y ≤ lag
  · by_cases h2 : lag + 1 ≤ h₃ y + D
    · by_cases h3 : h₃ y + 1 ≤ lag
      · by_cases h4 : h₃ y ≤ H
        · have hh2 : h₃ y ≤ 2 := le_trans h4 hH
          have ht1 : 1 ≤ lag - h₃ y := by omega
          have ht7 : lag - h₃ y ≤ 7 := by omega
          have hmod_lt : zBase y % 3 ^ (lag - h₃ y + 1) + 1 ≤ 3 ^ (lag - h₃ y + 1) :=
            Nat.succ_le_of_lt (Nat.mod_lt _ (Nat.pow_pos (by norm_num)))
          have hexp : lag - h₃ y + 1 ≤ D + H - h₃ y := by omega
          have hdvd : 3 ^ (lag - h₃ y + 1) ∣ 3 ^ (D + H - h₃ y) := Nat.pow_dvd_pow 3 hexp
          have hzf_eq : zf % 3 ^ (lag - h₃ y + 1) = zBase y % 3 ^ (lag - h₃ y + 1) :=
            Nat.ModEq.of_dvd hdvd (hzf h4)
          rw [hzf_eq]
          simp [Nat.ble_eq.mpr h1, Nat.ble_eq.mpr h2, Nat.ble_eq.mpr h3, Nat.ble_eq.mpr h4,
            Nat.ble_eq.mpr hh2, Nat.ble_eq.mpr ht1, Nat.ble_eq.mpr ht7, Nat.ble_eq.mpr hmod_lt]
        · have hb4 : Nat.ble (h₃ y) H = false := ble_eq_false_of_gt (by omega)
          simp [hb4]
      · have hb3 : Nat.ble (h₃ y + 1) lag = false := ble_eq_false_of_gt (by omega)
        simp [hb3]
    · have hb2 : Nat.ble (lag + 1) (h₃ y + D) = false := ble_eq_false_of_gt (by omega)
      simp [hb2]
  · have hb1 : Nat.ble (h₃ y) lag = false := ble_eq_false_of_gt (by omega)
    simp [hb1]

lemma countAllowedBelow_succ (D H h zf b : ℕ) :
    countAllowedBelow D H h zf (b + 1) =
      bIf (allowLagBool D H h zf b) 1 0 + countAllowedBelow D H h zf b := rfl

lemma countAllowedBelow_eq_card (D H h zf : ℕ) :
    ∀ B, countAllowedBelow D H h zf B =
      ((Finset.range B).filter (fun lag => allowLagBool D H h zf lag = true)).card
  | 0 => by simp [countAllowedBelow]
  | B + 1 => by
      rw [countAllowedBelow_succ, countAllowedBelow_eq_card D H h zf B, bIf_eq_if]
      have hr : Finset.range (B + 1) = insert B (Finset.range B) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert]; omega
      rw [hr, Finset.filter_insert]
      split_ifs with hok
      · rw [Finset.card_insert_of_notMem (by simp), add_comm]
      · simp

lemma countAllowedFrom_eq_card (D H h zf : ℕ) :
    ∀ len start, countAllowedFrom D H h zf start len =
      ((Finset.Ico start (start + len)).filter (fun lag => allowLagBool D H h zf lag = true)).card
  | 0, start => by simp [countAllowedFrom]
  | len + 1, start => by
      unfold countAllowedFrom
      rw [countAllowedFrom_eq_card D H h zf len (start + 1), bIf_eq_if]
      have hIco : Finset.Ico start (start + (len + 1)) =
          insert start (Finset.Ico (start + 1) (start + 1 + len)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.filter_insert]
      split_ifs with hok
      · rw [Finset.card_insert_of_notMem (by simp), add_comm]
      · simp

lemma checkSinglePassRevTail_sound (D H K h zf qCost : ℕ) :
    ∀ k srcRem dstRem maxLhs,
      checkSinglePassRevTail D H K h zf qCost k srcRem dstRem
        (countAllowedBelow D H h zf k) maxLhs = true →
      (∀ b < k, codeRev k srcRem b ≠ 0 →
        1 ≤ codeRev k dstRem (b + 1) ∧
        codeRev k srcRem b ≤ codeRev k dstRem (b + 1) + qCost) ∧
      (∀ lag < k, allowLagBool D H h zf lag = true →
        (maxLhs ≠ 0 →
          1 ≤ codeRev k dstRem lag ∧
          maxLhs ≤ codeRev k dstRem lag + K * countAllowedBelow D H h zf lag + qCost) ∧
        (∀ b < k, lag < b + 1 → codeRev k srcRem b ≠ 0 →
          1 ≤ codeRev k dstRem lag ∧
          codeRev k srcRem b + K * countAllowedBelow D H h zf (b + 1) ≤
            codeRev k dstRem lag + K * countAllowedBelow D H h zf lag + qCost))
  | 0, _, _, _, _ => ⟨fun _ hb => by omega, fun _ hl => by omega⟩
  | k + 1, srcRem, dstRem, maxLhs, hok => by
      unfold checkSinglePassRevTail at hok
      dsimp only [] at hok
      set srcNext := srcRem / 64
      set sc := srcNext % 64
      set dcB := dstRem % 64
      set curPref := countAllowedBelow D H h zf (k + 1)
      set maxLhs' := bIf (Nat.beq sc 0) maxLhs (natMax maxLhs (sc + K * curPref))
      set dstNext := dstRem / 64
      rw [bIf_eq_if] at hok
      split_ifs at hok with hokEmpty
      have hsc_eq : codeRev (k + 1) srcRem k = sc := by
        rw [codeRev_div64 le_rfl, codeRev_self]
      have hdcB_eq : codeRev (k + 1) dstRem (k + 1) = dcB := codeRev_self (k + 1) dstRem
      have hmax_le1 : maxLhs ≤ maxLhs' := by
        dsimp [maxLhs']; rw [bIf_eq_if]; split_ifs
        · exact le_rfl
        · exact le_natMax_left _ _
      have hmax_le2 : sc ≠ 0 → sc + K * curPref ≤ maxLhs' := by
        intro hne
        dsimp [maxLhs']
        rw [bIf_eq_if, if_neg (by simp [Nat.beq_eq, hne])]
        exact le_natMax_right _ _
      have hrec :
          (allowLagBool D H h zf k = true → maxLhs' ≠ 0 →
            1 ≤ dstNext % 64 ∧ maxLhs' ≤ dstNext % 64 + K * countAllowedBelow D H h zf k + qCost) ∧
          checkSinglePassRevTail D H K h zf qCost k srcNext dstNext
            (countAllowedBelow D H h zf k) maxLhs' = true := by
        rw [bIf_eq_if] at hok
        by_cases hal : allowLagBool D H h zf k = true
        · rw [if_pos hal] at hok
          simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at hok
          have hpref_sub : curPref - 1 = countAllowedBelow D H h zf k := by
            dsimp [curPref]; rw [countAllowedBelow_succ, bIf_eq_if, if_pos hal]; omega
          rw [hpref_sub] at hok
          refine ⟨fun _ hne => ?_, hok.2⟩
          rcases hok.1 with h0 | ⟨h1, h2⟩
          · exact absurd h0 hne
          · exact ⟨h1, h2⟩
        · rw [if_neg hal] at hok
          have hpref_eq : curPref = countAllowedBelow D H h zf k := by
            dsimp [curPref]; rw [countAllowedBelow_succ, bIf_eq_if, if_neg hal, zero_add]
          rw [hpref_eq] at hok
          exact ⟨fun ht => absurd ht hal, hok⟩
      obtain ⟨ih_emp, ih_lag⟩ :=
        checkSinglePassRevTail_sound D H K h zf qCost k srcNext dstNext maxLhs' hrec.2
      constructor
      · intro b hb hne
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hb) with rfl | hlt
        · rw [hsc_eq] at hne ⊢
          rw [hdcB_eq]
          simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hokEmpty
          rcases hokEmpty with h0 | ⟨h1, h2⟩
          · exact absurd h0 hne
          · exact ⟨h1, h2⟩
        · rw [codeRev_div64 (k := k) (b := b) (by omega)] at hne
          rw [codeRev_div64 (k := k) (b := b) (by omega),
              codeRev_div64 (k := k) (b := b + 1) (by omega)]
          exact ih_emp b hlt hne
      · intro lag hlag hal
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlag) with hlag_eq | hlag_lt
        · subst lag
          have hdclag : codeRev (k + 1) dstRem k = dstNext % 64 := by
            rw [codeRev_div64 le_rfl, codeRev_self]
          rw [hdclag]
          constructor
          · intro hm_ne
            have hm'_ne : maxLhs' ≠ 0 := by omega
            obtain ⟨h1, h2⟩ := hrec.1 hal hm'_ne
            exact ⟨h1, le_trans hmax_le1 h2⟩
          · intro b hb hlt_b hne
            have hbk : b = k := by omega
            subst hbk
            rw [hsc_eq] at hne ⊢
            have hsc_le := hmax_le2 hne
            have hm'_ne : maxLhs' ≠ 0 := by omega
            obtain ⟨h1, h2⟩ := hrec.1 hal hm'_ne
            exact ⟨h1, le_trans hsc_le h2⟩
        · rw [codeRev_div64 (k := k) (b := lag) (by omega)]
          obtain ⟨ih_m, ih_b⟩ := ih_lag lag hlag_lt hal
          constructor
          · intro hm_ne
            have hm'_ne : maxLhs' ≠ 0 := by omega
            obtain ⟨h1, h2⟩ := ih_m hm'_ne
            exact ⟨h1, le_trans hmax_le1 h2⟩
          · intro b hb hlt_b hne
            rcases eq_or_lt_of_le (Nat.le_of_lt_succ hb) with rfl | hb_lt
            · rw [hsc_eq] at hne ⊢
              have hsc_le := hmax_le2 hne
              have hm'_ne : maxLhs' ≠ 0 := by omega
              obtain ⟨h1, h2⟩ := ih_m hm'_ne
              exact ⟨h1, le_trans hsc_le h2⟩
            · rw [codeRev_div64 (k := k) (b := b) (by omega)] at hne ⊢
              exact ih_b b hb_lt hlt_b hne

lemma checkSinglePassRev_sound {D H J K h zf qCost src dst : ℕ} (hJ : 1 ≤ J)
    (hok : checkSinglePassRev D H J K h zf qCost src dst = true)
    {b : ℕ} (hb : b ≤ J) (hne : codeRev J src b ≠ 0) :
    let B := min J (b + 1)
    let extrasB := if B = J then countAllowedFrom D H h zf J (D - 1) else 0
    (1 ≤ codeRev J dst B ∧ codeRev J src b + K * extrasB ≤ codeRev J dst B + qCost) ∧
    (∀ lag < B, allowLagBool D H h zf lag = true →
      1 ≤ codeRev J dst lag ∧
      codeRev J src b + K * (countAllowedBelow D H h zf B + extrasB) ≤
        codeRev J dst lag + K * countAllowedBelow D H h zf lag + qCost) := by
  obtain ⟨k, rfl⟩ : ∃ k, J = k + 1 := ⟨J - 1, by omega⟩
  unfold checkSinglePassRev at hok
  simp only [Nat.add_sub_cancel] at hok
  dsimp only [] at hok ⊢
  set cntLtJ := countAllowedBelow D H h zf (k + 1)
  set extrasJ := countAllowedFrom D H h zf (k + 1) (D - 1)
  set src1 := src / 64
  set scJ := natMax (src % 64) (src1 % 64)
  set dcJ := dst % 64
  set maxLhs1 := bIf (Nat.beq scJ 0) 0 (scJ + K * (cntLtJ + extrasJ))
  set dst1 := dst / 64
  rw [bIf_eq_if] at hok
  split_ifs at hok with hokEmptyJ
  have hrec :
      (allowLagBool D H h zf k = true → maxLhs1 ≠ 0 →
        1 ≤ dst1 % 64 ∧ maxLhs1 ≤ dst1 % 64 + K * countAllowedBelow D H h zf k + qCost) ∧
      checkSinglePassRevTail D H K h zf qCost k src1 dst1
        (countAllowedBelow D H h zf k) maxLhs1 = true := by
    rw [bIf_eq_if] at hok
    by_cases hal : allowLagBool D H h zf k = true
    · rw [if_pos hal] at hok
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at hok
      have hsub : cntLtJ - 1 = countAllowedBelow D H h zf k := by
        dsimp [cntLtJ]; rw [countAllowedBelow_succ, bIf_eq_if, if_pos hal]; omega
      rw [hsub] at hok
      refine ⟨fun _ hne1 => ?_, hok.2⟩
      rcases hok.1 with h0 | ⟨h1, h2⟩
      · exact absurd h0 hne1
      · exact ⟨h1, h2⟩
    · rw [if_neg hal] at hok
      have heq : cntLtJ = countAllowedBelow D H h zf k := by
        dsimp [cntLtJ]; rw [countAllowedBelow_succ, bIf_eq_if, if_neg hal, zero_add]
      rw [heq] at hok
      exact ⟨fun ht => absurd ht hal, hok⟩
  obtain ⟨ih_emp, ih_lag⟩ :=
    checkSinglePassRevTail_sound D H K h zf qCost k src1 dst1 maxLhs1 hrec.2
  by_cases hb_top : k ≤ b
  · have hB_eq : min (k + 1) (b + 1) = k + 1 := by omega
    rw [hB_eq, if_pos rfl]
    have hsc_le : codeRev (k + 1) src b ≤ scJ := by
      rcases (show b = k + 1 ∨ b = k by omega) with rfl | rfl
      · rw [codeRev_self]; exact le_natMax_left _ _
      · rw [codeRev_div64 le_rfl, codeRev_self]; exact le_natMax_right _ _
    have hscJ_ne : scJ ≠ 0 := by omega
    have hmax1_eq : maxLhs1 = scJ + K * (cntLtJ + extrasJ) := by
      dsimp [maxLhs1]; rw [bIf_eq_if, if_neg (by simp [Nat.beq_eq, hscJ_ne])]
    have hm1_ne : maxLhs1 ≠ 0 := by omega
    constructor
    · simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hokEmptyJ
      rcases hokEmptyJ with h0 | ⟨h1, h2⟩
      · exact absurd h0 hscJ_ne
      · rw [codeRev_self]; exact ⟨h1, by omega⟩
    · intro lag hlag hal
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlag) with hlag_eq | hlag_lt
      · subst lag
        have hdclag : codeRev (k + 1) dst k = dst1 % 64 := by
          rw [codeRev_div64 le_rfl, codeRev_self]
        rw [hdclag]
        obtain ⟨h1, h2⟩ := hrec.1 hal hm1_ne
        refine ⟨h1, ?_⟩
        calc codeRev (k + 1) src b + K * (countAllowedBelow D H h zf (k + 1) + extrasJ)
            ≤ scJ + K * (cntLtJ + extrasJ) := Nat.add_le_add_right hsc_le _
          _ = maxLhs1 := hmax1_eq.symm
          _ ≤ dst1 % 64 + K * countAllowedBelow D H h zf k + qCost := h2
      · have hdclag : codeRev (k + 1) dst lag = codeRev k dst1 lag :=
          codeRev_div64 (k := k) (b := lag) (by omega) dst
        rw [hdclag]
        obtain ⟨h1, h2⟩ := (ih_lag lag hlag_lt hal).1 hm1_ne
        refine ⟨h1, ?_⟩
        calc codeRev (k + 1) src b + K * (countAllowedBelow D H h zf (k + 1) + extrasJ)
            ≤ scJ + K * (cntLtJ + extrasJ) := Nat.add_le_add_right hsc_le _
          _ = maxLhs1 := hmax1_eq.symm
          _ ≤ codeRev k dst1 lag + K * countAllowedBelow D H h zf lag + qCost := h2
  · have hbk : b < k := by omega
    have hB_eq : min (k + 1) (b + 1) = b + 1 := by omega
    have hB_ne : b + 1 ≠ k + 1 := by omega
    rw [hB_eq, if_neg hB_ne, add_zero, Nat.mul_zero, add_zero]
    rw [codeRev_div64 (k := k) (b := b) (by omega)] at hne
    rw [codeRev_div64 (k := k) (b := b) (by omega)]
    constructor
    · rw [codeRev_div64 (k := k) (b := b + 1) (by omega)]
      exact ih_emp b hbk hne
    · intro lag hlag hal
      rw [codeRev_div64 (k := k) (b := lag) (by omega)]
      exact (ih_lag lag (by omega) hal).2 b hbk hlag hne

/-! ### Parameterized Multi-Lag Unit Checker (`q = 1` + Early-Exit `q ≥ 2` Chain) -/

lemma checkOneUnitGen_unpack {D H J K modX modY inv2_1 : ℕ} {invGe2 : List (ℕ × ℕ)}
    {lookup : ℕ → ℕ} {x src : ℕ}
    (h : checkOneUnitGen D H J K modX modY inv2_1 invGe2 lookup x src = true) :
    53 ≤ codeRev J src 1 ∧
    53 - D * K ≤ src % 64 ∧
    checkAgesCap src J = true ∧
    checkQ1Rev J src (lookup (((3 * x + 1) * inv2_1) % modY % modX)) = true ∧
    checkQsGe2 D H J K modX modY lookup src (3 * x + 1) (unitMaxGainRev D K J src) 2 invGe2 = true := by
  unfold checkOneUnitGen at h
  dsimp only [] at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩
  exact ⟨h1, h2, h3, h4, h5⟩

/-! ### Schedule Column-Cardinality Lemmas & General Telescoping Theorem -/

lemma lag_image_card_eq {S : Finset ℕ} {j : ℕ} (hle : ∀ p ∈ S, p ≤ j) :
    (S.image (fun p => j - p)).card = S.card := by
  apply Finset.card_image_of_injOn
  intro p₁ hp₁ p₂ hp₂ heq
  dsimp only [] at heq
  have h1 := hle p₁ hp₁
  have h2 := hle p₂ hp₂
  omega

lemma sel_card_le_D {D H y j : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p ≤ j ∧ isAllowedLag D H y (j - p) = true) :
    S.card ≤ D := by
  rw [← lag_image_card_eq (fun p hp => (hS p hp).1)]
  have hsub : S.image (fun p => j - p) ⊆ Finset.Ico (h₃ y) (h₃ y + D) := by
    intro lag hlag
    rw [Finset.mem_image] at hlag
    obtain ⟨p, hp, rfl⟩ := hlag
    have hal := (hS p hp).2
    unfold isAllowedLag at hal
    simp only [Bool.and_eq_true, Nat.ble_eq] at hal
    exact Finset.mem_Ico.mpr ⟨hal.1.1, by omega⟩
  exact le_trans (Finset.card_le_card hsub) (by simp)

lemma sel_card_le_minNat {D H J y k b : ℕ} {S : Finset ℕ}
    (hDJ : D ≤ J)
    (hS : ∀ p ∈ S, p ≤ k + 1 ∧ isAllowedLag D H y (k + 1 - p) = true)
    (hage : b < J → ∀ p ∈ S, k < p + b) :
    S.card ≤ minNat D (b + 1) := by
  apply le_minNat (sel_card_le_D hS)
  by_cases hlt : b < J
  · rw [← lag_image_card_eq (fun p hp => (hS p hp).1)]
    have hsub : S.image (fun p => k + 1 - p) ⊆ Finset.range (b + 1) := by
      intro lag hlag
      rw [Finset.mem_image] at hlag
      obtain ⟨p, hp, rfl⟩ := hlag
      have hk_lt := hage hlt p hp
      exact Finset.mem_range.mpr (by omega)
    exact le_trans (Finset.card_le_card hsub) (by simp)
  · exact le_trans (sel_card_le_D hS) (by omega)

lemma countAllowedBelow_split {D H h zf a B : ℕ} (haB : a ≤ B) :
    ((Finset.Ico a B).filter (fun lag => allowLagBool D H h zf lag = true)).card +
      countAllowedBelow D H h zf a = countAllowedBelow D H h zf B := by
  rw [countAllowedBelow_eq_card, countAllowedBelow_eq_card]
  have hunion : Finset.Ico a B ∪ Finset.range a = Finset.range B := by
    ext x; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_range]; omega
  have hdisj : Disjoint ((Finset.Ico a B).filter (fun lag => allowLagBool D H h zf lag = true))
      ((Finset.range a).filter (fun lag => allowLagBool D H h zf lag = true)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hx1 hx2
    omega
  rw [← Finset.card_union_of_disjoint hdisj, ← Finset.filter_union, hunion]

lemma modY_step_eq {J m k q0 inv2q : ℕ} (hJ : 1 ≤ J)
    (hq : q m (k + 1) = q0)
    (hinv : (2 ^ q0 * inv2q) % (3 ^ J) = 1) :
    ((3 * (r m k % 3 ^ (J - 1)) + 1) * inv2q) % (3 ^ J) = r m (k + 1) % (3 ^ J) := by
  have hpow : 3 ^ J = 3 * 3 ^ (J - 1) := by
    conv_lhs => rw [show J = (J - 1) + 1 from by omega, pow_succ']
  have hlt_mod : 3 * (r m k % 3 ^ (J - 1)) < 3 * 3 ^ (J - 1) :=
    Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (Nat.pow_pos (by norm_num))) (by norm_num)
  have h3mod : (3 * (r m k % 3 ^ (J - 1))) % (3 ^ J) = (3 * r m k) % (3 ^ J) := by
    rw [hpow, Nat.mul_mod_mul_left, Nat.mod_mod, ← Nat.mul_mod_mul_left]
  have h3add1 : 3 * (r m k % 3 ^ (J - 1)) + 1 ≡ 3 * r m k + 1 [MOD 3 ^ J] :=
    Nat.ModEq.add_right 1 h3mod
  have hstep := Collatz.FourLagCoverage.two_pow_q_succ_mul_r_succ m k
  rw [hq] at hstep
  calc ((3 * (r m k % 3 ^ (J - 1)) + 1) * inv2q) % (3 ^ J)
      = ((3 * r m k + 1) * inv2q) % (3 ^ J) := Nat.ModEq.mul_right inv2q h3add1
    _ = ((2 ^ q0 * r m (k + 1)) * inv2q) % (3 ^ J) := by rw [hstep]
    _ = ((2 ^ q0 * inv2q) * r m (k + 1)) % (3 ^ J) := by ring_nf
    _ = (((2 ^ q0 * inv2q) % (3 ^ J)) * (r m (k + 1) % (3 ^ J))) % (3 ^ J) := Nat.mul_mod _ _ _
    _ = (1 * (r m (k + 1) % (3 ^ J))) % (3 ^ J) := by rw [hinv]
    _ = r m (k + 1) % (3 ^ J) := by rw [one_mul, Nat.mod_mod]

lemma unit_mod3_ne_zero {J m k : ℕ} (hJ : 2 ≤ J) (hk : 1 ≤ k) :
    (r m k % 3 ^ (J - 1)) % 3 ≠ 0 := by
  have hrm3 : r m k % 3 ≠ 0 := Collatz.FourLagCoverage.r_mod_three_ne_zero m hk
  have hdvd3 : 3 ∣ 3 ^ (J - 1) :=
    dvd_trans (by simp) (Nat.pow_dvd_pow 3 (by omega : 1 ≤ J - 1))
  rwa [Nat.mod_mod_of_dvd _ hdvd3]

lemma checkQsGe2_step_sound
    {D H K : ℕ} (hD2 : 2 ≤ D) (hD8 : D ≤ 8) (hH2 : H ≤ 2) (hDK : D * K ≤ 52)
    (lookup : ℕ → ℕ)
    (hfloor_all : ∀ u < 3 ^ (D + H - 1), u % 3 ≠ 0 → 53 - D * K ≤ lookup u % 64)
    {m N : ℕ} {sel : ℕ → Finset ℕ} (hsel : IsOrderedLagSchedule D H m N sel)
    {k b : ℕ} (_hk1 : 1 ≤ k) (hkN : k < N)
    (hbJ : b ≤ D + H)
    (hcode_ne : codeRev (D + H) (lookup (r m k % 3 ^ (D + H - 1))) b ≠ 0)
    (hage : b < D + H → ∀ j'' ∈ Finset.Icc (k + 1) N, ∀ p ∈ sel j'', k < p + b) :
    let J := D + H
    let modX := 3 ^ (J - 1)
    let modY := 3 ^ J
    let x := r m k % modX
    let src := lookup x
    let umg := unitMaxGainRev D K J src
    ∀ (invList : List (ℕ × ℕ)) (qStart : ℕ),
      2 ≤ qStart →
      qStart ≤ q m (k + 1) →
      ValidInvChain modY qStart invList →
      checkQsGe2 D H J K modX modY lookup src (3 * x + 1) umg qStart invList = true →
      ∃ b' ≤ J,
        1 ≤ codeRev J (lookup (r m (k + 1) % modX)) b' ∧
        (b' < J → ∀ j'' ∈ Finset.Icc (k + 2) N, ∀ p ∈ sel j'', k + 1 < p + b') ∧
        codeRev J src b + K * (sel (k + 1)).card ≤
          codeRev J (lookup (r m (k + 1) % modX)) b' + (K + 1) * (q m (k + 1) - 1) := by
  dsimp only []
  set J := D + H
  set modX := 3 ^ (J - 1)
  set modY := 3 ^ J
  set x := r m k % modX
  set src := lookup x
  set umg := unitMaxGainRev D K J src
  set yTrue := r m (k + 1)
  set yx := yTrue % modX
  have hJ2 : 2 ≤ J := by omega
  have hJ1 : 1 ≤ J := by omega
  have hDJ : D ≤ J := by omega
  have hyx_lt : yx < modX := Nat.mod_lt _ (Nat.pow_pos (by norm_num))
  have hyx_mod3 : yx % 3 ≠ 0 := unit_mod3_ne_zero hJ2 (by omega)
  have hfloor_yx : 53 - D * K ≤ codeRev J (lookup yx) J := by
    rw [codeRev_self]
    exact hfloor_all yx hyx_lt hyx_mod3
  have hcodeJ_pos : 1 ≤ codeRev J (lookup yx) J := by omega
  have hk1_mem : k + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hS_prop : ∀ p ∈ sel (k + 1), p ≤ k + 1 ∧ isAllowedLag D H yTrue (k + 1 - p) = true :=
    fun p hp => ⟨(hsel.2.1 (k + 1) hk1_mem p hp).2.1, (hsel.2.1 (k + 1) hk1_mem p hp).2.2⟩
  have hage_here : b < J → ∀ p ∈ sel (k + 1), k < p + b :=
    fun hlt p hp => hage hlt (k + 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) p hp
  have hcard_min : (sel (k + 1)).card ≤ minNat D (b + 1) :=
    sel_card_le_minNat hDJ hS_prop hage_here
  have humg_bound : codeRev J src b + K * (sel (k + 1)).card ≤ umg := by
    calc codeRev J src b + K * (sel (k + 1)).card
        ≤ codeRev J src b + K * minNat D (b + 1) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left K hcard_min) _
      _ ≤ umg := le_unitMaxGainRev D K J src b hbJ hcode_ne
  intro invList
  induction invList with
  | nil =>
      intro qStart _ hq_ge _ hchk
      unfold checkQsGe2 at hchk
      rw [Nat.ble_eq] at hchk
      have hcost_le : (K + 1) * (qStart - 1) ≤ (K + 1) * (q m (k + 1) - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      exact ⟨J, le_rfl, hcodeJ_pos, fun hlt => by omega, by omega⟩
  | cons hd rest ih =>
      rcases hd with ⟨q0, inv2q⟩
      intro qStart hqS2 hq_ge hchain hchk
      rcases hchain with ⟨rfl, hinv, hchain_rest⟩
      unfold checkQsGe2 at hchk
      rw [bIf_eq_if] at hchk
      split_ifs at hchk with hearly
      · rw [Nat.ble_eq] at hearly
        have hcost_le : (K + 1) * (q0 - 1) ≤ (K + 1) * (q m (k + 1) - 1) :=
          Nat.mul_le_mul_left _ (by omega)
        exact ⟨J, le_rfl, hcodeJ_pos, fun hlt => by omega, by omega⟩
      · simp only [Bool.and_eq_true] at hchk
        rcases hchk with ⟨hokQ, hrest⟩
        rcases eq_or_lt_of_le hq_ge with hq_eq | hq_gt
        · have hq_true : q m (k + 1) = q0 := hq_eq.symm
          have hy_eq : ((3 * x + 1) * inv2q) % modY = yTrue % modY :=
            modY_step_eq hJ1 hq_true hinv
          set y := ((3 * x + 1) * inv2q) % modY
          have hy_modX : y % modX = yx := by
            change y % 3 ^ (J - 1) = yTrue % 3 ^ (J - 1)
            rw [hy_eq]
            exact Nat.mod_mod_of_dvd yTrue (Nat.pow_dvd_pow 3 (by omega : J - 1 ≤ J))
          rw [hy_modX, ← hq_true] at hokQ
          set dst := lookup yx
          set qCost := (K + 1) * (q m (k + 1) - 1)
          rw [bIf_eq_if] at hokQ
          split_ifs at hokQ with hfast
          · rw [Nat.ble_eq, ← codeRev_self J dst] at hfast
            exact ⟨J, le_rfl, hcodeJ_pos, fun hlt => by omega, le_trans humg_bound hfast⟩
          · set hs := split3Cap (y + 1) J
            set h := hs.1
            set s := hs.2
            have hy_modEq : y ≡ yTrue [MOD 3 ^ J] := by
              change y % modY = yTrue % modY
              rw [Nat.mod_mod]
              exact hy_eq
            rw [bIf_eq_if] at hokQ
            split_ifs at hokQ with hhigh
            · rw [Nat.ble_eq] at hhigh
              have h_le_J : h ≤ J := split3Cap_le J (y + 1)
              have hh_eq_J : h = J := by omega
              have hdvd_y1 : 3 ^ J ∣ (y + 1) := ⟨s, by rw [← hh_eq_J]; exact split3Cap_spec J (y + 1)⟩
              have hdvd_yT1 : 3 ^ J ∣ (yTrue + 1) :=
                (Nat.ModEq.dvd_iff (hy_modEq.add_right 1) dvd_rfl).mp hdvd_y1
              have hhT_ge_J : J ≤ h₃ yTrue := by
                by_contra hlt_J
                have hle_succ : h₃ yTrue + 1 ≤ J := by omega
                exact Collatz.FourLagCoverage.not_pow_succ_padicValNat_dvd (p := 3) (n := yTrue + 1)
                  (by norm_num) (by omega) (dvd_trans (Nat.pow_dvd_pow 3 hle_succ) hdvd_yT1)
              obtain ⟨hge_snd, hlt_snd⟩ := checkHighHRev_sound hJ1 hokQ hbJ hcode_ne
              by_cases hb1J : J ≤ b + 1
              · obtain ⟨hdc1, hstep_hi⟩ := hge_snd hb1J
                have hcard_D : (sel (k + 1)).card ≤ D := sel_card_le_D hS_prop
                have hmul_D : K * (sel (k + 1)).card ≤ D * K := by
                  rw [mul_comm D K]; exact Nat.mul_le_mul_left K hcard_D
                exact ⟨J, le_rfl, hdc1, fun hlt => by omega, by omega⟩
              · obtain ⟨hdc1, hstep_lo⟩ := hlt_snd (by omega)
                have hS_emp : sel (k + 1) = ∅ := by
                  rw [Finset.eq_empty_iff_forall_notMem]
                  intro p hp
                  have hk_lt := hage_here (by omega) p hp
                  have hal := (hS_prop p hp).2
                  unfold isAllowedLag at hal
                  simp only [Bool.and_eq_true, Nat.ble_eq] at hal
                  have : h₃ yTrue ≤ k + 1 - p := hal.1.1
                  omega
                refine ⟨b + 1, by omega, hdc1, ?_, ?_⟩
                · intro _ j'' hj'' p hp
                  obtain ⟨hj''_lo, hj''_hi⟩ := Finset.mem_Icc.mp hj''
                  have hk_lt := hage (by omega) j''
                    (Finset.mem_Icc.mpr ⟨by omega, hj''_hi⟩) p hp
                  omega
                · rw [hS_emp, Finset.card_empty, Nat.mul_zero, add_zero]
                  exact hstep_lo
            · rw [Nat.ble_eq] at hhigh
              have hh_lt_J : h < J := by omega
              have hs_mod3 : s % 3 ≠ 0 := split3Cap_not_dvd_of_lt J (y + 1) (by omega) hh_lt_J
              obtain ⟨hh3_y, hzB_y⟩ := split3Cap_sound (y := y) (cap := J) hs_mod3
              have hh3_y_lt : h₃ y < J := by rw [hh3_y]; exact hh_lt_J
              obtain ⟨hh_yT, hz_modEq⟩ :=
                Collatz.FourLagCoverage.h₃_and_zBase_eq_of_modEq hy_modEq hh3_y_lt
              have hhT_eq : h₃ yTrue = h := by rw [← hh_yT, hh3_y]
              set zf := bIf (Nat.ble h H) (s * (2 ^ h) - 1) 0
              have hzf_mod : h₃ yTrue ≤ H → zf ≡ zBase yTrue [MOD 3 ^ (D + H - h₃ yTrue)] := by
                intro hhH
                rw [hhT_eq] at hhH ⊢
                have hzf_eq : zf = zBase y := by
                  dsimp [zf]; rw [bIf_eq_if, if_pos (Nat.ble_eq.mpr hhH), hzB_y]
                have hh3_y_eq : h₃ y = h := hh3_y
                rw [hh3_y_eq] at hz_modEq
                rw [hzf_eq]
                exact hz_modEq
              have hal_eq : ∀ lag, allowLagBool D H h zf lag = isAllowedLag D H yTrue lag := by
                intro lag
                rw [← hhT_eq]
                exact allowLagBool_eq_isAllowedLag hD8 hH2 hzf_mod
              obtain ⟨hemp_sp, hlag_sp⟩ := checkSinglePassRev_sound hJ1 hokQ hbJ hcode_ne
              set B := min J (b + 1)
              set extrasB := if B = J then countAllowedFrom D H h zf J (D - 1) else 0
              by_cases hex_ltB : ∃ p₀ ∈ sel (k + 1), k + 1 - p₀ < B
              · obtain ⟨p₀, hp₀, hp₀_lt⟩ := hex_ltB
                have hne_S : (sel (k + 1)).Nonempty := ⟨p₀, hp₀⟩
                let pmax := (sel (k + 1)).max' hne_S
                have hpmax_mem : pmax ∈ sel (k + 1) := Finset.max'_mem _ hne_S
                have hp0_le_max : p₀ ≤ pmax := Finset.le_max' _ p₀ hp₀
                have hpmax_le : pmax ≤ k + 1 := (hS_prop pmax hpmax_mem).1
                let minLag := k + 1 - pmax
                have hminLag_lt_B : minLag < B := by dsimp [minLag]; omega
                have hminLag_lt_J : minLag < J := lt_of_lt_of_le hminLag_lt_B (Nat.min_le_left _ _)
                have hminLag_allow : allowLagBool D H h zf minLag = true := by
                  rw [hal_eq]; exact (hS_prop pmax hpmax_mem).2
                obtain ⟨hdc1, hsp_ineq⟩ := hlag_sp minLag hminLag_lt_B hminLag_allow
                have hcard_split :
                    (sel (k + 1)).card + countAllowedBelow D H h zf minLag ≤
                      countAllowedBelow D H h zf B + extrasB := by
                  rw [← lag_image_card_eq (fun p hp => (hS_prop p hp).1)]
                  by_cases hBJ : B = J
                  · have hsub_u : (sel (k + 1)).image (fun p => k + 1 - p) ⊆
                        ((Finset.Ico minLag J).filter (fun lag => allowLagBool D H h zf lag = true)) ∪
                        ((Finset.Ico J (J + (D - 1))).filter (fun lag => allowLagBool D H h zf lag = true)) := by
                      intro lag hlag
                      rw [Finset.mem_image] at hlag
                      obtain ⟨p, hp, rfl⟩ := hlag
                      have hp_le_max : p ≤ pmax := Finset.le_max' _ p hp
                      have hal_p : allowLagBool D H h zf (k + 1 - p) = true := by
                        rw [hal_eq]; exact (hS_prop p hp).2
                      have hlag_hi : k + 1 - p < J + (D - 1) := by
                        have hal_t := (hS_prop p hp).2
                        unfold isAllowedLag at hal_t
                        simp only [Bool.and_eq_true, Nat.ble_eq] at hal_t
                        rw [hhT_eq] at hal_t
                        omega
                      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter,
                        Finset.mem_Ico, Finset.mem_Ico]
                      by_cases hltJ : k + 1 - p < J
                      · left; exact ⟨⟨by dsimp [minLag]; omega, hltJ⟩, hal_p⟩
                      · right; exact ⟨⟨by omega, hlag_hi⟩, hal_p⟩
                    have hcard_u := le_trans (Finset.card_le_card hsub_u) (Finset.card_union_le _ _)
                    have hspl := countAllowedBelow_split (D := D) (H := H) (h := h) (zf := zf)
                      (by omega : minLag ≤ J)
                    have hfr := countAllowedFrom_eq_card D H h zf (D - 1) J
                    dsimp [extrasB]
                    rw [if_pos hBJ, hBJ]
                    omega
                  · have hB_lt_J : B < J := lt_of_le_of_ne (Nat.min_le_left _ _) hBJ
                    have hb_lt_J : b < J := by dsimp [B] at hB_lt_J; omega
                    have hB_eq : B = b + 1 := by dsimp [B] at hB_lt_J ⊢; omega
                    have hsub_i : (sel (k + 1)).image (fun p => k + 1 - p) ⊆
                        (Finset.Ico minLag B).filter (fun lag => allowLagBool D H h zf lag = true) := by
                      intro lag hlag
                      rw [Finset.mem_image] at hlag
                      obtain ⟨p, hp, rfl⟩ := hlag
                      have hp_le_max : p ≤ pmax := Finset.le_max' _ p hp
                      have hk_lt := hage_here hb_lt_J p hp
                      have hal_p : allowLagBool D H h zf (k + 1 - p) = true := by
                        rw [hal_eq]; exact (hS_prop p hp).2
                      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by dsimp [minLag]; omega, by omega⟩, hal_p⟩
                    have hcard_i := Finset.card_le_card hsub_i
                    have hspl := countAllowedBelow_split (D := D) (H := H) (h := h) (zf := zf)
                      (le_of_lt hminLag_lt_B)
                    dsimp [extrasB]
                    rw [if_neg hBJ]
                    omega
                refine ⟨minLag, le_of_lt hminLag_lt_J, hdc1, ?_, ?_⟩
                · intro _ j'' hj'' p'' hp''
                  obtain ⟨hj''_lo, hj''_hi⟩ := Finset.mem_Icc.mp hj''
                  have hj''_mem : j'' ∈ Finset.Icc 1 N :=
                    Finset.mem_Icc.mpr ⟨by omega, hj''_hi⟩
                  have hk1_lt_j'' : k + 1 < j'' := by omega
                  have hpmax_lt : pmax < p'' :=
                    hsel.2.2 (k + 1) hk1_mem j'' hj''_mem hk1_lt_j'' pmax hpmax_mem p'' hp''
                  dsimp [minLag]
                  omega
                · have hmul_K := Nat.mul_le_mul_left K hcard_split
                  rw [Nat.mul_add] at hmul_K
                  omega
              · simp only [not_exists, not_and, not_lt] at hex_ltB
                have hcard_ext : (sel (k + 1)).card ≤ extrasB := by
                  by_cases hBJ : B = J
                  · rw [← lag_image_card_eq (fun p hp => (hS_prop p hp).1)]
                    dsimp [extrasB]
                    rw [if_pos hBJ, countAllowedFrom_eq_card]
                    apply Finset.card_le_card
                    intro lag hlag
                    rw [Finset.mem_image] at hlag
                    obtain ⟨p, hp, rfl⟩ := hlag
                    have hgeB := hex_ltB p hp
                    rw [hBJ] at hgeB
                    have hal_p : allowLagBool D H h zf (k + 1 - p) = true := by
                      rw [hal_eq]; exact (hS_prop p hp).2
                    have hlag_hi : k + 1 - p < J + (D - 1) := by
                      have hal_t := (hS_prop p hp).2
                      unfold isAllowedLag at hal_t
                      simp only [Bool.and_eq_true, Nat.ble_eq] at hal_t
                      rw [hhT_eq] at hal_t
                      omega
                    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hgeB, hlag_hi⟩, hal_p⟩
                  · have hB_lt_J : B < J := lt_of_le_of_ne (Nat.min_le_left _ _) hBJ
                    have hb_lt_J : b < J := by dsimp [B] at hB_lt_J; omega
                    have hB_eq : B = b + 1 := by dsimp [B] at hB_lt_J ⊢; omega
                    have hS_emp : sel (k + 1) = ∅ := by
                      rw [Finset.eq_empty_iff_forall_notMem]
                      intro p hp
                      have hk_lt := hage_here hb_lt_J p hp
                      have hgeB := hex_ltB p hp
                      omega
                    rw [hS_emp, Finset.card_empty]
                    exact Nat.zero_le _
                refine ⟨B, Nat.min_le_left _ _, hemp_sp.1, ?_, ?_⟩
                · intro hB_lt_J j'' hj'' p'' hp''
                  obtain ⟨hj''_lo, hj''_hi⟩ := Finset.mem_Icc.mp hj''
                  have hb_lt_J : b < J := by dsimp [B] at hB_lt_J; omega
                  have hB_eq : B = b + 1 := by dsimp [B] at hB_lt_J ⊢; omega
                  have hk_lt := hage hb_lt_J j''
                    (Finset.mem_Icc.mpr ⟨by omega, hj''_hi⟩) p'' hp''
                  omega
                · have hmul_ext := Nat.mul_le_mul_left K hcard_ext
                  have h1 := hemp_sp.2
                  omega
        · exact ih (q0 + 1) (by omega) (by omega) hchain_rest hrest

/-- **General Parameterized Age-`b` Potential Automaton Soundness & Telescoping Theorem (`#13191`).**
For any window width `2 ≤ D ≤ 8`, certified height cutoff `H ≤ 2`, and coverage weight `K` (`D * K ≤ 52`),
if `lookup : ℕ → ℕ` passes `checkOneUnitGen` on all `2 * 3 ^ (D + H - 2)` units modulo `3 ^ (D + H - 1)`,
then along **every** odd Syracuse orbit `m` and **every** `N : ℕ`, every ordered `D`-lag coverage
schedule `sel` satisfies:
`K * (orderedCoveredSet N sel).card ≤ (K + 1) * (evenSum m N - N) + 3`. -/
theorem orderedLagSchedule_bound_of_validPot
    {D H K inv2_1 : ℕ} {invGe2 : List (ℕ × ℕ)}
    (hD2 : 2 ≤ D) (hD8 : D ≤ 8) (hH2 : H ≤ 2) (hDK : D * K ≤ 52)
    (hinv1 : (2 ^ 1 * inv2_1) % (3 ^ (D + H)) = 1)
    (hchain : ValidInvChain (3 ^ (D + H)) 2 invGe2)
    (lookup : ℕ → ℕ)
    (hvalid : ∀ u < 3 ^ (D + H - 1), u % 3 ≠ 0 →
      checkOneUnitGen D H (D + H) K (3 ^ (D + H - 1)) (3 ^ (D + H)) inv2_1 invGe2 lookup u (lookup u) = true)
    {m N : ℕ} (hm : m % 2 = 1) {sel : ℕ → Finset ℕ}
    (hsel : IsOrderedLagSchedule D H m N sel) :
    K * (orderedCoveredSet N sel).card ≤ (K + 1) * (evenSum m N - N) + 3 := by
  set J := D + H
  set modX := 3 ^ (J - 1)
  set modY := 3 ^ J
  have hJ2 : 2 ≤ J := by omega
  have hJ1 : 1 ≤ J := by omega
  have hfloor_all : ∀ u < modX, u % 3 ≠ 0 → 53 - D * K ≤ lookup u % 64 := by
    intro u hu hmod
    exact (checkOneUnitGen_unpack (hvalid u hu hmod)).2.1
  rw [orderedCoveredSet_card_eq_sum hsel]
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp
  · -- Step 1: column j = 1 satisfies K * (sel 1).card ≤ (K + 1) * (q m 1 - 1) unconditionally
    have h1_mem : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN_pos⟩
    have hq1_ge1 : 1 ≤ q m 1 := Collatz.FourLagCoverage.one_le_q hm (le_rfl : 1 ≤ 1)
    have hcol1 : K * (sel 1).card ≤ (K + 1) * (q m 1 - 1) := by
      rcases eq_or_lt_of_le hq1_ge1 with hq1_eq | hq1_gt
      · rw [hsel.1 1 h1_mem hq1_eq.symm, Finset.card_empty, Nat.mul_zero]
        exact Nat.zero_le _
      · have hsub1 : sel 1 ⊆ ({1} : Finset ℕ) := by
          intro p hp
          obtain ⟨hp1, hp_le1, _⟩ := hsel.2.1 1 h1_mem p hp
          simp only [Finset.mem_singleton]; omega
        have hcard1 : (sel 1).card ≤ 1 := le_trans (Finset.card_le_card hsub1) (by simp)
        calc K * (sel 1).card ≤ K * 1 := Nat.mul_le_mul_left K hcard1
          _ = K := Nat.mul_one K
          _ ≤ (K + 1) * 1 := by omega
          _ ≤ (K + 1) * (q m 1 - 1) := Nat.mul_le_mul_left _ (by omega)
    -- Step 2: Telescope across k = 1 .. N starting at (r m 1 % modX, b₁ = 1)
    have htele : ∀ k, 1 ≤ k → k ≤ N →
        ∃ b ≤ J,
          1 ≤ codeRev J (lookup (r m k % modX)) b ∧
          (b < J → ∀ j'' ∈ Finset.Icc (k + 1) N, ∀ p ∈ sel j'', k < p + b) ∧
          K * (∑ j ∈ Finset.Icc 2 k, (sel j).card) + 53 ≤
            (K + 1) * (∑ j ∈ Finset.Icc 2 k, (q m j - 1)) + codeRev J (lookup (r m k % modX)) b := by
      intro k hk1
      induction k, hk1 using Nat.le_induction with
      | base =>
          intro _
          have hu1_lt : r m 1 % modX < modX := Nat.mod_lt _ (Nat.pow_pos (by norm_num))
          have hu1_mod3 : (r m 1 % modX) % 3 ≠ 0 := unit_mod3_ne_zero hJ2 le_rfl
          have h53 : 53 ≤ codeRev J (lookup (r m 1 % modX)) 1 :=
            (checkOneUnitGen_unpack (hvalid (r m 1 % modX) hu1_lt hu1_mod3)).1
          have hIcc21 : Finset.Icc 2 1 = ∅ := by decide
          refine ⟨1, by omega, by omega, ?_, ?_⟩
          · intro _ j'' hj'' p hp
            obtain ⟨hj''_lo, hj''_hi⟩ := Finset.mem_Icc.mp hj''
            have hj''_mem : j'' ∈ Finset.Icc 1 N :=
              Finset.mem_Icc.mpr ⟨by omega, hj''_hi⟩
            have hp1 := (hsel.2.1 j'' hj''_mem p hp).1
            omega
          · simp only [hIcc21, Finset.sum_empty, Nat.mul_zero, zero_add]
            exact h53
      | succ k hk1 ih =>
          intro hk1N
          obtain ⟨b, hbJ, hcode1, hage, hpot_k⟩ := ih (by omega)
          have huk_lt : r m k % modX < modX := Nat.mod_lt _ (Nat.pow_pos (by norm_num))
          have huk_mod3 : (r m k % modX) % 3 ≠ 0 := unit_mod3_ne_zero hJ2 hk1
          obtain ⟨_, _, _, hq1_chk, hqs_chk⟩ :=
            checkOneUnitGen_unpack (hvalid (r m k % modX) huk_lt huk_mod3)
          have hqk1_ge1 : 1 ≤ q m (k + 1) :=
            Collatz.FourLagCoverage.one_le_q hm (by omega : 1 ≤ k + 1)
          have hIcc_split : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
            ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot_mem : k + 1 ∉ Finset.Icc 2 k := by simp
          rcases eq_or_lt_of_le hqk1_ge1 with hq_eq1 | hq_gt1
          · -- Unit step q m (k + 1) = 1
            have hy1_eq : ((3 * (r m k % modX) + 1) * inv2_1) % modY = r m (k + 1) % modY :=
              modY_step_eq hJ1 hq_eq1.symm hinv1
            have hy1_modX : (((3 * (r m k % modX) + 1) * inv2_1) % modY) % modX = r m (k + 1) % modX := by
              rw [hy1_eq]
              exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 (by omega : J - 1 ≤ J))
            rw [hy1_modX] at hq1_chk
            obtain ⟨hdc1, hq1_le⟩ := checkQ1Rev_sound hJ1 hq1_chk hbJ (by omega)
            have hk1_mem : k + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hk1N⟩
            have hS_emp : sel (k + 1) = ∅ := hsel.1 (k + 1) hk1_mem hq_eq1.symm
            refine ⟨min J (b + 1), Nat.min_le_left _ _, hdc1, ?_, ?_⟩
            · intro hmin_lt j'' hj'' p hp
              obtain ⟨hj''_lo, hj''_hi⟩ := Finset.mem_Icc.mp hj''
              have hb_lt : b < J := by omega
              have hmin_eq : min J (b + 1) = b + 1 := by omega
              have hk_lt := hage hb_lt j''
                (Finset.mem_Icc.mpr ⟨by omega, hj''_hi⟩) p hp
              omega
            · rw [hIcc_split, Finset.sum_insert hnot_mem, Finset.sum_insert hnot_mem,
                hS_emp, Finset.card_empty, ← hq_eq1]
              simp only [zero_add, Nat.sub_self]
              omega
          · -- Non-unit step q m (k + 1) ≥ 2
            obtain ⟨b', hb'J, hdc1, hage', hstep_ineq⟩ :=
              checkQsGe2_step_sound hD2 hD8 hH2 hDK lookup hfloor_all hsel hk1 (by omega)
                hbJ (by dsimp [J, modX] at hcode1; omega) hage invGe2 2 le_rfl (by omega) hchain hqs_chk
            refine ⟨b', hb'J, hdc1, hage', ?_⟩
            rw [hIcc_split, Finset.sum_insert hnot_mem, Finset.sum_insert hnot_mem]
            rw [Nat.mul_add K, Nat.mul_add (K + 1)]
            dsimp [J, modX] at hpot_k ⊢
            omega
    obtain ⟨bN, hbNJ, _, _, hpot_N⟩ := htele N hN_pos le_rfl
    have huN_lt : r m N % modX < modX := Nat.mod_lt _ (Nat.pow_pos (by norm_num))
    have huN_mod3 : (r m N % modX) % 3 ≠ 0 := unit_mod3_ne_zero hJ2 hN_pos
    have hagesN : checkAgesCap (lookup (r m N % modX)) J = true :=
      (checkOneUnitGen_unpack (hvalid (r m N % modX) huN_lt huN_mod3)).2.2.1
    have hcapN : codeRev J (lookup (r m N % modX)) bN ≤ 56 :=
      checkAgesCap_sound J (lookup (r m N % modX)) hagesN bN hbNJ
    have hIcc1N : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h1_not_mem : (1 : ℕ) ∉ Finset.Icc 2 N := by simp
    have hsum_sel : ∑ j ∈ Finset.Icc 1 N, (sel j).card =
        (sel 1).card + ∑ j ∈ Finset.Icc 2 N, (sel j).card := by
      rw [hIcc1N, Finset.sum_insert h1_not_mem]
    have hsum_exc : ∑ j ∈ Finset.Icc 1 N, (q m j - 1) = evenSum m N - N := by
      have haux : ∀ M, ∑ j ∈ Finset.Icc 1 M, (q m j - 1) = evenSum m M - M := by
        intro M
        induction M with
        | zero => simp
        | succ M ihM =>
            have hIccM : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
              ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIccM, Finset.sum_insert (by simp), ihM, Collatz.FourLagCoverage.evenSum_succ]
            have hqM1 := Collatz.FourLagCoverage.one_le_q hm (by omega : 1 ≤ M + 1)
            have hM_le := Collatz.FourLagCoverage.N_le_evenSum hm M
            omega
      exact haux N
    have hsum_exc_split : evenSum m N - N = (q m 1 - 1) + ∑ j ∈ Finset.Icc 2 N, (q m j - 1) := by
      rw [← hsum_exc, hIcc1N, Finset.sum_insert h1_not_mem]
    rw [hsum_sel, hsum_exc_split, Nat.mul_add K, Nat.mul_add (K + 1)]
    omega

/-! ## Section 4 — Least-Counterexample Excess Bound (`400 * (E - N) < 234 * N`) &
    7-Lag (`< 0.73125 N + 1`) / 8-Lag (`< 0.78 N + 1`) Ordered Coverage Ceilings (`#13191`) -/

set_option exponentiation.threshold 1000 in
/-- **Sharpened 400-Power Valuation-Excess Ceiling (`400 * (evenSum m N - N) < 234 * N`, `#13191`).**
Holds unconditionally for every least Collatz counterexample `m` and every `N > 0`. -/
theorem leastCounterexample_evenExcess_400_lt {m N : ℕ}
    (h : IsLeastCounterexample m) (hN : 0 < N) :
    400 * (evenSum m N - N) < 234 * N := by
  have hbase := Collatz.FourLagCoverage.pow_16384_mul_two_pow_evenSum_le h N
  have hpow400 : (16384 ^ N * 2 ^ evenSum m N) ^ 400 ≤ (49153 ^ N) ^ 400 :=
    Nat.pow_le_pow_left hbase 400
  have hltN : (49153 ^ 400) ^ N < (2 ^ 634 * 16384 ^ 400) ^ N :=
    Nat.pow_lt_pow_left pow_49153_400_lt (by omega : N ≠ 0)
  have hlhs : (16384 ^ N * 2 ^ evenSum m N) ^ 400 =
      2 ^ (400 * evenSum m N) * 16384 ^ (400 * N) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]; ring
  have hmid : (49153 ^ N) ^ 400 = (49153 ^ 400) ^ N := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hrhs : (2 ^ 634 * 16384 ^ 400) ^ N =
      2 ^ (634 * N) * 16384 ^ (400 * N) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
  rw [hlhs, hmid] at hpow400
  rw [hrhs] at hltN
  have hcomb : 2 ^ (400 * evenSum m N) * 16384 ^ (400 * N) <
      2 ^ (634 * N) * 16384 ^ (400 * N) := lt_of_le_of_lt hpow400 hltN
  have hpow2 : 2 ^ (400 * evenSum m N) < 2 ^ (634 * N) :=
    lt_of_mul_lt_mul_right hcomb (Nat.zero_le _)
  have hexp : 400 * evenSum m N < 634 * N :=
    (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow2
  have hNle : N ≤ evenSum m N :=
    Collatz.FourLagCoverage.N_le_evenSum (Collatz.FourLagCoverage.leastCounterexample_odd h) N
  omega

/-- From `4 * card ≤ 5 * (evenSum m N - N) + 3`, deduce `800 * card < 585 * N + 600` and
`(card : ℚ) < (73125 / 100000 : ℚ) * N + 1` at any least Collatz counterexample `m` and `N > 0`. -/
theorem sevenLag_rat_ceiling_of_card_le {m N c : ℕ}
    (h : IsLeastCounterexample m) (hN : 0 < N)
    (hcard : 4 * c ≤ 5 * (evenSum m N - N) + 3) :
    800 * c < 585 * N + 600 ∧ (c : ℚ) < (73125 / 100000 : ℚ) * (N : ℚ) + 1 := by
  have hexc := Collatz.FourLagCoverage.leastCounterexample_evenExcess_lt h hN
  have hnat : 800 * c < 585 * N + 600 := by omega
  refine ⟨hnat, ?_⟩
  have hrat : (800 : ℚ) * (c : ℚ) < (585 : ℚ) * (N : ℚ) + 600 := by exact_mod_cast hnat
  linarith

/-- From `3 * card ≤ 4 * (evenSum m N - N) + 3`, deduce `300 * card < 234 * N + 300` and
`(card : ℚ) < (78 / 100 : ℚ) * N + 1` at any least Collatz counterexample `m` and `N > 0`. -/
theorem eightLag_rat_ceiling_of_card_le {m N c : ℕ}
    (h : IsLeastCounterexample m) (hN : 0 < N)
    (hcard : 3 * c ≤ 4 * (evenSum m N - N) + 3) :
    300 * c < 234 * N + 300 ∧ (c : ℚ) < (78 / 100 : ℚ) * (N : ℚ) + 1 := by
  have hexc := leastCounterexample_evenExcess_400_lt h hN
  have hnat : 300 * c < 234 * N + 300 := by omega
  refine ⟨hnat, ?_⟩
  have hrat : (300 : ℚ) * (c : ℚ) < (234 : ℚ) * (N : ℚ) + 300 := by exact_mod_cast hnat
  linarith

/-! ### Certified 7-Lag Age-`b` Potential Table (`D = 7, H = 2, K = 4, J = 9`, `4,374` Units) -/

private lemma lookupPot7_valid :
    ∀ u < 6561, u % 3 ≠ 0 → checkPot7Unit u (lookupPot7 u) = true := by
  intro u hu hmod
  unfold lookupPot7
  have hsel := sel9_valid (fun idx tr => checkTree729 checkPot7Unit (729 * idx) tr = true)
    pot7Sub0 pot7Sub1 pot7Sub2 pot7Sub3 pot7Sub4 pot7Sub5 pot7Sub6 pot7Sub7 pot7Sub8
    (by simpa using pot7_chunk0_ok)
    (by simpa using pot7_chunk1_ok)
    (by simpa using pot7_chunk2_ok)
    (by simpa using pot7_chunk3_ok)
    (by simpa using pot7_chunk4_ok)
    (by simpa using pot7_chunk5_ok)
    (by simpa using pot7_chunk6_ok)
    (by simpa using pot7_chunk7_ok)
    (by simpa using pot7_chunk8_ok)
    (by omega : u / 729 < 9)
  have htr := lookupTree729_valid hsel (r729 := u % 729) (by omega) (by omega)
  rw [show 729 * (u / 729) + u % 729 = u from by omega] at htr
  exact htr

/-- **7-Lag Ordered Coverage Linear Excess Bound (`D = 7, H = 2, K = 4`, `#13191`).**
Along every odd Syracuse orbit `m` (`m % 2 = 1`) and every horizon `N : ℕ`, any ordered 7-lag
coverage schedule `sel` satisfies:
`4 * (orderedCoveredSet N sel).card ≤ 5 * (evenSum m N - N) + 3`. -/
theorem sevenLag_ordered_card_le {m N : ℕ} (hm : m % 2 = 1) {sel : ℕ → Finset ℕ}
    (hsel : IsOrderedLagSchedule 7 2 m N sel) :
    4 * (orderedCoveredSet N sel).card ≤ 5 * (evenSum m N - N) + 3 :=
  orderedLagSchedule_bound_of_validPot
    (D := 7) (H := 2) (K := 4) (inv2_1 := 9842) (invGe2 := inv7Ge2)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) validInvChain_inv7Ge2 lookupPot7 lookupPot7_valid hm hsel

/-- Integer-division form of the 7-lag ordered coverage bound:
`(orderedCoveredSet N sel).card ≤ (5 * (evenSum m N - N)) / 4 + 1`. -/
theorem sevenLag_ordered_card_div_le {m N : ℕ} (hm : m % 2 = 1) {sel : ℕ → Finset ℕ}
    (hsel : IsOrderedLagSchedule 7 2 m N sel) :
    (orderedCoveredSet N sel).card ≤ (5 * (evenSum m N - N)) / 4 + 1 := by
  have h := sevenLag_ordered_card_le hm hsel
  omega

/-- **Unconditional 7-Lag Ordered Coverage Natural-Number Ceiling at Any Least Counterexample (`#13191`).**
For any least Collatz counterexample `m`, any `N > 0`, and any ordered 7-lag schedule `sel`:
`800 * (orderedCoveredSet N sel).card < 585 * N + 600`. -/
theorem leastCounterexample_sevenLag_ordered_lt_nat {m N : ℕ}
    (h : IsLeastCounterexample m) (hN : 0 < N) {sel : ℕ → Finset ℕ}
    (hsel : IsOrderedLagSchedule 7 2 m N sel) :
    800 * (orderedCoveredSet N sel).card < 585 * N + 600 :=
  (sevenLag_rat_ceiling_of_card_le h hN
    (sevenLag_ordered_card_le (Collatz.FourLagCoverage.leastCounterexample_odd h) hsel)).1

/-- **Unconditional `< 0.73125 N + 1` 7-Lag Ordered Coverage Ceiling (`#13191`, `D = 7, H = 2, K = 4`).**
At any least Collatz counterexample `m` and any `N > 0`, every ordered 7-lag coverage schedule
covers strictly fewer than `(73125 / 100000) * N + 1 = 0.73125 * N + 1` positions in `{1, ..., N}`. -/
theorem leastCounterexample_sevenLag_ordered_lt_73125_rat {m N : ℕ}
    (h : IsLeastCounterexample m) (hN : 0 < N) {sel : ℕ → Finset ℕ}
    (hsel : IsOrderedLagSchedule 7 2 m N sel) :
    ((orderedCoveredSet N sel).card : ℚ) < (73125 / 100000 : ℚ) * (N : ℚ) + 1 :=
  (sevenLag_rat_ceiling_of_card_le h hN
    (sevenLag_ordered_card_le (Collatz.FourLagCoverage.leastCounterexample_odd h) hsel)).2

end Collatz.MultiLagOrderedCoverage
