import Collatz.FourLagCoverage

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

@[inline] def bIf {α : Type} (c : Bool) (t f : α) : α :=
  Bool.rec f t c

@[simp] lemma bIf_true {α : Type} (t f : α) : bIf true t f = t := rfl
@[simp] lemma bIf_false {α : Type} (t f : α) : bIf false t f = f := rfl

lemma bIf_eq_if {α : Type} (c : Bool) (t f : α) : bIf c t f = if c = true then t else f := by
  cases c <;> rfl

@[inline] def natMax (a b : ℕ) : ℕ :=
  bIf (Nat.ble a b) b a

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

/-- Fast cap-pruned kernel evaluator equivalent to `reachesMInEvenSteps` for odd `m`. -/
def reachesMCap (m : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | x, _rcap, remE, 0 => Nat.beq x m && Nat.beq remE 0
  | x, rcap, remE, fuel + 1 =>
      bIf (Nat.ble (m + 1) x && Nat.ble x rcap)
        (bIf (Nat.beq (x % 2) 0)
          (bIf (Nat.ble 1 remE) (reachesMCap m (x / 2) (rcap / 2) (remE - 1) fuel) false)
          (reachesMCap m ((3 * x - m) / 2) rcap remE fuel))
        (Nat.beq x m && Nat.beq remE 0)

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

def scanRowNmFast (m Lf3m f cap : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | _, ct, cnm, 0 => (ct, cnm)
  | b, ct, cnm, steps + 1 =>
      bIf (Nat.ble b cap)
        (bIf (reachesMCap m b cap f 30)
          (let uMod3 := ((Lf3m - b) / m) % 3
           let cnm' := bIf (Nat.beq uMod3 2) cnm (cnm + 1)
           scanRowNmFast m Lf3m f cap (b + m) (ct + 1) cnm' steps)
          (scanRowNmFast m Lf3m f cap (b + m) ct cnm steps))
        (ct, cnm)

def scanRowOzFast (m Lf3m f cap : ℕ) : ℕ → ℕ → ℕ → ℕ
  | _, coz, 0 => coz
  | b, coz, steps + 1 =>
      bIf (Nat.ble b cap)
        (bIf (reachesMCap m b cap f 30)
          (let uMod3 := ((Lf3m - b) / m) % 3
           let coz' := bIf (Nat.beq (b % 2) 1 && Nat.beq uMod3 0) (coz + 1) coz
           scanRowOzFast m Lf3m f cap (b + m) coz' steps)
          (scanRowOzFast m Lf3m f cap (b + m) coz steps))
        coz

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

def evalRowsNm (t L ec F : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 2 ^ (F - 1))
  | f + 1 =>
      let prev := evalRowsNm t L ec F f
      let m := 3 ^ t
      let p2 := 2 ^ f
      let Lf := L * p2
      let rem := Lf % m
      let b0 := bIf (Nat.beq rem 0) m (m + rem)
      let cap := m * p2
      let r := scanRowNmFast m (3 * cap + Lf) f cap b0 0 0 (p2 + 1)
      let ct_ec := bIf (Nat.beq f ec) r.1 prev.1
      let w4 := 4 ^ (F - 1 - f)
      (ct_ec, prev.2 + r.2 * w4)

def evalRowsOz (td L F : ℕ) : ℕ → ℕ
  | 0 => 2 ^ (F - 1)
  | f + 1 =>
      let prev := evalRowsOz td L F f
      let m := 3 ^ td
      let p2 := 2 ^ f
      let Lf := L * p2
      let rem := Lf % m
      let b0 := bIf (Nat.beq rem 0) m (m + rem)
      let cap := m * p2
      let coz := scanRowOzFast m (3 * cap + Lf) f cap b0 0 (p2 + 1)
      let w4 := 4 ^ (F - 1 - f)
      prev + coz * w4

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

def checkNmTuple (t L ec F : ℕ) : Bool :=
  Nat.ble 1 t && Nat.ble 1 ec && Nat.ble (ec + 1) F && Nat.ble F 12 &&
  let ev := evalRowsNm t L ec F F
  let mult := 2 ^ (30 - 2 * F)
  let den := ((2 ^ (14 - ec)) - 1) ^ 2
  Nat.beq ev.1 1 &&
  Nat.ble (31 * mult * ev.2 + 1) (100 * den) &&
  Nat.ble (mult * ev.2 + 1) (199 * den)

def checkOzTuple (td L ec F : ℕ) : Bool :=
  Nat.ble 1 ec && Nat.ble (ec + 1) F && Nat.ble F 12 &&
  let soz := evalRowsOz td L F F
  let mult := 2 ^ (30 - 2 * F)
  let den := (3 * (2 ^ (13 - ec)) - 1) ^ 2
  Nat.ble (48 * mult * soz + 1) (1000 * den)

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

@[inline] def sel3 {α : Type} (c0 c1 c2 : α) (idx : ℕ) : α :=
  bIf (Nat.ble 2 idx) c2 (bIf (Nat.ble 1 idx) c1 c0)

@[inline] def sel9 {α : Type} (c0 c1 c2 c3 c4 c5 c6 c7 c8 : α) (idx : ℕ) : α :=
  bIf (Nat.ble 5 idx)
    (bIf (Nat.ble 7 idx) (bIf (Nat.ble 8 idx) c8 c7) (bIf (Nat.ble 6 idx) c6 c5))
    (bIf (Nat.ble 2 idx)
      (bIf (Nat.ble 4 idx) c4 (bIf (Nat.ble 3 idx) c3 c2))
      (bIf (Nat.ble 1 idx) c1 c0))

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

inductive MTree where
  | val (w : ℕ)
  | n3 (c0 c1 c2 : MTree)
  | n9 (c0 c1 c2 c3 c4 c5 c6 c7 c8 : MTree)

private def mtree1 : MTree := .val 0x3ffffffffffcff
private def mtree2 : MTree := .val 0x37fffff3c7df7f
private def mtree3 : MTree := .n3 (.val 0x37ff3fffcfdfff) (.val 0x3fffecf1ff7f71) (.val 0x3fc7fffff7fdff)
private def mtree4 : MTree := .n9 (.val 0x3fff3ffffffcff) (.val 0x37ffefffff7f7f) (.val 0x3fcfffffffffff) (.val 0x37cfffffc7dff3) (.val 0x3ffffff3cffdfd) (.val 0x3fff3ff5f7fff3) (.val 0x3ffffff3ff3f7f) (.val 0x3fcf3cfdfffff3) (.val 0x37f7ffffcf7d7f)
private def mtree5 : MTree := .n9 (.n3 (.val 0x3fcfffffffffff) (.val 0x3fcfeff7ff7fff) (.val 0x3fffffffffffff)) (.n3 (.val 0x3fcfffffcfff7f) (.val 0x3fcffcffffff7d) (.val 0x3fcf3cf7ffffff)) (.n3 (.val 0x3fff3fffffff7f) (.val 0x3fcf3cffffff7f) (.val 0x3fffffffffff7f)) (.n3 (.val 0x3fff3ffffffff3) (.val 0x3fffffffffff73) (.val 0x3fcffdfff7ffff)) (.n3 (.val 0x3ffffff3f7dff3) (.val 0x3ffffff1fffff3) (.val 0x37fffffdf7fff3)) (.n3 (.val 0x37ffffffffffff) (.val 0x3ffffff1cffcf3) (.val 0x37ffffffffffff)) (.n3 (.val 0x37fffff3cffcff) (.val 0x37ffffffcffdff) (.val 0x3ffffff3cffdff)) (.n3 (.val 0x37ffffffffffff) (.val 0x3fffffffcffdff) (.val 0x3fffffffcffdff)) (.n3 (.val 0x3fcffff3cf3ff7) (.val 0x3fffffffff7fff) (.val 0x3fc7fff7cf7dff))
private def mtree6 : MTree := .n9 (.n9 (.val 0x3fcfffffffffff) (.val 0x3fffffffff7f7f) (.val 0x3ffffffffffdff) (.val 0x3fcfffffffffff) (.val 0x3ffffcf3cfff7f) (.val 0x3fff3fffffffff) (.val 0x3fffffffffffff) (.val 0x3ffffcf3ffff7f) (.val 0x3fcffff7fffdff)) (.n9 (.val 0x3fffffffcffff3) (.val 0x3ffffff3ffff7f) (.val 0x3fffffffffffff) (.val 0x3fffffffc7fff3) (.val 0x3ffffffdffffff) (.val 0x3fcffff7ffffff) (.val 0x3fdfffffcfff7f) (.val 0x3ffffff1fffcff) (.val 0x3fffffffffffff)) (.n9 (.val 0x3fffffffcfffff) (.val 0x37fffff7fffdff) (.val 0x3fffffffffffff) (.val 0x3ffffff3cfffff) (.val 0x3ffffff7fffdff) (.val 0x3ffffffff7ffff) (.val 0x37ffffffcffff7) (.val 0x3fffffffffffff) (.val 0x3fffffffff7fff)) (.n9 (.val 0x3ffffff3fffcff) (.val 0x3fcffff7ffffff) (.val 0x3fffffffffffff) (.val 0x37ffffffcfffff) (.val 0x3fcffffffffffd) (.val 0x3ffffcffffffff) (.val 0x3fcf3fffffffff) (.val 0x3fcffffffffff3) (.val 0x3fffffffcfff7f)) (.n9 (.val 0x3fff3fffffffff) (.val 0x3fffffffff7ff3) (.val 0x3ffffdffffffff) (.val 0x3fcfffffffdfff) (.val 0x3ffffff3cfff73) (.val 0x37fffffdffffff) (.val 0x3fffffffffffff) (.val 0x3ffffcffcffff3) (.val 0x37cffff3fffdff)) (.n9 (.val 0x3fffffffffffff) (.val 0x3fffffffcfff7f) (.val 0x3fcffff3fffdff) (.val 0x3ffffffffffff3) (.val 0x3fffffffcfffff) (.val 0x3fcffff7fffdff) (.val 0x3fffffffff3fff) (.val 0x3ffffffdffffff) (.val 0x3fc7fff7fffdff)) (.n9 (.val 0x3fffffffcfffff) (.val 0x3fffefffffffff) (.val 0x3fcfffffffffff) (.val 0x3ffffff3ffff7f) (.val 0x3ffffffffffdff) (.val 0x3fcffff7ffffff) (.val 0x3ffffff3cfff7f) (.val 0x3fff3fffffffff) (.val 0x3fffffffffffff)) (.n9 (.val 0x3ffffff3ffffff) (.val 0x3fffffffffffff) (.val 0x3fcffffff7ffff) (.val 0x37fffff3ffffff) (.val 0x3fffffffffffff) (.val 0x3ffffffff7fff3) (.val 0x37fffff3fffcff) (.val 0x3fcfffffffffff) (.val 0x3fffffffffffff)) (.n9 (.val 0x37ff3ff3fffcff) (.val 0x3ffffffffffff3) (.val 0x3fffffffcfffff) (.val 0x37cfffffffffff) (.val 0x3fffffffffffff) (.val 0x3fffffffcfffff) (.val 0x3fcffff3fffdff) (.val 0x3ffffff3cf7ff3) (.val 0x37ffffffcfffff))
private def mtree7_0 : MTree := .n9 (.n9 (.val 0x3fffffffffffff) (.val 0x3fffffffffffff) (.val 0x3ffffffffffdff) (.val 0x3fcfffffcfffff) (.val 0x3fffffffffffff) (.val 0x3fff3ff7ffffff) (.val 0x3ffffff3ffffff) (.val 0x3ffffcffffff73) (.val 0x3fcfffffffffff)) (.n9 (.val 0x3ffffffffffff3) (.val 0x3ffffff3ffffff) (.val 0x3fffffffffffff) (.val 0x3fffffffc7ffff) (.val 0x3fffffffffffff) (.val 0x3ffffff7ffffff) (.val 0x3ffffff3ffffff) (.val 0x3ffffffffffcf3) (.val 0x37ffffffffffff)) (.n9 (.val 0x3fffffffffffff) (.val 0x37fffff7ffffff) (.val 0x3fcfffffffffff) (.val 0x3fffffffcfffff) (.val 0x3fffffffffffff) (.val 0x3fffffffffffff) (.val 0x37fffff3ffffff) (.val 0x3ffffff3ffffff) (.val 0x3ffffff7ffffff)) (.n9 (.val 0x3fffffffffffff) (.val 0x3ffffff7ffffff) (.val 0x3fcfffffffffff) (.val 0x3fffffffcfffff) (.val 0x3fcfffffffffff) (.val 0x3fffffffffffff) (.val 0x3fff3fffffff7f) (.val 0x3ffffff3ffffff) (.val 0x3fffffffcfff7f)) (.n9 (.val 0x3fffffffffffff) (.val 0x3fffffffff7ff3) (.val 0x3fffffffffffff) (.val 0x3fffffffffffff) (.val 0x3fffffffcfff7f) (.val 0x3fffffffffffff) (.val 0x3fffffffffffff) (.val 0x3ffffff3ffffff) (.val 0x3ffffffffffdff)) (.n9 (.val 0x3ffffff3cfffff) (.val 0x3fffffffffffff) (.val 0x3ffffff3ffffff) (.val 0x3fcfffffffffff) (.val 0x3fffffffcfffff) (.val 0x3fcfffffffffff) (.val 0x3fffffffff3fff) (.val 0x3ffffffdffffff) (.val 0x3ffffffffffdff)) (.n9 (.val 0x3fffffffcfffff) (.val 0x3fffffffffffff) (.val 0x3ffffff7ffffff) (.val 0x3fcffff3ffffff) (.val 0x3ffffff3fffdff) (.val 0x3fcfffffffffff) (.val 0x3fffffffffffff) (.val 0x3fff3cffffffff) (.val 0x3fffffffffffff)) (.n9 (.val 0x3fffffffffffff) (.val 0x3fffffffffffff) (.val 0x3fffffffffffff) (.val 0x37fffff3cfffff) (.val 0x3ffffff3ffffff) (.val 0x3ffffffff7ffff) (.val 0x3fffffffffffff) (.val 0x3ffffffffffff3) (.val 0x3fffffffffffff)) (.n9 (.val 0x3ffffffffffcff) (.val 0x3ffffff7ffffff) (.val 0x3fcfffffffffff) (.val 0x37ffffffcfffff) (.val 0x3ffffff3ffffff) (.val 0x3fffffffcfffff) (.val 0x3fcfffffffffff) (.val 0x3fffffffff7ff3) (.val 0x37ffffffffffff))
private def mtree7_1 : MTree := .n9 (.n9 (.val 0x3fffffffffffff) (.val 0x3ffffff7ffff7f) (.val 0x3fcfffffffffff) (.val 0x3ffffff7ffffff) (.val 0x3ffffff3ffffff) (.val 0x3fffffffffffff) (.val 0x3fffffffffffff) (.val 0x3fffffffffffff) (.val 0x3ffffff7ffffff)) (.n9 (.val 0x3fffffffffffff) (.val 0x3fffffffffff73) (.val 0x3fcfffffffffff) (.val 0x3ffffffffffff3) (.val 0x3ffffff5cfffff) (.val 0x3fffffffffffff) (.val 0x3fdfffffcfff7f) (.val 0x3fffffffffffff) (.val 0x3ffffffffffdff)) (.n9 (.val 0x3fffffffffffff) (.val 0x3ffffffffffdff) (.val 0x3ffffff3ffffff) (.val 0x3fffffffffffff) (.val 0x3ffffff7cfffff) (.val 0x3fffffffffffff) (.val 0x3fffffffcfffff) (.val 0x3fffffffffffff) (.val 0x3fffffffff7dff)) (.n9 (.val 0x3ffffff3ffffff) (.val 0x3fffffffffffff) (.val 0x3fffffffffffff) (.val 0x3fcffff3ffffff) (.val 0x3ffffffffffffd) (.val 0x3fcfffffffffff) (.val 0x3fffffffffffff) (.val 0x3fcfffffffffff) (.val 0x3fffffffffffff)) (.n9 (.val 0x3fff3fffffffff) (.val 0x3fffffffffffff) (.val 0x3ffffdffffffff) (.val 0x37cffff3cfffff) (.val 0x3ffffff3fffff3) (.val 0x37fffffdf7ffff) (.val 0x3fffffffffffff) (.val 0x3ffffcffcfffff) (.val 0x3fcfffffffffff)) (.n9 (.val 0x3ffffffffffcff) (.val 0x3ffffff3ffffff) (.val 0x3ffffffffffdff) (.val 0x37ffffffcfffff) (.val 0x3fffffffffffff) (.val 0x3ffffff7ffffff) (.val 0x3fcffff3ffffff) (.val 0x3fffffffffffff) (.val 0x3fc7ffffffffff)) (.n9 (.val 0x3fffffffffffff) (.val 0x3fffeff7ffff7f) (.val 0x3fffffffffffff) (.val 0x3fffffffcfff7f) (.val 0x3fffffffffffff) (.val 0x3ffffff7ffffff) (.val 0x3ffffff3ffffff) (.val 0x3fffffffffffff) (.val 0x3fffffffffffff)) (.n9 (.val 0x3fffffffffffff) (.val 0x3fffffffffff7f) (.val 0x3fffffffffffff) (.val 0x3ffffffffffff3) (.val 0x3fffffffffffff) (.val 0x3ffffffffffff3) (.val 0x37fffff3ffffff) (.val 0x3ffffff3ffffff) (.val 0x3fffffffffffff)) (.n9 (.val 0x3fffffffffffff) (.val 0x3ffffffffffff3) (.val 0x3fffffffffffff) (.val 0x3fffffffffffff) (.val 0x3fffffffcfffff) (.val 0x3fffffffffffff) (.val 0x3ffffff3cfffff) (.val 0x3ffffff3ffffff) (.val 0x3fffffffcffdff))
private def mtree7_2 : MTree := .n9 (.n9 (.val 0x3fcfffffffffff) (.val 0x3fffffffff7fff) (.val 0x3ffffff3ffffff) (.val 0x3fffffffffffff) (.val 0x3ffffcffcfff7f) (.val 0x3fffffffffffff) (.val 0x3fffffffffffff) (.val 0x3fcffff3ffffff) (.val 0x3ffffffffffdff)) (.n9 (.val 0x3fff3fffcfffff) (.val 0x3fffffffffffff) (.val 0x3fffffffffffff) (.val 0x3ffffff3ffffff) (.val 0x3fffffffffffff) (.val 0x3fcfffffffffff) (.val 0x3fffffffffffff) (.val 0x3ffffff1cfffff) (.val 0x3fcfffffffffff)) (.n9 (.val 0x3fffffffcfffff) (.val 0x3fffffffffffff) (.val 0x3ffffffffffdff) (.val 0x37fffff3ffffff) (.val 0x3ffffffffffdff) (.val 0x3ffffff7f7ffff) (.val 0x3ffffffffffff7) (.val 0x3fffffffffffff) (.val 0x3fcfffffffffff)) (.n9 (.val 0x3ffffffffffcff) (.val 0x3fcfffffffffff) (.val 0x3fffffffffffff) (.val 0x37ffffffffffff) (.val 0x3ffffff3ffffff) (.val 0x3ffffcf7ffffff) (.val 0x3fcffff3ffffff) (.val 0x3ffffffffffff3) (.val 0x3fffffffffffff)) (.n9 (.val 0x3fffffffffffff) (.val 0x3fffffffffff7f) (.val 0x3fcfffffffffff) (.val 0x3fffffffffdfff) (.val 0x3fffffffffffff) (.val 0x3fffffffffffff) (.val 0x37fffff3ffffff) (.val 0x3ffffffffffff3) (.val 0x37fffff3ffffff)) (.n9 (.val 0x3fffffffffffff) (.val 0x3fffffffcfff7f) (.val 0x3fcfffffffffff) (.val 0x3ffffffffffff3) (.val 0x3ffffff7ffffff) (.val 0x3ffffffffffdff) (.val 0x3fffffffffffff) (.val 0x3ffffff3ffffff) (.val 0x3ffffff7cfffff)) (.n9 (.val 0x3fffffffffffff) (.val 0x3fffffffff7fff) (.val 0x3fcfffffffffff) (.val 0x3fffffffffffff) (.val 0x3fffffffffff7f) (.val 0x3fffffffffffff) (.val 0x3fffffffcfff7f) (.val 0x3ffffff3ffffff) (.val 0x3fffffffffffff)) (.n9 (.val 0x3ffffff3cfffff) (.val 0x3fffffffffffff) (.val 0x3fcffffff7ffff) (.val 0x3fffffffffffff) (.val 0x3fffffffffffff) (.val 0x3fffffffffffff) (.val 0x3ffffffffffcff) (.val 0x3fcffffdffffff) (.val 0x3fffffffffffff)) (.n9 (.val 0x37ff3ff3cfffff) (.val 0x3fffffffffffff) (.val 0x3fffffffcfffff) (.val 0x3fcfffffffffff) (.val 0x3ffffffffffdff) (.val 0x3fffffffffffff) (.val 0x3ffffffffffdff) (.val 0x3fffffffcfffff) (.val 0x3fcfffffffffff))

private def lookupM81 (tr : MTree) (z : ℕ) : ℕ :=
  match tr with
  | .n9 c0 c1 c2 c3 c4 c5 c6 c7 c8 =>
      let t1 := sel9 c0 c1 c2 c3 c4 c5 c6 c7 c8 (z / 243)
      let r1 := z % 243
      match t1 with
      | .n9 d0 d1 d2 d3 d4 d5 d6 d7 d8 =>
          match sel9 d0 d1 d2 d3 d4 d5 d6 d7 d8 (r1 / 27) with
          | .val w => (w / (4 ^ (r1 % 27))) % 4
          | _ => 3
      | _ => 3
  | _ => 3

/-- Minimum certified 3-adic height `h ∈ {0, 1, 2}` at `(t, zMod)` (`1 ≤ t ≤ 7`, `zMod < 3^(t+1)`),
or `3` when `(t, zMod)` has no `W1735` §4 certified pass key at `h ≤ 2`. -/
def minHTable (t zMod : ℕ) : ℕ :=
  bIf (Nat.ble 5 t)
    (bIf (Nat.ble 6 t)
      (bIf (Nat.ble 7 t)
        (bIf (Nat.beq t 7)
          (bIf (Nat.ble 6561 zMod) 3
            (lookupM81 (sel3 mtree7_0 mtree7_1 mtree7_2 (zMod / 2187)) (zMod % 2187)))
          3)
        (bIf (Nat.ble 2187 zMod) 3 (lookupM81 mtree6 zMod)))
      (bIf (Nat.ble 729 zMod) 3
        (match mtree5 with
         | .n9 c0 c1 c2 c3 c4 c5 c6 c7 c8 =>
             let t1 := sel9 c0 c1 c2 c3 c4 c5 c6 c7 c8 (zMod / 81)
             let r1 := zMod % 81
             match t1 with
             | .n3 d0 d1 d2 =>
                 match sel3 d0 d1 d2 (r1 / 27) with
                 | .val w => (w / (4 ^ (r1 % 27))) % 4
                 | _ => 3
             | _ => 3
         | _ => 3)))
    (bIf (Nat.ble 2 t)
      (bIf (Nat.ble 3 t)
        (bIf (Nat.ble 4 t)
          (bIf (Nat.beq t 4)
            (bIf (Nat.ble 243 zMod) 3
              (match mtree4 with
               | .n9 c0 c1 c2 c3 c4 c5 c6 c7 c8 =>
                   match sel9 c0 c1 c2 c3 c4 c5 c6 c7 c8 (zMod / 27) with
                   | .val w => (w / (4 ^ (zMod % 27))) % 4
                   | _ => 3
               | _ => 3))
            3)
          (bIf (Nat.ble 81 zMod) 3
            (match mtree3 with
             | .n3 d0 d1 d2 =>
                 match sel3 d0 d1 d2 (zMod / 27) with
                 | .val w => (w / (4 ^ (zMod % 27))) % 4
                 | _ => 3
             | _ => 3)))
        (bIf (Nat.ble 27 zMod) 3
          (match mtree2 with | .val w => (w / (4 ^ zMod)) % 4 | _ => 3)))
      (bIf (Nat.beq t 1)
        (bIf (Nat.ble 9 zMod) 3
          (match mtree1 with | .val w => (w / (4 ^ zMod)) % 4 | _ => 3))
        3))

/-- Certified rival-pass key `(h, t, zMod)` from Collaborator Note `#13191` (`TK455`) and `W1735` §4
(`h ≤ 2`, `1 ≤ t ≤ 7`, `zMod < 3 ^ (t + 1)`). -/
def isCertifiedPassKey (h t zMod : ℕ) : Bool :=
  Nat.ble h 2 && Nat.ble 1 t && Nat.ble t 7 &&
  Nat.ble (zMod + 1) (3 ^ (t + 1)) && Nat.ble (minHTable t zMod) h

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

/-- Bounded 3-adic extraction returning `(h, s)` with `n = 3 ^ h * s` and `h ≤ rem`. -/
def split3Cap (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, n)
  | rem + 1 =>
      bIf (Nat.beq (n % 3) 0)
        (let p := split3Cap (n / 3) rem; (p.1 + 1, p.2))
        (0, n)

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

inductive CertBST where
  | nil
  | node (idx a b c d : ℕ) (l r : CertBST)

def lookupCertBST (k : ℕ) : CertBST → Option (ℕ × ℕ × ℕ × ℕ)
  | .nil => none
  | .node idx a b c d l r =>
      bIf (Nat.beq k idx) (some (a, b, c, d))
        (bIf (Nat.ble (k + 1) idx) (lookupCertBST k l) (lookupCertBST k r))

def checkAllCertBST (f : ℕ → ℕ → ℕ → ℕ → Bool) : CertBST → Bool
  | .nil => true
  | .node _ a b c d l r => f a b c d && checkAllCertBST f l && checkAllCertBST f r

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

inductive WitBST where
  | nil
  | node (key v lastNm lastOz : ℕ) (steps : List (ℕ × ℕ × ℕ)) (l r : WitBST)

def lookupWitBST (k : ℕ) : WitBST → Option (ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ))
  | .nil => none
  | .node key v lastNm lastOz steps l r =>
      bIf (Nat.beq k key) (some (v, lastNm, lastOz, steps))
        (bIf (Nat.ble (k + 1) key) (lookupWitBST k l) (lookupWitBST k r))

def appendUnitSteps (nmIdx ozIdx : ℕ) : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => []
  | k + 1 => (1, nmIdx, ozIdx) :: appendUnitSteps nmIdx ozIdx k

def checkWitnessStep (nmTree ozTree : CertBST) (j' x' ec' nmIdx ozIdx : ℕ) : Bool :=
  bIf (Nat.beq ec' 0) true
    (let hs := split3Cap (x' + 1) 12
     let hj := hs.1
     let sj := hs.2
     Nat.ble 1 (sj % 3) && Nat.ble (hj + 1) j' &&
     let tj := j' - hj
     let zj1 := sj * (2 ^ hj)
     let lv := (zj1 * (2 ^ tj)) % (3 ^ (tj + 1))
     let ld := (zj1 * (2 ^ (tj - 1))) % (3 ^ tj)
     match lookupCertBST nmIdx nmTree, lookupCertBST ozIdx ozTree with
     | some (tn, ln, ecn, _Fn), some (toz, loz, ecoz, _Foz) =>
         Nat.beq tn tj && Nat.beq ln lv && Nat.beq ecn ec' &&
         Nat.beq toz (tj - 1) && Nat.beq loz ld && Nat.beq ecoz ec'
     | _, _ => false)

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

def checkWitnessLoop (nmTree ozTree : CertBST) :
    ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ) → Option (ℕ × ℕ)
  | j, x, _ec, [] => some (j, x)
  | j, x, ec, (q0, nmIdx, ozIdx) :: rest =>
      bIf (Nat.ble 1 q0)
        (let n3 := 3 * x + 1
         let p2 := 2 ^ q0
         let x' := n3 / p2
         bIf (Nat.beq (n3 % p2) 0 && Nat.beq (x' % 2) 1)
           (let j' := j + 1
            let ec' := ec + (q0 - 1)
            bIf (checkWitnessStep nmTree ozTree j' x' ec' nmIdx ozIdx)
              (checkWitnessLoop nmTree ozTree j' x' ec' rest) none)
           none)
        none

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

def checkOnePassKey (nmTree ozTree : CertBST) (witTree : WitBST) (h t zMod : ℕ) : Bool :=
  bIf (isCertifiedPassKey h t zMod)
    (match lookupWitBST (t * 8192 + zMod) witTree with
     | none => false
     | some (v, lastNm, lastOz, baseSteps) =>
         Nat.ble 16384 v && Nat.beq (v % 2) 1 && Nat.beq (v % 3) 2 &&
         let fullSteps := baseSteps ++ appendUnitSteps lastNm lastOz (h - minHTable t zMod)
         match checkWitnessLoop nmTree ozTree 0 v 0 fullSteps with
         | none => false
         | some (len, y) =>
             let hs := split3Cap (y + 1) 12
             Nat.ble 1 (hs.2 % 3) && Nat.beq hs.1 h && Nat.beq len (h + t) &&
             Nat.beq ((hs.2 * (2 ^ hs.1) - 1) % (3 ^ (t + 1))) zMod)
    true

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

def checkRange (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && checkRange f n

lemma checkRange_sound {f : ℕ → Bool} :
    ∀ {n : ℕ}, checkRange f n = true → ∀ k < n, f k = true
  | 0, _, _, hk => by omega
  | n + 1, hok, k, hk => by
      unfold checkRange at hok
      simp only [Bool.and_eq_true] at hok
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
      · exact hok.1
      · exact checkRange_sound hok.2 k hlt

def countRange (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => bIf (f n) 1 0 + countRange f n

def countPassTriples (maxT : ℕ) : ℕ :=
  (List.range 3).foldl (fun acc h =>
    (List.range maxT).foldl (fun acc2 t0 =>
      let t := t0 + 1
      acc2 + countRange (fun z => isCertifiedPassKey h t z) (3 ^ (t + 1))) acc) 0

def countPassBaseKeys (maxT : ℕ) : ℕ :=
  (List.range maxT).foldl (fun acc t0 =>
    let t := t0 + 1
    acc + countRange (fun z => Nat.ble (minHTable t z) 2) (3 ^ (t + 1))) 0

theorem certifiedPassKey_counts :
    countPassBaseKeys 7 = 496 ∧
    countPassTriples 7 = 1272 ∧
    countPassBaseKeys 6 = 270 ∧
    countPassTriples 6 = 681 := by decide +kernel

def checkAllPassKeys (nmTree ozTree : CertBST) (witTree : WitBST) : Bool :=
  checkRange (fun h =>
    checkRange (fun t =>
      bIf (Nat.ble 1 t)
        (checkRange (fun zMod => checkOnePassKey nmTree ozTree witTree h t zMod) (3 ^ (t + 1)))
        true) 8) 3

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

private def nmSub0 : CertBST := .node 61 5 14 5 10 (.node 30 4 43 5 10 (.node 14 3 44 5 10 (.node 6 2 23 3 6 (.node 2 2 2 1 2 (.node 0 1 1 1 2 (.nil) (.node 1 2 1 5 10 (.nil) (.nil))) (.node 4 2 16 3 6 (.node 3 2 13 4 8 (.nil) (.nil)) (.node 5 2 17 2 4 (.nil) (.nil)))) (.node 10 3 26 4 8 (.node 8 3 5 3 6 (.node 7 3 4 1 2 (.nil) (.nil)) (.node 9 3 7 2 4 (.nil) (.nil))) (.node 12 3 37 4 8 (.node 11 3 28 4 8 (.nil) (.nil)) (.node 13 3 41 5 10 (.nil) (.nil))))) (.node 22 3 79 4 8 (.node 18 3 62 5 10 (.node 16 3 49 2 4 (.node 15 3 46 3 6 (.nil) (.nil)) (.node 17 3 56 5 10 (.nil) (.nil))) (.node 20 3 70 3 6 (.node 19 3 67 3 6 (.nil) (.nil)) (.node 21 3 77 4 8 (.nil) (.nil)))) (.node 26 4 10 3 6 (.node 24 4 7 5 10 (.node 23 4 5 5 10 (.nil) (.nil)) (.node 25 4 8 1 2 (.nil) (.nil))) (.node 28 4 14 2 4 (.node 27 4 11 3 6 (.nil) (.nil)) (.node 29 4 17 2 4 (.nil) (.nil)))))) (.node 45 4 143 2 4 (.node 37 4 107 4 8 (.node 33 4 73 4 8 (.node 31 4 47 5 10 (.nil) (.node 32 4 50 5 10 (.nil) (.nil))) (.node 35 4 77 4 8 (.node 34 4 74 4 8 (.nil) (.nil)) (.node 36 4 80 4 8 (.nil) (.nil)))) (.node 41 4 133 4 8 (.node 39 4 118 5 10 (.node 38 4 113 4 8 (.nil) (.nil)) (.node 40 4 119 5 10 (.nil) (.nil))) (.node 43 4 137 4 8 (.node 42 4 134 3 6 (.nil) (.nil)) (.node 44 4 140 3 6 (.nil) (.nil))))) (.node 53 4 206 3 6 (.node 49 4 185 5 10 (.node 47 4 181 5 10 (.node 46 4 163 5 10 (.nil) (.nil)) (.node 48 4 182 5 10 (.nil) (.nil))) (.node 51 4 197 3 6 (.node 50 4 193 5 10 (.nil) (.nil)) (.node 52 4 203 3 6 (.nil) (.nil)))) (.node 57 4 233 4 8 (.node 55 4 227 4 8 (.node 54 4 226 4 8 (.nil) (.nil)) (.node 56 4 230 4 8 (.nil) (.nil))) (.node 59 5 1 5 10 (.node 58 4 241 5 10 (.nil) (.nil)) (.node 60 5 7 5 10 (.nil) (.nil))))))) (.node 92 5 355 5 10 (.node 76 5 136 5 11 (.node 68 5 31 4 8 (.node 64 5 22 3 6 (.node 62 5 16 1 2 (.nil) (.node 63 5 20 3 6 (.nil) (.nil))) (.node 66 5 25 3 6 (.node 65 5 23 4 8 (.nil) (.nil)) (.node 67 5 28 2 4 (.nil) (.nil)))) (.node 72 5 119 5 10 (.node 70 5 37 3 6 (.node 69 5 34 2 4 (.nil) (.nil)) (.node 71 5 43 2 4 (.nil) (.nil))) (.node 74 5 127 5 10 (.node 73 5 121 5 10 (.nil) (.nil)) (.node 75 5 133 5 10 (.nil) (.nil))))) (.node 84 5 232 4 8 (.node 80 5 214 4 8 (.node 78 5 209 4 8 (.node 77 5 142 5 10 (.nil) (.nil)) (.node 79 5 211 4 8 (.nil) (.nil))) (.node 82 5 223 4 8 (.node 81 5 217 4 8 (.nil) (.nil)) (.node 83 5 226 4 8 (.nil) (.nil)))) (.node 88 5 344 5 10 (.node 86 5 325 4 8 (.node 85 5 313 4 8 (.nil) (.nil)) (.node 87 5 331 4 8 (.nil) (.nil))) (.node 90 5 347 5 10 (.node 89 5 346 5 10 (.nil) (.nil)) (.node 91 5 349 5 10 (.nil) (.nil)))))) (.node 107 5 490 5 10 (.node 99 5 397 4 8 (.node 95 5 388 5 10 (.node 93 5 361 5 10 (.nil) (.node 94 5 386 5 10 (.nil) (.nil))) (.node 97 5 391 4 8 (.node 96 5 389 4 8 (.nil) (.nil)) (.node 98 5 394 3 6 (.nil) (.nil)))) (.node 103 5 421 2 4 (.node 101 5 406 3 6 (.node 100 5 403 4 8 (.nil) (.nil)) (.node 102 5 412 3 6 (.nil) (.nil))) (.node 105 5 481 5 10 (.node 104 5 479 5 10 (.nil) (.nil)) (.node 106 5 482 5 10 (.nil) (.nil))))) (.node 115 5 569 5 10 (.node 111 5 538 5 10 (.node 109 5 533 5 10 (.node 108 5 496 5 10 (.nil) (.nil)) (.node 110 5 535 5 10 (.nil) (.nil))) (.node 113 5 547 5 10 (.node 112 5 541 5 11 (.nil) (.nil)) (.node 114 5 550 5 10 (.nil) (.nil)))) (.node 119 5 583 3 6 (.node 117 5 572 5 10 (.node 116 5 571 5 10 (.nil) (.nil)) (.node 118 5 580 5 10 (.nil) (.nil))) (.node 121 5 595 3 6 (.node 120 5 586 5 10 (.nil) (.nil)) (.node 122 5 601 3 6 (.nil) (.nil)))))))
private def nmSub1 : CertBST := .node 185 6 1022 5 10 (.node 154 6 95 3 6 (.node 138 6 43 5 10 (.node 130 5 691 4 8 (.node 126 5 673 4 8 (.node 124 5 668 4 8 (.nil) (.node 125 5 670 4 8 (.nil) (.nil))) (.node 128 5 682 4 8 (.node 127 5 676 4 8 (.nil) (.nil)) (.node 129 5 685 4 8 (.nil) (.nil)))) (.node 134 6 5 5 10 (.node 132 5 715 5 10 (.node 131 5 713 5 10 (.nil) (.nil)) (.node 133 5 721 5 10 (.nil) (.nil))) (.node 136 6 32 1 2 (.node 135 6 28 5 10 (.nil) (.nil)) (.node 137 6 40 3 6 (.nil) (.nil))))) (.node 146 6 59 3 6 (.node 142 6 49 4 8 (.node 140 6 46 4 8 (.node 139 6 44 3 6 (.nil) (.nil)) (.node 141 6 47 5 10 (.nil) (.nil))) (.node 144 6 53 4 8 (.node 143 6 50 3 6 (.nil) (.nil)) (.node 145 6 56 2 4 (.nil) (.nil)))) (.node 150 6 74 3 6 (.node 148 6 65 4 8 (.node 147 6 62 4 8 (.nil) (.nil)) (.node 149 6 68 2 4 (.nil) (.nil))) (.node 152 6 83 3 6 (.node 151 6 77 4 8 (.nil) (.nil)) (.node 153 6 86 2 4 (.nil) (.nil)))))) (.node 169 6 623 4 8 (.node 161 6 371 5 10 (.node 157 6 341 5 10 (.node 155 6 113 2 4 (.nil) (.node 156 6 337 5 10 (.nil) (.nil))) (.node 159 6 353 5 10 (.node 158 6 347 5 10 (.nil) (.nil)) (.node 160 6 365 5 10 (.nil) (.nil)))) (.node 165 6 410 5 10 (.node 163 6 383 5 10 (.node 162 6 380 5 10 (.nil) (.nil)) (.node 164 6 392 5 10 (.nil) (.nil))) (.node 167 6 611 4 8 (.node 166 6 607 4 8 (.nil) (.nil)) (.node 168 6 617 4 8 (.nil) (.nil))))) (.node 177 6 923 4 8 (.node 173 6 650 4 8 (.node 171 6 635 4 8 (.node 170 6 626 4 8 (.nil) (.nil)) (.node 172 6 641 4 8 (.nil) (.nil))) (.node 175 6 662 4 8 (.node 174 6 653 4 8 (.nil) (.nil)) (.node 176 6 680 4 8 (.nil) (.nil)))) (.node 181 6 1012 5 10 (.node 179 6 959 4 8 (.node 178 6 947 4 8 (.nil) (.nil)) (.node 180 6 977 4 8 (.nil) (.nil))) (.node 183 6 1018 5 10 (.node 182 6 1016 5 10 (.nil) (.nil)) (.node 184 6 1021 5 10 (.nil) (.nil))))))) (.node 216 6 1427 5 10 (.node 200 6 1157 4 8 (.node 192 6 1055 5 10 (.node 188 6 1034 5 10 (.node 186 6 1025 5 10 (.nil) (.node 187 6 1031 5 10 (.nil) (.nil))) (.node 190 6 1046 5 10 (.node 189 6 1037 5 10 (.nil) (.nil)) (.node 191 6 1049 5 10 (.nil) (.nil)))) (.node 196 6 1144 5 10 (.node 194 6 1138 5 10 (.node 193 6 1067 5 10 (.nil) (.nil)) (.node 195 6 1142 5 10 (.nil) (.nil))) (.node 198 6 1148 5 10 (.node 197 6 1147 4 8 (.nil) (.nil)) (.node 199 6 1151 4 8 (.nil) (.nil))))) (.node 208 6 1193 4 8 (.node 204 6 1172 5 10 (.node 202 6 1163 4 8 (.node 201 6 1160 5 10 (.nil) (.nil)) (.node 203 6 1166 3 6 (.nil) (.nil))) (.node 206 6 1181 4 8 (.node 205 6 1175 4 8 (.nil) (.nil)) (.node 207 6 1190 3 6 (.nil) (.nil)))) (.node 212 6 1417 5 10 (.node 210 6 1220 3 6 (.node 209 6 1202 3 6 (.nil) (.nil)) (.node 211 6 1247 2 4 (.nil) (.nil))) (.node 214 6 1423 5 10 (.node 213 6 1421 5 10 (.nil) (.nil)) (.node 215 6 1426 5 10 (.nil) (.nil)))))) (.node 232 6 1625 5 10 (.node 224 6 1579 5 10 (.node 220 6 1451 5 10 (.node 218 6 1439 5 10 (.node 217 6 1430 5 10 (.nil) (.nil)) (.node 219 6 1442 5 10 (.nil) (.nil))) (.node 222 6 1460 5 10 (.node 221 6 1454 5 10 (.nil) (.nil)) (.node 223 6 1472 5 10 (.nil) (.nil)))) (.node 228 6 1598 5 10 (.node 226 6 1589 5 10 (.node 225 6 1583 5 10 (.nil) (.nil)) (.node 227 6 1595 5 10 (.nil) (.nil))) (.node 230 6 1613 5 10 (.node 229 6 1607 5 11 (.nil) (.nil)) (.node 231 6 1622 5 10 (.nil) (.nil))))) (.node 240 6 1709 5 10 (.node 236 6 1693 5 10 (.node 234 6 1687 5 10 (.node 233 6 1634 5 10 (.nil) (.nil)) (.node 235 6 1691 5 10 (.nil) (.nil))) (.node 238 6 1697 5 10 (.node 237 6 1696 5 10 (.nil) (.nil)) (.node 239 6 1700 5 10 (.nil) (.nil)))) (.node 244 6 1730 5 10 (.node 242 6 1721 5 10 (.node 241 6 1712 5 10 (.nil) (.nil)) (.node 243 6 1724 5 10 (.nil) (.nil))) (.node 246 6 1742 5 10 (.node 245 6 1733 3 6 (.nil) (.nil)) (.node 247 6 1757 3 6 (.nil) (.nil)))))))
private def nmSub2 : CertBST := .node 310 7 979 5 10 (.node 279 7 98 4 8 (.node 263 6 2123 5 10 (.node 255 6 2003 4 8 (.node 251 6 1984 4 8 (.node 249 6 1787 3 6 (.nil) (.node 250 6 1814 3 6 (.nil) (.nil))) (.node 253 6 1994 4 8 (.node 252 6 1988 4 8 (.nil) (.nil)) (.node 254 6 2000 4 8 (.nil) (.nil)))) (.node 259 6 2030 4 8 (.node 257 6 2018 4 8 (.node 256 6 2012 4 8 (.nil) (.nil)) (.node 258 6 2027 4 8 (.nil) (.nil))) (.node 261 6 2057 4 8 (.node 260 6 2039 4 8 (.nil) (.nil)) (.node 262 6 2119 5 10 (.nil) (.nil))))) (.node 271 7 64 1 2 (.node 267 6 2153 5 10 (.node 265 6 2135 5 10 (.node 264 6 2129 5 10 (.nil) (.nil)) (.node 266 6 2147 5 10 (.nil) (.nil))) (.node 269 6 2174 5 10 (.node 268 6 2162 5 10 (.nil) (.nil)) (.node 270 7 56 5 10 (.nil) (.nil)))) (.node 275 7 89 5 10 (.node 273 7 86 5 10 (.node 272 7 80 3 6 (.nil) (.nil)) (.node 274 7 88 3 6 (.nil) (.nil))) (.node 277 7 94 5 10 (.node 276 7 92 4 8 (.nil) (.nil)) (.node 278 7 97 5 10 (.nil) (.nil)))))) (.node 294 7 145 3 6 (.node 286 7 115 4 8 (.node 282 7 106 4 8 (.node 280 7 100 3 6 (.nil) (.node 281 7 101 5 10 (.nil) (.nil))) (.node 284 7 109 5 10 (.node 283 7 107 4 8 (.nil) (.nil)) (.node 285 7 112 2 4 (.nil) (.nil)))) (.node 290 7 130 4 8 (.node 288 7 124 4 8 (.node 287 7 118 3 6 (.nil) (.nil)) (.node 289 7 127 4 8 (.nil) (.nil))) (.node 292 7 136 2 4 (.node 291 7 133 5 10 (.nil) (.nil)) (.node 293 7 139 4 8 (.nil) (.nil))))) (.node 302 7 190 3 6 (.node 298 7 163 4 8 (.node 296 7 154 4 8 (.node 295 7 148 3 6 (.nil) (.nil)) (.node 297 7 157 5 10 (.nil) (.nil))) (.node 300 7 172 2 4 (.node 299 7 166 3 6 (.nil) (.nil)) (.node 301 7 175 4 8 (.nil) (.nil)))) (.node 306 7 226 2 4 (.node 304 7 199 4 8 (.node 303 7 193 3 6 (.nil) (.nil)) (.node 305 7 217 3 6 (.nil) (.nil))) (.node 308 7 307 2 4 (.node 307 7 253 3 6 (.nil) (.nil)) (.node 309 7 971 5 10 (.nil) (.nil))))))) (.node 341 7 2785 4 8 (.node 325 7 1789 4 8 (.node 317 7 1063 5 10 (.node 313 7 1009 5 10 (.node 311 7 991 5 10 (.nil) (.node 312 7 1003 5 10 (.nil) (.nil))) (.node 315 7 1039 5 10 (.node 314 7 1027 5 10 (.nil) (.nil)) (.node 316 7 1057 5 10 (.nil) (.nil)))) (.node 321 7 1117 5 10 (.node 319 7 1084 5 10 (.node 318 7 1081 5 10 (.nil) (.nil)) (.node 320 7 1108 5 10 (.nil) (.nil))) (.node 323 7 1198 5 10 (.node 322 7 1144 5 10 (.nil) (.nil)) (.node 324 7 1781 4 8 (.nil) (.nil))))) (.node 333 7 1873 4 8 (.node 329 7 1837 4 8 (.node 327 7 1813 4 8 (.node 326 7 1801 4 8 (.nil) (.nil)) (.node 328 7 1819 4 8 (.nil) (.nil))) (.node 331 7 1849 4 8 (.node 330 7 1846 4 8 (.nil) (.nil)) (.node 332 7 1867 4 8 (.nil) (.nil)))) (.node 337 7 1927 4 8 (.node 335 7 1894 4 8 (.node 334 7 1891 4 8 (.nil) (.nil)) (.node 336 7 1918 4 8 (.nil) (.nil))) (.node 339 7 2008 4 8 (.node 338 7 1954 4 8 (.nil) (.nil)) (.node 340 7 2737 4 8 (.nil) (.nil)))))) (.node 356 7 3046 5 10 (.node 348 7 3014 5 10 (.node 344 7 2899 4 8 (.node 342 7 2809 4 8 (.nil) (.node 343 7 2845 4 8 (.nil) (.nil))) (.node 346 7 3004 5 10 (.node 345 7 2996 5 10 (.nil) (.nil)) (.node 347 7 3008 5 10 (.nil) (.nil)))) (.node 352 7 3031 5 10 (.node 350 7 3022 5 10 (.node 349 7 3016 5 10 (.nil) (.nil)) (.node 351 7 3023 5 10 (.nil) (.nil))) (.node 354 7 3040 5 10 (.node 353 7 3034 5 10 (.nil) (.nil)) (.node 355 7 3043 5 10 (.nil) (.nil))))) (.node 364 7 3106 5 10 (.node 360 7 3070 5 10 (.node 358 7 3061 5 10 (.node 357 7 3055 5 10 (.nil) (.nil)) (.node 359 7 3064 5 10 (.nil) (.nil))) (.node 362 7 3082 5 10 (.node 361 7 3079 5 10 (.nil) (.nil)) (.node 363 7 3091 5 10 (.nil) (.nil)))) (.node 368 7 3169 5 10 (.node 366 7 3115 5 10 (.node 365 7 3109 5 10 (.nil) (.nil)) (.node 367 7 3133 5 10 (.nil) (.nil))) (.node 370 7 3382 5 10 (.node 369 7 3374 5 10 (.nil) (.nil)) (.node 371 7 3386 5 10 (.nil) (.nil)))))))
private def nmSub3 : CertBST := .node 434 7 4834 5 10 (.node 403 7 4231 5 10 (.node 387 7 3466 3 6 (.node 379 7 3421 4 8 (.node 375 7 3401 4 8 (.node 373 7 3394 5 10 (.nil) (.node 374 7 3400 5 10 (.nil) (.nil))) (.node 377 7 3412 5 10 (.node 376 7 3409 4 8 (.nil) (.nil)) (.node 378 7 3418 5 10 (.nil) (.nil)))) (.node 383 7 3442 5 10 (.node 381 7 3433 4 8 (.node 380 7 3424 5 10 (.nil) (.nil)) (.node 382 7 3439 4 8 (.nil) (.nil))) (.node 385 7 3457 4 8 (.node 384 7 3448 5 10 (.nil) (.nil)) (.node 386 7 3460 5 10 (.nil) (.nil))))) (.node 395 7 3547 4 8 (.node 391 7 3493 4 8 (.node 389 7 3484 5 10 (.node 388 7 3469 4 8 (.nil) (.nil)) (.node 390 7 3487 4 8 (.nil) (.nil))) (.node 393 7 3514 3 6 (.node 392 7 3511 4 8 (.nil) (.nil)) (.node 394 7 3538 3 6 (.nil) (.nil)))) (.node 399 7 4211 5 10 (.node 397 7 3628 3 6 (.node 396 7 3574 3 6 (.nil) (.nil)) (.node 398 7 3709 2 4 (.nil) (.nil))) (.node 401 7 4223 5 10 (.node 400 7 4219 5 10 (.nil) (.nil)) (.node 402 7 4229 5 10 (.nil) (.nil)))))) (.node 418 7 4324 5 10 (.node 410 7 4261 5 10 (.node 406 7 4246 5 10 (.node 404 7 4237 5 10 (.nil) (.node 405 7 4238 5 10 (.nil) (.nil))) (.node 408 7 4255 5 10 (.node 407 7 4249 5 10 (.nil) (.nil)) (.node 409 7 4258 5 10 (.nil) (.nil)))) (.node 414 7 4294 5 10 (.node 412 7 4279 5 10 (.node 411 7 4270 5 10 (.nil) (.nil)) (.node 413 7 4285 5 10 (.nil) (.nil))) (.node 416 7 4306 5 10 (.node 415 7 4297 5 10 (.nil) (.nil)) (.node 417 7 4321 5 10 (.nil) (.nil))))) (.node 426 7 4735 5 10 (.node 422 7 4697 5 10 (.node 420 7 4348 5 10 (.node 419 7 4330 5 10 (.nil) (.nil)) (.node 421 7 4384 5 10 (.nil) (.nil))) (.node 424 7 4717 5 10 (.node 423 7 4705 5 10 (.nil) (.nil)) (.node 425 7 4729 5 10 (.nil) (.nil)))) (.node 430 7 4783 5 10 (.node 428 7 4762 5 10 (.node 427 7 4753 5 10 (.nil) (.nil)) (.node 429 7 4765 5 10 (.nil) (.nil))) (.node 432 7 4807 5 10 (.node 431 7 4789 5 11 (.nil) (.nil)) (.node 433 7 4810 5 10 (.nil) (.nil))))))) (.node 465 7 5410 3 6 (.node 449 7 5080 5 10 (.node 441 7 5041 5 10 (.node 437 7 5021 5 10 (.node 435 7 4843 5 10 (.nil) (.node 436 7 4870 5 10 (.nil) (.nil))) (.node 439 7 5033 5 10 (.node 438 7 5029 5 10 (.nil) (.nil)) (.node 440 7 5039 5 10 (.nil) (.nil)))) (.node 445 7 5059 5 10 (.node 443 7 5048 5 10 (.node 442 7 5047 5 10 (.nil) (.nil)) (.node 444 7 5056 5 10 (.nil) (.nil))) (.node 447 7 5068 5 10 (.node 446 7 5065 5 10 (.nil) (.nil)) (.node 448 7 5071 5 10 (.nil) (.nil))))) (.node 457 7 5140 5 10 (.node 453 7 5107 5 10 (.node 451 7 5095 5 10 (.node 450 7 5089 5 10 (.nil) (.nil)) (.node 452 7 5104 5 10 (.nil) (.nil))) (.node 455 7 5131 5 10 (.node 454 7 5116 5 10 (.nil) (.nil)) (.node 456 7 5134 5 10 (.nil) (.nil)))) (.node 461 7 5215 3 6 (.node 459 7 5167 3 6 (.node 458 7 5158 5 10 (.nil) (.nil)) (.node 460 7 5194 5 10 (.nil) (.nil))) (.node 463 7 5275 3 6 (.node 462 7 5239 3 6 (.nil) (.nil)) (.node 464 7 5329 3 6 (.nil) (.nil)))))) (.node 481 7 6139 4 8 (.node 473 7 5980 4 8 (.node 469 7 5944 4 8 (.node 467 7 5920 4 8 (.node 466 7 5912 4 8 (.nil) (.nil)) (.node 468 7 5932 4 8 (.nil) (.nil))) (.node 471 7 5968 4 8 (.node 470 7 5950 4 8 (.nil) (.nil)) (.node 472 7 5977 4 8 (.nil) (.nil)))) (.node 477 7 6025 4 8 (.node 475 7 6004 4 8 (.node 474 7 5998 4 8 (.nil) (.nil)) (.node 476 7 6022 4 8 (.nil) (.nil))) (.node 479 7 6058 4 8 (.node 478 7 6049 4 8 (.nil) (.nil)) (.node 480 7 6085 4 8 (.nil) (.nil))))) (.node 489 7 6403 5 10 (.node 485 7 6349 5 10 (.node 483 7 6325 5 10 (.node 482 7 6317 5 10 (.nil) (.nil)) (.node 484 7 6337 5 10 (.nil) (.nil))) (.node 487 7 6373 5 10 (.node 486 7 6355 5 10 (.nil) (.nil)) (.node 488 7 6385 5 10 (.nil) (.nil)))) (.node 493 7 6454 5 10 (.node 491 7 6427 5 10 (.node 490 7 6409 5 10 (.nil) (.nil)) (.node 492 7 6430 5 10 (.nil) (.nil))) (.node 495 7 6544 5 10 (.node 494 7 6490 5 10 (.nil) (.nil)) (.node 496 8 128 1 2 (.nil) (.nil)))))))

private def nmBST : CertBST :=
  .node 248 6 1769 3 6
    (.node 123 5 610 3 6 nmSub0 nmSub1)
    (.node 372 7 3392 5 10 nmSub2 nmSub3)

private lemma nmSub0_ok : checkAllCertBST checkNmTuple nmSub0 = true := by decide +kernel
private lemma nmSub1_ok : checkAllCertBST checkNmTuple nmSub1 = true := by decide +kernel
private lemma nmSub2_ok : checkAllCertBST checkNmTuple nmSub2 = true := by decide +kernel
private lemma nmSub3_ok : checkAllCertBST checkNmTuple nmSub3 = true := by decide +kernel
private lemma nmPivots_ok :
    (checkNmTuple 6 1769 3 6 &&
     checkNmTuple 5 610 3 6 &&
     checkNmTuple 7 3392 5 10) = true := by decide +kernel

private lemma nm_certs_ok : checkAllCertBST checkNmTuple nmBST = true := by
  have hpiv := nmPivots_ok
  unfold nmBST
  simp only [checkAllCertBST, nmSub0_ok, nmSub1_ok, nmSub2_ok, nmSub3_ok, Bool.and_true]
  simp only [Bool.and_eq_true] at hpiv ⊢
  exact ⟨⟨hpiv.1.1, hpiv.1.2⟩, hpiv.2⟩

private def ozSub0 : CertBST := .node 123 4 215 4 5 (.node 61 4 7 5 6 (.node 30 3 22 3 4 (.node 14 2 13 4 5 (.node 6 1 8 3 4 (.node 2 1 2 4 5 (.node 0 0 2 1 2 (.nil) (.node 1 1 1 1 2 (.nil) (.nil))) (.node 4 1 5 5 7 (.node 3 1 4 2 3 (.nil) (.nil)) (.node 5 1 7 3 4 (.nil) (.nil)))) (.node 10 2 5 4 5 (.node 8 2 2 1 2 (.node 7 2 1 5 6 (.nil) (.nil)) (.node 9 2 4 5 6 (.nil) (.nil))) (.node 12 2 8 3 4 (.node 11 2 7 5 7 (.nil) (.nil)) (.node 13 2 11 2 3 (.nil) (.nil))))) (.node 22 2 26 4 5 (.node 18 2 20 3 4 (.node 16 2 16 3 4 (.node 15 2 14 4 5 (.nil) (.nil)) (.node 17 2 17 2 3 (.nil) (.nil))) (.node 20 2 23 3 4 (.node 19 2 22 5 6 (.nil) (.nil)) (.node 21 2 25 4 5 (.nil) (.nil)))) (.node 26 3 10 5 6 (.node 24 3 5 3 4 (.node 23 3 4 1 2 (.nil) (.nil)) (.node 25 3 7 2 3 (.nil) (.nil))) (.node 28 3 16 4 5 (.node 27 3 13 4 5 (.nil) (.nil)) (.node 29 3 19 5 7 (.nil) (.nil)))))) (.node 45 3 52 5 6 (.node 37 3 37 4 5 (.node 33 3 28 4 5 (.node 31 3 25 5 6 (.nil) (.node 32 3 26 4 5 (.nil) (.nil))) (.node 35 3 32 4 5 (.node 34 3 31 2 3 (.nil) (.nil)) (.node 36 3 34 4 5 (.nil) (.nil)))) (.node 41 3 44 5 6 (.node 39 3 41 5 6 (.node 38 3 40 4 5 (.nil) (.nil)) (.node 40 3 43 5 7 (.nil) (.nil))) (.node 43 3 49 2 3 (.node 42 3 46 3 4 (.nil) (.nil)) (.node 44 3 50 5 6 (.nil) (.nil))))) (.node 53 3 70 3 4 (.node 49 3 61 3 4 (.node 47 3 58 3 4 (.node 46 3 56 5 6 (.nil) (.nil)) (.node 48 3 59 5 7 (.nil) (.nil))) (.node 51 3 64 5 6 (.node 50 3 62 5 6 (.nil) (.nil)) (.node 52 3 67 3 4 (.nil) (.nil)))) (.node 57 3 79 4 5 (.node 55 3 76 4 5 (.node 54 3 73 4 5 (.nil) (.nil)) (.node 56 3 77 4 5 (.nil) (.nil))) (.node 59 4 2 5 6 (.node 58 3 80 5 6 (.nil) (.nil)) (.node 60 4 5 5 6 (.nil) (.nil))))))) (.node 92 4 113 4 5 (.node 76 4 53 5 7 (.node 68 4 32 5 6 (.node 64 4 11 3 4 (.node 62 4 8 1 2 (.nil) (.node 63 4 10 3 4 (.nil) (.nil))) (.node 66 4 17 2 3 (.node 65 4 14 2 3 (.nil) (.nil)) (.node 67 4 26 5 6 (.nil) (.nil)))) (.node 72 4 44 4 5 (.node 70 4 41 4 5 (.node 69 4 35 4 5 (.nil) (.nil)) (.node 71 4 43 5 6 (.nil) (.nil))) (.node 74 4 50 5 6 (.node 73 4 47 5 6 (.nil) (.nil)) (.node 75 4 52 5 6 (.nil) (.nil))))) (.node 84 4 77 4 5 (.node 80 4 68 5 6 (.node 78 4 59 5 7 (.node 77 4 56 5 6 (.nil) (.nil)) (.node 79 4 62 3 4 (.nil) (.nil))) (.node 82 4 73 4 5 (.node 81 4 71 5 6 (.nil) (.nil)) (.node 83 4 74 4 5 (.nil) (.nil)))) (.node 88 4 92 4 5 (.node 86 4 89 2 3 (.node 85 4 80 4 5 (.nil) (.nil)) (.node 87 4 91 4 5 (.nil) (.nil))) (.node 90 4 98 4 5 (.node 89 4 95 4 5 (.nil) (.nil)) (.node 91 4 107 4 5 (.nil) (.nil)))))) (.node 107 4 163 5 6 (.node 99 4 134 3 4 (.node 95 4 119 5 6 (.node 93 4 116 4 5 (.nil) (.node 94 4 118 5 6 (.nil) (.nil))) (.node 97 4 125 5 7 (.node 96 4 122 5 7 (.nil) (.nil)) (.node 98 4 133 4 5 (.nil) (.nil)))) (.node 103 4 145 5 6 (.node 101 4 140 3 4 (.node 100 4 137 4 5 (.nil) (.nil)) (.node 102 4 143 2 3 (.nil) (.nil))) (.node 105 4 149 5 6 (.node 104 4 146 5 6 (.nil) (.nil)) (.node 106 4 152 5 6 (.nil) (.nil))))) (.node 115 4 182 5 6 (.node 111 4 173 5 7 (.node 109 4 170 3 4 (.node 108 4 164 5 6 (.nil) (.nil)) (.node 110 4 172 5 7 (.nil) (.nil))) (.node 113 4 179 3 4 (.node 112 4 176 3 4 (.nil) (.nil)) (.node 114 4 181 5 6 (.nil) (.nil)))) (.node 119 4 194 5 6 (.node 117 4 188 5 6 (.node 116 4 185 5 6 (.nil) (.nil)) (.node 118 4 193 5 6 (.nil) (.nil))) (.node 121 4 203 3 4 (.node 120 4 197 3 4 (.nil) (.nil)) (.node 122 4 206 3 4 (.nil) (.nil)))))))) (.node 185 5 286 4 5 (.node 154 5 121 5 6 (.node 138 5 20 3 4 (.node 130 4 235 5 6 (.node 126 4 226 4 5 (.node 124 4 221 4 5 (.nil) (.node 125 4 224 4 5 (.nil) (.nil))) (.node 128 4 230 4 5 (.node 127 4 227 4 5 (.nil) (.nil)) (.node 129 4 233 4 5 (.nil) (.nil)))) (.node 134 5 1 5 6 (.node 132 4 239 5 6 (.node 131 4 236 5 6 (.nil) (.nil)) (.node 133 4 241 5 6 (.nil) (.nil))) (.node 136 5 14 5 6 (.node 135 5 7 5 6 (.nil) (.nil)) (.node 137 5 16 1 2 (.nil) (.nil))))) (.node 146 5 43 2 3 (.node 142 5 28 2 3 (.node 140 5 23 4 5 (.node 139 5 22 3 4 (.nil) (.nil)) (.node 141 5 25 3 4 (.nil) (.nil))) (.node 144 5 34 2 3 (.node 143 5 31 4 5 (.nil) (.nil)) (.node 145 5 37 3 4 (.nil) (.nil)))) (.node 150 5 97 4 5 (.node 148 5 82 5 6 (.node 147 5 70 5 6 (.nil) (.nil)) (.node 149 5 88 5 6 (.nil) (.nil))) (.node 152 5 115 4 5 (.node 151 5 109 4 5 (.nil) (.nil)) (.node 153 5 119 5 6 (.nil) (.nil)))))) (.node 169 5 196 5 6 (.node 161 5 148 5 6 (.node 157 5 133 5 6 (.node 155 5 124 4 5 (.nil) (.node 156 5 127 5 6 (.nil) (.nil))) (.node 159 5 142 5 6 (.node 158 5 136 5 6 (.nil) (.nil)) (.node 160 5 146 5 6 (.nil) (.nil)))) (.node 165 5 163 5 7 (.node 163 5 154 5 6 (.node 162 5 151 5 7 (.nil) (.nil)) (.node 164 5 160 5 6 (.nil) (.nil))) (.node 167 5 178 3 4 (.node 166 5 169 5 7 (.nil) (.nil)) (.node 168 5 190 5 6 (.nil) (.nil))))) (.node 177 5 232 4 5 (.node 173 5 214 4 5 (.node 171 5 209 4 5 (.node 170 5 205 5 6 (.nil) (.nil)) (.node 172 5 211 4 5 (.nil) (.nil))) (.node 175 5 223 4 5 (.node 174 5 217 4 5 (.nil) (.nil)) (.node 176 5 226 4 5 (.nil) (.nil)))) (.node 181 5 268 4 5 (.node 179 5 263 4 5 (.node 178 5 259 2 3 (.nil) (.nil)) (.node 180 5 265 4 5 (.nil) (.nil))) (.node 183 5 277 4 5 (.node 182 5 271 4 5 (.nil) (.nil)) (.node 184 5 280 4 5 (.nil) (.nil))))))) (.node 216 5 479 5 6 (.node 200 5 388 5 6 (.node 192 5 347 5 6 (.node 188 5 331 4 5 (.node 186 5 313 4 5 (.nil) (.node 187 5 325 4 5 (.nil) (.nil))) (.node 190 5 344 5 6 (.node 189 5 340 4 5 (.nil) (.nil)) (.node 191 5 346 5 6 (.nil) (.nil)))) (.node 196 5 358 5 7 (.node 194 5 352 5 7 (.node 193 5 349 5 6 (.nil) (.nil)) (.node 195 5 355 5 6 (.nil) (.nil))) (.node 198 5 367 5 7 (.node 197 5 361 5 6 (.nil) (.nil)) (.node 199 5 386 5 6 (.nil) (.nil))))) (.node 208 5 421 2 3 (.node 204 5 397 4 5 (.node 202 5 391 4 5 (.node 201 5 389 4 5 (.nil) (.nil)) (.node 203 5 394 3 4 (.nil) (.nil))) (.node 206 5 406 3 4 (.node 205 5 403 4 5 (.nil) (.nil)) (.node 207 5 412 3 4 (.nil) (.nil)))) (.node 212 5 433 5 6 (.node 210 5 427 5 6 (.node 209 5 425 5 6 (.nil) (.nil)) (.node 211 5 430 5 6 (.nil) (.nil))) (.node 214 5 442 5 6 (.node 213 5 439 5 6 (.nil) (.nil)) (.node 215 5 448 5 6 (.nil) (.nil)))))) (.node 232 5 533 5 6 (.node 224 5 508 5 7 (.node 220 5 490 5 6 (.node 218 5 482 5 6 (.node 217 5 481 5 6 (.nil) (.nil)) (.node 219 5 484 5 6 (.nil) (.nil))) (.node 222 5 502 3 4 (.node 221 5 496 5 6 (.nil) (.nil)) (.node 223 5 506 5 7 (.nil) (.nil)))) (.node 228 5 517 5 6 (.node 226 5 511 5 7 (.node 225 5 509 5 6 (.nil) (.nil)) (.node 227 5 514 3 4 (.nil) (.nil))) (.node 230 5 523 5 7 (.node 229 5 520 3 4 (.nil) (.nil)) (.node 231 5 529 3 4 (.nil) (.nil))))) (.node 240 5 571 5 6 (.node 236 5 547 5 6 (.node 234 5 538 5 6 (.node 233 5 535 5 6 (.nil) (.nil)) (.node 235 5 541 5 6 (.nil) (.nil))) (.node 238 5 556 5 6 (.node 237 5 550 5 6 (.nil) (.nil)) (.node 239 5 569 5 6 (.nil) (.nil)))) (.node 244 5 583 3 4 (.node 242 5 574 5 6 (.node 241 5 572 5 6 (.nil) (.nil)) (.node 243 5 580 5 6 (.nil) (.nil))) (.node 246 5 595 3 4 (.node 245 5 586 5 6 (.nil) (.nil)) (.node 247 5 601 3 4 (.nil) (.nil))))))))
private def ozSub1 : CertBST := .node 372 6 1138 5 6 (.node 310 6 410 5 6 (.node 279 6 50 3 4 (.node 263 5 703 5 6 (.node 255 5 673 4 5 (.node 251 5 655 4 5 (.node 249 5 637 4 5 (.nil) (.node 250 5 649 4 5 (.nil) (.nil))) (.node 253 5 668 4 5 (.node 252 5 664 4 5 (.nil) (.nil)) (.node 254 5 670 4 5 (.nil) (.nil)))) (.node 259 5 691 4 5 (.node 257 5 682 4 5 (.node 256 5 676 4 5 (.nil) (.nil)) (.node 258 5 685 4 5 (.nil) (.nil))) (.node 261 5 697 5 6 (.node 260 5 695 5 6 (.nil) (.nil)) (.node 262 5 700 5 6 (.nil) (.nil))))) (.node 271 6 28 5 6 (.node 267 5 715 5 6 (.node 265 5 712 5 6 (.node 264 5 709 5 6 (.nil) (.nil)) (.node 266 5 713 5 6 (.nil) (.nil))) (.node 269 5 727 5 6 (.node 268 5 721 5 6 (.nil) (.nil)) (.node 270 6 5 5 6 (.nil) (.nil)))) (.node 275 6 44 3 4 (.node 273 6 40 3 4 (.node 272 6 32 1 2 (.nil) (.nil)) (.node 274 6 43 5 6 (.nil) (.nil))) (.node 277 6 47 5 6 (.node 276 6 46 4 5 (.nil) (.nil)) (.node 278 6 49 4 5 (.nil) (.nil)))))) (.node 294 6 230 5 6 (.node 286 6 74 3 4 (.node 282 6 59 3 4 (.node 280 6 53 4 5 (.nil) (.node 281 6 56 2 3 (.nil) (.nil))) (.node 284 6 65 4 5 (.node 283 6 62 4 5 (.nil) (.nil)) (.node 285 6 68 2 3 (.nil) (.nil)))) (.node 290 6 95 3 4 (.node 288 6 83 3 4 (.node 287 6 77 4 5 (.nil) (.nil)) (.node 289 6 86 2 3 (.nil) (.nil))) (.node 292 6 194 5 6 (.node 291 6 113 2 3 (.nil) (.nil)) (.node 293 6 218 5 6 (.nil) (.nil))))) (.node 302 6 347 5 6 (.node 298 6 311 4 5 (.node 296 6 275 4 5 (.node 295 6 248 5 6 (.nil) (.nil)) (.node 297 6 299 4 5 (.nil) (.nil))) (.node 300 6 337 5 6 (.node 299 6 329 4 5 (.nil) (.nil)) (.node 301 6 341 5 6 (.nil) (.nil)))) (.node 306 6 371 5 6 (.node 304 6 356 4 5 (.node 303 6 353 5 6 (.nil) (.nil)) (.node 305 6 365 5 6 (.nil) (.nil))) (.node 308 6 383 5 6 (.node 307 6 380 5 6 (.nil) (.nil)) (.node 309 6 392 5 6 (.nil) (.nil))))))) (.node 341 6 779 4 5 (.node 325 6 572 5 6 (.node 317 6 452 5 6 (.node 313 6 428 5 6 (.node 311 6 418 5 6 (.nil) (.node 312 6 422 5 6 (.nil) (.nil))) (.node 315 6 437 5 7 (.node 314 6 434 5 6 (.nil) (.nil)) (.node 316 6 446 5 6 (.nil) (.nil)))) (.node 321 6 491 5 7 (.node 319 6 464 5 6 (.node 318 6 461 5 7 (.nil) (.nil)) (.node 320 6 473 5 7 (.nil) (.nil))) (.node 323 6 542 5 6 (.node 322 6 518 3 4 (.nil) (.nil)) (.node 324 6 554 5 6 (.nil) (.nil))))) (.node 333 6 641 4 5 (.node 329 6 617 4 5 (.node 327 6 607 4 5 (.node 326 6 599 5 6 (.nil) (.nil)) (.node 328 6 611 4 5 (.nil) (.nil))) (.node 331 6 626 4 5 (.node 330 6 623 4 5 (.nil) (.nil)) (.node 332 6 635 4 5 (.nil) (.nil)))) (.node 337 6 680 4 5 (.node 335 6 653 4 5 (.node 334 6 650 4 5 (.nil) (.nil)) (.node 336 6 662 4 5 (.nil) (.nil))) (.node 339 6 769 4 5 (.node 338 6 761 2 3 (.nil) (.nil)) (.node 340 6 773 4 5 (.nil) (.nil)))))) (.node 356 6 1016 5 6 (.node 348 6 824 4 5 (.node 344 6 797 4 5 (.node 342 6 785 4 5 (.nil) (.node 343 6 788 4 5 (.nil) (.nil))) (.node 346 6 812 4 5 (.node 345 6 803 4 5 (.nil) (.nil)) (.node 347 6 815 4 5 (.nil) (.nil)))) (.node 352 6 959 4 5 (.node 350 6 923 4 5 (.node 349 6 842 4 5 (.nil) (.nil)) (.node 351 6 947 4 5 (.nil) (.nil))) (.node 354 6 1004 4 5 (.node 353 6 977 4 5 (.nil) (.nil)) (.node 355 6 1012 5 6 (.nil) (.nil))))) (.node 364 6 1037 5 6 (.node 360 6 1025 5 6 (.node 358 6 1021 5 6 (.node 357 6 1018 5 6 (.nil) (.nil)) (.node 359 6 1022 5 6 (.nil) (.nil))) (.node 362 6 1031 5 6 (.node 361 6 1028 5 7 (.nil) (.nil)) (.node 363 6 1034 5 6 (.nil) (.nil)))) (.node 368 6 1055 5 6 (.node 366 6 1046 5 6 (.node 365 6 1040 5 7 (.nil) (.nil)) (.node 367 6 1049 5 6 (.nil) (.nil))) (.node 370 6 1067 5 6 (.node 369 6 1058 5 7 (.nil) (.nil)) (.node 371 6 1085 5 7 (.nil) (.nil)))))))) (.node 434 6 1589 5 6 (.node 403 6 1423 5 6 (.node 387 6 1202 3 4 (.node 379 6 1160 5 6 (.node 375 6 1147 4 5 (.node 373 6 1142 5 6 (.nil) (.node 374 6 1144 5 6 (.nil) (.nil))) (.node 377 6 1151 4 5 (.node 376 6 1148 5 6 (.nil) (.nil)) (.node 378 6 1157 4 5 (.nil) (.nil)))) (.node 383 6 1175 4 5 (.node 381 6 1166 3 4 (.node 380 6 1163 4 5 (.nil) (.nil)) (.node 382 6 1172 5 6 (.nil) (.nil))) (.node 385 6 1190 3 4 (.node 384 6 1181 4 5 (.nil) (.nil)) (.node 386 6 1193 4 5 (.nil) (.nil))))) (.node 395 6 1283 5 6 (.node 391 6 1259 5 6 (.node 389 6 1247 2 3 (.node 388 6 1220 3 4 (.nil) (.nil)) (.node 390 6 1255 5 6 (.nil) (.nil))) (.node 393 6 1271 5 6 (.node 392 6 1265 5 6 (.nil) (.nil)) (.node 394 6 1274 5 6 (.nil) (.nil)))) (.node 399 6 1310 5 6 (.node 397 6 1298 5 6 (.node 396 6 1289 5 6 (.nil) (.nil)) (.node 398 6 1301 5 6 (.nil) (.nil))) (.node 401 6 1417 5 6 (.node 400 6 1328 5 6 (.nil) (.nil)) (.node 402 6 1421 5 6 (.nil) (.nil)))))) (.node 418 6 1507 5 6 (.node 410 6 1451 5 6 (.node 406 6 1430 5 6 (.node 404 6 1426 5 6 (.nil) (.node 405 6 1427 5 6 (.nil) (.nil))) (.node 408 6 1439 5 6 (.node 407 6 1436 5 6 (.nil) (.nil)) (.node 409 6 1442 5 6 (.nil) (.nil)))) (.node 414 6 1490 3 4 (.node 412 6 1460 5 6 (.node 411 6 1454 5 6 (.nil) (.nil)) (.node 413 6 1472 5 6 (.nil) (.nil))) (.node 416 6 1502 5 7 (.node 415 6 1498 5 7 (.nil) (.nil)) (.node 417 6 1504 5 6 (.nil) (.nil))))) (.node 426 6 1532 5 7 (.node 422 6 1517 5 7 (.node 420 6 1511 5 6 (.node 419 6 1508 5 7 (.nil) (.nil)) (.node 421 6 1514 3 4 (.nil) (.nil))) (.node 424 6 1523 5 6 (.node 423 6 1520 5 6 (.nil) (.nil)) (.node 425 6 1526 3 4 (.nil) (.nil)))) (.node 430 6 1553 5 7 (.node 428 6 1541 5 7 (.node 427 6 1535 5 6 (.nil) (.nil)) (.node 429 6 1544 3 4 (.nil) (.nil))) (.node 432 6 1579 5 6 (.node 431 6 1571 3 4 (.nil) (.nil)) (.node 433 6 1583 5 6 (.nil) (.nil))))))) (.node 465 6 1976 4 5 (.node 449 6 1706 5 6 (.node 441 6 1634 5 6 (.node 437 6 1607 5 6 (.node 435 6 1595 5 6 (.nil) (.node 436 6 1598 5 6 (.nil) (.nil))) (.node 439 6 1622 5 6 (.node 438 6 1613 5 6 (.nil) (.nil)) (.node 440 6 1625 5 6 (.nil) (.nil)))) (.node 445 6 1693 5 6 (.node 443 6 1687 5 6 (.node 442 6 1652 5 6 (.nil) (.nil)) (.node 444 6 1691 5 6 (.nil) (.nil))) (.node 447 6 1697 5 6 (.node 446 6 1696 5 6 (.nil) (.nil)) (.node 448 6 1700 5 6 (.nil) (.nil))))) (.node 457 6 1757 3 4 (.node 453 6 1724 5 6 (.node 451 6 1712 5 6 (.node 450 6 1709 5 6 (.nil) (.nil)) (.node 452 6 1721 5 6 (.nil) (.nil))) (.node 455 6 1733 3 4 (.node 454 6 1730 5 6 (.nil) (.nil)) (.node 456 6 1742 5 6 (.nil) (.nil)))) (.node 461 6 1895 4 5 (.node 459 6 1787 3 4 (.node 458 6 1769 3 4 (.nil) (.nil)) (.node 460 6 1814 3 4 (.nil) (.nil))) (.node 463 6 1931 4 5 (.node 462 6 1919 4 5 (.nil) (.nil)) (.node 464 6 1949 4 5 (.nil) (.nil)))))) (.node 481 6 2084 5 6 (.node 473 6 2027 4 5 (.node 469 6 2000 4 5 (.node 467 6 1988 4 5 (.node 466 6 1984 4 5 (.nil) (.nil)) (.node 468 6 1994 4 5 (.nil) (.nil))) (.node 471 6 2012 4 5 (.node 470 6 2003 4 5 (.nil) (.nil)) (.node 472 6 2018 4 5 (.nil) (.nil)))) (.node 477 6 2065 5 6 (.node 475 6 2039 4 5 (.node 474 6 2030 4 5 (.nil) (.nil)) (.node 476 6 2057 4 5 (.nil) (.nil))) (.node 479 6 2075 5 6 (.node 478 6 2069 5 6 (.nil) (.nil)) (.node 480 6 2081 5 6 (.nil) (.nil))))) (.node 489 6 2129 5 6 (.node 485 6 2111 5 6 (.node 483 6 2099 5 6 (.node 482 6 2093 5 6 (.nil) (.nil)) (.node 484 6 2108 5 6 (.nil) (.nil))) (.node 487 6 2120 5 6 (.node 486 6 2119 5 6 (.nil) (.nil)) (.node 488 6 2123 5 6 (.nil) (.nil)))) (.node 493 6 2162 5 6 (.node 491 6 2147 5 6 (.node 490 6 2135 5 6 (.nil) (.nil)) (.node 492 6 2153 5 6 (.nil) (.nil))) (.node 495 6 2174 5 6 (.node 494 6 2165 5 6 (.nil) (.nil)) (.node 496 7 64 1 2 (.nil) (.nil))))))))

private def ozBST : CertBST :=
  .node 248 5 610 3 4 ozSub0 ozSub1

private lemma ozSub0_ok : checkAllCertBST checkOzTuple ozSub0 = true := by decide +kernel
private lemma ozSub1_ok : checkAllCertBST checkOzTuple ozSub1 = true := by decide +kernel
private lemma ozPivot_ok : checkOzTuple 5 610 3 4 = true := by decide +kernel

private lemma oz_certs_ok : checkAllCertBST checkOzTuple ozBST = true := by
  unfold ozBST
  simp only [checkAllCertBST, ozSub0_ok, ozSub1_ok, Bool.and_true]
  exact ozPivot_ok

private def witSub0 : WitBST := .node 41000 36137 119 109 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (3, 119, 109)] (.node 32850 24065 38 28 [(2, 0, 0), (2, 5, 3), (2, 20, 12), (2, 38, 28)] (.node 24610 17441 12 10 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (3, 12, 10)] (.node 16409 17177 6 5 [(2, 0, 0), (1, 0, 0), (3, 6, 5)] (.node 16390 22745 1 4 [(2, 0, 0), (1, 0, 0), (5, 1, 4)] (.node 8196 16553 0 0 [(2, 0, 0)] (.nil) (.node 16387 17291 4 6 [(1, 0, 0), (2, 2, 1), (3, 4, 6)] (.nil) (.nil))) (.node 16394 16865 5 3 [(2, 0, 0), (2, 5, 3)] (.node 16393 18881 3 2 [(2, 0, 0), (2, 5, 3), (3, 3, 2)] (.nil) (.nil)) (.node 16397 16667 2 1 [(1, 0, 0), (2, 2, 1)] (.nil) (.nil)))) (.node 24601 19643 15 20 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (3, 15, 20)] (.node 24586 17387 9 17 [(1, 0, 0), (2, 2, 1), (2, 9, 17)] (.node 24582 31547 17 7 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (5, 17, 7)] (.nil) (.nil)) (.node 24595 16985 22 22 [(2, 0, 0), (1, 0, 0), (4, 22, 22)] (.nil) (.nil))) (.node 24604 19073 20 12 [(2, 0, 0), (2, 5, 3), (2, 20, 12)] (.node 24603 27905 18 9 [(2, 0, 0), (2, 5, 3), (2, 20, 12), (3, 18, 9)] (.nil) (.nil)) (.node 24606 21767 8 16 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (3, 8, 16)] (.nil) (.nil))))) (.node 24652 17273 16 13 [(2, 0, 0), (1, 0, 0), (2, 16, 13)] (.node 24621 38831 14 19 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (5, 14, 19)] (.node 24616 16487 7 8 [(1, 0, 0), (1, 0, 0), (2, 7, 8)] (.node 24615 21689 21 21 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (3, 21, 21)] (.nil) (.nil)) (.node 24619 20171 11 15 [(1, 0, 0), (2, 2, 1), (4, 11, 15)] (.nil) (.nil))) (.node 24639 24875 10 14 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (3, 10, 14)] (.node 24634 16457 19 18 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (3, 19, 18)] (.nil) (.nil)) (.node 24651 40649 13 11 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (5, 13, 11)] (.nil) (.nil)))) (.node 32802 36203 34 37 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (3, 34, 37)] (.node 32787 27707 35 57 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (4, 35, 57)] (.node 32772 19211 36 38 [(1, 0, 0), (2, 2, 1), (3, 4, 6), (2, 36, 38)] (.nil) (.nil)) (.node 32798 22703 26 24 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (3, 26, 24)] (.nil) (.nil))) (.node 32820 63305 40 29 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (3, 19, 18), (3, 40, 29)] (.node 32813 58655 24 41 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (5, 24, 41)] (.nil) (.nil)) (.node 32844 18683 29 43 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43)] (.nil) (.nil)))))) (.node 32933 23561 54 35 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (3, 54, 35)] (.node 32880 16481 37 27 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (3, 37, 27)] (.node 32859 17735 28 25 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25)] (.node 32855 37415 50 46 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (5, 50, 46)] (.nil) (.node 32858 60473 58 58 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (2, 52, 49), (3, 58, 58)] (.nil) (.nil))) (.node 32874 21287 27 42 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (3, 27, 42)] (.node 32871 21665 53 30 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (2, 53, 30)] (.nil) (.nil)) (.node 32876 51371 30 50 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (2, 44, 53), (3, 30, 50)] (.nil) (.nil)))) (.node 32912 16583 41 32 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (3, 41, 32)] (.node 32889 17135 25 23 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23)] (.node 32886 19769 52 49 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (2, 52, 49)] (.nil) (.nil)) (.node 32904 20825 23 40 [(2, 0, 0), (1, 0, 0), (4, 22, 22), (2, 23, 40)] (.nil) (.nil))) (.node 32916 28265 51 47 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (3, 51, 47)] (.node 32915 56225 47 44 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (2, 53, 30), (3, 47, 44)] (.nil) (.nil)) (.node 32922 36299 32 31 [(1, 0, 0), (2, 2, 1), (4, 11, 15), (2, 32, 31)] (.nil) (.nil))))) (.node 32987 19817 39 48 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (5, 39, 48)] (.node 32969 39035 33 56 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (3, 33, 56)] (.node 32943 18569 45 34 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34)] (.node 32937 28715 31 51 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (4, 31, 51)] (.nil) (.nil)) (.node 32958 16811 44 53 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (2, 44, 53)] (.nil) (.nil))) (.node 32976 33569 49 45 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (4, 49, 45)] (.node 32973 17543 43 33 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (4, 43, 33)] (.nil) (.nil)) (.node 32979 28313 57 55 [(2, 0, 0), (1, 0, 0), (3, 6, 5), (2, 57, 55)] (.nil) (.nil)))) (.node 33005 59867 46 39 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (5, 46, 39)] (.node 32991 50561 48 26 [(2, 0, 0), (2, 5, 3), (2, 20, 12), (1, 20, 12), (3, 48, 26)] (.node 32988 19163 42 52 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (3, 42, 52)] (.nil) (.nil)) (.node 32994 24521 56 36 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (4, 56, 36)] (.nil) (.nil))) (.node 40982 52313 60 97 [(2, 0, 0), (1, 0, 0), (4, 22, 22), (1, 22, 22), (2, 60, 97)] (.node 33009 20729 55 54 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (3, 55, 54)] (.nil) (.nil)) (.node 40994 56903 97 83 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (1, 28, 25), (3, 97, 83)] (.nil) (.nil))))))) (.node 41297 23393 123 79 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (2, 123, 79)] (.node 41141 31481 133 132 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (4, 133, 132)] (.node 41071 24809 124 87 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 103, 86), (3, 124, 87)] (.node 41044 107873 109 103 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (2, 123, 79), (3, 109, 103)] (.node 41005 104639 61 61 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 136, 137), (5, 61, 61)] (.nil) (.node 41009 43211 77 81 [(1, 0, 0), (2, 2, 1), (4, 11, 15), (1, 11, 15), (2, 77, 81)] (.nil) (.nil))) (.node 41063 18539 102 122 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (2, 102, 122)] (.node 41051 20015 67 65 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (2, 67, 65)] (.nil) (.nil)) (.node 41068 34247 117 71 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (2, 70, 101), (3, 117, 71)] (.nil) (.nil)))) (.node 41111 25211 107 59 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (4, 107, 59)] (.node 41090 65057 113 106 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (3, 12, 10), (2, 113, 106)] (.node 41084 34313 92 77 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (4, 92, 77)] (.nil) (.nil)) (.node 41108 27035 98 120 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (3, 98, 120)] (.nil) (.nil))) (.node 41117 27977 128 90 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (3, 19, 18), (2, 128, 90)] (.node 41114 40583 120 74 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (4, 43, 33), (2, 120, 74)] (.nil) (.nil)) (.node 41125 64859 78 126 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (2, 71, 102), (3, 78, 126)] (.nil) (.nil))))) (.node 41231 25145 129 124 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (2, 52, 49), (2, 129, 124)] (.node 41171 18875 82 129 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (3, 15, 20), (2, 82, 129)] (.node 41165 28079 68 100 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (4, 68, 100)] (.node 41152 71465 88 110 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (5, 88, 110)] (.nil) (.nil)) (.node 41168 22379 74 116 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (4, 74, 116)] (.nil) (.nil))) (.node 41204 59393 114 68 [(2, 0, 0), (2, 5, 3), (2, 20, 12), (2, 38, 28), (2, 114, 68)] (.node 41179 111515 104 94 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (5, 104, 94)] (.nil) (.nil)) (.node 41222 26663 99 84 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (4, 99, 84)] (.nil) (.nil)))) (.node 41279 18599 69 66 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (2, 69, 66)] (.node 41266 65801 90 75 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (2, 121, 112), (3, 90, 75)] (.node 41233 23327 63 63 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (3, 63, 63)] (.nil) (.nil)) (.node 41273 68903 116 108 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (3, 27, 42), (3, 116, 108)] (.nil) (.nil))) (.node 41290 90479 94 118 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (5, 94, 118)] (.node 41285 40619 83 92 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (2, 44, 53), (2, 83, 92)] (.nil) (.nil)) (.node 41293 105851 106 133 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (2, 101, 121), (3, 106, 133)] (.nil) (.nil)))))) (.node 41450 20999 100 85 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (3, 8, 16), (2, 100, 85)] (.node 41363 38561 110 104 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (2, 53, 30), (1, 53, 30), (3, 110, 104)] (.node 41324 17567 62 62 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62)] (.node 41312 22985 93 78 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (4, 56, 36), (2, 93, 78)] (.nil) (.node 41323 62969 131 130 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (2, 122, 113), (3, 131, 130)] (.nil) (.nil))) (.node 41347 43823 65 98 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (2, 67, 65), (3, 65, 98)] (.node 41339 63035 108 60 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (4, 35, 57), (2, 108, 60)] (.nil) (.nil)) (.node 41350 103019 72 114 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (2, 102, 122), (3, 72, 114)] (.nil) (.nil)))) (.node 41402 20897 86 70 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (2, 53, 30), (2, 86, 70)] (.node 41393 23495 70 101 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (2, 70, 101)] (.node 41390 39305 125 88 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (1, 45, 34), (3, 125, 88)] (.nil) (.nil)) (.node 41396 60203 75 117 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (3, 10, 14), (2, 75, 117)] (.nil) (.nil))) (.node 41405 19433 103 86 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 103, 86)] (.node 41404 42407 96 82 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (2, 69, 66), (3, 96, 82)] (.nil) (.nil)) (.node 41444 30203 79 127 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (1, 29, 43), (3, 79, 127)] (.nil) (.nil))))) (.node 41510 54539 76 80 [(1, 0, 0), (2, 2, 1), (3, 4, 6), (2, 36, 38), (2, 76, 80)] (.node 41477 32897 111 67 [(2, 0, 0), (2, 5, 3), (2, 20, 12), (1, 20, 12), (1, 20, 12), (3, 111, 67)] (.node 41459 19481 130 125 [(2, 0, 0), (1, 0, 0), (3, 6, 5), (1, 6, 5), (2, 130, 125)] (.node 41456 18185 121 112 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (2, 121, 112)] (.nil) (.nil)) (.node 41471 100457 89 111 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (3, 51, 47), (3, 89, 111)] (.nil) (.nil))) (.node 41498 42203 105 95 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (3, 42, 52), (3, 105, 95)] (.node 41483 63641 59 96 [(2, 0, 0), (1, 0, 0), (3, 6, 5), (2, 57, 55), (2, 59, 96)] (.nil) (.nil)) (.node 41504 36473 126 123 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (1, 16, 13), (3, 126, 123)] (.nil) (.nil)))) (.node 41564 21371 101 121 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (2, 101, 121)] (.node 41552 30575 64 64 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (3, 64, 64)] (.node 41513 34955 84 93 [(1, 0, 0), (2, 2, 1), (3, 4, 6), (1, 4, 6), (2, 84, 93)] (.nil) (.nil)) (.node 41558 27371 80 91 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (1, 9, 17), (3, 80, 91)] (.nil) (.nil))) (.node 41591 27233 112 105 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (4, 112, 105)] (.node 41585 94793 91 76 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (3, 19, 18), (1, 19, 18), (3, 91, 76)] (.nil) (.nil)) (.node 41609 21167 95 119 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (3, 26, 24), (3, 95, 119)] (.nil) (.nil)))))))
private def witSub1 : WitBST := .node 49989 88367 196 241 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (2, 67, 65), (2, 150, 145), (3, 196, 241)] (.node 49477 43463 206 176 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (2, 70, 101), (2, 206, 176)] (.node 49255 36935 154 207 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (1, 28, 25), (2, 154, 207)] (.node 41672 24539 81 128 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (4, 81, 128)] (.node 41630 39809 87 72 [(2, 0, 0), (2, 5, 3), (2, 20, 12), (1, 20, 12), (2, 87, 72)] (.node 41618 33641 127 89 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (4, 127, 89)] (.nil) (.node 41621 16475 71 102 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (2, 71, 102)] (.nil) (.nil))) (.node 41666 29159 66 99 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (3, 66, 99)] (.node 41642 91961 132 131 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (2, 52, 49), (1, 52, 49), (3, 132, 131)] (.nil) (.nil)) (.node 41669 33707 73 115 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (2, 44, 53), (1, 44, 53), (3, 73, 115)] (.nil) (.nil)))) (.node 49174 67643 223 135 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (4, 35, 57), (1, 35, 57), (2, 223, 135)] (.node 41683 39911 115 107 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (5, 115, 107)] (.node 41675 32225 85 69 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (3, 85, 69)] (.nil) (.nil)) (.node 41684 27641 122 113 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (2, 122, 113)] (.nil) (.nil))) (.node 49186 70703 144 202 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (2, 67, 65), (1, 67, 65), (3, 144, 202)] (.node 49182 107561 251 179 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 211, 178), (3, 251, 179)] (.nil) (.nil)) (.node 49210 92321 226 211 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (2, 53, 30), (1, 53, 30), (1, 53, 30), (3, 226, 211)] (.nil) (.nil))))) (.node 49357 18719 147 143 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (4, 147, 143)] (.node 49276 55643 218 195 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (2, 71, 102), (4, 218, 195)] (.node 49270 67913 192 165 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (3, 19, 18), (2, 128, 90), (2, 192, 165)] (.node 49263 49307 166 253 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (2, 155, 208), (3, 166, 253)] (.nil) (.nil)) (.node 49273 26153 211 178 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 211, 178)] (.nil) (.nil))) (.node 49344 178715 212 190 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (5, 212, 190)] (.node 49306 92591 204 245 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (4, 68, 100), (2, 204, 245)] (.nil) (.nil)) (.node 49354 46361 261 252 [(2, 0, 0), (1, 0, 0), (3, 6, 5), (1, 6, 5), (1, 6, 5), (2, 261, 252)] (.nil) (.nil)))) (.node 49396 105131 161 237 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (2, 44, 53), (2, 83, 92), (2, 161, 237)] (.node 49381 86657 228 147 [(2, 0, 0), (2, 5, 3), (2, 20, 12), (1, 20, 12), (1, 20, 12), (1, 20, 12), (3, 228, 147)] (.node 49372 55913 185 226 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (3, 51, 47), (1, 51, 47), (3, 185, 226)] (.nil) (.nil)) (.node 49390 19097 269 196 [(2, 0, 0), (1, 0, 0), (3, 6, 5), (2, 57, 55), (1, 57, 55), (2, 269, 196)] (.nil) (.nil))) (.node 49425 64703 137 138 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 136, 137), (3, 137, 138)] (.node 49405 18785 178 151 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (2, 123, 79), (2, 178, 151)] (.nil) (.nil)) (.node 49435 37259 176 189 [(1, 0, 0), (2, 2, 1), (3, 4, 6), (1, 4, 6), (1, 4, 6), (2, 176, 189)] (.nil) (.nil)))))) (.node 49690 93671 235 217 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (3, 66, 99), (3, 235, 217)] (.node 49567 99467 162 168 [(1, 0, 0), (2, 2, 1), (3, 4, 6), (1, 4, 6), (2, 84, 93), (2, 162, 168)] (.node 49515 173051 215 266 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (1, 29, 43), (2, 209, 247), (3, 215, 266)] (.node 49485 136103 236 218 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (2, 69, 66), (2, 152, 206), (3, 236, 218)] (.nil) (.node 49486 29417 247 227 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 103, 86), (2, 247, 227)] (.nil) (.nil))) (.node 49552 80993 229 213 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (3, 37, 27), (2, 229, 213)] (.node 49543 50249 187 162 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (3, 19, 18), (1, 19, 18), (1, 19, 18), (3, 187, 162)] (.nil) (.nil)) (.node 49560 130169 262 260 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (1, 16, 13), (2, 249, 231), (3, 262, 260)] (.nil) (.nil)))) (.node 49597 17051 155 208 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (2, 155, 208)] (.node 49588 105671 243 157 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (3, 41, 32), (2, 243, 157)] (.node 49579 173231 198 242 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (3, 26, 24), (1, 26, 24), (3, 198, 242)] (.nil) (.nil)) (.node 49596 28271 142 201 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (2, 149, 144), (3, 142, 201)] (.nil) (.nil))) (.node 49669 87467 158 234 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (2, 44, 53), (1, 44, 53), (1, 44, 53), (3, 158, 234)] (.node 49648 20315 207 246 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (2, 71, 102), (2, 207, 246)] (.nil) (.nil)) (.node 49678 59105 177 150 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (3, 177, 150)] (.nil) (.nil))))) (.node 49825 161633 225 210 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (2, 123, 79), (1, 123, 79), (3, 225, 210)] (.node 49759 49577 245 222 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (3, 245, 222)] (.node 49732 106073 134 198 [(2, 0, 0), (1, 0, 0), (4, 22, 22), (1, 22, 22), (1, 22, 22), (2, 134, 198)] (.node 49729 31529 254 182 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (4, 254, 182)] (.nil) (.nil)) (.node 49750 83783 200 173 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (1, 28, 25), (1, 28, 25), (3, 200, 173)] (.nil) (.nil))) (.node 49801 210719 141 200 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (3, 63, 63), (3, 141, 200)] (.node 49782 167657 183 225 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 103, 86), (2, 247, 227), (3, 183, 225)] (.nil) (.nil)) (.node 49810 22427 169 256 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (4, 169, 256)] (.nil) (.nil)))) (.node 49921 40475 203 244 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (3, 203, 244)] (.node 49885 38921 191 164 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (3, 54, 35), (2, 191, 164)] (.node 49861 88007 239 154 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (2, 70, 101), (1, 70, 101), (3, 239, 154)] (.nil) (.nil)) (.node 49894 69665 232 215 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (3, 12, 10), (1, 12, 10), (2, 232, 215)] (.nil) (.nil))) (.node 49972 25631 145 142 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (2, 145, 142)] (.node 49930 94343 246 159 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (4, 43, 33), (1, 43, 33), (2, 246, 159)] (.nil) (.nil)) (.node 49987 125225 182 224 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (3, 119, 109), (3, 182, 224)] (.nil) (.nil))))))) (.node 50434 23303 208 177 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (3, 8, 16), (1, 8, 16), (2, 208, 177)] (.node 50233 113627 220 197 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (4, 81, 128), (2, 220, 197)] (.node 50100 205415 234 216 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (1, 7, 8), (5, 234, 216)] (.node 50062 20987 219 268 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (1, 29, 43), (4, 219, 268)] (.node 50011 76139 160 236 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (3, 34, 37), (2, 160, 236)] (.nil) (.node 50032 82343 240 220 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (2, 69, 66), (4, 240, 220)] (.nil) (.nil))) (.node 50071 25865 257 184 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (2, 121, 112), (2, 257, 184)] (.node 50065 64001 233 149 [(2, 0, 0), (2, 5, 3), (2, 20, 12), (2, 38, 28), (1, 38, 28), (2, 233, 149)] (.nil) (.nil)) (.node 50092 28967 205 175 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (3, 27, 42), (2, 205, 175)] (.nil) (.nil)))) (.node 50158 119561 186 161 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (2, 121, 112), (1, 121, 112), (3, 186, 161)] (.node 50143 50543 148 204 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (4, 148, 204)] (.node 50107 76409 265 263 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (1, 16, 13), (4, 265, 263)] (.nil) (.nil)) (.node 50152 16763 172 258 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (2, 101, 121), (2, 172, 258)] (.nil) (.nil))) (.node 50211 125855 138 199 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (1, 62, 62), (5, 138, 199)] (.node 50194 45935 195 240 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (3, 64, 64), (3, 195, 240)] (.nil) (.nil)) (.node 50227 27593 193 166 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (4, 56, 36), (1, 56, 36), (2, 193, 166)] (.nil) (.nil))))) (.node 50329 113897 188 228 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 103, 86), (4, 188, 228)] (.node 50271 199751 237 153 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (1, 28, 25), (2, 154, 207), (3, 237, 153)] (.node 50242 23033 258 250 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (2, 122, 113), (2, 258, 250)] (.node 50235 76769 224 209 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (2, 250, 167), (3, 224, 209)] (.nil) (.nil)) (.node 50245 17855 136 137 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 136, 137)] (.nil) (.nil))) (.node 50314 23855 150 145 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (2, 67, 65), (2, 150, 145)] (.node 50284 156779 157 233 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (2, 102, 122), (1, 102, 122), (3, 157, 233)] (.nil) (.nil)) (.node 50323 63083 173 187 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (2, 102, 122), (2, 173, 187)] (.nil) (.nil)))) (.node 50365 20135 199 172 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (2, 69, 66), (1, 69, 66), (3, 199, 172)] (.node 50353 64811 163 238 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (3, 10, 14), (1, 10, 14), (2, 163, 238)] (.node 50344 17033 253 181 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (1, 45, 34), (1, 45, 34), (3, 253, 181)] (.nil) (.nil)) (.node 50362 47777 179 152 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (2, 53, 30), (1, 53, 30), (2, 179, 152)] (.nil) (.nil))) (.node 50404 107963 222 134 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (3, 15, 20), (2, 82, 129), (2, 222, 134)] (.node 50397 40361 181 223 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (5, 181, 223)] (.nil) (.nil)) (.node 50425 57083 168 255 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (1, 29, 43), (1, 29, 43), (3, 168, 255)] (.nil) (.nil)))))) (.node 50686 60521 256 183 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (3, 51, 47), (2, 256, 183)] (.node 50536 34607 201 243 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (2, 67, 65), (4, 201, 243)] (.node 50485 22439 152 206 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (2, 69, 66), (2, 152, 206)] (.node 50443 19337 248 229 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (1, 45, 34), (2, 248, 229)] (.nil) (.node 50449 65081 267 265 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (2, 52, 49), (2, 129, 124), (2, 267, 265)] (.nil) (.nil))) (.node 50515 112505 255 249 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (1, 16, 13), (1, 16, 13), (3, 255, 249)] (.node 50506 194267 216 193 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (3, 42, 52), (1, 42, 52), (3, 216, 193)] (.nil) (.nil)) (.node 50524 59147 164 169 [(1, 0, 0), (2, 2, 1), (3, 4, 6), (2, 36, 38), (1, 36, 38), (2, 164, 169)] (.nil) (.nil)))) (.node 50604 157679 194 239 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (1, 25, 23), (5, 194, 239)] (.node 50587 19439 143 141 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (1, 25, 23), (3, 143, 141)] (.node 50568 34697 184 160 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (1, 45, 34), (2, 248, 229), (3, 184, 160)] (.nil) (.nil)) (.node 50596 54251 170 186 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (1, 9, 17), (1, 9, 17), (3, 170, 186)] (.nil) (.nil))) (.node 50620 59417 268 194 [(2, 0, 0), (1, 0, 0), (3, 6, 5), (1, 6, 5), (2, 130, 125), (2, 268, 194)] (.node 50605 34811 209 247 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (1, 29, 43), (2, 209, 247)] (.nil) (.nil)) (.node 50655 200831 135 136 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 271, 272), (5, 135, 136)] (.nil) (.nil))))) (.node 50785 16505 249 231 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (1, 16, 13), (2, 249, 231)] (.node 50758 18023 146 203 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (1, 7, 8), (3, 146, 203)] (.node 50704 42113 180 155 [(2, 0, 0), (2, 5, 3), (2, 20, 12), (1, 20, 12), (1, 20, 12), (2, 180, 155)] (.node 50694 71915 156 232 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (1, 9, 17), (2, 210, 248), (3, 156, 232)] (.nil) (.nil)) (.node 50722 145721 264 262 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (2, 52, 49), (1, 52, 49), (1, 52, 49), (3, 264, 262)] (.nil) (.nil))) (.node 50775 76007 197 171 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (2, 153, 146), (3, 197, 171)] (.node 50767 51419 171 257 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (3, 42, 52), (2, 171, 257)] (.nil) (.nil)) (.node 50782 23009 227 212 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (4, 227, 212)] (.nil) (.nil)))) (.node 50929 20591 149 144 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (2, 149, 144)] (.node 50866 47819 165 170 [(1, 0, 0), (2, 2, 1), (4, 11, 15), (1, 11, 15), (1, 11, 15), (2, 165, 170)] (.node 50818 47687 241 156 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (1, 28, 25), (4, 241, 156)] (.nil) (.nil)) (.node 50916 109403 214 192 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (2, 71, 102), (2, 207, 246), (3, 214, 192)] (.nil) (.nil))) (.node 50959 51689 252 180 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 103, 86), (1, 103, 86), (3, 252, 180)] (.node 50947 31979 210 248 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (1, 9, 17), (2, 210, 248)] (.nil) (.nil)) (.node 50989 42023 242 221 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (4, 99, 84), (2, 242, 221)] (.nil) (.nil)))))))
private def witSub2 : WitBST := .node 58434 80891 332 473 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (1, 29, 43), (2, 209, 247), (2, 332, 473)] (.node 57549 110783 288 283 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 136, 137), (4, 288, 283)] (.node 51271 19175 153 146 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (2, 153, 146)] (.node 51115 79241 189 163 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (1, 45, 34), (4, 189, 163)] (.node 51040 91739 167 254 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (2, 71, 102), (1, 71, 102), (3, 167, 254)] (.node 51019 78971 221 269 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (3, 33, 56), (2, 221, 269)] (.nil) (.node 51028 54857 259 185 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (3, 19, 18), (1, 19, 18), (2, 259, 185)] (.nil) (.nil))) (.node 51100 30383 151 205 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (3, 26, 24), (2, 151, 205)] (.node 51064 36089 266 264 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (3, 55, 54), (2, 266, 264)] (.nil) (.nil)) (.node 51109 45755 174 259 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (3, 15, 20), (1, 15, 20), (2, 174, 259)] (.nil) (.nil)))) (.node 51199 52025 260 251 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (2, 52, 49), (1, 52, 49), (2, 260, 251)] (.node 51124 109985 230 214 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (2, 53, 30), (2, 86, 70), (2, 230, 214)] (.node 51121 66971 213 191 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (3, 98, 120), (3, 213, 191)] (.nil) (.nil)) (.node 51160 36359 244 158 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (3, 8, 16), (2, 100, 85), (2, 244, 158)] (.nil) (.nil))) (.node 51241 18155 159 235 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (1, 9, 17), (4, 159, 235)] (.node 51202 36767 139 139 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (1, 62, 62), (3, 139, 139)] (.nil) (.nil)) (.node 51262 24359 238 219 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (3, 27, 42), (1, 27, 42), (3, 238, 219)] (.nil) (.nil))))) (.node 57402 61547 311 434 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (2, 102, 122), (1, 102, 122), (1, 102, 122), (3, 311, 434)] (.node 51295 104321 231 148 [(2, 0, 0), (2, 5, 3), (2, 20, 12), (1, 20, 12), (2, 87, 72), (2, 231, 148)] (.node 51286 73577 190 230 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (4, 127, 89), (2, 190, 230)] (.node 51280 42923 175 188 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (2, 44, 53), (1, 44, 53), (2, 175, 188)] (.nil) (.nil)) (.node 51292 61307 217 267 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (2, 101, 121), (1, 101, 121), (3, 217, 267)] (.nil) (.nil))) (.node 51322 49127 202 174 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (4, 202, 174)] (.node 51298 36833 250 167 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (2, 250, 167)] (.nil) (.nil)) (.node 51337 18425 263 261 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (2, 122, 113), (1, 122, 113), (3, 263, 261)] (.nil) (.nil)))) (.node 57498 61727 297 382 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (4, 147, 143), (2, 297, 382)] (.node 57447 24623 302 290 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (2, 67, 65), (1, 67, 65), (2, 302, 290)] (.node 57435 61481 461 421 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 211, 178), (2, 461, 421)] (.nil) (.nil)) (.node 57492 67721 470 343 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (1, 45, 34), (1, 45, 34), (1, 45, 34), (3, 470, 343)] (.nil) (.nil))) (.node 57534 209249 429 396 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (2, 123, 79), (2, 178, 151), (2, 429, 396)] (.node 57519 98465 343 299 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (2, 53, 30), (1, 53, 30), (1, 53, 30), (2, 343, 299)] (.nil) (.nil)) (.node 57536 381287 437 401 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (1, 7, 8), (1, 7, 8), (5, 437, 401)] (.nil) (.nil)))))) (.node 58005 62057 475 347 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (3, 51, 47), (1, 51, 47), (2, 475, 347)] (.node 57762 160523 322 325 [(1, 0, 0), (2, 2, 1), (3, 4, 6), (2, 36, 38), (1, 36, 38), (1, 36, 38), (2, 322, 325)] (.node 57627 24839 395 337 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (3, 8, 16), (1, 8, 16), (1, 8, 16), (2, 395, 337)] (.node 57582 209339 420 495 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (3, 15, 20), (2, 82, 129), (1, 82, 129), (2, 420, 495)] (.nil) (.node 57588 135623 454 306 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (2, 70, 101), (2, 206, 176), (2, 454, 306)] (.nil) (.nil))) (.node 57678 52379 393 457 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (2, 155, 208), (2, 393, 457)] (.node 57677 221807 371 445 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (2, 149, 144), (2, 299, 288), (3, 371, 445)] (.nil) (.nil)) (.node 57735 295643 407 362 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (3, 42, 52), (1, 42, 52), (1, 42, 52), (3, 407, 362)] (.nil) (.nil)))) (.node 57870 104939 330 350 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (1, 9, 17), (1, 9, 17), (1, 9, 17), (3, 330, 350)] (.node 57780 135983 384 453 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (2, 67, 65), (3, 65, 98), (2, 384, 453)] (.node 57777 172841 359 426 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (4, 254, 182), (2, 359, 426)] (.nil) (.nil)) (.node 57828 332681 352 312 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (1, 45, 34), (2, 248, 229), (1, 248, 229), (3, 352, 312)] (.nil) (.nil))) (.node 57906 160793 493 365 [(2, 0, 0), (1, 0, 0), (3, 6, 5), (1, 6, 5), (2, 130, 125), (1, 130, 125), (2, 493, 365)] (.node 57882 62447 370 444 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (1, 25, 23), (3, 143, 141), (3, 370, 444)] (.nil) (.nil)) (.node 57921 86555 327 469 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (4, 327, 469)] (.nil) (.nil))))) (.node 58238 407177 351 311 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (1, 45, 34), (1, 45, 34), (2, 463, 429), (3, 351, 311)] (.node 58113 92519 294 381 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (1, 7, 8), (1, 7, 8), (3, 294, 381)] (.node 58032 92801 344 304 [(2, 0, 0), (2, 5, 3), (2, 20, 12), (1, 20, 12), (1, 20, 12), (1, 20, 12), (2, 344, 304)] (.node 58017 369899 310 433 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (1, 9, 17), (2, 210, 248), (1, 210, 248), (3, 310, 433)] (.nil) (.nil)) (.node 58059 247097 486 481 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (2, 52, 49), (1, 52, 49), (1, 52, 49), (1, 52, 49), (3, 486, 481)] (.nil) (.nil))) (.node 58164 17087 285 281 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 136, 137), (2, 285, 281)] (.node 58149 124385 427 395 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (3, 85, 69), (2, 427, 395)] (.nil) (.nil)) (.node 58203 50759 452 305 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (1, 28, 25), (3, 97, 83), (2, 452, 305)] (.nil) (.nil)))) (.node 58299 50939 411 490 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (1, 29, 43), (1, 29, 43), (4, 411, 490)] (.node 58275 149195 323 326 [(1, 0, 0), (2, 2, 1), (4, 11, 15), (1, 11, 15), (1, 11, 15), (1, 11, 15), (2, 323, 326)] (.node 58254 210599 448 409 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (2, 69, 66), (1, 69, 66), (4, 448, 409)] (.nil) (.nil)) (.node 58292 136943 369 443 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (1, 25, 23), (1, 25, 23), (5, 369, 443)] (.nil) (.nil))) (.node 58350 210779 404 360 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (2, 71, 102), (2, 207, 246), (1, 207, 246), (3, 404, 360)] (.node 58344 43943 388 333 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (2, 69, 66), (2, 152, 206), (2, 388, 333)] (.nil) (.nil)) (.node 58427 51179 309 432 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (1, 9, 17), (1, 9, 17), (2, 397, 460), (3, 309, 432)] (.nil) (.nil))))))) (.node 59394 90047 274 275 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 136, 137), (1, 136, 137), (3, 274, 275)] (.node 58905 76649 364 430 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (4, 127, 89), (1, 127, 89), (2, 364, 430)] (.node 58677 31343 299 288 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (2, 149, 144), (2, 299, 288)] (.node 58569 38009 477 462 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (1, 16, 13), (2, 249, 231), (2, 477, 462)] (.node 58518 56393 479 349 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (3, 19, 18), (1, 19, 18), (1, 19, 18), (2, 479, 349)] (.nil) (.node 58536 142427 326 468 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (2, 71, 102), (1, 71, 102), (1, 71, 102), (3, 326, 468)] (.nil) (.nil))) (.node 58626 81071 304 386 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (3, 26, 24), (1, 26, 24), (2, 304, 386)] (.node 58572 39161 490 485 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (3, 55, 54), (1, 55, 54), (2, 490, 485)] (.nil) (.nil)) (.node 58662 113057 432 399 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (2, 53, 30), (2, 86, 70), (1, 86, 70), (2, 432, 399)] (.nil) (.nil)))) (.node 58779 111263 280 279 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (1, 62, 62), (1, 62, 62), (3, 280, 279)] (.node 58728 88607 291 379 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (2, 145, 142), (4, 291, 379)] (.node 58716 39431 458 309 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (3, 8, 16), (2, 100, 85), (1, 100, 85), (2, 458, 309)] (.nil) (.nil)) (.node 58760 285275 402 358 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (2, 71, 102), (1, 71, 102), (2, 394, 458), (3, 402, 358)] (.nil) (.nil))) (.node 58869 125735 445 407 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (3, 27, 42), (1, 27, 42), (1, 27, 42), (3, 445, 407)] (.node 58812 39611 418 493 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (3, 15, 20), (1, 15, 20), (2, 174, 259), (2, 418, 493)] (.nil) (.nil)) (.node 58896 93611 338 353 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (2, 44, 53), (1, 44, 53), (1, 44, 53), (2, 338, 353)] (.nil) (.nil))))) (.node 59151 99995 325 467 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (2, 155, 208), (1, 155, 208), (3, 325, 467)] (.node 59007 199721 354 423 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 211, 178), (4, 354, 423)] (.node 58923 62177 465 322 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (2, 465, 322)] (.node 58914 359291 409 489 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (2, 101, 121), (1, 101, 121), (1, 101, 121), (3, 409, 489)] (.nil) (.nil)) (.node 58959 99815 385 332 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (3, 66, 99), (2, 385, 332)] (.nil) (.nil))) (.node 59136 187673 492 361 [(2, 0, 0), (1, 0, 0), (3, 6, 5), (1, 6, 5), (1, 6, 5), (2, 261, 252), (2, 492, 361)] (.node 59010 162863 380 451 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (2, 67, 65), (1, 67, 65), (4, 380, 451)] (.nil) (.nil)) (.node 59139 37703 307 388 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (1, 28, 25), (1, 28, 25), (2, 307, 388)] (.nil) (.nil)))) (.node 59292 20255 296 287 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (3, 63, 63), (2, 296, 287)] (.node 59189 63167 276 276 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 136, 137), (2, 285, 281), (3, 276, 276)] (.node 59166 26537 398 338 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 398, 338)] (.nil) (.nil)) (.node 59235 75497 473 345 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 103, 86), (2, 247, 227), (2, 473, 345)] (.nil) (.nil))) (.node 59364 69473 342 298 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (2, 123, 79), (1, 123, 79), (2, 342, 298)] (.node 59328 384641 428 292 [(2, 0, 0), (2, 5, 3), (2, 20, 12), (1, 20, 12), (1, 20, 12), (1, 20, 12), (1, 20, 12), (3, 428, 292)] (.nil) (.nil)) (.node 59379 151265 425 393 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (4, 425, 393)] (.nil) (.nil)))))) (.node 59850 33065 471 344 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (3, 119, 109), (2, 471, 344)] (.node 59561 137243 324 466 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (2, 308, 389), (3, 324, 466)] (.node 59472 94151 392 336 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (2, 70, 101), (1, 70, 101), (2, 392, 336)] (.node 59409 87947 339 354 [(1, 0, 0), (2, 2, 1), (3, 4, 6), (1, 4, 6), (1, 4, 6), (1, 4, 6), (2, 339, 354)] (.nil) (.node 59433 77639 449 303 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (1, 28, 25), (1, 28, 25), (4, 449, 303)] (.nil) (.nil))) (.node 59484 40871 442 406 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (2, 69, 66), (2, 152, 206), (1, 152, 206), (3, 442, 406)] (.node 59478 114587 412 366 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (4, 169, 256), (2, 412, 366)] (.nil) (.nil)) (.node 59529 274427 406 488 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (1, 29, 43), (2, 209, 247), (1, 209, 247), (3, 406, 488)] (.nil) (.nil)))) (.node 59652 17435 308 389 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (2, 308, 389)] (.node 59607 102539 320 324 [(1, 0, 0), (2, 2, 1), (3, 4, 6), (1, 4, 6), (2, 84, 93), (1, 84, 93), (2, 320, 324)] (.node 59571 151625 358 315 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (3, 19, 18), (1, 19, 18), (1, 19, 18), (1, 19, 18), (3, 358, 315)] (.nil) (.nil)) (.node 59625 274607 377 449 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (3, 26, 24), (1, 26, 24), (1, 26, 24), (3, 377, 449)] (.nil) (.nil))) (.node 59802 66041 488 483 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (2, 122, 113), (2, 258, 250), (2, 488, 483)] (.node 59760 188843 313 436 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (2, 44, 53), (1, 44, 53), (1, 44, 53), (1, 44, 53), (3, 313, 436)] (.nil) (.nil)) (.node 59804 108671 272 273 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 271, 272), (3, 272, 273)] (.nil) (.nil))))) (.node 59994 66401 424 392 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (2, 123, 79), (1, 123, 79), (1, 123, 79), (3, 424, 392)] (.node 59895 25769 459 414 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (3, 459, 414)] (.node 59892 139937 430 397 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (2, 53, 30), (1, 53, 30), (2, 179, 152), (2, 430, 397)] (.node 59856 94511 301 384 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (2, 67, 65), (2, 150, 145), (2, 301, 384)] (.nil) (.nil)) (.node 59894 115367 440 404 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (2, 69, 66), (1, 69, 66), (2, 305, 387), (3, 440, 404)] (.nil) (.nil))) (.node 59946 66311 456 307 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (3, 8, 16), (1, 8, 16), (2, 208, 177), (2, 456, 307)] (.node 59939 348923 405 486 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (1, 29, 43), (1, 29, 43), (2, 396, 459), (3, 405, 486)] (.nil) (.nil)) (.node 59958 115487 284 376 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (3, 63, 63), (1, 63, 63), (3, 284, 376)] (.nil) (.nil)))) (.node 60138 65819 387 455 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (3, 387, 455)] (.node 60084 140297 366 319 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (3, 54, 35), (1, 54, 35), (2, 366, 319)] (.node 60048 189383 447 302 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (2, 70, 101), (1, 70, 101), (1, 70, 101), (3, 447, 302)] (.nil) (.nil)) (.node 60135 103529 362 428 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (3, 51, 47), (2, 256, 183), (2, 362, 428)] (.nil) (.nil))) (.node 60237 226601 349 419 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (3, 119, 109), (1, 119, 109), (3, 349, 419)] (.node 60189 113255 381 330 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (1, 7, 8), (4, 381, 330)] (.nil) (.nil)) (.node 60240 189743 374 448 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (2, 67, 65), (2, 150, 145), (1, 150, 145), (3, 374, 448)] (.nil) (.nil)))))))
private def witSub3 : WitBST := .node 62118 119531 314 437 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (1, 9, 17), (3, 80, 91), (2, 314, 437)] (.node 61029 163193 472 461 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (1, 16, 13), (1, 16, 13), (1, 16, 13), (3, 472, 461)] (.node 60650 264239 372 446 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (2, 67, 65), (1, 67, 65), (2, 302, 290), (3, 372, 446)] (.node 60573 30623 278 373 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (1, 62, 62), (3, 139, 139), (3, 278, 373)] (.node 60368 189983 281 374 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (2, 145, 142), (2, 295, 286), (3, 281, 374)] (.node 60354 165377 436 295 [(2, 0, 0), (2, 5, 3), (2, 20, 12), (2, 38, 28), (1, 38, 28), (1, 38, 28), (2, 436, 295)] (.nil) (.node 60363 27401 476 348 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (2, 121, 112), (1, 121, 112), (2, 476, 348)] (.nil) (.nil))) (.node 60471 52079 298 383 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (3, 64, 64), (2, 298, 383)] (.node 60417 177785 487 482 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (1, 16, 13), (3, 126, 123), (2, 487, 482)] (.nil) (.nil)) (.node 60522 33695 290 284 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (1, 62, 62), (4, 290, 284)] (.nil) (.nil)))) (.node 60609 374753 423 391 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (2, 250, 167), (1, 250, 167), (3, 423, 391)] (.node 60597 128969 368 321 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (4, 56, 36), (1, 56, 36), (1, 56, 36), (2, 368, 321)] (.node 60594 82913 341 297 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (2, 250, 167), (2, 341, 297)] (.nil) (.nil)) (.node 60606 18395 417 370 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (4, 81, 128), (1, 81, 128), (2, 417, 370)] (.nil) (.nil))) (.node 60624 24191 271 272 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 271, 272)] (.node 60612 141287 450 410 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (4, 202, 174), (2, 450, 410)] (.nil) (.nil)) (.node 60647 301097 347 417 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 211, 178), (2, 461, 421), (3, 347, 417)] (.nil) (.nil))))) (.node 60837 129419 319 323 [(1, 0, 0), (2, 2, 1), (3, 4, 6), (1, 4, 6), (1, 4, 6), (2, 176, 189), (2, 319, 323)] (.node 60741 64619 336 352 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (2, 102, 122), (1, 102, 122), (2, 336, 352)] (.node 60702 107591 390 334 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (1, 28, 25), (2, 154, 207), (2, 390, 334)] (.node 60663 104519 444 301 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (1, 28, 25), (2, 154, 207), (1, 154, 207), (3, 444, 301)] (.nil) (.nil)) (.node 60708 141467 408 363 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (2, 155, 208), (4, 408, 363)] (.nil) (.nil))) (.node 60786 166187 321 442 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (3, 10, 14), (1, 10, 14), (1, 10, 14), (2, 321, 442)] (.node 60750 18665 360 427 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 103, 86), (3, 124, 87), (2, 360, 427)] (.nil) (.nil)) (.node 60804 169127 379 329 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (2, 69, 66), (1, 69, 66), (1, 69, 66), (3, 379, 329)] (.nil) (.nil)))) (.node 60930 166457 491 487 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (2, 52, 49), (2, 129, 124), (1, 129, 124), (2, 491, 487)] (.node 60894 206075 328 470 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (1, 29, 43), (1, 29, 43), (1, 29, 43), (3, 328, 470)] (.node 60852 141737 346 416 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (3, 245, 222), (3, 346, 416)] (.nil) (.nil)) (.node 60921 20105 463 429 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (1, 45, 34), (1, 45, 34), (2, 463, 429)] (.nil) (.nil))) (.node 60984 23207 305 387 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (2, 69, 66), (1, 69, 66), (2, 305, 387)] (.node 60983 105119 275 372 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (1, 62, 62), (1, 62, 62), (5, 275, 372)] (.nil) (.nil)) (.node 61019 56033 422 390 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (2, 465, 322), (3, 422, 390)] (.nil) (.nil)))))) (.node 61650 20975 300 289 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (1, 25, 23), (2, 300, 289)] (.node 61314 167177 363 317 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (2, 121, 112), (2, 257, 184), (2, 363, 317)] (.node 61080 46505 469 342 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (4, 469, 342)] (.node 61034 658175 270 271 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 496, 496), (5, 270, 271)] (.nil) (.node 61073 179015 443 300 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (1, 28, 25), (1, 28, 25), (2, 307, 388), (3, 443, 300)] (.nil) (.nil))) (.node 61164 60155 396 459 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (1, 29, 43), (1, 29, 43), (2, 396, 459)] (.node 61137 44783 287 282 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (1, 25, 23), (1, 25, 23), (3, 287, 282)] (.nil) (.nil)) (.node 61262 216233 345 415 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (5, 345, 415)] (.nil) (.nil)))) (.node 61434 17273 464 431 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (1, 16, 13), (1, 16, 13), (2, 464, 431)] (.node 61407 102107 333 474 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (3, 42, 52), (1, 42, 52), (2, 333, 474)] (.node 61368 93551 383 452 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (4, 148, 204), (2, 383, 452)] (.nil) (.nil)) (.node 61419 126695 376 328 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (2, 153, 146), (1, 153, 146), (3, 376, 328)] (.nil) (.nil))) (.node 61593 40841 474 346 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (1, 45, 34), (2, 248, 229), (2, 474, 346)] (.node 61503 204395 315 438 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (2, 102, 122), (2, 173, 187), (2, 315, 438)] (.nil) (.nil)) (.node 61647 204665 485 480 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (1, 16, 13), (1, 16, 13), (4, 485, 480)] (.nil) (.nil))))) (.node 61836 45275 415 368 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (3, 42, 52), (2, 171, 257), (2, 415, 368)] (.node 61740 45095 455 413 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (4, 99, 84), (1, 99, 84), (2, 455, 413)] (.node 61695 200681 468 341 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 103, 86), (1, 103, 86), (1, 103, 86), (3, 468, 341)] (.node 61677 57323 397 460 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (1, 9, 17), (1, 9, 17), (2, 397, 460)] (.nil) (.nil)) (.node 61701 65519 293 380 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (1, 25, 23), (4, 293, 380)] (.nil) (.nil))) (.node 61785 82043 419 494 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (3, 33, 56), (1, 33, 56), (2, 419, 494)] (.node 61752 47135 282 280 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (2, 145, 142), (1, 145, 142), (3, 282, 280)] (.nil) (.nil)) (.node 61829 163943 375 327 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (1, 7, 8), (2, 306, 291), (3, 375, 327)] (.nil) (.nil)))) (.node 61938 168347 403 359 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (3, 98, 120), (1, 98, 120), (3, 403, 359)] (.node 61920 96443 337 476 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (3, 15, 20), (1, 15, 20), (1, 15, 20), (2, 337, 476)] (.node 61842 168167 446 408 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (2, 153, 146), (4, 446, 408)] (.nil) (.nil)) (.node 61929 82313 361 316 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (1, 45, 34), (3, 125, 88), (2, 361, 316)] (.nil) (.nil))) (.node 61980 45545 356 424 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 103, 86), (1, 103, 86), (4, 356, 424)] (.node 61971 78059 335 351 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (1, 9, 17), (2, 210, 248), (2, 335, 351)] (.nil) (.nil)) (.node 62055 53561 480 464 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (2, 52, 49), (1, 52, 49), (1, 52, 49), (2, 480, 464)] (.nil) (.nil))))))) (.node 62963 157979 399 355 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (5, 399, 355)] (.node 62496 193967 389 456 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (4, 68, 100), (1, 68, 100), (2, 389, 456)] (.node 62298 70715 421 270 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (4, 35, 57), (1, 35, 57), (1, 35, 57), (2, 421, 270)] (.node 62163 19559 306 291 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (1, 7, 8), (2, 306, 291)] (.node 62160 193337 489 484 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (2, 52, 49), (1, 52, 49), (2, 260, 251), (2, 489, 484)] (.nil) (.node 62162 84383 279 278 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (1, 62, 62), (2, 292, 285), (3, 279, 278)] (.nil) (.nil))) (.node 62214 29927 303 385 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (2, 153, 146), (2, 303, 385)] (.node 62199 107393 434 294 [(2, 0, 0), (2, 5, 3), (2, 20, 12), (1, 20, 12), (2, 87, 72), (1, 87, 72), (2, 434, 294)] (.nil) (.nil)) (.node 62262 119801 484 479 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (2, 122, 113), (1, 122, 113), (1, 122, 113), (3, 484, 479)] (.nil) (.nil)))) (.node 62352 193697 426 394 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (2, 53, 30), (1, 53, 30), (1, 53, 30), (1, 53, 30), (3, 426, 394)] (.node 62316 121391 289 378 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (2, 67, 65), (1, 67, 65), (1, 67, 65), (3, 289, 378)] (.node 62310 158249 467 340 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 211, 178), (1, 211, 178), (3, 467, 340)] (.nil) (.nil)) (.node 62348 242843 401 357 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (2, 155, 208), (2, 393, 457), (3, 401, 357)] (.nil) (.nil))) (.node 62442 70985 367 320 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (3, 19, 18), (2, 128, 90), (1, 128, 90), (2, 367, 320)] (.node 62367 402623 277 277 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 136, 137), (3, 137, 138), (3, 277, 277)] (.nil) (.nil)) (.node 62451 157019 413 367 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (2, 71, 102), (3, 78, 126), (2, 413, 367)] (.nil) (.nil))))) (.node 62720 195497 466 339 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 398, 338), (3, 466, 339)] (.node 62598 120431 378 450 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (2, 149, 144), (4, 378, 450)] (.node 62568 47897 481 465 [(2, 0, 0), (1, 0, 0), (3, 6, 5), (1, 6, 5), (1, 6, 5), (1, 6, 5), (2, 481, 465)] (.node 62553 83483 400 356 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (3, 203, 244), (3, 400, 356)] (.nil) (.nil)) (.node 62595 353897 353 422 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (3, 51, 47), (1, 51, 47), (1, 51, 47), (3, 353, 422)] (.nil) (.nil))) (.node 62631 108203 318 441 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (2, 44, 53), (2, 83, 92), (1, 83, 92), (2, 318, 441)] (.node 62622 22169 494 369 [(2, 0, 0), (1, 0, 0), (3, 6, 5), (2, 57, 55), (1, 57, 55), (1, 57, 55), (2, 494, 369)] (.nil) (.nil)) (.node 62637 17243 331 472 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (2, 71, 102), (2, 207, 246), (2, 331, 472)] (.nil) (.nil)))) (.node 62877 34937 483 478 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (1, 16, 13), (2, 249, 231), (1, 249, 231), (3, 483, 478)] (.node 62777 83903 273 274 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 136, 137), (1, 136, 137), (5, 273, 274)] (.node 62766 54761 462 425 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 103, 86), (1, 103, 86), (2, 462, 425)] (.nil) (.nil)) (.node 62865 182369 431 398 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (3, 37, 27), (1, 37, 27), (2, 431, 398)] (.nil) (.nil))) (.node 62919 108743 457 308 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (3, 41, 32), (1, 41, 32), (2, 457, 308)] (.node 62880 48671 295 286 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (2, 145, 142), (2, 295, 286)] (.nil) (.nil)) (.node 62931 78959 286 377 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (2, 149, 144), (1, 149, 144), (3, 286, 377)] (.nil) (.nil)))))) (.node 63432 97415 460 310 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (4, 43, 33), (1, 43, 33), (1, 43, 33), (2, 460, 310)] (.node 63162 36167 382 331 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (1, 28, 25), (1, 28, 25), (1, 28, 25), (3, 382, 331)] (.node 63054 109793 340 296 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (3, 340, 296)] (.node 63009 45659 394 458 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (2, 71, 102), (1, 71, 102), (2, 394, 458)] (.node 62970 71975 453 412 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (3, 27, 42), (2, 205, 175), (2, 453, 412)] (.nil) (.nil)) (.node 63015 108923 416 492 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (2, 101, 121), (2, 172, 258), (2, 416, 492)] (.nil) (.nil))) (.node 63135 207449 495 371 [(2, 0, 0), (1, 0, 0), (4, 22, 22), (1, 22, 22), (1, 22, 22), (1, 22, 22), (2, 495, 371)] (.node 63072 391655 441 405 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (3, 66, 99), (1, 66, 99), (3, 441, 405)] (.nil) (.nil)) (.node 63159 109193 357 314 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (1, 45, 34), (1, 45, 34), (4, 357, 314)] (.nil) (.nil)))) (.node 63341 116207 283 375 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (1, 25, 23), (2, 300, 289), (3, 283, 375)] (.node 63252 73115 329 471 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (1, 2, 1), (3, 98, 120), (2, 329, 471)] (.node 63210 269033 350 420 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 103, 86), (2, 247, 227), (1, 247, 227), (3, 350, 420)] (.nil) (.nil)) (.node 63287 109433 482 477 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (1, 16, 13), (1, 16, 13), (2, 464, 431), (3, 482, 477)] (.nil) (.nil))) (.node 63378 171041 435 400 [(2, 0, 0), (2, 5, 3), (1, 5, 3), (3, 12, 10), (1, 12, 10), (1, 12, 10), (2, 435, 400)] (.node 63348 146411 312 435 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (1, 9, 17), (1, 9, 17), (4, 312, 435)] (.nil) (.nil)) (.node 63429 134273 433 293 [(2, 0, 0), (2, 5, 3), (2, 20, 12), (1, 20, 12), (1, 20, 12), (2, 180, 155), (2, 433, 293)] (.nil) (.nil))))) (.node 63681 183899 410 364 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (1, 2, 1), (2, 71, 102), (1, 71, 102), (4, 410, 364)] (.node 63620 343529 348 418 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 103, 86), (1, 103, 86), (2, 462, 425), (3, 348, 418)] (.node 63495 38303 292 285 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (1, 62, 62), (2, 292, 285)] (.node 63482 72935 439 403 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (2, 153, 146), (2, 303, 385), (3, 439, 403)] (.nil) (.nil)) (.node 63585 183719 451 411 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (2, 69, 66), (3, 96, 82), (2, 451, 411)] (.nil) (.nil))) (.node 63672 97865 365 318 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (3, 19, 18), (1, 19, 18), (2, 259, 185), (2, 365, 318)] (.node 63630 24059 414 491 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (1, 29, 43), (3, 79, 127), (2, 414, 491)] (.nil) (.nil)) (.node 63675 30503 391 335 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (3, 27, 42), (1, 27, 42), (2, 391, 335)] (.nil) (.nil)))) (.node 63774 24329 355 313 [(2, 0, 0), (1, 0, 0), (1, 0, 0), (2, 45, 34), (2, 121, 112), (1, 121, 112), (1, 121, 112), (3, 355, 313)] (.node 63726 24239 386 454 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (3, 26, 24), (2, 151, 205), (2, 386, 454)] (.node 63687 306791 438 402 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (1, 7, 8), (1, 7, 8), (1, 7, 8), (3, 146, 203), (3, 438, 402)] (.nil) (.nil)) (.node 63765 67451 334 475 [(1, 0, 0), (2, 2, 1), (1, 2, 1), (2, 29, 43), (2, 101, 121), (1, 101, 121), (2, 334, 475)] (.nil) (.nil))) (.node 63861 135083 316 439 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (2, 44, 53), (1, 44, 53), (2, 175, 188), (2, 316, 439)] (.node 63828 147311 373 447 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 25, 23), (1, 25, 23), (3, 64, 64), (1, 64, 64), (3, 373, 447)] (.nil) (.nil)) (.node 63900 24569 478 463 [(2, 0, 0), (1, 0, 0), (2, 16, 13), (1, 16, 13), (2, 122, 113), (1, 122, 113), (2, 478, 463)] (.nil) (.nil)))))))

private def witBST : WitBST :=
  .node 50997 94751 140 140 [(1, 0, 0), (1, 0, 0), (1, 0, 0), (1, 0, 0), (2, 62, 62), (2, 145, 142), (3, 140, 140)]
    (.node 41615 51911 118 73 [(1, 0, 0), (1, 0, 0), (2, 7, 8), (2, 28, 25), (4, 118, 73)] witSub0 witSub1)
    (.node 60273 177515 317 440 [(1, 0, 0), (2, 2, 1), (2, 9, 17), (1, 9, 17), (3, 34, 37), (1, 34, 37), (2, 317, 440)] witSub2 witSub3)

private lemma pass_keys_all_ok : checkAllPassKeys nmBST ozBST witBST = true := by decide +kernel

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

inductive Pair3 where
  | pair (u1 u2 : ℕ)

inductive Node9 where
  | mk (c0 c1 c2 : Pair3)

inductive Node81 where
  | mk (c0 c1 c2 c3 c4 c5 c6 c7 c8 : Node9)

inductive Tree729 where
  | mk (c0 c1 c2 c3 c4 c5 c6 c7 c8 : Node81)

@[inline] def lookupPair3 (p : Pair3) (r3 : ℕ) : ℕ :=
  match p with
  | .pair u1 u2 => bIf (Nat.beq r3 1) u1 (bIf (Nat.beq r3 2) u2 0)

@[inline] def lookupNode9 (n : Node9) (r9 : ℕ) : ℕ :=
  match n with
  | .mk c0 c1 c2 => lookupPair3 (sel3 c0 c1 c2 (r9 / 3)) (r9 % 3)

@[inline] def lookupNode81 (n : Node81) (r81 : ℕ) : ℕ :=
  match n with
  | .mk c0 c1 c2 c3 c4 c5 c6 c7 c8 =>
      lookupNode9 (sel9 c0 c1 c2 c3 c4 c5 c6 c7 c8 (r81 / 9)) (r81 % 9)

def lookupTree729 (tr : Tree729) (r729 : ℕ) : ℕ :=
  match tr with
  | .mk c0 c1 c2 c3 c4 c5 c6 c7 c8 =>
      lookupNode81 (sel9 c0 c1 c2 c3 c4 c5 c6 c7 c8 (r729 / 81)) (r729 % 81)

def checkPair3 (f : ℕ → ℕ → Bool) (base : ℕ) : Pair3 → Bool
  | .pair u1 u2 => f (base + 1) u1 && f (base + 2) u2

def checkNode9 (f : ℕ → ℕ → Bool) (base : ℕ) : Node9 → Bool
  | .mk c0 c1 c2 =>
      checkPair3 f base c0 && checkPair3 f (base + 3) c1 && checkPair3 f (base + 6) c2

def checkNode81 (f : ℕ → ℕ → Bool) (base : ℕ) : Node81 → Bool
  | .mk c0 c1 c2 c3 c4 c5 c6 c7 c8 =>
      checkNode9 f base c0 &&
      checkNode9 f (base + 9) c1 &&
      checkNode9 f (base + 18) c2 &&
      checkNode9 f (base + 27) c3 &&
      checkNode9 f (base + 36) c4 &&
      checkNode9 f (base + 45) c5 &&
      checkNode9 f (base + 54) c6 &&
      checkNode9 f (base + 63) c7 &&
      checkNode9 f (base + 72) c8

def checkTree729 (f : ℕ → ℕ → Bool) (base : ℕ) : Tree729 → Bool
  | .mk c0 c1 c2 c3 c4 c5 c6 c7 c8 =>
      checkNode81 f base c0 &&
      checkNode81 f (base + 81) c1 &&
      checkNode81 f (base + 162) c2 &&
      checkNode81 f (base + 243) c3 &&
      checkNode81 f (base + 324) c4 &&
      checkNode81 f (base + 405) c5 &&
      checkNode81 f (base + 486) c6 &&
      checkNode81 f (base + 567) c7 &&
      checkNode81 f (base + 648) c8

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

def codeRev (J packed b : ℕ) : ℕ :=
  (packed / 64 ^ (J - b)) % 64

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

@[inline] def minNat (a b : ℕ) : ℕ :=
  bIf (Nat.ble a b) a b

lemma le_minNat {c a b : ℕ} (ha : c ≤ a) (hb : c ≤ b) : c ≤ minNat a b := by
  unfold minNat; rw [bIf_eq_if]; split_ifs <;> assumption

def checkAgesCap : ℕ → ℕ → Bool
  | packed, 0 => Nat.ble (packed % 64) 56
  | packed, k + 1 => Nat.ble (packed % 64) 56 && checkAgesCap (packed / 64) k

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

def unitMaxGainRev (D K : ℕ) : ℕ → ℕ → ℕ
  | 0, packed =>
      let c := packed % 64
      bIf (Nat.beq c 0) 0 (c + K * minNat D 1)
  | k + 1, packed =>
      let c := packed % 64
      let here := bIf (Nat.beq c 0) 0 (c + K * minNat D (k + 2))
      natMax here (unitMaxGainRev D K k (packed / 64))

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

def checkQ1RevTail : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, srcRem, dstRem =>
      let srcNext := srcRem / 64
      let c := srcNext % 64
      (Nat.beq c 0 || Nat.ble c (dstRem % 64)) &&
      checkQ1RevTail k srcNext (dstRem / 64)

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

def checkQ1Rev (J src dst : ℕ) : Bool :=
  let dstJ := dst % 64
  let cJ := src % 64
  let src1 := src / 64
  let cJm1 := src1 % 64
  (Nat.beq cJ 0 || Nat.ble cJ dstJ) &&
  (Nat.beq cJm1 0 || Nat.ble cJm1 dstJ) &&
  checkQ1RevTail (J - 1) src1 (dst / 64)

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

def checkHighHRevTail (qCost : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, srcRem, dstRem =>
      let srcNext := srcRem / 64
      let sc := srcNext % 64
      let dc := dstRem % 64
      (Nat.beq sc 0 || (Nat.ble 1 dc && Nat.ble sc (dc + qCost))) &&
      checkHighHRevTail qCost k srcNext (dstRem / 64)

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

def checkHighHRev (D J K qCost src dst : ℕ) : Bool :=
  let src1 := src / 64
  let scJ := natMax (src % 64) (src1 % 64)
  let dcJ := dst % 64
  (Nat.beq scJ 0 || (Nat.ble 1 dcJ && Nat.ble (scJ + D * K) (dcJ + qCost))) &&
  checkHighHRevTail qCost (J - 1) src1 (dst / 64)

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

def allowLagBool (D H h zf lag : ℕ) : Bool :=
  Nat.ble h lag && Nat.ble (lag + 1) (h + D) &&
  !(Nat.ble (h + 1) lag && Nat.ble h H &&
    Nat.ble (minHTable (lag - h) (zf % 3 ^ (lag - h + 1))) h)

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

def countAllowedBelow (D H h zf : ℕ) : ℕ → ℕ
  | 0 => 0
  | b + 1 => bIf (allowLagBool D H h zf b) 1 0 + countAllowedBelow D H h zf b

lemma countAllowedBelow_succ (D H h zf b : ℕ) :
    countAllowedBelow D H h zf (b + 1) =
      bIf (allowLagBool D H h zf b) 1 0 + countAllowedBelow D H h zf b := rfl

def countAllowedFrom (D H h zf start : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => bIf (allowLagBool D H h zf start) 1 0 + countAllowedFrom D H h zf (start + 1) len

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

def checkSinglePassRevTail (D H K h zf qCost : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | k + 1, srcRem, dstRem, curPref, maxLhs =>
      let srcNext := srcRem / 64
      let sc := srcNext % 64
      let dcB := dstRem % 64
      let okEmpty := Nat.beq sc 0 || (Nat.ble 1 dcB && Nat.ble sc (dcB + qCost))
      bIf okEmpty
        (let maxLhs' := bIf (Nat.beq sc 0) maxLhs (natMax maxLhs (sc + K * curPref))
         let dstNext := dstRem / 64
         bIf (allowLagBool D H h zf k)
           (let curPref' := curPref - 1
            let dcLag := dstNext % 64
            (Nat.beq maxLhs' 0 || (Nat.ble 1 dcLag && Nat.ble maxLhs' (dcLag + K * curPref' + qCost))) &&
            checkSinglePassRevTail D H K h zf qCost k srcNext dstNext curPref' maxLhs')
           (checkSinglePassRevTail D H K h zf qCost k srcNext dstNext curPref maxLhs'))
        false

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

def checkSinglePassRev (D H J K h zf qCost src dst : ℕ) : Bool :=
  let cntLtJ := countAllowedBelow D H h zf J
  let extrasJ := countAllowedFrom D H h zf J (D - 1)
  let src1 := src / 64
  let scJ := natMax (src % 64) (src1 % 64)
  let dcJ := dst % 64
  let okEmptyJ := Nat.beq scJ 0 || (Nat.ble 1 dcJ && Nat.ble (scJ + K * extrasJ) (dcJ + qCost))
  bIf okEmptyJ
    (let maxLhs1 := bIf (Nat.beq scJ 0) 0 (scJ + K * (cntLtJ + extrasJ))
     let dst1 := dst / 64
     bIf (allowLagBool D H h zf (J - 1))
       (let cnt1 := cntLtJ - 1
        let dcLag := dst1 % 64
        (Nat.beq maxLhs1 0 || (Nat.ble 1 dcLag && Nat.ble maxLhs1 (dcLag + K * cnt1 + qCost))) &&
        checkSinglePassRevTail D H K h zf qCost (J - 1) src1 dst1 cnt1 maxLhs1)
       (checkSinglePassRevTail D H K h zf qCost (J - 1) src1 dst1 cntLtJ maxLhs1))
    false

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

def ValidInvChain (modY : ℕ) : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | qCur, (q0, inv2q) :: rest =>
      q0 = qCur ∧ (2 ^ qCur * inv2q) % modY = 1 ∧ ValidInvChain modY (qCur + 1) rest

def checkQsGe2 (D H J K modX modY : ℕ) (lookup : ℕ → ℕ)
    (src n3 umg : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | qEnd, [] =>
      Nat.ble umg ((53 - D * K) + (K + 1) * (qEnd - 1))
  | _qEnd, (q0, inv2q) :: rest =>
      let qCost := (K + 1) * (q0 - 1)
      bIf (Nat.ble umg ((53 - D * K) + qCost))
        true
        (let y := (n3 * inv2q) % modY
         let dst := lookup (y % modX)
         let okQ : Bool :=
           bIf (Nat.ble umg ((dst % 64) + qCost))
             true
             (let hs := split3Cap (y + 1) J
              let h := hs.1
              let s := hs.2
              bIf (Nat.ble J h)
                (checkHighHRev D J K qCost src dst)
                (let zf := bIf (Nat.ble h H) (s * (2 ^ h) - 1) 0
                 checkSinglePassRev D H J K h zf qCost src dst))
         okQ && checkQsGe2 D H J K modX modY lookup src n3 umg (q0 + 1) rest)

def checkOneUnitGen (D H J K modX modY inv2_1 : ℕ) (invGe2 : List (ℕ × ℕ))
    (lookup : ℕ → ℕ) (x src : ℕ) : Bool :=
  Nat.ble 53 (codeRev J src 1) &&
  Nat.ble (53 - D * K) (src % 64) &&
  checkAgesCap src J &&
  let n3 := 3 * x + 1
  let y1 := (n3 * inv2_1) % modY
  checkQ1Rev J src (lookup (y1 % modX)) &&
  let umg := unitMaxGainRev D K J src
  checkQsGe2 D H J K modX modY lookup src n3 umg 2 invGe2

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
/-- Exact integer power inequality `(49153 / 16384) ^ 400 < 2 ^ 634` certified in the Lean kernel. -/
theorem pow_49153_400_lt : 49153 ^ 400 < 2 ^ 634 * 16384 ^ 400 := by decide +kernel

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

private def pot7Sub0 : Tree729 :=
.mk
  (.mk
    (.mk (.pair 0xe35c2b9a1759559 0x38d70ae689e699) (.pair 0xd35c2986585b5d9 0x35ba6aa681c619) (.pair 0xc35a2481c592399 0x35d6e9aa9a0719))
    (.mk (.pair 0xe35c2bbeb961759 0x35d6b9a1759559) (.pair 0xe35c34c2a9a279a 0x35ae69616d74d9) (.pair 0xbf59e37db5d33d9 0x35df5beb9e37db))
    (.mk (.pair 0xe35c268637db5d9 0x38d70d30aa689e) (.pair 0xe35d30ae171e699 0x35ae37db5d3319) (.pair 0xbb599c5d238a199 0x35d77d6fae78df))
    (.mk (.pair 0xe35c2baa681c619 0x38d709a18df6d9) (.pair 0xd35c2685d655459 0x35b28920718519) (.pair 0xbb59a16d74cf2d9 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2fae585d659 0x35d6b9a8920719) (.pair 0xd35c30c29961759 0x35ae685e696499) (.pair 0xbb59a185c5d2459 0x35e35c268637db))
    (.mk (.pair 0xe35c2685d655459 0x35d70ae685d659) (.pair 0xe35d3099c79a599 0x35ae17db5d32d9) (.pair 0xbb59a279a592319 0x35d75ae585d659))
    (.mk (.pair 0xe35c2b85c6133d9 0x38d70beb96175b) (.pair 0xdb5caeaa689e699 0x35baa9a37db5d9) (.pair 0xcb5aa689e692599 0x35d6b9a179a599))
    (.mk (.pair 0xe35c2da6585d659 0x35d6b8637db5d9) (.pair 0xdb5c32baa9a279a 0x35ae681c614419) (.pair 0xc75a6585748e299 0x35db5caeaa689e))
    (.mk (.pair 0xe35c2681c614419 0x38d74c2672279a) (.pair 0xe35d30aeda6585d 0x37cefae78df6da) (.pair 0xbb599c592388119 0x35d75d6eaa689e)))
  (.mk
    (.mk (.pair 0xe35c2b9a37db5d9 0x38d70ae1759559) (.pair 0xd35c278df6d7459 0x35ae69a279a599) (.pair 0xbb59a279a592399 0x35d6fae69e37db))
    (.mk (.pair 0xe35c2baebbebaaa 0x35d6b9a279a599) (.pair 0xe35c34c2b9a279a 0x35ae68678df6db) (.pair 0xbb59a175954e459 0x35d75ae18df6d9))
    (.mk (.pair 0xe35c2685c614419 0x36d70caeaa68a0) (.pair 0xe35d30ae69a6aaa 0x35ae78df6d7459) (.pair 0xbb599f6d7387259 0x35d76d72baa9a2))
    (.mk (.pair 0xe35c2ba2481c619 0x38d709a0718519) (.pair 0xd35c2685c6133d9 0x35ae6860716499) (.pair 0xbb59a15d238a199 0x35df3beb9e37db))
    (.mk (.pair 0xe35c2fae8920719 0x35d6bae78df6db) (.pair 0xe35c30c34c2da65 0x37cefae78df6db) (.pair 0xc75a6196171e699 0x35e35c2b961759))
    (.mk (.pair 0xe35c2685d655459 0x36d72baa9a279a) (.pair 0xe35d309a179a599 0x35ae171c81c599) (.pair 0xbb59a175954d459 0x35d75beb9a78df))
    (.mk (.pair 0xe35c2b861759559 0x38d70aebaefaea) (.pair 0xd35c2681c612399 0x35baa99c5d33d9) (.pair 0xbf59e37db5d1359 0x35d6b9a19e37db))
    (.mk (.pair 0xe35c2da6585d659 0x35d6b961759559) (.pair 0xd35c30aa689779b 0x35ae681c614419) (.pair 0xcb5aa689c79a599 0x35db5c32baa9a2))
    (.mk (.pair 0xe35c2671c71c81f 0x38d74c2b9a6aaa) (.pair 0xe35d30ae68df6d9 0x35ae37db5d3259) (.pair 0xbb59a1759551359 0x35d75db5caeaa6)))
  (.mk
    (.mk (.pair 0xe35c2b9a0718519 0x38d70ae8920719) (.pair 0xdb5caeaa689e699 0x35ba69aa9a1965) (.pair 0xbb59a271e696499 0x35d6b9a181c599))
    (.mk (.pair 0xe35c2bae685c6db 0x35d6b9a37db5d9) (.pair 0xe35c34c2fae6965 0x35ae68df6d74d9) (.pair 0xc75a6585d655459 0x35d75aeb9e37db))
    (.mk (.pair 0xe35c2696179a599 0x38d70c30d30bef) (.pair 0xe35d30ae685d659 0x35ae37db5d3319) (.pair 0xbb59a1759551359 0x35d78d70ae78df))
    (.mk (.pair 0xe35c2b9aa9a1820 0x38d709a1759559) (.pair 0xd35c29961759559 0x35baa9a279a599) (.pair 0xbb59a15d2389159 0x35d6b85c7237db))
    (.mk (.pair 0xe35c2fae685d659 0x35d6b9a1759559) (.pair 0xe35c30d309a68a0 0x35ae685b5d33d9) (.pair 0xc35a21861861924 0x35e35c2baebbef))
    (.mk (.pair 0xe35c2685c81c599 0x35d70ae892071b) (.pair 0xe35d309a19616d9 0x35ae181c5d3399) (.pair 0xbb599d65544d219 0x35d75ae68678e0))
    (.mk (.pair 0xe35c2b85c6133d9 0x38d70b6996175b) (.pair 0xd35c2681c614419 0x35baa9a181c599) (.pair 0xbb59a17174cf2d9 0x35d6b9a1759559))
    (.mk (.pair 0xe35c2b9a585b5d9 0x35d6b9a271e699) (.pair 0xd35c30a6585d659 0x35ae67db5d32d9) (.pair 0xc75a6585c5d33d9 0x35e35d30ae6aaa))
    (.mk (.pair 0xe35c29961759559 0x38d74c2da6585d) (.pair 0xe35d30beb961820 0x35ae37db5d3359) (.pair 0xbb599c5d33cb1d9 0x35d75d76d72baa)))
  (.mk
    (.mk (.pair 0xe35c2b9a171c820 0x38d70ae685d659) (.pair 0xd35c278637db6db 0x35ba6aa68637db) (.pair 0xdf5beb9e37d76db 0x35d6e9a6aa6965))
    (.mk (.pair 0xe35c2bbeb9a5860 0x35d6b99c79a599) (.pair 0xe35c34c2a9a279b 0x35ae69617174d9) (.pair 0xbb59a17174cf2d9 0x35d75ae68df6d9))
    (.mk (.pair 0xe35c268619616d9 0x38d70d30beb9a5) (.pair 0xe35d30ae689e699 0x35baa9a279a599) (.pair 0xbb599d65544d259 0x35d75d6bae78df))
    (.mk (.pair 0xe35c2baa696171b 0x38d709a585e699) (.pair 0xd35c29961759559 0x35baa9a279a599) (.pair 0xbb59a1718510319 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2fae1718519 0x35d6b9aa9a071b) (.pair 0xd35c30c29861965 0x35ae6860716499) (.pair 0xbf59e18df6d74d9 0x35e35c2b9e37db))
    (.mk (.pair 0xe35c2685c614419 0x36d72baa9a279a) (.pair 0xe35d30aa689e699 0x35ae17db5d3399) (.pair 0xbb599c5d2387219 0x35d75ae171c8e0))
    (.mk (.pair 0xe35c2b961759559 0x38d70beb9a1759) (.pair 0xd35c2681c612399 0x35baa9a18df6d9) (.pair 0xbb59a17174cf2d9 0x35d6b9a1718519))
    (.mk (.pair 0xe35c2da6585d659 0x35d6b861861964) (.pair 0xdb5c32baa9a279a 0x35ae67db5d3359) (.pair 0xc75a6585c614419 0x35d75c2ba2481c))
    (.mk (.pair 0xe35c2681c612399 0x38d74c2a9a5860) (.pair 0xe35d30aebb69961 0x35ae689e696499) (.pair 0xbb599c614408319 0x35d75d6b9a19e5)))
  (.mk
    (.mk (.pair 0xe35c2b9a18637db 0x38d70ae585d659) (.pair 0xd35c29961759559 0x35b26a2481e699) (.pair 0xbb59a279a592399 0x35d6fae78637db))
    (.mk (.pair 0xe35c2baefae6aaa 0x35d6b9a179a599) (.pair 0xe35c34c2baa6860 0x35ae68637db5d9) (.pair 0xbb59a1718510319 0x35d75b2891d820))
    (.mk (.pair 0xe35c2689e692599 0x35d70c2b9a1820) (.pair 0xe35d30ae8920719 0x35ae37db5d3359) (.pair 0xbb59a1759551359 0x35d78d74c2baaa))
    (.mk (.pair 0xe35c2ba2481c619 0x38d70ae78df6db) (.pair 0xd35c2685c614419 0x35ae685c79a599) (.pair 0xbb59a15d33cb1d9 0x35d6b961759559))
    (.mk (.pair 0xe35c2faea9a171b 0x35d6baa68df6d9) (.pair 0xdb5c30c30caeaa6 0x35ae689e696499) (.pair 0xc75a619616d7599 0x35e35c2b9a279a))
    (.mk (.pair 0xe35c2685d655459 0x35d70ae19a279b) (.pair 0xe35d309a1759559 0x35ae171e696499) (.pair 0xbb599c5d23881d9 0x35d75ba69aa9a5))
    (.mk (.pair 0xe35c2b85c81c5d9 0x38d70aefae6965) (.pair 0xd35c2681c614419 0x35baa9a0718519) (.pair 0xbb59a1759551359 0x35d6b9a689e699))
    (.mk (.pair 0xe35c2b9e37d86db 0x35d6b961759559) (.pair 0xd35c30a6585d659 0x35ae67db5d3299) (.pair 0xcb5aa689e696499 0x35e35c34c2faea))
    (.mk (.pair 0xe35c2671e696499 0x38d74c2b9a279a) (.pair 0xe35d30ae685e699 0x35ae37db5d3319) (.pair 0xbb59a0718510319 0x35d75d75aeb9e5)))
  (.mk
    (.mk (.pair 0xe35c2b9a0718519 0x38d70aea9a5860) (.pair 0xd35c2ca2481c6db 0x35b669a69a6a69) (.pair 0xc35a24720716499 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2bae682175b 0x35d6b9a19616d9) (.pair 0xe35c34c2b9a0860 0x35ae68df6d74d9) (.pair 0xbf59e37db5d3459 0x35d75ae6aa681c))
    (.mk (.pair 0xe35c269616114d9 0x35d70c30ae59a5) (.pair 0xe35d30ae681c6db 0x35ae37db5d3359) (.pair 0xc75a6585d655459 0x35d78d70ae78df))
    (.mk (.pair 0xe35c2b9a6a24820 0x38d709a1718519) (.pair 0xd35c2891c71c820 0x35b28920718519) (.pair 0xbb59a175954d459 0x35d6b861759559))
    (.mk (.pair 0xe35c2fae69616d9 0x35d6ba2481c619) (.pair 0xe35c30d30aefaea 0x35ae685c614419) (.pair 0xc75a6186585b5d9 0x35e35c2fae685d))
    (.mk (.pair 0xe35c2685e696499 0x35d70aea9a0719) (.pair 0xe35d309a585c6db 0x35be1ae78df6db) (.pair 0xbb59a0718510319 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b85c614419 0x38d70b6996175b) (.pair 0xd35c278df6d7459 0x35baa9a1718519) (.pair 0xbb59a171648e299 0x35d6b99f89e699))
    (.mk (.pair 0xe35c2da6585d659 0x35d6b9a279e699) (.pair 0xd35c30a6585d659 0x35ae67db5d32d9) (.pair 0xc75a6585d655459 0x35e35d30aa6965))
    (.mk (.pair 0xe35c278df6d7499 0x38d74c2baeda65) (.pair 0xe35d30beb9a175b 0x35ae37db5d3319) (.pair 0xbb599c5d33cb1d9 0x35d75d75be9ae7)))
  (.mk
    (.mk (.pair 0xe35c2b9e37d96da 0x38d70ae6861965) (.pair 0xd35c278618df6d9 0x35ba6aa685c619) (.pair 0xcb5aa689e696499 0x35d6c9a8920820))
    (.mk (.pair 0xe35c2bbeb9a8920 0x35d6b9a279a599) (.pair 0xe35c34c268df79b 0x35ae696171c820) (.pair 0xc35a2481c614419 0x35d75ae685e699))
    (.mk (.pair 0xe35c2686585c6db 0x38d70d30aea9a5) (.pair 0xe35d30ae1759559 0x35ae37db5d32d9) (.pair 0xbb59a175954d459 0x35d77d6fae78e0))
    (.mk (.pair 0xe35c2baa685c619 0x38d709a37db5d9) (.pair 0xd35c29961759559 0x35ae685c614419) (.pair 0xbb59a161440c219 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2fae185d659 0x35d6b9a6aa681c) (.pair 0xdb5c30caeaa689e 0x35ae685c79a599) (.pair 0xbf59e18df6d74d9 0x35e35c2b9e37db))
    (.mk (.pair 0xe35c2b9e37d76db 0x35d70ae68df6d9) (.pair 0xe35d30aa689e699 0x35ae17db5d3399) (.pair 0xbb59a1759551359 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b85c6133d9 0x38d70bebaa6860) (.pair 0xd35c2681c614419 0x35baa9a585c820) (.pair 0xbb59a1718510319 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2b99c81c6db 0x35d6b96585b5d9) (.pair 0xd35c30aa19a279b 0x35ae685d655459) (.pair 0xc75a6585954e459 0x35d75c2b86689e))
    (.mk (.pair 0xe35c2681c614419 0x38d74c2685d659) (.pair 0xe35d30aefae5860 0x35ae37db5d3359) (.pair 0xbb599c592388119 0x35d75d6e9a6aaa)))
  (.mk
    (.mk (.pair 0xe35c2b9a585b5d9 0x38d70ae586071b) (.pair 0xd35c278df6d74d9 0x35b26a2481c619) (.pair 0xbb59a279a592399 0x35d6eaa681c619))
    (.mk (.pair 0xe35c2baeda65965 0x35d6b9a1759559) (.pair 0xe35c34c2b86279a 0x35ae68618637db) (.pair 0xbf59e37db5d33d9 0x35df5beb9e37db))
    (.mk (.pair 0xe35c268df6d74d9 0x36d70caeaa68a0) (.pair 0xe35d30aea9a071b 0x35ae37db5d3359) (.pair 0xbb59a0718510319 0x35d78d70d30bef))
    (.mk (.pair 0xe35c2ba2481c619 0x38d7099c89e699) (.pair 0xd35c2b9e37db5d9 0x35ae685e696499) (.pair 0xbb59a16d74cf2d9 0x35d6b961759559))
    (.mk (.pair 0xe35c2fae6a2481c 0x35d6baa685e699) (.pair 0xdb5c30c32baa9a2 0x35ae685c614419) (.pair 0xc75a61961759559 0x35e35c2baa6965))
    (.mk (.pair 0xe35c2685d655459 0x36d72baa9a279b) (.pair 0xe35d309a1759559 0x35ae1720716499) (.pair 0xbb599c5d2388119 0x35d77cefae78df))
    (.mk (.pair 0xe35c2b85e696499 0x38d70aeb9a0860) (.pair 0xdb5caeaa689e699 0x35baa9a1759559) (.pair 0xdf5beb9e37d76db 0x35d6b9a37db5d9))
    (.mk (.pair 0xe35c2b9a181c599 0x35d6b8df6d74d9) (.pair 0xd35c309a0718519 0x35ae67db5d3359) (.pair 0xd35b28920717599 0x35db5c30caeaa6))
    (.mk (.pair 0xe35c277237db5d9 0x38d74c2b9a2820) (.pair 0xe35d30b69961759 0x35ae585d655459) (.pair 0xbb59a0718510319 0x35d75e35c2b9e3)))
  (.mk
    (.mk (.pair 0xe35c2b99f6d7459 0x38d70ae69a8920) (.pair 0xd35c29961759559 0x35b269a8920719) (.pair 0xbb59a271c79a599 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2bb699637db 0x35d6b9a78df6db) (.pair 0xe35c34c2bb69965 0x35ae68df6d74d9) (.pair 0xbb59a1759551459 0x35d75ae89237db))
    (.mk (.pair 0xe35c269617174d9 0x38d70c34c2bbef) (.pair 0xe35d30ae68df6d9 0x35ae37db5d3299) (.pair 0xbf59e37db5d2359 0x35d78d70beb9a5))
    (.mk (.pair 0xe35c2b9a8920719 0x38d709a179a599) (.pair 0xd35c29961759559 0x35ae685d655459) (.pair 0xbb59a16d74cf2d9 0x35d6f86b9e37db))
    (.mk (.pair 0xe35c2fae685c6db 0x35d6bae78df6db) (.pair 0xe35c30d30ae6965 0x35baa9a279a599) (.pair 0xbf59e18637db5d9 0x35e35c2da6585d))
    (.mk (.pair 0xe35c26860716499 0x36d72baaaa6860) (.pair 0xe35d309a37db5d9 0x35ae189e696499) (.pair 0xbb599c5d238a199 0x35d75ae686279a))
    (.mk (.pair 0xe35c2b961759559 0x38d70b6996175b) (.pair 0xd35c2681c612399 0x35baa9a1718519) (.pair 0xbb59a17174cf2d9 0x35d6b9a1759559))
    (.mk (.pair 0xe35c2b9a18df6d9 0x35d6b9a279a599) (.pair 0xd35c30a6585d659 0x35ae67db5d3319) (.pair 0xc75a6585c5d33d9 0x35e35d30aebbef))
    (.mk (.pair 0xe35c2681c612399 0x38d74c2fae6860) (.pair 0xe35d30beba2481c 0x35ae585d655459) (.pair 0xbb599c59238a199 0x35d75d75df3beb)))

private def pot7Sub1 : Tree729 :=
.mk
  (.mk
    (.mk (.pair 0xe35c2b9e37db5d9 0x38d70ae78df6db) (.pair 0xd35c2986585e699 0x35be6ae78df6db) (.pair 0xc35a2481c592399 0x35d6e9aa9a1719))
    (.mk (.pair 0xe35c2bbeb961759 0x35d6b9a279a599) (.pair 0xe35c34c2686279b 0x35ae69616d74d9) (.pair 0xbb59a171648e299 0x35d75ae689e699))
    (.mk (.pair 0xe35c268637db5d9 0x38d70d309a689e) (.pair 0xe35d30ae189e699 0x35ae37db5d3319) (.pair 0xbb599c5d23881d9 0x35d75d6b9e18e0))
    (.mk (.pair 0xe35c2baa681c619 0x38d709a196171b) (.pair 0xd35c29961759559 0x35ae685d655459) (.pair 0xbb59a169648c219 0x35d6b961759559))
    (.mk (.pair 0xe35c2fae585d659 0x35d6b9a892071b) (.pair 0xdb5c30caeaa689e 0x35ae685e696499) (.pair 0xbf59e18df6d74d9 0x35e35c268df6d9))
    (.mk (.pair 0xe35c2689e696499 0x35d70ae685d820) (.pair 0xe35d309a071e699 0x35ae17db5d3399) (.pair 0xbb59a0718510319 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b85c6133d9 0x38d70beb861759) (.pair 0xd35c2681c614419 0x35baa9a37db5d9) (.pair 0xbb59a279a592359 0x35d6b9a171e699))
    (.mk (.pair 0xe35c2da6585d659 0x35d6b8637db5d9) (.pair 0xdb5c32baa9a279a 0x35ae67db5d3359) (.pair 0xc75a6585b5d33d9 0x35d75c2b9a37db))
    (.mk (.pair 0xe35c2685d655459 0x38d74c2a9a279a) (.pair 0xe35d30aeda65860 0x35ae585d655459) (.pair 0xbb599c592386099 0x35d75d6eaa689e)))
  (.mk
    (.mk (.pair 0xe35c2b9a37db6db 0x38d70ae585d659) (.pair 0xd35c2b9e37d76db 0x35ae69a1759559) (.pair 0xcb5aa689e692599 0x35d6eaa6961820))
    (.mk (.pair 0xe35c2baebaebbae 0x35d6b9a1759559) (.pair 0xe35c34c2b9a279b 0x35ae686585b5d9) (.pair 0xbb59a171748e299 0x35d75ae59616d9))
    (.mk (.pair 0xe35c268df6d74d9 0x35d70c2b9668a0) (.pair 0xe35d30ae6aa681c 0x37cefae78df6db) (.pair 0xbb599f6d744d319 0x35d75d70ae59a5))
    (.mk (.pair 0xe35c2ba2481c619 0x38d709a0718519) (.pair 0xd35c2689e692599 0x35b2892279a599) (.pair 0xbb59a15d238a199 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2fae8920719 0x35d6baa681c619) (.pair 0xe35c30c34c2a9a2 0x35ae685d655459) (.pair 0xc75a6196181c5d9 0x35e35c2b961820))
    (.mk (.pair 0xe35c278df6d7499 0x35d70ae585d659) (.pair 0xe35d309a171c820 0x35ae171c79a599) (.pair 0xbb599c5d33cb1d9 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b860716499 0x38d70aebb69965) (.pair 0xd35c2681c612399 0x35baa9a0718519) (.pair 0xcb5aa689e696499 0x35d6b9a1861965))
    (.mk (.pair 0xe35c2da6585d659 0x35d6b8df6d74d9) (.pair 0xd35c309a0718519 0x35baa9a279a599) (.pair 0xcb5aa689c71e699 0x35db5c32baa9a2))
    (.mk (.pair 0xe35c2671c81c6db 0x38d74c2baa681c) (.pair 0xe35d30b6996175b 0x35ae37db5d32d9) (.pair 0xbb599e69648c219 0x35d75e35c34c2f)))
  (.mk
    (.mk (.pair 0xe35c2b9a1759559 0x38d70ae8920719) (.pair 0xd35c299617174d9 0x35ba69aa9a071b) (.pair 0xbb59a171c5d1499 0x35d6b9a179a599))
    (.mk (.pair 0xe35c2bae685c75b 0x35d6b9a37db5d9) (.pair 0xe35c34c2fae585d 0x35ae68df6d7459) (.pair 0xcf5ae78df6d7499 0x35d75aea9a1820))
    (.mk (.pair 0xe35c2696171c820 0x36d70c30caeaaa) (.pair 0xe35d30ae685e699 0x35ae585d655459) (.pair 0xbb59a1759551359 0x35d78d70aea9a5))
    (.mk (.pair 0xe35c2b9aa9a5860 0x38d709a1759559) (.pair 0xdb5caeaa689e699 0x35ae685c5d33d9) (.pair 0xbb59a15d2389159 0x35d6b85c81c599))
    (.mk (.pair 0xe35c2fae685d659 0x35d6ba2481c619) (.pair 0xe35c30d309a08a0 0x35ae685b5d33d9) (.pair 0xbf59e18618df6db 0x35e35c2bb69961))
    (.mk (.pair 0xe35c2685c79a599 0x36d72baa9a279a) (.pair 0xe35d309a18637db 0x35ae181c5d3399) (.pair 0xbb599f6d74cf2d9 0x35d75ae69a279a))
    (.mk (.pair 0xe35c2b85c614419 0x38d70ae686071b) (.pair 0xd35c2681c614419 0x35baa9a179a599) (.pair 0xbb59a1718510319 0x35d6b9a1759559))
    (.mk (.pair 0xe35c2b9a585c820 0x35d6ca2481c5d9) (.pair 0xdb5c32baa9a279a 0x35ae67db5d32d9) (.pair 0xc75a6585c5d33d9 0x35e35d30ae68a0))
    (.mk (.pair 0xe35c2685d655459 0x38d74c2da6585d) (.pair 0xe35d30beb85c75b 0x35ae37db5d3319) (.pair 0xbb599d65544d219 0x35d75d78d70ae7)))
  (.mk
    (.mk (.pair 0xe35c2b9a181c6db 0x38d70ae689e81f) (.pair 0xd35c2a86689e699 0x35ba6aa68df6d9) (.pair 0xc75a6585d655459 0x35d6c9a6a2481c))
    (.mk (.pair 0xe35c2bbeb9a1759 0x35d6b9a071e699) (.pair 0xe35c34c2685d659 0x35ae69e37db5d9) (.pair 0xbb59a171648e299 0x35d75ae69e37db))
    (.mk (.pair 0xe35c268618637db 0x38d70d30aeda65) (.pair 0xe35d30ae37d86db 0x35ae37db5d3359) (.pair 0xbb599d65544d259 0x35d75d6ba248e0))
    (.mk (.pair 0xe35c2baa6861965 0x38d709a585c5d9) (.pair 0xd35c29961759559 0x35b69961759559) (.pair 0xcb5aa689e692599 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2fae585d659 0x35d6b9aa9a1820) (.pair 0xd35c30c2a99f89e 0x35ae6860717499) (.pair 0xbf59e18df6d74d9 0x35e35c2685e699))
    (.mk (.pair 0xe35c2685c614419 0x36d72baa9a279a) (.pair 0xe35d30aa689e699 0x35ae19a279a599) (.pair 0xbb599c61440c319 0x35d75be1ae78df))
    (.mk (.pair 0xe35c2b8df6d7459 0x38d70beb9a175b) (.pair 0xd35c2681c612459 0x35baa9a19616d9) (.pair 0xbb59a171744d319 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2b9a1759559 0x35d6b8618df6db) (.pair 0xd35c30a6585d659 0x35ae67db5d3359) (.pair 0xc75a6585b5d33d9 0x35db5caeaaa9a5))
    (.mk (.pair 0xe35c2681c614419 0x38d74c269a279a) (.pair 0xe35d30aebbeb961 0x35ae585d655459) (.pair 0xbb599c592388119 0x35d75df3beb9e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a18df6d9 0x38d70ae78df6db) (.pair 0xd35c29961759559 0x35b26a2481c619) (.pair 0xbb59a279a592399 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2baefae685d 0x35d6b9a171c820) (.pair 0xe35c34c2ba2481c 0x35ae68678df6db) (.pair 0xc35a2481c614419 0x35df5beb9e37db))
    (.mk (.pair 0xe35c268df6d74d9 0x36d70caeaa68a0) (.pair 0xe35d30ae892071b 0x35ae689e696499) (.pair 0xbb599f6d748c259 0x35d78d74c2bbef))
    (.mk (.pair 0xe35c2ba2482071b 0x38d709a0718519) (.pair 0xd35c29961759559 0x35ae685c71e699) (.pair 0xbb59a165544d219 0x35d6b961759559))
    (.mk (.pair 0xe35c2faea9a1965 0x35d6baa696171b) (.pair 0xdf5c30c30c33c2f 0x35ae685d655459) (.pair 0xc75a619616d74d9 0x35e35c2b9e37db))
    (.mk (.pair 0xe35c2689e692599 0x35d70ae1961820) (.pair 0xe35d30aa689e699 0x35ae171e696499) (.pair 0xbb599c5d238a199 0x35d75be6ae78e0))
    (.mk (.pair 0xe35c2b85c79a599 0x38d70aefae585d) (.pair 0xd35c2681c614419 0x35baa9a279a599) (.pair 0xbb59a1759551359 0x35d6b9a689e699))
    (.mk (.pair 0xe35c2da6585d659 0x35d6b961759559) (.pair 0xd35c30a6585d659 0x35ae67db5d32d9) (.pair 0xcb5aa689e696599 0x35e35c34c2a9a5))
    (.mk (.pair 0xe35c2671e696499 0x38d74c2b86279b) (.pair 0xe35d30b69961759 0x35ae37db5d3259) (.pair 0xcb5aa689e696499 0x35d75df5beb9e3)))
  (.mk
    (.mk (.pair 0xe35c2b99c614459 0x38d70aea9a0719) (.pair 0xd35c2a9a279a599 0x35ba69a6aa681c) (.pair 0xc35a24720717499 0x35d6ca2481c619))
    (.mk (.pair 0xe35c2bb6996175b 0x35d6b9a18637db) (.pair 0xe35c34c2da6585d 0x35ae68df6d74d9) (.pair 0xbf59e37db5d1359 0x35d75ae6a24820))
    (.mk (.pair 0xe35c269616d74d9 0x36d70c32baaaaa) (.pair 0xe35d30ae689e699 0x35ae37db5d3319) (.pair 0xcf5ae78df6d7599 0x35d78d709a78df))
    (.mk (.pair 0xe35c2b9a69a8920 0x38d709a279a599) (.pair 0xd35c2891c81c6db 0x35b28920718519) (.pair 0xbb59a15d33cb1d9 0x35d6b861759559))
    (.mk (.pair 0xe35c2fae68637db 0x35d6ba2481c619) (.pair 0xe35c30d30b69965 0x35ae685c614419) (.pair 0xc75a6186586071b 0x35e35c2fae5860))
    (.mk (.pair 0xe35c2685c611499 0x35d70aea9a171b) (.pair 0xe35d309a585b5d9 0x35ae185d655459) (.pair 0xbb599c5d23880d9 0x35d75ae785c8e0))
    (.mk (.pair 0xe35c2b9a279a599 0x38d70b69961759) (.pair 0xd35c2b9e37d76db 0x35baa9a1718519) (.pair 0xbb59a17174cf2d9 0x35d6b9e17637db))
    (.mk (.pair 0xe35c2b9a37db5d9 0x35d6ca2481c5d9) (.pair 0xd35c30aa672279a 0x35ae681c614419) (.pair 0xcf5ae78df6d7599 0x35e35d30aa689e))
    (.mk (.pair 0xe35c2b9e37db5d9 0x38d74c2bb69961) (.pair 0xe35d30beb9a37db 0x35baa9a279a599) (.pair 0xbb599d65544d319 0x35d75d77cefae7)))
  (.mk
    (.mk (.pair 0xe35c2b9a1759559 0x38d70ae68df6db) (.pair 0xd35c2986196171b 0x35ba6aa685e699) (.pair 0xc35a2481c5d2459 0x35d6f9ab9e37db))
    (.mk (.pair 0xe35c2bbebaa6965 0x35d6b9a279a599) (.pair 0xe35c34c26961820 0x35ae69e18df6db) (.pair 0xbf59e37db5d33d9 0x35d75ae689e699))
    (.mk (.pair 0xe35c2686585b5d9 0x38d70d30ae68a0) (.pair 0xe35d30ae585d659 0x35ae37db5d3259) (.pair 0xbb599c5d33cb1d9 0x35d75d6b9678e0))
    (.mk (.pair 0xe35c2baa685c619 0x38d709a37db5d9) (.pair 0xd35c2685c612399 0x35b28920718519) (.pair 0xbb59a161440c219 0x35df3beb9e37db))
    (.mk (.pair 0xe35c2fae171e699 0x35d6b9a6a24820) (.pair 0xdb5c30caeaa689e 0x35ae685c71c820) (.pair 0xcf5ae19e37db5d9 0x35e35c2689e699))
    (.mk (.pair 0xe35c2685d655459 0x35d70ae69616d9) (.pair 0xe35d309a1759559 0x35ae17db5d3399) (.pair 0xbb599e69648c219 0x35d75ae585d659))
    (.mk (.pair 0xe35c2b89e696499 0x38d70beba2481c) (.pair 0xd35c29961759559 0x35beb9a78df6db) (.pair 0xbb59a175954d459 0x35d6b9a1759559))
    (.mk (.pair 0xe35c2b99c85d659 0x35d6b86586071b) (.pair 0xd35c30a61861965 0x35ae78df6d7459) (.pair 0xc75a6585b5d33d9 0x35db5caeaa689e))
    (.mk (.pair 0xe35c2689e692599 0x38d74c2685d820) (.pair 0xe35d30aefae8920 0x35ae585d655459) (.pair 0xbb599c59238a199 0x35d75df3beb9e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a585e699 0x38d70ae181c599) (.pair 0xd35c278df6d74d9 0x35be6ae78df6db) (.pair 0xbb59a1718510319 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2baeda6585d 0x35d6b9a279a599) (.pair 0xe35c34c2b9a279a 0x35ae68618df6d9) (.pair 0xbb59a175954e459 0x35d75ae37db5d9))
    (.mk (.pair 0xe35c268df6d7459 0x36d70caeaa8920) (.pair 0xe35d30aea9a1820 0x35ae37db5d3359) (.pair 0xcb5aa689e696499 0x35d76d70caeaaa))
    (.mk (.pair 0xe35c2ba2481c619 0x38d7099c72071b) (.pair 0xd35c2685d655459 0x35ae686279a599) (.pair 0xbb59a1718510319 0x35d6b961759559))
    (.mk (.pair 0xe35c2fae69a6aaa 0x35d6baa685c619) (.pair 0xdb5c30c32baa9a2 0x35ae689e696499) (.pair 0xc75a619617164d9 0x35e35c2ba2481c))
    (.mk (.pair 0xe35c2685c6133d9 0x35d70ae585d659) (.pair 0xe35d30aa689e699 0x35ae1720717499) (.pair 0xbb59a0718510319 0x35d75b2892279a))
    (.mk (.pair 0xe35c2b85e696499 0x38d70aeda6585d) (.pair 0xd35c2681c614419 0x35baa9a0718519) (.pair 0xc75a6585d655459 0x35d6b9a689e699))
    (.mk (.pair 0xe35c2b9a179a599 0x35d6b9e37db5d9) (.pair 0xd35c30a6585d659 0x35ae681c614419) (.pair 0xd75b69961759559 0x35db5c30c32baa))
    (.mk (.pair 0xe35c26720716499 0x38d74c2b9a1820) (.pair 0xe35d30ae681c820 0x35ae37db5d32d9) (.pair 0xbb599c61440c219 0x35d75e35c2baaa)))
  (.mk
    (.mk (.pair 0xe35c2b9e37d76db 0x38d70ae6aa6965) (.pair 0xd35c299616d74d9 0x35b269a892071b) (.pair 0xc35a2471c71c81f 0x35d6ca2481c619))
    (.mk (.pair 0xe35c2bae68df6d9 0x35d6b9a585b5d9) (.pair 0xe35c34c2bbeb9a5 0x35ae68df6d74d9) (.pair 0xbb59a1759551359 0x35d75ae8920719))
    (.mk (.pair 0xe35c269e37db5d9 0x38d70c34c2a9a2) (.pair 0xe35d30ae696171b 0x35ae37db5d32d9) (.pair 0xbf59e37db5d1359 0x35d78d70aeda65))
    (.mk (.pair 0xe35c2b9a8920719 0x38d709a171e699) (.pair 0xd35c29961759559 0x35baa9a279a599) (.pair 0xbb59a15d238a199 0x35d6b8607174d9))
    (.mk (.pair 0xe35c2fae685d659 0x35d6ba2481c619) (.pair 0xe35c30d30ae689e 0x35ae685c614419) (.pair 0xbf59e18637db5d9 0x35e35c2da65860))
    (.mk (.pair 0xe35c26860717499 0x35d70ae6a2481c) (.pair 0xe35d309a37db6db 0x35ae185d655459) (.pair 0xbb599c5d238a199 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b85d655459 0x38d70ae6961820) (.pair 0xd35c29961759559 0x35baa9a1718519) (.pair 0xbb59a17174cf2d9 0x35d6b9a0718519))
    (.mk (.pair 0xe35c2b9a19616d9 0x35d6b9617174d9) (.pair 0xdb5c32baa9a279a 0x35baa9a279a599) (.pair 0xc75a6585c5d33d9 0x35e35d30b69961))
    (.mk (.pair 0xe35c2a9a279a599 0x38d74c2fae585d) (.pair 0xe35d30beb9aa9a5 0x35ae37db5d32d9) (.pair 0xbb599c61440c219 0x35d75d75e35c2f)))

private def pot7Sub2 : Tree729 :=
.mk
  (.mk
    (.mk (.pair 0xe35c2b9a1718519 0x38d70ae686071b) (.pair 0xd35c2a86689e699 0x35ba6aa681c619) (.pair 0xc35a2481c592459 0x35d6e9aa9a37db))
    (.mk (.pair 0xe35c2bbeb961820 0x35d6b9a1759559) (.pair 0xe35c34c2a9a279a 0x35ae69616d74d9) (.pair 0xbf59e37db5d33d9 0x35d75ae685d820))
    (.mk (.pair 0xe35c268637db6db 0x38d70d30aa689e) (.pair 0xe35d30ae189e699 0x35ae585d655459) (.pair 0xbb599d65544d259 0x35d75d6b9a78e0))
    (.mk (.pair 0xe35c2baa681c619 0x38d709a1861965) (.pair 0xdb5caeaa689e699 0x35ae685b5d33d9) (.pair 0xbb59a1718510319 0x35d6b961759559))
    (.mk (.pair 0xe35c2fae585d659 0x35d6b9a8920719) (.pair 0xd35c30c29961759 0x35ae685e696499) (.pair 0xbf59e18df6d7599 0x35e35c269e37db))
    (.mk (.pair 0xe35c2685c612459 0x35d70ae78df6db) (.pair 0xe35d3099c89e699 0x35ae17db5d3319) (.pair 0xcb5aa689e696499 0x35d75ae37db5d9))
    (.mk (.pair 0xe35c2b85c614419 0x38d70beb961759) (.pair 0xd35c2681c614419 0x35baa9a37db5d9) (.pair 0xbb59a1718510319 0x35d6b9a189e699))
    (.mk (.pair 0xe35c2b9a0718599 0x35d6b8637db5d9) (.pair 0xdb5c32baa9a279a 0x35ae67db5d3359) (.pair 0xc75a6585b5d33d9 0x35db5caeaa689e))
    (.mk (.pair 0xe35c2681c612399 0x38d74c2a9a279a) (.pair 0xe35d30aeda65860 0x35ae78df6d7499) (.pair 0xbb59a0718510319 0x35d75d6f86b9e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a37db5d9 0x38d70ae689e699) (.pair 0xd35c2685d655459 0x35b26a2481c619) (.pair 0xbb59a279a592399 0x35d6eaa6865860))
    (.mk (.pair 0xe35c2baebb69961 0x35d6b9e37db5d9) (.pair 0xe35c34c2b9a1965 0x35ae686585e699) (.pair 0xbf59e37db5d33d9 0x35d75ae58637db))
    (.mk (.pair 0xe35c2685c6124d9 0x36d70caeaa689e) (.pair 0xe35d30ae6a24820 0x35ae585d655459) (.pair 0xbb599f6d744d259 0x35d76d72baaaaa))
    (.mk (.pair 0xe35c2ba2481c6db 0x38d709a0718519) (.pair 0xd35c2685c614419 0x35ae6861759559) (.pair 0xbb59a16d74cf2d9 0x35d6b961759559))
    (.mk (.pair 0xe35c2fae8920719 0x35d6baa681c619) (.pair 0xe35c30c34c2baaa 0x35ae78df6d7499) (.pair 0xc75a6196179a599 0x35e35c2b9e37db))
    (.mk (.pair 0xe35c2b9e37db5d9 0x36d72baa9a279a) (.pair 0xe35d309a181c6db 0x35ae171c71c81f) (.pair 0xbb599d65544d1d9 0x35d77cefae78df))
    (.mk (.pair 0xe35c2b860717499 0x38d70aebbeb9a5) (.pair 0xd35c2681c612399 0x35baa9a0718519) (.pair 0xbf59e37db5d2459 0x35d6b9a19e37db))
    (.mk (.pair 0xe35c2b9a1718519 0x35d6b9a279a599) (.pair 0xd35c30a6585d659 0x35ae681c614419) (.pair 0xd35b2891c81c5d9 0x35db5c32baa9a5))
    (.mk (.pair 0xe35c2681c79a599 0x38d74c2ba24820) (.pair 0xe35d30b69961965 0x35ae37db5d31d9) (.pair 0xbb599e69648d219 0x35d75e35d30bef)))
  (.mk
    (.mk (.pair 0xe35c2b9a1759559 0x38d70ae8920820) (.pair 0xdb5caeaa689e699 0x35ba69aa9a1820) (.pair 0xbb59a271e696499 0x35d6ca2481c820))
    (.mk (.pair 0xe35c2bae685e699 0x35d6b9a78df6db) (.pair 0xe35c34c2faea9a5 0x35be6ae78df6db) (.pair 0xdf5beb9e37db5d9 0x35d75aea9a5860))
    (.mk (.pair 0xe35c2696181c6db 0x37d70c30c30cf3) (.pair 0xe35d30ae689e699 0x35ae37db5d32d9) (.pair 0xbb59a1759551359 0x35d78d70ae78e0))
    (.mk (.pair 0xe35c2b9aa9a0719 0x38d709a279a599) (.pair 0xd35c28920716499 0x35ae685c5d33d9) (.pair 0xbb59a15d2389159 0x35d6b85c79a599))
    (.mk (.pair 0xe35c2fae681c6db 0x35d6ba2481c619) (.pair 0xe35c30d30aa689e 0x35ae685b5d32d9) (.pair 0xc75a61861961820 0x35e35c2bbeb961))
    (.mk (.pair 0xe35c2685c71c820 0x35d70ae8920719) (.pair 0xe35d309a18df6d9 0x35ae185d655459) (.pair 0xbb599c5d33cb1d9 0x35d75ae69a279a))
    (.mk (.pair 0xe35c2b85c614419 0x38d70b69961759) (.pair 0xd35c2681c614419 0x35baa9a171c820) (.pair 0xbb59a171648e299 0x35df3beb9e37db))
    (.mk (.pair 0xe35c2da6585d6db 0x35d6b9a279a599) (.pair 0xdb5c32baa9a279a 0x35ae67db5d32d9) (.pair 0xc75a6585c5d33d9 0x35e35d30ae58a0))
    (.mk (.pair 0xe35c278df6d7459 0x38d74c2da6585d) (.pair 0xe35d30beb85b75b 0x35ae481c614419) (.pair 0xbb599f6d74cf2d9 0x35d75d77d6fae7)))
  (.mk
    (.mk (.pair 0xe35c2b9a179a599 0x38d70ae78df6db) (.pair 0xd35c278637db5d9 0x35ba6aa696171b) (.pair 0xcf5ae78df6d7499 0x35d6e9a69aa9a5))
    (.mk (.pair 0xe35c2bbeb9a175b 0x35d6b9a181c5d9) (.pair 0xe35c34c2672279a 0x35ae69617174d9) (.pair 0xbf59e37db5d33d9 0x35d75ae6861965))
    (.mk (.pair 0xe35c268618df6d9 0x38d70d30b69961) (.pair 0xe35d30ae1718519 0x35ae37db5d3319) (.pair 0xbb599c614408319 0x35d75d6b9a8920))
    (.mk (.pair 0xe35c2baa68df6db 0x38d709a585b5d9) (.pair 0xdb5caeaa689e699 0x35b28920718519) (.pair 0xbb59a279a592359 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2fae585d659 0x35d6b9ea9a5860) (.pair 0xd35c30c2a9a18a0 0x35ae78637db5d9) (.pair 0xbf59e18df6d74d9 0x35e35c2689e699))
    (.mk (.pair 0xe35c2685c612459 0x35d70ae686279b) (.pair 0xe35d309a0718519 0x35ae17db5d3399) (.pair 0xbb599c61440c219 0x35d75ae585d659))
    (.mk (.pair 0xe35c2b9e37d76db 0x38d70beb9a1965) (.pair 0xd35c2681c612399 0x35baa9a18637db) (.pair 0xbb59a175954f459 0x35d6b9a1718519))
    (.mk (.pair 0xe35c2da6585d659 0x35d6b861961820) (.pair 0xdb5c32baa9a279a 0x35ae67db5d3359) (.pair 0xc75a6585b5d33d9 0x35db5caeaa68a0))
    (.mk (.pair 0xe35c2681c614419 0x38d74c269a279a) (.pair 0xe35d30aebaefaea 0x35ae37db5d3359) (.pair 0xbb599c59238a199 0x35d75d6fae19e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a196171b 0x38d70ae689e699) (.pair 0xd35c29961759559 0x35b26a2481c619) (.pair 0xbb59a279a592399 0x35d6eaa685c619))
    (.mk (.pair 0xe35c2baefae5860 0x35d6b9e18df6db) (.pair 0xe35c34c2b9a6aaa 0x35ae68637db5d9) (.pair 0xbb59a279a592319 0x35df5beb9e37db))
    (.mk (.pair 0xe35c268df6d74d9 0x35d70c2b9a18a0) (.pair 0xe35d30ae8920719 0x35ae585d655459) (.pair 0xbb599f6d748d259 0x35d78d74c2a9a2))
    (.mk (.pair 0xe35c2b9a181c599 0x38d70ae78df6db) (.pair 0xd35c2685c612399 0x35b2892081c5d9) (.pair 0xbb59a16d74cf2d9 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2faea9a071b 0x35d6baa6861965) (.pair 0xe35c30c30d30bef 0x35ae685d655459) (.pair 0xc75a619616d74d9 0x35e35c2b9a37db))
    (.mk (.pair 0xe35c2a9a279a599 0x35d70ae1865860) (.pair 0xe35d309a1759559 0x35ae171e696499) (.pair 0xbb599c61440c219 0x35d75be6ae78df))
    (.mk (.pair 0xe35c2b85c72071b 0x38d70aefaea9a5) (.pair 0xd35c29961759559 0x35baa9a0718519) (.pair 0xbb59a1759551459 0x35d6b9a78637db))
    (.mk (.pair 0xe35c2b9a1718519 0x35d6b8df6d74d9) (.pair 0xd35c309a0718519 0x35ae67db5d3299) (.pair 0xcb5aa689e696499 0x35e35c34c2b9a5))
    (.mk (.pair 0xe35c2671e696599 0x38d74c2b9a279a) (.pair 0xe35d30b69961759 0x35ae37db5d3259) (.pair 0xbb59a279a592459 0x35d75d75ae59e5)))
  (.mk
    (.mk (.pair 0xe35c2b9a0718519 0x38d70aea9a1719) (.pair 0xd35c2a9a271e699 0x35b269a6a24820) (.pair 0xcf5ae77237db5d9 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2bb69961759 0x35d6b9a18df6d9) (.pair 0xe35c34c2da6585d 0x35ae689e696499) (.pair 0xcb5aa689e692599 0x35d75ae69a8920))
    (.mk (.pair 0xe35c269616124d9 0x36d70c32baa9a2) (.pair 0xe35d30ae685d659 0x35ae481c614419) (.pair 0xd75b69961759559 0x35d78d70aa689e))
    (.mk (.pair 0xe35c2b9a6aa6965 0x38d709a1759559) (.pair 0xd35c2689c79a599 0x35b28920718519) (.pair 0xbb59a165544d1d9 0x35d6b861759559))
    (.mk (.pair 0xe35c2fae68df6d9 0x35d6ba2482071b) (.pair 0xe35c30d30beb9a5 0x35ae685d655459) (.pair 0xc75a6186585c5d9 0x35e35c2fae8920))
    (.mk (.pair 0xe35c2685e696499 0x35d70aea9a1965) (.pair 0xe35d309a585e699 0x35ae18df6d7499) (.pair 0xbb599c614408319 0x35d77cefae78df))
    (.mk (.pair 0xe35c2b85c614419 0x38d70ae6721759) (.pair 0xd35c2685d655459 0x35baa9a1718519) (.pair 0xbb59a171238a1d9 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2b9a37db5d9 0x35d6b9a279a599) (.pair 0xdb5c32baa9a279a 0x35ae67db5d3319) (.pair 0xd75b69961759559 0x35e35d309a18a0))
    (.mk (.pair 0xe35c2685d655459 0x38d74c2bbebaaa) (.pair 0xe35d30beb9a1759 0x35ae37db5d3359) (.pair 0xbb59a1759551359 0x35d75d77cefae7)))
  (.mk
    (.mk (.pair 0xe35c2b9a1718519 0x38d70ae6961820) (.pair 0xd35c29861861964 0x35ba6aa685c619) (.pair 0xc35a2481c5d2399 0x35d6f9ab9e37db))
    (.mk (.pair 0xe35c2bbeba2481c 0x35d6b99e696499) (.pair 0xe35c34c2a9a5860 0x35ae696179a599) (.pair 0xbf59e37db5d33d9 0x35d75ae689e699))
    (.mk (.pair 0xe35c2686585e699 0x38d70d30ae689e) (.pair 0xe35d30ae585d659 0x35ae37db5d3319) (.pair 0xbb599d65544d1d9 0x35d75d6b9a279a))
    (.mk (.pair 0xe35c2baa686071b 0x38d709a37db5d9) (.pair 0xd35c2685c6133d9 0x35ae685b5d33d9) (.pair 0xbb59a161440c219 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2fae185d659 0x35d6b9a69a8920) (.pair 0xd35c30c29961759 0x35ae785c8df6db) (.pair 0xbb59a185d655459 0x35e35c2681d820))
    (.mk (.pair 0xe35c278df6d7499 0x35d70ae68637db) (.pair 0xe35d309e37d96db 0x35ae17db5d3399) (.pair 0xbb599e69648d219 0x35d75ae585d659))
    (.mk (.pair 0xe35c2b961759559 0x38d70beb9a6aaa) (.pair 0xd35c2681c612399 0x35baa9a585b5d9) (.pair 0xbb59a171748e299 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2b9a071e699 0x35d6b86585c5d9) (.pair 0xd35c309e18df79b 0x37cefae78df6db) (.pair 0xc75a6585b5d33d9 0x35db5caeaa689e))
    (.mk (.pair 0xe35c2685d655459 0x38d74c2a9a279b) (.pair 0xe35d30aefae6965 0x35ae37db5d3359) (.pair 0xbb599c592388119 0x35d75d6fae49e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a585c5d9 0x38d70ae17db5d9) (.pair 0xd35c29961759559 0x35b26a2481c619) (.pair 0xbb59a279a592459 0x35d6eaa681c619))
    (.mk (.pair 0xe35c2baeda65860 0x35d6b9a1759559) (.pair 0xe35c34c2b9a279a 0x35ae686196171b) (.pair 0xbb59a171748e299 0x35df5beb9e37db))
    (.mk (.pair 0xe35c269e37d76db 0x35d70c2baa6965) (.pair 0xe35d30aea9a5860 0x35ae585d655459) (.pair 0xbb59a279a592459 0x35d78d70c30d34))
    (.mk (.pair 0xe35c2ba2481c619 0x38d709a081c599) (.pair 0xd35c278df6d7599 0x35ae685e696499) (.pair 0xbb59a15d238a199 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2fae6aa681c 0x35d6baa685c619) (.pair 0xd35c30c30aa19a5 0x35ae685d655459) (.pair 0xc75a619617174d9 0x35e35c2b9aa9a5))
    (.mk (.pair 0xe35c2685c611359 0x35d70ae689e699) (.pair 0xe35d309a1718519 0x35ae17637db5d9) (.pair 0xbb599c5d23881d9 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b85e696499 0x38d70aeda6585d) (.pair 0xd35c2681c612399 0x35baa9a0718519) (.pair 0xcf5ae78df6d7499 0x35d6b9a37db5d9))
    (.mk (.pair 0xe35c2b9a279c820 0x35d6b961759559) (.pair 0xd35c309a0718519 0x35ae685d655459) (.pair 0xd35b28920716499 0x35e35c30d30aa6))
    (.mk (.pair 0xe35c2672279a599 0x38d74c2b9a5860) (.pair 0xe35d30b6996175b 0x35ae37db5d3259) (.pair 0xbb599c61440c319 0x35d75e35c2bbef)))
  (.mk
    (.mk (.pair 0xe35c2b99d655459 0x38d70ae6a2481c) (.pair 0xdb5caeaa689e699 0x35b269a8920719) (.pair 0xc35a2471c81c6db 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2bb6996175b 0x35d6b9a585e699) (.pair 0xe35c34c2baeda65 0x35ae68df6d74d9) (.pair 0xbb59a1759551359 0x35d75ae8920719))
    (.mk (.pair 0xe35c269617174d9 0x38d70c34c2b9a2) (.pair 0xe35d30ae6861965 0x35ae37db5d3219) (.pair 0xc35a2481c614419 0x35d78d70b69961))
    (.mk (.pair 0xe35c2b9a8920820 0x38d709a181c5d9) (.pair 0xd35c2689e696499 0x35b69961759559) (.pair 0xbb59a16d74cf2d9 0x35d6b861759559))
    (.mk (.pair 0xe35c2fae685e699 0x35d6ba2481c619) (.pair 0xe35c30d30aea9a5 0x35ae685b5d3359) (.pair 0xbf59e18637db5d9 0x35e35c2da65860))
    (.mk (.pair 0xe35c278637db5d9 0x36d72baa9a6aaa) (.pair 0xe35d309a689e699 0x35ae181c5d3399) (.pair 0xbb599c5d23870d9 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b8df6d7459 0x38d70b69965860) (.pair 0xd35c29961759559 0x35beb9e37db5d9) (.pair 0xbb59a17133cb1d9 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2b9a18637db 0x35d6b9617174d9) (.pair 0xd35c309a1718519 0x35ae67db5d3359) (.pair 0xc75a6585c614419 0x35e35d30beb961))
    (.mk (.pair 0xe35c2681c614419 0x38d74c2fae6aaa) (.pair 0xe35d30bebaa6860 0x35ae37db5d3259) (.pair 0xbb599c59238a199 0x35d75d75d78d74)))

private def pot7Sub3 : Tree729 :=
.mk
  (.mk
    (.mk (.pair 0xe35c2b9a279a599 0x38d70ae689e699) (.pair 0xd35c2a86689e699 0x35ba6aa681c619) (.pair 0xc35a2481c592399 0x35d6e9aa9a0719))
    (.mk (.pair 0xe35c2bbeb85c75b 0x37d6fae78df6db) (.pair 0xe35c34c2685d659 0x35ae69616d74d9) (.pair 0xbf59e37db5d33d9 0x35df5beb9e37db))
    (.mk (.pair 0xe35c268617165d9 0x38d70d30aa689e) (.pair 0xe35d30ae586071b 0x35ae37db5d32d9) (.pair 0xbb599c61440c219 0x35d75d6b9e18e0))
    (.mk (.pair 0xe35c2baa681c619 0x38d709a18df6db) (.pair 0xd35c2689e696499 0x35ae685b5d33d9) (.pair 0xbb59a175954d459 0x35d6b961759559))
    (.mk (.pair 0xe35c2fae37d86db 0x35d6b9a8920719) (.pair 0xdb5c30caeaa689e 0x35ae685e696499) (.pair 0xbf59e18df6d74d9 0x35e35c26861965))
    (.mk (.pair 0xe35c2685c614459 0x36d72baa9a279b) (.pair 0xe35d3099c89e699 0x35ae185d655459) (.pair 0xbb59a279a592459 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b85c614419 0x38d70beb961759) (.pair 0xd35c2681c614419 0x35beb9a78df6db) (.pair 0xc35a2481c614419 0x35d6fae19e37db))
    (.mk (.pair 0xe35c2da6585d659 0x35d6b8637db5d9) (.pair 0xdb5c32baa9a279b 0x35ae689e696499) (.pair 0xc75a6585b5d33d9 0x35db5caeaa689e))
    (.mk (.pair 0xe35c2681c612399 0x38d74c2682279b) (.pair 0xe35d30aeb9a0860 0x35beb9e37db5d9) (.pair 0xbb599c5923881d9 0x35d75d6eaa689e)))
  (.mk
    (.mk (.pair 0xe35c2b9a37db5d9 0x38d70ae279a599) (.pair 0xd35c29961759559 0x35b26a2481c619) (.pair 0xbb59a1718510319 0x35d6eaa68df6d9))
    (.mk (.pair 0xe35c2baebbeb961 0x35d6b9a1759559) (.pair 0xe35c34c2b9a079b 0x35ae686585c5d9) (.pair 0xbb59a1759551359 0x35d75ae19e37db))
    (.mk (.pair 0xe35c2689e696499 0x36d70caeaa68a0) (.pair 0xe35d30ae69a8920 0x35ae78df6d7499) (.pair 0xbb599f6d744d259 0x35d76d72baa9a2))
    (.mk (.pair 0xe35c2ba2481c619 0x38d709a0718499) (.pair 0xd35c29961759559 0x35ae6860716499) (.pair 0xbb59a15d2389159 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2fae892071b 0x35d6baa681c619) (.pair 0xe35c30c34c2bbef 0x35beb9e37db5d9) (.pair 0xc75a6196172071b 0x35e35c2b9e37db))
    (.mk (.pair 0xe35c2685d655459 0x35d70ae585d659) (.pair 0xe35d309a179a599 0x35ae171c8df6db) (.pair 0xbb59a1759551359 0x35d75baa9a1965))
    (.mk (.pair 0xe35c2b8637d76db 0x38d70aebaeda65) (.pair 0xd35c2681c614419 0x35baa9a0718519) (.pair 0xbf59e37db5d1359 0x35d6b9a1961820))
    (.mk (.pair 0xe35c2da6585d659 0x35d6b8df6d74d9) (.pair 0xdb5c32baa9a279a 0x35ae67db5d3319) (.pair 0xcb5aa689c79a599 0x35db5c32baa9a2))
    (.mk (.pair 0xe35c2681c71e699 0x38d74c2b9a8920) (.pair 0xe35d30b6996175b 0x35ae37db5d3319) (.pair 0xbb599f6d74cf2d9 0x35d75db5caeaaa)))
  (.mk
    (.mk (.pair 0xe35c2b9a1759559 0x38d70ae892071b) (.pair 0xd35c29961759559 0x35ba69aa9a5860) (.pair 0xbb59a271e696499 0x35d6fae19e37db))
    (.mk (.pair 0xe35c2bb69961759 0x35d6b9a37db5d9) (.pair 0xe35c34c2fae6860 0x35ae685d655459) (.pair 0xc75a6585d655459 0x35d75aea9a0719))
    (.mk (.pair 0xe35c2696179a599 0x38d70c30d30aea) (.pair 0xe35d30ae689e6db 0x35ae37db5d3219) (.pair 0xbb59a1759551359 0x35d78d70ae78df))
    (.mk (.pair 0xe35c2b9aa9a1719 0x38d70ae78df6db) (.pair 0xdb5caeaa689e699 0x35ae685c614419) (.pair 0xbb59a16d74cf2d9 0x35d6b85c71c820))
    (.mk (.pair 0xe35c2fae685d659 0x35d6bae78df6db) (.pair 0xe35c30d309a689e 0x35ae685c614419) (.pair 0xc75a61861865860 0x35e35c2baefaea))
    (.mk (.pair 0xe35c2685d81c6db 0x35d70ae8920719) (.pair 0xe35d309a196171b 0x35ae181c5d3399) (.pair 0xbb59a0718510319 0x35d75ae68678df))
    (.mk (.pair 0xe35c2b961759559 0x38d70b69961759) (.pair 0xd35c29961759559 0x35beb9e18df6db) (.pair 0xbb59a171648e299 0x35d6b9a1759559))
    (.mk (.pair 0xe35c2b9a585b5d9 0x35d6ca2472071b) (.pair 0xd35c30a6585d659 0x35ae67db5d3259) (.pair 0xc75a6585c5d33d9 0x35e35d30ae8920))
    (.mk (.pair 0xe35c2b9e37d76db 0x38d74c2da65965) (.pair 0xe35d30beb861759 0x35ae585d655459) (.pair 0xbb599c5d33cb1d9 0x35d75d78d74c2f)))
  (.mk
    (.mk (.pair 0xe35c2b9a171e699 0x38d70ae689e699) (.pair 0xd35c2a86689e699 0x35ba6aa6861965) (.pair 0xdf5beb9e37db5d9 0x35d6e9a6aa6860))
    (.mk (.pair 0xe35c2bbeb9a37db 0x35d6b99d79a599) (.pair 0xe35c34c2a9a279a 0x35ae69a279a599) (.pair 0xbf59e37db5d3459 0x35d75ae69e37db))
    (.mk (.pair 0xe35c2686196171b 0x38d70d30bebaaa) (.pair 0xe35d30ae585d659 0x35ae481c614419) (.pair 0xbb599d65544d259 0x35d75d6baa6965))
    (.mk (.pair 0xe35c2baa6961820 0x38d709a586071b) (.pair 0xd35c2685c614419 0x35b28920718519) (.pair 0xbb59a1718510319 0x35d6b961759559))
    (.mk (.pair 0xe35c2fae585d659 0x35d6b9aa9a0719) (.pair 0xd35c30c2a8668a0 0x35ae6860716499) (.pair 0xbf59e18df6d74d9 0x35e35c2a9a279a))
    (.mk (.pair 0xe35c2685c612399 0x35d70ae78df6db) (.pair 0xe35d309a0718519 0x35ae17db5d3319) (.pair 0xbb599c61440c219 0x35d75ae172279a))
    (.mk (.pair 0xe35c2b85d655459 0x38d70beb9a175b) (.pair 0xd35c2681c612399 0x35baa9a18df6d9) (.pair 0xbb59a171748e299 0x35d6b9a1759559))
    (.mk (.pair 0xe35c2da6585d659 0x35d6b861865860) (.pair 0xd35c309e37db5d9 0x35ae67db5d3359) (.pair 0xcb5aa689e696499 0x35d75c2ba2481c))
    (.mk (.pair 0xe35c2681c612459 0x38d74c268637db) (.pair 0xe35d30aebb69965 0x35baa9a279a599) (.pair 0xbb599c59238a199 0x35d75d6f9ab9e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a1861965 0x38d70ae1759559) (.pair 0xd35c278df6d74d9 0x35b26a2482071b) (.pair 0xbb59a279a592399 0x35d6eaa685c820))
    (.mk (.pair 0xe35c2baefae8920 0x35d6b9a179a599) (.pair 0xe35c34c2baa681c 0x35ae68637db5d9) (.pair 0xbb59a1718510319 0x35d75ae689e699))
    (.mk (.pair 0xe35c268df6d74d9 0x36d70caeaa689e) (.pair 0xe35d30ae8920719 0x35ae37db5d3359) (.pair 0xbb599f6d74cf2d9 0x35d78d74c2b9a2))
    (.mk (.pair 0xe35c2b9a179a599 0x38d709e37db5d9) (.pair 0xd35c2685c6133d9 0x35ae685c79a599) (.pair 0xbb59a15d33cb1d9 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2faea9a1820 0x35d6baa68df6db) (.pair 0xdb5c30c30caeaa6 0x35baa9a279a599) (.pair 0xc75a619616d74d9 0x35e35c2b9e37db))
    (.mk (.pair 0xe35c2685c612359 0x35d70ae19a279a) (.pair 0xe35d309a1759559 0x35ae171e696499) (.pair 0xbb599c5d238a199 0x35d75ba69a6aaa))
    (.mk (.pair 0xe35c2b85c81c599 0x38d70aefae6860) (.pair 0xd35c2681c612399 0x35baa9a0718519) (.pair 0xbb59a1759551359 0x35d6b9a585c5d9))
    (.mk (.pair 0xe35c2b9e37db5d9 0x37d6fae78df6db) (.pair 0xdb5c32baa9a279a 0x35ae67db5d32d9) (.pair 0xcb5aa689e696499 0x35e35c34c2da65))
    (.mk (.pair 0xe35c2672279a599 0x38d74c2b961759) (.pair 0xe35d30ae686071b 0x35ae37db5d32d9) (.pair 0xbb59a0718510319 0x35d75df5bebaaa)))
  (.mk
    (.mk (.pair 0xe35c2b9a1759559 0x38d70aea9a37db) (.pair 0xdb5caeaa689e699 0x35b269a69a8920) (.pair 0xc35a24720716499 0x35d6ca2481c619))
    (.mk (.pair 0xe35c2bae681c820 0x35d6b9a196171b) (.pair 0xe35c34c2da6585d 0x35ae685d655459) (.pair 0xbf59e37db5d2359 0x35df5bebaa6965))
    (.mk (.pair 0xe35c269616d74d9 0x36d70c32baa9a2) (.pair 0xe35d30ae689e699 0x35ae37db5d3319) (.pair 0xc75a6585d655459 0x35d78d70ae78df))
    (.mk (.pair 0xe35c2b9a6a2481c 0x38d709a1759559) (.pair 0xd35c2689c71e699 0x35baa9a279a599) (.pair 0xbb59a1759551359 0x35d6f86b9e37db))
    (.mk (.pair 0xe35c2fae696171b 0x35d6b9a181c599) (.pair 0xe35c30d30aeda65 0x35ae685b5d3299) (.pair 0xc75a6186585b5d9 0x35e35c2fae6965))
    (.mk (.pair 0xe35c2685e696499 0x35d70aea9a071b) (.pair 0xe35d309a689e699 0x35ae19e37db5d9) (.pair 0xbb599c5d238a199 0x35d75ae685d659))
    (.mk (.pair 0xe35c2b85c6133d9 0x38d70b69961759) (.pair 0xd35c29961759559 0x35baa9a1718519) (.pair 0xbb59a17174cf2d9 0x35d6b99f79a599))
    (.mk (.pair 0xe35c2b9a37db6db 0x35d6ca2472071b) (.pair 0xdb5c32baa9a279a 0x35ae685d655459) (.pair 0xc75a6585d655459 0x35e35d309a68a0))
    (.mk (.pair 0xe35c2a9a279a599 0x38d74c2baebbef) (.pair 0xe35d30beb9a175b 0x35ae37db5d3319) (.pair 0xbb599c5d33cb1d9 0x35d75d77cefae7)))
  (.mk
    (.mk (.pair 0xe35c2b9e37db5d9 0x38d70ae6865860) (.pair 0xd35c278618df6db 0x35ba6aa685c619) (.pair 0xcb5aa689e692599 0x35d6c9a8920719))
    (.mk (.pair 0xe35c2bbeb9aa9a5 0x35d6b9a0718519) (.pair 0xe35c34c269a279a 0x35ae696171e699) (.pair 0xcb5aa689e696499 0x35d75ae78637db))
    (.mk (.pair 0xe35c2686585c5d9 0x38d70d30ae6aaa) (.pair 0xe35d30ae37d86db 0x35ae585d655459) (.pair 0xbb59a1759551359 0x35d77d6fae78e0))
    (.mk (.pair 0xe35c2baa685c619 0x38d709a37db5d9) (.pair 0xd35c2685c614419 0x35ae689e696499) (.pair 0xbb59a161440c219 0x35d6b961759559))
    (.mk (.pair 0xe35c2fae185d659 0x35d6b9a6aa6965) (.pair 0xdb5c30caeaa689e 0x35ae685c79a599) (.pair 0xbf59e18df6d7599 0x35e35c2b9e37db))
    (.mk (.pair 0xe35c2b9e37db5d9 0x35d70ae68df6d9) (.pair 0xe35d309a0718519 0x35ae17db5d3399) (.pair 0xbb599f6d74cf2d9 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b961759559 0x38d70bebaa681c) (.pair 0xd35c2681c612399 0x35baa9a585e699) (.pair 0xbb59a17174cf2d9 0x35d6b9a1759559))
    (.mk (.pair 0xe35c2b99c85d659 0x35d6b86585b5d9) (.pair 0xd35c30a61961820 0x35ae685d655459) (.pair 0xc75a6585b5d33d9 0x35d75c2b961965))
    (.mk (.pair 0xe35c2681c614419 0x38d74c2a9a279b) (.pair 0xe35d30aefae585d 0x35ae37db5d3359) (.pair 0xbb599c592388119 0x35d75d6f9ab9e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a585b5d9 0x38d70ae171c820) (.pair 0xd35c278df6d74d9 0x35b26a2481c619) (.pair 0xbb59a279a592399 0x35d6eaa681c619))
    (.mk (.pair 0xe35c2baeda65860 0x35d6b9a1718519) (.pair 0xe35c34c2b86279b 0x35ae6861861964) (.pair 0xbb59a171748e319 0x35d75ae689e699))
    (.mk (.pair 0xe35c2685d655459 0x35d70c2ba2481c) (.pair 0xe35d30aea9a0719 0x35ae37db5d3359) (.pair 0xbb59a0718510319 0x35d78d70d30aea))
    (.mk (.pair 0xe35c2ba2481c619 0x38d7099c79a599) (.pair 0xd35c29961759559 0x35ae685e696499) (.pair 0xbb59a15d238a199 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2fae6a24820 0x35d6baa686071b) (.pair 0xd35c30c30aa09a2 0x35ae685c5d33d9) (.pair 0xcf5ae19e37d76db 0x35e35c2baa6860))
    (.mk (.pair 0xe35c2685c614419 0x35d70b2891d820) (.pair 0xe35d30aa689e699 0x35ae1720716499) (.pair 0xbb599c5d2389159 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b85e696499 0x38d70aeda6585d) (.pair 0xd35c2681c614419 0x37cefae78df6db) (.pair 0xdf5beb9e37db5d9 0x35d6b9a689e699))
    (.mk (.pair 0xe35c2b9a181c6db 0x35d6b9a279a599) (.pair 0xd35c30a6585d659 0x35ae67db5d32d9) (.pair 0xd35b28920717499 0x35db5c30caeaa6))
    (.mk (.pair 0xe35c26721759559 0x38d74c2b9a279a) (.pair 0xe35d30b69961759 0x35ae37db5d3359) (.pair 0xbb599c61440c219 0x35d75e35c2b9e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a1759559 0x38d70ae69aa9a5) (.pair 0xd35c299616d74d9 0x35b269a8920719) (.pair 0xbb59a271c79a599 0x35d6ca2481c619))
    (.mk (.pair 0xe35c2bb69961965 0x35d6b9a585c5d9) (.pair 0xe35c34c2bb69961 0x35ae68df6d74d9) (.pair 0xbb59a1759551359 0x35d75ae8920820))
    (.mk (.pair 0xe35c26961717599 0x38d70c34c2faea) (.pair 0xe35d30ae68df6db 0x35ae37db5d32d9) (.pair 0xbf59e37db5d2359 0x35d78d70bebaaa))
    (.mk (.pair 0xe35c2b9a892071b 0x38d709a179a599) (.pair 0xdb5caeaa689e699 0x35ae685d655459) (.pair 0xbb59a15d238a199 0x35d6b86689e699))
    (.mk (.pair 0xe35c2fae685d659 0x35d6ba2481c619) (.pair 0xe35c30d30ae68a0 0x35ae685c614419) (.pair 0xbf59e18637db5d9 0x35e35c2b9a0860))
    (.mk (.pair 0xe35c26860716499 0x35d70ae6aa681c) (.pair 0xe35d309a37db5d9 0x35ae19a279a599) (.pair 0xbb599c5d238a199 0x35d77cefae78df))
    (.mk (.pair 0xe35c2b9e37d76db 0x38d70ae68df6d9) (.pair 0xd35c2681c614419 0x35baa9a1718519) (.pair 0xbb59a1718510319 0x35d6b9a1759559))
    (.mk (.pair 0xe35c2b9a18df6d9 0x37d6fae78df6db) (.pair 0xdb5c32baa9a279a 0x35ae67db5d3319) (.pair 0xc75a6585c5d33d9 0x35e35d30aefaea))
    (.mk (.pair 0xe35c2681c614419 0x38d74c2fae685d) (.pair 0xe35d30beba2481c 0x35ae37db5d3359) (.pair 0xbb599c592388119 0x35d75d75df3beb)))

private def pot7Sub4 : Tree729 :=
.mk
  (.mk
    (.mk (.pair 0xe35c2b9a1759599 0x38d70ae685d659) (.pair 0xd35c2986586071b 0x35ba6aa681c619) (.pair 0xc35a2481c592399 0x35d6f9ab9e37db))
    (.mk (.pair 0xe35c2bbeb85b75b 0x35d6b9a0717499) (.pair 0xe35c34c2685d820 0x35ae69a279a599) (.pair 0xbb59a171648e299 0x35d75ae681c619))
    (.mk (.pair 0xe35c268637db5d9 0x38d70d30aa6965) (.pair 0xe35d30ae181c599 0x35ae37db5d32d9) (.pair 0xbb599d65544d259 0x35d77d6fae78df))
    (.mk (.pair 0xe35c2baa681c619 0x38d70aa6961820) (.pair 0xdb5caeaa689e699 0x35b28920718519) (.pair 0xbb59a169648c219 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2fae1718519 0x35d6b9a8920820) (.pair 0xdb5c30caeaa689e 0x35ae685e696499) (.pair 0xbf59e18df6d74d9 0x35e35c269e37db))
    (.mk (.pair 0xe35c2689e692599 0x35d70ae685e699) (.pair 0xe35d3099c72071b 0x35ae17db5d3399) (.pair 0xbb59a0718510319 0x35d75ae585d659))
    (.mk (.pair 0xe35c2b961759559 0x38d70beb86175b) (.pair 0xd35c2681c612399 0x35baa9a37db5d9) (.pair 0xbb59a279a592319 0x35d6b9e17237db))
    (.mk (.pair 0xe35c2b9a0718519 0x35d6b8637db5d9) (.pair 0xd35c30a6585d659 0x35ae685d655459) (.pair 0xc75a6585b5d33d9 0x35db5caeaa6965))
    (.mk (.pair 0xe35c2681c611359 0x38d74c2a9a279b) (.pair 0xe35d30aeda6585d 0x35ae585d655459) (.pair 0xbb599c5923881d9 0x35d75d6eaa689e)))
  (.mk
    (.mk (.pair 0xe35c2b9a37db5d9 0x38d70ae689e699) (.pair 0xdb5caeaa689e699 0x35be6ae78df6db) (.pair 0xc35a2481c614419 0x35d6eaa69616d9))
    (.mk (.pair 0xe35c2baebaefaea 0x35d6b9a279a599) (.pair 0xe35c34c2b9a1820 0x35ae686585b5d9) (.pair 0xbf59e37db5d33d9 0x35d75ae19e37db))
    (.mk (.pair 0xe35c2685c612459 0x35d70c2b86689e) (.pair 0xe35d30ae6aa6965 0x35beb9e37db5d9) (.pair 0xbb599f6d744d259 0x35d76d72baa9a2))
    (.mk (.pair 0xe35c2ba2481c619 0x38d709a1759559) (.pair 0xd35c2685c614419 0x35ae6860717499) (.pair 0xbb59a16d74cf2d9 0x35d6b961759559))
    (.mk (.pair 0xe35c2fae8920719 0x35d6baa681c619) (.pair 0xe35c30c34c2a9a2 0x35ae685d655459) (.pair 0xc75a6196181c599 0x35e35c2b8637db))
    (.mk (.pair 0xe35c2a9a279a599 0x35d70ae78df6db) (.pair 0xe35d309a171e699 0x35ae171c79a599) (.pair 0xbb599c5d33cb1d9 0x35d77cefae78df))
    (.mk (.pair 0xe35c2b860716499 0x38d70aebb69961) (.pair 0xd35c29961759559 0x35baa9a0718519) (.pair 0xcb5aa689e692599 0x35d6b9a1865860))
    (.mk (.pair 0xe35c2da6585d659 0x35d6b8df6d74d9) (.pair 0xd35c30a6585d659 0x35ae681c614419) (.pair 0xd35b2891c72071b 0x35db5c32baa9a5))
    (.mk (.pair 0xe35c2671c81c5d9 0x38d74c2baa6965) (.pair 0xe35d30ae6961820 0x35ae585d655459) (.pair 0xbb599e69648c219 0x35d75e35c30d34)))
  (.mk
    (.mk (.pair 0xe35c2b9a0718519 0x38d70ae892071b) (.pair 0xd35c29961759559 0x35ba69aa9a0719) (.pair 0xbb59a271e696499 0x35d6b9a179a599))
    (.mk (.pair 0xe35c2bb69961759 0x35d6b9a37db5d9) (.pair 0xe35c34c2fae585d 0x35ae68df6d74d9) (.pair 0xcf5ae78df6d7599 0x35d75aea9a1719))
    (.mk (.pair 0xe35c2696171e699 0x36d70c30caeaa6) (.pair 0xe35d30ae686071b 0x35ae37db5d3359) (.pair 0xbb59a1759551359 0x35d78d70ae6aaa))
    (.mk (.pair 0xe35c2b9aa9a37db 0x38d709a17184d9) (.pair 0xd35c29961759559 0x35b28920718519) (.pair 0xbb59a15d33cb1d9 0x35d6b9619e37db))
    (.mk (.pair 0xe35c2fae685d659 0x35d6ba2481c619) (.pair 0xe35c30d30aa689e 0x35ae685d655459) (.pair 0xbf59e18618df6d9 0x35e35c2bb69965))
    (.mk (.pair 0xe35c2685c79a599 0x35d70ae892071b) (.pair 0xe35d309a1861965 0x35ae181c5d3399) (.pair 0xbb59a175954d459 0x35d75ae69a279a))
    (.mk (.pair 0xe35c2b89e696499 0x38d70b69961820) (.pair 0xd35c2681c612459 0x35baa9a179a599) (.pair 0xbb59a171238a199 0x35d6b9a1759559))
    (.mk (.pair 0xe35c2b9a585e699 0x37d6fae78df6db) (.pair 0xd35c30a6585d659 0x35ae681c614419) (.pair 0xc75a6585c5d33d9 0x35e35d30ae6965))
    (.mk (.pair 0xe35c2685d655459 0x38d74c2da6585d) (.pair 0xe35d30beb961759 0x35ae37db5d3319) (.pair 0xbb599d65544d319 0x35d75d78d70bef)))
  (.mk
    (.mk (.pair 0xe35c2b9a181c5d9 0x38d70ae685e699) (.pair 0xd35c278637db5d9 0x35ba6aa68df6db) (.pair 0xc75a6585d655459 0x35d6c9a6a2481c))
    (.mk (.pair 0xe35c2bbeb9a1759 0x35d6b9a176071b) (.pair 0xe35c34c2a9a279a 0x35ae6961759559) (.pair 0xbf59e37db5d33d9 0x35d75ae6961820))
    (.mk (.pair 0xe35c26861861964 0x38d70d30aebbef) (.pair 0xe35d30ae689e699 0x35ae37db5d3319) (.pair 0xbb599d65544d259 0x35d75d6bae78df))
    (.mk (.pair 0xe35c2baa6865860 0x38d709a585c5d9) (.pair 0xd35c2685c614419 0x37cefae78df6db) (.pair 0xc35a2481c614419 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2fae585d659 0x35d6b9aa9a1719) (.pair 0xdb5c30caeaa689e 0x35ae686279a599) (.pair 0xbf59e18df6d74d9 0x35e35c278637db))
    (.mk (.pair 0xe35c2689e696499 0x35d70ae685d659) (.pair 0xe35d309a1759559 0x35ae181c614419) (.pair 0xbb599c61440c219 0x35d75ae19a279a))
    (.mk (.pair 0xe35c2b961759559 0x38d70beb9a1820) (.pair 0xd35c2681c612399 0x35baa9a196171b) (.pair 0xbb59a17174cf2d9 0x35d6b9a1759559))
    (.mk (.pair 0xe35c2da6585d6db 0x35d6b9618df6d9) (.pair 0xdb5c32baa9a279a 0x35ae685d655459) (.pair 0xc75a6585a592459 0x35db5caeaa6aaa))
    (.mk (.pair 0xe35c2681c610319 0x38d74c269a279a) (.pair 0xe35d30aebbeb9a5 0x35ae37db5d3359) (.pair 0xbb599c5923881d9 0x35d75d6eaa689e)))
  (.mk
    (.mk (.pair 0xe35c2b9a18df6db 0x38d70ae689e699) (.pair 0xdb5caeaa689e699 0x35ae69a181c599) (.pair 0xbb59a175954d459 0x35df3beb9e37db))
    (.mk (.pair 0xe35c2baefae6965 0x35d6b9a171e699) (.pair 0xe35c34c2ba24820 0x35ae68637db5d9) (.pair 0xcb5aa689e696499 0x35d75ae689e699))
    (.mk (.pair 0xe35c268df6d74d9 0x35d70c2b9a37db) (.pair 0xe35d30ae8920820 0x35baa9a279a599) (.pair 0xbb599f6d748d259 0x35d78d74c2faea))
    (.mk (.pair 0xe35c2ba2481c820 0x38d709a1759559) (.pair 0xd35c2685c614419 0x35ae685c72071b) (.pair 0xbb59a1718510319 0x35d6b961759559))
    (.mk (.pair 0xe35c2faea9a5860 0x35d6baa6961820) (.pair 0xdf5c30c30c30cf3 0x35ae685c614419) (.pair 0xc75a619616d74d9 0x35e35c2b9e37db))
    (.mk (.pair 0xe35c2685c614419 0x35d70ae59a279a) (.pair 0xe35d30aa689e699 0x35ae171e696499) (.pair 0xbb599c5d33cb1d9 0x35d75be6ae78df))
    (.mk (.pair 0xe35c2b85c79a599 0x38d70aefae585d) (.pair 0xd35c2681c612399 0x35baa9a0718519) (.pair 0xbb59a1759551359 0x35d6b9a585b5d9))
    (.mk (.pair 0xe35c2b9a1718519 0x35d6b8df6d74d9) (.pair 0xd35c309a0718519 0x35ae67db5d3299) (.pair 0xcb5aa689e696499 0x35e35c34c2a9a2))
    (.mk (.pair 0xe35c2671e696499 0x38d74c2b961820) (.pair 0xe35d30b69961759 0x35ae37db5d32d9) (.pair 0xcb5aa689e692599 0x35d75df5beb9e3)))
  (.mk
    (.mk (.pair 0xe35c2b99c614419 0x38d70aea9a0719) (.pair 0xdb5caeaa689e699 0x35ba69a6aa6965) (.pair 0xc35a24720717599 0x35d6ca2481c619))
    (.mk (.pair 0xe35c2bb6996175b 0x35d6b9a1861965) (.pair 0xe35c34c2da6585d 0x35ae68df6d74d9) (.pair 0xbf59e37db5d1359 0x35d75ae6a2481c))
    (.mk (.pair 0xe35c269616d7599 0x36d70c32baa9a2) (.pair 0xe35d30ae681c619 0x35ae37db5d3319) (.pair 0xcf5ae78df6d7459 0x35d78d70aa6965))
    (.mk (.pair 0xe35c2b9a69aa9a5 0x38d709a1759559) (.pair 0xd35c2a99c89e699 0x35b28920718519) (.pair 0xbb59a16d74cf2d9 0x35d6b861759559))
    (.mk (.pair 0xe35c2fae6861965 0x35d6b9a179a599) (.pair 0xe35c30d30b69961 0x35ae685b5d33d9) (.pair 0xc75a6186585c820 0x35e35c2fae585d))
    (.mk (.pair 0xe35c2685e696499 0x36d72baa9a2820) (.pair 0xe35d309a689e699 0x35ae185d655459) (.pair 0xbb599c5d33cb1d9 0x35d75beb8678df))
    (.mk (.pair 0xe35c2b85c614419 0x38d70b69961759) (.pair 0xdb5caeaa689e699 0x35baa9a1718519) (.pair 0xbb59a171648e299 0x35d6eaa689e81f))
    (.mk (.pair 0xe35c2b9a17165d9 0x35d6ca2481c599) (.pair 0xd35c30aa672279b 0x35ae67db5d3299) (.pair 0xcf5ae78df6d7459 0x35e35d309a08a0))
    (.mk (.pair 0xe35c29961759559 0x38d74c2bb69961) (.pair 0xe35d30beb9a1965 0x35ae481c614419) (.pair 0xbb599d65544d219 0x35d75d77cefae7)))
  (.mk
    (.mk (.pair 0xe35c2b9a1718519 0x38d70ae68df6d9) (.pair 0xd35c29861961820 0x35ba6aa686071b) (.pair 0xc35a2481c5d2399 0x35d6c9a8920719))
    (.mk (.pair 0xe35c2bbebaa6860 0x35d6b9a1759559) (.pair 0xe35c34c269a279a 0x35ae696181c5d9) (.pair 0xbb59a279a592459 0x35d75ae689e699))
    (.mk (.pair 0xe35c2686585b5d9 0x38d70d30ae68a0) (.pair 0xe35d30ae689e699 0x35ae37db5d32d9) (.pair 0xbb599d65544d259 0x35d75d6b8678df))
    (.mk (.pair 0xe35c2baa685c619 0x38d709a37db5d9) (.pair 0xd35c2685c6133d9 0x35b28920718519) (.pair 0xbb59a161440c219 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2fae586071b 0x35d6b9a6a2481c) (.pair 0xd35c30c2a99c8a0 0x35ae685c71e699) (.pair 0xc75a61961759559 0x35e35c2685d659))
    (.mk (.pair 0xe35c2685d655459 0x35d70ae696171b) (.pair 0xe35d309e37d86db 0x35ae185d655459) (.pair 0xbb599e69648c219 0x35d77cefae78df))
    (.mk (.pair 0xe35c2b9a279a599 0x38d70beba24820) (.pair 0xd35c2681c614419 0x35baa9a585c5d9) (.pair 0xbb59a1759551359 0x35df3beb9e37db))
    (.mk (.pair 0xe35c2b99c85d659 0x35d6b86585c820) (.pair 0xd35c30a61865860 0x35ae78df6d7499) (.pair 0xc75a6585b5d33d9 0x35db5caeaa689e))
    (.mk (.pair 0xe35c2681c614419 0x38d74c2686279a) (.pair 0xe35d30aefaea9a5 0x35ae37db5d3359) (.pair 0xbb599c5d33cb1d9 0x35d75d6fae69e5)))
  (.mk
    (.mk (.pair 0xe35c2b9a586071b 0x38d70ae18df6db) (.pair 0xd35c29961759559 0x35b26a2481c619) (.pair 0xbb59a279a592399 0x35d6eaa681c619))
    (.mk (.pair 0xe35c2baeb9a0860 0x35d6b9a279a599) (.pair 0xe35c34c2b9a279a 0x35ae68618df6db) (.pair 0xbf59e37db5d33d9 0x35d75ae585d659))
    (.mk (.pair 0xe35c268df6d74d9 0x36d70caeaaa9a5) (.pair 0xe35d30aea9a1719 0x35ae37db5d3359) (.pair 0xcb5aa689e692599 0x35d76d70caeaa6))
    (.mk (.pair 0xe35c2ba2481c619 0x38d709a071c820) (.pair 0xd35c2685d655459 0x35b28920718519) (.pair 0xbb59a15d238a199 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2fae69a8920 0x35d6baa685c619) (.pair 0xd35c30c30aa49a2 0x35baa9a279a599) (.pair 0xc75a619617174d9 0x35e35c2ba2481c))
    (.mk (.pair 0xe35c2685c611459 0x36d72baa9a279b) (.pair 0xe35d309a1759559 0x35ae172279a599) (.pair 0xbb599c5d238a199 0x35d75beb9278df))
    (.mk (.pair 0xe35c2b85e696499 0x38d70aeda6585d) (.pair 0xd35c2681c612399 0x35baa9a0718519) (.pair 0xc75a6585d655459 0x35d6b9a37db5d9))
    (.mk (.pair 0xe35c2b9a179a599 0x35d6b961759559) (.pair 0xd35c30a6585d659 0x35ae67db5d3299) (.pair 0xdf5beb9e37d76db 0x35e35c30c34c2f))
    (.mk (.pair 0xe35c26820716499 0x38d74c2b9a279b) (.pair 0xe35d30ae6721759 0x35ae37db5d32d9) (.pair 0xbb599c61440c219 0x35d75e35c2b9e3)))
  (.mk
    (.mk (.pair 0xe35c2b9e37db5d9 0x38d70ae6aa6860) (.pair 0xd35c299616d74d9 0x35b269a8920820) (.pair 0xbb59a271c71e699 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2bb6996175b 0x35d6b9a585b5d9) (.pair 0xe35c34c2bbebaaa 0x35ae68df6d74d9) (.pair 0xbb59a1759551359 0x35d75aeb9e37db))
    (.mk (.pair 0xe35c26961759559 0x38d70c34c2a9a5) (.pair 0xe35d30ae6961820 0x35ae37db5d3319) (.pair 0xbf59e37db5d1359 0x35d78d70aebbef))
    (.mk (.pair 0xe35c2b9a685b71b 0x38d709a176071b) (.pair 0xd35c2689e696499 0x35ae78df6d7459) (.pair 0xbb59a161440c219 0x35d6b861759559))
    (.mk (.pair 0xe35c2fae685d6db 0x35d6ba2481c619) (.pair 0xe35c30d30ae689e 0x35ae685b5d3319) (.pair 0xbf59e18637db5d9 0x35e35c2da6585d))
    (.mk (.pair 0xe35c26860717599 0x35d70ae6a24820) (.pair 0xe35d309a689e699 0x35ae181c5d3399) (.pair 0xbb599c5d2389159 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b85d655459 0x38d70ae69616d9) (.pair 0xdb5caeaa689e699 0x35baa9a279a599) (.pair 0xbb59a175954d459 0x35d6b9a1759559))
    (.mk (.pair 0xe35c2da6596171b 0x35d6b9617174d9) (.pair 0xd35c30a6585d659 0x35ae681c614419) (.pair 0xc75a6585c5d33d9 0x35e35d30b69965))
    (.mk (.pair 0xe35c2681c614459 0x38d74c2fae5860) (.pair 0xe35d30beb9a6aaa 0x35ae37db5d3259) (.pair 0xbb59a0718510319 0x35d75d75e35d34)))

private def pot7Sub5 : Tree729 :=
.mk
  (.mk
    (.mk (.pair 0xe35c2b9a279a599 0x38d70ae685c820) (.pair 0xd35c2986585c5d9 0x35ba6aa681c619) (.pair 0xc35a2481c592399 0x35d6e9aa9a1965))
    (.mk (.pair 0xe35c2bbeb861759 0x37d6fae78df6db) (.pair 0xe35c34c2689c79b 0x35ae69616d74d9) (.pair 0xbb59a171648e319 0x35d75ae675e699))
    (.mk (.pair 0xe35c268637db5d9 0x38d70d30aa689e) (.pair 0xe35d30ae179a599 0x35ae37db5d3359) (.pair 0xbb599c5d2388259 0x35d75d6b9a78df))
    (.mk (.pair 0xe35c2baa681c619 0x38d709a1865860) (.pair 0xd35c29961759559 0x35b28920718519) (.pair 0xbb59a169648d219 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2fae585d659 0x35d6b9a892071b) (.pair 0xd35c30c29961759 0x35ae686279a599) (.pair 0xbb59a185c614419 0x35e35c26961820))
    (.mk (.pair 0xe35c2685c614419 0x35d70ae685d659) (.pair 0xe35d309a081c599 0x35ae17db5d3399) (.pair 0xcb5aa689e692599 0x35d75ae585d659))
    (.mk (.pair 0xe35c2b85c6133d9 0x38d70beb961759) (.pair 0xd35c2681c612399 0x35baa9a37db5d9) (.pair 0xbb59a1718510319 0x35d6b9a181c599))
    (.mk (.pair 0xe35c2b9a0718519 0x35d6b8678df6db) (.pair 0xd35c30a6585d659 0x35ae67db5d3359) (.pair 0xc75a6585b5d33d9 0x35db5caeaa689e))
    (.mk (.pair 0xe35c2681c612399 0x38d74c2a9a279a) (.pair 0xe35d30aeda6585d 0x35baa9a279a599) (.pair 0xbb599c59238a199 0x35d75d6b9619e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a37db5d9 0x38d70ae585d659) (.pair 0xd35c2685d655459 0x35b26a2481c619) (.pair 0xbb59a279a592319 0x35d6eaa68637db))
    (.mk (.pair 0xe35c2baebb69965 0x35d6b9a1759559) (.pair 0xe35c34c2b9a5860 0x35ae686586071b) (.pair 0xbb59a171748e299 0x35d75ae5861965))
    (.mk (.pair 0xe35c268df6d74d9 0x36d70caeaa689e) (.pair 0xe35d30ae6a2481c 0x35ae585d655459) (.pair 0xbb599f6d7388259 0x35d76d72baa9a2))
    (.mk (.pair 0xe35c2b9e37db5d9 0x38d709a1759559) (.pair 0xd35c2685c614419 0x35beb8678df6db) (.pair 0xbb59a15d238a199 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2fae8920719 0x35d6baa681c619) (.pair 0xe35c30c34c2b9a2 0x35baa9a279a599) (.pair 0xc75a6196179a599 0x35e35c2b9a279a))
    (.mk (.pair 0xe35c29961759559 0x35d70ae585d659) (.pair 0xe35d309a189e699 0x35ae171c71e699) (.pair 0xbb599d65544d219 0x35d75beb9e18e0))
    (.mk (.pair 0xe35c2b860717499 0x38d70aebbebaaa) (.pair 0xd35c2681c612399 0x35baa9a0718519) (.pair 0xbf59e37db5d2359 0x35d6b9a18df6d9))
    (.mk (.pair 0xe35c2da6585d659 0x35d6b961759559) (.pair 0xdb5c32baa9a279a 0x35ae67db5d3319) (.pair 0xd35b2891c81c599 0x35db5c32baa9a2))
    (.mk (.pair 0xe35c2671c79a599 0x38d74c2ba2481c) (.pair 0xe35d30b69965860 0x35ae37db5d32d9) (.pair 0xbb59a0718510319 0x35d75e35d30aea)))
  (.mk
    (.mk (.pair 0xe35c2b9a279a599 0x38d70ae8920719) (.pair 0xd35c29961759559 0x35ba69aa9a1719) (.pair 0xbb59a271e696599 0x35d6b9a171e699))
    (.mk (.pair 0xe35c2bb6996175b 0x35d6b9a37db5d9) (.pair 0xe35c34c2fae6aaa 0x35ae69e37db5d9) (.pair 0xd75b69961759559 0x35d75aea9a37db))
    (.mk (.pair 0xe35c2696181c5d9 0x36d70c30c32baa) (.pair 0xe35d30ae689e699 0x35ae585d655459) (.pair 0xbb599f6d748c359 0x35d78d70ae78e0))
    (.mk (.pair 0xe35c2b9aa9a0719 0x38d709a1759559) (.pair 0xd35c29961759559 0x35b28920718519) (.pair 0xbb59a15d238a199 0x35d6b85c79a599))
    (.mk (.pair 0xe35c2fae685d659 0x35d6ba2481c619) (.pair 0xe35c30d30aa689e 0x35ae685b5d3319) (.pair 0xc75a618619616d9 0x35e35c2bbeb9a5))
    (.mk (.pair 0xe35c2685c71e699 0x35d70ae8920719) (.pair 0xe35d309a18df6db 0x35ae181c5d3399) (.pair 0xbb599c5d33cb1d9 0x35d75be6ae78df))
    (.mk (.pair 0xe35c2b85d655459 0x38d70ae78df6db) (.pair 0xd35c2681c612399 0x35baa9a171e699) (.pair 0xbb59a17174cf2d9 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2b9a585c5d9 0x35d6b9a279a599) (.pair 0xd35c30aa689779b 0x35ae685d655459) (.pair 0xc75a6585c5d33d9 0x35e35d30ae689e))
    (.mk (.pair 0xe35c278df6d7499 0x38d74c2da65860) (.pair 0xe35d30beb961759 0x35ae689e696499) (.pair 0xbb59a175954d459 0x35d75d77d6faea)))
  (.mk
    (.mk (.pair 0xe35c2b9a179a599 0x38d70ae685d659) (.pair 0xd35c2a86689e699 0x35ba6aa6961820) (.pair 0xcf5ae78df6d7599 0x35d6e9a69a6aa9))
    (.mk (.pair 0xe35c2bbeb9a175b 0x35d6b9a081c599) (.pair 0xe35c34c2682279b 0x35ae69617174d9) (.pair 0xbf59e37db5d33d9 0x35d75ae68a5860))
    (.mk (.pair 0xe35c268618df6db 0x38d70d30b69961) (.pair 0xe35d30ae1759559 0x35ae37db5d3319) (.pair 0xbb599d65544d259 0x35d77d6faea9a5))
    (.mk (.pair 0xe35c2baa68df6d9 0x38d709a585b5d9) (.pair 0xd35c2685c614419 0x35b28920718519) (.pair 0xbb59a279a592319 0x35d6b961759559))
    (.mk (.pair 0xe35c2fae37d86db 0x35d6b9aa9a37db) (.pair 0xdb5c30caeaa689e 0x35ae6861759559) (.pair 0xbb59a189e692599 0x35e35c2a9a279a))
    (.mk (.pair 0xe35c2685d655459 0x35d70ae685d820) (.pair 0xe35d3099e696499 0x35ae17db5d3319) (.pair 0xbb599c61440c219 0x35d75be1ae78df))
    (.mk (.pair 0xe35c2b9e37db5d9 0x38d70beb9a5860) (.pair 0xd35c2681c614419 0x35baa9a1861965) (.pair 0xbb59a1759551359 0x35d6b9a1718519))
    (.mk (.pair 0xe35c2b9a0718519 0x35d6b8619616d9) (.pair 0xd35c30a6585d659 0x35ae67db5d3359) (.pair 0xc75a6585b5d33d9 0x35d75c2baa681c))
    (.mk (.pair 0xe35c2689e696499 0x38d74c269a279b) (.pair 0xe35d30aebaeda65 0x35ae37db5d3359) (.pair 0xbb599c59238a199 0x35d75d6eaa689e)))
  (.mk
    (.mk (.pair 0xe35c2b9a1961820 0x38d70ae1718519) (.pair 0xd35c278df6d74d9 0x35ae69a179a599) (.pair 0xbb59a279a592399 0x35d6eaa685c619))
    (.mk (.pair 0xe35c2baefae585d 0x35d6b9a181c5d9) (.pair 0xe35c34c2b9a8920 0x35ae68637db5d9) (.pair 0xbb59a279a592459 0x35d75b2891e820))
    (.mk (.pair 0xe35c268df6d74d9 0x36d70caeaa689e) (.pair 0xe35d30ae892071b 0x35ae37db5d3359) (.pair 0xbb599f6d748d319 0x35d78d74c2a9a5))
    (.mk (.pair 0xe35c2b9a181c6db 0x38d70aa689e699) (.pair 0xd35c2685c6133d9 0x35ae685c81c599) (.pair 0xbb59a175954d459 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2faea9a0719 0x35d6baa6865860) (.pair 0xe35c30c30d30aea 0x35ae685c5d33d9) (.pair 0xc75a619615d14d9 0x35e35c2b9a1965))
    (.mk (.pair 0xe35c2685c614419 0x35d70ae58637db) (.pair 0xe35d309e37d86db 0x35ae172279a599) (.pair 0xbb599c614408319 0x35d75b26a248e0))
    (.mk (.pair 0xe35c2b85c71c820 0x38d70aefae6aaa) (.pair 0xd35c2681c614419 0x35baa9a0718519) (.pair 0xbb59a1759551359 0x35d6b9a585c820))
    (.mk (.pair 0xe35c2b9a1718599 0x35d6b9a279a599) (.pair 0xd35c3099e696499 0x35ae67db5d32d9) (.pair 0xcb5aa689e696499 0x35e35c34c2baaa))
    (.mk (.pair 0xe35c2671e696499 0x38d74c2b9a279b) (.pair 0xe35d30b69961759 0x35ae37db5d3259) (.pair 0xbb59a279a592359 0x35d75df5beb9e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a1759559 0x38d70aea9a171b) (.pair 0xd35c2ca2472071b 0x35b269a6a2481c) (.pair 0xc75a65721759559 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2bb69961759 0x35d6b9a18df6db) (.pair 0xe35c34c2da65965 0x35ae69a279a599) (.pair 0xc35a2481c614419 0x35d75ae69aa9a5))
    (.mk (.pair 0xe35c269616d74d9 0x36d70c32baa9a5) (.pair 0xe35d30ae689e699 0x35ae689e696499) (.pair 0xdf5beb9e37d76da 0x35d78d70ae78df))
    (.mk (.pair 0xe35c2b9a6aa6860 0x38d70ae78df6db) (.pair 0xd35c2a99c89e699 0x35ae685c5d33d9) (.pair 0xbb59a16d74cf2d9 0x35d6b861759559))
    (.mk (.pair 0xe35c2fae68df6db 0x35d6ba2481c820) (.pair 0xe35c30d30bebaaa 0x35ae685c614419) (.pair 0xc75a6186585c6db 0x35e35c2faea9a5))
    (.mk (.pair 0xe35c2685e696599 0x35d70aea9a5860) (.pair 0xe35d309a586071b 0x35ae19a279a599) (.pair 0xbb599c5d238a199 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b85d655459 0x38d70ae682175b) (.pair 0xd35c2685d655459 0x35baa9a279a599) (.pair 0xbb59a171238a199 0x35d6fae19e37db))
    (.mk (.pair 0xe35c2b9a37db5d9 0x35d6b9a279a599) (.pair 0xd35c30a6585d659 0x35ae67db5d32d9) (.pair 0xdf5beb9e37d76db 0x35e35d30aa689e))
    (.mk (.pair 0xe35c2685d655459 0x38d74c2bbeb961) (.pair 0xe35d30beb9a075b 0x35ae37db5d3319) (.pair 0xbb599f6d74cf2d9 0x35d75d75be6aea)))
  (.mk
    (.mk (.pair 0xe35c2b9a16d7599 0x38d70ae69616d9) (.pair 0xd35c29861865860 0x35ba6aa685c619) (.pair 0xc35a2481c5d2399 0x35d6c9a8920719))
    (.mk (.pair 0xe35c2bbeba2481c 0x35d6b99e696499) (.pair 0xe35c34c268637db 0x35ae696179a599) (.pair 0xbf59e37db5d33d9 0x35d75ae685d659))
    (.mk (.pair 0xe35c268a586071b 0x38d70d30ae58a0) (.pair 0xe35d30ae1759559 0x35ae37db5d3319) (.pair 0xbb599d65544d259 0x35d77d6fae78df))
    (.mk (.pair 0xe35c2baa685c820 0x38d709a37db5d9) (.pair 0xd35c2685c6133d9 0x35b28920718519) (.pair 0xbb59a161440c219 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2fae185d659 0x35d6b9a69aa9a5) (.pair 0xd35c30c2a99c89e 0x35ae685c81c5d9) (.pair 0xbf59e18df6d74d9 0x35e35c2672279a))
    (.mk (.pair 0xe35c278df6d7599 0x35d70ae78e1965) (.pair 0xe35d30aa689e699 0x35ae17db5d3399) (.pair 0xbb599e69648d319 0x35d75ae585d659))
    (.mk (.pair 0xe35c2b9a279a599 0x38d70beb9a8920) (.pair 0xd35c29961759559 0x35baa9a585b5d9) (.pair 0xbb59a1718510319 0x35d6b9a1718519))
    (.mk (.pair 0xe35c2b99c72071b 0x35d6b8678df6db) (.pair 0xd35c30aa19a279a 0x35beb9e37db5d9) (.pair 0xc75a6585b5d33d9 0x35db5caeaa68a0))
    (.mk (.pair 0xe35c2681c612399 0x38d74c2a9a279a) (.pair 0xe35d30aefae6860 0x35ae585d655459) (.pair 0xbb599c592388119 0x35d75df3beb9e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a585c5d9 0x38d70ae179a599) (.pair 0xd35c29961759559 0x35b26a2481c619) (.pair 0xbb59a1759551359 0x35df3beb9e37db))
    (.mk (.pair 0xe35c2baeda6585d 0x37d6fae78df6db) (.pair 0xe35c34c2b961759 0x35ae6861961820) (.pair 0xbf59e37db5d33d9 0x35d75ae689e699))
    (.mk (.pair 0xe35c269e37db5d9 0x36d70caeaa68a0) (.pair 0xe35d30aea9a37db 0x35ae37db5d3359) (.pair 0xbb59a279a592359 0x35d76d70c32baa))
    (.mk (.pair 0xe35c2ba2481c619 0x38d709dc8df6db) (.pair 0xd35c29961759559 0x35ae685e696499) (.pair 0xbb59a15d33cb1d9 0x35d6b961759559))
    (.mk (.pair 0xe35c2fae6aa6965 0x35d6baa685c619) (.pair 0xdb5c30c32baa9a2 0x35ae685c5d33d9) (.pair 0xc75a619617174d9 0x35e35c2b9a6aaa))
    (.mk (.pair 0xe35c2685c611359 0x35d70b2892071b) (.pair 0xe35d309a1759559 0x35ae1721759559) (.pair 0xbb599c5d33cb1d9 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b85e696499 0x38d70aeda65965) (.pair 0xd35c2681c612399 0x35baa9a0718519) (.pair 0xcf5ae78df6d7599 0x35d6b9a37db5d9))
    (.mk (.pair 0xe35c2b9a171e699 0x35d6b9a279a599) (.pair 0xd35c309a0718519 0x35ae681c614419) (.pair 0xd35b28920716499 0x35e35c30d30bef))
    (.mk (.pair 0xe35c26720717499 0x38d74c2b9a37db) (.pair 0xe35d30b69961759 0x35ae37db5d3319) (.pair 0xbb599c61440c219 0x35d75e35c2faea)))
  (.mk
    (.mk (.pair 0xe35c2b99e696499 0x38d70ae6a2481c) (.pair 0xd35c299616d74d9 0x35b269a892071b) (.pair 0xc35a2471c81c5d9 0x35d6b9a1759559))
    (.mk (.pair 0xe35c2bae6961820 0x35d6b9a586071b) (.pair 0xe35c34c2baebbef 0x35ae68df6d74d9) (.pair 0xbb59a1759551359 0x35d75aeb9e37db))
    (.mk (.pair 0xe35c269617164d9 0x38d70c34c2b9a5) (.pair 0xe35d30ae6865860 0x35ae37db5d3219) (.pair 0xcb5aa689e696499 0x35d78d70b69961))
    (.mk (.pair 0xe35c2b9a8920719 0x38d709a181c599) (.pair 0xd35c2689e696499 0x37cefae78df6db) (.pair 0xbb59a1718510319 0x35d6b86689e699))
    (.mk (.pair 0xe35c2fae686071b 0x35d6ba2481c619) (.pair 0xe35c30d30ae6aaa 0x35ae685b5d3319) (.pair 0xbf59e18637db5d9 0x35e35c2da6585d))
    (.mk (.pair 0xe35c26861759559 0x35d70ae69a8920) (.pair 0xe35d309a37db5d9 0x35ae181c5d3399) (.pair 0xbb599c5d23870d9 0x35d75ae685d659))
    (.mk (.pair 0xe35c2b8df6d7499 0x38d70ae68637db) (.pair 0xd35c2681c614419 0x35baa9a1759559) (.pair 0xbb59a171440c219 0x35d6b9a1759559))
    (.mk (.pair 0xe35c2da65861965 0x35d6b961759559) (.pair 0xd35c30a6585d659 0x35ae67db5d3319) (.pair 0xcb5aa689e696499 0x35e35d30beb9a5))
    (.mk (.pair 0xe35c2681c612399 0x38d74c2fae8920) (.pair 0xe35d30bebaa681c 0x35ae37db5d32d9) (.pair 0xbb599c592388119 0x35d75d75d77cef)))

private def pot7Sub6 : Tree729 :=
.mk
  (.mk
    (.mk (.pair 0xe35c2b9a1759559 0x38d70ae78df6db) (.pair 0xd35c2986585b5d9 0x35ba6aa681c619) (.pair 0xc35a2481c592399 0x35d6f9ab9e37db))
    (.mk (.pair 0xe35c2bbeb961759 0x35d6b9e37db5d9) (.pair 0xe35c34c2689c79b 0x35ae69616d74d9) (.pair 0xbb59a171648e299 0x35d75ae689e699))
    (.mk (.pair 0xe35c268637db5d9 0x38d70d309a18a0) (.pair 0xe35d30ae171c820 0x35ae37db5d3319) (.pair 0xbb599d65544d319 0x35d75d6b9a279a))
    (.mk (.pair 0xe35c2baa681c619 0x38d709a18df6d9) (.pair 0xd35c29961759599 0x35b28920718519) (.pair 0xbb59a1759551359 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2fae585d659 0x35d6b9a892071b) (.pair 0xd35c30c29961759 0x35ae685e696499) (.pair 0xbf59e18df6d74d9 0x35e35c2a9a5860))
    (.mk (.pair 0xe35c2685c614419 0x36d72baa9a279a) (.pair 0xe35d3099c89e699 0x35ae17db5d3359) (.pair 0xbb59a279a592359 0x35d75ae585d659))
    (.mk (.pair 0xe35c2b85c613359 0x38d70beb961759) (.pair 0xd35c29961759559 0x35baa9a37db5d9) (.pair 0xcb5aa689e696499 0x35d6b9a189e699))
    (.mk (.pair 0xe35c2b9a0718519 0x35d6b8637db5d9) (.pair 0xd35c30b2891c820 0x35baa9a279a599) (.pair 0xc75a6585b5d33d9 0x35d75c2b9a1820))
    (.mk (.pair 0xe35c2681c612399 0x38d74c2681d820) (.pair 0xe35d30aeda6585d 0x35b69961759559) (.pair 0xbb599c5d33cb1d9 0x35d75df3beb9e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a37db5d9 0x38d70ae585d659) (.pair 0xdb5caeaa689e699 0x35b26a2481c619) (.pair 0xbb59a1718510319 0x35d6eaa68df6d9))
    (.mk (.pair 0xe35c2baebbeb9a5 0x35d6b9a279a599) (.pair 0xe35c34c2b9a279a 0x35ae686585c5d9) (.pair 0xbb59a17174cf2d9 0x35d75ae19e37db))
    (.mk (.pair 0xe35c268df6d7599 0x36d70caeaa689e) (.pair 0xe35d30ae69aa9a5 0x35baa9a279a599) (.pair 0xbb599f6d744d259 0x35d76d72baa9a5))
    (.mk (.pair 0xe35c2ba2481c619 0x38d709a1759559) (.pair 0xd35c2685c614419 0x35ae6860716499) (.pair 0xbb59a15d2389119 0x35d6b961759559))
    (.mk (.pair 0xe35c2fae8920820 0x35d6baa681c619) (.pair 0xe35c30c34c2faea 0x35b69961759559) (.pair 0xc75a6196171c820 0x35e35c2b9a279a))
    (.mk (.pair 0xe35c2685d655459 0x36d72baa9a279b) (.pair 0xe35d309a189e699 0x35ae171c81c5d9) (.pair 0xbb599f6d74cf2d9 0x35d75beb9a78e0))
    (.mk (.pair 0xe35c2b8637db5d9 0x38d70aebaebbee) (.pair 0xd35c2681c614419 0x35baa9a0718519) (.pair 0xbf59e37db5d1359 0x35d6b9a19616d9))
    (.mk (.pair 0xe35c2b9a1718599 0x35d6b8df6d74d9) (.pair 0xd35c30a6585d659 0x35ae67db5d3319) (.pair 0xcb5aa689c79a599 0x35d75c30ae59a5))
    (.mk (.pair 0xe35c2671c72071b 0x38d74c2b9aa9a5) (.pair 0xe35d30ae68df6d9 0x35ae37db5d3319) (.pair 0xbb59a175954d459 0x35d75db5caeaa6)))
  (.mk
    (.mk (.pair 0xe35c2b99c614419 0x38d70ae8920719) (.pair 0xd35c2b9e37d76db 0x35ba69aa9a37db) (.pair 0xbb59a271e696499 0x35d6ca2489e699))
    (.mk (.pair 0xe35c2bb69961759 0x35d6b9a37db5d9) (.pair 0xe35c34c2fae685d 0x35ae685d655459) (.pair 0xc75a6585d655459 0x35d75aea9a0719))
    (.mk (.pair 0xe35c2696179a599 0x38d70c30d30aa6) (.pair 0xe35d30ae689e699 0x35ae37db5d3219) (.pair 0xbb59a1759551359 0x35d78d70ae58e0))
    (.mk (.pair 0xe35c2b9aa9a171b 0x38d70aa689e699) (.pair 0xd35c28920717499 0x35ae689e696499) (.pair 0xbb59a15d238a199 0x35d6b85c71e699))
    (.mk (.pair 0xe35c2fae681c619 0x35d6b9e37db5d9) (.pair 0xe35c30d30aa6965 0x35ae685c614419) (.pair 0xbf59e18618637db 0x35e35c2baeda65))
    (.mk (.pair 0xe35c2685c81c5d9 0x35d70ae8920719) (.pair 0xe35d30aa6961820 0x35ae181c5d3399) (.pair 0xbb599d65544d1d9 0x35d75ae6861965))
    (.mk (.pair 0xe35c2b85c614419 0x38d70b6996175b) (.pair 0xd35c2689e694599 0x35baa9a181c5d9) (.pair 0xbb59a1712389159 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2b9a585b5d9 0x35d6ca2475c820) (.pair 0xd35c309a1718519 0x35ae67db5d3299) (.pair 0xc75a6585c5d33d9 0x35e35d30aea9a5))
    (.mk (.pair 0xe35c2b9e37db5d9 0x38d74c2da65860) (.pair 0xe35d30beb86175b 0x35ae585d655459) (.pair 0xbb599c5d33cb1d9 0x35d75d78d70d34)))
  (.mk
    (.mk (.pair 0xe35c2b9a172071b 0x38d70ae685d659) (.pair 0xd35c278637db5d9 0x35ba6aa6865860) (.pair 0xd75b69961759559 0x35d6e9a6aa681c))
    (.mk (.pair 0xe35c2bbeb9a1965 0x35d6b99c79a599) (.pair 0xe35c34c2a9a279b 0x35ae69617174d9) (.pair 0xbb59a1759551359 0x35d75ae68df6d9))
    (.mk (.pair 0xe35c26861961820 0x38d70d30beb961) (.pair 0xe35d30ae689e699 0x35ae689e696499) (.pair 0xbb599d65544d259 0x35d75d6bae78e0))
    (.mk (.pair 0xe35c2baa69616d9 0x38d709a585c820) (.pair 0xd35c2685c614419 0x35b28920718519) (.pair 0xbb59a1718510319 0x35d6b961759559))
    (.mk (.pair 0xe35c2fae585d659 0x35d6b9aa9a0719) (.pair 0xd35c30c2a86689e 0x35ae6860716499) (.pair 0xbf59e18df6d74d9 0x35e35c2685d659))
    (.mk (.pair 0xe35c2685c6133d9 0x36d72baa9a279b) (.pair 0xe35d309a1759559 0x35ae17db5d3319) (.pair 0xbb599c61440c219 0x35d75ae58678df))
    (.mk (.pair 0xe35c2b85d655459 0x38d70beb9a1759) (.pair 0xd35c2681c612399 0x35baa9a18df6db) (.pair 0xbb59a171748e299 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2b9e37d86db 0x35d6b9618637db) (.pair 0xd35c30a6585d659 0x35ae67db5d3359) (.pair 0xcb5aa689e692599 0x35db5caeaa68a0))
    (.mk (.pair 0xe35c2685d655459 0x38d74c26861965) (.pair 0xe35d30aebb69961 0x35ae481c614419) (.pair 0xbb599c61440c219 0x35d75d6fa6b9e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a1865860 0x38d70ae689e699) (.pair 0xd35c278df6d74d9 0x35b26a2481c820) (.pair 0xbb59a279a592399 0x35d6eaa685e699))
    (.mk (.pair 0xe35c2baefaea9a5 0x35d6b9a179a599) (.pair 0xe35c34c2baa6965 0x35ae68637db5d9) (.pair 0xbb59a1718510319 0x35df5beb9e37db))
    (.mk (.pair 0xe35c268df6d74d9 0x36d70caeaa689e) (.pair 0xe35d30ae685b71b 0x35ae37db5d3359) (.pair 0xbb59a175954d459 0x35d78d74c2b9a5))
    (.mk (.pair 0xe35c2b9a179a599 0x38d709a1759559) (.pair 0xd35c2685c612399 0x35ae685c79a599) (.pair 0xbb59a15d33cb1d9 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2faea9a1719 0x35d6baa68df6d9) (.pair 0xdb5c30c30caeaa6 0x35ae685d655459) (.pair 0xc75a619616d74d9 0x35e35c2b9e3820))
    (.mk (.pair 0xe35c2685c612359 0x35d70ae19a279b) (.pair 0xe35d309a16d74d9 0x35ae171e696499) (.pair 0xbb599c5d238a199 0x35d75b269a8920))
    (.mk (.pair 0xe35c2b96181c6db 0x38d70aefae685d) (.pair 0xd35c2681c612399 0x35baa99c5d33d9) (.pair 0xbb59a1759551359 0x35d6f9ab9e37db))
    (.mk (.pair 0xe35c2b9a1759559 0x35d6b9e37db5d9) (.pair 0xd35c309a0718519 0x35ae681c614419) (.pair 0xc75a6585c5d1499 0x35e35c34c2bbef))
    (.mk (.pair 0xe35c2671e696499 0x38d74c2b9a279b) (.pair 0xe35d30b69961820 0x35ae37db5d3219) (.pair 0xbb59a0718510319 0x35d75d75aeb9e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a1759559 0x38d70aea9a1965) (.pair 0xd35c2ca2481c599 0x35ba69a69aa9a5) (.pair 0xc35a24720716499 0x35df3beb9e37db))
    (.mk (.pair 0xe35c2bae6721759 0x35d6b9a2961820) (.pair 0xe35c34c2da6585d 0x35ae68df6d74d9) (.pair 0xbf59e37db5d2359 0x35d75ae6aa6860))
    (.mk (.pair 0xe35c269616d74d9 0x36d70c32baa9a2) (.pair 0xe35d30ae689e699 0x35ae585d655459) (.pair 0xc75a6585d655459 0x35d78d709e18e0))
    (.mk (.pair 0xe35c2b9a6a2481c 0x38d70aa689e699) (.pair 0xd35c2891c72071b 0x35b28920718519) (.pair 0xbb59a16d74cf2d9 0x35d6b86689e699))
    (.mk (.pair 0xe35c2fae6961820 0x35d6b9e18df6db) (.pair 0xe35c30d30aebbef 0x35ae685b5d33d9) (.pair 0xc75a6186585b5d9 0x35e35c2fae6860))
    (.mk (.pair 0xe35c2685e696499 0x35d70aea9a0719) (.pair 0xe35d309a585c5d9 0x35ae1961759559) (.pair 0xbb599c61440c219 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b85c613399 0x38d70b6996175b) (.pair 0xdb5caeaa689e699 0x35baa9a1718519) (.pair 0xbb59a1718510319 0x35d6b9a179a599))
    (.mk (.pair 0xe35c2b9a37db5d9 0x35d6ca2471c820) (.pair 0xd35c30a6585d659 0x35ae67db5d3359) (.pair 0xc75a6585d655459 0x35e35d309a689e))
    (.mk (.pair 0xe35c278df6d7599 0x38d74c2baefaea) (.pair 0xe35d30beb9a1820 0x35ae37db5d3319) (.pair 0xbb599c5d33cb1d9 0x35d75d77cefae7)))
  (.mk
    (.mk (.pair 0xe35c2b9a1759559 0x38d70ae68637db) (.pair 0xd35c278618df6d9 0x35ba6aa685c619) (.pair 0xc35a2481c614419 0x35d6c9a89237db))
    (.mk (.pair 0xe35c2bbeb9a6aaa 0x35d6b9a1759559) (.pair 0xe35c34c269a279a 0x35ae696172071b) (.pair 0xcb5aa689e692599 0x35d75ae685c820))
    (.mk (.pair 0xe35c2686585c5d9 0x38d70d30ae8920) (.pair 0xe35d30ae689e699 0x35ae37db5d3359) (.pair 0xbb599f6d74cf2d9 0x35d77d6fae78df))
    (.mk (.pair 0xe35c2baa685c6db 0x38d709a37db5d9) (.pair 0xd35c2685c614419 0x35baa9a279a599) (.pair 0xbb59a1718510319 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2fae185d659 0x35d6b9a6aa6860) (.pair 0xd35c30c29961759 0x35ae685c79a599) (.pair 0xbf59e18df6d7459 0x35e35c2a9a279a))
    (.mk (.pair 0xe35c29961759559 0x35d70ae68df6db) (.pair 0xe35d309a1759559 0x35ae17db5d3399) (.pair 0xbb59a175954d459 0x35d75ae585d659))
    (.mk (.pair 0xe35c2b85c614419 0x38d70bebaa6965) (.pair 0xd35c2681c612399 0x35baa9a586071b) (.pair 0xbb59a17174cf2d9 0x35d6b9a1759559))
    (.mk (.pair 0xe35c2b9a085d659 0x35d6b96585b5d9) (.pair 0xd35c30aa19a279a 0x35ae685d655459) (.pair 0xc75a6585b5d33d9 0x35d75c2b9668a0))
    (.mk (.pair 0xe35c2681c612399 0x38d74c2a9a279a) (.pair 0xe35d30aefae585d 0x35ae37db5d3359) (.pair 0xbb599c59238a199 0x35d75d6f9ab9e5)))
  (.mk
    (.mk (.pair 0xe35c2b9a585b5d9 0x38d70ae175e699) (.pair 0xd35c278df6d74d9 0x35b26a2481c619) (.pair 0xbb59a279a592399 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2baeda6585d 0x35d6b9a16d74d9) (.pair 0xe35c34c2b961820 0x35ae6861865860) (.pair 0xbf59e37db5d33d9 0x35d75ae585d659))
    (.mk (.pair 0xe35c2685d655459 0x35d70c2ba2481c) (.pair 0xe35d30aea9a0719 0x35ae37db5d3359) (.pair 0xbb59a0718510319 0x35d78d70d30aa6))
    (.mk (.pair 0xe35c2ba2481c619 0x38d7099c79a599) (.pair 0xd35c2a9a279969a 0x35ae685e696499) (.pair 0xbb59a15d2389159 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2fae6a2481c 0x35d6baa685c820) (.pair 0xdb5c30c32baa9a2 0x35ae685c5d33d9) (.pair 0xcf5ae19e37db5d9 0x35e35c2baa681c))
    (.mk (.pair 0xe35c2685c614419 0x36d72baa9a279a) (.pair 0xe35d309a1759559 0x35ae1720716499) (.pair 0xbb599c5d238a199 0x35d75b28920719))
    (.mk (.pair 0xe35c2b85e696499 0x38d70aeda6585d) (.pair 0xd35c29961759559 0x35beb9e37db5d9) (.pair 0xd75b69961759559 0x35d6b9a37db5d9))
    (.mk (.pair 0xe35c2b9a181c5d9 0x35d6b9a279a599) (.pair 0xdb5c32baa9a279a 0x35ae685d655459) (.pair 0xd35b28920717499 0x35db5c30caeaaa))
    (.mk (.pair 0xe35c277237d76db 0x38d74c2b9a279b) (.pair 0xe35d30b69961759 0x35ae37db5d32d9) (.pair 0xbb599c61440c219 0x35d75e35c2a9e5)))
  (.mk
    (.mk (.pair 0xe35c2b9a279a599 0x38d70ae69a6aaa) (.pair 0xd35c299616d74d9 0x35b269a892071b) (.pair 0xbb59a271c79a599 0x35d6ca2481c619))
    (.mk (.pair 0xe35c2bb69965860 0x35d6b9a585c5d9) (.pair 0xe35c34c2bb69961 0x35ae68df6d74d9) (.pair 0xbf59e37db5d33d9 0x35d75ae8920719))
    (.mk (.pair 0xe35c269617174d9 0x38d70c34c2da65) (.pair 0xe35d30ae68df6d9 0x35ae37db5d3319) (.pair 0xbf59e37db5d2459 0x35d78d70beb961))
    (.mk (.pair 0xe35c2b9a8920719 0x38d709a179a599) (.pair 0xd35c2689e696499 0x35ae685d655459) (.pair 0xbb59a15d2389159 0x35d6b86689e699))
    (.mk (.pair 0xe35c2fae685d659 0x35d6ba2481c619) (.pair 0xe35c30d30ae689e 0x35ae689e696499) (.pair 0xbf59e18637db6db 0x35e35c2da6585d))
    (.mk (.pair 0xe35c26860716499 0x36d72baaaa6965) (.pair 0xe35d309a689e699 0x35ae181c614419) (.pair 0xbb599c5d33cb1d9 0x35d75baa9a28e0))
    (.mk (.pair 0xe35c2b9e37db5d9 0x38d70ae68df6d9) (.pair 0xd35c2681c612399 0x35baa9a279a599) (.pair 0xbb59a171544d1d9 0x35d6b9a0718519))
    (.mk (.pair 0xe35c2b9a18df6db 0x35d6b9e37db5d9) (.pair 0xd35c30a6585d659 0x35ae67db5d3319) (.pair 0xc75a6585c5d2459 0x35e35d30aeda65))
    (.mk (.pair 0xe35c2681c612399 0x38d74c2fae6965) (.pair 0xe35d30beba24820 0x35ae37db5d3319) (.pair 0xbb599c592388119 0x35d75d75df3beb)))

private def pot7Sub7 : Tree729 :=
.mk
  (.mk
    (.mk (.pair 0xe35c2b9e37d76db 0x38d70ae685d659) (.pair 0xd35c2986585c820 0x35ba6aa681c619) (.pair 0xc35a2481c592399 0x35d6e9aa9a1820))
    (.mk (.pair 0xe35c2bbeb961759 0x35d6b9a0717499) (.pair 0xe35c34c2686279a 0x35ae69616d74d9) (.pair 0xbf59e37db5d33d9 0x35d75ae689e699))
    (.mk (.pair 0xe35c268637db5d9 0x38d70d309a68a0) (.pair 0xe35d30ae181c6db 0x35ae37db5d32d9) (.pair 0xbb599d65544d259 0x35d77d6fae78df))
    (.mk (.pair 0xe35c2baa681c619 0x38d709a19616d9) (.pair 0xd35c278df6d7459 0x35ae685b5d33d9) (.pair 0xbb59a169648c219 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2fae585d659 0x35d6b9a8920719) (.pair 0xd35c30c2a99c89e 0x35ae685e696499) (.pair 0xbb59a185c5d24d9 0x35e35c268df6d9))
    (.mk (.pair 0xe35c2685c614419 0x35d70ae686071b) (.pair 0xe35d309a071c820 0x35ae17db5d3399) (.pair 0xbb59a0718510319 0x35d77cefae78df))
    (.mk (.pair 0xe35c2b85c614419 0x38d70beb961820) (.pair 0xd35c29961759559 0x35baa9a37db5d9) (.pair 0xbb59a279a592459 0x35d6b9a171c820))
    (.mk (.pair 0xe35c2b9a0718519 0x35d6b8678df6db) (.pair 0xd35c30aa689c79b 0x35ae67db5d3359) (.pair 0xc75a6585b5d33d9 0x35d75c2b9a5860))
    (.mk (.pair 0xe35c2681c614419 0x38d74c2a9a279b) (.pair 0xe35d30aeda6585d 0x35ae585d655459) (.pair 0xbb599c59238a199 0x35d75df3beb9e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a37db5d9 0x38d70ae689e699) (.pair 0xd35c29961759559 0x35b26a2481c619) (.pair 0xcb5aa689e696499 0x35d6fae69e37db))
    (.mk (.pair 0xe35c2baebaeda65 0x35d6b9a1759559) (.pair 0xe35c34c2b9a279b 0x35ae686585b5d9) (.pair 0xbf59e37db5d33d9 0x35d75ae1961820))
    (.mk (.pair 0xe35c268df6d74d9 0x35d70c2b961965) (.pair 0xe35d30ae6aa6860 0x35b69961759559) (.pair 0xbb599f6d744d259 0x35d76d72baa9a2))
    (.mk (.pair 0xe35c2b9a279a599 0x38d709a279a599) (.pair 0xd35c2689e696499 0x35ae6860717499) (.pair 0xbb59a1718510319 0x35d6b961759559))
    (.mk (.pair 0xe35c2fae892071b 0x35d6baa681c619) (.pair 0xe35c30c34c2a9a5 0x35ae685d655459) (.pair 0xc75a6196181c6db 0x35e35c2b8637db))
    (.mk (.pair 0xe35c278df6d7459 0x36d72baa9a279a) (.pair 0xe35d309a176071b 0x35ae171c79a599) (.pair 0xbb599c5d33cb1d9 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b860716499 0x38d70aebb69961) (.pair 0xd35c2681c614419 0x35baa9a279a599) (.pair 0xc35a2481c614419 0x35d6b9a18637db))
    (.mk (.pair 0xe35c2b9e37d86db 0x35d6b8df6d74d9) (.pair 0xdb5c32baa9a279a 0x35ae689e696499) (.pair 0xd35b2891c71c820 0x35db5c32baaaaa))
    (.mk (.pair 0xe35c2671c81c599 0x38d74c2baa6860) (.pair 0xe35d30ae69616d9 0x35ae37db5d3359) (.pair 0xbb599e69648c219 0x35d75db5c32baa)))
  (.mk
    (.mk (.pair 0xe35c2b99c6133d9 0x38d70ae8920719) (.pair 0xd35c299617174d9 0x35ba69aa9a0719) (.pair 0xbb59a271e696499 0x35d6ca2489e699))
    (.mk (.pair 0xe35c2bb69961759 0x35d6b9a37db5d9) (.pair 0xe35c34c2fae5860 0x35ae69a279a599) (.pair 0xcf5ae78df6d7459 0x35d75aeb9e37db))
    (.mk (.pair 0xe35c2696172071b 0x36d70c30caeaa6) (.pair 0xe35d30ae685c820 0x35ae37db5d32d9) (.pair 0xbb59a1759551459 0x35d78d70ae8920))
    (.mk (.pair 0xe35c2b9aa9a1965 0x38d709a1718519) (.pair 0xd35c2b9e37d76db 0x35ae685d655459) (.pair 0xbb59a15d238a199 0x35d6b85c89e699))
    (.mk (.pair 0xe35c2fae685d659 0x35d6ba2481c619) (.pair 0xe35c30d30aa689e 0x35ae685c614419) (.pair 0xbf59e18618df6d9 0x35e35c2bb69961))
    (.mk (.pair 0xe35c2685c79a599 0x35d70ae8920820) (.pair 0xe35d309a1865860 0x35ae181c5d3399) (.pair 0xbb59a1759551359 0x35d75be9ae78df))
    (.mk (.pair 0xe35c2b9a279a599 0x38d70ae685e699) (.pair 0xd35c2681c612399 0x35baa9a179a599) (.pair 0xbb59a17174cf2d9 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2b9a586071b 0x37d6fae78df6db) (.pair 0xd35c30a6585d659 0x35ae67db5d3319) (.pair 0xc75a6585c592459 0x35e35d30ae68a0))
    (.mk (.pair 0xe35c2685d655459 0x38d74c2b9a0860) (.pair 0xe35d30beb961759 0x35ae37db5d3319) (.pair 0xbb599d65544d1d9 0x35d75d78d70aea)))
  (.mk
    (.mk (.pair 0xe35c2b9a181c599 0x38d70ae78e071b) (.pair 0xd35c278637db5d9 0x35ba6aa68df6d9) (.pair 0xc75a6585d655459 0x35d6c9a6a24820))
    (.mk (.pair 0xe35c2bbeb9a075b 0x35d6b99c71c820) (.pair 0xe35c34c2a9a279a 0x35be6ae78df6db) (.pair 0xbf59e37db5d33d9 0x35d75ae69616d9))
    (.mk (.pair 0xe35c26861865860 0x38d70d30aefaea) (.pair 0xe35d30ae585d659 0x35ae585d655459) (.pair 0xbb599d65544d259 0x35d75d6bae78df))
    (.mk (.pair 0xe35c2baa68637db 0x38d709a78df6db) (.pair 0xd35c2685c6133d9 0x35beb9e37db5d9) (.pair 0xcb5aa689e696499 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2fae585d659 0x35d6b9aa9a171b) (.pair 0xdb5c30caeaa689e 0x35ae6860717499) (.pair 0xbf59e18df6d74d9 0x35e35c2685d820))
    (.mk (.pair 0xe35c2a9a279a599 0x35d70ae685d659) (.pair 0xe35d309a1759559 0x35ae189e696499) (.pair 0xbb599c61440c219 0x35d75ae185d659))
    (.mk (.pair 0xe35c2b9a279a599 0x38d70beb9a175b) (.pair 0xd35c2681c614419 0x35baa9a1961820) (.pair 0xbb59a171748e299 0x35d6b9a1759559))
    (.mk (.pair 0xe35c2b9e37db5d9 0x35d6b8618df6d9) (.pair 0xd35c30a6585d659 0x35ae67db5d3359) (.pair 0xc75a6585b5d33d9 0x35d75c2b9a8920))
    (.mk (.pair 0xe35c2681c612459 0x38d74c269a279b) (.pair 0xe35d30aebbebaaa 0x35ae37db5d3359) (.pair 0xbb599c5d33cb1d9 0x35d75df3beb9e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a18df6d9 0x38d70ae1759559) (.pair 0xd35c2685c614419 0x35ae69e18df6db) (.pair 0xbb59a279a592399 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2baefae6860 0x35d6b9a172071b) (.pair 0xe35c34c2ba2481c 0x35ae68637db5d9) (.pair 0xcb5aa689e692599 0x35d75ae585d659))
    (.mk (.pair 0xe35c268df6d74d9 0x36d70caeaa6965) (.pair 0xe35d30ae8920719 0x35ae481c614419) (.pair 0xbb599f6d748d259 0x35d78d74c2da65))
    (.mk (.pair 0xe35c2b9a171e699 0x38d70aa689e699) (.pair 0xd35c2685c612399 0x35b2892071c820) (.pair 0xbb59a165544d1d9 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2faea9a37db 0x35d6baa69616d9) (.pair 0xdb5c30c30c32baa 0x35ae685c614419) (.pair 0xc75a619615d24d9 0x35e35c2b9a1820))
    (.mk (.pair 0xe35c2689e696499 0x35d70ae19a279b) (.pair 0xe35d309a1759559 0x35ae171e696499) (.pair 0xbb599c5d238a1d9 0x35d75ba6aa6965))
    (.mk (.pair 0xe35c2b85c79a599 0x38d70aefae5860) (.pair 0xd35c2681c612399 0x35baa9a0718519) (.pair 0xbb59a1759551359 0x35d6b9a585b5d9))
    (.mk (.pair 0xe35c2da6585d659 0x35d6b961759559) (.pair 0xd35c309a0718519 0x35ae67db5d3219) (.pair 0xcb5aa689e696499 0x35e35c34c2a9a2))
    (.mk (.pair 0xe35c2671e696499 0x38d74c2b86279b) (.pair 0xe35d30ae685c6db 0x35ae37db5d3259) (.pair 0xc35a2481c614419 0x35d75d75ae69e5)))
  (.mk
    (.mk (.pair 0xe35c2b9a0718519 0x38d70aea9a071b) (.pair 0xd35c2a9a279a599 0x35ba69a6aa6860) (.pair 0xc35a24720717499 0x35d6ca2481c619))
    (.mk (.pair 0xe35c2bb69961759 0x35d6b9a1865860) (.pair 0xe35c34c2da65860 0x35ae68df6d74d9) (.pair 0xbf59e37db5d1359 0x35d75ae6a2481c))
    (.mk (.pair 0xe35c269616d74d9 0x36d70c32baa9a5) (.pair 0xe35d30ae685d659 0x35ae37db5d3319) (.pair 0xcf5ae78df6d7499 0x35d78d709a78e0))
    (.mk (.pair 0xe35c2b9a69a6aa9 0x38d709a1718519) (.pair 0xd35c2891c81c599 0x35ae685d655459) (.pair 0xbb59a15d33cb1d9 0x35d6b85f6d74d9))
    (.mk (.pair 0xe35c2fae6865860 0x35d6b9a279a599) (.pair 0xe35c30d30b69961 0x35ae685b5d32d9) (.pair 0xc75a6186585e699 0x35e35c2fae585d))
    (.mk (.pair 0xe35c2685e696499 0x35d70aea9a1719) (.pair 0xe35d309a585b5d9 0x35ae185d655459) (.pair 0xbb599c5d23880d9 0x35d75beb8678df))
    (.mk (.pair 0xe35c2b961759559 0x38d70b69961759) (.pair 0xd35c29961759559 0x35baa9a16d74d9) (.pair 0xbb59a17174cf2d9 0x35d6b99f71e699))
    (.mk (.pair 0xe35c2b9a37db5d9 0x37d6fae78df6db) (.pair 0xd35c30a2471c820 0x35ae67db5d32d9) (.pair 0xcf5ae78df6d7499 0x35e35d30aa689e))
    (.mk (.pair 0xe35c2b9e37d76db 0x38d74c2bb69965) (.pair 0xe35d30beb9a5860 0x35ae689e696499) (.pair 0xbb59a0718510319 0x35d75d75be5ae7)))
  (.mk
    (.mk (.pair 0xe35c2b9a1718519 0x38d70ae68df6d9) (.pair 0xd35c298619616d9 0x35ba6aa685c820) (.pair 0xc35a2481c5d2399 0x35d6c9a8920719))
    (.mk (.pair 0xe35c2bbebaa681c 0x35d6b9a1759559) (.pair 0xe35c34c269a279b 0x35ae696181c599) (.pair 0xbf59e37db5d33d9 0x35df5beb9e37db))
    (.mk (.pair 0xe35c2686585b5d9 0x38d70d30ae6965) (.pair 0xe35d30ae1718519 0x35ae37db5d3299) (.pair 0xbb599c5d33cb1d9 0x35d75d6b961965))
    (.mk (.pair 0xe35c2baa685c619 0x38d709a37db5d9) (.pair 0xd35c2685c614459 0x35baa9a279a599) (.pair 0xbb59a161440c219 0x35d6b961759559))
    (.mk (.pair 0xe35c2fae171c820 0x35d6b9a6a2481c) (.pair 0xdb5c30caeaa689e 0x35ae685c72071b) (.pair 0xcf5ae19e37d76db 0x35e35c2a9a279a))
    (.mk (.pair 0xe35c2685d655459 0x35d70ae6961820) (.pair 0xe35d30aa689e699 0x35ae17db5d3399) (.pair 0xbb599e69648c219 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b85c614419 0x38d70beba2481c) (.pair 0xd35c2681c612399 0x35baa9a585c5d9) (.pair 0xbb59a17174cf319 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2b99c85d659 0x35d6b86585e699) (.pair 0xd35c309e18637db 0x35baa9a279a599) (.pair 0xc75a6585748e299 0x35db5caeaa689e))
    (.mk (.pair 0xe35c2689e696499 0x38d74c2686279b) (.pair 0xe35d30aefae6aaa 0x35ae37db5d3359) (.pair 0xbb599c5923870d9 0x35d75df3beb9e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a585c820 0x38d70ae189e699) (.pair 0xdb5caeaa689e699 0x35b26a2481c619) (.pair 0xbb59a279a592399 0x35d6eaa681c619))
    (.mk (.pair 0xe35c2baeda6585d 0x35d6b9a1759559) (.pair 0xe35c34c2b89c79b 0x35ae68618df6d9) (.pair 0xbf59e37db5d33d9 0x35d75ae689e699))
    (.mk (.pair 0xe35c268df6d7599 0x36d70caeaa6aaa) (.pair 0xe35d30aea9a171b 0x35ae37db5d3359) (.pair 0xc35a2481c614419 0x35d76d70caeaa6))
    (.mk (.pair 0xe35c2ba2481c619 0x38d709a075e699) (.pair 0xd35c2685d655459 0x35ae685e696499) (.pair 0xbb59a161440c219 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2fae69aa9a5 0x35d6bae78df6db) (.pair 0xdb5c30c32baa9a2 0x35ae685c614419) (.pair 0xc75a619617174d9 0x35e35c2ba24820))
    (.mk (.pair 0xe35c2685c614419 0x36d72baa9a279a) (.pair 0xe35d309e37d76db 0x35ae1720717499) (.pair 0xbb599c61440c219 0x35d75b289208e0))
    (.mk (.pair 0xe35c2b85e696499 0x38d70aeda65860) (.pair 0xd35c29961759559 0x35baa9a0718519) (.pair 0xc75a6585d655459 0x35d6f9ab9e37db))
    (.mk (.pair 0xe35c2b9a179a599 0x37d6fae78df6db) (.pair 0xd35c309a0718519 0x35ae67db5d32d9) (.pair 0xdf5beb9e37db5d9 0x35e35c30c30d33))
    (.mk (.pair 0xe35c26820716499 0x38d74c2b9a279b) (.pair 0xe35d30ae682175b 0x35ae37db5d3259) (.pair 0xbb599c61440c219 0x35d75e35c2b9e5)))
  (.mk
    (.mk (.pair 0xe35c2b9a1759559 0x38d70ae6aa681c) (.pair 0xd35c29961759559 0x35b269a8920719) (.pair 0xc35a2471c72071b 0x35d6ca2481c619))
    (.mk (.pair 0xe35c2bae68df6d9 0x35d6b9a585b5d9) (.pair 0xe35c34c2bbeb961 0x35ae68df6d74d9) (.pair 0xbb59a171748c359 0x35d75ae8920719))
    (.mk (.pair 0xe35c269e37d76db 0x38d70c34c2a9a2) (.pair 0xe35d30ae69616d9 0x35ae37db5d32d9) (.pair 0xbf59e37db5d1359 0x35d78d70aefaea))
    (.mk (.pair 0xe35c2b9a8920719 0x38d709a171c820) (.pair 0xd35c2689e696499 0x35ae78df6d7499) (.pair 0xbb59a1718510319 0x35d6b861759559))
    (.mk (.pair 0xe35c2fae685d659 0x35d6ba2481c619) (.pair 0xe35c30d30ae58a0 0x35ae685d655459) (.pair 0xbb59a18617165d9 0x35e35c2da6585d))
    (.mk (.pair 0xe35c26860717499 0x35d70ae6a2481c) (.pair 0xe35d309a37db5d9 0x35ae181c5d3399) (.pair 0xbb599c5d23871d9 0x35d77cefae78df))
    (.mk (.pair 0xe35c2b85d655459 0x38d70b6996175b) (.pair 0xd35c2681c614459 0x35baa9a1718519) (.pair 0xbb59a1759551359 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2da65961820 0x35d6b961759559) (.pair 0xd35c30aa689d79b 0x35ae689e696499) (.pair 0xc75a6585c5d3459 0x35e35d30b69961))
    (.mk (.pair 0xe35c2689e696499 0x38d74c2fae585d) (.pair 0xe35d30beb9a8920 0x35ae37db5d3259) (.pair 0xbb599c59238a1d9 0x35d75d75df5beb)))

private def pot7Sub8 : Tree729 :=
.mk
  (.mk
    (.mk (.pair 0xe35c2b9a1718519 0x38d70ae685f6db) (.pair 0xd35c2986585c6db 0x35ba6aa681c619) (.pair 0xc35a2481c592399 0x35d6e9aa9a5860))
    (.mk (.pair 0xe35c2bbeb86175b 0x35d6b9e37db5d9) (.pair 0xe35c34c2a9a279a 0x35ae69616d74d9) (.pair 0xbb59a171648e299 0x35d75ae78637db))
    (.mk (.pair 0xe35c268637db5d9 0x38d70d309a08a0) (.pair 0xe35d30ae179a599 0x35ae37db5d32d9) (.pair 0xbb599d65544d259 0x35d75d6b9a2965))
    (.mk (.pair 0xe35c2baa681c6db 0x38d709a18637db) (.pair 0xd35c2b9e37d76db 0x35ae685b5d33d9) (.pair 0xbb59a169648d219 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2fae585d659 0x35d6b9a8920719) (.pair 0xdb5c30caeaa689e 0x35ae685e696499) (.pair 0xbf59e18df6d74d9 0x35e35c269616d9))
    (.mk (.pair 0xe35c2685c614419 0x36d72baa9a279a) (.pair 0xe35d3099c81c6db 0x35ae17db5d3399) (.pair 0xc35a2481c614419 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b85d655459 0x38d70beb96175b) (.pair 0xd35c2681c614419 0x35baa9a37db5d9) (.pair 0xbb59a1718510319 0x35d6fae19e37db))
    (.mk (.pair 0xe35c2da6585d659 0x35d6b8637db5d9) (.pair 0xd35c30a6585d659 0x35ae67db5d3359) (.pair 0xc75a6585954e459 0x35d75c2b9a18a0))
    (.mk (.pair 0xe35c2681c612399 0x38d74c2685d659) (.pair 0xe35d30aeda65965 0x35ae78df6d7459) (.pair 0xbb599c61440c219 0x35d75d6f96b9e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a37db5d9 0x38d70ae78df6db) (.pair 0xd35c29961759559 0x35b26a2481c619) (.pair 0xbb59a279a592459 0x35d6eaa6861965))
    (.mk (.pair 0xe35c2baebb69961 0x37d6fae78df6db) (.pair 0xe35c34c2b9a37db 0x35ae686585c820) (.pair 0xbb59a171748e319 0x35d75ae1865860))
    (.mk (.pair 0xe35c268df6d74d9 0x36d70caeaa689e) (.pair 0xe35d30ae6a2481c 0x35ae585d655459) (.pair 0xbb599f6d744d259 0x35d76d72baa9a5))
    (.mk (.pair 0xe35c2b9a1759559 0x38d70aa689e699) (.pair 0xd35c2685c613459 0x35ae78637db5d9) (.pair 0xbb59a15d33cb1d9 0x35d6b8df6d74d9))
    (.mk (.pair 0xe35c2fae685b71b 0x35d6baa681c619) (.pair 0xe35c30c34c2b9a5 0x35ae78df6d7459) (.pair 0xc75a6196179a599 0x35e35c2b9a279a))
    (.mk (.pair 0xe35c2b9e37d76db 0x35d70ae585d659) (.pair 0xe35d309a181c599 0x35ae171c72071b) (.pair 0xbb599d65544d319 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b86279a599 0x38d70aebbeb961) (.pair 0xd35c2681c612399 0x35baa9a0718519) (.pair 0xbf59e37db5d2359 0x35d6b9a18df6d9))
    (.mk (.pair 0xe35c2b9a1718519 0x35d6b89e696499) (.pair 0xd35c309a0718519 0x35ae685d655459) (.pair 0xd35b2891c81c6db 0x35db5c32baa9a2))
    (.mk (.pair 0xe35c2671c79a599 0x38d74c2ba2481c) (.pair 0xe35d30ae68637db 0x35ae37db5d3319) (.pair 0xbb599e69648d219 0x35d75e35d30aa6)))
  (.mk
    (.mk (.pair 0xe35c2b99c614419 0x38d70ae892071b) (.pair 0xd35c29961759559 0x35ba69aa9a171b) (.pair 0xbb59a271e696499 0x35d6ca248237db))
    (.mk (.pair 0xe35c2bb69961820 0x35d6b9a37db5d9) (.pair 0xe35c34c2fae8920 0x35ae6961759559) (.pair 0xdf5beb9e37d76db 0x35d75aea9a1965))
    (.mk (.pair 0xe35c2696181c599 0x38d70c30c34c2f) (.pair 0xe35d30ae685c6db 0x35ae37db5d3359) (.pair 0xbb59a1759551359 0x35d78d70ae6965))
    (.mk (.pair 0xe35c2b9aa9a071b 0x38d70aa689e699) (.pair 0xd35c28920716499 0x35b28920718519) (.pair 0xbb59a15d23890d9 0x35d6b85c89e699))
    (.mk (.pair 0xe35c2fae685d659 0x35d6b9a279a599) (.pair 0xe35c30d309a18a0 0x35ae685b5d33d9) (.pair 0xc75a6186196171b 0x35e35c2bbebaaa))
    (.mk (.pair 0xe35c2685c72071b 0x35d70ae892071b) (.pair 0xe35d309a18df6d9 0x35ae181c5d3399) (.pair 0xbb599c5d33cb1d9 0x35d75ae69e18e0))
    (.mk (.pair 0xe35c2b85c6133d9 0x38d70b69961759) (.pair 0xd35c2681c612399 0x35baa9a172071b) (.pair 0xbb59a171238a199 0x35d6b9a1759559))
    (.mk (.pair 0xe35c2b9a585c5d9 0x35d6b9a279a599) (.pair 0xdb5c32baa9a279a 0x35ae681c614419) (.pair 0xc75a6585c592399 0x35e35d30ae689e))
    (.mk (.pair 0xe35c278df6d7599 0x38d74c2da6585d) (.pair 0xe35d30beb961759 0x35baa9a279a599) (.pair 0xbb59a1759551359 0x35d75d77d6fae7)))
  (.mk
    (.mk (.pair 0xe35c2b9a179a599 0x38d70ae689e699) (.pair 0xd35c278637db5d9 0x35ba6aa69616d9) (.pair 0xcf5ae78df6d7459 0x35d6c9a69a8920))
    (.mk (.pair 0xe35c2bbeb9a1820 0x35d6b9dc8df6db) (.pair 0xe35c34c2681c820 0x35ae69617174d9) (.pair 0xbb59a175954e459 0x35d75ae68637db))
    (.mk (.pair 0xe35c268618df6d9 0x38d70d30b69965) (.pair 0xe35d30ae585d659 0x35ae37db5d3319) (.pair 0xbb599d65544d259 0x35d75d6b9a6aaa))
    (.mk (.pair 0xe35c2baa68df6d9 0x38d709a585b5d9) (.pair 0xd35c29961759559 0x35b28920718519) (.pair 0xbb59a279a592459 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2fae585d659 0x37d6faea9a1965) (.pair 0xdb5c30caeaa689e 0x35beb8678df6db) (.pair 0xbf59e18df6d74d9 0x35e35c2b9e37db))
    (.mk (.pair 0xe35c2685c614419 0x35d70ae676279a) (.pair 0xe35d309a1759559 0x35ae185d655459) (.pair 0xbb599c61440c219 0x35d75ae19a279a))
    (.mk (.pair 0xe35c2b961759559 0x38d70beb9a37db) (.pair 0xd35c2681c612399 0x35baa9a1865860) (.pair 0xbb59a17174cf2d9 0x35d6b9a1759559))
    (.mk (.pair 0xe35c2da6585d659 0x35d6b86196171b) (.pair 0xd35c30aa689b79b 0x35ae67db5d3359) (.pair 0xc75a6585b5d33d9 0x35d75c2baa6965))
    (.mk (.pair 0xe35c2a9a279a599 0x38d74c26961820) (.pair 0xe35d30aebaebbee 0x35ae37db5d3359) (.pair 0xbb599c592388119 0x35d75df3beb9e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a19616d9 0x38d70ae585d659) (.pair 0xd35c278df6d74d9 0x35ae69a179a599) (.pair 0xbb59a279a592399 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2baefae585d 0x35d6b9a181c599) (.pair 0xe35c34c2b9aa9a5 0x35ae68637db5d9) (.pair 0xbb59a279a592359 0x35d75ae689e699))
    (.mk (.pair 0xe35c268df6d74d9 0x36d70caeaa689e) (.pair 0xe35d30ae8920719 0x35ae37db5d3359) (.pair 0xbb599f6d748d259 0x35d78d74c2a9a2))
    (.mk (.pair 0xe35c2ba2481c619 0x38d709a1759559) (.pair 0xd35c2685c614459 0x35b289208df6db) (.pair 0xbb59a1759551359 0x35d6b961759559))
    (.mk (.pair 0xe35c2faea9a0719 0x35d6baa68637db) (.pair 0xe35c30c30d30aa6 0x35ae685c5d33d9) (.pair 0xc75a619616d74d9 0x35e35c2b9a5860))
    (.mk (.pair 0xe35c2689e696499 0x35d70ae5861965) (.pair 0xe35d30aa689e699 0x35ae171e696499) (.pair 0xbb599c5d238a199 0x35d75be6ae78df))
    (.mk (.pair 0xe35c2b85c71e699 0x38d70aefae8920) (.pair 0xd35c2681c612399 0x35baa9a0718519) (.pair 0xbb59a1759551359 0x35d6b9a585e699))
    (.mk (.pair 0xe35c2da6585d659 0x35d6b9a279a599) (.pair 0xd35c30a6585d659 0x35ae67db5d3319) (.pair 0xcb5aa689e696499 0x35e35c34c2b9a2))
    (.mk (.pair 0xe35c2671e696499 0x38d74c2b9a279a) (.pair 0xe35d30ae685c75b 0x35ae37db5d3259) (.pair 0xbb59a279a592319 0x35d75df5beb9e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a279a599 0x38d70aea9a1820) (.pair 0xd35c2ca2471c820 0x35b269a6a2481c) (.pair 0xcf5ae77237d76db 0x35d6ca2481c619))
    (.mk (.pair 0xe35c2bb69961759 0x35d6b9a18df6d9) (.pair 0xe35c34c2da65860 0x35ae685c614419) (.pair 0xcb5aa689e696499 0x35d75ae69a6aaa))
    (.mk (.pair 0xe35c269616d74d9 0x36d70c32baa9a2) (.pair 0xe35d30ae685d659 0x35baa9a279a599) (.pair 0xdf5beb9e37db5d9 0x35d78d709e08e0))
    (.mk (.pair 0xe35c2b9a6aa681c 0x38d709e37db5d9) (.pair 0xd35c2689c79a599 0x35ae685c5d33d9) (.pair 0xbb59a1718510319 0x35d6b86689e699))
    (.mk (.pair 0xe35c2fae68df6d9 0x35d6b9a171e699) (.pair 0xe35c30d30beb961 0x35ae685b5d32d9) (.pair 0xc75a6186585c5d9 0x35e35c2fae6aaa))
    (.mk (.pair 0xe35c2685e696499 0x35d70aea9a37db) (.pair 0xe35d309a585c820 0x35ae18df6d7459) (.pair 0xbb599c61440c219 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b961759559 0x38d70ae681c820) (.pair 0xd35c29961759559 0x35baa9a1718519) (.pair 0xbb59a171648e299 0x35df3beb9e37db))
    (.mk (.pair 0xe35c2b9a37db5d9 0x35d6b9a279a599) (.pair 0xd35c30aa689c79b 0x35ae67db5d3299) (.pair 0xdf5beb9e37db5d9 0x35e35d30aa689e))
    (.mk (.pair 0xe35c2685d655459 0x38d74c2bbeb9a5) (.pair 0xe35d30beb9a1759 0x35ae585d655459) (.pair 0xbb59a175954d459 0x35d75d77cefae7)))
  (.mk
    (.mk (.pair 0xe35c2b9a1759559 0x38d70ae696171b) (.pair 0xd35c278618637db 0x35be6ae78df6db) (.pair 0xc35a2481c5d2399 0x35d6c9a8920719))
    (.mk (.pair 0xe35c2bbeba24820 0x35d6b9a0718519) (.pair 0xe35c34c26861965 0x35ae696179a599) (.pair 0xbf59e37db5d33d9 0x35df5beb9e37db))
    (.mk (.pair 0xe35c2a9a585c820 0x38d70d30ae689e) (.pair 0xe35d30ae689e699 0x35ae37db5d32d9) (.pair 0xbb599d65544d319 0x35d77d6fae78df))
    (.mk (.pair 0xe35c2baa685e699 0x38d709a78df6db) (.pair 0xd35c2685c614419 0x35b28920718519) (.pair 0xbb59a161440c219 0x35d6b961759559))
    (.mk (.pair 0xe35c2fae181c6db 0x35d6b9a69a6aa9) (.pair 0xdb5c30caeaa689e 0x35ae685c81c599) (.pair 0xbb59a185d655459 0x35e35c278237db))
    (.mk (.pair 0xe35c278df6d7459 0x36d72baa9a5860) (.pair 0xe35d309a1759559 0x35ae17db5d3399) (.pair 0xbb599e69648d219 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b85c614419 0x38d70beb9aa9a5) (.pair 0xd35c2681c614419 0x35baa9a585b5d9) (.pair 0xbb59a171748e299 0x35d6b9a1759559))
    (.mk (.pair 0xe35c2b9a071c820 0x35d6b86585c5d9) (.pair 0xd35c30aa19a279a 0x35b69961759559) (.pair 0xc75a6585b5d33d9 0x35db5caeaa68a0))
    (.mk (.pair 0xe35c2681c612459 0x38d74c2a9a279a) (.pair 0xe35d30aefae685d 0x35ae37db5d3359) (.pair 0xbb599c592388119 0x35d75df3beb9e3)))
  (.mk
    (.mk (.pair 0xe35c2b9a585c6db 0x38d70ae18df6db) (.pair 0xd35c278df6d74d9 0x35b26a2481c619) (.pair 0xbb59a17174cf2d9 0x35d6eaa689e699))
    (.mk (.pair 0xe35c2baeda6585d 0x35d6b9e37db5d9) (.pair 0xe35c34c2b89b79b 0x35ae68619616d9) (.pair 0xbb59a171748e299 0x35d75ae689e699))
    (.mk (.pair 0xe35c26961759559 0x35d70c2baa681c) (.pair 0xe35d30aea9a1965 0x35ae37db5d3359) (.pair 0xbb59a279a592319 0x35d78d70c34c2f))
    (.mk (.pair 0xe35c2b9e37d76db 0x38d7099c89e699) (.pair 0xdb5caeaa689e699 0x35ae685e696499) (.pair 0xbb59a15d2389159 0x35d6b961759559))
    (.mk (.pair 0xe35c2fae6aa6860 0x35d6baa685c619) (.pair 0xdb5c30c32baa9a2 0x35ae685c614419) (.pair 0xc75a61961717599 0x35e35c2b9a8920))
    (.mk (.pair 0xe35c2685c6133d9 0x36d72baa9a2820) (.pair 0xe35d30aa689e699 0x35ae58678df6db) (.pair 0xbb599c5d238a199 0x35d77cefae78df))
    (.mk (.pair 0xe35c2b86279a599 0x38d70aeda65860) (.pair 0xd35c2681c614419 0x35baa9a279a599) (.pair 0xcf5ae78df6d7459 0x35d6b9a689e699))
    (.mk (.pair 0xe35c2da6586071b 0x35d6b85d655459) (.pair 0xd35c30a6585d659 0x35ae67db5d32d9) (.pair 0xd35b28920716499 0x35e35c30d30aea))
    (.mk (.pair 0xe35c26720717499 0x38d74c2b9a1965) (.pair 0xe35d30b6996175b 0x35ae37db5d3319) (.pair 0xbb599c61440c219 0x35d75e35c2da65)))
  (.mk
    (.mk (.pair 0xe35c2b9a1759599 0x38d70ae6a24820) (.pair 0xd35c29961759559 0x35b269a8920719) (.pair 0xc35a2471c81c599 0x35df3beb9e37db))
    (.mk (.pair 0xe35c2bae69616d9 0x35d6b9a585c820) (.pair 0xe35c34c2baefaea 0x35ae69a279a599) (.pair 0xbb59a1759551359 0x35d75ae8920719))
    (.mk (.pair 0xe35c269617174d9 0x38d70c34c2baaa) (.pair 0xe35d30ae68637db 0x35ae37db5d3299) (.pair 0xcb5aa689e692599 0x35d78d70b69965))
    (.mk (.pair 0xe35c2b9a892071b 0x38d709e18df6db) (.pair 0xd35c29961759559 0x35beb9e37db5d9) (.pair 0xbb59a15d238a199 0x35d6b8607174d9))
    (.mk (.pair 0xe35c2fae685c820 0x35d6ba2481c619) (.pair 0xe35c30d30ae8920 0x35ae685d655459) (.pair 0xbf59e18637db5d9 0x35e35c2da65965))
    (.mk (.pair 0xe35c278637d76db 0x35d70ae69aa9a5) (.pair 0xe35d309a37db5d9 0x35ae181c5d3399) (.pair 0xbb599c5d2389159 0x35d75baa9a279a))
    (.mk (.pair 0xe35c2b9a279a599 0x38d70b69961965) (.pair 0xd35c2681c612399 0x37cefae78df6db) (.pair 0xbb59a17174cf319 0x35d6b9a1759559))
    (.mk (.pair 0xe35c2b9a1865860 0x35d6b9a279a599) (.pair 0xd35c30a6585d659 0x35ae685d655459) (.pair 0xcb5aa689e692599 0x35e35d30bebaaa))
    (.mk (.pair 0xe35c2685d655459 0x38d74c2faea9a5) (.pair 0xe35d30bebaa6965 0x35ae37db5d3319) (.pair 0xbb599c5d33cb1d9 0x35d75d75d75e38)))

/-- Precomputed reverse-packed potential lookup for `D = 7, H = 2, K = 4` (`J = 9`, `modX = 6561`). -/
def lookupPot7 (u : ℕ) : ℕ :=
  lookupTree729
    (sel9 pot7Sub0 pot7Sub1 pot7Sub2 pot7Sub3 pot7Sub4 pot7Sub5 pot7Sub6 pot7Sub7 pot7Sub8 (u / 729))
    (u % 729)

private def inv7Ge2 : List (ℕ × ℕ) := [(2, 4921), (3, 12302), (4, 6151), (5, 12917), (6, 16300), (7, 8150), (8, 4075), (9, 11879), (10, 15781), (11, 17732), (12, 8866), (13, 4433)]

private def checkPot7Unit (x src : ℕ) : Bool :=
  checkOneUnitGen 7 2 9 4 6561 19683 9842 inv7Ge2 lookupPot7 x src

private lemma pot7_chunk0_ok : checkTree729 checkPot7Unit 0 pot7Sub0 = true := by decide +kernel
private lemma pot7_chunk1_ok : checkTree729 checkPot7Unit 729 pot7Sub1 = true := by decide +kernel
private lemma pot7_chunk2_ok : checkTree729 checkPot7Unit 1458 pot7Sub2 = true := by decide +kernel
private lemma pot7_chunk3_ok : checkTree729 checkPot7Unit 2187 pot7Sub3 = true := by decide +kernel
private lemma pot7_chunk4_ok : checkTree729 checkPot7Unit 2916 pot7Sub4 = true := by decide +kernel
private lemma pot7_chunk5_ok : checkTree729 checkPot7Unit 3645 pot7Sub5 = true := by decide +kernel
private lemma pot7_chunk6_ok : checkTree729 checkPot7Unit 4374 pot7Sub6 = true := by decide +kernel
private lemma pot7_chunk7_ok : checkTree729 checkPot7Unit 5103 pot7Sub7 = true := by decide +kernel
private lemma pot7_chunk8_ok : checkTree729 checkPot7Unit 5832 pot7Sub8 = true := by decide +kernel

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

private lemma validInvChain_inv7Ge2 : ValidInvChain 19683 2 inv7Ge2 := by
  dsimp [inv7Ge2, ValidInvChain]
  decide +kernel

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
