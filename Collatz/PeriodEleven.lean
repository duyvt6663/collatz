import Collatz.Affine

/-!
# Reusing the same shortcut orbit at several widths

[W14140 §2](https://research-crafter.com/p/collatz/docs/W14140) measures a hit at
$2^{2r}u-17$ together with four probe outcomes. Decreasing the width by 11
advances the center by 22 shortcut steps and multiplies the base by $3^{14}$.
This file proves the exact change of base, the time charged to the center,
and a finite obstruction to transferring qualification between widths.
It makes no assertion about the asymptotic frequencies.
-/

namespace Collatz.PeriodEleven

open Collatz.Affine Collatz.Cycles

/-- The center at width r and base u. -/
def center (r u : ℕ) : ℕ := 2 ^ (2 * r) * u - 17

/-- The deadline includes time zero and the final date. -/
def HitsBy (x H : ℕ) : Prop := ∃ t ≤ H, T₁^[t] x = 1

/-- One residue computation determines all positive lifts of the 11-step word. -/
theorem period {v : ℕ} (hv : 0 < v) :
    T₁^[11] (2 ^ 11 * v - 17) = 3 ^ 7 * v - 17 ∧
      oddCount (2 ^ 11 * v - 17) 11 = 7 := by
  have hbase : T₁^[11] 2031 = 2170 := by decide +kernel
  have hrank : oddCount 2031 11 = 7 := by decide +kernel
  have h : 2 ^ 11 * v - 17 = 2031 + 2 ^ 11 * (v - 1) := by
    norm_num
    omega
  rw [h]
  constructor
  · rw [iterate_add_two_pow_mul, hbase, hrank]
    norm_num
    omega
  · refine (oddCount_eq_of_modEq ?_).trans hrank
    simp [Nat.ModEq]

/-- Advance any number of complete words and keep the exact odd count. -/
theorem periods (n : ℕ) {v : ℕ} (hv : 0 < v) :
    T₁^[11 * n] (2 ^ (11 * n) * v - 17) = 3 ^ (7 * n) * v - 17 ∧
      oddCount (2 ^ (11 * n) * v - 17) (11 * n) = 7 * n := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    have h := period (Nat.mul_pos (Nat.pow_pos (n := 11 * n) (by decide : 0 < 2)) hv)
    have hv' : 0 < 3 ^ 7 * v := Nat.mul_pos (by decide) hv
    have hstep : T₁^[11] (2 ^ (11 + 11 * n) * v - 17) =
        2 ^ (11 * n) * (3 ^ 7 * v) - 17 := by
      rw [pow_add, mul_assoc, h.1, mul_left_comm (3 ^ 7)]
    have hk : oddCount (2 ^ (11 + 11 * n) * v - 17) 11 = 7 := by
      rw [pow_add, mul_assoc, h.2]
    rw [show 11 * (n + 1) = 11 + 11 * n by omega, Nat.mul_succ 7 n]
    rw [iterate_add', oddCount_add, hstep, hk, (ih hv').1, (ih hv').2, pow_add (3 : ℕ),
      mul_assoc, add_comm 7]
    exact ⟨rfl, rfl⟩

/-- W14140 (4) at every admissible width, with the odd departures retained. -/
theorem change_width (s k : ℕ) {u : ℕ} (hu : 0 < u) :
    T₁^[22 * k] (center (s + 11 * k) u) = center s (3 ^ (14 * k) * u) ∧
      oddCount (center (s + 11 * k) u) (22 * k) = 14 * k := by
  have h := periods (2 * k) (Nat.mul_pos (Nat.pow_pos (n := 2 * s) (by decide : 0 < 2)) hu)
  rw [← mul_assoc 11, ← mul_assoc 7, mul_left_comm (3 ^ (7 * 2 * k))] at h
  unfold center
  rw [show 2 * (s + 11 * k) = 22 * k + 2 * s by omega, pow_add, mul_assoc]
  exact h

/-- Once the shortcut orbit enters 1, all later states are 1 or 2. -/
private theorem not_hit_before {x n : ℕ} (h : 2 < T₁^[n] x) {t : ℕ}
    (ht : t ≤ n) : T₁^[t] x ≠ 1 := by
  intro hhit
  rw [← Nat.add_sub_of_le ht, iterate_add', hhit] at h
  rcases (iterate_T₁_one_two (n - t)).1 with h1 | h2 <;> omega

/-- Every strict prefix of the discarded steps avoids 1. -/
theorem no_early_hit (s k : ℕ) {u : ℕ} (hu : 0 < u) {t : ℕ}
    (ht : t < 22 * k) : T₁^[t] (center (s + 11 * k) u) ≠ 1 := by
  refine not_hit_before ?_ ht.le
  rw [(change_width s k hu).1]
  have h3 : 3 ^ 3 ≤ 3 ^ (14 * k) := Nat.pow_le_pow_right (by decide) (by omega)
  have h1 : 3 ^ (14 * k) ≤ 3 ^ (14 * k) * u := Nat.le_mul_of_pos_right _ hu
  have h2 : 3 ^ (14 * k) * u ≤ 2 ^ (2 * s) * (3 ^ (14 * k) * u) :=
    Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  unfold center
  norm_num at h3
  omega

/-- The center hits exactly when the advance fits the deadline and the
transformed center hits using only the remaining budget. -/
theorem hits_change_width (s k H : ℕ) {u : ℕ} (hu : 0 < u) :
    HitsBy (center (s + 11 * k) u) H ↔
      22 * k ≤ H ∧ HitsBy (center s (3 ^ (14 * k) * u)) (H - 22 * k) := by
  rw [← (change_width s k hu).1]
  constructor
  · rintro ⟨t, ht, hhit⟩
    have hle : 22 * k ≤ t := le_of_not_gt fun hlt => no_early_hit s k hu hlt hhit
    refine ⟨hle.trans ht, t - 22 * k, by omega, ?_⟩
    rw [← iterate_add', Nat.add_sub_of_le hle, hhit]
  · rintro ⟨ht, t, hle, hhit⟩
    exact ⟨22 * k + t, by omega, by rw [iterate_add', hhit]⟩

/-- Exact 0110 qualification at width s, shift e and common deadline H. -/
def Qualifies (s e u H : ℕ) : Prop :=
  HitsBy (3 ^ (e + s) * u) H ∧
  ¬ HitsBy (3 ^ (e + 123662 * s / 100000) * u) H ∧
  ¬ HitsBy (3 ^ (e + 2 * s) * u) H ∧
  HitsBy (3 ^ (e + 249848 * s / 100000) * u) H

/-- All four probes use the original deadline even after the center advances. -/
theorem shifted_win (s k H : ℕ) {u : ℕ} (hu : 0 < u) :
    (Qualifies s (14 * k) u H ∧ HitsBy (center (s + 11 * k) u) H) ↔
      Qualifies s 0 (3 ^ (14 * k) * u) H ∧
      22 * k ≤ H ∧ HitsBy (center s (3 ^ (14 * k) * u)) (H - 22 * k) := by
  rw [hits_change_width s k H hu]
  have h (n : ℕ) : 3 ^ (14 * k + n) * u = 3 ^ n * (3 ^ (14 * k) * u) := by
    rw [add_comm, pow_add, mul_assoc]
  simp only [Qualifies, h, zero_add]

/-- At r = 16 the nearest admissible half width is 5. Exponent 19 has
opposite required outcomes at the two widths for every common deadline. -/
theorem incompatible_sixteen (u H : ℕ) :
    ¬ (Qualifies 16 0 u H ∧ Qualifies 5 14 u H) := by
  rintro ⟨h, h'⟩
  exact h.2.1 h'.1

/-- The shifted rightmost exponent meets the original second miss exactly
on this strip. Each endpoint inequality is an integer comparison. -/
theorem right_collision_iff (s k : ℕ) :
    14 * k + 249848 * s / 100000 = 2 * (s + 11 * k) ↔
      800000 * k ≤ 49848 * s ∧ 49848 * s < 800000 * k + 100000 := by
  omega

/-- The shifted leftmost exponent meets the original first miss here. -/
theorem left_collision_iff (s k : ℕ) :
    14 * k + s = 123662 * (s + 11 * k) / 100000 ↔
      39718 * k ≤ 23662 * s ∧ 23662 * s < 39718 * k + 100000 := by
  omega

/-- Neither collision allows the two tests to qualify at a common deadline. -/
theorem collision_disjoint (s k u H : ℕ)
    (h : (800000 * k ≤ 49848 * s ∧ 49848 * s < 800000 * k + 100000) ∨
         (39718 * k ≤ 23662 * s ∧ 23662 * s < 39718 * k + 100000)) :
    ¬ (Qualifies (s + 11 * k) 0 u H ∧ Qualifies s (14 * k) u H) := by
  rintro ⟨hf, hs⟩
  rcases h with hr | hl
  · have hit := hs.2.2.2
    rw [(right_collision_iff s k).mpr hr] at hit
    exact hf.2.2.1 (by simpa only [zero_add] using hit)
  · have hit := hs.1
    rw [(left_collision_iff s k).mpr hl] at hit
    exact hf.2.1 (by simpa only [zero_add] using hit)

/-- At every integer multiple of the critical ratio, the right collision
is exact. Both tests apply to the same base and the same deadline. -/
theorem critical_width_disjoint (n u H : ℕ) :
    ¬ (Qualifies (168541 * n) 0 u H ∧
      Qualifies (100000 * n) (14 * (6231 * n)) u H) := by
  rw [show 168541 * n = 100000 * n + 11 * (6231 * n) by omega]
  exact collision_disjoint _ _ _ _ (Or.inl (by omega))

/-! ## Pairing the center and the third probe on divisible bases -/

/-- Removing a prescribed binary factor costs one shortcut step per bit. -/
private theorem halve (b x : ℕ) : T₁^[b] (2 ^ b * x) = x := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ_apply, pow_succ', mul_assoc, T₁_even (by omega)]
    simpa using ih

private theorem shift_center (m k v : ℕ) :
    center (7 * m + 11 * k) (2 ^ (8 * m) * v) = center (0 + 11 * (m + k)) v := by
  unfold center
  rw [← mul_assoc, ← pow_add, show 2 * (7 * m + 11 * k) + 8 * m =
    2 * (0 + 11 * (m + k)) by omega]

/-- For s = 7m, r = s + 11k and u = 2^(8m) v, the center and the third
probe have continuations separated by 17 after unequal numbers of steps. -/
theorem paired_states (m k : ℕ) {v : ℕ} (hv : 0 < v) :
    T₁^[22 * (m + k)] (center (7 * m + 11 * k) (2 ^ (8 * m) * v)) =
      3 ^ (14 * (m + k)) * v - 17 ∧
    T₁^[8 * m] (3 ^ (14 * k + 2 * (7 * m)) * (2 ^ (8 * m) * v)) =
      3 ^ (14 * (m + k)) * v := by
  constructor
  · rw [shift_center, (change_width 0 (m + k) hv).1]
    simp [center]
  · rw [show 14 * k + 2 * (7 * m) = 14 * (m + k) by omega, mul_left_comm, halve]

/-- The half-width specialization at r = 154n. -/
theorem half_states (n : ℕ) {v : ℕ} (hv : 0 < v) :
    T₁^[396 * n] (center (154 * n) (2 ^ (88 * n) * v)) = 3 ^ (252 * n) * v - 17 ∧
    T₁^[88 * n] (3 ^ (252 * n) * (2 ^ (88 * n) * v)) = 3 ^ (252 * n) * v := by
  have h := paired_states (11 * n) (7 * n) hv
  ring_nf at h ⊢
  exact h

/-- The full-width specialization at r = 154n. -/
theorem full_states (n : ℕ) {v : ℕ} (hv : 0 < v) :
    T₁^[484 * n] (center (154 * n) (2 ^ (176 * n) * v)) = 3 ^ (308 * n) * v - 17 ∧
    T₁^[176 * n] (3 ^ (308 * n) * (2 ^ (176 * n) * v)) = 3 ^ (308 * n) * v := by
  have h := paired_states (22 * n) 0 hv
  ring_nf at h ⊢
  exact h

/-- The earlier deadline on the center continuation is essential. If it
hits on time and the probe misses, there can be no meeting up to that hit. -/
theorem separated_until_hit {x y a b H : ℕ} (hba : b ≤ a)
    (hx : HitsBy x (H - a)) (hb : b ≤ H) (hy : ¬ HitsBy y H) :
    ∃ j ≤ H - a, T₁^[j] x = 1 ∧
      ∀ i ≤ j, T₁^[i] x ≠ T₁^[i] (T₁^[b] y) := by
  obtain ⟨j, hj, hit⟩ := hx
  refine ⟨j, hj, hit, ?_⟩
  intro i hi heq
  apply hy
  refine ⟨b + j, by omega, ?_⟩
  rw [iterate_add', ← Nat.add_sub_of_le hi, iterate_add', ← heq, ← iterate_add',
    Nat.add_sub_of_le hi, hit]

/-- Every win on a divisible base supplies a hit of the smaller continuation
and keeps it disjoint from the larger one up to that hit. -/
theorem win_separates (m k H : ℕ) {v : ℕ} (hv : 0 < v)
    (hq : Qualifies (7 * m) (14 * k) (2 ^ (8 * m) * v) H)
    (hw : HitsBy (center (7 * m + 11 * k) (2 ^ (8 * m) * v)) H) :
    ∃ j ≤ H - 22 * (m + k), T₁^[j] (3 ^ (14 * (m + k)) * v - 17) = 1 ∧
      ∀ i ≤ j, T₁^[i] (3 ^ (14 * (m + k)) * v - 17) ≠
        T₁^[i] (3 ^ (14 * (m + k)) * v) := by
  rw [shift_center, hits_change_width 0 (m + k) H hv] at hw
  obtain ⟨hH, hh⟩ := hw
  simp only [center, mul_zero, pow_zero, one_mul] at hh
  have h := separated_until_hit (b := 8 * m) (by omega) hh (by omega) hq.2.2.1
  rw [(paired_states m k hv).2] at h
  exact h

/-- A synchronous merger above 2 rules out a win at every common deadline.
The common state excludes any earlier hit on the center continuation. -/
theorem no_win_of_merger (m k H t : ℕ) {v : ℕ} (hv : 0 < v)
    (hmerge : T₁^[t] (3 ^ (14 * (m + k)) * v - 17) = T₁^[t] (3 ^ (14 * (m + k)) * v))
    (hhigh : 2 < T₁^[t] (3 ^ (14 * (m + k)) * v)) :
    ¬ (Qualifies (7 * m) (14 * k) (2 ^ (8 * m) * v) H ∧
      HitsBy (center (7 * m + 11 * k) (2 ^ (8 * m) * v)) H) := by
  rintro ⟨hq, hw⟩
  obtain ⟨j, _, hit, hsep⟩ := win_separates m k H hv hq hw
  rcases le_total t j with ht | hj
  · exact hsep t ht hmerge
  · rw [← hmerge] at hhigh
    exact not_hit_before hhigh hj hit

/-- The seven-step words from 113 and 96 each have two odd departures.
All their binary lifts have the same endpoint at this date. -/
theorem merger_113 {w : ℕ} (hw : w % 128 = 113) :
    T₁^[7] w = 8 + 9 * (w / 128) ∧ T₁^[7] (w - 17) = 8 + 9 * (w / 128) ∧
    oddCount w 7 = 2 ∧ oddCount (w - 17) 7 = 2 := by
  have h₁ : T₁^[7] 113 = 8 ∧ oddCount 113 7 = 2 := by decide +kernel
  have h₂ : T₁^[7] 96 = 8 ∧ oddCount 96 7 = 2 := by decide +kernel
  have hw₁ : w = 113 + 2 ^ 7 * (w / 128) := by norm_num; omega
  have hw₂ : w - 17 = 96 + 2 ^ 7 * (w / 128) := by norm_num; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [hw₁, iterate_add_two_pow_mul, h₁.1, h₁.2]
    rfl
  · rw [hw₂, iterate_add_two_pow_mul, h₂.1, h₂.2]
    rfl
  · exact (oddCount_eq_of_modEq (by change w % 128 = 113; exact hw)).trans h₁.2
  · refine (oddCount_eq_of_modEq ?_).trans h₂.2
    change (w - 17) % 128 = 96
    omega

/-- The entire class w = 113 modulo 128 contributes zero wins, independently
of the deadline. The smallest representative already merges above 2. -/
theorem no_win_113 (m k H : ℕ) {v : ℕ} (hw : (3 ^ (14 * (m + k)) * v) % 128 = 113) :
    ¬ (Qualifies (7 * m) (14 * k) (2 ^ (8 * m) * v) H ∧
      HitsBy (center (7 * m + 11 * k) (2 ^ (8 * m) * v)) H) := by
  have hv : 0 < v := Nat.pos_of_ne_zero (fun h => by simp [h] at hw)
  obtain ⟨h₁, h₂, _⟩ := merger_113 hw
  exact no_win_of_merger m k H 7 hv (h₂.trans h₁.symm) (by rw [h₁]; omega)

/-! ## Two nonempty, disjoint examples at the same cutoff -/

private def reached (x : ℕ) : ℕ → Bool
  | 0 => x == 1
  | n + 1 => x == 1 || reached (T₁ x) n

private theorem reached_iff (x H : ℕ) : reached x H = true ↔ HitsBy x H := by
  induction H generalizing x with
  | zero => simp [reached, HitsBy]
  | succ H ih =>
    rw [reached, Bool.or_eq_true, beq_iff_eq, ih]
    constructor
    · rintro (hx | ⟨t, ht, h₁⟩)
      · exact ⟨0, Nat.zero_le _, hx⟩
      · exact ⟨t + 1, Nat.succ_le_succ ht, by rw [Function.iterate_succ_apply, h₁]⟩
    · rintro ⟨_ | t, ht, h₁⟩
      · exact Or.inl h₁
      · rw [Function.iterate_succ_apply] at h₁
        exact Or.inr ⟨t, Nat.le_of_succ_le_succ ht, h₁⟩

/-- A win at the specified width, sampled from the original octave at r = 16. -/
def HasWin16 (s e : ℕ) : Prop :=
  ∃ u : ℕ, 2 ^ 256 ≤ u ∧ u < 2 ^ 257 ∧
    Qualifies s e u 1280 ∧ HitsBy (center 16 u) 1280

set_option maxRecDepth 8000 in
set_option exponentiation.threshold 260 in
/-- The full-width event is nonempty. -/
theorem full_win_sixteen : HasWin16 16 0 := by
  refine ⟨198471430405390684925067977300998124132392630338121084470305922065912447236246,
    by decide, by decide, ?_⟩
  simp only [Qualifies, ← reached_iff]
  decide +kernel

set_option maxRecDepth 8000 in
set_option exponentiation.threshold 260 in
/-- The nearest admissible half-width event is nonempty. -/
theorem half_win_sixteen : HasWin16 5 14 := by
  refine ⟨218611881100735267806855438567170535782447651469865674900949237653070644592600,
    by decide, by decide, ?_⟩
  simp only [Qualifies, ← reached_iff]
  decide +kernel

end Collatz.PeriodEleven
