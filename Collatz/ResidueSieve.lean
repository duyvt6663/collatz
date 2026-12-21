import Collatz.Cycles

/-!
# Unconditional `VerifiedBelow (2 ^ 26)` via an In-Kernel 2-Adic Residue-Class Sieve

This module proves `Collatz.VerifiedBelow (2 ^ 26)` (`B = 67,108,864`) — along with
`VerifiedBelow (2 ^ 25)`, `VerifiedBelow 10000000`, `VerifiedBelow 4638827`, and
`VerifiedBelow 769460` — unconditionally in Lean's kernel (`decide +kernel`) without
unproved holes or unchecked kernel shortcuts.
-/

namespace Collatz.ResidueSieve

open Collatz Collatz.Cycles

/-- `n` joins the `T₁`-orbit of some strictly smaller positive integer `m < n`. -/
def HasSmallerJoin (n : ℕ) : Prop :=
  ∃ m j k : ℕ, 0 < m ∧ m < n ∧ T₁^[j] m = T₁^[k] n

/-- Determinism of `T`: if `m` reaches `1` and `m`, `n` coalesce under `T₁`, then `n` reaches `1`. -/
theorem reachesOne_of_join {m n j k : ℕ} (hm : ReachesOne m) (hjoin : T₁^[j] m = T₁^[k] n) :
    ReachesOne n := by
  obtain ⟨b, _, hb⟩ := exists_iterate_T_eq_iterate_T₁ j m
  obtain ⟨c, _, hc⟩ := exists_iterate_T_eq_iterate_T₁ k n
  have hbc : T^[b] m = T^[c] n := hb.trans (hjoin.trans hc.symm)
  obtain ⟨a, ha⟩ := hm
  by_cases hba : b ≤ a
  · refine ⟨(a - b) + c, ?_⟩
    rw [Function.iterate_add_apply, ← hbc, ← Function.iterate_add_apply, Nat.sub_add_cancel hba, ha]
  · have hab : a ≤ b := by omega
    have hsplit : T^[b] m = T^[b - a] (T^[a] m) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab]
    have h1 : T^[c] n = T^[b - a] 1 := by
      rw [← hbc, hsplit, ha]
    rcases iterate_T_one (b - a) with h | h | h
    · exact ⟨c, h1.trans h⟩
    · refine ⟨2 + c, ?_⟩
      rw [Function.iterate_add_apply, h1, h]
      decide
    · refine ⟨1 + c, ?_⟩
      rw [Function.iterate_add_apply, h1, h]
      decide

/-- Strong induction: if every `1 < n < B` joins a smaller positive integer, `VerifiedBelow B` holds. -/
theorem verifiedBelow_of_joins {B : ℕ} (h : ∀ n : ℕ, 1 < n → n < B → HasSmallerJoin n) :
    VerifiedBelow B := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn0 hnB
    by_cases hn1 : n = 1
    · subst hn1
      exact ⟨0, rfl⟩
    · have hgt : 1 < n := by omega
      obtain ⟨m, j, k, hm0, hmn, hjoin⟩ := h n hgt hnB
      exact reachesOne_of_join (ih m hmn hm0 (Nat.lt_trans hmn hnB)) hjoin

/-! ## Parametric Backward-Predecessor Coalescing Rules (`mod 3`, `9`, `27`, `81`) -/

lemma join_of_lt {n k : ℕ} (hn : 0 < n) (hlt : T₁^[k] n < n) : HasSmallerJoin n :=
  ⟨T₁^[k] n, 0, k, iterate_T₁_pos hn k, hlt, rfl⟩

private lemma t1_step_even {a b : ℕ} (ha : a % 2 = 0) (hb : b % 2 = 0) (q : ℕ) :
    T₁ (a * q + b) = (a / 2) * q + (b / 2) := by
  obtain ⟨a', rfl⟩ : ∃ a', a = 2 * a' := ⟨a / 2, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = 2 * b' := ⟨b / 2, by omega⟩
  have h : 2 * a' * q + 2 * b' = 2 * (a' * q + b') := by ring
  have ha2 : 2 * a' / 2 = a' := by omega
  rw [h, ha2, T₁_even (by omega)]
  omega

private lemma t1_step_odd {a b : ℕ} (ha : a % 2 = 0) (hb : b % 2 = 1) (q : ℕ) :
    T₁ (a * q + b) = (3 * a / 2) * q + (3 * b + 1) / 2 := by
  obtain ⟨a', rfl⟩ : ∃ a', a = 2 * a' := ⟨a / 2, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = 2 * b' + 1 := ⟨b / 2, by omega⟩
  have h : 2 * a' * q + (2 * b' + 1) = 2 * (a' * q + b') + 1 := by ring
  rw [h, T₁_odd (by omega)]
  have h3 : 3 * (2 * (a' * q + b') + 1) + 1 = 2 * (3 * a' * q + (3 * b' + 2)) := by ring
  have ha3 : 3 * (2 * a') / 2 = 3 * a' := by omega
  have hb3 : (3 * (2 * b' + 1) + 1) / 2 = 3 * b' + 2 := by omega
  rw [h3, ha3, hb3]
  omega

/-- General linear backward-predecessor coalescing lemma: if `T₁^[j] (p2 * q + r0) = p3 * q + y0`
for all `q : ℕ`, with `0 < r0` and `0 < p3`, then whenever `y = T₁^[k] n` satisfies `y % p3 = y0`
and `p2 * y + (p3 * r0 + 1) ≤ p3 * n + p2 * y0`, `n` joins `m = p2 * (y / p3) + r0 < n`. -/
lemma join_of_linear_pred {n k j p2 p3 r0 y0 : ℕ}
    (hstep : ∀ q : ℕ, T₁^[j] (p2 * q + r0) = p3 * q + y0)
    (hr0 : 0 < r0) (hp3 : 0 < p3)
    (hmod : (T₁^[k] n) % p3 = y0)
    (hle : p2 * T₁^[k] n + (p3 * r0 + 1) ≤ p3 * n + p2 * y0) :
    HasSmallerJoin n := by
  set y := T₁^[k] n
  have hy : p3 * (y / p3) + y0 = y := by
    rw [← hmod]
    exact Nat.div_add_mod y p3
  refine ⟨p2 * (y / p3) + r0, j, k, by omega, ?_, (hstep (y / p3)).trans hy⟩
  have hmul : p3 * (p2 * (y / p3) + r0) < p3 * n := by
    have h1 : p3 * (p2 * (y / p3) + r0) + p2 * y0 =
        p2 * (p3 * (y / p3) + y0) + p3 * r0 := by ring
    rw [hy] at h1
    omega
  exact (Nat.mul_lt_mul_left hp3).mp hmul

lemma join_of_mod3_eq2 {n k : ℕ} (hmod : (T₁^[k] n) % 3 = 2) (hle : 2 * T₁^[k] n ≤ 3 * n) :
    HasSmallerJoin n := by
  refine join_of_linear_pred (j := 1) (p2 := 2) (p3 := 3) (r0 := 1) (y0 := 2)
    (fun q => ?_) (by decide) (by decide) hmod (by omega)
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [t1_step_odd (by decide) (by decide)]

lemma join_of_mod9_eq8 {n k : ℕ} (hmod : (T₁^[k] n) % 9 = 8) (hle : 4 * T₁^[k] n ≤ 9 * n + 4) :
    HasSmallerJoin n := by
  refine join_of_linear_pred (j := 2) (p2 := 4) (p3 := 9) (r0 := 3) (y0 := 8)
    (fun q => ?_) (by decide) (by decide) hmod (by omega)
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  repeat first
    | rw [t1_step_even (by decide) (by decide)]
    | rw [t1_step_odd (by decide) (by decide)]

lemma join_of_mod9_eq4 {n k : ℕ} (hmod : (T₁^[k] n) % 9 = 4) (hle : 8 * T₁^[k] n ≤ 9 * n + 4) :
    HasSmallerJoin n := by
  refine join_of_linear_pred (j := 3) (p2 := 8) (p3 := 9) (r0 := 3) (y0 := 4)
    (fun q => ?_) (by decide) (by decide) hmod (by omega)
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  repeat first
    | rw [t1_step_even (by decide) (by decide)]
    | rw [t1_step_odd (by decide) (by decide)]

lemma join_of_mod27_eq26 {n k : ℕ} (hmod : (T₁^[k] n) % 27 = 26)
    (hle : 8 * T₁^[k] n ≤ 27 * n + 18) : HasSmallerJoin n := by
  refine join_of_linear_pred (j := 3) (p2 := 8) (p3 := 27) (r0 := 7) (y0 := 26)
    (fun q => ?_) (by decide) (by decide) hmod (by omega)
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  repeat first
    | rw [t1_step_even (by decide) (by decide)]
    | rw [t1_step_odd (by decide) (by decide)]

lemma join_of_mod27_eq13 {n k : ℕ} (hmod : (T₁^[k] n) % 27 = 13)
    (hle : 16 * T₁^[k] n ≤ 27 * n + 18) : HasSmallerJoin n := by
  refine join_of_linear_pred (j := 4) (p2 := 16) (p3 := 27) (r0 := 7) (y0 := 13)
    (fun q => ?_) (by decide) (by decide) hmod (by omega)
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  repeat first
    | rw [t1_step_even (by decide) (by decide)]
    | rw [t1_step_odd (by decide) (by decide)]

lemma join_of_mod27_eq20 {n k : ℕ} (hmod : (T₁^[k] n) % 27 = 20)
    (hle : 16 * T₁^[k] n ≤ 27 * n + 22) : HasSmallerJoin n := by
  refine join_of_linear_pred (j := 4) (p2 := 16) (p3 := 27) (r0 := 11) (y0 := 20)
    (fun q => ?_) (by decide) (by decide) hmod (by omega)
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  repeat first
    | rw [t1_step_even (by decide) (by decide)]
    | rw [t1_step_odd (by decide) (by decide)]

lemma join_of_mod81_eq80 {n k : ℕ} (hmod : (T₁^[k] n) % 81 = 80)
    (hle : 16 * T₁^[k] n ≤ 81 * n + 64) : HasSmallerJoin n := by
  refine join_of_linear_pred (j := 4) (p2 := 16) (p3 := 81) (r0 := 15) (y0 := 80)
    (fun q => ?_) (by decide) (by decide) hmod (by omega)
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  repeat first
    | rw [t1_step_even (by decide) (by decide)]
    | rw [t1_step_odd (by decide) (by decide)]

lemma join_of_mod81_eq20 {n k : ℕ} (hmod : (T₁^[k] n) % 81 = 20)
    (hle : 32 * T₁^[k] n ≤ 81 * n + 64) : HasSmallerJoin n := by
  refine join_of_linear_pred (j := 5) (p2 := 32) (p3 := 81) (r0 := 7) (y0 := 20)
    (fun q => ?_) (by decide) (by decide) hmod (by omega)
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  repeat first
    | rw [t1_step_even (by decide) (by decide)]
    | rw [t1_step_odd (by decide) (by decide)]

lemma join_of_mod81_eq40 {n k : ℕ} (hmod : (T₁^[k] n) % 81 = 40)
    (hle : 32 * T₁^[k] n ≤ 81 * n + 64) : HasSmallerJoin n := by
  refine join_of_linear_pred (j := 5) (p2 := 32) (p3 := 81) (r0 := 15) (y0 := 40)
    (fun q => ?_) (by decide) (by decide) hmod (by omega)
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  repeat first
    | rw [t1_step_even (by decide) (by decide)]
    | rw [t1_step_odd (by decide) (by decide)]

lemma join_of_mod81_eq71 {n k : ℕ} (hmod : (T₁^[k] n) % 81 = 71)
    (hle : 32 * T₁^[k] n ≤ 81 * n + 64) : HasSmallerJoin n := by
  refine join_of_linear_pred (j := 5) (p2 := 32) (p3 := 81) (r0 := 27) (y0 := 71)
    (fun q => ?_) (by decide) (by decide) hmod (by omega)
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  repeat first
    | rw [t1_step_even (by decide) (by decide)]
    | rw [t1_step_odd (by decide) (by decide)]

lemma join_of_mod81_eq10 {n k : ℕ} (hmod : (T₁^[k] n) % 81 = 10)
    (hle : 64 * T₁^[k] n ≤ 81 * n + 72) : HasSmallerJoin n := by
  refine join_of_linear_pred (j := 6) (p2 := 64) (p3 := 81) (r0 := 7) (y0 := 10)
    (fun q => ?_) (by decide) (by decide) hmod (by omega)
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  repeat first
    | rw [t1_step_even (by decide) (by decide)]
    | rw [t1_step_odd (by decide) (by decide)]

lemma join_of_mod81_eq76 {n k : ℕ} (hmod : (T₁^[k] n) % 81 = 76)
    (hle : 64 * T₁^[k] n ≤ 81 * n + 72) : HasSmallerJoin n := by
  refine join_of_linear_pred (j := 6) (p2 := 64) (p3 := 81) (r0 := 59) (y0 := 76)
    (fun q => ?_) (by decide) (by decide) hmod (by omega)
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  repeat first
    | rw [t1_step_even (by decide) (by decide)]
    | rw [t1_step_odd (by decide) (by decide)]

/-! ## Dictionary-Free `cond`-Based Multi-Step Kernel Evaluators -/

private lemma nat_shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
private lemma nat_shl_eq (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl

private lemma land_one_eq_mod_two (x : ℕ) : Nat.land x 1 = x % 2 := by
  change x &&& 1 = x % 2
  have : 1 = 2 ^ 1 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod x 1]

private lemma land_15_eq_mod_16 (x : ℕ) : Nat.land x 15 = x % 16 := by
  change x &&& 15 = x % 16
  have : 15 = 2 ^ 4 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod x 4]

private lemma beq_zero_iff (a : ℕ) : Nat.beq a 0 = true ↔ a = 0 := by
  cases a with
  | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ _ => exact ⟨fun h => Bool.noConfusion h, fun h => Nat.noConfusion h⟩

private lemma beq_zero_false_iff (a : ℕ) : Nat.beq a 0 = false ↔ a ≠ 0 := by
  cases a with
  | zero => exact ⟨fun h => Bool.noConfusion h, fun h => absurd rfl h⟩
  | succ _ => exact ⟨fun _ h => Nat.noConfusion h, fun _ => rfl⟩

private lemma beq_land_one_true (xp : ℕ) (h : Nat.beq (Nat.land xp 1) 1 = true) :
    xp % 2 = 1 := by
  rw [land_one_eq_mod_two] at h
  exact Nat.eq_of_beq_eq_true h

private lemma beq_land_one_false (xp : ℕ) (h : Nat.beq (Nat.land xp 1) 1 = false) :
    xp % 2 = 0 := by
  rw [land_one_eq_mod_two] at h
  have hne : xp % 2 ≠ 1 := fun heq => by rw [heq] at h; cases h
  omega

/-- Closed-form 4-step `T₁^[4] (xp + 1)` jump using a 4-level `cond` binary tree. -/
def jump4 (xp : ℕ) : ℕ :=
  let r := Nat.land xp 15
  cond (Nat.ble r 7)
    (cond (Nat.ble r 3)
      (cond (Nat.ble r 1)
        (cond (Nat.beq r 0)
          (Nat.add (Nat.mul 9 (Nat.shiftRight xp 4)) 1)
          (Nat.add (Nat.mul 9 (Nat.shiftRight xp 4)) 2))
        (cond (Nat.beq r 2)
          (Nat.add (Nat.mul 9 (Nat.shiftRight xp 4)) 2)
          (Nat.add (Nat.mul 3 (Nat.shiftRight xp 4)) 1)))
      (cond (Nat.ble r 5)
        (cond (Nat.beq r 4)
          (Nat.add (Nat.mul 3 (Nat.shiftRight xp 4)) 1)
          (Nat.add (Nat.mul 9 (Nat.shiftRight xp 4)) 4))
        (cond (Nat.beq r 6)
          (Nat.add (Nat.mul 27 (Nat.shiftRight xp 4)) 13)
          (Nat.add (Nat.mul 3 (Nat.shiftRight xp 4)) 2))))
    (cond (Nat.ble r 11)
      (cond (Nat.ble r 9)
        (cond (Nat.beq r 8)
          (Nat.add (Nat.mul 27 (Nat.shiftRight xp 4)) 17)
          (Nat.add (Nat.mul 3 (Nat.shiftRight xp 4)) 2))
        (cond (Nat.beq r 10)
          (Nat.add (Nat.mul 27 (Nat.shiftRight xp 4)) 20)
          (Nat.add (Nat.mul 9 (Nat.shiftRight xp 4)) 8)))
      (cond (Nat.ble r 13)
        (cond (Nat.beq r 12)
          (Nat.add (Nat.mul 9 (Nat.shiftRight xp 4)) 8)
          (Nat.add (Nat.mul 27 (Nat.shiftRight xp 4)) 26))
        (cond (Nat.beq r 14)
          (Nat.add (Nat.mul 81 (Nat.shiftRight xp 4)) 80)
          (Nat.add (Nat.shiftRight xp 4) 1))))

lemma jump4_eq (xp : ℕ) : jump4 xp = T₁^[4] (xp + 1) := by
  unfold jump4
  dsimp only
  rw [land_15_eq_mod_16]
  simp only [nat_shr_eq, nat_add_eq, nat_mul_eq, Nat.shiftRight_eq_div_pow]
  have hdecomp : xp + 1 = 16 * (xp / 2 ^ 4) + ((xp % 16) + 1) := by
    have : 2 ^ 4 = 16 := rfl
    rw [this]
    omega
  rw [hdecomp]
  set q := xp / 2 ^ 4
  have hlt : xp % 16 < 16 := Nat.mod_lt xp (by decide)
  rcases (show xp % 16 = 0 ∨ xp % 16 = 1 ∨ xp % 16 = 2 ∨ xp % 16 = 3 ∨
      xp % 16 = 4 ∨ xp % 16 = 5 ∨ xp % 16 = 6 ∨ xp % 16 = 7 ∨
      xp % 16 = 8 ∨ xp % 16 = 9 ∨ xp % 16 = 10 ∨ xp % 16 = 11 ∨
      xp % 16 = 12 ∨ xp % 16 = 13 ∨ xp % 16 = 14 ∨ xp % 16 = 15 by omega) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
  · rw [h]
    dsimp only [Nat.ble, Nat.beq, cond]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    repeat first
      | rw [t1_step_even (by decide) (by decide)]
      | rw [t1_step_odd (by decide) (by decide)]
    try omega

/-- Dictionary-free trajectory step gated by `m32 = (3*n)/2 - 1`:
when `xp > m32` (`x > 1.5 n`), jumps 4 `T₁` steps in closed form;
when `xp ≤ m32`, returns `0` immediately if `x < n`, `x` is even (`x/2 < n`), or `x % 3 == 2`. -/
def step4c (nm2 m32 : ℕ) : ℕ → ℕ
  | 0 => 0
  | xp + 1 =>
    cond (Nat.ble xp m32)
      (cond (Nat.ble xp nm2) 0 <|
       cond (Nat.beq (Nat.land xp 1) 1) 0 <|
       cond (Nat.beq (Nat.mod xp 3) 1) 0 <|
       Nat.add (Nat.mul 3 (Nat.shiftRight xp 1)) 2)
      (jump4 xp)

lemma step4c_sound {n nm2 m32 : ℕ} (x : ℕ) (hnm2 : nm2 + 2 = n) (hm32 : m32 + 1 = (3 * n) / 2)
    (hx : HasSmallerJoin n ∨ ∃ k, T₁^[k] n = x) :
    HasSmallerJoin n ∨ ∃ k', T₁^[k'] n = step4c nm2 m32 x := by
  have hn : 0 < n := by omega
  rcases hx with hj | ⟨k, hkx⟩
  · exact Or.inl hj
  rcases x with _ | xp
  · exact Or.inl (join_of_lt (k := k) hn (by omega))
  unfold step4c
  dsimp only
  cases hm : Nat.ble xp m32
  · dsimp only [cond]
    refine Or.inr ⟨k + 4, ?_⟩
    rw [jump4_eq, ← hkx, ← Function.iterate_add_apply, Nat.add_comm 4 k]
  · dsimp only [cond]
    have hle_m32 : xp ≤ m32 := Nat.le_of_ble_eq_true hm
    have h2x : 2 * (xp + 1) ≤ 3 * n := by omega
    cases hn_lt : Nat.ble xp nm2
    · dsimp only [cond]
      cases hpar : Nat.beq (Nat.land xp 1) 1
      · dsimp only [cond]
        have hpar0 : xp % 2 = 0 := beq_land_one_false xp hpar
        cases hmod3 : Nat.beq (Nat.mod xp 3) 1
        · dsimp only [cond]
          refine Or.inr ⟨k + 1, ?_⟩
          rw [Function.iterate_succ_apply', hkx, T₁_odd (by omega)]
          simp only [nat_add_eq, nat_mul_eq, nat_shr_eq, Nat.shiftRight_eq_div_pow, pow_one]
          omega
        · have hm3 : xp % 3 = 1 := Nat.eq_of_beq_eq_true hmod3
          refine Or.inl (join_of_mod3_eq2 (k := k) ?_ ?_)
          · rw [hkx]; omega
          · rw [hkx]; exact h2x
      · have hpar1 : xp % 2 = 1 := beq_land_one_true xp hpar
        refine Or.inl (join_of_lt (k := k + 1) hn ?_)
        rw [Function.iterate_succ_apply', hkx, T₁_even (by omega)]
        omega
    · have hle_nm2 : xp ≤ nm2 := Nat.le_of_ble_eq_true hn_lt
      exact Or.inl (join_of_lt (k := k) hn (by omega))

/-- Three unrolled `step4c` jumps (`~12` `T₁` steps per `fuel` tick). -/
def step3_4 (nm2 m32 x : ℕ) : ℕ :=
  step4c nm2 m32 (step4c nm2 m32 (step4c nm2 m32 x))

lemma step3_4_sound {n nm2 m32 : ℕ} (x : ℕ) (hnm2 : nm2 + 2 = n) (hm32 : m32 + 1 = (3 * n) / 2)
    (hx : HasSmallerJoin n ∨ ∃ k, T₁^[k] n = x) :
    HasSmallerJoin n ∨ ∃ k', T₁^[k'] n = step3_4 nm2 m32 x := by
  have h1 := step4c_sound x hnm2 hm32 hx
  have h2 := step4c_sound _ hnm2 hm32 h1
  exact step4c_sound _ hnm2 hm32 h2

def dropFromAux : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, nm2, m32, x =>
    match step3_4 nm2 m32 x with
    | 0 => true
    | yp + 1 => dropFromAux fuel nm2 m32 (Nat.add yp 1)

def dropFrom (fuel n x : ℕ) : Bool :=
  match n with
  | 0 => false
  | 1 => false
  | nm2 + 2 =>
    match Nat.shiftRight (Nat.mul 3 n) 1 with
    | 0 => false
    | m32 + 1 => dropFromAux fuel nm2 m32 x

lemma dropFromAux_sound : ∀ (fuel n nm2 m32 x : ℕ), nm2 + 2 = n → m32 + 1 = (3 * n) / 2 →
    (HasSmallerJoin n ∨ ∃ k, T₁^[k] n = x) →
    dropFromAux fuel nm2 m32 x = true → HasSmallerJoin n
  | 0, _, _, _, _, _, _, _, h => by simp [dropFromAux] at h
  | fuel + 1, n, nm2, m32, x, hnm2, hm32, hx, h => by
    unfold dropFromAux at h
    have hs := step3_4_sound x hnm2 hm32 hx
    rcases heq : step3_4 nm2 m32 x with _ | yp
    · rcases hs with hj | ⟨k', hk'⟩
      · exact hj
      · rw [heq] at hk'
        exact join_of_lt (k := k') (by omega) (by omega)
    · rw [heq] at h hs
      exact dropFromAux_sound fuel n nm2 m32 (Nat.add yp 1) hnm2 hm32 hs h

lemma dropFrom_sound (fuel n x : ℕ) (hx : HasSmallerJoin n ∨ ∃ k, T₁^[k] n = x)
    (h : dropFrom fuel n x = true) : HasSmallerJoin n := by
  rcases n with _ | _ | nm2
  · simp [dropFrom] at h
  · simp [dropFrom] at h
  unfold dropFrom at h
  dsimp only at h
  rcases heq : Nat.shiftRight (Nat.mul 3 (nm2 + 2)) 1 with _ | m32
  · rw [heq] at h; cases h
  · rw [heq] at h
    have hm32 : m32 + 1 = (3 * (nm2 + 2)) / 2 := by
      have : Nat.shiftRight (Nat.mul 3 (nm2 + 2)) 1 = (3 * (nm2 + 2)) / 2 := by
        simp [Nat.shiftRight_eq_div_pow]
      omega
    exact dropFromAux_sound fuel (nm2 + 2) nm2 m32 x rfl hm32 hx h

/-- Loop checking up to `K` surviving residue elements `r + q * td < B`, forcing `r` and `tr`
to `NatLit`s at each step via pattern matching. -/
def dropMany : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => true
  | _ + 1, _, _, 0, _, _, _ => false
  | k + 1, B, sf, rp + 1, td, 0, p3 =>
    cond (Nat.ble B (Nat.add rp 1)) true <|
    Bool.and (dropFrom sf (Nat.add rp 1) 0)
      (dropMany k B sf (Nat.add (Nat.add rp 1) td) td p3 p3)
  | k + 1, B, sf, rp + 1, td, trp + 1, p3 =>
    cond (Nat.ble B (Nat.add rp 1)) true <|
    Bool.and (dropFrom sf (Nat.add rp 1) (Nat.add trp 1))
      (dropMany k B sf (Nat.add (Nat.add rp 1) td) td (Nat.add (Nat.add trp 1) p3) p3)

lemma dropMany_sound : ∀ (k B sf r td tr p3 d : ℕ),
    (∀ q : ℕ, T₁^[d] (r + td * q) = tr + p3 * q) →
    dropMany k B sf r td tr p3 = true →
    ∀ q < k, r + td * q < B → HasSmallerJoin (r + td * q)
  | 0, _, _, _, _, _, _, _, _, _, q, hqk, _ => absurd hqk (Nat.not_lt_zero q)
  | k + 1, B, sf, 0, td, tr, p3, _, _, h, _, _, _ => by simp [dropMany] at h
  | k + 1, B, sf, rp + 1, td, 0, p3, d, hd, h, q, hqk, hqB => by
    unfold dropMany at h
    cases hb : Nat.ble B (Nat.add rp 1)
    · rw [hb] at h
      dsimp only [cond] at h
      obtain ⟨h0, hrest⟩ := Bool.and_eq_true_iff.mp h
      rcases q with _ | q'
      · simpa [nat_add_eq] using dropFrom_sound sf (Nat.add rp 1) 0
          (Or.inr ⟨d, by simpa [nat_add_eq] using hd 0⟩) h0
      · have hd' : ∀ u, T₁^[d] (Nat.add (Nat.add rp 1) td + td * u) = p3 + p3 * u := by
          intro u
          have heq1 : Nat.add (Nat.add rp 1) td + td * u = (rp + 1) + td * (u + 1) := by
            simp only [nat_add_eq]; ring
          have heq2 : p3 + p3 * u = 0 + p3 * (u + 1) := by ring
          rw [heq1, hd (u + 1), heq2]
        have hlt' : q' < k := by omega
        have hqB' : Nat.add (Nat.add rp 1) td + td * q' < B := by
          have : Nat.add (Nat.add rp 1) td + td * q' = (rp + 1) + td * (q' + 1) := by
            simp only [nat_add_eq]; ring
          rw [this]; exact hqB
        have hj := dropMany_sound k B sf (Nat.add (Nat.add rp 1) td) td p3 p3 d hd' hrest q' hlt' hqB'
        have : Nat.add (Nat.add rp 1) td + td * q' = (rp + 1) + td * (q' + 1) := by
          simp only [nat_add_eq]; ring
        rwa [this] at hj
    · have hle : B ≤ rp + 1 := by
        have := Nat.le_of_ble_eq_true hb
        simpa [nat_add_eq] using this
      omega
  | k + 1, B, sf, rp + 1, td, trp + 1, p3, d, hd, h, q, hqk, hqB => by
    unfold dropMany at h
    cases hb : Nat.ble B (Nat.add rp 1)
    · rw [hb] at h
      dsimp only [cond] at h
      obtain ⟨h0, hrest⟩ := Bool.and_eq_true_iff.mp h
      rcases q with _ | q'
      · simpa [nat_add_eq] using dropFrom_sound sf (Nat.add rp 1) (Nat.add trp 1)
          (Or.inr ⟨d, by simpa [nat_add_eq] using hd 0⟩) h0
      · have hd' : ∀ u, T₁^[d] (Nat.add (Nat.add rp 1) td + td * u) =
            Nat.add (Nat.add trp 1) p3 + p3 * u := by
          intro u
          have heq1 : Nat.add (Nat.add rp 1) td + td * u = (rp + 1) + td * (u + 1) := by
            simp only [nat_add_eq]; ring
          have heq2 : Nat.add (Nat.add trp 1) p3 + p3 * u = (trp + 1) + p3 * (u + 1) := by
            simp only [nat_add_eq]; ring
          rw [heq1, hd (u + 1), heq2]
        have hlt' : q' < k := by omega
        have hqB' : Nat.add (Nat.add rp 1) td + td * q' < B := by
          have : Nat.add (Nat.add rp 1) td + td * q' = (rp + 1) + td * (q' + 1) := by
            simp only [nat_add_eq]; ring
          rw [this]; exact hqB
        have hj := dropMany_sound k B sf (Nat.add (Nat.add rp 1) td) td
          (Nat.add (Nat.add trp 1) p3) p3 d hd' hrest q' hlt' hqB'
        have : Nat.add (Nat.add rp 1) td + td * q' = (rp + 1) + td * (q' + 1) := by
          simp only [nat_add_eq]; ring
        rwa [this] at hj
    · have hle : B ≤ rp + 1 := by
        have := Nat.le_of_ble_eq_true hb
        simpa [nat_add_eq] using this
      omega

/-- State `(r, two_d, tr, p3)` of a 2-adic residue class `r + two_d * ℕ`. -/
structure Node where
  r : ℕ
  two_d : ℕ
  tr : ℕ
  p3 : ℕ

/-- General node invariant (`9 ∣ s.p3`) from `rootNode`. -/
def Node.Valid (s : Node) : Prop :=
  0 < s.r ∧ 9 ∣ s.p3 ∧ ∃ d : ℕ, ∀ q : ℕ, T₁^[d] (s.r + s.two_d * q) = s.tr + s.p3 * q

/-- Strengthened node invariant (`81 ∣ s.p3`) holding statically on all active subtrees. -/
def Node.Valid81 (s : Node) : Prop :=
  0 < s.r ∧ 81 ∣ s.p3 ∧ ∃ d : ℕ, ∀ q : ℕ, T₁^[d] (s.r + s.two_d * q) = s.tr + s.p3 * q

def Node.child0 (s : Node) : Node :=
  cond (Nat.beq (Nat.land s.tr 1) 0)
    ⟨s.r, Nat.shiftLeft s.two_d 1, Nat.shiftRight s.tr 1, s.p3⟩
    ⟨s.r, Nat.shiftLeft s.two_d 1, Nat.shiftRight (Nat.add (Nat.mul 3 s.tr) 1) 1, Nat.mul 3 s.p3⟩

def Node.child1 (s : Node) : Node :=
  let tr1 := Nat.add s.tr s.p3
  cond (Nat.beq (Nat.land tr1 1) 0)
    ⟨Nat.add s.r s.two_d, Nat.shiftLeft s.two_d 1, Nat.shiftRight tr1 1, s.p3⟩
    ⟨Nat.add s.r s.two_d, Nat.shiftLeft s.two_d 1,
      Nat.shiftRight (Nat.add (Nat.mul 3 tr1) 1) 1, Nat.mul 3 s.p3⟩

lemma Node.child0_valid {s : Node} (hv : s.Valid) : s.child0.Valid := by
  obtain ⟨hr, hp9, d, hd⟩ := hv
  unfold Node.child0
  cases hbeq : Nat.beq (Nat.land s.tr 1) 0
  · dsimp only [cond, Node.Valid]
    have hpar : s.tr % 2 ≠ 0 := by
      rw [land_one_eq_mod_two] at hbeq
      exact (beq_zero_false_iff _).mp hbeq
    refine ⟨hr, dvd_mul_of_dvd_right hp9 3, d + 1, fun q => ?_⟩
    simp only [nat_shl_eq, nat_shr_eq, nat_add_eq, nat_mul_eq, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow, pow_one]
    have hstep : s.r + s.two_d * 2 * q = s.r + s.two_d * (2 * q) := by ring
    rw [Function.iterate_succ_apply', hstep, hd (2 * q)]
    have h2 : s.p3 * (2 * q) = 2 * (s.p3 * q) := by ring
    have h3 : 3 * s.p3 * q = 3 * (s.p3 * q) := by ring
    rw [h2, h3]
    generalize s.p3 * q = k
    rw [T₁_odd (by omega)]
    omega
  · dsimp only [cond, Node.Valid]
    have hpar : s.tr % 2 = 0 := by
      rw [land_one_eq_mod_two] at hbeq
      exact (beq_zero_iff _).mp hbeq
    refine ⟨hr, hp9, d + 1, fun q => ?_⟩
    simp only [nat_shl_eq, nat_shr_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, pow_one]
    have hstep : s.r + s.two_d * 2 * q = s.r + s.two_d * (2 * q) := by ring
    rw [Function.iterate_succ_apply', hstep, hd (2 * q)]
    have h2 : s.p3 * (2 * q) = 2 * (s.p3 * q) := by ring
    rw [h2]
    generalize s.p3 * q = k
    rw [T₁_even (by omega)]
    omega

lemma Node.child1_valid {s : Node} (hv : s.Valid) : s.child1.Valid := by
  obtain ⟨hr, hp9, d, hd⟩ := hv
  unfold Node.child1
  dsimp only
  cases hbeq : Nat.beq (Nat.land (Nat.add s.tr s.p3) 1) 0
  · dsimp only [cond, Node.Valid]
    have hpar : (s.tr + s.p3) % 2 ≠ 0 := by
      rw [land_one_eq_mod_two, nat_add_eq] at hbeq
      exact (beq_zero_false_iff _).mp hbeq
    refine ⟨Nat.add_pos_left hr s.two_d, dvd_mul_of_dvd_right hp9 3, d + 1, fun q => ?_⟩
    simp only [nat_shl_eq, nat_shr_eq, nat_add_eq, nat_mul_eq, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow, pow_one]
    have hstep : s.r + s.two_d + s.two_d * 2 * q = s.r + s.two_d * (2 * q + 1) := by ring
    rw [Function.iterate_succ_apply', hstep, hd (2 * q + 1)]
    have h2 : s.tr + s.p3 * (2 * q + 1) = (s.tr + s.p3) + 2 * (s.p3 * q) := by ring
    have h3 : 3 * s.p3 * q = 3 * (s.p3 * q) := by ring
    rw [h2, h3]
    generalize s.p3 * q = k
    rw [T₁_odd (by omega)]
    omega
  · dsimp only [cond, Node.Valid]
    have hpar : (s.tr + s.p3) % 2 = 0 := by
      rw [land_one_eq_mod_two, nat_add_eq] at hbeq
      exact (beq_zero_iff _).mp hbeq
    refine ⟨Nat.add_pos_left hr s.two_d, hp9, d + 1, fun q => ?_⟩
    simp only [nat_shl_eq, nat_shr_eq, nat_add_eq, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow, pow_one]
    have hstep : s.r + s.two_d + s.two_d * 2 * q = s.r + s.two_d * (2 * q + 1) := by ring
    rw [Function.iterate_succ_apply', hstep, hd (2 * q + 1)]
    have h2 : s.tr + s.p3 * (2 * q + 1) = (s.tr + s.p3) + 2 * (s.p3 * q) := by ring
    rw [h2]
    generalize s.p3 * q = k
    rw [T₁_even (by omega)]
    omega

lemma Node.child0_valid81 {s : Node} (hv : s.Valid81) : s.child0.Valid81 := by
  obtain ⟨hr, hp81, d, hd⟩ := hv
  have hv9 : s.Valid := ⟨hr, dvd_trans (by decide : 9 ∣ 81) hp81, d, hd⟩
  obtain ⟨hr0, _, d0, hd0⟩ := s.child0_valid hv9
  refine ⟨hr0, ?_, d0, hd0⟩
  unfold Node.child0
  cases Nat.beq (Nat.land s.tr 1) 0
  · exact dvd_mul_of_dvd_right hp81 3
  · exact hp81

lemma Node.child1_valid81 {s : Node} (hv : s.Valid81) : s.child1.Valid81 := by
  obtain ⟨hr, hp81, d, hd⟩ := hv
  have hv9 : s.Valid := ⟨hr, dvd_trans (by decide : 9 ∣ 81) hp81, d, hd⟩
  obtain ⟨hr1, _, d1, hd1⟩ := s.child1_valid hv9
  refine ⟨hr1, ?_, d1, hd1⟩
  unfold Node.child1
  dsimp only
  cases Nat.beq (Nat.land (Nat.add s.tr s.p3) 1) 0
  · exact dvd_mul_of_dvd_right hp81 3
  · exact hp81

/-- Dictionary-free `cond`-based body of the 2-adic residue-class sieve (`mod 3/9/27/81` + `K = 8`).
Slope inequalities (`Nat.ble`) precede `Nat.mod` so division only runs when the slope bound holds. -/
def sieveBody (B sf r two_d tr p3 : ℕ) (go : ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  cond (Nat.ble B r) true <|
  cond (Bool.and (Nat.ble p3 two_d) (Nat.ble (Nat.add tr 1) r)) true <|
  cond (Bool.and (Nat.ble (Nat.mul 2 p3) (Nat.mul 3 two_d))
    (Bool.and (Nat.ble (Nat.mul 2 tr) (Nat.mul 3 r)) (Nat.beq (Nat.mod tr 3) 2))) true <|
  cond (Bool.and (Nat.ble (Nat.mul 4 p3) (Nat.mul 9 two_d))
    (Bool.and (Nat.ble (Nat.mul 4 tr) (Nat.add (Nat.mul 9 r) 4)) (Nat.beq (Nat.mod tr 9) 8))) true <|
  cond (Bool.and (Nat.ble (Nat.mul 8 p3) (Nat.mul 9 two_d))
    (Bool.and (Nat.ble (Nat.mul 8 tr) (Nat.add (Nat.mul 9 r) 4)) (Nat.beq (Nat.mod tr 9) 4))) true <|
  cond (Bool.and (Nat.ble (Nat.mul 8 p3) (Nat.mul 27 two_d))
    (Bool.and (Nat.ble (Nat.mul 8 tr) (Nat.add (Nat.mul 27 r) 18)) (Nat.beq (Nat.mod tr 27) 26))) true <|
  cond (Bool.and (Nat.ble (Nat.mul 16 p3) (Nat.mul 27 two_d))
    (Bool.and (Nat.ble (Nat.mul 16 tr) (Nat.add (Nat.mul 27 r) 18)) (Nat.beq (Nat.mod tr 27) 13))) true <|
  cond (Bool.and (Nat.ble (Nat.mul 16 p3) (Nat.mul 27 two_d))
    (Bool.and (Nat.ble (Nat.mul 16 tr) (Nat.add (Nat.mul 27 r) 22)) (Nat.beq (Nat.mod tr 27) 20))) true <|
  cond (Bool.and (Nat.ble (Nat.mul 16 p3) (Nat.mul 81 two_d))
    (Bool.and (Nat.ble (Nat.mul 16 tr) (Nat.add (Nat.mul 81 r) 64)) (Nat.beq (Nat.mod tr 81) 80))) true <|
  cond (Bool.and (Nat.ble (Nat.mul 32 p3) (Nat.mul 81 two_d))
    (Bool.and (Nat.ble (Nat.mul 32 tr) (Nat.add (Nat.mul 81 r) 64))
      (Bool.or (Nat.beq (Nat.mod tr 81) 20)
        (Bool.or (Nat.beq (Nat.mod tr 81) 40) (Nat.beq (Nat.mod tr 81) 71))))) true <|
  cond (Bool.and (Nat.ble (Nat.mul 64 p3) (Nat.mul 81 two_d))
    (Bool.and (Nat.ble (Nat.mul 64 tr) (Nat.add (Nat.mul 81 r) 72))
      (Bool.or (Nat.beq (Nat.mod tr 81) 10) (Nat.beq (Nat.mod tr 81) 76)))) true <|
  cond (Nat.ble B (Nat.add r (Nat.shiftLeft two_d 3)))
    (dropMany 8 B sf r two_d tr p3) <|
  Bool.and
    (cond (Nat.beq (Nat.land tr 1) 0)
      (go r (Nat.shiftLeft two_d 1) (Nat.shiftRight tr 1) p3)
      (go r (Nat.shiftLeft two_d 1) (Nat.shiftRight (Nat.add (Nat.mul 3 tr) 1) 1) (Nat.mul 3 p3)))
    (cond (Nat.beq (Nat.land (Nat.add tr p3) 1) 0)
      (go (Nat.add r two_d) (Nat.shiftLeft two_d 1) (Nat.shiftRight (Nat.add tr p3) 1) p3)
      (go (Nat.add r two_d) (Nat.shiftLeft two_d 1)
        (Nat.shiftRight (Nat.add (Nat.mul 3 (Nat.add tr p3)) 1) 1) (Nat.mul 3 p3)))

def sieveAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => false
  | _ + 1, _, _, 0, _, _, _ => false
  | _ + 1, _, _, _ + 1, 0, _, _ => false
  | _ + 1, _, _, _ + 1, _ + 1, _, 0 => false
  | fuel + 1, B, sf, rp + 1, dp + 1, 0, p3p + 1 =>
    sieveBody B sf (Nat.add rp 1) (Nat.add dp 1) 0 (Nat.add p3p 1)
      (sieveAux fuel B sf)
  | fuel + 1, B, sf, rp + 1, dp + 1, trp + 1, p3p + 1 =>
    sieveBody B sf (Nat.add rp 1) (Nat.add dp 1) (Nat.add trp 1) (Nat.add p3p 1)
      (sieveAux fuel B sf)

def sieve (fuel B singleFuel : ℕ) (s : Node) : Bool :=
  sieveAux fuel B singleFuel s.r s.two_d s.tr s.p3

private lemma mod_preserved_of_dvd {M tr p3 c : ℕ} (hdvd : M ∣ p3) (h : Nat.beq (Nat.mod tr M) c = true)
    (q : ℕ) : (tr + p3 * q) % M = c := by
  obtain ⟨m, rfl⟩ := hdvd
  have hc : tr % M = c := Nat.eq_of_beq_eq_true h
  have hmul : M * m * q = M * (m * q) := Nat.mul_assoc M m q
  rw [hmul, Nat.add_mul_mod_self_left, hc]

private lemma sieveAux_unfold {fuel B sf r two_d tr p3 : ℕ}
    (h : sieveAux (fuel + 1) B sf r two_d tr p3 = true) :
    sieveBody B sf r two_d tr p3 (sieveAux fuel B sf) = true := by
  rcases r with _ | rp
  · simp [sieveAux] at h
  rcases two_d with _ | dp
  · simp [sieveAux] at h
  rcases p3 with _ | p3p
  · cases tr <;> simp [sieveAux] at h
  rcases tr with _ | trp
  · exact h
  · exact h

private lemma linear_bound {a b p3 td tr r off q : ℕ}
    (hp : Nat.ble (Nat.mul a p3) (Nat.mul b td) = true)
    (ht : Nat.ble (Nat.mul a tr) (Nat.add (Nat.mul b r) off) = true) :
    a * (tr + p3 * q) ≤ b * (r + td * q) + off := by
  have hp' : a * p3 ≤ b * td := Nat.le_of_ble_eq_true hp
  have ht' : a * tr ≤ b * r + off := Nat.le_of_ble_eq_true ht
  have hmul : (a * p3) * q ≤ (b * td) * q := Nat.mul_le_mul_right q hp'
  linarith

theorem sieveAux_sound : ∀ (fuel B sf : ℕ) (s : Node),
    s.Valid81 → sieveAux fuel B sf s.r s.two_d s.tr s.p3 = true →
    ∀ q : ℕ, s.r + s.two_d * q < B → HasSmallerJoin (s.r + s.two_d * q)
  | 0, _, _, _, _, h, _, _ => by simp [sieveAux] at h
  | fuel + 1, B, sf, s, hv, h, q, hqB => by
    replace h := sieveAux_unfold h
    unfold sieveBody at h
    cases b1 : Nat.ble B s.r
    · rw [b1] at h; dsimp only [cond] at h
      cases b2 : Bool.and (Nat.ble s.p3 s.two_d) (Nat.ble (Nat.add s.tr 1) s.r)
      · rw [b2] at h; dsimp only [cond] at h
        cases b3 : Bool.and (Nat.ble (Nat.mul 2 s.p3) (Nat.mul 3 s.two_d))
            (Bool.and (Nat.ble (Nat.mul 2 s.tr) (Nat.mul 3 s.r)) (Nat.beq (Nat.mod s.tr 3) 2))
        · rw [b3] at h; dsimp only [cond] at h
          cases b4 : Bool.and (Nat.ble (Nat.mul 4 s.p3) (Nat.mul 9 s.two_d))
              (Bool.and (Nat.ble (Nat.mul 4 s.tr) (Nat.add (Nat.mul 9 s.r) 4))
                (Nat.beq (Nat.mod s.tr 9) 8))
          · rw [b4] at h; dsimp only [cond] at h
            cases b5 : Bool.and (Nat.ble (Nat.mul 8 s.p3) (Nat.mul 9 s.two_d))
                (Bool.and (Nat.ble (Nat.mul 8 s.tr) (Nat.add (Nat.mul 9 s.r) 4))
                  (Nat.beq (Nat.mod s.tr 9) 4))
            · rw [b5] at h; dsimp only [cond] at h
              cases b6 : Bool.and (Nat.ble (Nat.mul 8 s.p3) (Nat.mul 27 s.two_d))
                  (Bool.and (Nat.ble (Nat.mul 8 s.tr) (Nat.add (Nat.mul 27 s.r) 18))
                    (Nat.beq (Nat.mod s.tr 27) 26))
              · rw [b6] at h; dsimp only [cond] at h
                cases b7 : Bool.and (Nat.ble (Nat.mul 16 s.p3) (Nat.mul 27 s.two_d))
                    (Bool.and (Nat.ble (Nat.mul 16 s.tr) (Nat.add (Nat.mul 27 s.r) 18))
                      (Nat.beq (Nat.mod s.tr 27) 13))
                · rw [b7] at h; dsimp only [cond] at h
                  cases b8 : Bool.and (Nat.ble (Nat.mul 16 s.p3) (Nat.mul 27 s.two_d))
                      (Bool.and (Nat.ble (Nat.mul 16 s.tr) (Nat.add (Nat.mul 27 s.r) 22))
                        (Nat.beq (Nat.mod s.tr 27) 20))
                  · rw [b8] at h; dsimp only [cond] at h
                    cases b9 : Bool.and (Nat.ble (Nat.mul 16 s.p3) (Nat.mul 81 s.two_d))
                        (Bool.and (Nat.ble (Nat.mul 16 s.tr) (Nat.add (Nat.mul 81 s.r) 64))
                          (Nat.beq (Nat.mod s.tr 81) 80))
                    · rw [b9] at h; dsimp only [cond] at h
                      cases b10 : Bool.and (Nat.ble (Nat.mul 32 s.p3) (Nat.mul 81 s.two_d))
                          (Bool.and (Nat.ble (Nat.mul 32 s.tr) (Nat.add (Nat.mul 81 s.r) 64))
                            (Bool.or (Nat.beq (Nat.mod s.tr 81) 20)
                              (Bool.or (Nat.beq (Nat.mod s.tr 81) 40)
                                (Nat.beq (Nat.mod s.tr 81) 71))))
                      · rw [b10] at h; dsimp only [cond] at h
                        cases b11 : Bool.and (Nat.ble (Nat.mul 64 s.p3) (Nat.mul 81 s.two_d))
                            (Bool.and (Nat.ble (Nat.mul 64 s.tr) (Nat.add (Nat.mul 81 s.r) 72))
                              (Bool.or (Nat.beq (Nat.mod s.tr 81) 10)
                                (Nat.beq (Nat.mod s.tr 81) 76)))
                        · rw [b11] at h; dsimp only [cond] at h
                          cases b12 : Nat.ble B (Nat.add s.r (Nat.shiftLeft s.two_d 3))
                          · rw [b12] at h; dsimp only [cond] at h
                            obtain ⟨hc0, hc1⟩ := Bool.and_eq_true_iff.mp h
                            have hc0' : sieveAux fuel B sf
                                s.child0.r s.child0.two_d s.child0.tr s.child0.p3 = true := by
                              unfold Node.child0
                              cases h0 : Nat.beq (Nat.land s.tr 1) 0 <;>
                                simp only [h0, cond] at hc0 ⊢ <;> exact hc0
                            have hc1' : sieveAux fuel B sf
                                s.child1.r s.child1.two_d s.child1.tr s.child1.p3 = true := by
                              unfold Node.child1; dsimp only
                              cases h1 : Nat.beq (Nat.land (Nat.add s.tr s.p3) 1) 0 <;>
                                simp only [h1, cond] at hc1 ⊢ <;> exact hc1
                            rcases Nat.even_or_odd' q with ⟨q', rfl | rfl⟩
                            · have heq : s.r + s.two_d * (2 * q') =
                                  s.child0.r + s.child0.two_d * q' := by
                                unfold Node.child0
                                cases Nat.beq (Nat.land s.tr 1) 0 <;>
                                  simp only [cond, nat_shl_eq, Nat.shiftLeft_eq, pow_one] <;> ring
                              rw [heq] at hqB ⊢
                              exact sieveAux_sound fuel B sf s.child0
                                (s.child0_valid81 hv) hc0' q' hqB
                            · have heq : s.r + s.two_d * (2 * q' + 1) =
                                  s.child1.r + s.child1.two_d * q' := by
                                unfold Node.child1; dsimp only
                                cases Nat.beq (Nat.land (Nat.add s.tr s.p3) 1) 0 <;>
                                  simp only [cond, nat_shl_eq, nat_add_eq, Nat.shiftLeft_eq,
                                    pow_one] <;> ring
                              rw [heq] at hqB ⊢
                              exact sieveAux_sound fuel B sf s.child1
                                (s.child1_valid81 hv) hc1' q' hqB
                          · rw [b12] at h; dsimp only [cond] at h
                            obtain ⟨_, _, d, hd⟩ := hv
                            have hB8 : B ≤ s.r + s.two_d * 8 := by
                              have := Nat.le_of_ble_eq_true b12
                              simpa [nat_add_eq, nat_shl_eq, Nat.shiftLeft_eq] using this
                            have hq8 : q < 8 := by
                              by_contra hge
                              have : s.two_d * 8 ≤ s.two_d * q :=
                                Nat.mul_le_mul_left s.two_d (by omega)
                              omega
                            exact dropMany_sound 8 B sf s.r s.two_d s.tr s.p3 d hd h q hq8 hqB
                        · obtain ⟨hp, hrest⟩ := Bool.and_eq_true_iff.mp b11
                          obtain ⟨ht, hm⟩ := Bool.and_eq_true_iff.mp hrest
                          obtain ⟨_, hp81, d, hd⟩ := hv
                          have hle := linear_bound hp ht (q := q)
                          rcases Bool.or_eq_true_iff.mp hm with hm10 | hm76
                          · refine join_of_mod81_eq10 (k := d) ?_ ?_
                            · rw [hd q]; exact mod_preserved_of_dvd hp81 hm10 q
                            · rw [hd q]; exact hle
                          · refine join_of_mod81_eq76 (k := d) ?_ ?_
                            · rw [hd q]; exact mod_preserved_of_dvd hp81 hm76 q
                            · rw [hd q]; exact hle
                      · obtain ⟨hp, hrest⟩ := Bool.and_eq_true_iff.mp b10
                        obtain ⟨ht, hm⟩ := Bool.and_eq_true_iff.mp hrest
                        obtain ⟨_, hp81, d, hd⟩ := hv
                        have hle := linear_bound hp ht (q := q)
                        rcases Bool.or_eq_true_iff.mp hm with hm20 | hm_rest
                        · refine join_of_mod81_eq20 (k := d) ?_ ?_
                          · rw [hd q]; exact mod_preserved_of_dvd hp81 hm20 q
                          · rw [hd q]; exact hle
                        · rcases Bool.or_eq_true_iff.mp hm_rest with hm40 | hm71
                          · refine join_of_mod81_eq40 (k := d) ?_ ?_
                            · rw [hd q]; exact mod_preserved_of_dvd hp81 hm40 q
                            · rw [hd q]; exact hle
                          · refine join_of_mod81_eq71 (k := d) ?_ ?_
                            · rw [hd q]; exact mod_preserved_of_dvd hp81 hm71 q
                            · rw [hd q]; exact hle
                    · obtain ⟨hp, hrest⟩ := Bool.and_eq_true_iff.mp b9
                      obtain ⟨ht, hm⟩ := Bool.and_eq_true_iff.mp hrest
                      obtain ⟨_, hp81, d, hd⟩ := hv
                      refine join_of_mod81_eq80 (k := d) ?_ ?_
                      · rw [hd q]; exact mod_preserved_of_dvd hp81 hm q
                      · rw [hd q]; exact linear_bound hp ht
                  · obtain ⟨hp, hrest⟩ := Bool.and_eq_true_iff.mp b8
                    obtain ⟨ht, hm⟩ := Bool.and_eq_true_iff.mp hrest
                    obtain ⟨_, hp81, d, hd⟩ := hv
                    refine join_of_mod27_eq20 (k := d) ?_ ?_
                    · rw [hd q]
                      exact mod_preserved_of_dvd (dvd_trans (by decide : 27 ∣ 81) hp81) hm q
                    · rw [hd q]; exact linear_bound hp ht
                · obtain ⟨hp, hrest⟩ := Bool.and_eq_true_iff.mp b7
                  obtain ⟨ht, hm⟩ := Bool.and_eq_true_iff.mp hrest
                  obtain ⟨_, hp81, d, hd⟩ := hv
                  refine join_of_mod27_eq13 (k := d) ?_ ?_
                  · rw [hd q]
                    exact mod_preserved_of_dvd (dvd_trans (by decide : 27 ∣ 81) hp81) hm q
                  · rw [hd q]; exact linear_bound hp ht
              · obtain ⟨hp, hrest⟩ := Bool.and_eq_true_iff.mp b6
                obtain ⟨ht, hm⟩ := Bool.and_eq_true_iff.mp hrest
                obtain ⟨_, hp81, d, hd⟩ := hv
                refine join_of_mod27_eq26 (k := d) ?_ ?_
                · rw [hd q]
                  exact mod_preserved_of_dvd (dvd_trans (by decide : 27 ∣ 81) hp81) hm q
                · rw [hd q]; exact linear_bound hp ht
            · obtain ⟨hp, hrest⟩ := Bool.and_eq_true_iff.mp b5
              obtain ⟨ht, hm⟩ := Bool.and_eq_true_iff.mp hrest
              obtain ⟨_, hp81, d, hd⟩ := hv
              refine join_of_mod9_eq4 (k := d) ?_ ?_
              · rw [hd q]; exact mod_preserved_of_dvd (dvd_trans (by decide : 9 ∣ 81) hp81) hm q
              · rw [hd q]; exact linear_bound hp ht
          · obtain ⟨hp, hrest⟩ := Bool.and_eq_true_iff.mp b4
            obtain ⟨ht, hm⟩ := Bool.and_eq_true_iff.mp hrest
            obtain ⟨_, hp81, d, hd⟩ := hv
            refine join_of_mod9_eq8 (k := d) ?_ ?_
            · rw [hd q]; exact mod_preserved_of_dvd (dvd_trans (by decide : 9 ∣ 81) hp81) hm q
            · rw [hd q]; exact linear_bound hp ht
        · obtain ⟨hp, hrest⟩ := Bool.and_eq_true_iff.mp b3
          obtain ⟨ht, hm⟩ := Bool.and_eq_true_iff.mp hrest
          obtain ⟨_, hp81, d, hd⟩ := hv
          refine join_of_mod3_eq2 (k := d) ?_ ?_
          · rw [hd q]; exact mod_preserved_of_dvd (dvd_trans (by decide : 3 ∣ 81) hp81) hm q
          · rw [hd q]
            have hp' : 2 * s.p3 ≤ 3 * s.two_d := Nat.le_of_ble_eq_true hp
            have ht' : 2 * s.tr ≤ 3 * s.r := Nat.le_of_ble_eq_true ht
            have hmul : (2 * s.p3) * q ≤ (3 * s.two_d) * q := Nat.mul_le_mul_right q hp'
            linarith
      · obtain ⟨hp, ht⟩ := Bool.and_eq_true_iff.mp b2
        have hp' := Nat.le_of_ble_eq_true hp
        have ht' : s.tr + 1 ≤ s.r := Nat.le_of_ble_eq_true ht
        obtain ⟨hr, _, d, hd⟩ := hv
        refine join_of_lt (k := d) (by omega) ?_
        rw [hd q]
        have hmul : s.p3 * q ≤ s.two_d * q := Nat.mul_le_mul_right q hp'
        linarith
    · have := Nat.le_of_ble_eq_true b1; omega

theorem sieve_sound (fuel B singleFuel : ℕ) (s : Node) (hv : s.Valid81)
    (h : sieve fuel B singleFuel s = true) :
    ∀ q : ℕ, s.r + s.two_d * q < B → HasSmallerJoin (s.r + s.two_d * q) :=
  sieveAux_sound fuel B singleFuel s hv h

/-! ## Root Node (`n ≡ 3 mod 4`) and Adaptive Subtree Partition -/

def rootNode : Node := ⟨3, 4, 8, 9⟩

lemma rootNode_valid : rootNode.Valid := by
  refine ⟨by decide, ⟨1, rfl⟩, 2, fun q => ?_⟩
  change T₁ (T₁ (3 + 4 * q)) = 8 + 9 * q
  have h1 : T₁ (3 + 4 * q) = 5 + 6 * q := by
    rw [T₁_odd (by omega)]; omega
  rw [h1, T₁_odd (by omega)]
  omega

def Node.step (s : Node) (b : Bool) : Node :=
  cond b s.child1 s.child0

lemma Node.step_valid {s : Node} (hv : s.Valid) (b : Bool) : (s.step b).Valid := by
  cases b
  · exact s.child0_valid hv
  · exact s.child1_valid hv

def SubtreeCovered (B : ℕ) (s : Node) : Prop :=
  ∀ q : ℕ, s.r + s.two_d * q < B → HasSmallerJoin (s.r + s.two_d * q)

lemma covered_of_direct {B : ℕ} {s : Node} (hv : s.Valid)
    (h : decide (s.p3 ≤ s.two_d ∧ s.tr + 1 ≤ s.r) = true) : SubtreeCovered B s := by
  obtain ⟨hp, ht⟩ := of_decide_eq_true h
  obtain ⟨hr, _, d, hd⟩ := hv
  intro q _
  refine join_of_lt (k := d) (by omega) ?_
  rw [hd q]
  have hmul : s.p3 * q ≤ s.two_d * q := Nat.mul_le_mul_right q hp
  linarith

lemma covered_of_sieve81 {fuel B singleFuel : ℕ} {s : Node} (hv : s.Valid)
    (h81 : decide (81 ∣ s.p3) = true)
    (h : sieve fuel B singleFuel s = true) : SubtreeCovered B s := by
  obtain ⟨hr, _, d, hd⟩ := hv
  exact sieve_sound fuel B singleFuel s ⟨hr, of_decide_eq_true h81, d, hd⟩ h

lemma covered_of_split {B : ℕ} {s : Node}
    (h0 : SubtreeCovered B (s.step false)) (h1 : SubtreeCovered B (s.step true)) :
    SubtreeCovered B s := by
  intro q hqB
  rcases Nat.even_or_odd' q with ⟨q', rfl | rfl⟩
  · have heq : s.r + s.two_d * (2 * q') = (s.step false).r + (s.step false).two_d * q' := by
      unfold Node.step Node.child0; dsimp only [cond]
      cases Nat.beq (Nat.land s.tr 1) 0 <;>
        simp only [nat_shl_eq, Nat.shiftLeft_eq, pow_one] <;> ring
    rw [heq] at hqB ⊢
    exact h0 q' hqB
  · have heq : s.r + s.two_d * (2 * q' + 1) = (s.step true).r + (s.step true).two_d * q' := by
      unfold Node.step Node.child1; dsimp only [cond]
      cases Nat.beq (Nat.land (Nat.add s.tr s.p3) 1) 0 <;>
        simp only [nat_shl_eq, nat_add_eq, Nat.shiftLeft_eq, pow_one] <;> ring
    rw [heq] at hqB ⊢
    exact h1 q' hqB

lemma verifiedBelow_of_rootCovered {B : ℕ} (hroot : SubtreeCovered B rootNode) :
    VerifiedBelow B := by
  refine verifiedBelow_of_joins fun n hn1 hnB => ?_
  by_cases heven : n % 2 = 0
  · refine join_of_lt (k := 1) (by omega) ?_
    rw [Function.iterate_one, T₁_even heven]
    omega
  · by_cases hmod4 : n % 4 = 1
    · refine join_of_lt (k := 2) (by omega) ?_
      change T₁ (T₁ n) < n
      have h1 : T₁ n = 6 * (n / 4) + 2 := by
        rw [T₁_odd (by omega)]; omega
      rw [h1, T₁_even (by omega)]
      omega
    · have h3 : n = 3 + 4 * (n / 4) := by omega
      rw [h3] at hnB ⊢
      exact hroot (n / 4) hnB

theorem verifiedBelow_mono {B₁ B₂ : ℕ} (h : VerifiedBelow B₂) (hle : B₁ ≤ B₂) :
    VerifiedBelow B₁ :=
  fun n hn0 hnB => h n hn0 (Nat.lt_of_lt_of_le hnB hle)

/-! ## Unconditional In-Kernel Certificate for `B = 2 ^ 26` (`67,108,864`)
(Implies `VerifiedBelow (2 ^ 25)`, `VerifiedBelow 10,000,000`, `VerifiedBelow 4,638,827`,
and `VerifiedBelow 769,460` via `verifiedBelow_mono`.) -/

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private abbrev B26 : ℕ := 67108864
private abbrev F26 : ℕ := 22
private abbrev SF26 : ℕ := 34

-- Adaptive 2-adic subtree nodes (10 direct-prune leaves + 145 kernel-sieve leaves)
private def n_0 : Node := rootNode.step false
private lemma v_0 : n_0.Valid := rootNode.step_valid rootNode_valid false
private def n_00 : Node := n_0.step false
private lemma v_00 : n_00.Valid := n_0.step_valid v_0 false
private def n_01 : Node := n_0.step true
private lemma v_01 : n_01.Valid := n_0.step_valid v_0 true
private def n_010 : Node := n_01.step false
private lemma v_010 : n_010.Valid := n_01.step_valid v_01 false
private def n_011 : Node := n_01.step true
private lemma v_011 : n_011.Valid := n_01.step_valid v_01 true
private def n_0110 : Node := n_011.step false
private lemma v_0110 : n_0110.Valid := n_011.step_valid v_011 false
private def n_01100 : Node := n_0110.step false
private lemma v_01100 : n_01100.Valid := n_0110.step_valid v_0110 false
private def n_011000 : Node := n_01100.step false
private lemma v_011000 : n_011000.Valid := n_01100.step_valid v_01100 false
private def n_0110000 : Node := n_011000.step false
private lemma v_0110000 : n_0110000.Valid := n_011000.step_valid v_011000 false
private def n_01100000 : Node := n_0110000.step false
private lemma v_01100000 : n_01100000.Valid := n_0110000.step_valid v_0110000 false
private def n_011000000 : Node := n_01100000.step false
private lemma v_011000000 : n_011000000.Valid := n_01100000.step_valid v_01100000 false
private def n_011000001 : Node := n_01100000.step true
private lemma v_011000001 : n_011000001.Valid := n_01100000.step_valid v_01100000 true
private def n_0110000010 : Node := n_011000001.step false
private lemma v_0110000010 : n_0110000010.Valid := n_011000001.step_valid v_011000001 false
private def n_0110000011 : Node := n_011000001.step true
private lemma v_0110000011 : n_0110000011.Valid := n_011000001.step_valid v_011000001 true
private def n_01100001 : Node := n_0110000.step true
private lemma v_01100001 : n_01100001.Valid := n_0110000.step_valid v_0110000 true
private def n_0110001 : Node := n_011000.step true
private lemma v_0110001 : n_0110001.Valid := n_011000.step_valid v_011000 true
private def n_01100010 : Node := n_0110001.step false
private lemma v_01100010 : n_01100010.Valid := n_0110001.step_valid v_0110001 false
private def n_011000100 : Node := n_01100010.step false
private lemma v_011000100 : n_011000100.Valid := n_01100010.step_valid v_01100010 false
private def n_011000101 : Node := n_01100010.step true
private lemma v_011000101 : n_011000101.Valid := n_01100010.step_valid v_01100010 true
private def n_0110001010 : Node := n_011000101.step false
private lemma v_0110001010 : n_0110001010.Valid := n_011000101.step_valid v_011000101 false
private def n_0110001011 : Node := n_011000101.step true
private lemma v_0110001011 : n_0110001011.Valid := n_011000101.step_valid v_011000101 true
private def n_01100011 : Node := n_0110001.step true
private lemma v_01100011 : n_01100011.Valid := n_0110001.step_valid v_0110001 true
private def n_011000110 : Node := n_01100011.step false
private lemma v_011000110 : n_011000110.Valid := n_01100011.step_valid v_01100011 false
private def n_0110001100 : Node := n_011000110.step false
private lemma v_0110001100 : n_0110001100.Valid := n_011000110.step_valid v_011000110 false
private def n_0110001101 : Node := n_011000110.step true
private lemma v_0110001101 : n_0110001101.Valid := n_011000110.step_valid v_011000110 true
private def n_011000111 : Node := n_01100011.step true
private lemma v_011000111 : n_011000111.Valid := n_01100011.step_valid v_01100011 true
private def n_0110001110 : Node := n_011000111.step false
private lemma v_0110001110 : n_0110001110.Valid := n_011000111.step_valid v_011000111 false
private def n_01100011100 : Node := n_0110001110.step false
private lemma v_01100011100 : n_01100011100.Valid := n_0110001110.step_valid v_0110001110 false
private def n_01100011101 : Node := n_0110001110.step true
private lemma v_01100011101 : n_01100011101.Valid := n_0110001110.step_valid v_0110001110 true
private def n_0110001111 : Node := n_011000111.step true
private lemma v_0110001111 : n_0110001111.Valid := n_011000111.step_valid v_011000111 true
private def n_011001 : Node := n_01100.step true
private lemma v_011001 : n_011001.Valid := n_01100.step_valid v_01100 true
private def n_0110010 : Node := n_011001.step false
private lemma v_0110010 : n_0110010.Valid := n_011001.step_valid v_011001 false
private def n_01100100 : Node := n_0110010.step false
private lemma v_01100100 : n_01100100.Valid := n_0110010.step_valid v_0110010 false
private def n_01100101 : Node := n_0110010.step true
private lemma v_01100101 : n_01100101.Valid := n_0110010.step_valid v_0110010 true
private def n_011001010 : Node := n_01100101.step false
private lemma v_011001010 : n_011001010.Valid := n_01100101.step_valid v_01100101 false
private def n_0110010100 : Node := n_011001010.step false
private lemma v_0110010100 : n_0110010100.Valid := n_011001010.step_valid v_011001010 false
private def n_0110010101 : Node := n_011001010.step true
private lemma v_0110010101 : n_0110010101.Valid := n_011001010.step_valid v_011001010 true
private def n_011001011 : Node := n_01100101.step true
private lemma v_011001011 : n_011001011.Valid := n_01100101.step_valid v_01100101 true
private def n_0110011 : Node := n_011001.step true
private lemma v_0110011 : n_0110011.Valid := n_011001.step_valid v_011001 true
private def n_01101 : Node := n_0110.step true
private lemma v_01101 : n_01101.Valid := n_0110.step_valid v_0110 true
private def n_011010 : Node := n_01101.step false
private lemma v_011010 : n_011010.Valid := n_01101.step_valid v_01101 false
private def n_0110100 : Node := n_011010.step false
private lemma v_0110100 : n_0110100.Valid := n_011010.step_valid v_011010 false
private def n_01101000 : Node := n_0110100.step false
private lemma v_01101000 : n_01101000.Valid := n_0110100.step_valid v_0110100 false
private def n_011010000 : Node := n_01101000.step false
private lemma v_011010000 : n_011010000.Valid := n_01101000.step_valid v_01101000 false
private def n_0110100000 : Node := n_011010000.step false
private lemma v_0110100000 : n_0110100000.Valid := n_011010000.step_valid v_011010000 false
private def n_0110100001 : Node := n_011010000.step true
private lemma v_0110100001 : n_0110100001.Valid := n_011010000.step_valid v_011010000 true
private def n_011010001 : Node := n_01101000.step true
private lemma v_011010001 : n_011010001.Valid := n_01101000.step_valid v_01101000 true
private def n_01101001 : Node := n_0110100.step true
private lemma v_01101001 : n_01101001.Valid := n_0110100.step_valid v_0110100 true
private def n_0110101 : Node := n_011010.step true
private lemma v_0110101 : n_0110101.Valid := n_011010.step_valid v_011010 true
private def n_011011 : Node := n_01101.step true
private lemma v_011011 : n_011011.Valid := n_01101.step_valid v_01101 true
private def n_0111 : Node := n_011.step true
private lemma v_0111 : n_0111.Valid := n_011.step_valid v_011 true
private def n_01110 : Node := n_0111.step false
private lemma v_01110 : n_01110.Valid := n_0111.step_valid v_0111 false
private def n_01111 : Node := n_0111.step true
private lemma v_01111 : n_01111.Valid := n_0111.step_valid v_0111 true
private def n_011110 : Node := n_01111.step false
private lemma v_011110 : n_011110.Valid := n_01111.step_valid v_01111 false
private def n_011111 : Node := n_01111.step true
private lemma v_011111 : n_011111.Valid := n_01111.step_valid v_01111 true
private def n_0111110 : Node := n_011111.step false
private lemma v_0111110 : n_0111110.Valid := n_011111.step_valid v_011111 false
private def n_01111100 : Node := n_0111110.step false
private lemma v_01111100 : n_01111100.Valid := n_0111110.step_valid v_0111110 false
private def n_011111000 : Node := n_01111100.step false
private lemma v_011111000 : n_011111000.Valid := n_01111100.step_valid v_01111100 false
private def n_0111110000 : Node := n_011111000.step false
private lemma v_0111110000 : n_0111110000.Valid := n_011111000.step_valid v_011111000 false
private def n_0111110001 : Node := n_011111000.step true
private lemma v_0111110001 : n_0111110001.Valid := n_011111000.step_valid v_011111000 true
private def n_011111001 : Node := n_01111100.step true
private lemma v_011111001 : n_011111001.Valid := n_01111100.step_valid v_01111100 true
private def n_01111101 : Node := n_0111110.step true
private lemma v_01111101 : n_01111101.Valid := n_0111110.step_valid v_0111110 true
private def n_0111111 : Node := n_011111.step true
private lemma v_0111111 : n_0111111.Valid := n_011111.step_valid v_011111 true
private def n_1 : Node := rootNode.step true
private lemma v_1 : n_1.Valid := rootNode.step_valid rootNode_valid true
private def n_10 : Node := n_1.step false
private lemma v_10 : n_10.Valid := n_1.step_valid v_1 false
private def n_100 : Node := n_10.step false
private lemma v_100 : n_100.Valid := n_10.step_valid v_10 false
private def n_1000 : Node := n_100.step false
private lemma v_1000 : n_1000.Valid := n_100.step_valid v_100 false
private def n_10000 : Node := n_1000.step false
private lemma v_10000 : n_10000.Valid := n_1000.step_valid v_1000 false
private def n_10001 : Node := n_1000.step true
private lemma v_10001 : n_10001.Valid := n_1000.step_valid v_1000 true
private def n_100010 : Node := n_10001.step false
private lemma v_100010 : n_100010.Valid := n_10001.step_valid v_10001 false
private def n_1000100 : Node := n_100010.step false
private lemma v_1000100 : n_1000100.Valid := n_100010.step_valid v_100010 false
private def n_1000101 : Node := n_100010.step true
private lemma v_1000101 : n_1000101.Valid := n_100010.step_valid v_100010 true
private def n_10001010 : Node := n_1000101.step false
private lemma v_10001010 : n_10001010.Valid := n_1000101.step_valid v_1000101 false
private def n_100010100 : Node := n_10001010.step false
private lemma v_100010100 : n_100010100.Valid := n_10001010.step_valid v_10001010 false
private def n_1000101000 : Node := n_100010100.step false
private lemma v_1000101000 : n_1000101000.Valid := n_100010100.step_valid v_100010100 false
private def n_1000101001 : Node := n_100010100.step true
private lemma v_1000101001 : n_1000101001.Valid := n_100010100.step_valid v_100010100 true
private def n_100010101 : Node := n_10001010.step true
private lemma v_100010101 : n_100010101.Valid := n_10001010.step_valid v_10001010 true
private def n_10001011 : Node := n_1000101.step true
private lemma v_10001011 : n_10001011.Valid := n_1000101.step_valid v_1000101 true
private def n_100011 : Node := n_10001.step true
private lemma v_100011 : n_100011.Valid := n_10001.step_valid v_10001 true
private def n_1001 : Node := n_100.step true
private lemma v_1001 : n_1001.Valid := n_100.step_valid v_100 true
private def n_10010 : Node := n_1001.step false
private lemma v_10010 : n_10010.Valid := n_1001.step_valid v_1001 false
private def n_100100 : Node := n_10010.step false
private lemma v_100100 : n_100100.Valid := n_10010.step_valid v_10010 false
private def n_100101 : Node := n_10010.step true
private lemma v_100101 : n_100101.Valid := n_10010.step_valid v_10010 true
private def n_1001010 : Node := n_100101.step false
private lemma v_1001010 : n_1001010.Valid := n_100101.step_valid v_100101 false
private def n_10010100 : Node := n_1001010.step false
private lemma v_10010100 : n_10010100.Valid := n_1001010.step_valid v_1001010 false
private def n_100101000 : Node := n_10010100.step false
private lemma v_100101000 : n_100101000.Valid := n_10010100.step_valid v_10010100 false
private def n_1001010000 : Node := n_100101000.step false
private lemma v_1001010000 : n_1001010000.Valid := n_100101000.step_valid v_100101000 false
private def n_1001010001 : Node := n_100101000.step true
private lemma v_1001010001 : n_1001010001.Valid := n_100101000.step_valid v_100101000 true
private def n_100101001 : Node := n_10010100.step true
private lemma v_100101001 : n_100101001.Valid := n_10010100.step_valid v_10010100 true
private def n_10010101 : Node := n_1001010.step true
private lemma v_10010101 : n_10010101.Valid := n_1001010.step_valid v_1001010 true
private def n_1001011 : Node := n_100101.step true
private lemma v_1001011 : n_1001011.Valid := n_100101.step_valid v_100101 true
private def n_10011 : Node := n_1001.step true
private lemma v_10011 : n_10011.Valid := n_1001.step_valid v_1001 true
private def n_100110 : Node := n_10011.step false
private lemma v_100110 : n_100110.Valid := n_10011.step_valid v_10011 false
private def n_1001100 : Node := n_100110.step false
private lemma v_1001100 : n_1001100.Valid := n_100110.step_valid v_100110 false
private def n_10011000 : Node := n_1001100.step false
private lemma v_10011000 : n_10011000.Valid := n_1001100.step_valid v_1001100 false
private def n_100110000 : Node := n_10011000.step false
private lemma v_100110000 : n_100110000.Valid := n_10011000.step_valid v_10011000 false
private def n_100110001 : Node := n_10011000.step true
private lemma v_100110001 : n_100110001.Valid := n_10011000.step_valid v_10011000 true
private def n_1001100010 : Node := n_100110001.step false
private lemma v_1001100010 : n_1001100010.Valid := n_100110001.step_valid v_100110001 false
private def n_1001100011 : Node := n_100110001.step true
private lemma v_1001100011 : n_1001100011.Valid := n_100110001.step_valid v_100110001 true
private def n_10011001 : Node := n_1001100.step true
private lemma v_10011001 : n_10011001.Valid := n_1001100.step_valid v_1001100 true
private def n_1001101 : Node := n_100110.step true
private lemma v_1001101 : n_1001101.Valid := n_100110.step_valid v_100110 true
private def n_10011010 : Node := n_1001101.step false
private lemma v_10011010 : n_10011010.Valid := n_1001101.step_valid v_1001101 false
private def n_100110100 : Node := n_10011010.step false
private lemma v_100110100 : n_100110100.Valid := n_10011010.step_valid v_10011010 false
private def n_100110101 : Node := n_10011010.step true
private lemma v_100110101 : n_100110101.Valid := n_10011010.step_valid v_10011010 true
private def n_1001101010 : Node := n_100110101.step false
private lemma v_1001101010 : n_1001101010.Valid := n_100110101.step_valid v_100110101 false
private def n_1001101011 : Node := n_100110101.step true
private lemma v_1001101011 : n_1001101011.Valid := n_100110101.step_valid v_100110101 true
private def n_10011011 : Node := n_1001101.step true
private lemma v_10011011 : n_10011011.Valid := n_1001101.step_valid v_1001101 true
private def n_100110110 : Node := n_10011011.step false
private lemma v_100110110 : n_100110110.Valid := n_10011011.step_valid v_10011011 false
private def n_1001101100 : Node := n_100110110.step false
private lemma v_1001101100 : n_1001101100.Valid := n_100110110.step_valid v_100110110 false
private def n_1001101101 : Node := n_100110110.step true
private lemma v_1001101101 : n_1001101101.Valid := n_100110110.step_valid v_100110110 true
private def n_100110111 : Node := n_10011011.step true
private lemma v_100110111 : n_100110111.Valid := n_10011011.step_valid v_10011011 true
private def n_1001101110 : Node := n_100110111.step false
private lemma v_1001101110 : n_1001101110.Valid := n_100110111.step_valid v_100110111 false
private def n_1001101111 : Node := n_100110111.step true
private lemma v_1001101111 : n_1001101111.Valid := n_100110111.step_valid v_100110111 true
private def n_10011011110 : Node := n_1001101111.step false
private lemma v_10011011110 : n_10011011110.Valid := n_1001101111.step_valid v_1001101111 false
private def n_10011011111 : Node := n_1001101111.step true
private lemma v_10011011111 : n_10011011111.Valid := n_1001101111.step_valid v_1001101111 true
private def n_100111 : Node := n_10011.step true
private lemma v_100111 : n_100111.Valid := n_10011.step_valid v_10011 true
private def n_1001110 : Node := n_100111.step false
private lemma v_1001110 : n_1001110.Valid := n_100111.step_valid v_100111 false
private def n_10011100 : Node := n_1001110.step false
private lemma v_10011100 : n_10011100.Valid := n_1001110.step_valid v_1001110 false
private def n_10011101 : Node := n_1001110.step true
private lemma v_10011101 : n_10011101.Valid := n_1001110.step_valid v_1001110 true
private def n_100111010 : Node := n_10011101.step false
private lemma v_100111010 : n_100111010.Valid := n_10011101.step_valid v_10011101 false
private def n_1001110100 : Node := n_100111010.step false
private lemma v_1001110100 : n_1001110100.Valid := n_100111010.step_valid v_100111010 false
private def n_1001110101 : Node := n_100111010.step true
private lemma v_1001110101 : n_1001110101.Valid := n_100111010.step_valid v_100111010 true
private def n_100111011 : Node := n_10011101.step true
private lemma v_100111011 : n_100111011.Valid := n_10011101.step_valid v_10011101 true
private def n_1001111 : Node := n_100111.step true
private lemma v_1001111 : n_1001111.Valid := n_100111.step_valid v_100111 true
private def n_101 : Node := n_10.step true
private lemma v_101 : n_101.Valid := n_10.step_valid v_10 true
private def n_11 : Node := n_1.step true
private lemma v_11 : n_11.Valid := n_1.step_valid v_1 true
private def n_110 : Node := n_11.step false
private lemma v_110 : n_110.Valid := n_11.step_valid v_11 false
private def n_1100 : Node := n_110.step false
private lemma v_1100 : n_1100.Valid := n_110.step_valid v_110 false
private def n_1101 : Node := n_110.step true
private lemma v_1101 : n_1101.Valid := n_110.step_valid v_110 true
private def n_11010 : Node := n_1101.step false
private lemma v_11010 : n_11010.Valid := n_1101.step_valid v_1101 false
private def n_110100 : Node := n_11010.step false
private lemma v_110100 : n_110100.Valid := n_11010.step_valid v_11010 false
private def n_1101000 : Node := n_110100.step false
private lemma v_1101000 : n_1101000.Valid := n_110100.step_valid v_110100 false
private def n_11010000 : Node := n_1101000.step false
private lemma v_11010000 : n_11010000.Valid := n_1101000.step_valid v_1101000 false
private def n_11010001 : Node := n_1101000.step true
private lemma v_11010001 : n_11010001.Valid := n_1101000.step_valid v_1101000 true
private def n_110100010 : Node := n_11010001.step false
private lemma v_110100010 : n_110100010.Valid := n_11010001.step_valid v_11010001 false
private def n_110100011 : Node := n_11010001.step true
private lemma v_110100011 : n_110100011.Valid := n_11010001.step_valid v_11010001 true
private def n_1101000110 : Node := n_110100011.step false
private lemma v_1101000110 : n_1101000110.Valid := n_110100011.step_valid v_110100011 false
private def n_1101000111 : Node := n_110100011.step true
private lemma v_1101000111 : n_1101000111.Valid := n_110100011.step_valid v_110100011 true
private def n_1101001 : Node := n_110100.step true
private lemma v_1101001 : n_1101001.Valid := n_110100.step_valid v_110100 true
private def n_110101 : Node := n_11010.step true
private lemma v_110101 : n_110101.Valid := n_11010.step_valid v_11010 true
private def n_11011 : Node := n_1101.step true
private lemma v_11011 : n_11011.Valid := n_1101.step_valid v_1101 true
private def n_110110 : Node := n_11011.step false
private lemma v_110110 : n_110110.Valid := n_11011.step_valid v_11011 false
private def n_1101100 : Node := n_110110.step false
private lemma v_1101100 : n_1101100.Valid := n_110110.step_valid v_110110 false
private def n_11011000 : Node := n_1101100.step false
private lemma v_11011000 : n_11011000.Valid := n_1101100.step_valid v_1101100 false
private def n_110110000 : Node := n_11011000.step false
private lemma v_110110000 : n_110110000.Valid := n_11011000.step_valid v_11011000 false
private def n_1101100000 : Node := n_110110000.step false
private lemma v_1101100000 : n_1101100000.Valid := n_110110000.step_valid v_110110000 false
private def n_1101100001 : Node := n_110110000.step true
private lemma v_1101100001 : n_1101100001.Valid := n_110110000.step_valid v_110110000 true
private def n_110110001 : Node := n_11011000.step true
private lemma v_110110001 : n_110110001.Valid := n_11011000.step_valid v_11011000 true
private def n_11011001 : Node := n_1101100.step true
private lemma v_11011001 : n_11011001.Valid := n_1101100.step_valid v_1101100 true
private def n_1101101 : Node := n_110110.step true
private lemma v_1101101 : n_1101101.Valid := n_110110.step_valid v_110110 true
private def n_110111 : Node := n_11011.step true
private lemma v_110111 : n_110111.Valid := n_11011.step_valid v_11011 true
private def n_1101110 : Node := n_110111.step false
private lemma v_1101110 : n_1101110.Valid := n_110111.step_valid v_110111 false
private def n_11011100 : Node := n_1101110.step false
private lemma v_11011100 : n_11011100.Valid := n_1101110.step_valid v_1101110 false
private def n_110111000 : Node := n_11011100.step false
private lemma v_110111000 : n_110111000.Valid := n_11011100.step_valid v_11011100 false
private def n_1101110000 : Node := n_110111000.step false
private lemma v_1101110000 : n_1101110000.Valid := n_110111000.step_valid v_110111000 false
private def n_1101110001 : Node := n_110111000.step true
private lemma v_1101110001 : n_1101110001.Valid := n_110111000.step_valid v_110111000 true
private def n_110111001 : Node := n_11011100.step true
private lemma v_110111001 : n_110111001.Valid := n_11011100.step_valid v_11011100 true
private def n_1101110010 : Node := n_110111001.step false
private lemma v_1101110010 : n_1101110010.Valid := n_110111001.step_valid v_110111001 false
private def n_11011100100 : Node := n_1101110010.step false
private lemma v_11011100100 : n_11011100100.Valid := n_1101110010.step_valid v_1101110010 false
private def n_11011100101 : Node := n_1101110010.step true
private lemma v_11011100101 : n_11011100101.Valid := n_1101110010.step_valid v_1101110010 true
private def n_1101110011 : Node := n_110111001.step true
private lemma v_1101110011 : n_1101110011.Valid := n_110111001.step_valid v_110111001 true
private def n_11011101 : Node := n_1101110.step true
private lemma v_11011101 : n_11011101.Valid := n_1101110.step_valid v_1101110 true
private def n_110111010 : Node := n_11011101.step false
private lemma v_110111010 : n_110111010.Valid := n_11011101.step_valid v_11011101 false
private def n_1101110100 : Node := n_110111010.step false
private lemma v_1101110100 : n_1101110100.Valid := n_110111010.step_valid v_110111010 false
private def n_1101110101 : Node := n_110111010.step true
private lemma v_1101110101 : n_1101110101.Valid := n_110111010.step_valid v_110111010 true
private def n_110111011 : Node := n_11011101.step true
private lemma v_110111011 : n_110111011.Valid := n_11011101.step_valid v_11011101 true
private def n_1101111 : Node := n_110111.step true
private lemma v_1101111 : n_1101111.Valid := n_110111.step_valid v_110111 true
private def n_11011110 : Node := n_1101111.step false
private lemma v_11011110 : n_11011110.Valid := n_1101111.step_valid v_1101111 false
private def n_110111100 : Node := n_11011110.step false
private lemma v_110111100 : n_110111100.Valid := n_11011110.step_valid v_11011110 false
private def n_1101111000 : Node := n_110111100.step false
private lemma v_1101111000 : n_1101111000.Valid := n_110111100.step_valid v_110111100 false
private def n_1101111001 : Node := n_110111100.step true
private lemma v_1101111001 : n_1101111001.Valid := n_110111100.step_valid v_110111100 true
private def n_110111101 : Node := n_11011110.step true
private lemma v_110111101 : n_110111101.Valid := n_11011110.step_valid v_11011110 true
private def n_11011111 : Node := n_1101111.step true
private lemma v_11011111 : n_11011111.Valid := n_1101111.step_valid v_1101111 true
private def n_111 : Node := n_11.step true
private lemma v_111 : n_111.Valid := n_11.step_valid v_11 true
private def n_1110 : Node := n_111.step false
private lemma v_1110 : n_1110.Valid := n_111.step_valid v_111 false
private def n_11100 : Node := n_1110.step false
private lemma v_11100 : n_11100.Valid := n_1110.step_valid v_1110 false
private def n_111000 : Node := n_11100.step false
private lemma v_111000 : n_111000.Valid := n_11100.step_valid v_11100 false
private def n_1110000 : Node := n_111000.step false
private lemma v_1110000 : n_1110000.Valid := n_111000.step_valid v_111000 false
private def n_11100000 : Node := n_1110000.step false
private lemma v_11100000 : n_11100000.Valid := n_1110000.step_valid v_1110000 false
private def n_111000000 : Node := n_11100000.step false
private lemma v_111000000 : n_111000000.Valid := n_11100000.step_valid v_11100000 false
private def n_111000001 : Node := n_11100000.step true
private lemma v_111000001 : n_111000001.Valid := n_11100000.step_valid v_11100000 true
private def n_1110000010 : Node := n_111000001.step false
private lemma v_1110000010 : n_1110000010.Valid := n_111000001.step_valid v_111000001 false
private def n_1110000011 : Node := n_111000001.step true
private lemma v_1110000011 : n_1110000011.Valid := n_111000001.step_valid v_111000001 true
private def n_11100001 : Node := n_1110000.step true
private lemma v_11100001 : n_11100001.Valid := n_1110000.step_valid v_1110000 true
private def n_1110001 : Node := n_111000.step true
private lemma v_1110001 : n_1110001.Valid := n_111000.step_valid v_111000 true
private def n_111001 : Node := n_11100.step true
private lemma v_111001 : n_111001.Valid := n_11100.step_valid v_11100 true
private def n_1110010 : Node := n_111001.step false
private lemma v_1110010 : n_1110010.Valid := n_111001.step_valid v_111001 false
private def n_11100100 : Node := n_1110010.step false
private lemma v_11100100 : n_11100100.Valid := n_1110010.step_valid v_1110010 false
private def n_111001000 : Node := n_11100100.step false
private lemma v_111001000 : n_111001000.Valid := n_11100100.step_valid v_11100100 false
private def n_1110010000 : Node := n_111001000.step false
private lemma v_1110010000 : n_1110010000.Valid := n_111001000.step_valid v_111001000 false
private def n_1110010001 : Node := n_111001000.step true
private lemma v_1110010001 : n_1110010001.Valid := n_111001000.step_valid v_111001000 true
private def n_11100100010 : Node := n_1110010001.step false
private lemma v_11100100010 : n_11100100010.Valid := n_1110010001.step_valid v_1110010001 false
private def n_11100100011 : Node := n_1110010001.step true
private lemma v_11100100011 : n_11100100011.Valid := n_1110010001.step_valid v_1110010001 true
private def n_111001001 : Node := n_11100100.step true
private lemma v_111001001 : n_111001001.Valid := n_11100100.step_valid v_11100100 true
private def n_1110010010 : Node := n_111001001.step false
private lemma v_1110010010 : n_1110010010.Valid := n_111001001.step_valid v_111001001 false
private def n_1110010011 : Node := n_111001001.step true
private lemma v_1110010011 : n_1110010011.Valid := n_111001001.step_valid v_111001001 true
private def n_11100101 : Node := n_1110010.step true
private lemma v_11100101 : n_11100101.Valid := n_1110010.step_valid v_1110010 true
private def n_111001010 : Node := n_11100101.step false
private lemma v_111001010 : n_111001010.Valid := n_11100101.step_valid v_11100101 false
private def n_111001011 : Node := n_11100101.step true
private lemma v_111001011 : n_111001011.Valid := n_11100101.step_valid v_11100101 true
private def n_1110010110 : Node := n_111001011.step false
private lemma v_1110010110 : n_1110010110.Valid := n_111001011.step_valid v_111001011 false
private def n_1110010111 : Node := n_111001011.step true
private lemma v_1110010111 : n_1110010111.Valid := n_111001011.step_valid v_111001011 true
private def n_1110011 : Node := n_111001.step true
private lemma v_1110011 : n_1110011.Valid := n_111001.step_valid v_111001 true
private def n_11100110 : Node := n_1110011.step false
private lemma v_11100110 : n_11100110.Valid := n_1110011.step_valid v_1110011 false
private def n_111001100 : Node := n_11100110.step false
private lemma v_111001100 : n_111001100.Valid := n_11100110.step_valid v_11100110 false
private def n_111001101 : Node := n_11100110.step true
private lemma v_111001101 : n_111001101.Valid := n_11100110.step_valid v_11100110 true
private def n_1110011010 : Node := n_111001101.step false
private lemma v_1110011010 : n_1110011010.Valid := n_111001101.step_valid v_111001101 false
private def n_1110011011 : Node := n_111001101.step true
private lemma v_1110011011 : n_1110011011.Valid := n_111001101.step_valid v_111001101 true
private def n_11100111 : Node := n_1110011.step true
private lemma v_11100111 : n_11100111.Valid := n_1110011.step_valid v_1110011 true
private def n_11101 : Node := n_1110.step true
private lemma v_11101 : n_11101.Valid := n_1110.step_valid v_1110 true
private def n_1111 : Node := n_111.step true
private lemma v_1111 : n_1111.Valid := n_111.step_valid v_111 true
private def n_11110 : Node := n_1111.step false
private lemma v_11110 : n_11110.Valid := n_1111.step_valid v_1111 false
private def n_111100 : Node := n_11110.step false
private lemma v_111100 : n_111100.Valid := n_11110.step_valid v_11110 false
private def n_1111000 : Node := n_111100.step false
private lemma v_1111000 : n_1111000.Valid := n_111100.step_valid v_111100 false
private def n_1111001 : Node := n_111100.step true
private lemma v_1111001 : n_1111001.Valid := n_111100.step_valid v_111100 true
private def n_11110010 : Node := n_1111001.step false
private lemma v_11110010 : n_11110010.Valid := n_1111001.step_valid v_1111001 false
private def n_111100100 : Node := n_11110010.step false
private lemma v_111100100 : n_111100100.Valid := n_11110010.step_valid v_11110010 false
private def n_1111001000 : Node := n_111100100.step false
private lemma v_1111001000 : n_1111001000.Valid := n_111100100.step_valid v_111100100 false
private def n_1111001001 : Node := n_111100100.step true
private lemma v_1111001001 : n_1111001001.Valid := n_111100100.step_valid v_111100100 true
private def n_111100101 : Node := n_11110010.step true
private lemma v_111100101 : n_111100101.Valid := n_11110010.step_valid v_11110010 true
private def n_11110011 : Node := n_1111001.step true
private lemma v_11110011 : n_11110011.Valid := n_1111001.step_valid v_1111001 true
private def n_111101 : Node := n_11110.step true
private lemma v_111101 : n_111101.Valid := n_11110.step_valid v_11110 true
private def n_1111010 : Node := n_111101.step false
private lemma v_1111010 : n_1111010.Valid := n_111101.step_valid v_111101 false
private def n_11110100 : Node := n_1111010.step false
private lemma v_11110100 : n_11110100.Valid := n_1111010.step_valid v_1111010 false
private def n_11110101 : Node := n_1111010.step true
private lemma v_11110101 : n_11110101.Valid := n_1111010.step_valid v_1111010 true
private def n_111101010 : Node := n_11110101.step false
private lemma v_111101010 : n_111101010.Valid := n_11110101.step_valid v_11110101 false
private def n_1111010100 : Node := n_111101010.step false
private lemma v_1111010100 : n_1111010100.Valid := n_111101010.step_valid v_111101010 false
private def n_1111010101 : Node := n_111101010.step true
private lemma v_1111010101 : n_1111010101.Valid := n_111101010.step_valid v_111101010 true
private def n_111101011 : Node := n_11110101.step true
private lemma v_111101011 : n_111101011.Valid := n_11110101.step_valid v_11110101 true
private def n_1111011 : Node := n_111101.step true
private lemma v_1111011 : n_1111011.Valid := n_111101.step_valid v_111101 true
private def n_11110110 : Node := n_1111011.step false
private lemma v_11110110 : n_11110110.Valid := n_1111011.step_valid v_1111011 false
private def n_111101100 : Node := n_11110110.step false
private lemma v_111101100 : n_111101100.Valid := n_11110110.step_valid v_11110110 false
private def n_1111011000 : Node := n_111101100.step false
private lemma v_1111011000 : n_1111011000.Valid := n_111101100.step_valid v_111101100 false
private def n_1111011001 : Node := n_111101100.step true
private lemma v_1111011001 : n_1111011001.Valid := n_111101100.step_valid v_111101100 true
private def n_111101101 : Node := n_11110110.step true
private lemma v_111101101 : n_111101101.Valid := n_11110110.step_valid v_11110110 true
private def n_1111011010 : Node := n_111101101.step false
private lemma v_1111011010 : n_1111011010.Valid := n_111101101.step_valid v_111101101 false
private def n_11110110100 : Node := n_1111011010.step false
private lemma v_11110110100 : n_11110110100.Valid := n_1111011010.step_valid v_1111011010 false
private def n_11110110101 : Node := n_1111011010.step true
private lemma v_11110110101 : n_11110110101.Valid := n_1111011010.step_valid v_1111011010 true
private def n_1111011011 : Node := n_111101101.step true
private lemma v_1111011011 : n_1111011011.Valid := n_111101101.step_valid v_111101101 true
private def n_11110111 : Node := n_1111011.step true
private lemma v_11110111 : n_11110111.Valid := n_1111011.step_valid v_1111011 true
private def n_111101110 : Node := n_11110111.step false
private lemma v_111101110 : n_111101110.Valid := n_11110111.step_valid v_11110111 false
private def n_1111011100 : Node := n_111101110.step false
private lemma v_1111011100 : n_1111011100.Valid := n_111101110.step_valid v_111101110 false
private def n_1111011101 : Node := n_111101110.step true
private lemma v_1111011101 : n_1111011101.Valid := n_111101110.step_valid v_111101110 true
private def n_111101111 : Node := n_11110111.step true
private lemma v_111101111 : n_111101111.Valid := n_11110111.step_valid v_11110111 true
private def n_11111 : Node := n_1111.step true
private lemma v_11111 : n_11111.Valid := n_1111.step_valid v_1111 true
private def n_111110 : Node := n_11111.step false
private lemma v_111110 : n_111110.Valid := n_11111.step_valid v_11111 false
private def n_1111100 : Node := n_111110.step false
private lemma v_1111100 : n_1111100.Valid := n_111110.step_valid v_111110 false
private def n_11111000 : Node := n_1111100.step false
private lemma v_11111000 : n_11111000.Valid := n_1111100.step_valid v_1111100 false
private def n_111110000 : Node := n_11111000.step false
private lemma v_111110000 : n_111110000.Valid := n_11111000.step_valid v_11111000 false
private def n_111110001 : Node := n_11111000.step true
private lemma v_111110001 : n_111110001.Valid := n_11111000.step_valid v_11111000 true
private def n_1111100010 : Node := n_111110001.step false
private lemma v_1111100010 : n_1111100010.Valid := n_111110001.step_valid v_111110001 false
private def n_1111100011 : Node := n_111110001.step true
private lemma v_1111100011 : n_1111100011.Valid := n_111110001.step_valid v_111110001 true
private def n_11111001 : Node := n_1111100.step true
private lemma v_11111001 : n_11111001.Valid := n_1111100.step_valid v_1111100 true
private def n_111110010 : Node := n_11111001.step false
private lemma v_111110010 : n_111110010.Valid := n_11111001.step_valid v_11111001 false
private def n_1111100100 : Node := n_111110010.step false
private lemma v_1111100100 : n_1111100100.Valid := n_111110010.step_valid v_111110010 false
private def n_1111100101 : Node := n_111110010.step true
private lemma v_1111100101 : n_1111100101.Valid := n_111110010.step_valid v_111110010 true
private def n_111110011 : Node := n_11111001.step true
private lemma v_111110011 : n_111110011.Valid := n_11111001.step_valid v_11111001 true
private def n_1111100110 : Node := n_111110011.step false
private lemma v_1111100110 : n_1111100110.Valid := n_111110011.step_valid v_111110011 false
private def n_1111100111 : Node := n_111110011.step true
private lemma v_1111100111 : n_1111100111.Valid := n_111110011.step_valid v_111110011 true
private def n_11111001110 : Node := n_1111100111.step false
private lemma v_11111001110 : n_11111001110.Valid := n_1111100111.step_valid v_1111100111 false
private def n_11111001111 : Node := n_1111100111.step true
private lemma v_11111001111 : n_11111001111.Valid := n_1111100111.step_valid v_1111100111 true
private def n_1111101 : Node := n_111110.step true
private lemma v_1111101 : n_1111101.Valid := n_111110.step_valid v_111110 true
private def n_11111010 : Node := n_1111101.step false
private lemma v_11111010 : n_11111010.Valid := n_1111101.step_valid v_1111101 false
private def n_11111011 : Node := n_1111101.step true
private lemma v_11111011 : n_11111011.Valid := n_1111101.step_valid v_1111101 true
private def n_111110110 : Node := n_11111011.step false
private lemma v_111110110 : n_111110110.Valid := n_11111011.step_valid v_11111011 false
private def n_1111101100 : Node := n_111110110.step false
private lemma v_1111101100 : n_1111101100.Valid := n_111110110.step_valid v_111110110 false
private def n_1111101101 : Node := n_111110110.step true
private lemma v_1111101101 : n_1111101101.Valid := n_111110110.step_valid v_111110110 true
private def n_111110111 : Node := n_11111011.step true
private lemma v_111110111 : n_111110111.Valid := n_11111011.step_valid v_11111011 true
private def n_111111 : Node := n_11111.step true
private lemma v_111111 : n_111111.Valid := n_11111.step_valid v_11111 true
private def n_1111110 : Node := n_111111.step false
private lemma v_1111110 : n_1111110.Valid := n_111111.step_valid v_111111 false
private def n_11111100 : Node := n_1111110.step false
private lemma v_11111100 : n_11111100.Valid := n_1111110.step_valid v_1111110 false
private def n_111111000 : Node := n_11111100.step false
private lemma v_111111000 : n_111111000.Valid := n_11111100.step_valid v_11111100 false
private def n_111111001 : Node := n_11111100.step true
private lemma v_111111001 : n_111111001.Valid := n_11111100.step_valid v_11111100 true
private def n_1111110010 : Node := n_111111001.step false
private lemma v_1111110010 : n_1111110010.Valid := n_111111001.step_valid v_111111001 false
private def n_1111110011 : Node := n_111111001.step true
private lemma v_1111110011 : n_1111110011.Valid := n_111111001.step_valid v_111111001 true
private def n_11111101 : Node := n_1111110.step true
private lemma v_11111101 : n_11111101.Valid := n_1111110.step_valid v_1111110 true
private def n_111111010 : Node := n_11111101.step false
private lemma v_111111010 : n_111111010.Valid := n_11111101.step_valid v_11111101 false
private def n_1111110100 : Node := n_111111010.step false
private lemma v_1111110100 : n_1111110100.Valid := n_111111010.step_valid v_111111010 false
private def n_1111110101 : Node := n_111111010.step true
private lemma v_1111110101 : n_1111110101.Valid := n_111111010.step_valid v_111111010 true
private def n_111111011 : Node := n_11111101.step true
private lemma v_111111011 : n_111111011.Valid := n_11111101.step_valid v_11111101 true
private def n_1111110110 : Node := n_111111011.step false
private lemma v_1111110110 : n_1111110110.Valid := n_111111011.step_valid v_111111011 false
private def n_1111110111 : Node := n_111111011.step true
private lemma v_1111110111 : n_1111110111.Valid := n_111111011.step_valid v_111111011 true
private def n_11111101110 : Node := n_1111110111.step false
private lemma v_11111101110 : n_11111101110.Valid := n_1111110111.step_valid v_1111110111 false
private def n_11111101111 : Node := n_1111110111.step true
private lemma v_11111101111 : n_11111101111.Valid := n_1111110111.step_valid v_1111110111 true
private def n_1111111 : Node := n_111111.step true
private lemma v_1111111 : n_1111111.Valid := n_111111.step_valid v_111111 true
private def n_11111110 : Node := n_1111111.step false
private lemma v_11111110 : n_11111110.Valid := n_1111111.step_valid v_1111111 false
private def n_111111100 : Node := n_11111110.step false
private lemma v_111111100 : n_111111100.Valid := n_11111110.step_valid v_11111110 false
private def n_1111111000 : Node := n_111111100.step false
private lemma v_1111111000 : n_1111111000.Valid := n_111111100.step_valid v_111111100 false
private def n_1111111001 : Node := n_111111100.step true
private lemma v_1111111001 : n_1111111001.Valid := n_111111100.step_valid v_111111100 true
private def n_11111110010 : Node := n_1111111001.step false
private lemma v_11111110010 : n_11111110010.Valid := n_1111111001.step_valid v_1111111001 false
private def n_11111110011 : Node := n_1111111001.step true
private lemma v_11111110011 : n_11111110011.Valid := n_1111111001.step_valid v_1111111001 true
private def n_111111101 : Node := n_11111110.step true
private lemma v_111111101 : n_111111101.Valid := n_11111110.step_valid v_11111110 true
private def n_1111111010 : Node := n_111111101.step false
private lemma v_1111111010 : n_1111111010.Valid := n_111111101.step_valid v_111111101 false
private def n_1111111011 : Node := n_111111101.step true
private lemma v_1111111011 : n_1111111011.Valid := n_111111101.step_valid v_111111101 true
private def n_11111111 : Node := n_1111111.step true
private lemma v_11111111 : n_11111111.Valid := n_1111111.step_valid v_1111111 true
private def n_111111110 : Node := n_11111111.step false
private lemma v_111111110 : n_111111110.Valid := n_11111111.step_valid v_11111111 false
private def n_1111111100 : Node := n_111111110.step false
private lemma v_1111111100 : n_1111111100.Valid := n_111111110.step_valid v_111111110 false
private def n_1111111101 : Node := n_111111110.step true
private lemma v_1111111101 : n_1111111101.Valid := n_111111110.step_valid v_111111110 true
private def n_11111111010 : Node := n_1111111101.step false
private lemma v_11111111010 : n_11111111010.Valid := n_1111111101.step_valid v_1111111101 false
private def n_11111111011 : Node := n_1111111101.step true
private lemma v_11111111011 : n_11111111011.Valid := n_1111111101.step_valid v_1111111101 true
private def n_111111111 : Node := n_11111111.step true
private lemma v_111111111 : n_111111111.Valid := n_11111111.step_valid v_11111111 true
private def n_1111111110 : Node := n_111111111.step false
private lemma v_1111111110 : n_1111111110.Valid := n_111111111.step_valid v_111111111 false
private def n_11111111100 : Node := n_1111111110.step false
private lemma v_11111111100 : n_11111111100.Valid := n_1111111110.step_valid v_1111111110 false
private def n_11111111101 : Node := n_1111111110.step true
private lemma v_11111111101 : n_11111111101.Valid := n_1111111110.step_valid v_1111111110 true
private def n_1111111111 : Node := n_111111111.step true
private lemma v_1111111111 : n_1111111111.Valid := n_111111111.step_valid v_111111111 true
private def n_11111111110 : Node := n_1111111111.step false
private lemma v_11111111110 : n_11111111110.Valid := n_1111111111.step_valid v_1111111111 false
private def n_11111111111 : Node := n_1111111111.step true
private lemma v_11111111111 : n_11111111111.Valid := n_1111111111.step_valid v_1111111111 true
private def n_111111111110 : Node := n_11111111111.step false
private lemma v_111111111110 : n_111111111110.Valid := n_11111111111.step_valid v_11111111111 false
private def n_111111111111 : Node := n_11111111111.step true
private lemma v_111111111111 : n_111111111111.Valid := n_11111111111.step_valid v_11111111111 true

-- Balanced per-subtree kernel certificates (each ≤ 3,500 sieve nodes / ≤ 75,000 steps)
private theorem c_011000000 : sieve F26 B26 SF26 n_011000000 = true := by decide +kernel
private theorem c_0110000010 : sieve F26 B26 SF26 n_0110000010 = true := by decide +kernel
private theorem c_0110000011 : sieve F26 B26 SF26 n_0110000011 = true := by decide +kernel
private theorem c_01100001 : sieve F26 B26 SF26 n_01100001 = true := by decide +kernel
private theorem c_011000100 : sieve F26 B26 SF26 n_011000100 = true := by decide +kernel
private theorem c_0110001010 : sieve F26 B26 SF26 n_0110001010 = true := by decide +kernel
private theorem c_0110001011 : sieve F26 B26 SF26 n_0110001011 = true := by decide +kernel
private theorem c_0110001100 : sieve F26 B26 SF26 n_0110001100 = true := by decide +kernel
private theorem c_0110001101 : sieve F26 B26 SF26 n_0110001101 = true := by decide +kernel
private theorem c_01100011100 : sieve F26 B26 SF26 n_01100011100 = true := by decide +kernel
private theorem c_01100011101 : sieve F26 B26 SF26 n_01100011101 = true := by decide +kernel
private theorem c_0110001111 : sieve F26 B26 SF26 n_0110001111 = true := by decide +kernel
private theorem c_01100100 : sieve F26 B26 SF26 n_01100100 = true := by decide +kernel
private theorem c_0110010100 : sieve F26 B26 SF26 n_0110010100 = true := by decide +kernel
private theorem c_0110010101 : sieve F26 B26 SF26 n_0110010101 = true := by decide +kernel
private theorem c_011001011 : sieve F26 B26 SF26 n_011001011 = true := by decide +kernel
private theorem c_0110011 : sieve F26 B26 SF26 n_0110011 = true := by decide +kernel
private theorem c_0110100000 : sieve F26 B26 SF26 n_0110100000 = true := by decide +kernel
private theorem c_0110100001 : sieve F26 B26 SF26 n_0110100001 = true := by decide +kernel
private theorem c_011010001 : sieve F26 B26 SF26 n_011010001 = true := by decide +kernel
private theorem c_01101001 : sieve F26 B26 SF26 n_01101001 = true := by decide +kernel
private theorem c_0110101 : sieve F26 B26 SF26 n_0110101 = true := by decide +kernel
private theorem c_0111110000 : sieve F26 B26 SF26 n_0111110000 = true := by decide +kernel
private theorem c_0111110001 : sieve F26 B26 SF26 n_0111110001 = true := by decide +kernel
private theorem c_011111001 : sieve F26 B26 SF26 n_011111001 = true := by decide +kernel
private theorem c_01111101 : sieve F26 B26 SF26 n_01111101 = true := by decide +kernel
private theorem c_0111111 : sieve F26 B26 SF26 n_0111111 = true := by decide +kernel
private theorem c_1000100 : sieve F26 B26 SF26 n_1000100 = true := by decide +kernel
private theorem c_1000101000 : sieve F26 B26 SF26 n_1000101000 = true := by decide +kernel
private theorem c_1000101001 : sieve F26 B26 SF26 n_1000101001 = true := by decide +kernel
private theorem c_100010101 : sieve F26 B26 SF26 n_100010101 = true := by decide +kernel
private theorem c_10001011 : sieve F26 B26 SF26 n_10001011 = true := by decide +kernel
private theorem c_1001010000 : sieve F26 B26 SF26 n_1001010000 = true := by decide +kernel
private theorem c_1001010001 : sieve F26 B26 SF26 n_1001010001 = true := by decide +kernel
private theorem c_100101001 : sieve F26 B26 SF26 n_100101001 = true := by decide +kernel
private theorem c_10010101 : sieve F26 B26 SF26 n_10010101 = true := by decide +kernel
private theorem c_1001011 : sieve F26 B26 SF26 n_1001011 = true := by decide +kernel
private theorem c_100110000 : sieve F26 B26 SF26 n_100110000 = true := by decide +kernel
private theorem c_1001100010 : sieve F26 B26 SF26 n_1001100010 = true := by decide +kernel
private theorem c_1001100011 : sieve F26 B26 SF26 n_1001100011 = true := by decide +kernel
private theorem c_10011001 : sieve F26 B26 SF26 n_10011001 = true := by decide +kernel
private theorem c_100110100 : sieve F26 B26 SF26 n_100110100 = true := by decide +kernel
private theorem c_1001101010 : sieve F26 B26 SF26 n_1001101010 = true := by decide +kernel
private theorem c_1001101011 : sieve F26 B26 SF26 n_1001101011 = true := by decide +kernel
private theorem c_1001101100 : sieve F26 B26 SF26 n_1001101100 = true := by decide +kernel
private theorem c_1001101101 : sieve F26 B26 SF26 n_1001101101 = true := by decide +kernel
private theorem c_1001101110 : sieve F26 B26 SF26 n_1001101110 = true := by decide +kernel
private theorem c_10011011110 : sieve F26 B26 SF26 n_10011011110 = true := by decide +kernel
private theorem c_10011011111 : sieve F26 B26 SF26 n_10011011111 = true := by decide +kernel
private theorem c_10011100 : sieve F26 B26 SF26 n_10011100 = true := by decide +kernel
private theorem c_1001110100 : sieve F26 B26 SF26 n_1001110100 = true := by decide +kernel
private theorem c_1001110101 : sieve F26 B26 SF26 n_1001110101 = true := by decide +kernel
private theorem c_100111011 : sieve F26 B26 SF26 n_100111011 = true := by decide +kernel
private theorem c_1001111 : sieve F26 B26 SF26 n_1001111 = true := by decide +kernel
private theorem c_1100 : sieve F26 B26 SF26 n_1100 = true := by decide +kernel
private theorem c_11010000 : sieve F26 B26 SF26 n_11010000 = true := by decide +kernel
private theorem c_110100010 : sieve F26 B26 SF26 n_110100010 = true := by decide +kernel
private theorem c_1101000110 : sieve F26 B26 SF26 n_1101000110 = true := by decide +kernel
private theorem c_1101000111 : sieve F26 B26 SF26 n_1101000111 = true := by decide +kernel
private theorem c_1101001 : sieve F26 B26 SF26 n_1101001 = true := by decide +kernel
private theorem c_1101100000 : sieve F26 B26 SF26 n_1101100000 = true := by decide +kernel
private theorem c_1101100001 : sieve F26 B26 SF26 n_1101100001 = true := by decide +kernel
private theorem c_110110001 : sieve F26 B26 SF26 n_110110001 = true := by decide +kernel
private theorem c_11011001 : sieve F26 B26 SF26 n_11011001 = true := by decide +kernel
private theorem c_1101101 : sieve F26 B26 SF26 n_1101101 = true := by decide +kernel
private theorem c_1101110000 : sieve F26 B26 SF26 n_1101110000 = true := by decide +kernel
private theorem c_1101110001 : sieve F26 B26 SF26 n_1101110001 = true := by decide +kernel
private theorem c_11011100100 : sieve F26 B26 SF26 n_11011100100 = true := by decide +kernel
private theorem c_11011100101 : sieve F26 B26 SF26 n_11011100101 = true := by decide +kernel
private theorem c_1101110011 : sieve F26 B26 SF26 n_1101110011 = true := by decide +kernel
private theorem c_1101110100 : sieve F26 B26 SF26 n_1101110100 = true := by decide +kernel
private theorem c_1101110101 : sieve F26 B26 SF26 n_1101110101 = true := by decide +kernel
private theorem c_110111011 : sieve F26 B26 SF26 n_110111011 = true := by decide +kernel
private theorem c_1101111000 : sieve F26 B26 SF26 n_1101111000 = true := by decide +kernel
private theorem c_1101111001 : sieve F26 B26 SF26 n_1101111001 = true := by decide +kernel
private theorem c_110111101 : sieve F26 B26 SF26 n_110111101 = true := by decide +kernel
private theorem c_11011111 : sieve F26 B26 SF26 n_11011111 = true := by decide +kernel
private theorem c_111000000 : sieve F26 B26 SF26 n_111000000 = true := by decide +kernel
private theorem c_1110000010 : sieve F26 B26 SF26 n_1110000010 = true := by decide +kernel
private theorem c_1110000011 : sieve F26 B26 SF26 n_1110000011 = true := by decide +kernel
private theorem c_11100001 : sieve F26 B26 SF26 n_11100001 = true := by decide +kernel
private theorem c_1110001 : sieve F26 B26 SF26 n_1110001 = true := by decide +kernel
private theorem c_1110010000 : sieve F26 B26 SF26 n_1110010000 = true := by decide +kernel
private theorem c_11100100010 : sieve F26 B26 SF26 n_11100100010 = true := by decide +kernel
private theorem c_11100100011 : sieve F26 B26 SF26 n_11100100011 = true := by decide +kernel
private theorem c_1110010010 : sieve F26 B26 SF26 n_1110010010 = true := by decide +kernel
private theorem c_1110010011 : sieve F26 B26 SF26 n_1110010011 = true := by decide +kernel
private theorem c_111001010 : sieve F26 B26 SF26 n_111001010 = true := by decide +kernel
private theorem c_1110010110 : sieve F26 B26 SF26 n_1110010110 = true := by decide +kernel
private theorem c_1110010111 : sieve F26 B26 SF26 n_1110010111 = true := by decide +kernel
private theorem c_111001100 : sieve F26 B26 SF26 n_111001100 = true := by decide +kernel
private theorem c_1110011010 : sieve F26 B26 SF26 n_1110011010 = true := by decide +kernel
private theorem c_1110011011 : sieve F26 B26 SF26 n_1110011011 = true := by decide +kernel
private theorem c_11100111 : sieve F26 B26 SF26 n_11100111 = true := by decide +kernel
private theorem c_11101 : sieve F26 B26 SF26 n_11101 = true := by decide +kernel
private theorem c_1111000 : sieve F26 B26 SF26 n_1111000 = true := by decide +kernel
private theorem c_1111001000 : sieve F26 B26 SF26 n_1111001000 = true := by decide +kernel
private theorem c_1111001001 : sieve F26 B26 SF26 n_1111001001 = true := by decide +kernel
private theorem c_111100101 : sieve F26 B26 SF26 n_111100101 = true := by decide +kernel
private theorem c_11110011 : sieve F26 B26 SF26 n_11110011 = true := by decide +kernel
private theorem c_11110100 : sieve F26 B26 SF26 n_11110100 = true := by decide +kernel
private theorem c_1111010100 : sieve F26 B26 SF26 n_1111010100 = true := by decide +kernel
private theorem c_1111010101 : sieve F26 B26 SF26 n_1111010101 = true := by decide +kernel
private theorem c_111101011 : sieve F26 B26 SF26 n_111101011 = true := by decide +kernel
private theorem c_1111011000 : sieve F26 B26 SF26 n_1111011000 = true := by decide +kernel
private theorem c_1111011001 : sieve F26 B26 SF26 n_1111011001 = true := by decide +kernel
private theorem c_11110110100 : sieve F26 B26 SF26 n_11110110100 = true := by decide +kernel
private theorem c_11110110101 : sieve F26 B26 SF26 n_11110110101 = true := by decide +kernel
private theorem c_1111011011 : sieve F26 B26 SF26 n_1111011011 = true := by decide +kernel
private theorem c_1111011100 : sieve F26 B26 SF26 n_1111011100 = true := by decide +kernel
private theorem c_1111011101 : sieve F26 B26 SF26 n_1111011101 = true := by decide +kernel
private theorem c_111101111 : sieve F26 B26 SF26 n_111101111 = true := by decide +kernel
private theorem c_111110000 : sieve F26 B26 SF26 n_111110000 = true := by decide +kernel
private theorem c_1111100010 : sieve F26 B26 SF26 n_1111100010 = true := by decide +kernel
private theorem c_1111100011 : sieve F26 B26 SF26 n_1111100011 = true := by decide +kernel
private theorem c_1111100100 : sieve F26 B26 SF26 n_1111100100 = true := by decide +kernel
private theorem c_1111100101 : sieve F26 B26 SF26 n_1111100101 = true := by decide +kernel
private theorem c_1111100110 : sieve F26 B26 SF26 n_1111100110 = true := by decide +kernel
private theorem c_11111001110 : sieve F26 B26 SF26 n_11111001110 = true := by decide +kernel
private theorem c_11111001111 : sieve F26 B26 SF26 n_11111001111 = true := by decide +kernel
private theorem c_11111010 : sieve F26 B26 SF26 n_11111010 = true := by decide +kernel
private theorem c_1111101100 : sieve F26 B26 SF26 n_1111101100 = true := by decide +kernel
private theorem c_1111101101 : sieve F26 B26 SF26 n_1111101101 = true := by decide +kernel
private theorem c_111110111 : sieve F26 B26 SF26 n_111110111 = true := by decide +kernel
private theorem c_111111000 : sieve F26 B26 SF26 n_111111000 = true := by decide +kernel
private theorem c_1111110010 : sieve F26 B26 SF26 n_1111110010 = true := by decide +kernel
private theorem c_1111110011 : sieve F26 B26 SF26 n_1111110011 = true := by decide +kernel
private theorem c_1111110100 : sieve F26 B26 SF26 n_1111110100 = true := by decide +kernel
private theorem c_1111110101 : sieve F26 B26 SF26 n_1111110101 = true := by decide +kernel
private theorem c_1111110110 : sieve F26 B26 SF26 n_1111110110 = true := by decide +kernel
private theorem c_11111101110 : sieve F26 B26 SF26 n_11111101110 = true := by decide +kernel
private theorem c_11111101111 : sieve F26 B26 SF26 n_11111101111 = true := by decide +kernel
private theorem c_1111111000 : sieve F26 B26 SF26 n_1111111000 = true := by decide +kernel
private theorem c_11111110010 : sieve F26 B26 SF26 n_11111110010 = true := by decide +kernel
private theorem c_11111110011 : sieve F26 B26 SF26 n_11111110011 = true := by decide +kernel
private theorem c_1111111010 : sieve F26 B26 SF26 n_1111111010 = true := by decide +kernel
private theorem c_1111111011 : sieve F26 B26 SF26 n_1111111011 = true := by decide +kernel
private theorem c_1111111100 : sieve F26 B26 SF26 n_1111111100 = true := by decide +kernel
private theorem c_11111111010 : sieve F26 B26 SF26 n_11111111010 = true := by decide +kernel
private theorem c_11111111011 : sieve F26 B26 SF26 n_11111111011 = true := by decide +kernel
private theorem c_11111111100 : sieve F26 B26 SF26 n_11111111100 = true := by decide +kernel
private theorem c_11111111101 : sieve F26 B26 SF26 n_11111111101 = true := by decide +kernel
private theorem c_11111111110 : sieve F26 B26 SF26 n_11111111110 = true := by decide +kernel
private theorem c_111111111110 : sieve F26 B26 SF26 n_111111111110 = true := by decide +kernel
private theorem c_111111111111 : sieve F26 B26 SF26 n_111111111111 = true := by decide +kernel

-- Bottom-up SubtreeCovered assembly
private lemma cov_00 : SubtreeCovered B26 n_00 :=
  covered_of_direct v_00 (by decide)
private lemma cov_010 : SubtreeCovered B26 n_010 :=
  covered_of_direct v_010 (by decide)
private lemma cov_011000000 : SubtreeCovered B26 n_011000000 :=
  covered_of_sieve81 v_011000000 (by decide) c_011000000
private lemma cov_0110000010 : SubtreeCovered B26 n_0110000010 :=
  covered_of_sieve81 v_0110000010 (by decide) c_0110000010
private lemma cov_0110000011 : SubtreeCovered B26 n_0110000011 :=
  covered_of_sieve81 v_0110000011 (by decide) c_0110000011
private lemma cov_011000001 : SubtreeCovered B26 n_011000001 :=
  covered_of_split cov_0110000010 cov_0110000011
private lemma cov_01100000 : SubtreeCovered B26 n_01100000 :=
  covered_of_split cov_011000000 cov_011000001
private lemma cov_01100001 : SubtreeCovered B26 n_01100001 :=
  covered_of_sieve81 v_01100001 (by decide) c_01100001
private lemma cov_0110000 : SubtreeCovered B26 n_0110000 :=
  covered_of_split cov_01100000 cov_01100001
private lemma cov_011000100 : SubtreeCovered B26 n_011000100 :=
  covered_of_sieve81 v_011000100 (by decide) c_011000100
private lemma cov_0110001010 : SubtreeCovered B26 n_0110001010 :=
  covered_of_sieve81 v_0110001010 (by decide) c_0110001010
private lemma cov_0110001011 : SubtreeCovered B26 n_0110001011 :=
  covered_of_sieve81 v_0110001011 (by decide) c_0110001011
private lemma cov_011000101 : SubtreeCovered B26 n_011000101 :=
  covered_of_split cov_0110001010 cov_0110001011
private lemma cov_01100010 : SubtreeCovered B26 n_01100010 :=
  covered_of_split cov_011000100 cov_011000101
private lemma cov_0110001100 : SubtreeCovered B26 n_0110001100 :=
  covered_of_sieve81 v_0110001100 (by decide) c_0110001100
private lemma cov_0110001101 : SubtreeCovered B26 n_0110001101 :=
  covered_of_sieve81 v_0110001101 (by decide) c_0110001101
private lemma cov_011000110 : SubtreeCovered B26 n_011000110 :=
  covered_of_split cov_0110001100 cov_0110001101
private lemma cov_01100011100 : SubtreeCovered B26 n_01100011100 :=
  covered_of_sieve81 v_01100011100 (by decide) c_01100011100
private lemma cov_01100011101 : SubtreeCovered B26 n_01100011101 :=
  covered_of_sieve81 v_01100011101 (by decide) c_01100011101
private lemma cov_0110001110 : SubtreeCovered B26 n_0110001110 :=
  covered_of_split cov_01100011100 cov_01100011101
private lemma cov_0110001111 : SubtreeCovered B26 n_0110001111 :=
  covered_of_sieve81 v_0110001111 (by decide) c_0110001111
private lemma cov_011000111 : SubtreeCovered B26 n_011000111 :=
  covered_of_split cov_0110001110 cov_0110001111
private lemma cov_01100011 : SubtreeCovered B26 n_01100011 :=
  covered_of_split cov_011000110 cov_011000111
private lemma cov_0110001 : SubtreeCovered B26 n_0110001 :=
  covered_of_split cov_01100010 cov_01100011
private lemma cov_011000 : SubtreeCovered B26 n_011000 :=
  covered_of_split cov_0110000 cov_0110001
private lemma cov_01100100 : SubtreeCovered B26 n_01100100 :=
  covered_of_sieve81 v_01100100 (by decide) c_01100100
private lemma cov_0110010100 : SubtreeCovered B26 n_0110010100 :=
  covered_of_sieve81 v_0110010100 (by decide) c_0110010100
private lemma cov_0110010101 : SubtreeCovered B26 n_0110010101 :=
  covered_of_sieve81 v_0110010101 (by decide) c_0110010101
private lemma cov_011001010 : SubtreeCovered B26 n_011001010 :=
  covered_of_split cov_0110010100 cov_0110010101
private lemma cov_011001011 : SubtreeCovered B26 n_011001011 :=
  covered_of_sieve81 v_011001011 (by decide) c_011001011
private lemma cov_01100101 : SubtreeCovered B26 n_01100101 :=
  covered_of_split cov_011001010 cov_011001011
private lemma cov_0110010 : SubtreeCovered B26 n_0110010 :=
  covered_of_split cov_01100100 cov_01100101
private lemma cov_0110011 : SubtreeCovered B26 n_0110011 :=
  covered_of_sieve81 v_0110011 (by decide) c_0110011
private lemma cov_011001 : SubtreeCovered B26 n_011001 :=
  covered_of_split cov_0110010 cov_0110011
private lemma cov_01100 : SubtreeCovered B26 n_01100 :=
  covered_of_split cov_011000 cov_011001
private lemma cov_0110100000 : SubtreeCovered B26 n_0110100000 :=
  covered_of_sieve81 v_0110100000 (by decide) c_0110100000
private lemma cov_0110100001 : SubtreeCovered B26 n_0110100001 :=
  covered_of_sieve81 v_0110100001 (by decide) c_0110100001
private lemma cov_011010000 : SubtreeCovered B26 n_011010000 :=
  covered_of_split cov_0110100000 cov_0110100001
private lemma cov_011010001 : SubtreeCovered B26 n_011010001 :=
  covered_of_sieve81 v_011010001 (by decide) c_011010001
private lemma cov_01101000 : SubtreeCovered B26 n_01101000 :=
  covered_of_split cov_011010000 cov_011010001
private lemma cov_01101001 : SubtreeCovered B26 n_01101001 :=
  covered_of_sieve81 v_01101001 (by decide) c_01101001
private lemma cov_0110100 : SubtreeCovered B26 n_0110100 :=
  covered_of_split cov_01101000 cov_01101001
private lemma cov_0110101 : SubtreeCovered B26 n_0110101 :=
  covered_of_sieve81 v_0110101 (by decide) c_0110101
private lemma cov_011010 : SubtreeCovered B26 n_011010 :=
  covered_of_split cov_0110100 cov_0110101
private lemma cov_011011 : SubtreeCovered B26 n_011011 :=
  covered_of_direct v_011011 (by decide)
private lemma cov_01101 : SubtreeCovered B26 n_01101 :=
  covered_of_split cov_011010 cov_011011
private lemma cov_0110 : SubtreeCovered B26 n_0110 :=
  covered_of_split cov_01100 cov_01101
private lemma cov_01110 : SubtreeCovered B26 n_01110 :=
  covered_of_direct v_01110 (by decide)
private lemma cov_011110 : SubtreeCovered B26 n_011110 :=
  covered_of_direct v_011110 (by decide)
private lemma cov_0111110000 : SubtreeCovered B26 n_0111110000 :=
  covered_of_sieve81 v_0111110000 (by decide) c_0111110000
private lemma cov_0111110001 : SubtreeCovered B26 n_0111110001 :=
  covered_of_sieve81 v_0111110001 (by decide) c_0111110001
private lemma cov_011111000 : SubtreeCovered B26 n_011111000 :=
  covered_of_split cov_0111110000 cov_0111110001
private lemma cov_011111001 : SubtreeCovered B26 n_011111001 :=
  covered_of_sieve81 v_011111001 (by decide) c_011111001
private lemma cov_01111100 : SubtreeCovered B26 n_01111100 :=
  covered_of_split cov_011111000 cov_011111001
private lemma cov_01111101 : SubtreeCovered B26 n_01111101 :=
  covered_of_sieve81 v_01111101 (by decide) c_01111101
private lemma cov_0111110 : SubtreeCovered B26 n_0111110 :=
  covered_of_split cov_01111100 cov_01111101
private lemma cov_0111111 : SubtreeCovered B26 n_0111111 :=
  covered_of_sieve81 v_0111111 (by decide) c_0111111
private lemma cov_011111 : SubtreeCovered B26 n_011111 :=
  covered_of_split cov_0111110 cov_0111111
private lemma cov_01111 : SubtreeCovered B26 n_01111 :=
  covered_of_split cov_011110 cov_011111
private lemma cov_0111 : SubtreeCovered B26 n_0111 :=
  covered_of_split cov_01110 cov_01111
private lemma cov_011 : SubtreeCovered B26 n_011 :=
  covered_of_split cov_0110 cov_0111
private lemma cov_01 : SubtreeCovered B26 n_01 :=
  covered_of_split cov_010 cov_011
private lemma cov_0 : SubtreeCovered B26 n_0 :=
  covered_of_split cov_00 cov_01
private lemma cov_10000 : SubtreeCovered B26 n_10000 :=
  covered_of_direct v_10000 (by decide)
private lemma cov_1000100 : SubtreeCovered B26 n_1000100 :=
  covered_of_sieve81 v_1000100 (by decide) c_1000100
private lemma cov_1000101000 : SubtreeCovered B26 n_1000101000 :=
  covered_of_sieve81 v_1000101000 (by decide) c_1000101000
private lemma cov_1000101001 : SubtreeCovered B26 n_1000101001 :=
  covered_of_sieve81 v_1000101001 (by decide) c_1000101001
private lemma cov_100010100 : SubtreeCovered B26 n_100010100 :=
  covered_of_split cov_1000101000 cov_1000101001
private lemma cov_100010101 : SubtreeCovered B26 n_100010101 :=
  covered_of_sieve81 v_100010101 (by decide) c_100010101
private lemma cov_10001010 : SubtreeCovered B26 n_10001010 :=
  covered_of_split cov_100010100 cov_100010101
private lemma cov_10001011 : SubtreeCovered B26 n_10001011 :=
  covered_of_sieve81 v_10001011 (by decide) c_10001011
private lemma cov_1000101 : SubtreeCovered B26 n_1000101 :=
  covered_of_split cov_10001010 cov_10001011
private lemma cov_100010 : SubtreeCovered B26 n_100010 :=
  covered_of_split cov_1000100 cov_1000101
private lemma cov_100011 : SubtreeCovered B26 n_100011 :=
  covered_of_direct v_100011 (by decide)
private lemma cov_10001 : SubtreeCovered B26 n_10001 :=
  covered_of_split cov_100010 cov_100011
private lemma cov_1000 : SubtreeCovered B26 n_1000 :=
  covered_of_split cov_10000 cov_10001
private lemma cov_100100 : SubtreeCovered B26 n_100100 :=
  covered_of_direct v_100100 (by decide)
private lemma cov_1001010000 : SubtreeCovered B26 n_1001010000 :=
  covered_of_sieve81 v_1001010000 (by decide) c_1001010000
private lemma cov_1001010001 : SubtreeCovered B26 n_1001010001 :=
  covered_of_sieve81 v_1001010001 (by decide) c_1001010001
private lemma cov_100101000 : SubtreeCovered B26 n_100101000 :=
  covered_of_split cov_1001010000 cov_1001010001
private lemma cov_100101001 : SubtreeCovered B26 n_100101001 :=
  covered_of_sieve81 v_100101001 (by decide) c_100101001
private lemma cov_10010100 : SubtreeCovered B26 n_10010100 :=
  covered_of_split cov_100101000 cov_100101001
private lemma cov_10010101 : SubtreeCovered B26 n_10010101 :=
  covered_of_sieve81 v_10010101 (by decide) c_10010101
private lemma cov_1001010 : SubtreeCovered B26 n_1001010 :=
  covered_of_split cov_10010100 cov_10010101
private lemma cov_1001011 : SubtreeCovered B26 n_1001011 :=
  covered_of_sieve81 v_1001011 (by decide) c_1001011
private lemma cov_100101 : SubtreeCovered B26 n_100101 :=
  covered_of_split cov_1001010 cov_1001011
private lemma cov_10010 : SubtreeCovered B26 n_10010 :=
  covered_of_split cov_100100 cov_100101
private lemma cov_100110000 : SubtreeCovered B26 n_100110000 :=
  covered_of_sieve81 v_100110000 (by decide) c_100110000
private lemma cov_1001100010 : SubtreeCovered B26 n_1001100010 :=
  covered_of_sieve81 v_1001100010 (by decide) c_1001100010
private lemma cov_1001100011 : SubtreeCovered B26 n_1001100011 :=
  covered_of_sieve81 v_1001100011 (by decide) c_1001100011
private lemma cov_100110001 : SubtreeCovered B26 n_100110001 :=
  covered_of_split cov_1001100010 cov_1001100011
private lemma cov_10011000 : SubtreeCovered B26 n_10011000 :=
  covered_of_split cov_100110000 cov_100110001
private lemma cov_10011001 : SubtreeCovered B26 n_10011001 :=
  covered_of_sieve81 v_10011001 (by decide) c_10011001
private lemma cov_1001100 : SubtreeCovered B26 n_1001100 :=
  covered_of_split cov_10011000 cov_10011001
private lemma cov_100110100 : SubtreeCovered B26 n_100110100 :=
  covered_of_sieve81 v_100110100 (by decide) c_100110100
private lemma cov_1001101010 : SubtreeCovered B26 n_1001101010 :=
  covered_of_sieve81 v_1001101010 (by decide) c_1001101010
private lemma cov_1001101011 : SubtreeCovered B26 n_1001101011 :=
  covered_of_sieve81 v_1001101011 (by decide) c_1001101011
private lemma cov_100110101 : SubtreeCovered B26 n_100110101 :=
  covered_of_split cov_1001101010 cov_1001101011
private lemma cov_10011010 : SubtreeCovered B26 n_10011010 :=
  covered_of_split cov_100110100 cov_100110101
private lemma cov_1001101100 : SubtreeCovered B26 n_1001101100 :=
  covered_of_sieve81 v_1001101100 (by decide) c_1001101100
private lemma cov_1001101101 : SubtreeCovered B26 n_1001101101 :=
  covered_of_sieve81 v_1001101101 (by decide) c_1001101101
private lemma cov_100110110 : SubtreeCovered B26 n_100110110 :=
  covered_of_split cov_1001101100 cov_1001101101
private lemma cov_1001101110 : SubtreeCovered B26 n_1001101110 :=
  covered_of_sieve81 v_1001101110 (by decide) c_1001101110
private lemma cov_10011011110 : SubtreeCovered B26 n_10011011110 :=
  covered_of_sieve81 v_10011011110 (by decide) c_10011011110
private lemma cov_10011011111 : SubtreeCovered B26 n_10011011111 :=
  covered_of_sieve81 v_10011011111 (by decide) c_10011011111
private lemma cov_1001101111 : SubtreeCovered B26 n_1001101111 :=
  covered_of_split cov_10011011110 cov_10011011111
private lemma cov_100110111 : SubtreeCovered B26 n_100110111 :=
  covered_of_split cov_1001101110 cov_1001101111
private lemma cov_10011011 : SubtreeCovered B26 n_10011011 :=
  covered_of_split cov_100110110 cov_100110111
private lemma cov_1001101 : SubtreeCovered B26 n_1001101 :=
  covered_of_split cov_10011010 cov_10011011
private lemma cov_100110 : SubtreeCovered B26 n_100110 :=
  covered_of_split cov_1001100 cov_1001101
private lemma cov_10011100 : SubtreeCovered B26 n_10011100 :=
  covered_of_sieve81 v_10011100 (by decide) c_10011100
private lemma cov_1001110100 : SubtreeCovered B26 n_1001110100 :=
  covered_of_sieve81 v_1001110100 (by decide) c_1001110100
private lemma cov_1001110101 : SubtreeCovered B26 n_1001110101 :=
  covered_of_sieve81 v_1001110101 (by decide) c_1001110101
private lemma cov_100111010 : SubtreeCovered B26 n_100111010 :=
  covered_of_split cov_1001110100 cov_1001110101
private lemma cov_100111011 : SubtreeCovered B26 n_100111011 :=
  covered_of_sieve81 v_100111011 (by decide) c_100111011
private lemma cov_10011101 : SubtreeCovered B26 n_10011101 :=
  covered_of_split cov_100111010 cov_100111011
private lemma cov_1001110 : SubtreeCovered B26 n_1001110 :=
  covered_of_split cov_10011100 cov_10011101
private lemma cov_1001111 : SubtreeCovered B26 n_1001111 :=
  covered_of_sieve81 v_1001111 (by decide) c_1001111
private lemma cov_100111 : SubtreeCovered B26 n_100111 :=
  covered_of_split cov_1001110 cov_1001111
private lemma cov_10011 : SubtreeCovered B26 n_10011 :=
  covered_of_split cov_100110 cov_100111
private lemma cov_1001 : SubtreeCovered B26 n_1001 :=
  covered_of_split cov_10010 cov_10011
private lemma cov_100 : SubtreeCovered B26 n_100 :=
  covered_of_split cov_1000 cov_1001
private lemma cov_101 : SubtreeCovered B26 n_101 :=
  covered_of_direct v_101 (by decide)
private lemma cov_10 : SubtreeCovered B26 n_10 :=
  covered_of_split cov_100 cov_101
private lemma cov_1100 : SubtreeCovered B26 n_1100 :=
  covered_of_sieve81 v_1100 (by decide) c_1100
private lemma cov_11010000 : SubtreeCovered B26 n_11010000 :=
  covered_of_sieve81 v_11010000 (by decide) c_11010000
private lemma cov_110100010 : SubtreeCovered B26 n_110100010 :=
  covered_of_sieve81 v_110100010 (by decide) c_110100010
private lemma cov_1101000110 : SubtreeCovered B26 n_1101000110 :=
  covered_of_sieve81 v_1101000110 (by decide) c_1101000110
private lemma cov_1101000111 : SubtreeCovered B26 n_1101000111 :=
  covered_of_sieve81 v_1101000111 (by decide) c_1101000111
private lemma cov_110100011 : SubtreeCovered B26 n_110100011 :=
  covered_of_split cov_1101000110 cov_1101000111
private lemma cov_11010001 : SubtreeCovered B26 n_11010001 :=
  covered_of_split cov_110100010 cov_110100011
private lemma cov_1101000 : SubtreeCovered B26 n_1101000 :=
  covered_of_split cov_11010000 cov_11010001
private lemma cov_1101001 : SubtreeCovered B26 n_1101001 :=
  covered_of_sieve81 v_1101001 (by decide) c_1101001
private lemma cov_110100 : SubtreeCovered B26 n_110100 :=
  covered_of_split cov_1101000 cov_1101001
private lemma cov_110101 : SubtreeCovered B26 n_110101 :=
  covered_of_direct v_110101 (by decide)
private lemma cov_11010 : SubtreeCovered B26 n_11010 :=
  covered_of_split cov_110100 cov_110101
private lemma cov_1101100000 : SubtreeCovered B26 n_1101100000 :=
  covered_of_sieve81 v_1101100000 (by decide) c_1101100000
private lemma cov_1101100001 : SubtreeCovered B26 n_1101100001 :=
  covered_of_sieve81 v_1101100001 (by decide) c_1101100001
private lemma cov_110110000 : SubtreeCovered B26 n_110110000 :=
  covered_of_split cov_1101100000 cov_1101100001
private lemma cov_110110001 : SubtreeCovered B26 n_110110001 :=
  covered_of_sieve81 v_110110001 (by decide) c_110110001
private lemma cov_11011000 : SubtreeCovered B26 n_11011000 :=
  covered_of_split cov_110110000 cov_110110001
private lemma cov_11011001 : SubtreeCovered B26 n_11011001 :=
  covered_of_sieve81 v_11011001 (by decide) c_11011001
private lemma cov_1101100 : SubtreeCovered B26 n_1101100 :=
  covered_of_split cov_11011000 cov_11011001
private lemma cov_1101101 : SubtreeCovered B26 n_1101101 :=
  covered_of_sieve81 v_1101101 (by decide) c_1101101
private lemma cov_110110 : SubtreeCovered B26 n_110110 :=
  covered_of_split cov_1101100 cov_1101101
private lemma cov_1101110000 : SubtreeCovered B26 n_1101110000 :=
  covered_of_sieve81 v_1101110000 (by decide) c_1101110000
private lemma cov_1101110001 : SubtreeCovered B26 n_1101110001 :=
  covered_of_sieve81 v_1101110001 (by decide) c_1101110001
private lemma cov_110111000 : SubtreeCovered B26 n_110111000 :=
  covered_of_split cov_1101110000 cov_1101110001
private lemma cov_11011100100 : SubtreeCovered B26 n_11011100100 :=
  covered_of_sieve81 v_11011100100 (by decide) c_11011100100
private lemma cov_11011100101 : SubtreeCovered B26 n_11011100101 :=
  covered_of_sieve81 v_11011100101 (by decide) c_11011100101
private lemma cov_1101110010 : SubtreeCovered B26 n_1101110010 :=
  covered_of_split cov_11011100100 cov_11011100101
private lemma cov_1101110011 : SubtreeCovered B26 n_1101110011 :=
  covered_of_sieve81 v_1101110011 (by decide) c_1101110011
private lemma cov_110111001 : SubtreeCovered B26 n_110111001 :=
  covered_of_split cov_1101110010 cov_1101110011
private lemma cov_11011100 : SubtreeCovered B26 n_11011100 :=
  covered_of_split cov_110111000 cov_110111001
private lemma cov_1101110100 : SubtreeCovered B26 n_1101110100 :=
  covered_of_sieve81 v_1101110100 (by decide) c_1101110100
private lemma cov_1101110101 : SubtreeCovered B26 n_1101110101 :=
  covered_of_sieve81 v_1101110101 (by decide) c_1101110101
private lemma cov_110111010 : SubtreeCovered B26 n_110111010 :=
  covered_of_split cov_1101110100 cov_1101110101
private lemma cov_110111011 : SubtreeCovered B26 n_110111011 :=
  covered_of_sieve81 v_110111011 (by decide) c_110111011
private lemma cov_11011101 : SubtreeCovered B26 n_11011101 :=
  covered_of_split cov_110111010 cov_110111011
private lemma cov_1101110 : SubtreeCovered B26 n_1101110 :=
  covered_of_split cov_11011100 cov_11011101
private lemma cov_1101111000 : SubtreeCovered B26 n_1101111000 :=
  covered_of_sieve81 v_1101111000 (by decide) c_1101111000
private lemma cov_1101111001 : SubtreeCovered B26 n_1101111001 :=
  covered_of_sieve81 v_1101111001 (by decide) c_1101111001
private lemma cov_110111100 : SubtreeCovered B26 n_110111100 :=
  covered_of_split cov_1101111000 cov_1101111001
private lemma cov_110111101 : SubtreeCovered B26 n_110111101 :=
  covered_of_sieve81 v_110111101 (by decide) c_110111101
private lemma cov_11011110 : SubtreeCovered B26 n_11011110 :=
  covered_of_split cov_110111100 cov_110111101
private lemma cov_11011111 : SubtreeCovered B26 n_11011111 :=
  covered_of_sieve81 v_11011111 (by decide) c_11011111
private lemma cov_1101111 : SubtreeCovered B26 n_1101111 :=
  covered_of_split cov_11011110 cov_11011111
private lemma cov_110111 : SubtreeCovered B26 n_110111 :=
  covered_of_split cov_1101110 cov_1101111
private lemma cov_11011 : SubtreeCovered B26 n_11011 :=
  covered_of_split cov_110110 cov_110111
private lemma cov_1101 : SubtreeCovered B26 n_1101 :=
  covered_of_split cov_11010 cov_11011
private lemma cov_110 : SubtreeCovered B26 n_110 :=
  covered_of_split cov_1100 cov_1101
private lemma cov_111000000 : SubtreeCovered B26 n_111000000 :=
  covered_of_sieve81 v_111000000 (by decide) c_111000000
private lemma cov_1110000010 : SubtreeCovered B26 n_1110000010 :=
  covered_of_sieve81 v_1110000010 (by decide) c_1110000010
private lemma cov_1110000011 : SubtreeCovered B26 n_1110000011 :=
  covered_of_sieve81 v_1110000011 (by decide) c_1110000011
private lemma cov_111000001 : SubtreeCovered B26 n_111000001 :=
  covered_of_split cov_1110000010 cov_1110000011
private lemma cov_11100000 : SubtreeCovered B26 n_11100000 :=
  covered_of_split cov_111000000 cov_111000001
private lemma cov_11100001 : SubtreeCovered B26 n_11100001 :=
  covered_of_sieve81 v_11100001 (by decide) c_11100001
private lemma cov_1110000 : SubtreeCovered B26 n_1110000 :=
  covered_of_split cov_11100000 cov_11100001
private lemma cov_1110001 : SubtreeCovered B26 n_1110001 :=
  covered_of_sieve81 v_1110001 (by decide) c_1110001
private lemma cov_111000 : SubtreeCovered B26 n_111000 :=
  covered_of_split cov_1110000 cov_1110001
private lemma cov_1110010000 : SubtreeCovered B26 n_1110010000 :=
  covered_of_sieve81 v_1110010000 (by decide) c_1110010000
private lemma cov_11100100010 : SubtreeCovered B26 n_11100100010 :=
  covered_of_sieve81 v_11100100010 (by decide) c_11100100010
private lemma cov_11100100011 : SubtreeCovered B26 n_11100100011 :=
  covered_of_sieve81 v_11100100011 (by decide) c_11100100011
private lemma cov_1110010001 : SubtreeCovered B26 n_1110010001 :=
  covered_of_split cov_11100100010 cov_11100100011
private lemma cov_111001000 : SubtreeCovered B26 n_111001000 :=
  covered_of_split cov_1110010000 cov_1110010001
private lemma cov_1110010010 : SubtreeCovered B26 n_1110010010 :=
  covered_of_sieve81 v_1110010010 (by decide) c_1110010010
private lemma cov_1110010011 : SubtreeCovered B26 n_1110010011 :=
  covered_of_sieve81 v_1110010011 (by decide) c_1110010011
private lemma cov_111001001 : SubtreeCovered B26 n_111001001 :=
  covered_of_split cov_1110010010 cov_1110010011
private lemma cov_11100100 : SubtreeCovered B26 n_11100100 :=
  covered_of_split cov_111001000 cov_111001001
private lemma cov_111001010 : SubtreeCovered B26 n_111001010 :=
  covered_of_sieve81 v_111001010 (by decide) c_111001010
private lemma cov_1110010110 : SubtreeCovered B26 n_1110010110 :=
  covered_of_sieve81 v_1110010110 (by decide) c_1110010110
private lemma cov_1110010111 : SubtreeCovered B26 n_1110010111 :=
  covered_of_sieve81 v_1110010111 (by decide) c_1110010111
private lemma cov_111001011 : SubtreeCovered B26 n_111001011 :=
  covered_of_split cov_1110010110 cov_1110010111
private lemma cov_11100101 : SubtreeCovered B26 n_11100101 :=
  covered_of_split cov_111001010 cov_111001011
private lemma cov_1110010 : SubtreeCovered B26 n_1110010 :=
  covered_of_split cov_11100100 cov_11100101
private lemma cov_111001100 : SubtreeCovered B26 n_111001100 :=
  covered_of_sieve81 v_111001100 (by decide) c_111001100
private lemma cov_1110011010 : SubtreeCovered B26 n_1110011010 :=
  covered_of_sieve81 v_1110011010 (by decide) c_1110011010
private lemma cov_1110011011 : SubtreeCovered B26 n_1110011011 :=
  covered_of_sieve81 v_1110011011 (by decide) c_1110011011
private lemma cov_111001101 : SubtreeCovered B26 n_111001101 :=
  covered_of_split cov_1110011010 cov_1110011011
private lemma cov_11100110 : SubtreeCovered B26 n_11100110 :=
  covered_of_split cov_111001100 cov_111001101
private lemma cov_11100111 : SubtreeCovered B26 n_11100111 :=
  covered_of_sieve81 v_11100111 (by decide) c_11100111
private lemma cov_1110011 : SubtreeCovered B26 n_1110011 :=
  covered_of_split cov_11100110 cov_11100111
private lemma cov_111001 : SubtreeCovered B26 n_111001 :=
  covered_of_split cov_1110010 cov_1110011
private lemma cov_11100 : SubtreeCovered B26 n_11100 :=
  covered_of_split cov_111000 cov_111001
private lemma cov_11101 : SubtreeCovered B26 n_11101 :=
  covered_of_sieve81 v_11101 (by decide) c_11101
private lemma cov_1110 : SubtreeCovered B26 n_1110 :=
  covered_of_split cov_11100 cov_11101
private lemma cov_1111000 : SubtreeCovered B26 n_1111000 :=
  covered_of_sieve81 v_1111000 (by decide) c_1111000
private lemma cov_1111001000 : SubtreeCovered B26 n_1111001000 :=
  covered_of_sieve81 v_1111001000 (by decide) c_1111001000
private lemma cov_1111001001 : SubtreeCovered B26 n_1111001001 :=
  covered_of_sieve81 v_1111001001 (by decide) c_1111001001
private lemma cov_111100100 : SubtreeCovered B26 n_111100100 :=
  covered_of_split cov_1111001000 cov_1111001001
private lemma cov_111100101 : SubtreeCovered B26 n_111100101 :=
  covered_of_sieve81 v_111100101 (by decide) c_111100101
private lemma cov_11110010 : SubtreeCovered B26 n_11110010 :=
  covered_of_split cov_111100100 cov_111100101
private lemma cov_11110011 : SubtreeCovered B26 n_11110011 :=
  covered_of_sieve81 v_11110011 (by decide) c_11110011
private lemma cov_1111001 : SubtreeCovered B26 n_1111001 :=
  covered_of_split cov_11110010 cov_11110011
private lemma cov_111100 : SubtreeCovered B26 n_111100 :=
  covered_of_split cov_1111000 cov_1111001
private lemma cov_11110100 : SubtreeCovered B26 n_11110100 :=
  covered_of_sieve81 v_11110100 (by decide) c_11110100
private lemma cov_1111010100 : SubtreeCovered B26 n_1111010100 :=
  covered_of_sieve81 v_1111010100 (by decide) c_1111010100
private lemma cov_1111010101 : SubtreeCovered B26 n_1111010101 :=
  covered_of_sieve81 v_1111010101 (by decide) c_1111010101
private lemma cov_111101010 : SubtreeCovered B26 n_111101010 :=
  covered_of_split cov_1111010100 cov_1111010101
private lemma cov_111101011 : SubtreeCovered B26 n_111101011 :=
  covered_of_sieve81 v_111101011 (by decide) c_111101011
private lemma cov_11110101 : SubtreeCovered B26 n_11110101 :=
  covered_of_split cov_111101010 cov_111101011
private lemma cov_1111010 : SubtreeCovered B26 n_1111010 :=
  covered_of_split cov_11110100 cov_11110101
private lemma cov_1111011000 : SubtreeCovered B26 n_1111011000 :=
  covered_of_sieve81 v_1111011000 (by decide) c_1111011000
private lemma cov_1111011001 : SubtreeCovered B26 n_1111011001 :=
  covered_of_sieve81 v_1111011001 (by decide) c_1111011001
private lemma cov_111101100 : SubtreeCovered B26 n_111101100 :=
  covered_of_split cov_1111011000 cov_1111011001
private lemma cov_11110110100 : SubtreeCovered B26 n_11110110100 :=
  covered_of_sieve81 v_11110110100 (by decide) c_11110110100
private lemma cov_11110110101 : SubtreeCovered B26 n_11110110101 :=
  covered_of_sieve81 v_11110110101 (by decide) c_11110110101
private lemma cov_1111011010 : SubtreeCovered B26 n_1111011010 :=
  covered_of_split cov_11110110100 cov_11110110101
private lemma cov_1111011011 : SubtreeCovered B26 n_1111011011 :=
  covered_of_sieve81 v_1111011011 (by decide) c_1111011011
private lemma cov_111101101 : SubtreeCovered B26 n_111101101 :=
  covered_of_split cov_1111011010 cov_1111011011
private lemma cov_11110110 : SubtreeCovered B26 n_11110110 :=
  covered_of_split cov_111101100 cov_111101101
private lemma cov_1111011100 : SubtreeCovered B26 n_1111011100 :=
  covered_of_sieve81 v_1111011100 (by decide) c_1111011100
private lemma cov_1111011101 : SubtreeCovered B26 n_1111011101 :=
  covered_of_sieve81 v_1111011101 (by decide) c_1111011101
private lemma cov_111101110 : SubtreeCovered B26 n_111101110 :=
  covered_of_split cov_1111011100 cov_1111011101
private lemma cov_111101111 : SubtreeCovered B26 n_111101111 :=
  covered_of_sieve81 v_111101111 (by decide) c_111101111
private lemma cov_11110111 : SubtreeCovered B26 n_11110111 :=
  covered_of_split cov_111101110 cov_111101111
private lemma cov_1111011 : SubtreeCovered B26 n_1111011 :=
  covered_of_split cov_11110110 cov_11110111
private lemma cov_111101 : SubtreeCovered B26 n_111101 :=
  covered_of_split cov_1111010 cov_1111011
private lemma cov_11110 : SubtreeCovered B26 n_11110 :=
  covered_of_split cov_111100 cov_111101
private lemma cov_111110000 : SubtreeCovered B26 n_111110000 :=
  covered_of_sieve81 v_111110000 (by decide) c_111110000
private lemma cov_1111100010 : SubtreeCovered B26 n_1111100010 :=
  covered_of_sieve81 v_1111100010 (by decide) c_1111100010
private lemma cov_1111100011 : SubtreeCovered B26 n_1111100011 :=
  covered_of_sieve81 v_1111100011 (by decide) c_1111100011
private lemma cov_111110001 : SubtreeCovered B26 n_111110001 :=
  covered_of_split cov_1111100010 cov_1111100011
private lemma cov_11111000 : SubtreeCovered B26 n_11111000 :=
  covered_of_split cov_111110000 cov_111110001
private lemma cov_1111100100 : SubtreeCovered B26 n_1111100100 :=
  covered_of_sieve81 v_1111100100 (by decide) c_1111100100
private lemma cov_1111100101 : SubtreeCovered B26 n_1111100101 :=
  covered_of_sieve81 v_1111100101 (by decide) c_1111100101
private lemma cov_111110010 : SubtreeCovered B26 n_111110010 :=
  covered_of_split cov_1111100100 cov_1111100101
private lemma cov_1111100110 : SubtreeCovered B26 n_1111100110 :=
  covered_of_sieve81 v_1111100110 (by decide) c_1111100110
private lemma cov_11111001110 : SubtreeCovered B26 n_11111001110 :=
  covered_of_sieve81 v_11111001110 (by decide) c_11111001110
private lemma cov_11111001111 : SubtreeCovered B26 n_11111001111 :=
  covered_of_sieve81 v_11111001111 (by decide) c_11111001111
private lemma cov_1111100111 : SubtreeCovered B26 n_1111100111 :=
  covered_of_split cov_11111001110 cov_11111001111
private lemma cov_111110011 : SubtreeCovered B26 n_111110011 :=
  covered_of_split cov_1111100110 cov_1111100111
private lemma cov_11111001 : SubtreeCovered B26 n_11111001 :=
  covered_of_split cov_111110010 cov_111110011
private lemma cov_1111100 : SubtreeCovered B26 n_1111100 :=
  covered_of_split cov_11111000 cov_11111001
private lemma cov_11111010 : SubtreeCovered B26 n_11111010 :=
  covered_of_sieve81 v_11111010 (by decide) c_11111010
private lemma cov_1111101100 : SubtreeCovered B26 n_1111101100 :=
  covered_of_sieve81 v_1111101100 (by decide) c_1111101100
private lemma cov_1111101101 : SubtreeCovered B26 n_1111101101 :=
  covered_of_sieve81 v_1111101101 (by decide) c_1111101101
private lemma cov_111110110 : SubtreeCovered B26 n_111110110 :=
  covered_of_split cov_1111101100 cov_1111101101
private lemma cov_111110111 : SubtreeCovered B26 n_111110111 :=
  covered_of_sieve81 v_111110111 (by decide) c_111110111
private lemma cov_11111011 : SubtreeCovered B26 n_11111011 :=
  covered_of_split cov_111110110 cov_111110111
private lemma cov_1111101 : SubtreeCovered B26 n_1111101 :=
  covered_of_split cov_11111010 cov_11111011
private lemma cov_111110 : SubtreeCovered B26 n_111110 :=
  covered_of_split cov_1111100 cov_1111101
private lemma cov_111111000 : SubtreeCovered B26 n_111111000 :=
  covered_of_sieve81 v_111111000 (by decide) c_111111000
private lemma cov_1111110010 : SubtreeCovered B26 n_1111110010 :=
  covered_of_sieve81 v_1111110010 (by decide) c_1111110010
private lemma cov_1111110011 : SubtreeCovered B26 n_1111110011 :=
  covered_of_sieve81 v_1111110011 (by decide) c_1111110011
private lemma cov_111111001 : SubtreeCovered B26 n_111111001 :=
  covered_of_split cov_1111110010 cov_1111110011
private lemma cov_11111100 : SubtreeCovered B26 n_11111100 :=
  covered_of_split cov_111111000 cov_111111001
private lemma cov_1111110100 : SubtreeCovered B26 n_1111110100 :=
  covered_of_sieve81 v_1111110100 (by decide) c_1111110100
private lemma cov_1111110101 : SubtreeCovered B26 n_1111110101 :=
  covered_of_sieve81 v_1111110101 (by decide) c_1111110101
private lemma cov_111111010 : SubtreeCovered B26 n_111111010 :=
  covered_of_split cov_1111110100 cov_1111110101
private lemma cov_1111110110 : SubtreeCovered B26 n_1111110110 :=
  covered_of_sieve81 v_1111110110 (by decide) c_1111110110
private lemma cov_11111101110 : SubtreeCovered B26 n_11111101110 :=
  covered_of_sieve81 v_11111101110 (by decide) c_11111101110
private lemma cov_11111101111 : SubtreeCovered B26 n_11111101111 :=
  covered_of_sieve81 v_11111101111 (by decide) c_11111101111
private lemma cov_1111110111 : SubtreeCovered B26 n_1111110111 :=
  covered_of_split cov_11111101110 cov_11111101111
private lemma cov_111111011 : SubtreeCovered B26 n_111111011 :=
  covered_of_split cov_1111110110 cov_1111110111
private lemma cov_11111101 : SubtreeCovered B26 n_11111101 :=
  covered_of_split cov_111111010 cov_111111011
private lemma cov_1111110 : SubtreeCovered B26 n_1111110 :=
  covered_of_split cov_11111100 cov_11111101
private lemma cov_1111111000 : SubtreeCovered B26 n_1111111000 :=
  covered_of_sieve81 v_1111111000 (by decide) c_1111111000
private lemma cov_11111110010 : SubtreeCovered B26 n_11111110010 :=
  covered_of_sieve81 v_11111110010 (by decide) c_11111110010
private lemma cov_11111110011 : SubtreeCovered B26 n_11111110011 :=
  covered_of_sieve81 v_11111110011 (by decide) c_11111110011
private lemma cov_1111111001 : SubtreeCovered B26 n_1111111001 :=
  covered_of_split cov_11111110010 cov_11111110011
private lemma cov_111111100 : SubtreeCovered B26 n_111111100 :=
  covered_of_split cov_1111111000 cov_1111111001
private lemma cov_1111111010 : SubtreeCovered B26 n_1111111010 :=
  covered_of_sieve81 v_1111111010 (by decide) c_1111111010
private lemma cov_1111111011 : SubtreeCovered B26 n_1111111011 :=
  covered_of_sieve81 v_1111111011 (by decide) c_1111111011
private lemma cov_111111101 : SubtreeCovered B26 n_111111101 :=
  covered_of_split cov_1111111010 cov_1111111011
private lemma cov_11111110 : SubtreeCovered B26 n_11111110 :=
  covered_of_split cov_111111100 cov_111111101
private lemma cov_1111111100 : SubtreeCovered B26 n_1111111100 :=
  covered_of_sieve81 v_1111111100 (by decide) c_1111111100
private lemma cov_11111111010 : SubtreeCovered B26 n_11111111010 :=
  covered_of_sieve81 v_11111111010 (by decide) c_11111111010
private lemma cov_11111111011 : SubtreeCovered B26 n_11111111011 :=
  covered_of_sieve81 v_11111111011 (by decide) c_11111111011
private lemma cov_1111111101 : SubtreeCovered B26 n_1111111101 :=
  covered_of_split cov_11111111010 cov_11111111011
private lemma cov_111111110 : SubtreeCovered B26 n_111111110 :=
  covered_of_split cov_1111111100 cov_1111111101
private lemma cov_11111111100 : SubtreeCovered B26 n_11111111100 :=
  covered_of_sieve81 v_11111111100 (by decide) c_11111111100
private lemma cov_11111111101 : SubtreeCovered B26 n_11111111101 :=
  covered_of_sieve81 v_11111111101 (by decide) c_11111111101
private lemma cov_1111111110 : SubtreeCovered B26 n_1111111110 :=
  covered_of_split cov_11111111100 cov_11111111101
private lemma cov_11111111110 : SubtreeCovered B26 n_11111111110 :=
  covered_of_sieve81 v_11111111110 (by decide) c_11111111110
private lemma cov_111111111110 : SubtreeCovered B26 n_111111111110 :=
  covered_of_sieve81 v_111111111110 (by decide) c_111111111110
private lemma cov_111111111111 : SubtreeCovered B26 n_111111111111 :=
  covered_of_sieve81 v_111111111111 (by decide) c_111111111111
private lemma cov_11111111111 : SubtreeCovered B26 n_11111111111 :=
  covered_of_split cov_111111111110 cov_111111111111
private lemma cov_1111111111 : SubtreeCovered B26 n_1111111111 :=
  covered_of_split cov_11111111110 cov_11111111111
private lemma cov_111111111 : SubtreeCovered B26 n_111111111 :=
  covered_of_split cov_1111111110 cov_1111111111
private lemma cov_11111111 : SubtreeCovered B26 n_11111111 :=
  covered_of_split cov_111111110 cov_111111111
private lemma cov_1111111 : SubtreeCovered B26 n_1111111 :=
  covered_of_split cov_11111110 cov_11111111
private lemma cov_111111 : SubtreeCovered B26 n_111111 :=
  covered_of_split cov_1111110 cov_1111111
private lemma cov_11111 : SubtreeCovered B26 n_11111 :=
  covered_of_split cov_111110 cov_111111
private lemma cov_1111 : SubtreeCovered B26 n_1111 :=
  covered_of_split cov_11110 cov_11111
private lemma cov_111 : SubtreeCovered B26 n_111 :=
  covered_of_split cov_1110 cov_1111
private lemma cov_11 : SubtreeCovered B26 n_11 :=
  covered_of_split cov_110 cov_111
private lemma cov_1 : SubtreeCovered B26 n_1 :=
  covered_of_split cov_10 cov_11
private lemma cov_root : SubtreeCovered B26 rootNode :=
  covered_of_split cov_0 cov_1

/-- Unconditional verification of the Collatz conjecture below `2 ^ 26` (`67,108,864`). -/
theorem verifiedBelow_2pow26 : VerifiedBelow (2 ^ 26) :=
  verifiedBelow_of_rootCovered cov_root

/-- Unconditional verification of the Collatz conjecture below `2 ^ 25` (`33,554,432`). -/
theorem verifiedBelow_2pow25 : VerifiedBelow (2 ^ 25) :=
  verifiedBelow_mono verifiedBelow_2pow26 (by decide)

/-- Unconditional verification of the Collatz conjecture below `10,000,000`. -/
theorem verifiedBelow_10000000 : VerifiedBelow 10000000 :=
  verifiedBelow_mono verifiedBelow_2pow26 (by decide)

/-- Unconditional verification of the Collatz conjecture below `4,638,827` (for `NoMCyclesUpTo 17`). -/
theorem verifiedBelow_4638827 : VerifiedBelow 4638827 :=
  verifiedBelow_mono verifiedBelow_2pow26 (by decide)

/-- Unconditional verification of the Collatz conjecture below `769,460` (for `NoMCyclesUpTo 14`). -/
theorem verifiedBelow_769460 : VerifiedBelow 769460 :=
  verifiedBelow_mono verifiedBelow_2pow26 (by decide)

end Collatz.ResidueSieve
