import Collatz.PeriodElevenRepeat

/-!
# Translating synchronized inverse families

A shared source translation preserves the two affine records. Once
one state lands on a power of two, a lower bound on the other state
gives an explicit interval of different finite outcomes.
-/

namespace Collatz.PeriodEleven.Inverse

open Collatz.Affine Collatz.Cycles

/-- The two states and ranks at a common later time. -/
def record (x L a b X Y : ℕ) : Prop :=
  oddCount x L = a ∧ oddCount (3*x) L = b ∧
  T₁^[L] x = X ∧ T₁^[L] (3*x) = Y

theorem lift_record {x L a b X Y : ℕ} (h : record x L a b X Y) (k : ℕ) :
    record (x+2^L*k) L a b (X+3^a*k) (Y+3^(b+1)*k) := by
  obtain ⟨hx, hy, hl, hr⟩ := h
  unfold record
  rw [show 3*(x+2^L*k) = 3*x+2^L*(3*k) by ring]
  have one (v m : ℕ) : oddCount (v+2^L*m) L = oddCount v L := by
    apply oddCount_eq_of_modEq
    unfold Nat.ModEq
    simp
  rw [one, one, iterate_add_two_pow_mul, iterate_add_two_pow_mul, hx, hy, hl, hr,
    pow_succ, mul_assoc]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem prefix_fixed (x L k i : ℕ) (hi : i ≤ L) :
    oddCount (x+2^L*k) i = oddCount x i ∧ numer (x+2^L*k) i = numer x i := by
  have h : x+2^L*k ≡ x [MOD 2^i] := by
    apply Nat.ModEq.of_dvd (pow_dvd_pow 2 hi)
    unfold Nat.ModEq
    simp
  exact ⟨oddCount_eq_of_modEq h, numer_eq_of_modEq h⟩

theorem prior_hit {u q t : ℕ} (ht : t ≤ q) (h : T₁^[t] u = 1) :
    T₁^[q] u ≤ 2 := by
  rw [← Nat.sub_add_cancel ht, Function.iterate_add_apply, h]
  have h' := (iterate_T₁_one_two (q-t)).1
  omega

theorem lower_bound (x n : ℕ) : x ≤ 2^n*T₁^[n] x := by
  rw [two_pow_mul_iterate]
  have h := Nat.mul_le_mul_right x (show 1 ≤ 3^oddCount x n from (show 0 < 3^oddCount x n by positivity))
  omega

theorem power_path {m i : ℕ} (hi : i ≤ m) : T₁^[i] (2^m) = 2^(m-i) := by
  induction i generalizing m with
  | zero => simp
  | succ i ih =>
    cases m with
    | zero => omega
    | succ k =>
      rw [Function.iterate_succ_apply, pow_succ, T₁_even (by simp),
        Nat.mul_div_cancel _ (by decide : 0 < 2)]
      simpa using ih (m := k) (by omega)

theorem delay {u v q m D : ℕ} (hm : 2 ≤ m)
    (left : T₁^[q] u = 2^m) (right : 2^(m+D) < T₁^[q] v) :
    T₁^[q+m] u = 1 ∧ (∀ t < q+m, T₁^[t] u ≠ 1) ∧
    ∀ t ≤ q+m+D, T₁^[t] v ≠ 1 := by
  have h2 : 2 < 2^m :=
    lt_of_lt_of_le (by decide : 2 < 2^2) (Nat.pow_le_pow_right (by decide) hm)
  have h3 := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right m D)
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.add_comm, Function.iterate_add_apply, left, power_path (le_refl _)]
    simp
  · intro t ht e
    by_cases he : t ≤ q
    · have h := prior_hit he e
      omega
    have hi : t-q ≤ m := by omega
    have H : T₁^[t-q] (T₁^[q] u) = 1 := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : q ≤ t), e]
    rw [left, power_path hi] at H
    have hk := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ m-(t-q))
    omega
  · intro t ht e
    by_cases he : t ≤ q
    · have h := prior_hit he e
      omega
    have hl := lower_bound (T₁^[q] v) (t-q)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : q ≤ t), e,
        mul_one] at hl
    have hk := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : t-q ≤ m+D)
    omega

theorem translated_delay {x q a b X Y k m D : ℕ}
    (h : record x q a b X Y) (hm : 2 ≤ m)
    (land : X+3^a*k = 2^m) (big : X ≤ 3^a*k)
    (gap : a+D+1 ≤ b+1) :
    let u := x+2^q*k
    T₁^[q+m] u = 1 ∧ (∀ t < q+m, T₁^[t] u ≠ 1) ∧
    ∀ t ≤ q+m+D, T₁^[t] (3*u) ≠ 1 := by
  obtain ⟨_, _, hl, hr⟩ := lift_record h k
  apply delay hm (hl.trans land)
  rw [hr, pow_add, ← land]
  have hg := Nat.mul_le_mul_right k (Nat.pow_le_pow_right (by decide : 0 < 3) gap)
  have hb := Nat.pow_le_pow_left (by decide : 2 ≤ 3) D
  have hpos : 0 < 3^a*k := by
    have hh : 0 < 2^m := by positivity
    omega
  calc
    _ ≤ (3^a*k + 3^a*k)*2^D := Nat.mul_le_mul_right _ (Nat.add_le_add_right big _)
    _ ≤ (3^a*k + 3^a*k)*3^D := Nat.mul_le_mul_left _ hb
    _ < 3^(a+D+1)*k := by
      rw [pow_succ, pow_add]
      nlinarith [Nat.mul_pos hpos (show 0 < 3^D by positivity)]
    _ ≤ Y+3^(b+1)*k := hg.trans (Nat.le_add_left _ _)

/-- An even run and an odd run, read in parallel. -/
theorem run {x y m v z : ℕ} (left : x = 2^m*v) (right : y+1 = 2^m*z) :
    T₁^[m] x = v ∧ T₁^[m] y + 1 = 3^m*z := by
  induction m generalizing x y z with
  | zero => simpa using And.intro left right
  | succ m ih =>
    rw [pow_succ, mul_right_comm] at left right
    have he : x%2 = 0 := by omega
    have ho : y%2 = 1 := by omega
    have hx : T₁ x = 2^m*v := by rw [T₁_even he]; omega
    have hy : T₁ y+1 = 2^m*(3*z) := by
      rw [T₁_odd ho, mul_left_comm]
      omega
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, pow_succ, mul_assoc]
    exact ih hx hy

/-- The gap-one record gives an exact transfer at any matched lift. -/
theorem transfer {x q a X Y k m v : ℕ}
    (h : record x q a a X Y) (off : Y+1 = 3*X) (land : X+3^a*k = 2^m*v) :
    let u := x+2^q*k
    T₁^[q+m] u = v ∧ T₁^[q+m] (3*u) + 1 = 3^(m+1)*v := by
  obtain ⟨_, _, hl, hr⟩ := lift_record h k
  have h' : T₁^[q] (3*(x+2^q*k))+1 = 2^m*(3*v) := by
    rw [hr, pow_succ, ← show 3*(2^m*v) = 2^m*(3*v) by ring, ← land]
    linear_combination off
  dsimp
  rw [Nat.add_comm q, Function.iterate_add_apply, Function.iterate_add_apply,
    pow_succ, mul_assoc]
  exact run (hl.trans land) h'

/-- The surviving label in this implication is an infinite one. -/
theorem opposite {x q a X Y k m v : ℕ}
    (h : record x q a a X Y) (off : Y+1 = 3*X) (land : X+3^a*k = 2^m*v)
    (hit : ∃ n, T₁^[n] v = 1)
    (miss : Zero.permanent (3^(m+1)*v-1)) :
    let u := x+2^q*k
    (∃ t, T₁^[t] u = 1) ∧ Zero.permanent (3*u) := by
  obtain ⟨hl, hr⟩ := transfer h off land
  obtain ⟨n,hn⟩ := hit
  let u := x+2^q*k
  have hy : Zero.permanent (T₁^[q+m] (3*u)) := by
    rwa [show T₁^[q+m] (3*u) = 3^(m+1)*v-1 by dsimp [u]; omega]
  refine ⟨⟨n+(q+m), ?_⟩, ?_, ?_⟩
  · rw [Function.iterate_add_apply, hl, hn]
  · change 0 < 3*u
    by_contra! hh
    have he : 3*u = 0 := Nat.eq_zero_of_le_zero hh
    have hv : T₁^[q+m] (3*u) = 0 := by
      rw [he]
      exact Function.iterate_fixed (show T₁ 0 = 0 by rfl) _
    exact (Nat.ne_of_gt hy.1) hv
  · intro t he
    have hw := hy.2 t
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, he] at hw
    have hx := hy.2 (t+1)
    rw [Function.iterate_succ_apply', ← Function.iterate_add_apply,
        Nat.add_comm, Function.iterate_add_apply, he] at hx
    rcases (iterate_T₁_one_two (q+m)).1 with hh|hh
    · exact hw hh
    · rw [hh] at hx
      exact hx rfl

end Collatz.PeriodEleven.Inverse
