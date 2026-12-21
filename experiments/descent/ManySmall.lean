import Collatz.Statements

/-! Every positive start below 36000 reaches one. Only the initial segment
    down to a strictly smaller value needs a numerical check. -/
namespace ManyRise
open Collatz

private def below (m : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x < m)
  | n+1, x => decide (x < m) || below m n (T₁ x)

private def test : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, m => below m 134 (T₁ m) && test n (m+1)

private def blocks : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, m => test 500 m && blocks n (m+500)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 32000000 in
private theorem verified : blocks 72 2 = true := by decide +kernel

private theorem below_sound (n x m : ℕ) (h : below m n x = true) :
    ∃ i, T₁^[i] x < m := by
  induction n generalizing x with
  | zero => exact ⟨0, of_decide_eq_true h⟩
  | succ n ih =>
    rw [below, Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨0, of_decide_eq_true h⟩
    · obtain ⟨i,hi⟩ := ih (T₁ x) h
      exact ⟨i+1, by rw [Function.iterate_succ_apply]; exact hi⟩

private theorem test_sound (n s : ℕ) (h : test n s = true)
    (m : ℕ) (lo : s ≤ m) (hi : m < s+n) : ∃ i, T₁^[i] m < m := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rw [test, Bool.and_eq_true] at h
    by_cases he : s = m
    · subst s
      obtain ⟨i,hi⟩ := below_sound _ _ _ h.1
      exact ⟨i+1, by rw [Function.iterate_succ_apply]; exact hi⟩
    · exact ih (s+1) h.2 (by omega) (by omega)

private theorem blocks_sound (n s : ℕ) (h : blocks n s = true)
    (m : ℕ) (lo : s ≤ m) (hi : m < s+500*n) : ∃ i, T₁^[i] m < m := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rw [blocks, Bool.and_eq_true] at h
    by_cases he : m < s+500
    · exact test_sound 500 s h.1 m lo he
    · exact ih (s+500) h.2 (by omega) (by omega)

private theorem positive (m : ℕ) (hm : 0 < m) (i : ℕ) : 0 < T₁^[i] m := by
  induction i with
  | zero => exact hm
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    generalize T₁^[i] m = v at ih ⊢
    unfold T₁
    split_ifs <;> omega

theorem small_hit (m : ℕ) (hm : 0 < m) (hsmall : m < 36000) : ∃ i, T₁^[i] m = 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases he : m = 1
    · exact ⟨0, he⟩
    obtain ⟨i,hi⟩ := blocks_sound 72 2 verified m (by omega) (by omega)
    obtain ⟨j,hj⟩ := ih _ hi (positive _ hm i) (hi.trans hsmall)
    exact ⟨j+i, by rw [Function.iterate_add_apply]; exact hj⟩

private theorem loop (i : ℕ) : T₁^[i] 1 = 1 ∨ T₁^[i] 1 = 2 := by
  induction i with
  | zero => exact Or.inl rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h|h
    · rw [h]
      exact Or.inr rfl
    · rw [h]
      exact Or.inl rfl

theorem small_return (m d : ℕ) (hm : 0 < m) (hsmall : m < 36000) (hd : 0 < d)
    (hodd : m % 2 = 1) (hr : T₁^[d] m = m) : m = 1 := by
  obtain ⟨i,hi⟩ := small_hit m hm hsmall
  have hit := loop (d*i-i)
  rw [← hi, ← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left i hd),
    Function.iterate_mul, Function.iterate_fixed hr] at hit
  omega

end ManyRise
