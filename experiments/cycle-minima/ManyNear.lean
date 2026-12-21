import Std

/-! A kernel-checked separation for every odd-step count from 1 through 19999. -/
namespace ManyRise

/-- The power-of-two bracket is certified at each index.
A wrong guess cannot make the test unsound. -/
private def atIndex (k e : Nat) : Prop :=
  2^e ≤ 3^k ∧ 3^k < 2^(e+1) ∧
    13 * 2^(e+1) ≤ (2^(e+1) - 3^k) * max 36000 (2^(k/682) - 1)

private instance (k e : Nat) : Decidable (atIndex k e) := by
  unfold atIndex
  infer_instance

private def next (k e : Nat) : Nat :=
  if 2^(e+2) ≤ (3 : Nat)^(k+1) then e+2 else e+1

private def check : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n+1, s, e => decide (atIndex s e) && check n (s+1) (next s e)

private theorem and_parts {a b : Bool} (h : (a && b) = true) :
    a = true ∧ b = true := by
  cases a
  · exact nomatch h
  · exact ⟨rfl, h⟩

private theorem check_sound (n s e : Nat) (h : check n s e = true)
    (k : Nat) (lo : s ≤ k) (hi : k < s + n) : ∃ j, atIndex k j := by
  induction n generalizing s e with
  | zero => exact False.elim (Nat.not_lt_of_ge lo hi)
  | succ n ih =>
    have hs : decide (atIndex s e) = true ∧ check n (s+1) (next s e) = true := and_parts h
    cases Nat.lt_or_eq_of_le lo with
    | inl hlt =>
      have hhi : k < (s+1) + n := (Nat.succ_add s n).symm ▸ hi
      exact ih (s+1) (next s e) hs.2 hlt hhi
    | inr heq => exact ⟨e, heq ▸ of_decide_eq_true hs.1⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 32000000 in
private theorem first_half : check 8500 1 1 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 32000000 in
private theorem second_half : check 11499 8501 13473 = true := by decide +kernel

private theorem succ_gap {x y : Nat} (h : y ≤ x) : x.succ - y = (x-y).succ := by
  induction y generalizing x with
  | zero => rfl
  | succ y ih =>
    cases x with
    | zero => exact absurd h (Nat.not_succ_le_zero _)
    | succ x =>
      rw [Nat.succ_sub_succ, Nat.succ_sub_succ x]
      exact ih (Nat.le_of_succ_le_succ h)

private theorem extend_gap {u v w m : Nat} (h : w < u) (hu : u ≤ v)
    (hm : 13 ≤ m) (hg : 13 * u ≤ (u - w) * m) :
    13 * v ≤ (v - w) * m := by
  induction hu with
  | refl => exact hg
  | step hle ih =>
    rw [Nat.mul_succ, succ_gap (Nat.le_trans (Nat.le_of_lt h) hle), Nat.succ_mul (_ - w) m]
    exact Nat.add_le_add ih hm

/-- A certificate at the first power of two above 3^K suffices at every
    larger power because each unit of increase adds m to the right side. -/
theorem near (K D m : Nat) (hk : 1 ≤ K) (hb : K < 20000) (hd : 3^K < 2^D)
    (hm : 36000 ≤ m) (hg : 2^(K/682) ≤ m+1) :
    13 * 2^D ≤ (2^D - 3^K) * m := by
  obtain ⟨e,he,hlo,hsep⟩ : ∃ e, atIndex K e := by
    by_cases h : K < 8501
    · exact check_sound 8500 1 1 first_half K hk h
    · exact check_sound 11499 8501 13473 second_half K (Nat.le_of_not_gt h) hb
  have he' : e+1 ≤ D := by
    apply Nat.lt_of_not_ge
    intro h
    have hl : 2^D ≤ (2 : Nat)^e := Nat.pow_le_pow_right (by decide) h
    exact Nat.not_lt_of_ge (Nat.le_trans hl he) hd
  have hp : 2^(e+1) ≤ (2 : Nat)^D := Nat.pow_le_pow_right (by decide) he'
  have hmin : max 36000 (2^(K/682) - 1) ≤ m := by
    rw [Nat.max_def]
    by_cases h : 36000 ≤ 2^(K/682) - 1
    · rw [if_pos h]
      exact Nat.pred_le_pred hg
    · rw [if_neg h]
      exact hm
  have hnear := Nat.le_trans hsep (Nat.mul_le_mul_left _ hmin)
  exact extend_gap hlo hp (Nat.le_trans (by decide : 13 ≤ 36000) hm) hnear

end ManyRise
