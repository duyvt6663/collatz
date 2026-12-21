import Std

/-! A kernel-checked separation of powers for short three-rise cycles. -/
namespace ThreeRise

/-- The lower end of the power-of-two bracket is certified at each index.
A wrong guess cannot make the test unsound. -/
private def atIndex (k e : Nat) : Prop :=
  2^e ≤ 3^k ∧ 4 * 3^k < (2^(e+1) - 3^k) * max 350 (2^(k/7) - 1)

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
private theorem passed : check 10497 3 4 = true := by decide +kernel

/-- At every possible total odd count below 10500 the first power of two
strictly above 3^k already leaves too much space for such a minimum. -/
theorem short (k d m : Nat) (hk : 3 ≤ k) (hb : k < 10500) (hd : 3^k < 2^d)
    (hm : 350 ≤ m) (hg : 2^(k/7) ≤ m+1) :
    4 * 3^k < (2^d - 3^k) * m := by
  obtain ⟨e, he, hsep⟩ := check_sound 10497 3 4 passed k hk hb
  have he' : e+1 ≤ d := by
    apply Nat.lt_of_not_ge
    intro h
    have hl : 2^d ≤ (2 : Nat)^e := Nat.pow_le_pow_right (by decide) h
    exact Nat.not_lt_of_ge (Nat.le_trans hl he) hd
  have hp : 2^(e+1) ≤ (2 : Nat)^d := Nat.pow_le_pow_right (by decide) he'
  have hmin : max 350 (2^(k/7) - 1) ≤ m := by
    rw [Nat.max_def]
    by_cases h : 350 ≤ 2^(k/7) - 1
    · rw [if_pos h]
      exact Nat.pred_le_pred hg
    · rw [if_neg h]
      exact hm
  exact Nat.lt_of_lt_of_le hsep (Nat.mul_le_mul (Nat.sub_le_sub_right hp _) hmin)

end ThreeRise
