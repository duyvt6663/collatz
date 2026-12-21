import Std

/-! Kernel-checked finite portion of the bound for lcm(1, …, n). -/
namespace Hanson

def initialLCM : Nat → Nat
  | 0 => 1
  | n+1 => Nat.lcm (initialLCM n) (n+1)

/-- Test the next `k` indices starting at `s`, carrying the current lcm. -/
private def check : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k+1, s, v => decide (v ≤ 3^s) && check k (s+1) (Nat.lcm v (s+1))

private theorem and_parts {a b : Bool} (h : (a && b) = true) :
    a = true ∧ b = true := by
  cases a
  · exact nomatch h
  · exact ⟨rfl, h⟩

private theorem check_sound (k s : Nat)
    (h : check k s (initialLCM s) = true)
    (n : Nat) (lo : s ≤ n) (hi : n < s + k) : initialLCM n ≤ 3^n := by
  induction k generalizing s with
  | zero => exact False.elim (Nat.not_lt_of_ge lo hi)
  | succ k ih =>
    have hs : decide (initialLCM s ≤ 3^s) = true ∧
        check k (s+1) (initialLCM (s+1)) = true := and_parts h
    cases Nat.lt_or_eq_of_le lo with
    | inl hlt =>
      have hhi : n < (s+1) + k := (Nat.succ_add s k).symm ▸ hi
      exact ih (s+1) hs.2 hlt hhi
    | inr heq => exact heq ▸ of_decide_eq_true hs.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem passed : check 2500 0 1 = true := by decide +kernel

theorem small (n : Nat) (hn : n < 2500) : initialLCM n ≤ 3^n :=
  check_sound 2500 0 passed n (Nat.zero_le n) hn

end Hanson
