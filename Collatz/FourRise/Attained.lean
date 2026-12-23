import Collatz.FourRise.Replay

/-!
# Lower bounds from explicit inputs

Each witness is checked independently of the search. An upper bound of
the same size then gives the exact maximum, including at the input cutoff.
-/
namespace Collatz.FourRise

/-- A concrete check of the exact number of odd steps in r + 1 runs. -/
def exactSteps : ℕ → ℕ → ℕ → Bool
  | 0, b, x =>
    splitChecked (Nat.add x 1) fun i _ => Nat.beq i b
  | r+1, b, x =>
    splitChecked (Nat.add x 1) fun i w =>
    Nat.ble i b &&
    splitChecked (Nat.sub (Nat.mul (Nat.pow 3 i) w) 1) fun _ y =>
    exactSteps r (Nat.sub b i) y

theorem exactSteps_sound {r b x : ℕ} (ok : exactSteps r b x = true) :
    steps (r+1) x = b := by
  induction r generalizing b x with
  | zero =>
    rw [exactSteps] at ok
    simp only [steps, Nat.add_zero]
    exact Nat.eq_of_beq_eq_true (splitChecked_sound ok)
  | succ r ih =>
    rw [exactSteps] at ok
    have h := splitChecked_sound ok
    simp only [Bool.and_eq_true] at h
    have ha : rise x ≤ b := Nat.le_of_ble_eq_true h.1
    have ht : exactSteps r (b - rise x) (next x) = true := splitChecked_sound h.2
    rw [steps, ih ht, Nat.add_sub_of_le ha]

def Attained (N B : ℕ) : Prop := ∃ x : ℕ, x%2 = 1 ∧ x < 2^N ∧ steps 4 x = B

theorem attained_of_check {N B x : ℕ} (ho : x%2 = 1) (hx : x < 2^N)
    (h : exactSteps 3 B x = true) : Attained N B :=
  ⟨x, ho, hx, exactSteps_sound h⟩

end Collatz.FourRise
