import Std

/-!
A gap clock T increases by at least one per step. The moving test at
slope 2-a/b fails only on strict inequality. The previous date then
determines the entire overshoot up to the remainder of a*j modulo b.
-/
namespace Collatz.RestartStudy.MovingBoundary

def Failed (T : Nat → Nat) (a b j : Nat) : Prop :=
  b*T j + a*j < b*(2*j)

def First (T : Nat → Nat) (a b j : Nat) : Prop :=
  0 < j ∧ Failed T a b j ∧ ∀ i, i < j → ¬ Failed T a b i

variable {T : Nat → Nat} {a b i j L s : Nat}

theorem early (before : a*j < b) :
    Failed T a b j ↔ T j < 2*j := by
  unfold Failed
  constructor
  · intro h
    exact Nat.lt_of_mul_lt_mul_left (by omega : b*T j < b*(2*j))
  intro h
  have p := Nat.mul_le_mul_left b (show T j + 1 ≤ 2*j by omega)
  rw [Nat.mul_add, Nat.mul_one] at p
  omega

theorem order (first : First T 0 b i)
    (second : First T a b j) : i ≤ j := by
  by_cases h : j < i
  · have n := first.2.2 j h
    have y := second.2.1
    unfold Failed at n y
    simp only [Nat.zero_mul] at n
    omega
  omega

theorem exact_date (incr : ∀ t, T t + 1 ≤ T (t+1))
    (first : First T a b j) :
    b*(T j+1)+a*j = b*(2*j)+(a*j)%b := by
  cases j with
  | zero => exact False.elim (Nat.lt_irrefl _ first.1)
  | succ t =>
    have prev := first.2.2 t (by omega)
    have f := first.2.1
    have inc := Nat.mul_le_mul_left b (incr t)
    unfold Failed at prev f
    rw [Nat.mul_succ a, Nat.mul_succ 2, Nat.mul_add b _ 2, Nat.mul_two] at f
    rw [Nat.mul_add, Nat.mul_one] at inc
    let x := b*(T (t+1)+1)+a*(t+1)
    have bounds : b*(2*(t+1)) ≤ x ∧ x < b*(2*(t+1))+b := by
      dsimp [x]
      rw [Nat.mul_add b (T (t+1)) 1, Nat.mul_one, Nat.mul_succ a, Nat.mul_succ 2,
          Nat.mul_add b _ 2, Nat.mul_two]
      omega
    let r := x - b*(2*(t+1))
    have e : x = b*(2*(t+1))+r := by dsimp [r]; omega
    have hr : r < b := by dsimp [r]; omega
    have m : x % b = r := by rw [e, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr]
    have k : x % b = (a*(t+1)) % b := Nat.mul_add_mod_self_left _ _ _
    rw [← k,m]
    exact e

theorem critical_date (incr : ∀ t, T t + 1 ≤ T (t+1))
    (first : First T 0 1 j) : T j + 1 = 2*j := by
  have e := exact_date incr first
  simpa using e

/-- If a fresh centered sum has reached the negative of the floor at
the end of the allowed delay, the moving test has already failed. -/
theorem delay (pos : 0 < b) (within : s ≤ L)
    (clock : T (i+s)+1 + a*(i+L)/b = 2*(i+s)) : Failed T a b (i+s) := by
  have high := Nat.lt_mul_div_succ (a*(i+L)) pos
  have low := Nat.mul_le_mul_left a (show i+s ≤ i+L by omega)
  unfold Failed
  rw [← clock, Nat.mul_add b _ (a*(i+L)/b), Nat.mul_add b (T (i+s)) 1, Nat.mul_one]
  rw [Nat.mul_succ] at high
  omega

/-- Either the remainder moves linearly or the half-open interval
contains a positive multiple of b. -/
theorem boundary (pos : 0 < b) (h : i ≤ j) :
    (a*j)%b = (a*i)%b + a*(j-i) ∨
    ∃ m, 0 < m ∧ a*i < b*m ∧ b*m ≤ a*j := by
  have l := Nat.mul_le_mul_left a h
  by_cases e : a*i/b = a*j/b
  · left
    have f := Nat.mod_add_div (a*i) b
    have g := Nat.mod_add_div (a*j) b
    rw [e] at f
    rw [Nat.mul_sub]
    omega
  right
  have d : a*i/b < a*j/b := by
    have w : a*i/b ≤ a*j/b := Nat.div_le_div_right l
    omega
  refine ⟨a*i/b+1, Nat.succ_pos _, Nat.lt_mul_div_succ _ pos, ?_⟩
  exact Nat.le_trans (Nat.mul_le_mul_left b d) (Nat.mul_div_le _ _)

end Collatz.RestartStudy.MovingBoundary
