import Collatz.PeriodElevenZero

/-!
# One outcome rule across lifts

Finite components of the conditional transfer. A window of parity
steps can be hidden from the reported block totals without losing
its count or its endpoint. The final comparison may use different
elapsed times for two entries.
-/

namespace Collatz.PeriodEleven.Genuine

open Finset Collatz.Affine Collatz.Cycles

/-- The exact progression left by a class and a binary word. -/
theorem stride (u n d q : ℕ) :
    let x := u + 2^n * (3^d * q)
    oddCount x n = oddCount u n ∧
    T₁^[n] x = T₁^[n] u + 3^(oddCount u n + d) * q := by
  dsimp
  constructor
  · apply oddCount_eq_of_modEq
    unfold Nat.ModEq
    simp
  · rw [iterate_add_two_pow_mul, pow_add, mul_assoc]

/-- If time t is hidden inside a larger count interval, the remaining
test only needs the endpoint and count of that segment. -/
theorem block {α : Type*} (u t v : ℕ) (F : ℕ → ℕ → α) :
    F (oddCount u (t+v)) (T₁^[t+v] u) =
      F (oddCount u t + oddCount (T₁^[t] u) v) (T₁^[v] (T₁^[t] u)) := by
  rw [oddCount_add, ← Function.iterate_add_apply, Nat.add_comm v t]

def agrees (f : ℕ → Bool) (x n : ℕ) : Prop :=
  ∀ t < n, f (T₁^[t] x) = f (T₁^[t+1] x)

theorem carry {f : ℕ → Bool} {x n : ℕ} (h : agrees f x n)
    (t : ℕ) (ht : t ≤ n) : f x = f (T₁^[t] x) := by
  induction t with
  | zero => rfl
  | succ t ih => exact (ih (by omega)).trans (h t ht)

/-- In a common assignment the two compared ages need not agree. -/
theorem meet {f : ℕ → Bool} {x y n m s t : ℕ}
    (hx : agrees f x n) (hy : agrees f y m)
    (hs : s ≤ n) (ht : t ≤ m) (eq : T₁^[s] x = T₁^[t] y) : f x = f y :=
  (carry hx s hs).trans ((congrArg f eq).trans (carry hy t ht).symm)

/-- The actual property of hitting one respects every observed edge. -/
def hits (x : ℕ) : Prop := ∃ t : ℕ, T₁^[t] x = 1

theorem next_hit (x : ℕ) : hits x ↔ hits (T₁ x) := by
  constructor
  · rintro ⟨_ | t, h⟩
    · change x = 1 at h
      subst x
      exact ⟨1, rfl⟩
    · exact ⟨t, by rw [← Function.iterate_succ_apply]; exact h⟩
  · rintro ⟨t,h⟩
    exact ⟨t+1, by rw [Function.iterate_succ_apply]; exact h⟩

/-- The signed difference of two binary outcomes counts orientations. -/
theorem orientation (x y : Bool) :
    (x.toNat : ℤ) - y.toNat =
      ((x && !y).toNat : ℤ) - (y && !x).toNat := by
  cases x <;> cases y <;> decide

/-- A telescoping error bound for successive replacements in a test. -/
theorem total_error (a : ℕ → ℝ) (n : ℕ) (ε : ℝ)
    (step : ∀ i < n, |a (i+1) - a i| ≤ ε) :
    |a n - a 0| ≤ (n : ℝ) * ε := by
  rw [← sum_range_sub a n]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range n, ε := sum_le_sum fun i hi => step i (mem_range.mp hi)
    _ = _ := by simp

/-- A constant bias makes at least the minority mass of errors,
even when the proposed orientation is reversed. -/
theorem minority (x y p err δ : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (bound : (1-p)*x + p*y ≤ err + δ) :
    min x y ≤ err + δ := by
  calc
    min x y = (1-p)*min x y + p*min x y := by ring
    _ ≤ (1-p)*x + p*y := add_le_add
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith))
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hp)
    _ ≤ _ := bound

/-- Comparing two input levels with almost equal true means. -/
theorem endpoint (a b u v e d : ℝ)
    (h₁ : |a-u| ≤ e) (h₂ : |b-v| ≤ e) (h₃ : |u-v| ≤ d) :
    |a-b| ≤ 2*e + d := by
  rw [abs_le] at *
  constructor <;> linarith


/-- Shift the first strip by 2^(N+77) at basic level. The 77-step
restart has 40 odd departures, and the new strip starts at level 3. -/
theorem restart (v z N : ℕ) (hv : oddCount v 77 = 40) :
    T₁^[77] (v + 2^77 * (3^12 * (2^N * z))) =
      T₁^[77] v + 3^3 * (3^49 * (2^N * z)) := by
  rw [iterate_add_two_pow_mul, hv]
  ring

def score (lo hi : Bool) (a b : ℕ) : ℕ :=
  if lo && !hi then a else if hi && !lo then b else 0

/-- The same color occurs in the high group on one strip and the
low group on the next. Each branch uses both directions. -/
theorem two_strips {α β γ δ : Bool} (h : β = γ) (a b c d : ℕ) :
    (score α β a b ≤ a ∧ score γ δ c d ≤ d) ∨
    (score α β a b ≤ b ∧ score γ δ c d ≤ c) := by
  subst γ
  cases β
  · left
    cases α <;> cases δ <;> simp [score]
  · right
    cases α <;> cases δ <;> simp [score]

/-- The four directional counts are supplied by the integer replay. -/
theorem exclusion {α β γ δ : Bool} (h : β = γ) :
    score α β 11 8 + score γ δ 10 3 ≤ 18 ∧
    (score α β 11 8 ≤ 8 ∨ score γ δ 10 3 ≤ 8) := by
  have := two_strips (α := α) (δ := δ) h 11 8 10 3
  omega

end Collatz.PeriodEleven.Genuine
