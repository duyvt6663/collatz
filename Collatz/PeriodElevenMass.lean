import Collatz.PeriodEleven

/-!
# The exact rank balance on the chain x ↦ 9x − 1

The finite binary period identity is valid at every depth and every list
length. It does not assume any distribution of ultimate outcomes.
-/

namespace Collatz.PeriodEleven.Mass
open Collatz.Affine Collatz.Cycles Finset

def base (v : ℕ) := 9*v+5
def input (v j : ℕ) := 3*(base^[j] v)+2

theorem first (v : ℕ) : input v 0 = 3*v+2 := rfl

theorem next_input (v j : ℕ) : input v (j+1) = 9 * input v j - 1 := by
  simp only [input, Function.iterate_succ_apply', base]
  omega

def height (t v j : ℕ) := 2*j+1+oddCount (input v j) t

theorem translate (t v j : ℕ) : height t v (j+1) = 2 + height t (base v) j := by
  simp only [height, input, Function.iterate_succ_apply]
  omega

theorem height_mod {t v w : ℕ} (h : v ≡ w [MOD 2^t]) (j : ℕ) :
    height t v j = height t w j := by
  have hm : base^[j] v ≡ base^[j] w [MOD 2^t] := by
    induction j with
    | zero => exact h
    | succ j ih =>
      simp only [Function.iterate_succ_apply', base]
      exact (ih.mul_left 9).add_right 5
  unfold height input
  rw [oddCount_eq_of_modEq ((hm.mul_left 3).add_right 2)]

/-- Minimum over indices 0 through k, inclusive. -/
def low (t v : ℕ) : ℕ → ℕ
  | 0 => height t v 0
  | k+1 => min (low t v k) (height t v (k+1))

theorem low_le (t v : ℕ) {j k : ℕ} (hj : j ≤ k) :
    low t v k ≤ height t v j := by
  induction k with
  | zero => simp [show j = 0 by omega, low]
  | succ k ih =>
    rw [low]
    by_cases h : j = k+1
    · rw [h]; exact min_le_right _ _
    · exact le_trans (min_le_left _ _) (ih (by omega))

theorem low_attained (t v k : ℕ) : ∃ j ≤ k, low t v k = height t v j := by
  induction k with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ k ih =>
    obtain ⟨j, hj, he⟩ := ih
    rw [low]
    rcases le_total (low t v k) (height t v (k+1)) with h | h
    · exact ⟨j, by omega, (min_eq_left h).trans he⟩
    · exact ⟨k+1, le_rfl, min_eq_right h⟩

theorem low_mod {t v w : ℕ} (h : v ≡ w [MOD 2^t]) (k : ℕ) :
    low t v k = low t w k := by
  induction k with
  | zero => exact height_mod h 0
  | succ k ih => simp only [low, ih, height_mod h]

theorem add_last (t v k : ℕ) :
    low t v (k+1) = min (low t v k) (height t v (k+1)) := by rw [low]

theorem split_first (t v k : ℕ) :
    low t v (k+1) = min (height t v 0) (2 + low t (base v) k) := by
  induction k with
  | zero => simp only [low, translate]
  | succ k ih =>
    rw [add_last t v (k+1), ih, translate t v (k+1), add_last t (base v) k]
    omega

def front (t v k : ℕ) := 2 + low t (base v) k - height t v 0
def back (t v k : ℕ) := low t v k - height t v (k+1)

/-- Positive gaps at the first and last indices of a list of length k+2. -/
theorem balance (t v k : ℕ) :
    front t v k + low t v k = 2 + low t (base v) k + back t v k := by
  have h := split_first t v k
  rw [add_last t v k] at h
  unfold front back
  omega

def perm (t : ℕ) (i : Fin (2^t)) : Fin (2^t) :=
  ⟨base i.val % 2^t, Nat.mod_lt _ (by positivity)⟩

theorem perm_bijective (t : ℕ) : Function.Bijective (perm t) := by
  apply (Finite.injective_iff_bijective).mp
  intro i j h
  have hm : 9*i.val+5 ≡ 9*j.val+5 [MOD 2^t] := congrArg Fin.val h
  have hc : Nat.Coprime (2^t) 9 := Nat.Coprime.pow_left t (by decide)
  apply Fin.ext
  exact (Nat.ModEq.cancel_left_of_coprime hc
    (Nat.ModEq.add_right_cancel' 5 hm)).eq_of_lt_of_lt i.isLt j.isLt

theorem period_sum (t k : ℕ) :
    (∑ i : Fin (2^t), front t i.val k) =
      2 * 2^t + ∑ i : Fin (2^t), back t i.val k := by
  have hs : ∑ i : Fin (2^t), low t (base i.val) k =
      ∑ i : Fin (2^t), low t i.val k := by
    calc
      _ = ∑ i : Fin (2^t), low t (perm t i).val k := by
        refine sum_congr rfl fun i _ => low_mod ?_ k
        simp [Nat.ModEq, perm]
      _ = _ := Equiv.sum_comp (Equiv.ofBijective _ (perm_bijective t))
        (fun i : Fin (2^t) => low t i.val k)
  have h : (∑ i : Fin (2^t), (front t i.val k + low t i.val k)) =
      ∑ i : Fin (2^t), (2 + low t (base i.val) k + back t i.val k) :=
    sum_congr rfl fun i _ => balance t i.val k
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hs] at h
  rw [Nat.mul_comm (2^t) 2] at h
  omega

theorem no_back {t k : ℕ} (h : t ≤ 2*(k+1)) (v : ℕ) : back t v k = 0 := by
  have lo := low_le t v (Nat.zero_le k)
  unfold back
  unfold height at lo ⊢
  have hi := oddCount_le (input v 0) t
  omega

theorem exact_mass {t k : ℕ} (h : t ≤ 2*(k+1)) :
    (∑ i : Fin (2^t), front t i.val k) = 2 * 2^t := by
  rw [period_sum]
  simp [no_back h]

/-- Once the rank bound covers the horizon, every further index
leaves the positive front gap unchanged. -/
theorem front_stable {t k : ℕ} (h : t ≤ 2*(k+1)) (v d : ℕ) :
    front t v (k+d) = front t v k := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← ih, ← Nat.add_assoc]
    have hl := low_le t (base v) (Nat.zero_le (k+d))
    have hc := oddCount_le (input (base v) 0) t
    unfold front
    rw [add_last, min_eq_left]
    unfold height at hl ⊢
    omega

/-- In gap one an even shift gives complementary parities
for the two new shifts. -/
theorem opposite (a : ℤ) : a % 2 ≠ (3*a-1) % 2 := by omega

/-- At gap one and odd shift c = 2a+1 with a nonzero,
a left odd step gives a nonzero tie shift. -/
theorem odd_tie {a : ℤ} (h : a ≠ 0) : (2*a+1-1)/2 ≠ 0 := by omega

/-- From y = 3x+1 the whole class x = 22 mod 32 ties in adjusted
rank after five steps with distinct states differing by one. -/
theorem five_step (u : ℕ) :
    let x := 22 + 2^5*u
    let y := 3*x+1
    oddCount x 5 = 1 + oddCount y 5 ∧ T₁^[5] x = T₁^[5] y + 1 := by
  have a : T₁^[5] 22 = 20 ∧ oddCount 22 5 = 3 := by decide +kernel
  have b : T₁^[5] 67 = 19 ∧ oddCount 67 5 = 2 := by decide +kernel
  dsimp only
  rw [show 3*(22+2^5*u)+1 = 67+2^5*(3*u) by ring]
  constructor
  · have ha : oddCount (22 + 2^5*u) 5 = oddCount 22 5 := by
      apply oddCount_eq_of_modEq
      simp [Nat.ModEq]
    have hb : oddCount (67 + 2^5*(3*u)) 5 = oddCount 67 5 := by
      apply oddCount_eq_of_modEq
      simp [Nat.ModEq]
    rw [ha, hb, a.2, b.2]
  · rw [iterate_add_two_pow_mul, iterate_add_two_pow_mul, a.1, a.2, b.1, b.2]
    ring

end Collatz.PeriodEleven.Mass
