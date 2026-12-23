import Collatz.MCycles.ManyChain

/-! Sharp logarithmic control for arbitrary chains of rises and falls.
    Intermediate endpoint terms cancel, even when the rises have different sizes. -/
namespace ManyRise
open Collatz TwoRise
variable {m x y t K D : ℕ}

theorem lengths (c : Chain m t x y K D) : t ≤ K ∧ K+t ≤ D := by
  induction c with
  | nil => omega
  | cons _ leg _ ih =>
    have := leg.up
    have := leg.down
    omega

theorem first_odd (c : Chain m t x y K D) (ht : 0 < t) : x % 2 = 1 := by
  cases c with
  | nil => omega
  | cons _ leg _ => exact leg.first

theorem arrival (c : Chain m t x y K D) : T₁^[D] x = y := by
  induction c with
  | nil => rfl
  | @cons x y z a b t K D _ leg _ ih =>
    rw [Nat.add_comm (a+b), Function.iterate_add_apply, leg.arrival, ih]

private theorem leg_log {a b : ℕ} (hm : 0 < m) (hx : m ≤ x) (A : Leg x y a b) :
    0 < ((a:ℝ)+b)*Real.log 2 - a*Real.log 3 + Real.log y - Real.log x ∧
    ((a:ℝ)+b)*Real.log 2 - a*Real.log 3 + Real.log y - Real.log x < 1/(m:ℝ) := by
  obtain ⟨h₁,h₂⟩ := A.interval
  have mx : (m:ℝ) ≤ x := by exact_mod_cast hx
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have xp := mp.trans_le mx
  have l : (3:ℝ)^a*x < 2^(a+b)*y := by exact_mod_cast h₁
  have u : (2:ℝ)^(a+b)*y < 3^a*((x:ℝ)+1) := by exact_mod_cast h₂
  have yp : (0:ℝ) < y := pos_of_mul_pos_right ((show 0 < (3:ℝ)^a*x by positivity).trans l)
    (by positivity)
  have lo := Real.log_lt_log (by positivity) l
  have hi := Real.log_lt_log (by positivity) u
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Nat.cast_add] at lo hi
  have err := Real.log_le_sub_one_of_pos (show 0 < ((x:ℝ)+1)/x by positivity)
  rw [Real.log_div (by positivity) xp.ne', add_div, div_self xp.ne'] at err
  have inv := one_div_le_one_div_of_le mp mx
  constructor <;> linarith only [lo,hi,err,inv]

private theorem chain_log (c : Chain m t x y K D) (hm : 0 < m) :
    (0 ≤ (D:ℝ)*Real.log 2 - K*Real.log 3 + Real.log y - Real.log x) ∧
    ((D:ℝ)*Real.log 2 - K*Real.log 3 + Real.log y - Real.log x ≤ (t:ℝ)/m) ∧
    (0 < t → 0 < (D:ℝ)*Real.log 2 - K*Real.log 3 + Real.log y - Real.log x ∧
      (D:ℝ)*Real.log 2 - K*Real.log 3 + Real.log y - Real.log x < (t:ℝ)/m) := by
  induction c with
  | nil => simp
  | @cons x y z a b t K D hx A _ ih =>
    obtain ⟨lo,hi⟩ := leg_log hm hx A
    obtain ⟨lo',hi',_⟩ := ih
    push_cast
    rw [add_div]
    have h1 := add_pos_of_pos_of_nonneg lo lo'
    have h2 := add_lt_add_of_lt_of_le hi hi'
    refine ⟨?_,?_,fun _ => ⟨?_,?_⟩⟩ <;> linarith only [h1,h2]

theorem closed_log (c : Chain m t m m K D) (hm : 0 < m) (ht : 0 < t) :
    0 < (D:ℝ)*Real.log 2 - K*Real.log 3 ∧
    (D:ℝ)*Real.log 2 - K*Real.log 3 < (t:ℝ)/m := by
  simpa only [add_sub_cancel_right] using (chain_log c hm).2.2 ht

/-- Since the least minimum is at least four, the gap per odd input is
    less than log(4/3). -/
theorem time_bound (htk : t ≤ K) (hm : 4 ≤ m)
    (hu : (D:ℝ)*Real.log 2 - K*Real.log 3 < (t:ℝ)/m) : D < 2*K := by
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  have ht' : (t:ℝ) ≤ K := by exact_mod_cast htk
  have ub := hu.trans_le (div_le_div₀ (by positivity) ht' (by norm_num) hm')
  have l := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 / 2^2 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at l
  norm_num at l
  have lb : (1:ℝ)/4 ≤ 2*Real.log 2 - Real.log 3 := by linarith
  have hv := mul_le_mul_of_nonneg_left lb (show (0:ℝ) ≤ K by positivity)
  have he : (D:ℝ)*Real.log 2 < (2*(K:ℝ))*Real.log 2 := by linarith only [ub,hv]
  have := lt_of_mul_lt_mul_right he (Real.log_pos (by norm_num)).le
  exact_mod_cast this

theorem integral_gap (hm : 0 < m) (hl : 0 < (D:ℝ)*Real.log 2 - K*Real.log 3)
    (hu : (D:ℝ)*Real.log 2 - K*Real.log 3 < (t:ℝ)/m) :
    3^K < 2^D ∧ (2^D - 3^K)*m < t*2^D := by
  have he : Real.log ((3:ℝ)^K/2^D) = (K:ℝ)*Real.log 3 - (D:ℝ)*Real.log 2 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have lt : (3:ℝ)^K < 2^D := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_pow]
    exact sub_pos.mp hl
  have hn : 3^K < 2^D := by exact_mod_cast lt
  have u := Real.log_le_sub_one_of_pos (show 0 < (3:ℝ)^K/2^D by positivity)
  rw [he] at u
  have ub : ((2:ℝ)^D - 3^K)/2^D < (t:ℝ)/m := by
    rw [sub_div, div_self (by positivity)]
    linarith only [hu,u]
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [div_lt_div_iff₀ (by positivity) hm'] at ub
  refine ⟨hn,?_⟩
  have h : (↑((2:ℕ)^D - 3^K) : ℝ)*m < t*(2:ℝ)^D := by
    rw [Nat.cast_sub hn.le]
    push_cast
    exact ub
  exact_mod_cast h

end ManyRise
