import Collatz.MCycles.ManyDates
import Collatz.MCycles.ManyHeight
import Collatz.MCycles.ManyGap
import Collatz.MCycles.ManyLong
import Collatz.MCycles.ManySmall

/-! A bound valid for every positive number of local minima, with no
    external range-verification assumption. -/
namespace ManyRise
open Collatz

def oddCap (t : ℕ) := cap t (H t)

set_option exponentiation.threshold 400
def minCap (t : ℕ) := 2*10^306*t*(2*oddCap t)^14

/-- Necessary conditions on just four integers, before checking the orbit. -/
structure Constraints (t m K D : ℕ) : Prop where
  positive : 0 < t
  large : 36000 ≤ m
  rises : t ≤ K
  falls : K+t ≤ D
  time : D < 2*K
  height : 2^K ≤ (m+1)^H t
  size : 2^(K/H t) ≤ m+1
  gt : 3^K < 2^D
  gap : (2^D - 3^K)*m < t*2^D
  logpos : 0 < (D:ℝ)*Real.log 2 - K*Real.log 3
  logupper : (D:ℝ)*Real.log 2 - K*Real.log 3 < (t:ℝ)/m
  polynomial : m < 2*10^306*t*(2*K)^14
  odd : K < oddCap t
  minimum : m < minCap t

/-- The same bound applies even to a closed walk that repeats states. -/
theorem constrain {m t K D : ℕ} (c : Chain m t m m K D)
    (ht : 0 < t) (hne : m ≠ 1) : Constraints t m K D := by
  have ho := first_odd c ht
  have hm : 0 < m := by omega
  obtain ⟨htk,hkd⟩ := lengths c
  have hb : 36000 ≤ m := by
    by_contra! h
    exact hne (small_return m D hm h (by omega) ho (arrival c))
  obtain ⟨lo,hi⟩ := closed_log c hm ht
  have hd := time_bound htk (by omega) hi
  have hp := poly m t K D hm (by omega) (by omega) hd.le (by rwa [abs_of_pos lo])
  have hh := floor c ht
  have hk : K < oddCap t := bounded m t K (H t) ht (H_pos ht) (H_le t) hp hh
  have hu : m < minCap t := hp.trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hk.le) _))
  obtain ⟨gt,gap⟩ := integral_gap hm lo hi
  exact ⟨ht,hb,htk,hkd,hd,height c,hh,gt,gap,lo,hi,hp,hk,hu⟩

theorem on_loop (i : ℕ) : T₁^[i] 1 = 1 ∨ T₁^[i] 1 = 2 := by
  induction i with
  | zero => exact Or.inl rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h|h
    · rw [h]
      exact Or.inr rfl
    · rw [h]
      exact Or.inl rfl

/-- A positive period through x > 2 cannot pass through the trivial loop. -/
theorem avoids {x D : ℕ} (hx : 2 < x) (hd : 0 < D) (hr : T₁^[D] x = x) (i : ℕ) :
    T₁^[i] x ≠ 1 := by
  intro he
  have h := on_loop (D*i-i)
  rw [← he, ← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left i hd),
    Function.iterate_mul, Function.iterate_fixed hr] at h
  omega

/-- A witness on the original shortcut cycle, retaining its exact period. -/
theorem cycle_bounds {t x : ℕ} (hx : 2 < x) (hc : IsMCycle t x) :
    ∃ i K D : ℕ, Constraints t (T₁^[i] x) K D ∧
      Chain (T₁^[i] x) t (T₁^[i] x) (T₁^[i] x) K D ∧
      T₁^[D] x = x ∧ ((List.range D).map (T₁^[·] x)).Nodup ∧
      ((Finset.range D).filter fun j =>
        T₁^[j+1] x < T₁^[j] x ∧ T₁^[j+1] x < T₁^[j+2] x).card = t := by
  obtain ⟨i,K,D,c,ht,hr⟩ := decompose_min t x hc
  have hd : 0 < D := ht.trans_le ((Nat.le_add_left _ _).trans (lengths c).2)
  exact ⟨i,K,D,constrain c ht (avoids hx hd hr.1 i),c,hr⟩

end ManyRise
