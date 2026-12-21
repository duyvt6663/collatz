import Between

/-! Positive shortcut trajectories have strict local minima arbitrarily late.
    This needs neither a repetition nor a bound on the orbit. -/
namespace ThreeRise
open Collatz TwoRise

private theorem pos (x : ℕ) (hx : 0 < x) (i : ℕ) : 0 < T₁^[i] x := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    generalize T₁^[i] x = y at ih ⊢
    unfold T₁
    split_ifs <;> omega

private theorem first_even (y : ℕ) : ∃ i, T₁^[i] y % 2 = 0 := by
  by_contra h
  have climb (i : ℕ) : 2^i * (T₁^[i] y + 1) = 3^i * (y+1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have odd : T₁^[i] y % 2 ≠ 0 := fun hz => h ⟨i,hz⟩
      have step : 2 * (T₁ (T₁^[i] y) + 1) = 3 * (T₁^[i] y + 1) := by
        generalize T₁^[i] y = v at odd ⊢
        unfold T₁
        rw [if_neg odd]
        omega
      rw [Function.iterate_succ_apply', Nat.pow_succ, Nat.mul_assoc, step,
          mul_left_comm, ih, Nat.pow_succ', Nat.mul_assoc]
  have hd : 2^(y+1) ∣ y+1 := by
    apply ((show Nat.Coprime 2 3 by decide).pow (y+1) (y+1)).dvd_of_dvd_mul_left
    exact ⟨_, (climb (y+1)).symm⟩
  exact (Nat.lt_two_pow_self (n := y+1)).not_ge (Nat.le_of_dvd (Nat.succ_pos y) hd)

/-- Every positive shortcut orbit has a future strict local minimum. -/
theorem future_valley (x : ℕ) (hx : 0 < x) (N : ℕ) : ∃ i ≥ N, Valley x i := by
  obtain ⟨i,hi⟩ := first_even (T₁^[N] x)
  rw [← Function.iterate_add_apply] at hi
  let j := i + N
  have hj : T₁^[j] x % 2 = 0 := hi
  have hjN : N ≤ j := Nat.le_add_left N i
  by_contra h
  have tail (t : ℕ) (ht : j ≤ t) : T₁^[t] x % 2 = 0 := by
    induction t, ht using Nat.le_induction with
    | base => exact hj
    | succ t ht ih =>
      by_contra hodd
      exact h ⟨t, le_trans hjN ht, (valley_iff x t).mpr ⟨ih, by omega⟩⟩
  have dec (k : ℕ) : T₁^[j+k] x + k ≤ T₁^[j] x := by
    induction k with
    | zero => simp
    | succ k ih =>
      have step : T₁ (T₁^[j+k] x) < T₁^[j+k] x := by
        have he := tail (j+k) (by omega)
        have hp := pos x hx (j+k)
        generalize T₁^[j+k] x = v at he hp ⊢
        unfold T₁
        rw [if_pos he]
        omega
      rw [Nat.add_succ j k, Function.iterate_succ_apply']
      omega
  have := dec (T₁^[j] x + 1)
  omega

/-- The first strict local minimum after any specified index exists. -/
theorem next_valley (x : ℕ) (hx : 0 < x) (i : ℕ) :
    ∃ j, i < j ∧ Valley x j ∧ ∀ t, i < t → t < j → ¬ Valley x t := by
  letI : DecidablePred (Valley x) := fun _ => by unfold Valley; infer_instance
  have hit := future_valley x hx (i+1)
  obtain ⟨h₁,h₂⟩ := Nat.find_spec hit
  exact ⟨Nat.find hit, h₁, h₂, fun t ht hlt hv => Nat.find_min hit hlt ⟨ht,hv⟩⟩

end ThreeRise
