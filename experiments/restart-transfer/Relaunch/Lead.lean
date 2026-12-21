import Relaunch.Neighbors

/-! Exact finite transfer from an endpoint table to a short list.
The estimates for reaching that table in time are separate written arguments. -/
namespace Collatz.RestartStudy.Packet

open Finset

theorem lead_invariant (c : ℕ → Bool) (stable : ∀ x, c (shortStep x) = c x)
    (x t : ℕ) : c (shortStep^[t] x) = c x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', stable, ih]

/-- The two first-entry dates are allowed to be different. -/
theorem lead_read (c : ℕ → Bool) (stable : ∀ x, c (shortStep x) = c x)
    (x s t : ℕ) :
    c (shortStep^[s] x) ≠ c (shortStep^[t] (x+2)) ↔ c x ≠ c (x+2) := by
  rw [lead_invariant c stable, lead_invariant c stable]

variable {ι : Type}

/-- The sum of the floor counts fits the budget, for any size of the table. -/
theorem lead_budget (S : Finset ι) (w : ι → ℕ) (D : ℕ) :
    D * (∑ e ∈ S, w e / D) ≤ ∑ e ∈ S, w e := by
  rw [Finset.mul_sum]
  exact sum_le_sum fun e _ => Nat.mul_div_le (w e) D

/-- For *any* cut of the table, at most one incomplete batch is lost per row. -/
theorem lead_round (S : Finset ι) (w : ι → ℕ) {D : ℕ} (hd : 0 < D) (p : ι → Prop)
    [DecidablePred p] :
    (∑ e ∈ S with p e, w e) ≤
    D * (∑ e ∈ S with p e, w e / D) + S.card * D := by
  calc
    _ ≤ ∑ e ∈ S with p e, (D * (w e / D) + D) := by
      apply sum_le_sum
      intro i _
      have h := Nat.mod_add_div (w i) D
      have hx := Nat.mod_lt (w i) hd
      omega
    _ ≤ _ := by
      rw [sum_add_distrib, ← Finset.mul_sum, sum_const, smul_eq_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right D (card_filter_le _ _)) _

/-- With a cubic list budget and at most a square number of endpoint rows,
the lost mass is at most one part in R of D * R^3. -/
theorem lead_loss (S : Finset ι) (w : ι → ℕ) {D R : ℕ}
    (hd : 0 < D) (rows : S.card ≤ R^2) (p : ι → Prop) [DecidablePred p] :
    R * (∑ e ∈ S with p e, w e) ≤
    R * D * (∑ e ∈ S with p e, w e / D) + D * R^3 := by
  have a := Nat.mul_le_mul_left R (lead_round S w hd p)
  have b := Nat.mul_le_mul_right D (Nat.mul_le_mul_left R rows)
  nlinarith

/-- Each retained batch can be represented by a different original pair. -/
theorem lead_select (S : Finset ι) (D : ℕ) :
    ∃ U ⊆ S, U.card = S.card / D :=
  exists_subset_card_eq (Nat.div_le_self S.card D)

end Collatz.RestartStudy.Packet
