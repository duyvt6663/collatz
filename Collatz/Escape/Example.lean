import Collatz.Escape.Full

/-!
# Certified examples of the trace test

A meeting can disqualify a start long before its first descent. All
concrete computations here use reduction by the Lean kernel.
-/

namespace Collatz.Escape
open Cycles Finset

/-- Test a first descent exactly at the indicated date. -/
private def dropsAt (x z : ℕ) : ℕ → Bool
  | 0 => decide (z < x)
  | n+1 => decide (x ≤ z) && dropsAt x (T₁ z) n

private theorem dropsAt_spec {x z n : ℕ} (h : dropsAt x z n = true) :
    (∀ i < n, x ≤ T₁^[i] z) ∧ T₁^[n] z < x := by
  induction n generalizing z with
  | zero => simpa [dropsAt] using h
  | succ n ih =>
    simp only [dropsAt, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨ha,hb⟩ := ih h.2
    refine ⟨?_,hb⟩
    intro i hi
    cases i with
    | zero => exact h.1
    | succ i => exact ha i (Nat.lt_of_succ_lt_succ hi)

/-- Any first drop certifies the absence of all earlier repetitions. -/
private theorem before_drop_inj {x n : ℕ} (h : ∀ i < n, x ≤ T₁^[i] x)
    (hd : T₁^[n] x < x) :
    Set.InjOn (fun i : ℕ => T₁^[i] x) ↑(range n) := by
  have aux : ∀ i j : ℕ, i < j → j < n → T₁^[i] x ≠ T₁^[j] x := by
    intro i j hij hj he
    have e : T₁^[n-j+i] x = T₁^[n] x := by
      rw [Function.iterate_add_apply, he, ← Function.iterate_add_apply,
        Nat.sub_add_cancel hj.le]
    exact hd.not_ge (e ▸ h (n-j+i) (by omega))
  intro i hi j hj e
  rcases lt_trichotomy i j with lt | eq | gt
  · exact (aux i j lt (mem_range.mp hj) e).elim
  · exact eq
  · exact (aux j i gt (mem_range.mp hi) e.symm).elim

/-- At date nine this path meets the first step from a smaller start. -/
theorem meeting_381727 :
    T₁^[9] 381727 = 543515 ∧ T₁^[1] 362343 = 543515 := by decide +kernel

theorem not_clear_381727 : ¬clear 381727 9 := by
  intro h
  have := (h 362343 (by decide) (by decide) 9 1 (by decide) (by decide)
    (meeting_381727.1.trans meeting_381727.2.symm)).1
  omega

set_option maxRecDepth 4096 in
/-- The ordinary descent-or-repeat test needs exactly 173 steps here. -/
theorem first_descent_381727 :
    (∀ i < 173, 381727 ≤ T₁^[i] 381727) ∧
    Set.InjOn (fun i : ℕ => T₁^[i] 381727) ↑(range 173) ∧
    T₁^[173] 381727 < 381727 := by
  have hd : dropsAt 381727 381727 173 = true := by decide +kernel
  obtain ⟨ha,hb⟩ := dropsAt_spec hd
  exact ⟨ha,before_drop_inj ha hb,hb⟩


private def dropsBy (x z : ℕ) : ℕ → Bool
  | 0 => false
  | n+1 => decide (T₁ z < x) || dropsBy x (T₁ z) n

private theorem dropsBy_spec {x z n : ℕ} (h : dropsBy x z n = true) :
    ∃ i : ℕ, 0 < i ∧ i ≤ n ∧ T₁^[i] z < x := by
  induction n generalizing z with
  | zero => simp [dropsBy] at h
  | succ n ih =>
    simp only [dropsBy, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with he | he
    · exact ⟨1, by omega, by omega, he⟩
    · obtain ⟨i,_,hi,hj⟩ := ih he
      exact ⟨i+1, by omega, by omega, hj⟩

private def dropRange (n : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => dropsBy (k+2) (k+2) n && dropRange n k

private theorem dropRange_spec {n k : ℕ} (h : dropRange n k = true)
    {x : ℕ} (hx : 2 ≤ x) (hk : x ≤ k+1) : dropsBy x x n = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [dropRange, Bool.and_eq_true] at h
    rcases eq_or_ne x (k+2) with rfl | ne
    · exact h.1
    · exact ih h.2 (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
private theorem checked_4105 : dropRange 81 4104 = true := by decide +kernel

/-- The test leaves no start through 4105 after 81 steps. -/
theorem empty_4105 : remaining 4105 81 = ∅ := by
  classical
  apply eq_empty_of_forall_notMem
  intro x h
  obtain ⟨hx,hc⟩ := mem_filter.mp h
  obtain ⟨hp,hl⟩ := mem_Icc.mp hx
  by_cases he : x = 1
  · subst x
    have := (hc 1 (by decide) (by decide) 0 2 (by decide) (by decide)
      (by decide +kernel)).2
    omega
  obtain ⟨i,hi,hin,hd⟩ := dropsBy_spec
    (dropRange_spec checked_4105 (show 2 ≤ x by omega) hl)
  exact hd.not_ge (clear_ascent hp hc hi hin).le

theorem bounded_4105 : ∀ x : ℕ, 0 < x → x ≤ 4105 → BoundedPath x :=
  empty_excludes empty_4105

/-- The same finite descent witnesses prove return to 1, independently
of any external verification hypothesis. -/
theorem verified_4105 : VerifiedBelow 4106 := by
  classical
  apply verified_of_empty (B := 4105) (n := 81)
  apply eq_empty_of_forall_notMem
  intro x h
  obtain ⟨hi,hu⟩ := mem_filter.mp h
  obtain ⟨hl,hr⟩ := mem_Icc.mp hi
  obtain ⟨i,_,hin,hd⟩ := dropsBy_spec (dropRange_spec checked_4105 hl hr)
  exact hu _ (iterate_T₁_pos (show 0 < x by omega) i) hd i 0 hin (by decide) rfl

end Collatz.Escape
