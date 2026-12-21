import Relaunch.PairCells

/-! A finite choice of locally nondecreasing tests cannot witness strict
    descent on every long enough piece of an actual singleton branch. -/
namespace Collatz.RestartStudy.Packet

open Finset
variable {α : Type*} [Preorder α]

/-- For any two sufficiently late BA boundaries, a large enough initial
    scale makes this test nondecreasing between the two boundaries. -/
def LateTest (f : ℕ → ℕ → α) :=
  ∃ J, ∀ i j : ℕ, J≤ i → i<j → ∃ B, ∀ x s : ℕ, B<s → 24*x=27+13*s →
    (∀ t<j, pairStep^[t] x%16=8) →
      f (pairStep^[i] x) (27^i*s) ≤ f (pairStep^[j] x) (27^j*s)

theorem monotone_late {f : ℕ → ℕ → α}
    (mono : ∀ x y s t, x≤y → s≤t → f x s ≤ f y t) : LateTest f := by
  refine ⟨0,fun i j _ lt => ⟨0,?_⟩⟩
  intro x s _ _ h
  apply mono
  · have asc (k : ℕ) (l : i≤k) (r : k≤j) : pairStep^[i] x≤pairStep^[k] x := by
      induction k,l using Nat.le_induction with
      | base => exact le_rfl
      | succ k _ ih =>
        rw [Function.iterate_succ_apply']
        exact (ih (by omega)).trans (pair_rule (h k r)).2.2.2.le
    exact asc j lt.le le_rfl
  · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) lt.le)

/-- Any finite selection of late tests is simultaneously nondecreasing
    throughout an arbitrarily long interior interval of a terminal BA chain. -/
theorem late_interval {m : ℕ} (test : Fin m → ℕ → ℕ → α)
    (late : ∀ l, LateTest (test l)) (B skip len : ℕ) :
    ∃ K x s R start, Cell K x s 1 ∧ B<s ∧ 24*x=27+13*s ∧
      (∀ t<R, pairStep^[t] x%16=8) ∧ pairStep^[R] x%4=2 ∧
      skip≤start ∧ start+len+skip<R ∧
      (∀ i≤R, Cell K (pairStep^[i] x) (27^i*s) 1) ∧
      (∀ l i j, start≤ i → i<j → j≤start+len →
        test l (pairStep^[i] x) (27^i*s) ≤ test l (pairStep^[j] x) (27^j*s)) := by
  unfold LateTest at late
  choose J proof using late
  let start := skip + ∑ l, J l
  have ready (l : Fin m) (i j : Fin (start+len+1)) :
      ∃ bound, start≤ i.val → i<j → ∀ x s : ℕ, bound<s → 24*x=27+13*s →
      (∀ t<j.val, pairStep^[t] x%16=8) →
      test l (pairStep^[i.val] x) (27^i.val*s) ≤
        test l (pairStep^[j.val] x) (27^j.val*s) := by
    by_cases t : start≤ i.val ∧ i<j
    · have b : J l≤∑ r, J r :=
        single_le_sum (f:=J) (fun _ _ => Nat.zero_le _) (mem_univ l)
      obtain ⟨u,v⟩ := proof l i.val j.val
        (by have := t.1;unfold start at this;omega) t.2
      exact ⟨u,fun _ _ => v⟩
    · exact ⟨0,fun a b => (t ⟨a,b⟩).elim⟩
  choose bound good using ready
  let R := start+len+skip+1
  obtain ⟨K,x,s,c,b,e,g,stop⟩ := pair_cells R
    (B+∑ l, ∑ i, ∑ j, bound l i j)
  refine ⟨K,x,s,R,start,c,by omega,e,g,stop,by unfold start;omega,by unfold R;omega,
    fun i h => (pair_lines c e g i h).1,?_⟩
  intro l p q lp pq le
  let i : Fin (start+len+1) := ⟨p,by omega⟩
  let j : Fin (start+len+1) := ⟨q,by omega⟩
  have v : bound l i j ≤ ∑ l, ∑ i, ∑ j, bound l i j := by
    apply le_trans _ (single_le_sum (f:=fun l => ∑ i, ∑ j, bound l i j)
      (fun _ _ => Nat.zero_le _) (mem_univ l))
    apply le_trans _ (single_le_sum (f:=fun i => ∑ j, bound l i j)
      (fun _ _ => Nat.zero_le _) (mem_univ i))
    exact single_le_sum (f:=bound l i) (fun _ _ => Nat.zero_le _) (mem_univ j)
  exact good l i j lp pq x s (by omega) e
    (fun t a => g t (by change t<q at a;unfold R;omega))

/-- The schedule and labels can be chosen *after* the chain is known.
    Every selection of m+1 increasing sites in the interval has a pair
    with the same label and nondecreasing value. -/
theorem local_obstruction {m : ℕ} (test : Fin m → ℕ → ℕ → α)
    (late : ∀ l, LateTest (test l)) (B skip len : ℕ) :
    ∃ K x s R start, Cell K x s 1 ∧ B<s ∧ 24*x=27+13*s ∧
      (∀ t<R, pairStep^[t] x%16=8) ∧ pairStep^[R] x%4=2 ∧
      skip≤start ∧ start+len+skip<R ∧
      (∀ i≤R, Cell K (pairStep^[i] x) (27^i*s) 1) ∧
      (∀ pos : Fin (m+1) → ℕ, StrictMono pos →
        (∀ i, start≤pos i ∧ pos i≤start+len) →
        ∀ label : Fin (m+1) → Fin m, ∃ i j, i<j ∧ label i=label j ∧
          test (label i) (pairStep^[pos i] x) (27^pos i*s) ≤
          test (label j) (pairStep^[pos j] x) (27^pos j*s)) := by
  obtain ⟨K,x,s,R,start,c,b,e,g,stop,l,r,cell,h⟩ := late_interval test late B skip len
  refine ⟨K,x,s,R,start,c,b,e,g,stop,l,r,cell,?_⟩
  intro pos strict inside label
  obtain ⟨i,j,ne,z⟩ := Fintype.exists_ne_map_eq_of_card_lt label (by simp)
  obtain ⟨i,j,lt,z⟩ : ∃ i j, i<j ∧ label i=label j := by
    rcases lt_or_gt_of_ne ne with u|v
    · exact ⟨i,j,u,z⟩
    · exact ⟨j,i,v,z.symm⟩
  refine ⟨i,j,lt,z,?_⟩
  rw [←z]
  exact h _ _ _ (inside i).1 (strict lt) (inside j).2

end Collatz.RestartStudy.Packet
