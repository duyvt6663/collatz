import Relaunch.Reflect

/-! A single witness for the count at a fractional launch.
    The budget window has a computable center with error at most k. -/
namespace Collatz.RestartStudy.Packet
open Finset
open private initial_zero initial_three from Relaunch.Reflect

variable {k n H : ℕ}

theorem zero_count (H k n : ℕ) :
    (insert 0 (exactHits H (states k) (n+1))).card =
      (exactHits H (states k) (n+1)).card + 1 := by
  apply card_insert_of_notMem
  intro e
  have := (mem_filter.mp e).2.1
  simp [score] at this

theorem state_pos (p : 0<k) (l : live k n) (i : ℕ) (le : i≤n) :
    2 ≤ state k i := by
  induction i with
  | zero => simp [state];omega
  | succ i ih =>
    have a := l i le
    have := ih (by omega)
    rw [show state k (i+1)=nextU (state k i) from Function.iterate_succ_apply' _ _ _,nextU]
    unfold Allowed at a
    split <;> omega

theorem weight_zero (p : 0<k) (l : live k n) (c : Choices n) (h : weight k c=0) :
    prepend 0 c = 0 := by
  have e (i : Fin (n+1)) : c i=0 := by
    have f := single_le_sum (f:=fun j : Fin (n+1) => (c j).val * state k j.val)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    unfold weight at h
    have g := Nat.mul_le_mul_left (c i).val (state_pos p l i.val (by omega))
    apply Fin.ext
    omega
  funext i
  cases i using Fin.cases with
  | zero => simp [prepend]
  | succ j => simp [prepend,e]

theorem paired_subset (p : 0<k) (l : live k n) (H : ℕ) :
    paired H k n ⊆ insert 0 (exactHits H (states k) (n+1)) := by
  intro c h
  rcases mem_union.mp h with a|b
  · obtain ⟨d,g,rfl⟩ := mem_image.mp a
    have := (mem_filter.mp g).2
    by_cases zero : weight k d=0
    · exact mem_insert.mpr (.inl (weight_zero p l d zero))
    apply mem_insert.mpr
    right
    apply mem_filter.mpr
    rw [initial_zero]
    exact ⟨mem_univ _,by omega,by omega,dvd_mul_right _ _⟩
  · obtain ⟨d,g,rfl⟩ := mem_image.mp b
    have := (mem_filter.mp g).2
    apply mem_insert.mpr
    right
    apply mem_filter.mpr
    rw [initial_three]
    exact ⟨mem_univ _,by omega,by omega,dvd_mul_right _ _⟩

theorem hits_subset_paired (frac : ¬ 3 ∣ k) (n H : ℕ) :
    insert 0 (exactHits H (states k) (n+1)) ⊆ paired H k n := by
  intro c h
  rcases mem_insert.mp h with rfl|g
  · apply mem_union.mpr
    left
    refine mem_image.mpr ⟨0,mem_filter.mpr ⟨mem_univ _,by simp [weight]⟩,?_⟩
    funext i
    cases i using Fin.cases <;> simp [prepend]
  let a := c 0
  let d : Choices n := fun i => c i.succ
  have e : c=prepend a d := by
    funext i
    cases i using Fin.cases <;> simp [prepend,a,d]
  have t := (mem_filter.mp g).2
  rw [e,prepend_score] at t
  have cases' : a=0 ∨ a=3 := by
    have aux (j : Fin 5) (h : 3 ∣ (j.val:ℤ)*(8*k)+3*(weight k d:ℤ)) :
        j=0 ∨ j=3 := by
      rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with h₀|h₁|h₂|h₃|h₄
      · exact .inl h₀
      · rw [h₁] at h; norm_num at h; omega
      · rw [h₂] at h; norm_num at h; omega
      · exact .inr h₃
      · rw [h₄] at h; norm_num at h; omega
    exact aux a t.2.2
  apply mem_union.mpr
  rcases cases' with eq|eq
  · rw [eq] at e t
    norm_num at t
    left
    exact mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_univ _,by omega⟩,e.symm⟩
  · rw [eq] at e t
    norm_num at t
    right
    refine mem_image.mpr ⟨mirror d,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · rw [mirror_twice];omega
    · rw [mirror_twice,e]

/-- One choice suffices. For a fractional initial state it is also necessary. -/
def nearCenter (H k n : ℕ) :=
  ∃ c : Choices n, weight k c ≤ H ∧ 8*k+4*total k n ≤ H+weight k c

theorem nearCenter.enough (h : nearCenter H k n) (p : 0<k) (l : live k n) :
    5^(n+1) ≤ (exactHits H (states k) (n+1)).card := by
  have high := (paired_criterion H k n).mpr h
  have sub := card_le_card (paired_subset p l H)
  rw [zero_count] at sub
  omega

theorem fractional_center (p : 0<k) (l : live k n) (frac : ¬ 3 ∣ k) :
    5^(n+1) ≤ (exactHits H (states k) (n+1)).card ↔ nearCenter H k n := by
  refine ⟨fun h => ?_,fun h => h.enough p l⟩
  apply (paired_criterion H k n).mp
  have sub := card_le_card (hits_subset_paired frac n H)
  rw [zero_count] at sub
  omega

theorem center_needed (h : nearCenter H k n) : 2*total k n+4*k ≤ H := by
  obtain ⟨c,a,b⟩ := h
  omega

theorem center_suffices (h : 2*total k n+5*k ≤ H) : nearCenter H k n := by
  let c : Choices n := fun i => if i=0 then 3 else 2
  have e : weight k c = 2*total k n+3*k := by
    rw [weight,total,Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp only [c,if_true,Fin.succ_ne_zero,if_false,Fin.val_zero,Fin.val_succ]
    rw [Nat.mul_add,Finset.mul_sum]
    have u : state k 0=3*k := rfl
    norm_num
    omega
  exact ⟨c,by omega,by omega⟩

end Collatz.RestartStudy.Packet
