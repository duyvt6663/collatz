import Relaunch.JumpCount

/-! Uniform interval bounds for failed restarts from a family of forbidden gaps. -/
namespace Collatz.RestartStudy
open Finset
open scoped Classical

private theorem smallBlock {Q : ℕ → Prop} {m K : ℕ}
    (gap : ∀ i j : ℕ, i+m≤j → j < i+K → Q i → Q j → False)
    (a n : ℕ) (b : n≤K) :
    ((Ico a (a+n)).filter Q).card≤m := by
  let S := (Ico a (a+n)).filter Q
  change S.card≤m
  by_cases ne : S.Nonempty
  · let i := S.min' ne
    have first : i ∈ S := S.min'_mem ne
    obtain ⟨hi,g⟩ := mem_filter.mp first
    obtain ⟨u,_⟩ := mem_Ico.mp hi
    have inc : S ⊆ Ico i (i+m) := by
      intro j hj
      obtain ⟨hj',f⟩ := mem_filter.mp hj
      have lt := (mem_Ico.mp hj').2
      have low : i≤j := S.min'_le j hj
      exact mem_Ico.mpr ⟨low, lt_of_not_ge (fun e => gap i j e (by omega) g f)⟩
    have c := Finset.card_le_card inc
    rw [Nat.card_Ico] at c; omega
  · rw [not_nonempty_iff_eq_empty.mp ne];simp

theorem gap_interval {Q : ℕ → Prop} {m L : ℕ}
    (u : 0<m) (p : 0<L)
    (gap : ∀ i j : ℕ, i+m≤j → j < i+L*m → Q i → Q j → False)
    (a n : ℕ) :
    L*((Ico a (a+n)).filter Q).card≤n+L*m := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases z : n≤L*m
    · have := Nat.mul_le_mul_left L (smallBlock gap a n z)
      omega
    have t : 0<L*m := Nat.mul_pos p u
    let X := (Ico a (a+L*m)).filter Q
    let Y := (Ico (a+L*m) (a+L*m+(n-L*m))).filter Q
    have sub : (Ico a (a+n)).filter Q ⊆ X∪Y := by
      intro i hi
      obtain ⟨h,g⟩ := mem_filter.mp hi
      have b := mem_Ico.mp h
      by_cases l : i < a+L*m
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_Ico.mpr ⟨b.1,l⟩,g⟩))
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_Ico.mpr (by omega),g⟩))
    have add := Nat.mul_le_mul_left L ((card_le_card sub).trans (card_union_le X Y))
    rw [mul_add] at add
    have f : L*X.card≤L*m := Nat.mul_le_mul_left L (smallBlock gap _ _ le_rfl)
    have r : L*Y.card≤n-L*m+L*m := ih (n-L*m) (by omega) (a+L*m)
    omega

theorem gap_fraction {Q : ℕ → Prop} {m L : ℕ}
    (u : 0<m) (p : 0<L)
    (gap : ∀ i j : ℕ, i+m≤j → j < i+(2*L)*m → Q i → Q j → False)
    (a n : ℕ) (b : (2*L)*m≤n) :
    L*((Ico a (a+n)).filter Q).card≤n := by
  have z := gap_interval u (show 0<2*L by omega) gap a n
  rw [mul_assoc] at z
  omega

/-- For every fixed jump target and every desired reciprocal error, a
common finite horizon works at all but the stated fraction of starts,
uniformly over the positions of sufficiently long index intervals. -/
theorem few_restarts (f : ℕ → Path)
    (h : ∀ N L : ℕ, 8≤N → ∃ T m : ℕ, N<T ∧ 0<m ∧
      ∀ i j : ℕ, i+m≤j → j < i+L*m → Calm (f i) N (T-1) → Calm (f j) N (T-1) → False)
    (k L : ℕ) (p : 0<L) :
    ∃ D B : ℕ, 0<D ∧ 0<B ∧ ∀ a n : ℕ, B≤n →
      L*((Ico a (a+n)).filter (fun i => ¬Jumps (f i) k D)).card≤n := by
  induction k generalizing L with
  | zero =>
    refine ⟨1,1,by decide,by decide,?_⟩
    intro a n _
    simp [Jumps]
  | succ k ih =>
    obtain ⟨D,B,_,b,g⟩ := ih (2*L) (by omega)
    let N := D+8
    have low : 8≤N := by unfold N;omega
    obtain ⟨T,m,t,u,gap⟩ := h N (2*(2*L)) low
    refine ⟨T,B+2*(2*L)*m,by omega,by omega,?_⟩
    intro a n big
    let X := (Ico a (a+n)).filter (fun i => ¬Jumps (f i) k D)
    let Y := (Ico a (a+n)).filter (fun i => Calm (f i) N (T-1))
    have sub : (Ico a (a+n)).filter (fun i => ¬Jumps (f i) (k+1) T) ⊆ X∪Y := by
      intro i hi
      obtain ⟨e,z⟩ := mem_filter.mp hi
      by_cases q : Jumps (f i) k D
      · apply mem_union.mpr
        right
        refine mem_filter.mpr ⟨e,?_⟩
        intro j lo top
        by_contra! bad
        exact z ⟨j,by omega,q.widen (by unfold N at lo;omega),bad⟩
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨e,q⟩))
    have first : 2*L*X.card≤n := g a n (by omega)
    have second : 2*L*Y.card≤n :=
      gap_fraction (Q:=fun i => Calm (f i) N (T-1)) u (by omega) gap a n (by omega)
    have both := Nat.mul_le_mul_left L ((card_le_card sub).trans (card_union_le X Y))
    rw [mul_add] at both
    rw [mul_assoc] at first second
    omega

end Collatz.RestartStudy
