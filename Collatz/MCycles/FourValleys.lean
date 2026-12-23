import Collatz.MCycles.ThreeMinima
import Collatz.MCycles.FutureValley

/-! A necessary condition that also applies to a permanently escaping start. -/
namespace ThreeRise
open Collatz TwoRise

/-- Even hitting a small state once would force an ordinary visit to 1. -/
theorem stays_large (x : ℕ) (hx : 0 < x) (miss : ¬ ReachesOne x) (i : ℕ) :
    350 ≤ T₁^[i] x := by
  have hpos : 0 < T₁^[i] x := by
    induction i with
    | zero => exact hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      generalize T₁^[n] x = v at ih ⊢
      unfold T₁
      split_ifs <;> omega
  by_contra! hsmall
  apply miss
  have h := small_orbit (T₁^[i] x) 90 hpos hsmall (by decide)
  rw [← Function.iterate_add_apply] at h
  obtain ⟨j,hj⟩ := lift_date x (90+i)
  rcases h with h | h
  · exact ⟨j,hj.trans h⟩
  · exact ⟨j+1, by rw [Function.iterate_succ_apply', hj, h]; rfl⟩

/-- The four endpoint values along three successive segments cannot repeat
    unless a segment starts at 1. -/
theorem distinct_endpoints {m n r s a b c d e f : ℕ}
    (A : Leg m n a b) (B : Leg n r c d) (C : Leg r s e f)
    (hm : m ≠ 1) (hn : n ≠ 1) (hr : r ≠ 1) :
    [m,n,r,s].Nodup := by
  have hmn : m ≠ n := by
    intro he
    subst n
    exact hm (two_legs A A).1
  have hmr : m ≠ r := by
    intro he
    subst r
    exact hm (two_legs A B).1
  have hms : m ≠ s := by
    intro he
    subst s
    exact hm (three_legs A B C).1
  have hnr : n ≠ r := by
    intro he
    subst r
    exact hn (two_legs B B).1
  have hns : n ≠ s := by
    intro he
    subst s
    exact hn (two_legs B C).1
  have hrs : r ≠ s := by
    intro he
    subst s
    exact hr (two_legs C C).1
  simp [hmn, hmr, hms, hnr, hns, hrs]

/-- A minimum occurs at date i+1. Consecutive excludes every intervening
    minimum, even if that minimum would have repeated an earlier value. -/
def Consecutive (x i j : ℕ) : Prop :=
  i < j ∧ Valley x i ∧ Valley x j ∧ ∀ t, i < t → t < j → ¬ Valley x t

/-- A sliding-window restriction on every single missed orbit. -/
theorem any_four {x i j k l : ℕ} (hx : 0 < x) (miss : ¬ ReachesOne x)
    (hij : Consecutive x i j) (hjk : Consecutive x j k) (hkl : Consecutive x k l) :
    [T₁^[i+1] x, T₁^[j+1] x, T₁^[k+1] x, T₁^[l+1] x].Nodup := by
  obtain ⟨a,b,A⟩ := between x i j hij.1 hij.2.1 hij.2.2.1 hij.2.2.2
  obtain ⟨c,d,B⟩ := between x j k hjk.1 hjk.2.1 hjk.2.2.1 hjk.2.2.2
  obtain ⟨e,f,C⟩ := between x k l hkl.1 hkl.2.1 hkl.2.2.1 hkl.2.2.2
  have ne (t : ℕ) : T₁^[t] x ≠ 1 := by have := stays_large x hx miss t; omega
  exact distinct_endpoints A B C (ne _) (ne _) (ne _)

/-- Every tail contains four consecutive, pairwise distinct minima. There
    is no hypothesis that the orbit eventually repeats. -/
theorem four_on_every_tail (x : ℕ) (hx : 0 < x) (miss : ¬ ReachesOne x) (N : ℕ) :
    ∃ i j k l, N ≤ i ∧ Consecutive x i j ∧ Consecutive x j k ∧ Consecutive x k l ∧
      [T₁^[i+1] x, T₁^[j+1] x, T₁^[k+1] x, T₁^[l+1] x].Nodup := by
  obtain ⟨i,hi,vi⟩ := future_valley x hx N
  obtain ⟨j,hj,vj,nij⟩ := next_valley x hx i
  obtain ⟨k,hk,vk,njk⟩ := next_valley x hx j
  obtain ⟨l,hl,vl,nkl⟩ := next_valley x hx k
  have a : Consecutive x i j := ⟨hj,vi,vj,nij⟩
  have b : Consecutive x j k := ⟨hk,vj,vk,njk⟩
  have c : Consecutive x k l := ⟨hl,vk,vl,nkl⟩
  exact ⟨i,j,k,l,hi,a,b,c,any_four hx miss a b c⟩

end ThreeRise
