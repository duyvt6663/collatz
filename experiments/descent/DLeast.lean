import DCount

/-! Work inside the set of trajectories meeting one specified missed path.
    The restriction modulo 3 is preserved by forward iteration. -/
namespace Descent
open Collatz Cycles

def Meets (x y : ℕ) : Prop := ∃ i j : ℕ, T₁^[i] x = T₁^[j] y

theorem Meets.trans {x y z : ℕ} (h : Meets x y) (g : Meets y z) : Meets x z := by
  obtain ⟨i,j,e⟩ := h
  obtain ⟨k,l,f⟩ := g
  refine ⟨k+i,j+l,?_⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply _ j l, e, ← f,
    ← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm k j]

theorem future_hit {x : ℕ} (hit : ReachesOne x) (i : ℕ) : ReachesOne (T₁^[i] x) := by
  obtain ⟨j,hj⟩ := (hit_iff x).mp hit
  have h : T₁^[2] 1 = 1 := rfl
  apply (hit_iff _).mpr
  refine ⟨2*i+j-i,?_⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), Function.iterate_add_apply,
      hj, iterate_mul_eq h]

theorem Meets.transfer {x y : ℕ} (h : Meets x y) (miss : ¬ ReachesOne y) :
    ¬ ReachesOne x := by
  obtain ⟨i,j,e⟩ := h
  intro hit
  have t := future_hit hit i
  rw [e] at t
  exact miss_next miss j t

theorem eventually_unit {x : ℕ} (hx : 0 < x) : ∃ j : ℕ, T₁^[j] x % 3 ≠ 0 := by
  by_contra! h
  have dec (j : ℕ) : T₁^[j] x + j ≤ x := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hp := iterate_T₁_pos hx j
      have hn := h (j+1)
      rw [Function.iterate_succ_apply'] at hn ⊢
      generalize T₁^[j] x = v at hp hn ih ⊢
      unfold T₁ at hn ⊢
      split at hn <;> split <;> omega
  have := dec (x+1)
  omega

structure Least (m : ℕ) : Prop where
  pos : 0 < m
  unit : m%3 ≠ 0
  miss : ¬ ReachesOne m
  least : ∀ y : ℕ, y%3 ≠ 0 → Meets y m → m ≤ y

theorem least_on_path {x : ℕ} (hx : 0 < x) (miss : ¬ ReachesOne x) :
    ∃ m : ℕ, Meets m x ∧ Least m := by
  classical
  obtain ⟨i,hi⟩ := eventually_unit hx
  have h : ∃ y : ℕ, y%3 ≠ 0 ∧ Meets y x :=
    ⟨_,hi,0,i,rfl⟩
  obtain ⟨hu,hm⟩ := Nat.find_spec h
  exact ⟨_,hm,⟨by omega,hu,hm.transfer miss,
    fun y hy hmeet => Nat.find_min' h ⟨hy,hmeet.trans hm⟩⟩⟩

theorem Least.floor {m : ℕ} (h : Least m) (i : ℕ) : m ≤ T₁^[i] m :=
  h.least _ (unit_forward h.unit i) ⟨0,i,rfl⟩

theorem Least.eligible {m : ℕ} (h : Least m) : Eligible m := by
  have lb : 36000 ≤ m := large h.pos h.miss 0
  exact ⟨lb,residue (by omega) h.floor,h.unit⟩

theorem Least.prefix {m : ℕ} (h : Least m) (i : ℕ) (hi : 0 < i) :
    253*i < 401*oddCount m i := by
  by_contra! hlo
  obtain ⟨j,_,hd⟩ := drop_by_count h.eligible.1 hi hlo
  exact (not_lt_of_ge (h.floor j)) hd

end Descent
