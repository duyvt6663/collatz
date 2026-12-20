import Collatz.Escape.Trace
import Collatz.E04Equivalence

/-!
# What the meeting test says about the original conjecture

A meeting with a smaller positive start is safe for the full conjecture.
A repeat of the same path alone is safe only for boundedness. We retain
such starts, so a repeat without a smaller meeting exhibits a bad cycle.
-/

noncomputable section
namespace Collatz.Escape
open Cycles Finset Filter
open scoped Classical Topology

/-- Keep a start until its path meets a smaller positive start. -/
def unjoined (x n : ℕ) : Prop :=
  ∀ y : ℕ, 0 < y → y < x → ∀ i j : ℕ, i ≤ n → j ≤ n → T₁^[i] x ≠ T₁^[j] y

def unresolved (B n : ℕ) : Finset ℕ := (Icc 2 B).filter (fun x => unjoined x n)

theorem unjoined_anti {x n m : ℕ} (h : n ≤ m) (a : unjoined x m) : unjoined x n :=
  fun y hy hxy i j hi hj => a y hy hxy i j (hi.trans h) (hj.trans h)

theorem clear_unjoined {x n : ℕ} (h : clear x n) : unjoined x n :=
  fun y hy hxy i j hi hj e => hxy.ne (h y hy hxy.le i j hi hj e).1.symm

private theorem reach_later {y : ℕ} (h : ReachesOne y) (j : ℕ) :
    ReachesOne (T₁^[j] y) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨a,_,ha⟩ := exists_iterate_T_eq_iterate_T₁ j y
  rw [← ha]
  rcases le_total a k with le | le
  · exact ⟨k-a,by rw [← Function.iterate_add_apply,Nat.sub_add_cancel le,hk]⟩
  · rw [← Nat.sub_add_cancel le,Function.iterate_add_apply,hk]
    exact cycle_124_reachesOne _ (T_iterate_1_mem_cycle _)

theorem reach_of_meet {x y : ℕ} (h : sameComponent x y) (hr : ReachesOne y) :
    ReachesOne x := by
  obtain ⟨i,j,e⟩ := h
  obtain ⟨a,_,ha⟩ := exists_iterate_T_eq_iterate_T₁ i x
  obtain ⟨k,hk⟩ := reach_later hr j
  exact ⟨k+a,by rw [Function.iterate_add_apply,ha,e,hk]⟩

private theorem hits_one {x : ℕ} (hr : ReachesOne x) : ∃ i, T₁^[i] x = 1 := by
  obtain ⟨k,hk⟩ := hr
  obtain ⟨a,ha,he⟩ := exists_iterate_T_eq_iterate_T₁ k x
  rw [← Nat.sub_add_cancel ha,Function.iterate_add_apply,hk] at he
  rcases iterate_T_one (a-k) with e | e | e <;> rw [e] at he
  · exact ⟨k,he.symm⟩
  · exact ⟨2+k,by rw [Function.iterate_add_apply,← he]; decide⟩
  · exact ⟨1+k,by rw [Function.iterate_add_apply,← he]; decide⟩

/-- Every still-unjoined repeat exposes a nontrivial periodic point. -/
theorem short_cycle_witness {x n : ℕ} (hx : 1 < x) (hu : unjoined x n) (hr : ¬clear x n) :
    ∃ z p, 2 < z ∧ 0 < p ∧ p ≤ n ∧ T₁^[p] z = z ∧ ¬ReachesOne z := by
  have rep : ∃ i j : ℕ, i < j ∧ j ≤ n ∧ T₁^[i] x = T₁^[j] x := by
    by_contra! h
    apply hr
    intro y hy hxy i j hi hj e
    rcases hxy.lt_or_eq with lt | eq
    · exact (hu y hy lt i j hi hj e).elim
    subst y
    exact ⟨rfl,le_antisymm (le_of_not_gt fun lt => h j i lt hi e.symm)
      (le_of_not_gt fun lt => h i j lt hj e)⟩
  obtain ⟨i,j,hi,hj,e⟩ := rep
  have per : T₁^[j-i] (T₁^[i] x) = T₁^[i] x := by
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel hi.le,e]
  have h1 : T₁^[i] x ≠ 1 := hu 1 (by decide) hx i 0 (by omega) (by omega)
  have h2 : T₁^[i] x ≠ 2 := hu 1 (by decide) hx i 1 (by omega) (by omega)
  have hp := iterate_T₁_pos (show 0 < x by omega) i
  refine ⟨_,j-i,show 2 < T₁^[i] x by omega,by omega,by omega,per,?_⟩
  exact fun hrz => (mem_one_two_of_periodic_reachesOne (by omega) per hrz).elim h1 h2

theorem cycle_witness {x n : ℕ} (hx : 1 < x) (hu : unjoined x n) (hr : ¬clear x n) :
    ∃ z p, 0 < z ∧ 0 < p ∧ T^[p] z = z ∧ ¬ReachesOne z := by
  obtain ⟨z,p,hz,hp,_,he,hn⟩ := short_cycle_witness hx hu hr
  obtain ⟨a,ha,ht⟩ := exists_iterate_T_eq_iterate_T₁ p z
  exact ⟨z,a,by omega,by omega,ht.trans he,hn⟩

theorem clear_before_period (hV : VerifiedBelow (2^71)) {x n : ℕ}
    (hx : 1 < x) (hn : n < 114208327604) (hu : unjoined x n) : clear x n := by
  by_contra hr
  obtain ⟨z,p,hz,hp,hl,he,_⟩ := short_cycle_witness hx hu hr
  have h := (period_ge_of_verified_2pow71 hV hz hp he).1
  omega

private theorem least_member {x : ℕ} (hx : 0 < x) :
    ∃ y, 0 < y ∧ y ≤ x ∧ sameComponent x y ∧ ∀ n, unjoined y n := by
  have h : ∃ y, 0 < y ∧ sameComponent x y := ⟨x,hx,0,0,rfl⟩
  obtain ⟨hp,he⟩ := Nat.find_spec h
  refine ⟨_,hp,Nat.find_min' h ⟨hx,0,0,rfl⟩,he,?_⟩
  intro n z hz lt i j _ _ eq
  exact (Nat.find_min h lt) ⟨hz,common_component he ⟨j,i,eq.symm⟩⟩

/-- A failed instance forces one fixed, permanently surviving start. -/
theorem permanent_obstruction {x : ℕ} (hx : 0 < x) (hr : ¬ReachesOne x) :
    ∃ y, 1 < y ∧ y ≤ x ∧ sameComponent x y ∧ ∀ n, unjoined y n := by
  obtain ⟨y,hy,le,he,hu⟩ := least_member hx
  have h : y ≠ 1 := fun e => hr (reach_of_meet he ⟨0,e⟩)
  exact ⟨y,by omega,le,he,hu⟩

theorem verified_of_empty {B n : ℕ} (h : unresolved B n = ∅) : VerifiedBelow (B+1) := by
  intro x hx hb
  by_contra hr
  obtain ⟨y,hy,hl,_,hu⟩ := permanent_obstruction hx hr
  have hm : y ∈ unresolved B n := mem_filter.mpr ⟨mem_Icc.mpr ⟨hy,by omega⟩,hu n⟩
  simp [h] at hm

theorem full_fixed_iff (B : ℕ) : (∃ n, unresolved B n = ∅) ↔ VerifiedBelow (B+1) := by
  constructor
  · rintro ⟨n,h⟩
    exact verified_of_empty h
  · intro h
    have hu : ∀ᶠ n in atTop, ∀ x ∈ Icc 2 B, ¬unjoined x n := by
      apply (eventually_all_finset _).2
      intro x hx
      obtain ⟨hl,hr⟩ := mem_Icc.mp hx
      obtain ⟨i,hi⟩ := hits_one (h x (by omega) (by omega))
      filter_upwards [eventually_ge_atTop i] with n hn a
      exact a 1 (by decide) hl i 0 hn (by omega) hi
    obtain ⟨n,hn⟩ := hu.exists
    exact ⟨n,eq_empty_of_forall_notMem fun x hm =>
      hn x (mem_filter.mp hm).1 (mem_filter.mp hm).2⟩

theorem full_trace_iff : (∀ B, ∃ n, unresolved B n = ∅) ↔ Conjecture :=
  ⟨fun h x hx => (full_fixed_iff x).mp (h x) x hx (by omega),
    fun h B => (full_fixed_iff B).mpr fun x hx _ => h x hx⟩

/-- Exactly the cycle part of the conjecture is needed to discard every
unjoined repetition. This implication does not assume boundedness. -/
theorem cycles_iff_repeats :
    (∀ x n, 1 < x → unjoined x n → clear x n) ↔ NoNontrivialCycles := by
  constructor
  · intro h x p hx hp he
    by_cases hr : ReachesOne x
    · obtain ⟨k,hk⟩ := hr
      have hk' : k ≤ p*k := Nat.le_mul_of_pos_left _ hp
      have hm := iterate_mul_eq he k
      rw [← Nat.sub_add_cancel hk',Function.iterate_add_apply,hk] at hm
      rw [← hm]
      exact T_iterate_1_mem_cycle _
    obtain ⟨y,hy,_,hc,hu⟩ := permanent_obstruction hx hr
    have he' : ¬BoundedPath y := ((root_iff (by omega : 0 < y)).mpr
      fun n => h y n hy (hu n)).2.1
    obtain ⟨i,j,e⟩ := hc
    have hux := unbounded_in_component he' (show sameComponent y x from ⟨j,i,e.symm⟩)
    apply (hux ⟨(range p).sup fun t => T^[t] x,?_⟩).elim
    intro i
    obtain ⟨a,_,ha⟩ := exists_iterate_T_eq_iterate_T₁ i x
    rw [← ha,periodic_mod x p hp he a]
    exact le_sup (f := fun t => T^[t] x) (mem_range.mpr (Nat.mod_lt _ hp))
  · intro h x n hx hu
    by_contra hr
    obtain ⟨z,p,hz,hp,he,hn⟩ := cycle_witness hx hu hr
    exact hn (cycle_124_reachesOne z (h z p hz hp he))

theorem full_split :
    ((∀ x n, 1 < x → unjoined x n → clear x n) ∧
      (∀ B, ∃ n, remaining B n = ∅)) ↔ Conjecture := by
  rw [cycles_iff_repeats,trace_all_iff,equivalence]

end Collatz.Escape
