import Collatz.Statements

/-! Consequences for one starting value of the original Collatz map. -/
namespace TwoRise
open Collatz

/-- Every shortcut visit is also an ordinary visit. -/
theorem lift_date (x i : ℕ) : ∃ j : ℕ, T^[j] x = T₁^[i] x := by
  induction i with
  | zero => exact ⟨0, rfl⟩
  | succ i ih =>
    obtain ⟨j, hj⟩ := ih
    rw [Function.iterate_succ_apply']
    by_cases he : T₁^[i] x % 2 = 0
    · refine ⟨j+1, ?_⟩
      rw [Function.iterate_succ_apply', hj]
      simp only [T, T₁, if_pos he]
    · refine ⟨j+2, ?_⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hj]
      have he' : (3 * T₁^[i] x + 1) % 2 = 0 := by omega
      simp only [T, T₁, if_neg he, if_pos he']

private theorem away (x : ℕ) (hx : 0 < x) (hmiss : ¬ ReachesOne x) (i : ℕ) :
    2 < T₁^[i] x := by
  have hp : 0 < T₁^[i] x := by
    induction i with
    | zero => exact hx
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have hs (z : ℕ) (hz : 0 < z) : 0 < T₁ z := by
        unfold T₁
        split_ifs <;> omega
      exact hs _ ih
  obtain ⟨j, hj⟩ := lift_date x i
  by_contra! hc
  apply hmiss
  by_cases he : T₁^[i] x = 1
  · exact ⟨j, hj.trans he⟩
  · have ht : T₁^[i] x = 2 := by omega
    exact ⟨j+1, by rw [Function.iterate_succ_apply', hj, ht]; rfl⟩

/-- An injective sequence of natural numbers eventually leaves every bounded interval. -/
private theorem escapes (s : ℕ → ℕ) (hinj : Function.Injective s) (B : ℕ) :
    ∃ N : ℕ, ∀ i ≥ N, B < s i := by
  suffices ∀ b : ℕ, ∃ N : ℕ, ∀ i ≥ N, b ≤ s i from this (B+1)
  intro b
  induction b with
  | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
  | succ b ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases h : ∃ j, s j = b
    · obtain ⟨j, hj⟩ := h
      refine ⟨max N (j+1), fun i hi => ?_⟩
      have hl := hN i (by omega)
      have hne : s i ≠ s j := fun he => (show i ≠ j by omega) (hinj he)
      omega
    · refine ⟨N, fun i hi => ?_⟩
      have hl := hN i hi
      have hne : s i ≠ b := fun he => h ⟨i, he⟩
      omega

/-- If one ordinary start misses 1, its shortcut orbit either tends to infinity
    or reaches a primitive cycle having at least three local minima. -/
theorem single_path (bound : NoMCyclesUpTo 2) (x : ℕ) (hx : 0 < x) (hmiss : ¬ ReachesOne x) :
    (∀ B : ℕ, ∃ N : ℕ, ∀ i ≥ N, B < T₁^[i] x) ∨
    ∃ i m : ℕ, 3 ≤ m ∧ IsMCycle m (T₁^[i] x) := by
  classical
  let s := fun i : ℕ => T₁^[i] x
  by_cases h : ∃ j : ℕ, ∃ i < j, s i = s j
  · right
    let j := Nat.find h
    obtain ⟨i, hij, he⟩ : ∃ i < j, s i = s j := Nat.find_spec h
    let p := j - i
    have hp : 0 < p := by unfold p; omega
    have hr : T₁^[p] (s i) = s i := by
      change T₁^[p] (T₁^[i] x) = s i
      rw [← Function.iterate_add_apply, show p+i = j by unfold p; omega]
      exact he.symm
    have distinct : ((List.range p).map (T₁^[·] (s i))).Nodup := by
      apply List.Nodup.map_on _ List.nodup_range
      intro a ha b hb hab
      have ha' : a < j-i := List.mem_range.mp ha
      have hb' : b < j-i := List.mem_range.mp hb
      change T₁^[a] (T₁^[i] x) = T₁^[b] (T₁^[i] x) at hab
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at hab
      have hmin : ∀ t < j, ¬ ∃ u < t, s u = s t := fun _ ht => Nat.find_min h ht
      rcases lt_trichotomy a b with hlt | heq | hgt
      · exact (hmin (b+i) (by omega) ⟨a+i, by omega, hab⟩).elim
      · exact heq
      · exact (hmin (a+i) (by omega) ⟨b+i, by omega, hab.symm⟩).elim
    have hbig : 2 < s i := away x hx hmiss i
    obtain ⟨m, hm⟩ : ∃ m, IsMCycle m (s i) :=
      ⟨_, by exact ⟨by omega, p, hp, hr, distinct, rfl⟩⟩
    refine ⟨i, m, ?_, hm⟩
    by_contra! hc
    exact bound m (by omega) (s i) hbig hm
  · left
    apply escapes s
    intro i j hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact (h ⟨j, i, hlt, hij⟩).elim
    · exact heq
    · exact (h ⟨i, j, hgt, hij.symm⟩).elim

end TwoRise
