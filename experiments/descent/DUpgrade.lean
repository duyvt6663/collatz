import DBase

/-! A permanent exception forces arbitrarily late starts with a genuine
    finite descent, but no descent past their smaller odd predecessor. -/
namespace Descent
open Collatz Cycles

def Lasting (p : ℕ) : Prop := ∀ k : ℕ, p ≤ T₁^[k] p
def Falls (z : ℕ) : Prop := ∃ k : ℕ, 0 < k ∧ T₁^[k] z < z
def UpgradeStart (z : ℕ) : Prop := 54000 ≤ z ∧ (z%18 = 11 ∨ z%18 = 17)

/-- The first leg p to z and the later landing at y belong to a single path.
    Both endpoints p and y have no future descent. They may coincide. -/
structure Crossing (p z y : ℕ) : Prop where
  base : Eligible p
  lasting : Lasting p
  next : T₁ p = z
  link : 3*p+1 = 2*z
  start : UpgradeStart z
  smaller : y < z
  lower : p ≤ y
  landing : Eligible y
  stays : Lasting y
  before : ∃ j : ℕ, T₁^[j] z = 2*y
  hits : ∃ k : ℕ, 0 < k ∧ T₁^[k] z = y
  floor : ∀ k : ℕ, y ≤ T₁^[k] z

private theorem suffix_min (x N : ℕ) :
    ∃ i ≥ N, Lasting (T₁^[i] x) ∧ ∀ j ≥ N, T₁^[i] x ≤ T₁^[j] x := by
  classical
  have hex : ∃ v, ∃ i ≥ N, T₁^[i] x = v := ⟨_,N,le_rfl,rfl⟩
  obtain ⟨i,hi,he⟩ := Nat.find_spec hex
  have h (j : ℕ) (hj : N ≤ j) : T₁^[i] x ≤ T₁^[j] x := by
    rw [he]
    exact Nat.find_min' hex ⟨j,hj,rfl⟩
  refine ⟨i,hi,?_,h⟩
  intro k
  rw [← Function.iterate_add_apply]
  exact h (k+i) (by omega)

/-- An infinite odd run would force every power of two to divide x+1. -/
private theorem some_even (x : ℕ) : ∃ i, T₁^[i] x % 2 = 0 := by
  by_contra h
  have climb (i : ℕ) : 2^i * (T₁^[i] x + 1) = 3^i * (x+1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have ho : T₁^[i] x % 2 ≠ 0 := fun he => h ⟨i, he⟩
      have hs : 2 * (T₁ (T₁^[i] x) + 1) = 3 * (T₁^[i] x + 1) := by
        generalize T₁^[i] x = v at ho ⊢
        unfold T₁
        rw [if_neg ho]
        omega
      rw [Function.iterate_succ_apply', pow_succ 2, Nat.mul_assoc, hs,
        Nat.mul_left_comm, ih, pow_succ' 3, Nat.mul_assoc]
  have hd : 2^(x+1) ∣ x+1 := by
    apply ((show Nat.Coprime 2 3 by decide).pow (x+1) (x+1)).dvd_of_dvd_mul_left
    exact ⟨_,(climb _).symm⟩
  exact (Nat.lt_two_pow_self (n := x+1)).not_ge (Nat.le_of_dvd (Nat.succ_pos _) hd)

/-- Within an uninterrupted string of no-descent starts, every input is odd.
    Stop just before the first start which does descend. -/
private theorem first_break {u : ℕ} (hu : 0 < u) (start : Lasting u) :
    ∃ k, Lasting (T₁^[k] u) ∧ Falls (T₁ (T₁^[k] u)) := by
  classical
  obtain ⟨i,he⟩ := some_even u
  have hex : ∃ r : ℕ, Falls (T₁^[r] u) := by
    refine ⟨i,1,by decide,?_⟩
    have hp := iterate_T₁_pos hu i
    rw [Function.iterate_one, T₁_even he]
    omega
  have hf := Nat.find_spec hex
  have hp : 0 < Nat.find hex := by
    by_contra! hz
    rw [show Nat.find hex = 0 by omega, Function.iterate_zero_apply] at hf
    obtain ⟨k,_,hk⟩ := hf
    exact (start k).not_gt hk
  let k := Nat.find hex - 1
  have heq : Nat.find hex = k+1 := by unfold k; omega
  refine ⟨k,?_,?_⟩
  · intro j
    by_contra! bad
    have hj : 0 < j := by
      by_contra! h
      rw [show j = 0 by omega, Function.iterate_zero_apply] at bad
      exact Nat.lt_irrefl _ bad
    exact Nat.find_min hex (by omega : k < Nat.find hex) ⟨j,hj,bad⟩
  · rwa [heq, Function.iterate_succ_apply'] at hf

private theorem crossing_of_break {p : ℕ} (hp : 0 < p) (hm : ¬ ReachesOne p)
    (hu : p%3 ≠ 0) (stable : Lasting p) (fall : Falls (T₁ p)) :
    ∃ y, Crossing p (T₁ p) y := by
  have hb : 36000 ≤ p := large hp hm 0
  have hr := residue (by omega : 1 < p) stable
  have hl : 3*p+1 = 2*T₁ p := by rw [T₁_odd (by omega : p%2 = 1)]; omega
  have hz : UpgradeStart (T₁ p) := by unfold UpgradeStart; omega
  have h3 : T₁ p % 3 ≠ 0 := by omega
  obtain ⟨k,_,stay,hk⟩ := suffix_min (T₁ p) 0
  let y := T₁^[k] (T₁ p)
  obtain ⟨j,_,hj⟩ := fall
  have hlt : y < T₁ p := (hk j (by omega)).trans_lt hj
  have hlow : p ≤ y := stable (k+1)
  have hpos : 0 < k := by
    by_contra! h
    unfold y at hlt
    rw [show k = 0 by omega, Function.iterate_zero_apply] at hlt
    exact Nat.lt_irrefl _ hlt
  have eligible : Eligible y :=
    ⟨by omega,residue (by omega : 1 < y) stay,unit_forward h3 k⟩
  refine ⟨y,⟨hb,hr,hu⟩,stable,rfl,hl,hz,hlt,hlow,eligible,stay,?_,
    ⟨k,hpos,rfl⟩,fun n => hk n (Nat.zero_le _)⟩
  refine ⟨k-1,?_⟩
  have prev : y ≤ T₁^[k-1] (T₁ p) := hk _ (by omega)
  have step : T₁ (T₁^[k-1] (T₁ p)) = y := by
    rw [← Function.iterate_succ_apply' T₁ (k-1), show (k-1).succ = k by omega]
  generalize T₁^[k-1] (T₁ p) = v at prev step ⊢
  unfold T₁ at step
  split at step <;> omega

/-- A witness on every tail of the same orbit, with no assumption
    about repetition, growth, or the size of any exceptional set. -/
theorem upgrade_obstruction {x : ℕ} (hx : 0 < x) (miss : ¬ ReachesOne x) (N : ℕ) :
    ∃ i ≥ N, ∃ y, Crossing (T₁^[i] x) (T₁^[i+1] x) y := by
  obtain ⟨a,ha,hfirst,_⟩ := suffix_min x N
  have hl := large hx miss a
  have hr := residue (by omega : 1 < T₁^[a] x) hfirst
  have unit : T₁^[a+1] x % 3 ≠ 0 := by
    rw [Function.iterate_succ_apply', T₁_odd (by omega : T₁^[a] x % 2 = 1)]
    omega
  obtain ⟨b,hb,hsecond,_⟩ := suffix_min x (a+1)
  obtain ⟨k,hk,hfall⟩ := first_break (iterate_T₁_pos hx b) hsecond
  rw [← Function.iterate_add_apply] at hk hfall
  have hp := unit_forward unit (k+b-(a+1))
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : a+1 ≤ k+b)] at hp
  refine ⟨k+b,by omega,?_⟩
  rw [Function.iterate_succ_apply']
  exact crossing_of_break (iterate_T₁_pos hx _) (miss_next miss _) hp hk hfall

/-- A descent that has already occurred must be improved past the
    smaller odd predecessor, with the exact integer offset. -/
theorem upgrade_iff :
    Conjecture ↔ ∀ z : ℕ, UpgradeStart z → Falls z →
      ∃ k : ℕ, 0 < k ∧ 3*T₁^[k] z + 1 < 2*z := by
  constructor
  · intro h z hz _
    have hl := hz.1
    obtain ⟨k,hk⟩ := (hit_iff z).mp (h z (by omega))
    refine ⟨k,?_,by omega⟩
    by_contra! hzero
    rw [show k = 0 by omega, Function.iterate_zero_apply] at hk
    omega
  · intro h x hx
    by_contra miss
    obtain ⟨i,_,y,w⟩ := upgrade_obstruction hx miss 0
    obtain ⟨j,hj,he⟩ := w.hits
    obtain ⟨k,_,hk⟩ := h _ w.start ⟨j,hj,he ▸ w.smaller⟩
    have := w.floor k
    have := w.lower
    have := w.link
    omega

/-- It suffices to prove descent only at actual eligible landings whose
    double is reached from a slightly larger start in the prescribed classes. -/
theorem landing_iff :
    Conjecture ↔ ∀ z y : ℕ, UpgradeStart z → Eligible y →
      2*z ≤ 3*y+1 → y < z → (∃ j : ℕ, T₁^[j] z = 2*y) → Falls y := by
  constructor
  · intro h z y _ hy _ _ _
    have hb := hy.1
    obtain ⟨k,hk⟩ := (hit_iff y).mp (h y (by omega))
    refine ⟨k,?_,by omega⟩
    by_contra! hzero
    rw [show k = 0 by omega, Function.iterate_zero_apply] at hk
    omega
  · intro h x hx
    by_contra miss
    obtain ⟨i,_,y,w⟩ := upgrade_obstruction hx miss 0
    obtain ⟨k,_,hk⟩ := h _ _ w.start w.landing (by have := w.link; have := w.lower; omega)
      w.smaller w.before
    exact (w.stays k).not_gt hk

end Descent
