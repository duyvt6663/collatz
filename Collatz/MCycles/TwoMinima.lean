import Collatz.MCycles.TwoBounds
import Collatz.MCycles.Between
import Collatz.MCycles.MinExists

/-! Count the local minima in the exact convention of Collatz.IsMCycle.
    In particular the first point need not be a minimum. -/
namespace TwoRise
open Collatz Finset

def dates (x p : ℕ) : Finset ℕ :=
  (Finset.range p).filter fun i =>
    T₁^[i+1] x < T₁^[i] x ∧ T₁^[i+1] x < T₁^[i+2] x

private theorem mem_dates {x p t : ℕ} : t ∈ dates x p ↔ t < p ∧ Valley x t := by
  simp only [dates, Finset.mem_filter, Finset.mem_range, Valley]

private theorem recur {x p : ℕ} (hr : T₁^[p] x = x) (i : ℕ) :
    T₁^[p+i] x = T₁^[i] x := by
  rw [Nat.add_comm p i, Function.iterate_add_apply, hr]

private theorem repeat_valley {x p : ℕ} (hr : T₁^[p] x = x) (i : ℕ) :
    Valley x (p+i) ↔ Valley x i := by
  unfold Valley
  rw [Nat.add_assoc p i 1, Nat.add_assoc p i 2, recur hr, recur hr, recur hr]

/-- From the last minimum to the first, including the wrap around the endpoint.
    The first and last dates may be equal for a one-minimum cycle. -/
private theorem wrap {x p i j : ℕ} (hr : T₁^[p] x = x) (hi : i ∈ dates x p)
    (hj : j ∈ dates x p) (hfirst : ∀ t ∈ dates x p, i ≤ t)
    (hlast : ∀ t ∈ dates x p, t ≤ j) :
    ∃ k l, Leg (T₁^[j+1] x) (T₁^[i+1] x) k l := by
  obtain ⟨_,hvi⟩ := mem_dates.mp hi
  obtain ⟨hjp,hvj⟩ := mem_dates.mp hj
  have none : ∀ t, j < t → t < p+i → ¬ Valley x t := by
    intro t h₁ h₂ hv
    by_cases h : t < p
    · exact (not_le_of_gt h₁) (hlast t (mem_dates.mpr ⟨h,hv⟩))
    · have ht : t = p+(t-p) := by omega
      have hv' : Valley x (t-p) := (repeat_valley hr _).mp (by rwa [← ht])
      have := hfirst (t-p) (mem_dates.mpr ⟨by omega,hv'⟩)
      omega
  obtain ⟨k,l,H⟩ := between x j (p+i) (by omega) hvj ((repeat_valley hr i).mpr hvi) none
  rw [Nat.add_assoc p i 1, recur hr] at H
  exact ⟨k,l,H⟩

private theorem ordered_dates {x p i j : ℕ} (hr : T₁^[p] x = x)
    (hnd : ((List.range p).map (T₁^[·] x)).Nodup) (hij : i < j)
    (hs : dates x p = {i,j}) : False := by
  have mem (t : ℕ) : t ∈ dates x p ↔ t = i ∨ t = j := by simp [hs]
  have hi := (mem i).mpr (Or.inl rfl)
  have hj := (mem j).mpr (Or.inr rfl)
  obtain ⟨hip,hvi⟩ := mem_dates.mp hi
  obtain ⟨hjp,hvj⟩ := mem_dates.mp hj
  have no_mid : ∀ t, i < t → t < j → ¬ Valley x t := by
    intro t h₁ h₂ hv
    have := (mem t).mp (mem_dates.mpr ⟨by omega,hv⟩)
    omega
  obtain ⟨a,b,A⟩ := between x i j hij hvi hvj no_mid
  obtain ⟨c,e,B⟩ := wrap hr hi hj
    (fun t ht => by have := (mem t).mp ht; omega)
    (fun t ht => by have := (mem t).mp ht; omega)
  obtain ⟨h₁,h₂,_⟩ := two_legs A B
  have eq : T₁^[i] x = T₁^[j] x := (pred_two x i hvi h₁).trans (pred_two x j hvj h₂).symm
  have inj := (List.nodup_map_iff_inj_on List.nodup_range).mp hnd
  exact hij.ne (inj i (List.mem_range.mpr hip) j (List.mem_range.mpr hjp) eq)

/-- No positive simple shortcut cycle has exactly two local minima. -/
theorem no_two (x : ℕ) : ¬ IsMCycle 2 x := by
  rintro ⟨_,p,_,hr,hnd,hcard⟩
  change (dates x p).card = 2 at hcard
  obtain ⟨i,j,hne,hs⟩ := Finset.card_eq_two.mp hcard
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact ordered_dates hr hnd hij hs
  · exact ordered_dates hr hnd hji (by rw [hs, Finset.pair_comm])

private theorem after_one (d : ℕ) : T₁^[d] 1 = 1 ∨ T₁^[d] 1 = 2 := by
  induction d with
  | zero => exact Or.inl rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h|h
    · rw [h]
      exact Or.inr rfl
    · rw [h]
      exact Or.inl rfl

/-- A return through a single minimum can only start on the usual loop. -/
theorem one (x : ℕ) (h : IsMCycle 1 x) : x = 1 ∨ x = 2 := by
  obtain ⟨_,p,_,hr,_,hcard⟩ := h
  change (dates x p).card = 1 at hcard
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hcard
  have hmem : i ∈ dates x p := by simp [hi]
  obtain ⟨k,l,H⟩ := wrap hr hmem hmem
    (fun t ht => by simp [hi] at ht; omega)
    (fun t ht => by simp [hi] at ht; omega)
  have h1 := (two_legs H H).1
  have hip := (mem_dates.mp hmem).1
  have hp : p-(i+1)+(i+1) = p := by omega
  have ret : T₁^[p-(i+1)] 1 = x := by
    calc
      _ = T₁^[p-(i+1)] (T₁^[i+1] x) := congrArg (T₁^[p-(i+1)]) h1.symm
      _ = _ := by rw [← Function.iterate_add_apply, hp, hr]
  have := after_one (p-(i+1))
  rwa [ret] at this

/-- The repository's target at M = 2, without a computational range hypothesis. -/
theorem up_to_two : Collatz.NoMCyclesUpTo 2 := by
  intro m hm x hx hcycle
  have hpos : 0 < m := by
    obtain ⟨hx',p,hp,hr,_,hc⟩ := hcycle
    obtain ⟨i,hi,hv⟩ := min_exists x p hx' hp hr
    change (dates x p).card = m at hc
    rw [← hc]
    exact Finset.card_pos.mpr ⟨i, mem_dates.mpr ⟨hi,hv⟩⟩
  rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl
  · have := one x hcycle
    omega
  · exact no_two x hcycle

end TwoRise
