import Collatz.MCycles.Between

/-!
Three local minima give successive pairs of odd and even runs.
The last pair can extend across the chosen start of the period.
-/
namespace ThreeRise
open Collatz TwoRise Finset

private theorem sorted_three (s : Finset ℕ) (h : s.card = 3) :
    ∃ i j k, i < j ∧ j < k ∧ s = {i,j,k} := by
  have hs := Finset.card_pos.mp (show 0 < s.card by omega)
  let i := s.min' hs
  have hi : i ∈ s := s.min'_mem hs
  have hc : (s.erase i).card = 2 := by rw [Finset.card_erase_of_mem hi, h]
  obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp hc
  have gt (t : ℕ) (ht : t ∈ s.erase i) : i < t := by
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp ht
    exact lt_of_le_of_ne (s.min'_le t hm) (Ne.symm hne)
  have eq := (Finset.insert_erase hi).symm
  rw [he] at eq
  rcases lt_or_gt_of_ne hab with hlt|hgt
  · exact ⟨i,a,b,gt a (by simp [he]),hlt,eq⟩
  · rw [Finset.pair_comm a b] at eq
    exact ⟨i,b,a,gt b (by simp [he]),hgt,eq⟩

private theorem recur {x p : ℕ} (hr : T₁^[p] x = x) (i : ℕ) :
    T₁^[p+i] x = T₁^[i] x := by
  rw [Nat.add_comm p i, Function.iterate_add_apply, hr]

private theorem repeat_valley {x p : ℕ} (hr : T₁^[p] x = x) (i : ℕ) :
    Valley x (p+i) ↔ Valley x i := by
  unfold Valley
  rw [Nat.add_assoc p i 1, Nat.add_assoc p i 2, recur hr, recur hr, recur hr]

/-- Three consecutive valleys in cyclic order. The first two minima occur at
    different positions strictly within the period, so their values differ. -/
theorem decompose (x : ℕ) (h : IsMCycle 3 x) :
    ∃ m n r a b c d e f : ℕ, Leg m n a b ∧ Leg n r c d ∧ Leg r m e f ∧ m ≠ n := by
  obtain ⟨_,p,_,hr,hnd,hcard⟩ := h
  obtain ⟨i,j,k,hij,hjk,hs⟩ := sorted_three _ hcard
  have mem (t : ℕ) : t < p ∧ Valley x t ↔ t = i ∨ t = j ∨ t = k := by
    have ht := Finset.ext_iff.mp hs t
    simpa only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton, Valley] using ht
  obtain ⟨_,hi⟩ := (mem i).mpr (by omega)
  obtain ⟨_,hj⟩ := (mem j).mpr (by omega)
  obtain ⟨hkp,hk⟩ := (mem k).mpr (by omega)
  have no_ij : ∀ t, i < t → t < j → ¬ Valley x t := by
    intro t ht ht' hv
    have := (mem t).mp ⟨by omega,hv⟩
    omega
  have no_jk : ∀ t, j < t → t < k → ¬ Valley x t := by
    intro t ht ht' hv
    have := (mem t).mp ⟨by omega,hv⟩
    omega
  have no_ki : ∀ t, k < t → t < p+i → ¬ Valley x t := by
    intro t ht ht' hv
    by_cases htp : t < p
    · have := (mem t).mp ⟨htp,hv⟩
      omega
    · have ht0 : p+(t-p) = t := by omega
      have hv' : Valley x (t-p) := (repeat_valley hr _).mp (by rwa [ht0])
      have := (mem (t-p)).mp ⟨by omega,hv'⟩
      omega
  obtain ⟨a,b,A⟩ := between x i j hij hi hj no_ij
  obtain ⟨c,d,B⟩ := between x j k hjk hj hk no_jk
  obtain ⟨e,f,C⟩ := between x k (p+i) (by omega) hk ((repeat_valley hr i).mpr hi) no_ki
  rw [Nat.add_assoc p i 1, recur hr] at C
  refine ⟨_,_,_,a,b,c,d,e,f,A,B,C,?_⟩
  intro heq
  have inj := (List.nodup_map_iff_inj_on List.nodup_range).mp hnd
  have := inj (i+1) (List.mem_range.mpr (by omega)) (j+1) (List.mem_range.mpr (by omega)) heq
  omega

end ThreeRise
