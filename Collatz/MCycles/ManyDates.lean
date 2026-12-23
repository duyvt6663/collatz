import Collatz.MCycles.ManyChain
import Collatz.MCycles.MinExists

/-!
Rotate a whole shortcut period to a least local minimum. The cut can fall
anywhere in the originally listed period. Count every ascent and descent
and retain the full original period as the sum of their lengths.
-/
namespace ManyRise
open Collatz TwoRise

/-- A refinement of TwoRise.between recording the exact elapsed time. -/
theorem timed_between (x i j : ℕ) (hij : i < j) (hi : Valley x i) (hj : Valley x j)
    (hn : ∀ t, i < t → t < j → ¬ Valley x t) :
    ∃ k l, Leg (T₁^[i+1] x) (T₁^[j+1] x) k l ∧ k+l = j-i := by
  have first := ((valley_iff x i).mp hi).2
  have last := ((valley_iff x j).mp hj).1
  have hit : ∃ t, i < t ∧ T₁^[t] x % 2 = 0 := ⟨j, hij, last⟩
  let p := Nat.find hit
  have hpe : i < p ∧ T₁^[p] x % 2 = 0 := Nat.find_spec hit
  have hpj : p ≤ j := Nat.find_min' hit ⟨hij, last⟩
  have hip : i+1 < p := by
    by_contra h
    have hp : p = i+1 := by omega
    rw [hp] at hpe
    omega
  have tail (t : ℕ) (lo : p ≤ t) (hi' : t ≤ j) : T₁^[t] x % 2 = 0 := by
    induction t, lo using Nat.le_induction with
    | base => exact hpe.2
    | succ t ht ih =>
      have he := ih (by omega)
      by_contra h
      exact hn t (by omega) (by omega) ((valley_iff x t).mpr ⟨he, by omega⟩)
  refine ⟨p-(i+1), j+1-p, ⟨by omega, by omega, ?_, ?_, ?_⟩, by omega⟩
  · intro u hu
    rw [← Function.iterate_add_apply]
    have hne : T₁^[u+(i+1)] x % 2 ≠ 0 := by
      intro hz
      have hpu : p ≤ u+(i+1) := Nat.find_min' hit ⟨by omega, hz⟩
      omega
    omega
  · intro u hu
    rw [← Function.iterate_add_apply]
    exact tail _ (by omega) (by omega)
  · rw [← Function.iterate_add_apply, show p-(i+1)+(j+1-p)+(i+1) = j+1 by omega]


/-- In a half-open interval of dates starting and ending at valleys, take
    one leg for each valley date in the interval. Since a date i labels the
    valley at i+1, the last leg lands at the value at j+1. -/
theorem chain_interval (x m i j t : ℕ) (s : Finset ℕ) (hle : i ≤ j)
    (hi : Valley x i) (hj : Valley x j)
    (hs : ∀ q, q ∈ s ↔ i ≤ q ∧ q < j ∧ Valley x q)
    (hm : ∀ q ∈ s, m ≤ T₁^[q+1] x) (ht : s.card = t) :
    ∃ K, Chain m t (T₁^[i+1] x) (T₁^[j+1] x) K (j-i) := by
  classical
  induction t generalizing s i with
  | zero =>
    have he : i = j := by
      by_contra h
      have hmem := (hs i).mpr ⟨le_rfl,by omega,hi⟩
      have := Finset.card_pos.mpr ⟨i,hmem⟩
      omega
    subst i
    rw [Nat.sub_self]
    exact ⟨0, Chain.nil _⟩
  | succ t ih =>
    have hij : i < j := by
      obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
      have := (hs q).mp hq
      omega
    have hmem := (hs i).mpr ⟨le_rfl,hij,hi⟩
    have hit : ∃ r, i < r ∧ Valley x r := ⟨j,hij,hj⟩
    let r := Nat.find hit
    obtain ⟨hir,hr⟩ : i < r ∧ Valley x r := Nat.find_spec hit
    have hrj : r ≤ j := Nat.find_min' hit ⟨hij,hj⟩
    have least (q : ℕ) (hq : i < q) (hv : Valley x q) : r ≤ q :=
      Nat.find_min' hit ⟨hq,hv⟩
    obtain ⟨a,b,H,hab⟩ := timed_between x i r hir hi hr
      (fun q hq hq' hv => (not_lt_of_ge (least q hq hv)) hq')
    have hrest (q : ℕ) : q ∈ s.erase i ↔ r ≤ q ∧ q < j ∧ Valley x q := by
      rw [Finset.mem_erase, hs]
      constructor
      · rintro ⟨hne,hlo,hlt,hv⟩
        exact ⟨least q (by omega) hv,hlt,hv⟩
      · rintro ⟨hlo,hlt,hv⟩
        exact ⟨by omega,by omega,hlt,hv⟩
    have hcount : (s.erase i).card = t := by
      rw [Finset.card_erase_of_mem hmem, ht, Nat.succ_sub_one]
    obtain ⟨K,C⟩ := ih r (s.erase i) hrj hr hrest
      (fun q hq => hm q (Finset.mem_erase.mp hq).2) hcount
    rw [show j-i = a+b+(j-r) by omega]
    exact ⟨a+K,Chain.cons (hm i hmem) H C⟩

private theorem recur {x p : ℕ} (hr : T₁^[p] x = x) (i : ℕ) :
    T₁^[p+i] x = T₁^[i] x := by
  rw [Nat.add_comm p i, Function.iterate_add_apply, hr]

private theorem repeat_valley {x p : ℕ} (hr : T₁^[p] x = x) (i : ℕ) :
    Valley x (p+i) ↔ Valley x i := by
  unfold Valley
  rw [Nat.add_assoc p i 1, Nat.add_assoc p i 2, recur hr, recur hr, recur hr]

/-- The count-to-chain conversion also holds for nonprimitive walks. -/
theorem decompose_walk (t x p : ℕ) (hx : 0 < x) (hp : 0 < p) (hr : T₁^[p] x = x)
    (hcard : ((Finset.range p).filter fun j =>
      T₁^[j+1] x < T₁^[j] x ∧ T₁^[j+1] x < T₁^[j+2] x).card = t) :
    ∃ i K : ℕ, Chain (T₁^[i] x) t (T₁^[i] x) (T₁^[i] x) K p ∧ 0 < t := by
  let s := (Finset.range p).filter fun q =>
    T₁^[q+1] x < T₁^[q] x ∧ T₁^[q+1] x < T₁^[q+2] x
  change s.card = t at hcard
  have mem (q : ℕ) : q ∈ s ↔ q < p ∧ Valley x q := by
    simp only [s, Finset.mem_filter, Finset.mem_range, Valley]
  have hs : s.Nonempty := by
    obtain ⟨q,hq,hv⟩ := min_exists x p hx hp hr
    exact ⟨q,(mem q).mpr ⟨hq,hv⟩⟩
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image s (fun q => T₁^[q+1] x) hs
  obtain ⟨hip,hvi⟩ := (mem i).mp hi
  -- Reindex valley dates into [i, p+i) by moving the earlier ones forward.
  let f (q : ℕ) := if q < i then p+q else q
  have hsize : (s.image f).card = t := by
    rw [← hcard, Finset.card_image_iff]
    intro a ha b hb he
    have ha' := ((mem a).mp ha).1
    have hb' := ((mem b).mp hb).1
    unfold f at he
    split_ifs at he <;> omega
  have dates (q : ℕ) : q ∈ s.image f ↔ i ≤ q ∧ q < p+i ∧ Valley x q := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨hap,hva⟩ := (mem a).mp ha
      unfold f
      split
      · exact ⟨by omega,by omega,(repeat_valley hr a).mpr hva⟩
      · exact ⟨by omega,by omega,hva⟩
    · rintro ⟨hlo,hhi,hv⟩
      by_cases hq : q < p
      · exact ⟨q,(mem q).mpr ⟨hq,hv⟩,if_neg (not_lt_of_ge hlo)⟩
      · have he : p+(q-p) = q := by omega
        have hv' : Valley x (q-p) := (repeat_valley hr _).mp (by rwa [he])
        exact ⟨q-p,(mem _).mpr ⟨by omega,hv'⟩,(if_pos (by omega : q-p < i)).trans he⟩
  have least (q : ℕ) (hq : q ∈ s.image f) : T₁^[i+1] x ≤ T₁^[q+1] x := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hq
    unfold f
    split
    · rw [Nat.add_assoc, recur hr]
      exact hmin a ha
    · exact hmin a ha
  obtain ⟨K,C⟩ := chain_interval x _ i (p+i) t (s.image f) (by omega)
    hvi ((repeat_valley hr i).mpr hvi) dates least hsize
  rw [Nat.add_assoc p i 1, recur hr, Nat.add_sub_cancel] at C
  exact ⟨i+1,K,C,hcard ▸ Finset.card_pos.mpr hs⟩

/-- A primitive period gives exactly t legs starting at a least local minimum.
    D is the period of the original start, including the distinct-state check. -/
theorem decompose_min (t x : ℕ) (hc : IsMCycle t x) :
    ∃ i K D : ℕ, Chain (T₁^[i] x) t (T₁^[i] x) (T₁^[i] x) K D ∧
      0 < t ∧ T₁^[D] x = x ∧ ((List.range D).map (T₁^[·] x)).Nodup ∧
      ((Finset.range D).filter fun j =>
        T₁^[j+1] x < T₁^[j] x ∧ T₁^[j+1] x < T₁^[j+2] x).card = t := by
  obtain ⟨hx,p,hp,hr,hnd,hcard⟩ := hc
  obtain ⟨i,K,C,ht⟩ := decompose_walk t x p hx hp hr hcard
  exact ⟨i,K,p,C,ht,hr,hnd,hcard⟩

end ManyRise
