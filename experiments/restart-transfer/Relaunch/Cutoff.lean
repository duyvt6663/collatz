import Relaunch.Basic

/-! Summing a strict local upper bound over a finite inverse forest.
Nodes may be path occurrences. Observations may be internal nodes. -/
namespace Collatz.RestartStudy.Packet

open Finset

variable {α : Type} [DecidableEq α]

theorem forest_mass {nodes roots : Finset α} (parent : α → α)
    (mass : α → ℝ) (δ : ℝ) (sub : roots ⊆ nodes)
    (inside : ∀ x ∈ nodes \ roots, parent x ∈ nodes)
    (localCap : ∀ v ∈ nodes,
      ∑ x ∈ nodes \ roots with parent x = v, mass x ≤ (1-δ)*mass v) :
    δ * ∑ x ∈ nodes, mass x ≤ ∑ x ∈ roots, mass x := by
  have h := sum_le_sum localCap
  rw [sum_fiberwise_of_maps_to inside mass, ← mul_sum] at h
  have r := sum_sdiff (f:=mass) sub
  linarith

/-- Any observed subset can be counted, even when the path through
one observation continues to another. -/
theorem forest_count {nodes roots seen : Finset α} (parent : α → α)
    (mass : α → ℝ) {δ c : ℝ} (sub : roots ⊆ nodes) (s : seen ⊆ nodes)
    (inside : ∀ x ∈ nodes \ roots, parent x ∈ nodes)
    (localCap : ∀ v ∈ nodes,
      ∑ x ∈ nodes \ roots with parent x = v, mass x ≤ (1-δ)*mass v)
    (nonneg : ∀ x ∈ nodes, 0 ≤ mass x) (hd : 0 ≤ δ)
    (floorMass : ∀ x ∈ seen, c ≤ mass x) :
    δ * (seen.card * c) ≤ ∑ x ∈ roots, mass x := by
  have h := sum_le_sum floorMass
  rw [sum_const, nsmul_eq_mul] at h
  have h' := sum_le_sum_of_subset_of_nonneg (f:=mass) s
    (fun i hi _ => nonneg i hi)
  exact (mul_le_mul_of_nonneg_left (h.trans h') hd).trans
    (forest_mass parent mass δ sub inside localCap)

omit [DecidableEq α] in
/-- A cut by time with two weights. Before the cut pay against the
upper weight. At and after the cut pay one uniform price per node. -/
theorem cut_count (S : Finset α) (early : α → Prop) [DecidablePred early]
    (low high : α → ℝ) {A B C L : ℝ}
    (pos : 0 ≤ A) (posHigh : ∀ x ∈ S, 0 ≤ high x)
    (upper : ∑ x ∈ S, high x ≤ B) (lower : L ≤ ∑ x ∈ S, low x)
    (first : ∀ x ∈ S, early x → low x ≤ A * high x)
    (last : ∀ x ∈ S, ¬early x → low x ≤ C) :
    L ≤ A*B + (S.filter (fun x => ¬early x)).card * C := by
  have a : ∑ x ∈ S with early x, low x ≤ A*B := by
    refine le_trans (b:=∑ x ∈ S with early x, A*high x) ?_ ?_
    · apply sum_le_sum
      intro x hx
      exact first x (mem_filter.mp hx).1 (mem_filter.mp hx).2
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg
      (filter_subset early S) (fun i hi _ => posHigh i hi)).trans upper) pos
  have b : ∑ x ∈ S with ¬early x, low x ≤
      (S.filter (fun x => ¬early x)).card * C := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro x hx
    exact last x (mem_filter.mp hx).1 (mem_filter.mp hx).2
  rw [← sum_filter_add_sum_filter_not S early low] at lower
  exact lower.trans (add_le_add a b)

theorem window_exponents :
    (1/5 : ℝ) + 303/1000 * (198/100) = 79994/100000 ∧
    (79994/100000 : ℝ) < 4/5 ∧ (4/5 : ℝ) < 9017/11250 ∧
    (468*303-200*168 : ℝ) / (1000*(303-168)) = 9017/11250 ∧
    (1985/1000 : ℝ) < (468-200)/(303-168) ∧
    ((1000-468)/168 : ℝ) < 317/100 := by norm_num

end Collatz.RestartStudy.Packet
