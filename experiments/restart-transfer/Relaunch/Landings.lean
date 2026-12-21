import Relaunch.Lifts

/-! First entrances. Charge the full outgoing mass of each internal parent.
The parent and the weight can be arbitrary functions on this finite set. -/
namespace Collatz.RestartStudy.Packet
open Finset

variable {α : Type} [DecidableEq α]

/-- If the children dominate the parent, summation leaves just the root
mass and the total mass of edges leaving the finite set. -/
theorem landing_charge {nodes roots : Finset α} (parent : α → α)
    (mass outgoing : α → ℝ) (sub : roots ⊆ nodes)
    (inside : ∀ x ∈ nodes \ roots, parent x ∈ nodes)
    (expand : ∀ v ∈ nodes, mass v ≤
      (∑ x ∈ nodes \ roots with parent x = v, mass x) + outgoing v) :
    ∑ x ∈ roots, mass x ≤ ∑ v ∈ nodes, outgoing v := by
  have h := sum_le_sum expand
  rw [sum_add_distrib,sum_fiberwise_of_maps_to inside mass] at h
  have r := sum_sdiff (f:=mass) sub
  linarith

/-- Only parents with an outgoing edge need to be counted. -/
theorem landing_parents {nodes roots exits : Finset α} (parent : α → α)
    (mass outgoing : α → ℝ) {cap : ℝ} (sub : roots ⊆ nodes)
    (inside : ∀ x ∈ nodes \ roots, parent x ∈ nodes)
    (expand : ∀ v ∈ nodes, mass v ≤
      (∑ x ∈ nodes \ roots with parent x = v, mass x) + outgoing v)
    (part : exits ⊆ nodes) (away : ∀ v ∈ nodes, v ∉ exits → outgoing v = 0)
    (bounded : ∀ v ∈ exits, outgoing v ≤ cap) :
    ∑ x ∈ roots, mass x ≤ exits.card * cap := by
  have h := landing_charge parent mass outgoing sub inside expand
  have q := sum_le_sum bounded
  rw [sum_const, nsmul_eq_mul] at q
  rw [sum_subset part away] at q
  exact h.trans q

omit [DecidableEq α] in
/-- A threshold smaller than one full set of preimages forces zero labels.
The fiber condition includes the delay or permanent-failure filter. -/
theorem no_bad_landing {β : Type} [DecidableEq β]
    (source : Finset α) (bad : Finset β) (land : α → β) (limit : ℕ)
    (upper : source.card ≤ limit)
    (lower : ∀ v ∈ bad, limit < (source.filter fun z => land z = v).card) :
    bad = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  exact (Nat.not_lt_of_ge ((card_filter_le source _).trans upper)) (lower v hv)

/-- The constants for the parent estimate and the one-label bound. -/
theorem landing_constants :
    (51:ℚ) / 50 * 900000 * 750000 / 1000 < 689831805 ∧
    (1 - 1/54 : ℚ) * (203/249) > 4/5 ∧
    (4 + 3 / (15849/10000) : ℚ) < 8.51 * (693/1000) ∧
    (44399057829957534 : ℚ) / (10^12 * (51/50) * 900000) *
      (1 + 0.568 + 0.568^2 + 0.568^3 + 0.568^4) > 1/10 := by
  norm_num

/-- A comparison with a smaller orbit at different dates is sufficient if the
difference in elapsed times fits the difference in their budgets. -/
theorem landing_descent (step : ℕ → ℕ) (limit : ℕ → ℕ) (M : ℕ)
    (test : ∀ m, 0 < m → m ≤ M →
      (∃ t ≤ limit m, step^[t] m = 1) ∨
      (∃ y i j, 0 < y ∧ y < m ∧ step^[i] m = step^[j] y ∧
        i + 1 ≤ limit m ∧ limit y + i ≤ limit m + j))
    (stable : ∀ m t u, step^[t] m = 1 → t ≤ u → step^[u] m = 1 ∨ step (step^[u] m) = 1) :
    ∀ m, 0 < m → m ≤ M → ∃ t ≤ limit m, step^[t] m = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro pos bound
    rcases test m pos bound with h | ⟨y,i,j,ypos,lt,eq,bi,bud⟩
    · exact h
    obtain ⟨t,ht,hit⟩ := ih y lt ypos (by omega)
    by_cases tj : t ≤ j
    · rcases stable y t j hit tj with e | e
      · exact ⟨i, by omega, eq.trans e⟩
      · refine ⟨i+1,bi,?_⟩
        rw [Function.iterate_succ_apply',eq,e]
    · refine ⟨t-j+i,by omega,?_⟩
      rw [Function.iterate_add_apply,eq,← Function.iterate_add_apply,
          Nat.sub_add_cancel (by omega : j ≤ t), hit]

theorem landing_stable (m t u : ℕ) (hit : shortStep^[t] m = 1) (h : t ≤ u) :
    shortStep^[u] m = 1 ∨ shortStep (shortStep^[u] m) = 1 := by
  induction u, h using Nat.le_induction with
  | base => exact Or.inl hit
  | succ u _ ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with hu | hu
    · right
      rw [hu]
      rfl
    · exact Or.inl hu

end Collatz.RestartStudy.Packet
