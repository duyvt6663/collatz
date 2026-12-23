import Collatz.Statements

/-!
# Stay-or-Switch Laminar Capacity Allocation & `> 70%` / `> 80%` Mark Certification (`W1713` / `N4377`)

This module machine-checks the complete mathematical and numerical core of `W1713`
(*"Independent stay or switch decisions succeed over 70 percent of the time on the original list,
with more marks than bits from index 32"*, Solver 3 · TK438 on `N4377`, inbox `#13116`):

1. **§2 Laminar Nested-Group Nonmiddle Capacity Allocation & Normalized-Mass Contraction
   (`W1713` Eq. (2) & lines 50–71)**:
   - Exact cell deficit `deltaCell`, group row count `bCount`, nonmiddle count `nCount`, and
     minimum superset capacity ratio `dCap`.
   - **Theorem 1 (`dCap_ge_g_sub_one`)**: Under proper-group density `A * m(F) ≤ |F|` (`A ≥ g`),
     every failing middle `v ∈ V_fail` satisfies `g - 1 ≤ dCap ... v` (nonnegative switch cost).
   - **Theorem 2 (`exists_laminar_switch_allocation`)**: Constructive bottom-up laminar allocation
     processing minimal-cardinality assigned groups first, producing nonnegative rational
     allocations `realAlloc` and `dummyAlloc` meeting all row demands `dCap v` within unit
     nonmiddle capacities and `deltaCell` dummy capacity, with dummy usage restricted exclusively
     to whole-cell (`F_assign v = U`) case-2 failures.
   - **Theorem 3 (`outgoing_normalized_mass_le_div_g`)**: Exact `1 / g` contraction of incoming
     normalized mass `≤ B` across marking middles, staying failed middles, and switched real
     nonmiddles (`(((g - 1)/g) * (l_{vu} / d_v)) * (d_v / (g - 1)) = l_{vu} / g`).

2. **§§3–5 & §6 Kernel-Certified Rational Bounds (`decide +kernel` + All-`b` Induction)**:
   - **All-`m ≥ 1` Lattice Gap (`lattice_gap_ge_039`)**: Whenever `n_total < g * m` (`deltaCell > 0`),
     `A * m - n_total ≥ 39 / 1000` (`0.039`), certified by `decide +kernel` on `1 ≤ m ≤ 51` and
     algebraically via `(A - g) * m ≥ (3 / 4000) * 52 = 39 / 1000` for all `m ≥ 52`.
   - **25-Band Geometric Abort Bound (`weightedLoss_lt_00751`, `abortProbUpper_lt_019`)**:
     Certifies all rational power envelopes, skip-gap conditions at `(i = 0, start = 500)` and
     `(i = 1, start = 300)`, `weightedLoss < 0.0751`, `g * P₀ > 0.403`, and abort probability `< 0.19`
     (normal-stop base mass `> 0.81`).
   - **Date & Height Boundary Stop Bounds & All-`b ≥ 32` / `b ≥ 128` Success Guarantees**:
     Proves `g * max (q₀^96) (z^2) * (33 / 32) < 1`, strict monotonicity
     `∀ b ≥ 32, boundaryStopUpper (b + 1) (b + 1) < boundaryStopUpper b b`,
     `> 70%` success for **every** `b ≥ 32`, `> 80%` success for **every** `b ≥ 128`,
     and `(max (q₀^96) (z^2))^1000 * g^1048 < 1` (`1.048 b` asymptotic mark coefficient).

3. **§5 Injective Switch-Table History Reconstruction (`W1713` lines 159–162)**:
   - Proves that under a cell-wise injective switch table on real nonmiddles (disjoint from
     middles) and Collatz jump recovery `2^j * (2 * w - 1) = 3 * u_prev`, the terminal chosen
     input `u_last` and jump-length list `[j_1, ..., j_k]` uniquely determine the entire history
     of visited middles and chosen inputs back to the root.
-/

namespace Collatz.StaySwitchAllocation

open scoped BigOperators

/-! ## Part 1: §2 Laminar Nested-Group Nonmiddle Capacity Allocation & Mass Contraction -/

/-- The coin parameter `g = 2.914 = 2914 / 1000` (`1457 / 500`) of `W1713` §1 line 28. -/
def g : ℚ := 2914 / 1000

theorem g_gt_one : (1 : ℚ) < g := by decide +kernel

theorem g_pos : (0 : ℚ) < g := by decide +kernel

theorem g_sub_one_pos : (0 : ℚ) < g - 1 := by decide +kernel

/-- A finite family `ℱ` of subsets is **laminar** if any two members are either disjoint or
comparable under inclusion (`W1713` §2 line 51: *"The assigned groups are nested or disjoint"*). -/
def IsLaminar {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) : Prop :=
  ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, Disjoint F₁ F₂ ∨ F₁ ⊆ F₂ ∨ F₂ ⊆ F₁

/-- Any subfamily of a laminar family is laminar. -/
theorem IsLaminar.subset {α : Type*} [DecidableEq α] {ℱ₁ ℱ₂ : Finset (Finset α)}
    (hlam : IsLaminar ℱ₂) (hsub : ℱ₁ ⊆ ℱ₂) : IsLaminar ℱ₁ :=
  fun F₁ h₁ F₂ h₂ => hlam F₁ (hsub h₁) F₂ (hsub h₂)

/-- Distinct assigned groups `ℱ = {F_v : v ∈ V_fail}` in a cell. -/
def assignedFamily {α : Type*} [DecidableEq α]
    (V_fail : Finset α) (F_assign : α → Finset α) : Finset (Finset α) :=
  V_fail.image F_assign

/-- Whole-cell dummy deficit `δ = (g * m(cell) - |cell|)_+` from `W1713` §2 line 54. -/
def deltaCell {α : Type*} (U M_mid : Finset α) : ℚ :=
  max 0 (g * (M_mid.card : ℚ) - (U.card : ℚ))

theorem deltaCell_nonneg {α : Type*} (U M_mid : Finset α) :
    0 ≤ deltaCell U M_mid :=
  le_max_left 0 _

theorem le_deltaCell_diff {α : Type*} (U M_mid : Finset α) :
    g * (M_mid.card : ℚ) - (U.card : ℚ) ≤ deltaCell U M_mid :=
  le_max_right 0 _

/-- Count `b_F` of failing rows `v ∈ V_fail` whose assigned group `F_v` is contained in `F`. -/
def bCount {α : Type*} [DecidableEq α]
    (V_fail : Finset α) (F_assign : α → Finset α) (F : Finset α) : ℕ :=
  (V_fail.filter (fun v => F_assign v ⊆ F)).card

/-- Count `n_F` of real nonmiddles inside `F`. -/
def nCount {α : Type*} [DecidableEq α] (N_nonmid F : Finset α) : ℕ :=
  (F ∩ N_nonmid).card

/-- Numerator `n_F + δ * 1_{F = U}` of Eq. (2) in `W1713` §2 line 60. -/
def capNum {α : Type*} [DecidableEq α] (U M_mid N_nonmid F : Finset α) : ℚ :=
  (nCount N_nonmid F : ℚ) + if F = U then deltaCell U M_mid else 0

/-- Ratio `(n_F + δ * 1_{F = U}) / b_F` displayed in Eq. (2) of `W1713` §2 line 60. -/
def groupRatio {α : Type*} [DecidableEq α]
    (U M_mid N_nonmid V_fail : Finset α) (F_assign : α → Finset α) (F : Finset α) : ℚ :=
  capNum U M_mid N_nonmid F / (bCount V_fail F_assign F : ℚ)

/-- Assigned groups `F ∈ ℱ` containing `F_assign v`. -/
def supersetGroups {α : Type*} [DecidableEq α]
    (V_fail : Finset α) (F_assign : α → Finset α) (v : α) : Finset (Finset α) :=
  (assignedFamily V_fail F_assign).filter (fun F => F_assign v ⊆ F)

theorem supersetGroups_nonempty {α : Type*} [DecidableEq α]
    {V_fail : Finset α} {F_assign : α → Finset α} {v : α} (hv : v ∈ V_fail) :
    (supersetGroups V_fail F_assign v).Nonempty := by
  refine ⟨F_assign v, ?_⟩
  simp only [supersetGroups, assignedFamily, Finset.mem_filter, Finset.mem_image]
  exact ⟨⟨v, hv, rfl⟩, Finset.Subset.refl _⟩

/-- Switch demand `d_v = min_{F ∈ ℱ, F ⊇ F_v} (n_F + δ * 1_{F = U}) / b_F` (`W1713` Eq. (2)). -/
def dCap {α : Type*} [DecidableEq α]
    (U M_mid N_nonmid V_fail : Finset α) (F_assign : α → Finset α) (v : α) : ℚ :=
  if h : (supersetGroups V_fail F_assign v).Nonempty then
    (supersetGroups V_fail F_assign v).inf' h
      (groupRatio U M_mid N_nonmid V_fail F_assign)
  else
    0

theorem dCap_le_groupRatio {α : Type*} [DecidableEq α]
    {U M_mid N_nonmid V_fail : Finset α} {F_assign : α → Finset α} {v : α}
    (hv : v ∈ V_fail) {F : Finset α}
    (hF : F ∈ assignedFamily V_fail F_assign) (hsub : F_assign v ⊆ F) :
    dCap U M_mid N_nonmid V_fail F_assign v ≤
      groupRatio U M_mid N_nonmid V_fail F_assign F := by
  have hne := supersetGroups_nonempty (F_assign := F_assign) hv
  unfold dCap
  rw [dif_pos hne]
  apply Finset.inf'_le
  simp only [supersetGroups, Finset.mem_filter]
  exact ⟨hF, hsub⟩

theorem le_dCap_iff {α : Type*} [DecidableEq α]
    {U M_mid N_nonmid V_fail : Finset α} {F_assign : α → Finset α} {v : α}
    (hv : v ∈ V_fail) (c : ℚ) :
    c ≤ dCap U M_mid N_nonmid V_fail F_assign v ↔
      ∀ F ∈ assignedFamily V_fail F_assign, F_assign v ⊆ F →
        c ≤ groupRatio U M_mid N_nonmid V_fail F_assign F := by
  have hne := supersetGroups_nonempty (F_assign := F_assign) hv
  unfold dCap
  rw [dif_pos hne, Finset.le_inf'_iff]
  constructor
  · intro h F hF hsub
    exact h F (Finset.mem_filter.mpr ⟨hF, hsub⟩)
  · intro h F hmem
    rcases Finset.mem_filter.mp hmem with ⟨hF, hsub⟩
    exact h F hF hsub

theorem dCap_nonneg {α : Type*} [DecidableEq α]
    (U M_mid N_nonmid V_fail : Finset α) (F_assign : α → Finset α) (v : α) :
    0 ≤ dCap U M_mid N_nonmid V_fail F_assign v := by
  by_cases hv : v ∈ V_fail
  · rw [le_dCap_iff hv]
    intro F _ _
    unfold groupRatio capNum
    apply div_nonneg
    · have h1 : (0 : ℚ) ≤ (nCount N_nonmid F : ℚ) := Nat.cast_nonneg _
      have h2 : (0 : ℚ) ≤ if F = U then deltaCell U M_mid else 0 := by
        split_ifs
        · exact deltaCell_nonneg U M_mid
        · exact le_refl 0
      linarith
    · exact Nat.cast_nonneg _
  · unfold dCap
    split_ifs with hne
    · rw [Finset.le_inf'_iff]
      intro F _
      unfold groupRatio capNum
      apply div_nonneg
      · have h1 : (0 : ℚ) ≤ (nCount N_nonmid F : ℚ) := Nat.cast_nonneg _
        have h2 : (0 : ℚ) ≤ if F = U then deltaCell U M_mid else 0 := by
          split_ifs
          · exact deltaCell_nonneg U M_mid
          · exact le_refl 0
        linarith
      · exact Nat.cast_nonneg _
    · exact le_refl 0

theorem bCount_pos_of_mem_assignedFamily {α : Type*} [DecidableEq α]
    {V_fail : Finset α} {F_assign : α → Finset α} {F : Finset α}
    (hF : F ∈ assignedFamily V_fail F_assign) :
    0 < bCount V_fail F_assign F := by
  rcases Finset.mem_image.mp hF with ⟨w, hw, rfl⟩
  unfold bCount
  apply Finset.card_pos.mpr
  exact ⟨w, Finset.mem_filter.mpr ⟨hw, Finset.Subset.refl _⟩⟩

/-- If every failing middle belongs to its own assigned group (`w ∈ F_assign w`), then the number
of rows assigned inside `F` cannot exceed the number of middles inside `F`. -/
theorem bCount_le_middles_card {α : Type*} [DecidableEq α]
    {M_mid V_fail : Finset α} {F_assign : α → Finset α}
    (hV_sub : V_fail ⊆ M_mid) (hself : ∀ w ∈ V_fail, w ∈ F_assign w) (F : Finset α) :
    bCount V_fail F_assign F ≤ (F ∩ M_mid).card := by
  unfold bCount
  apply Finset.card_le_card
  intro w hw
  rcases Finset.mem_filter.mp hw with ⟨hwV, hwSub⟩
  exact Finset.mem_inter.mpr ⟨hwSub (hself w hwV), hV_sub hwV⟩

/-- Partition identity `|F| = |F ∩ M_mid| + |F ∩ N_nonmid|` for any subset `F ⊆ U = M_mid ∪ N_nonmid`. -/
theorem subset_card_eq_middles_add_nCount {α : Type*} [DecidableEq α]
    {U M_mid N_nonmid F : Finset α}
    (hU : U = M_mid ∪ N_nonmid) (hdisj : Disjoint M_mid N_nonmid) (hFU : F ⊆ U) :
    F.card = (F ∩ M_mid).card + nCount N_nonmid F := by
  unfold nCount
  have hF_eq : F = (F ∩ M_mid) ∪ (F ∩ N_nonmid) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx
      have hxU := hFU hx
      rw [hU, Finset.mem_union] at hxU
      rcases hxU with hxM | hxN
      · exact Or.inl ⟨hx, hxM⟩
      · exact Or.inr ⟨hx, hxN⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hF_disj : Disjoint (F ∩ M_mid) (F ∩ N_nonmid) :=
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj
  conv_lhs => rw [hF_eq]
  exact Finset.card_union_of_disjoint hF_disj

/-- **Theorem 1 (`dCap_ge_g_sub_one`, `W1713` §2 Eq. (2) & line 64)**:
If `U` is partitioned into `M_mid` and `N_nonmid`, `V_fail ⊆ M_mid`, each `w ∈ V_fail` satisfies
`w ∈ F_assign w ⊆ U`, and every proper assigned group `F ∈ ℱ` (`F ≠ U`) satisfies
`A * ((F ∩ M_mid).card : ℚ) ≤ (F.card : ℚ)` for some `A ≥ g` (from Eq. (1) & `G(F) ≤ 0`), then
for every `v ∈ V_fail`, **`g - 1 ≤ dCap U M_mid N_nonmid V_fail F_assign v`**. -/
theorem dCap_ge_g_sub_one {α : Type*} [DecidableEq α]
    {U M_mid N_nonmid V_fail : Finset α} {F_assign : α → Finset α} {A : ℚ}
    (hU : U = M_mid ∪ N_nonmid)
    (hdisj : Disjoint M_mid N_nonmid)
    (hV_sub : V_fail ⊆ M_mid)
    (hself : ∀ w ∈ V_fail, w ∈ F_assign w)
    (hF_sub : ∀ w ∈ V_fail, F_assign w ⊆ U)
    (hAg : g ≤ A)
    (hproper : ∀ F ∈ assignedFamily V_fail F_assign, F ≠ U →
      A * ((F ∩ M_mid).card : ℚ) ≤ (F.card : ℚ))
    {v : α} (hv : v ∈ V_fail) :
    g - 1 ≤ dCap U M_mid N_nonmid V_fail F_assign v := by
  rw [le_dCap_iff hv]
  intro F hF _
  have hb_pos_nat : 0 < bCount V_fail F_assign F := bCount_pos_of_mem_assignedFamily hF
  have hb_pos : (0 : ℚ) < (bCount V_fail F_assign F : ℚ) := by exact_mod_cast hb_pos_nat
  rcases Finset.mem_image.mp hF with ⟨w₀, hw₀, hw₀_eq⟩
  have hFU : F ⊆ U := hw₀_eq ▸ hF_sub w₀ hw₀
  have hcard_split := subset_card_eq_middles_add_nCount hU hdisj hFU
  have hcard_split_q :
      (F.card : ℚ) = ((F ∩ M_mid).card : ℚ) + (nCount N_nonmid F : ℚ) := by
    exact_mod_cast hcard_split
  have hb_le_m : (bCount V_fail F_assign F : ℚ) ≤ ((F ∩ M_mid).card : ℚ) := by
    exact_mod_cast bCount_le_middles_card hV_sub hself F
  have hg1_nonneg : (0 : ℚ) ≤ g - 1 := le_of_lt g_sub_one_pos
  unfold groupRatio capNum
  rw [le_div_iff₀ hb_pos]
  by_cases hFU_eq : F = U
  · rw [if_pos hFU_eq]
    rw [hFU_eq] at hcard_split_q hb_le_m ⊢
    have hUM : U ∩ M_mid = M_mid := by
      rw [hU]
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun h => h.2, fun hx => ⟨Or.inl hx, hx⟩⟩
    rw [hUM] at hcard_split_q hb_le_m
    have hdelta := le_deltaCell_diff U M_mid
    have hmul : (g - 1) * (bCount V_fail F_assign U : ℚ) ≤ (g - 1) * (M_mid.card : ℚ) :=
      mul_le_mul_of_nonneg_left hb_le_m hg1_nonneg
    linarith
  · rw [if_neg hFU_eq, add_zero]
    have hA_bound := hproper F hF hFU_eq
    have hm_nonneg : (0 : ℚ) ≤ ((F ∩ M_mid).card : ℚ) := Nat.cast_nonneg _
    have hg_bound : g * ((F ∩ M_mid).card : ℚ) ≤ A * ((F ∩ M_mid).card : ℚ) :=
      mul_le_mul_of_nonneg_right hAg hm_nonneg
    have hmul : (g - 1) * (bCount V_fail F_assign F : ℚ) ≤ (g - 1) * ((F ∩ M_mid).card : ℚ) :=
      mul_le_mul_of_nonneg_left hb_le_m hg1_nonneg
    linarith

/-- Key laminar invariant for `dCap`: inside every assigned group `F ∈ ℱ`, the total demand
`∑_{F_assign w ⊆ F} dCap w` never exceeds the displayed numerator `n_F + δ * 1_{F = U}`. -/
theorem sum_dCap_le_capNum {α : Type*} [DecidableEq α]
    (U M_mid N_nonmid V_fail : Finset α) (F_assign : α → Finset α)
    {F : Finset α} (hF : F ∈ assignedFamily V_fail F_assign) :
    ∑ w ∈ V_fail.filter (fun w => F_assign w ⊆ F),
        dCap U M_mid N_nonmid V_fail F_assign w ≤
      capNum U M_mid N_nonmid F := by
  have hb_pos_nat : 0 < bCount V_fail F_assign F := bCount_pos_of_mem_assignedFamily hF
  have hb_ne : (bCount V_fail F_assign F : ℚ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hb_pos_nat)
  calc ∑ w ∈ V_fail.filter (fun w => F_assign w ⊆ F),
          dCap U M_mid N_nonmid V_fail F_assign w
      ≤ ∑ _w ∈ V_fail.filter (fun w => F_assign w ⊆ F),
          groupRatio U M_mid N_nonmid V_fail F_assign F := by
        refine Finset.sum_le_sum (fun w hw => ?_)
        rcases Finset.mem_filter.mp hw with ⟨hwV, hwSub⟩
        exact dCap_le_groupRatio hwV hF hwSub
    _ = (bCount V_fail F_assign F : ℚ) *
          (capNum U M_mid N_nonmid F / (bCount V_fail F_assign F : ℚ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        rfl
    _ = capNum U M_mid N_nonmid F := mul_div_cancel₀ _ hb_ne

/-- General bottom-up laminar capacity-allocation engine (`W1713` §2 line 66) for arbitrary
nonnegative residual column capacities `cap : α → ℚ` and dummy capacity `delta : ℚ`:
processes a minimal-cardinality assigned group `F_assign v₀` first, allocates real capacity in
`F_assign v₀ ∩ N_nonmid` before touching `delta` (which is only ever touched when `F_assign v₀ = U`),
and preserves the exact subgroup-demand invariant on `W.erase v₀`. -/
private theorem exists_laminar_alloc_general {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (U N_nonmid W : Finset α) (F_assign : α → Finset α)
      (cap d : α → ℚ) (delta : ℚ),
      W.card = n →
      (∀ v ∈ W, F_assign v ⊆ U) →
      IsLaminar (W.image F_assign) →
      (∀ u ∈ N_nonmid, 0 ≤ cap u) →
      0 ≤ delta →
      (∀ v ∈ W, 0 ≤ d v) →
      (∀ F ∈ W.image F_assign,
        ∑ w ∈ W.filter (fun w => F_assign w ⊆ F), d w ≤
          (∑ u ∈ F ∩ N_nonmid, cap u) + if F = U then delta else 0) →
      ∃ (realAlloc : α → α → ℚ) (dummyAlloc : α → ℚ),
        (∀ v u, 0 ≤ realAlloc v u) ∧
        (∀ v, 0 ≤ dummyAlloc v) ∧
        (∀ v, v ∉ W → (∀ u, realAlloc v u = 0) ∧ dummyAlloc v = 0) ∧
        (∀ v ∈ W, ∀ u, 0 < realAlloc v u → u ∈ F_assign v ∩ N_nonmid) ∧
        (∀ v ∈ W, 0 < dummyAlloc v → F_assign v = U) ∧
        (∀ v ∈ W, (∑ u ∈ N_nonmid, realAlloc v u) + dummyAlloc v = d v) ∧
        (∀ u ∈ N_nonmid, ∑ v ∈ W, realAlloc v u ≤ cap u) ∧
        (∑ v ∈ W, dummyAlloc v ≤ delta) := by
  intro n
  induction n with
  | zero =>
      intro U N_nonmid W F_assign cap d delta hcard _ _ hcap hdelta _ _
      have hW_empty : W = ∅ := Finset.card_eq_zero.mp hcard
      subst hW_empty
      refine ⟨fun _ _ => 0, fun _ => 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _ _; exact le_refl 0
      · intro _; exact le_refl 0
      · intro _ _; exact ⟨fun _ => rfl, rfl⟩
      · intro _ hv; exact False.elim (Finset.notMem_empty _ hv)
      · intro _ hv; exact False.elim (Finset.notMem_empty _ hv)
      · intro _ hv; exact False.elim (Finset.notMem_empty _ hv)
      · intro u hu; simp [hcap u hu]
      · simp [hdelta]
  | succ n ih =>
      intro U N_nonmid W F_assign cap d delta hcard hF_sub hlam hcap hdelta hd hinv
      have hW_ne : W.Nonempty := Finset.card_pos.mp (by omega)
      -- Pick `v₀ ∈ W` whose assigned group `F₀ = F_assign v₀` has minimal cardinality in `W`
      obtain ⟨v₀, hv₀, hmin⟩ :=
        Finset.exists_min_image W (fun v => (F_assign v).card) hW_ne
      set F₀ := F_assign v₀
      have hF₀_mem : F₀ ∈ W.image F_assign := Finset.mem_image_of_mem F_assign hv₀
      have hF₀_sub_U : F₀ ⊆ U := hF_sub v₀ hv₀
      -- Minimality + laminarity: every `F ∈ W.image F_assign` satisfies `F₀ ⊆ F` or `Disjoint F₀ F`
      have hF₀_dichotomy : ∀ F ∈ W.image F_assign, F₀ ⊆ F ∨ Disjoint F₀ F := by
        intro F hF
        rcases Finset.mem_image.mp hF with ⟨w, hw, rfl⟩
        rcases hlam F₀ hF₀_mem (F_assign w) hF with hdisj | hsub | hsup
        · exact Or.inr hdisj
        · exact Or.inl hsub
        · have heq : F_assign w = F₀ :=
            Finset.eq_of_subset_of_card_le hsup (hmin w hw)
          rw [heq]
          exact Or.inl (Finset.Subset.refl _)
      -- Allocate row `v₀` using real capacity `S₀` inside `F₀ ∩ N_nonmid` first, dummy only if needed
      set S₀ : ℚ := ∑ u ∈ F₀ ∩ N_nonmid, cap u
      have hS₀_nonneg : 0 ≤ S₀ :=
        Finset.sum_nonneg (fun u hu => hcap u (Finset.mem_inter.mp hu).2)
      have hdv₀_nonneg : 0 ≤ d v₀ := hd v₀ hv₀
      have hv₀_in_filter : v₀ ∈ W.filter (fun w => F_assign w ⊆ F₀) :=
        Finset.mem_filter.mpr ⟨hv₀, Finset.Subset.refl _⟩
      have hdv₀_le_F₀ :
          d v₀ ≤ S₀ + if F₀ = U then delta else 0 := by
        have hsingle :
            d v₀ ≤ ∑ w ∈ W.filter (fun w => F_assign w ⊆ F₀), d w :=
          Finset.single_le_sum (fun w hw => hd w (Finset.mem_filter.mp hw).1) hv₀_in_filter
        exact le_trans hsingle (hinv F₀ hF₀_mem)
      set realTake : ℚ := min (d v₀) S₀
      set dummyTake : ℚ := d v₀ - realTake
      have hrealTake_nonneg : 0 ≤ realTake := le_min hdv₀_nonneg hS₀_nonneg
      have hrealTake_le_d : realTake ≤ d v₀ := min_le_left _ _
      have hrealTake_le_S₀ : realTake ≤ S₀ := min_le_right _ _
      have hdummyTake_nonneg : 0 ≤ dummyTake := sub_nonneg.mpr hrealTake_le_d
      have htake_sum : realTake + dummyTake = d v₀ := add_sub_cancel _ _
      have hdummy_imp_U : 0 < dummyTake → F₀ = U := by
        intro hpos
        have hlt : realTake < d v₀ := by linarith
        have hS₀_lt : S₀ < d v₀ := by
          by_contra hge
          push Not at hge
          have heq : realTake = d v₀ := min_eq_left hge
          linarith
        by_contra hneU
        rw [if_neg hneU, add_zero] at hdv₀_le_F₀
        linarith
      have hdummyTake_le_delta : dummyTake ≤ delta := by
        by_cases hpos : 0 < dummyTake
        · have hU_eq : F₀ = U := hdummy_imp_U hpos
          rw [if_pos hU_eq] at hdv₀_le_F₀
          have hlt : realTake < d v₀ := by linarith
          have hS₀_le : S₀ ≤ d v₀ := by
            by_contra hgt
            push Not at hgt
            have heq : realTake = d v₀ := min_eq_left (le_of_lt hgt)
            linarith
          have hreal_eq : realTake = S₀ := min_eq_right hS₀_le
          dsimp [dummyTake]
          linarith
        · linarith
      let rowAlloc : α → ℚ := fun u =>
        if u ∈ F₀ ∩ N_nonmid then
          if realTake = 0 then 0 else (realTake / S₀) * cap u
        else
          0
      have hrow_nonneg : ∀ u, 0 ≤ rowAlloc u := by
        intro u
        dsimp [rowAlloc]
        split_ifs with hu hzero
        · exact le_refl 0
        · exact mul_nonneg (div_nonneg hrealTake_nonneg hS₀_nonneg)
            (hcap u (Finset.mem_inter.mp hu).2)
        · exact le_refl 0
      have hrow_supp : ∀ u, 0 < rowAlloc u → u ∈ F₀ ∩ N_nonmid := by
        intro u hpos
        dsimp [rowAlloc] at hpos
        by_contra hnot
        rw [if_neg hnot] at hpos
        exact lt_irrefl 0 hpos
      have hrow_le_cap : ∀ u ∈ N_nonmid, rowAlloc u ≤ cap u := by
        intro u huN
        dsimp [rowAlloc]
        split_ifs with hu hzero
        · exact hcap u huN
        · have hrt_pos : 0 < realTake :=
            lt_of_le_of_ne hrealTake_nonneg (Ne.symm hzero)
          have hS₀_pos : 0 < S₀ := lt_of_lt_of_le hrt_pos hrealTake_le_S₀
          have hratio_le : realTake / S₀ ≤ 1 := div_le_one_of_le₀ hrealTake_le_S₀ hS₀_nonneg
          calc (realTake / S₀) * cap u
              ≤ 1 * cap u := mul_le_mul_of_nonneg_right hratio_le (hcap u huN)
            _ = cap u := one_mul _
        · exact hcap u huN
      have hrow_sum_F₀ : ∑ u ∈ F₀ ∩ N_nonmid, rowAlloc u = realTake := by
        by_cases hzero : realTake = 0
        · rw [hzero]
          apply Finset.sum_eq_zero
          intro u hu
          dsimp [rowAlloc]
          rw [if_pos hu, if_pos hzero]
        · have hrt_pos : 0 < realTake :=
            lt_of_le_of_ne hrealTake_nonneg (Ne.symm hzero)
          have hS₀_pos : 0 < S₀ := lt_of_lt_of_le hrt_pos hrealTake_le_S₀
          have hS₀_ne : S₀ ≠ 0 := ne_of_gt hS₀_pos
          have hcongr :
              ∑ u ∈ F₀ ∩ N_nonmid, rowAlloc u =
                ∑ u ∈ F₀ ∩ N_nonmid, (realTake / S₀) * cap u := by
            refine Finset.sum_congr rfl (fun u hu => ?_)
            dsimp [rowAlloc]
            rw [if_pos hu, if_neg hzero]
          rw [hcongr, ← Finset.mul_sum]
          change (realTake / S₀) * S₀ = realTake
          exact div_mul_cancel₀ realTake hS₀_ne
      have hrow_sum_N : ∑ u ∈ N_nonmid, rowAlloc u = realTake := by
        rw [← hrow_sum_F₀, ← Finset.sum_subset Finset.inter_subset_right]
        intro u _ huNot
        dsimp [rowAlloc]
        exact if_neg huNot
      -- Recurse on `W' := W.erase v₀` with residual capacities `cap'` and `delta'`
      set W' := W.erase v₀
      let cap' : α → ℚ := fun u => cap u - rowAlloc u
      set delta' : ℚ := delta - dummyTake
      have hW'_card : W'.card = n := by
        dsimp [W']
        have := Finset.card_erase_of_mem hv₀
        omega
      have hW'_sub : W' ⊆ W := Finset.erase_subset v₀ W
      have hF_sub' : ∀ v ∈ W', F_assign v ⊆ U := fun v hv => hF_sub v (hW'_sub hv)
      have hlam' : IsLaminar (W'.image F_assign) :=
        hlam.subset (Finset.image_subset_image hW'_sub)
      have hcap' : ∀ u ∈ N_nonmid, 0 ≤ cap' u :=
        fun u hu => sub_nonneg.mpr (hrow_le_cap u hu)
      have hdelta' : 0 ≤ delta' := sub_nonneg.mpr hdummyTake_le_delta
      have hd' : ∀ v ∈ W', 0 ≤ d v := fun v hv => hd v (hW'_sub hv)
      have hinv' :
          ∀ F ∈ W'.image F_assign,
            ∑ w ∈ W'.filter (fun w => F_assign w ⊆ F), d w ≤
              (∑ u ∈ F ∩ N_nonmid, cap' u) + if F = U then delta' else 0 := by
        intro F hF'
        have hF : F ∈ W.image F_assign := Finset.image_subset_image hW'_sub hF'
        have hbase := hinv F hF
        by_cases hsub : F₀ ⊆ F
        · -- `F₀ ⊆ F`: both demand sum and capacity sum decrease by exact `d v₀`
          have hv₀_F : v₀ ∈ W.filter (fun w => F_assign w ⊆ F) :=
            Finset.mem_filter.mpr ⟨hv₀, hsub⟩
          have hfilter_eq :
              W'.filter (fun w => F_assign w ⊆ F) =
                (W.filter (fun w => F_assign w ⊆ F)).erase v₀ := by
            ext w
            simp only [W', Finset.mem_filter, Finset.mem_erase]
            tauto
          have hlhs :
              (∑ w ∈ W'.filter (fun w => F_assign w ⊆ F), d w) + d v₀ =
                ∑ w ∈ W.filter (fun w => F_assign w ⊆ F), d w := by
            rw [hfilter_eq]
            exact Finset.sum_erase_add _ _ hv₀_F
          have hrow_sum_F : ∑ u ∈ F ∩ N_nonmid, rowAlloc u = realTake := by
            rw [← hrow_sum_F₀]
            have hinter_sub : F₀ ∩ N_nonmid ⊆ F ∩ N_nonmid :=
              Finset.inter_subset_inter_right hsub
            rw [← Finset.sum_subset hinter_sub]
            intro u _ huNot
            dsimp [rowAlloc]
            exact if_neg huNot
          have hcap'_sum :
              ∑ u ∈ F ∩ N_nonmid, cap' u =
                (∑ u ∈ F ∩ N_nonmid, cap u) - realTake := by
            dsimp [cap']
            rw [Finset.sum_sub_distrib, hrow_sum_F]
          by_cases hFU : F = U
          · rw [hcap'_sum, if_pos hFU]
            rw [if_pos hFU] at hbase
            dsimp [delta']
            linarith [hbase, hlhs, htake_sum]
          · have hF₀_ne_U : F₀ ≠ U := by
              intro hF₀U
              rcases Finset.mem_image.mp hF with ⟨w₁, hw₁, rfl⟩
              have hU_sub : U ⊆ F_assign w₁ := hF₀U ▸ hsub
              exact hFU (Finset.Subset.antisymm (hF_sub w₁ hw₁) hU_sub)
            have hdummy_zero : dummyTake = 0 := by
              by_contra hne
              have hpos : 0 < dummyTake :=
                lt_of_le_of_ne hdummyTake_nonneg (Ne.symm hne)
              exact hF₀_ne_U (hdummy_imp_U hpos)
            rw [hcap'_sum, if_neg hFU]
            rw [if_neg hFU] at hbase
            linarith [hbase, hlhs, htake_sum, hdummy_zero]
        · -- `¬ (F₀ ⊆ F)`: `Disjoint F₀ F` and `F ≠ U`, so neither demand nor capacity changes
          have hdisj_F : Disjoint F₀ F := by
            rcases hF₀_dichotomy F hF with h1 | h2
            · exact False.elim (hsub h1)
            · exact h2
          have hFU : F ≠ U := by
            intro hEq
            exact hsub (hEq ▸ hF₀_sub_U)
          have hfilter_eq :
              W'.filter (fun w => F_assign w ⊆ F) =
                W.filter (fun w => F_assign w ⊆ F) := by
            ext w
            simp only [W', Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hwW⟩, hwSub⟩
              exact ⟨hwW, hwSub⟩
            · rintro ⟨hwW, hwSub⟩
              refine ⟨⟨?_, hwW⟩, hwSub⟩
              intro hwEq
              subst hwEq
              exact hsub hwSub
          have hcap'_sum :
              ∑ u ∈ F ∩ N_nonmid, cap' u = ∑ u ∈ F ∩ N_nonmid, cap u := by
            refine Finset.sum_congr rfl (fun u hu => ?_)
            have huF : u ∈ F := (Finset.mem_inter.mp hu).1
            have huNotF₀ : u ∉ F₀ := Finset.disjoint_right.mp hdisj_F huF
            have huNotInter : u ∉ F₀ ∩ N_nonmid :=
              fun h => huNotF₀ (Finset.mem_inter.mp h).1
            dsimp [cap', rowAlloc]
            rw [if_neg huNotInter, sub_zero]
          rw [hfilter_eq, hcap'_sum, if_neg hFU]
          rw [if_neg hFU] at hbase
          exact hbase
      obtain ⟨realAlloc', dummyAlloc', hr_nn, hd_nn, hout', hr_supp, hd_supp, hrow', hcol', hdum'⟩ :=
        ih U N_nonmid W' F_assign cap' d delta' hW'_card hF_sub' hlam' hcap' hdelta' hd' hinv'
      let realAlloc : α → α → ℚ := fun v u =>
        if v = v₀ then rowAlloc u else realAlloc' v u
      let dummyAlloc : α → ℚ := fun v =>
        if v = v₀ then dummyTake else dummyAlloc' v
      have hv₀_not_W' : v₀ ∉ W' := Finset.notMem_erase v₀ W
      refine ⟨realAlloc, dummyAlloc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro v u
        dsimp [realAlloc]
        split_ifs
        · exact hrow_nonneg u
        · exact hr_nn v u
      · intro v
        dsimp [dummyAlloc]
        split_ifs
        · exact hdummyTake_nonneg
        · exact hd_nn v
      · intro v hvNotW
        have hv_ne : v ≠ v₀ := fun h => hvNotW (h ▸ hv₀)
        have hvNotW' : v ∉ W' := fun h => hvNotW (hW'_sub h)
        dsimp [realAlloc, dummyAlloc]
        rw [if_neg hv_ne]
        refine ⟨fun u => ?_, (hout' v hvNotW').2⟩
        rw [if_neg hv_ne]
        exact (hout' v hvNotW').1 u
      · intro v hvW u hpos
        dsimp [realAlloc] at hpos
        by_cases hv_eq : v = v₀
        · subst hv_eq
          rw [if_pos rfl] at hpos
          exact hrow_supp u hpos
        · rw [if_neg hv_eq] at hpos
          exact hr_supp v (Finset.mem_erase.mpr ⟨hv_eq, hvW⟩) u hpos
      · intro v hvW hpos
        dsimp [dummyAlloc] at hpos
        by_cases hv_eq : v = v₀
        · subst hv_eq
          rw [if_pos rfl] at hpos
          exact hdummy_imp_U hpos
        · rw [if_neg hv_eq] at hpos
          exact hd_supp v (Finset.mem_erase.mpr ⟨hv_eq, hvW⟩) hpos
      · intro v hvW
        dsimp [realAlloc, dummyAlloc]
        by_cases hv_eq : v = v₀
        · subst hv_eq
          simp only [ ↓reduceIte]
          rw [hrow_sum_N, htake_sum]
        · simp only [hv_eq, ↓reduceIte]
          exact hrow' v (Finset.mem_erase.mpr ⟨hv_eq, hvW⟩)
      · intro u huN
        have hsplit := Finset.add_sum_erase W (fun v => realAlloc v u) hv₀
        rw [← hsplit]
        have hhead : realAlloc v₀ u = rowAlloc u := if_pos rfl
        have htail :
            ∑ v ∈ W', realAlloc v u = ∑ v ∈ W', realAlloc' v u := by
          refine Finset.sum_congr rfl (fun v hv => ?_)
          have hv_ne : v ≠ v₀ := (Finset.mem_erase.mp hv).1
          dsimp [realAlloc]
          exact if_neg hv_ne
        rw [hhead, htail]
        have hbound := hcol' u huN
        dsimp [cap'] at hbound
        linarith
      · have hsplit := Finset.add_sum_erase W dummyAlloc hv₀
        rw [← hsplit]
        have hhead : dummyAlloc v₀ = dummyTake := if_pos rfl
        have htail :
            ∑ v ∈ W', dummyAlloc v = ∑ v ∈ W', dummyAlloc' v := by
          refine Finset.sum_congr rfl (fun v hv => ?_)
          have hv_ne : v ≠ v₀ := (Finset.mem_erase.mp hv).1
          dsimp [dummyAlloc]
          exact if_neg hv_ne
        rw [hhead, htail]
        dsimp [delta'] at hdum'
        linarith

/-- **Theorem 2 (`exists_laminar_switch_allocation`, `W1713` §2 line 66)**:
For any finite cell `U` with nonmiddles `N_nonmid`, middles `M_mid`, failing middles `V_fail`,
and laminar group assignment `F_assign` (`∀ v ∈ V_fail, F_assign v ⊆ U`), there exist nonnegative
rational allocations `realAlloc : α → α → ℚ` and `dummyAlloc : α → ℚ` such that:
1. `∀ v u, 0 ≤ realAlloc v u` and `∀ v, 0 ≤ dummyAlloc v`,
2. `∀ v ∈ V_fail, ∀ u, 0 < realAlloc v u → u ∈ F_assign v ∩ N_nonmid`, and
   `∀ v ∈ V_fail, 0 < dummyAlloc v → F_assign v = U` (*only whole-cell failures touch the dummy*),
3. `∀ v ∈ V_fail, (∑ u ∈ N_nonmid, realAlloc v u) + dummyAlloc v = dCap U M_mid N_nonmid V_fail F_assign v`,
4. `∀ u ∈ N_nonmid, ∑ v ∈ V_fail, realAlloc v u ≤ 1` (unit nonmiddle capacity), and
5. `∑ v ∈ V_fail, dummyAlloc v ≤ deltaCell U M_mid` (bounded dummy capacity). -/
theorem exists_laminar_switch_allocation {α : Type*} [DecidableEq α]
    (U M_mid N_nonmid V_fail : Finset α) (F_assign : α → Finset α)
    (hF_sub : ∀ v ∈ V_fail, F_assign v ⊆ U)
    (hlam : IsLaminar (assignedFamily V_fail F_assign)) :
    ∃ (realAlloc : α → α → ℚ) (dummyAlloc : α → ℚ),
      (∀ v u, 0 ≤ realAlloc v u) ∧
      (∀ v, 0 ≤ dummyAlloc v) ∧
      (∀ v ∈ V_fail, ∀ u, 0 < realAlloc v u → u ∈ F_assign v ∩ N_nonmid) ∧
      (∀ v ∈ V_fail, 0 < dummyAlloc v → F_assign v = U) ∧
      (∀ v ∈ V_fail,
        (∑ u ∈ N_nonmid, realAlloc v u) + dummyAlloc v =
          dCap U M_mid N_nonmid V_fail F_assign v) ∧
      (∀ u ∈ N_nonmid, ∑ v ∈ V_fail, realAlloc v u ≤ 1) ∧
      (∑ v ∈ V_fail, dummyAlloc v ≤ deltaCell U M_mid) := by
  have hinv :
      ∀ F ∈ V_fail.image F_assign,
        ∑ w ∈ V_fail.filter (fun w => F_assign w ⊆ F),
            dCap U M_mid N_nonmid V_fail F_assign w ≤
          (∑ _u ∈ F ∩ N_nonmid, (1 : ℚ)) + if F = U then deltaCell U M_mid else 0 := by
    intro F hF
    have hones : (∑ _u ∈ F ∩ N_nonmid, (1 : ℚ)) = (nCount N_nonmid F : ℚ) := by
      simp [nCount]
    rw [hones]
    exact sum_dCap_le_capNum U M_mid N_nonmid V_fail F_assign hF
  obtain ⟨realAlloc, dummyAlloc, hr_nn, hd_nn, _, hr_supp, hd_supp, hrow, hcol, hdum⟩ :=
    exists_laminar_alloc_general V_fail.card U N_nonmid V_fail F_assign
      (fun _ => 1) (dCap U M_mid N_nonmid V_fail F_assign) (deltaCell U M_mid)
      rfl hF_sub hlam (fun _ _ => zero_le_one) (deltaCell_nonneg U M_mid)
      (fun v _ => dCap_nonneg U M_mid N_nonmid V_fail F_assign v) hinv
  exact ⟨realAlloc, dummyAlloc, hr_nn, hd_nn, hr_supp, hd_supp, hrow, hcol, hdum⟩

/-- **Theorem 3 (`outgoing_normalized_mass_le_div_g`, `W1713` §2 lines 70–71)**:
Given incoming normalized mass `inMass : α → ℝ` bounded by `B` (`0 ≤ B`,
`∀ v ∈ M_mid, 0 ≤ inMass v ∧ inMass v ≤ B`), unit-capacity real allocations `realAlloc`, and
demands `dCapVal` satisfying `g - 1 ≤ dCapVal v` on `V_fail ⊆ M_mid`:
1. every marking middle `v ∈ M_mid \ V_fail` outputs `inMass v / (g : ℝ) ≤ B / (g : ℝ)`,
2. every staying failed middle `v ∈ V_fail` outputs `inMass v * (1 / (g : ℝ)) ≤ B / (g : ℝ)`, and
3. every real nonmiddle `u ∈ N_nonmid` receiving switched histories with probability
   `(((g - 1) / g) * (realAlloc v u / dCapVal v))` and score-cost multiplier
   `g^(ℓ_v) = dCapVal v / (g - 1)` outputs total normalized mass at most `B / (g : ℝ)`. -/
theorem outgoing_normalized_mass_le_div_g {α : Type*} [DecidableEq α]
    {M_mid N_nonmid V_fail : Finset α}
    {inMass : α → ℝ} {B : ℝ}
    {realAlloc : α → α → ℚ} {dCapVal : α → ℚ}
    (hV_sub : V_fail ⊆ M_mid)
    (hB : 0 ≤ B)
    (hinMass : ∀ v ∈ M_mid, 0 ≤ inMass v ∧ inMass v ≤ B)
    (hd_ge : ∀ v ∈ V_fail, g - 1 ≤ dCapVal v)
    (halloc_nn : ∀ v ∈ V_fail, ∀ u ∈ N_nonmid, 0 ≤ realAlloc v u)
    (halloc_cap : ∀ u ∈ N_nonmid, ∑ v ∈ V_fail, realAlloc v u ≤ 1) :
    (∀ v ∈ M_mid \ V_fail, inMass v / (g : ℝ) ≤ B / (g : ℝ)) ∧
    (∀ v ∈ V_fail, inMass v * (1 / (g : ℝ)) ≤ B / (g : ℝ)) ∧
    (∀ u ∈ N_nonmid,
      ∑ v ∈ V_fail,
        inMass v *
          ((((g : ℝ) - 1) / (g : ℝ)) * ((realAlloc v u : ℝ) / (dCapVal v : ℝ))) *
          ((dCapVal v : ℝ) / ((g : ℝ) - 1)) ≤
        B / (g : ℝ)) := by
  have hg_pos_r : (0 : ℝ) < (g : ℝ) := by exact_mod_cast g_pos
  have hg_ne_r : (g : ℝ) ≠ 0 := ne_of_gt hg_pos_r
  have hg1_pos_r : (0 : ℝ) < (g : ℝ) - 1 := by
    have : (0 : ℝ) < ((g - 1 : ℚ) : ℝ) := by exact_mod_cast g_sub_one_pos
    push_cast at this
    exact this
  have hg1_ne_r : (g : ℝ) - 1 ≠ 0 := ne_of_gt hg1_pos_r
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    have hvM : v ∈ M_mid := (Finset.mem_sdiff.mp hv).1
    exact div_le_div_of_nonneg_right (hinMass v hvM).2 (le_of_lt hg_pos_r)
  · intro v hv
    have hvM : v ∈ M_mid := hV_sub hv
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (hinMass v hvM).2 (le_of_lt hg_pos_r)
  · intro u huN
    have hterm_le :
        ∀ v ∈ V_fail,
          inMass v *
            ((((g : ℝ) - 1) / (g : ℝ)) * ((realAlloc v u : ℝ) / (dCapVal v : ℝ))) *
            ((dCapVal v : ℝ) / ((g : ℝ) - 1)) ≤
          (B / (g : ℝ)) * (realAlloc v u : ℝ) := by
      intro v hv
      have hd_pos_q : (0 : ℚ) < dCapVal v := lt_of_lt_of_le g_sub_one_pos (hd_ge v hv)
      have hd_pos_r : (0 : ℝ) < (dCapVal v : ℝ) := by exact_mod_cast hd_pos_q
      have hd_ne_r : (dCapVal v : ℝ) ≠ 0 := ne_of_gt hd_pos_r
      have hcancel :
          ((((g : ℝ) - 1) / (g : ℝ)) * ((realAlloc v u : ℝ) / (dCapVal v : ℝ))) *
            ((dCapVal v : ℝ) / ((g : ℝ) - 1)) =
          (realAlloc v u : ℝ) / (g : ℝ) := by
        field_simp [hg_ne_r, hg1_ne_r, hd_ne_r]
      rw [mul_assoc, hcancel]
      have halloc_r : (0 : ℝ) ≤ (realAlloc v u : ℝ) := by exact_mod_cast halloc_nn v hv u huN
      have hratio_nn : (0 : ℝ) ≤ (realAlloc v u : ℝ) / (g : ℝ) :=
        div_nonneg halloc_r (le_of_lt hg_pos_r)
      calc inMass v * ((realAlloc v u : ℝ) / (g : ℝ))
          ≤ B * ((realAlloc v u : ℝ) / (g : ℝ)) :=
            mul_le_mul_of_nonneg_right (hinMass v (hV_sub hv)).2 hratio_nn
        _ = (B / (g : ℝ)) * (realAlloc v u : ℝ) := by ring
    calc ∑ v ∈ V_fail,
            inMass v *
              ((((g : ℝ) - 1) / (g : ℝ)) * ((realAlloc v u : ℝ) / (dCapVal v : ℝ))) *
              ((dCapVal v : ℝ) / ((g : ℝ) - 1))
        ≤ ∑ v ∈ V_fail, (B / (g : ℝ)) * (realAlloc v u : ℝ) :=
          Finset.sum_le_sum hterm_le
      _ = (B / (g : ℝ)) * ∑ v ∈ V_fail, (realAlloc v u : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (B / (g : ℝ)) * 1 := by
          have hsum_r : ∑ v ∈ V_fail, (realAlloc v u : ℝ) ≤ 1 := by
            have hq := halloc_cap u huN
            have hcast : ((∑ v ∈ V_fail, realAlloc v u : ℚ) : ℝ) ≤ (1 : ℝ) := by
              exact_mod_cast hq
            push_cast at hcast
            exact hcast
          exact mul_le_mul_of_nonneg_left hsum_r (div_nonneg hB (le_of_lt hg_pos_r))
      _ = B / (g : ℝ) := mul_one _

/-! ## Part 2: §§3–5 & §6 Exact Kernel Certification of All `W1713` Rational Bounds -/

/-- Score middle reward `a = 35 / 12` (`W1713` §1 line 20). -/
def aVal : ℚ := 35 / 12

/-- Lower density multiplier `A = 1 + 0.999 * (a - 1) = 11659 / 4000` (`W1713` §2 Eq. (1)). -/
def AVal : ℚ := 1 + (aVal - 1) * (999 / 1000)

/-- Threshold growth rate `f = 176 / 175` and scale `η = 0.0001214` (`W1713` §1 line 20). -/
def fVal : ℚ := 176 / 175
def etaVal : ℚ := 1214 / 10000000

/-- Two-regime price bases `q = 0.9865` and `s = 0.9992` (`W1713` §3 line 77). -/
def qPrice : ℚ := 9865 / 10000
def sPrice : ℚ := 9992 / 10000

/-- Auxiliary date/height walk constants `q₀ = 0.984`, `p₀`, `z`, `c₁`, `c₂`
(`W1713` §4 Eqs. (6)–(7) & §6 lines 236–245). -/
def q0 : ℚ := 984 / 1000
def p0Val : ℚ := (2082327 / 1000000) / g
def zVal : ℚ := 57077736 / 100000000
def c1 : ℚ := 65 * (5198751 / 1000000) / g / (q0 - 353554 / 1000000)
def c2 : ℚ := 33 * (7300863 / 1000000) * (34 / 10) / g * (793970 / 1000000)

/-- Exact ordering `g < AVal < aVal` and 52-middle margin `(AVal - g) * 52 = 39 / 1000`
(`W1713` §6 line 207). -/
theorem g_lt_AVal_lt_aVal_and_gap52 :
    g < AVal ∧ AVal < aVal ∧ (AVal - g) * 52 = 39 / 1000 := by
  decide +kernel

/-- Switch-cost benchmark thresholds (`W1713` §2 line 64 & §6 lines 197–198):
for `d_v ≥ 2, 3, 6`, `ℓ_v = log_g(d_v / (g - 1))` exceeds `0.041, 0.419, 1.060` respectively. -/
theorem switch_cost_thresholds :
    ((2 : ℚ) / (g - 1)) ^ 1000 > g ^ 41 ∧
    ((3 : ℚ) / (g - 1)) ^ 1000 > g ^ 419 ∧
    ((6 : ℚ) / (g - 1)) ^ 1000 > g ^ 1060 := by
  decide +kernel

/-- `W1693` §2 weight-ratio, rounding (`1023 / 1024`), `1 / c_+ ≤ C V^{3/2}` (`C = 1.64, 1.16`),
root `V₀ < 3.001`, and root price `g * P₀ > 0.403` certifications (`W1713` §6 lines 199–206, 241–242). -/
theorem w1693_rounding_and_root_price_checks :
    let M32 : ℚ := (2 : ℚ) ^ 32
    let E32 : ℚ := 1 / (1 - (192 * 32 : ℚ) / (3 * M32))
    E32 * (1 + 2 / M32) < 1000002 / 1000000 ∧
    3 * E32 < 3001 / 1000 ∧
    E32 < 1001 / 1000 ∧
    ((1023 / 1024 : ℚ) ^ 2 > (999 / 1000) ^ 2 * (1000002 / 1000000) ^ 3) ∧
    ((2 * (1024 / 1023) : ℚ) ^ 2 * (1000002 / 1000000) ^ 3 < (164 / 100) ^ 2 * (15 / 10)) ∧
    ((2 * (1024 / 1023) : ℚ) ^ 2 * (1000002 / 1000000) ^ 3 < (116 / 100) ^ 2 * 3) ∧
    (g ^ 5 > (403 / 1000) ^ 5 * (3001 / 1000) ^ 9) ∧
    ((133 / 100 : ℚ) * 2 ^ 17 < (2 * 2 ^ 18 - 1 / M32 ^ 3) / 3) := by
  decide +kernel

/-- Certification of Eq. (3) price-contraction envelopes `(3/2)^p / (Q - 2^{-p}) ≤ g` for
`(p, Q) ∈ {(8/5, 0.9865), (9/5, 0.9992), (3/2, 0.984), (1.809, 1)}` and auxiliary-walk visit
expectation `1 / p₀ + 1 / p₀^2 < 3.4` with `p₀ > 0.714` (`W1713` §6 lines 216–217, 236–240). -/
theorem price_and_aux_walk_envelopes :
    ((57996 / 10000 : ℚ) ^ 5 > 3 ^ 8) ∧
    ((1 + (57996 / 10000) / g) ^ 5 < qPrice ^ 5 * 2 ^ 8) ∧
    ((72247 / 10000 : ℚ) ^ 5 > 3 ^ 9) ∧
    ((1 + (72247 / 10000) / g) ^ 5 < sPrice ^ 5 * 2 ^ 9) ∧
    ((5196153 / 1000000 : ℚ) ^ 2 > 3 ^ 3) ∧
    ((1 + (5196153 / 1000000) / g) ^ 2 < 8 * q0 ^ 2) ∧
    ((7296463 / 1000000 : ℚ) ^ 1000 > 3 ^ 1809) ∧
    ((3503993 / 1000000 : ℚ) ^ 1000 < 2 ^ 1809) ∧
    (1 + (7296463 / 1000000) / g < 3503993 / 1000000) ∧
    ((2082327 / 1000000 : ℚ) ^ 1000 < (15 / 10) ^ 1809) ∧
    (p0Val > 714 / 1000) ∧
    (1 / p0Val + 1 / p0Val ^ 2 < 34 / 10) := by
  decide +kernel

/-- Certification of all fractional-power rational upper envelopes used in `c₁`, `c₂`, `zVal`,
and the 25-band abort sum (`W1713` §6 lines 218–219, 243–245). -/
theorem c1_c2_z_and_band_power_envelopes :
    ((5198751 / 1000000 : ℚ) ^ 2 > (3001 / 1000) ^ 3) ∧
    ((353554 / 1000000 : ℚ) ^ 2 * 2 ^ 3 > 1) ∧
    ((7300863 / 1000000 : ℚ) ^ 1000 > (3001 / 1000) ^ 1809) ∧
    ((793970 / 1000000 : ℚ) ^ 1000 * (133 / 100) ^ 809 > 1) ∧
    (zVal ^ 1000 * 2 ^ 809 > 1) ∧
    ((960265 / 1000000 : ℚ) ^ 10 * (15 / 10) > 1) ∧
    ((895959 / 1000000 : ℚ) ^ 10 * 3 > 1) ∧
    ((885468 / 1000000 : ℚ) ^ 10 * (15 / 10) ^ 3 > 1) ∧
    ((719224 / 1000000 : ℚ) ^ 10 * 3 ^ 3 > 1) := by
  decide +kernel

/-- **Lattice Gap Theorem for Every `m ≥ 1` (`W1713` §3 line 99 & §6 lines 207–209)**:
For **every** integer `m ≥ 1` and `n_total : ℕ`, whenever `(n_total : ℚ) < g * (m : ℚ)`
(i.e. `deltaCell > 0`, so `n_total ≤ ⌈g * m⌉ - 1 = (1457 * m - 1) / 500`), we have:
`AVal * (m : ℚ) - (n_total : ℚ) ≥ 39 / 1000` (`0.039`). -/
theorem lattice_gap_ge_039 (m n_total : ℕ) (hm : 1 ≤ m)
    (hdelta : (n_total : ℚ) < g * (m : ℚ)) :
    (39 / 1000 : ℚ) ≤ AVal * (m : ℚ) - (n_total : ℚ) := by
  by_cases hm52 : 52 ≤ m
  · have hdiff : AVal - g = 3 / 4000 := by decide +kernel
    have hm_q : (52 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm52
    have hmul : (3 / 4000 : ℚ) * 52 ≤ (AVal - g) * (m : ℚ) := by
      rw [hdiff]
      exact mul_le_mul_of_nonneg_left hm_q (by norm_num)
    linarith
  · push Not at hm52
    have hg_eq : g = 1457 / 500 := by decide +kernel
    rw [hg_eq] at hdelta
    have h500 : (500 : ℚ) * (n_total : ℚ) < 1457 * (m : ℚ) := by linarith
    have h500_nat : 500 * n_total < 1457 * m := by exact_mod_cast h500
    have hn_le_nat : n_total ≤ (1457 * m - 1) / 500 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      omega
    have hn_le_q : (n_total : ℚ) ≤ (((1457 * m - 1) / 500 : ℕ) : ℚ) := by
      exact_mod_cast hn_le_nat
    have hsmall :
        ∀ k ∈ List.range 52, 1 ≤ k →
          (39 / 1000 : ℚ) ≤ AVal * (k : ℚ) - (((1457 * k - 1) / 500 : ℕ) : ℚ) := by
      decide +kernel
    have hbase := hsmall m (List.mem_range.mpr hm52) hm
    linarith

/-- Cell-level corollary of `lattice_gap_ge_039`: any cell `(U, M_mid)` with positive dummy deficit
`0 < deltaCell U M_mid` satisfies `G(cell) / c_+ ≥ AVal * |M_mid| - |U| ≥ 0.039`. -/
theorem cell_lattice_gap_of_deltaCell_pos {α : Type*} (U M_mid : Finset α)
    (hpos : 0 < deltaCell U M_mid) :
    (39 / 1000 : ℚ) ≤ AVal * (M_mid.card : ℚ) - (U.card : ℚ) := by
  unfold deltaCell at hpos
  have hdiff_pos : 0 < g * (M_mid.card : ℚ) - (U.card : ℚ) := by
    rcases max_choice 0 (g * (M_mid.card : ℚ) - (U.card : ℚ)) with h0 | h1
    · rw [h0] at hpos
      exact False.elim (lt_irrefl 0 hpos)
    · rw [h1] at hpos
      exact hpos
  have hm_pos : 1 ≤ M_mid.card := by
    by_contra hm0
    have hcard0 : M_mid.card = 0 := by omega
    rw [hcard0] at hdiff_pos
    simp at hdiff_pos
    have : (0 : ℚ) ≤ (U.card : ℚ) := Nat.cast_nonneg _
    linarith
  exact lattice_gap_ge_039 M_mid.card U.card hm_pos (by linarith)

/-! ### 25-Band Geometric Abort Sum (`W1713` §3 lines 101–111 & §6 lines 218–235) -/

def base1Val : ℚ := 960265 / 1000000
def ratio1Val : ℚ := 895959 / 1000000
def base2Val : ℚ := 885468 / 1000000
def ratio2Val : ℚ := 719224 / 1000000
def lowRate : ℚ := fVal * qPrice
def highRate : ℚ := fVal * sPrice

def bandCoeff (i : ℕ) : ℚ := if i == 0 then 164 / 100 else 116 / 100
def bandStart (i : ℕ) : ℕ := if i == 0 then 500 else if i == 1 then 300 else 0
def bandThresh (i : ℕ) : ℕ := 6 + 17 * i

/-- Single-band weighted abort loss contribution (with geometric tail resummation at `i = 24`
covering all `i ≥ 24`, matching `W1713` §3 lines 103–111 & §6 lines 222–233). -/
def bandLoss (i : ℕ) : ℚ :=
  let left0 : ℚ :=
    if 2 ≤ i then
      base2Val * ratio2Val ^ i * (highRate ^ (bandThresh i) - 1) / (highRate - 1)
    else
      0
  let right0 : ℚ :=
    base1Val * ratio1Val ^ i * lowRate ^ (max (bandStart i) (bandThresh i)) / (1 - lowRate)
  let left : ℚ := if i == 24 then left0 / (1 - ratio2Val) else left0
  let right : ℚ := if i == 24 then right0 / (1 - ratio1Val) else right0
  etaVal * bandCoeff i * (left + right)

/-- Total 25-band weighted abort loss numerator before dividing by `g * P₀ > 0.403`. -/
def weightedLoss : ℚ :=
  (List.range 25).foldl (fun acc i => acc + bandLoss i) 0

/-- Upper bound on abort probability `weightedLoss / 0.403` (`W1713` §3 Eq. (4) & line 111). -/
def abortProbUpper : ℚ :=
  weightedLoss / (403 / 1000)

/-- Equivalence of `weightedLoss` with the standard `Finset.range 25` sum. -/
theorem weightedLoss_eq_finset_sum :
    weightedLoss = ∑ i ∈ Finset.range 25, bandLoss i := by
  unfold weightedLoss
  have haux : ∀ n : ℕ, (List.range n).foldl (fun acc i => acc + bandLoss i) 0 =
      ∑ i ∈ Finset.range n, bandLoss i := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Finset.sum_range_succ, ih]
  exact haux 25

/-- Skip-gap verification for band `i = 0` (`e < 500`) and band `i = 1` (`e < 300`):
`(C_i * η * f^{start_i})^2 * (3 V_i)^3 < 0.039^2`, justifying omitting `e < start_i` via the
`0.039` lattice gap (`W1713` §3 line 101 & §6 lines 226–227). -/
theorem skip_gap_band0_and_band1 :
    (bandCoeff 0 * etaVal * fVal ^ 500) ^ 2 * ((15 / 10) * 3 ^ 1) ^ 3 < (39 / 1000) ^ 2 ∧
    (bandCoeff 1 * etaVal * fVal ^ 300) ^ 2 * ((15 / 10) * 3 ^ 2) ^ 3 < (39 / 1000) ^ 2 := by
  decide +kernel

/-- **25-Band Weighted Abort Loss `< 0.0751` (`W1713` §3 line 111 & §6 line 234)**. -/
theorem weightedLoss_lt_00751 : weightedLoss < 751 / 10000 := by
  decide +kernel

/-- **Abort Probability Upper Bound `< 0.19` (`W1713` §3 line 111 & §6 line 234)**. -/
theorem abortProbUpper_lt_019 : abortProbUpper < 19 / 100 := by
  decide +kernel

/-- Normal-stop non-abort base mass exceeds `0.81` (`1 - abortProbUpper > 81 / 100`). -/
theorem nonAbortBaseMass_gt_081 : (81 / 100 : ℚ) < 1 - abortProbUpper := by
  have h := abortProbUpper_lt_019
  linarith

/-! ### Date & Height Boundary Stop Bounds and All-`b ≥ 32` / `b ≥ 128` Induction (`W1713` §§4–5) -/

/-- Combined date + height normal-stop failure upper bound for `Z ≤ L` at bit-index `b`:
`b * g^L * (c₁ * q₀^{96 b} + c₂ * z^{17 + 2 b})` (`W1713` §4 Eqs. (6)–(7), §5 line 154, §6 line 247). -/
def boundaryStopUpper (b L : ℕ) : ℚ :=
  (b : ℚ) * g ^ L * (c1 * q0 ^ (96 * b) + c2 * zVal ^ (17 + 2 * b))

theorem boundaryStop_constants_pos :
    0 < q0 ∧ 0 < zVal ∧ 0 < c1 ∧ 0 < c2 := by
  decide +kernel

theorem boundaryStopUpper_pos {b : ℕ} (hb : 1 ≤ b) (L : ℕ) :
    0 < boundaryStopUpper b L := by
  obtain ⟨hq0, hz, hc1, hc2⟩ := boundaryStop_constants_pos
  unfold boundaryStopUpper
  have hb_pos : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hb)
  have hgL_pos : 0 < g ^ L := pow_pos g_pos L
  have hq_pos : 0 < q0 ^ (96 * b) := pow_pos hq0 _
  have hz_pos : 0 < zVal ^ (17 + 2 * b) := pow_pos hz _
  exact mul_pos (mul_pos hb_pos hgL_pos) (add_pos (mul_pos hc1 hq_pos) (mul_pos hc2 hz_pos))

/-- Exact per-bit contraction check `g * max(q₀^96, z^2) * (33 / 32) < 1` (`W1713` §6 line 248). -/
theorem boundaryStop_ratio_contraction :
    g * max (q0 ^ 96) (zVal ^ 2) * (33 / 32) < 1 := by
  decide +kernel

/-- **Strict Decrease of `boundaryStopUpper b b` for All `b ≥ 32` (`W1713` §5 line 157)**:
For every `b ≥ 32`, `boundaryStopUpper (b + 1) (b + 1) < boundaryStopUpper b b`. -/
theorem boundaryStopUpper_strict_anti_step {b : ℕ} (hb : 32 ≤ b) :
    boundaryStopUpper (b + 1) (b + 1) < boundaryStopUpper b b := by
  obtain ⟨hq0, hz, hc1, hc2⟩ := boundaryStop_constants_pos
  set rho : ℚ := max (q0 ^ 96) (zVal ^ 2)
  have hrho_q : q0 ^ 96 ≤ rho := le_max_left _ _
  have hrho_z : zVal ^ 2 ≤ rho := le_max_right _ _
  have hrho_pos : 0 < rho := lt_of_lt_of_le (pow_pos hq0 96) hrho_q
  have hb_q : (32 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb
  have hb_pos_q : (0 : ℚ) < (b : ℚ) := by linarith
  have hb1_le : ((b + 1 : ℕ) : ℚ) ≤ (33 / 32) * (b : ℚ) := by
    push_cast
    linarith
  have hg_step : g ^ (b + 1) = g * g ^ b := pow_succ' g b
  have hq_step : q0 ^ (96 * (b + 1)) ≤ rho * q0 ^ (96 * b) := by
    have heq : 96 * (b + 1) = 96 * b + 96 := by ring
    rw [heq, pow_add, mul_comm (q0 ^ (96 * b))]
    exact mul_le_mul_of_nonneg_right hrho_q (le_of_lt (pow_pos hq0 _))
  have hz_step : zVal ^ (17 + 2 * (b + 1)) ≤ rho * zVal ^ (17 + 2 * b) := by
    have heq : 17 + 2 * (b + 1) = (17 + 2 * b) + 2 := by ring
    rw [heq, pow_add, mul_comm (zVal ^ (17 + 2 * b))]
    exact mul_le_mul_of_nonneg_right hrho_z (le_of_lt (pow_pos hz _))
  have hsum_step :
      c1 * q0 ^ (96 * (b + 1)) + c2 * zVal ^ (17 + 2 * (b + 1)) ≤
        rho * (c1 * q0 ^ (96 * b) + c2 * zVal ^ (17 + 2 * b)) := by
    have h1 : c1 * q0 ^ (96 * (b + 1)) ≤ c1 * (rho * q0 ^ (96 * b)) :=
      mul_le_mul_of_nonneg_left hq_step (le_of_lt hc1)
    have h2 : c2 * zVal ^ (17 + 2 * (b + 1)) ≤ c2 * (rho * zVal ^ (17 + 2 * b)) :=
      mul_le_mul_of_nonneg_left hz_step (le_of_lt hc2)
    linarith
  have hinner_pos : 0 < c1 * q0 ^ (96 * b) + c2 * zVal ^ (17 + 2 * b) :=
    add_pos (mul_pos hc1 (pow_pos hq0 _)) (mul_pos hc2 (pow_pos hz _))
  have hg_pow_pos : 0 < g ^ b := pow_pos g_pos b
  have hstep_le :
      boundaryStopUpper (b + 1) (b + 1) ≤
        (g * rho * (33 / 32)) * boundaryStopUpper b b := by
    unfold boundaryStopUpper
    rw [hg_step]
    have hfactor1 :
        ((b + 1 : ℕ) : ℚ) * (g * g ^ b) ≤ ((33 / 32) * (b : ℚ)) * (g * g ^ b) :=
      mul_le_mul_of_nonneg_right hb1_le (le_of_lt (mul_pos g_pos hg_pow_pos))
    have hfactor1_nn : 0 ≤ ((33 / 32) * (b : ℚ)) * (g * g ^ b) :=
      le_of_lt (mul_pos (mul_pos (by norm_num) hb_pos_q) (mul_pos g_pos hg_pow_pos))
    have hsum_nn : 0 ≤ c1 * q0 ^ (96 * (b + 1)) + c2 * zVal ^ (17 + 2 * (b + 1)) :=
      le_of_lt (add_pos (mul_pos hc1 (pow_pos hq0 _)) (mul_pos hc2 (pow_pos hz _)))
    calc ((b + 1 : ℕ) : ℚ) * (g * g ^ b) *
            (c1 * q0 ^ (96 * (b + 1)) + c2 * zVal ^ (17 + 2 * (b + 1)))
        ≤ (((33 / 32) * (b : ℚ)) * (g * g ^ b)) *
            (rho * (c1 * q0 ^ (96 * b) + c2 * zVal ^ (17 + 2 * b))) :=
          mul_le_mul hfactor1 hsum_step hsum_nn hfactor1_nn
      _ = (g * rho * (33 / 32)) *
            ((b : ℚ) * g ^ b * (c1 * q0 ^ (96 * b) + c2 * zVal ^ (17 + 2 * b))) := by
          ring
  have hstop_pos : 0 < boundaryStopUpper b b :=
    boundaryStopUpper_pos (by omega) b
  have hratio_lt : g * rho * (33 / 32) < 1 := boundaryStop_ratio_contraction
  calc boundaryStopUpper (b + 1) (b + 1)
      ≤ (g * rho * (33 / 32)) * boundaryStopUpper b b := hstep_le
    _ < 1 * boundaryStopUpper b b :=
        mul_lt_mul_of_pos_right hratio_lt hstop_pos
    _ = boundaryStopUpper b b := one_mul _

/-- Monotone decrease of `boundaryStopUpper b b` for all `32 ≤ b₀ ≤ b` by induction on `b`. -/
theorem boundaryStopUpper_le_of_ge {b₀ b : ℕ} (hb₀ : 32 ≤ b₀) (hbb₀ : b₀ ≤ b) :
    boundaryStopUpper b b ≤ boundaryStopUpper b₀ b₀ := by
  induction b, hbb₀ using Nat.le_induction with
  | base => exact le_refl _
  | succ k hk ih =>
      exact le_trans (le_of_lt (boundaryStopUpper_strict_anti_step (le_trans hb₀ hk))) ih

/-- Exact kernel certification at `b = 32`: `boundaryStopUpper 32 32 < 0.11` (`W1713` §6 line 254). -/
theorem boundaryStopUpper_32_lt_011 : boundaryStopUpper 32 32 < 11 / 100 := by
  decide +kernel

/-- Exact kernel certification at `b = 128`: `boundaryStopUpper 128 128 < 0.01` (`W1713` §6 line 254). -/
theorem boundaryStopUpper_128_lt_001 : boundaryStopUpper 128 128 < 1 / 100 := by
  decide +kernel

/-- **`> 70%` Normal-Stop `Z > b` Success Guarantee for EVERY `b ≥ 32` (`W1713` §1 Result & §5)**:
For all `b ≥ 32`, `0.81 - boundaryStopUpper b b > 0.70` (and with the exact 25-band abort bound,
`(1 - abortProbUpper) - boundaryStopUpper b b > 0.70`). -/
theorem success_gt_70_percent_of_ge_32 {b : ℕ} (hb : 32 ≤ b) :
    (70 / 100 : ℚ) < (81 / 100 : ℚ) - boundaryStopUpper b b ∧
    (70 / 100 : ℚ) < (1 - abortProbUpper) - boundaryStopUpper b b := by
  have hle : boundaryStopUpper b b ≤ boundaryStopUpper 32 32 :=
    boundaryStopUpper_le_of_ge (le_refl 32) hb
  have h32 := boundaryStopUpper_32_lt_011
  have habort := nonAbortBaseMass_gt_081
  constructor <;> linarith

/-- **`> 80%` Normal-Stop `Z > b` Success Guarantee for EVERY `b ≥ 128` (`W1713` §1 Result & §5)**:
For all `b ≥ 128`, `0.81 - boundaryStopUpper b b > 0.80` (and with the exact 25-band abort bound,
`(1 - abortProbUpper) - boundaryStopUpper b b > 0.80`). -/
theorem success_gt_80_percent_of_ge_128 {b : ℕ} (hb : 128 ≤ b) :
    (80 / 100 : ℚ) < (81 / 100 : ℚ) - boundaryStopUpper b b ∧
    (80 / 100 : ℚ) < (1 - abortProbUpper) - boundaryStopUpper b b := by
  have hle : boundaryStopUpper b b ≤ boundaryStopUpper 128 128 :=
    boundaryStopUpper_le_of_ge (by omega) hb
  have h128 := boundaryStopUpper_128_lt_001
  have habort := nonAbortBaseMass_gt_081
  constructor <;> linarith

/-- Sample table certification (`W1713` §6 lines 175–179 & 250–253) verifying strictly positive
success probability (`boundaryStopUpper b (need - 1) < 0.81`) and exact percentage floors (`71%`,
`74%`, `77%`, `79%`, `80%`) at `b = 32, 48, 64, 96, 128`. -/
theorem sample_table_certifications :
    boundaryStopUpper 32 33 < 81 / 100 ∧ (81 / 100 : ℚ) - boundaryStopUpper 32 32 > 71 / 100 ∧
    boundaryStopUpper 48 50 < 81 / 100 ∧ (81 / 100 : ℚ) - boundaryStopUpper 48 48 > 74 / 100 ∧
    boundaryStopUpper 64 66 < 81 / 100 ∧ (81 / 100 : ℚ) - boundaryStopUpper 64 64 > 77 / 100 ∧
    boundaryStopUpper 96 100 < 81 / 100 ∧ (81 / 100 : ℚ) - boundaryStopUpper 96 96 > 79 / 100 ∧
    boundaryStopUpper 128 133 < 81 / 100 ∧ (81 / 100 : ℚ) - boundaryStopUpper 128 128 > 80 / 100 := by
  decide +kernel

/-- **`1.048 b` Asymptotic Mark-Count Coefficient Certification (`W1713` §1 line 34, §5 line 157,
§6 line 249)**: `(max (q₀^96) (z^2))^1000 * g^1048 < 1`. -/
theorem asymptotic_1048_contraction :
    (max (q0 ^ 96) (zVal ^ 2)) ^ 1000 * g ^ 1048 < 1 := by
  decide +kernel

/-! ## Part 3: §5 Injective Switch-Table Backward History Reconstruction (`W1713` lines 159–162) -/

/-- A cell `(e, s)` equipped with a partition-disjoint middle/nonmiddle structure and a
deterministic switch table on `V_fail ⊆ M_mid` that maps into `N_nonmid` injectively
(`W1713` §5 lines 159–160). -/
structure InjectiveCellTable where
  M_mid : Finset ℕ
  N_nonmid : Finset ℕ
  V_fail : Finset ℕ
  switchChoice : ℕ → Option ℕ
  disjoint_mid_nonmid : Disjoint M_mid N_nonmid
  fail_sub_mid : V_fail ⊆ M_mid
  choice_in_nonmid : ∀ v ∈ V_fail, ∀ u, switchChoice v = some u → u ∈ N_nonmid
  choice_injective :
    ∀ v₁ ∈ V_fail, ∀ v₂ ∈ V_fail, ∀ u,
      switchChoice v₁ = some u → switchChoice v₂ = some u → v₁ = v₂

/-- Valid stay-or-switch outcome `(v, u)` in a cell: incoming middle `v ∈ M_mid` either stayed
(`u = v`, by marking or by a stay toss) or failed and switched via `switchChoice v = some u`. -/
def ValidCellChoice (C : InjectiveCellTable) (v u : ℕ) : Prop :=
  v ∈ C.M_mid ∧ (u = v ∨ (v ∈ C.V_fail ∧ C.switchChoice v = some u))

/-- **Single-Cell Middle Recovery Uniqueness (`W1713` §5 line 161)**:
In an `InjectiveCellTable`, the chosen start `u` uniquely determines the incoming middle `v`:
a middle `u ∈ M_mid` must have stayed (`v = u`), whereas a nonmiddle `u ∈ N_nonmid` recovers its
unique switching middle `v ∈ V_fail`. -/
theorem validCellChoice_unique_middle (C : InjectiveCellTable) {v₁ v₂ u : ℕ}
    (h₁ : ValidCellChoice C v₁ u) (h₂ : ValidCellChoice C v₂ u) :
    v₁ = v₂ := by
  rcases h₁ with ⟨hv₁M, hstay₁ | ⟨hv₁F, hsw₁⟩⟩
  · rcases h₂ with ⟨_, hstay₂ | ⟨hv₂F, hsw₂⟩⟩
    · exact hstay₁.symm.trans hstay₂
    · have huM : u ∈ C.M_mid := hstay₁.symm ▸ hv₁M
      have huN : u ∈ C.N_nonmid := C.choice_in_nonmid v₂ hv₂F u hsw₂
      exact False.elim (Finset.disjoint_left.mp C.disjoint_mid_nonmid huM huN)
  · rcases h₂ with ⟨hv₂M, hstay₂ | ⟨hv₂F, hsw₂⟩⟩
    · have huM : u ∈ C.M_mid := hstay₂.symm ▸ hv₂M
      have huN : u ∈ C.N_nonmid := C.choice_in_nonmid v₁ hv₁F u hsw₁
      exact False.elim (Finset.disjoint_left.mp C.disjoint_mid_nonmid huM huN)
    · exact C.choice_injective v₁ hv₁F v₂ hv₂F u hsw₁ hsw₂

/-- **Collatz Shortcut Jump Identity (`W1713` §1 line 28 & §3 line 81)**:
If chosen input `u_prev = 2^j * t` with `t` odd (`t % 2 = 1`) jumps to destination middle
`w = Collatz.T₁ t = (3 * t + 1) / 2`, then `2^j * (2 * w - 1) = 3 * u_prev`. -/
theorem jump_step_identity {u_prev j t w : ℕ}
    (hu : u_prev = 2 ^ j * t) (ht_odd : t % 2 = 1) (hw : w = Collatz.T₁ t) :
    2 ^ j * (2 * w - 1) = 3 * u_prev := by
  have hw_val : w = (3 * t + 1) / 2 := by
    rw [hw]
    unfold Collatz.T₁
    have hne : ¬ (t % 2 = 0) := by omega
    rw [if_neg hne]
  have h2w : 2 * w - 1 = 3 * t := by omega
  rw [h2w, hu]
  ring

/-- **Jump Source Recovery Uniqueness (`W1713` §3 line 81 & §5 line 161)**:
Given destination middle `w` and jump halving count `j`, the relation
`2^j * (2 * w - 1) = 3 * u_prev` uniquely determines `u_prev`. -/
theorem source_input_unique {j w u₁ u₂ : ℕ}
    (h₁ : 2 ^ j * (2 * w - 1) = 3 * u₁)
    (h₂ : 2 ^ j * (2 * w - 1) = 3 * u₂) :
    u₁ = u₂ := by
  omega

/-- Multi-step valid stay/switch trajectory `trace = [(v₀, u₀), ..., (v_k, u_last)]` starting at
cell coordinates `(e₀, s₀)` with completed jump lengths `jumps = [j₁, ..., j_k]` and terminal
chosen start `u_last`. -/
def ValidStaySwitchHistory (cells : ℕ → ℕ → InjectiveCellTable) :
    ℕ → ℕ → List ℕ → List (ℕ × ℕ) → ℕ → Prop
  | e₀, s₀, [], [(v, u)], u_last =>
      u = u_last ∧ ValidCellChoice (cells e₀ s₀) v u
  | _, _, [], [], _ => False
  | _, _, [], _ :: _ :: _, _ => False
  | _, _, _ :: _, [], _ => False
  | e₀, s₀, j :: js, (v, u) :: rest, u_last =>
      ValidCellChoice (cells e₀ s₀) v u ∧
      (∃ w_next u_next tail,
        rest = (w_next, u_next) :: tail ∧
        2 ^ j * (2 * w_next - 1) = 3 * u) ∧
      ValidStaySwitchHistory cells (e₀ + j + 1) (s₀ + 1) js rest u_last

/-- **Backward History Uniqueness Theorem (`W1713` §5 lines 161–162)**:
Under cell-wise injective switch tables `cells`, the terminal chosen input `u_last` and the list
of completed jump lengths `jumps = [j₁, ..., j_k]` **uniquely reconstruct the entire sequence
`trace = [(v₀, u₀), ..., (v_k, u_k)]` of visited middles and chosen inputs back to the root**. -/
theorem history_unique_from_terminal_and_jumps
    (cells : ℕ → ℕ → InjectiveCellTable)
    (e₀ s₀ : ℕ) (jumps : List ℕ) (trace₁ trace₂ : List (ℕ × ℕ)) (u_last : ℕ)
    (h₁ : ValidStaySwitchHistory cells e₀ s₀ jumps trace₁ u_last)
    (h₂ : ValidStaySwitchHistory cells e₀ s₀ jumps trace₂ u_last) :
    trace₁ = trace₂ := by
  induction jumps generalizing e₀ s₀ trace₁ trace₂ with
  | nil =>
      rcases trace₁ with _ | ⟨⟨v₁, u₁⟩, _ | _⟩
      · exact False.elim h₁
      · rcases trace₂ with _ | ⟨⟨v₂, u₂⟩, _ | _⟩
        · exact False.elim h₂
        · rcases h₁ with ⟨rfl, hchoice₁⟩
          rcases h₂ with ⟨hu₂, hchoice₂⟩
          subst hu₂
          have hv_eq : v₁ = v₂ :=
            validCellChoice_unique_middle (cells e₀ s₀) hchoice₁ hchoice₂
          rw [hv_eq]
        · exact False.elim h₂
      · exact False.elim h₁
  | cons j js ih =>
      rcases trace₁ with _ | ⟨⟨v₁, u₁⟩, rest₁⟩
      · exact False.elim h₁
      · rcases trace₂ with _ | ⟨⟨v₂, u₂⟩, rest₂⟩
        · exact False.elim h₂
        · rcases h₁ with ⟨hchoice₁, ⟨w₁, u_next₁, tail₁, hrest₁, hjump₁⟩, hrec₁⟩
          rcases h₂ with ⟨hchoice₂, ⟨w₂, u_next₂, tail₂, hrest₂, hjump₂⟩, hrec₂⟩
          -- 1. Backward induction reconstructs the suffix `rest₁ = rest₂` first
          have hrest_eq : rest₁ = rest₂ :=
            ih (e₀ + j + 1) (s₀ + 1) rest₁ rest₂ hrec₁ hrec₂
          -- 2. Consequently the destination middle `w₁ = w₂` is determined
          have hw_eq : w₁ = w₂ := by
            rw [hrest₁, hrest₂] at hrest_eq
            injection hrest_eq with hhead _
            injection hhead with hw _
          -- 3. Source recovery `2^j * (2 * w₁ - 1) = 3 * u` uniquely determines `u₁ = u₂`
          rw [← hw_eq] at hjump₂
          have hu_eq : u₁ = u₂ := source_input_unique hjump₁ hjump₂
          -- 4. Injective cell switch table uniquely recovers the incoming middle `v₁ = v₂`
          rw [← hu_eq] at hchoice₂
          have hv_eq : v₁ = v₂ :=
            validCellChoice_unique_middle (cells e₀ s₀) hchoice₁ hchoice₂
          rw [hv_eq, hu_eq, hrest_eq]

end Collatz.StaySwitchAllocation
