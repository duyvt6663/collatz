import Collatz.Statements
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Synchronized pairs: the lower bound with arrivals and the sufficient condition for convergence

This file proves Theorem 2.1 and Corollary 2.2 of the working paper "Synchronized pairs in the Collatz map"
(`paper/synchronized-pairs/main.tex`, Section 2, review candidate 3).

Fix a deadline `t`. A starting integer `v` is *marked* when its trajectory under the shortcut map `T₁` has not
reached `{1, 2}` by time `t`. Its *label* is the pair (value at time `t`, number of odd inputs so far). `C t U`
counts the ordered pairs of marked starting integers at most `U` with the same label. The cutoff `X` maximizes
`C t U / U ^ 3` (`IsPeak`, `peak`). With `Y = ⌊(3X + 1) / 2⌋`, `Z = ⌊501 Y / 500⌋` and `q = 17 / 50`, the
favorable starting integers are the marked `v ≤ Y` with `v ≡ 2 (mod 3)`, and

  `r i = (g i - q * n_Z i)⁺ / (1 - q)`,  `R = ∑ i, (r i) ^ 2`,

where `g i` and `n_Z i` count the favorable integers and the marked integers at most `Z` with label `i`.
`arrivals t X` counts the starting integers at most `X` that reach `{1, 2}` at time `t + 1` exactly.

## Main statements

* `sqrt_C_sub_arrivals_sq_le`: `√(C - A²) ≤ √C(⌊X/2⌋) + q √C(Z) + (1 - q) √R`, for every `X`.
* `lower_bound_with_arrivals`: Theorem 2.1 as displayed, at a cutoff:
  `√((1 - A²/C)⁺) ≤ 2^(-3/2) + q (3c/2)^(3/2) + (1 - q) √(R/C)` with `c = 501 / 500`.
* `R_gt_of_arrivals_le`: at a cutoff, `A ≤ 0.017 √C` implies `R > 0.0009 C`.
* `conjecture_of_R_le`: Corollary 2.2. If `R ≤ 0.0009 C` at arbitrarily large deadlines, with `C` and `R` taken
  at the cutoff of the same deadline, then `Collatz.Conjecture` holds. The hypothesis is the open part.

## The weights of the paper

The paper defines `R` as a sum of products of weights `f` on individual starting integers. The last section
defines these weights (`weight`), proves that they add up to the quota on every group at every time
(`sum_weight_group`), and that the pair sum of the paper equals `R` (`pairWeight_eq_R`). The two main
statements are repeated in that form (`lower_bound_with_arrivals'`, `conjecture_of_pairWeight_le`).
-/

open Finset

namespace Collatz
namespace SynchronizedPairs

/-! ## Counting pairs with equal labels -/

section Counting
variable {α : Type*} [DecidableEq α]

/-- Ordered pairs of members of `s` with the same label, the diagonal included. -/
def pairsOn (ℓ : ℕ → α) (s : Finset ℕ) : ℕ := #{p ∈ s ×ˢ s | ℓ p.1 = ℓ p.2}

/-- The number of members of `s` with label `i`. -/
def cntOn (ℓ : ℕ → α) (s : Finset ℕ) (i : α) : ℕ := #{v ∈ s | ℓ v = i}

/-- The pair count is the sum of the squares of the label counts, over any index set containing the labels. -/
lemma pairsOn_eq_sum (ℓ : ℕ → α) (s : Finset ℕ) (I : Finset α) (hI : s.image ℓ ⊆ I) :
    pairsOn ℓ s = ∑ i ∈ I, cntOn ℓ s i ^ 2 := by
  unfold pairsOn
  have hmaps : (({p ∈ s ×ˢ s | ℓ p.1 = ℓ p.2} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).MapsTo
      (fun p => ℓ p.1) I := by
    intro p hp
    have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    exact Finset.mem_coe.mpr (hI (Finset.mem_image.mpr ⟨p.1, (Finset.mem_product.mp hp'.1).1, rfl⟩))
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfib : ({a ∈ ({p ∈ s ×ˢ s | ℓ p.1 = ℓ p.2} : Finset (ℕ × ℕ)) | ℓ a.1 = i} : Finset (ℕ × ℕ))
      = ({v ∈ s | ℓ v = i} : Finset ℕ) ×ˢ ({v ∈ s | ℓ v = i} : Finset ℕ) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨hx, hy⟩, hxy⟩, hxi⟩
      exact ⟨⟨hx, hxi⟩, hy, hxy.symm.trans hxi⟩
    · rintro ⟨⟨hx, hxi⟩, hy, hyi⟩
      exact ⟨⟨⟨hx, hy⟩, hxi.trans hyi.symm⟩, hxi⟩
  rw [hfib, Finset.card_product, cntOn, sq]

lemma pairsOn_mono (ℓ : ℕ → α) {s s' : Finset ℕ} (h : s ⊆ s') : pairsOn ℓ s ≤ pairsOn ℓ s' := by
  unfold pairsOn
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product h h))

lemma pairsOn_le_card_sq (ℓ : ℕ → α) (s : Finset ℕ) : pairsOn ℓ s ≤ #s ^ 2 := by
  unfold pairsOn
  calc #{p ∈ s ×ˢ s | ℓ p.1 = ℓ p.2} ≤ #(s ×ˢ s) := Finset.card_filter_le _ _
    _ = #s ^ 2 := by rw [Finset.card_product, sq]

lemma pairsOn_pos (ℓ : ℕ → α) {s : Finset ℕ} {v : ℕ} (hv : v ∈ s) : 0 < pairsOn ℓ s := by
  unfold pairsOn
  exact Finset.card_pos.mpr ⟨(v, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, hv⟩, rfl⟩⟩

/-- An injective map that respects equality of labels does not decrease the pair count. -/
lemma pairsOn_le_of_injOn (ℓ : ℕ → α) (φ : ℕ → ℕ) {s s' : Finset ℕ}
    (hmap : ∀ x ∈ s, φ x ∈ s') (hinj : ∀ x ∈ s, ∀ y ∈ s, φ x = φ y → x = y)
    (hlab : ∀ x ∈ s, ∀ y ∈ s, ℓ x = ℓ y → ℓ (φ x) = ℓ (φ y)) :
    pairsOn ℓ s ≤ pairsOn ℓ s' := by
  unfold pairsOn
  refine Finset.card_le_card_of_injOn (fun p => (φ p.1, φ p.2)) ?_ ?_
  · intro p hp
    have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    have hm := Finset.mem_product.mp hp'.1
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hmap _ hm.1, hmap _ hm.2⟩, hlab _ hm.1 _ hm.2 hp'.2⟩)
  · intro p hp p' hp' h
    have hp1 := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1
    have hp1' := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp')).1
    have h1 : φ p.1 = φ p'.1 := congrArg Prod.fst h
    have h2 : φ p.2 = φ p'.2 := congrArg Prod.snd h
    exact Prod.ext (hinj _ hp1.1 _ hp1'.1 h1) (hinj _ hp1.2 _ hp1'.2 h2)

/-- The triangle inequality for square roots of sums of squares. -/
lemma sqrt_sum_add_sq_le {ι : Type*} (I : Finset ι) (f g : ι → ℝ) :
    √(∑ i ∈ I, (f i + g i) ^ 2) ≤ √(∑ i ∈ I, f i ^ 2) + √(∑ i ∈ I, g i ^ 2) := by
  have hF : 0 ≤ ∑ i ∈ I, f i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hG : 0 ≤ ∑ i ∈ I, g i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt I f g
  have hexp : ∑ i ∈ I, (f i + g i) ^ 2
      = ∑ i ∈ I, f i ^ 2 + 2 * ∑ i ∈ I, f i * g i + ∑ i ∈ I, g i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hexp]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt hF, Real.sq_sqrt hG, Real.sqrt_nonneg (∑ i ∈ I, f i ^ 2),
    Real.sqrt_nonneg (∑ i ∈ I, g i ^ 2)]

/-- The pair counts of two disjoint sets: the square root is subadditive. -/
lemma sqrt_pairsOn_union_le (ℓ : ℕ → α) {s₁ s₂ : Finset ℕ} (hd : Disjoint s₁ s₂) :
    √(pairsOn ℓ (s₁ ∪ s₂) : ℝ) ≤ √(pairsOn ℓ s₁ : ℝ) + √(pairsOn ℓ s₂ : ℝ) := by
  have h1 : s₁.image ℓ ⊆ (s₁ ∪ s₂).image ℓ := Finset.image_subset_image Finset.subset_union_left
  have h2 : s₂.image ℓ ⊆ (s₁ ∪ s₂).image ℓ := Finset.image_subset_image Finset.subset_union_right
  have hc : ∀ i, cntOn ℓ (s₁ ∪ s₂) i = cntOn ℓ s₁ i + cntOn ℓ s₂ i := by
    intro i
    unfold cntOn
    rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd)]
  have e0 : (pairsOn ℓ (s₁ ∪ s₂) : ℝ)
      = ∑ i ∈ (s₁ ∪ s₂).image ℓ, ((cntOn ℓ s₁ i : ℝ) + (cntOn ℓ s₂ i : ℝ)) ^ 2 := by
    rw [pairsOn_eq_sum ℓ (s₁ ∪ s₂) _ (subset_refl _)]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by rw [hc i]; push_cast; ring
  have e1 : (pairsOn ℓ s₁ : ℝ) = ∑ i ∈ (s₁ ∪ s₂).image ℓ, (cntOn ℓ s₁ i : ℝ) ^ 2 := by
    rw [pairsOn_eq_sum ℓ s₁ _ h1]; push_cast; rfl
  have e2 : (pairsOn ℓ s₂ : ℝ) = ∑ i ∈ (s₁ ∪ s₂).image ℓ, (cntOn ℓ s₂ i : ℝ) ^ 2 := by
    rw [pairsOn_eq_sum ℓ s₂ _ h2]; push_cast; rfl
  rw [e0, e1, e2]
  exact sqrt_sum_add_sq_le _ _ _

end Counting

/-! ## The shortcut map, odd counts, labels and marks -/

/-- The number of odd inputs among the first `k` steps of the shortcut map. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, v => oddCount k v + T₁^[k] v % 2

/-- The label of `v` at time `k`: its current value and its odd count. -/
def label (k v : ℕ) : ℕ × ℕ := (T₁^[k] v, oddCount k v)

/-- Marked at deadline `t`: the trajectory has not reached `{1, 2}` by time `t`. -/
def Marked (t v : ℕ) : Prop := 2 < T₁^[t] v

instance (t : ℕ) : DecidablePred (Marked t) := fun v => inferInstanceAs (Decidable (2 < T₁^[t] v))

lemma T₁_iterate_T₁ (k v : ℕ) : T₁^[k] (T₁ v) = T₁ (T₁^[k] v) := by
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']

lemma oddCount_succ' (k v : ℕ) : oddCount (k + 1) v = v % 2 + oddCount k (T₁ v) := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    have h1 : oddCount (k + 2) v = oddCount (k + 1) v + T₁^[k + 1] v % 2 := rfl
    have h2 : oddCount (k + 1) (T₁ v) = oddCount k (T₁ v) + T₁^[k] (T₁ v) % 2 := rfl
    rw [h1, ih, h2, Function.iterate_succ_apply]
    ring

/-- Two starting integers of the same parity with the same label have images with the same label. -/
lemma label_T₁ {t x y : ℕ} (hpar : x % 2 = y % 2) (h : label t x = label t y) :
    label t (T₁ x) = label t (T₁ y) := by
  unfold label at h ⊢
  rw [Prod.mk.injEq] at h ⊢
  obtain ⟨hv, hc⟩ := h
  refine ⟨by rw [T₁_iterate_T₁, T₁_iterate_T₁, hv], ?_⟩
  have hx : oddCount t x + T₁^[t] x % 2 = x % 2 + oddCount t (T₁ x) := oddCount_succ' t x
  have hy : oddCount t y + T₁^[t] y % 2 = y % 2 + oddCount t (T₁ y) := oddCount_succ' t y
  rw [hv, hc] at hx
  omega

lemma T₁_gt_two {z : ℕ} (h : 2 < z) (h4 : z ≠ 4) : 2 < T₁ z := by
  unfold T₁; split_ifs <;> omega

lemma T₁_le_two {z : ℕ} (h : z ≤ 2) : T₁ z ≤ 2 := by
  unfold T₁; split_ifs <;> omega

lemma T₁_pos {z : ℕ} (h : 0 < z) : 0 < T₁ z := by
  unfold T₁; split_ifs <;> omega

lemma T₁_iterate_le_two {z : ℕ} (h : z ≤ 2) (k : ℕ) : T₁^[k] z ≤ 2 := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [Function.iterate_succ_apply']; exact T₁_le_two ih

lemma T₁_iterate_pos {z : ℕ} (h : 0 < z) (k : ℕ) : 0 < T₁^[k] z := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [Function.iterate_succ_apply']; exact T₁_pos ih

/-- A marked starting integer whose value at the deadline is not 4 has a marked image. -/
lemma marked_T₁ {t x : ℕ} (hm : Marked t x) (h4 : T₁^[t] x ≠ 4) : Marked t (T₁ x) := by
  unfold Marked at *
  rw [T₁_iterate_T₁]
  exact T₁_gt_two hm h4

lemma T₁_inj_of_parity {x y : ℕ} (hpar : x % 2 = y % 2) (h : T₁ x = T₁ y) : x = y := by
  unfold T₁ at h; split_ifs at h <;> omega

/-! ## The population at a deadline -/

/-- The marked starting integers at most `U`. -/
def markedUpTo (t U : ℕ) : Finset ℕ := {v ∈ Finset.Icc 1 U | Marked t v}

/-- `C(U)`: the ordered pairs of marked starting integers at most `U` with the same label at the deadline. -/
def C (t U : ℕ) : ℕ := pairsOn (label t) (markedUpTo t U)

/-- `Y = ⌊(3X + 1) / 2⌋`. -/
def Y (X : ℕ) : ℕ := (3 * X + 1) / 2

/-- `Z = ⌊c Y⌋` with `c = 501 / 500`. -/
def Z (X : ℕ) : ℕ := 501 * Y X / 500

/-- The set `S` of the paper: the marked starting integers at most `Y` that are `2` modulo `3`. -/
def favorable (t X : ℕ) : Finset ℕ := {v ∈ markedUpTo t (Y X) | v % 3 = 2}

/-- `A`: the starting integers at most `X` whose value at the deadline is `4`. These are the marked ones that
reach `{1, 2}` at the next step (`marked_and_not_marked_succ_iff`). -/
def arrivals (t X : ℕ) : ℕ := #{v ∈ Finset.Icc 1 X | T₁^[t] v = 4}

/-- `r i = (g i - q n_Z i)⁺ / (1 - q)` with `q = 17 / 50`, where `g i` counts the favorable starting integers
with label `i` and `n_Z i` the marked starting integers at most `Z` with label `i`. -/
noncomputable def r (t X : ℕ) (i : ℕ × ℕ) : ℝ :=
  max ((cntOn (label t) (favorable t X) i : ℝ) - 17 / 50 * cntOn (label t) (markedUpTo t (Z X)) i) 0 / (33 / 50)

/-- `R = ∑ i, (r i) ^ 2`. Labels without a favorable starting integer have `r i = 0`. -/
noncomputable def R (t X : ℕ) : ℝ := ∑ i ∈ (favorable t X).image (label t), r t X i ^ 2

lemma mem_markedUpTo {t U v : ℕ} : v ∈ markedUpTo t U ↔ (1 ≤ v ∧ v ≤ U) ∧ Marked t v := by
  unfold markedUpTo; rw [Finset.mem_filter, Finset.mem_Icc]

lemma markedUpTo_mono (t : ℕ) {U V : ℕ} (h : U ≤ V) : markedUpTo t U ⊆ markedUpTo t V := by
  intro v hv
  rw [mem_markedUpTo] at hv ⊢
  exact ⟨⟨hv.1.1, hv.1.2.trans h⟩, hv.2⟩

lemma C_mono (t : ℕ) {U V : ℕ} (h : U ≤ V) : C t U ≤ C t V := pairsOn_mono _ (markedUpTo_mono t h)

lemma Y_le_Z (X : ℕ) : Y X ≤ Z X := by unfold Z; omega

/-- The value at the deadline is `4` exactly for the marked starting integers that are no longer marked at the
next deadline. -/
lemma marked_and_not_marked_succ_iff (t v : ℕ) : T₁^[t] v = 4 ↔ Marked t v ∧ ¬ Marked (t + 1) v := by
  unfold Marked
  rw [Function.iterate_succ_apply']
  constructor
  · intro h
    rw [h]
    exact ⟨by norm_num, by decide⟩
  · rintro ⟨h2, hn⟩
    by_contra h4
    exact hn (T₁_gt_two h2 h4)

/-! ## The lower bound with arrivals -/

/-- The marked starting integers at most `X` that do not arrive at the next step. -/
def rest (t X : ℕ) : Finset ℕ := {v ∈ markedUpTo t X | T₁^[t] v ≠ 4}

/-- Its even members. -/
def restEven (t X : ℕ) : Finset ℕ := {v ∈ rest t X | v % 2 = 0}

/-- Its odd members. -/
def restOdd (t X : ℕ) : Finset ℕ := {v ∈ rest t X | v % 2 = 1}

/-- Removing the groups that arrive at the next step lowers the pair count by at most `A ^ 2`. -/
lemma C_le_rest_add (t X : ℕ) : C t X ≤ pairsOn (label t) (rest t X) + arrivals t X ^ 2 := by
  unfold C pairsOn
  have hsub : ({p ∈ markedUpTo t X ×ˢ markedUpTo t X | label t p.1 = label t p.2} : Finset (ℕ × ℕ)) ⊆
      ({p ∈ rest t X ×ˢ rest t X | label t p.1 = label t p.2} : Finset (ℕ × ℕ))
        ∪ ({v ∈ Finset.Icc 1 X | T₁^[t] v = 4} : Finset ℕ)
          ×ˢ ({v ∈ Finset.Icc 1 X | T₁^[t] v = 4} : Finset ℕ) := by
    intro p hp
    obtain ⟨hm, hl⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hm
    have hv : T₁^[t] p.1 = T₁^[t] p.2 := congrArg Prod.fst hl
    by_cases h4 : T₁^[t] p.1 = 4
    · refine Finset.mem_union_right _ (Finset.mem_product.mpr ⟨?_, ?_⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (mem_markedUpTo.mp h1).1, h4⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (mem_markedUpTo.mp h2).1, hv.symm.trans h4⟩
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hl⟩)
      · exact Finset.mem_filter.mpr ⟨h1, h4⟩
      · exact Finset.mem_filter.mpr ⟨h2, fun h => h4 (hv.trans h)⟩
  calc #({p ∈ markedUpTo t X ×ˢ markedUpTo t X | label t p.1 = label t p.2} : Finset (ℕ × ℕ))
      ≤ #(({p ∈ rest t X ×ˢ rest t X | label t p.1 = label t p.2} : Finset (ℕ × ℕ))
        ∪ ({v ∈ Finset.Icc 1 X | T₁^[t] v = 4} : Finset ℕ)
          ×ˢ ({v ∈ Finset.Icc 1 X | T₁^[t] v = 4} : Finset ℕ)) :=
        Finset.card_le_card hsub
    _ ≤ #({p ∈ rest t X ×ˢ rest t X | label t p.1 = label t p.2} : Finset (ℕ × ℕ))
        + #(({v ∈ Finset.Icc 1 X | T₁^[t] v = 4} : Finset ℕ)
          ×ˢ ({v ∈ Finset.Icc 1 X | T₁^[t] v = 4} : Finset ℕ)) :=
        Finset.card_union_le _ _
    _ = #({p ∈ rest t X ×ˢ rest t X | label t p.1 = label t p.2} : Finset (ℕ × ℕ)) + arrivals t X ^ 2 := by
        rw [Finset.card_product, arrivals, sq]

/-- The even members map injectively, with compatible labels, to marked integers at most `X / 2`. -/
lemma pairsOn_restEven_le (t X : ℕ) : pairsOn (label t) (restEven t X) ≤ C t (X / 2) := by
  refine pairsOn_le_of_injOn (label t) T₁ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxr, hx0⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxm, hx4⟩ := Finset.mem_filter.mp hxr
    obtain ⟨⟨hx1, hxX⟩, hmark⟩ := mem_markedUpTo.mp hxm
    have hT : T₁ x = x / 2 := by unfold T₁; rw [if_pos hx0]
    refine mem_markedUpTo.mpr ⟨?_, marked_T₁ hmark hx4⟩
    rw [hT]
    omega
  · intro x hx y hy h
    exact T₁_inj_of_parity ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) h
  · intro x hx y hy h
    exact label_T₁ ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) h

/-- The odd members map injectively, with compatible labels, into the favorable set. -/
lemma pairsOn_restOdd_le (t X : ℕ) : pairsOn (label t) (restOdd t X) ≤ pairsOn (label t) (favorable t X) := by
  refine pairsOn_le_of_injOn (label t) T₁ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxr, hxodd⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxm, hx4⟩ := Finset.mem_filter.mp hxr
    obtain ⟨⟨hx1, hxX⟩, hmark⟩ := mem_markedUpTo.mp hxm
    have hT : T₁ x = (3 * x + 1) / 2 := by unfold T₁; rw [if_neg (by omega)]
    refine Finset.mem_filter.mpr ⟨mem_markedUpTo.mpr ⟨?_, marked_T₁ hmark hx4⟩, ?_⟩
    · rw [hT]; unfold Y; omega
    · rw [hT]; omega
  · intro x hx y hy h
    exact T₁_inj_of_parity ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) h
  · intro x hx y hy h
    exact label_T₁ ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) h

lemma rest_eq_union (t X : ℕ) : rest t X = restEven t X ∪ restOdd t X := by
  ext v
  unfold restEven restOdd
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · intro h
    rcases Nat.mod_two_eq_zero_or_one v with h0 | h1
    · exact Or.inl ⟨h, h0⟩
    · exact Or.inr ⟨h, h1⟩
  · rintro (h | h) <;> exact h.1

lemma disjoint_restEven_restOdd (t X : ℕ) : Disjoint (restEven t X) (restOdd t X) := by
  unfold restEven restOdd
  exact Finset.disjoint_filter.mpr fun v _ h0 h1 => by omega

/-- The favorable set: `g ≤ q n_Z + (1 - q) r` label by label, then the triangle inequality. -/
lemma sqrt_pairsOn_favorable_le (t X : ℕ) :
    √(pairsOn (label t) (favorable t X) : ℝ) ≤ 17 / 50 * √(C t (Z X) : ℝ) + 33 / 50 * √(R t X) := by
  have hpairs : (pairsOn (label t) (favorable t X) : ℝ)
      = ∑ i ∈ (favorable t X).image (label t), (cntOn (label t) (favorable t X) i : ℝ) ^ 2 := by
    rw [pairsOn_eq_sum (label t) (favorable t X) _ (subset_refl _)]; push_cast; rfl
  have hle : ∀ i, (cntOn (label t) (favorable t X) i : ℝ)
      ≤ 17 / 50 * (cntOn (label t) (markedUpTo t (Z X)) i : ℝ) + 33 / 50 * r t X i := by
    intro i
    have hmax := le_max_left ((cntOn (label t) (favorable t X) i : ℝ)
      - 17 / 50 * cntOn (label t) (markedUpTo t (Z X)) i) 0
    have hr : 33 / 50 * r t X i = max ((cntOn (label t) (favorable t X) i : ℝ)
        - 17 / 50 * cntOn (label t) (markedUpTo t (Z X)) i) 0 := by
      unfold r; ring
    linarith
  have h1 : ∑ i ∈ (favorable t X).image (label t), (cntOn (label t) (favorable t X) i : ℝ) ^ 2
      ≤ ∑ i ∈ (favorable t X).image (label t),
          (17 / 50 * (cntOn (label t) (markedUpTo t (Z X)) i : ℝ) + 33 / 50 * r t X i) ^ 2 :=
    Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (hle i) 2
  have h2 := sqrt_sum_add_sq_le ((favorable t X).image (label t))
    (fun i => 17 / 50 * (cntOn (label t) (markedUpTo t (Z X)) i : ℝ)) (fun i => 33 / 50 * r t X i)
  have h3 : √(∑ i ∈ (favorable t X).image (label t),
        (17 / 50 * (cntOn (label t) (markedUpTo t (Z X)) i : ℝ)) ^ 2)
      = 17 / 50 * √(∑ i ∈ (favorable t X).image (label t),
          (cntOn (label t) (markedUpTo t (Z X)) i : ℝ) ^ 2) := by
    rw [show ∑ i ∈ (favorable t X).image (label t), (17 / 50 * (cntOn (label t) (markedUpTo t (Z X)) i : ℝ)) ^ 2
        = (17 / 50) ^ 2 * ∑ i ∈ (favorable t X).image (label t),
            (cntOn (label t) (markedUpTo t (Z X)) i : ℝ) ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have h4 : √(∑ i ∈ (favorable t X).image (label t), (33 / 50 * r t X i) ^ 2) = 33 / 50 * √(R t X) := by
    rw [show ∑ i ∈ (favorable t X).image (label t), (33 / 50 * r t X i) ^ 2
        = (33 / 50) ^ 2 * R t X by
      unfold R; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have h5 : ∑ i ∈ (favorable t X).image (label t), (cntOn (label t) (markedUpTo t (Z X)) i : ℝ) ^ 2
      ≤ (C t (Z X) : ℝ) := by
    unfold C
    rw [pairsOn_eq_sum (label t) (markedUpTo t (Z X)) _ (subset_refl _)]
    push_cast
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · apply Finset.image_subset_image
      intro v hv
      exact markedUpTo_mono t (Y_le_Z X) (Finset.mem_filter.mp hv).1
    · intro i _ _; positivity
  calc √(pairsOn (label t) (favorable t X) : ℝ)
      = √(∑ i ∈ (favorable t X).image (label t), (cntOn (label t) (favorable t X) i : ℝ) ^ 2) := by rw [hpairs]
    _ ≤ √(∑ i ∈ (favorable t X).image (label t),
          (17 / 50 * (cntOn (label t) (markedUpTo t (Z X)) i : ℝ) + 33 / 50 * r t X i) ^ 2) := Real.sqrt_le_sqrt h1
    _ ≤ √(∑ i ∈ (favorable t X).image (label t), (17 / 50 * (cntOn (label t) (markedUpTo t (Z X)) i : ℝ)) ^ 2)
          + √(∑ i ∈ (favorable t X).image (label t), (33 / 50 * r t X i) ^ 2) := h2
    _ = 17 / 50 * √(∑ i ∈ (favorable t X).image (label t), (cntOn (label t) (markedUpTo t (Z X)) i : ℝ) ^ 2)
          + 33 / 50 * √(R t X) := by rw [h3, h4]
    _ ≤ 17 / 50 * √(C t (Z X) : ℝ) + 33 / 50 * √(R t X) := by
        have := Real.sqrt_le_sqrt h5
        linarith

/-- **Theorem 2.1 (lower bound with arrivals), before normalization.** For every `X` and every deadline,
`√(C - A²) ≤ √C(⌊X/2⌋) + q √C(Z) + (1 - q) √R`. The left side is `0` when `C < A²`. -/
theorem sqrt_C_sub_arrivals_sq_le (t X : ℕ) :
    √((C t X : ℝ) - (arrivals t X : ℝ) ^ 2)
      ≤ √(C t (X / 2) : ℝ) + 17 / 50 * √(C t (Z X) : ℝ) + 33 / 50 * √(R t X) := by
  have h1 : (C t X : ℝ) - (arrivals t X : ℝ) ^ 2 ≤ (pairsOn (label t) (rest t X) : ℝ) := by
    have : (C t X : ℝ) ≤ (pairsOn (label t) (rest t X) : ℝ) + (arrivals t X : ℝ) ^ 2 := by
      exact_mod_cast C_le_rest_add t X
    linarith
  have h2 : √(pairsOn (label t) (rest t X) : ℝ)
      ≤ √(pairsOn (label t) (restEven t X) : ℝ) + √(pairsOn (label t) (restOdd t X) : ℝ) := by
    rw [rest_eq_union]
    exact sqrt_pairsOn_union_le (label t) (disjoint_restEven_restOdd t X)
  have h3 : √(pairsOn (label t) (restEven t X) : ℝ) ≤ √(C t (X / 2) : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast pairsOn_restEven_le t X)
  have h4 : √(pairsOn (label t) (restOdd t X) : ℝ) ≤ √(pairsOn (label t) (favorable t X) : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast pairsOn_restOdd_le t X)
  have h5 := sqrt_pairsOn_favorable_le t X
  have h0 := Real.sqrt_le_sqrt h1
  linarith

/-! ## The cutoff -/

/-- `X` is a positive integer at which `C(U) / U ^ 3` is largest. -/
def IsPeak (t X : ℕ) : Prop := 0 < X ∧ ∀ U, 0 < U → C t U * X ^ 3 ≤ C t X * U ^ 3

lemma C_zero (t : ℕ) : C t 0 = 0 := by
  unfold C pairsOn markedUpTo
  simp

lemma card_markedUpTo_le (t U : ℕ) : #(markedUpTo t U) ≤ U := by
  unfold markedUpTo
  calc #{v ∈ Finset.Icc 1 U | Marked t v} ≤ #(Finset.Icc 1 U) := Finset.card_filter_le _ _
    _ = U := by rw [Nat.card_Icc]; omega

lemma C_le_sq (t U : ℕ) : C t U ≤ U ^ 2 :=
  (pairsOn_le_card_sq _ _).trans (Nat.pow_le_pow_left (card_markedUpTo_le t U) 2)

lemma C_eq_zero_of_le_two (t : ℕ) {U : ℕ} (hU : U ≤ 2) : C t U = 0 := by
  have hempty : markedUpTo t U = ∅ := by
    unfold markedUpTo
    rw [Finset.filter_eq_empty_iff]
    intro v hv hm
    have hv2 : v ≤ 2 := (Finset.mem_Icc.mp hv).2.trans hU
    have := T₁_iterate_le_two hv2 t
    unfold Marked at hm
    omega
  unfold C pairsOn
  rw [hempty]
  simp

lemma T₁_two_mul (m : ℕ) : T₁ (2 * m) = m := by
  unfold T₁; rw [if_pos (by omega)]; omega

lemma T₁_iterate_two_pow (k j : ℕ) : T₁^[k] (2 ^ (k + j)) = 2 ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, show 2 ^ (k + 1 + j) = 2 * 2 ^ (k + j) by ring, T₁_two_mul, ih]

lemma C_two_pow_pos (t : ℕ) : 0 < C t (2 ^ (t + 2)) := by
  refine pairsOn_pos _ (v := 2 ^ (t + 2)) (mem_markedUpTo.mpr ⟨⟨Nat.one_le_two_pow, le_rfl⟩, ?_⟩)
  unfold Marked
  rw [T₁_iterate_two_pow]
  norm_num

/-- A cutoff exists at every deadline. -/
theorem exists_isPeak (t : ℕ) : ∃ X, IsPeak t X := by
  have hU₀pos : 0 < 2 ^ (t + 2) := by positivity
  have hne : (Finset.Icc 1 ((2 ^ (t + 2)) ^ 3)).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_pow _ _ hU₀pos⟩⟩
  obtain ⟨X, hXmem, hXmax⟩ := Finset.exists_max_image (Finset.Icc 1 ((2 ^ (t + 2)) ^ 3))
    (fun U => (C t U : ℚ) / (U : ℚ) ^ 3) hne
  have hX1 : 1 ≤ X := (Finset.mem_Icc.mp hXmem).1
  have hcross : ∀ U ∈ Finset.Icc 1 ((2 ^ (t + 2)) ^ 3), C t U * X ^ 3 ≤ C t X * U ^ 3 := by
    intro U hU
    have hU1 : 1 ≤ U := (Finset.mem_Icc.mp hU).1
    have hUq : (0 : ℚ) < (U : ℚ) ^ 3 := by positivity
    have hXq : (0 : ℚ) < (X : ℚ) ^ 3 := by positivity
    have h := hXmax U hU
    rw [div_le_div_iff₀ hUq hXq] at h
    exact_mod_cast h
  refine ⟨X, hX1, fun U hU => ?_⟩
  by_cases hUle : U ≤ (2 ^ (t + 2)) ^ 3
  · exact hcross U (Finset.mem_Icc.mpr ⟨hU, hUle⟩)
  · rw [not_le] at hUle
    have h0 := hcross (2 ^ (t + 2)) (Finset.mem_Icc.mpr ⟨hU₀pos, Nat.le_self_pow (by norm_num) _⟩)
    have hX3 : X ^ 3 ≤ C t X * (2 ^ (t + 2)) ^ 3 := le_trans (Nat.le_mul_of_pos_left _ (C_two_pow_pos t)) h0
    calc C t U * X ^ 3 ≤ U ^ 2 * X ^ 3 := Nat.mul_le_mul_right _ (C_le_sq t U)
      _ ≤ U ^ 2 * (C t X * (2 ^ (t + 2)) ^ 3) := Nat.mul_le_mul_left _ hX3
      _ = C t X * (U ^ 2 * (2 ^ (t + 2)) ^ 3) := by ring
      _ ≤ C t X * (U ^ 2 * U) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hUle.le)
      _ = C t X * U ^ 3 := by ring

lemma IsPeak.le {t X : ℕ} (h : IsPeak t X) (U : ℕ) : C t U * X ^ 3 ≤ C t X * U ^ 3 := by
  rcases Nat.eq_zero_or_pos U with rfl | hU
  · rw [C_zero]; simp
  · exact h.2 U hU

lemma IsPeak.C_pos {t X : ℕ} (h : IsPeak t X) : 0 < C t X := by
  have h0 := h.2 (2 ^ (t + 2)) (by positivity)
  by_contra hc
  have hc0 : C t X = 0 := by omega
  rw [hc0, zero_mul] at h0
  have : 0 < C t (2 ^ (t + 2)) * X ^ 3 := Nat.mul_pos (C_two_pow_pos t) (pow_pos h.1 3)
  omega

lemma IsPeak.three_le {t X : ℕ} (h : IsPeak t X) : 3 ≤ X := by
  by_contra hlt
  have h0 : C t X = 0 := C_eq_zero_of_le_two t (by omega)
  have := h.C_pos
  omega

/-- The two normalized terms of the lower bound: a numerical bound with the weights `1` and `17 / 260`. -/
lemma ratio_bound {X : ℕ} (hX : 3 ≤ X) :
    692 / 250 * (((X / 2 : ℕ) : ℝ) ^ 3 + 17 / 260 * (Z X : ℝ) ^ 3) < 0.980055 ^ 2 * (X : ℝ) ^ 3 := by
  have hZ : (Z X : ℝ) * 500 ≤ 501 * (Y X : ℝ) := by
    have : Z X * 500 ≤ 501 * Y X := by unfold Z; exact Nat.div_mul_le_self _ _
    exact_mod_cast this
  rcases Nat.even_or_odd' X with ⟨k, rfl | rfl⟩
  · -- X = 2k
    have hk : 2 ≤ k := by omega
    have hkpos : (0 : ℝ) < (k : ℝ) ^ 3 := by positivity
    have hhalf : (2 * k) / 2 = k := by omega
    have hY : Y (2 * k) = 3 * k := by unfold Y; omega
    rw [hY] at hZ
    push_cast at hZ
    have hz : (Z (2 * k) : ℝ) ≤ 1503 / 500 * (k : ℝ) := by linarith
    have hz3 : (Z (2 * k) : ℝ) ^ 3 ≤ (1503 / 500) ^ 3 * (k : ℝ) ^ 3 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hz 3
    rw [hhalf]
    push_cast
    have hkey : (692 / 250 : ℝ) * (1 + 17 / 260 * (1503 / 500) ^ 3) < 0.980055 ^ 2 * 8 := by norm_num
    calc 692 / 250 * ((k : ℝ) ^ 3 + 17 / 260 * (Z (2 * k) : ℝ) ^ 3)
        ≤ 692 / 250 * ((k : ℝ) ^ 3 + 17 / 260 * ((1503 / 500) ^ 3 * (k : ℝ) ^ 3)) := by gcongr
      _ = 692 / 250 * (1 + 17 / 260 * (1503 / 500) ^ 3) * (k : ℝ) ^ 3 := by ring
      _ < 0.980055 ^ 2 * 8 * (k : ℝ) ^ 3 := by gcongr
      _ = 0.980055 ^ 2 * (2 * (k : ℝ)) ^ 3 := by ring
  · -- X = 2k + 1
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    have hhalf : (2 * (j + 1) + 1) / 2 = j + 1 := by omega
    have hY : Y (2 * (j + 1) + 1) = 3 * j + 5 := by unfold Y; omega
    rw [hY] at hZ
    push_cast at hZ
    have hz : (Z (2 * (j + 1) + 1) : ℝ) ≤ 501 / 500 * (3 * (j : ℝ) + 5) := by linarith
    have hz3 : (Z (2 * (j + 1) + 1) : ℝ) ^ 3 ≤ (501 / 500 * (3 * (j : ℝ) + 5)) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hz 3
    rw [hhalf]
    push_cast
    nlinarith [hj, sq_nonneg (j : ℝ), pow_nonneg hj 3, hz3]

/-- **Theorem 2.1, the consequence.** At a cutoff, `A ≤ 0.017 √C` (that is `A² ≤ 0.000289 C`) implies
`R > 0.0009 C`. -/
theorem R_gt_of_arrivals_le {t X : ℕ} (hX : IsPeak t X)
    (hA : 1000000 * arrivals t X ^ 2 ≤ 289 * C t X) : 9 / 10000 * (C t X : ℝ) < R t X := by
  by_contra hR
  rw [not_lt] at hR
  have hmain := sqrt_C_sub_arrivals_sq_le t X
  have hc : (0 : ℝ) < C t X := by exact_mod_cast hX.C_pos
  have hA' : (1000000 : ℝ) * (arrivals t X : ℝ) ^ 2 ≤ 289 * (C t X : ℝ) := by exact_mod_cast hA
  have hR0 : 0 ≤ R t X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hP1 : (C t (X / 2) : ℝ) * (X : ℝ) ^ 3 ≤ (C t X : ℝ) * ((X / 2 : ℕ) : ℝ) ^ 3 := by
    exact_mod_cast hX.le (X / 2)
  have hP2 : (C t (Z X) : ℝ) * (X : ℝ) ^ 3 ≤ (C t X : ℝ) * (Z X : ℝ) ^ 3 := by
    exact_mod_cast hX.le (Z X)
  have hs := Real.sqrt_nonneg (C t X : ℝ)
  have hs2 := Real.sq_sqrt hc.le
  have hu1 := Real.sqrt_nonneg (C t (X / 2) : ℝ)
  have hu1sq := Real.sq_sqrt (Nat.cast_nonneg (C t (X / 2)) : (0 : ℝ) ≤ (C t (X / 2) : ℝ))
  have hu2 := Real.sqrt_nonneg (C t (Z X) : ℝ)
  have hu2sq := Real.sq_sqrt (Nat.cast_nonneg (C t (Z X)) : (0 : ℝ) ≤ (C t (Z X) : ℝ))
  have hw := Real.sqrt_nonneg (R t X)
  have hwsq := Real.sq_sqrt hR0
  have hv : 0.999855 * √(C t X : ℝ) ≤ √((C t X : ℝ) - (arrivals t X : ℝ) ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hw' : √(R t X) ≤ 0.03 * √(C t X : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith
  have hsum : 0.980055 * √(C t X : ℝ) ≤ √(C t (X / 2) : ℝ) + 17 / 50 * √(C t (Z X) : ℝ) := by linarith
  have hsq : 0.980055 ^ 2 * (C t X : ℝ) ≤ 692 / 250 * ((C t (X / 2) : ℝ) + 17 / 260 * (C t (Z X) : ℝ)) := by
    have h1 : (0.980055 * √(C t X : ℝ)) ^ 2 ≤ (√(C t (X / 2) : ℝ) + 17 / 50 * √(C t (Z X) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsum 2
    nlinarith [sq_nonneg (26 / 5 * √(C t (X / 2) : ℝ) - √(C t (Z X) : ℝ))]
  have hratio := ratio_bound hX.three_le
  have hXpos : (0 : ℝ) < (X : ℝ) ^ 3 := by
    have : (0 : ℝ) < X := by exact_mod_cast hX.1
    positivity
  -- multiply `hsq` by `X ^ 3` and use the two cutoff inequalities
  have h1 : 0.980055 ^ 2 * (C t X : ℝ) * (X : ℝ) ^ 3
      ≤ (C t X : ℝ) * (692 / 250 * (((X / 2 : ℕ) : ℝ) ^ 3 + 17 / 260 * (Z X : ℝ) ^ 3)) := by
    nlinarith
  have h2 : (C t X : ℝ) * (692 / 250 * (((X / 2 : ℕ) : ℝ) ^ 3 + 17 / 260 * (Z X : ℝ) ^ 3))
      < (C t X : ℝ) * (0.980055 ^ 2 * (X : ℝ) ^ 3) := mul_lt_mul_of_pos_left hratio hc
  linarith

/-! ## The sufficient condition for convergence -/

open Classical in
/-- The least positive integer maximizing `C(U) / U ^ 3`: the cutoff `X` of the paper at deadline `t`. -/
noncomputable def peak (t : ℕ) : ℕ := Nat.find (exists_isPeak t)

open Classical in
lemma isPeak_peak (t : ℕ) : IsPeak t (peak t) := Nat.find_spec (exists_isPeak t)

open Classical in
/-- `peak t` is the least cutoff. -/
lemma peak_le {t X : ℕ} (h : IsPeak t X) : peak t ≤ X := Nat.find_min' (exists_isPeak t) h

/-- `IsPeak t X` says that `C(U) / U ^ 3` is largest at `U = X` among the positive integers. -/
lemma isPeak_iff (t X : ℕ) :
    IsPeak t X ↔ 0 < X ∧ ∀ U, 0 < U → (C t U : ℚ) / (U : ℚ) ^ 3 ≤ (C t X : ℚ) / (X : ℚ) ^ 3 := by
  unfold IsPeak
  refine and_congr_right fun hX => forall_congr' fun U => imp_congr_right fun hU => ?_
  have hUq : (0 : ℚ) < (U : ℚ) ^ 3 := by positivity
  have hXq : (0 : ℚ) < (X : ℚ) ^ 3 := by positivity
  rw [div_le_div_iff₀ hUq hXq]
  exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩

lemma T_of_even {z : ℕ} (h : z % 2 = 0) : T z = z / 2 := by unfold T; rw [if_pos h]

lemma T_of_odd {z : ℕ} (h : z % 2 = 1) : T z = 3 * z + 1 := by unfold T; rw [if_neg (by omega)]

lemma T₁_of_even {z : ℕ} (h : z % 2 = 0) : T₁ z = z / 2 := by unfold T₁; rw [if_pos h]

lemma T₁_of_odd {z : ℕ} (h : z % 2 = 1) : T₁ z = (3 * z + 1) / 2 := by unfold T₁; rw [if_neg (by omega)]

/-- Every iterate of the shortcut map is an iterate of the Collatz map. -/
lemma exists_T_iterate (k v : ℕ) : ∃ j, T^[j] v = T₁^[k] v := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨j, hj⟩ := ih
    rw [Function.iterate_succ_apply']
    rcases Nat.mod_two_eq_zero_or_one (T₁^[k] v) with h0 | h1
    · refine ⟨j + 1, ?_⟩
      rw [Function.iterate_succ_apply', hj, T_of_even h0, T₁_of_even h0]
    · refine ⟨j + 2, ?_⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hj, T_of_odd h1,
        T_of_even (by omega), T₁_of_odd h1]

lemma exists_forall_iterate_ne_four (v : ℕ) : ∃ t₀, ∀ t, t₀ ≤ t → T₁^[t] v ≠ 4 := by
  by_cases h : ∃ s, T₁^[s] v ≤ 2
  · obtain ⟨s, hs⟩ := h
    refine ⟨s, fun t ht => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [add_comm, Function.iterate_add_apply]
    have := T₁_iterate_le_two hs d
    omega
  · rw [not_exists] at h
    refine ⟨0, fun t _ h4 => ?_⟩
    apply h (t + 1)
    rw [Function.iterate_succ_apply', h4]
    decide

/-- Arrivals among the starting integers up to a fixed bound stop. -/
lemma exists_forall_le_iterate_ne_four (B : ℕ) :
    ∃ t₀, ∀ t, t₀ ≤ t → ∀ v, v ≤ B → T₁^[t] v ≠ 4 := by
  induction B with
  | zero =>
    obtain ⟨t₀, h⟩ := exists_forall_iterate_ne_four 0
    exact ⟨t₀, fun t ht v hv => by rw [Nat.le_zero.mp hv]; exact h t ht⟩
  | succ B ih =>
    obtain ⟨t₁, h₁⟩ := ih
    obtain ⟨t₂, h₂⟩ := exists_forall_iterate_ne_four (B + 1)
    refine ⟨max t₁ t₂, fun t ht v hv => ?_⟩
    rcases Nat.lt_or_ge v (B + 1) with hlt | hge
    · exact h₁ t (le_trans (le_max_left _ _) ht) v (by omega)
    · have hvB : v = B + 1 := by omega
      rw [hvB]
      exact h₂ t (le_trans (le_max_right _ _) ht)

/-- **Corollary 2.2 (a sufficient condition for convergence).** If `R ≤ 0.0009 C` at arbitrarily large deadlines,
with `C` and `R` computed at the cutoff of the same deadline, the Collatz conjecture holds. -/
theorem conjecture_of_R_le
    (h : ∀ t₀, ∃ t, t₀ ≤ t ∧ R t (peak t) ≤ 9 / 10000 * (C t (peak t) : ℝ)) : Conjecture := by
  intro m hm
  by_contra hnot
  have h1 : ∀ k, T₁^[k] m ≠ 1 := by
    intro k hk
    obtain ⟨j, hj⟩ := exists_T_iterate k m
    exact hnot ⟨j, hj.trans hk⟩
  have hmarked : ∀ t, Marked t m := by
    intro t
    unfold Marked
    have hpos := T₁_iterate_pos hm t
    have h1t := h1 t
    have h2 : T₁^[t] m ≠ 2 := by
      intro h2
      apply h1 (t + 1)
      rw [Function.iterate_succ_apply', h2]
      decide
    omega
  have hpeak : ∀ t, peak t ≤ m ^ 3 := by
    intro t
    have hP := isPeak_peak t
    have hmm : m ∈ markedUpTo t m := mem_markedUpTo.mpr ⟨⟨hm, le_rfl⟩, hmarked t⟩
    have hCm : 0 < C t m := pairsOn_pos _ hmm
    have hle := hP.2 m hm
    have hsq := C_le_sq t (peak t)
    have hX3 : peak t ^ 3 ≤ peak t ^ 2 * m ^ 3 :=
      calc peak t ^ 3 ≤ C t m * peak t ^ 3 := Nat.le_mul_of_pos_left _ hCm
        _ ≤ C t (peak t) * m ^ 3 := hle
        _ ≤ peak t ^ 2 * m ^ 3 := Nat.mul_le_mul_right _ hsq
    have hmul : peak t ^ 2 * peak t ≤ peak t ^ 2 * m ^ 3 :=
      calc peak t ^ 2 * peak t = peak t ^ 3 := by ring
        _ ≤ peak t ^ 2 * m ^ 3 := hX3
    exact Nat.le_of_mul_le_mul_left hmul (pow_pos hP.1 2)
  obtain ⟨t₀, ht₀⟩ := exists_forall_le_iterate_ne_four (m ^ 3)
  obtain ⟨t, htt, hR⟩ := h t₀
  have hA0 : arrivals t (peak t) = 0 := by
    unfold arrivals
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v hv
    exact ht₀ t htt v ((Finset.mem_Icc.mp hv).2.trans (hpeak t))
  have hgt := R_gt_of_arrivals_le (isPeak_peak t) (by rw [hA0]; simp)
  linarith

/-! ## Theorem 2.1 as displayed in the paper -/

lemma sqrt_max_zero (x : ℝ) : √(max x 0) = √x := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos h]

lemma sqrt_pow_three {x : ℝ} (hx : 0 ≤ x) : √(x ^ 3) = √x ^ 3 := by
  have h : x ^ 3 = (√x ^ 3) ^ 2 := by
    have := Real.sq_sqrt hx
    calc x ^ 3 = (√x ^ 2) ^ 3 := by rw [this]
      _ = (√x ^ 3) ^ 2 := by ring
  rw [h, Real.sqrt_sq (by positivity)]

lemma sqrt_pow_three_eq_rpow {x : ℝ} (hx : 0 ≤ x) : √(x ^ 3) = x ^ (3 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- The comparison used for odd `X`: the two normalized terms are largest at `u = 1 / X = 0`. -/
lemma odd_case_bound {p p₀ σ σ₀ : ℝ} (hp : 0 ≤ p) (hp₀ : 0 ≤ p₀) (hσ : 0 ≤ σ) (hσ₀ : 0 ≤ σ₀)
    (hδ : 0 ≤ p₀ ^ 2 - p ^ 2) (h2 : σ ^ 2 - σ₀ ^ 2 = 501 / 500 * (p₀ ^ 2 - p ^ 2))
    (h3 : 17 / 50 * (501 / 500) * σ ≤ p) :
    p ^ 3 + 17 / 50 * σ ^ 3 ≤ p₀ ^ 3 + 17 / 50 * σ₀ ^ 3 := by
  have hA : 3 / 2 * p * (p₀ ^ 2 - p ^ 2) ≤ p₀ ^ 3 - p ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg (p₀ - p)) (by positivity : (0 : ℝ) ≤ p₀ + p / 2)]
  have hB : σ ^ 3 - σ₀ ^ 3 ≤ 3 / 2 * σ * (σ ^ 2 - σ₀ ^ 2) := by
    nlinarith [mul_nonneg (sq_nonneg (σ₀ - σ)) (by positivity : (0 : ℝ) ≤ σ₀ + σ / 2)]
  have hC : 3 / 2 * (p₀ ^ 2 - p ^ 2) * (17 / 50 * (501 / 500) * σ) ≤ 3 / 2 * (p₀ ^ 2 - p ^ 2) * p :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  rw [h2] at hB
  nlinarith

/-- The two normalized terms of the lower bound are at most `2^(-3/2) + q (3c/2)^(3/2)`. -/
lemma normalized_terms_le {X : ℕ} (hX : 3 ≤ X) :
    √((((X / 2 : ℕ) : ℝ) / (X : ℝ)) ^ 3) + 17 / 50 * √(((Z X : ℝ) / (X : ℝ)) ^ 3)
      ≤ √((1 / 2 : ℝ) ^ 3) + 17 / 50 * √((1503 / 1000 : ℝ) ^ 3) := by
  have hZ : (Z X : ℝ) * 500 ≤ 501 * (Y X : ℝ) := by
    have : Z X * 500 ≤ 501 * Y X := by unfold Z; exact Nat.div_mul_le_self _ _
    exact_mod_cast this
  rcases Nat.even_or_odd' X with ⟨k, rfl | rfl⟩
  · -- `X = 2k`: the first term is exactly `(1/2)^(3/2)` and `Z / X ≤ 1503 / 1000`
    have hk : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hhalf : (2 * k) / 2 = k := by omega
    have hY : Y (2 * k) = 3 * k := by unfold Y; omega
    rw [hY] at hZ
    push_cast at hZ
    have ha : (((2 * k / 2 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)) = 1 / 2 := by
      rw [hhalf]; push_cast; field_simp
    have hb0 : 0 ≤ (Z (2 * k) : ℝ) / ((2 * k : ℕ) : ℝ) := by positivity
    have hb : (Z (2 * k) : ℝ) / ((2 * k : ℕ) : ℝ) ≤ 1503 / 1000 := by
      push_cast
      rw [div_le_iff₀ (by positivity)]
      linarith
    rw [ha]
    have := Real.sqrt_le_sqrt (pow_le_pow_left₀ hb0 hb 3)
    linarith
  · -- `X = 2k + 1` with `k = j + 1`
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    have hd : (0 : ℝ) < 2 * (j : ℝ) + 3 := by positivity
    have hhalf : (2 * (j + 1) + 1) / 2 = j + 1 := by omega
    have hY : Y (2 * (j + 1) + 1) = 3 * j + 5 := by unfold Y; omega
    rw [hY] at hZ
    push_cast at hZ
    have hXr : ((2 * (j + 1) + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 3 := by push_cast; ring
    rw [hhalf, hXr]
    push_cast
    -- the four square roots
    have ha0 : (0 : ℝ) ≤ ((j : ℝ) + 1) / (2 * (j : ℝ) + 3) := by positivity
    have hb'0 : (0 : ℝ) ≤ 501 / 500 * (3 * (j : ℝ) + 5) / (2 * (j : ℝ) + 3) := by positivity
    have hb0 : (0 : ℝ) ≤ (Z (2 * (j + 1) + 1) : ℝ) / (2 * (j : ℝ) + 3) := by positivity
    have hbb' : (Z (2 * (j + 1) + 1) : ℝ) / (2 * (j : ℝ) + 3)
        ≤ 501 / 500 * (3 * (j : ℝ) + 5) / (2 * (j : ℝ) + 3) := by
      apply div_le_div_of_nonneg_right _ hd.le
      linarith
    have hmono : √(((Z (2 * (j + 1) + 1) : ℝ) / (2 * (j : ℝ) + 3)) ^ 3)
        ≤ √((501 / 500 * (3 * (j : ℝ) + 5) / (2 * (j : ℝ) + 3)) ^ 3) :=
      Real.sqrt_le_sqrt (pow_le_pow_left₀ hb0 hbb' 3)
    rw [sqrt_pow_three ha0, sqrt_pow_three (by norm_num : (0 : ℝ) ≤ 1 / 2),
      sqrt_pow_three (by norm_num : (0 : ℝ) ≤ 1503 / 1000)]
    rw [sqrt_pow_three hb'0] at hmono
    have hp2 := Real.sq_sqrt ha0
    have hp02 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hσ2 := Real.sq_sqrt hb'0
    have hσ02 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1503 / 1000)
    have hδeq : (1 / 2 : ℝ) - ((j : ℝ) + 1) / (2 * (j : ℝ) + 3) = 1 / (2 * (2 * (j : ℝ) + 3)) := by
      field_simp; ring
    have hσeq : 501 / 500 * (3 * (j : ℝ) + 5) / (2 * (j : ℝ) + 3) - 1503 / 1000
        = 501 / 500 * (1 / (2 * (2 * (j : ℝ) + 3))) := by
      field_simp; ring
    have key := odd_case_bound (p := √(((j : ℝ) + 1) / (2 * (j : ℝ) + 3))) (p₀ := √(1 / 2 : ℝ))
      (σ := √(501 / 500 * (3 * (j : ℝ) + 5) / (2 * (j : ℝ) + 3))) (σ₀ := √(1503 / 1000 : ℝ))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (by rw [hp2, hp02, hδeq]; positivity)
      (by rw [hp2, hp02, hσ2, hσ02, hδeq, hσeq])
      (by
        apply Real.le_sqrt_of_sq_le
        rw [mul_pow, hσ2]
        rw [← sub_nonneg]
        have : ((j : ℝ) + 1) / (2 * (j : ℝ) + 3)
            - (17 / 50 * (501 / 500)) ^ 2 * (501 / 500 * (3 * (j : ℝ) + 5) / (2 * (j : ℝ) + 3))
            = (((j : ℝ) + 1) - (17 / 50 * (501 / 500)) ^ 2 * (501 / 500 * (3 * (j : ℝ) + 5)))
              / (2 * (j : ℝ) + 3) := by
          field_simp
        rw [this]
        apply div_nonneg _ hd.le
        nlinarith)
    linarith

/-- **Theorem 2.1 (lower bound with arrivals)**, as displayed in the paper: at a cutoff,
`√((1 - A²/C)⁺) ≤ 2^(-3/2) + q (3c/2)^(3/2) + (1 - q) √(R/C)` with `q = 17/50` and `c = 501/500`. -/
theorem lower_bound_with_arrivals {t X : ℕ} (hX : IsPeak t X) :
    √(max (1 - (arrivals t X : ℝ) ^ 2 / (C t X : ℝ)) 0)
      ≤ (2 : ℝ) ^ (-(3 / 2 : ℝ)) + 17 / 50 * (3 * (501 / 500) / 2 : ℝ) ^ (3 / 2 : ℝ)
        + 33 / 50 * √(R t X / (C t X : ℝ)) := by
  have hc : (0 : ℝ) < C t X := by exact_mod_cast hX.C_pos
  have hs : 0 < √(C t X : ℝ) := Real.sqrt_pos.mpr hc
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX.1
  have hmain := sqrt_C_sub_arrivals_sq_le t X
  -- the left side
  have hL : √(max (1 - (arrivals t X : ℝ) ^ 2 / (C t X : ℝ)) 0)
      = √((C t X : ℝ) - (arrivals t X : ℝ) ^ 2) / √(C t X : ℝ) := by
    rw [sqrt_max_zero, ← Real.sqrt_div' _ hc.le]
    congr 1
    field_simp
  -- the three terms on the right, divided by `√C`
  have hP1 : (C t (X / 2) : ℝ) * (X : ℝ) ^ 3 ≤ (C t X : ℝ) * ((X / 2 : ℕ) : ℝ) ^ 3 := by
    exact_mod_cast hX.le (X / 2)
  have hP2 : (C t (Z X) : ℝ) * (X : ℝ) ^ 3 ≤ (C t X : ℝ) * (Z X : ℝ) ^ 3 := by
    exact_mod_cast hX.le (Z X)
  have h1 : √(C t (X / 2) : ℝ) / √(C t X : ℝ) ≤ √((((X / 2 : ℕ) : ℝ) / (X : ℝ)) ^ 3) := by
    rw [← Real.sqrt_div' _ hc.le]
    apply Real.sqrt_le_sqrt
    rw [div_pow, div_le_div_iff₀ hc (by positivity)]
    linarith
  have h2 : √(C t (Z X) : ℝ) / √(C t X : ℝ) ≤ √(((Z X : ℝ) / (X : ℝ)) ^ 3) := by
    rw [← Real.sqrt_div' _ hc.le]
    apply Real.sqrt_le_sqrt
    rw [div_pow, div_le_div_iff₀ hc (by positivity)]
    linarith
  have h3 : √(R t X) / √(C t X : ℝ) = √(R t X / (C t X : ℝ)) := (Real.sqrt_div' _ hc.le).symm
  have hterms := normalized_terms_le hX.three_le
  -- the constants
  have hc1 : √((1 / 2 : ℝ) ^ 3) = (2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [sqrt_pow_three_eq_rpow (by norm_num), Real.rpow_neg (by norm_num), one_div,
      Real.inv_rpow (by norm_num)]
  have hc2 : √((1503 / 1000 : ℝ) ^ 3) = (3 * (501 / 500) / 2 : ℝ) ^ (3 / 2 : ℝ) := by
    rw [sqrt_pow_three_eq_rpow (by norm_num)]
    norm_num
  rw [hL, ← hc1, ← hc2, ← h3]
  have hdiv : √((C t X : ℝ) - (arrivals t X : ℝ) ^ 2) / √(C t X : ℝ)
      ≤ (√(C t (X / 2) : ℝ) + 17 / 50 * √(C t (Z X) : ℝ) + 33 / 50 * √(R t X)) / √(C t X : ℝ) :=
    div_le_div_of_nonneg_right hmain hs.le
  have hsplit : (√(C t (X / 2) : ℝ) + 17 / 50 * √(C t (Z X) : ℝ) + 33 / 50 * √(R t X)) / √(C t X : ℝ)
      = √(C t (X / 2) : ℝ) / √(C t X : ℝ) + 17 / 50 * (√(C t (Z X) : ℝ) / √(C t X : ℝ))
        + 33 / 50 * (√(R t X) / √(C t X : ℝ)) := by ring
  rw [hsplit] at hdiv
  linarith

/-! ## The weights on individual starting integers

The paper defines `R` through weights `f` on the favorable starting integers. This section defines them and
proves that the pair sum of the paper equals `R` as defined above. -/

/-- The group of the label `i` at time `k`: all starting integers at most `Z` with that label, marked or not. -/
def group (X k : ℕ) (i : ℕ × ℕ) : Finset ℕ := {v ∈ Finset.Icc 1 (Z X) | label k v = i}

/-- The quota `ω(B) = (|G ∩ B| - q |B|)⁺ / (1 - q)` of a set of starting integers, where
`G = {v ≤ Y : v ≡ 2 (mod 3)}` and `q = 17 / 50`. -/
noncomputable def quota (X : ℕ) (B : Finset ℕ) : ℝ :=
  max ((#{v ∈ B | v ≤ Y X ∧ v % 3 = 2} : ℝ) - 17 / 50 * #B) 0 / (33 / 50)

/-- The factor `γ(B)` for the group `B` of the label `i` at time `k + 1`: its quota divided by the sum of the
quotas of the groups at time `k` contained in it, and `1` when that sum vanishes. -/
noncomputable def gamma (X k : ℕ) (i : ℕ × ℕ) : ℝ :=
  if ∑ j ∈ (group X (k + 1) i).image (label k), quota X (group X k j) = 0 then 1
  else quota X (group X (k + 1) i) / ∑ j ∈ (group X (k + 1) i).image (label k), quota X (group X k j)

/-- The weights `f_k` of the paper: `f_0` is the indicator of `G` and `f_k(v) = f_{k-1}(v) γ(B_k(v))`. -/
noncomputable def weight (X : ℕ) : ℕ → ℕ → ℝ
  | 0, v => if v ≤ Y X ∧ v % 3 = 2 then 1 else 0
  | k + 1, v => weight X k v * gamma X k (label (k + 1) v)

lemma quota_nonneg (X : ℕ) (B : Finset ℕ) : 0 ≤ quota X B :=
  div_nonneg (le_max_right _ _) (by norm_num)

lemma gamma_nonneg (X k : ℕ) (i : ℕ × ℕ) : 0 ≤ gamma X k i := by
  unfold gamma
  split_ifs
  · exact zero_le_one
  · exact div_nonneg (quota_nonneg _ _) (Finset.sum_nonneg fun j _ => quota_nonneg _ _)

lemma weight_nonneg (X k v : ℕ) : 0 ≤ weight X k v := by
  induction k with
  | zero =>
    show 0 ≤ (if v ≤ Y X ∧ v % 3 = 2 then (1 : ℝ) else 0)
    split_ifs <;> norm_num
  | succ k ih => exact mul_nonneg ih (gamma_nonneg _ _ _)

/-- The weights vanish outside `G`. -/
lemma weight_eq_zero {X v : ℕ} (h : ¬(v ≤ Y X ∧ v % 3 = 2)) (k : ℕ) : weight X k v = 0 := by
  induction k with
  | zero =>
    show (if v ≤ Y X ∧ v % 3 = 2 then (1 : ℝ) else 0) = 0
    rw [if_neg h]
  | succ k ih =>
    show weight X k v * gamma X k (label (k + 1) v) = 0
    rw [ih, zero_mul]

/-- Equal labels stay equal. -/
lemma label_succ_eq {k x y : ℕ} (h : label k x = label k y) : label (k + 1) x = label (k + 1) y := by
  unfold label at h ⊢
  rw [Prod.mk.injEq] at h ⊢
  obtain ⟨hv, hc⟩ := h
  refine ⟨by rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hv], ?_⟩
  show oddCount k x + T₁^[k] x % 2 = oddCount k y + T₁^[k] y % 2
  rw [hv, hc]

/-- The members of a group at time `k + 1` with a given earlier label form a whole group at time `k`. -/
lemma filter_group_succ {X k : ℕ} {i j : ℕ × ℕ} (hj : j ∈ (group X (k + 1) i).image (label k)) :
    ({v ∈ group X (k + 1) i | label k v = j} : Finset ℕ) = group X k j := by
  obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨_, hv₀i⟩ := Finset.mem_filter.mp hv₀
  ext v
  unfold group
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨hvZ, _⟩, hvj⟩
    exact ⟨hvZ, hvj⟩
  · rintro ⟨hvZ, hvj⟩
    exact ⟨⟨hvZ, (label_succ_eq hvj).trans hv₀i⟩, hvj⟩

/-- Subadditivity of the positive part: the quota of a set is at most the sum of the quotas of its parts. -/
lemma quota_le_sum_fibers {α : Type*} [DecidableEq α] (X : ℕ) (ℓ : ℕ → α) (B : Finset ℕ) :
    quota X B ≤ ∑ j ∈ B.image ℓ, quota X {v ∈ B | ℓ v = j} := by
  unfold quota
  have hB : (#B : ℝ) = ∑ j ∈ B.image ℓ, (#{v ∈ B | ℓ v = j} : ℝ) := by
    rw [Finset.card_eq_sum_card_image ℓ B]
    push_cast
    rfl
  have hG : (#{v ∈ B | v ≤ Y X ∧ v % 3 = 2} : ℝ)
      = ∑ j ∈ B.image ℓ, (#{v ∈ ({v ∈ B | ℓ v = j} : Finset ℕ) | v ≤ Y X ∧ v % 3 = 2} : ℝ) := by
    have hmaps : ((({v ∈ B | v ≤ Y X ∧ v % 3 = 2} : Finset ℕ)) : Set ℕ).MapsTo ℓ (B.image ℓ) := by
      intro v hv
      exact Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨v, (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).1, rfl⟩)
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.filter_comm]
  rw [hB, hG, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  apply max_le
  · exact Finset.sum_le_sum fun j _ => le_max_left _ _
  · exact Finset.sum_nonneg fun j _ => le_max_right _ _

/-- The quota of a group is at most the sum of the quotas of the earlier groups it contains. -/
lemma quota_group_succ_le (X k : ℕ) (i : ℕ × ℕ) :
    quota X (group X (k + 1) i) ≤ ∑ j ∈ (group X (k + 1) i).image (label k), quota X (group X k j) := by
  have hle := quota_le_sum_fibers X (label k) (group X (k + 1) i)
  have heq : ∑ j ∈ (group X (k + 1) i).image (label k), quota X {v ∈ group X (k + 1) i | label k v = j}
      = ∑ j ∈ (group X (k + 1) i).image (label k), quota X (group X k j) :=
    Finset.sum_congr rfl fun j hj => by rw [filter_group_succ hj]
  rw [heq] at hle
  exact hle

/-- `0 ≤ γ(B) ≤ 1`. -/
lemma gamma_le_one (X k : ℕ) (i : ℕ × ℕ) : gamma X k i ≤ 1 := by
  unfold gamma
  split_ifs with hD
  · exact le_refl 1
  · have hpos : 0 < ∑ j ∈ (group X (k + 1) i).image (label k), quota X (group X k j) :=
      lt_of_le_of_ne (Finset.sum_nonneg fun j _ => quota_nonneg _ _) (Ne.symm hD)
    rw [div_le_one hpos]
    exact quota_group_succ_le X k i

/-- The weight of a starting integer never increases. -/
lemma weight_succ_le (X k v : ℕ) : weight X (k + 1) v ≤ weight X k v := by
  show weight X k v * gamma X k (label (k + 1) v) ≤ weight X k v
  exact mul_le_of_le_one_right (weight_nonneg X k v) (gamma_le_one _ _ _)

lemma weight_antitone (X v : ℕ) {k t : ℕ} (h : k ≤ t) : weight X t v ≤ weight X k v := by
  induction t, h using Nat.le_induction with
  | base => exact le_refl _
  | succ t _ ih => exact (weight_succ_le X t v).trans ih

/-- **The weights on a group add up to its quota**, at every time. -/
theorem sum_weight_group (X k : ℕ) (i : ℕ × ℕ) :
    ∑ v ∈ group X k i, weight X k v = quota X (group X k i) := by
  induction k generalizing i with
  | zero =>
    have hw : ∀ v, weight X 0 v = if v ≤ Y X ∧ v % 3 = 2 then (1 : ℝ) else 0 := fun v => rfl
    simp_rw [hw]
    rw [Finset.sum_boole]
    unfold quota
    have hone : #(group X 0 i) ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hab : label 0 a = label 0 b := ha'.trans hb'.symm
      exact congrArg Prod.fst hab
    have hle : #{v ∈ group X 0 i | v ≤ Y X ∧ v % 3 = 2} ≤ #(group X 0 i) := Finset.card_filter_le _ _
    generalize #(group X 0 i) = b at hone hle
    generalize #{v ∈ group X 0 i | v ≤ Y X ∧ v % 3 = 2} = g at hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hone with rfl | rfl
    · have hg : g = 0 := by omega
      subst hg
      norm_num
    · rcases (by omega : g = 0 ∨ g = 1) with rfl | rfl
      · norm_num
      · norm_num
  | succ k ih =>
    have hlab : ∀ v ∈ group X (k + 1) i, weight X (k + 1) v = weight X k v * gamma X k i := by
      intro v hv
      show weight X k v * gamma X k (label (k + 1) v) = weight X k v * gamma X k i
      rw [(Finset.mem_filter.mp hv).2]
    rw [Finset.sum_congr rfl hlab, ← Finset.sum_mul]
    have hsum : ∑ v ∈ group X (k + 1) i, weight X k v
        = ∑ j ∈ (group X (k + 1) i).image (label k), quota X (group X k j) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := label k) (t := (group X (k + 1) i).image (label k))
        (fun v hv => Finset.mem_image_of_mem _ hv)]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [filter_group_succ hj, ih j]
    rw [hsum]
    unfold gamma
    split_ifs with hD
    · rw [hD, zero_mul]
      have hle := quota_group_succ_le X k i
      rw [hD] at hle
      exact le_antisymm (quota_nonneg _ _) hle
    · rw [mul_div_cancel₀ _ hD]

/-- The weights at a later time on an earlier group add up to at most its quota. -/
theorem sum_weight_group_le (X : ℕ) {k t : ℕ} (h : k ≤ t) (i : ℕ × ℕ) :
    ∑ v ∈ group X k i, weight X t v ≤ quota X (group X k i) :=
  (Finset.sum_le_sum fun v _ => weight_antitone X v h).trans (sum_weight_group X k i).le

/-- The pair sum of the paper: `∑ f(x) f(y)` over the pairs of favorable marked starting integers with the same
label at the deadline and a positive product. -/
noncomputable def pairWeight (t X : ℕ) : ℝ :=
  ∑ p ∈ {p ∈ favorable t X ×ˢ favorable t X |
      label t p.1 = label t p.2 ∧ 0 < weight X t p.1 * weight X t p.2},
    weight X t p.1 * weight X t p.2

/-- On a label that carries a favorable starting integer, the weights add up to `r`. -/
lemma sum_weight_favorable {t X : ℕ} {i : ℕ × ℕ} (hi : i ∈ (favorable t X).image (label t)) :
    ∑ v ∈ {v ∈ favorable t X | label t v = i}, weight X t v = r t X i := by
  obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨hv₀m, _⟩ := Finset.mem_filter.mp hv₀
  have hmark₀ : Marked t v₀ := (mem_markedUpTo.mp hv₀m).2
  have hmarked : ∀ v, label t v = label t v₀ → Marked t v := by
    intro v hv
    have : T₁^[t] v = T₁^[t] v₀ := congrArg Prod.fst hv
    unfold Marked at hmark₀ ⊢
    rw [this]; exact hmark₀
  -- the favorable members with this label are the members of the group that lie in `G`
  have hset : ({v ∈ favorable t X | label t v = label t v₀} : Finset ℕ)
      = {v ∈ group X t (label t v₀) | v ≤ Y X ∧ v % 3 = 2} := by
    ext v
    unfold favorable group
    simp only [Finset.mem_filter, mem_markedUpTo, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨⟨h1, hY⟩, _⟩, h3⟩, hl⟩
      exact ⟨⟨⟨h1, hY.trans (Y_le_Z X)⟩, hl⟩, hY, h3⟩
    · rintro ⟨⟨⟨h1, _⟩, hl⟩, hY, h3⟩
      exact ⟨⟨⟨⟨h1, hY⟩, hmarked v hl⟩, h3⟩, hl⟩
  -- all members of the group are marked
  have hcard : #(group X t (label t v₀)) = cntOn (label t) (markedUpTo t (Z X)) (label t v₀) := by
    unfold cntOn
    congr 1
    ext v
    unfold group
    simp only [Finset.mem_filter, mem_markedUpTo, Finset.mem_Icc]
    constructor
    · rintro ⟨h, hl⟩
      exact ⟨⟨h, hmarked v hl⟩, hl⟩
    · rintro ⟨⟨h, _⟩, hl⟩
      exact ⟨h, hl⟩
  have hquota : quota X (group X t (label t v₀)) = r t X (label t v₀) := by
    unfold quota r
    rw [← hset, hcard]
    rfl
  rw [hset, Finset.sum_filter_of_ne (fun v _ hne => by
    by_contra hG
    exact hne (weight_eq_zero hG t)), sum_weight_group, hquota]

/-- **The pair sum of the paper equals `R`.** -/
theorem pairWeight_eq_R (t X : ℕ) : pairWeight t X = R t X := by
  unfold pairWeight R
  -- drop the condition on the sign: the other terms vanish
  have hdrop : ∑ p ∈ {p ∈ favorable t X ×ˢ favorable t X |
        label t p.1 = label t p.2 ∧ 0 < weight X t p.1 * weight X t p.2}, weight X t p.1 * weight X t p.2
      = ∑ p ∈ {p ∈ favorable t X ×ˢ favorable t X | label t p.1 = label t p.2},
          weight X t p.1 * weight X t p.2 := by
    apply Finset.sum_subset
    · intro p hp
      obtain ⟨hm, hl, _⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hm, hl⟩
    · intro p hp hnot
      obtain ⟨hm, hl⟩ := Finset.mem_filter.mp hp
      have h0 : 0 ≤ weight X t p.1 * weight X t p.2 := mul_nonneg (weight_nonneg _ _ _) (weight_nonneg _ _ _)
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hm, hl, lt_of_le_of_ne h0 (Ne.symm hne)⟩)
  rw [hdrop]
  -- split the pairs by their common label
  have hmaps : ∀ p ∈ ({p ∈ favorable t X ×ˢ favorable t X | label t p.1 = label t p.2} : Finset (ℕ × ℕ)),
      label t p.1 ∈ (favorable t X).image (label t) := by
    intro p hp
    exact Finset.mem_image_of_mem _ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => label t p.1) hmaps]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hfib : ({p ∈ ({p ∈ favorable t X ×ˢ favorable t X | label t p.1 = label t p.2} : Finset (ℕ × ℕ)) |
        label t p.1 = i} : Finset (ℕ × ℕ))
      = ({v ∈ favorable t X | label t v = i} : Finset ℕ)
        ×ˢ ({v ∈ favorable t X | label t v = i} : Finset ℕ) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨hx, hy⟩, hxy⟩, hxi⟩
      exact ⟨⟨hx, hxi⟩, hy, hxy.symm.trans hxi⟩
    · rintro ⟨⟨hx, hxi⟩, hy, hyi⟩
      exact ⟨⟨⟨hx, hy⟩, hxi.trans hyi.symm⟩, hxi⟩
  rw [hfib, Finset.sum_product, ← Finset.sum_mul_sum, sum_weight_favorable hi, sq]

/-- **Theorem 2.1 with `R` written as the pair sum of the paper.** -/
theorem lower_bound_with_arrivals' {t X : ℕ} (hX : IsPeak t X) :
    √(max (1 - (arrivals t X : ℝ) ^ 2 / (C t X : ℝ)) 0)
      ≤ (2 : ℝ) ^ (-(3 / 2 : ℝ)) + 17 / 50 * (3 * (501 / 500) / 2 : ℝ) ^ (3 / 2 : ℝ)
        + 33 / 50 * √(pairWeight t X / (C t X : ℝ)) := by
  rw [pairWeight_eq_R]
  exact lower_bound_with_arrivals hX

/-- **Corollary 2.2 with `R` written as the pair sum of the paper.** If `∑ f(x) f(y) ≤ 0.0009 C` at arbitrarily
large deadlines, the Collatz conjecture holds. -/
theorem conjecture_of_pairWeight_le
    (h : ∀ t₀, ∃ t, t₀ ≤ t ∧ pairWeight t (peak t) ≤ 9 / 10000 * (C t (peak t) : ℝ)) : Conjecture :=
  conjecture_of_R_le fun t₀ => by
    obtain ⟨t, ht, hR⟩ := h t₀
    exact ⟨t, ht, by rw [← pairWeight_eq_R]; exact hR⟩

end SynchronizedPairs
end Collatz
