import Collatz.SynchronizedPairs
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Copies of a prescribed group among synchronized pairs

Two starting integers are synchronized at time `t` when the shortcut map `T₁` gives them the same state and the
same number of odd steps, that is, the same `label t`. For a label `(v, r)` at time `h`, the complete group
`P_h(v, r)` is the set of positive starts with that label (`completeGroup`).

This file proves Theorem 1.1 of the article "Counting synchronized pairs in Collatz inverse trees", with
Lemmas 2.1 and 2.2 and identity (1.1).

Fix a nonempty group `P_h(v, r)` and put `m = 3 ^ (r + 1)`. Count the complete groups `P_h(y, r)` with
`y > 0`, `y ≡ v (mod m)`, contained in `[1, N]`, whose state at time `t` exceeds two (`copies`). Each of them
is a translate of `P_h(v, r)` (`completeGroup_add`). With `R_λ` the number of these copies that have label `λ`
at time `t`, and with `σ(0) = 4`, `σ(1) = 3`, `σ(r) = 2` for `r ≥ 2` (`delay`), the theorem says that for
`L = h + σ(r)`, every `t ≥ L` and every `N ≥ 2 ^ t`,

  `C_t(N) ≤ 2 m 2 ^ L A · ∑_λ R_λ ^ 2`,

where `C_t(N)` counts the ordered pairs of starts in `[1, N]` with the same label at time `t` and `A` is any
bound for the number of positive starts that reach a given state in `L` steps (`prescribed_copies`). The
article takes for `A` the largest such number `A_L^*` (`predMax`, `prescribed_copies_predMax`).

Main statements.

* `prescribed_copies`, `prescribed_copies_predMax`: the inequality of Theorem 1.1.
* `copies_nonempty` and `delay_sharp`: at the delay `σ(r)` at least one copy is counted, and for every `r`
  some nonempty group has no counted copy one step earlier. So `σ(r)` is the smallest delay that works for
  all groups with `r` odd steps.
* `completeGroup_add`, `card_completeGroup_of_modEq`, `label_translate_iff`, `add_mod_three`: Lemma 2.1. The
  counted groups are translates of `P_h(v, r)`, of the same size, with the same partitions by earlier
  labels and the same residues modulo three.
* `card_preimages_le_U`, `U_sq_le`, `predMax_le_U`: Lemma 2.2. At most `U_n` positive starts reach one state
  in `n` steps, and `U_n ≤ 2 · 2 ^ (n / 2)`. `prescribed_copies_U` is Theorem 1.1 with this explicit constant.
* `mem_copies`: the counted copies, described without the bound used in the definition.
* `pairsOn_union_copies`: identity (1.1). The starts in the union of the counted copies contribute exactly
  `|P| ^ 2 · ∑_λ R_λ ^ 2` ordered pairs with equal labels at time `t`. `prescribed_copies_union` is
  Theorem 1.1 in these terms: a fraction of at least `|P| ^ 2 / (2 m 2 ^ L A)` of all pairs.

The proof follows the article: formula (2.2) for translation by a multiple of a power of two (`translate`),
the block structure of the labels (`block_bound`, `same_block`), inequality (2.3) (`pairsOn_label_Icc_le`),
inequality (2.4) (`pairsOn_label_add_le`), and the placement of one copy for each block and each offset
(`yOf`), with the ranges of the table in the proof (`lo`, `len`, `Good`).
-/

open Finset

namespace Collatz
namespace PrescribedCopies

open SynchronizedPairs

/-! ## Iterating the shortcut map -/

lemma T₁_iterate_add (a b v : ℕ) : T₁^[a + b] v = T₁^[b] (T₁^[a] v) := by
  rw [Nat.add_comm, Function.iterate_add_apply]

lemma oddCount_add (a b v : ℕ) :
    oddCount (a + b) v = oddCount a v + oddCount b (T₁^[a] v) := by
  induction b with
  | zero => simp [oddCount]
  | succ b ih =>
    have h1 : oddCount (a + (b + 1)) v = oddCount (a + b) v + T₁^[a + b] v % 2 := rfl
    have h2 : oddCount (b + 1) (T₁^[a] v) = oddCount b (T₁^[a] v) + T₁^[b] (T₁^[a] v) % 2 := rfl
    rw [h1, h2, ih, T₁_iterate_add]
    ring

lemma oddCount_le (k v : ℕ) : oddCount k v ≤ k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    have h1 : oddCount (k + 1) v = oddCount k v + T₁^[k] v % 2 := rfl
    have h2 := Nat.mod_lt (T₁^[k] v) (by norm_num : 0 < 2)
    omega

/-- The label at a later time is determined by the label at an earlier time. -/
lemma label_add_eq {a x y : ℕ} (b : ℕ) (h : label a x = label a y) :
    label (a + b) x = label (a + b) y := by
  unfold label at h ⊢
  rw [Prod.mk.injEq] at h ⊢
  obtain ⟨hv, hc⟩ := h
  exact ⟨by rw [T₁_iterate_add, T₁_iterate_add, hv], by rw [oddCount_add, oddCount_add, hv, hc]⟩

lemma T₁_le_two_mul (z : ℕ) : T₁ z ≤ 2 * z := by
  unfold T₁; split_ifs <;> omega

lemma half_le_T₁ (z : ℕ) : (z + 1) / 2 ≤ T₁ z := by
  unfold T₁; split_ifs <;> omega

/-- `3 ^ J_k(x) · x ≤ 2 ^ k · T^k x`: this is the inequality `x ≤ Q_k(x) T^k x` of formula (2.1). -/
lemma three_pow_mul_le (k x : ℕ) : 3 ^ oddCount k x * x ≤ 2 ^ k * T₁^[k] x := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    have h1 : oddCount (k + 1) x = oddCount k x + T₁^[k] x % 2 := rfl
    rw [h1, Function.iterate_succ_apply']
    rcases Nat.mod_two_eq_zero_or_one (T₁^[k] x) with h0 | h0
    · have e3 : oddCount k x + T₁^[k] x % 2 = oddCount k x := by omega
      rw [e3, T₁_of_even h0]
      have h2 : 2 * (T₁^[k] x / 2) = T₁^[k] x := by omega
      calc 3 ^ oddCount k x * x ≤ 2 ^ k * T₁^[k] x := ih
        _ = 2 ^ (k + 1) * (T₁^[k] x / 2) := by rw [pow_succ, Nat.mul_assoc, h2]
    · rw [h0, T₁_of_odd h0]
      have h3 : 2 * ((3 * T₁^[k] x + 1) / 2) = 3 * T₁^[k] x + 1 := by omega
      calc 3 ^ (oddCount k x + 1) * x = 3 * (3 ^ oddCount k x * x) := by ring
        _ ≤ 3 * (2 ^ k * T₁^[k] x) := Nat.mul_le_mul_left 3 ih
        _ ≤ 2 ^ k * (3 * T₁^[k] x + 1) := by nlinarith [Nat.zero_le (2 ^ k)]
        _ = 2 ^ (k + 1) * ((3 * T₁^[k] x + 1) / 2) := by rw [pow_succ, Nat.mul_assoc, h3]

lemma le_two_pow_mul (k x : ℕ) : x ≤ 2 ^ k * T₁^[k] x :=
  calc x = 1 * x := (Nat.one_mul x).symm
    _ ≤ 3 ^ oddCount k x * x := Nat.mul_le_mul_right x (Nat.one_le_pow _ _ (by norm_num))
    _ ≤ 2 ^ k * T₁^[k] x := three_pow_mul_le k x

lemma T₁_add_two_mul (a e : ℕ) :
    T₁ (a + 2 * e) = T₁ a + (if a % 2 = 0 then e else 3 * e) := by
  unfold T₁
  have hpar : (a + 2 * e) % 2 = a % 2 := by omega
  rw [hpar]
  split_ifs with h <;> omega

lemma two_pow_sub_eq {d i : ℕ} (hi : i + 1 ≤ d) : 2 ^ (d - i) = 2 * 2 ^ (d - (i + 1)) := by
  have h : d - i = (d - (i + 1)) + 1 := by omega
  rw [h, pow_succ]
  ring

/-- Formula (2.2): adding a multiple of `2 ^ d` to the start leaves the odd count at each time `i ≤ d`
unchanged and shifts the state by `2 ^ (d - i) · 3 ^ J_i · b`. -/
lemma translate (d w b : ℕ) : ∀ i, i ≤ d →
    T₁^[i] (w + 2 ^ d * b) = T₁^[i] w + 2 ^ (d - i) * 3 ^ oddCount i w * b ∧
      oddCount i (w + 2 ^ d * b) = oddCount i w := by
  intro i
  induction i with
  | zero => intro _; simp [oddCount]
  | succ i ih =>
    intro hi
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hstate : T₁^[i] (w + 2 ^ d * b)
        = T₁^[i] w + 2 * (2 ^ (d - (i + 1)) * 3 ^ oddCount i w * b) := by
      rw [h1, two_pow_sub_eq hi]; ring
    have hpar : T₁^[i] (w + 2 ^ d * b) % 2 = T₁^[i] w % 2 := by rw [hstate]; omega
    have e1 : oddCount (i + 1) (w + 2 ^ d * b)
        = oddCount i (w + 2 ^ d * b) + T₁^[i] (w + 2 ^ d * b) % 2 := rfl
    have e2 : oddCount (i + 1) w = oddCount i w + T₁^[i] w % 2 := rfl
    refine ⟨?_, by rw [e1, e2, h2, hpar]⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstate, T₁_add_two_mul]
    rcases Nat.mod_two_eq_zero_or_one (T₁^[i] w) with h0 | h0
    · have e3 : oddCount (i + 1) w = oddCount i w := by omega
      rw [if_pos h0, e3]
    · have hne : ¬ (T₁^[i] w % 2 = 0) := by omega
      have e3 : oddCount (i + 1) w = oddCount i w + 1 := by omega
      rw [if_neg hne, e3, pow_succ]; ring

/-- On the first block of length `2 ^ d` the state at time `i ≤ d` is at most `2 ^ (d - i) · 3 ^ J_i`. -/
lemma block_bound {d u : ℕ} (hu : u ≤ 2 ^ d) : ∀ i, i ≤ d →
    T₁^[i] u ≤ 2 ^ (d - i) * 3 ^ oddCount i u := by
  intro i
  induction i with
  | zero => intro _; simpa [oddCount] using hu
  | succ i ih =>
    intro hi
    have h := ih (by omega)
    rw [two_pow_sub_eq hi, Nat.mul_assoc] at h
    have e2 : oddCount (i + 1) u = oddCount i u + T₁^[i] u % 2 := rfl
    rw [Function.iterate_succ_apply']
    rcases Nat.mod_two_eq_zero_or_one (T₁^[i] u) with h0 | h0
    · have e3 : oddCount (i + 1) u = oddCount i u := by omega
      rw [T₁_of_even h0, e3]
      omega
    · have e3 : oddCount (i + 1) u = oddCount i u + 1 := by omega
      rw [T₁_of_odd h0, e3, pow_succ]
      have key : (3 * T₁^[i] u + 1) / 2 ≤ 3 * (2 ^ (d - (i + 1)) * 3 ^ oddCount i u) := by omega
      calc (3 * T₁^[i] u + 1) / 2 ≤ 3 * (2 ^ (d - (i + 1)) * 3 ^ oddCount i u) := key
        _ = 2 ^ (d - (i + 1)) * (3 ^ oddCount i u * 3) := by ring

/-- The state and the odd count at time `d` of a start `u + 2 ^ d · b` with `1 ≤ u ≤ 2 ^ d`. For a given odd
count `J` the states of the block with index `b` lie in `(3 ^ J · b, 3 ^ J · (b + 1)]`. -/
lemma block_state {d u : ℕ} (b : ℕ) (hu1 : 1 ≤ u) (hu : u ≤ 2 ^ d) :
    T₁^[d] (u + 2 ^ d * b) = T₁^[d] u + 3 ^ oddCount d u * b ∧
      oddCount d (u + 2 ^ d * b) = oddCount d u ∧ 1 ≤ T₁^[d] u ∧ T₁^[d] u ≤ 3 ^ oddCount d u := by
  obtain ⟨h1, h2⟩ := translate d u b d le_rfl
  have h3 := block_bound hu d le_rfl
  rw [Nat.sub_self, pow_zero, Nat.one_mul] at h1 h3
  exact ⟨h1, h2, T₁_iterate_pos hu1 d, h3⟩

/-- Every positive integer is `u + 2 ^ d · c` with `1 ≤ u ≤ 2 ^ d`, where `c = (x - 1) / 2 ^ d`. -/
lemma block_decomp (d x : ℕ) (hx : 1 ≤ x) :
    1 ≤ x - 2 ^ d * ((x - 1) / 2 ^ d) ∧ x - 2 ^ d * ((x - 1) / 2 ^ d) ≤ 2 ^ d ∧
      x = (x - 2 ^ d * ((x - 1) / 2 ^ d)) + 2 ^ d * ((x - 1) / 2 ^ d) := by
  have hD : 0 < 2 ^ d := by positivity
  have h1 := Nat.div_add_mod (x - 1) (2 ^ d)
  have h2 := Nat.mod_lt (x - 1) hD
  generalize (x - 1) % 2 ^ d = R at h1 h2
  generalize 2 ^ d * ((x - 1) / 2 ^ d) = P at h1 ⊢
  generalize 2 ^ d = D at h2 ⊢
  omega

lemma eq_of_add_mul_eq {P a a' c c' : ℕ} (ha : 1 ≤ a) (ha' : 1 ≤ a') (hP : a ≤ P) (hP' : a' ≤ P)
    (h : a + P * c = a' + P * c') : c = c' ∧ a = a' := by
  rcases Nat.lt_trichotomy c c' with hlt | heq | hgt
  · exfalso
    have h2 : P * (c + 1) ≤ P * c' := Nat.mul_le_mul_left P hlt
    rw [Nat.mul_add, Nat.mul_one] at h2
    omega
  · subst heq
    exact ⟨rfl, by omega⟩
  · exfalso
    have h2 : P * (c' + 1) ≤ P * c := Nat.mul_le_mul_left P hgt
    rw [Nat.mul_add, Nat.mul_one] at h2
    omega

/-- Starts with the same label at time `d` lie in the same block of length `2 ^ d`, and their offsets in the
block have the same label. -/
lemma same_block {d x x' : ℕ} (hx : 1 ≤ x) (hx' : 1 ≤ x') (h : label d x = label d x') :
    (x - 1) / 2 ^ d = (x' - 1) / 2 ^ d ∧
      label d (x - 2 ^ d * ((x - 1) / 2 ^ d)) = label d (x' - 2 ^ d * ((x' - 1) / 2 ^ d)) := by
  obtain ⟨hu1, hu2, hxu⟩ := block_decomp d x hx
  obtain ⟨hu1', hu2', hxu'⟩ := block_decomp d x' hx'
  generalize (x - 1) / 2 ^ d = c at *
  generalize (x' - 1) / 2 ^ d = c' at *
  generalize x - 2 ^ d * c = u at *
  generalize x' - 2 ^ d * c' = u' at *
  obtain ⟨s1, s2, s3, s4⟩ := block_state c hu1 hu2
  obtain ⟨s1', s2', s3', s4'⟩ := block_state c' hu1' hu2'
  unfold label at h ⊢
  rw [Prod.mk.injEq] at h ⊢
  obtain ⟨hv, hc⟩ := h
  rw [hxu, hxu', s2, s2'] at hc
  rw [hxu, hxu', s1, s1', ← hc] at hv
  rw [← hc] at s4'
  obtain ⟨e1, e2⟩ := eq_of_add_mul_eq s3 s3' s4 s4' hv
  exact ⟨e1, e2, hc⟩

/-- Translation by a multiple of `2 ^ d` preserves equality and inequality of labels at every time `i ≤ d`. -/
lemma label_translate_iff {d i x x' : ℕ} (c : ℕ) (hi : i ≤ d) :
    label i (x + 2 ^ d * c) = label i (x' + 2 ^ d * c) ↔ label i x = label i x' := by
  obtain ⟨h1, h2⟩ := translate d x c i hi
  obtain ⟨h1', h2'⟩ := translate d x' c i hi
  unfold label
  rw [Prod.mk.injEq, Prod.mk.injEq, h1, h1', h2, h2']
  constructor
  · rintro ⟨hv, hc⟩
    rw [hc] at hv
    exact ⟨Nat.add_right_cancel hv, hc⟩
  · rintro ⟨hv, hc⟩
    rw [hv, hc]
    exact ⟨rfl, rfl⟩

/-! ## Counting pairs -/

section Counting
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- A map of starts that is injective on `s`, lands in `s'` and sends equal `ℓ`-labels to equal `ℓ'`-labels
does not decrease the pair count. -/
lemma pairsOn_le_pairsOn_of_map (ℓ : ℕ → α) (ℓ' : ℕ → β) (φ : ℕ → ℕ) {s s' : Finset ℕ}
    (hmap : ∀ x ∈ s, φ x ∈ s') (hinj : ∀ x ∈ s, ∀ y ∈ s, φ x = φ y → x = y)
    (hlab : ∀ x ∈ s, ∀ y ∈ s, ℓ x = ℓ y → ℓ' (φ x) = ℓ' (φ y)) :
    pairsOn ℓ s ≤ pairsOn ℓ' s' := by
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

/-- If a second coordinate `g` takes at most `m` values on each label class, then refining the labels by `g`
loses at most the factor `m` in the pair count (Cauchy–Schwarz on each class). -/
lemma pairsOn_le_mul_pairsOn_prod (ℓ : ℕ → α) (g : ℕ → β) (s : Finset ℕ) (m : ℕ)
    (hm : ∀ i, #(({x ∈ s | ℓ x = i} : Finset ℕ).image g) ≤ m) :
    pairsOn ℓ s ≤ m * pairsOn (fun x => (ℓ x, g x)) s := by
  have e1 : pairsOn ℓ s = ∑ i ∈ s.image ℓ, cntOn ℓ s i ^ 2 :=
    pairsOn_eq_sum ℓ s _ (subset_refl _)
  have hsub : s.image (fun x => (ℓ x, g x)) ⊆ s.image ℓ ×ˢ s.image g := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem ℓ hx, Finset.mem_image_of_mem g hx⟩
  have e2 : pairsOn (fun x => (ℓ x, g x)) s
      = ∑ i ∈ s.image ℓ, ∑ j ∈ s.image g, cntOn (fun x => (ℓ x, g x)) s (i, j) ^ 2 := by
    rw [pairsOn_eq_sum (fun x => (ℓ x, g x)) s _ hsub, Finset.sum_product]
  rw [e1, e2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hJ : ({x ∈ s | ℓ x = i} : Finset ℕ).image g ⊆ s.image g :=
    Finset.image_subset_image (Finset.filter_subset _ _)
  have hmaps : (({x ∈ s | ℓ x = i} : Finset ℕ) : Set ℕ).MapsTo g
      (({x ∈ s | ℓ x = i} : Finset ℕ).image g) := by
    intro x hx
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem g (Finset.mem_coe.mp hx))
  have hsplit : cntOn ℓ s i
      = ∑ j ∈ ({x ∈ s | ℓ x = i} : Finset ℕ).image g, cntOn (fun x => (ℓ x, g x)) s (i, j) := by
    unfold cntOn
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    ext x
    simp only [Finset.mem_filter, Prod.mk.injEq]
    tauto
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (({x ∈ s | ℓ x = i} : Finset ℕ).image g)
    (fun _ => (1 : ℕ)) (fun j => cntOn (fun x => (ℓ x, g x)) s (i, j))
  simp only [one_mul, one_pow, Finset.sum_const, smul_eq_mul, mul_one] at hcs
  calc cntOn ℓ s i ^ 2
      = (∑ j ∈ ({x ∈ s | ℓ x = i} : Finset ℕ).image g, cntOn (fun x => (ℓ x, g x)) s (i, j)) ^ 2 := by
        rw [hsplit]
    _ ≤ #(({x ∈ s | ℓ x = i} : Finset ℕ).image g)
          * ∑ j ∈ ({x ∈ s | ℓ x = i} : Finset ℕ).image g, cntOn (fun x => (ℓ x, g x)) s (i, j) ^ 2 :=
        hcs
    _ ≤ m * ∑ j ∈ s.image g, cntOn (fun x => (ℓ x, g x)) s (i, j) ^ 2 :=
        Nat.mul_le_mul (hm i) (Finset.sum_le_sum_of_subset hJ)

end Counting

/-- The positive starts whose state after `L` steps is `z`. -/
def preimages (L z : ℕ) : Finset ℕ := {x ∈ Finset.Icc 1 (2 ^ L * z) | T₁^[L] x = z}

lemma mem_preimages {L z x : ℕ} : x ∈ preimages L z ↔ 0 < x ∧ T₁^[L] x = z := by
  unfold preimages
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, _⟩, h⟩
    exact ⟨h1, h⟩
  · rintro ⟨h1, h⟩
    exact ⟨⟨h1, by rw [← h]; exact le_two_pow_mul L x⟩, h⟩

/-- Inequality (2.4): `L` further steps multiply the pair count by at most the largest number of starts that
reach one state in `L` steps. -/
lemma pairsOn_label_add_le {A : ℕ} (d L : ℕ) (hA : ∀ z, 0 < z → #(preimages L z) ≤ A)
    (s : Finset ℕ) (hs : ∀ x ∈ s, 0 < x) :
    pairsOn (label (d + L)) s ≤ A * pairsOn (label d) s := by
  calc pairsOn (label (d + L)) s
      ≤ A * pairsOn (fun x => (label (d + L) x, T₁^[d] x)) s := by
        refine pairsOn_le_mul_pairsOn_prod _ _ s A fun i => ?_
        by_cases hi : ∃ x ∈ s, label (d + L) x = i
        · obtain ⟨x0, hx0, rfl⟩ := hi
          refine le_trans (Finset.card_le_card ?_)
            (hA (T₁^[d + L] x0) (T₁_iterate_pos (hs x0 hx0) _))
          intro z hz
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨hxs, hlab⟩ := Finset.mem_filter.mp hx
          refine mem_preimages.mpr ⟨T₁_iterate_pos (hs x hxs) d, ?_⟩
          have h1 : T₁^[d + L] x = T₁^[d + L] x0 := congrArg Prod.fst hlab
          rw [← T₁_iterate_add]
          exact h1
        · have hempty : ({x ∈ s | label (d + L) x = i} : Finset ℕ) = ∅ := by
            apply Finset.filter_eq_empty_iff.mpr
            intro x hx hxi
            exact hi ⟨x, hx, hxi⟩
          rw [hempty, Finset.image_empty, Finset.card_empty]
          exact Nat.zero_le A
    _ ≤ A * pairsOn (label d) s := by
        refine Nat.mul_le_mul_left A
          (pairsOn_le_pairsOn_of_map _ _ id (fun x hx => hx) (fun _ _ _ _ h => h) ?_)
        intro x _ y _ hxy
        simp only [Prod.mk.injEq] at hxy
        obtain ⟨hlab, hst⟩ := hxy
        have hc : oddCount (d + L) x = oddCount (d + L) y := congrArg Prod.snd hlab
        rw [oddCount_add, oddCount_add, hst] at hc
        show label d x = label d y
        unfold label
        rw [Prod.mk.injEq]
        exact ⟨hst, Nat.add_right_cancel hc⟩

/-- Inequality (2.3): the pair count on `[1, N]` is at most the number of blocks of length `2 ^ d` that meet
`[1, N]` times the pair count on the first block. -/
lemma pairsOn_label_Icc_le (d N : ℕ) :
    pairsOn (label d) (Finset.Icc 1 N)
      ≤ (N / 2 ^ d + 1) * pairsOn (label d) (Finset.Icc 1 (2 ^ d)) := by
  unfold pairsOn
  rw [← Finset.card_range (N / 2 ^ d + 1), ← Finset.card_product]
  refine Finset.card_le_card_of_injOn
    (fun p => ((p.1 - 1) / 2 ^ d,
      (p.1 - 2 ^ d * ((p.1 - 1) / 2 ^ d), p.2 - 2 ^ d * ((p.2 - 1) / 2 ^ d)))) ?_ ?_
  · intro p hp
    obtain ⟨hmem, hlab⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hmem
    rw [Finset.mem_Icc] at hp1 hp2
    obtain ⟨hc, hl⟩ := same_block hp1.1 hp2.1 hlab
    obtain ⟨a1, a2, _⟩ := block_decomp d p.1 hp1.1
    obtain ⟨b1, b2, _⟩ := block_decomp d p.2 hp2.1
    refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨a1, a2⟩, Finset.mem_Icc.mpr ⟨b1, b2⟩⟩, hl⟩⟩)
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  · intro p hp q hq hpq
    obtain ⟨hmem, hlab⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hmem
    obtain ⟨hmemq, hlabq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hmemq
    rw [Finset.mem_Icc] at hp1 hp2 hq1 hq2
    obtain ⟨hc, _⟩ := same_block hp1.1 hp2.1 hlab
    obtain ⟨hcq, _⟩ := same_block hq1.1 hq2.1 hlabq
    obtain ⟨_, _, e1⟩ := block_decomp d p.1 hp1.1
    obtain ⟨_, _, e2⟩ := block_decomp d p.2 hp2.1
    obtain ⟨_, _, f1⟩ := block_decomp d q.1 hq1.1
    obtain ⟨_, _, f2⟩ := block_decomp d q.2 hq2.1
    simp only [Prod.mk.injEq] at hpq
    obtain ⟨g0, g1, g2⟩ := hpq
    have g0' : (p.2 - 1) / 2 ^ d = (q.2 - 1) / 2 ^ d := by rw [← hc, ← hcq, g0]
    refine Prod.ext ?_ ?_
    · rw [e1, f1, g1, g0]
    · rw [e2, f2, g2, g0']

/-! ## Complete groups and their copies -/

/-- The complete group `P_h(v, r)`: the positive starts with label `(v, r)` at time `h`. -/
def completeGroup (h v r : ℕ) : Finset ℕ := {x ∈ Finset.Icc 1 (2 ^ h * v) | label h x = (v, r)}

lemma mem_completeGroup {h v r x : ℕ} : x ∈ completeGroup h v r ↔ 0 < x ∧ label h x = (v, r) := by
  unfold completeGroup
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, _⟩, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hv : T₁^[h] x = v := congrArg Prod.fst h2
    exact ⟨⟨h1, by rw [← hv]; exact le_two_pow_mul h x⟩, h2⟩

/-- The delay `σ(r)`: four, three or two steps for zero, one or at least two odd steps. -/
def delay : ℕ → ℕ
  | 0 => 4
  | 1 => 3
  | _ + 2 => 2

/-- The label at time `t` of every member of `P_h(y, r)`. -/
def copyLabel (h r t y : ℕ) : ℕ × ℕ := (T₁^[t - h] y, r + oddCount (t - h) y)

lemma label_of_mem_completeGroup {h y r t x : ℕ} (hht : h ≤ t) (hx : x ∈ completeGroup h y r) :
    label t x = copyLabel h r t y := by
  obtain ⟨_, hl⟩ := mem_completeGroup.mp hx
  have hv : T₁^[h] x = y := congrArg Prod.fst hl
  have hc : oddCount h x = r := congrArg Prod.snd hl
  obtain ⟨e, rfl⟩ : ∃ e, t = h + e := ⟨t - h, by omega⟩
  unfold label copyLabel
  rw [Nat.add_sub_cancel_left, T₁_iterate_add, oddCount_add, hv, hc]

/-- The states `y` of the counted copies of `P_h(v, r)`: `y` is congruent to `v` modulo `3 ^ (r + 1)`, the
group `P_h(y, r)` lies in `[1, N]`, and its state at time `t` exceeds two. -/
def copies (h v r t N : ℕ) : Finset ℕ :=
  {y ∈ Finset.Icc 1 (2 ^ h * N) | y % 3 ^ (r + 1) = v % 3 ^ (r + 1) ∧
    (∀ x ∈ completeGroup h y r, x ≤ N) ∧ 2 < T₁^[t - h] y}

/-! ## The table of the proof -/

/-- The lower end of the range of `j` in the table of the proof. -/
def lo : ℕ → ℕ
  | 0 => 10
  | 1 => 6
  | _ + 2 => 8

/-- The length of the range of `j` in the table of the proof. -/
def len (r : ℕ) : ℕ := if r ≤ 1 then 2 * 3 ^ (r + 1) else 3 ^ (r + 1)

/-- Each range of the table is contained in `[0, 2 ^ σ · 3 ^ r)`. -/
lemma lo_add_len_le (r : ℕ) : lo r + len r ≤ 2 ^ delay r * 3 ^ r := by
  match r with
  | 0 => decide
  | 1 => decide
  | r + 2 =>
    have h9 : 3 ^ 2 ≤ 3 ^ (r + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hl : len (r + 2) = 3 ^ (r + 2) * 3 := by
      unfold len
      rw [if_neg (by omega), pow_succ]
    show 8 + len (r + 2) ≤ 2 ^ 2 * 3 ^ (r + 2)
    rw [hl]
    omega

/-- The conditions on the multiplier `k` of `2 ^ d` in the proof of Theorem 1.1, for the block `b` and the
offset `u`: `k` lies in the range of the table, the state `u + k · 2 ^ d` is congruent to `v`, and for
`r ≤ 1` the state reached `d` steps later is odd. -/
def Good (r d v b u k : ℕ) : Prop :=
  2 ^ delay r * 3 ^ r * b + lo r ≤ k ∧ k < 2 ^ delay r * 3 ^ r * b + lo r + len r ∧
    (u + k * 2 ^ d) % 3 ^ (r + 1) = v % 3 ^ (r + 1) ∧
    (r ≤ 1 → (T₁^[d] u + 3 ^ oddCount d u * k) % 2 = 1)

/-- Among `m` consecutive multipliers exactly one gives a prescribed residue modulo `m`, when the step `D`
is coprime to `m`. This is the existence half. -/
lemma exists_mod_window {D m : ℕ} (hc : Nat.Coprime D m) (hm : 0 < m) (u v l : ℕ) :
    ∃ k, l ≤ k ∧ k < l + m ∧ (u + k * D) % m = v % m := by
  have : NeZero m := ⟨by omega⟩
  have hD : ((D : ℕ) : ZMod m) = ((ZMod.unitOfCoprime D hc : (ZMod m)ˣ) : ZMod m) :=
    (ZMod.coe_unitOfCoprime D hc).symm
  obtain ⟨κ, hκ⟩ : ∃ κ : ZMod m, κ
      = ((v : ZMod m) - (u : ZMod m)) * (((ZMod.unitOfCoprime D hc)⁻¹ : (ZMod m)ˣ) : ZMod m) :=
    ⟨_, rfl⟩
  refine ⟨l + (κ - (l : ZMod m)).val, Nat.le_add_right _ _,
    Nat.add_lt_add_left (ZMod.val_lt _) _, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast
  rw [ZMod.natCast_zmod_val, hD]
  have h1 : (l : ZMod m) + (κ - (l : ZMod m)) = κ := by ring
  rw [h1, hκ, mul_assoc, Units.inv_mul, mul_one]
  ring

lemma three_pow_mod_two (J : ℕ) : 3 ^ J % 2 = 1 := by
  rw [Nat.pow_mod]
  norm_num

lemma three_pow_mul_mod_two (J k : ℕ) : (3 ^ J * k) % 2 = k % 2 := by
  rw [Nat.mul_mod, three_pow_mod_two, Nat.one_mul, Nat.mod_mod]

lemma exists_good (r d v b u : ℕ) : ∃ k, Good r d v b u k := by
  have hc : Nat.Coprime (2 ^ d) (3 ^ (r + 1)) := Nat.Coprime.pow _ _ (by decide)
  have hm : 0 < 3 ^ (r + 1) := by positivity
  obtain ⟨k, hk1, hk2, hk3⟩ := exists_mod_window hc hm u v (2 ^ delay r * 3 ^ r * b + lo r)
  by_cases hr : r ≤ 1
  · have hlen : len r = 2 * 3 ^ (r + 1) := by
      unfold len
      rw [if_pos hr]
    by_cases hodd : (T₁^[d] u + 3 ^ oddCount d u * k) % 2 = 1
    · exact ⟨k, hk1, by rw [hlen]; omega, hk3, fun _ => hodd⟩
    · refine ⟨k + 3 ^ (r + 1), by omega, by rw [hlen]; omega, ?_, fun _ => ?_⟩
      · rw [← hk3]
        have e : u + (k + 3 ^ (r + 1)) * 2 ^ d = u + k * 2 ^ d + 3 ^ (r + 1) * 2 ^ d := by ring
        rw [e, Nat.add_mul_mod_self_left]
      · have h1 := three_pow_mul_mod_two (oddCount d u) k
        have h2 := three_pow_mul_mod_two (oddCount d u) (k + 3 ^ (r + 1))
        have h3 := three_pow_mod_two (r + 1)
        omega
  · have hlen : len r = 3 ^ (r + 1) := by
      unfold len
      rw [if_neg hr]
    exact ⟨k, hk1, by rw [hlen]; exact hk2, hk3, fun h => absurd h hr⟩

lemma eq_of_modEq_of_lt {m k k' : ℕ} (h : k ≡ k' [MOD m]) (h1 : k < k' + m) (h2 : k' < k + m) :
    k = k' := by
  rcases Nat.le_total k k' with hle | hle
  · have hd : m ∣ k' - k := (Nat.modEq_iff_dvd' hle).mp h
    have h0 : k' - k = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega
  · have hd : m ∣ k - k' := (Nat.modEq_iff_dvd' hle).mp h.symm
    have h0 : k - k' = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega

/-- The multiplier is determined by the block, the residue of the offset modulo `3 ^ (r + 1)` and the label
of the offset at time `d`. -/
lemma good_unique {r d v b u u' k k' : ℕ} (hk : Good r d v b u k) (hk' : Good r d v b u' k')
    (hmod : u % 3 ^ (r + 1) = u' % 3 ^ (r + 1)) (hlab : label d u = label d u') : k = k' := by
  obtain ⟨a1, a2, a3, a4⟩ := hk
  obtain ⟨b1, b2, b3, b4⟩ := hk'
  have h1 : u + k * 2 ^ d ≡ u' + k' * 2 ^ d [MOD 3 ^ (r + 1)] := a3.trans b3.symm
  have h2 : k * 2 ^ d ≡ k' * 2 ^ d [MOD 3 ^ (r + 1)] := Nat.ModEq.add_left_cancel hmod h1
  have hcop : Nat.gcd (3 ^ (r + 1)) (2 ^ d) = 1 := Nat.Coprime.pow _ _ (by decide)
  have h3 : k ≡ k' [MOD 3 ^ (r + 1)] := Nat.ModEq.cancel_right_of_coprime hcop h2
  by_cases hr : r ≤ 1
  · have hlen : len r = 2 * 3 ^ (r + 1) := by
      unfold len
      rw [if_pos hr]
    rw [hlen] at a2 b2
    have hpar : k ≡ k' [MOD 2] := by
      have p1 := a4 hr
      have p2 := b4 hr
      have hv : T₁^[d] u = T₁^[d] u' := congrArg Prod.fst hlab
      have hc : oddCount d u = oddCount d u' := congrArg Prod.snd hlab
      rw [← hv, ← hc] at p2
      have q1 := three_pow_mul_mod_two (oddCount d u) k
      have q2 := three_pow_mul_mod_two (oddCount d u) k'
      show k % 2 = k' % 2
      omega
    have hc2 : Nat.Coprime 2 (3 ^ (r + 1)) := Nat.Coprime.pow_right _ (by decide)
    have h4 : k ≡ k' [MOD 2 * 3 ^ (r + 1)] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hc2).mp ⟨hpar, h3⟩
    exact eq_of_modEq_of_lt h4 (by omega) (by omega)
  · have hlen : len r = 3 ^ (r + 1) := by
      unfold len
      rw [if_neg hr]
    rw [hlen] at a2 b2
    exact eq_of_modEq_of_lt h3 (by omega) (by omega)

/-- The multiplier chosen for the block `b` and the offset `u`. -/
noncomputable def kOf (r d v b u : ℕ) : ℕ := Classical.choose (exists_good r d v b u)

lemma kOf_spec (r d v b u : ℕ) : Good r d v b u (kOf r d v b u) :=
  Classical.choose_spec (exists_good r d v b u)

/-- The state of the copy placed for the block `b` and the offset `u`. -/
noncomputable def yOf (r d v b u : ℕ) : ℕ := u + kOf r d v b u * 2 ^ d

lemma kOf_succ_le (r d v b u : ℕ) : kOf r d v b u + 1 ≤ 2 ^ delay r * 3 ^ r * (b + 1) := by
  obtain ⟨_, a2, _, _⟩ := kOf_spec r d v b u
  have h := lo_add_len_le r
  rw [Nat.mul_add, Nat.mul_one]
  omega

lemma label_yOf (r d v b u : ℕ) :
    T₁^[d] (yOf r d v b u) = T₁^[d] u + 3 ^ oddCount d u * kOf r d v b u ∧
      oddCount d (yOf r d v b u) = oddCount d u := by
  obtain ⟨h1, h2⟩ := translate d u (kOf r d v b u) d le_rfl
  rw [Nat.sub_self, pow_zero, Nat.one_mul] at h1
  unfold yOf
  rw [Nat.mul_comm (kOf r d v b u) (2 ^ d)]
  exact ⟨h1, h2⟩

lemma two_lt_iterate_four {w : ℕ} (hodd : w % 2 = 1) (hw : 11 ≤ w) : 2 < T₁^[4] w := by
  have h1 : T₁ w = (3 * w + 1) / 2 := T₁_of_odd hodd
  have h2 := half_le_T₁ (T₁ w)
  have h3 := half_le_T₁ (T₁ (T₁ w))
  have h4 := half_le_T₁ (T₁ (T₁ (T₁ w)))
  have e : T₁^[4] w = T₁ (T₁ (T₁ (T₁ w))) := rfl
  rw [e]
  omega

lemma two_lt_iterate_three {w : ℕ} (hodd : w % 2 = 1) (hw : 7 ≤ w) : 2 < T₁^[3] w := by
  have h1 : T₁ w = (3 * w + 1) / 2 := T₁_of_odd hodd
  have h2 := half_le_T₁ (T₁ w)
  have h3 := half_le_T₁ (T₁ (T₁ w))
  have e : T₁^[3] w = T₁ (T₁ (T₁ w)) := rfl
  rw [e]
  omega

lemma two_lt_iterate_two {w : ℕ} (hw : 9 ≤ w) : 2 < T₁^[2] w := by
  have h1 := half_le_T₁ w
  have h2 := half_le_T₁ (T₁ w)
  have e : T₁^[2] w = T₁ (T₁ w) := rfl
  rw [e]
  omega

/-- The state of the placed copy `d` steps later, and the lower bound that the table gives for it. -/
lemma state_yOf (r d v b : ℕ) {u : ℕ} (hu : 1 ≤ u) :
    T₁^[d] (yOf r d v b u) = T₁^[d] u + 3 ^ oddCount d u * kOf r d v b u ∧
      lo r + 1 ≤ T₁^[d] u + 3 ^ oddCount d u * kOf r d v b u := by
  obtain ⟨a1, _, _, _⟩ := kOf_spec r d v b u
  obtain ⟨hst, _⟩ := label_yOf r d v b u
  have hpos : 1 ≤ T₁^[d] u := T₁_iterate_pos hu d
  have h3 : 0 < 3 ^ oddCount d u := by positivity
  have hk : kOf r d v b u ≤ 3 ^ oddCount d u * kOf r d v b u := Nat.le_mul_of_pos_left _ h3
  exact ⟨hst, by omega⟩

/-- The state of the placed copy exceeds two after `d + σ(r)` steps. -/
lemma retained (r d v b : ℕ) {u : ℕ} (hu : 1 ≤ u) : 2 < T₁^[d + delay r] (yOf r d v b u) := by
  obtain ⟨hst, hge⟩ := state_yOf r d v b hu
  obtain ⟨_, _, _, a4⟩ := kOf_spec r d v b u
  rw [T₁_iterate_add, hst]
  rcases r with _ | _ | r
  · exact two_lt_iterate_four (a4 (by norm_num)) hge
  · exact two_lt_iterate_three (a4 (by norm_num)) hge
  · exact two_lt_iterate_two hge

/-- The placed copy is one of the counted copies. -/
lemma yOf_mem_copies {h v r t N b u : ℕ} (hr : r ≤ h) (ht : h + delay r ≤ t)
    (hb : b < N / 2 ^ t) (hu1 : 1 ≤ u) (hu : u ≤ 2 ^ (t - (h + delay r))) :
    yOf r (t - (h + delay r)) v b u ∈ copies h v r t N := by
  obtain ⟨d, hd⟩ : ∃ d, d = t - (h + delay r) := ⟨_, rfl⟩
  rw [← hd] at hu ⊢
  have htd : t = h + delay r + d := by omega
  obtain ⟨_, _, a3, _⟩ := kOf_spec r d v b u
  have hk := kOf_succ_le r d v b u
  have hN : (b + 1) * 2 ^ t ≤ N := (Nat.le_div_iff_mul_le (by positivity)).mp hb
  have hy : yOf r d v b u ≤ 2 ^ d * (2 ^ delay r * 3 ^ r * (b + 1)) := by
    unfold yOf
    calc u + kOf r d v b u * 2 ^ d ≤ 2 ^ d + kOf r d v b u * 2 ^ d := Nat.add_le_add_right hu _
      _ = 2 ^ d * (kOf r d v b u + 1) := by ring
      _ ≤ 2 ^ d * (2 ^ delay r * 3 ^ r * (b + 1)) := Nat.mul_le_mul_left _ hk
  have h2t : 2 ^ t = 2 ^ h * (2 ^ delay r * 2 ^ d) := by
    rw [htd, pow_add, pow_add]
    ring
  unfold copies
  rw [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨?_, ?_⟩, a3, ?_, ?_⟩
  · unfold yOf
    omega
  · have h3r : 3 ^ r ≤ 2 ^ h * 2 ^ h := by
      calc 3 ^ r ≤ 3 ^ h := Nat.pow_le_pow_right (by norm_num) hr
        _ ≤ 4 ^ h := Nat.pow_le_pow_left (by norm_num) h
        _ = (2 * 2) ^ h := by norm_num
        _ = 2 ^ h * 2 ^ h := mul_pow 2 2 h
    calc yOf r d v b u ≤ 2 ^ d * (2 ^ delay r * 3 ^ r * (b + 1)) := hy
      _ = 3 ^ r * (2 ^ d * 2 ^ delay r * (b + 1)) := by ring
      _ ≤ 2 ^ h * 2 ^ h * (2 ^ d * 2 ^ delay r * (b + 1)) := Nat.mul_le_mul_right _ h3r
      _ = 2 ^ h * ((b + 1) * 2 ^ t) := by rw [h2t]; ring
      _ ≤ 2 ^ h * N := Nat.mul_le_mul_left _ hN
  · intro x hx
    obtain ⟨_, hl⟩ := mem_completeGroup.mp hx
    have hv : T₁^[h] x = yOf r d v b u := congrArg Prod.fst hl
    have hc : oddCount h x = r := congrArg Prod.snd hl
    have h1 := three_pow_mul_le h x
    rw [hv, hc] at h1
    have h2 : 3 ^ r * x ≤ 3 ^ r * ((b + 1) * 2 ^ t) := by
      calc 3 ^ r * x ≤ 2 ^ h * yOf r d v b u := h1
        _ ≤ 2 ^ h * (2 ^ d * (2 ^ delay r * 3 ^ r * (b + 1))) := Nat.mul_le_mul_left _ hy
        _ = 3 ^ r * ((b + 1) * 2 ^ t) := by rw [h2t]; ring
    exact le_trans (Nat.le_of_mul_le_mul_left h2 (by positivity)) hN
  · have hth : t - h = d + delay r := by omega
    rw [hth]
    exact retained r d v b hu1

/-- Different blocks or different offsets give different copies. -/
lemma yOf_inj {r d v b b' u u' : ℕ} (hu1 : 1 ≤ u) (hu : u ≤ 2 ^ d) (hu1' : 1 ≤ u')
    (hu' : u' ≤ 2 ^ d) (h : yOf r d v b u = yOf r d v b' u') : b = b' ∧ u = u' := by
  unfold yOf at h
  rw [Nat.mul_comm (kOf r d v b u), Nat.mul_comm (kOf r d v b' u')] at h
  obtain ⟨hk, hu0⟩ := eq_of_add_mul_eq hu1 hu1' hu hu' h
  refine ⟨?_, hu0⟩
  obtain ⟨a1, _, _, _⟩ := kOf_spec r d v b u
  obtain ⟨b1, _, _, _⟩ := kOf_spec r d v b' u'
  have l1 := kOf_succ_le r d v b u
  have l2 := kOf_succ_le r d v b' u'
  rw [← hk] at b1 l2
  rcases Nat.lt_trichotomy b b' with hlt | heq | hgt
  · exfalso
    have h3 : 2 ^ delay r * 3 ^ r * (b + 1) ≤ 2 ^ delay r * 3 ^ r * b' :=
      Nat.mul_le_mul_left _ hlt
    omega
  · exact heq
  · exfalso
    have h3 : 2 ^ delay r * 3 ^ r * (b' + 1) ≤ 2 ^ delay r * 3 ^ r * b :=
      Nat.mul_le_mul_left _ hgt
    omega

/-- In one block, two offsets with the same label at time `d` and the same residue modulo `3 ^ (r + 1)` give
copies with the same label at time `t`. -/
lemma copyLabel_yOf_eq {h v r t b u u' : ℕ} (ht : h + delay r ≤ t)
    (hlab : label (t - (h + delay r)) u = label (t - (h + delay r)) u')
    (hmod : u % 3 ^ (r + 1) = u' % 3 ^ (r + 1)) :
    copyLabel h r t (yOf r (t - (h + delay r)) v b u)
      = copyLabel h r t (yOf r (t - (h + delay r)) v b u') := by
  obtain ⟨d, hd⟩ : ∃ d, d = t - (h + delay r) := ⟨_, rfl⟩
  rw [← hd] at hlab ⊢
  have hk : kOf r d v b u = kOf r d v b u' :=
    good_unique (kOf_spec r d v b u) (kOf_spec r d v b u') hmod hlab
  obtain ⟨s1, s2⟩ := label_yOf r d v b u
  obtain ⟨s1', s2'⟩ := label_yOf r d v b u'
  have hv : T₁^[d] u = T₁^[d] u' := congrArg Prod.fst hlab
  have hc : oddCount d u = oddCount d u' := congrArg Prod.snd hlab
  have hl : label d (yOf r d v b u) = label d (yOf r d v b u') := by
    unfold label
    rw [Prod.mk.injEq, s1, s1', s2, s2', hv, hc, hk]
    exact ⟨rfl, rfl⟩
  have hl2 := label_add_eq (delay r) hl
  have hth : t - h = d + delay r := by omega
  have e1 : T₁^[d + delay r] (yOf r d v b u) = T₁^[d + delay r] (yOf r d v b u') :=
    congrArg Prod.fst hl2
  have e2 : oddCount (d + delay r) (yOf r d v b u) = oddCount (d + delay r) (yOf r d v b u') :=
    congrArg Prod.snd hl2
  unfold copyLabel
  rw [hth, e1, e2]

/-- One copy for each block and each offset: for each of the `⌊N / 2 ^ t⌋` blocks, the pairs of offsets with
the same label at time `d` and the same residue modulo `3 ^ (r + 1)` give pairs of copies with the same label
at time `t`. -/
lemma mul_pairsOn_le_copies {h v r t N : ℕ} (hr : r ≤ h) (ht : h + delay r ≤ t) :
    N / 2 ^ t * pairsOn (fun u => (label (t - (h + delay r)) u, u % 3 ^ (r + 1)))
        (Finset.Icc 1 (2 ^ (t - (h + delay r))))
      ≤ pairsOn (copyLabel h r t) (copies h v r t N) := by
  unfold pairsOn
  rw [← Finset.card_range (N / 2 ^ t), ← Finset.card_product]
  refine Finset.card_le_card_of_injOn
    (fun q => (yOf r (t - (h + delay r)) v q.1 q.2.1, yOf r (t - (h + delay r)) v q.1 q.2.2))
    ?_ ?_
  · intro q hq
    obtain ⟨hb, hq2⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hq)
    obtain ⟨hmem, hlab⟩ := Finset.mem_filter.mp hq2
    obtain ⟨hu, hu'⟩ := Finset.mem_product.mp hmem
    rw [Finset.mem_Icc] at hu hu'
    simp only [Prod.mk.injEq] at hlab
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨yOf_mem_copies hr ht (Finset.mem_range.mp hb) hu.1 hu.2,
        yOf_mem_copies hr ht (Finset.mem_range.mp hb) hu'.1 hu'.2⟩, ?_⟩)
    exact copyLabel_yOf_eq ht hlab.1 hlab.2
  · intro q hq q' hq' hqq
    obtain ⟨_, hq2⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hq)
    obtain ⟨hmem, _⟩ := Finset.mem_filter.mp hq2
    obtain ⟨hu, hu'⟩ := Finset.mem_product.mp hmem
    obtain ⟨_, hq2'⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hq')
    obtain ⟨hmem', _⟩ := Finset.mem_filter.mp hq2'
    obtain ⟨hw, hw'⟩ := Finset.mem_product.mp hmem'
    rw [Finset.mem_Icc] at hu hu' hw hw'
    simp only [Prod.mk.injEq] at hqq
    obtain ⟨e1, e2⟩ := hqq
    obtain ⟨f1, f2⟩ := yOf_inj hu.1 hu.2 hw.1 hw.2 e1
    obtain ⟨_, f3⟩ := yOf_inj hu'.1 hu'.2 hw'.1 hw'.2 e2
    exact Prod.ext f1 (Prod.ext f2 f3)

/-! ## Theorem 1.1 -/

/-- **Theorem 1.1 (prescribed copies).** Let `P_h(v, r)` be nonempty, `L = h + σ(r)`, `t ≥ L` and
`N ≥ 2 ^ t`. Let `A` bound the number of positive starts that reach any one state in `L` steps. Then the
number of ordered pairs of starts in `[1, N]` with the same label at time `t` is at most
`2 · 3 ^ (r + 1) · 2 ^ L · A` times the number of ordered pairs of counted copies of `P_h(v, r)` with the
same label at time `t`. The second count is `∑_λ R_λ ^ 2` in the article. -/
theorem prescribed_copies {h v r t N A : ℕ} (hP : (completeGroup h v r).Nonempty)
    (ht : h + delay r ≤ t) (hN : 2 ^ t ≤ N)
    (hA : ∀ z, 0 < z → #(preimages (h + delay r) z) ≤ A) :
    pairsOn (label t) (Finset.Icc 1 N)
      ≤ 2 * 3 ^ (r + 1) * 2 ^ (h + delay r) * A
          * pairsOn (copyLabel h r t) (copies h v r t N) := by
  obtain ⟨x0, hx0⟩ := hP
  obtain ⟨_, hl0⟩ := mem_completeGroup.mp hx0
  have hr : r ≤ h := by
    have hc : oddCount h x0 = r := congrArg Prod.snd hl0
    rw [← hc]
    exact oddCount_le h x0
  obtain ⟨d, hd⟩ : ∃ d, d = t - (h + delay r) := ⟨_, rfl⟩
  have htd : t = d + (h + delay r) := by omega
  have hD : 0 < 2 ^ d := by positivity
  have hT : 0 < 2 ^ t := by positivity
  have hB1 : 1 ≤ N / 2 ^ t := (Nat.le_div_iff_mul_le hT).mpr (by rw [Nat.one_mul]; exact hN)
  -- inequality (2.4)
  have s1 : pairsOn (label (d + (h + delay r))) (Finset.Icc 1 N)
      ≤ A * pairsOn (label d) (Finset.Icc 1 N) :=
    pairsOn_label_add_le d (h + delay r) hA _ (fun x hx => (Finset.mem_Icc.mp hx).1)
  rw [← htd] at s1
  -- inequality (2.3)
  have s2 := pairsOn_label_Icc_le d N
  -- the number of blocks
  have hlt : N < (N / 2 ^ t + 1) * 2 ^ t := (Nat.div_lt_iff_lt_mul hT).mp (Nat.lt_succ_self _)
  have s3 : N / 2 ^ d + 1 ≤ 2 * (N / 2 ^ t) * 2 ^ (h + delay r) := by
    have h1 : N / 2 ^ d < (N / 2 ^ t + 1) * 2 ^ (h + delay r) := by
      refine (Nat.div_lt_iff_lt_mul hD).mpr ?_
      calc N < (N / 2 ^ t + 1) * 2 ^ t := hlt
        _ = (N / 2 ^ t + 1) * 2 ^ (h + delay r) * 2 ^ d := by
          have e : 2 ^ t = 2 ^ (h + delay r) * 2 ^ d := by rw [htd, pow_add]; ring
          rw [e]; ring
    have h2 : (N / 2 ^ t + 1) * 2 ^ (h + delay r) ≤ 2 * (N / 2 ^ t) * 2 ^ (h + delay r) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  -- Cauchy–Schwarz over the residues modulo `3 ^ (r + 1)`
  have s4 : pairsOn (label d) (Finset.Icc 1 (2 ^ d))
      ≤ 3 ^ (r + 1) * pairsOn (fun u => (label d u, u % 3 ^ (r + 1))) (Finset.Icc 1 (2 ^ d)) := by
    refine pairsOn_le_mul_pairsOn_prod _ _ _ _ fun i => ?_
    refine le_trans (Finset.card_le_card (t := Finset.range (3 ^ (r + 1))) ?_)
      (le_of_eq (Finset.card_range _))
    intro z hz
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))
  -- one copy for each block and each offset
  have s5 := mul_pairsOn_le_copies (v := v) (N := N) hr ht
  rw [← hd] at s5
  calc pairsOn (label t) (Finset.Icc 1 N)
      ≤ A * pairsOn (label d) (Finset.Icc 1 N) := s1
    _ ≤ A * ((N / 2 ^ d + 1) * pairsOn (label d) (Finset.Icc 1 (2 ^ d))) :=
        Nat.mul_le_mul_left _ s2
    _ ≤ A * (2 * (N / 2 ^ t) * 2 ^ (h + delay r) * pairsOn (label d) (Finset.Icc 1 (2 ^ d))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ s3)
    _ ≤ A * (2 * (N / 2 ^ t) * 2 ^ (h + delay r)
          * (3 ^ (r + 1) * pairsOn (fun u => (label d u, u % 3 ^ (r + 1))) (Finset.Icc 1 (2 ^ d)))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ s4)
    _ = 2 * 3 ^ (r + 1) * 2 ^ (h + delay r) * A
          * (N / 2 ^ t * pairsOn (fun u => (label d u, u % 3 ^ (r + 1))) (Finset.Icc 1 (2 ^ d))) := by
        ring
    _ ≤ 2 * 3 ^ (r + 1) * 2 ^ (h + delay r) * A
          * pairsOn (copyLabel h r t) (copies h v r t N) := Nat.mul_le_mul_left _ s5

/-! ## Lemma 2.1: the counted groups are translates of the prescribed group -/

/-- Translation by `2 ^ h · b` maps `P_h(v, r)` into `P_h(v + 3 ^ r · b, r)`. -/
lemma add_mem_completeGroup {h v r x : ℕ} (b : ℕ) (hx : x ∈ completeGroup h v r) :
    x + 2 ^ h * b ∈ completeGroup h (v + 3 ^ r * b) r := by
  obtain ⟨hpos, hl⟩ := mem_completeGroup.mp hx
  have hv : T₁^[h] x = v := congrArg Prod.fst hl
  have hc : oddCount h x = r := congrArg Prod.snd hl
  obtain ⟨h1, h2⟩ := translate h x b h le_rfl
  rw [Nat.sub_self, pow_zero, Nat.one_mul, hv, hc] at h1
  refine mem_completeGroup.mpr ⟨by omega, ?_⟩
  unfold label
  rw [h1, h2, hc]

/-- Every member of `P_h(v + 3 ^ r · b, r)` is a translate by `2 ^ h · b` of a member of `P_h(v, r)`, when
`v > 0`. In particular a downward translate of a positive group consists of positive integers. -/
lemma exists_of_mem_completeGroup_add {h v r b x' : ℕ} (hv : 0 < v)
    (hx' : x' ∈ completeGroup h (v + 3 ^ r * b) r) :
    ∃ x ∈ completeGroup h v r, x' = x + 2 ^ h * b := by
  obtain ⟨hpos, hl⟩ := mem_completeGroup.mp hx'
  have hst : T₁^[h] x' = v + 3 ^ r * b := congrArg Prod.fst hl
  have hc : oddCount h x' = r := congrArg Prod.snd hl
  obtain ⟨hu1, hu2, hxu⟩ := block_decomp h x' hpos
  generalize (x' - 1) / 2 ^ h = c at hu1 hu2 hxu
  generalize x' - 2 ^ h * c = u at hu1 hu2 hxu
  obtain ⟨s1, s2, _, s4⟩ := block_state c hu1 hu2
  rw [hxu, s2] at hc
  rw [hxu, s1, hc] at hst
  rw [hc] at s4
  have hcb : b ≤ c := by
    by_contra hlt
    have h2 : 3 ^ r * (c + 1) ≤ 3 ^ r * b := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, Nat.mul_one] at h2
    omega
  obtain ⟨e, rfl⟩ : ∃ e, c = b + e := ⟨c - b, by omega⟩
  refine ⟨u + 2 ^ h * e, ?_, by rw [hxu]; ring⟩
  obtain ⟨t1, t2, _, _⟩ := block_state e hu1 hu2
  refine mem_completeGroup.mpr ⟨by omega, ?_⟩
  have h3 : T₁^[h] u + 3 ^ r * e = v := by
    rw [Nat.mul_add] at hst
    omega
  unfold label
  rw [t1, t2, hc, h3]

/-- **Lemma 2.1 (translation).** For `v > 0`, translation by `2 ^ h · b` is a bijection from `P_h(v, r)` onto
`P_h(v + 3 ^ r · b, r)`. -/
theorem completeGroup_add {h v r : ℕ} (b : ℕ) (hv : 0 < v) :
    completeGroup h (v + 3 ^ r * b) r = (completeGroup h v r).image (· + 2 ^ h * b) := by
  ext x'
  rw [Finset.mem_image]
  constructor
  · intro hx'
    obtain ⟨x, hx, rfl⟩ := exists_of_mem_completeGroup_add hv hx'
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact add_mem_completeGroup b hx

theorem card_completeGroup_add {h v r : ℕ} (b : ℕ) (hv : 0 < v) :
    #(completeGroup h (v + 3 ^ r * b) r) = #(completeGroup h v r) := by
  rw [completeGroup_add b hv]
  exact Finset.card_image_of_injective _ (fun x y hxy => Nat.add_right_cancel hxy)

/-- If `3` divides `b`, translation by `2 ^ h · b` keeps the residue of each start modulo three. -/
lemma add_mod_three {b : ℕ} (x h : ℕ) (hb : 3 ∣ b) : (x + 2 ^ h * b) % 3 = x % 3 := by
  obtain ⟨c, rfl⟩ := hb
  have e : x + 2 ^ h * (3 * c) = x + 3 * (2 ^ h * c) := by ring
  rw [e, Nat.add_mul_mod_self_left]

/-- The groups `P_h(y, r)` with `y > 0` and `y ≡ v` modulo `3 ^ r` have the size of `P_h(v, r)`. -/
theorem card_completeGroup_of_modEq {h v y r : ℕ} (hv : 0 < v) (hy : 0 < y)
    (hmod : y % 3 ^ r = v % 3 ^ r) : #(completeGroup h y r) = #(completeGroup h v r) := by
  rcases Nat.le_total v y with hle | hle
  · obtain ⟨b, hb⟩ : 3 ^ r ∣ y - v := (Nat.modEq_iff_dvd' hle).mp hmod.symm
    have e : y = v + 3 ^ r * b := by omega
    rw [e]
    exact card_completeGroup_add b hv
  · obtain ⟨b, hb⟩ : 3 ^ r ∣ v - y := (Nat.modEq_iff_dvd' hle).mp hmod
    have e : v = y + 3 ^ r * b := by omega
    rw [e]
    exact (card_completeGroup_add b hy).symm

lemma pos_of_completeGroup_nonempty {h v r : ℕ} (hP : (completeGroup h v r).Nonempty) : 0 < v := by
  obtain ⟨x0, hx0⟩ := hP
  obtain ⟨hpos, hl⟩ := mem_completeGroup.mp hx0
  have e : T₁^[h] x0 = v := congrArg Prod.fst hl
  rw [← e]
  exact T₁_iterate_pos hpos h

lemma completeGroup_nonempty_of_modEq {h v y r : ℕ} (hP : (completeGroup h v r).Nonempty)
    (hy : 0 < y) (hmod : y % 3 ^ r = v % 3 ^ r) : (completeGroup h y r).Nonempty := by
  have hv := pos_of_completeGroup_nonempty hP
  rw [← Finset.card_pos, card_completeGroup_of_modEq hv hy hmod]
  exact Finset.card_pos.mpr hP

lemma mod_of_mod_succ {y v r : ℕ} (h : y % 3 ^ (r + 1) = v % 3 ^ (r + 1)) :
    y % 3 ^ r = v % 3 ^ r := by
  have hdvd : 3 ^ r ∣ 3 ^ (r + 1) := pow_dvd_pow 3 (Nat.le_succ r)
  rw [← Nat.mod_mod_of_dvd y hdvd, ← Nat.mod_mod_of_dvd v hdvd, h]

lemma T₁_iterate_le (k z : ℕ) : T₁^[k] z ≤ 2 ^ k * z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    calc T₁ (T₁^[k] z) ≤ 2 * T₁^[k] z := T₁_le_two_mul _
      _ ≤ 2 * (2 ^ k * z) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) * z := by ring

/-- The counted copies, described without the bound used in the definition: `y` is positive and congruent
to `v` modulo `3 ^ (r + 1)`, every positive start with label `(y, r)` at time `h` is at most `N`, and the
state at time `t` exceeds two. -/
theorem mem_copies {h v r t N y : ℕ} (hP : (completeGroup h v r).Nonempty) :
    y ∈ copies h v r t N ↔ 0 < y ∧ y % 3 ^ (r + 1) = v % 3 ^ (r + 1) ∧
      (∀ x, 0 < x → label h x = (y, r) → x ≤ N) ∧ 2 < T₁^[t - h] y := by
  unfold copies
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, _⟩, h2, h3, h4⟩
    exact ⟨h1, h2, fun x hx hl => h3 x (mem_completeGroup.mpr ⟨hx, hl⟩), h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨x, hx⟩ := completeGroup_nonempty_of_modEq hP h1 (mod_of_mod_succ h2)
    obtain ⟨hxpos, hxl⟩ := mem_completeGroup.mp hx
    have hxy : T₁^[h] x = y := congrArg Prod.fst hxl
    refine ⟨⟨h1, ?_⟩, h2, fun x' hx' => ?_, h4⟩
    · rw [← hxy]
      exact le_trans (T₁_iterate_le h x) (Nat.mul_le_mul_left _ (h3 x hxpos hxl))
    · obtain ⟨p, l⟩ := mem_completeGroup.mp hx'
      exact h3 x' p l

/-- Identity (1.1): the starts in the union of the counted copies contribute exactly
`|P| ^ 2 · ∑_λ R_λ ^ 2` ordered pairs with equal labels at time `t`. -/
theorem pairsOn_union_copies {h v r t N : ℕ} (hP : (completeGroup h v r).Nonempty) (hht : h ≤ t) :
    pairsOn (label t) ((copies h v r t N).biUnion fun y => completeGroup h y r)
      = #(completeGroup h v r) ^ 2 * pairsOn (copyLabel h r t) (copies h v r t N) := by
  have hv := pos_of_completeGroup_nonempty hP
  have hcard : ∀ y ∈ copies h v r t N, #(completeGroup h y r) = #(completeGroup h v r) := by
    intro y hy
    obtain ⟨hy1, hy2, _, _⟩ := (mem_copies hP).mp hy
    exact card_completeGroup_of_modEq hv hy1 (mod_of_mod_succ hy2)
  have hI : ((copies h v r t N).biUnion fun y => completeGroup h y r).image (label t)
      ⊆ (copies h v r t N).image (copyLabel h r t) := by
    intro l hl
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨y, hy, hxy⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_image.mpr ⟨y, hy, (label_of_mem_completeGroup hht hxy).symm⟩
  rw [pairsOn_eq_sum _ _ _ hI, pairsOn_eq_sum _ _ _ (subset_refl _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hset : ({x ∈ (copies h v r t N).biUnion fun y => completeGroup h y r | label t x = l}
        : Finset ℕ)
      = ({y ∈ copies h v r t N | copyLabel h r t y = l} : Finset ℕ).biUnion
          fun y => completeGroup h y r := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨y, hy, hxy⟩, hl⟩
      exact ⟨y, ⟨hy, by rw [← label_of_mem_completeGroup hht hxy, hl]⟩, hxy⟩
    · rintro ⟨y, ⟨hy, hl⟩, hxy⟩
      exact ⟨⟨y, hy, hxy⟩, by rw [label_of_mem_completeGroup hht hxy, hl]⟩
  have hcnt : cntOn (label t) ((copies h v r t N).biUnion fun y => completeGroup h y r) l
      = #(completeGroup h v r) * cntOn (copyLabel h r t) (copies h v r t N) l := by
    unfold cntOn
    rw [hset, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun y hy => hcard y (Finset.mem_filter.mp hy).1),
        Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    · intro y _ y' _ hne
      show Disjoint (completeGroup h y r) (completeGroup h y' r)
      rw [Finset.disjoint_left]
      intro x hx hx'
      have e1 : T₁^[h] x = y := congrArg Prod.fst (mem_completeGroup.mp hx).2
      have e2 : T₁^[h] x = y' := congrArg Prod.fst (mem_completeGroup.mp hx').2
      exact hne (e1.symm.trans e2)
  rw [hcnt, mul_pow]

/-- The starts in the counted copies lie in `[1, N]`. -/
lemma biUnion_copies_subset (h v r t N : ℕ) :
    ((copies h v r t N).biUnion fun y => completeGroup h y r) ⊆ Finset.Icc 1 N := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := Finset.mem_biUnion.mp hx
  unfold copies at hy
  obtain ⟨_, _, hcont, _⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_Icc.mpr ⟨(mem_completeGroup.mp hxy).1, hcont x hxy⟩

/-- **Theorem 1.1 for the starting integers themselves.** Among the ordered pairs of starts in `[1, N]` with
the same label at time `t`, those with both starts in counted copies of `P = P_h(v, r)` make up at least
the fraction `|P| ^ 2 / (2 · 3 ^ (r + 1) · 2 ^ L · A)`. -/
theorem prescribed_copies_union {h v r t N A : ℕ} (hP : (completeGroup h v r).Nonempty)
    (ht : h + delay r ≤ t) (hN : 2 ^ t ≤ N)
    (hA : ∀ z, 0 < z → #(preimages (h + delay r) z) ≤ A) :
    #(completeGroup h v r) ^ 2 * pairsOn (label t) (Finset.Icc 1 N)
      ≤ 2 * 3 ^ (r + 1) * 2 ^ (h + delay r) * A
          * pairsOn (label t) ((copies h v r t N).biUnion fun y => completeGroup h y r) := by
  rw [pairsOn_union_copies hP (le_trans (Nat.le_add_right _ _) ht)]
  calc #(completeGroup h v r) ^ 2 * pairsOn (label t) (Finset.Icc 1 N)
      ≤ #(completeGroup h v r) ^ 2 * (2 * 3 ^ (r + 1) * 2 ^ (h + delay r) * A
          * pairsOn (copyLabel h r t) (copies h v r t N)) :=
        Nat.mul_le_mul_left _ (prescribed_copies hP ht hN hA)
    _ = 2 * 3 ^ (r + 1) * 2 ^ (h + delay r) * A
          * (#(completeGroup h v r) ^ 2 * pairsOn (copyLabel h r t) (copies h v r t N)) := by ring

/-! ## The elementary bound for the number of predecessors, and a positive count -/

lemma preimages_one_subset (z : ℕ) : preimages 1 z ⊆ {2 * z, (2 * z - 1) / 3} := by
  intro x hx
  obtain ⟨hpos, hT⟩ := mem_preimages.mp hx
  have hT' : T₁ x = z := hT
  rw [Finset.mem_insert, Finset.mem_singleton]
  unfold T₁ at hT'
  split_ifs at hT' with h0 <;> omega

/-- At most `2 ^ L` positive starts reach a given state in `L` steps. -/
lemma card_preimages_le (L z : ℕ) : #(preimages L z) ≤ 2 ^ L := by
  induction L generalizing z with
  | zero =>
    refine le_trans (Finset.card_le_card (t := {z}) ?_) (by simp)
    intro x hx
    obtain ⟨_, hT⟩ := mem_preimages.mp hx
    exact Finset.mem_singleton.mpr hT
  | succ L ih =>
    have hsub : preimages (L + 1) z ⊆ (preimages L z).biUnion fun w => preimages 1 w := by
      intro x hx
      obtain ⟨hpos, hT⟩ := mem_preimages.mp hx
      rw [Function.iterate_succ_apply] at hT
      exact Finset.mem_biUnion.mpr
        ⟨T₁ x, mem_preimages.mpr ⟨T₁_pos hpos, hT⟩, mem_preimages.mpr ⟨hpos, rfl⟩⟩
    calc #(preimages (L + 1) z)
        ≤ #((preimages L z).biUnion fun w => preimages 1 w) := Finset.card_le_card hsub
      _ ≤ #(preimages L z) * 2 := Finset.card_biUnion_le_card_mul _ _ _ fun w _ =>
          le_trans (Finset.card_le_card (preimages_one_subset w)) Finset.card_le_two
      _ ≤ 2 ^ L * 2 := Nat.mul_le_mul_right _ (ih z)
      _ = 2 ^ (L + 1) := (pow_succ 2 L).symm

/-- `A_L^*`: the largest number of positive starts that reach one state in `L` steps. -/
noncomputable def predMax (L : ℕ) : ℕ := ⨆ z : ℕ, #(preimages L z)

lemma bddAbove_card_preimages (L : ℕ) : BddAbove (Set.range fun z : ℕ => #(preimages L z)) :=
  ⟨2 ^ L, by rintro _ ⟨z, rfl⟩; exact card_preimages_le L z⟩

lemma card_preimages_le_predMax (L z : ℕ) : #(preimages L z) ≤ predMax L :=
  le_ciSup (bddAbove_card_preimages L) z

lemma predMax_le (L : ℕ) : predMax L ≤ 2 ^ L := ciSup_le fun z => card_preimages_le L z

/-- The largest number of predecessors is attained at some state. -/
lemma exists_card_preimages_eq_predMax (L : ℕ) : ∃ z, #(preimages L z) = predMax L := by
  obtain ⟨z, hz⟩ := Nat.sSup_mem (Set.range_nonempty fun z : ℕ => #(preimages L z))
    (bddAbove_card_preimages L)
  exact ⟨z, hz⟩

/-- **Theorem 1.1 with the constant of the article**: `∑_λ R_λ ^ 2 ≥ C_t(N) / (2 m 2 ^ L A_L^*)`, where
`m = 3 ^ (r + 1)`, `L = h + σ(r)` and `A_L^*` is the largest number of positive starts that reach one state
in `L` steps. -/
theorem prescribed_copies_predMax {h v r t N : ℕ} (hP : (completeGroup h v r).Nonempty)
    (ht : h + delay r ≤ t) (hN : 2 ^ t ≤ N) :
    pairsOn (label t) (Finset.Icc 1 N)
      ≤ 2 * 3 ^ (r + 1) * 2 ^ (h + delay r) * predMax (h + delay r)
          * pairsOn (copyLabel h r t) (copies h v r t N) :=
  prescribed_copies hP ht hN fun z _ => card_preimages_le_predMax _ z

/-- Theorem 1.1 with the elementary bound `2 ^ L` in place of the largest number of predecessors. -/
theorem prescribed_copies_two_pow {h v r t N : ℕ} (hP : (completeGroup h v r).Nonempty)
    (ht : h + delay r ≤ t) (hN : 2 ^ t ≤ N) :
    pairsOn (label t) (Finset.Icc 1 N)
      ≤ 2 * 3 ^ (r + 1) * 2 ^ (h + delay r) * 2 ^ (h + delay r)
          * pairsOn (copyLabel h r t) (copies h v r t N) :=
  prescribed_copies hP ht hN fun z _ => card_preimages_le _ z

/-- At the delay `σ(r)` at least one copy is counted: the count of Theorem 1.1 is positive. -/
theorem copies_nonempty {h v r t N : ℕ} (hP : (completeGroup h v r).Nonempty)
    (ht : h + delay r ≤ t) (hN : 2 ^ t ≤ N) : (copies h v r t N).Nonempty := by
  have h1 := prescribed_copies_two_pow hP ht hN
  have hN1 : 1 ≤ N := le_trans (Nat.one_le_two_pow) hN
  have h2 : 0 < pairsOn (label t) (Finset.Icc 1 N) :=
    pairsOn_pos _ (Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩)
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  rw [hne] at h1
  have h3 : pairsOn (copyLabel h r t) (∅ : Finset ℕ) = 0 := by
    unfold pairsOn
    simp
  rw [h3, Nat.mul_zero] at h1
  omega

/-! ## Lemma 2.2: an upper bound for the number of predecessors -/

/-- The sequence `U_n` of Lemma 2.2. -/
def U : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 5
  | n + 4 => max (2 * U (n + 2)) (U (n + 3) + U n + 1)

lemma U_add_four (n : ℕ) : U (n + 4) = max (2 * U (n + 2)) (U (n + 3) + U n + 1) := rfl

lemma one_le_U (n : ℕ) : 1 ≤ U n := by
  match n with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | n + 4 =>
    rw [U_add_four]
    exact le_trans (by omega) (le_max_right _ _)

lemma card_preimages_zero_le (z : ℕ) : #(preimages 0 z) ≤ 1 := by
  refine le_trans (Finset.card_le_card (t := {z}) ?_) (by simp)
  intro x hx
  obtain ⟨_, hT⟩ := mem_preimages.mp hx
  exact Finset.mem_singleton.mpr hT

/-- The parents of `z` are `2 z` and, only for `z ≡ 2` modulo three, `(2 z - 1) / 3`. -/
lemma preimages_succ_subset (n z : ℕ) :
    preimages (n + 1) z
      ⊆ preimages n (2 * z) ∪ (if z % 3 = 2 then preimages n ((2 * z - 1) / 3) else ∅) := by
  intro x hx
  obtain ⟨hpos, hT⟩ := mem_preimages.mp hx
  rw [Function.iterate_succ_apply'] at hT
  rcases Nat.mod_two_eq_zero_or_one (T₁^[n] x) with h0 | h0
  · rw [T₁_of_even h0] at hT
    exact Finset.mem_union_left _ (mem_preimages.mpr ⟨hpos, by omega⟩)
  · rw [T₁_of_odd h0] at hT
    have h3 : z % 3 = 2 := by omega
    rw [if_pos h3]
    exact Finset.mem_union_right _ (mem_preimages.mpr ⟨hpos, by omega⟩)

lemma card_preimages_succ_le_of_ne {z : ℕ} (n : ℕ) (h : z % 3 ≠ 2) :
    #(preimages (n + 1) z) ≤ #(preimages n (2 * z)) := by
  have hs := preimages_succ_subset n z
  rw [if_neg h, Finset.union_empty] at hs
  exact Finset.card_le_card hs

lemma card_preimages_succ_le_of_eq {z : ℕ} (n : ℕ) (h : z % 3 = 2) :
    #(preimages (n + 1) z) ≤ #(preimages n (2 * z)) + #(preimages n ((2 * z - 1) / 3)) := by
  have hs := preimages_succ_subset n z
  rw [if_pos h] at hs
  exact le_trans (Finset.card_le_card hs) (Finset.card_union_le _ _)

/-- Multiples of three have just one ancestor at each depth. -/
lemma card_preimages_le_one {z : ℕ} (n : ℕ) (h : z % 3 = 0) : #(preimages n z) ≤ 1 := by
  induction n generalizing z with
  | zero => exact card_preimages_zero_le z
  | succ n ih => exact le_trans (card_preimages_succ_le_of_ne n (by omega)) (ih (by omega))

/-- For `z ≡ 5` modulo nine the odd parent is divisible by three and the even parent has a single
parent. -/
lemma card_preimages_five {B z : ℕ} (n : ℕ) (hB : ∀ w, #(preimages n w) ≤ B) (h : z % 9 = 5) :
    #(preimages (n + 2) z) ≤ B + 1 := by
  have h1 : #(preimages (n + 2) z)
      ≤ #(preimages (n + 1) (2 * z)) + #(preimages (n + 1) ((2 * z - 1) / 3)) :=
    card_preimages_succ_le_of_eq (n + 1) (by omega)
  have h2 : #(preimages (n + 1) (2 * z)) ≤ #(preimages n (2 * (2 * z))) :=
    card_preimages_succ_le_of_ne n (by omega)
  have h3 : #(preimages (n + 1) ((2 * z - 1) / 3)) ≤ 1 := card_preimages_le_one (n + 1) (by omega)
  have h4 := hB (2 * (2 * z))
  omega

/-- Two steps back: the bound at depth `m + 2` from the bounds at depths `m` and `m + 1`. -/
lemma card_preimages_add_two_le {B B' : ℕ} (m : ℕ) (hB : ∀ z, #(preimages m z) ≤ B)
    (hB' : ∀ z, #(preimages (m + 1) z) ≤ B') (z : ℕ) : #(preimages (m + 2) z) ≤ B' + B := by
  by_cases h : z % 3 = 2
  · have h1 : #(preimages (m + 2) z)
        ≤ #(preimages (m + 1) (2 * z)) + #(preimages (m + 1) ((2 * z - 1) / 3)) :=
      card_preimages_succ_le_of_eq (m + 1) h
    have h2 : #(preimages (m + 1) (2 * z)) ≤ #(preimages m (2 * (2 * z))) :=
      card_preimages_succ_le_of_ne m (by omega)
    have h3 := hB (2 * (2 * z))
    have h4 := hB' ((2 * z - 1) / 3)
    omega
  · have h1 : #(preimages (m + 2) z) ≤ #(preimages (m + 1) (2 * z)) :=
      card_preimages_succ_le_of_ne (m + 1) h
    have h2 := hB' (2 * z)
    omega

/-- **Lemma 2.2, first part.** At most `U_n` positive starts reach a given state in `n` steps. The proof
follows the residues of the state modulo nine. -/
theorem card_preimages_le_U (n z : ℕ) : #(preimages n z) ≤ U n := by
  have key : ∀ n, (∀ z, #(preimages n z) ≤ U n) ∧ (∀ z, #(preimages (n + 1) z) ≤ U (n + 1)) ∧
      (∀ z, #(preimages (n + 2) z) ≤ U (n + 2)) ∧ (∀ z, #(preimages (n + 3) z) ≤ U (n + 3)) := by
    intro n
    induction n with
    | zero =>
      have p0 : ∀ z, #(preimages 0 z) ≤ U 0 := fun z => card_preimages_zero_le z
      have p1 : ∀ z, #(preimages 1 z) ≤ U 1 := fun z => card_preimages_le 1 z
      have p2 : ∀ z, #(preimages 2 z) ≤ U 2 := fun z => card_preimages_add_two_le 0 p0 p1 z
      have p3 : ∀ z, #(preimages 3 z) ≤ U 3 := fun z => card_preimages_add_two_le 1 p1 p2 z
      exact ⟨p0, p1, p2, p3⟩
    | succ n ih =>
      obtain ⟨q0, q1, q2, q3⟩ := ih
      refine ⟨q1, q2, q3, fun z => ?_⟩
      show #(preimages (n + 4) z) ≤ U (n + 4)
      rw [U_add_four]
      by_cases h : z % 3 = 2
      · have hz9 : z % 9 = 2 ∨ z % 9 = 5 ∨ z % 9 = 8 := by omega
        have h1 : #(preimages (n + 4) z)
            ≤ #(preimages (n + 3) (2 * z)) + #(preimages (n + 3) ((2 * z - 1) / 3)) :=
          card_preimages_succ_le_of_eq (n + 3) h
        have h2 : #(preimages (n + 3) (2 * z)) ≤ #(preimages (n + 2) (2 * (2 * z))) :=
          card_preimages_succ_le_of_ne (n + 2) (by omega)
        rcases hz9 with h9 | h9 | h9
        · -- both parents have a single parent
          refine le_trans ?_ (le_max_left _ _)
          have h3 : #(preimages (n + 3) ((2 * z - 1) / 3))
              ≤ #(preimages (n + 2) (2 * ((2 * z - 1) / 3))) :=
            card_preimages_succ_le_of_ne (n + 2) (by omega)
          have h4 := q2 (2 * (2 * z))
          have h5 := q2 (2 * ((2 * z - 1) / 3))
          omega
        · -- the odd parent is divisible by three
          refine le_trans ?_ (le_max_left _ _)
          have h3 : #(preimages (n + 4) z) ≤ U (n + 2) + 1 := card_preimages_five (n + 2) q2 h9
          have h4 := one_le_U (n + 2)
          omega
        · -- the even side meets the previous case two steps back
          refine le_trans ?_ (le_max_right _ _)
          have h3 : #(preimages (n + 2) (2 * (2 * z))) ≤ U n + 1 :=
            card_preimages_five n q0 (by omega)
          have h4 := q3 ((2 * z - 1) / 3)
          omega
      · refine le_trans ?_ (le_max_right _ _)
        have h1 : #(preimages (n + 4) z) ≤ #(preimages (n + 3) (2 * z)) :=
          card_preimages_succ_le_of_ne (n + 3) h
        have h2 := q3 (2 * z)
        omega
  exact (key n).1 z

lemma U_even_add (k : ℕ) :
    U (2 * k + 4) = max (2 * U (2 * k + 2)) (U (2 * k + 3) + U (2 * k) + 1) := U_add_four (2 * k)

lemma U_odd_add (k : ℕ) :
    U (2 * k + 5) = max (2 * U (2 * k + 3)) (U (2 * k + 4) + U (2 * k + 1) + 1) :=
  U_add_four (2 * k + 1)

/-- The inductive form of `U_n ≤ 2 · 2 ^ (n / 2)`: even and odd indices separately, with the rational
`2828 / 1000`, which is less than `2 √2`, for the odd ones. -/
lemma U_bounds (k : ℕ) : U (2 * k) ≤ 2 * 2 ^ k ∧ 1000 * U (2 * k + 1) ≤ 2828 * 2 ^ k ∧
    U (2 * k + 2) ≤ 4 * 2 ^ k ∧ 1000 * U (2 * k + 3) ≤ 5656 * 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨a, b, c, d⟩ := ih
    have f3 : U (2 * k + 4) ≤ 8 * 2 ^ k := by
      by_cases hk : 2 ≤ k
      · have hp : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
        rw [U_even_add]
        exact max_le (by omega) (by omega)
      · have h01 : k = 0 ∨ k = 1 := by omega
        rcases h01 with rfl | rfl <;> decide
    have f4 : 1000 * U (2 * k + 5) ≤ 11312 * 2 ^ k := by
      by_cases hk : 2 ≤ k
      · have hp : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
        rw [U_odd_add]
        rcases max_choice (2 * U (2 * k + 3)) (U (2 * k + 4) + U (2 * k + 1) + 1) with hm | hm <;>
          rw [hm] <;> omega
      · have h01 : k = 0 ∨ k = 1 := by omega
        rcases h01 with rfl | rfl <;> decide
    have ep : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
    rw [ep]
    refine ⟨?_, ?_, ?_, ?_⟩
    · show U (2 * k + 2) ≤ 2 * (2 * 2 ^ k)
      omega
    · show 1000 * U (2 * k + 3) ≤ 2828 * (2 * 2 ^ k)
      omega
    · show U (2 * k + 4) ≤ 4 * (2 * 2 ^ k)
      omega
    · show 1000 * U (2 * k + 5) ≤ 5656 * (2 * 2 ^ k)
      omega

/-- **Lemma 2.2, second part**: `U_n ≤ 2 · 2 ^ (n / 2)`, stated without roots as `U_n ^ 2 ≤ 4 · 2 ^ n`. -/
theorem U_sq_le (n : ℕ) : U n ^ 2 ≤ 4 * 2 ^ n := by
  obtain ⟨a, b, _, _⟩ := U_bounds (n / 2)
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have e : 2 * (n / 2) = n := by omega
    rw [e] at a
    have h1 : U n ^ 2 ≤ (2 * 2 ^ (n / 2)) ^ 2 := Nat.pow_le_pow_left a 2
    have h2 : (2 * 2 ^ (n / 2)) ^ 2 = 4 * 2 ^ n := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm (n / 2) 2, e]
      norm_num
    rw [h2] at h1
    exact h1
  · have e : 2 * (n / 2) + 1 = n := by omega
    rw [e] at b
    have h1 : (1000 * U n) ^ 2 ≤ (2828 * 2 ^ (n / 2)) ^ 2 := Nat.pow_le_pow_left b 2
    have h2 : (1000 * U n) ^ 2 = 1000000 * U n ^ 2 := by ring
    have h3 : (2828 * 2 ^ (n / 2)) ^ 2 = 7997584 * 2 ^ (2 * (n / 2)) := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm (n / 2) 2]
      norm_num
    have h4 : 2 ^ n = 2 * 2 ^ (2 * (n / 2)) := by
      conv_lhs => rw [← e]
      rw [pow_succ, Nat.mul_comm]
    rw [h2, h3] at h1
    rw [h4]
    omega

/-- The number of predecessors is at most `U_n`: `A_n^* ≤ U_n`. -/
theorem predMax_le_U (L : ℕ) : predMax L ≤ U L := ciSup_le fun z => card_preimages_le_U L z

/-- **Theorem 1.1 with the explicit constant of Lemma 2.2.** -/
theorem prescribed_copies_U {h v r t N : ℕ} (hP : (completeGroup h v r).Nonempty)
    (ht : h + delay r ≤ t) (hN : 2 ^ t ≤ N) :
    pairsOn (label t) (Finset.Icc 1 N)
      ≤ 2 * 3 ^ (r + 1) * 2 ^ (h + delay r) * U (h + delay r)
          * pairsOn (copyLabel h r t) (copies h v r t N) :=
  prescribed_copies hP ht hN fun z _ => card_preimages_le_U _ z

/-- The two values of `U` used in Section 7 of the article. -/
theorem U_nineteen : U 19 = 1280 := by decide

theorem U_fifty : U 50 = 58720256 := by decide

/-! ## The delays cannot be lowered -/

/-- The classical identity `T^a(2^a k - 1) = 3^a k - 1`, with `a` odd steps. -/
lemma iterate_two_pow_mul_sub_one (a : ℕ) : ∀ k, 0 < k →
    T₁^[a] (2 ^ a * k - 1) = 3 ^ a * k - 1 ∧ oddCount a (2 ^ a * k - 1) = a := by
  induction a with
  | zero => intro k _; simp [oddCount]
  | succ a ih =>
    intro k hk
    have hpos : 0 < 2 ^ a * k := Nat.mul_pos (by positivity) hk
    have hodd : (2 ^ (a + 1) * k - 1) % 2 = 1 := by
      have e : 2 ^ (a + 1) * k = 2 * (2 ^ a * k) := by ring
      rw [e]
      omega
    have hT : T₁ (2 ^ (a + 1) * k - 1) = 2 ^ a * (3 * k) - 1 := by
      rw [T₁_of_odd hodd]
      have e : 2 ^ (a + 1) * k = 2 * (2 ^ a * k) := by ring
      have e2 : 2 ^ a * (3 * k) = 3 * (2 ^ a * k) := by ring
      rw [e, e2]
      omega
    obtain ⟨i1, i2⟩ := ih (3 * k) (by omega)
    constructor
    · rw [Function.iterate_succ_apply, hT, i1]
      have e3 : 3 ^ a * (3 * k) = 3 ^ (a + 1) * k := by ring
      rw [e3]
    · rw [oddCount_succ', hT, i2, hodd]
      omega

/-- Sharpness for `r ≥ 2` (the proof needs only `r ≥ 1`): for `h = r` and `v = 3 ^ (r + 1) - 1`, no copy is
counted at time `h + 1` on `[1, 2 ^ (h + 1)]`. The all-odd member of any such copy exceeds `2 ^ (h + 1)`. -/
theorem copies_eq_empty_of_one_le {r : ℕ} (hr : 1 ≤ r) :
    copies r (3 ^ (r + 1) - 1) r (r + 1) (2 ^ (r + 1)) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro y hy
  unfold copies at hy
  rw [Finset.mem_filter, Finset.mem_Icc] at hy
  obtain ⟨⟨hy1, _⟩, hmod, hcont, _⟩ := hy
  have hm : 1 ≤ 3 ^ (r + 1) := Nat.one_le_pow _ _ (by norm_num)
  rw [Nat.mod_eq_of_lt (by omega : 3 ^ (r + 1) - 1 < 3 ^ (r + 1))] at hmod
  -- `y + 1` is a multiple of `3 ^ (r + 1)`
  have hdm := Nat.div_add_mod y (3 ^ (r + 1))
  rw [hmod] at hdm
  have hy3 : y = 3 ^ r * (3 * (y / 3 ^ (r + 1) + 1)) - 1 := by
    have e : 3 ^ r * (3 * (y / 3 ^ (r + 1) + 1))
        = 3 ^ (r + 1) * (y / 3 ^ (r + 1)) + 3 ^ (r + 1) := by ring
    rw [e]
    omega
  obtain ⟨i1, i2⟩ := iterate_two_pow_mul_sub_one r (3 * (y / 3 ^ (r + 1) + 1))
    (Nat.mul_pos (by norm_num) (Nat.succ_pos _))
  have hpow : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have hbig : 3 * 2 ^ r ≤ 2 ^ r * (3 * (y / 3 ^ (r + 1) + 1)) := by
    have e : 2 ^ r * (3 * (y / 3 ^ (r + 1) + 1))
        = 3 * 2 ^ r + 3 * (2 ^ r * (y / 3 ^ (r + 1))) := by ring
    rw [e]
    omega
  have hmem : 2 ^ r * (3 * (y / 3 ^ (r + 1) + 1)) - 1 ∈ completeGroup r y r := by
    refine mem_completeGroup.mpr ⟨by omega, ?_⟩
    unfold label
    rw [i1, i2, ← hy3]
  have hle := hcont _ hmem
  have e2 : 2 ^ (r + 1) = 2 ^ r * 2 := pow_succ 2 r
  rw [e2] at hle
  omega

/-- The group of the previous statement is not empty, for every `r`. -/
lemma completeGroup_three_pow_nonempty (r : ℕ) :
    (completeGroup r (3 ^ (r + 1) - 1) r).Nonempty := by
  obtain ⟨i1, i2⟩ := iterate_two_pow_mul_sub_one r 3 (by norm_num)
  refine ⟨2 ^ r * 3 - 1, mem_completeGroup.mpr ⟨?_, ?_⟩⟩
  · have hpow : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by norm_num)
    omega
  · unfold label
    rw [i1, i2, pow_succ]

/-- Sharpness for `r = 0`: no copy of `P_1(2, 0)` is counted at time `4` on `[1, 2 ^ 4]`. -/
theorem copies_eq_empty_zero : copies 1 2 0 4 16 = ∅ := by decide

/-- Sharpness for `r = 1`: no copy of `P_1(8, 1)` is counted at time `3` on `[1, 2 ^ 3]`. -/
theorem copies_eq_empty_one : copies 1 8 1 3 8 = ∅ := by decide

/-- **The delay `σ(r)` cannot be lowered.** For every `r` there is a nonempty group `P_h(v, r)` of which no
copy is counted at time `t = h + σ(r) - 1` on `[1, 2 ^ t]`. With `copies_nonempty` this says that `σ(r)` is the
smallest delay that guarantees a positive count for all groups with `r` odd steps and all `N ≥ 2 ^ t`. -/
theorem delay_sharp (r : ℕ) : ∃ h v, (completeGroup h v r).Nonempty ∧
    copies h v r (h + delay r - 1) (2 ^ (h + delay r - 1)) = ∅ := by
  match r with
  | 0 => exact ⟨1, 2, by decide, copies_eq_empty_zero⟩
  | 1 => exact ⟨1, 8, by decide, copies_eq_empty_one⟩
  | r + 2 =>
    exact ⟨r + 2, 3 ^ (r + 2 + 1) - 1, completeGroup_three_pow_nonempty (r + 2),
      copies_eq_empty_of_one_le (by omega)⟩

end PrescribedCopies
end Collatz
