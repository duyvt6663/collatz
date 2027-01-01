import Collatz.PeriodEleven

/-!
# First visits and changes of outcome along a rounded sequence

The clock estimates and probabilities are in the accompanying note.
The statements below concern exact paths and finite collections of shifts.
-/

namespace Collatz.PeriodEleven.Packed
open Collatz.Cycles Finset

/-- First occurrence of a test, with its time and value. -/
def First (P : ℕ → Prop) (x t z : ℕ) : Prop :=
  T₁^[t] x = z ∧ P z ∧ ∀ i < t, ¬P (T₁^[i] x)

/-- A shared state before either observation transports the full first record. -/
theorem transfer {P : ℕ → Prop} {x y s u t z : ℕ}
    (meet : T₁^[s] x = T₁^[u] y) (early : ∀ i < s, ¬P (T₁^[i] x))
    (hy : First P y (t + u) z) : First P x (t + s) z := by
  refine ⟨?_, hy.2.1, ?_⟩
  · rw [Function.iterate_add_apply, meet, ← Function.iterate_add_apply]
    exact hy.1
  intro i hi
  by_cases h : i < s
  · exact early i h
  obtain ⟨j, hj⟩ : ∃ j, i = j + s := ⟨i - s, by omega⟩
  rw [hj, Function.iterate_add_apply, meet, ← Function.iterate_add_apply]
  exact hy.2.2 _ (by omega)

/-- Actual eventual success, allowing a hit at time zero. -/
def Arrives (x : ℕ) : Prop := ∃ i, T₁^[i] x = 1

theorem next_step (x : ℕ) : Arrives (T₁ x) ↔ Arrives x := by
  constructor
  · rintro ⟨i, h⟩
    exact ⟨i + 1, by rw [Function.iterate_succ_apply, h]⟩
  · rintro ⟨_ | i, h⟩
    · change x = 1 at h
      subst x
      exact ⟨1, by decide⟩
    · exact ⟨i, by rw [← Function.iterate_succ_apply, h]⟩

theorem later (x t : ℕ) : Arrives (T₁^[t] x) ↔ Arrives x := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', next_step, ih]

theorem permanent {x t B D R : ℕ} (small : T₁^[t] x ≤ B) (room : t + R ≤ D)
    (cap : ∀ v ≤ B, Arrives v → HitsBy v R) (miss : ¬HitsBy x D) : ¬Arrives x := by
  intro h
  obtain ⟨i, hi, e⟩ := cap _ small ((later x t).mpr h)
  exact miss ⟨i + t, by omega, by rw [Function.iterate_add_apply, e]⟩

theorem unit_change {x y : ℕ} (lo : 3*x ≤ y) (hi : y ≤ 3*x+2)
    (diff : Arrives x ≠ Arrives y) :
    ∃ n, (n = 2*x ∨ n = 3*x ∨ n = 3*x+1) ∧ Arrives n ≠ Arrives (n+1) := by
  have a : Arrives (2*x) = Arrives x := by
    rw [← next_step (2*x), T₁_even (by omega), show 2*x/2 = x by omega]
  have b : Arrives (2*x+1) = Arrives (3*x+2) := by
    rw [← next_step (2*x+1), T₁_odd (by omega), show (3*(2*x+1)+1)/2 = 3*x+2 by omega]
  by_contra! h
  have h₂ := h (2*x) (by omega)
  have h₃ := h (3*x) (by omega)
  have h₄ := h (3*x+1) (by omega)
  apply diff
  rw [a, b] at h₂
  rcases (show y = 3*x ∨ y = 3*x+1 ∨ y = 3*x+2 by omega) with e | e | e
  · rw [e, h₂, h₃, h₄]
  · rw [e, h₂, h₄]
  · rw [e, h₂]

theorem rounded_step (u d : ℕ) (hd : 0 < d) :
    3*(u/d) ≤ (3*u)/d ∧ (3*u)/d ≤ 3*(u/d)+2 := by
  have a := Nat.div_add_mod u d
  have b := Nat.mod_lt u hd
  constructor
  · rw [Nat.le_div_iff_mul_le hd]
    nlinarith [Nat.zero_le (u % d)]
  · rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd]
    nlinarith

/-- Counting disjoint exponent intervals, with centers already selected. -/
theorem charge (S E : Finset ℕ) (k : ℕ → ℕ) (w : ℕ)
    (gap : ∀ a ∈ S, ∀ b ∈ S, a < b → k a + w ≤ k b)
    (covered : ∀ a ∈ S, ∀ i < w, k a + i ∈ E) :
    S.card * w ≤ E.card := by
  let f : ℕ × ℕ → ℕ := fun p => k p.1 + p.2
  have inj : Set.InjOn f (↑(S ×ˢ range w)) := by
    rintro ⟨a,i⟩ ha ⟨b,j⟩ hb eq
    simp only [mem_coe, mem_product, mem_range] at ha hb
    change k a + i = k b + j at eq
    rcases lt_trichotomy a b with h | h | h
    · have := gap a ha.1 b hb.1 h
      omega
    · subst b
      have : i = j := by omega
      rw [this]
    · have := gap b hb.1 a ha.1 h
      omega
  have sub : (S ×ˢ range w).image f ⊆ E := by
    intro n hn
    obtain ⟨⟨a,i⟩, ha, rfl⟩ := mem_image.mp hn
    simp only [mem_product, mem_range] at ha
    exact covered a ha.1 i ha.2
  simpa only [card_image_of_injOn inj, card_product, card_range] using card_le_card sub


/-- Weight of an edge separating two colors. -/
noncomputable def edge (a b : Bool) (w : ℝ) := if a = b then 0 else w

/-- The two child edges together cost at most half the parent edge plus
    the weight of an isolated middle color. Use w = 1/u and v = 1/(2u+1). -/
theorem split_weight (a b c : Bool) {w v : ℝ} (hv : v ≤ w/2) :
    edge a b (w/2) + edge b c v ≤ edge a c w / 2 +
      (if a = c ∧ a ≠ b then w else 0) := by
  cases a <;> cases b <;> cases c <;> norm_num [edge] <;> linarith

/-- A middle color different from two equal neighbors forces the outer
    meeting when the three states have at most two values. -/
theorem outer_meeting {x y z t : ℕ}
    (iso : Arrives x = Arrives z) (mid : Arrives x ≠ Arrives y)
    (pair : T₁^[t] x = T₁^[t] y ∨ T₁^[t] y = T₁^[t] z ∨ T₁^[t] x = T₁^[t] z) :
    T₁^[t] x = T₁^[t] z := by
  rcases pair with h | h | h
  · apply False.elim
    apply mid
    rw [← later x t, ← later y t, h]
  · apply False.elim
    apply mid
    rw [iso, ← later z t, ← later y t, h]
  · exact h

open Collatz.Affine

private theorem lift_four (v n : ℕ) :
    T₁^[4] (16*v+n) = T₁^[4] n + 3 ^ oddCount n 4 * v ∧
    oddCount (16*v+n) 4 = oddCount n 4 := by
  rw [show 16*v+n = n+2^4*v by ring]
  exact ⟨iterate_add_two_pow_mul n v 4, oddCount_eq_of_modEq (by simp [Nat.ModEq])⟩

/-- Exact states and counts for the triple at u congruent to four modulo eight. -/
theorem fixed_class (v : ℕ) :
    T₁^[4] (16*v+8) = 3*v+2 ∧ oddCount (16*v+8) 4 = 1 ∧
    T₁^[4] (16*v+9) = 27*v+17 ∧ oddCount (16*v+9) 4 = 3 ∧
    T₁^[4] (16*v+10) = 3*v+2 ∧ oddCount (16*v+10) 4 = 1 := by
  have h := lift_four v 8
  have i := lift_four v 9
  have j := lift_four v 10
  rw [show T₁^[4] 8 = 2 by decide, show oddCount 8 4 = 1 by decide] at h
  rw [show T₁^[4] 9 = 17 by decide, show oddCount 9 4 = 3 by decide] at i
  rw [show T₁^[4] 10 = 2 by decide, show oddCount 10 4 = 1 by decide] at j
  rw [h.1, h.2, i.1, i.2, j.1, j.2]
  norm_num; omega

/-- The isolated eventual outcome in this class is exactly one comparison. -/
theorem fixed_outcomes (v : ℕ) :
    (Arrives (16*v+8) ≠ Arrives (16*v+9) ∧
      Arrives (16*v+8) = Arrives (16*v+10)) ↔
      Arrives (3*v+2) ≠ Arrives (9*(3*v+2)-1) := by
  obtain ⟨a, _, b, _, c, _⟩ := fixed_class v
  rw [← later (16*v+8) 4, ← later (16*v+9) 4, ← later (16*v+10) 4,
    a, b, c, show 9*(3*v+2)-1 = 27*v+17 by omega]
  simp

end Collatz.PeriodEleven.Packed
