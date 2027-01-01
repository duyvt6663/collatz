import Collatz.PeriodElevenStrip

/-!
# A single rank cut for neighboring families

Finite bounds for the cost of leaving the largest gap unresolved,
a scalar estimate for the recursion, and the implications of a
rank cut on actual shortcut trajectories.
-/

namespace Collatz.PeriodEleven.Joint

open Collatz.Cycles Collatz.Affine Collatz.PeriodEleven.Strip Finset

/-- For an ordered list, leave the largest gap uncharged. -/
theorem other_gaps (x : ℕ → ℤ) (n j : ℕ) (hj : j < n) (hx : Monotone x)
    (hmax : ∀ i < n, x (i+1) - x i ≤ x (j+1) - x j) :
    (∑ i ∈ (range n).erase j, (x (i+1) - x i)) ^ 2 ≤ energy x n := by
  let g := fun i => x (i+1) - x i
  let S := x n - x 0
  have hn (i : ℕ) : 0 ≤ g i := sub_nonneg.mpr (hx (Nat.le_succ i))
  have hs : ∑ i ∈ range n, g i = S := sum_range_sub x n
  have hsq : ∑ i ∈ range n, (g i)^2 ≤ S * g j := by
    calc
      _ ≤ ∑ i ∈ range n, g i * g j := by
        apply sum_le_sum
        intro i hi
        rw [sq]
        exact mul_le_mul_of_nonneg_left (hmax i (mem_range.mp hi)) (hn i)
      _ = _ := by rw [← sum_mul, hs]
  have hj' := sum_erase_add (range n) g (mem_range.mpr hj)
  rw [hs] at hj'
  have hp : 0 ≤ ∑ i ∈ (range n).erase j, g i :=
    sum_nonneg (fun i _ => hn i)
  change (∑ i ∈ (range n).erase j, g i)^2 ≤ S^2 - ∑ i ∈ range n, (g i)^2
  rw [← hj'] at hsq ⊢
  nlinarith [mul_nonneg hp (hn j)]

/-- If every link except one closes by the final date, the labels on
each side of the cut are constant. -/
theorem cut {α : Type*} (x : ℕ → α) (n j : ℕ) (_hj : j < n)
    (edges : ∀ i < n, i ≠ j → x i = x (i+1)) (i : ℕ) (hi : i ≤ n) :
    x i = if i ≤ j then x 0 else x (j+1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    by_cases he : i = j
    · subst i; simp
    rw [← edges i (by omega) he, ih (by omega)]
    have ht : i+1 ≤ j ↔ i ≤ j := by omega
    simp only [ht]

/-- Scalar step after Cauchy. The variables u and v can include
the inverse square root of the remaining time. -/
theorem pay (p q u v z : ℝ) (hq : 0 ≤ q) (hu : 0 ≤ u) (h : p ≤ z + v) (hz : z^2 ≤ u*q) :
    p ≤ q/4 + u + v := by
  have ht : z ≤ q/4 + u := by
    by_contra! hbad
    have : 0 ≤ q/4 + u := by linarith
    nlinarith [sq_nonneg (q/4-u)]
  linarith

/-- Uniform induction over a half-time recurrence. -/
theorem iterate_cost (p : ℕ → ℝ) (A B : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (one : p 1 ≤ A+B)
    (step : ∀ t : ℕ, 2 ≤ t → p t ≤ p (t/2)/4 + A/t + B/Real.sqrt t) :
    ∀ t : ℕ, 1 ≤ t → p t ≤ 4*(A/t + B/Real.sqrt t) := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    by_cases h1 : t = 1
    · subst t
      simp
      linarith
    have ht' : 2 ≤ t := by omega
    have hlow : (0:ℝ) < ↑(t/2 : ℕ) := by exact_mod_cast (show 0 < t/2 by omega)
    have hpos : (0:ℝ) < t := by positivity
    have hx : (t:ℝ) ≤ 3*↑(t/2 : ℕ) := by
      exact_mod_cast (show t ≤ 3*(t/2) by omega)
    have hu : A/↑(t/2 : ℕ) ≤ 3*(A/t) := by
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ hlow hpos).2
      nlinarith [mul_le_mul_of_nonneg_left hx ha]
    have hs : Real.sqrt ↑t ≤ 3 * Real.sqrt ↑(t/2 : ℕ) := by
      nlinarith [Real.sq_sqrt hlow.le, Real.sq_sqrt hpos.le,
        Real.sqrt_nonneg ↑(t/2 : ℕ), Real.sqrt_nonneg ↑t]
    have hv : B/Real.sqrt ↑(t/2 : ℕ) ≤ 3*(B/Real.sqrt ↑t) := by
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ (Real.sqrt_pos.2 hlow) (Real.sqrt_pos.2 hpos)).2
      nlinarith [mul_le_mul_of_nonneg_left hs hb]
    linarith [ih (t/2) (by omega) (by omega), step t ht']

/-- The two sides at the final date can be compared at the earlier
date by a single cut. Ranks include the starting exponent. -/
def slot (x j t : ℕ) := j + oddCount x t

def tag (x j t : ℕ) := (slot x j t, T₁^[t] x)

def splitAt (c : ℕ) (lo hi : ℕ × ℕ) (r : ℕ) := if r ≤ c then lo else hi

theorem outer_slots (lo hi : ℕ × ℕ) (a b r s c : ℕ)
    (ha : r < a) (hb : r < b) (hc : a < s) (hd : b < s)
    (diff : splitAt c lo hi a ≠ splitAt c lo hi b) :
    splitAt c lo hi r = lo ∧ splitAt c lo hi s = hi ∧ lo ≠ hi := by
  unfold splitAt at *
  split_ifs at * <;> first | omega | simp_all
  exact Ne.symm diff

def hit (x : ℕ) : Prop := ∃ t, T₁^[t] x = 1

theorem hit_at (x n : ℕ) : hit (T₁^[n] x) ↔ hit x := by
  constructor
  · rintro ⟨i, h⟩
    exact ⟨i+n, by rw [Function.iterate_add_apply, h]⟩
  · rintro ⟨i, h⟩
    have he : T₁^[i] (T₁^[n] x) = T₁^[n] 1 := by
      rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, h]
    rcases (iterate_T₁_one_two n).1 with hh|hh
    · exact ⟨i, he.trans hh⟩
    · exact ⟨i+1, by rw [Function.iterate_succ_apply', he, hh]; rfl⟩

theorem distinct_states {x y t : ℕ} (hx : hit x) (hy : ¬hit y) :
    T₁^[t] x ≠ T₁^[t] y := by
  intro he
  have h := (hit_at x t).2 hx
  rw [he] at h
  exact hy ((hit_at y t).1 h)

/-- Two genuine reversals in a common two-tag list agree separately
on both roles, with the adjusted counts included. -/
theorem same_roles {u v i j t : ℕ}
    (hu : hit u) (hu' : ¬hit (3*u)) (hv : hit v) (hv' : ¬hit (3*v))
    (left : tag v j t = tag u i t ∨ tag v j t = tag (3*u) (i+1) t)
    (right : tag (3*v) (j+1) t = tag u i t ∨ tag (3*v) (j+1) t = tag (3*u) (i+1) t) :
    tag v j t = tag u i t ∧ tag (3*v) (j+1) t = tag (3*u) (i+1) t := by
  constructor
  · exact left.resolve_right fun h =>
      distinct_states (t := t) hv hu' (congrArg Prod.snd h)
  · exact right.resolve_left fun h =>
      distinct_states (t := t) hu hv' (congrArg Prod.snd h.symm)

/-- Consecutive rounded centers are within two of exact tripling.
If one side of a cut covers both intervals, there is no reversal
anywhere in the smaller interior. -/
theorem band {a b r t z : ℕ} (h0 : 3*a ≤ b) (h1 : b ≤ 3*a+2)
    (left : ∀ x, a ≤ x+r → x ≤ a+r → T₁^[t] x = z)
    (right : ∀ y, b ≤ y+(3*r+2) → y ≤ b+(3*r+2) → T₁^[t] y = z)
    (x : ℕ) (lo : a ≤ x+r) (hi : x ≤ a+r) :
    hit x ↔ hit (3*x) := by
  rw [← hit_at x t, ← hit_at (3*x) t, left x lo hi, right (3*x) (by omega) (by omega)]

end Collatz.PeriodEleven.Joint
