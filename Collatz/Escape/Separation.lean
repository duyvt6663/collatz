import Collatz.Escape.Origin
import Collatz.Escape.FreshScore

/-!
# When a comparison of integers suffices

We certify separation of the possible slopes by a finite test depending only
on the duration and a lower cutoff. Above that cutoff, maximizing the path
score with the prescribed tie break gives exactly the first visit from the
least ordinary start. The condition applies at a fixed date.
-/

namespace Collatz.Escape
open Cycles Finset

/-- Separate the slopes at dates n and m after clearing both denominators.
The relative gap must exceed 2n/(3B). Equal slopes are not compared here. -/
def separated (B n : ℕ) : Prop :=
  ∀ m ≤ 2*n, ∀ a ≤ n, ∀ b ≤ m,
    let u := 3^a * 2^m
    let v := 3^b * 2^n
    (u < v → (3*B+2*n)*u < 3*B*v) ∧ (v < u → (3*B+2*n)*v < 3*B*u)

private theorem count_le (x n : ℕ) : oddCount x n ≤ n := by
  calc
    _ ≤ ∑ _i ∈ range n, 1 := sum_le_sum fun _ _ => Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    _ = n := by simp

private theorem score_comparison {x y n m c d : ℕ}
    (hx : 0 < x) (hy : 0 < y) (e : T₁^[m] y = T₁^[n] x) :
    (c:ℝ) * score x n < d * score y m ↔
      c * (3^oddCount x n * 2^m) < d * (3^oddCount y m * 2^n) := by
  have hp : (0:ℝ) < T₁^[n] x := by exact_mod_cast iterate_T₁_pos hx n
  rw [score_eq hx,score_eq hy,e,← mul_div_assoc,← mul_div_assoc,
    div_lt_div_iff₀ (by positivity) (by positivity), ← mul_assoc, ← mul_assoc,
    mul_lt_mul_iff_left₀ hp, mul_assoc, mul_assoc]
  norm_cast

private theorem score_gaps {B n x y m : ℕ} (hs : separated B n)
    (hx : 0 < x) (hy : 0 < y) (hm : m ≤ 2*n) (e : T₁^[m] y = T₁^[n] x) :
    (score x n < score y m → (3*(B:ℝ)+2*n)*score x n < 3*B*score y m) ∧
    (score y m < score x n → (3*(B:ℝ)+2*n)*score y m < 3*B*score x n) := by
  have h := hs m hm _ (count_le x n) _ (count_le y m)
  constructor
  · intro lt
    have a := h.1 ((rival_lt_iff hy hx e.symm).mp lt)
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using (score_comparison hx hy e).mpr a
  · intro lt
    have a := h.2 ((rival_lt_iff hx hy e).mp lt)
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using (score_comparison hy hx e.symm).mpr a

private theorem score_tie {x y m n : ℕ} (hx : 0 < x) (hy : 0 < y)
    (he : T₁^[m] y = T₁^[n] x) (eq : score y m = score x n) : m = n := by
  have e : 3^oddCount y m * 2^n = 3^oddCount x n * 2^m :=
    le_antisymm (not_lt.mp fun lt => eq.not_gt ((rival_lt_iff hy hx he.symm).mpr lt))
      (not_lt.mp fun lt => eq.not_lt ((rival_lt_iff hx hy he).mpr lt))
  exact le_antisymm (clock_le e.symm) (clock_le e)

private theorem score_obstruction {B x n : ℕ} {u v : ℝ} (hb : B ≤ x) (hx : 0 < x)
    (hu : 3 / (3 * (x:ℝ) + 2*n) ≤ u) (hv : v ≤ 1 / (x:ℝ))
    (gap : (3*(B:ℝ)+2*n)*u < 3*B*v) (lt : u < v) : False := by
  have hm := mul_le_mul_of_nonneg_left (sub_nonneg.mpr lt.le)
    (sub_nonneg.mpr (show (B:ℝ) ≤ x by exact_mod_cast hb))
  rw [div_le_iff₀ (by positivity)] at hu
  rw [le_div_iff₀ (by positivity)] at hv
  linarith

theorem firstAt_score {z L x n : ℕ} (h : firstAt z L x n) :
    3 / (3 * (x:ℝ) + L) ≤ score x n := by
  have le : (n:ℝ) ≤ L := by exact_mod_cast h.2.1
  refine le_trans ?_ (fresh_score_three h.1 (firstAt_inj h) (firstAt_ascent h))
  have hx := h.1
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)

/-- Above the finite separation threshold the two orders choose the same
winner. No asymptotic estimate for the separation of logarithms is used. -/
theorem competes_iff_firstOrigin {B n x : ℕ} (hx : 0 < x) (hb : B ≤ x)
    (hs : separated B n) : competes x n ↔ firstOrigin x n := by
  constructor
  · intro hc
    obtain ⟨y,m,ha⟩ := firstAt_exists hx (show n ≤ 2*n by omega)
    have le : y ≤ x :=
      (ha.2.2.2 x n hx (by omega) rfl).elim LT.lt.le (fun e => e.1.le)
    rcases competes_iff.mp hc y m ha.1 ha.2.1 ha.2.2.1 with lt | ⟨eq,_,le'⟩
    · have hy : 3 / (3*(x:ℝ)+2*n) ≤ score y m := by
        have hp := ha.1
        refine le_trans ?_ (firstAt_score ha)
        push_cast
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (by gcongr)
      exact (score_obstruction hb hx hy (score_bound x n)
        ((score_gaps hs hx ha.1 ha.2.1 ha.2.2.1).2 lt) lt).elim
    · obtain rfl := le_antisymm le le'
      obtain rfl := eq
      exact ha
  · intro ha
    apply competes_iff.mpr
    intro y m hy hm e
    have le : x ≤ y := (ha.2.2.2 y m hy hm e).elim LT.lt.le (fun eq => eq.1.le)
    rcases lt_trichotomy (score y m) (score x n) with lt | eq | gt
    · exact Or.inl lt
    · exact Or.inr ⟨score_tie hx hy e eq,eq,le⟩
    · have hlow : 3 / (3*(x:ℝ)+2*n) ≤ score x n := by
        simpa only [Nat.cast_mul,Nat.cast_ofNat] using firstAt_score ha
      have hhigh := (score_bound y m).trans
        (one_div_le_one_div_of_le (by positivity) (show (x:ℝ) ≤ y by exact_mod_cast le))
      exact (score_obstruction hb hx hlow hhigh ((score_gaps hs hx hy hm e).1 gt) gt).elim

/-- For one fixed date the comparison is squeezed between two trace lengths. -/
theorem trace_sandwich {B n x : ℕ} (hx : 0 < x) (hb : B ≤ x)
    (hs : separated B n) :
    (clear x (2*n) → competes x n) ∧ (competes x n → clear x n) := by
  rw [competes_iff_firstOrigin hx hb hs]
  exact ⟨firstOrigin_of_clear hx,firstOrigin_clear⟩

end Collatz.Escape
