import Collatz.Cycles

/-!
# The period bound from a bound on the reciprocals of the odd points

`Collatz.Cycles.period_ge_of_hercher` takes Hercher's Corollary 29 as a hypothesis. This file
takes instead the statement that a segment search establishes by computation
(`experiments/segment-search`): on a cycle all of whose points are at least `X₀`, the reciprocals
of the odd points add up to at most `K / Y`, where `K` is the number of odd points.

With `X₀ = 2075 * 2 ^ 60`, the project's recorded range (claim C06), and `Y = 3781 * 2 ^ 60`, that
gives period at least 217,976,794,617 and at least 137,528,045,312 odd points, hence
`HercherCor29`.

Every lemma here is proved. Lean does not check the search: its statement is the hypothesis
`SegmentBound`, and each theorem names it.
-/

namespace Collatz
namespace Cycles

open Finset Real

/-- `∑ 1/x` over the odd points among the first `L` iterates. -/
noncomputable def recipSum (n L : ℕ) : ℝ :=
  ∑ i ∈ range L, if T₁^[i] n % 2 = 1 then 1 / ((T₁^[i] n : ℕ) : ℝ) else 0

/-- Each correction term is below a third of the reciprocal. -/
lemma log_one_add_inv_three_mul_lt {x : ℝ} (hx : 0 < x) :
    Real.log (1 + 1 / (3 * x)) < 1 / x / 3 := by
  have hpos : 0 < 1 / (3 * x) := by positivity
  have h1 := Real.log_lt_sub_one_of_pos (by positivity : 0 < 1 + 1 / (3 * x)) (by linarith)
  have h2 : 1 / (3 * x) = 1 / x / 3 := by field_simp
  linarith

/-- `3 * corr < recipSum` on an orbit of positive integers with at least one odd point. -/
lemma three_mul_corr_lt_recipSum {n p : ℕ} (hn : 0 < n) (hK : 0 < oddCount n p) :
    3 * corr n p < recipSum n p := by
  obtain ⟨j, hj, hjodd⟩ : ∃ j ∈ range p, T₁^[j] n % 2 = 1 := by
    by_contra h
    have h0 : oddCount n p = 0 := Finset.sum_eq_zero fun i hi => by
      have : ¬ T₁^[i] n % 2 = 1 := fun h' => h ⟨i, hi, h'⟩
      omega
    omega
  have hposi : ∀ i, (0 : ℝ) < ((T₁^[i] n : ℕ) : ℝ) := fun i => by
    exact_mod_cast iterate_T₁_pos hn i
  rw [corr, recipSum, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, hj, ?_⟩
  · split_ifs
    · have := log_one_add_inv_three_mul_lt (hposi i)
      linarith
    · simp
  · rw [if_pos hjodd, if_pos hjodd]
    have := log_one_add_inv_three_mul_lt (hposi j)
    linarith

/-- The statement of the segment search, taken as a hypothesis: on a cycle of `T₁` all of whose
points are at least `X₀`, the reciprocals of the odd points add up to at most `K / Y`. Stated for
any period `p`, which follows from the statement for the least period. -/
def SegmentBound (X₀ Y : ℕ) : Prop :=
  ∀ n p : ℕ, 0 < p → T₁^[p] n = n → (∀ i, X₀ ≤ T₁^[i] n) →
    (Y : ℝ) * recipSum n p ≤ oddCount n p

/-- From the range `2075 * 2 ^ 60` (claim C06) and the segment search at `3781 * 2 ^ 60`: period at
least 217,976,794,617 and at least 137,528,045,312 odd points. -/
theorem period_ge_of_segmentBound (hV : VerifiedBelow (2075 * 2 ^ 60))
    (hS : SegmentBound (2075 * 2 ^ 60) (3781 * 2 ^ 60)) {n p : ℕ} (hn : 2 < n) (hp : 0 < p)
    (hper : T₁^[p] n = n) : 217976794617 ≤ p ∧ 137528045312 ≤ oddCount n p := by
  obtain ⟨hK, hpos, hlt⟩ := cycle_window (X₀ := 2 ^ 71) (by norm_num)
    (verifiedBelow_mono (by norm_num) hV) hn hp hper
  have hid := cycle_log_identity (n := n) (p := p) (by omega) hper
  have h3 := three_mul_corr_lt_recipSum (n := n) (p := p) (by omega) hK
  have hs := hS n p hp hper (cycle_elem_ge_of_verified hV hn hp hper)
  have hY : (0 : ℝ) < ((3781 * 2 ^ 60 : ℕ) : ℝ) := by positivity
  have h4 := mul_lt_mul_of_pos_left h3 hY
  have hlt' : 3 * ((3781 * 2 ^ 60 : ℕ) : ℝ) *
      ((p : ℝ) * Real.log 2 - (oddCount n p : ℝ) * Real.log 3) < oddCount n p := by
    rw [hid]
    linarith
  rcases bracket_dichotomy (a := 103768467013) (b := 65470613321) (p := 114208327604)
      (q := 72057431991) (X₀ := 2 ^ 71) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by exact_mod_cast certA_left) (by exact_mod_cast certA_gap)
      (by exact_mod_cast certA_far) hK hpos hlt with ⟨t, ht, hL, hKt, -⟩ | ⟨hKge, hLge⟩
  · exact (not_exact_ratio hL hKt (by exact_mod_cast certA_excl) hlt').elim
  · constructor <;> omega

/-- The same conclusion in the form of `HercherCor29`. -/
theorem hercherCor29_of_segmentBound (hV : VerifiedBelow (2075 * 2 ^ 60))
    (hS : SegmentBound (2075 * 2 ^ 60) (3781 * 2 ^ 60)) : HercherCor29 :=
  fun n p hn hp hper => by
    have := (period_ge_of_segmentBound hV hS hn hp hper).2
    omega

end Cycles
end Collatz
