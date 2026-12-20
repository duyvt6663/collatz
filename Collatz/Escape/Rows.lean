import Collatz.Escape.Tail
import Collatz.Escape.Fibers

/-! # A moving-target test for the Collatz escape sum

At date n keep any subset of [1,3^n]. The sum of the largest weights at
the chosen destinations tends to zero precisely if every escaping orbit
eventually misses the selected sets. The sets may vary arbitrarily. -/

noncomputable section
namespace Collatz.Escape
open Finset Filter Cycles Real
open scoped Topology

/-- Positive starts that can possibly land in the full box. -/
def inputs (n : ℕ) : Finset ℕ := Icc 1 (6^n)

/-- The full box of destinations. -/
def targets (n : ℕ) : Finset ℕ := Icc 1 (3^n)

/-- Maximize separately at each destination, adding zero for empty fibers. -/
def V (n : ℕ) : ℕ → ℝ := fiberMax (inputs n) (T₁^[n]) (fun x => score x n)

/-- The sum on the selected destinations. -/
def row (n : ℕ) (B : Finset ℕ) : ℝ := ∑ y ∈ B, V n y

/-- The escape test of N2782. -/
def Q (n : ℕ) : ℝ := row n (targets n)

theorem input_of_target {n x : ℕ} (hx : 0 < x) (hy : T₁^[n] x ∈ targets n) :
    x ∈ inputs n := by
  refine mem_Icc.mpr ⟨hx, (lower_endpoint x n).trans ?_⟩
  have he : (6:ℕ)^n = 2^n*3^n := by rw [← mul_pow]; norm_num
  rw [he]
  exact Nat.mul_le_mul_left _ (mem_Icc.mp hy).2

theorem le_V {x n : ℕ} (hx : 0 < x) (hy : T₁^[n] x ∈ targets n) :
    score x n ≤ V n (T₁^[n] x) :=
  le_fiberMax (inputs n) (T₁^[n]) (fun u => score u n) x (input_of_target hx hy)

private theorem preimage (y n : ℕ) : T₁^[n] (2^n*y) = y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, Function.iterate_succ_apply,
        show T₁ (2*(2^n*y)) = 2^n*y by simp [T₁]]
    exact ih

/-- The finite implementation realizes the maximum over all positive preimages,
with exactly the weight used in the written test. -/
theorem V_spec {n y : ℕ} (hy : y ∈ targets n) :
    IsGreatest {v : ℝ | ∃ x : ℕ, 0 < x ∧ T₁^[n] x = y ∧
      v = (3:ℝ)^(oddCount x n) / (2^n * (y:ℝ))} (V n y) := by
  constructor
  · have yp : 0 < y := (mem_Icc.mp hy).1
    have hz := preimage y n
    obtain ⟨x, hx, he, hv⟩ := fiberMax_attained (inputs n) (T₁^[n])
      (fun x => score x n) y ⟨2^n*y, input_of_target (by positivity) (hz.symm ▸ hy),
        hz, score_nonneg _ _⟩
    have xp : 0 < x := (mem_Icc.mp hx).1
    refine ⟨x, xp, he, ?_⟩
    unfold V
    rw [hv, score_eq xp, he]
  · rintro _ ⟨x, hx, rfl, rfl⟩
    rw [← score_eq hx]
    exact le_V hx hy

theorem row_nonneg (n : ℕ) (B : Finset ℕ) : 0 ≤ row n B :=
  sum_nonneg (fun _ _ => fiberMax_nonneg _ _ _ _)

theorem score_le_row {n x : ℕ} {B : Finset ℕ} (hx : 0 < x)
    (hb : B ⊆ targets n) (hy : T₁^[n] x ∈ B) : score x n ≤ row n B :=
  (le_V hx (hb hy)).trans
    (single_le_sum (f := V n) (fun _ _ => fiberMax_nonneg _ _ _ _) hy)

/-- Discard large starts in any injective list, including tied winners. -/
theorem score_tail {s : Finset ℕ} {n : ℕ} (j : ℕ) (hc : s.card ≤ 3^n)
    (hi : Set.InjOn (T₁^[n]) ↑s) :
    ∑ x ∈ s with ¬ x < 2^(38*j), score x n ≤ tailCost j := by
  exact (sum_le_sum (fun x _ => score_bound x n)).trans
    (reciprocal_tail _ n j (fun x hx => Nat.le_of_not_lt (mem_filter.mp hx).2)
      ((card_le_card (filter_subset _ _)).trans hc)
      (hi.mono (fun _ hx => (mem_filter.mp hx).1)))

/-- A uniform estimate using a fixed finite list of starts. -/
theorem row_upper (n j : ℕ) (B : Finset ℕ) (hB : B ⊆ targets n) :
    row n B ≤ (∑ x ∈ Ico 1 (2^(38*j)), if T₁^[n] x ∈ B then score x n else 0)
      + tailCost j := by
  obtain ⟨s, hs, hb, hi, he⟩ := fibers_attained (inputs n) B (T₁^[n]) (fun x => score x n)
  unfold row V
  rw [he, ← sum_filter_add_sum_filter_not s (fun x => x < 2^(38*j))]
  have sz : s.card ≤ 3^n := by
    have bd := card_le_card_of_injOn (T₁^[n]) (t := targets n)
      (fun x hx => hB (hb x hx)) hi
    simpa [targets] using bd
  apply add_le_add _ (score_tail j sz hi)
  rw [← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => score_nonneg x n)
  intro x hx
  obtain ⟨h, hl⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Icc.mp (hs h)).1, hl⟩, hb x h⟩

/-- The criterion uses no regularity or nesting of the destination sets. -/
theorem row_zero_iff (B : ℕ → Finset ℕ) (hb : ∀ n, B n ⊆ targets n) :
    Tendsto (fun n => row n (B n)) atTop (𝓝 0) ↔
      ∀ x : ℕ, 0 < x → ¬ BoundedPath x → ∀ᶠ n : ℕ in atTop, T₁^[n] x ∉ B n := by
  constructor
  · intro h x hx hu
    filter_upwards [h.eventually_lt_const (show 0 < exp (-184) / (x:ℝ) by positivity)]
      with n hn
    exact fun hy => (not_lt_of_ge ((score_floor hx hu n).trans (score_le_row hx (hb n) hy))) hn
  intro miss
  let f := fun x n : ℕ => if T₁^[n] x ∈ B n then score x n else 0
  have hf (x : ℕ) (hx : 0 < x) : Tendsto (f x) atTop (𝓝 0) := by
    by_cases h : BoundedPath x
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (score_zero_of_bounded hx h) ?_ ?_
      · intro n; unfold f; split <;> first | exact score_nonneg x n | exact le_rfl
      · intro n; unfold f; split <;> first | exact score_nonneg x n | exact le_rfl
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [miss x hx h] with n hn
    simp [f,hn]
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall (fun n => ha.trans_le (row_nonneg n _)), ?_⟩
  intro ε he
  obtain ⟨j, hj⟩ := (tailCost_zero.eventually_lt_const (half_pos he)).exists
  have hsmall : Tendsto (fun n => ∑ x ∈ Ico 1 (2^(38*j)), f x n) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (f := f) (a := fun _ => (0:ℝ)) (Ico 1 (2^(38*j)))
      (fun x hx => hf x (mem_Ico.mp hx).1)
  filter_upwards [hsmall.eventually_lt_const (half_pos he)] with n hn
  exact (row_upper n j (B n) (hb n)).trans_lt ((add_lt_add hn hj).trans_eq (add_halves ε))

theorem Q_zero_iff : Tendsto Q atTop (𝓝 0) ↔ NoDivergentOrbits := by
  rw [bounded_iff]
  change Tendsto (fun n => row n (targets n)) atTop (𝓝 0) ↔ _
  rw [row_zero_iff targets (fun _ => Finset.Subset.refl _)]
  constructor
  · intro h x hx
    by_contra hu
    obtain ⟨n, hmiss, hin⟩ := ((h x hx hu).and (eventually_in_box x)).exists
    exact hmiss (mem_Icc.mpr ⟨iterate_T₁_pos hx n, hin⟩)
  · intro h x hx hu
    exact (hu (h x hx)).elim

end Collatz.Escape
end
