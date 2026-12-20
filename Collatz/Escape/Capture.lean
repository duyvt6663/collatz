import Collatz.Escape.Variation

/-! # Which moving subsums have the same limit?

A selected row recovers the full limit exactly when each escaping start
eventually has its destination selected. Advancing samples to a common
date is one way to arrange this. A separate sufficient condition uses a
record score whose gains over the observation window are unbounded in the
limit. It allows all samples at or below their date to be dropped.
-/

noncomputable section
namespace Collatz.Escape
open Finset Filter Cycles
open scoped Topology

theorem row_complement {n : ℕ} {B : Finset ℕ} (hb : B ⊆ targets n) :
    row n (targets n \ B) = Q n - row n B := by
  unfold Q row
  exact sum_sdiff_eq_sub hb

/-- A moving set need not be an interval or a fixed list. -/
theorem capture_iff (B : ℕ → Finset ℕ) (hb : ∀ n, B n ⊆ targets n)
    {L : ℝ} (hL : Tendsto Q atTop (𝓝 L)) :
    Tendsto (fun n => row n (B n)) atTop (𝓝 L) ↔
      ∀ x : ℕ, 0 < x → ¬ BoundedPath x → ∀ᶠ n : ℕ in atTop, T₁^[n] x ∈ B n := by
  let R := fun n => targets n \ B n
  have hR (n : ℕ) : R n ⊆ targets n := sdiff_subset
  constructor
  · intro h x hx hu
    have hz : Tendsto (fun n => row n (R n)) atTop (𝓝 0) := by
      simp only [R, row_complement (hb _)]
      simpa using hL.sub h
    filter_upwards [(row_zero_iff R hR).mp hz x hx hu, eventually_in_box x] with n hn hy
    by_contra hmiss
    exact hn (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨iterate_T₁_pos hx n, hy⟩, hmiss⟩)
  · intro hit
    have hz := (row_zero_iff R hR).mpr (by
      intro x hx hu
      filter_upwards [hit x hx hu] with n hn
      exact fun he => (mem_sdiff.mp he).2 hn)
    have h := hL.sub hz
    simp only [R, row_complement (hb _), sub_sub_cancel, sub_zero] at h
    exact h

/-- At date N advance every sample between lo(N) and N to date N.
A set counts each destination only once. -/
def aligned (lo : ℕ → ℕ) (S : ℕ → Finset ℕ) (N : ℕ) : Finset ℕ :=
  targets N ∩ (Icc (lo N) N).biUnion (fun i => (S i).image (T₁^[N-i]))

theorem aligned_limit {L : ℝ} (hL : Tendsto Q atTop (𝓝 L))
    (lo : ℕ → ℕ) (S : ℕ → Finset ℕ)
    (hit : ∀ x : ℕ, 0 < x → ¬ BoundedPath x →
      ∀ᶠ N : ℕ in atTop, ∃ i ∈ Icc (lo N) N, T₁^[i] x ∈ S i) :
    Tendsto (fun N => row N (aligned lo S N)) atTop (𝓝 L) := by
  apply (capture_iff (aligned lo S) (fun _ => inter_subset_left) hL).mpr
  intro x hx hu
  filter_upwards [hit x hx hu, eventually_in_box x] with N hn hy
  obtain ⟨i, hi, he⟩ := hn
  refine mem_inter.mpr ⟨mem_Icc.mpr ⟨iterate_T₁_pos hx N, hy⟩,
    mem_biUnion.mpr ⟨i, hi, mem_image.mpr ⟨_, he, ?_⟩⟩⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (mem_Icc.mp hi).2]

/-- A general record criterion. At date i the increment M(i+1) - M(i)
is at most C/i. Every sufficiently late positive increment supplies a sample.
The window gains tend to infinity for each escaping start. -/
def RecordCover (lo : ℕ → ℕ) (S : ℕ → Finset ℕ) : Prop :=
  ∀ x : ℕ, 0 < x → ¬ BoundedPath x → ∃ (M : ℕ → ℝ) (C : ℝ), 0 ≤ C ∧
    Tendsto (fun N => M (N+1) - M (lo N)) atTop atTop ∧
    ∀ᶠ i : ℕ in atTop, M (i+1) - M i ≤ C / (i:ℝ) ∧
      (M i < M (i+1) → T₁^[i] x ∈ S i)

/-- No density assumption. A fixed bound on the total cost of low states
suffices because the gains tend to infinity. -/
theorem record_alignment {L : ℝ} (hL : Tendsto Q atTop (𝓝 L))
    {lo : ℕ → ℕ} (hlo : Tendsto lo atTop atTop) (hle : ∀ᶠ N in atTop, lo N ≤ N)
    {S : ℕ → Finset ℕ} (cover : RecordCover lo S) :
    Tendsto (fun N => row N (aligned lo (fun i => (S i).filter (fun y => i < y)) N))
      atTop (𝓝 L) := by
  apply aligned_limit hL
  intro x hx hu
  obtain ⟨M, C, hc, hg, hs⟩ := cover x hx hu
  obtain ⟨k, hk⟩ := eventually_atTop.1 hs
  filter_upwards [hle, hlo.eventually (eventually_ge_atTop k),
    hg.eventually (eventually_gt_atTop (C * tailCost 0))] with N hn hl big
  by_contra no
  have step (i : ℕ) (hi : i ∈ Ico (lo N) (N+1)) :
      M (i+1) - M i ≤ C * (1/(T₁^[i] x:ℝ)) := by
    obtain ⟨h1, h2⟩ := mem_Ico.mp hi
    obtain ⟨inc, recd⟩ := hk i (le_trans hl h1)
    by_cases hp : M i < M (i+1)
    · have low : T₁^[i] x ≤ i := by
        by_contra! nh
        exact no ⟨i, mem_Icc.mpr ⟨h1, by omega⟩, mem_filter.mpr ⟨recd hp, nh⟩⟩
      have yp := iterate_T₁_pos hx i
      rw [mul_one_div]
      exact inc.trans (div_le_div_of_nonneg_left hc (by positivity) (by exact_mod_cast low))
    exact (sub_nonpos.mpr (le_of_not_gt hp)).trans (by positivity)
  apply (not_le_of_gt big)
  have alt := orbit_tail hu (N+1) 0 (fun i _ => by
    simpa using (show 1 ≤ T₁^[i] x from iterate_T₁_pos hx i))
  calc
    _ = ∑ i ∈ Ico (lo N) (N+1), (M (i+1) - M i) := by
      rw [sum_Ico_eq_sub _ (by omega), sum_range_sub, sum_range_sub]
      ring
    _ ≤ ∑ i ∈ Ico (lo N) (N+1), C * (1/(T₁^[i] x:ℝ)) := sum_le_sum step
    _ ≤ ∑ i ∈ range (N+1), C * (1/(T₁^[i] x:ℝ)) := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun i hi => mem_range.mpr (mem_Ico.mp hi).2
      · intro i _ _; positivity
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left alt hc

end Collatz.Escape
end
