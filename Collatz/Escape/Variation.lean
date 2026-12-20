import Collatz.Escape.Rows

/-! # Finite variation and convergence of the full inverse row

Moving the box of destinations can introduce weight at a new date.
All increases come from paths starting outside an exponentially growing
interval. The reciprocal tail pays for all of these increases together. -/

noncomputable section
namespace Collatz.Escape
open Finset Filter Cycles Real
open scoped Topology

private theorem early_box {n j x : ℕ} (h : 76*j ≤ n) (hx : x < 2^(38*j)) :
    T₁^[n] x ≤ 3^n := by
  apply (upper_endpoint x n).trans
  calc
    _ ≤ 2^n * 2^(38*j) := Nat.mul_le_mul_left _ hx.le
    _ = 2^(n-76*j) * (2^114)^j := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega
    _ ≤ 3^(n-76*j) * (3^76)^j :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
    _ = 3^n := by rw [← pow_mul, ← pow_add, Nat.sub_add_cancel h]

/-- Restrict the maximum at every destination to starts x ≤ X. -/
def cut (n X : ℕ) : ℝ :=
  ∑ y ∈ targets n, fiberMax ((inputs n).filter (fun x => x ≤ X)) (T₁^[n])
    (fun x => score x n) y

theorem cut_le (n X : ℕ) : cut n X ≤ Q n := by
  obtain ⟨s, hs, hb, hi, he⟩ :=
    fibers_attained ((inputs n).filter (fun x => x ≤ X)) (targets n)
      (T₁^[n]) (fun x => score x n)
  unfold cut
  rw [he]
  exact sum_le_fibers (inputs n) (targets n) s (T₁^[n]) (fun x => score x n)
    (hs.trans (filter_subset _ _)) hb hi

/-- One truncated row controls the same date, and also later dates once
every small start lies in the earlier destination box. -/
theorem cut_controls {n m j X : ℕ} (hn : n ≤ m) (h : n = m ∨ 76*j ≤ n)
    (hX : 2^(38*j) ≤ X) : Q m ≤ cut n X + tailCost j := by
  obtain ⟨s, hs, hb0, hi, he⟩ :=
    fibers_attained (inputs m) (targets m) (T₁^[m]) (fun x => score x m)
  unfold Q row V cut
  rw [he, ← sum_filter_add_sum_filter_not s (fun x => x < 2^(38*j))]
  have sz : s.card ≤ 3^m := by
    have bd := card_le_card_of_injOn (T₁^[m]) (t := targets m) (fun x hx => hb0 x hx) hi
    simpa [targets] using bd
  apply add_le_add _ (score_tail j sz hi)
  let a := s.filter (fun x => x < 2^(38*j))
  have hp (x : ℕ) (hx : x ∈ a) : 0 < x := (mem_Icc.mp (hs (mem_filter.mp hx).1)).1
  have hb (x : ℕ) (hx : x ∈ a) : T₁^[n] x ∈ targets n := by
    rcases h with rfl | hbox
    · exact hb0 x (mem_filter.mp hx).1
    · exact mem_Icc.mpr ⟨iterate_T₁_pos (hp x hx) n, early_box hbox (mem_filter.mp hx).2⟩
  have ha : a ⊆ (inputs n).filter (fun x => x ≤ X) := fun x hx =>
    mem_filter.mpr ⟨input_of_target (hp x hx) (hb x hx), (mem_filter.mp hx).2.le.trans hX⟩
  have inj : Set.InjOn (T₁^[n]) ↑a := by
    intro x hx y hy eq
    apply hi (mem_filter.mp hx).1 (mem_filter.mp hy).1
    rw [← Nat.sub_add_cancel hn, Function.iterate_add_apply, Function.iterate_add_apply, eq]
  exact (sum_le_sum (s := a) (fun x _ => score_anti x hn)).trans
    (sum_le_fibers _ _ a _ _ ha hb inj)

/-- All later rows are bounded by the current row plus one geometric error. -/
theorem Q_later {n m j : ℕ} (h : 76*j ≤ n) (hn : n ≤ m) :
    Q m ≤ Q n + tailCost j :=
  (cut_controls hn (Or.inr h) le_rfl).trans (add_le_add_left (cut_le _ _) _)

/-- A uniform X^(-1/50) bound stated using only integer powers. -/
theorem cut_power (n X : ℕ) (hx : 0 < X) :
    (X:ℝ) * (Q n - cut n X)^50 ≤ 940^50 := by
  let j := Nat.log (2^38) X
  have low : 2^(38*j) ≤ X := by
    rw [pow_mul]
    exact Nat.pow_log_le_self _ hx.ne'
  have high : (X:ℝ) ≤ ((2:ℝ)^38)^(j+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)^38) X).le
  have gap : Q n - cut n X ≤ tailCost j := by
    linarith [cut_controls (le_refl n) (Or.inl rfl) low]
  have p := pow_le_pow_left₀ (sub_nonneg.mpr (cut_le n X)) gap 50
  calc
    _ ≤ ((2:ℝ)^38)^(j+1) * (tailCost j)^50 :=
      mul_le_mul high p (pow_nonneg (sub_nonneg.mpr (cut_le n X)) 50) (by positivity)
    _ = ((2:ℝ)^38 * (75/128:ℝ)^50)^j * (2^38 * 552^50) := by
      unfold tailCost
      rw [pow_succ, mul_pow, mul_pow, ← pow_mul (75/128:ℝ) j 50, Nat.mul_comm j 50,
        pow_mul (75/128:ℝ) 50 j]
      ring
    _ ≤ 1 * (2^38 * (552:ℝ)^50) :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) (by norm_num)) (by positivity)
    _ ≤ _ := by norm_num

private theorem cost_block (n : ℕ) :
    ∑ i ∈ range (76*n), tailCost (i/76) = 76 * ∑ k ∈ range n, tailCost k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ tailCost n, mul_add]
    congr 1
    calc
      _ = ∑ _i ∈ range 76, tailCost n := by
        apply sum_congr rfl
        intro i hi
        have h := mem_range.mp hi
        rw [show (76*n+i)/76 = n by omega]
      _ = _ := by simp

private theorem cost_bound (n : ℕ) :
    ∑ i ∈ range n, tailCost (i/76) ≤ 110000 := by
  calc
    _ ≤ ∑ i ∈ range (76*n), tailCost (i/76) := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      intro i _ _
      unfold tailCost
      positivity
    _ = 76 * ∑ k ∈ range n, tailCost k := cost_block n
    _ ≤ _ := by
      unfold tailCost
      rw [← mul_sum]
      have prod := geom_sum_mul (75/128:ℝ) n
      have hp : 0 ≤ (75/128:ℝ)^n := by positivity
      linarith

/-- Total variation is finite without assuming a single trajectory is bounded. -/
theorem Q_variation : Summable (fun n => |Q (n+1) - Q n|) := by
  apply summable_of_sum_range_le (c := 220000 + Q 0) (fun n => abs_nonneg _)
  intro n
  calc
    _ ≤ ∑ i ∈ range n, (2*tailCost (i/76) - (Q (i+1) - Q i)) := by
      apply sum_le_sum
      intro i _
      have h := Q_later (Nat.mul_div_le i 76) (Nat.le_succ i)
      have hp : 0 ≤ tailCost (i/76) := by unfold tailCost; positivity
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ ≤ _ := by
      rw [sum_sub_distrib, ← mul_sum, sum_range_sub]
      have hn : 0 ≤ Q n := row_nonneg n _
      linarith [cost_bound n]

/-- Existence of the limit is unconditional. Its vanishing remains open. -/
theorem Q_converges : ∃ L : ℝ, 0 ≤ L ∧ Tendsto Q atTop (𝓝 L) := by
  have hnorm : Summable (fun n => ‖Q (n+1) - Q n‖) := by
    simpa only [Real.norm_eq_abs] using Q_variation
  have h := hnorm.of_norm.tendsto_sum_tsum_nat.add_const (Q 0)
  simp only [sum_range_sub, sub_add_cancel] at h
  exact ⟨_, ge_of_tendsto h (Eventually.of_forall (fun n => row_nonneg n _)), h⟩

theorem subsequence_iff (f : ℕ → ℕ) (hf : Tendsto f atTop atTop) :
    Tendsto (fun i => Q (f i)) atTop (𝓝 0) ↔ NoDivergentOrbits := by
  rw [← Q_zero_iff]
  refine ⟨fun h => ?_, fun h => h.comp hf⟩
  obtain ⟨L, _, ht⟩ := Q_converges
  exact (tendsto_nhds_unique (ht.comp hf) h : L = 0) ▸ ht

end Collatz.Escape
end
