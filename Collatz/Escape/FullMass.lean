import Collatz.Escape.Full

/-!
# A single mass test for the original conjecture

The sum counts one reciprocal per least start of a component avoiding 1.
A nontrivial cycle and an escape both contribute. Convergence is proved
without an assumption about either. Vanishing remains open.
-/

noncomputable section
namespace Collatz.Escape
open Cycles Finset Filter
open scoped Classical Topology

def fullMass (B n : ℕ) : ℝ := ∑ x ∈ unresolved B n, 1/(x:ℝ)

def obstruction (x : ℕ) : ℝ :=
  if 1 < x ∧ ∀ n, unjoined x n then 1/(x:ℝ) else 0

theorem obstruction_nonneg (x : ℕ) : 0 ≤ obstruction x := by
  unfold obstruction
  split <;> positivity

private theorem unjoined_inj {s : Finset ℕ} {n : ℕ}
    (h : ∀ x ∈ s, 0 < x ∧ unjoined x n) : Set.InjOn (T₁^[n]) ↑s := by
  intro x hx y hy he
  obtain ⟨xp,xu⟩ := h x hx
  obtain ⟨yp,yu⟩ := h y hy
  exact le_antisymm (le_of_not_gt fun lt => xu y yp lt n n le_rfl le_rfl he)
    (le_of_not_gt fun lt => yu x xp lt n n le_rfl le_rfl he.symm)

theorem obstruction_summable : Summable obstruction := by
  apply summable_of_sum_le obstruction_nonneg (c := tailCost 0)
  intro s
  unfold obstruction
  rw [← sum_filter]
  apply reciprocal_tail _ s.card 0
  · intro x hx
    have h := (mem_filter.mp hx).2.1
    simpa using (show 1 ≤ x by omega)
  · exact (card_filter_le _ _).trans (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_left (by decide) _))
  · apply unjoined_inj
    intro x hx
    obtain ⟨_,hl,hu⟩ := mem_filter.mp hx
    exact ⟨by omega,hu _⟩

/-- A least counterexample contributes at least the reciprocal of the first
failed input, at every date whose starting range contains that input. -/
theorem failed_lower {x B n : ℕ} (hx : 0 < x) (hr : ¬ReachesOne x) (hb : x ≤ B) :
    1/(x:ℝ) ≤ fullMass B n := by
  obtain ⟨y,hy,le,_,hu⟩ := permanent_obstruction hx hr
  have hm : y ∈ unresolved B n := mem_filter.mpr ⟨mem_Icc.mpr ⟨hy,le.trans hb⟩,hu n⟩
  exact (one_div_le_one_div_of_le (by positivity : 0 < (y:ℝ))
    (by exact_mod_cast le : (y:ℝ) ≤ x)).trans
      (single_le_sum (f := fun i : ℕ => 1/(i:ℝ)) (fun _ _ => by positivity) hm)

theorem full_cert {X B n : ℕ} (hb : B ≤ X) (h : fullMass X n < 1/(B:ℝ)) :
    VerifiedBelow (B+1) := by
  intro x hx hl
  by_contra hr
  have hle : x ≤ B := by omega
  exact h.not_ge ((one_div_le_one_div_of_le (by positivity : 0 < (x:ℝ))
    (by exact_mod_cast hle : (x:ℝ) ≤ B)).trans (failed_lower hx hr (hle.trans hb)))

private theorem finite_lower {s : Finset ℕ} {B n : ℕ} (hb : ∀ x ∈ s, x ≤ B) :
    ∑ x ∈ s, obstruction x ≤ fullMass B n := by
  unfold obstruction fullMass
  rw [← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro x hx
  obtain ⟨hs,hl,hu⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hb x hs⟩,hu n⟩

private theorem settles (A : ℕ) :
    ∀ᶠ n in atTop, ∀ x ∈ Icc 2 A, unjoined x n → ∀ m, unjoined x m := by
  apply (eventually_all_finset _).2
  intro x _
  by_cases h : ∀ n, unjoined x n
  · exact Eventually.of_forall fun _ _ => h
  obtain ⟨m,hm⟩ := not_forall.mp h
  filter_upwards [eventually_ge_atTop m] with n hn hu
  exact (hm (unjoined_anti hn hu)).elim

private theorem full_tail {n B : ℕ} (hb : B ≤ 3^n) (j : ℕ) :
    ∑ x ∈ (unresolved B n).filter (fun x => ¬x < 2^(38*j)), 1/(x:ℝ) ≤ tailCost j := by
  apply reciprocal_tail _ n j
  · exact fun _ hx => Nat.le_of_not_lt (mem_filter.mp hx).2
  · apply (card_filter_le _ _).trans
    apply (card_filter_le _ _).trans
    rw [Nat.card_Icc]
    omega
  · apply unjoined_inj
    intro x hx
    obtain ⟨hl,hu⟩ := mem_filter.mp (mem_filter.mp hx).1
    exact ⟨lt_trans (by decide : 0 < 1) (mem_Icc.mp hl).1,hu⟩

/-- Uniform for changing upper bounds, even when they decrease at some dates. -/
theorem full_limit {B : ℕ → ℕ} (ht : Tendsto B atTop atTop) (hb : ∀ n, B n ≤ 3^n) :
    Tendsto (fun n => fullMass (B n) n) atTop (𝓝 (∑' x, obstruction x)) := by
  apply tendsto_order.2
  constructor
  · intro b lt
    obtain ⟨k,hk⟩ := (obstruction_summable.hasSum.eventually_const_lt lt).exists
    filter_upwards [ht.eventually (eventually_ge_atTop (k.sup id))] with n hn
    exact hk.trans_le (finite_lower (fun x hx => (le_sup (f := id) hx).trans hn))
  · intro b lt
    obtain ⟨j,hj⟩ := (tailCost_zero.eventually_lt_const (sub_pos.mpr lt)).exists
    filter_upwards [settles (2^(38*j))] with n hn
    unfold fullMass
    rw [← sum_filter_add_sum_filter_not _ (fun x => x < 2^(38*j))]
    have hsmall : ∑ x ∈ (unresolved (B n) n).filter (fun x => x < 2^(38*j)),
        1/(x:ℝ) ≤ ∑' x, obstruction x := by
      refine le_trans ?_ (obstruction_summable.sum_le_tsum
        ((unresolved (B n) n).filter (fun x => x < 2^(38*j))) (fun i _ => obstruction_nonneg i))
      apply sum_le_sum
      intro x hx
      obtain ⟨ha,hl⟩ := mem_filter.mp hx
      obtain ⟨hi,hu⟩ := mem_filter.mp ha
      have hp := (mem_Icc.mp hi).1
      rw [obstruction, if_pos ⟨hp,hn x (mem_Icc.mpr ⟨hp,hl.le⟩) hu⟩]
    exact (add_le_add hsmall (full_tail (hb n) j)).trans_lt (by linarith)

theorem obstruction_zero_iff : (∑' x, obstruction x) = 0 ↔ Conjecture := by
  constructor
  · intro h x hx
    by_contra hr
    obtain ⟨y,hy,_,_,hu⟩ := permanent_obstruction hx hr
    have hl := obstruction_summable.le_tsum y (fun i _ => obstruction_nonneg i)
    rw [obstruction,if_pos ⟨hy,hu⟩,h] at hl
    exact hl.not_gt (by positivity)
  · intro h
    have hz : obstruction = fun _ => 0 := by
      funext x
      unfold obstruction
      split
      · rename_i hw
        obtain ⟨n,hn⟩ := full_trace_iff.mpr h x
        have hm : x ∈ unresolved x n := mem_filter.mpr ⟨mem_Icc.mpr ⟨hw.1,le_rfl⟩,hw.2 n⟩
        simp [hn] at hm
      · rfl
    rw [hz,tsum_zero]

theorem full_zero_iff {B : ℕ → ℕ} (ht : Tendsto B atTop atTop) (hb : ∀ n, B n ≤ 3^n) :
    Tendsto (fun n => fullMass (B n) n) atTop (𝓝 0) ↔ Conjecture := by
  rw [← obstruction_zero_iff]
  exact ⟨fun h => tendsto_nhds_unique (full_limit ht hb) h,fun h => h ▸ full_limit ht hb⟩

end Collatz.Escape
