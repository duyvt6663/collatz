import Collatz.Escape.Best

/-!
# The fixed corrected-height test

At each date use one start per retained destination. Once a start fails the
duration comparison or the score cutoff it cannot return. The finite list
stabilizes exactly, even when a limiting score equals the cutoff.
-/

namespace Collatz.Escape
open Cycles Filter Finset
open scoped Topology

noncomputable section
open scoped Classical

/-- Win at date n and have corrected height at most B for positive B. -/
def qualified (B x n : ℕ) : Prop := competes x n ∧ 1 / (B:ℝ) ≤ score x n

/-- The finite list of starts, with ties resolved by the least start. -/
def retained (B n : ℕ) : Finset ℕ := (Icc 1 B).filter (fun x => qualified B x n)

theorem qualified_anti {B x n m : ℕ} (h : n ≤ m) (a : qualified B x m) :
    qualified B x n := ⟨competes_anti h a.1, a.2.trans (score_anti x h)⟩

theorem retained_anti (B : ℕ) : Antitone (retained B) := by
  intro n m h x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,qualified_anti h (mem_filter.mp hx).2⟩

/-- No destination is counted twice. -/
theorem retained_unique {B n x y : ℕ} (hx : x ∈ retained B n) (hy : y ∈ retained B n)
    (e : T₁^[n] x = T₁^[n] y) : x = y := by
  obtain ⟨hx,hq⟩ := mem_filter.mp hx
  obtain ⟨hy,hr⟩ := mem_filter.mp hy
  exact unique_canon (mem_Icc.mp hx).1 (mem_Icc.mp hy).1 hq.1.1 hr.1.1 e

theorem qualified_all_iff {B x : ℕ} :
    (∀ n, qualified B x n) ↔ (∀ n, competes x n) ∧ 1 / (B:ℝ) ≤ limitScore x := by
  constructor
  · intro h
    exact ⟨fun n => (h n).1, ge_of_tendsto' (score_limit x) (fun n => (h n).2)⟩
  · rintro ⟨hc,hs⟩ n
    exact ⟨hc n,hs.trans (le_of_tendsto (score_limit x)
      ((eventually_ge_atTop n).mono fun _ hn => score_anti x hn))⟩

/-- For a fixed cutoff, the count and the identities of the starts stabilize. -/
theorem retained_stable (B : ℕ) :
    ∀ᶠ n in atTop, retained B n = (Icc 1 B).filter (fun x =>
      (∀ k, competes x k) ∧ 1 / (B:ℝ) ≤ limitScore x) := by
  have h : ∀ᶠ n in atTop, ∀ x ∈ Icc 1 B, qualified B x n ↔
      (∀ k, competes x k) ∧ 1 / (B:ℝ) ≤ limitScore x := by
    apply (eventually_all_finset _).2
    intro x _
    rw [← qualified_all_iff]
    by_cases a : ∀ k, qualified B x k
    · exact Eventually.of_forall fun n => ⟨fun _ => a,fun e => e n⟩
    obtain ⟨m,hm⟩ := not_forall.mp a
    filter_upwards [eventually_ge_atTop m] with n hn
    exact ⟨fun e => (hm (qualified_anti hn e)).elim,fun e => e n⟩
  filter_upwards [h] with n hn
  exact filter_congr hn

/-- Sum the reciprocal corrected heights of the retained destinations. -/
def retainedMass (B n : ℕ) : ℝ := ∑ x ∈ retained B n, score x n

theorem retainedMass_anti (B : ℕ) : Antitone (retainedMass B) := by
  intro n m h
  unfold retainedMass
  exact (sum_le_sum (fun x _ => score_anti x h)).trans
    (sum_le_sum_of_subset_of_nonneg (retained_anti B h) (fun x _ _ => score_nonneg x n))

theorem retainedMass_limit (B : ℕ) :
    Tendsto (retainedMass B) atTop
      (𝓝 (∑ x ∈ (Icc 1 B).filter (fun x =>
        (∀ k, competes x k) ∧ 1 / (B:ℝ) ≤ limitScore x), limitScore x)) := by
  refine (tendsto_finsetSum (f := score) _ (fun x _ => score_limit x)).congr' ?_
  filter_upwards [retained_stable B] with n hn
  rw [retainedMass, hn]

/-- For positive B the stabilized list is empty exactly when every start
has limiting score strictly below the tested threshold. -/
theorem retained_empty_iff {B : ℕ} (hb : 0 < B) :
    (∃ n, retained B n = ∅) ↔ ∀ x, 0 < x → limitScore x < 1 / (B:ℝ) := by
  constructor
  · rintro ⟨n,hn⟩ x hx
    by_contra! h
    have hp := (show (0:ℝ) < 1 / (B:ℝ) by positivity).trans_le h
    obtain ⟨z,hz,_,hc,hxz⟩ := best_exists hx ((limitScore_pos hx).mp hp)
    have hzb : z ≤ B := by
      exact_mod_cast (one_div_le_one_div (by positivity : (0:ℝ) < B)
        (by positivity : (0:ℝ) < z)).mp ((h.trans hxz).trans (limitScore_bound z))
    have hm : z ∈ retained B n :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hz,hzb⟩,qualified_all_iff.mpr ⟨hc,h.trans hxz⟩ n⟩
    simp [hn] at hm
  · intro h
    obtain ⟨n,hn⟩ := (retained_stable B).exists
    refine ⟨n,hn.trans (eq_empty_of_forall_notMem ?_)⟩
    intro x hx
    obtain ⟨hm,_,hs⟩ := mem_filter.mp hx
    exact (h x (mem_Icc.mp hm).1).not_ge hs

/-- The all-cutoff criterion does not supply a bound for the required dates. -/
theorem retained_all_iff :
    (∀ B, ∃ n, retained B n = ∅) ↔ NoDivergentOrbits := by
  rw [bounded_iff]
  constructor
  · intro h x hx
    by_contra he
    have hp := (limitScore_pos hx).mpr he
    obtain ⟨B,hB⟩ := exists_nat_gt (1 / limitScore x)
    have hb : (0:ℝ) < B := (by positivity : 0 < 1 / limitScore x).trans hB
    have hlt := (retained_empty_iff (by exact_mod_cast hb : 0 < B)).mp (h B) x hx
    rw [lt_div_iff₀ hb, mul_comm] at hlt
    exact hlt.asymm ((div_lt_iff₀ hp).mp hB)
  · intro h B
    by_cases hb : 0 < B
    · apply (retained_empty_iff hb).mpr
      intro x hx
      have hz := tendsto_nhds_unique (score_limit x) (score_zero_of_bounded hx (h x hx))
      rw [hz]
      positivity
    · refine ⟨0,eq_empty_of_forall_notMem ?_⟩
      intro x hx
      obtain ⟨_,_⟩ := mem_Icc.mp (mem_filter.mp hx).1
      omega

theorem retained_eventually_empty_iff :
    (∀ B, ∀ᶠ n in atTop, retained B n = ∅) ↔ NoDivergentOrbits := by
  rw [← retained_all_iff]
  refine ⟨fun h B => (h B).exists, ?_⟩
  intro h B
  obtain ⟨m,hm⟩ := h B
  filter_upwards [eventually_ge_atTop m] with n hn
  exact subset_empty.mp ((retained_anti B hn).trans hm.subset)

end

/-- Executable form using only bounded loops and natural number comparisons. -/
def checkedRetained (B n : ℕ) : Finset ℕ :=
  (Icc 1 B).filter fun x =>
    2^n * T₁^[n] x ≤ 3^oddCount x n * B ∧
      ∀ y ∈ Icc 1 B, ∀ m ∈ range (2*n+1), T₁^[m] y = T₁^[n] x →
        3^oddCount y m * 2^n < 3^oddCount x n * 2^m ∨
          (m = n ∧ oddCount y m = oddCount x n ∧ x ≤ y)

private theorem tie_iff {x y n : ℕ} (hx : 0 < x) (hy : 0 < y)
    (e : T₁^[n] y = T₁^[n] x) : score y n = score x n ↔ oddCount y n = oddCount x n := by
  have hp : (0:ℝ) < T₁^[n] x := by exact_mod_cast iterate_T₁_pos hx n
  rw [score_eq hy, score_eq hx, e, div_eq_div_iff (by positivity) (by positivity)]
  constructor
  · intro h
    have he : (3:ℝ)^oddCount y n = 3^oddCount x n :=
      mul_right_cancel₀ (by positivity : (2:ℝ)^n * T₁^[n] x ≠ 0) h
    exact pow_right_injective₀ (by norm_num : (0:ℝ) < 3) (by norm_num) he
  · intro h
    rw [h]

/-- The finite integer calculation returns exactly the selected starts. -/
theorem retained_eq_checked (B n : ℕ) : retained B n = checkedRetained B n := by
  classical
  apply filter_congr
  intro x hx
  have hp : 0 < x := (mem_Icc.mp hx).1
  have hb := hp.trans_le (mem_Icc.mp hx).2
  have ht : (0:ℝ) < T₁^[n] x := by exact_mod_cast iterate_T₁_pos hp n
  have hs : 1 / (B:ℝ) ≤ score x n ↔ 2^n * T₁^[n] x ≤ 3^oddCount x n * B := by
    rw [score_eq hp, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    norm_cast
  rw [qualified, and_comm, ← hs]
  refine and_congr_right fun h => ?_
  rw [competes_iff_bounded hb h]
  have cmp (y m : ℕ) (hy : 0 < y) (e : T₁^[m] y = T₁^[n] x) :
      (score y m < score x n ∨ (m = n ∧ score y m = score x n ∧ x ≤ y)) ↔
      (3^oddCount y m * 2^n < 3^oddCount x n * 2^m ∨
        (m = n ∧ oddCount y m = oddCount x n ∧ x ≤ y)) := by
    refine or_congr (rival_lt_iff hp hy e) (and_congr_right fun he => ?_)
    subst m
    rw [tie_iff hp hy e]
  constructor
  · intro a y hy m hm e
    obtain ⟨hl,hu⟩ := mem_Icc.mp hy
    exact (cmp y m hl e).mp (a y m hl hu (Nat.le_of_lt_succ (mem_range.mp hm)) e)
  · intro a y m hy hu hm e
    exact (cmp y m hy e).mpr (a y (mem_Icc.mpr ⟨hy,hu⟩) m
      (mem_range.mpr (Nat.lt_succ_of_le hm)) e)

end Collatz.Escape
