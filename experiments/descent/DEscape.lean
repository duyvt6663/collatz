import Collatz.Escape.Tail

/-! An unbounded path itself, beyond any chosen date, contains a state
whose shortcut multiplier is above one at every positive horizon. -/
namespace Descent
open Collatz Cycles Escape Filter
open scoped Topology

theorem odd_add (x i n : ℕ) :
    oddCount x (i+n) = oddCount x i + oddCount (T₁^[i] x) n := by
  induction n with
  | zero => simp [oddCount]
  | succ n ih =>
    rw [Nat.add_succ, oddCount_succ, oddCount_succ, ih, Nat.add_assoc,
      Nat.add_comm i n, Function.iterate_add_apply]

/-- The multiplicative part of a shortcut iterate, before the additive correction. -/
noncomputable def slope (x n : ℕ) : ℝ := (3:ℝ)^(oddCount x n) / 2^n

theorem slope_eq {x : ℕ} (hx : 0 < x) (n : ℕ) :
    slope x n = score x n * (T₁^[n] x:ℝ) := by
  have hp : 0 < (T₁^[n] x:ℝ) := by exact_mod_cast iterate_T₁_pos hx n
  rw [score_eq hx, slope]
  field_simp

theorem slope_add (x i n : ℕ) :
    slope x (i+n) = slope x i * slope (T₁^[i] x) n := by
  unfold slope
  rw [odd_add, pow_add, pow_add, div_mul_div_comm]

theorem slope_escape {x : ℕ} (hx : 0 < x) (hu : ¬ BoundedPath x) :
    Tendsto (slope x) atTop atTop := by
  have diverge : Tendsto (fun n : ℕ => T₁^[n] x) atTop atTop := by
    simpa only [Nat.cofinite_eq_atTop] using (path_inj hu).tendsto_cofinite
  have realdiv : Tendsto (fun n : ℕ => (T₁^[n] x:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_iff.mpr diverge
  refine tendsto_atTop_mono (fun i => ?_) (realdiv.const_mul_atTop
    (show 0 < Real.exp (-184) / (x:ℝ) by positivity))
  rw [slope_eq hx]
  exact mul_le_mul_of_nonneg_right (score_floor hx hu _) (by positivity)

theorem slope_zero {x : ℕ} (hx : 0 < x) (hb : BoundedPath x) :
    Tendsto (slope x) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := hb
  have top := (score_zero_of_bounded hx ⟨B,hB⟩).mul_const (B:ℝ)
  rw [zero_mul] at top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds top
    (fun i => by unfold slope; positivity) (fun i => ?_)
  rw [slope_eq hx]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hB i)) (score_nonneg _ _)

theorem slope_ne {x n : ℕ} (hn : 0 < n) : slope x n ≠ 1 := by
  intro he
  rw [slope, div_eq_iff (by positivity), one_mul] at he
  have he' : 3^(oddCount x n) = 2^n := by exact_mod_cast he
  have h := (show Nat.Coprime (2^n) (3^(oddCount x n)) from
    (show Nat.Coprime 2 3 by decide).pow _ _).eq_one_of_dvd (dvd_of_eq he'.symm)
  exact (Nat.one_lt_two_pow hn.ne').ne h.symm

/-- The fast witnesses occur on the given trajectory, however far along
    that trajectory the search is required to begin. -/
theorem fast_tail {x : ℕ} (hx : 0 < x) (hu : ¬ BoundedPath x) (N : ℕ) :
    ∃ i ≥ N, ∀ n : ℕ, 0 < n → 2^n < 3^(oddCount (T₁^[i] x) n) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((slope_escape hx hu).eventually
    (eventually_ge_atTop (slope x N)))
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image (Finset.Icc N (N+M)) (slope x)
    ⟨N,Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  have hn := (Finset.mem_Icc.mp hi).1
  refine ⟨i,hn,?_⟩
  intro n hpos
  have h : slope x i ≤ slope x (i+n) := by
    by_cases hle : i+n ≤ N+M
    · exact hmin _ (Finset.mem_Icc.mpr ⟨by omega,hle⟩)
    · exact (hmin N (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)).trans (hM _ (by omega))
  rw [slope_add] at h
  have hsp : 0 < slope x i := by unfold slope; positivity
  have strict := lt_of_le_of_ne ((le_mul_iff_one_le_right hsp).mp h) (slope_ne hpos).symm
  rw [slope, lt_div_iff₀ (by positivity), one_mul] at strict
  exact_mod_cast strict

theorem bounded_contracts {x : ℕ} (hx : 0 < x) (hb : BoundedPath x) :
    ∃ n : ℕ, 0 < n ∧ 3^(oddCount x n) < 2^n := by
  obtain ⟨n, hn, h⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((slope_zero hx hb).eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))).exists
  change slope x n < 1 at h
  rw [slope, div_lt_iff₀ (by positivity), one_mul] at h
  exact ⟨n,hn,by exact_mod_cast h⟩

theorem no_escape_iff :
    NoDivergentOrbits ↔ ∀ m : ℕ, 0 < m → ∃ n : ℕ, 0 < n ∧ 3^(oddCount m n) < 2^n := by
  rw [bounded_iff]
  constructor
  · exact fun h m hm => bounded_contracts hm (h m hm)
  · intro h x hx
    by_contra hu
    obtain ⟨i,_,hi⟩ := fast_tail hx hu 0
    obtain ⟨n,hn,hlt⟩ := h _ (iterate_T₁_pos hx i)
    exact (hi n hn).not_ge hlt.le

end Descent
