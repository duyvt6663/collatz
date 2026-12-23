import Collatz.Cycles
import Collatz.MCycles.ManyBounds
import Collatz.MCycles.ManyRotate
import Mathlib.Order.Fin.Basic

/-!
# Cyclic valley decomposition of a primitive `T₁`-cycle

Extracts the `t` strict local minima (`v : Fin t → ℕ`) of an `m`-cycle in cyclic
order starting at a least valley, proves that the valley values are pairwise
distinct (`Function.Injective v`), derives the run-grouped logarithmic upper
bound `(p : ℝ) * log 2 - (K : ℝ) * log 3 < ∑ i : Fin t, 1 / (v i : ℝ)`, and
connects cyclic arcs directly to `ManyRise.Chain` and `ManyRise.oddCap`.
-/

namespace Collatz
namespace MCycles

open Finset

/-- Cyclic decomposition of a primitive `T₁`-cycle into `t` rise-and-fall legs
between its `t` pairwise distinct odd local minima. -/
structure CycleValleys (t x : ℕ) where
  pos : 0 < t
  p : ℕ
  p_pos : 0 < p
  per : T₁^[p] x = x
  v : Fin t → ℕ
  k : Fin t → ℕ
  l : Fin t → ℕ
  inj : Function.Injective v
  min_zero : ∀ i : Fin t, v ⟨0, pos⟩ ≤ v i
  legs : ∀ i : Fin t, TwoRise.Leg (v i) (v ⟨(i.1 + 1) % t, Nat.mod_lt _ pos⟩) (k i) (l i)
  period_eq : ∑ i : Fin t, (k i + l i) = p
  on_orbit : ∀ i : Fin t, ∃ u : ℕ, T₁^[u] x = v i

namespace CycleValleys

variable {t x : ℕ}

/-- Cyclic index shift around `Fin t`. -/
def shift (cv : CycleValleys t x) (i : Fin t) (u : ℕ) : Fin t :=
  ⟨(i.1 + u) % t, Nat.mod_lt _ cv.pos⟩

/-- Total odd steps `K = ∑ i, k i` around the cycle. -/
def K (cv : CycleValleys t x) : ℕ :=
  ∑ i : Fin t, cv.k i

lemma shift_zero (cv : CycleValleys t x) (i : Fin t) : cv.shift i 0 = i := by
  ext; simp [shift, Nat.mod_eq_of_lt i.2]

lemma shift_succ (cv : CycleValleys t x) (i : Fin t) (u : ℕ) :
    cv.shift i (u + 1) = cv.shift (cv.shift i u) 1 := by
  ext
  simp only [shift]
  rw [← Nat.add_assoc, ← Nat.mod_add_mod]

lemma shift_one_leg (cv : CycleValleys t x) (i : Fin t) :
    TwoRise.Leg (cv.v i) (cv.v (cv.shift i 1)) (cv.k i) (cv.l i) :=
  cv.legs i

lemma shift_period (cv : CycleValleys t x) (i : Fin t) : cv.shift i t = i := by
  ext
  simp only [shift, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

lemma valley_odd (cv : CycleValleys t x) (i : Fin t) : cv.v i % 2 = 1 :=
  (cv.legs i).first

lemma valley_pos (cv : CycleValleys t x) (i : Fin t) : 0 < cv.v i :=
  (cv.legs i).pos

lemma K_pos (cv : CycleValleys t x) : 0 < cv.K := by
  unfold K
  have h0 : ⟨0, cv.pos⟩ ∈ (Finset.univ : Finset (Fin t)) := Finset.mem_univ _
  exact lt_of_lt_of_le (cv.legs ⟨0, cv.pos⟩).up
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0)

/-- Under `VerifiedBelow X₀` (`2 < x`), every valley is at least `X₀`. -/
lemma valley_ge_of_verified (cv : CycleValleys t x) {X₀ : ℕ}
    (hV : VerifiedBelow X₀) (hx : 2 < x) (i : Fin t) : X₀ ≤ cv.v i := by
  obtain ⟨u, hu⟩ := cv.on_orbit i
  rw [← hu]
  exact Collatz.Cycles.cycle_elem_ge_of_verified hV hx cv.p_pos cv.per u

/-- Under `VerifiedBelow (2 ^ H₀)` (`1 ≤ H₀`, `2 < x`), every valley is strictly
above `2 ^ H₀` because valleys are odd while `2 ^ H₀` is even. -/
lemma valley_gt_two_pow_of_verified (cv : CycleValleys t x) {H₀ : ℕ}
    (hH₀ : 1 ≤ H₀) (hV : VerifiedBelow (2 ^ H₀)) (hx : 2 < x) (i : Fin t) :
    2 ^ H₀ < cv.v i := by
  have hge := cv.valley_ge_of_verified hV hx i
  have hodd := cv.valley_odd i
  have heven : (2 ^ H₀) % 2 = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hH₀
    rw [Nat.pow_add]
    omega
  omega

/-- Any `r` consecutive legs starting at valley `i` form a `ManyRise.Chain` with
floor `m` whenever `m ≤ cv.v ⟨0, cv.pos⟩`. -/
lemma arcChain_of_le (cv : CycleValleys t x) {m : ℕ} (hm : m ≤ cv.v ⟨0, cv.pos⟩)
    (i : Fin t) (r : ℕ) :
    ManyRise.Chain m r (cv.v i) (cv.v (cv.shift i r))
      (∑ u ∈ range r, cv.k (cv.shift i u))
      (∑ u ∈ range r, (cv.k (cv.shift i u) + cv.l (cv.shift i u))) := by
  induction r generalizing i with
  | zero =>
    rw [cv.shift_zero]
    simpa using ManyRise.Chain.nil (cv.v i)
  | succ r ih =>
    have hshift : ∀ u, cv.shift (cv.shift i 1) u = cv.shift i (u + 1) := by
      intro u
      ext
      simp only [shift]
      rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 u]
    have ih1 := ih (cv.shift i 1)
    have hS : ∑ u ∈ range (r + 1), cv.k (cv.shift i u) =
        cv.k i + ∑ u ∈ range r, cv.k (cv.shift (cv.shift i 1) u) := by
      rw [Finset.sum_range_succ', cv.shift_zero, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun u _ => by rw [hshift]
    have hD : ∑ u ∈ range (r + 1), (cv.k (cv.shift i u) + cv.l (cv.shift i u)) =
        cv.k i + cv.l i +
          ∑ u ∈ range r, (cv.k (cv.shift (cv.shift i 1) u) + cv.l (cv.shift (cv.shift i 1) u)) := by
      rw [Finset.sum_range_succ', cv.shift_zero, add_comm _ (cv.k i + cv.l i)]
      congr 1
      refine Finset.sum_congr rfl fun u _ => by rw [hshift]
    have hEnd : cv.v (cv.shift (cv.shift i 1) r) = cv.v (cv.shift i (r + 1)) := by
      rw [hshift]
    rw [hS, hD, ← hEnd]
    exact ManyRise.Chain.cons (le_trans hm (cv.min_zero i)) (cv.shift_one_leg i) ih1

/-- Full closed `ManyRise.Chain` around the cycle from the least valley. -/
lemma fullChain (cv : CycleValleys t x) :
    ManyRise.Chain (cv.v ⟨0, cv.pos⟩) t (cv.v ⟨0, cv.pos⟩) (cv.v ⟨0, cv.pos⟩) cv.K cv.p := by
  have h := cv.arcChain_of_le le_rfl ⟨0, cv.pos⟩ t
  rw [cv.shift_period] at h
  have hbij : ∀ (f : Fin t → ℕ), ∑ u ∈ range t, f (cv.shift ⟨0, cv.pos⟩ u) = ∑ i : Fin t, f i := by
    intro f
    rw [← Fin.sum_univ_eq_sum_range (fun u => f (cv.shift ⟨0, cv.pos⟩ u)) t]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    ext
    simp [shift, Nat.mod_eq_of_lt i.2]
  rw [hbij cv.k, hbij (fun i => cv.k i + cv.l i), cv.period_eq] at h
  exact h

/-- `ManyRise.constrain` applies directly to `cv`, giving `cv.K < ManyRise.oddCap t`. -/
lemma constraints (cv : CycleValleys t x) (hx : 2 < x) :
    ManyRise.Constraints t (cv.v ⟨0, cv.pos⟩) cv.K cv.p := by
  refine ManyRise.constrain cv.fullChain cv.pos ?_
  obtain ⟨u, hu⟩ := cv.on_orbit ⟨0, cv.pos⟩
  rw [← hu]
  exact ManyRise.avoids hx cv.p_pos cv.per u

/-- Individual leg logarithmic bound `< 1 / (x : ℝ)` via `Leg.interval`. -/
lemma leg_log_exact {v₁ v₂ a b : ℕ} (A : TwoRise.Leg v₁ v₂ a b) :
    0 < ((a : ℝ) + b) * Real.log 2 - a * Real.log 3 + Real.log v₂ - Real.log v₁ ∧
      ((a : ℝ) + b) * Real.log 2 - a * Real.log 3 + Real.log v₂ - Real.log v₁ < 1 / (v₁ : ℝ) := by
  obtain ⟨h₁, h₂⟩ := A.interval
  have hv₁ : (0 : ℝ) < v₁ := by exact_mod_cast A.pos
  have l : (3 : ℝ) ^ a * v₁ < 2 ^ (a + b) * v₂ := by exact_mod_cast h₁
  have u : (2 : ℝ) ^ (a + b) * v₂ < 3 ^ a * ((v₁ : ℝ) + 1) := by exact_mod_cast h₂
  have hv₂ : (0 : ℝ) < v₂ := pos_of_mul_pos_right
    ((show 0 < (3 : ℝ) ^ a * v₁ by positivity).trans l) (by positivity)
  have lo := Real.log_lt_log (by positivity) l
  have hi := Real.log_lt_log (by positivity) u
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Nat.cast_add] at lo hi
  have err := Real.log_le_sub_one_of_pos (show 0 < ((v₁ : ℝ) + 1) / v₁ by positivity)
  rw [Real.log_div (by positivity) hv₁.ne', add_div, div_self hv₁.ne'] at err
  constructor <;> linarith only [lo, hi, err]

/-- **Run-grouped cycle log bounds**:
`0 < p * log 2 - K * log 3 < ∑ i : Fin t, 1 / (v i : ℝ)`. -/
theorem log_bounds (cv : CycleValleys t x) :
    0 < (cv.p : ℝ) * Real.log 2 - (cv.K : ℝ) * Real.log 3 ∧
      (cv.p : ℝ) * Real.log 2 - (cv.K : ℝ) * Real.log 3 <
        ∑ i : Fin t, 1 / (cv.v i : ℝ) := by
  have hleg := fun i : Fin t => leg_log_exact (cv.legs i)
  have hnext_sum : ∑ i : Fin t, Real.log (cv.v ⟨(i.1 + 1) % t, Nat.mod_lt _ cv.pos⟩) =
      ∑ i : Fin t, Real.log (cv.v i) := by
    refine Fintype.sum_bijective (fun i : Fin t => ⟨(i.1 + 1) % t, Nat.mod_lt _ cv.pos⟩) ?_ _ _
      (fun _ => rfl)
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
    intro i j hij
    have heq : (i.1 + 1) % t = (j.1 + 1) % t := congrArg Fin.val hij
    ext
    by_cases hi : i.1 + 1 < t <;> by_cases hj : j.1 + 1 < t
    · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at heq; omega
    · have : j.1 + 1 = t := by omega
      rw [Nat.mod_eq_of_lt hi, this, Nat.mod_self] at heq; omega
    · have : i.1 + 1 = t := by omega
      rw [Nat.mod_eq_of_lt hj, this, Nat.mod_self] at heq; omega
    · omega
  have htele : ∑ i : Fin t,
      (((cv.k i : ℝ) + cv.l i) * Real.log 2 - (cv.k i : ℝ) * Real.log 3 +
        Real.log (cv.v ⟨(i.1 + 1) % t, Nat.mod_lt _ cv.pos⟩) - Real.log (cv.v i)) =
      (cv.p : ℝ) * Real.log 2 - (cv.K : ℝ) * Real.log 3 := by
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [hnext_sum, ← Finset.sum_mul, ← Finset.sum_mul]
    have hp_cast : ∑ i : Fin t, ((cv.k i : ℝ) + cv.l i) = (cv.p : ℝ) := by
      rw [← cv.period_eq]; push_cast; rfl
    have hK_cast : ∑ i : Fin t, (cv.k i : ℝ) = (cv.K : ℝ) := by
      unfold K; push_cast; rfl
    rw [hp_cast, hK_cast]
    ring
  have h0 : ⟨0, cv.pos⟩ ∈ (Finset.univ : Finset (Fin t)) := Finset.mem_univ _
  constructor
  · rw [← htele]
    exact Finset.sum_pos' (fun i _ => (hleg i).1.le) ⟨⟨0, cv.pos⟩, h0, (hleg _).1⟩
  · rw [← htele]
    exact Finset.sum_lt_sum (fun i _ => (hleg i).2.le) ⟨⟨0, cv.pos⟩, h0, (hleg _).2⟩

end CycleValleys

private lemma recur_T₁ {y p : ℕ} (hr : T₁^[p] y = y) (i : ℕ) :
    T₁^[p + i] y = T₁^[i] y := by
  rw [Nat.add_comm p i, Function.iterate_add_apply, hr]

private lemma valley_shift {x : ℕ} (i q : ℕ) :
    TwoRise.Valley (T₁^[i] x) q ↔ TwoRise.Valley x (q + i) := by
  unfold TwoRise.Valley
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
    ← Function.iterate_add_apply,
    show q + 1 + i = q + i + 1 by omega,
    show q + 2 + i = q + i + 2 by omega]

/-- Extract a `CycleValleys t x` decomposition from `IsMCycle t x`. -/
noncomputable def extractCycleValleys {t x : ℕ} (hc : IsMCycle t x) : CycleValleys t x := by
  classical
  have hx : 0 < x := hc.1
  let p := Classical.choose hc.2
  obtain ⟨hp, hper, hnd, hcard⟩ := Classical.choose_spec hc.2
  let s₀ := (Finset.range p).filter fun q =>
    T₁^[q + 1] x < T₁^[q] x ∧ T₁^[q + 1] x < T₁^[q + 2] x
  have hs₀_nonempty : s₀.Nonempty := by
    obtain ⟨q, hq, hv⟩ := TwoRise.min_exists x p hx hp hper
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, hv⟩⟩
  have ht : 0 < t := by
    rw [← hcard]
    exact Finset.card_pos.mpr hs₀_nonempty
  have hmin_ex := Finset.exists_min_image s₀ (fun q => T₁^[q + 1] x) hs₀_nonempty
  let i₀ := Classical.choose hmin_ex
  have hi₀_mem : i₀ ∈ s₀ := (Classical.choose_spec hmin_ex).1
  have hi₀_min : ∀ q ∈ s₀, T₁^[i₀ + 1] x ≤ T₁^[q + 1] x := (Classical.choose_spec hmin_ex).2
  have hi₀_valley : TwoRise.Valley x i₀ := (Finset.mem_filter.mp hi₀_mem).2
  let y := T₁^[i₀] x
  have hper_x : ManyRise.Period t x p := ⟨hper, hnd, hcard⟩
  have hper_y : ManyRise.Period t y p := ManyRise.rotate hper_x hp i₀
  obtain ⟨hyr, hynd, hycard⟩ := hper_y
  let s := (Finset.range p).filter fun q =>
    T₁^[q + 1] y < T₁^[q] y ∧ T₁^[q + 1] y < T₁^[q + 2] y
  have hs_mem : ∀ q, q ∈ s ↔ q < p ∧ TwoRise.Valley y q := by
    intro q; simp only [s, Finset.mem_filter, Finset.mem_range, TwoRise.Valley]
  have hy0_valley : TwoRise.Valley y 0 := (valley_shift i₀ 0).mpr (by simpa using hi₀_valley)
  have h0_mem : 0 ∈ s := (hs_mem 0).mpr ⟨hp, hy0_valley⟩
  let d : Fin t ↪o ℕ := s.orderEmbOfFin hycard
  have hd_mem : ∀ i : Fin t, d i ∈ s := fun i => Finset.orderEmbOfFin_mem s hycard i
  have hd0 : d ⟨0, ht⟩ = 0 := by
    have hmem0 : 0 ∈ Set.range d := by
      rw [Finset.range_orderEmbOfFin s hycard]
      exact h0_mem
    rcases hmem0 with ⟨j, hj⟩
    have hle : d ⟨0, ht⟩ ≤ d j := d.monotone (Nat.zero_le j.1)
    omega
  let v : Fin t → ℕ := fun i => T₁^[d i + 1] y
  have hv_inj : Function.Injective v := by
    have hinj_y := (List.nodup_map_iff_inj_on List.nodup_range).mp hynd
    let idx : Fin t → ℕ := fun i => if d i + 1 = p then 0 else d i + 1
    have hidx_lt : ∀ i, idx i < p := by
      intro i
      have hlt := ((hs_mem (d i)).mp (hd_mem i)).1
      dsimp [idx]; split_ifs <;> omega
    have hidx_eq : ∀ i, T₁^[idx i] y = v i := by
      intro i
      simp only [idx, v]
      split_ifs with h
      · rw [h]; exact hyr.symm
      · rfl
    intro i j hij
    rw [← hidx_eq i, ← hidx_eq j] at hij
    have heq := hinj_y (idx i) (List.mem_range.mpr (hidx_lt i))
      (idx j) (List.mem_range.mpr (hidx_lt j)) hij
    have hdi := ((hs_mem (d i)).mp (hd_mem i)).1
    have hdj := ((hs_mem (d j)).mp (hd_mem j)).1
    have hdi_eq : d i = d j := by
      dsimp [idx] at heq
      split_ifs at heq <;> omega
    exact d.injective hdi_eq
  have hv_min : ∀ i : Fin t, v ⟨0, ht⟩ ≤ v i := by
    intro i
    change T₁^[d ⟨0, ht⟩ + 1] y ≤ T₁^[d i + 1] y
    rw [hd0, zero_add]
    have hdi := (hs_mem (d i)).mp (hd_mem i)
    have hval_x : TwoRise.Valley x (d i + i₀) := (valley_shift i₀ (d i)).mp hdi.2
    let r := (d i + i₀) % p
    have hr_lt : r < p := Nat.mod_lt _ hp
    have hdiv_eq : p * ((d i + i₀) / p) + r = d i + i₀ := Nat.div_add_mod (d i + i₀) p
    have hiter_eq : ∀ u, T₁^[d i + i₀ + u] x = T₁^[r + u] x := by
      intro u
      rw [← hdiv_eq, Nat.add_assoc, Nat.add_comm (p * ((d i + i₀) / p)) (r + u),
        Function.iterate_add_apply, Function.iterate_mul, Function.iterate_fixed hper]
    have hr_val : TwoRise.Valley x r := by
      unfold TwoRise.Valley at hval_x ⊢
      have h0eq := hiter_eq 0
      simp only [Nat.add_zero] at h0eq
      rw [← hiter_eq 1, ← h0eq, ← hiter_eq 2]
      exact hval_x
    have hr_mem : r ∈ s₀ := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, hr_val⟩
    have h1 : T₁^[1] y = T₁^[i₀ + 1] x := by
      change T₁^[1] (T₁^[i₀] x) = T₁^[i₀ + 1] x
      rw [← Function.iterate_add_apply, add_comm]
    have h2 : T₁^[d i + 1] y = T₁^[r + 1] x := by
      change T₁^[d i + 1] (T₁^[i₀] x) = T₁^[r + 1] x
      rw [← Function.iterate_add_apply, show d i + 1 + i₀ = d i + i₀ + 1 by omega,
        hiter_eq 1]
    rw [h1, h2]
    exact hi₀_min r hr_mem
  let nextDate : Fin t → ℕ := fun i => if h : i.1 + 1 < t then d ⟨i.1 + 1, h⟩ else p
  have hnext_gt : ∀ i : Fin t, d i < nextDate i := by
    intro i
    dsimp [nextDate]
    split_ifs with h
    · exact d.strictMono (show i < ⟨i.1 + 1, h⟩ from Nat.lt_succ_self i.1)
    · exact ((hs_mem (d i)).mp (hd_mem i)).1
  have hnext_val : ∀ i : Fin t, TwoRise.Valley y (nextDate i) := by
    intro i
    dsimp [nextDate]
    split_ifs with h
    · exact ((hs_mem _).mp (hd_mem ⟨i.1 + 1, h⟩)).2
    · unfold TwoRise.Valley
      rw [show p + 1 = p + (0 + 1) by omega, show p + 2 = p + (0 + 2) by omega,
        recur_T₁ hyr, recur_T₁ hyr, show T₁^[p] y = T₁^[0] y from hyr]
      exact hy0_valley
  have hnext_none : ∀ (i : Fin t) (q : ℕ), d i < q → q < nextDate i → ¬ TwoRise.Valley y q := by
    intro i q hlo hhi hvq
    have hqp : q < p := by
      dsimp [nextDate] at hhi
      split_ifs at hhi with h
      · exact lt_trans hhi ((hs_mem _).mp (hd_mem ⟨i.1 + 1, h⟩)).1
      · exact hhi
    have hqm : q ∈ Set.range d := by
      rw [Finset.range_orderEmbOfFin s hycard]
      exact (hs_mem q).mpr ⟨hqp, hvq⟩
    rcases hqm with ⟨j, rfl⟩
    have hij : i < j := d.lt_iff_lt.mp hlo
    have hj_lt : i.1 + 1 < t := lt_of_le_of_lt hij j.2
    dsimp [nextDate] at hhi
    rw [dif_pos hj_lt] at hhi
    have hle : d ⟨i.1 + 1, hj_lt⟩ ≤ d j := d.monotone (show i.1 + 1 ≤ j.1 from hij)
    omega
  have hnext_v : ∀ i : Fin t,
      T₁^[nextDate i + 1] y = v ⟨(i.1 + 1) % t, Nat.mod_lt _ ht⟩ := by
    intro i
    simp only [nextDate, v]
    split_ifs with h
    · have hfin : (⟨i.1 + 1, h⟩ : Fin t) = ⟨(i.1 + 1) % t, Nat.mod_lt _ ht⟩ := by
        ext
        exact (Nat.mod_eq_of_lt h).symm
      rw [hfin]
    · have heq : i.1 + 1 = t := by omega
      simp only [heq, Nat.mod_self, hd0, zero_add]
      exact recur_T₁ hyr 1
  have hleg_ex : ∀ i : Fin t,
      ∃ k l, TwoRise.Leg (v i) (v ⟨(i.1 + 1) % t, Nat.mod_lt _ ht⟩) k l ∧
        k + l = nextDate i - d i := by
    intro i
    obtain ⟨k, l, hL, hsum⟩ :=
      ManyRise.timed_between y (d i) (nextDate i) (hnext_gt i)
        ((hs_mem (d i)).mp (hd_mem i)).2 (hnext_val i) (hnext_none i)
    rw [hnext_v i] at hL
    exact ⟨k, l, hL, hsum⟩
  let k : Fin t → ℕ := fun i => Classical.choose (hleg_ex i)
  let l : Fin t → ℕ := fun i => Classical.choose (Classical.choose_spec (hleg_ex i))
  have hkl : ∀ i : Fin t,
      TwoRise.Leg (v i) (v ⟨(i.1 + 1) % t, Nat.mod_lt _ ht⟩) (k i) (l i) ∧
        k i + l i = nextDate i - d i :=
    fun i => Classical.choose_spec (Classical.choose_spec (hleg_ex i))
  have hperiod_sum : ∑ i : Fin t, (k i + l i) = p := by
    have hcongr : ∑ i : Fin t, (k i + l i) = ∑ i : Fin t, (nextDate i - d i) :=
      Finset.sum_congr rfl fun i _ => (hkl i).2
    have hrew : ∑ i : Fin t, (nextDate i - d i) =
        ∑ i : Fin t, (if hu : i.1 < t then nextDate ⟨i.1, hu⟩ - d ⟨i.1, hu⟩ else 0) :=
      Finset.sum_congr rfl fun i _ => by rw [dif_pos i.2]
    rw [hcongr, hrew, Fin.sum_univ_eq_sum_range
      (fun u => if hu : u < t then nextDate ⟨u, hu⟩ - d ⟨u, hu⟩ else 0) t]
    have htele : ∀ n ≤ t, (0 < n) →
        ∑ u ∈ range n, (if hu : u < t then nextDate ⟨u, hu⟩ - d ⟨u, hu⟩ else 0) =
          (if hn : n < t then d ⟨n, hn⟩ else p) - d ⟨0, ht⟩ := by
      intro n hnt hn0
      induction n with
      | zero => omega
      | succ n ih =>
        rcases Nat.eq_zero_or_pos n with rfl | hnpos
        · simp only [range_one, sum_singleton, dif_pos ht, nextDate, zero_add]
        · rw [Finset.sum_range_succ, ih (by omega) hnpos]
          have hnt' : n < t := by omega
          rw [dif_pos hnt', dif_pos hnt']
          have h1 : d ⟨0, ht⟩ ≤ d ⟨n, hnt'⟩ := d.monotone (Nat.zero_le n)
          have h2 : nextDate ⟨n, hnt'⟩ = if hn1 : n + 1 < t then d ⟨n + 1, hn1⟩ else p := rfl
          have h3 := hnext_gt ⟨n, hnt'⟩
          rw [h2] at h3 ⊢
          omega
    have hsum_range := htele t le_rfl ht
    rw [dif_neg (lt_irrefl t), hd0, Nat.sub_zero] at hsum_range
    exact hsum_range
  exact {
    pos := ht
    p := p
    p_pos := hp
    per := hper
    v := v
    k := k
    l := l
    inj := hv_inj
    min_zero := hv_min
    legs := fun i => (hkl i).1
    period_eq := hperiod_sum
    on_orbit := fun i => ⟨d i + 1 + i₀, by
      change T₁^[d i + 1 + i₀] x = T₁^[d i + 1] (T₁^[i₀] x)
      rw [Function.iterate_add_apply]⟩
  }

end MCycles
end Collatz
