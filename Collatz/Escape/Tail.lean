import Collatz.Escape.Bands
import Collatz.Escape.Score

/-! # A uniform input tail and the cost of a nonrepeating orbit

A band of inputs around `2^k` permits counting images after `23j` steps whenever
`23j ≤ k` and `23j ≤ n`. Collect 38 consecutive bands, scale by the reciprocal
of the starting point, then sum the resulting geometric majorant. -/

namespace Collatz.Escape
open Finset Cycles Filter Real
open scoped Topology

private theorem earlier {s : Finset ℕ} {m n : ℕ} (h : m ≤ n)
    (inj : Set.InjOn (T₁^[n]) ↑s) : Set.InjOn (T₁^[m]) ↑s := by
  intro x hx y hy eq
  apply inj hx hy
  rw [← Nat.sub_add_cancel h, Function.iterate_add_apply, Function.iterate_add_apply, eq]

private theorem dyad (s : Finset ℕ) (k j : ℕ) (hk : 23*j ≤ k)
    (lo : ∀ x ∈ s, 2^k ≤ x) (hi : ∀ x ∈ s, x < 2^(k+1))
    (inj : Set.InjOn (T₁^[23*j]) ↑s) :
    ∑ x ∈ s, 1/(x:ℝ) ≤ 6 * (75/128:ℝ)^j := by
  let d := 2^(k-23*j)
  have de : 2^k = d * 2^(23*j) := by unfold d; rw [← pow_add, Nat.sub_add_cancel hk]
  have hc := wide_card s j (2*d) (by
    intro x hx
    simpa only [pow_succ' 2 k, de, mul_assoc] using hi x hx) inj
  have dk : (2:ℝ)^k = (d:ℝ) * 8388608^j := by
    have e : 2^k = d * 8388608^j := by
      rw [de, pow_mul]; norm_num
    exact_mod_cast e
  have hcr : (s.card:ℝ) ≤ 2*(d:ℝ) * (3*4915200^j) := by exact_mod_cast hc
  calc
    _ ≤ ∑ _x ∈ s, 1/(2:ℝ)^k := by
      apply sum_le_sum
      intro x hx
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast lo x hx)
    _ = (s.card:ℝ) / 2^k := by rw [sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity), dk, div_pow]
      refine hcr.trans (le_of_eq ?_)
      field_simp
      rw [show (4915200:ℝ) = 75*65536 by norm_num, show (8388608:ℝ) = 128*65536 by norm_num, mul_pow, mul_pow]
      ring

/-- Reciprocal weight on consecutive dyadic bands with distinct images at date 23j. -/
theorem band_group (s : Finset ℕ) (k j m : ℕ) (hk : 23*j ≤ k)
    (lo : ∀ x ∈ s, 2^k ≤ x) (hi : ∀ x ∈ s, x < 2^(k+m))
    (inj : Set.InjOn (T₁^[23*j]) ↑s) :
    ∑ x ∈ s, 1/(x:ℝ) ≤ m * (6 * (75/128:ℝ)^j) := by
  induction m generalizing s with
  | zero =>
    have e : s = ∅ := eq_empty_of_forall_notMem (fun x hx =>
      (Nat.not_lt_of_le (lo x hx)) (hi x hx))
    simp [e]
  | succ m ih =>
    rw [← sum_filter_add_sum_filter_not s (fun x => x < 2^(k+m)), Nat.cast_succ,
      add_mul, one_mul]
    refine add_le_add (ih _ (fun x hx => lo x (mem_filter.mp hx).1)
      (fun _ hx => (mem_filter.mp hx).2) (inj.mono fun _ hx => (mem_filter.mp hx).1)) ?_
    apply dyad _ (k+m) j (by omega)
    · exact fun _ hx => Nat.le_of_not_lt (mem_filter.mp hx).2
    · exact fun x hx => hi x (mem_filter.mp hx).1
    · exact inj.mono fun _ hx => (mem_filter.mp hx).1

/-- Ratio of successive groups of 38 bands. -/
noncomputable def tailCost (j : ℕ) : ℝ := 552 * (75/128:ℝ)^j

theorem tailCost_zero : Tendsto tailCost atTop (𝓝 0) := by
  unfold tailCost
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (75/128:ℝ) by norm_num) (by norm_num)).const_mul (552:ℝ)

private theorem tail_aux (s : Finset ℕ) (n j m : ℕ)
    (lo : ∀ x ∈ s, 2^(38*j) ≤ x) (hc : s.card ≤ 3^n)
    (stop : ∀ x ∈ s, x < 2^(38*(j+m)))
    (inj : Set.InjOn (T₁^[n]) ↑s) :
    ∑ x ∈ s, 1/(x:ℝ) ≤ tailCost j := by
  induction m generalizing s j with
  | zero =>
    have e : s = ∅ := eq_empty_of_forall_notMem (fun x hx =>
      (Nat.not_lt_of_le (lo x hx)) (stop x hx))
    rw [e, sum_empty]
    unfold tailCost
    positivity
  | succ m ih =>
    -- If the horizon is short, the number of destinations alone suffices.
    by_cases h : 23*j ≤ n
    case neg =>
      have card : (s.card:ℝ) ≤ (3:ℝ)^(23*j) := by
        exact_mod_cast hc.trans (Nat.pow_le_pow_right (by decide) (by omega : n ≤ 23*j))
      calc
        _ ≤ ∑ _x ∈ s, 1/(2:ℝ)^(38*j) := by
          apply sum_le_sum
          intro x hx
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast lo x hx)
        _ = (s.card:ℝ)/2^(38*j) := by rw [sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ (3:ℝ)^(23*j)/2^(38*j) := div_le_div_of_nonneg_right card (by positivity)
        _ ≤ (75/128:ℝ)^j := by
          rw [pow_mul, pow_mul, ← div_pow]
          exact pow_le_pow_left₀ (by positivity) (by norm_num) _
        _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 552)
    -- Otherwise count a group of 38 dyadic bands, then recurse above it.
    rw [← sum_filter_add_sum_filter_not s (fun x => x < 2^(38*(j+1)))]
    refine le_trans (add_le_add
      (band_group _ (38*j) j 38 (by omega) (fun x hx => lo x (mem_filter.mp hx).1)
        (fun x hx => by simpa only [Nat.mul_succ] using (mem_filter.mp hx).2)
        ((earlier h inj).mono (fun _ hx => (mem_filter.mp hx).1)))
      (ih _ (j+1) (fun _ hx => Nat.le_of_not_lt (mem_filter.mp hx).2)
        ((card_le_card (filter_subset _ _)).trans hc)
        (fun x hx => by rw [show j+1+m = j+m.succ by omega]; exact stop x (mem_filter.mp hx).1)
        (inj.mono fun _ hx => (mem_filter.mp hx).1))) ?_
    unfold tailCost
    rw [pow_succ]
    norm_num
    linarith [show (0:ℝ) ≤ (75/128:ℝ)^j by positivity]

/-- Uniform over horizons. No condition on parities or maximizing ties is needed. -/
theorem reciprocal_tail (s : Finset ℕ) (n j : ℕ)
    (lo : ∀ x ∈ s, 2^(38*j) ≤ x) (hc : s.card ≤ 3^n)
    (inj : Set.InjOn (T₁^[n]) ↑s) :
    ∑ x ∈ s, 1/(x:ℝ) ≤ tailCost j := by
  let m := s.sup id + 1
  apply tail_aux s n j m lo hc _ inj
  intro x hx
  have h : x ≤ s.sup id := le_sup (f := id) hx
  exact (Nat.lt_two_pow_self (n := x)).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold m; omega))

/-- Every finite prefix of a nonrepeating orbit has bounded reciprocal sum.
The bound improves when all states in the prefix are above a given floor. -/
theorem orbit_tail {x : ℕ} (hu : ¬ BoundedPath x) (n j : ℕ)
    (floor : ∀ i < n, 2^(38*j) ≤ T₁^[i] x) :
    ∑ i ∈ range n, 1/(T₁^[i] x:ℝ) ≤ tailCost j := by
  let f := fun i : ℕ => T₁^[i] x
  have inj : Function.Injective f := path_inj hu
  rw [← sum_image (f := fun y : ℕ => 1/(y:ℝ)) (g := f) inj.injOn]
  apply reciprocal_tail _ (n+x) j
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    exact floor i (mem_range.mp hi)
  · refine card_image_le.trans ?_
    rw [card_range]
    exact Nat.lt_two_pow_self.le.trans
      ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) n).trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  · intro y hy z hz eq
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    obtain ⟨l, _, rfl⟩ := mem_image.mp hz
    have e : n+x+i = n+x+l := inj (by
      change T₁^[n+x+i] x = T₁^[n+x+l] x
      rw [Function.iterate_add_apply T₁ (n+x) i, Function.iterate_add_apply T₁ (n+x) l]
      exact eq)
    rw [show i = l by omega]

theorem correction_upper {x : ℕ} (hx : 0 < x) (n : ℕ) :
    corr x n ≤ (∑ i ∈ range n, 1/(T₁^[i] x:ℝ)) / 3 := by
  unfold corr
  rw [div_eq_mul_inv, sum_mul]
  apply sum_le_sum
  intro i _
  have hp := iterate_T₁_pos hx i
  split
  · refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [add_sub_cancel_left]
    exact le_of_eq (by field_simp)
  · positivity

/-- A single unbounded path contributes a positive amount at every date. -/
theorem score_floor {x : ℕ} (hx : 0 < x) (hu : ¬ BoundedPath x) (n : ℕ) :
    exp (-184) / (x:ℝ) ≤ score x n := by
  have bound := orbit_tail hu n 0 (by
    intro i _
    simpa using (show 1 ≤ T₁^[i] x from iterate_T₁_pos hx i))
  rw [show tailCost 0 = 552 by norm_num [tailCost]] at bound
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [exp_le_exp]
  linarith [correction_upper hx n]

end Collatz.Escape
