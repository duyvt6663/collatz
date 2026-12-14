import Collatz.Statements
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Int.Star

/-!
# Long periods for nontrivial cycles of the shortcut map

Plan: `experiments/lean-cycles/PLAN.md` (lemma ids in brackets below). Constants:
`experiments/lean-cycles/constants.py` and `lean_certificates.py`.

For a cycle of `T₁` with period `L` and `K` odd points `x_i`, telescoping `log` around the cycle gives
`L log 2 - K log 3 = ∑ log (1 + 1/(3 x_i))` [B4]. If every `n < X₀` reaches 1, a nontrivial cycle has all
its points `≥ X₀` [A10], so `0 < L log 2 - K log 3 < K/(3 X₀)` [B8]. A Farey bracket `a/b < log₂ 3 < p/q`
with `p b - a q = 1` then forces either `L/K = p/q` or `K ≥ b + q` [D5], checked from 32-digit
enclosures of `log 2` and `log 3` [C1-C4, E*].

Main results [F1-F6], for `2 < n`, `0 < p`, `T₁^[p] n = n`, `K = oddCount n p`:
* [F1] `VerifiedBelow (2^71)` (Bařina 2025; [F1'] the project's `2075 * 2^60`, claim C06) gives
  `114208327604 ≤ p` and `72057431991 ≤ K`;
* [F2] with Hercher's Corollary 29 as a hypothesis, `217976794617 ≤ p` (claim C08);
* [F6] `VerifiedBelow (3781 * 2^60)` alone gives `217976794617 ≤ p`;
* [F3] `VerifiedBelow (28955 * 2^60)` alone gives `217976794617 ≤ p`, and [F4] with N13's window count as
  a hypothesis `1411629234715 ≤ p`;
* [F5] `VerifiedBelow (44247 * 2^60)` gives `1411629234715 ≤ p` with no counting.

Every lemma is proved; the only inputs are the hypotheses named in the statements.
-/

namespace Collatz
namespace Cycles

open Finset Real

/-! ## Definitions -/

/-- `K`: the number of odd values among `n, T₁ n, …, T₁^[L-1] n` (each `x % 2` is 0 or 1). -/
def oddCount (n L : ℕ) : ℕ := ∑ i ∈ range L, T₁^[i] n % 2

/-- The cycle correction `∑ log (1 + 1/(3 x_i))` over the odd points among the first `L`. -/
noncomputable def corr (n L : ℕ) : ℝ :=
  ∑ i ∈ range L, if T₁^[i] n % 2 = 1 then Real.log (1 + 1 / (3 * ((T₁^[i] n : ℕ) : ℝ))) else 0

/-! ## A. Orbit facts -/

/-- [A1] -/
lemma T₁_pos {n : ℕ} (hn : 0 < n) : 0 < T₁ n := by
  unfold T₁; split_ifs <;> omega

/-- [A2] -/
lemma iterate_T₁_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < T₁^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih => rw [Function.iterate_succ_apply']; exact T₁_pos ih

/-- [A0a] -/
lemma T₁_even {n : ℕ} (h : n % 2 = 0) : T₁ n = n / 2 := by simp [T₁, h]

/-- [A0b] -/
lemma T₁_odd {n : ℕ} (h : n % 2 = 1) : T₁ n = (3 * n + 1) / 2 := by simp [T₁, h]

/-- [A3] -/
lemma cast_T₁_even {n : ℕ} (h : n % 2 = 0) : ((T₁ n : ℕ) : ℝ) = (n : ℝ) / 2 := by
  rw [T₁_even h]
  have h1 : n / 2 * 2 = n := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)
  have h2 : ((n / 2 : ℕ) : ℝ) * 2 = n := by exact_mod_cast h1
  linarith

/-- [A4] -/
lemma cast_T₁_odd {n : ℕ} (h : n % 2 = 1) : ((T₁ n : ℕ) : ℝ) = (3 * (n : ℝ) + 1) / 2 := by
  rw [T₁_odd h]
  have h1 : (3 * n + 1) / 2 * 2 = 3 * n + 1 := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (by omega))
  have h2 : (((3 * n + 1) / 2 : ℕ) : ℝ) * 2 = 3 * (n : ℝ) + 1 := by exact_mod_cast h1
  linarith

/-- [A5] One step of `T₁` is one or two steps of `T`. -/
lemma exists_iterate_T_eq_T₁ (n : ℕ) : ∃ j, 0 < j ∧ T^[j] n = T₁ n := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · exact ⟨1, by norm_num, by simp [T, T₁, h]⟩
  · have h3 : (3 * n + 1) % 2 = 0 := by omega
    refine ⟨2, by norm_num, ?_⟩
    simp [T, T₁, h, h3]

/-- [A6] The `T₁`-orbit is a subsequence of the `T`-orbit. -/
lemma exists_iterate_T_eq_iterate_T₁ (k n : ℕ) : ∃ j, k ≤ j ∧ T^[j] n = T₁^[k] n := by
  induction k with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ k ih =>
    obtain ⟨j, hj, e⟩ := ih
    obtain ⟨i, hi, e'⟩ := exists_iterate_T_eq_T₁ (T₁^[k] n)
    refine ⟨i + j, by omega, ?_⟩
    rw [Function.iterate_add_apply, e, e', Function.iterate_succ_apply']

/-- [A7] -/
lemma iterate_T_one (k : ℕ) : T^[k] 1 = 1 ∨ T^[k] 1 = 4 ∨ T^[k] 1 = 2 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h <;> rw [h] <;> decide

/-- [A8] -/
lemma iterate_T₁_one_two (k : ℕ) :
    (T₁^[k] 1 = 1 ∨ T₁^[k] 1 = 2) ∧ (T₁^[k] 2 = 1 ∨ T₁^[k] 2 = 2) := by
  induction k with
  | zero => exact ⟨Or.inl rfl, Or.inr rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    obtain ⟨h1 | h1, h2 | h2⟩ := ih <;> rw [h1, h2] <;> decide

/-- [A8b] Iterating a period. -/
lemma iterate_mul_eq {f : ℕ → ℕ} {n p : ℕ} (h : f^[p] n = n) (t : ℕ) : f^[p * t] n = n := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.mul_succ, Function.iterate_add_apply, h, ih]

/-- [A9] A `T₁`-periodic point that reaches 1 is 1 or 2. -/
lemma mem_one_two_of_periodic_reachesOne {n p : ℕ} (hp : 0 < p) (hper : T₁^[p] n = n)
    (hr : ReachesOne n) : n = 1 ∨ n = 2 := by
  obtain ⟨j, hj, e⟩ := exists_iterate_T_eq_iterate_T₁ p n
  rw [hper] at e
  obtain ⟨k, hk⟩ := hr
  have hjk : k ≤ j * k := Nat.le_mul_of_pos_left k (by omega)
  have hn : n = T^[j * k - k] 1 := by
    have := iterate_mul_eq e k
    rw [show j * k = (j * k - k) + k by omega, Function.iterate_add_apply, hk] at this
    exact this.symm
  rcases iterate_T_one (j * k - k) with h | h | h
  · exact Or.inl (hn.trans h)
  · exfalso
    rw [hn.trans h] at hper
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    rw [Function.iterate_succ_apply] at hper
    have h42 : T₁ 4 = 2 := by decide
    rw [h42] at hper
    rcases (iterate_T₁_one_two p').2 with h' | h' <;> omega
  · exact Or.inr (hn.trans h)

/-- [A10] Under `VerifiedBelow X₀`, every point of a nontrivial cycle is at least `X₀`. -/
lemma cycle_elem_ge_of_verified {X₀ n p : ℕ} (hV : VerifiedBelow X₀) (hn : 2 < n) (hp : 0 < p)
    (hper : T₁^[p] n = n) (i : ℕ) : X₀ ≤ T₁^[i] n := by
  by_contra hlt
  replace hlt := Nat.lt_of_not_le hlt
  have hm0 : 0 < T₁^[i] n := iterate_T₁_pos (by omega) i
  have hmper : T₁^[p] (T₁^[i] n) = T₁^[i] n := by
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper]
  have h12 := mem_one_two_of_periodic_reachesOne hp hmper (hV _ hm0 hlt)
  have hi : i ≤ p * (i + 1) := by nlinarith
  have hback : T₁^[p * (i + 1) - i] (T₁^[i] n) = n := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi, iterate_mul_eq hper]
  rcases h12 with h | h <;> rw [h] at hback
  · rcases (iterate_T₁_one_two (p * (i + 1) - i)).1 with h' | h' <;> omega
  · rcases (iterate_T₁_one_two (p * (i + 1) - i)).2 with h' | h' <;> omega

/-! ## B. The cycle identity -/

/-- [B1] -/
lemma log_T₁_even {n : ℕ} (hn : 0 < n) (h : n % 2 = 0) :
    Real.log ((T₁ n : ℕ) : ℝ) = Real.log n - Real.log 2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [cast_T₁_even h, Real.log_div hn' (by norm_num)]

/-- [B2] -/
lemma log_T₁_odd {n : ℕ} (hn : 0 < n) (h : n % 2 = 1) :
    Real.log ((T₁ n : ℕ) : ℝ) =
      Real.log n + Real.log 3 - Real.log 2 + Real.log (1 + 1 / (3 * (n : ℝ))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e : (3 * (n : ℝ) + 1) / 2 = 3 * ((n : ℝ) * (1 + 1 / (3 * (n : ℝ)))) / 2 := by
    field_simp
  rw [cast_T₁_odd h, e, Real.log_div (by positivity) (by norm_num),
    Real.log_mul (by norm_num) (by positivity), Real.log_mul hn'.ne' (by positivity)]
  ring

/-- [B0a] -/
lemma oddCount_succ (n k : ℕ) : oddCount n (k + 1) = oddCount n k + T₁^[k] n % 2 := by
  simp [oddCount, sum_range_succ]

/-- [B0b] -/
lemma corr_succ (n k : ℕ) : corr n (k + 1) = corr n k +
    (if T₁^[k] n % 2 = 1 then Real.log (1 + 1 / (3 * ((T₁^[k] n : ℕ) : ℝ))) else 0) := by
  simp [corr, sum_range_succ]

/-- [B3] `log` along the orbit. -/
lemma log_iterate_T₁ {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Real.log ((T₁^[k] n : ℕ) : ℝ) =
      Real.log n + (oddCount n k : ℝ) * Real.log 3 - (k : ℝ) * Real.log 2 + corr n k := by
  induction k with
  | zero => simp [oddCount, corr]
  | succ k ih =>
    rw [Function.iterate_succ_apply', oddCount_succ, corr_succ]
    have hx := iterate_T₁_pos hn k
    rcases Nat.mod_two_eq_zero_or_one (T₁^[k] n) with h | h
    · rw [log_T₁_even hx h, ih, h, if_neg (by norm_num)]
      push_cast
      ring
    · rw [log_T₁_odd hx h, ih, h, if_pos rfl]
      push_cast
      ring

/-- [B4] **Cycle identity**: `L log 2 - K log 3 = ∑ log (1 + 1/(3 x_i))`. -/
theorem cycle_log_identity {n p : ℕ} (hn : 0 < n) (hper : T₁^[p] n = n) :
    (p : ℝ) * Real.log 2 - (oddCount n p : ℝ) * Real.log 3 = corr n p := by
  have := log_iterate_T₁ hn p
  rw [hper] at this
  linarith

/-- [B5] Each correction term is positive and below `1/(3 X₀)`. -/
lemma log_one_add_inv_three_mul_bounds {x X₀ : ℝ} (hX₀ : 0 < X₀) (hx : X₀ ≤ x) :
    0 < Real.log (1 + 1 / (3 * x)) ∧ Real.log (1 + 1 / (3 * x)) < 1 / (3 * X₀) := by
  have hx0 : 0 < x := lt_of_lt_of_le hX₀ hx
  have hpos : 0 < 1 / (3 * x) := by positivity
  refine ⟨Real.log_pos (by linarith), ?_⟩
  have h1 := Real.log_lt_sub_one_of_pos (by positivity : 0 < 1 + 1 / (3 * x)) (by linarith)
  have h2 : 1 / (3 * x) ≤ 1 / (3 * X₀) := one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

/-- [B6] Summing [B5] over the odd points: `0 < corr < K / (3 X₀)` when `K > 0`. -/
lemma corr_bounds {n p X₀ : ℕ} (hX₀ : 0 < X₀) (hge : ∀ i, X₀ ≤ T₁^[i] n)
    (hK : 0 < oddCount n p) :
    0 < corr n p ∧ 3 * (X₀ : ℝ) * corr n p < oddCount n p := by
  have hX : (0 : ℝ) < X₀ := by exact_mod_cast hX₀
  obtain ⟨j, hj, hjodd⟩ : ∃ j ∈ range p, T₁^[j] n % 2 = 1 := by
    by_contra h
    have h0 : oddCount n p = 0 := Finset.sum_eq_zero fun i hi => by
      have : ¬ T₁^[i] n % 2 = 1 := fun h' => h ⟨i, hi, h'⟩
      omega
    omega
  have hterm := fun i => log_one_add_inv_three_mul_bounds hX
    (show (X₀ : ℝ) ≤ ((T₁^[i] n : ℕ) : ℝ) by exact_mod_cast hge i)
  have hKsum : (oddCount n p : ℝ) = ∑ i ∈ range p, (if T₁^[i] n % 2 = 1 then (1 : ℝ) else 0) := by
    unfold oddCount
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases Nat.mod_two_eq_zero_or_one (T₁^[i] n) with h | h <;> simp [h]
  have e : 3 * (X₀ : ℝ) * (1 / (3 * X₀)) = 1 := by field_simp
  constructor
  · refine Finset.sum_pos' (fun i _ => ?_) ⟨j, hj, ?_⟩
    · split_ifs
      · exact (hterm i).1.le
      · exact le_rfl
    · rw [if_pos hjodd]; exact (hterm j).1
  · rw [hKsum, corr, Finset.mul_sum]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, hj, ?_⟩
    · split_ifs
      · nlinarith [mul_lt_mul_of_pos_left (hterm i).2 (by positivity : (0 : ℝ) < 3 * X₀)]
      · simp
    · rw [if_pos hjodd, if_pos hjodd]
      nlinarith [mul_lt_mul_of_pos_left (hterm j).2 (by positivity : (0 : ℝ) < 3 * X₀)]

/-- [B7] A positive cycle has an odd point. -/
lemma oddCount_pos {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (hper : T₁^[p] n = n) :
    0 < oddCount n p := by
  by_contra h0
  have hK : oddCount n p = 0 := by omega
  have hall : ∀ i ∈ range p, T₁^[i] n % 2 = 0 := by
    have := (Finset.sum_eq_zero_iff (s := range p) (f := fun i => T₁^[i] n % 2)).1 hK
    exact this
  have hc : corr n p = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg (by rw [hall i hi]; norm_num)]
  have := cycle_log_identity hn hper
  rw [hK, hc] at this
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  simp at this
  rcases this with h | h <;> linarith

/-- [B8] **The window.** Under `VerifiedBelow X₀`, a nontrivial cycle has
`0 < L log 2 - K log 3` and `3 X₀ (L log 2 - K log 3) < K`. -/
theorem cycle_window {X₀ n p : ℕ} (hX₀ : 0 < X₀) (hV : VerifiedBelow X₀) (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) :
    0 < oddCount n p ∧ 0 < (p : ℝ) * Real.log 2 - (oddCount n p : ℝ) * Real.log 3 ∧
      3 * (X₀ : ℝ) * ((p : ℝ) * Real.log 2 - (oddCount n p : ℝ) * Real.log 3) <
        oddCount n p := by
  have hK := oddCount_pos (by omega) hp hper
  have hb := corr_bounds hX₀ (cycle_elem_ge_of_verified hV hn hp hper) hK
  rw [cycle_log_identity (by omega) hper]
  exact ⟨hK, hb⟩

/-! ## C. Enclosures of `log 2` and `log 3` (32 digits; 29 are needed)

Method of `Real.log_two_near_10` and of J. Alick's `LogTwoThreeBounds.lean` (Apache-2.0): Mathlib's tail
bound `Real.abs_log_sub_add_sum_range_le` at `x = 1/2` (for `log 2`) and `x = 1/3` (for `log 3 - log 2`),
with the partial sums evaluated over `ℚ` by the kernel. -/

/-- `∑_{i<n} x^(i+1)/(i+1)` as a computable rational. Definition taken from J. Alick,
`collatz-m-cycles-101-lean`, `Collatz/LogTwoThreeBounds.lean` (Apache-2.0; see THIRD_PARTY_NOTICES.md). -/
def logSum (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => logSum x n + x ^ (n + 1) / (n + 1)

/-- [C0a] -/
lemma logSum_cast (x : ℚ) (n : ℕ) :
    ((logSum x n : ℚ) : ℝ) = ∑ i ∈ range n, (x : ℝ) ^ (i + 1) / ((i : ℝ) + 1) := by
  induction n with
  | zero => simp [logSum]
  | succ n ih => rw [logSum, sum_range_succ, ← ih]; push_cast; ring

/-- [C0b] Mathlib tail bound at `x = 1/2`. -/
lemma log_two_near (n : ℕ) : |Real.log 2 - ((logSum (1 / 2) n : ℚ) : ℝ)| ≤ (1 / 2 : ℝ) ^ n := by
  have z := Real.abs_log_sub_add_sum_range_le (x := 1 / 2) (by norm_num [abs_of_pos]) n
  rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at z
  rw [logSum_cast, ← abs_neg]
  convert z using 1
  · push_cast; ring_nf
  · rw [pow_succ]; ring

/-- [C0c] Mathlib tail bound at `x = 1/3`. -/
lemma log_three_sub_log_two_near (n : ℕ) :
    |Real.log 3 - Real.log 2 - ((logSum (1 / 3) n : ℚ) : ℝ)| ≤ (1 / 3 : ℝ) ^ n / 2 := by
  have z := Real.abs_log_sub_add_sum_range_le (x := 1 / 3) (by norm_num [abs_of_pos]) n
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, Real.log_div (by norm_num) (by norm_num),
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] at z
  rw [logSum_cast, ← abs_neg]
  convert z using 1
  · push_cast; ring_nf
  · rw [pow_succ]; ring

/-- [C1] -/
lemma log_two_gt : (69314718055994530941723212145817 / 10 ^ 32 : ℝ) < Real.log 2 := by
  have h := (abs_le.mp (log_two_near 115)).1
  have hq : (69314718055994530941723212145817 / 10 ^ 32 : ℚ) < logSum (1 / 2) 115 - (1 / 2) ^ 115 := by
    decide +kernel
  have hr := (Rat.cast_lt (K := ℝ)).mpr hq
  push_cast at hr
  linarith

/-- [C2] -/
lemma log_two_lt : Real.log 2 < (69314718055994530941723212145818 / 10 ^ 32 : ℝ) := by
  have h := (abs_le.mp (log_two_near 115)).2
  have hq : logSum (1 / 2) 115 + (1 / 2) ^ 115 < (69314718055994530941723212145818 / 10 ^ 32 : ℚ) := by
    decide +kernel
  have hr := (Rat.cast_lt (K := ℝ)).mpr hq
  push_cast at hr
  linarith

/-- [C3] -/
lemma log_three_gt : (109861228866810969139524523692252 / 10 ^ 32 : ℝ) < Real.log 3 := by
  have h2 := (abs_le.mp (log_two_near 115)).1
  have h3 := (abs_le.mp (log_three_sub_log_two_near 70)).1
  have hq : (109861228866810969139524523692252 / 10 ^ 32 : ℚ) <
      logSum (1 / 2) 115 - (1 / 2) ^ 115 + logSum (1 / 3) 70 - (1 / 3) ^ 70 / 2 := by
    decide +kernel
  have hr := (Rat.cast_lt (K := ℝ)).mpr hq
  push_cast at hr
  linarith

/-- [C4] -/
lemma log_three_lt : Real.log 3 < (109861228866810969139524523692253 / 10 ^ 32 : ℝ) := by
  have h2 := (abs_le.mp (log_two_near 115)).2
  have h3 := (abs_le.mp (log_three_sub_log_two_near 70)).2
  have hq : logSum (1 / 2) 115 + (1 / 2) ^ 115 + logSum (1 / 3) 70 + (1 / 3) ^ 70 / 2 <
      (109861228866810969139524523692253 / 10 ^ 32 : ℚ) := by
    decide +kernel
  have hr := (Rat.cast_lt (K := ℝ)).mpr hq
  push_cast at hr
  linarith

/-! ## D. The Farey step (no constants) -/

/-- [D1] Farey neighbours: a fraction strictly between `a/b < p/q` (`p b = a q + 1`) has
denominator at least `b + q`. Proof adapted (moved from `ℤ` to `ℕ`) from J. Alick's `farey_den_bound`,
`collatz-m-cycles-101-lean`, `Collatz/FareyCertificate.lean` (Apache-2.0; see THIRD_PARTY_NOTICES.md). -/
lemma farey_den_bound {a b p q K L : ℕ} (hdet : p * b = a * q + 1) (h1 : a * K < b * L)
    (h2 : L * q < p * K) : b + q ≤ K := by
  zify at hdet h1 h2 ⊢
  have e1 : (1 : ℤ) ≤ b * L - a * K := by omega
  have e2 : (1 : ℤ) ≤ p * K - L * q := by omega
  have hK : (K : ℤ) = (b * L - a * K) * q + (p * K - L * q) * b := by
    linear_combination (-(K : ℤ)) * hdet
  nlinarith [mul_le_mul_of_nonneg_right e1 (Int.natCast_nonneg q),
    mul_le_mul_of_nonneg_right e2 (Int.natCast_nonneg b)]

/-- [D2] Inside the bracket, below denominator `b + q` the only ratio left is `p/q`. -/
theorem ratio_eq_of_bracket {a b p q K L X₀ : ℕ} (hX₀ : 0 < X₀) (hb : 0 < b) (hq : 0 < q)
    (hdet : p * b = a * q + 1)
    (hleft : (a : ℝ) * Real.log 2 < b * Real.log 3)
    (hgap : (q : ℝ) * (b + q) <
      3 * X₀ * (((p : ℝ) * (b + q) + 1) * Real.log 2 - q * (b + q) * Real.log 3))
    (hK : 0 < K) (hKlt : K < b + q)
    (hpos : 0 < (L : ℝ) * Real.log 2 - K * Real.log 3)
    (hlt : 3 * (X₀ : ℝ) * ((L : ℝ) * Real.log 2 - K * Real.log 3) < K) :
    L * q = p * K := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hX' : (0 : ℝ) < X₀ := by exact_mod_cast hX₀
  have h1 : a * K < b * L := by
    by_contra h
    have h' : (b : ℝ) * L ≤ a * K := by exact_mod_cast Nat.le_of_not_lt h
    nlinarith [mul_lt_mul_of_pos_left hleft hK', mul_le_mul_of_nonneg_right h' hl2.le,
      mul_pos hb' hpos]
  rcases lt_trichotomy (L * q) (p * K) with h | h | h
  · exact absurd (farey_den_bound hdet h1 h) (by omega)
  · exact h
  · exfalso
    have hs' : p * K + 1 ≤ L * q := h
    have hs : (p : ℝ) * K + 1 ≤ L * q := by exact_mod_cast hs'
    have hKB : (K : ℝ) < b + q := by exact_mod_cast hKlt
    have f1 := mul_lt_mul_of_pos_left hgap hK'
    have f2 : 0 < ((b : ℝ) + q - K) * (3 * X₀ * Real.log 2) :=
      mul_pos (by linarith) (by positivity)
    have f3 := mul_lt_mul_of_pos_left hlt (show (0 : ℝ) < q * (b + q) by positivity)
    have f4 : 0 ≤ ((L : ℝ) * q - p * K - 1) * (3 * X₀ * ((b : ℝ) + q) * Real.log 2) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith [f1, f2, f3, f4]

/-- [D3] Beyond the bracket: `K ≥ b + q` forces `L ≥ a + p`. -/
lemma le_of_far {a b p q K L : ℕ} (hKge : b + q ≤ K)
    (hpos : 0 < (L : ℝ) * Real.log 2 - K * Real.log 3)
    (hfar : ((a : ℝ) + p - 1) * Real.log 2 < (b + q) * Real.log 3) : a + p ≤ L := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hK : ((b : ℝ) + q) ≤ K := by exact_mod_cast hKge
  have h : ((a : ℝ) + p - 1) * Real.log 2 < L * Real.log 2 := by nlinarith
  have h' : (a : ℝ) + p < L + 1 := by
    have := lt_of_mul_lt_mul_right h hl2.le
    linarith
  have : a + p < L + 1 := by exact_mod_cast h'
  omega

/-- [D4] -/
lemma exists_eq_mul_of_coprime {p q K L : ℕ} (hp : 0 < p) (hcop : Nat.Coprime p q)
    (h : L * q = p * K) : ∃ t, L = t * p ∧ K = t * q := by
  obtain ⟨t, rfl⟩ : p ∣ L := hcop.dvd_of_dvd_mul_right ⟨K, h⟩
  refine ⟨t, by ring, ?_⟩
  have : p * K = p * (t * q) := by rw [← h]; ring
  exact Nat.eq_of_mul_eq_mul_left hp this

/-- [D4b] -/
lemma coprime_of_det {a b p q : ℕ} (hdet : p * b = a * q + 1) : Nat.Coprime p q := by
  have h1 : Nat.gcd p q ∣ p * b := dvd_mul_of_dvd_left (Nat.gcd_dvd_left p q) b
  have h2 : Nat.gcd p q ∣ a * q := dvd_mul_of_dvd_right (Nat.gcd_dvd_right p q) a
  rw [hdet] at h1
  exact Nat.dvd_one.mp ((Nat.dvd_add_right h2).mp h1)

/-- [D5] **Bracket dichotomy.** Either `(L, K) = t (p, q)` with `K < b + q`, or `K ≥ b + q` and
`L ≥ a + p`. -/
theorem bracket_dichotomy {a b p q K L X₀ : ℕ} (hX₀ : 0 < X₀) (hb : 0 < b) (hp : 0 < p)
    (hq : 0 < q) (hdet : p * b = a * q + 1)
    (hleft : (a : ℝ) * Real.log 2 < b * Real.log 3)
    (hgap : (q : ℝ) * (b + q) <
      3 * X₀ * (((p : ℝ) * (b + q) + 1) * Real.log 2 - q * (b + q) * Real.log 3))
    (hfar : ((a : ℝ) + p - 1) * Real.log 2 < (b + q) * Real.log 3)
    (hK : 0 < K) (hpos : 0 < (L : ℝ) * Real.log 2 - K * Real.log 3)
    (hlt : 3 * (X₀ : ℝ) * ((L : ℝ) * Real.log 2 - K * Real.log 3) < K) :
    (∃ t, 0 < t ∧ L = t * p ∧ K = t * q ∧ K < b + q) ∨ (b + q ≤ K ∧ a + p ≤ L) := by
  by_cases hKlt : K < b + q
  · left
    obtain ⟨t, hL, hKt⟩ := exists_eq_mul_of_coprime hp (coprime_of_det hdet)
      (ratio_eq_of_bracket hX₀ hb hq hdet hleft hgap hK hKlt hpos hlt)
    refine ⟨t, ?_, hL, hKt, hKlt⟩
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; omega
    · exact h
  · right
    replace hKlt := Nat.le_of_not_lt hKlt
    exact ⟨hKlt, le_of_far hKlt hpos hfar⟩

/-- [D6] The exact ratio `p/q` is excluded once `q ≤ 3 X₀ (p log 2 - q log 3)`. -/
lemma not_exact_ratio {p q K L t X₀ : ℕ} (hL : L = t * p) (hKt : K = t * q)
    (hexcl : (q : ℝ) ≤ 3 * X₀ * ((p : ℝ) * Real.log 2 - q * Real.log 3))
    (hlt : 3 * (X₀ : ℝ) * ((L : ℝ) * Real.log 2 - K * Real.log 3) < K) : False := by
  subst hL hKt
  push_cast at hlt
  have ht : (0 : ℝ) ≤ t := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hexcl ht]

/-! ## E. Certificates (each follows from C1-C4 by linear arithmetic) -/

-- Bracket A: 103768467013/65470613321 < log₂ 3 < 114208327604/72057431991, at X₀ = 2^71
-- (valid for every X₀ ≥ 1974.55·2^60).

/-- [E1] -/
lemma certA_left : (103768467013 : ℝ) * Real.log 2 < 65470613321 * Real.log 3 := by
  linarith [log_two_lt, log_three_gt]

/-- [E2] -/
lemma certA_gap : (72057431991 : ℝ) * (65470613321 + 72057431991) <
    3 * 2 ^ 71 * ((114208327604 * (65470613321 + 72057431991) + 1) * Real.log 2 -
      72057431991 * (65470613321 + 72057431991) * Real.log 3) := by
  linarith [log_two_gt, log_three_lt]

/-- [E3] -/
lemma certA_far : ((103768467013 : ℝ) + 114208327604 - 1) * Real.log 2 <
    (65470613321 + 72057431991) * Real.log 3 := by
  linarith [log_two_lt, log_three_gt]

-- Bracket C: 1193652440098/753110839881 < log₂ 3 < 217976794617/137528045312.

/-- [E4] -/
lemma certC_left : (1193652440098 : ℝ) * Real.log 2 < 753110839881 * Real.log 3 := by
  linarith [log_two_lt, log_three_gt]

/-- [E5] At `X₀ = 28955·2^60` (also covers every larger `X₀`, see [E7]). -/
lemma certC_gap : (137528045312 : ℝ) * (753110839881 + 137528045312) <
    3 * (28955 * 2 ^ 60) * ((217976794617 * (753110839881 + 137528045312) + 1) * Real.log 2 -
      137528045312 * (753110839881 + 137528045312) * Real.log 3) := by
  linarith [log_two_gt, log_three_lt]

/-- [E6] -/
lemma certC_far : ((1193652440098 : ℝ) + 217976794617 - 1) * Real.log 2 <
    (753110839881 + 137528045312) * Real.log 3 := by
  linarith [log_two_lt, log_three_gt]

/-- [E7] Bracket C at `X₀ = 44247·2^60`. -/
lemma certD_gap : (137528045312 : ℝ) * (753110839881 + 137528045312) <
    3 * (44247 * 2 ^ 60) * ((217976794617 * (753110839881 + 137528045312) + 1) * Real.log 2 -
      137528045312 * (753110839881 + 137528045312) * Real.log 3) := by
  linarith [log_two_gt, log_three_lt]

/-- [E8] At `X₀ = 44247·2^60` the ratio 217976794617/137528045312 itself is excluded
(its budget is 44246.34·2^60). -/
lemma certD_excl : (137528045312 : ℝ) ≤
    3 * (44247 * 2 ^ 60) * (217976794617 * Real.log 2 - 137528045312 * Real.log 3) := by
  linarith [log_two_gt, log_three_lt]

/-- [E9] At `X₀ = 3781·2^60` the ratio 114208327604/72057431991 itself is excluded
(its budget is 3780.39·2^60). -/
lemma certA_excl : (72057431991 : ℝ) ≤
    3 * (3781 * 2 ^ 60) * (114208327604 * Real.log 2 - 72057431991 * Real.log 3) := by
  linarith [log_two_gt, log_three_lt]

/-! ## F. Main theorems -/

/-- Hercher (2023), Corollary 29, taken as a hypothesis: if every `n < 3·2^69` reaches 1, a nontrivial
cycle has more than `1.375·10^11` odd points (computer search, not re-run here; claim C08). Stated for
any period `p`, which follows from the statement for the least period. -/
def HercherCor29 : Prop :=
  ∀ n p : ℕ, 2 < n → 0 < p → T₁^[p] n = n → 137500000000 ≤ oddCount n p

/-- N13, sections 2-3, taken as a hypothesis: a cycle on the ratio `217976794617/137528045312` with
`t ≤ 6` has a point below `28955·2^60` (windowed counting; certificate 565835263630 in W10). -/
def N13WindowBound : Prop :=
  ∀ n p t : ℕ, 2 < n → 0 < p → T₁^[p] n = n → 0 < t → t ≤ 6 →
    p = t * 217976794617 → oddCount n p = t * 137528045312 → ∃ i, T₁^[i] n < 28955 * 2 ^ 60

/-- `VerifiedBelow` is monotone. -/
lemma verifiedBelow_mono {X Y : ℕ} (hXY : X ≤ Y) (hV : VerifiedBelow Y) : VerifiedBelow X :=
  fun n hn hnX => hV n hn (lt_of_lt_of_le hnX hXY)

/-- [F1] **No computer search beyond the verified range** (Bařina's published `2^71`): period at least
114,208,327,604 and at least 72,057,431,991 odd points. -/
theorem period_ge_of_verified_2pow71 (hV : VerifiedBelow (2 ^ 71)) {n p : ℕ} (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) :
    114208327604 ≤ p ∧ 72057431991 ≤ oddCount n p := by
  obtain ⟨hK, hpos, hlt⟩ := cycle_window (by norm_num) hV hn hp hper
  rcases bracket_dichotomy (a := 103768467013) (b := 65470613321) (p := 114208327604)
      (q := 72057431991) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by exact_mod_cast certA_left) (by exact_mod_cast certA_gap)
      (by exact_mod_cast certA_far) hK hpos hlt with ⟨t, ht, hL, hKt, -⟩ | ⟨hKge, hLge⟩
  · constructor <;> omega
  · constructor <;> omega

/-- [F1'] The same from the project's recorded range `2075·2^60` (claim C06). -/
theorem period_ge_of_verified_2075 (hV : VerifiedBelow (2075 * 2 ^ 60)) {n p : ℕ} (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) :
    114208327604 ≤ p ∧ 72057431991 ≤ oddCount n p :=
  period_ge_of_verified_2pow71 (verifiedBelow_mono (by norm_num) hV) hn hp hper

/-- [F2] With Hercher's Corollary 29 as a hypothesis (claim C08): period at least 217,976,794,617. -/
theorem period_ge_of_hercher (hV : VerifiedBelow (2 ^ 71)) (hH : HercherCor29) {n p : ℕ}
    (hn : 2 < n) (hp : 0 < p) (hper : T₁^[p] n = n) : 217976794617 ≤ p := by
  obtain ⟨hK, hpos, hlt⟩ := cycle_window (by norm_num) hV hn hp hper
  have hHK := hH n p hn hp hper
  rcases bracket_dichotomy (a := 103768467013) (b := 65470613321) (p := 114208327604)
      (q := 72057431991) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by exact_mod_cast certA_left) (by exact_mod_cast certA_gap)
      (by exact_mod_cast certA_far) hK hpos hlt with ⟨t, ht, hL, hKt, hKlt⟩ | ⟨hKge, hLge⟩
  · omega
  · omega

/-- [F3] A verified range of `28955·2^60` alone gives period at least 217,976,794,617. -/
theorem period_ge_of_verified_28955 (hV : VerifiedBelow (28955 * 2 ^ 60)) {n p : ℕ} (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) : 217976794617 ≤ p := by
  obtain ⟨hK, hpos, hlt⟩ := cycle_window (by norm_num) hV hn hp hper
  rcases bracket_dichotomy (a := 1193652440098) (b := 753110839881) (p := 217976794617)
      (q := 137528045312) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by exact_mod_cast certC_left) (by exact_mod_cast certC_gap)
      (by exact_mod_cast certC_far) hK hpos hlt with ⟨t, ht, hL, hKt, -⟩ | ⟨hKge, hLge⟩
  · omega
  · omega

/-- [F4] N13's conditional bound: `VerifiedBelow (28955·2^60)` and the window count give period at
least 1,411,629,234,715. -/
theorem period_ge_of_N13 (hV : VerifiedBelow (28955 * 2 ^ 60)) (hN : N13WindowBound) {n p : ℕ}
    (hn : 2 < n) (hp : 0 < p) (hper : T₁^[p] n = n) : 1411629234715 ≤ p := by
  obtain ⟨hK, hpos, hlt⟩ := cycle_window (by norm_num) hV hn hp hper
  rcases bracket_dichotomy (a := 1193652440098) (b := 753110839881) (p := 217976794617)
      (q := 137528045312) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by exact_mod_cast certC_left) (by exact_mod_cast certC_gap)
      (by exact_mod_cast certC_far) hK hpos hlt with ⟨t, ht, hL, hKt, hKlt⟩ | ⟨hKge, hLge⟩
  · exfalso
    obtain ⟨i, hi⟩ := hN n p t hn hp hper ht (by omega) hL hKt
    have := cycle_elem_ge_of_verified hV hn hp hper i
    omega
  · omega

/-- [F5] Without any counting, a verified range of `44247·2^60` gives period at least
1,411,629,234,715 (N13's count buys the factor 44247/28955 ≈ 1.53 in the cutoff). -/
theorem period_ge_of_verified_44247 (hV : VerifiedBelow (44247 * 2 ^ 60)) {n p : ℕ} (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) : 1411629234715 ≤ p := by
  obtain ⟨hK, hpos, hlt⟩ := cycle_window (by norm_num) hV hn hp hper
  rcases bracket_dichotomy (a := 1193652440098) (b := 753110839881) (p := 217976794617)
      (q := 137528045312) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by exact_mod_cast certC_left) (by exact_mod_cast certD_gap)
      (by exact_mod_cast certC_far) hK hpos hlt with ⟨t, ht, hL, hKt, -⟩ | ⟨hKge, hLge⟩
  · exact (not_exact_ratio hL hKt (by exact_mod_cast certD_excl) hlt).elim
  · omega

/-- [F6] Without Hercher's search, a verified range of `3781·2^60` (about `2^71.88`) already gives
period at least 217,976,794,617; Hercher's Corollary 29 reaches the same from `1536·2^60` with a search. -/
theorem period_ge_of_verified_3781 (hV : VerifiedBelow (3781 * 2 ^ 60)) {n p : ℕ} (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) : 217976794617 ≤ p := by
  obtain ⟨hK, hpos, hlt⟩ := cycle_window (X₀ := 2 ^ 71) (by norm_num)
    (verifiedBelow_mono (by norm_num) hV) hn hp hper
  have hlt' : 3 * ((3781 * 2 ^ 60 : ℕ) : ℝ) *
      ((p : ℝ) * Real.log 2 - (oddCount n p : ℝ) * Real.log 3) < oddCount n p :=
    (cycle_window (by norm_num) hV hn hp hper).2.2
  rcases bracket_dichotomy (a := 103768467013) (b := 65470613321) (p := 114208327604)
      (q := 72057431991) (X₀ := 2 ^ 71) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by exact_mod_cast certA_left) (by exact_mod_cast certA_gap)
      (by exact_mod_cast certA_far) hK hpos hlt with ⟨t, ht, hL, hKt, -⟩ | ⟨hKge, hLge⟩
  · exact (not_exact_ratio hL hKt (by exact_mod_cast certA_excl) hlt').elim
  · omega

end Cycles
end Collatz
