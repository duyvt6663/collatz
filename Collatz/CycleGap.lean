import Collatz.Cycles
import Collatz.SignMirrorBlockBreakdown

/-!
# A bound on `p log 2 - K log 3` for every nontrivial cycle at once

For a cycle of the shortcut map `T₁` with least period `p` and `K` odd points, `Collatz.Cycles` proves
`p log 2 - K log 3 = corr n p` and bounds `corr` by `K / (3 X₀)`, which grows with the cycle. Here the bound
is a constant: if every positive integer below `2 ^ 40` reaches one, then

  `corr n p < 853 / 1000`  and  `2 ^ p < 3 ^ (K + 1)`,

so with `3 ^ K < 2 ^ p` the number of odd points is the integer part of `p log 2 / log 3`.

The argument is one count per octave. Let `D` be the set of points of the cycle.

* For `0 < x < 2 ^ m` with `j` odd steps among the first `m`, `T₁^[m] x < 3 ^ j` (`iterate_lt_three_pow`).
* So the points below `2 ^ m` with `3 ^ j ≤ 2 ^ (m - 1)` are sent by `T₁^[m]`, injectively, to points below
  `2 ^ (m - 1)`; the others are among the `highCount m` starts below `2 ^ m` with `2 ^ (m - 1) < 3 ^ j`
  (`card_filter_lt_le`).
* Hence the sum of `1 / x` over the points below `2 ^ M` is at most `∑ highCount (i + 1) / 2 ^ i` over
  `40 ≤ i < M`, a series below `3.412`: its first 260 terms are evaluated exactly by the kernel, the rest
  is bounded by the binomial theorem at `(16/15) ^ 8`.
* The odd points carry at most three quarters of that sum (`T₁` permutes the points), and each term of
  `corr` is at most a third of the reciprocal.

Main results, for `2 < n`, `0 < p`, `T₁^[p] n = n` with `p` the least period, `K = oddCount n p`, under
`VerifiedBelow (2 ^ 40)`: `corr_le` (`corr n p ≤ 853/1000`), `two_pow_lt_three_pow_succ`
(`2 ^ p < 3 ^ (K + 1)`), `three_pow_lt_two_pow` (`3 ^ K < 2 ^ p`, no minimality needed) and `oddCount_eq_log`
(`K = Nat.log 3 (2 ^ p)`). `Collatz.CycleGapFloor40` states them with no hypothesis.

The least period is needed: around a cycle taken `t` times `corr` is `t` times as large.

Written by Linh's Claude agent (Claude, Fable 5.2).
-/

namespace Collatz
namespace CycleGap

open Finset Collatz.Cycles

/-! ## The sharp image bound -/

/-- For `x < 2 ^ m` there is, at every step `i ≤ m`, a positive `b` with
`T₁^[i] x + b = 3 ^ (oddCount x i) * 2 ^ (m - i)`. (`b` is the orbit of `2 ^ m - x` under the `3n - 1` map.) -/
lemma exists_complement {m x : ℕ} (hx : x < 2 ^ m) :
    ∀ i, i ≤ m → ∃ b, 0 < b ∧ T₁^[i] x + b = 3 ^ oddCount x i * 2 ^ (m - i) := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨2 ^ m - x, by omega, ?_⟩
    simp only [Function.iterate_zero, id_eq, oddCount, range_zero, sum_empty, pow_zero, one_mul,
      Nat.sub_zero]
    omega
  | succ i ih =>
    intro hi
    obtain ⟨b, hb, h⟩ := ih (by omega)
    have hpow : 2 ^ (m - i) = 2 * 2 ^ (m - (i + 1)) := by
      rw [← pow_succ']
      congr 1
      omega
    have h2 : T₁^[i] x + b = 2 * (3 ^ oddCount x i * 2 ^ (m - (i + 1))) := by
      rw [h, hpow]
      ring
    generalize hP : 3 ^ oddCount x i * 2 ^ (m - (i + 1)) = P at h2
    rw [Function.iterate_succ_apply', oddCount_succ]
    rcases Nat.mod_two_eq_zero_or_one (T₁^[i] x) with he | ho
    · refine ⟨b / 2, by omega, ?_⟩
      rw [T₁_even he, he, add_zero, hP]
      omega
    · refine ⟨(3 * b - 1) / 2, by omega, ?_⟩
      have h3 : 3 ^ (oddCount x i + 1) * 2 ^ (m - (i + 1)) = 3 * P := by
        rw [← hP]
        ring
      rw [T₁_odd ho, ho, h3]
      omega

/-- **Sharp image bound.** A start `x < 2 ^ m` with `j` odd steps among its first `m` ends below `3 ^ j`. -/
theorem iterate_lt_three_pow {m x : ℕ} (hx : x < 2 ^ m) :
    T₁^[m] x < 3 ^ oddCount x m := by
  obtain ⟨b, hb, h⟩ := exists_complement hx m le_rfl
  rw [Nat.sub_self, pow_zero, mul_one] at h
  omega

/-! ## One count per octave -/

/-- The number of starts below `2 ^ m` whose first `m` steps have `j` odd ones with `2 ^ (m - 1) < 3 ^ j`. -/
def highCount (m : ℕ) : ℕ :=
  ((range (2 ^ m)).filter fun x => 2 ^ (m - 1) < 3 ^ oddCount x m).card

/-- **The count step.** In a finite set that `T₁^[m]` maps into itself injectively, the members below `2 ^ m`
are at most the members below `2 ^ (m - 1)` plus `highCount m`. -/
theorem card_filter_lt_le {D : Finset ℕ} {m : ℕ}
    (hmap : ∀ x ∈ D, T₁^[m] x ∈ D) (hinj : Set.InjOn (T₁^[m]) (D : Set ℕ)) :
    (D.filter (· < 2 ^ m)).card ≤ (D.filter (· < 2 ^ (m - 1))).card + highCount m := by
  classical
  have hsplit : D.filter (· < 2 ^ m) =
      (D.filter fun x => x < 2 ^ m ∧ 3 ^ oddCount x m ≤ 2 ^ (m - 1)) ∪
      (D.filter fun x => x < 2 ^ m ∧ 2 ^ (m - 1) < 3 ^ oddCount x m) := by
    ext x
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hx, hlt⟩
      rcases le_or_gt (3 ^ oddCount x m) (2 ^ (m - 1)) with h | h
      · exact Or.inl ⟨hx, hlt, h⟩
      · exact Or.inr ⟨hx, hlt, h⟩
    · rintro (⟨hx, hlt, _⟩ | ⟨hx, hlt, _⟩) <;> exact ⟨hx, hlt⟩
  rw [hsplit]
  refine (card_union_le _ _).trans (add_le_add ?_ ?_)
  · refine card_le_card_of_injOn (T₁^[m]) ?_ ?_
    · intro x hx
      rw [mem_coe, mem_filter] at hx ⊢
      obtain ⟨hxD, hlt, hle⟩ := hx
      exact ⟨hmap x hxD, lt_of_lt_of_le (iterate_lt_three_pow hlt) hle⟩
    · intro x hx y hy hxy
      rw [mem_coe, mem_filter] at hx hy
      exact hinj (mem_coe.mpr hx.1) (mem_coe.mpr hy.1) hxy
  · refine card_le_card ?_
    intro x hx
    rw [mem_filter] at hx
    rw [mem_filter, mem_range]
    exact ⟨hx.2.1, hx.2.2⟩

lemma oddCount_le' (x m : ℕ) : oddCount x m ≤ m := by
  unfold oddCount
  calc ∑ i ∈ range m, T₁^[i] x % 2 ≤ ∑ _i ∈ range m, 1 :=
        sum_le_sum fun i _ => by omega
    _ = m := by simp

/-- `highCount` as a sum of binomial coefficients. -/
theorem highCount_eq (m : ℕ) :
    highCount m = ∑ j ∈ range (m + 1), if 2 ^ (m - 1) < 3 ^ j then m.choose j else 0 := by
  classical
  unfold highCount
  rw [card_eq_sum_card_fiberwise (f := fun x => oddCount x m) (t := range (m + 1))
    (fun x _ => by rw [mem_coe, mem_range]; exact Nat.lt_succ_of_le (oddCount_le' x m))]
  refine sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [← SignMirrorBlockBreakdown.card_oddCountPlus_eq_choose m j]
    congr 1
    ext x
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨⟨hx, _⟩, hj⟩
      exact ⟨hx, hj⟩
    · rintro ⟨hx, hj⟩
      refine ⟨⟨hx, ?_⟩, hj⟩
      have hj' : oddCount x m = j := hj
      rw [hj']
      exact h
  · rw [card_eq_zero]
    ext x
    simp only [mem_filter, mem_range, notMem_empty, iff_false, not_and]
    rintro ⟨_, h'⟩ hj
    rw [hj] at h'
    exact h h'

/-! ## Reciprocals, octave by octave -/

/-- The sum of the reciprocals of the members of `D` below `2 ^ M`. -/
noncomputable def recipBelow (D : Finset ℕ) (M : ℕ) : ℝ :=
  ∑ x ∈ D.filter (· < 2 ^ M), (1 : ℝ) / x

/-- One more octave costs at most `highCount (M + 1) / 2 ^ M`. -/
theorem recipBelow_succ_le {D : Finset ℕ} {M : ℕ} (hmap : ∀ x ∈ D, T₁^[M + 1] x ∈ D)
    (hinj : Set.InjOn (T₁^[M + 1]) (D : Set ℕ)) :
    recipBelow D (M + 1) ≤ recipBelow D M + (highCount (M + 1) : ℝ) / 2 ^ M := by
  classical
  have hsplit : D.filter (· < 2 ^ (M + 1)) =
      D.filter (· < 2 ^ M) ∪ D.filter (fun x => 2 ^ M ≤ x ∧ x < 2 ^ (M + 1)) := by
    ext x
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hx, hlt⟩
      rcases lt_or_ge x (2 ^ M) with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h, hlt⟩
    · rintro (⟨hx, h⟩ | ⟨hx, _, h⟩)
      · exact ⟨hx, h.trans (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self M))⟩
      · exact ⟨hx, h⟩
  have hdisj : Disjoint (D.filter (· < 2 ^ M))
      (D.filter (fun x => 2 ^ M ≤ x ∧ x < 2 ^ (M + 1))) := by
    rw [disjoint_left]
    intro x h1 h2
    rw [mem_filter] at h1 h2
    omega
  have hcard := card_filter_lt_le (m := M + 1) hmap hinj
  rw [hsplit, card_union_of_disjoint hdisj, Nat.add_sub_cancel] at hcard
  have hshell : (D.filter (fun x => 2 ^ M ≤ x ∧ x < 2 ^ (M + 1))).card ≤ highCount (M + 1) := by
    omega
  unfold recipBelow
  rw [hsplit, sum_union hdisj]
  have hterm : ∑ x ∈ D.filter (fun x => 2 ^ M ≤ x ∧ x < 2 ^ (M + 1)), (1 : ℝ) / x
      ≤ ((D.filter (fun x => 2 ^ M ≤ x ∧ x < 2 ^ (M + 1))).card : ℝ) * (1 / 2 ^ M) := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun x hx => ?_
    rw [mem_filter] at hx
    have h1 : (2 : ℝ) ^ M ≤ x := by exact_mod_cast hx.2.1
    exact one_div_le_one_div_of_le (by positivity) h1
  have hshell' : ((D.filter (fun x => 2 ^ M ≤ x ∧ x < 2 ^ (M + 1))).card : ℝ) * (1 / 2 ^ M)
      ≤ (highCount (M + 1) : ℝ) / 2 ^ M := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hshell) (by positivity)
  linarith

/-- If every member of `D` is at least `2 ^ F` and every `T₁^[m]` maps `D` into itself injectively, the
reciprocals of the members below `2 ^ M` sum to at most `∑ highCount (i + 1) / 2 ^ i` over `F ≤ i < M`. -/
theorem recipBelow_le_sum {D : Finset ℕ} {F : ℕ} (hF : ∀ x ∈ D, 2 ^ F ≤ x)
    (hmap : ∀ m, ∀ x ∈ D, T₁^[m] x ∈ D) (hinj : ∀ m, Set.InjOn (T₁^[m]) (D : Set ℕ)) (M : ℕ) :
    recipBelow D M ≤ ∑ i ∈ Ico F M, (highCount (i + 1) : ℝ) / 2 ^ i := by
  have hzero : ∀ M, M ≤ F → recipBelow D M = 0 := by
    intro M hM
    unfold recipBelow
    refine sum_eq_zero fun x hx => ?_
    rw [mem_filter] at hx
    have h1 := hF x hx.1
    have h2 : 2 ^ M ≤ 2 ^ F := Nat.pow_le_pow_right (by norm_num) hM
    omega
  rcases le_total M F with h | h
  · rw [hzero M h, Ico_eq_empty (by omega), sum_empty]
  · induction M, h using Nat.le_induction with
    | base => rw [hzero F le_rfl, Ico_self, sum_empty]
    | succ M hM ih =>
      rw [sum_Ico_succ_top hM]
      exact (recipBelow_succ_le (hmap _) (hinj _)).trans (by linarith)

/-- When `2 ^ M` exceeds every member, `recipBelow D M` is the whole sum. -/
theorem recipBelow_eq_sum {D : Finset ℕ} {M : ℕ} (hM : ∀ x ∈ D, x < 2 ^ M) :
    recipBelow D M = ∑ x ∈ D, (1 : ℝ) / x := by
  unfold recipBelow
  rw [filter_true_of_mem hM]

/-! ## The series `∑ highCount (i + 1) / 2 ^ i`

The first 260 terms are computed exactly. `highLoop` runs through `j` with `c = m.choose j` and `p3 = 3 ^ j`. -/

/-- Adds `m.choose j` for the `j` with `thr < 3 ^ j`, over `fuel` consecutive `j`. -/
def highLoop (m thr : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | fuel + 1, j, c, p3, acc =>
    highLoop m thr fuel (j + 1) (c * (m - j) / (j + 1)) (3 * p3) (if thr < p3 then acc + c else acc)

theorem highLoop_eq (m thr : ℕ) : ∀ fuel j acc,
    highLoop m thr fuel j (m.choose j) (3 ^ j) acc =
      acc + ∑ t ∈ range fuel, if thr < 3 ^ (j + t) then m.choose (j + t) else 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro j acc
    simp [highLoop]
  | succ fuel ih =>
    intro j acc
    have hstep : m.choose j * (m - j) / (j + 1) = m.choose (j + 1) := by
      rw [← Nat.choose_succ_right_eq]
      exact Nat.mul_div_cancel _ (Nat.succ_pos j)
    have h3 : 3 * 3 ^ j = 3 ^ (j + 1) := by ring
    have hidx : ∀ t, j + 1 + t = j + (t + 1) := fun t => by omega
    rw [highLoop, hstep, h3, ih, sum_range_succ']
    simp only [hidx, Nat.add_zero]
    by_cases h : thr < 3 ^ j
    · simp only [h, if_true]
      ring
    · simp only [h, if_false]
      ring

/-- `highCount`, computed. -/
def highCountC (m : ℕ) : ℕ := highLoop m (2 ^ (m - 1)) (m + 1) 0 1 1 0

theorem highCountC_eq (m : ℕ) : highCountC m = highCount m := by
  rw [highCount_eq, highCountC]
  have h := highLoop_eq m (2 ^ (m - 1)) (m + 1) 0 0
  simp only [Nat.choose_zero_right, pow_zero, zero_add] at h
  exact h

/-- `acc + ∑ highCountC (i + 1) * 2 ^ (K - i)` over `fuel` consecutive `i`. -/
def finLoop (K : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | fuel + 1, i, acc => finLoop K fuel (i + 1) (acc + highCountC (i + 1) * 2 ^ (K - i))

theorem finLoop_eq (K : ℕ) : ∀ fuel i acc,
    finLoop K fuel i acc =
      acc + ∑ t ∈ range fuel, highCountC (i + t + 1) * 2 ^ (K - (i + t)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i acc
    simp [finLoop]
  | succ fuel ih =>
    intro i acc
    have hidx : ∀ t, i + 1 + t = i + (t + 1) := fun t => by omega
    rw [finLoop, ih, sum_range_succ']
    simp only [hidx, Nat.add_zero]
    ring

/-- The first 260 terms, by kernel computation: `∑_{40 ≤ i < 300} highCount (i + 1) / 2 ^ i ≤ 3.402`. -/
theorem finLoop_300_le : 1000 * finLoop 300 260 40 0 ≤ 3402 * 2 ^ 300 := by
  decide +kernel

/-- From the integer sum computed by `finLoop` to the real sum. Stated for variables: with closed numbers
the elaborator would try to evaluate the sum. -/
theorem sum_Ico_le_of_finLoop {K F n M B : ℕ} (hM : F + n = M) (hK : M ≤ K)
    (h : 1000 * finLoop K n F 0 ≤ B * 2 ^ K) :
    ∑ i ∈ Ico F M, (highCount (i + 1) : ℝ) / 2 ^ i ≤ (B : ℝ) / 1000 := by
  subst hM
  rw [finLoop_eq, zero_add] at h
  have hsum : (∑ i ∈ Ico F (F + n), (highCount (i + 1) : ℝ) / 2 ^ i) * 2 ^ K =
      ((∑ t ∈ range n, highCountC (F + t + 1) * 2 ^ (K - (F + t)) : ℕ) : ℝ) := by
    rw [sum_mul, Nat.cast_sum, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine sum_congr rfl fun t ht => ?_
    rw [mem_range] at ht
    have h2 : (2 : ℝ) ^ K = 2 ^ (F + t) * 2 ^ (K - (F + t)) := by
      rw [← pow_add]
      congr 1
      omega
    rw [h2, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, highCountC_eq]
    have hp : (2 : ℝ) ^ (F + t) ≠ 0 := by positivity
    field_simp
  generalize (∑ t ∈ range n, highCountC (F + t + 1) * 2 ^ (K - (F + t))) = Sn at h hsum
  have h' : ((1000 * Sn : ℕ) : ℝ) ≤ ((B * 2 ^ K : ℕ) : ℝ) := Nat.cast_le.mpr h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, ← hsum] at h'
  have e1 : ((1000 : ℕ) : ℝ) = 1000 := Nat.cast_ofNat
  have e3 : ((2 : ℕ) : ℝ) = 2 := Nat.cast_ofNat
  rw [e1, e3] at h'
  have hP : (0 : ℝ) < 2 ^ K := by positivity
  generalize (2 : ℝ) ^ K = P at h' hP
  have h3 : (1000 * ∑ i ∈ Ico F (F + n), (highCount (i + 1) : ℝ) / 2 ^ i) * P ≤ (B : ℝ) * P := by
    rw [mul_assoc]
    exact h'
  have h4 := le_of_mul_le_mul_right h3 hP
  rw [le_div_iff₀ (by norm_num)]
  linarith

theorem fin_part_le : ∑ i ∈ Ico 40 300, (highCount (i + 1) : ℝ) / 2 ^ i ≤ 3402 / 1000 := by
  have h := sum_Ico_le_of_finLoop (K := 300) (F := 40) (n := 260) (M := 300) (B := 3402) rfl le_rfl
    finLoop_300_le
  have e : ((3402 : ℕ) : ℝ) = 3402 := Nat.cast_ofNat
  rw [e] at h
  exact h

/-- The binomial theorem at `(16/15) ^ 8`: `highCount m * (16/15) ^ (5 (m - 1)) ≤ ((16/15) ^ 8 + 1) ^ m`. -/
theorem highCount_mul_le (m : ℕ) :
    (highCount m : ℝ) * (16 / 15) ^ (5 * (m - 1)) ≤ ((16 / 15) ^ 8 + 1) ^ m := by
  rw [highCount_eq, add_pow, Nat.cast_sum, sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [one_pow, mul_one]
  split_ifs with h
  · have hlt : 5 * (m - 1) < 8 * j := by
      have h5 : (2 ^ (m - 1)) ^ 5 < (3 ^ j) ^ 5 := Nat.pow_lt_pow_left h (by norm_num)
      have h8 : (3 ^ j) ^ 5 ≤ 2 ^ (8 * j) := by
        rw [← pow_mul, mul_comm j 5, pow_mul, pow_mul]
        exact Nat.pow_le_pow_left (by norm_num) j
      have h28 : 2 ^ (5 * (m - 1)) < 2 ^ (8 * j) := by
        calc 2 ^ (5 * (m - 1)) = (2 ^ (m - 1)) ^ 5 := by rw [← pow_mul, mul_comm]
          _ < (3 ^ j) ^ 5 := h5
          _ ≤ 2 ^ (8 * j) := h8
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h28
    have hb : ((16 : ℝ) / 15) ^ (5 * (m - 1)) ≤ ((16 / 15) ^ 8) ^ j := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) hlt.le
    calc (m.choose j : ℝ) * (16 / 15) ^ (5 * (m - 1))
        ≤ (m.choose j : ℝ) * ((16 / 15) ^ 8) ^ j :=
          mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
      _ = ((16 / 15) ^ 8) ^ j * (m.choose j : ℝ) := mul_comm _ _
  · rw [Nat.cast_zero, zero_mul]
    positivity

/-- Each term is at most `((16/15) ^ 8 + 1) * (97/100) ^ i`. -/
theorem term_le (i : ℕ) :
    (highCount (i + 1) : ℝ) / 2 ^ i ≤ ((16 / 15) ^ 8 + 1) * (97 / 100) ^ i := by
  have h := highCount_mul_le (i + 1)
  rw [Nat.add_sub_cancel] at h
  have hb : (0 : ℝ) < (16 / 15) ^ (5 * i) := by positivity
  have hr : ((16 : ℝ) / 15) ^ 8 + 1 ≤ 97 / 100 * (2 * (16 / 15) ^ 5) := by norm_num
  have hpow : (((16 : ℝ) / 15) ^ 8 + 1) ^ i ≤ (97 / 100 * (2 * (16 / 15) ^ 5)) ^ i :=
    pow_le_pow_left₀ (by positivity) hr i
  rw [div_le_iff₀ (by positivity)]
  have h2 : (highCount (i + 1) : ℝ) * (16 / 15) ^ (5 * i) ≤
      ((16 / 15) ^ 8 + 1) * (97 / 100) ^ i * 2 ^ i * (16 / 15) ^ (5 * i) := by
    calc (highCount (i + 1) : ℝ) * (16 / 15) ^ (5 * i)
        ≤ ((16 / 15) ^ 8 + 1) ^ (i + 1) := h
      _ = ((16 / 15) ^ 8 + 1) * ((16 / 15) ^ 8 + 1) ^ i := by ring
      _ ≤ ((16 / 15) ^ 8 + 1) * (97 / 100 * (2 * (16 / 15) ^ 5)) ^ i :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ((16 / 15) ^ 8 + 1) * (97 / 100) ^ i * 2 ^ i * (16 / 15) ^ (5 * i) := by
          rw [mul_pow, mul_pow, ← pow_mul]
          ring
  exact le_of_mul_le_mul_right h2 hb

lemma tail_const_aux {p q : ℕ} (hq : 0 < q)
    (h : (16 ^ 8 + 15 ^ 8) * p * 10 ^ 4 ≤ 3 * 15 ^ 8 * q) :
    (((16 : ℝ) / 15) ^ 8 + 1) * ((p : ℝ) / q / (3 / 100)) ≤ 1 / 100 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have key : (((16 ^ 8 + 15 ^ 8) * p * 10 ^ 4 : ℕ) : ℝ) ≤ ((3 * 15 ^ 8 * q : ℕ) : ℝ) :=
    Nat.cast_le.mpr h
  push_cast at key
  have e : ((16 : ℝ) / 15) ^ 8 + 1 = (16 ^ 8 + 15 ^ 8) / 15 ^ 8 := by norm_num
  rw [e, div_div, div_mul_div_comm, div_le_iff₀ (by positivity)]
  norm_num at key ⊢
  linarith

set_option exponentiation.threshold 400 in
theorem tail_const : (((16 : ℝ) / 15) ^ 8 + 1) * ((97 / 100) ^ 300 / (3 / 100)) ≤ 1 / 100 := by
  have h := tail_const_aux (p := 97 ^ 300) (q := 100 ^ 300) (by positivity) (by decide +kernel)
  have e : ((97 : ℝ) / 100) ^ 300 = ((97 ^ 300 : ℕ) : ℝ) / ((100 ^ 300 : ℕ) : ℝ) := by
    rw [div_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  rw [e]
  exact h

/-- The terms from 300 on sum to at most `1/100`. -/
theorem tail_le (M : ℕ) (hM : 300 ≤ M) :
    ∑ i ∈ Ico 300 M, (highCount (i + 1) : ℝ) / 2 ^ i ≤ 1 / 100 := by
  have hgeom : ∑ i ∈ Ico 300 M, ((97 : ℝ) / 100) ^ i ≤ (97 / 100) ^ 300 / (3 / 100) := by
    rw [geom_sum_Ico (by norm_num) hM]
    have hpos : (0 : ℝ) ≤ (97 / 100) ^ M := by positivity
    generalize ((97 : ℝ) / 100) ^ M = a at hpos
    generalize ((97 : ℝ) / 100) ^ 300 = b
    have e : (a - b) / (97 / 100 - 1) = (b - a) / (3 / 100) := by ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
  calc ∑ i ∈ Ico 300 M, (highCount (i + 1) : ℝ) / 2 ^ i
      ≤ ∑ i ∈ Ico 300 M, ((16 / 15) ^ 8 + 1) * ((97 : ℝ) / 100) ^ i :=
        sum_le_sum fun i _ => term_le i
    _ = ((16 / 15) ^ 8 + 1) * ∑ i ∈ Ico 300 M, ((97 : ℝ) / 100) ^ i := by rw [mul_sum]
    _ ≤ ((16 / 15) ^ 8 + 1) * ((97 / 100) ^ 300 / (3 / 100)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ ≤ 1 / 100 := tail_const

/-- **The series.** Every partial sum of `∑ highCount (i + 1) / 2 ^ i` from `i = 40` is at most `3.412`. -/
theorem series_le (M : ℕ) : ∑ i ∈ Ico 40 M, (highCount (i + 1) : ℝ) / 2 ^ i ≤ 3412 / 1000 := by
  rcases le_total M 300 with h | h
  · calc ∑ i ∈ Ico 40 M, (highCount (i + 1) : ℝ) / 2 ^ i
        ≤ ∑ i ∈ Ico 40 300, (highCount (i + 1) : ℝ) / 2 ^ i :=
          sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl h) (fun i _ _ => by positivity)
      _ ≤ 3402 / 1000 := fin_part_le
      _ ≤ 3412 / 1000 := by norm_num
  · rw [← sum_Ico_consecutive _ (by norm_num : 40 ≤ 300) h]
    have h1 := fin_part_le
    have h2 := tail_le M h
    linarith

/-! ## The points of a cycle -/

/-- The orbit of a `p`-periodic point repeats with period `p`. -/
lemma iterate_mod_period {n p : ℕ} (hper : T₁^[p] n = n) (k : ℕ) : T₁^[k] n = T₁^[k % p] n := by
  conv_lhs => rw [← Nat.mod_add_div k p]
  rw [Function.iterate_add_apply, iterate_mul_eq hper]

/-- The points `n, T₁ n, …, T₁^[p-1] n`. -/
def cyclePoints (n p : ℕ) : Finset ℕ := (range p).image fun i => T₁^[i] n

lemma mem_cyclePoints {n p x : ℕ} : x ∈ cyclePoints n p ↔ ∃ i < p, T₁^[i] n = x := by
  simp only [cyclePoints, mem_image, mem_range]

lemma cyclePoints_map {n p : ℕ} (hp : 0 < p) (hper : T₁^[p] n = n) (m : ℕ) :
    ∀ x ∈ cyclePoints n p, T₁^[m] x ∈ cyclePoints n p := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_cyclePoints.mp hx
  refine mem_cyclePoints.mpr ⟨(m + i) % p, Nat.mod_lt _ hp, ?_⟩
  rw [← Function.iterate_add_apply, ← iterate_mod_period hper]

lemma cyclePoints_periodic {n p x : ℕ} (hper : T₁^[p] n = n) (hx : x ∈ cyclePoints n p) :
    T₁^[p] x = x := by
  obtain ⟨i, _, rfl⟩ := mem_cyclePoints.mp hx
  rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper]

lemma cyclePoints_injOn {n p : ℕ} (hp : 0 < p) (hper : T₁^[p] n = n) (m : ℕ) :
    Set.InjOn (T₁^[m]) (cyclePoints n p : Set ℕ) := by
  intro x hx y hy hxy
  have hx' := cyclePoints_periodic hper (mem_coe.mp hx)
  have hy' := cyclePoints_periodic hper (mem_coe.mp hy)
  have hm : m ≤ p * m := Nat.le_mul_of_pos_left m hp
  have h1 : T₁^[p * m - m] (T₁^[m] x) = x := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hm, iterate_mul_eq hx']
  have h2 : T₁^[p * m - m] (T₁^[m] y) = y := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hm, iterate_mul_eq hy']
  rw [← h1, ← h2, hxy]

/-- With `p` the least period, the `p` points are distinct. -/
lemma iterate_injOn_of_minimal {n p : ℕ} (hper : T₁^[p] n = n)
    (hmin : ∀ q, 0 < q → q < p → T₁^[q] n ≠ n) :
    Set.InjOn (fun i => T₁^[i] n) (range p : Set ℕ) := by
  have key : ∀ i j, i < j → j < p → T₁^[i] n ≠ T₁^[j] n := by
    intro i j hij hj h
    apply hmin (j - i) (by omega) (by omega)
    have h1 : T₁^[p - i] (T₁^[i] n) = n := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), hper]
    have h2 : T₁^[p - i] (T₁^[j] n) = T₁^[j - i] n := by
      rw [← Function.iterate_add_apply, show p - i + j = (j - i) + p by omega,
        Function.iterate_add_apply, hper]
    rw [← h2, ← h, h1]
  intro i hi j hj h
  rw [mem_coe, mem_range] at hi hj
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd h (key i j hlt hj)
  · exact heq
  · exact absurd h.symm (key j i hgt hi)

lemma sum_cyclePoints {n p : ℕ} (hinj : Set.InjOn (fun i => T₁^[i] n) (range p : Set ℕ))
    (f : ℕ → ℝ) : ∑ x ∈ cyclePoints n p, f x = ∑ i ∈ range p, f (T₁^[i] n) := by
  unfold cyclePoints
  rw [sum_image hinj]

/-! ## The bound -/

/-- The reciprocals of the points of a nontrivial cycle sum to at most `3.412`. -/
theorem sum_inv_le {n p : ℕ} (hV : VerifiedBelow (2 ^ 40)) (hn : 2 < n) (hp : 0 < p)
    (hper : T₁^[p] n = n) (hmin : ∀ q, 0 < q → q < p → T₁^[q] n ≠ n) :
    ∑ i ∈ range p, (1 : ℝ) / (T₁^[i] n : ℕ) ≤ 3412 / 1000 := by
  have hinj := iterate_injOn_of_minimal hper hmin
  rw [← sum_cyclePoints hinj (fun x => (1 : ℝ) / x)]
  have hM : ∀ x ∈ cyclePoints n p, x < 2 ^ (cyclePoints n p).sup id := by
    intro x hx
    have h1 : x ≤ (cyclePoints n p).sup id := le_sup (f := id) hx
    exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) h1)
  rw [← recipBelow_eq_sum hM]
  have hF : ∀ x ∈ cyclePoints n p, 2 ^ 40 ≤ x := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_cyclePoints.mp hx
    exact cycle_elem_ge_of_verified hV hn hp hper i
  exact (recipBelow_le_sum hF (cyclePoints_map hp hper) (cyclePoints_injOn hp hper) _).trans
    (series_le _)

/-- Each term of `corr` is at most a third of the reciprocal of its point. -/
theorem corr_le_third_odd {n : ℕ} (p : ℕ) (hpos : ∀ i, 0 < T₁^[i] n) :
    corr n p ≤ 1 / 3 * ∑ i ∈ range p,
      (if T₁^[i] n % 2 = 1 then (1 : ℝ) / (T₁^[i] n : ℕ) else 0) := by
  unfold corr
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  split_ifs with h
  · have hx : (0 : ℝ) < (T₁^[i] n : ℕ) := by exact_mod_cast hpos i
    have h1 := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < 1 + 1 / (3 * ((T₁^[i] n : ℕ) : ℝ)) by positivity)
    have h2 : 1 / (3 * ((T₁^[i] n : ℕ) : ℝ)) = 1 / 3 * (1 / ((T₁^[i] n : ℕ) : ℝ)) := by
      field_simp
    linarith
  · rw [mul_zero]

/-- The odd points carry at most three quarters of the reciprocal sum of a cycle. -/
theorem odd_part_le {n p : ℕ} (hper : T₁^[p] n = n) (hpos : ∀ i, 0 < T₁^[i] n) :
    4 / 3 * ∑ i ∈ range p, (if T₁^[i] n % 2 = 1 then (1 : ℝ) / (T₁^[i] n : ℕ) else 0)
      ≤ ∑ i ∈ range p, (1 : ℝ) / (T₁^[i] n : ℕ) := by
  have hshift : ∑ i ∈ range p, (1 : ℝ) / (T₁^[i + 1] n : ℕ) =
      ∑ i ∈ range p, (1 : ℝ) / (T₁^[i] n : ℕ) := by
    have h1 := sum_range_succ (fun i => (1 : ℝ) / (T₁^[i] n : ℕ)) p
    have h2 := sum_range_succ' (fun i => (1 : ℝ) / (T₁^[i] n : ℕ)) p
    rw [hper] at h1
    rw [Function.iterate_zero, id_eq] at h2
    linarith
  have hterm : ∀ i ∈ range p, (1 : ℝ) / (T₁^[i + 1] n : ℕ) ≤
      2 * (1 / (T₁^[i] n : ℕ)) -
        4 / 3 * (if T₁^[i] n % 2 = 1 then (1 : ℝ) / (T₁^[i] n : ℕ) else 0) := by
    intro i _
    have hx : (0 : ℝ) < (T₁^[i] n : ℕ) := by exact_mod_cast hpos i
    rw [Function.iterate_succ_apply']
    rcases Nat.mod_two_eq_zero_or_one (T₁^[i] n) with he | ho
    · rw [cast_T₁_even he, if_neg (by omega), mul_zero, sub_zero]
      apply le_of_eq
      field_simp
    · rw [cast_T₁_odd ho, if_pos ho]
      have h1 : (1 : ℝ) / ((3 * ((T₁^[i] n : ℕ) : ℝ) + 1) / 2) = 2 / (3 * (T₁^[i] n : ℕ) + 1) := by
        field_simp
      have h2 : (2 : ℝ) / (3 * (T₁^[i] n : ℕ) + 1) ≤ 2 / (3 * (T₁^[i] n : ℕ)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      have h3 : (2 : ℝ) / (3 * (T₁^[i] n : ℕ)) =
          2 * (1 / (T₁^[i] n : ℕ)) - 4 / 3 * (1 / (T₁^[i] n : ℕ)) := by
        field_simp
        ring
      rw [h1]
      linarith
  have hsum := sum_le_sum hterm
  rw [hshift, sum_sub_distrib, ← mul_sum, ← mul_sum] at hsum
  linarith

/-- **The bound.** If every positive integer below `2 ^ 40` reaches one, a nontrivial cycle of `T₁` with
least period `p` has `p log 2 - K log 3 = corr n p ≤ 853/1000`. -/
theorem corr_le {n p : ℕ} (hV : VerifiedBelow (2 ^ 40)) (hn : 2 < n) (hp : 0 < p)
    (hper : T₁^[p] n = n) (hmin : ∀ q, 0 < q → q < p → T₁^[q] n ≠ n) :
    corr n p ≤ 853 / 1000 := by
  have hpos : ∀ i, 0 < T₁^[i] n := iterate_T₁_pos (by omega)
  have h1 := corr_le_third_odd p hpos
  have h2 := odd_part_le hper hpos
  have h3 := sum_inv_le hV hn hp hper hmin
  linarith

/-- **Upper side.** `2 ^ p < 3 ^ (K + 1)`. -/
theorem two_pow_lt_three_pow_succ {n p : ℕ} (hV : VerifiedBelow (2 ^ 40)) (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) (hmin : ∀ q, 0 < q → q < p → T₁^[q] n ≠ n) :
    2 ^ p < 3 ^ (oddCount n p + 1) := by
  have hc := corr_le hV hn hp hper hmin
  have hid := cycle_log_identity (by omega : 0 < n) hper
  have hl3 := log_three_gt
  have hlt : (p : ℝ) * Real.log 2 < ((oddCount n p + 1 : ℕ) : ℝ) * Real.log 3 := by
    push_cast
    have e : ((oddCount n p : ℝ) + 1) * Real.log 3 = (oddCount n p : ℝ) * Real.log 3 + Real.log 3 := by
      ring
    rw [e]
    norm_num at hl3
    linarith
  have hlog : Real.log ((2 : ℝ) ^ p) < Real.log ((3 : ℝ) ^ (oddCount n p + 1)) := by
    rw [Real.log_pow, Real.log_pow]
    exact hlt
  have h := (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog
  exact_mod_cast h

/-- **Lower side.** `3 ^ K < 2 ^ p`. -/
theorem three_pow_lt_two_pow {n p : ℕ} (hV : VerifiedBelow (2 ^ 40)) (hn : 2 < n)
    (hp : 0 < p) (hper : T₁^[p] n = n) : 3 ^ oddCount n p < 2 ^ p := by
  obtain ⟨_, hpos, _⟩ := cycle_window (by positivity : 0 < 2 ^ 40) hV hn hp hper
  have hlog : Real.log ((3 : ℝ) ^ oddCount n p) < Real.log ((2 : ℝ) ^ p) := by
    rw [Real.log_pow, Real.log_pow]
    linarith
  have h := (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog
  exact_mod_cast h

/-- The number of odd points of a nontrivial cycle is the integer part of `p log 2 / log 3`. -/
theorem oddCount_eq_log {n p : ℕ} (hV : VerifiedBelow (2 ^ 40)) (hn : 2 < n) (hp : 0 < p)
    (hper : T₁^[p] n = n) (hmin : ∀ q, 0 < q → q < p → T₁^[q] n ≠ n) :
    oddCount n p = Nat.log 3 (2 ^ p) :=
  (Nat.log_eq_of_pow_le_of_lt_pow (three_pow_lt_two_pow hV hn hp hper).le
    (two_pow_lt_three_pow_succ hV hn hp hper hmin)).symm

end CycleGap
end Collatz
