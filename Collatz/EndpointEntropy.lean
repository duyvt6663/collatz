import Collatz.Records

/-!
# Endpoint groups and Shannon entropy at every date (N2442 §§3–4)

This module completes the machine-checked formalization of map finding N2442
("The group of a typical start at every date and the entropy of the endpoint node"),
building directly on `Collatz/Records.lean` (which formalizes N2442 §§1–2).

For width `b ≥ 1`, sample an original start `x` uniformly from `box b = Ico 1 (2 ^ b)`.
At date `i`, write `x_i = T₁^[i] x` and `q_i = oddCount x i`. The two group conventions are:
* `valueGroup b i y` (`N_i(y)`): original starts `1 ≤ x < 2 ^ b` with `T₁^[i] x = y`;
* `jointGroup b i k y` (`J_i(k, y)`): original starts `1 ≤ x < 2 ^ b` with
  `(oddCount x i, T₁^[i] x) = (k, y)`.

## Main results

1. **Group hierarchy and forever-monotonicity** (`jointGroup_subset_valueGroup`,
   `jointGroup_mono_add`, `jointGroup_mono_le`):
   `J_i(q_i, x_i) ⊆ N_i(x_i)` at every date, and two starts agreeing on `(oddCount · i, T₁^[i] ·)`
   share all future iterates and odd-count increments, so `(jointGroup b i (oddCount x i) (T₁^[i] x)).card`
   is nondecreasing in `i` forever.
2. **Simultaneous all-dates group-size theorem (N2442 §3, Eq. (1))**
   (`typical_group_sizes_all_dates`, `typical_log_group_sizes_all_dates`):
   for `1 ≤ b` and `1 ≤ u`, outside a single finite exceptional set
   `badGroups b u ⊆ Ico 1 (2 ^ b)` satisfying
   `((badGroups b u).card : ℝ) * exp (2 * u) ≤ badGroupsPoly b * 2 ^ b`,
   every surviving start `x` satisfies **simultaneously for all `i : ℕ`**:
   `2 ^ (min (drift * i) b - E) ≤ J_i(q_i, x_i) ≤ N_i(x_i) ≤ 2 ^ (min (drift * i) b + E)`
   with explicit `E = groupError b u = 26 √(b u) + 403 u + log₂ (2 (9 b + 1) (3 b + 1))`.
3. **One-date max-vs-sum equivalence (N2442 §4, Eq. (5))**
   (`one_date_sum_le_of_valueGroup_le`, `one_date_max_vs_sum`, `one_date_joint_max_vs_sum`):
   at every date `i` with `b ≤ drift * i` and for any endpoint predicate `S`, the total start count
   `A` landing in `S` and the maximum single group size `B` in `S` satisfy
   `B ≤ A ≤ 2 ^ (groupError b u) * B + (badGroups b u).card`.
4. **Exact Shannon entropy identities and uniform all-dates asymptotic (N2442 §4)**
   (`valueEntropy_eq_sub_expected_log`, `jointEntropy_eq_sub_expected_log`,
   `valueEntropy_eq_shannon_sum`, `jointEntropy_eq_shannon_sum`,
   `abs_valueEntropy_sub_le`, `abs_jointEntropy_sub_le`):
   for all `b ≥ 2` and **all** `i : ℕ`,
   `|valueEntropy b i - max (b - drift * i) 0| ≤ 7354 * √(b * log (b + 2))`
   and likewise for `jointEntropy b i`.
-/

namespace Collatz
namespace EndpointEntropy

open Finset Collatz.Cycles Collatz.Affine Collatz.Records

/-! ## 1. Value and joint endpoint groups and forever-monotonicity -/

/-- The box of original starts `1 ≤ x < 2 ^ b`. -/
abbrev box (b : ℕ) : Finset ℕ := Finset.Ico 1 (2 ^ b)

/-- `N_i(y)`: original starts `1 ≤ x < 2 ^ b` that reach value `y` at date `i`. -/
def valueGroup (b i y : ℕ) : Finset ℕ :=
  (Finset.Ico 1 (2 ^ b)).filter (fun x => T₁^[i] x = y)

/-- `J_i(k, y)`: original starts `1 ≤ x < 2 ^ b` with odd count `k` and value `y` at date `i`. -/
def jointGroup (b i k y : ℕ) : Finset ℕ :=
  (Finset.Ico 1 (2 ^ b)).filter (fun x => oddCount x i = k ∧ T₁^[i] x = y)

lemma mem_valueGroup {b i y x : ℕ} :
    x ∈ valueGroup b i y ↔ x ∈ Finset.Ico 1 (2 ^ b) ∧ T₁^[i] x = y := by
  unfold valueGroup
  rw [mem_filter]

lemma mem_jointGroup {b i k y x : ℕ} :
    x ∈ jointGroup b i k y ↔ x ∈ Finset.Ico 1 (2 ^ b) ∧ oddCount x i = k ∧ T₁^[i] x = y := by
  unfold jointGroup
  rw [mem_filter]

lemma valueGroup_subset_box (b i y : ℕ) : valueGroup b i y ⊆ Finset.Ico 1 (2 ^ b) :=
  filter_subset _ _

lemma jointGroup_subset_box (b i k y : ℕ) : jointGroup b i k y ⊆ Finset.Ico 1 (2 ^ b) :=
  filter_subset _ _

lemma self_mem_valueGroup {b x : ℕ} (hx : x ∈ Finset.Ico 1 (2 ^ b)) (i : ℕ) :
    x ∈ valueGroup b i (T₁^[i] x) :=
  mem_valueGroup.mpr ⟨hx, rfl⟩

lemma self_mem_jointGroup {b x : ℕ} (hx : x ∈ Finset.Ico 1 (2 ^ b)) (i : ℕ) :
    x ∈ jointGroup b i (oddCount x i) (T₁^[i] x) :=
  mem_jointGroup.mpr ⟨hx, rfl, rfl⟩

lemma card_jointGroup_pos {b x : ℕ} (hx : x ∈ Finset.Ico 1 (2 ^ b)) (i : ℕ) :
    0 < (jointGroup b i (oddCount x i) (T₁^[i] x)).card :=
  card_pos.mpr ⟨x, self_mem_jointGroup hx i⟩

lemma card_valueGroup_pos {b x : ℕ} (hx : x ∈ Finset.Ico 1 (2 ^ b)) (i : ℕ) :
    0 < (valueGroup b i (T₁^[i] x)).card :=
  card_pos.mpr ⟨x, self_mem_valueGroup hx i⟩

lemma jointGroup_subset_valueGroup_finset (b i k y : ℕ) :
    jointGroup b i k y ⊆ valueGroup b i y := by
  intro x hx
  obtain ⟨hxb, _, hxy⟩ := mem_jointGroup.mp hx
  exact mem_valueGroup.mpr ⟨hxb, hxy⟩

/-- Every joint group `J_i(k, y)` is contained in the corresponding value group `N_i(y)`. -/
theorem jointGroup_subset_valueGroup (b i k y : ℕ) :
    (jointGroup b i k y).card ≤ (valueGroup b i y).card :=
  card_le_card (jointGroup_subset_valueGroup_finset b i k y)

/-- Two starts agreeing on `(oddCount · i, T₁^[i] ·)` have identical future iterates and odd counts,
so the joint group of `x` only merges (grows) under forward iteration. -/
lemma jointGroup_subset_add (b x i s : ℕ) :
    jointGroup b i (oddCount x i) (T₁^[i] x) ⊆
      jointGroup b (i + s) (oddCount x (i + s)) (T₁^[i + s] x) := by
  intro z hz
  obtain ⟨hzb, hzk, hzy⟩ := mem_jointGroup.mp hz
  refine mem_jointGroup.mpr ⟨hzb, ?_, ?_⟩
  · rw [oddCount_add z i s, oddCount_add x i s, hzk, hzy]
  · rw [iterate_add' z i s, iterate_add' x i s, hzy]

/-- **Forever-monotonicity of joint groups.** The size of `x`'s joint group is nondecreasing
from date `i` to date `i + s` for every `s : ℕ`. -/
theorem jointGroup_mono_add (b x i s : ℕ) :
    (jointGroup b i (oddCount x i) (T₁^[i] x)).card ≤
      (jointGroup b (i + s) (oddCount x (i + s)) (T₁^[i + s] x)).card :=
  card_le_card (jointGroup_subset_add b x i s)

/-- Monotonicity of `x`'s joint group size across any ordered pair of dates `i ≤ j`. -/
theorem jointGroup_mono_le (b x : ℕ) {i j : ℕ} (hij : i ≤ j) :
    (jointGroup b i (oddCount x i) (T₁^[i] x)).card ≤
      (jointGroup b j (oddCount x j) (T₁^[j] x)).card := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact jointGroup_mono_add b x i s

lemma pairwiseDisjoint_valueGroup (b i : ℕ) (S : Set ℕ) :
    S.PairwiseDisjoint (fun y => valueGroup b i y) := by
  intro y₁ _ y₂ _ hne
  change Disjoint (valueGroup b i y₁) (valueGroup b i y₂)
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  exact hne ((mem_valueGroup.mp hx₁).2.symm.trans (mem_valueGroup.mp hx₂).2)

lemma pairwiseDisjoint_jointGroup (b i : ℕ) (S : Set (ℕ × ℕ)) :
    S.PairwiseDisjoint (fun p => jointGroup b i p.1 p.2) := by
  intro p₁ _ p₂ _ hne
  change Disjoint (jointGroup b i p₁.1 p₁.2) (jointGroup b i p₂.1 p₂.2)
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨_, hk₁, hy₁⟩ := mem_jointGroup.mp hx₁
  obtain ⟨_, hk₂, hy₂⟩ := mem_jointGroup.mp hx₂
  apply hne
  ext
  · exact hk₁.symm.trans hk₂
  · exact hy₁.symm.trans hy₂

/-! ## 2. Drift enclosures and exact affine-height bridge -/

lemma drift_gt : (205 : ℝ) / 1000 < drift := by
  unfold drift
  have h := α_lt
  linarith

lemma drift_lt : drift < (21 : ℝ) / 100 := by
  unfold drift
  have h := α_gt
  linarith

lemma drift_pos : 0 < drift := by
  have h := drift_gt
  linarith

/-- If `drift * i < b` with `1 ≤ b`, then `i < 9 * b` (in fact `i < 5 * b`, since `drift > 0.205`). -/
lemma lt_nine_mul_of_drift_mul_lt {b i : ℕ} (_hb : 1 ≤ b) (hi : drift * (i : ℝ) < (b : ℝ)) :
    i < 9 * b := by
  have hd := drift_gt
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have h1 : (205 : ℝ) / 1000 * (i : ℝ) ≤ drift * (i : ℝ) :=
    mul_le_mul_of_nonneg_right hd.le hi0
  have h2 : (i : ℝ) < (9 * (b : ℝ)) := by linarith
  have h3 : (i : ℝ) < ((9 * b : ℕ) : ℝ) := by
    push_cast
    exact h2
  exact_mod_cast h3

/-- Since `3 * log 2 > 2`, `2 ^ (-3 * u) ≤ exp (-2 * u)` for all `u ≥ 0`. -/
lemma two_rpow_neg_three_le_exp_neg_two {u : ℝ} (hu : 0 ≤ u) :
    (2 : ℝ) ^ (-3 * u) ≤ Real.exp (-2 * u) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  have hlog : (69 : ℝ) / 100 < Real.log 2 := by
    have h := Collatz.Cycles.log_two_gt
    linarith
  nlinarith

/-- **Affine-height numerator bound (N2442 Eq. (2)).**
If `height x j ≤ H` for every `j < i`, then
`3 * numer x i ≤ oddCount x i * 2 ^ H * 3 ^ oddCount x i`. -/
theorem three_mul_numer_le_of_height_le {x i : ℕ} {H : ℝ}
    (hH : ∀ j < i, height x j ≤ H) :
    3 * (numer x i : ℝ) ≤ (oddCount x i : ℝ) * (2 : ℝ) ^ H * (3 : ℝ) ^ oddCount x i := by
  have hKsum : (oddCount x i : ℝ) = ∑ j ∈ range i, ((T₁^[j] x % 2 : ℕ) : ℝ) := by
    unfold oddCount
    push_cast
    rfl
  rw [numer_eq_sum]
  push_cast
  rw [Finset.mul_sum, hKsum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hji : j < i := mem_range.mp hj
  rcases Nat.mod_two_eq_zero_or_one (T₁^[j] x) with hpar | hpar
  · simp [hpar]
  · rw [hpar]
    push_cast
    have hjH : (2 : ℝ) ^ height x j ≤ (2 : ℝ) ^ H :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (hH j hji)
    rw [two_rpow_height] at hjH
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ oddCount x j := by positivity
    have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ H * (3 : ℝ) ^ oddCount x j := by
      exact (div_le_iff₀ h3pos).mp hjH
    have hsucc : oddCount x (j + 1) = oddCount x j + 1 := by
      rw [oddCount_succ, hpar]
    have hmono : oddCount x (j + 1) ≤ oddCount x i :=
      oddCount_mono x (Nat.succ_le_of_lt hji)
    have hpow_nat : 3 * 3 ^ oddCount x j * 3 ^ (oddCount x i - oddCount x (j + 1)) =
        3 ^ oddCount x i := by
      have e : oddCount x j + 1 + (oddCount x i - oddCount x (j + 1)) = oddCount x i := by omega
      calc 3 * 3 ^ oddCount x j * 3 ^ (oddCount x i - oddCount x (j + 1))
          = 3 ^ (oddCount x j + 1) * 3 ^ (oddCount x i - oddCount x (j + 1)) := by
              rw [pow_succ, mul_comm (3 ^ oddCount x j) 3]
        _ = 3 ^ (oddCount x j + 1 + (oddCount x i - oddCount x (j + 1))) := (pow_add _ _ _).symm
        _ = 3 ^ oddCount x i := by rw [e]
    have hpow : 3 * (3 : ℝ) ^ oddCount x j * (3 : ℝ) ^ (oddCount x i - oddCount x (j + 1)) =
        (3 : ℝ) ^ oddCount x i := by
      exact_mod_cast hpow_nat
    have hrem_nonneg : (0 : ℝ) ≤ (3 : ℝ) ^ (oddCount x i - oddCount x (j + 1)) := by positivity
    calc 3 * (1 * ((2 : ℝ) ^ j * (3 : ℝ) ^ (oddCount x i - oddCount x (j + 1))))
        = 3 * (2 : ℝ) ^ j * (3 : ℝ) ^ (oddCount x i - oddCount x (j + 1)) := by ring
      _ ≤ 3 * ((2 : ℝ) ^ H * (3 : ℝ) ^ oddCount x j) *
            (3 : ℝ) ^ (oddCount x i - oddCount x (j + 1)) := by
          gcongr
      _ = (2 : ℝ) ^ H *
            (3 * (3 : ℝ) ^ oddCount x j * (3 : ℝ) ^ (oddCount x i - oddCount x (j + 1))) := by
          ring
      _ = 1 * (2 : ℝ) ^ H * (3 : ℝ) ^ oddCount x i := by
          rw [hpow]
          ring

/-- Weakened form of `three_mul_numer_le_of_height_le` replacing `oddCount x i` by `i`. -/
lemma three_mul_numer_le_step_of_height_le {x i : ℕ} {H : ℝ}
    (hH : ∀ j < i, height x j ≤ H) :
    3 * (numer x i : ℝ) ≤ (i : ℝ) * (2 : ℝ) ^ H * (3 : ℝ) ^ oddCount x i := by
  have h1 := three_mul_numer_le_of_height_le hH
  have hki : (oddCount x i : ℝ) ≤ (i : ℝ) := by exact_mod_cast oddCount_le x i
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ H * (3 : ℝ) ^ oddCount x i := by positivity
  calc 3 * (numer x i : ℝ)
      ≤ (oddCount x i : ℝ) * ((2 : ℝ) ^ H * (3 : ℝ) ^ oddCount x i) := by linarith
    _ ≤ (i : ℝ) * ((2 : ℝ) ^ H * (3 : ℝ) ^ oddCount x i) :=
        mul_le_mul_of_nonneg_right hki hpos
    _ = (i : ℝ) * (2 : ℝ) ^ H * (3 : ℝ) ^ oddCount x i := by ring

/-! ## 3. N2442 §3: Simultaneous all-dates group-size control -/

/-- Target log₂ group size `m_i = min (drift * i) b`. -/
noncomputable def targetLogSize (b i : ℕ) : ℝ :=
  min (drift * (i : ℝ)) (b : ℝ)

/-- Height walk deviation bound `L = 26 √(b u)` from N2442 Eq. (4). -/
noncomputable def heightDev (b : ℕ) (u : ℝ) : ℝ :=
  26 * Real.sqrt ((b : ℝ) * u)

/-- Explicit exponent error `E(b, u) = 26 √(b u) + 403 u + log₂ (2 (9 b + 1) (3 b + 1))`
in the simultaneous all-dates group-size theorem (N2442 Eq. (1)). -/
noncomputable def groupError (b : ℕ) (u : ℝ) : ℝ :=
  heightDev b u + 403 * u + Real.logb 2 ((2 * (9 * b + 1) * (3 * b + 1) : ℕ) : ℝ)

/-- Explicit degree-6 polynomial `P(b)` bounding `(badGroups b u).card * exp (2 u) ≤ P(b) * 2 ^ b`. -/
def badGroupsPoly (b : ℕ) : ℕ :=
  2 * b * (18 * b + 1) * (9 * b + 1) ^ 3 * (9 * b + 4) + 2 * (9 * b + 1) ^ 2 * (3 * b + 2)

lemma heightDev_nonneg (b : ℕ) (u : ℝ) : 0 ≤ heightDev b u := by
  unfold heightDev
  positivity

lemma targetLogSize_nonneg (b i : ℕ) : 0 ≤ targetLogSize b i := by
  unfold targetLogSize
  exact le_min (mul_nonneg drift_pos.le (Nat.cast_nonneg i)) (Nat.cast_nonneg b)

lemma targetLogSize_le_b (b i : ℕ) : targetLogSize b i ≤ (b : ℝ) :=
  min_le_right _ _

lemma targetLogSize_le_drift (b i : ℕ) : targetLogSize b i ≤ drift * (i : ℝ) :=
  min_le_left _ _

lemma logb_poly_nonneg (b : ℕ) :
    0 ≤ Real.logb 2 ((2 * (9 * b + 1) * (3 * b + 1) : ℕ) : ℝ) := by
  apply Real.logb_nonneg (by norm_num)
  have h1 : 1 ≤ 2 * (9 * b + 1) * (3 * b + 1) := by nlinarith
  exact_mod_cast h1

lemma groupError_nonneg {b : ℕ} {u : ℝ} (hu : 0 ≤ u) : 0 ≤ groupError b u := by
  unfold groupError
  have h1 := heightDev_nonneg b u
  have h2 := logb_poly_nonneg b
  linarith

/-! ### 3.1 Early-date value bound and early small-joint-group discards -/

/-- Upper bound `(3 b + 1) 2 ^ (b - m_i + L)` on `T₁^[i] x` for good starts at `i ≤ τ ≤ 9 b`. -/
noncomputable def earlyValueBound (b i : ℕ) (u : ℝ) : ℝ :=
  (3 * (b : ℝ) + 1) * (2 : ℝ) ^ ((b : ℝ) - targetLogSize b i + heightDev b u)

lemma earlyValueBound_nonneg (b i : ℕ) (u : ℝ) : 0 ≤ earlyValueBound b i u := by
  unfold earlyValueBound
  positivity

/-- N2442 §3 Eq. (68) with explicit factor `3 b + 1`: for `x < 2 ^ b` and `i ≤ 9 b`,
if `height x j ≤ b` for all `j < i` and `drift * i - L ≤ height x i`, then
`T₁^[i] x < (3 b + 1) 2 ^ (b - m_i + L)`. -/
lemma iterate_lt_earlyValueBound {b x i : ℕ} {u : ℝ} (hx : x < 2 ^ b) (hi : i ≤ 9 * b)
    (hbefore : ∀ j < i, height x j ≤ (b : ℝ))
    (hlow : drift * (i : ℝ) - heightDev b u ≤ height x i) :
    (T₁^[i] x : ℝ) < earlyValueBound b i u := by
  have haff : (2 : ℝ) ^ i * (T₁^[i] x : ℝ) =
      (3 : ℝ) ^ oddCount x i * (x : ℝ) + (numer x i : ℝ) := by
    exact_mod_cast two_pow_mul_iterate x i
  have hnum := three_mul_numer_le_step_of_height_le (H := (b : ℝ)) hbefore
  have hi9 : (i : ℝ) ≤ 9 * (b : ℝ) := by
    have h : (i : ℝ) ≤ ((9 * b : ℕ) : ℝ) := by exact_mod_cast hi
    push_cast at h
    exact h
  have hx' : (x : ℝ) < (2 : ℝ) ^ (b : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hx
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ oddCount x i := by positivity
  have h2b_pos : (0 : ℝ) ≤ (2 : ℝ) ^ (b : ℝ) * (3 : ℝ) ^ oddCount x i := by positivity
  have hnum' : 3 * (numer x i : ℝ) ≤ 9 * (b : ℝ) * (2 : ℝ) ^ (b : ℝ) * (3 : ℝ) ^ oddCount x i := by
    calc 3 * (numer x i : ℝ)
        ≤ (i : ℝ) * ((2 : ℝ) ^ (b : ℝ) * (3 : ℝ) ^ oddCount x i) := by linarith
      _ ≤ (9 * (b : ℝ)) * ((2 : ℝ) ^ (b : ℝ) * (3 : ℝ) ^ oddCount x i) :=
          mul_le_mul_of_nonneg_right hi9 h2b_pos
      _ = 9 * (b : ℝ) * (2 : ℝ) ^ (b : ℝ) * (3 : ℝ) ^ oddCount x i := by ring
  have hHy : (2 : ℝ) ^ height x i * (T₁^[i] x : ℝ) < (3 * (b : ℝ) + 1) * (2 : ℝ) ^ (b : ℝ) := by
    rw [two_rpow_height]
    rw [div_mul_eq_mul_div, div_lt_iff₀ h3pos]
    nlinarith
  have hm : targetLogSize b i - heightDev b u ≤ height x i := by
    have htm := targetLogSize_le_drift b i
    linarith
  have hpow : (2 : ℝ) ^ (targetLogSize b i - heightDev b u) ≤ (2 : ℝ) ^ height x i :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hm
  have hy0 : (0 : ℝ) ≤ (T₁^[i] x : ℝ) := Nat.cast_nonneg _
  have hprod : (2 : ℝ) ^ (targetLogSize b i - heightDev b u) * (T₁^[i] x : ℝ) <
      (3 * (b : ℝ) + 1) * (2 : ℝ) ^ (b : ℝ) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hpow hy0) hHy
  unfold earlyValueBound
  have hpos_rpow : (0 : ℝ) < (2 : ℝ) ^ (targetLogSize b i - heightDev b u) := by positivity
  have hrew : (3 * (b : ℝ) + 1) * (2 : ℝ) ^ (b : ℝ) =
      (2 : ℝ) ^ (targetLogSize b i - heightDev b u) *
        ((3 * (b : ℝ) + 1) * (2 : ℝ) ^ ((b : ℝ) - targetLogSize b i + heightDev b u)) := by
    have e : (targetLogSize b i - heightDev b u) +
        ((b : ℝ) - targetLogSize b i + heightDev b u) = (b : ℝ) := by ring
    calc (3 * (b : ℝ) + 1) * (2 : ℝ) ^ (b : ℝ)
        = (3 * (b : ℝ) + 1) * ((2 : ℝ) ^ ((targetLogSize b i - heightDev b u) +
            ((b : ℝ) - targetLogSize b i + heightDev b u))) := by rw [e]
      _ = (3 * (b : ℝ) + 1) * ((2 : ℝ) ^ (targetLogSize b i - heightDev b u) *
            (2 : ℝ) ^ ((b : ℝ) - targetLogSize b i + heightDev b u)) := by
          rw [Real.rpow_add (by norm_num)]
      _ = (2 : ℝ) ^ (targetLogSize b i - heightDev b u) *
            ((3 * (b : ℝ) + 1) * (2 : ℝ) ^ ((b : ℝ) - targetLogSize b i + heightDev b u)) := by
          ring
  rw [hrew] at hprod
  exact lt_of_mul_lt_mul_left hprod hpos_rpow.le

/-- Candidate `(k, y)` pairs at date `i` with `k ≤ i`, `y ≤ ⌊earlyValueBound b i u⌋₊`, and
small joint group `< 2 ^ (m_i - L) * exp (-2 u)`. -/
noncomputable def earlySmallPairs (b i : ℕ) (u : ℝ) : Finset (ℕ × ℕ) :=
  (Finset.range (i + 1) ×ˢ Finset.range (⌊earlyValueBound b i u⌋₊ + 1)).filter
    (fun p => ((jointGroup b i p.1 p.2).card : ℝ) <
      (2 : ℝ) ^ (targetLogSize b i - heightDev b u) * Real.exp (-2 * u))

/-- Starts discarded at date `i` because their early joint group is too small. -/
noncomputable def earlySmallAt (b i : ℕ) (u : ℝ) : Finset ℕ :=
  (earlySmallPairs b i u).biUnion (fun p => jointGroup b i p.1 p.2)

/-- Union of early small-joint-group discards over all `i ≤ 9 b`. -/
noncomputable def earlySmallStarts (b : ℕ) (u : ℝ) : Finset ℕ :=
  (Finset.range (9 * b + 1)).biUnion (fun i => earlySmallAt b i u)

lemma earlySmallStarts_subset_box (b : ℕ) (u : ℝ) :
    earlySmallStarts b u ⊆ Finset.Ico 1 (2 ^ b) := by
  intro x hx
  rw [earlySmallStarts, mem_biUnion] at hx
  obtain ⟨i, _, hxi⟩ := hx
  rw [earlySmallAt, mem_biUnion] at hxi
  obtain ⟨p, _, hxp⟩ := hxi
  exact jointGroup_subset_box b i p.1 p.2 hxp

lemma card_earlySmallAt_mul_exp_le (b : ℕ) {i : ℕ} (hi : i ≤ 9 * b) (u : ℝ) :
    ((earlySmallAt b i u).card : ℝ) * Real.exp (2 * u) ≤
      (9 * (b : ℝ) + 1) * (3 * (b : ℝ) + 2) * (2 : ℝ) ^ b := by
  have hbi : ((earlySmallAt b i u).card : ℝ) ≤
      ∑ p ∈ earlySmallPairs b i u, ((jointGroup b i p.1 p.2).card : ℝ) := by
    exact_mod_cast (card_biUnion_le : (earlySmallAt b i u).card ≤ _)
  have hsum : ∑ p ∈ earlySmallPairs b i u, ((jointGroup b i p.1 p.2).card : ℝ) ≤
      ((earlySmallPairs b i u).card : ℝ) *
        ((2 : ℝ) ^ (targetLogSize b i - heightDev b u) * Real.exp (-2 * u)) := by
    calc ∑ p ∈ earlySmallPairs b i u, ((jointGroup b i p.1 p.2).card : ℝ)
        ≤ ∑ _p ∈ earlySmallPairs b i u,
            (2 : ℝ) ^ (targetLogSize b i - heightDev b u) * Real.exp (-2 * u) :=
          sum_le_sum fun p hp => (mem_filter.mp hp).2.le
      _ = ((earlySmallPairs b i u).card : ℝ) *
            ((2 : ℝ) ^ (targetLogSize b i - heightDev b u) * Real.exp (-2 * u)) := by
          rw [sum_const, nsmul_eq_mul]
  have hcard_pairs : (earlySmallPairs b i u).card ≤
      (i + 1) * (⌊earlyValueBound b i u⌋₊ + 1) := by
    calc (earlySmallPairs b i u).card
        ≤ (Finset.range (i + 1) ×ˢ Finset.range (⌊earlyValueBound b i u⌋₊ + 1)).card :=
          card_le_card (filter_subset _ _)
      _ = (i + 1) * (⌊earlyValueBound b i u⌋₊ + 1) := by
          rw [card_product, card_range, card_range]
  have hexp_pos : (0 : ℝ) < Real.exp (2 * u) := Real.exp_pos _
  have hexp_cancel : Real.exp (-2 * u) * Real.exp (2 * u) = 1 := by
    rw [← Real.exp_add]
    have e : -2 * u + 2 * u = 0 := by ring
    rw [e, Real.exp_zero]
  have hfloor : ((⌊earlyValueBound b i u⌋₊ + 1 : ℕ) : ℝ) ≤ earlyValueBound b i u + 1 := by
    push_cast
    linarith [Nat.floor_le (earlyValueBound_nonneg b i u)]
  have hi' : ((i + 1 : ℕ) : ℝ) ≤ 9 * (b : ℝ) + 1 := by
    have h2 : ((i + 1 : ℕ) : ℝ) ≤ ((9 * b + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hi 1
    calc ((i + 1 : ℕ) : ℝ) ≤ ((9 * b + 1 : ℕ) : ℝ) := h2
      _ = 9 * (b : ℝ) + 1 := by push_cast; ring
  have hm_le_b : targetLogSize b i - heightDev b u ≤ (b : ℝ) := by
    have h1 := targetLogSize_le_b b i
    have h2 := heightDev_nonneg b u
    linarith
  have hrpow_le : (2 : ℝ) ^ (targetLogSize b i - heightDev b u) ≤ (2 : ℝ) ^ (b : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_le_b
  have hprod_val : (earlyValueBound b i u + 1) * (2 : ℝ) ^ (targetLogSize b i - heightDev b u) ≤
      (3 * (b : ℝ) + 2) * (2 : ℝ) ^ b := by
    unfold earlyValueBound
    rw [add_mul, one_mul]
    have e : ((b : ℝ) - targetLogSize b i + heightDev b u) +
        (targetLogSize b i - heightDev b u) = (b : ℝ) := by ring
    have hmul : (3 * (b : ℝ) + 1) * (2 : ℝ) ^ ((b : ℝ) - targetLogSize b i + heightDev b u) *
        (2 : ℝ) ^ (targetLogSize b i - heightDev b u) =
        (3 * (b : ℝ) + 1) * (2 : ℝ) ^ (b : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add (by norm_num), e]
    rw [hmul]
    have hb_cast : (2 : ℝ) ^ (b : ℝ) = (2 : ℝ) ^ b := Real.rpow_natCast 2 b
    rw [hb_cast] at hrpow_le ⊢
    nlinarith
  have hrpow_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (targetLogSize b i - heightDev b u) := by positivity
  calc ((earlySmallAt b i u).card : ℝ) * Real.exp (2 * u)
      ≤ ((earlySmallPairs b i u).card : ℝ) *
          ((2 : ℝ) ^ (targetLogSize b i - heightDev b u) * Real.exp (-2 * u)) *
          Real.exp (2 * u) := by
        exact mul_le_mul_of_nonneg_right (hbi.trans hsum) hexp_pos.le
    _ = ((earlySmallPairs b i u).card : ℝ) * (2 : ℝ) ^ (targetLogSize b i - heightDev b u) := by
        rw [mul_assoc, mul_assoc, hexp_cancel, mul_one]
    _ ≤ (((i + 1) * (⌊earlyValueBound b i u⌋₊ + 1) : ℕ) : ℝ) *
          (2 : ℝ) ^ (targetLogSize b i - heightDev b u) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_pairs) hrpow_nonneg
    _ = ((i + 1 : ℕ) : ℝ) *
          (((⌊earlyValueBound b i u⌋₊ + 1 : ℕ) : ℝ) *
            (2 : ℝ) ^ (targetLogSize b i - heightDev b u)) := by
        push_cast
        ring
    _ ≤ (9 * (b : ℝ) + 1) * ((earlyValueBound b i u + 1) *
          (2 : ℝ) ^ (targetLogSize b i - heightDev b u)) := by
        refine mul_le_mul hi' (mul_le_mul_of_nonneg_right hfloor hrpow_nonneg) (by positivity)
          (by positivity)
    _ ≤ (9 * (b : ℝ) + 1) * ((3 * (b : ℝ) + 2) * (2 : ℝ) ^ b) :=
        mul_le_mul_of_nonneg_left hprod_val (by positivity)
    _ = (9 * (b : ℝ) + 1) * (3 * (b : ℝ) + 2) * (2 : ℝ) ^ b := by ring

lemma card_earlySmallStarts_mul_exp_le (b : ℕ) (u : ℝ) :
    ((earlySmallStarts b u).card : ℝ) * Real.exp (2 * u) ≤
      (9 * (b : ℝ) + 1) ^ 2 * (3 * (b : ℝ) + 2) * (2 : ℝ) ^ b := by
  have hbi : ((earlySmallStarts b u).card : ℝ) ≤
      ∑ i ∈ range (9 * b + 1), ((earlySmallAt b i u).card : ℝ) := by
    exact_mod_cast (card_biUnion_le : (earlySmallStarts b u).card ≤ _)
  have hexp_pos : (0 : ℝ) < Real.exp (2 * u) := Real.exp_pos _
  calc ((earlySmallStarts b u).card : ℝ) * Real.exp (2 * u)
      ≤ (∑ i ∈ range (9 * b + 1), ((earlySmallAt b i u).card : ℝ)) * Real.exp (2 * u) :=
        mul_le_mul_of_nonneg_right hbi hexp_pos.le
    _ = ∑ i ∈ range (9 * b + 1), ((earlySmallAt b i u).card : ℝ) * Real.exp (2 * u) := by
        rw [Finset.sum_mul]
    _ ≤ ∑ _i ∈ range (9 * b + 1), (9 * (b : ℝ) + 1) * (3 * (b : ℝ) + 2) * (2 : ℝ) ^ b :=
        sum_le_sum fun i hi => card_earlySmallAt_mul_exp_le b (Nat.lt_succ_iff.mp (mem_range.mp hi)) u
    _ = (9 * (b : ℝ) + 1) ^ 2 * (3 * (b : ℝ) + 2) * (2 : ℝ) ^ b := by
        rw [sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring

lemma le_card_jointGroup_of_notMem_earlySmallStarts {b x i : ℕ} {u : ℝ}
    (hxb : x ∈ Finset.Ico 1 (2 ^ b)) (hi : i ≤ 9 * b)
    (hbefore : ∀ j < i, height x j ≤ (b : ℝ))
    (hlow : drift * (i : ℝ) - heightDev b u ≤ height x i)
    (hnot : x ∉ earlySmallStarts b u) :
    (2 : ℝ) ^ (targetLogSize b i - heightDev b u) * Real.exp (-2 * u) ≤
      ((jointGroup b i (oddCount x i) (T₁^[i] x)).card : ℝ) := by
  by_contra hlt
  replace hlt := lt_of_not_ge hlt
  apply hnot
  rw [earlySmallStarts, mem_biUnion]
  refine ⟨i, mem_range.mpr (Nat.lt_succ_of_le hi), ?_⟩
  rw [earlySmallAt, mem_biUnion]
  refine ⟨(oddCount x i, T₁^[i] x), ?_, self_mem_jointGroup hxb i⟩
  rw [earlySmallPairs, mem_filter]
  have hxlt : x < 2 ^ b := (mem_Ico.mp hxb).2
  have hval := iterate_lt_earlyValueBound hxlt hi hbefore hlow
  have hfloor : T₁^[i] x ≤ ⌊earlyValueBound b i u⌋₊ := Nat.le_floor hval.le
  refine ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (oddCount_le x i)),
    mem_range.mpr (Nat.lt_succ_of_le hfloor)⟩, hlt⟩

/-! ### 3.2 Terminal record triples and forever-propagation of the lower bound -/

/-- Terminal value cap `2 ^ (400 u) + 3 b` at the stopping record `τ ≤ 9 b`. -/
noncomputable def terminalValueBound (b : ℕ) (u : ℝ) : ℝ :=
  (2 : ℝ) ^ (400 * u) + 3 * (b : ℝ)

lemma terminalValueBound_nonneg (b : ℕ) (u : ℝ) : 0 ≤ terminalValueBound b u := by
  unfold terminalValueBound
  positivity

/-- Candidate terminal triples `(t, (k, z))` with `t ≤ 9 b`, `k ≤ 9 b`,
`z ≤ ⌊2 ^ (400 u) + 3 b⌋₊`, and `jointGroup b t k z` below `2 ^ (b - 400 u) * exp (-2 u)`. -/
noncomputable def terminalSmallTriples (b : ℕ) (u : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (9 * b + 1) ×ˢ
    (Finset.range (9 * b + 1) ×ˢ Finset.range (⌊terminalValueBound b u⌋₊ + 1))).filter
    (fun q => ((jointGroup b q.1 q.2.1 q.2.2).card : ℝ) <
      (2 : ℝ) ^ ((b : ℝ) - 400 * u) * Real.exp (-2 * u))

/-- Starts discarded because their terminal record joint group is too small. -/
noncomputable def terminalSmallStarts (b : ℕ) (u : ℝ) : Finset ℕ :=
  (terminalSmallTriples b u).biUnion (fun q => jointGroup b q.1 q.2.1 q.2.2)

lemma terminalSmallStarts_subset_box (b : ℕ) (u : ℝ) :
    terminalSmallStarts b u ⊆ Finset.Ico 1 (2 ^ b) := by
  intro x hx
  rw [terminalSmallStarts, mem_biUnion] at hx
  obtain ⟨q, _, hxq⟩ := hx
  exact jointGroup_subset_box b q.1 q.2.1 q.2.2 hxq

lemma card_terminalSmallStarts_mul_exp_le (b : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ((terminalSmallStarts b u).card : ℝ) * Real.exp (2 * u) ≤
      (9 * (b : ℝ) + 1) ^ 2 * (3 * (b : ℝ) + 2) * (2 : ℝ) ^ b := by
  have hbi : ((terminalSmallStarts b u).card : ℝ) ≤
      ∑ q ∈ terminalSmallTriples b u, ((jointGroup b q.1 q.2.1 q.2.2).card : ℝ) := by
    exact_mod_cast (card_biUnion_le : (terminalSmallStarts b u).card ≤ _)
  have hsum : ∑ q ∈ terminalSmallTriples b u, ((jointGroup b q.1 q.2.1 q.2.2).card : ℝ) ≤
      ((terminalSmallTriples b u).card : ℝ) *
        ((2 : ℝ) ^ ((b : ℝ) - 400 * u) * Real.exp (-2 * u)) := by
    calc ∑ q ∈ terminalSmallTriples b u, ((jointGroup b q.1 q.2.1 q.2.2).card : ℝ)
        ≤ ∑ _q ∈ terminalSmallTriples b u,
            (2 : ℝ) ^ ((b : ℝ) - 400 * u) * Real.exp (-2 * u) :=
          sum_le_sum fun q hq => (mem_filter.mp hq).2.le
      _ = ((terminalSmallTriples b u).card : ℝ) *
            ((2 : ℝ) ^ ((b : ℝ) - 400 * u) * Real.exp (-2 * u)) := by
          rw [sum_const, nsmul_eq_mul]
  have hcard_triples : (terminalSmallTriples b u).card ≤
      (9 * b + 1) * ((9 * b + 1) * (⌊terminalValueBound b u⌋₊ + 1)) := by
    calc (terminalSmallTriples b u).card
        ≤ (Finset.range (9 * b + 1) ×ˢ
            (Finset.range (9 * b + 1) ×ˢ Finset.range (⌊terminalValueBound b u⌋₊ + 1))).card :=
          card_le_card (filter_subset _ _)
      _ = (9 * b + 1) * ((9 * b + 1) * (⌊terminalValueBound b u⌋₊ + 1)) := by
          rw [card_product, card_product, card_range, card_range]
  have hexp_pos : (0 : ℝ) < Real.exp (2 * u) := Real.exp_pos _
  have hexp_cancel : Real.exp (-2 * u) * Real.exp (2 * u) = 1 := by
    rw [← Real.exp_add]
    have e : -2 * u + 2 * u = 0 := by ring
    rw [e, Real.exp_zero]
  have hfloor : ((⌊terminalValueBound b u⌋₊ + 1 : ℕ) : ℝ) ≤ terminalValueBound b u + 1 := by
    push_cast
    linarith [Nat.floor_le (terminalValueBound_nonneg b u)]
  have hrpow_le : (2 : ℝ) ^ ((b : ℝ) - 400 * u) ≤ (2 : ℝ) ^ (b : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hprod_val : (terminalValueBound b u + 1) * (2 : ℝ) ^ ((b : ℝ) - 400 * u) ≤
      (3 * (b : ℝ) + 2) * (2 : ℝ) ^ b := by
    unfold terminalValueBound
    have e1 : (2 : ℝ) ^ (400 * u) + 3 * (b : ℝ) + 1 =
        (2 : ℝ) ^ (400 * u) + (3 * (b : ℝ) + 1) := by ring
    rw [e1, add_mul]
    have e2 : 400 * u + ((b : ℝ) - 400 * u) = (b : ℝ) := by ring
    rw [← Real.rpow_add (by norm_num), e2]
    have hb_cast : (2 : ℝ) ^ (b : ℝ) = (2 : ℝ) ^ b := Real.rpow_natCast 2 b
    rw [hb_cast] at hrpow_le ⊢
    have h3b1 : (0 : ℝ) ≤ 3 * (b : ℝ) + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hrpow_le h3b1]
  have hrpow_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) - 400 * u) := by positivity
  calc ((terminalSmallStarts b u).card : ℝ) * Real.exp (2 * u)
      ≤ ((terminalSmallTriples b u).card : ℝ) *
          ((2 : ℝ) ^ ((b : ℝ) - 400 * u) * Real.exp (-2 * u)) * Real.exp (2 * u) :=
        mul_le_mul_of_nonneg_right (hbi.trans hsum) hexp_pos.le
    _ = ((terminalSmallTriples b u).card : ℝ) * (2 : ℝ) ^ ((b : ℝ) - 400 * u) := by
        rw [mul_assoc, mul_assoc, hexp_cancel, mul_one]
    _ ≤ (((9 * b + 1) * ((9 * b + 1) * (⌊terminalValueBound b u⌋₊ + 1)) : ℕ) : ℝ) *
          (2 : ℝ) ^ ((b : ℝ) - 400 * u) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_triples) hrpow_nonneg
    _ = (9 * (b : ℝ) + 1) ^ 2 *
          (((⌊terminalValueBound b u⌋₊ + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((b : ℝ) - 400 * u)) := by
        push_cast
        ring
    _ ≤ (9 * (b : ℝ) + 1) ^ 2 * ((terminalValueBound b u + 1) *
          (2 : ℝ) ^ ((b : ℝ) - 400 * u)) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hfloor hrpow_nonneg) (by positivity)
    _ ≤ (9 * (b : ℝ) + 1) ^ 2 * ((3 * (b : ℝ) + 2) * (2 : ℝ) ^ b) :=
        mul_le_mul_of_nonneg_left hprod_val (by positivity)
    _ = (9 * (b : ℝ) + 1) ^ 2 * (3 * (b : ℝ) + 2) * (2 : ℝ) ^ b := by ring

/-- By `jointGroup_mono_le`, surviving the terminal discard at `τ` guarantees the joint-group
lower bound at **every** later date `i ≥ τ` forever. -/
lemma le_card_jointGroup_of_notMem_terminalSmallStarts {b x τ i : ℕ} {u : ℝ}
    (hxb : x ∈ Finset.Ico 1 (2 ^ b)) (hτ : τ ≤ 9 * b)
    (hval : (T₁^[τ] x : ℝ) < terminalValueBound b u)
    (hnot : x ∉ terminalSmallStarts b u) (hτi : τ ≤ i) :
    (2 : ℝ) ^ ((b : ℝ) - 400 * u) * Real.exp (-2 * u) ≤
      ((jointGroup b i (oddCount x i) (T₁^[i] x)).card : ℝ) := by
  have hτ_le : (2 : ℝ) ^ ((b : ℝ) - 400 * u) * Real.exp (-2 * u) ≤
      ((jointGroup b τ (oddCount x τ) (T₁^[τ] x)).card : ℝ) := by
    by_contra hlt
    replace hlt := lt_of_not_ge hlt
    apply hnot
    rw [terminalSmallStarts, mem_biUnion]
    refine ⟨(τ, (oddCount x τ, T₁^[τ] x)), ?_, self_mem_jointGroup hxb τ⟩
    rw [terminalSmallTriples, mem_filter]
    have hfloor : T₁^[τ] x ≤ ⌊terminalValueBound b u⌋₊ := Nat.le_floor hval.le
    have hk9 : oddCount x τ ≤ 9 * b := (oddCount_le x τ).trans hτ
    refine ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hτ),
      mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hk9),
        mem_range.mpr (Nat.lt_succ_of_le hfloor)⟩⟩, hlt⟩
  have hmono : ((jointGroup b τ (oddCount x τ) (T₁^[τ] x)).card : ℝ) ≤
      ((jointGroup b i (oddCount x i) (T₁^[i] x)).card : ℝ) := by
    exact_mod_cast jointGroup_mono_le b x hτi
  exact hτ_le.trans hmono

/-! ### 3.3 Upper bound on value groups via majority-bad elimination -/

/-- Upper bound `U = (9 b + 1) (3 b + 1) 2 ^ (drift * i + L)` on the number of good starts in
`valueGroup b i y` whenever `drift * i < b - 400 u - L`. -/
noncomputable def upperGoodBound (b i : ℕ) (u : ℝ) : ℝ :=
  (9 * (b : ℝ) + 1) * (3 * (b : ℝ) + 1) * (2 : ℝ) ^ (drift * (i : ℝ) + heightDev b u)

/-- Whenever `drift * i < b - 400 u - L`, **every** good start `x < 2 ^ b` has `i < τ`,
and in particular `height x j ≤ drift * i + L` for all `j ≤ i`. -/
lemma good_height_le_of_drift_lt {b x i : ℕ} {u : ℝ} (hu : 1 ≤ u) (hx : x < 2 ^ b)
    (hgood : x ∉ failSomeRecordTest b (9 * b) u)
    (hsmall : drift * (i : ℝ) < (b : ℝ) - 400 * u - heightDev b u) :
    ∀ j ≤ i, height x j ≤ drift * (i : ℝ) + heightDev b u := by
  obtain ⟨τ, _, _, hτlow, _, hwalk, _⟩ := (typical_height_walk b u hu).2 x hx hgood
  have hτ_dev : |height x τ - drift * (τ : ℝ)| ≤ heightDev b u := (hwalk τ le_rfl).2
  have hτ_drift : height x τ - heightDev b u ≤ drift * (τ : ℝ) := by
    have h1 := (abs_le.mp hτ_dev).2
    linarith
  have hi_lt_τ_real : drift * (i : ℝ) < drift * (τ : ℝ) := by linarith
  have hi_lt_τ_cast : (i : ℝ) < (τ : ℝ) := lt_of_mul_lt_mul_left hi_lt_τ_real drift_pos.le
  have hi_lt_τ : i < τ := by exact_mod_cast hi_lt_τ_cast
  intro j hji
  have hjτ : j ≤ τ := hji.trans hi_lt_τ.le
  have hj_dev : |height x j - drift * (j : ℝ)| ≤ heightDev b u := (hwalk j hjτ).2
  have hj_up : height x j ≤ drift * (j : ℝ) + heightDev b u := by
    have h1 := (abs_le.mp hj_dev).2
    linarith
  have hji_real : (j : ℝ) ≤ (i : ℝ) := by exact_mod_cast hji
  have hdrift_mono : drift * (j : ℝ) ≤ drift * (i : ℝ) :=
    mul_le_mul_of_nonneg_left hji_real drift_pos.le
  linarith

/-- At fixed `(i, k, y)` with `drift * i < b - 400 u - L`, the good starts in `jointGroup b i k y`
have pairwise gap at most `3 b * 2 ^ (drift * i + L)`, so there are at most
`⌊3 b * 2 ^ (drift * i + L)⌋₊ + 1` of them. -/
lemma card_good_jointGroup_le {b i k y : ℕ} {u : ℝ} (hb : 1 ≤ b) (hu : 1 ≤ u)
    (hsmall : drift * (i : ℝ) < (b : ℝ) - 400 * u - heightDev b u) :
    (jointGroup b i k y \ failSomeRecordTest b (9 * b) u).card ≤
      ⌊3 * (b : ℝ) * (2 : ℝ) ^ (drift * (i : ℝ) + heightDev b u)⌋₊ + 1 := by
  apply card_le_of_gap
  intro x₁ hx₁ x₂ hx₂ hx₁₂
  rw [mem_sdiff] at hx₁ hx₂
  obtain ⟨hx₁j, hx₁good⟩ := hx₁
  obtain ⟨hx₂j, _⟩ := hx₂
  obtain ⟨hx₁b, hx₁k, hx₁y⟩ := mem_jointGroup.mp hx₁j
  obtain ⟨_, hx₂k, hx₂y⟩ := mem_jointGroup.mp hx₂j
  have hx₁lt : x₁ < 2 ^ b := (mem_Ico.mp hx₁b).2
  have hi9 : i < 9 * b := by
    have hL0 := heightDev_nonneg b u
    exact lt_nine_mul_of_drift_mul_lt hb (by linarith)
  have hH : ∀ j < i, height x₁ j ≤ drift * (i : ℝ) + heightDev b u := fun j hj =>
    good_height_le_of_drift_lt hu hx₁lt hx₁good hsmall j hj.le
  have hnum := three_mul_numer_le_step_of_height_le hH
  rw [hx₁k] at hnum
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hx₁₂
  rw [Nat.add_sub_cancel_left]
  have ax₁ := two_pow_mul_iterate x₁ i
  have ax₂ := two_pow_mul_iterate (x₁ + d) i
  rw [hx₁k, hx₁y] at ax₁
  rw [hx₂k, hx₂y, Nat.mul_add] at ax₂
  have hd_nat : 3 ^ k * d ≤ numer x₁ i := by omega
  have hd_real : (3 : ℝ) ^ k * (d : ℝ) ≤ (numer x₁ i : ℝ) := by exact_mod_cast hd_nat
  have hi9_real : (i : ℝ) ≤ 9 * (b : ℝ) := by
    have h : (i : ℝ) ≤ ((9 * b : ℕ) : ℝ) := by exact_mod_cast hi9.le
    push_cast at h
    exact h
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (drift * (i : ℝ) + heightDev b u) * (3 : ℝ) ^ k := by
    positivity
  have h3d : 3 * ((3 : ℝ) ^ k * (d : ℝ)) ≤
      9 * (b : ℝ) * (2 : ℝ) ^ (drift * (i : ℝ) + heightDev b u) * (3 : ℝ) ^ k := by
    calc 3 * ((3 : ℝ) ^ k * (d : ℝ))
        ≤ 3 * (numer x₁ i : ℝ) := by linarith
      _ ≤ (i : ℝ) * ((2 : ℝ) ^ (drift * (i : ℝ) + heightDev b u) * (3 : ℝ) ^ k) := by linarith
      _ ≤ (9 * (b : ℝ)) * ((2 : ℝ) ^ (drift * (i : ℝ) + heightDev b u) * (3 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_right hi9_real hpos
      _ = 9 * (b : ℝ) * (2 : ℝ) ^ (drift * (i : ℝ) + heightDev b u) * (3 : ℝ) ^ k := by ring
  have h3k_pos : (0 : ℝ) < 3 * (3 : ℝ) ^ k := by positivity
  have hd_le : (d : ℝ) ≤ 3 * (b : ℝ) * (2 : ℝ) ^ (drift * (i : ℝ) + heightDev b u) := by
    have hrew : 3 * (3 : ℝ) ^ k * (d : ℝ) ≤
        3 * (3 : ℝ) ^ k * (3 * (b : ℝ) * (2 : ℝ) ^ (drift * (i : ℝ) + heightDev b u)) := by
      linarith
    exact le_of_mul_le_mul_left hrew h3k_pos
  exact Nat.le_floor hd_le

/-- Summing `card_good_jointGroup_le` over `k ≤ i < 9 b` bounds the good starts in
`valueGroup b i y` by `upperGoodBound b i u`. -/
lemma card_good_valueGroup_le {b i : ℕ} (y : ℕ) {u : ℝ} (hb : 1 ≤ b) (hu : 1 ≤ u)
    (hsmall : drift * (i : ℝ) < (b : ℝ) - 400 * u - heightDev b u) :
    ((valueGroup b i y \ failSomeRecordTest b (9 * b) u).card : ℝ) ≤ upperGoodBound b i u := by
  have hi9 : i < 9 * b := by
    have hL0 := heightDev_nonneg b u
    exact lt_nine_mul_of_drift_mul_lt hb (by linarith)
  have hsub : valueGroup b i y \ failSomeRecordTest b (9 * b) u ⊆
      (Finset.range (i + 1)).biUnion
        (fun k => jointGroup b i k y \ failSomeRecordTest b (9 * b) u) := by
    intro x hx
    rw [mem_sdiff] at hx
    obtain ⟨hxv, hxgood⟩ := hx
    obtain ⟨hxb, hxy⟩ := mem_valueGroup.mp hxv
    rw [mem_biUnion]
    refine ⟨oddCount x i, mem_range.mpr (Nat.lt_succ_of_le (oddCount_le x i)), ?_⟩
    exact mem_sdiff.mpr ⟨mem_jointGroup.mpr ⟨hxb, rfl, hxy⟩, hxgood⟩
  have hcard_nat : (valueGroup b i y \ failSomeRecordTest b (9 * b) u).card ≤
      (i + 1) * (⌊3 * (b : ℝ) * (2 : ℝ) ^ (drift * (i : ℝ) + heightDev b u)⌋₊ + 1) := by
    calc (valueGroup b i y \ failSomeRecordTest b (9 * b) u).card
        ≤ ((Finset.range (i + 1)).biUnion
            (fun k => jointGroup b i k y \ failSomeRecordTest b (9 * b) u)).card :=
          card_le_card hsub
      _ ≤ ∑ k ∈ range (i + 1),
            (jointGroup b i k y \ failSomeRecordTest b (9 * b) u).card := card_biUnion_le
      _ ≤ ∑ _k ∈ range (i + 1),
            (⌊3 * (b : ℝ) * (2 : ℝ) ^ (drift * (i : ℝ) + heightDev b u)⌋₊ + 1) :=
          sum_le_sum fun k _ => card_good_jointGroup_le hb hu hsmall
      _ = (i + 1) * (⌊3 * (b : ℝ) * (2 : ℝ) ^ (drift * (i : ℝ) + heightDev b u)⌋₊ + 1) := by
          rw [sum_const, card_range, smul_eq_mul]
  have hexp_nonneg : 0 ≤ drift * (i : ℝ) + heightDev b u :=
    add_nonneg (mul_nonneg drift_pos.le (Nat.cast_nonneg i)) (heightDev_nonneg b u)
  have hrpow_ge_one : (1 : ℝ) ≤ (2 : ℝ) ^ (drift * (i : ℝ) + heightDev b u) :=
    Real.one_le_rpow (by norm_num) hexp_nonneg
  have hfloor : ((⌊3 * (b : ℝ) * (2 : ℝ) ^ (drift * (i : ℝ) + heightDev b u)⌋₊ + 1 : ℕ) : ℝ) ≤
      (3 * (b : ℝ) + 1) * (2 : ℝ) ^ (drift * (i : ℝ) + heightDev b u) := by
    have hf := Nat.floor_le
      (by positivity : (0 : ℝ) ≤ 3 * (b : ℝ) * (2 : ℝ) ^ (drift * (i : ℝ) + heightDev b u))
    push_cast
    linarith
  have hi_le : ((i + 1 : ℕ) : ℝ) ≤ 9 * (b : ℝ) + 1 := by
    have h1 : i + 1 ≤ 9 * b + 1 := by omega
    have h2 : ((i + 1 : ℕ) : ℝ) ≤ ((9 * b + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    calc ((i + 1 : ℕ) : ℝ) ≤ ((9 * b + 1 : ℕ) : ℝ) := h2
      _ = 9 * (b : ℝ) + 1 := by push_cast; ring
  calc ((valueGroup b i y \ failSomeRecordTest b (9 * b) u).card : ℝ)
      ≤ (((i + 1) * (⌊3 * (b : ℝ) * (2 : ℝ) ^ (drift * (i : ℝ) + heightDev b u)⌋₊ + 1) : ℕ) : ℝ) :=
        by exact_mod_cast hcard_nat
    _ = ((i + 1 : ℕ) : ℝ) *
          ((⌊3 * (b : ℝ) * (2 : ℝ) ^ (drift * (i : ℝ) + heightDev b u)⌋₊ + 1 : ℕ) : ℝ) := by
        push_cast
        ring
    _ ≤ (9 * (b : ℝ) + 1) * ((3 * (b : ℝ) + 1) * (2 : ℝ) ^ (drift * (i : ℝ) + heightDev b u)) :=
        mul_le_mul hi_le hfloor (by positivity) (by positivity)
    _ = upperGoodBound b i u := by
        unfold upperGoodBound
        ring

/-- Endpoints `y` at date `i` whose value group exceeds `2 * upperGoodBound b i u`. -/
noncomputable def largeValueEndpoints (b i : ℕ) (u : ℝ) : Finset ℕ :=
  ((Finset.Ico 1 (2 ^ b)).image (T₁^[i])).filter
    (fun y => 2 * upperGoodBound b i u < ((valueGroup b i y).card : ℝ))

/-- Starts at date `i` landing in an oversized value group (`> 2 * upperGoodBound b i u`). -/
noncomputable def largeValueAt (b i : ℕ) (u : ℝ) : Finset ℕ :=
  (largeValueEndpoints b i u).biUnion (fun y => valueGroup b i y)

/-- Union of oversized-value-group discards across all early dates `i < 9 b` with
`drift * i < b - 400 u - L`. -/
noncomputable def largeValueStarts (b : ℕ) (u : ℝ) : Finset ℕ :=
  ((Finset.range (9 * b)).filter
    (fun i : ℕ => drift * (i : ℝ) < (b : ℝ) - 400 * u - heightDev b u)).biUnion
    (fun i => largeValueAt b i u)

lemma largeValueStarts_subset_box (b : ℕ) (u : ℝ) :
    largeValueStarts b u ⊆ Finset.Ico 1 (2 ^ b) := by
  intro x hx
  rw [largeValueStarts, mem_biUnion] at hx
  obtain ⟨i, _, hxi⟩ := hx
  rw [largeValueAt, mem_biUnion] at hxi
  obtain ⟨y, _, hxy⟩ := hxi
  exact valueGroup_subset_box b i y hxy

/-- **Majority-bad bound (N2442 §3).** Whenever `drift * i < b - 400 u - L`, every value group of
size `> 2 U` has more than half its members in `failSomeRecordTest b (9 * b) u`, so the union of
all such value groups at date `i` has cardinality at most `2 * (failSomeRecordTest b (9 * b) u).card`. -/
lemma card_largeValueAt_le {b i : ℕ} {u : ℝ} (hb : 1 ≤ b) (hu : 1 ≤ u)
    (hsmall : drift * (i : ℝ) < (b : ℝ) - 400 * u - heightDev b u) :
    (largeValueAt b i u).card ≤ 2 * (failSomeRecordTest b (9 * b) u).card := by
  have hpoint : ∀ y ∈ largeValueEndpoints b i u,
      (valueGroup b i y).card ≤ 2 * (valueGroup b i y ∩ failSomeRecordTest b (9 * b) u).card := by
    intro y hy
    have hgt : 2 * upperGoodBound b i u < ((valueGroup b i y).card : ℝ) := (mem_filter.mp hy).2
    have hgood := card_good_valueGroup_le y hb hu hsmall
    have hsplit_nat : (valueGroup b i y).card ≤
        (valueGroup b i y \ failSomeRecordTest b (9 * b) u).card +
          (valueGroup b i y ∩ failSomeRecordTest b (9 * b) u).card := by
      have hsub : valueGroup b i y ⊆
          (valueGroup b i y \ failSomeRecordTest b (9 * b) u) ∪
            (valueGroup b i y ∩ failSomeRecordTest b (9 * b) u) := by
        intro x hx
        by_cases hxf : x ∈ failSomeRecordTest b (9 * b) u
        · exact mem_union_right _ (mem_inter.mpr ⟨hx, hxf⟩)
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hxf⟩)
      exact (card_le_card hsub).trans (card_union_le _ _)
    have hsplit_real : ((valueGroup b i y).card : ℝ) ≤
        ((valueGroup b i y \ failSomeRecordTest b (9 * b) u).card : ℝ) +
          ((valueGroup b i y ∩ failSomeRecordTest b (9 * b) u).card : ℝ) := by
      exact_mod_cast hsplit_nat
    have hlt_real : ((valueGroup b i y).card : ℝ) <
        ((2 * (valueGroup b i y ∩ failSomeRecordTest b (9 * b) u).card : ℕ) : ℝ) := by
      push_cast
      linarith
    exact (Nat.cast_lt.mp hlt_real).le
  have hdisj : (↑(largeValueEndpoints b i u) : Set ℕ).PairwiseDisjoint
      (fun y => valueGroup b i y ∩ failSomeRecordTest b (9 * b) u) := by
    intro y₁ hy₁ y₂ hy₂ hne
    exact Disjoint.mono inter_subset_left inter_subset_left
      (pairwiseDisjoint_valueGroup b i _ hy₁ hy₂ hne)
  have hsub_fail : (largeValueEndpoints b i u).biUnion
      (fun y => valueGroup b i y ∩ failSomeRecordTest b (9 * b) u) ⊆
      failSomeRecordTest b (9 * b) u := by
    intro x hx
    rw [mem_biUnion] at hx
    obtain ⟨y, _, hxy⟩ := hx
    exact (mem_inter.mp hxy).2
  calc (largeValueAt b i u).card
      ≤ ∑ y ∈ largeValueEndpoints b i u, (valueGroup b i y).card := card_biUnion_le
    _ ≤ ∑ y ∈ largeValueEndpoints b i u,
          2 * (valueGroup b i y ∩ failSomeRecordTest b (9 * b) u).card :=
        sum_le_sum hpoint
    _ = 2 * ∑ y ∈ largeValueEndpoints b i u,
          (valueGroup b i y ∩ failSomeRecordTest b (9 * b) u).card := by
        rw [← Finset.mul_sum]
    _ = 2 * ((largeValueEndpoints b i u).biUnion
          (fun y => valueGroup b i y ∩ failSomeRecordTest b (9 * b) u)).card := by
        rw [card_biUnion hdisj]
    _ ≤ 2 * (failSomeRecordTest b (9 * b) u).card :=
        Nat.mul_le_mul_left 2 (card_le_card hsub_fail)

lemma card_largeValueStarts_le {b : ℕ} {u : ℝ} (hb : 1 ≤ b) (hu : 1 ≤ u) :
    (largeValueStarts b u).card ≤ 18 * b * (failSomeRecordTest b (9 * b) u).card := by
  let earlyDates := (Finset.range (9 * b)).filter
    (fun i : ℕ => drift * (i : ℝ) < (b : ℝ) - 400 * u - heightDev b u)
  calc (largeValueStarts b u).card
      ≤ ∑ i ∈ earlyDates, (largeValueAt b i u).card := card_biUnion_le
    _ ≤ ∑ _i ∈ earlyDates, 2 * (failSomeRecordTest b (9 * b) u).card :=
        sum_le_sum fun i hi => card_largeValueAt_le hb hu (mem_filter.mp hi).2
    _ = earlyDates.card * (2 * (failSomeRecordTest b (9 * b) u).card) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ (9 * b) * (2 * (failSomeRecordTest b (9 * b) u).card) := by
        have hc : earlyDates.card ≤ 9 * b := by
          calc earlyDates.card ≤ (Finset.range (9 * b)).card := card_le_card (filter_subset _ _)
            _ = 9 * b := card_range _
        exact Nat.mul_le_mul_right _ hc
    _ = 18 * b * (failSomeRecordTest b (9 * b) u).card := by ring

/-! ### 3.4 Combined exceptional set `badGroups` and Master Theorem -/

/-- The single finite exceptional set of starts `1 ≤ x < 2 ^ b` excluded in N2442 §3. -/
noncomputable def badGroups (b : ℕ) (u : ℝ) : Finset ℕ :=
  (Finset.Ico 1 (2 ^ b) ∩ failSomeRecordTest b (9 * b) u) ∪
    earlySmallStarts b u ∪ terminalSmallStarts b u ∪ largeValueStarts b u

lemma badGroups_subset_box (b : ℕ) (u : ℝ) :
    badGroups b u ⊆ Finset.Ico 1 (2 ^ b) := by
  intro x hx
  unfold badGroups at hx
  rcases mem_union.mp hx with hx123 | hx4
  · rcases mem_union.mp hx123 with hx12 | hx3
    · rcases mem_union.mp hx12 with hx1 | hx2
      · exact (mem_inter.mp hx1).1
      · exact earlySmallStarts_subset_box b u hx2
    · exact terminalSmallStarts_subset_box b u hx3
  · exact largeValueStarts_subset_box b u hx4

/-- Explicit polynomial-times-exponential bound on `(badGroups b u).card`. -/
theorem card_badGroups_mul_exp_le {b : ℕ} {u : ℝ} (hb : 1 ≤ b) (hu : 1 ≤ u) :
    ((badGroups b u).card : ℝ) * Real.exp (2 * u) ≤ (badGroupsPoly b : ℝ) * (2 : ℝ) ^ b := by
  have hu0 : (0 : ℝ) ≤ u := by linarith
  have hcard_union : (badGroups b u).card ≤
      (failSomeRecordTest b (9 * b) u).card + (earlySmallStarts b u).card +
        (terminalSmallStarts b u).card + (largeValueStarts b u).card := by
    unfold badGroups
    have h1 : (Finset.Ico 1 (2 ^ b) ∩ failSomeRecordTest b (9 * b) u).card ≤
        (failSomeRecordTest b (9 * b) u).card := card_le_card inter_subset_right
    have u1 := card_union_le
      ((Finset.Ico 1 (2 ^ b) ∩ failSomeRecordTest b (9 * b) u) ∪
        earlySmallStarts b u ∪ terminalSmallStarts b u) (largeValueStarts b u)
    have u2 := card_union_le
      ((Finset.Ico 1 (2 ^ b) ∩ failSomeRecordTest b (9 * b) u) ∪ earlySmallStarts b u)
      (terminalSmallStarts b u)
    have u3 := card_union_le
      (Finset.Ico 1 (2 ^ b) ∩ failSomeRecordTest b (9 * b) u) (earlySmallStarts b u)
    omega
  have hlarge := card_largeValueStarts_le hb hu
  have hcard_tot : ((badGroups b u).card : ℝ) ≤
      (18 * (b : ℝ) + 1) * ((failSomeRecordTest b (9 * b) u).card : ℝ) +
        ((earlySmallStarts b u).card : ℝ) + ((terminalSmallStarts b u).card : ℝ) := by
    have hnat : (badGroups b u).card ≤
        (18 * b + 1) * (failSomeRecordTest b (9 * b) u).card +
          (earlySmallStarts b u).card + (terminalSmallStarts b u).card := by
      nlinarith
    have hr : ((badGroups b u).card : ℝ) ≤
        (((18 * b + 1) * (failSomeRecordTest b (9 * b) u).card +
          (earlySmallStarts b u).card + (terminalSmallStarts b u).card : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hr
    linarith
  have hexp_pos : (0 : ℝ) < Real.exp (2 * u) := Real.exp_pos _
  have hfail := (typical_height_walk b u hu).1
  have hearly := card_earlySmallStarts_mul_exp_le b u
  have hterm := card_terminalSmallStarts_mul_exp_le b hu0
  have h18_nonneg : (0 : ℝ) ≤ 18 * (b : ℝ) + 1 := by positivity
  have hfail_scaled : (18 * (b : ℝ) + 1) *
      (((failSomeRecordTest b (9 * b) u).card : ℝ) * Real.exp (2 * u)) ≤
      (18 * (b : ℝ) + 1) * (2 * (b : ℝ) * ((9 * (b : ℝ) + 1) ^ 3 * (9 * (b : ℝ) + 4)) * (2 : ℝ) ^ b) :=
    mul_le_mul_of_nonneg_left hfail h18_nonneg
  have hpoly_eq : (badGroupsPoly b : ℝ) * (2 : ℝ) ^ b =
      (18 * (b : ℝ) + 1) * (2 * (b : ℝ) * ((9 * (b : ℝ) + 1) ^ 3 * (9 * (b : ℝ) + 4)) * (2 : ℝ) ^ b) +
        (9 * (b : ℝ) + 1) ^ 2 * (3 * (b : ℝ) + 2) * (2 : ℝ) ^ b +
        (9 * (b : ℝ) + 1) ^ 2 * (3 * (b : ℝ) + 2) * (2 : ℝ) ^ b := by
    unfold badGroupsPoly
    push_cast
    ring
  rw [hpoly_eq]
  calc ((badGroups b u).card : ℝ) * Real.exp (2 * u)
      ≤ ((18 * (b : ℝ) + 1) * ((failSomeRecordTest b (9 * b) u).card : ℝ) +
          ((earlySmallStarts b u).card : ℝ) + ((terminalSmallStarts b u).card : ℝ)) *
          Real.exp (2 * u) :=
        mul_le_mul_of_nonneg_right hcard_tot hexp_pos.le
    _ = (18 * (b : ℝ) + 1) * (((failSomeRecordTest b (9 * b) u).card : ℝ) * Real.exp (2 * u)) +
          ((earlySmallStarts b u).card : ℝ) * Real.exp (2 * u) +
          ((terminalSmallStarts b u).card : ℝ) * Real.exp (2 * u) := by ring
    _ ≤ (18 * (b : ℝ) + 1) *
          (2 * (b : ℝ) * ((9 * (b : ℝ) + 1) ^ 3 * (9 * (b : ℝ) + 4)) * (2 : ℝ) ^ b) +
          (9 * (b : ℝ) + 1) ^ 2 * (3 * (b : ℝ) + 2) * (2 : ℝ) ^ b +
          (9 * (b : ℝ) + 1) ^ 2 * (3 * (b : ℝ) + 2) * (2 : ℝ) ^ b := by
        linarith

/-- **N2442 §3 Master Theorem (power-of-two form of Eq. (1)).**
For `1 ≤ b` and `1 ≤ u`, `badGroups b u ⊆ Ico 1 (2 ^ b)` satisfies
`((badGroups b u).card : ℝ) * exp (2 u) ≤ badGroupsPoly b * 2 ^ b`, and for every start
`x ∈ Ico 1 (2 ^ b) \ badGroups b u` and **every** date `i : ℕ`:
`2 ^ (min (drift * i) b - groupError b u) ≤ (jointGroup b i (oddCount x i) (T₁^[i] x)).card`,
`(jointGroup b i (oddCount x i) (T₁^[i] x)).card ≤ (valueGroup b i (T₁^[i] x)).card`, and
`((valueGroup b i (T₁^[i] x)).card : ℝ) ≤ 2 ^ (min (drift * i) b + groupError b u)`. -/
theorem typical_group_sizes_all_dates {b : ℕ} {u : ℝ} (hb : 1 ≤ b) (hu : 1 ≤ u) :
    badGroups b u ⊆ Finset.Ico 1 (2 ^ b) ∧
      ((badGroups b u).card : ℝ) * Real.exp (2 * u) ≤ (badGroupsPoly b : ℝ) * (2 : ℝ) ^ b ∧
      ∀ x ∈ Finset.Ico 1 (2 ^ b) \ badGroups b u, ∀ i : ℕ,
        (2 : ℝ) ^ (min (drift * (i : ℝ)) (b : ℝ) - groupError b u) ≤
            ((jointGroup b i (oddCount x i) (T₁^[i] x)).card : ℝ) ∧
          (jointGroup b i (oddCount x i) (T₁^[i] x)).card ≤
            (valueGroup b i (T₁^[i] x)).card ∧
          ((valueGroup b i (T₁^[i] x)).card : ℝ) ≤
            (2 : ℝ) ^ (min (drift * (i : ℝ)) (b : ℝ) + groupError b u) := by
  refine ⟨badGroups_subset_box b u, card_badGroups_mul_exp_le hb hu, ?_⟩
  intro x hx i
  rw [mem_sdiff] at hx
  obtain ⟨hxb, hxnot⟩ := hx
  have hxlt : x < 2 ^ b := (mem_Ico.mp hxb).2
  have hnot_fail : x ∉ failSomeRecordTest b (9 * b) u := fun hf =>
    hxnot (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hxb, hf⟩))))
  have hnot_early : x ∉ earlySmallStarts b u := fun he =>
    hxnot (mem_union_left _ (mem_union_left _ (mem_union_right _ he)))
  have hnot_term : x ∉ terminalSmallStarts b u := fun ht =>
    hxnot (mem_union_left _ (mem_union_right _ ht))
  have hnot_large : x ∉ largeValueStarts b u := fun hl =>
    hxnot (mem_union_right _ hl)
  have hu0 : (0 : ℝ) ≤ u := by linarith
  have hexp_ge : (2 : ℝ) ^ (-3 * u) ≤ Real.exp (-2 * u) :=
    two_rpow_neg_three_le_exp_neg_two hu0
  have hlog_poly0 := logb_poly_nonneg b
  have hL0 := heightDev_nonneg b u
  obtain ⟨τ, hτ9, _, _, _, hwalk, hτval⟩ := (typical_height_walk b u hu).2 x hxlt hnot_fail
  refine ⟨?_, jointGroup_subset_valueGroup b i (oddCount x i) (T₁^[i] x), ?_⟩
  · -- Lower bound on jointGroup for ALL i : ℕ
    rcases le_total i τ with hiτ | hτi
    · have hi9 : i ≤ 9 * b := hiτ.trans hτ9
      have hbefore : ∀ j < i, height x j ≤ (b : ℝ) := fun j hj => (hwalk j (hj.le.trans hiτ)).1
      have hlow : drift * (i : ℝ) - heightDev b u ≤ height x i := by
        have hdev := (abs_le.mp (hwalk i hiτ).2).1
        unfold heightDev
        linarith
      have hjg := le_card_jointGroup_of_notMem_earlySmallStarts hxb hi9 hbefore hlow hnot_early
      have hr1 : (2 : ℝ) ^ (min (drift * (i : ℝ)) (b : ℝ) - groupError b u) ≤
          (2 : ℝ) ^ (targetLogSize b i - heightDev b u - 3 * u) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        unfold targetLogSize groupError
        linarith
      have hr2 : (2 : ℝ) ^ (targetLogSize b i - heightDev b u - 3 * u) ≤
          (2 : ℝ) ^ (targetLogSize b i - heightDev b u) * Real.exp (-2 * u) := by
        have e : targetLogSize b i - heightDev b u - 3 * u =
            (targetLogSize b i - heightDev b u) + (-3 * u) := by ring
        rw [e, Real.rpow_add (by norm_num)]
        exact mul_le_mul_of_nonneg_left hexp_ge (by positivity)
      exact (hr1.trans hr2).trans hjg
    · have hτval' : (T₁^[τ] x : ℝ) < terminalValueBound b u := hτval
      have hjg := le_card_jointGroup_of_notMem_terminalSmallStarts hxb hτ9 hτval' hnot_term hτi
      have hr1 : (2 : ℝ) ^ (min (drift * (i : ℝ)) (b : ℝ) - groupError b u) ≤
          (2 : ℝ) ^ ((b : ℝ) - 400 * u - 3 * u) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hmb : min (drift * (i : ℝ)) (b : ℝ) ≤ (b : ℝ) := min_le_right _ _
        unfold groupError
        linarith
      have hr2 : (2 : ℝ) ^ ((b : ℝ) - 400 * u - 3 * u) ≤
          (2 : ℝ) ^ ((b : ℝ) - 400 * u) * Real.exp (-2 * u) := by
        have e : (b : ℝ) - 400 * u - 3 * u = ((b : ℝ) - 400 * u) + (-3 * u) := by ring
        rw [e, Real.rpow_add (by norm_num)]
        exact mul_le_mul_of_nonneg_left hexp_ge (by positivity)
      exact (hr1.trans hr2).trans hjg
  · -- Upper bound on valueGroup for ALL i : ℕ
    by_cases hsmall : drift * (i : ℝ) < (b : ℝ) - 400 * u - heightDev b u
    · have hi9 : i < 9 * b := lt_nine_mul_of_drift_mul_lt hb (by linarith)
      have hle_2U : ((valueGroup b i (T₁^[i] x)).card : ℝ) ≤ 2 * upperGoodBound b i u := by
        by_contra hgt
        replace hgt := lt_of_not_ge hgt
        apply hnot_large
        rw [largeValueStarts, mem_biUnion]
        refine ⟨i, mem_filter.mpr ⟨mem_range.mpr hi9, hsmall⟩, ?_⟩
        rw [largeValueAt, mem_biUnion]
        refine ⟨T₁^[i] x, ?_, self_mem_valueGroup hxb i⟩
        rw [largeValueEndpoints, mem_filter]
        exact ⟨mem_image.mpr ⟨x, hxb, rfl⟩, hgt⟩
      have hm_eq : min (drift * (i : ℝ)) (b : ℝ) = drift * (i : ℝ) :=
        min_eq_left (by linarith)
      have hC_pos : (0 : ℝ) < ((2 * (9 * b + 1) * (3 * b + 1) : ℕ) : ℝ) := by
        have h1 : 0 < 2 * (9 * b + 1) * (3 * b + 1) := by positivity
        exact_mod_cast h1
      have hC_rpow : ((2 * (9 * b + 1) * (3 * b + 1) : ℕ) : ℝ) =
          (2 : ℝ) ^ Real.logb 2 ((2 * (9 * b + 1) * (3 * b + 1) : ℕ) : ℝ) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hC_pos).symm
      have h2U_eq : 2 * upperGoodBound b i u =
          (2 : ℝ) ^ (drift * (i : ℝ) + heightDev b u +
            Real.logb 2 ((2 * (9 * b + 1) * (3 * b + 1) : ℕ) : ℝ)) := by
        unfold upperGoodBound
        have hcast : 2 * ((9 * (b : ℝ) + 1) * (3 * (b : ℝ) + 1)) =
            ((2 * (9 * b + 1) * (3 * b + 1) : ℕ) : ℝ) := by
          push_cast
          ring
        calc 2 * ((9 * (b : ℝ) + 1) * (3 * (b : ℝ) + 1) *
              (2 : ℝ) ^ (drift * (i : ℝ) + heightDev b u))
            = (2 * ((9 * (b : ℝ) + 1) * (3 * (b : ℝ) + 1))) *
                (2 : ℝ) ^ (drift * (i : ℝ) + heightDev b u) := by ring
          _ = (2 : ℝ) ^ Real.logb 2 ((2 * (9 * b + 1) * (3 * b + 1) : ℕ) : ℝ) *
                (2 : ℝ) ^ (drift * (i : ℝ) + heightDev b u) := by rw [hcast, ← hC_rpow]
          _ = (2 : ℝ) ^ (drift * (i : ℝ) + heightDev b u +
                Real.logb 2 ((2 * (9 * b + 1) * (3 * b + 1) : ℕ) : ℝ)) := by
              rw [← Real.rpow_add (by norm_num), add_comm]
      calc ((valueGroup b i (T₁^[i] x)).card : ℝ)
          ≤ 2 * upperGoodBound b i u := hle_2U
        _ = (2 : ℝ) ^ (drift * (i : ℝ) + heightDev b u +
              Real.logb 2 ((2 * (9 * b + 1) * (3 * b + 1) : ℕ) : ℝ)) := h2U_eq
        _ ≤ (2 : ℝ) ^ (min (drift * (i : ℝ)) (b : ℝ) + groupError b u) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            rw [hm_eq]
            unfold groupError
            linarith
    · replace hsmall := le_of_not_gt hsmall
      have hcard_box : (valueGroup b i (T₁^[i] x)).card ≤ 2 ^ b := by
        calc (valueGroup b i (T₁^[i] x)).card
            ≤ (Finset.Ico 1 (2 ^ b)).card := card_le_card (valueGroup_subset_box _ _ _)
          _ = 2 ^ b - 1 := Nat.card_Ico 1 (2 ^ b)
          _ ≤ 2 ^ b := Nat.sub_le _ _
      have hb_le : (b : ℝ) ≤ min (drift * (i : ℝ)) (b : ℝ) + groupError b u := by
        unfold groupError
        rcases le_total (drift * (i : ℝ)) (b : ℝ) with hdb | hbd
        · rw [min_eq_left hdb]
          linarith
        · rw [min_eq_right hbd]
          linarith
      calc ((valueGroup b i (T₁^[i] x)).card : ℝ)
          ≤ ((2 ^ b : ℕ) : ℝ) := by exact_mod_cast hcard_box
        _ = (2 : ℝ) ^ (b : ℝ) := by
            rw [Real.rpow_natCast]
            push_cast
            rfl
        _ ≤ (2 : ℝ) ^ (min (drift * (i : ℝ)) (b : ℝ) + groupError b u) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hb_le

/-- **N2442 Eq. (1) in binary-logarithm form.**
For `1 ≤ b`, `1 ≤ u`, every `x ∈ Ico 1 (2 ^ b) \ badGroups b u`, and every `i : ℕ`,
`m_i - E ≤ log₂ J_i(q_i, x_i) ≤ log₂ N_i(x_i) ≤ m_i + E`. -/
theorem typical_log_group_sizes_all_dates {b : ℕ} {u : ℝ} (hb : 1 ≤ b) (hu : 1 ≤ u)
    {x : ℕ} (hx : x ∈ Finset.Ico 1 (2 ^ b) \ badGroups b u) (i : ℕ) :
    min (drift * (i : ℝ)) (b : ℝ) - groupError b u ≤
        Real.logb 2 ((jointGroup b i (oddCount x i) (T₁^[i] x)).card : ℝ) ∧
      Real.logb 2 ((jointGroup b i (oddCount x i) (T₁^[i] x)).card : ℝ) ≤
        Real.logb 2 ((valueGroup b i (T₁^[i] x)).card : ℝ) ∧
      Real.logb 2 ((valueGroup b i (T₁^[i] x)).card : ℝ) ≤
        min (drift * (i : ℝ)) (b : ℝ) + groupError b u := by
  have hxb : x ∈ Finset.Ico 1 (2 ^ b) := (mem_sdiff.mp hx).1
  obtain ⟨hlow, hmid, hhigh⟩ := (typical_group_sizes_all_dates hb hu).2.2 x hx i
  have hjpos : (0 : ℝ) < ((jointGroup b i (oddCount x i) (T₁^[i] x)).card : ℝ) := by
    exact_mod_cast card_jointGroup_pos hxb i
  have hvpos : (0 : ℝ) < ((valueGroup b i (T₁^[i] x)).card : ℝ) := by
    exact_mod_cast card_valueGroup_pos hxb i
  refine ⟨?_, ?_, ?_⟩
  · exact (Real.le_logb_iff_rpow_le (by norm_num) hjpos).mpr hlow
  · rw [Real.logb_le_iff_le_rpow (by norm_num) hjpos,
      Real.rpow_logb (by norm_num) (by norm_num) hvpos]
    exact_mod_cast hmid
  · exact (Real.logb_le_iff_le_rpow (by norm_num) hvpos).mpr hhigh

/-! ## 4. N2442 §4: Consequences for one-date tests and uniform Shannon entropy -/

/-! ### 4.1 One-date max-vs-sum equivalence (N2442 §4, Eq. (5)) -/

/-- Maximum single value-group size `max_{y : S y} N_i(y)` over occupied endpoints in `S`
(zero when no start in `1 ≤ x < 2 ^ b` lands in `S` at date `i`). -/
def maxValueGroup (b i : ℕ) (S : ℕ → Prop) [DecidablePred S] : ℕ :=
  (((Finset.Ico 1 (2 ^ b)).image (T₁^[i])).filter S).sup (fun y => (valueGroup b i y).card)

/-- Maximum single joint-group size `max_{(k, y) : P (k, y)} J_i(k, y)` over occupied joint states
in `P` (zero when empty). -/
def maxJointGroup (b i : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P] : ℕ :=
  (((Finset.Ico 1 (2 ^ b)).image (fun x => (oddCount x i, T₁^[i] x))).filter P).sup
    (fun p => (jointGroup b i p.1 p.2).card)

lemma maxValueGroup_le_sum (b i : ℕ) (S : ℕ → Prop) [DecidablePred S] :
    maxValueGroup b i S ≤ ((Finset.Ico 1 (2 ^ b)).filter (fun x => S (T₁^[i] x))).card := by
  unfold maxValueGroup
  apply Finset.sup_le
  intro y hy
  have hSy : S y := (mem_filter.mp hy).2
  apply card_le_card
  intro x hx
  obtain ⟨hxb, hxy⟩ := mem_valueGroup.mp hx
  exact mem_filter.mpr ⟨hxb, hxy.symm ▸ hSy⟩

lemma card_valueGroup_le_maxValueGroup (b i : ℕ) (S : ℕ → Prop) [DecidablePred S]
    {y : ℕ} (hSy : S y) :
    (valueGroup b i y).card ≤ maxValueGroup b i S := by
  rcases (valueGroup b i y).eq_empty_or_nonempty with hemp | ⟨x, hx⟩
  · rw [hemp, card_empty]
    exact Nat.zero_le _
  · obtain ⟨hxb, hxy⟩ := mem_valueGroup.mp hx
    have hy_mem : y ∈ ((Finset.Ico 1 (2 ^ b)).image (T₁^[i])).filter S :=
      mem_filter.mpr ⟨mem_image.mpr ⟨x, hxb, hxy⟩, hSy⟩
    exact Finset.le_sup (f := fun z => (valueGroup b i z).card) hy_mem

/-- **One-date max-vs-sum upper bound (N2442 §4, Eq. (5)).**
At any date `i` with `b ≤ drift * i` and for any endpoint predicate `S`, if `B ≥ 0` bounds
`(valueGroup b i y).card` for every `y` with `S y`, then the total start count landing in `S`
is at most `2 ^ (groupError b u) * B + (badGroups b u).card`:
every non-exceptional start belongs to a disjoint value group of size `≥ 2 ^ (b - E)`, so at most
`2 ^ E` such value groups can fit inside `Ico 1 (2 ^ b)`. -/
theorem one_date_sum_le_of_valueGroup_le {b i : ℕ} {u : ℝ} (hb : 1 ≤ b) (hu : 1 ≤ u)
    (hi : (b : ℝ) ≤ drift * (i : ℝ)) (S : ℕ → Prop) [DecidablePred S]
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ y, S y → ((valueGroup b i y).card : ℝ) ≤ B) :
    (((Finset.Ico 1 (2 ^ b)).filter (fun x => S (T₁^[i] x))).card : ℝ) ≤
      (2 : ℝ) ^ (groupError b u) * B + ((badGroups b u).card : ℝ) := by
  let A := (Finset.Ico 1 (2 ^ b)).filter (fun x => S (T₁^[i] x))
  let goodA := A \ badGroups b u
  let goodY := goodA.image (T₁^[i])
  have hsplit_nat : A.card ≤ goodA.card + (badGroups b u).card := by
    have hsub : A ⊆ goodA ∪ badGroups b u := by
      intro x hx
      by_cases hxb : x ∈ badGroups b u
      · exact mem_union_right _ hxb
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hxb⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hm_eq : min (drift * (i : ℝ)) (b : ℝ) = (b : ℝ) := min_eq_right hi
  have hmaster := (typical_group_sizes_all_dates hb hu).2.2
  have hy_props : ∀ y ∈ goodY,
      S y ∧ (2 : ℝ) ^ ((b : ℝ) - groupError b u) ≤ ((valueGroup b i y).card : ℝ) := by
    intro y hy
    obtain ⟨x, hxg, rfl⟩ := mem_image.mp hy
    obtain ⟨hxA, hxnot⟩ := mem_sdiff.mp hxg
    obtain ⟨hxb, hSx⟩ := mem_filter.mp hxA
    obtain ⟨hlow, hmid, _⟩ := hmaster x (mem_sdiff.mpr ⟨hxb, hxnot⟩) i
    rw [hm_eq] at hlow
    have hmid' : ((jointGroup b i (oddCount x i) (T₁^[i] x)).card : ℝ) ≤
        ((valueGroup b i (T₁^[i] x)).card : ℝ) := by exact_mod_cast hmid
    exact ⟨hSx, hlow.trans hmid'⟩
  have hdisj : (↑goodY : Set ℕ).PairwiseDisjoint (fun y => valueGroup b i y) :=
    pairwiseDisjoint_valueGroup b i _
  have hbi_sub : goodY.biUnion (fun y => valueGroup b i y) ⊆ Finset.Ico 1 (2 ^ b) := by
    intro x hx
    rw [mem_biUnion] at hx
    obtain ⟨y, _, hxy⟩ := hx
    exact valueGroup_subset_box b i y hxy
  have hcount_groups : (goodY.card : ℝ) ≤ (2 : ℝ) ^ (groupError b u) := by
    have hpack : (goodY.card : ℝ) * (2 : ℝ) ^ ((b : ℝ) - groupError b u) ≤ (2 : ℝ) ^ (b : ℝ) := by
      calc (goodY.card : ℝ) * (2 : ℝ) ^ ((b : ℝ) - groupError b u)
          = ∑ _y ∈ goodY, (2 : ℝ) ^ ((b : ℝ) - groupError b u) := by
              rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ goodY, ((valueGroup b i y).card : ℝ) :=
            sum_le_sum fun y hy => (hy_props y hy).2
        _ = ((goodY.biUnion (fun y => valueGroup b i y)).card : ℝ) := by
            rw [← Nat.cast_sum, card_biUnion hdisj]
        _ ≤ ((Finset.Ico 1 (2 ^ b)).card : ℝ) := by
            exact_mod_cast card_le_card hbi_sub
        _ ≤ ((2 ^ b : ℕ) : ℝ) := by
            rw [Nat.card_Ico]
            exact_mod_cast Nat.sub_le (2 ^ b) 1
        _ = (2 : ℝ) ^ (b : ℝ) := by
            rw [Real.rpow_natCast]
            push_cast
            rfl
    have hmul := mul_le_mul_of_nonneg_right hpack
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (groupError b u))
    have e1 : (goodY.card : ℝ) * (2 : ℝ) ^ ((b : ℝ) - groupError b u) *
        (2 : ℝ) ^ (groupError b u) = (goodY.card : ℝ) * (2 : ℝ) ^ (b : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add (by norm_num), sub_add_cancel]
    have e2 : (2 : ℝ) ^ (b : ℝ) * (2 : ℝ) ^ (groupError b u) =
        (2 : ℝ) ^ (groupError b u) * (2 : ℝ) ^ (b : ℝ) := mul_comm _ _
    rw [e1, e2] at hmul
    exact le_of_mul_le_mul_right hmul (by positivity : (0 : ℝ) < (2 : ℝ) ^ (b : ℝ))
  have hgoodA_sub : goodA ⊆ goodY.biUnion (fun y => valueGroup b i y) := by
    intro x hx
    have hxb : x ∈ Finset.Ico 1 (2 ^ b) := (mem_filter.mp (mem_sdiff.mp hx).1).1
    rw [mem_biUnion]
    exact ⟨T₁^[i] x, mem_image.mpr ⟨x, hx, rfl⟩, self_mem_valueGroup hxb i⟩
  have hgoodA_le : (goodA.card : ℝ) ≤ (2 : ℝ) ^ (groupError b u) * B := by
    calc (goodA.card : ℝ)
        ≤ ((goodY.biUnion (fun y => valueGroup b i y)).card : ℝ) := by
          exact_mod_cast card_le_card hgoodA_sub
      _ ≤ ∑ y ∈ goodY, ((valueGroup b i y).card : ℝ) := by
          exact_mod_cast (card_biUnion_le : (goodY.biUnion _).card ≤ _)
      _ ≤ ∑ _y ∈ goodY, B :=
          sum_le_sum fun y hy => hB y (hy_props y hy).1
      _ = (goodY.card : ℝ) * B := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (groupError b u) * B := mul_le_mul_of_nonneg_right hcount_groups hB0
  have hsplit_real : (A.card : ℝ) ≤ (goodA.card : ℝ) + ((badGroups b u).card : ℝ) := by
    exact_mod_cast hsplit_nat
  linarith

/-- **Two-sided N2442 Eq. (5) for value groups.**
At every date `i` with `b ≤ drift * i` and for any endpoint predicate `S`,
`maxValueGroup b i S ≤ totalMass ≤ 2 ^ (groupError b u) * maxValueGroup b i S + (badGroups b u).card`. -/
theorem one_date_max_vs_sum {b i : ℕ} {u : ℝ} (hb : 1 ≤ b) (hu : 1 ≤ u)
    (hi : (b : ℝ) ≤ drift * (i : ℝ)) (S : ℕ → Prop) [DecidablePred S] :
    (maxValueGroup b i S : ℝ) ≤
        (((Finset.Ico 1 (2 ^ b)).filter (fun x => S (T₁^[i] x))).card : ℝ) ∧
      (((Finset.Ico 1 (2 ^ b)).filter (fun x => S (T₁^[i] x))).card : ℝ) ≤
        (2 : ℝ) ^ (groupError b u) * (maxValueGroup b i S : ℝ) + ((badGroups b u).card : ℝ) := by
  refine ⟨by exact_mod_cast maxValueGroup_le_sum b i S, ?_⟩
  exact one_date_sum_le_of_valueGroup_le hb hu hi S (Nat.cast_nonneg _)
    (fun y hSy => by exact_mod_cast card_valueGroup_le_maxValueGroup b i S hSy)

/-- **Two-sided N2442 Eq. (5) for joint groups.**
At every date `i` with `b ≤ drift * i` and for any joint-state predicate `P : ℕ × ℕ → Prop`,
`maxJointGroup b i P ≤ totalMass ≤ 2 ^ (groupError b u) * maxJointGroup b i P + (badGroups b u).card`. -/
theorem one_date_joint_max_vs_sum {b i : ℕ} {u : ℝ} (hb : 1 ≤ b) (hu : 1 ≤ u)
    (hi : (b : ℝ) ≤ drift * (i : ℝ)) (P : ℕ × ℕ → Prop) [DecidablePred P] :
    (maxJointGroup b i P : ℝ) ≤
        (((Finset.Ico 1 (2 ^ b)).filter (fun x => P (oddCount x i, T₁^[i] x))).card : ℝ) ∧
      (((Finset.Ico 1 (2 ^ b)).filter (fun x => P (oddCount x i, T₁^[i] x))).card : ℝ) ≤
        (2 : ℝ) ^ (groupError b u) * (maxJointGroup b i P : ℝ) + ((badGroups b u).card : ℝ) := by
  let A := (Finset.Ico 1 (2 ^ b)).filter (fun x => P (oddCount x i, T₁^[i] x))
  refine ⟨?_, ?_⟩
  · have hle : maxJointGroup b i P ≤ A.card := by
      unfold maxJointGroup
      apply Finset.sup_le
      intro p hp
      have hPp : P p := (mem_filter.mp hp).2
      apply card_le_card
      intro x hx
      obtain ⟨hxb, hxk, hxy⟩ := mem_jointGroup.mp hx
      have hpeq : (oddCount x i, T₁^[i] x) = p := Prod.ext hxk hxy
      exact mem_filter.mpr ⟨hxb, hpeq.symm ▸ hPp⟩
    exact_mod_cast hle
  · let goodA := A \ badGroups b u
    let goodP := goodA.image (fun x => (oddCount x i, T₁^[i] x))
    have hsplit_nat : A.card ≤ goodA.card + (badGroups b u).card := by
      have hsub : A ⊆ goodA ∪ badGroups b u := by
        intro x hx
        by_cases hxb : x ∈ badGroups b u
        · exact mem_union_right _ hxb
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hxb⟩)
      exact (card_le_card hsub).trans (card_union_le _ _)
    have hm_eq : min (drift * (i : ℝ)) (b : ℝ) = (b : ℝ) := min_eq_right hi
    have hmaster := (typical_group_sizes_all_dates hb hu).2.2
    have hp_props : ∀ p ∈ goodP,
        (jointGroup b i p.1 p.2).card ≤ maxJointGroup b i P ∧
          (2 : ℝ) ^ ((b : ℝ) - groupError b u) ≤ ((jointGroup b i p.1 p.2).card : ℝ) := by
      intro p hp
      obtain ⟨x, hxg, rfl⟩ := mem_image.mp hp
      obtain ⟨hxA, hxnot⟩ := mem_sdiff.mp hxg
      obtain ⟨hxb, hPx⟩ := mem_filter.mp hxA
      obtain ⟨hlow, _, _⟩ := hmaster x (mem_sdiff.mpr ⟨hxb, hxnot⟩) i
      rw [hm_eq] at hlow
      have hmem_img : (oddCount x i, T₁^[i] x) ∈
          ((Finset.Ico 1 (2 ^ b)).image (fun z => (oddCount z i, T₁^[i] z))).filter P :=
        mem_filter.mpr ⟨mem_image.mpr ⟨x, hxb, rfl⟩, hPx⟩
      exact ⟨Finset.le_sup (f := fun q => (jointGroup b i q.1 q.2).card) hmem_img, hlow⟩
    have hdisj : (↑goodP : Set (ℕ × ℕ)).PairwiseDisjoint (fun p => jointGroup b i p.1 p.2) :=
      pairwiseDisjoint_jointGroup b i _
    have hbi_sub : goodP.biUnion (fun p => jointGroup b i p.1 p.2) ⊆ Finset.Ico 1 (2 ^ b) := by
      intro x hx
      rw [mem_biUnion] at hx
      obtain ⟨p, _, hxp⟩ := hx
      exact jointGroup_subset_box b i p.1 p.2 hxp
    have hcount_groups : (goodP.card : ℝ) ≤ (2 : ℝ) ^ (groupError b u) := by
      have hpack : (goodP.card : ℝ) * (2 : ℝ) ^ ((b : ℝ) - groupError b u) ≤ (2 : ℝ) ^ (b : ℝ) := by
        calc (goodP.card : ℝ) * (2 : ℝ) ^ ((b : ℝ) - groupError b u)
            = ∑ _p ∈ goodP, (2 : ℝ) ^ ((b : ℝ) - groupError b u) := by
                rw [sum_const, nsmul_eq_mul]
          _ ≤ ∑ p ∈ goodP, ((jointGroup b i p.1 p.2).card : ℝ) :=
              sum_le_sum fun p hp => (hp_props p hp).2
          _ = ((goodP.biUnion (fun p => jointGroup b i p.1 p.2)).card : ℝ) := by
              rw [← Nat.cast_sum, card_biUnion hdisj]
          _ ≤ ((Finset.Ico 1 (2 ^ b)).card : ℝ) := by
              exact_mod_cast card_le_card hbi_sub
          _ ≤ ((2 ^ b : ℕ) : ℝ) := by
              rw [Nat.card_Ico]
              exact_mod_cast Nat.sub_le (2 ^ b) 1
          _ = (2 : ℝ) ^ (b : ℝ) := by
              rw [Real.rpow_natCast]
              push_cast
              rfl
      have hmul := mul_le_mul_of_nonneg_right hpack
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (groupError b u))
      have e1 : (goodP.card : ℝ) * (2 : ℝ) ^ ((b : ℝ) - groupError b u) *
          (2 : ℝ) ^ (groupError b u) = (goodP.card : ℝ) * (2 : ℝ) ^ (b : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add (by norm_num), sub_add_cancel]
      have e2 : (2 : ℝ) ^ (b : ℝ) * (2 : ℝ) ^ (groupError b u) =
          (2 : ℝ) ^ (groupError b u) * (2 : ℝ) ^ (b : ℝ) := mul_comm _ _
      rw [e1, e2] at hmul
      exact le_of_mul_le_mul_right hmul (by positivity : (0 : ℝ) < (2 : ℝ) ^ (b : ℝ))
    have hgoodA_sub : goodA ⊆ goodP.biUnion (fun p => jointGroup b i p.1 p.2) := by
      intro x hx
      have hxb : x ∈ Finset.Ico 1 (2 ^ b) := (mem_filter.mp (mem_sdiff.mp hx).1).1
      rw [mem_biUnion]
      exact ⟨(oddCount x i, T₁^[i] x), mem_image.mpr ⟨x, hx, rfl⟩, self_mem_jointGroup hxb i⟩
    have hgoodA_le : (goodA.card : ℝ) ≤
        (2 : ℝ) ^ (groupError b u) * (maxJointGroup b i P : ℝ) := by
      calc (goodA.card : ℝ)
          ≤ ((goodP.biUnion (fun p => jointGroup b i p.1 p.2)).card : ℝ) := by
            exact_mod_cast card_le_card hgoodA_sub
        _ ≤ ∑ p ∈ goodP, ((jointGroup b i p.1 p.2).card : ℝ) := by
            exact_mod_cast (card_biUnion_le : (goodP.biUnion _).card ≤ _)
        _ ≤ ∑ _p ∈ goodP, (maxJointGroup b i P : ℝ) :=
            sum_le_sum fun p hp => by exact_mod_cast (hp_props p hp).1
        _ = (goodP.card : ℝ) * (maxJointGroup b i P : ℝ) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ (groupError b u) * (maxJointGroup b i P : ℝ) :=
            mul_le_mul_of_nonneg_right hcount_groups (Nat.cast_nonneg _)
    have hsplit_real : (A.card : ℝ) ≤ (goodA.card : ℝ) + ((badGroups b u).card : ℝ) := by
      exact_mod_cast hsplit_nat
    linarith

/-! ### 4.2 Uniform Shannon entropy identities and all-dates asymptotic (N2442 §4) -/

/-- Histogram Shannon entropy (in bits) of the endpoint `T₁^[i] x` for `x` uniform on
`Ico 1 (2 ^ b)`: `log₂ (2 ^ b - 1) - (1 / (2 ^ b - 1)) ∑_y N_i(y) log₂ N_i(y)`. -/
noncomputable def valueEntropy (b i : ℕ) : ℝ :=
  Real.logb 2 ((2 : ℝ) ^ b - 1) -
    (1 / ((2 : ℝ) ^ b - 1)) *
      ∑ y ∈ (Finset.Ico 1 (2 ^ b)).image (T₁^[i]),
        ((valueGroup b i y).card : ℝ) * Real.logb 2 ((valueGroup b i y).card : ℝ)

/-- Histogram Shannon entropy (in bits) of the joint state `(oddCount x i, T₁^[i] x)`
for `x` uniform on `Ico 1 (2 ^ b)`:
`log₂ (2 ^ b - 1) - (1 / (2 ^ b - 1)) ∑_{(k, y)} J_i(k, y) log₂ J_i(k, y)`. -/
noncomputable def jointEntropy (b i : ℕ) : ℝ :=
  Real.logb 2 ((2 : ℝ) ^ b - 1) -
    (1 / ((2 : ℝ) ^ b - 1)) *
      ∑ p ∈ (Finset.Ico 1 (2 ^ b)).image (fun x => (oddCount x i, T₁^[i] x)),
        ((jointGroup b i p.1 p.2).card : ℝ) * Real.logb 2 ((jointGroup b i p.1 p.2).card : ℝ)

/-- Fiberwise sum identity: `∑_y N_i(y) log₂ N_i(y) = ∑_{1 ≤ x < 2 ^ b} log₂ N_i(T₁^[i] x)`. -/
theorem sum_valueGroup_mul_logb_eq (b i : ℕ) :
    ∑ y ∈ (Finset.Ico 1 (2 ^ b)).image (T₁^[i]),
        ((valueGroup b i y).card : ℝ) * Real.logb 2 ((valueGroup b i y).card : ℝ) =
      ∑ x ∈ Finset.Ico 1 (2 ^ b),
        Real.logb 2 ((valueGroup b i (T₁^[i] x)).card : ℝ) := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.Ico 1 (2 ^ b)) (t := (Finset.Ico 1 (2 ^ b)).image (T₁^[i]))
    (g := T₁^[i]) (fun x hx => mem_image_of_mem _ hx)
    (fun x => Real.logb 2 ((valueGroup b i (T₁^[i] x)).card : ℝ))
  rw [← hfib]
  refine sum_congr rfl fun y _ => ?_
  have hcongr : ∑ x ∈ (Finset.Ico 1 (2 ^ b)).filter (fun x => T₁^[i] x = y),
      Real.logb 2 ((valueGroup b i (T₁^[i] x)).card : ℝ) =
      ∑ _x ∈ valueGroup b i y, Real.logb 2 ((valueGroup b i y).card : ℝ) := by
    refine sum_congr rfl fun x hx => ?_
    rw [(mem_filter.mp hx).2]
  rw [hcongr, sum_const, nsmul_eq_mul]

/-- Fiberwise sum identity:
`∑_{(k, y)} J_i(k, y) log₂ J_i(k, y) = ∑_{1 ≤ x < 2 ^ b} log₂ J_i(oddCount x i, T₁^[i] x)`. -/
theorem sum_jointGroup_mul_logb_eq (b i : ℕ) :
    ∑ p ∈ (Finset.Ico 1 (2 ^ b)).image (fun x => (oddCount x i, T₁^[i] x)),
        ((jointGroup b i p.1 p.2).card : ℝ) * Real.logb 2 ((jointGroup b i p.1 p.2).card : ℝ) =
      ∑ x ∈ Finset.Ico 1 (2 ^ b),
        Real.logb 2 ((jointGroup b i (oddCount x i) (T₁^[i] x)).card : ℝ) := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.Ico 1 (2 ^ b))
    (t := (Finset.Ico 1 (2 ^ b)).image (fun x => (oddCount x i, T₁^[i] x)))
    (g := fun x => (oddCount x i, T₁^[i] x)) (fun x hx => mem_image_of_mem _ hx)
    (fun x => Real.logb 2 ((jointGroup b i (oddCount x i) (T₁^[i] x)).card : ℝ))
  rw [← hfib]
  refine sum_congr rfl fun p _ => ?_
  have hfilt : (Finset.Ico 1 (2 ^ b)).filter (fun x => (oddCount x i, T₁^[i] x) = p) =
      jointGroup b i p.1 p.2 := by
    ext x
    rw [mem_filter, mem_jointGroup, Prod.ext_iff]
  have hcongr : ∑ x ∈ (Finset.Ico 1 (2 ^ b)).filter (fun x => (oddCount x i, T₁^[i] x) = p),
      Real.logb 2 ((jointGroup b i (oddCount x i) (T₁^[i] x)).card : ℝ) =
      ∑ _x ∈ jointGroup b i p.1 p.2, Real.logb 2 ((jointGroup b i p.1 p.2).card : ℝ) := by
    refine sum_congr hfilt fun x hx => ?_
    obtain ⟨_, hxk, hxy⟩ := mem_jointGroup.mp hx
    rw [hxk, hxy]
  rw [hcongr, sum_const, nsmul_eq_mul]

/-- **Exact algebraic identity for `valueEntropy` (N2442 §4):**
histogram Shannon entropy equals `log₂ (2 ^ b - 1)` minus the expected binary log of the
sampled start's value-group size. -/
theorem valueEntropy_eq_sub_expected_log (b i : ℕ) :
    valueEntropy b i =
      Real.logb 2 ((2 : ℝ) ^ b - 1) -
        (1 / ((2 : ℝ) ^ b - 1)) *
          ∑ x ∈ Finset.Ico 1 (2 ^ b),
            Real.logb 2 ((valueGroup b i (T₁^[i] x)).card : ℝ) := by
  unfold valueEntropy
  rw [sum_valueGroup_mul_logb_eq]

/-- Equivalent `Real.log / Real.log 2` formulation of `valueEntropy_eq_sub_expected_log`. -/
theorem valueEntropy_eq_sub_expected_natLog (b i : ℕ) :
    valueEntropy b i =
      Real.logb 2 ((2 : ℝ) ^ b - 1) -
        (1 / ((2 : ℝ) ^ b - 1)) *
          ∑ x ∈ Finset.Ico 1 (2 ^ b),
            Real.log ((valueGroup b i (T₁^[i] x)).card : ℝ) / Real.log 2 := by
  rw [valueEntropy_eq_sub_expected_log]
  rfl

/-- **Exact algebraic identity for `jointEntropy` (N2442 §4):**
histogram joint Shannon entropy equals `log₂ (2 ^ b - 1)` minus the expected binary log of the
sampled start's joint-group size. -/
theorem jointEntropy_eq_sub_expected_log (b i : ℕ) :
    jointEntropy b i =
      Real.logb 2 ((2 : ℝ) ^ b - 1) -
        (1 / ((2 : ℝ) ^ b - 1)) *
          ∑ x ∈ Finset.Ico 1 (2 ^ b),
            Real.logb 2 ((jointGroup b i (oddCount x i) (T₁^[i] x)).card : ℝ) := by
  unfold jointEntropy
  rw [sum_jointGroup_mul_logb_eq]

/-- Equivalent `Real.log / Real.log 2` formulation of `jointEntropy_eq_sub_expected_log`. -/
theorem jointEntropy_eq_sub_expected_natLog (b i : ℕ) :
    jointEntropy b i =
      Real.logb 2 ((2 : ℝ) ^ b - 1) -
        (1 / ((2 : ℝ) ^ b - 1)) *
          ∑ x ∈ Finset.Ico 1 (2 ^ b),
            Real.log ((jointGroup b i (oddCount x i) (T₁^[i] x)).card : ℝ) / Real.log 2 := by
  rw [jointEntropy_eq_sub_expected_log]
  rfl

lemma card_box_cast {b : ℕ} (hb : 1 ≤ b) :
    ((Finset.Ico 1 (2 ^ b)).card : ℝ) = (2 : ℝ) ^ b - 1 := by
  rw [Nat.card_Ico]
  have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  rw [Nat.cast_sub h1]
  push_cast
  have _ := hb
  rfl

lemma two_pow_sub_one_pos {b : ℕ} (hb : 1 ≤ b) : (0 : ℝ) < (2 : ℝ) ^ b - 1 := by
  have h2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ b := pow_le_pow_right₀ (by norm_num) hb
  linarith

/-- Equivalence with the standard `- ∑_y p(y) log₂ p(y)` Shannon formula for `valueEntropy`. -/
theorem valueEntropy_eq_shannon_sum {b : ℕ} (hb : 1 ≤ b) (i : ℕ) :
    valueEntropy b i =
      -∑ y ∈ (Finset.Ico 1 (2 ^ b)).image (T₁^[i]),
        (((valueGroup b i y).card : ℝ) / ((2 : ℝ) ^ b - 1)) *
          Real.logb 2 (((valueGroup b i y).card : ℝ) / ((2 : ℝ) ^ b - 1)) := by
  have hMpos : (0 : ℝ) < (2 : ℝ) ^ b - 1 := two_pow_sub_one_pos hb
  have hsum_card : ∑ y ∈ (Finset.Ico 1 (2 ^ b)).image (T₁^[i]),
      ((valueGroup b i y).card : ℝ) = (2 : ℝ) ^ b - 1 := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.Ico 1 (2 ^ b)) (t := (Finset.Ico 1 (2 ^ b)).image (T₁^[i]))
      (g := T₁^[i]) (fun x hx => mem_image_of_mem _ hx) (fun _ => (1 : ℝ))
    calc ∑ y ∈ (Finset.Ico 1 (2 ^ b)).image (T₁^[i]), ((valueGroup b i y).card : ℝ)
        = ∑ y ∈ (Finset.Ico 1 (2 ^ b)).image (T₁^[i]),
            ∑ _x ∈ (Finset.Ico 1 (2 ^ b)).filter (fun x => T₁^[i] x = y), (1 : ℝ) := by
            refine sum_congr rfl fun y _ => ?_
            rw [sum_const, nsmul_eq_mul, mul_one]
            rfl
      _ = ∑ _x ∈ Finset.Ico 1 (2 ^ b), (1 : ℝ) := hfib
      _ = (2 : ℝ) ^ b - 1 := by
          rw [sum_const, nsmul_eq_mul, mul_one, card_box_cast hb]
  have hcongr : ∑ y ∈ (Finset.Ico 1 (2 ^ b)).image (T₁^[i]),
      (((valueGroup b i y).card : ℝ) / ((2 : ℝ) ^ b - 1)) *
        Real.logb 2 (((valueGroup b i y).card : ℝ) / ((2 : ℝ) ^ b - 1)) =
      ∑ y ∈ (Finset.Ico 1 (2 ^ b)).image (T₁^[i]),
        ((((valueGroup b i y).card : ℝ) * Real.logb 2 ((valueGroup b i y).card : ℝ)) /
            ((2 : ℝ) ^ b - 1) -
          (((valueGroup b i y).card : ℝ) / ((2 : ℝ) ^ b - 1)) *
            Real.logb 2 ((2 : ℝ) ^ b - 1)) := by
    refine sum_congr rfl fun y hy => ?_
    obtain ⟨x, hxb, rfl⟩ := mem_image.mp hy
    have hNy_pos : (0 : ℝ) < ((valueGroup b i (T₁^[i] x)).card : ℝ) := by
      exact_mod_cast card_valueGroup_pos hxb i
    rw [div_eq_mul_inv, Real.logb_mul hNy_pos.ne' (inv_ne_zero hMpos.ne'), Real.logb_inv]
    ring
  rw [hcongr, sum_sub_distrib, ← sum_div, ← sum_mul, ← sum_div, hsum_card,
    div_self hMpos.ne', one_mul]
  unfold valueEntropy
  ring

/-- Equivalence with the standard `- ∑_{(k, y)} p(k, y) log₂ p(k, y)` Shannon formula for
`jointEntropy`. -/
theorem jointEntropy_eq_shannon_sum {b : ℕ} (hb : 1 ≤ b) (i : ℕ) :
    jointEntropy b i =
      -∑ p ∈ (Finset.Ico 1 (2 ^ b)).image (fun x => (oddCount x i, T₁^[i] x)),
        (((jointGroup b i p.1 p.2).card : ℝ) / ((2 : ℝ) ^ b - 1)) *
          Real.logb 2 (((jointGroup b i p.1 p.2).card : ℝ) / ((2 : ℝ) ^ b - 1)) := by
  have hMpos : (0 : ℝ) < (2 : ℝ) ^ b - 1 := two_pow_sub_one_pos hb
  have hsum_card : ∑ p ∈ (Finset.Ico 1 (2 ^ b)).image (fun x => (oddCount x i, T₁^[i] x)),
      ((jointGroup b i p.1 p.2).card : ℝ) = (2 : ℝ) ^ b - 1 := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.Ico 1 (2 ^ b))
      (t := (Finset.Ico 1 (2 ^ b)).image (fun x => (oddCount x i, T₁^[i] x)))
      (g := fun x => (oddCount x i, T₁^[i] x)) (fun x hx => mem_image_of_mem _ hx)
      (fun _ => (1 : ℝ))
    calc ∑ p ∈ (Finset.Ico 1 (2 ^ b)).image (fun x => (oddCount x i, T₁^[i] x)),
          ((jointGroup b i p.1 p.2).card : ℝ)
        = ∑ p ∈ (Finset.Ico 1 (2 ^ b)).image (fun x => (oddCount x i, T₁^[i] x)),
            ∑ _x ∈ (Finset.Ico 1 (2 ^ b)).filter (fun x => (oddCount x i, T₁^[i] x) = p),
              (1 : ℝ) := by
            refine sum_congr rfl fun p _ => ?_
            have hfilt : (Finset.Ico 1 (2 ^ b)).filter (fun x => (oddCount x i, T₁^[i] x) = p) =
                jointGroup b i p.1 p.2 := by
              ext x
              rw [mem_filter, mem_jointGroup, Prod.ext_iff]
            rw [hfilt, sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ _x ∈ Finset.Ico 1 (2 ^ b), (1 : ℝ) := hfib
      _ = (2 : ℝ) ^ b - 1 := by
          rw [sum_const, nsmul_eq_mul, mul_one, card_box_cast hb]
  have hcongr : ∑ p ∈ (Finset.Ico 1 (2 ^ b)).image (fun x => (oddCount x i, T₁^[i] x)),
      (((jointGroup b i p.1 p.2).card : ℝ) / ((2 : ℝ) ^ b - 1)) *
        Real.logb 2 (((jointGroup b i p.1 p.2).card : ℝ) / ((2 : ℝ) ^ b - 1)) =
      ∑ p ∈ (Finset.Ico 1 (2 ^ b)).image (fun x => (oddCount x i, T₁^[i] x)),
        ((((jointGroup b i p.1 p.2).card : ℝ) *
              Real.logb 2 ((jointGroup b i p.1 p.2).card : ℝ)) / ((2 : ℝ) ^ b - 1) -
          (((jointGroup b i p.1 p.2).card : ℝ) / ((2 : ℝ) ^ b - 1)) *
            Real.logb 2 ((2 : ℝ) ^ b - 1)) := by
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨x, hxb, rfl⟩ := mem_image.mp hp
    have hJp_pos : (0 : ℝ) < ((jointGroup b i (oddCount x i) (T₁^[i] x)).card : ℝ) := by
      exact_mod_cast card_jointGroup_pos hxb i
    rw [div_eq_mul_inv, Real.logb_mul hJp_pos.ne' (inv_ne_zero hMpos.ne'), Real.logb_inv]
    ring
  rw [hcongr, sum_sub_distrib, ← sum_div, ← sum_mul, ← sum_div, hsum_card,
    div_self hMpos.ne', one_mul]
  unfold jointEntropy
  ring

/-- Basic Shannon entropy sandwich: `0 ≤ valueEntropy b i ≤ jointEntropy b i ≤ log₂ (2 ^ b - 1)`. -/
theorem valueEntropy_le_jointEntropy {b : ℕ} (hb : 1 ≤ b) (i : ℕ) :
    0 ≤ valueEntropy b i ∧ valueEntropy b i ≤ jointEntropy b i ∧
      jointEntropy b i ≤ Real.logb 2 ((2 : ℝ) ^ b - 1) := by
  rw [valueEntropy_eq_sub_expected_log, jointEntropy_eq_sub_expected_log]
  have hMpos : (0 : ℝ) < (2 : ℝ) ^ b - 1 := two_pow_sub_one_pos hb
  have hinv_nonneg : (0 : ℝ) ≤ 1 / ((2 : ℝ) ^ b - 1) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have hsum_le : ∑ x ∈ Finset.Ico 1 (2 ^ b),
        Real.logb 2 ((valueGroup b i (T₁^[i] x)).card : ℝ) ≤
        ((2 : ℝ) ^ b - 1) * Real.logb 2 ((2 : ℝ) ^ b - 1) := by
      calc ∑ x ∈ Finset.Ico 1 (2 ^ b), Real.logb 2 ((valueGroup b i (T₁^[i] x)).card : ℝ)
          ≤ ∑ _x ∈ Finset.Ico 1 (2 ^ b), Real.logb 2 ((2 : ℝ) ^ b - 1) := by
            refine sum_le_sum fun x hxb => ?_
            have hvpos : (0 : ℝ) < ((valueGroup b i (T₁^[i] x)).card : ℝ) := by
              exact_mod_cast card_valueGroup_pos hxb i
            have hvle : ((valueGroup b i (T₁^[i] x)).card : ℝ) ≤ (2 : ℝ) ^ b - 1 := by
              rw [← card_box_cast hb]
              exact_mod_cast card_le_card (valueGroup_subset_box b i (T₁^[i] x))
            rw [Real.logb_le_iff_le_rpow (by norm_num) hvpos,
              Real.rpow_logb (by norm_num) (by norm_num) hMpos]
            exact hvle
        _ = ((2 : ℝ) ^ b - 1) * Real.logb 2 ((2 : ℝ) ^ b - 1) := by
            rw [sum_const, nsmul_eq_mul, card_box_cast hb]
    have hmul := mul_le_mul_of_nonneg_left hsum_le hinv_nonneg
    have hcancel : (1 / ((2 : ℝ) ^ b - 1)) *
        (((2 : ℝ) ^ b - 1) * Real.logb 2 ((2 : ℝ) ^ b - 1)) =
        Real.logb 2 ((2 : ℝ) ^ b - 1) := by
      field_simp
    linarith
  · have hsum_le : ∑ x ∈ Finset.Ico 1 (2 ^ b),
        Real.logb 2 ((jointGroup b i (oddCount x i) (T₁^[i] x)).card : ℝ) ≤
        ∑ x ∈ Finset.Ico 1 (2 ^ b),
          Real.logb 2 ((valueGroup b i (T₁^[i] x)).card : ℝ) := by
      refine sum_le_sum fun x hxb => ?_
      have hjpos : (0 : ℝ) < ((jointGroup b i (oddCount x i) (T₁^[i] x)).card : ℝ) := by
        exact_mod_cast card_jointGroup_pos hxb i
      have hvpos : (0 : ℝ) < ((valueGroup b i (T₁^[i] x)).card : ℝ) := by
        exact_mod_cast card_valueGroup_pos hxb i
      rw [Real.logb_le_iff_le_rpow (by norm_num) hjpos,
        Real.rpow_logb (by norm_num) (by norm_num) hvpos]
      exact_mod_cast jointGroup_subset_valueGroup b i (oddCount x i) (T₁^[i] x)
    have hmul := mul_le_mul_of_nonneg_left hsum_le hinv_nonneg
    linarith
  · have hsum_nonneg : (0 : ℝ) ≤ ∑ x ∈ Finset.Ico 1 (2 ^ b),
        Real.logb 2 ((jointGroup b i (oddCount x i) (T₁^[i] x)).card : ℝ) := by
      refine sum_nonneg fun x hxb => Real.logb_nonneg (by norm_num) ?_
      have h1 : 1 ≤ (jointGroup b i (oddCount x i) (T₁^[i] x)).card :=
        card_jointGroup_pos hxb i
      exact_mod_cast h1
    have hmul := mul_nonneg hinv_nonneg hsum_nonneg
    linarith

/-! ### 4.3 Explicit quantitative estimates for the entropy asymptotic -/

lemma sub_targetLogSize_eq_max (b i : ℕ) :
    (b : ℝ) - targetLogSize b i = max ((b : ℝ) - drift * (i : ℝ)) 0 := by
  unfold targetLogSize
  rcases le_total (drift * (i : ℝ)) (b : ℝ) with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
  · rw [min_eq_right h, sub_self, max_eq_right (by linarith)]

lemma abs_logb_two_pow_sub_one_sub_b {b : ℕ} (hb : 1 ≤ b) :
    |Real.logb 2 ((2 : ℝ) ^ b - 1) - (b : ℝ)| ≤ 1 := by
  have hMpos : (0 : ℝ) < (2 : ℝ) ^ b - 1 := two_pow_sub_one_pos hb
  have hlow : (b : ℝ) - 1 ≤ Real.logb 2 ((2 : ℝ) ^ b - 1) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hMpos]
    have h2b : (2 : ℝ) ≤ (2 : ℝ) ^ b := by
      have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hb
      simpa using h
    have e : (b : ℝ) - 1 = (b : ℝ) + (-1 : ℝ) := by ring
    rw [e, Real.rpow_add (by norm_num), Real.rpow_natCast]
    have hinv : (2 : ℝ) ^ (-1 : ℝ) = (1 / 2 : ℝ) := by norm_num
    rw [hinv]
    linarith
  have hhigh : Real.logb 2 ((2 : ℝ) ^ b - 1) ≤ (b : ℝ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hMpos, Real.rpow_natCast]
    linarith
  rw [abs_le]
  constructor <;> linarith

lemma badGroupsPoly_le_monomial {b : ℕ} (hb : 1 ≤ b) :
    (badGroupsPoly b : ℝ) ≤ 495000 * (b : ℝ) ^ 6 := by
  have hb' : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have h1 : 18 * (b : ℝ) + 1 ≤ 19 * (b : ℝ) := by linarith
  have h2 : (9 * (b : ℝ) + 1) ^ 3 ≤ (10 * (b : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  have h3 : 9 * (b : ℝ) + 4 ≤ 13 * (b : ℝ) := by linarith
  have h4 : (9 * (b : ℝ) + 1) ^ 2 ≤ (10 * (b : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h5 : 3 * (b : ℝ) + 2 ≤ 5 * (b : ℝ) := by linarith
  have hterm1 : 2 * (b : ℝ) * (18 * (b : ℝ) + 1) * (9 * (b : ℝ) + 1) ^ 3 * (9 * (b : ℝ) + 4) ≤
      2 * (b : ℝ) * (19 * (b : ℝ)) * (10 * (b : ℝ)) ^ 3 * (13 * (b : ℝ)) := by
    have p1 : 2 * (b : ℝ) * (18 * (b : ℝ) + 1) ≤ 2 * (b : ℝ) * (19 * (b : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have p2 : 2 * (b : ℝ) * (18 * (b : ℝ) + 1) * (9 * (b : ℝ) + 1) ^ 3 ≤
        2 * (b : ℝ) * (19 * (b : ℝ)) * (10 * (b : ℝ)) ^ 3 :=
      mul_le_mul p1 h2 (by positivity) (by positivity)
    exact mul_le_mul p2 h3 (by positivity) (by positivity)
  have hterm2 : 2 * (9 * (b : ℝ) + 1) ^ 2 * (3 * (b : ℝ) + 2) ≤
      2 * (10 * (b : ℝ)) ^ 2 * (5 * (b : ℝ)) := by
    have q1 : 2 * (9 * (b : ℝ) + 1) ^ 2 ≤ 2 * (10 * (b : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    exact mul_le_mul q1 h5 (by positivity) (by positivity)
  have hb3_le_b6 : (b : ℝ) ^ 3 ≤ (b : ℝ) ^ 6 :=
    pow_le_pow_right₀ hb' (by norm_num)
  unfold badGroupsPoly
  push_cast
  nlinarith

lemma one_le_log_add_two {b : ℕ} (hb : 2 ≤ b) : 1 ≤ Real.log ((b : ℝ) + 2) := by
  have hb' : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have h4 : (4 : ℝ) ≤ (b : ℝ) + 2 := by linarith
  have hlog4 : 1 ≤ Real.log (4 : ℝ) := by
    have e : (4 : ℝ) = 2 * 2 := by norm_num
    rw [e, Real.log_mul (by norm_num) (by norm_num)]
    have hl2 := Collatz.Cycles.log_two_gt
    linarith
  exact hlog4.trans (Real.log_le_log (by norm_num) h4)

lemma log_add_two_le_two_sqrt {b : ℕ} (hb : 2 ≤ b) :
    Real.log ((b : ℝ) + 2) ≤ 2 * Real.sqrt ((b : ℝ) * Real.log ((b : ℝ) + 2)) := by
  have hb' : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hlog1 : 1 ≤ Real.log ((b : ℝ) + 2) := one_le_log_add_two hb
  have hlog0 : 0 ≤ Real.log ((b : ℝ) + 2) := by linarith
  have hexp := Real.add_one_le_exp (Real.log ((b : ℝ) + 2))
  rw [Real.exp_log (by positivity)] at hexp
  have hlog_le_2b : Real.log ((b : ℝ) + 2) ≤ 2 * (b : ℝ) := by linarith
  have hsq : (Real.log ((b : ℝ) + 2)) ^ 2 ≤
      (2 * Real.sqrt ((b : ℝ) * Real.log ((b : ℝ) + 2))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have h1 := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq hlog0, Real.sqrt_sq (by positivity)] at h1
  exact h1

lemma one_le_sqrt_mul_log {b : ℕ} (hb : 2 ≤ b) :
    1 ≤ Real.sqrt ((b : ℝ) * Real.log ((b : ℝ) + 2)) := by
  have hb' : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hlog1 : 1 ≤ Real.log ((b : ℝ) + 2) := one_le_log_add_two hb
  have hprod : (1 : ℝ) ≤ (b : ℝ) * Real.log ((b : ℝ) + 2) := by nlinarith
  have h := Real.sqrt_le_sqrt hprod
  simpa using h

lemma groupError_nine_log_le {b : ℕ} (hb : 2 ≤ b) :
    groupError b (9 * Real.log ((b : ℝ) + 2)) ≤
      7352 * Real.sqrt ((b : ℝ) * Real.log ((b : ℝ) + 2)) := by
  set Lb := Real.log ((b : ℝ) + 2)
  set Sb := Real.sqrt ((b : ℝ) * Lb)
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hLb1 : 1 ≤ Lb := one_le_log_add_two hb
  have hLb_le : Lb ≤ 2 * Sb := log_add_two_le_two_sqrt hb
  have hsqrt9 : heightDev b (9 * Lb) = 78 * Sb := by
    unfold heightDev
    have e : (b : ℝ) * (9 * Lb) = (3 : ℝ) ^ 2 * ((b : ℝ) * Lb) := by ring
    rw [e, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  have hpoly_le : ((2 * (9 * b + 1) * (3 * b + 1) : ℕ) : ℝ) ≤ ((b : ℝ) + 2) ^ 6 := by
    push_cast
    have hb2 := sq_nonneg (b : ℝ)
    have hb3 : 0 ≤ (b : ℝ) ^ 3 := pow_nonneg hb0 3
    have hb4 : 0 ≤ (b : ℝ) ^ 4 := pow_nonneg hb0 4
    have hb5 : 0 ≤ (b : ℝ) ^ 5 := pow_nonneg hb0 5
    have hb6 : 0 ≤ (b : ℝ) ^ 6 := pow_nonneg hb0 6
    linarith
  have hpoly_pos : (0 : ℝ) < ((2 * (9 * b + 1) * (3 * b + 1) : ℕ) : ℝ) := by
    have h1 : 0 < 2 * (9 * b + 1) * (3 * b + 1) := by positivity
    exact_mod_cast h1
  have hlogb_poly : Real.logb 2 ((2 * (9 * b + 1) * (3 * b + 1) : ℕ) : ℝ) ≤ 10 * Lb := by
    have hle1 : Real.logb 2 ((2 * (9 * b + 1) * (3 * b + 1) : ℕ) : ℝ) ≤
        Real.logb 2 (((b : ℝ) + 2) ^ 6) := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) hpoly_pos,
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
      exact hpoly_le
    rw [Real.logb_pow] at hle1
    have hl2 : (6 : ℝ) / 10 < Real.log 2 := by
      have h := Collatz.Cycles.log_two_gt
      linarith
    have hlogb_def : Real.logb 2 ((b : ℝ) + 2) = Lb / Real.log 2 := rfl
    rw [hlogb_def] at hle1
    have hdiv : ((6 : ℕ) : ℝ) * (Lb / Real.log 2) ≤ 10 * Lb := by
      push_cast
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
      nlinarith
    exact hle1.trans hdiv
  unfold groupError
  rw [hsqrt9]
  linarith

lemma badGroups_nine_log_term_le_one {b : ℕ} (hb : 2 ≤ b) :
    ((badGroups b (9 * Real.log ((b : ℝ) + 2))).card : ℝ) * (b : ℝ) / ((2 : ℝ) ^ b - 1) ≤ 1 := by
  set u := 9 * Real.log ((b : ℝ) + 2)
  have hb1 : 1 ≤ b := by omega
  have hu1 : 1 ≤ u := by
    have h := one_le_log_add_two hb
    unfold u
    linarith
  have hMpos : (0 : ℝ) < (2 : ℝ) ^ b - 1 := two_pow_sub_one_pos hb1
  have hM_half : (1 / 2 : ℝ) * (2 : ℝ) ^ b ≤ (2 : ℝ) ^ b - 1 := by
    have h2b : (2 : ℝ) ≤ (2 : ℝ) ^ b := by
      have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hb1
      simpa using h
    linarith
  have hexp_eq : Real.exp (2 * u) = ((b : ℝ) + 2) ^ 18 := by
    have e : 2 * u = ((18 : ℕ) : ℝ) * Real.log ((b : ℝ) + 2) := by
      unfold u
      push_cast
      ring
    rw [e, Real.exp_nat_mul, Real.exp_log (by positivity)]
  have hbad := card_badGroups_mul_exp_le hb1 hu1
  have hpoly := badGroupsPoly_le_monomial hb1
  have hbad_mono : ((badGroups b u).card : ℝ) * (((b : ℝ) + 2) ^ 18) ≤
      495000 * (b : ℝ) ^ 6 * (2 : ℝ) ^ b := by
    rw [← hexp_eq]
    exact hbad.trans (mul_le_mul_of_nonneg_right hpoly (by positivity))
  have hb_ge2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have h4_le : (4 : ℝ) ≤ (b : ℝ) + 2 := by linarith
  have hpow11 : (4 : ℝ) ^ 11 ≤ ((b : ℝ) + 2) ^ 11 :=
    pow_le_pow_left₀ (by norm_num) h4_le 11
  have hpow7 : (b : ℝ) ^ 7 ≤ ((b : ℝ) + 2) ^ 7 :=
    pow_le_pow_left₀ (Nat.cast_nonneg b) (by linarith) 7
  have h990k : 990000 * (b : ℝ) ^ 7 ≤ ((b : ℝ) + 2) ^ 18 := by
    have h411 : (990000 : ℝ) ≤ (4 : ℝ) ^ 11 := by norm_num
    calc 990000 * (b : ℝ) ^ 7
        ≤ (4 : ℝ) ^ 11 * ((b : ℝ) + 2) ^ 7 :=
          mul_le_mul h411 hpow7 (by positivity) (by positivity)
      _ ≤ ((b : ℝ) + 2) ^ 11 * ((b : ℝ) + 2) ^ 7 :=
          mul_le_mul_of_nonneg_right hpow11 (by positivity)
      _ = ((b : ℝ) + 2) ^ 18 := by ring
  rw [div_le_iff₀ hMpos, one_mul]
  have hmul_b : ((badGroups b u).card : ℝ) * (b : ℝ) * (((b : ℝ) + 2) ^ 18) ≤
      495000 * (b : ℝ) ^ 7 * (2 : ℝ) ^ b := by
    calc ((badGroups b u).card : ℝ) * (b : ℝ) * (((b : ℝ) + 2) ^ 18)
        = (((badGroups b u).card : ℝ) * (((b : ℝ) + 2) ^ 18)) * (b : ℝ) := by ring
      _ ≤ (495000 * (b : ℝ) ^ 6 * (2 : ℝ) ^ b) * (b : ℝ) :=
          mul_le_mul_of_nonneg_right hbad_mono (Nat.cast_nonneg b)
      _ = 495000 * (b : ℝ) ^ 7 * (2 : ℝ) ^ b := by ring
  have hdom : 495000 * (b : ℝ) ^ 7 * (2 : ℝ) ^ b ≤
      ((2 : ℝ) ^ b - 1) * (((b : ℝ) + 2) ^ 18) := by
    calc 495000 * (b : ℝ) ^ 7 * (2 : ℝ) ^ b
        = ((1 / 2 : ℝ) * (2 : ℝ) ^ b) * (990000 * (b : ℝ) ^ 7) := by ring
      _ ≤ ((2 : ℝ) ^ b - 1) * (((b : ℝ) + 2) ^ 18) :=
          mul_le_mul hM_half h990k (by positivity) hMpos.le
  exact le_of_mul_le_mul_right (hmul_b.trans hdom) (by positivity : (0 : ℝ) < ((b : ℝ) + 2) ^ 18)

/-- Shared entropy discrepancy bound from `typical_log_group_sizes_all_dates` at
`u = 9 * log (b + 2)`. -/
lemma abs_sub_expected_sub_max_le {b : ℕ} (hb : 2 ≤ b) (i : ℕ) (g : ℕ → ℝ)
    (hg_range : ∀ x ∈ Finset.Ico 1 (2 ^ b), 0 ≤ g x ∧ g x ≤ (b : ℝ))
    (hg_good : ∀ x ∈ Finset.Ico 1 (2 ^ b) \ badGroups b (9 * Real.log ((b : ℝ) + 2)),
      |g x - targetLogSize b i| ≤ groupError b (9 * Real.log ((b : ℝ) + 2))) :
    |(Real.logb 2 ((2 : ℝ) ^ b - 1) -
        (1 / ((2 : ℝ) ^ b - 1)) * ∑ x ∈ Finset.Ico 1 (2 ^ b), g x) -
      max ((b : ℝ) - drift * (i : ℝ)) 0| ≤
      7354 * Real.sqrt ((b : ℝ) * Real.log ((b : ℝ) + 2)) := by
  set u := 9 * Real.log ((b : ℝ) + 2)
  set M := (2 : ℝ) ^ b - 1
  have hb1 : 1 ≤ b := by omega
  have hMpos : 0 < M := two_pow_sub_one_pos hb1
  have hcardM : ((Finset.Ico 1 (2 ^ b)).card : ℝ) = M := card_box_cast hb1
  rw [← sub_targetLogSize_eq_max b i]
  have hconst_avg : (1 / M) * ∑ _x ∈ Finset.Ico 1 (2 ^ b), targetLogSize b i =
      targetLogSize b i := by
    rw [sum_const, nsmul_eq_mul, hcardM]
    field_simp
  have hrew : (Real.logb 2 M - (1 / M) * ∑ x ∈ Finset.Ico 1 (2 ^ b), g x) -
      ((b : ℝ) - targetLogSize b i) =
      (Real.logb 2 M - (b : ℝ)) -
        (1 / M) * ∑ x ∈ Finset.Ico 1 (2 ^ b), (g x - targetLogSize b i) := by
    rw [sum_sub_distrib, mul_sub, hconst_avg]
    ring
  rw [hrew]
  have htri1 : |(Real.logb 2 M - (b : ℝ)) -
      (1 / M) * ∑ x ∈ Finset.Ico 1 (2 ^ b), (g x - targetLogSize b i)| ≤
      |Real.logb 2 M - (b : ℝ)| +
        (1 / M) * ∑ x ∈ Finset.Ico 1 (2 ^ b), |g x - targetLogSize b i| := by
    calc |(Real.logb 2 M - (b : ℝ)) -
            (1 / M) * ∑ x ∈ Finset.Ico 1 (2 ^ b), (g x - targetLogSize b i)|
        ≤ |Real.logb 2 M - (b : ℝ)| +
            |(1 / M) * ∑ x ∈ Finset.Ico 1 (2 ^ b), (g x - targetLogSize b i)| :=
          abs_sub _ _
      _ = |Real.logb 2 M - (b : ℝ)| +
            (1 / M) * |∑ x ∈ Finset.Ico 1 (2 ^ b), (g x - targetLogSize b i)| := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / M)]
      _ ≤ |Real.logb 2 M - (b : ℝ)| +
            (1 / M) * ∑ x ∈ Finset.Ico 1 (2 ^ b), |g x - targetLogSize b i| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
  have hsplit_sum : ∑ x ∈ Finset.Ico 1 (2 ^ b), |g x - targetLogSize b i| =
      ∑ x ∈ Finset.Ico 1 (2 ^ b) \ badGroups b u, |g x - targetLogSize b i| +
        ∑ x ∈ badGroups b u, |g x - targetLogSize b i| :=
    (Finset.sum_sdiff (badGroups_subset_box b u)).symm
  have hgood_sum : ∑ x ∈ Finset.Ico 1 (2 ^ b) \ badGroups b u, |g x - targetLogSize b i| ≤
      M * groupError b u := by
    have hu0 : (0 : ℝ) ≤ u := by
      have h := one_le_log_add_two hb
      unfold u
      linarith
    have hE0 := groupError_nonneg (b := b) hu0
    calc ∑ x ∈ Finset.Ico 1 (2 ^ b) \ badGroups b u, |g x - targetLogSize b i|
        ≤ ∑ _x ∈ Finset.Ico 1 (2 ^ b) \ badGroups b u, groupError b u :=
          sum_le_sum hg_good
      _ = ((Finset.Ico 1 (2 ^ b) \ badGroups b u).card : ℝ) * groupError b u := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ M * groupError b u := by
          rw [← hcardM]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast card_le_card sdiff_subset) hE0
  have hbad_sum : ∑ x ∈ badGroups b u, |g x - targetLogSize b i| ≤
      ((badGroups b u).card : ℝ) * (b : ℝ) := by
    calc ∑ x ∈ badGroups b u, |g x - targetLogSize b i|
        ≤ ∑ _x ∈ badGroups b u, (b : ℝ) := by
          refine sum_le_sum fun x hx => ?_
          obtain ⟨hg0, hgb⟩ := hg_range x (badGroups_subset_box b u hx)
          have hm0 := targetLogSize_nonneg b i
          have hmb := targetLogSize_le_b b i
          rw [abs_le]
          constructor <;> linarith
      _ = ((badGroups b u).card : ℝ) * (b : ℝ) := by
          rw [sum_const, nsmul_eq_mul]
  have havg_le : (1 / M) * ∑ x ∈ Finset.Ico 1 (2 ^ b), |g x - targetLogSize b i| ≤
      groupError b u + ((badGroups b u).card : ℝ) * (b : ℝ) / M := by
    rw [hsplit_sum, mul_add]
    have h1 : (1 / M) * (M * groupError b u) = groupError b u := by field_simp
    have h2 : (1 / M) * (((badGroups b u).card : ℝ) * (b : ℝ)) =
        ((badGroups b u).card : ℝ) * (b : ℝ) / M := by ring
    have hle1 : (1 / M) *
        ∑ x ∈ Finset.Ico 1 (2 ^ b) \ badGroups b u, |g x - targetLogSize b i| ≤
        groupError b u := by
      calc (1 / M) * ∑ x ∈ Finset.Ico 1 (2 ^ b) \ badGroups b u, |g x - targetLogSize b i|
          ≤ (1 / M) * (M * groupError b u) :=
            mul_le_mul_of_nonneg_left hgood_sum (by positivity)
        _ = groupError b u := h1
    have hle2 : (1 / M) * ∑ x ∈ badGroups b u, |g x - targetLogSize b i| ≤
        ((badGroups b u).card : ℝ) * (b : ℝ) / M := by
      calc (1 / M) * ∑ x ∈ badGroups b u, |g x - targetLogSize b i|
          ≤ (1 / M) * (((badGroups b u).card : ℝ) * (b : ℝ)) :=
            mul_le_mul_of_nonneg_left hbad_sum (by positivity)
        _ = ((badGroups b u).card : ℝ) * (b : ℝ) / M := h2
    linarith
  have hdisc := abs_logb_two_pow_sub_one_sub_b hb1
  have hE := groupError_nine_log_le hb
  have hbad1 := badGroups_nine_log_term_le_one hb
  have hS1 := one_le_sqrt_mul_log hb
  linarith

/-- **N2442 §4 Uniform Shannon Entropy Theorem for `valueEntropy`.**
Uniformly over all widths `b ≥ 2` and **all** dates `i : ℕ`,
`|valueEntropy b i - max (b - drift * i) 0| ≤ 7354 * √(b * log (b + 2))`. -/
theorem abs_valueEntropy_sub_le {b : ℕ} (hb : 2 ≤ b) (i : ℕ) :
    |valueEntropy b i - max ((b : ℝ) - drift * (i : ℝ)) 0| ≤
      7354 * Real.sqrt ((b : ℝ) * Real.log ((b : ℝ) + 2)) := by
  rw [valueEntropy_eq_sub_expected_log]
  have hb1 : 1 ≤ b := by omega
  have hu1 : 1 ≤ 9 * Real.log ((b : ℝ) + 2) := by
    have h := one_le_log_add_two hb
    linarith
  apply abs_sub_expected_sub_max_le hb i
    (fun x => Real.logb 2 ((valueGroup b i (T₁^[i] x)).card : ℝ))
  · intro x hxb
    have hv1 : 1 ≤ (valueGroup b i (T₁^[i] x)).card := card_valueGroup_pos hxb i
    have hvpos : (0 : ℝ) < ((valueGroup b i (T₁^[i] x)).card : ℝ) := by exact_mod_cast hv1
    have hv_le : ((valueGroup b i (T₁^[i] x)).card : ℝ) ≤ (2 : ℝ) ^ (b : ℝ) := by
      have hc : (valueGroup b i (T₁^[i] x)).card ≤ 2 ^ b :=
        (card_le_card (valueGroup_subset_box b i _)).trans
          ((Nat.card_Ico 1 (2 ^ b)).le.trans (Nat.sub_le _ _))
      rw [Real.rpow_natCast]
      exact_mod_cast hc
    exact ⟨Real.logb_nonneg (by norm_num) (by exact_mod_cast hv1),
      (Real.logb_le_iff_le_rpow (by norm_num) hvpos).mpr hv_le⟩
  · intro x hx
    obtain ⟨hlow, hmid, hhigh⟩ := typical_log_group_sizes_all_dates hb1 hu1 hx i
    unfold targetLogSize
    rw [abs_le]
    constructor <;> linarith

/-- **N2442 §4 Uniform Shannon Entropy Theorem for `jointEntropy`.**
Uniformly over all widths `b ≥ 2` and **all** dates `i : ℕ`,
`|jointEntropy b i - max (b - drift * i) 0| ≤ 7354 * √(b * log (b + 2))`. -/
theorem abs_jointEntropy_sub_le {b : ℕ} (hb : 2 ≤ b) (i : ℕ) :
    |jointEntropy b i - max ((b : ℝ) - drift * (i : ℝ)) 0| ≤
      7354 * Real.sqrt ((b : ℝ) * Real.log ((b : ℝ) + 2)) := by
  rw [jointEntropy_eq_sub_expected_log]
  have hb1 : 1 ≤ b := by omega
  have hu1 : 1 ≤ 9 * Real.log ((b : ℝ) + 2) := by
    have h := one_le_log_add_two hb
    linarith
  apply abs_sub_expected_sub_max_le hb i
    (fun x => Real.logb 2 ((jointGroup b i (oddCount x i) (T₁^[i] x)).card : ℝ))
  · intro x hxb
    have hj1 : 1 ≤ (jointGroup b i (oddCount x i) (T₁^[i] x)).card := card_jointGroup_pos hxb i
    have hjpos : (0 : ℝ) < ((jointGroup b i (oddCount x i) (T₁^[i] x)).card : ℝ) := by
      exact_mod_cast hj1
    have hj_le : ((jointGroup b i (oddCount x i) (T₁^[i] x)).card : ℝ) ≤ (2 : ℝ) ^ (b : ℝ) := by
      have hc : (jointGroup b i (oddCount x i) (T₁^[i] x)).card ≤ 2 ^ b :=
        (card_le_card (jointGroup_subset_box b i _ _)).trans
          ((Nat.card_Ico 1 (2 ^ b)).le.trans (Nat.sub_le _ _))
      rw [Real.rpow_natCast]
      exact_mod_cast hc
    exact ⟨Real.logb_nonneg (by norm_num) (by exact_mod_cast hj1),
      (Real.logb_le_iff_le_rpow (by norm_num) hjpos).mpr hj_le⟩
  · intro x hx
    obtain ⟨hlow, hmid, hhigh⟩ := typical_log_group_sizes_all_dates hb1 hu1 hx i
    unfold targetLogSize
    rw [abs_le]
    constructor <;> linarith

end EndpointEntropy
end Collatz
