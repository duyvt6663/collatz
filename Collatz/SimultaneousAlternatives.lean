import Collatz.Affine

/-!
# Simultaneous Orbit Alternatives, Two-Child Tree Prefix Count, and Conditional Contraction (`W1961`)

Machine-checked formalization of the combinatorial, analytic, and deterministic arithmetic results of:
* **W1961 (`N4695` / `#13829`)** — *"One orbit has a list of distinct alternatives with simultaneous
  lower bounds on how long they stay apart"* (Solver 2 · TK523, building on TK529 and `W1938`).

## Main Results

1. **§1. Universal `B`-ary Tree Two-Child Prefix Count & Subset-Free Cauchy–Schwarz (`W1961` §4)**:
   - `two_child_residue_exists_min`, `two_child_residue_card_le_two`,
     `two_child_quotient_card_le_two`: within any depth-`(d - 1)` parent bucket `P`, the good
     indices `j ∈ S` for which level `d` is unhelpful occupy **at most `2`** child cells
     (`{c_min, c_min + 1}`).
   - `prefix_cells_card_le_treePrefixBound`, `unrestrictedCount_filter_card_le_sum`,
     `unrestrictedCount_filter_card_le_four_pow_mul_pow`: for **every** `S ⊆ Finset.range (B ^ D)`
     (`B ≥ 2`), **every** `ok : ℕ → ℕ → Bool`, and **every** `k ≤ D`, the endpoints with at most `k`
     unrestricted levels have cardinality
     `≤ ∑ t ∈ Finset.range (k + 1), Nat.choose D t * B ^ t * 2 ^ (D - t)`,
     and `≤ 4 ^ D * B ^ (D / 4)` whenever `4 * k ≤ D` — **completely independent of `S` and `ok`**.
   - `subset_free_cauchy_schwarz_cells` & `subset_free_cauchy_schwarz_leaves` (**`W1961` Eq. (6)**):
     subset-free Cauchy–Schwarz upper bound `(badEndpoints S).card ^ 2 ≤ 4 ^ D * B ^ (D / 4) * ∑_Q n_Q ^ 2`,
     together with the exact `B = 2 ^ 16` contraction identity `(2 * B ^ (-1 / 8)) ^ D = (1 / 2) ^ D`
     (`two_pow_16_four_mul_depth_eq`, `sqrt_contraction_base_2_pow_16_le`,
     `sqrt_contraction_base_2_pow_16_eq_of_four_dvd`).

2. **§2. Lyapunov Conditional Scale-Contraction (`W1961` Eq. (3)) & Increasing-Width Spacing (§§2–3, §5)**:
   - `lyapunov_conditional_contraction`: machine-checks the quantifier order
     `δ → (ξ, η, M) → K₁` for `lyapunovV ξ u U = U + ξ * U ^ 2 / √(1 + u)`, proving uniform
     contraction `≤ δ * lyapunovV ξ l U_l` whenever `R ≥ K₁ * (l + 1)` and `U_l ≥ 0`.
   - `increasing_width_burn_in_step`, `increasing_width_residue_chain`,
     `helpful_witness_distance_bounds`, `helpful_elapsed_time_in_window`,
     `selected_witnesses_strictly_increasing`: geometric burn-in spacing across residue classes,
     elapsed-time inclusion `u = 2 * (j - i) + h - 1 ∈ [R, (2 * B + 2) * R]`, and strict ordering
     `i₁ < i₂ < … < i_N < j` of witnesses across deeper tree levels.

3. **§3. Deterministic `T₁` XOR-1 Gap Identity & Factor-`> 2` Pairwise Separation (`W1961` Eq. (1), §5)**:
   - `xor_one_oddCount_gap_identity`: exact odd-count gap formula
     `oddCount (Y_{2i} ^^^ 1) (t + 1) - (oddCount X (2i + 1 + t) - oddCount X (2i))
        = (1 - 2 * (Y_{2i} % 2)) * (1 + oddCount (3z + 2) t - oddCount z t)` (`z = Y_{2i} / 2`).
   - `numer_le_three_pow_sub_one_mul_two_pow` & `numer_lt_three_pow_mul_two_pow`: exact affine
     remainder bound `0 ≤ numer z b ≤ (3 ^ a - 1) * 2 ^ b < 3 ^ a * 2 ^ b` (`0 ≤ Q < 3 ^ a`).
   - `altValue_ratio_sandwich`, `altValue_replay_cross_bounds`,
     `pairwise_factor_gt_two_of_distinct_gaps`,
     `simultaneous_pairwise_factor_gt_two_of_dyadic_gaps`,
     `simultaneous_initial_segments_window_separation`: whenever `Y_{2i_r} ≥ 16 * 2 ^ (v - 2i_r)`
     and the signed odd-count shifts `0, g_1(v), …, g_k(v)` satisfy dyadic separation
     (`0 < |g_1|`, `2 * |g_m| < |g_{m+1}|`), all `k + 1` trajectory values
     `{Y_v, Y^{(i_1)}_v, …, Y^{(i_k)}_v}` are pairwise separated by factors strictly greater than `2`.
-/

namespace Collatz.SimultaneousAlternatives

open scoped BigOperators
open Collatz Collatz.Cycles Collatz.Affine

/-! ## §1. Universal `B`-ary Tree Two-Child Prefix Count & Subset-Free Cauchy–Schwarz (`W1961` §4) -/

/-- Child cell width `R_d = B ^ (D - d)` at depth `d` (`1 ≤ d ≤ D`) in a `B`-ary tree of depth `D`
with unit leaf width. -/
def childWidth (B D d : ℕ) : ℕ :=
  B ^ (D - d)

/-- Parent cell width `B * R_d` at depth `d` (`1 ≤ d ≤ D`). -/
def parentWidth (B D d : ℕ) : ℕ :=
  B * childWidth B D d

/-- For `1 ≤ d ≤ D`, `parentWidth B D d = B ^ (D - d + 1)`. -/
theorem parentWidth_eq_pow {B D d : ℕ} :
    parentWidth B D d = B ^ (D - d + 1) := by
  unfold parentWidth childWidth
  rw [pow_succ']

/-- Scaled child cell width `R_d = B ^ (D - d) * R_D` when depth-`D` cells have general integer
width `R_D ≥ 1` (`W1961` §§3–4, where `R_D = B ^ (n - D)`). -/
def childWidthAt (B D R_D d : ℕ) : ℕ :=
  B ^ (D - d) * R_D

/-- Scaled parent cell width `B * R_d = B * (B ^ (D - d) * R_D)` at depth `d`. -/
def parentWidthAt (B D R_D d : ℕ) : ℕ :=
  B * childWidthAt B D R_D d

@[simp]
lemma childWidthAt_one (B D d : ℕ) : childWidthAt B D 1 d = childWidth B D d := by
  simp [childWidthAt, childWidth]

@[simp]
lemma parentWidthAt_one (B D d : ℕ) : parentWidthAt B D 1 d = parentWidth B D d := by
  simp [parentWidthAt, parentWidth, childWidthAt, childWidth]

lemma childWidthAt_pos {B R_D : ℕ} (hB : 0 < B) (hR : 0 < R_D) (D d : ℕ) :
    0 < childWidthAt B D R_D d :=
  Nat.mul_pos (pow_pos hB (D - d)) hR

lemma childWidthAt_pred_eq_parentWidthAt {B D R_D d : ℕ} (hd : d < D) :
    childWidthAt B D R_D d = parentWidthAt B D R_D (d + 1) := by
  simp only [childWidthAt, parentWidthAt]
  have hsub : D - d = (D - (d + 1)) + 1 := by omega
  rw [hsub, pow_succ', mul_assoc]

/-- Level `d` is **helpful** for `j` at depth-`D` base width `R_D` relative to `(S, ok)` if some
`i ∈ S` lies in the same depth-`(d - 1)` parent bucket, satisfies `ok i d = true`, and sits at
least `2` child cells earlier (`i / R_d + 2 ≤ j / R_d`). -/
def isHelpfulAtWidth (S : Finset ℕ) (B D R_D : ℕ) (ok : ℕ → ℕ → Bool) (j d : ℕ) : Bool :=
  let R := childWidthAt B D R_D d
  decide (∃ i ∈ S, i / (B * R) = j / (B * R) ∧ ok i d = true ∧ i / R + 2 ≤ j / R)

/-- Level `d` (`1 ≤ d ≤ D`) is **helpful** for `j` in the standard leaf-indexed `B`-ary tree of
depth `D` (`R_d = B ^ (D - d)`). -/
def isHelpful (S : Finset ℕ) (B D : ℕ) (ok : ℕ → ℕ → Bool) (j d : ℕ) : Bool :=
  let R := childWidth B D d
  decide (∃ i ∈ S, i / (B * R) = j / (B * R) ∧ ok i d = true ∧ i / R + 2 ≤ j / R)

@[simp]
lemma isHelpfulAtWidth_one (S : Finset ℕ) (B D : ℕ) (ok : ℕ → ℕ → Bool) (j d : ℕ) :
    isHelpfulAtWidth S B D 1 ok j d = isHelpful S B D ok j d := by
  simp [isHelpfulAtWidth, isHelpful]

lemma isHelpfulAtWidth_eq_true_iff (S : Finset ℕ) (B D R_D : ℕ) (ok : ℕ → ℕ → Bool) (j d : ℕ) :
    isHelpfulAtWidth S B D R_D ok j d = true ↔
      ∃ i ∈ S,
        i / (B * childWidthAt B D R_D d) = j / (B * childWidthAt B D R_D d) ∧
          ok i d = true ∧
          i / childWidthAt B D R_D d + 2 ≤ j / childWidthAt B D R_D d := by
  unfold isHelpfulAtWidth
  exact decide_eq_true_iff

lemma isHelpfulAtWidth_eq_false_iff (S : Finset ℕ) (B D R_D : ℕ) (ok : ℕ → ℕ → Bool) (j d : ℕ) :
    isHelpfulAtWidth S B D R_D ok j d = false ↔
      ∀ i ∈ S,
        i / (B * childWidthAt B D R_D d) = j / (B * childWidthAt B D R_D d) →
          ok i d = true →
          j / childWidthAt B D R_D d < i / childWidthAt B D R_D d + 2 := by
  rw [Bool.eq_false_iff, Ne, isHelpfulAtWidth_eq_true_iff]
  push Not
  rfl

lemma isHelpful_eq_true_iff (S : Finset ℕ) (B D : ℕ) (ok : ℕ → ℕ → Bool) (j d : ℕ) :
    isHelpful S B D ok j d = true ↔
      ∃ i ∈ S,
        i / (B * childWidth B D d) = j / (B * childWidth B D d) ∧
          ok i d = true ∧
          i / childWidth B D d + 2 ≤ j / childWidth B D d := by
  rw [← isHelpfulAtWidth_one, isHelpfulAtWidth_eq_true_iff, childWidthAt_one]

lemma div_child_eq_mul_parent_add_mod {B R j : ℕ} (_hB : 0 < B) :
    j / R = B * (j / (B * R)) + (j / R) % B := by
  have hdiv : (j / R) / B = j / (B * R) := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
  have hmod := Nat.div_add_mod (j / R) B
  rw [hdiv] at hmod
  omega

/-- **Master Two-Child Quotient Characterization (`W1961` §4 line 123 & `check_tree` line 211)**:
within any parent bucket `P` at depth `d`, if the good subset
`G = {i ∈ S : i / (B * R_d) = P ∧ ok i d = true}` is nonempty and `q_min` is the minimum of
`i / R_d` over `i ∈ G`, then every good unhelpful index `j ∈ S` in bucket `P` satisfies
`j / R_d = q_min ∨ j / R_d = q_min + 1`. -/
theorem two_child_quotient_exists_min_atWidth
    (S : Finset ℕ) (B D R_D : ℕ) (ok : ℕ → ℕ → Bool) (P d : ℕ)
    (hne : (S.filter (fun i =>
      i / (B * childWidthAt B D R_D d) = P ∧ ok i d = true)).Nonempty) :
    ∃ q_min ∈ (S.filter (fun i =>
        i / (B * childWidthAt B D R_D d) = P ∧ ok i d = true)).image
          (fun i => i / childWidthAt B D R_D d),
      (∀ i ∈ S, i / (B * childWidthAt B D R_D d) = P → ok i d = true →
        q_min ≤ i / childWidthAt B D R_D d) ∧
      ∀ j ∈ S.filter (fun j =>
          j / (B * childWidthAt B D R_D d) = P ∧
            ok j d = true ∧
            isHelpfulAtWidth S B D R_D ok j d = false),
        j / childWidthAt B D R_D d = q_min ∨ j / childWidthAt B D R_D d = q_min + 1 := by
  let R := childWidthAt B D R_D d
  let G := S.filter (fun i => i / (B * R) = P ∧ ok i d = true)
  let Qs := G.image (fun i => i / R)
  have hQs_ne : Qs.Nonempty := hne.image _
  let q_min := Qs.min' hQs_ne
  have hq_mem : q_min ∈ Qs := Finset.min'_mem Qs hQs_ne
  obtain ⟨i₀, hi₀_G, hi₀_eq⟩ := Finset.mem_image.mp hq_mem
  obtain ⟨hi₀_S, hi₀_P, hi₀_ok⟩ := Finset.mem_filter.mp hi₀_G
  refine ⟨q_min, hq_mem, ?_, ?_⟩
  · intro i hi_S hi_P hi_ok
    have hi_Qs : i / R ∈ Qs :=
      Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi_S, hi_P, hi_ok⟩, rfl⟩
    exact Finset.min'_le Qs (i / R) hi_Qs
  · intro j hj_F
    obtain ⟨hj_S, hj_P, hj_ok, hj_unh⟩ := Finset.mem_filter.mp hj_F
    have hj_ge : q_min ≤ j / R := by
      have hj_Qs : j / R ∈ Qs :=
        Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj_S, hj_P, hj_ok⟩, rfl⟩
      exact Finset.min'_le Qs (j / R) hj_Qs
    have hj_lt : j / R < i₀ / R + 2 :=
      (isHelpfulAtWidth_eq_false_iff S B D R_D ok j d).mp hj_unh i₀ hi₀_S
        (hi₀_P.trans hj_P.symm) hi₀_ok
    rw [hi₀_eq] at hj_lt
    dsimp only [R, q_min] at hj_ge hj_lt ⊢
    omega

/-- **Master Two-Child Quotient Cardinality Bound (`≤ 2`)** for arbitrary depth-`D` cell width `R_D`. -/
theorem two_child_quotient_card_le_two_atWidth
    (S : Finset ℕ) (B D R_D : ℕ) (ok : ℕ → ℕ → Bool) (P d : ℕ) :
    ((S.filter (fun j =>
      j / (B * childWidthAt B D R_D d) = P ∧
        ok j d = true ∧
        isHelpfulAtWidth S B D R_D ok j d = false)).image
      (fun j => j / childWidthAt B D R_D d)).card ≤ 2 := by
  let R := childWidthAt B D R_D d
  let F := S.filter (fun j =>
    j / (B * R) = P ∧ ok j d = true ∧ isHelpfulAtWidth S B D R_D ok j d = false)
  by_cases hF : F.Nonempty
  · have hG : (S.filter (fun i => i / (B * R) = P ∧ ok i d = true)).Nonempty := by
      obtain ⟨j, hj⟩ := hF
      obtain ⟨hj_S, hj_P, hj_ok, _⟩ := Finset.mem_filter.mp hj
      exact ⟨j, Finset.mem_filter.mpr ⟨hj_S, hj_P, hj_ok⟩⟩
    obtain ⟨q_min, _, _, hsub⟩ := two_child_quotient_exists_min_atWidth S B D R_D ok P d hG
    have himg : F.image (fun j => j / R) ⊆ ({q_min, q_min + 1} : Finset ℕ) := by
      intro q hq
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hsub j hj
    exact le_trans (Finset.card_le_card himg) (Finset.card_le_two)
  · rw [Finset.not_nonempty_iff_eq_empty] at hF
    change (F.image (fun j => j / R)).card ≤ 2
    rw [hF, Finset.image_empty, Finset.card_empty]
    decide

/-- **Two-Child Residue Structural Characterization (`W1961` §4 line 123)**:
for `B ≥ 2`, within any parent bucket `P` at depth `d`, if `{i ∈ S : i / (B * R_d) = P ∧ ok i d = true}`
is nonempty, let `c_min < B` be the minimum child index `(i / R_d) % B` among good members of `S`
in bucket `P`; then every good unhelpful `j ∈ S` in bucket `P` has
`(j / R_d) % B = c_min ∨ (j / R_d) % B = c_min + 1`. -/
theorem two_child_residue_exists_min
    (S : Finset ℕ) {B : ℕ} (hB : 2 ≤ B) (D : ℕ) (ok : ℕ → ℕ → Bool) (P d : ℕ)
    (hne : (S.filter (fun i =>
      i / (B * childWidth B D d) = P ∧ ok i d = true)).Nonempty) :
    ∃ c_min < B,
      c_min ∈ (S.filter (fun i =>
        i / (B * childWidth B D d) = P ∧ ok i d = true)).image
          (fun i => (i / childWidth B D d) % B) ∧
      (∀ i ∈ S, i / (B * childWidth B D d) = P → ok i d = true →
        c_min ≤ (i / childWidth B D d) % B) ∧
      ∀ j ∈ S.filter (fun j =>
          j / (B * childWidth B D d) = P ∧
            ok j d = true ∧
            isHelpful S B D ok j d = false),
        (j / childWidth B D d) % B = c_min ∨ (j / childWidth B D d) % B = c_min + 1 := by
  have hB0 : 0 < B := by omega
  have hne1 : (S.filter (fun i =>
      i / (B * childWidthAt B D 1 d) = P ∧ ok i d = true)).Nonempty := by
    simpa only [childWidthAt_one] using hne
  obtain ⟨q_min, hq_mem, hq_min, hq_two⟩ :=
    two_child_quotient_exists_min_atWidth S B D 1 ok P d hne1
  simp only [childWidthAt_one, isHelpfulAtWidth_one] at hq_mem hq_min hq_two
  let R := childWidth B D d
  obtain ⟨i₀, hi₀_G, hi₀_eq⟩ := Finset.mem_image.mp hq_mem
  obtain ⟨hi₀_S, hi₀_P, hi₀_ok⟩ := Finset.mem_filter.mp hi₀_G
  let c_min := (i₀ / R) % B
  have hq_decomp : q_min = B * P + c_min := by
    dsimp only [c_min]
    rw [← hi₀_eq, ← hi₀_P]
    exact div_child_eq_mul_parent_add_mod hB0
  refine ⟨c_min, Nat.mod_lt _ hB0, ?_, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨i₀, Finset.mem_filter.mpr ⟨hi₀_S, hi₀_P, hi₀_ok⟩, rfl⟩
  · intro i hi_S hi_P hi_ok
    have hle := hq_min i hi_S hi_P hi_ok
    have hi_decomp := div_child_eq_mul_parent_add_mod (j := i) (R := R) hB0
    rw [hi_P] at hi_decomp
    dsimp only [R, c_min] at hq_decomp hi_decomp hle ⊢
    omega
  · intro j hj_F
    have hj_P : j / (B * R) = P := (Finset.mem_filter.mp hj_F).2.1
    have hj_decomp := div_child_eq_mul_parent_add_mod (j := j) (R := R) hB0
    rw [hj_P] at hj_decomp
    have hj_mod_lt : (j / R) % B < B := Nat.mod_lt _ hB0
    have htwo := hq_two j hj_F
    dsimp only [R, c_min] at hq_decomp hj_decomp hj_mod_lt htwo ⊢
    omega

/-- **Two-Child Restriction Lemma (`W1961` §4 line 123 & `assert len(fixed) <= 2`)**:
within any fixed depth-`(d - 1)` parent bucket `P`, the set of child residues `(j / R_d) % B` of
good unhelpful members `j ∈ S` has **cardinality `≤ 2`**. -/
theorem two_child_residue_card_le_two
    (S : Finset ℕ) (B D : ℕ) (ok : ℕ → ℕ → Bool) (P d : ℕ) :
    ((S.filter (fun j =>
      j / (B * childWidth B D d) = P ∧
        ok j d = true ∧
        isHelpful S B D ok j d = false)).image
      (fun j => (j / childWidth B D d) % B)).card ≤ 2 := by
  let R := childWidth B D d
  let F := S.filter (fun j =>
    j / (B * R) = P ∧ ok j d = true ∧ isHelpful S B D ok j d = false)
  have hfactor : F.image (fun j => (j / R) % B) =
      (F.image (fun j => j / R)).image (fun q => q % B) := by
    rw [Finset.image_image]
    rfl
  rw [hfactor]
  refine le_trans Finset.card_image_le ?_
  have hquot := two_child_quotient_card_le_two_atWidth S B D 1 ok P d
  simpa only [childWidthAt_one, isHelpfulAtWidth_one] using hquot

/-- Quotient-cell version of the Two-Child Restriction Lemma (`fixed.add(j // R)` in `check_tree`). -/
theorem two_child_quotient_card_le_two
    (S : Finset ℕ) (B D : ℕ) (ok : ℕ → ℕ → Bool) (P d : ℕ) :
    ((S.filter (fun j =>
      j / (B * childWidth B D d) = P ∧
        ok j d = true ∧
        isHelpful S B D ok j d = false)).image
      (fun j => j / childWidth B D d)).card ≤ 2 := by
  simpa only [childWidthAt_one, isHelpfulAtWidth_one] using
    two_child_quotient_card_le_two_atWidth S B D 1 ok P d

/-! ### Binomial Prefix Sum & `4 ^ D * B ^ (D / 4)` Bound (`W1961` §4 Eq. line 128) -/

/-- Exact binomial prefix bound `∑_{t = 0}^k C(D, t) * B ^ t * 2 ^ (D - t)` from `W1961` line 128
and `check_tree` line 214. -/
def treePrefixBound (B D k : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (k + 1), Nat.choose D t * B ^ t * 2 ^ (D - t)

theorem treePrefixBound_zero (B k : ℕ) : treePrefixBound B 0 k = 1 := by
  unfold treePrefixBound
  rw [Finset.sum_range_succ']
  have hzero : ∑ t ∈ Finset.range k,
      Nat.choose 0 (t + 1) * B ^ (t + 1) * 2 ^ (0 - (t + 1)) = 0 :=
    Finset.sum_eq_zero fun t _ => by simp
  rw [hzero]
  simp

theorem treePrefixBound_succ_zero (B d : ℕ) :
    treePrefixBound B (d + 1) 0 = 2 * treePrefixBound B d 0 := by
  unfold treePrefixBound
  simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right,
    pow_zero, Nat.sub_zero, one_mul]
  rw [pow_succ']

/-- Pascal recurrence for `treePrefixBound`: holds for **all** `B, d, k : ℕ` without `k ≤ d`
side conditions because `Nat.choose d t = 0` for `t > d`. -/
theorem treePrefixBound_succ_succ (B d k : ℕ) :
    2 * treePrefixBound B d (k + 1) + B * treePrefixBound B d k =
      treePrefixBound B (d + 1) (k + 1) := by
  unfold treePrefixBound
  rw [Finset.sum_range_succ' _ (k + 1), Finset.sum_range_succ' _ (k + 1)]
  simp only [Nat.choose_zero_right, pow_zero, Nat.sub_zero, one_mul]
  rw [Nat.mul_add, Finset.mul_sum, Finset.mul_sum, ← pow_succ',
    Nat.add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  have hsub1 : d + 1 - (s + 1) = d - s := Nat.succ_sub_succ d s
  rw [hsub1, Nat.choose_succ_succ d s]
  by_cases hs : s + 1 ≤ d
  · have hpow : 2 * 2 ^ (d - (s + 1)) = 2 ^ (d - s) := by
      have heq : d - s = (d - (s + 1)) + 1 := by omega
      rw [heq, pow_succ']
    calc 2 * (d.choose (s + 1) * B ^ (s + 1) * 2 ^ (d - (s + 1))) +
            B * (d.choose s * B ^ s * 2 ^ (d - s))
        = d.choose (s + 1) * B ^ (s + 1) * (2 * 2 ^ (d - (s + 1))) +
            d.choose s * (B * B ^ s) * 2 ^ (d - s) := by ring
      _ = (d.choose s + d.choose (s + 1)) * B ^ (s + 1) * 2 ^ (d - s) := by
          rw [hpow, ← pow_succ']; ring
  · have hgt : d < s + 1 := by omega
    rw [Nat.choose_eq_zero_of_lt hgt]
    simp only [zero_mul, mul_zero, zero_add, add_zero]
    rw [show B * (d.choose s * B ^ s * 2 ^ (d - s)) =
      d.choose s * (B * B ^ s) * 2 ^ (d - s) by ring, ← pow_succ']

/-- **`W1961` §4 Eq. line 128 Binomial Tail Bound**:
whenever `1 ≤ B` and `4 * k ≤ D`,
`∑_{t = 0}^k C(D, t) * B ^ t * 2 ^ (D - t) ≤ 4 ^ D * B ^ (D / 4)`. -/
theorem treePrefixBound_le_four_pow_mul_pow {B D k : ℕ} (hB : 1 ≤ B) (hk : 4 * k ≤ D) :
    treePrefixBound B D k ≤ 4 ^ D * B ^ (D / 4) := by
  unfold treePrefixBound
  have hk_div : k ≤ D / 4 := by omega
  have hk_le_D : k + 1 ≤ D + 1 := by omega
  calc ∑ t ∈ Finset.range (k + 1), D.choose t * B ^ t * 2 ^ (D - t)
      ≤ ∑ t ∈ Finset.range (k + 1), D.choose t * B ^ (D / 4) * 2 ^ D := by
          refine Finset.sum_le_sum fun t ht => ?_
          have ht_le : t ≤ D / 4 := by
            have := Finset.mem_range.mp ht; omega
          have hBt : B ^ t ≤ B ^ (D / 4) := Nat.pow_le_pow_right hB ht_le
          have h2t : 2 ^ (D - t) ≤ 2 ^ D := Nat.pow_le_pow_right (by decide) (Nat.sub_le D t)
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hBt) h2t
    _ ≤ ∑ t ∈ Finset.range (D + 1), D.choose t * B ^ (D / 4) * 2 ^ D :=
          Finset.sum_le_sum_of_subset (Finset.range_mono hk_le_D)
    _ = (∑ t ∈ Finset.range (D + 1), D.choose t) * (2 ^ D * B ^ (D / 4)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => by ring
    _ = 2 ^ D * (2 ^ D * B ^ (D / 4)) := by rw [Nat.sum_range_choose]
    _ = 4 ^ D * B ^ (D / 4) := by
          rw [← mul_assoc]
          have h24 : 2 ^ D * 2 ^ D = 4 ^ D := by
            rw [← Nat.mul_pow]
          rw [h24]

/-! ### Exact Prefix & Leaf-Cell Count Theorems (`W1961` §4 line 128 & `check_tree` line 214) -/

/-- Number of unrestricted levels (`ok j r = false ∨ isHelpfulAtWidth ... = true`) for `j` among
`1 ≤ r ≤ d` at depth-`D` base width `R_D`. -/
def unrestrictedPrefixAtWidth (S : Finset ℕ) (B D R_D : ℕ) (ok : ℕ → ℕ → Bool) (j d : ℕ) : ℕ :=
  ((Finset.Icc 1 d).filter
    (fun r => ok j r = false ∨ isHelpfulAtWidth S B D R_D ok j r = true)).card

/-- Total number of unrestricted levels through depth `D` at depth-`D` base width `R_D`. -/
def unrestrictedCountAtWidth (S : Finset ℕ) (B D R_D : ℕ) (ok : ℕ → ℕ → Bool) (j : ℕ) : ℕ :=
  ((Finset.Icc 1 D).filter
    (fun d => ok j d = false ∨ isHelpfulAtWidth S B D R_D ok j d = true)).card

/-- Number of unrestricted levels for `j` among `1 ≤ r ≤ d` in the unit-leaf `B`-ary tree. -/
def unrestrictedPrefix (S : Finset ℕ) (B D : ℕ) (ok : ℕ → ℕ → Bool) (j d : ℕ) : ℕ :=
  ((Finset.Icc 1 d).filter
    (fun r => ok j r = false ∨ isHelpful S B D ok j r = true)).card

/-- Number of unrestricted levels `d ∈ Icc 1 D` where `ok j d = false ∨ isHelpful S B D ok j d = true`
(`free[j]` at depth `D` in `check_tree`). -/
def unrestrictedCount (S : Finset ℕ) (B D : ℕ) (ok : ℕ → ℕ → Bool) (j : ℕ) : ℕ :=
  ((Finset.Icc 1 D).filter
    (fun d => ok j d = false ∨ isHelpful S B D ok j d = true)).card

@[simp]
lemma unrestrictedPrefixAtWidth_eq_count (S : Finset ℕ) (B D R_D : ℕ) (ok : ℕ → ℕ → Bool) (j : ℕ) :
    unrestrictedPrefixAtWidth S B D R_D ok j D = unrestrictedCountAtWidth S B D R_D ok j :=
  rfl

@[simp]
lemma unrestrictedPrefixAtWidth_one (S : Finset ℕ) (B D : ℕ) (ok : ℕ → ℕ → Bool) (j d : ℕ) :
    unrestrictedPrefixAtWidth S B D 1 ok j d = unrestrictedPrefix S B D ok j d := by
  simp [unrestrictedPrefixAtWidth, unrestrictedPrefix]

@[simp]
lemma unrestrictedCountAtWidth_one (S : Finset ℕ) (B D : ℕ) (ok : ℕ → ℕ → Bool) (j : ℕ) :
    unrestrictedCountAtWidth S B D 1 ok j = unrestrictedCount S B D ok j := by
  simp [unrestrictedCountAtWidth, unrestrictedCount]

private lemma unrestrictedPrefixAtWidth_zero
    (S : Finset ℕ) (B D R_D : ℕ) (ok : ℕ → ℕ → Bool) (j : ℕ) :
    unrestrictedPrefixAtWidth S B D R_D ok j 0 = 0 := by
  unfold unrestrictedPrefixAtWidth
  have hempty : (Finset.Icc 1 0 : Finset ℕ) = ∅ := by
    ext r; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  rw [hempty, Finset.filter_empty, Finset.card_empty]

private lemma unrestrictedPrefixAtWidth_succ
    (S : Finset ℕ) (B D R_D : ℕ) (ok : ℕ → ℕ → Bool) (j d : ℕ) :
    unrestrictedPrefixAtWidth S B D R_D ok j (d + 1) =
      unrestrictedPrefixAtWidth S B D R_D ok j d +
        if ok j (d + 1) = false ∨ isHelpfulAtWidth S B D R_D ok j (d + 1) = true then 1 else 0 := by
  unfold unrestrictedPrefixAtWidth
  have hIcc : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotMem : d + 1 ∉ Finset.Icc 1 d := by
    simp only [Finset.mem_Icc]; omega
  rw [hIcc, Finset.filter_insert]
  split_ifs
  · rw [Finset.card_insert_of_notMem (fun hm => hnotMem (Finset.mem_filter.mp hm).1)]
  · omega

/-- **Master Inductive Cell-Count Theorem (`W1961` §4 line 128 & `check_tree` line 214)**:
for any base width `R_D ≥ 1`, any `B ≥ 2`, any `S ⊆ Finset.range (B ^ D * R_D)`, any
`ok : ℕ → ℕ → Bool`, every intermediate depth `d ≤ D`, and every budget `k : ℕ`, the number of
occupied depth-`d` cells `{j / (B ^ (D - d) * R_D) : j ∈ S ∧ unrestrictedPrefix ≤ k}` is at most
`treePrefixBound B d k = ∑_{t = 0}^k C(d, t) * B ^ t * 2 ^ (d - t)`. -/
theorem occupiedCells_card_le_treePrefixBound_atWidth
    (S : Finset ℕ) {B D R_D : ℕ} (hB : 2 ≤ B) (_hR : 1 ≤ R_D)
    (hS : S ⊆ Finset.range (B ^ D * R_D))
    (ok : ℕ → ℕ → Bool) :
    ∀ d ≤ D, ∀ k : ℕ,
      ((S.filter (fun j => unrestrictedPrefixAtWidth S B D R_D ok j d ≤ k)).image
        (fun j => j / childWidthAt B D R_D d)).card ≤ treePrefixBound B d k := by
  have hB0 : 0 < B := by omega
  intro d
  induction d with
  | zero =>
    intro _ k
    rw [treePrefixBound_zero]
    have hsub : ((S.filter (fun j => unrestrictedPrefixAtWidth S B D R_D ok j 0 ≤ k)).image
        (fun j => j / childWidthAt B D R_D 0)) ⊆ ({0} : Finset ℕ) := by
      intro q hq
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
      have hj_S : j ∈ S := (Finset.mem_filter.mp hj).1
      have hj_lt : j < B ^ D * R_D := Finset.mem_range.mp (hS hj_S)
      simp only [childWidthAt, Nat.sub_zero, Finset.mem_singleton]
      exact Nat.div_eq_zero_iff.mpr (Or.inr hj_lt)
    exact le_trans (Finset.card_le_card hsub) (by simp)
  | succ d ih =>
    intro hd1 k
    have hd_lt : d < D := by omega
    have hd_le : d ≤ D := by omega
    let R_next := childWidthAt B D R_D (d + 1)
    let R_curr := childWidthAt B D R_D d
    have hR_eq : R_curr = B * R_next := by
      dsimp only [R_curr, R_next]
      rw [childWidthAt_pred_eq_parentWidthAt hd_lt]
      rfl
    let L := fun m k' =>
      (S.filter (fun j => unrestrictedPrefixAtWidth S B D R_D ok j m ≤ k')).image
        (fun j => j / childWidthAt B D R_D m)
    let Fix := fun P =>
      (S.filter (fun j =>
        j / (B * R_next) = P ∧
          ok j (d + 1) = true ∧
          isHelpfulAtWidth S B D R_D ok j (d + 1) = false)).image
        (fun j => j / R_next)
    cases k with
    | zero =>
      have hsub : L (d + 1) 0 ⊆ (L d 0).biUnion Fix := by
        intro q hq
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨hj_S, hj_cnt⟩ := Finset.mem_filter.mp hj
        rw [unrestrictedPrefixAtWidth_succ] at hj_cnt
        have hnot_unr :
            ¬ (ok j (d + 1) = false ∨ isHelpfulAtWidth S B D R_D ok j (d + 1) = true) := by
          intro hunr
          rw [if_pos hunr] at hj_cnt
          omega
        rw [if_neg hnot_unr, Nat.add_zero] at hj_cnt
        push Not at hnot_unr
        have hok_true : ok j (d + 1) = true := by
          cases h1 : ok j (d + 1) with
          | true => rfl
          | false => exact absurd h1 hnot_unr.1
        have hunh_false : isHelpfulAtWidth S B D R_D ok j (d + 1) = false := by
          cases h2 : isHelpfulAtWidth S B D R_D ok j (d + 1) with
          | false => rfl
          | true => exact absurd h2 hnot_unr.2
        refine Finset.mem_biUnion.mpr ⟨j / R_curr, ?_, ?_⟩
        · exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj_S, hj_cnt⟩, rfl⟩
        · refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj_S, ?_, hok_true, hunh_false⟩, rfl⟩
          rw [← hR_eq]
      calc (L (d + 1) 0).card
          ≤ ((L d 0).biUnion Fix).card := Finset.card_le_card hsub
        _ ≤ ∑ P ∈ L d 0, (Fix P).card := Finset.card_biUnion_le
        _ ≤ ∑ _P ∈ L d 0, 2 :=
            Finset.sum_le_sum fun P _ =>
              two_child_quotient_card_le_two_atWidth S B D R_D ok P (d + 1)
        _ = 2 * (L d 0).card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ 2 * treePrefixBound B d 0 := Nat.mul_le_mul_left 2 (ih hd_le 0)
        _ = treePrefixBound B (d + 1) 0 := (treePrefixBound_succ_zero B d).symm
    | succ k =>
      let AllChild := fun P => (Finset.range B).image (fun r => B * P + r)
      have hsub : L (d + 1) (k + 1) ⊆
          ((L d (k + 1)).biUnion Fix) ∪ ((L d k).biUnion AllChild) := by
        intro q hq
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨hj_S, hj_cnt⟩ := Finset.mem_filter.mp hj
        rw [unrestrictedPrefixAtWidth_succ] at hj_cnt
        by_cases hunr :
            ok j (d + 1) = false ∨ isHelpfulAtWidth S B D R_D ok j (d + 1) = true
        · rw [if_pos hunr] at hj_cnt
          have hj_le_k : unrestrictedPrefixAtWidth S B D R_D ok j d ≤ k := by omega
          refine Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨j / R_curr, ?_, ?_⟩))
          · exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj_S, hj_le_k⟩, rfl⟩
          · refine Finset.mem_image.mpr ⟨(j / R_next) % B,
              Finset.mem_range.mpr (Nat.mod_lt _ hB0), ?_⟩
            have hdecomp := div_child_eq_mul_parent_add_mod (j := j) (R := R_next) hB0
            rw [← hR_eq] at hdecomp
            exact hdecomp.symm
        · rw [if_neg hunr, Nat.add_zero] at hj_cnt
          push Not at hunr
          have hok_true : ok j (d + 1) = true := by
            cases h1 : ok j (d + 1) with
            | true => rfl
            | false => exact absurd h1 hunr.1
          have hunh_false : isHelpfulAtWidth S B D R_D ok j (d + 1) = false := by
            cases h2 : isHelpfulAtWidth S B D R_D ok j (d + 1) with
            | false => rfl
            | true => exact absurd h2 hunr.2
          refine Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨j / R_curr, ?_, ?_⟩))
          · exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj_S, hj_cnt⟩, rfl⟩
          · refine Finset.mem_image.mpr
              ⟨j, Finset.mem_filter.mpr ⟨hj_S, ?_, hok_true, hunh_false⟩, rfl⟩
            rw [← hR_eq]
      have hcard1 : ((L d (k + 1)).biUnion Fix).card ≤ 2 * (L d (k + 1)).card := by
        calc ((L d (k + 1)).biUnion Fix).card
            ≤ ∑ P ∈ L d (k + 1), (Fix P).card := Finset.card_biUnion_le
          _ ≤ ∑ _P ∈ L d (k + 1), 2 :=
              Finset.sum_le_sum fun P _ =>
                two_child_quotient_card_le_two_atWidth S B D R_D ok P (d + 1)
          _ = 2 * (L d (k + 1)).card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      have hcard2 : ((L d k).biUnion AllChild).card ≤ B * (L d k).card := by
        calc ((L d k).biUnion AllChild).card
            ≤ ∑ P ∈ L d k, (AllChild P).card := Finset.card_biUnion_le
          _ ≤ ∑ _P ∈ L d k, B := by
              refine Finset.sum_le_sum fun P _ => ?_
              calc ((Finset.range B).image (fun r => B * P + r)).card
                  ≤ (Finset.range B).card := Finset.card_image_le
                _ = B := Finset.card_range B
          _ = B * (L d k).card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      calc (L (d + 1) (k + 1)).card
          ≤ (((L d (k + 1)).biUnion Fix) ∪ ((L d k).biUnion AllChild)).card :=
            Finset.card_le_card hsub
        _ ≤ ((L d (k + 1)).biUnion Fix).card + ((L d k).biUnion AllChild).card :=
            Finset.card_union_le _ _
        _ ≤ 2 * (L d (k + 1)).card + B * (L d k).card := Nat.add_le_add hcard1 hcard2
        _ ≤ 2 * treePrefixBound B d (k + 1) + B * treePrefixBound B d k :=
            Nat.add_le_add
              (Nat.mul_le_mul_left 2 (ih hd_le (k + 1)))
              (Nat.mul_le_mul_left B (ih hd_le k))
        _ = treePrefixBound B (d + 1) (k + 1) := treePrefixBound_succ_succ B d k

/-- Intermediate-depth cell count bound matching `check_tree` line 214 at every `d ≤ D`. -/
theorem prefix_cells_card_le_treePrefixBound
    (S : Finset ℕ) {B D : ℕ} (hB : 2 ≤ B)
    (hS : S ⊆ Finset.range (B ^ D))
    (ok : ℕ → ℕ → Bool) {d : ℕ} (hd : d ≤ D) (k : ℕ) :
    ((S.filter (fun j => unrestrictedPrefix S B D ok j d ≤ k)).image
      (fun j => j / childWidth B D d)).card ≤
      ∑ t ∈ Finset.range (k + 1), Nat.choose d t * B ^ t * 2 ^ (d - t) := by
  have hS1 : S ⊆ Finset.range (B ^ D * 1) := by simpa only [mul_one] using hS
  have h := occupiedCells_card_le_treePrefixBound_atWidth S hB le_rfl hS1 ok d hd k
  simpa only [unrestrictedPrefixAtWidth_one, childWidthAt_one, treePrefixBound] using h

/-- **Exact Leaf-Cell Prefix Count Theorem (`W1961` §4 line 128 & `check_tree` line 214)**:
for **every** `S ⊆ Finset.range (B ^ D)` (`B ≥ 2`), **every** `ok : ℕ → ℕ → Bool`, and **every**
`k : ℕ` (in particular `k ≤ D`),
`#{j ∈ S : unrestrictedCount S B D ok j ≤ k} ≤ ∑_{t = 0}^k C(D, t) * B ^ t * 2 ^ (D - t)`. -/
theorem unrestrictedCount_filter_card_le_sum
    (S : Finset ℕ) {B D : ℕ} (hB : 2 ≤ B)
    (hS : S ⊆ Finset.range (B ^ D))
    (ok : ℕ → ℕ → Bool) (k : ℕ) :
    (S.filter (fun j => unrestrictedCount S B D ok j ≤ k)).card ≤
      ∑ t ∈ Finset.range (k + 1), Nat.choose D t * B ^ t * 2 ^ (D - t) := by
  have h := prefix_cells_card_le_treePrefixBound S hB hS ok (le_refl D) k
  have hcw : childWidth B D D = 1 := by simp [childWidth]
  have himg : (S.filter (fun j => unrestrictedPrefix S B D ok j D ≤ k)).image
      (fun j => j / childWidth B D D) =
      S.filter (fun j => unrestrictedCount S B D ok j ≤ k) := by
    rw [hcw]
    simp only [Nat.div_one, Finset.image_id']
    rfl
  rwa [himg] at h

/-- **Subset- & Predicate-Free `4 ^ D * B ^ (D / 4)` Leaf Bound (`W1961` §4 line 128)**:
whenever `2 ≤ B`, `S ⊆ Finset.range (B ^ D)`, and `4 * k ≤ D`,
`(S.filter (fun j => unrestrictedCount S B D ok j ≤ k)).card ≤ 4 ^ D * B ^ (D / 4)`,
completely independent of `S` and `ok`. -/
theorem unrestrictedCount_filter_card_le_four_pow_mul_pow
    (S : Finset ℕ) {B D k : ℕ} (hB : 2 ≤ B)
    (hS : S ⊆ Finset.range (B ^ D))
    (ok : ℕ → ℕ → Bool) (hk : 4 * k ≤ D) :
    (S.filter (fun j => unrestrictedCount S B D ok j ≤ k)).card ≤
      4 ^ D * B ^ (D / 4) :=
  le_trans
    (unrestrictedCount_filter_card_le_sum S hB hS ok k)
    (treePrefixBound_le_four_pow_mul_pow (by omega) hk)

/-! ### Subset-Free Cauchy–Schwarz Endpoint Bound (`W1961` §4 Eq. (6)) & `B = 2 ^ 16` Contraction -/

/-- General finite Cauchy–Schwarz inequality on `ℝ`:
`(∑ q ∈ C, f q) ^ 2 ≤ C.card * ∑ q ∈ C, (f q) ^ 2`. -/
lemma sq_sum_le_card_mul_sum_sq {α : Type*} (C : Finset α) (f : α → ℝ) :
    (∑ q ∈ C, f q) ^ 2 ≤ (C.card : ℝ) * ∑ q ∈ C, (f q) ^ 2 := by
  have hnonneg : (0 : ℝ) ≤ ∑ x ∈ C, ∑ y ∈ C, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have hinner : ∀ x ∈ C, ∑ y ∈ C, (f x - f y) ^ 2 =
      (C.card : ℝ) * (f x) ^ 2 - 2 * f x * (∑ y ∈ C, f y) + ∑ y ∈ C, (f y) ^ 2 := by
    intro x _
    have hsub : ∀ y : α, (f x - f y) ^ 2 = (f x) ^ 2 - 2 * f x * f y + (f y) ^ 2 :=
      fun _ => by ring
    simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, ← Finset.mul_sum, nsmul_eq_mul]
  have hexpand : ∑ x ∈ C, ∑ y ∈ C, (f x - f y) ^ 2 =
      2 * ((C.card : ℝ) * (∑ x ∈ C, (f x) ^ 2) - (∑ x ∈ C, f x) ^ 2) := by
    rw [Finset.sum_congr rfl hinner]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, ← Finset.sum_mul, ← Finset.mul_sum, nsmul_eq_mul]
    ring
  linarith

/-- Active index count `n_Q = #{a ∈ A : a / R_D = Q}` in depth-`D` cell `Q` of width `R_D`
(`W1961` §4 line 131). -/
def activeCellCount (A : Finset ℕ) (R_D Q : ℕ) : ℕ :=
  (A.filter (fun a => a / R_D = Q)).card

/-- **Subset-Free Cauchy–Schwarz Endpoint Bound for Depth-`D` Cells of General Width `R_D ≥ 1`
(`W1961` §4 Eq. (6))**:
for any active set `A ⊆ Finset.range (B ^ D * R_D)` (`B ≥ 2`), **every** subset `S ⊆ A`, **every**
`ok : ℕ → ℕ → Bool`, and `4 * k ≤ D`,
`((S.filter (fun j => unrestrictedCountAtWidth S B D R_D ok j ≤ k)).card : ℝ) ^ 2
  ≤ (4 ^ D * B ^ (D / 4) : ℝ) * ∑ Q ∈ Finset.range (B ^ D), (activeCellCount A R_D Q : ℝ) ^ 2`,
where the right-hand side is **completely independent of `S` and `ok`**. -/
theorem subset_free_cauchy_schwarz_cells
    (A S : Finset ℕ) {B D R_D k : ℕ} (hB : 2 ≤ B) (hR : 1 ≤ R_D)
    (hA : A ⊆ Finset.range (B ^ D * R_D)) (hSA : S ⊆ A)
    (ok : ℕ → ℕ → Bool) (hk : 4 * k ≤ D) :
    ((S.filter (fun j => unrestrictedCountAtWidth S B D R_D ok j ≤ k)).card : ℝ) ^ 2 ≤
      ((4 ^ D * B ^ (D / 4) : ℕ) : ℝ) *
        ∑ Q ∈ Finset.range (B ^ D), (activeCellCount A R_D Q : ℝ) ^ 2 := by
  have hS : S ⊆ Finset.range (B ^ D * R_D) := Finset.Subset.trans hSA hA
  let Bad := S.filter (fun j => unrestrictedCountAtWidth S B D R_D ok j ≤ k)
  let Cells := Bad.image (fun j => j / R_D)
  have hcwD : childWidthAt B D R_D D = R_D := by simp [childWidthAt]
  have hCells_card : Cells.card ≤ 4 ^ D * B ^ (D / 4) := by
    have h1 := occupiedCells_card_le_treePrefixBound_atWidth S hB hR hS ok D (le_refl D) k
    rw [hcwD] at h1
    change Cells.card ≤ treePrefixBound B D k at h1
    exact le_trans h1 (treePrefixBound_le_four_pow_mul_pow (by omega) hk)
  have hCells_sub : Cells ⊆ Finset.range (B ^ D) := by
    intro Q hQ
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hQ
    have hj_lt : j < B ^ D * R_D := Finset.mem_range.mp (hS (Finset.mem_filter.mp hj).1)
    exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj_lt))
  have hBad_le_sum : Bad.card ≤ ∑ Q ∈ Cells, activeCellCount A R_D Q := by
    have hpart : Bad.card = ∑ Q ∈ Cells, (Bad.filter (fun j => j / R_D = Q)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext j
        simp only [Cells, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        constructor
        · intro hj; exact ⟨j / R_D, ⟨j, hj, rfl⟩, hj, rfl⟩
        · rintro ⟨_, _, hj, _⟩; exact hj
      · intro Q₁ _ Q₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
        rintro j ⟨_, rfl⟩ ⟨_, h2⟩
        exact hne h2
    rw [hpart]
    refine Finset.sum_le_sum fun Q _ => Finset.card_le_card ?_
    intro j hj
    obtain ⟨hj_Bad, hj_Q⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hSA (Finset.mem_filter.mp hj_Bad).1, hj_Q⟩
  have hBad_le_R : (Bad.card : ℝ) ≤ ∑ Q ∈ Cells, (activeCellCount A R_D Q : ℝ) := by
    exact_mod_cast hBad_le_sum
  have hBad_nonneg : (0 : ℝ) ≤ (Bad.card : ℝ) := Nat.cast_nonneg _
  calc (Bad.card : ℝ) ^ 2
      ≤ (∑ Q ∈ Cells, (activeCellCount A R_D Q : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hBad_nonneg hBad_le_R 2
    _ ≤ (Cells.card : ℝ) * ∑ Q ∈ Cells, (activeCellCount A R_D Q : ℝ) ^ 2 :=
        sq_sum_le_card_mul_sum_sq Cells (fun Q => (activeCellCount A R_D Q : ℝ))
    _ ≤ ((4 ^ D * B ^ (D / 4) : ℕ) : ℝ) *
          ∑ Q ∈ Finset.range (B ^ D), (activeCellCount A R_D Q : ℝ) ^ 2 := by
        refine mul_le_mul
          (by exact_mod_cast hCells_card)
          (Finset.sum_le_sum_of_subset_of_nonneg hCells_sub fun _ _ _ => sq_nonneg _)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Nat.cast_nonneg _)

/-- **Subset-Free Cauchy–Schwarz Endpoint Bound on Unit Leaves (`R_D = 1`)**:
for any active set `A ⊆ Finset.range (B ^ D)` (`B ≥ 2`), any subset `S ⊆ A`, any
`ok : ℕ → ℕ → Bool`, and `4 * k ≤ D`,
`((S.filter (fun j => unrestrictedCount S B D ok j ≤ k)).card : ℝ) ^ 2
  ≤ (4 ^ D * B ^ (D / 4) : ℝ) * ∑ q ∈ Finset.range (B ^ D), (if q ∈ A then 1 else 0 : ℝ) ^ 2`. -/
theorem subset_free_cauchy_schwarz_leaves
    (A S : Finset ℕ) {B D k : ℕ} (hB : 2 ≤ B)
    (hA : A ⊆ Finset.range (B ^ D)) (hSA : S ⊆ A)
    (ok : ℕ → ℕ → Bool) (hk : 4 * k ≤ D) :
    ((S.filter (fun j => unrestrictedCount S B D ok j ≤ k)).card : ℝ) ^ 2 ≤
      ((4 ^ D * B ^ (D / 4) : ℕ) : ℝ) *
        ∑ q ∈ Finset.range (B ^ D), (if q ∈ A then (1 : ℝ) else 0) ^ 2 := by
  have hA1 : A ⊆ Finset.range (B ^ D * 1) := by simpa only [mul_one] using hA
  have hcs := subset_free_cauchy_schwarz_cells A S hB le_rfl hA1 hSA ok hk
  simp only [unrestrictedCountAtWidth_one] at hcs
  refine le_trans hcs (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold activeCellCount
  simp only [Nat.div_one]
  by_cases hq : q ∈ A
  · have hfilt : A.filter (fun a => a = q) = {q} := by
      ext a; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hq, h⟩⟩
    rw [if_pos hq, hfilt, Finset.card_singleton, Nat.cast_one]
  · have hfilt : A.filter (fun a => a = q) = ∅ := by
      ext a; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨ha, rfl⟩; exact hq ha
    rw [if_neg hq, hfilt, Finset.card_empty, Nat.cast_zero]

/-- Exact integer-power inequality at `B = 2 ^ 16` for all `D : ℕ`:
`4 ^ D * (2 ^ 16) ^ (D / 4) * 4 ^ D ≤ (2 ^ 8) ^ D`. -/
theorem two_pow_16_contraction_nat_le (D : ℕ) :
    4 ^ D * (2 ^ 16) ^ (D / 4) * 4 ^ D ≤ (2 ^ 8) ^ D := by
  have h4 : 4 ^ D = 2 ^ (2 * D) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_mul]
  have h16 : (2 ^ 16) ^ (D / 4) = 2 ^ (16 * (D / 4)) := by rw [← Nat.pow_mul]
  have h8 : (2 ^ 8) ^ D = 2 ^ (8 * D) := by rw [← Nat.pow_mul]
  rw [h4, h16, h8, ← Nat.pow_add, ← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Exact integer-power identity at `B = 2 ^ 16` for even depth `D = 2 * m`:
`4 ^ (2 * m) * (2 ^ 16) ^ ((2 * m) / 4) * 4 ^ (2 * m) ≤ (2 ^ 16) ^ m`, with equality when `2 ∣ m`
(`D = 4 * r`). -/
theorem two_pow_16_even_depth_le (m : ℕ) :
    4 ^ (2 * m) * (2 ^ 16) ^ ((2 * m) / 4) * 4 ^ (2 * m) ≤ (2 ^ 16) ^ m := by
  calc 4 ^ (2 * m) * (2 ^ 16) ^ ((2 * m) / 4) * 4 ^ (2 * m)
      ≤ (2 ^ 8) ^ (2 * m) := two_pow_16_contraction_nat_le (2 * m)
    _ = (2 ^ 16) ^ m := by rw [← Nat.pow_mul, ← Nat.pow_mul]; congr 1; omega

/-- Exact integer-power identity at `B = 2 ^ 16` for `D = 4 * r` (`2 * B ^ (-1 / 8) = 1 / 2`):
`4 ^ (4 * r) * (2 ^ 16) ^ ((4 * r) / 4) * 4 ^ (4 * r) = (2 ^ 16) ^ (2 * r)`. -/
theorem two_pow_16_four_mul_depth_eq (r : ℕ) :
    4 ^ (4 * r) * (2 ^ 16) ^ ((4 * r) / 4) * 4 ^ (4 * r) = (2 ^ 16) ^ (2 * r) := by
  have hdiv : (4 * r) / 4 = r := Nat.mul_div_right r (by decide)
  have h4 : 4 ^ (4 * r) = 2 ^ (8 * r) := by
    rw [show 4 ^ (4 * r) = (2 ^ 2) ^ (4 * r) from rfl, ← Nat.pow_mul]
    congr 1
    omega
  have h16L : (2 ^ 16) ^ r = 2 ^ (16 * r) := by rw [← Nat.pow_mul]
  have h16R : (2 ^ 16) ^ (2 * r) = 2 ^ (32 * r) := by
    rw [← Nat.pow_mul]
    congr 1
    omega
  rw [hdiv, h4, h16L, h16R, ← Nat.pow_add, ← Nat.pow_add]
  congr 1
  omega

/-- **`W1961` §4 line 146 Contraction Base `(2 * B ^ (-1 / 8)) ^ D = (1 / 2) ^ D` at `B = 2 ^ 16`**:
for every depth `D : ℕ`,
`Real.sqrt ((4 ^ D * (2 ^ 16) ^ (D / 4)) / Real.sqrt ((2 ^ 16) ^ D)) ≤ (1 / 2) ^ D`. -/
theorem sqrt_contraction_base_2_pow_16_le (D : ℕ) :
    Real.sqrt
      (((4 : ℝ) ^ D * ((2 ^ 16 : ℕ) : ℝ) ^ (D / 4)) /
        Real.sqrt ((((2 ^ 16 : ℕ) : ℝ)) ^ D)) ≤ (1 / 2 : ℝ) ^ D := by
  have hsqrt_denom : Real.sqrt ((((2 ^ 16 : ℕ) : ℝ)) ^ D) = ((2 ^ 8 : ℕ) : ℝ) ^ D := by
    have hsq : (((2 ^ 8 : ℕ) : ℝ) ^ D) ^ 2 = (((2 ^ 16 : ℕ) : ℝ)) ^ D := by
      rw [← pow_mul, Nat.mul_comm D 2, pow_mul]
      norm_num
    rw [← hsq]
    exact Real.sqrt_sq (pow_nonneg (by norm_num) D)
  rw [hsqrt_denom]
  have hnat := two_pow_16_contraction_nat_le D
  have hcast : (4 : ℝ) ^ D * ((2 ^ 16 : ℕ) : ℝ) ^ (D / 4) * (4 : ℝ) ^ D ≤
      ((2 ^ 8 : ℕ) : ℝ) ^ D := by
    exact_mod_cast hnat
  have h28_pos : (0 : ℝ) < ((2 ^ 8 : ℕ) : ℝ) ^ D := pow_pos (by norm_num) D
  have h4_pos : (0 : ℝ) < (4 : ℝ) ^ D := pow_pos (by norm_num) D
  have hquot : ((4 : ℝ) ^ D * ((2 ^ 16 : ℕ) : ℝ) ^ (D / 4)) / ((2 ^ 8 : ℕ) : ℝ) ^ D ≤
      ((1 / 2 : ℝ) ^ D) ^ 2 := by
    have hrhs : ((1 / 2 : ℝ) ^ D) ^ 2 = 1 / (4 : ℝ) ^ D := by
      rw [← pow_mul, Nat.mul_comm D 2, pow_mul,
        show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num, one_div_pow]
    rw [hrhs, div_le_div_iff₀ h28_pos h4_pos, one_mul]
    exact hcast
  calc Real.sqrt (((4 : ℝ) ^ D * ((2 ^ 16 : ℕ) : ℝ) ^ (D / 4)) / ((2 ^ 8 : ℕ) : ℝ) ^ D)
      ≤ Real.sqrt (((1 / 2 : ℝ) ^ D) ^ 2) := Real.sqrt_le_sqrt hquot
    _ = (1 / 2 : ℝ) ^ D := Real.sqrt_sq (pow_nonneg (by norm_num) D)

/-- Exact equality `= (1 / 2) ^ D` at `B = 2 ^ 16` whenever `4 ∣ D`. -/
theorem sqrt_contraction_base_2_pow_16_eq_of_four_dvd {D : ℕ} (hD : 4 ∣ D) :
    Real.sqrt
      (((4 : ℝ) ^ D * ((2 ^ 16 : ℕ) : ℝ) ^ (D / 4)) /
        Real.sqrt ((((2 ^ 16 : ℕ) : ℝ)) ^ D)) = (1 / 2 : ℝ) ^ D := by
  obtain ⟨r, rfl⟩ := hD
  have hsqrt_denom : Real.sqrt ((((2 ^ 16 : ℕ) : ℝ)) ^ (4 * r)) =
      ((2 ^ 8 : ℕ) : ℝ) ^ (4 * r) := by
    have hsq : (((2 ^ 8 : ℕ) : ℝ) ^ (4 * r)) ^ 2 = (((2 ^ 16 : ℕ) : ℝ)) ^ (4 * r) := by
      rw [← pow_mul, Nat.mul_comm (4 * r) 2, pow_mul]
      norm_num
    rw [← hsq]
    exact Real.sqrt_sq (pow_nonneg (by norm_num) (4 * r))
  rw [hsqrt_denom]
  have hnat : 4 ^ (4 * r) * (2 ^ 16) ^ ((4 * r) / 4) * 4 ^ (4 * r) = (2 ^ 8) ^ (4 * r) := by
    rw [two_pow_16_four_mul_depth_eq r, ← Nat.pow_mul, ← Nat.pow_mul]
    congr 1
    omega
  have hcast : (4 : ℝ) ^ (4 * r) * ((2 ^ 16 : ℕ) : ℝ) ^ ((4 * r) / 4) * (4 : ℝ) ^ (4 * r) =
      ((2 ^ 8 : ℕ) : ℝ) ^ (4 * r) := by
    exact_mod_cast hnat
  have h28_ne : (((2 ^ 8 : ℕ) : ℝ) ^ (4 * r)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h4_ne : ((4 : ℝ) ^ (4 * r)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hquot : ((4 : ℝ) ^ (4 * r) * ((2 ^ 16 : ℕ) : ℝ) ^ ((4 * r) / 4)) /
      ((2 ^ 8 : ℕ) : ℝ) ^ (4 * r) = ((1 / 2 : ℝ) ^ (4 * r)) ^ 2 := by
    have hrhs : ((1 / 2 : ℝ) ^ (4 * r)) ^ 2 = 1 / (4 : ℝ) ^ (4 * r) := by
      rw [← pow_mul, Nat.mul_comm (4 * r) 2, pow_mul,
        show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num, one_div_pow]
    rw [hrhs, div_eq_div_iff h28_ne h4_ne, one_mul]
    exact hcast
  rw [hquot]
  exact Real.sqrt_sq (pow_nonneg (by norm_num) (4 * r))

/-! ## §2. Lyapunov Conditional Scale-Contraction (`W1961` Eq. (3)) & Increasing-Width Spacing -/

/-- The `W1961` §2 Eq. (3) Lyapunov functional `V_u(U) = U + ξ * U ^ 2 / √(1 + u)`. -/
noncomputable def lyapunovV (ξ : ℝ) (u : ℕ) (U : ℝ) : ℝ :=
  U + ξ * U ^ 2 / Real.sqrt (1 + (u : ℝ))

theorem lyapunovV_nonneg {ξ : ℝ} (hξ : 0 ≤ ξ) (u : ℕ) {U : ℝ} (hU : 0 ≤ U) :
    0 ≤ lyapunovV ξ u U := by
  unfold lyapunovV
  have hden : 0 < Real.sqrt (1 + (u : ℝ)) :=
    Real.sqrt_pos.mpr (by positivity)
  exact add_nonneg hU (div_nonneg (mul_nonneg hξ (sq_nonneg U)) hden.le)

/-- **Quantifier-Verified Lyapunov Conditional Scale-Contraction (`W1961` §2 Eq. (3), lines 60–83)**.
Given system constants `C₁, C₂, C₃ > 0` and window multiplier `A ≥ 1`, for **every** target
contraction factor `δ > 0`, there exist `ξ > 0`, `η > 0`, `M > 0` (chosen first!) and burn-in
spacing `K₁ ≥ 1` (chosen after `ξ, η, M`) such that for **every** `l, R : ℕ` with
`R ≥ K₁ * (l + 1)` and **every** nonnegative state `U_l ≥ 0`,
`C₁ * η * U_l + C₂ * (U_l ^ 2 + √(A * R) * U_l) / (M * √R)
   + C₃ * ξ * (U_l ^ 2 + √(A * R) * U_l) / √R ≤ δ * lyapunovV ξ l U_l`. -/
theorem lyapunov_conditional_contraction
    {C₁ C₂ C₃ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃)
    {A : ℕ} (hA : 1 ≤ A)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ξ η M : ℝ) (K₁ : ℕ),
      0 < ξ ∧ 0 < η ∧ 0 < M ∧ 1 ≤ K₁ ∧
      ∀ (l R : ℕ), K₁ * (l + 1) ≤ R →
        ∀ (U_l : ℝ), 0 ≤ U_l →
          C₁ * η * U_l +
            C₂ * (U_l ^ 2 + Real.sqrt ((A * R : ℕ) : ℝ) * U_l) / (M * Real.sqrt (R : ℝ)) +
            C₃ * ξ * (U_l ^ 2 + Real.sqrt ((A * R : ℕ) : ℝ) * U_l) / Real.sqrt (R : ℝ) ≤
              δ * lyapunovV ξ l U_l := by
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
  have hsqrtA_pos : 0 < Real.sqrt (A : ℝ) := Real.sqrt_pos.mpr hA_pos
  let ξ : ℝ := δ / (3 * C₃ * Real.sqrt (A : ℝ))
  let η : ℝ := δ / (3 * C₁)
  let M : ℝ := (3 * C₂ * Real.sqrt (A : ℝ)) / δ
  have hξ_pos : 0 < ξ := by positivity
  have hη_pos : 0 < η := by positivity
  have hM_pos : 0 < M := by positivity
  let qcoef : ℝ := C₂ / M + C₃ * ξ
  have hqcoef_pos : 0 < qcoef := by positivity
  obtain ⟨K₁, hK₁_gt⟩ := exists_nat_gt (max (1 : ℝ) ((qcoef / (δ * ξ)) ^ 2))
  have hK₁_ge1_R : (1 : ℝ) < (K₁ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK₁_gt
  have hK₁_ge1 : 1 ≤ K₁ := by
    have : 0 < K₁ := by exact_mod_cast (lt_trans zero_lt_one hK₁_ge1_R)
    omega
  have hK₁_sq : (qcoef / (δ * ξ)) ^ 2 ≤ (K₁ : ℝ) :=
    le_of_lt (lt_of_le_of_lt (le_max_right _ _) hK₁_gt)
  have hsqrtK₁ : qcoef / (δ * ξ) ≤ Real.sqrt (K₁ : ℝ) := by
    have hpos_ratio : 0 ≤ qcoef / (δ * ξ) := by positivity
    rw [← Real.sqrt_sq hpos_ratio]
    exact Real.sqrt_le_sqrt hK₁_sq
  refine ⟨ξ, η, M, K₁, hξ_pos, hη_pos, hM_pos, hK₁_ge1, ?_⟩
  intro l R hR U_l hU
  have hR_pos_N : 0 < R := by
    have : 0 < K₁ * (l + 1) := Nat.mul_pos (by omega) (Nat.succ_pos l)
    omega
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_pos_N
  have hsqrtR_pos : 0 < Real.sqrt (R : ℝ) := Real.sqrt_pos.mpr hR_pos
  have hl1_pos : (0 : ℝ) < 1 + (l : ℝ) := by positivity
  have hsqrtl_pos : 0 < Real.sqrt (1 + (l : ℝ)) := Real.sqrt_pos.mpr hl1_pos
  have hsqrtAR : Real.sqrt ((A * R : ℕ) : ℝ) = Real.sqrt (A : ℝ) * Real.sqrt (R : ℝ) := by
    rw [Nat.cast_mul, Real.sqrt_mul hA_pos.le (R : ℝ)]
  -- Decompose LHS into linear * U_l + qcoef * (U_l ^ 2 / √R)
  have hLHS_eq :
      C₁ * η * U_l +
        C₂ * (U_l ^ 2 + Real.sqrt ((A * R : ℕ) : ℝ) * U_l) / (M * Real.sqrt (R : ℝ)) +
        C₃ * ξ * (U_l ^ 2 + Real.sqrt ((A * R : ℕ) : ℝ) * U_l) / Real.sqrt (R : ℝ) =
      (C₁ * η + (C₂ * Real.sqrt (A : ℝ)) / M + C₃ * ξ * Real.sqrt (A : ℝ)) * U_l +
        qcoef * (U_l ^ 2 / Real.sqrt (R : ℝ)) := by
    rw [hsqrtAR]
    dsimp only [qcoef]
    have hM_ne : M ≠ 0 := hM_pos.ne'
    have hsR_ne : Real.sqrt (R : ℝ) ≠ 0 := hsqrtR_pos.ne'
    field_simp
    ring
  -- Linear coefficient equals δ exactly
  have hlin_eq :
      C₁ * η + (C₂ * Real.sqrt (A : ℝ)) / M + C₃ * ξ * Real.sqrt (A : ℝ) = δ := by
    dsimp only [ξ, η, M]
    have hC₁_ne : C₁ ≠ 0 := hC₁.ne'
    have hC₂_ne : C₂ ≠ 0 := hC₂.ne'
    have hC₃_ne : C₃ ≠ 0 := hC₃.ne'
    have hsA_ne : Real.sqrt (A : ℝ) ≠ 0 := hsqrtA_pos.ne'
    have hδ_ne : δ ≠ 0 := hδ.ne'
    field_simp
    ring
  -- Quadratic coefficient contracts against δ * ξ / √(1 + l)
  have hR_ge_R : (K₁ : ℝ) * (1 + (l : ℝ)) ≤ (R : ℝ) := by
    have hcast : ((K₁ * (l + 1) : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    push_cast at hcast
    linarith
  have hsqrtR_ge : Real.sqrt (K₁ : ℝ) * Real.sqrt (1 + (l : ℝ)) ≤ Real.sqrt (R : ℝ) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg K₁)]
    exact Real.sqrt_le_sqrt hR_ge_R
  have hqcoef_le : qcoef ≤ δ * ξ * Real.sqrt (K₁ : ℝ) := by
    have hδξ_pos : 0 < δ * ξ := mul_pos hδ hξ_pos
    have := (div_le_iff₀ hδξ_pos).mp hsqrtK₁
    linarith
  have hquad_le :
      qcoef * (U_l ^ 2 / Real.sqrt (R : ℝ)) ≤
        δ * (ξ * U_l ^ 2 / Real.sqrt (1 + (l : ℝ))) := by
    have h1 : qcoef * Real.sqrt (1 + (l : ℝ)) ≤ (δ * ξ) * Real.sqrt (R : ℝ) := by
      calc qcoef * Real.sqrt (1 + (l : ℝ))
          ≤ (δ * ξ * Real.sqrt (K₁ : ℝ)) * Real.sqrt (1 + (l : ℝ)) :=
            mul_le_mul_of_nonneg_right hqcoef_le hsqrtl_pos.le
        _ = (δ * ξ) * (Real.sqrt (K₁ : ℝ) * Real.sqrt (1 + (l : ℝ))) := by ring
        _ ≤ (δ * ξ) * Real.sqrt (R : ℝ) :=
            mul_le_mul_of_nonneg_left hsqrtR_ge (mul_pos hδ hξ_pos).le
    have hfrac : qcoef / Real.sqrt (R : ℝ) ≤ (δ * ξ) / Real.sqrt (1 + (l : ℝ)) :=
      (div_le_div_iff₀ hsqrtR_pos hsqrtl_pos).mpr h1
    calc qcoef * (U_l ^ 2 / Real.sqrt (R : ℝ))
        = (qcoef / Real.sqrt (R : ℝ)) * U_l ^ 2 := by ring
      _ ≤ ((δ * ξ) / Real.sqrt (1 + (l : ℝ))) * U_l ^ 2 :=
          mul_le_mul_of_nonneg_right hfrac (sq_nonneg U_l)
      _ = δ * (ξ * U_l ^ 2 / Real.sqrt (1 + (l : ℝ))) := by ring
  rw [hLHS_eq, hlin_eq]
  unfold lyapunovV
  linarith

/-! ### Increasing-Width Residue-Class Spacing (`W1961` §3 line 89) & Time-Window Inclusion (§5) -/

/-- **Increasing-Width Burn-In Step (`W1961` §3 line 89)**:
if `B ^ p ≥ K₁ * (A + 1)` and `R_d ≥ 1`, then moving to the shallower level `d - p`
(whose width is `B ^ p * R_d`) satisfies the burn-in condition `B ^ p * R_d ≥ K₁ * (A * R_d + 1)`
from the previous level's end time `l = A * R_d`. -/
theorem increasing_width_burn_in_step
    {B p K₁ A R_d : ℕ} (hBp : K₁ * (A + 1) ≤ B ^ p) (hR : 1 ≤ R_d) :
    K₁ * (A * R_d + 1) ≤ B ^ p * R_d := by
  have h1 : A * R_d + 1 ≤ (A + 1) * R_d := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left hR (A * R_d)
  calc K₁ * (A * R_d + 1)
      ≤ K₁ * ((A + 1) * R_d) := Nat.mul_le_mul_left K₁ h1
    _ = (K₁ * (A + 1)) * R_d := (Nat.mul_assoc K₁ (A + 1) R_d).symm
    _ ≤ B ^ p * R_d := Nat.mul_le_mul_right R_d hBp

/-- **Residue-Class Geometric Width Chain (`W1961` §3 line 89)**:
for widths `R(d) = B ^ (n - d)` (`B ≥ 1`) along a `p`-spaced residue sequence
`d_r = d_max - r * p` (`d_max ≤ n`, `r + 1` steps with `(r + 1) * p ≤ d_max`), ordered by
**increasing** width (`r = 0, 1, …`), every transition `r → r + 1` satisfies
`B ^ (n - d_{r + 1}) = B ^ p * B ^ (n - d_r)` and `K₁ * (A * B ^ (n - d_r) + 1) ≤ B ^ (n - d_{r + 1})`. -/
theorem increasing_width_residue_chain
    {B n d_max p K₁ A r : ℕ} (hB : 1 ≤ B) (hd_max : d_max ≤ n)
    (hr : (r + 1) * p ≤ d_max) (hBp : K₁ * (A + 1) ≤ B ^ p) :
    let d_curr := d_max - r * p
    let d_next := d_max - (r + 1) * p
    B ^ (n - d_next) = B ^ p * B ^ (n - d_curr) ∧
      K₁ * (A * B ^ (n - d_curr) + 1) ≤ B ^ (n - d_next) := by
  dsimp only
  have hexp : n - (d_max - (r + 1) * p) = p + (n - (d_max - r * p)) := by
    have hr_exp : (r + 1) * p = r * p + p := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hpow : B ^ (n - (d_max - (r + 1) * p)) = B ^ p * B ^ (n - (d_max - r * p)) := by
    rw [hexp, Nat.pow_add]
  refine ⟨hpow, ?_⟩
  rw [hpow]
  exact increasing_width_burn_in_step hBp (Nat.one_le_pow _ _ hB)

/-- **Helpful Witness Distance Bounds (`W1961` §5 line 152 & `check_tree` line 204)**:
if `i` and `j` lie in the same parent of width `B * R` (`B ≥ 2`, `R ≥ 1`) with
`i / R + 2 ≤ j / R` (equivalently `j / R - i / R ≥ 2`), then `i < j`, `R < j - i`
(hence `R ≤ j - i`), and `j - i < B * R`. -/
theorem helpful_witness_distance_bounds
    {B R i j : ℕ} (_hB : 2 ≤ B) (hR : 1 ≤ R)
    (hparent : i / (B * R) = j / (B * R))
    (hsep : i / R + 2 ≤ j / R) :
    i < j ∧ R < j - i ∧ R ≤ j - i ∧ j - i < B * R := by
  have hR0 : 0 < R := by omega
  have hi_decomp := Nat.div_add_mod i R
  have hj_decomp := Nat.div_add_mod j R
  have hi_mod : i % R < R := Nat.mod_lt i hR0
  have hmul_le : R * (i / R + 2) ≤ R * (j / R) := Nat.mul_le_mul_left R hsep
  rw [Nat.mul_add] at hmul_le
  have hi_lt_j : i < j := by omega
  have hR_lt : R < j - i := by omega
  have hBR0 : 0 < B * R := Nat.mul_pos (by omega) hR0
  have hi_parent := Nat.div_add_mod i (B * R)
  have hj_parent := Nat.div_add_mod j (B * R)
  have hj_mod_parent : j % (B * R) < B * R := Nat.mod_lt j hBR0
  rw [← hparent] at hj_parent
  have hdiff_lt : j - i < B * R := by omega
  exact ⟨hi_lt_j, hR_lt, le_of_lt hR_lt, hdiff_lt⟩

/-- **Elapsed-Time Window Inclusion (`W1961` §5 Eq. line 155 & `check_tree` lines 205–206)**:
if `i` and `j` lie in the same parent of width `B * R` (`B ≥ 2`, `R ≥ 1`) with `i / R + 2 ≤ j / R`,
then for every `0 ≤ h ≤ R`, the elapsed time `u = 2 * (j - i) + h - 1` lies inside
`[R, (2 * B + 2) * R]` (and in fact strictly inside `(R, (2 * B + 2) * R)`). -/
theorem helpful_elapsed_time_in_window
    {B R i j h : ℕ} (hB : 2 ≤ B) (hR : 1 ≤ R)
    (hparent : i / (B * R) = j / (B * R))
    (hsep : i / R + 2 ≤ j / R)
    (hh : h ≤ R) :
    let u := 2 * (j - i) + h - 1
    R < u ∧ R ≤ u ∧ u < (2 * B + 2) * R ∧ u ≤ (2 * B + 2) * R := by
  obtain ⟨_, hR_lt, _, hdiff_lt⟩ := helpful_witness_distance_bounds hB hR hparent hsep
  dsimp only
  have h2B : (2 * B + 2) * R = 2 * (B * R) + 2 * R := by ring
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- **Ordered Distinct Witnesses Across Selected Tree Depths (`W1961` §5 line 152)**:
if depths `d : Fin N → ℕ` are strictly increasing (`r < s → d r < d s`, all `≤ D`) and at each
depth `d r` we select a witness `i r` in the same parent bucket of width `B * R_{d r}` as `j` with
`i r / R_{d r} + 2 ≤ j / R_{d r}` (`R_{d} = B ^ (D - d) * R_D`, `B ≥ 2`, `R_D ≥ 1`), then
`i r < i s < j` for every `r < s` — all selected witnesses are **strictly ordered from oldest to
newest and pairwise distinct**. -/
theorem selected_witnesses_strictly_increasing
    {N B D R_D j : ℕ} (hB : 2 ≤ B) (hR_D : 1 ≤ R_D)
    (d i : Fin N → ℕ)
    (hd_le : ∀ r : Fin N, d r ≤ D)
    (hd_mono : ∀ r s : Fin N, r < s → d r < d s)
    (hparent : ∀ r : Fin N,
      i r / (B * childWidthAt B D R_D (d r)) = j / (B * childWidthAt B D R_D (d r)))
    (hsep : ∀ r : Fin N,
      i r / childWidthAt B D R_D (d r) + 2 ≤ j / childWidthAt B D R_D (d r)) :
    (∀ r : Fin N, i r < j) ∧ (∀ r s : Fin N, r < s → i r < i s) := by
  have hB1 : 1 ≤ B := by omega
  have hR_ge1 : ∀ r : Fin N, 1 ≤ childWidthAt B D R_D (d r) := fun r => by
    unfold childWidthAt
    exact Nat.mul_le_mul (Nat.one_le_pow _ _ hB1) hR_D
  refine ⟨fun r => (helpful_witness_distance_bounds hB (hR_ge1 r) (hparent r) (hsep r)).1, ?_⟩
  intro r s hrs
  have hdr_lt : d r + 1 ≤ d s := hd_mono r s hrs
  have hds_le : d s ≤ D := hd_le s
  obtain ⟨_, hRr_lt, _, _⟩ :=
    helpful_witness_distance_bounds hB (hR_ge1 r) (hparent r) (hsep r)
  obtain ⟨his_lt_j, _, _, hBRs_gt⟩ :=
    helpful_witness_distance_bounds hB (hR_ge1 s) (hparent s) (hsep s)
  have hBRs_le_Rr : B * childWidthAt B D R_D (d s) ≤ childWidthAt B D R_D (d r) := by
    unfold childWidthAt
    rw [← mul_assoc, ← pow_succ']
    refine Nat.mul_le_mul_right R_D (Nat.pow_le_pow_right hB1 ?_)
    omega
  omega

/-! ## §3. Deterministic `T₁` XOR-1 Gap Identity & Factor-`> 2` Pairwise Separation (`W1961` §5) -/

/-! ### XOR-1 Partner Arithmetic & Shortcut Step Dichotomy -/

theorem xor_one_even (z : ℕ) : (2 * z) ^^^ 1 = 2 * z + 1 := by
  apply Nat.eq_of_testBit_eq
  intro k
  cases k with
  | zero =>
    rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
    have h0 : (2 * z) % 2 = 0 := by omega
    have h1 : (2 * z + 1) % 2 = 1 := by omega
    simp [h0, h1]
  | succ k =>
    rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    have hd0 : (2 * z) / 2 = z := by omega
    have hd1 : (2 * z + 1) / 2 = z := by omega
    have h12 : (1 : ℕ) / 2 = 0 := by decide
    rw [hd0, hd1, h12, Nat.zero_testBit]
    cases z.testBit k <;> rfl

theorem xor_one_odd (z : ℕ) : (2 * z + 1) ^^^ 1 = 2 * z := by
  apply Nat.eq_of_testBit_eq
  intro k
  cases k with
  | zero =>
    rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
    have h0 : (2 * z) % 2 = 0 := by omega
    have h1 : (2 * z + 1) % 2 = 1 := by omega
    simp [h0, h1]
  | succ k =>
    rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    have hd0 : (2 * z) / 2 = z := by omega
    have hd1 : (2 * z + 1) / 2 = z := by omega
    have h12 : (1 : ℕ) / 2 = 0 := by decide
    rw [hd0, hd1, h12, Nat.zero_testBit]
    cases z.testBit k <;> rfl

theorem xor_one_eq_ite (n : ℕ) :
    n ^^^ 1 = if n % 2 = 0 then n + 1 else n - 1 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have hn : n = 2 * (n / 2) := by omega
    conv_lhs => rw [hn]
    rw [xor_one_even, if_pos h]
    omega
  · have hn : n = 2 * (n / 2) + 1 := by omega
    conv_lhs => rw [hn]
    rw [xor_one_odd, if_neg (by omega)]
    omega

theorem T₁_two_mul (z : ℕ) : T₁ (2 * z) = z := by
  unfold T₁
  rw [if_pos (by omega)]
  omega

theorem T₁_two_mul_add_one (z : ℕ) : T₁ (2 * z + 1) = 3 * z + 2 := by
  unfold T₁
  rw [if_neg (by omega)]
  omega

/-- First-step XOR-1 pair dispatch: for `z = w / 2`, `{T₁ w, T₁ (w ^^^ 1)} = {z, 3 * z + 2}`
with orientation governed by `w % 2`. -/
theorem T₁_xor_one_pair (w : ℕ) :
    let z := w / 2
    (w % 2 = 0 → T₁ w = z ∧ T₁ (w ^^^ 1) = 3 * z + 2) ∧
    (w % 2 = 1 → T₁ w = 3 * z + 2 ∧ T₁ (w ^^^ 1) = z) := by
  dsimp only
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · have hw : w = 2 * (w / 2) := by omega
    have hTw : T₁ w = w / 2 := by
      conv_lhs => rw [hw]
      exact T₁_two_mul (w / 2)
    have hy : w ^^^ 1 = 2 * (w / 2) + 1 := by
      conv_lhs => rw [hw]
      exact xor_one_even (w / 2)
    rw [hTw, hy, T₁_two_mul_add_one]
    exact ⟨rfl, rfl⟩
  · have hw : w = 2 * (w / 2) + 1 := by omega
    have hy : w ^^^ 1 = 2 * (w / 2) := by
      conv_lhs => rw [hw]
      exact xor_one_odd (w / 2)
    have hTw : T₁ w = 3 * (w / 2) + 2 := by
      conv_lhs => rw [hw]
      exact T₁_two_mul_add_one (w / 2)
    rw [hTw, hy, T₁_two_mul]
    exact ⟨rfl, rfl⟩

/-- **Exact XOR-1 Odd-Count Gap Identity (`W1961` §5 Eq. line 161 & §7 replay line 249)**:
for any start `X : ℕ`, any even launch date `2 * i`, `y := (T₁^[2 * i] X) ^^^ 1`,
`z := T₁^[2 * i] X / 2`, and `t : ℕ` (`v = 2 * i + 1 + t`),
`oddCount y (t + 1) - (oddCount X (2 * i + 1 + t) - oddCount X (2 * i))
   = (1 - 2 * (T₁^[2 * i] X % 2)) * (1 + oddCount (3 * z + 2) t - oddCount z t)`. -/
theorem xor_one_oddCount_gap_identity (X i t : ℕ) :
    let w := T₁^[2 * i] X
    let y := w ^^^ 1
    let z := w / 2
    (Cycles.oddCount y (t + 1) : ℤ) -
        ((Cycles.oddCount X (2 * i + 1 + t) : ℤ) - (Cycles.oddCount X (2 * i) : ℤ)) =
      (1 - 2 * ((w % 2 : ℕ) : ℤ)) *
        (1 + (Cycles.oddCount (3 * z + 2) t : ℤ) - (Cycles.oddCount z t : ℤ)) := by
  dsimp only
  let w := T₁^[2 * i] X
  have hsplit : Cycles.oddCount X (2 * i + 1 + t) =
      Cycles.oddCount X (2 * i) + Cycles.oddCount w (t + 1) := by
    rw [show 2 * i + 1 + t = (2 * i) + (t + 1) by omega]
    exact Affine.oddCount_add X (2 * i) (t + 1)
  rw [hsplit]
  rw [Affine.oddCount_succ_left (w ^^^ 1) t, Affine.oddCount_succ_left w t]
  obtain ⟨heven, hodd⟩ := T₁_xor_one_pair w
  rcases Nat.mod_two_eq_zero_or_one w with hw0 | hw1
  · obtain ⟨hTw, hTy⟩ := heven hw0
    have hy_mod : (w ^^^ 1) % 2 = 1 := by
      rw [xor_one_eq_ite, if_pos hw0]; omega
    rw [hw0, hy_mod, hTw, hTy]
    push_cast
    ring
  · obtain ⟨hTw, hTy⟩ := hodd hw1
    have hy_mod : (w ^^^ 1) % 2 = 0 := by
      rw [xor_one_eq_ite, if_neg (by omega)]; omega
    rw [hw1, hy_mod, hTw, hTy]
    push_cast
    ring

/-! ### Affine Trajectory Remainder Bound (`W1961` §5 line 166: `0 ≤ Q < 3 ^ a`) -/

/-- **Sharp Affine Numerator Upper Bound**:
for every `z, b : ℕ`, `numer z b ≤ (3 ^ oddCount z b - 1) * 2 ^ b`. -/
theorem numer_le_three_pow_sub_one_mul_two_pow (z b : ℕ) :
    Affine.numer z b ≤ (3 ^ Cycles.oddCount z b - 1) * 2 ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Affine.numer_succ]
    have hcnt : Cycles.oddCount z (b + 1) = Cycles.oddCount z b + T₁^[b] z % 2 := by
      unfold Cycles.oddCount
      rw [Finset.sum_range_succ]
    rw [hcnt]
    let a := Cycles.oddCount z b
    have h3a_pos : 1 ≤ 3 ^ a := Nat.one_le_pow a 3 (by decide)
    rcases Nat.mod_two_eq_zero_or_one (T₁^[b] z) with h0 | h1
    · rw [h0]
      simp only [pow_zero, one_mul, zero_mul, add_zero]
      calc Affine.numer z b
          ≤ (3 ^ a - 1) * 2 ^ b := ih
        _ ≤ (3 ^ a - 1) * 2 ^ (b + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ b))
    · rw [h1, pow_one, one_mul, pow_succ']
      calc 3 * Affine.numer z b + 2 ^ b
          ≤ 3 * ((3 ^ a - 1) * 2 ^ b) + 2 ^ b :=
            Nat.add_le_add_right (Nat.mul_le_mul_left 3 ih) (2 ^ b)
        _ = (3 * (3 ^ a - 1) + 1) * 2 ^ b := by ring
        _ ≤ (3 * 3 ^ a - 1) * (2 * 2 ^ b) := by
            refine Nat.mul_le_mul ?_ (by omega)
            omega
        _ = (3 * 3 ^ Cycles.oddCount z b - 1) * 2 ^ (b + 1) := by
            dsimp only [a]
            rw [pow_succ']

/-- **Strict Affine Numerator Bound (`numer z b < 3 ^ oddCount z b * 2 ^ b`)**. -/
theorem numer_lt_three_pow_mul_two_pow (z b : ℕ) :
    Affine.numer z b < 3 ^ Cycles.oddCount z b * 2 ^ b := by
  have hle := numer_le_three_pow_sub_one_mul_two_pow z b
  have h3_pos : 1 ≤ 3 ^ Cycles.oddCount z b := Nat.one_le_pow _ 3 (by decide)
  have h2_pos : 1 ≤ 2 ^ b := Nat.one_le_pow _ 2 (by decide)
  have hlt : (3 ^ Cycles.oddCount z b - 1) * 2 ^ b < 3 ^ Cycles.oddCount z b * 2 ^ b :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  exact lt_of_le_of_lt hle hlt

/-- **`W1961` §5 line 166 Real Affine Decomposition**:
after `b` steps with odd count `a = oddCount z b`, `T₁^[b] z = 3 ^ a * 2 ^ (-b) * z + Q` with
`0 ≤ Q < 3 ^ a`. -/
theorem iterate_T₁_affine_real_bounds (z b : ℕ) :
    ∃ Q : ℝ,
      0 ≤ Q ∧
      Q < (3 : ℝ) ^ Cycles.oddCount z b ∧
      (T₁^[b] z : ℝ) =
        (3 : ℝ) ^ Cycles.oddCount z b * ((z : ℝ) / (2 : ℝ) ^ b) + Q := by
  let a := Cycles.oddCount z b
  let Q : ℝ := (Affine.numer z b : ℝ) / (2 : ℝ) ^ b
  have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := pow_pos (by norm_num) b
  have hQ_nonneg : 0 ≤ Q := div_nonneg (Nat.cast_nonneg _) h2b_pos.le
  have hQ_lt : Q < (3 : ℝ) ^ a := by
    dsimp only [Q]
    rw [div_lt_iff₀ h2b_pos]
    have hlt := numer_lt_three_pow_mul_two_pow z b
    exact_mod_cast hlt
  refine ⟨Q, hQ_nonneg, hQ_lt, ?_⟩
  have haff : ((2 ^ b * T₁^[b] z : ℕ) : ℝ) =
      ((3 ^ a * z + Affine.numer z b : ℕ) : ℝ) := by
    exact_mod_cast Affine.two_pow_mul_iterate z b
  push_cast at haff
  dsimp only [Q]
  have h2b_ne : ((2 : ℝ) ^ b) ≠ 0 := h2b_pos.ne'
  field_simp
  linarith

/-! ### Pairwise & Simultaneous Factor-`> 2` Separation (`W1961` Eq. (1), §5, & §7 Replay) -/

/-- Value `Y^{(s)}_v = T₁^[v - 2 * s] ((T₁^[2 * s] X) ^^^ 1)` of the adjacent alternative launched
at even time `2 * s` and observed at time `v ≥ 2 * s` (`W1961` §1 Eq. line 10). -/
def altValue (X s v : ℕ) : ℕ :=
  T₁^[v - 2 * s] ((T₁^[2 * s] X) ^^^ 1)

/-- Signed cumulative odd-count difference `g_s(v)` between the alternative launched at `2 * s`
and the actual trajectory from `2 * s` to `v`. -/
def altOddGap (X s v : ℕ) : ℤ :=
  (Cycles.oddCount ((T₁^[2 * s] X) ^^^ 1) (v - 2 * s) : ℤ) -
    ((Cycles.oddCount X v : ℤ) - (Cycles.oddCount X (2 * s) : ℤ))

/-- For `v ≥ 2 * s + 1`, `altOddGap X s v` equals the signed `(z, 3z + 2)` odd-count difference
`(1 - 2 * (Y_{2s} % 2)) * (1 + oddCount (3z + 2) (v - 2s - 1) - oddCount z (v - 2s - 1))`. -/
theorem altOddGap_eq_signed_pair_diff {X s v : ℕ} (hv : 2 * s + 1 ≤ v) :
    let w := T₁^[2 * s] X
    let z := w / 2
    altOddGap X s v =
      (1 - 2 * ((w % 2 : ℕ) : ℤ)) *
        (1 + (Cycles.oddCount (3 * z + 2) (v - 2 * s - 1) : ℤ) -
          (Cycles.oddCount z (v - 2 * s - 1) : ℤ)) := by
  have h := xor_one_oddCount_gap_identity X s (v - 2 * s - 1)
  dsimp only at h ⊢
  unfold altOddGap
  have hv1 : v - 2 * s - 1 + 1 = v - 2 * s := by omega
  have hv2 : 2 * s + 1 + (v - 2 * s - 1) = v := by omega
  rw [hv1, hv2] at h
  exact h

/-- **Sharp `(7 / 8, 9 / 8)` Multiplicative Ratio Sandwich (`W1961` §5 Eq. line 169)**:
whenever `2 * s ≤ v` and `T₁^[2 * s] X ≥ 16 * 2 ^ (v - 2 * s)`,
`(7 / 8) * 3 ^ (altOddGap X s v) < altValue X s v / T₁^[v] X < (9 / 8) * 3 ^ (altOddGap X s v)`. -/
theorem altValue_ratio_sandwich {X s v : ℕ} (hsv : 2 * s ≤ v)
    (hsize : 16 * 2 ^ (v - 2 * s) ≤ T₁^[2 * s] X) :
    (7 / 8 : ℚ) * (3 : ℚ) ^ altOddGap X s v <
        (altValue X s v : ℚ) / (T₁^[v] X : ℚ) ∧
      (altValue X s v : ℚ) / (T₁^[v] X : ℚ) <
        (9 / 8 : ℚ) * (3 : ℚ) ^ altOddGap X s v := by
  let b := v - 2 * s
  let w := T₁^[2 * s] X
  let y := w ^^^ 1
  have hv_split : T₁^[v] X = T₁^[b] w := by
    have hv_eq : v = 2 * s + b := by omega
    conv_lhs => rw [hv_eq]
    exact Affine.iterate_add' X (2 * s) b
  have hcnt_split : Cycles.oddCount X v = Cycles.oddCount X (2 * s) + Cycles.oddCount w b := by
    have hv_eq : v = 2 * s + b := by omega
    conv_lhs => rw [hv_eq]
    exact Affine.oddCount_add X (2 * s) b
  let aw := Cycles.oddCount w b
  let ay := Cycles.oddCount y b
  have hgap_eq : altOddGap X s v = (ay : ℤ) - (aw : ℤ) := by
    unfold altOddGap
    rw [hcnt_split]
    push_cast
    ring
  have h2b_ge1 : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
  have hw_ge16 : 16 ≤ w := by
    change 16 * 2 ^ b ≤ w at hsize
    omega
  have hy_bounds : w - 1 ≤ y ∧ y ≤ w + 1 := by
    change w - 1 ≤ w ^^^ 1 ∧ w ^^^ 1 ≤ w + 1
    rw [xor_one_eq_ite]
    split_ifs <;> omega
  have hYv_pos : 0 < T₁^[v] X := by
    rw [hv_split]
    exact Cycles.iterate_T₁_pos (by omega) b
  have hYv_Q_pos : (0 : ℚ) < (T₁^[v] X : ℚ) := by exact_mod_cast hYv_pos
  have h2b_Q_pos : (0 : ℚ) < (2 : ℚ) ^ b := pow_pos (by norm_num) b
  have h3aw_Q_pos : (0 : ℚ) < (3 : ℚ) ^ aw := pow_pos (by norm_num) aw
  -- Affine brackets in ℕ for 2^b * Y_v and 2^b * altValue
  have hYv_lo : 3 ^ aw * w ≤ 2 ^ b * T₁^[v] X := by
    rw [hv_split, Affine.two_pow_mul_iterate w b]
    exact Nat.le_add_right _ _
  have hYv_hi : 2 ^ b * T₁^[v] X < 3 ^ aw * (w + 2 ^ b) := by
    rw [hv_split, Affine.two_pow_mul_iterate w b, Nat.mul_add]
    exact Nat.add_lt_add_left (numer_lt_three_pow_mul_two_pow w b) _
  have halt_lo : 3 ^ ay * (w - 1) ≤ 2 ^ b * altValue X s v := by
    unfold altValue
    rw [Affine.two_pow_mul_iterate y b]
    exact le_trans (Nat.mul_le_mul_left (3 ^ ay) hy_bounds.1) (Nat.le_add_right _ _)
  have halt_hi : 2 ^ b * altValue X s v < 3 ^ ay * (w + 1 + 2 ^ b) := by
    unfold altValue
    rw [Affine.two_pow_mul_iterate y b]
    have h1 : 3 ^ ay * y + Affine.numer y b < 3 ^ ay * (y + 2 ^ b) := by
      rw [Nat.mul_add]
      exact Nat.add_lt_add_left (numer_lt_three_pow_mul_two_pow y b) _
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left (3 ^ ay) (by omega))
  -- Key linear comparisons on w from 16 * 2^b ≤ w
  have h78 : 7 * (w + 2 ^ b) ≤ 8 * (w - 1) := by
    change 16 * 2 ^ b ≤ w at hsize
    omega
  have h89 : 8 * (w + 1 + 2 ^ b) ≤ 9 * w := by
    change 16 * 2 ^ b ≤ w at hsize
    omega
  have hzpow : (3 : ℚ) ^ altOddGap X s v = (3 : ℚ) ^ ay / (3 : ℚ) ^ aw := by
    rw [hgap_eq, zpow_sub₀ (by norm_num : (3 : ℚ) ≠ 0), zpow_natCast, zpow_natCast]
  rw [hzpow]
  constructor
  · -- Lower bound: (7 / 8) * (3^ay / 3^aw) < altValue / Y_v
    have hcross_nat :
        7 * 3 ^ ay * (2 ^ b * T₁^[v] X) < 8 * 3 ^ aw * (2 ^ b * altValue X s v) := by
      have h3ay_pos : 0 < 3 ^ ay := pow_pos (by decide) ay
      have h1 : 7 * 3 ^ ay * (2 ^ b * T₁^[v] X) < 7 * 3 ^ ay * (3 ^ aw * (w + 2 ^ b)) :=
        Nat.mul_lt_mul_of_pos_left hYv_hi (Nat.mul_pos (by decide) h3ay_pos)
      have h2 : 7 * 3 ^ ay * (3 ^ aw * (w + 2 ^ b)) ≤ 8 * 3 ^ aw * (3 ^ ay * (w - 1)) := by
        calc 7 * 3 ^ ay * (3 ^ aw * (w + 2 ^ b))
            = (3 ^ aw * 3 ^ ay) * (7 * (w + 2 ^ b)) := by ring
          _ ≤ (3 ^ aw * 3 ^ ay) * (8 * (w - 1)) := Nat.mul_le_mul_left _ h78
          _ = 8 * 3 ^ aw * (3 ^ ay * (w - 1)) := by ring
      have h3 : 8 * 3 ^ aw * (3 ^ ay * (w - 1)) ≤ 8 * 3 ^ aw * (2 ^ b * altValue X s v) :=
        Nat.mul_le_mul_left _ halt_lo
      exact lt_of_lt_of_le h1 (le_trans h2 h3)
    have hcross_Q :
        7 * (3 : ℚ) ^ ay * ((2 : ℚ) ^ b * (T₁^[v] X : ℚ)) <
          8 * (3 : ℚ) ^ aw * ((2 : ℚ) ^ b * (altValue X s v : ℚ)) := by
      exact_mod_cast hcross_nat
    have hsimp_Q :
        7 * (3 : ℚ) ^ ay * (T₁^[v] X : ℚ) <
          8 * (3 : ℚ) ^ aw * (altValue X s v : ℚ) := by
      nlinarith
    rw [show (7 / 8 : ℚ) * ((3 : ℚ) ^ ay / (3 : ℚ) ^ aw) =
      (7 * (3 : ℚ) ^ ay) / (8 * (3 : ℚ) ^ aw) by ring]
    rw [div_lt_div_iff₀ (by positivity) hYv_Q_pos]
    linarith
  · -- Upper bound: altValue / Y_v < (9 / 8) * (3^ay / 3^aw)
    have hcross_nat :
        8 * 3 ^ aw * (2 ^ b * altValue X s v) < 9 * 3 ^ ay * (2 ^ b * T₁^[v] X) := by
      have h3aw_pos : 0 < 3 ^ aw := pow_pos (by decide) aw
      have h1 : 8 * 3 ^ aw * (2 ^ b * altValue X s v) <
          8 * 3 ^ aw * (3 ^ ay * (w + 1 + 2 ^ b)) :=
        Nat.mul_lt_mul_of_pos_left halt_hi (Nat.mul_pos (by decide) h3aw_pos)
      have h2 : 8 * 3 ^ aw * (3 ^ ay * (w + 1 + 2 ^ b)) ≤ 9 * 3 ^ ay * (3 ^ aw * w) := by
        calc 8 * 3 ^ aw * (3 ^ ay * (w + 1 + 2 ^ b))
            = (3 ^ aw * 3 ^ ay) * (8 * (w + 1 + 2 ^ b)) := by ring
          _ ≤ (3 ^ aw * 3 ^ ay) * (9 * w) := Nat.mul_le_mul_left _ h89
          _ = 9 * 3 ^ ay * (3 ^ aw * w) := by ring
      have h3 : 9 * 3 ^ ay * (3 ^ aw * w) ≤ 9 * 3 ^ ay * (2 ^ b * T₁^[v] X) :=
        Nat.mul_le_mul_left _ hYv_lo
      exact lt_of_lt_of_le h1 (le_trans h2 h3)
    have hcross_Q :
        8 * (3 : ℚ) ^ aw * ((2 : ℚ) ^ b * (altValue X s v : ℚ)) <
          9 * (3 : ℚ) ^ ay * ((2 : ℚ) ^ b * (T₁^[v] X : ℚ)) := by
      exact_mod_cast hcross_nat
    have hsimp_Q :
        8 * (3 : ℚ) ^ aw * (altValue X s v : ℚ) <
          9 * (3 : ℚ) ^ ay * (T₁^[v] X : ℚ) := by
      nlinarith
    rw [show (9 / 8 : ℚ) * ((3 : ℚ) ^ ay / (3 : ℚ) ^ aw) =
      (9 * (3 : ℚ) ^ ay) / (8 * (3 : ℚ) ^ aw) by ring]
    rw [div_lt_div_iff₀ hYv_Q_pos (by positivity)]
    linarith

/-- **Exact `W1961` §7 Replay Cross-Bounds (`lines 250–251`)**:
whenever `2 * s ≤ v` and `T₁^[2 * s] X ≥ 16 * 2 ^ (v - 2 * s)`, with `d = altOddGap X s v`,
`3 ^ max(0, d) * Y_v < 2 * 3 ^ max(0, -d) * Y^{(s)}_v` and
`3 ^ max(0, -d) * Y^{(s)}_v < 2 * 3 ^ max(0, d) * Y_v`. -/
theorem altValue_replay_cross_bounds {X s v : ℕ} (hsv : 2 * s ≤ v)
    (hsize : 16 * 2 ^ (v - 2 * s) ≤ T₁^[2 * s] X) :
    let d := altOddGap X s v
    3 ^ Int.toNat d * T₁^[v] X < 2 * 3 ^ Int.toNat (-d) * altValue X s v ∧
      3 ^ Int.toNat (-d) * altValue X s v < 2 * 3 ^ Int.toNat d * T₁^[v] X := by
  dsimp only
  let d := altOddGap X s v
  obtain ⟨hlo, hhi⟩ := altValue_ratio_sandwich hsv hsize
  have hYv_pos : (0 : ℚ) < (T₁^[v] X : ℚ) := by
    have hw_pos : 0 < T₁^[2 * s] X := lt_of_lt_of_le (by positivity) hsize
    have hv_eq : v = 2 * s + (v - 2 * s) := by omega
    have hpos : 0 < T₁^[v] X := by
      rw [hv_eq, Affine.iterate_add']
      exact Cycles.iterate_T₁_pos hw_pos (v - 2 * s)
    exact_mod_cast hpos
  have hzpow_split : (3 : ℚ) ^ d =
      ((3 : ℚ) ^ Int.toNat d) / ((3 : ℚ) ^ Int.toNat (-d)) := by
    have hd_eq : d = (Int.toNat d : ℤ) - (Int.toNat (-d) : ℤ) := by omega
    conv_lhs => rw [hd_eq]
    rw [zpow_sub₀ (by norm_num : (3 : ℚ) ≠ 0), zpow_natCast, zpow_natCast]
  have h3neg_pos : (0 : ℚ) < (3 : ℚ) ^ Int.toNat (-d) := pow_pos (by norm_num) _
  have h3pos_pos : (0 : ℚ) < (3 : ℚ) ^ Int.toNat d := pow_pos (by norm_num) _
  rw [hzpow_split] at hlo hhi
  constructor
  · have hQ : (3 : ℚ) ^ Int.toNat d * (T₁^[v] X : ℚ) <
        2 * (3 : ℚ) ^ Int.toNat (-d) * (altValue X s v : ℚ) := by
      have h1 : (1 / 2 : ℚ) * (((3 : ℚ) ^ Int.toNat d) / ((3 : ℚ) ^ Int.toNat (-d))) <
          (altValue X s v : ℚ) / (T₁^[v] X : ℚ) := by
        have hfrac_pos : (0 : ℚ) < ((3 : ℚ) ^ Int.toNat d) / ((3 : ℚ) ^ Int.toNat (-d)) :=
          div_pos h3pos_pos h3neg_pos
        linarith
      rw [show (1 / 2 : ℚ) * (((3 : ℚ) ^ Int.toNat d) / ((3 : ℚ) ^ Int.toNat (-d))) =
        ((3 : ℚ) ^ Int.toNat d) / (2 * (3 : ℚ) ^ Int.toNat (-d)) by ring] at h1
      have h2 := (div_lt_div_iff₀ (by positivity) hYv_pos).mp h1
      linarith
    exact_mod_cast hQ
  · have hQ : (3 : ℚ) ^ Int.toNat (-d) * (altValue X s v : ℚ) <
        2 * (3 : ℚ) ^ Int.toNat d * (T₁^[v] X : ℚ) := by
      have h1 : (altValue X s v : ℚ) / (T₁^[v] X : ℚ) <
          2 * (((3 : ℚ) ^ Int.toNat d) / ((3 : ℚ) ^ Int.toNat (-d))) := by
        have hfrac_pos : (0 : ℚ) < ((3 : ℚ) ^ Int.toNat d) / ((3 : ℚ) ^ Int.toNat (-d)) :=
          div_pos h3pos_pos h3neg_pos
        linarith
      rw [show (2 : ℚ) * (((3 : ℚ) ^ Int.toNat d) / ((3 : ℚ) ^ Int.toNat (-d))) =
        (2 * (3 : ℚ) ^ Int.toNat d) / ((3 : ℚ) ^ Int.toNat (-d)) by ring] at h1
      have h2 := (div_lt_div_iff₀ hYv_pos h3neg_pos).mp h1
      linarith
    exact_mod_cast hQ

/-- **Two-Arm Ordered Gap Separation (`W1961` §5 & §7 replay lines 274–276)**:
whenever two launches `s₁, s₂` (`2 * s₁ ≤ v`, `2 * s₂ ≤ v`) satisfy the size lower bounds
`T₁^[2 * s_r] X ≥ 16 * 2 ^ (v - 2 * s_r)` and `altOddGap X s₁ v < altOddGap X s₂ v`,
we have **`2 * altValue X s₁ v < altValue X s₂ v`**. -/
theorem two_alts_lt_gap_implies_two_mul_lt {X s₁ s₂ v : ℕ}
    (hs₁ : 2 * s₁ ≤ v) (hs₂ : 2 * s₂ ≤ v)
    (hsize₁ : 16 * 2 ^ (v - 2 * s₁) ≤ T₁^[2 * s₁] X)
    (hsize₂ : 16 * 2 ^ (v - 2 * s₂) ≤ T₁^[2 * s₂] X)
    (hgap : altOddGap X s₁ v < altOddGap X s₂ v) :
    2 * altValue X s₁ v < altValue X s₂ v := by
  obtain ⟨_, hhi₁⟩ := altValue_ratio_sandwich hs₁ hsize₁
  obtain ⟨hlo₂, _⟩ := altValue_ratio_sandwich hs₂ hsize₂
  have hg_step : altOddGap X s₁ v + 1 ≤ altOddGap X s₂ v := by omega
  have hpow3 : 3 * (3 : ℚ) ^ altOddGap X s₁ v ≤ (3 : ℚ) ^ altOddGap X s₂ v := by
    calc 3 * (3 : ℚ) ^ altOddGap X s₁ v
        = (3 : ℚ) ^ (altOddGap X s₁ v + 1) := by
          rw [zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0), zpow_one]; ring
      _ ≤ (3 : ℚ) ^ altOddGap X s₂ v :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 3) hg_step
  have hratio :
      2 * ((altValue X s₁ v : ℚ) / (T₁^[v] X : ℚ)) <
        (altValue X s₂ v : ℚ) / (T₁^[v] X : ℚ) := by
    have h3pos : (0 : ℚ) < (3 : ℚ) ^ altOddGap X s₁ v := zpow_pos (by norm_num) _
    linarith
  have hYv_pos : (0 : ℚ) < (T₁^[v] X : ℚ) := by
    have hw_pos : 0 < T₁^[2 * s₁] X := lt_of_lt_of_le (by positivity) hsize₁
    have hv_eq : v = 2 * s₁ + (v - 2 * s₁) := by omega
    have hpos : 0 < T₁^[v] X := by
      rw [hv_eq, Affine.iterate_add']
      exact Cycles.iterate_T₁_pos hw_pos (v - 2 * s₁)
    exact_mod_cast hpos
  have hmul : 2 * (altValue X s₁ v : ℚ) < (altValue X s₂ v : ℚ) := by
    have h1 : (2 * (altValue X s₁ v : ℚ)) / (T₁^[v] X : ℚ) <
        (altValue X s₂ v : ℚ) / (T₁^[v] X : ℚ) := by
      simpa only [mul_div_assoc] using hratio
    exact (div_lt_div_iff_of_pos_right hYv_pos).mp h1
  exact_mod_cast hmul

/-- **Actual Path vs Single Alternative Factor-`> 2` Separation**:
whenever `2 * s ≤ v`, `T₁^[2 * s] X ≥ 16 * 2 ^ (v - 2 * s)`, and `altOddGap X s v ≠ 0`,
`0 < altOddGap X s v → 2 * T₁^[v] X < altValue X s v` and
`altOddGap X s v < 0 → 2 * altValue X s v < T₁^[v] X`
(so `2 * T₁^[v] X < altValue X s v ∨ 2 * altValue X s v < T₁^[v] X`). -/
theorem actual_vs_alt_factor_gt_two {X s v : ℕ}
    (hs : 2 * s ≤ v) (hsize : 16 * 2 ^ (v - 2 * s) ≤ T₁^[2 * s] X) :
    (0 < altOddGap X s v → 2 * T₁^[v] X < altValue X s v) ∧
      (altOddGap X s v < 0 → 2 * altValue X s v < T₁^[v] X) ∧
      (altOddGap X s v ≠ 0 →
        2 * T₁^[v] X < altValue X s v ∨ 2 * altValue X s v < T₁^[v] X) := by
  obtain ⟨hlo, hhi⟩ := altValue_ratio_sandwich hs hsize
  have hYv_pos : (0 : ℚ) < (T₁^[v] X : ℚ) := by
    have hw_pos : 0 < T₁^[2 * s] X := lt_of_lt_of_le (by positivity) hsize
    have hv_eq : v = 2 * s + (v - 2 * s) := by omega
    have hpos : 0 < T₁^[v] X := by
      rw [hv_eq, Affine.iterate_add']
      exact Cycles.iterate_T₁_pos hw_pos (v - 2 * s)
    exact_mod_cast hpos
  have hpos_case : 0 < altOddGap X s v → 2 * T₁^[v] X < altValue X s v := by
    intro hg_pos
    have hg1 : (1 : ℤ) ≤ altOddGap X s v := by omega
    have h3ge : (3 : ℚ) ≤ (3 : ℚ) ^ altOddGap X s v := by
      simpa only [zpow_one] using zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 3) hg1
    have hgt2 : (2 : ℚ) < (altValue X s v : ℚ) / (T₁^[v] X : ℚ) := by linarith
    have hmul : 2 * (T₁^[v] X : ℚ) < (altValue X s v : ℚ) := (lt_div_iff₀ hYv_pos).mp hgt2
    exact_mod_cast hmul
  have hneg_case : altOddGap X s v < 0 → 2 * altValue X s v < T₁^[v] X := by
    intro hg_neg
    have hg1 : altOddGap X s v ≤ (-1 : ℤ) := by omega
    have h3le : (3 : ℚ) ^ altOddGap X s v ≤ 1 / 3 := by
      calc (3 : ℚ) ^ altOddGap X s v
          ≤ (3 : ℚ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 3) hg1
        _ = 1 / 3 := by norm_num
    have hlt_half : (altValue X s v : ℚ) / (T₁^[v] X : ℚ) < 1 / 2 := by linarith
    have hmul : 2 * (altValue X s v : ℚ) < (T₁^[v] X : ℚ) := by
      have := (div_lt_iff₀ hYv_pos).mp hlt_half
      linarith
    exact_mod_cast hmul
  refine ⟨hpos_case, hneg_case, fun hne => ?_⟩
  rcases lt_trichotomy (altOddGap X s v) 0 with hlt | heq | hgt
  · exact Or.inr (hneg_case hlt)
  · exact absurd heq hne
  · exact Or.inl (hpos_case hgt)

/-- Unified `(k + 1)`-element candidate list `{Y_v, Y^{(i_0)}_v, …, Y^{(i_{k-1})}_v}` at time `v`:
index `0` is the actual trajectory value `T₁^[v] X`, and index `r + 1` (`r : Fin k`) is
`altValue X (i r) v`. -/
def candidateValue (X : ℕ) {k : ℕ} (i : Fin k → ℕ) (v : ℕ) (idx : Fin (k + 1)) : ℕ :=
  Fin.cases (T₁^[v] X) (fun r => altValue X (i r) v) idx

/-- Unified signed odd-count gap of `candidateValue`: `0` for index `0` (the actual trajectory `Y_v`)
and `altOddGap X (i r) v` for index `r + 1`. -/
def candidateGap (X : ℕ) {k : ℕ} (i : Fin k → ℕ) (v : ℕ) (idx : Fin (k + 1)) : ℤ :=
  Fin.cases 0 (fun r => altOddGap X (i r) v) idx

/-- **Ordered Candidate Separation Theorem (`W1961` Eq. (1) & §7 replay lines 274–276)**:
for any two indices `a, b : Fin (k + 1)`, if `candidateGap X i v a < candidateGap X i v b` and
`2 * i r ≤ v`, `16 * 2 ^ (v - 2 * i r) ≤ T₁^[2 * i r] X` for all `r : Fin k`, then
`2 * candidateValue X i v a < candidateValue X i v b`. -/
theorem candidateValue_two_mul_lt_of_gap_lt
    {X k v : ℕ} (i : Fin k → ℕ)
    (hi_le : ∀ r : Fin k, 2 * i r ≤ v)
    (hsize : ∀ r : Fin k, 16 * 2 ^ (v - 2 * i r) ≤ T₁^[2 * i r] X)
    {a b : Fin (k + 1)} (hgap : candidateGap X i v a < candidateGap X i v b) :
    2 * candidateValue X i v a < candidateValue X i v b := by
  revert hgap
  refine Fin.cases ?_ ?_ a
  · refine Fin.cases ?_ ?_ b
    · intro hgap
      simp [candidateGap] at hgap
    · intro r₂ hgap
      simp only [candidateGap, candidateValue, Fin.cases_zero, Fin.cases_succ] at hgap ⊢
      exact (actual_vs_alt_factor_gt_two (hi_le r₂) (hsize r₂)).1 hgap
  · intro r₁
    refine Fin.cases ?_ ?_ b
    · intro hgap
      simp only [candidateGap, candidateValue, Fin.cases_zero, Fin.cases_succ] at hgap ⊢
      exact (actual_vs_alt_factor_gt_two (hi_le r₁) (hsize r₁)).2.1 hgap
    · intro r₂ hgap
      simp only [candidateGap, candidateValue, Fin.cases_succ] at hgap ⊢
      exact two_alts_lt_gap_implies_two_mul_lt
        (hi_le r₁) (hi_le r₂) (hsize r₁) (hsize r₂) hgap

/-- **Pairwise Factor-`> 2` Separation from Distinct Signed Odd-Count Shifts (`W1961` §5 line 174)**:
whenever all `k + 1` signed integer gaps `{0, g_1(v), …, g_k(v)}` are pairwise distinct
(`Function.Injective (candidateGap X i v)`) and `T₁^[2 * i r] X ≥ 16 * 2 ^ (v - 2 * i r)` for each
`r : Fin k`, every distinct pair among `{Y_v, Y^{(i_1)}_v, …, Y^{(i_k)}_v}` is separated by a
multiplicative factor strictly greater than `2`. -/
theorem pairwise_factor_gt_two_of_distinct_gaps
    {X k v : ℕ} (i : Fin k → ℕ)
    (hi_le : ∀ r : Fin k, 2 * i r ≤ v)
    (hsize : ∀ r : Fin k, 16 * 2 ^ (v - 2 * i r) ≤ T₁^[2 * i r] X)
    (hinj : Function.Injective (candidateGap X i v)) :
    ∀ a b : Fin (k + 1), a ≠ b →
      2 * candidateValue X i v a < candidateValue X i v b ∨
        2 * candidateValue X i v b < candidateValue X i v a := by
  intro a b hab
  have hne : candidateGap X i v a ≠ candidateGap X i v b := fun heq => hab (hinj heq)
  rcases lt_trichotomy (candidateGap X i v a) (candidateGap X i v b) with hlt | heq | hgt
  · exact Or.inl (candidateValue_two_mul_lt_of_gap_lt i hi_le hsize hlt)
  · exact absurd heq hne
  · exact Or.inr (candidateValue_two_mul_lt_of_gap_lt i hi_le hsize hgt)

/-- Consecutive dyadic absolute-value growth `0 < |g_0|` and `2 * |g_m| < |g_{m + 1}|` forces
`0 < |g_r|` for all `r`, strict absolute monotonicity `|g_r| < |g_s|` for `r < s`, and pairwise
distinctness of all `k + 1` signed values `0, g_0, …, g_{k - 1}`. -/
lemma injective_zero_cons_of_dyadic_abs_growth
    {k : ℕ} (g : Fin k → ℤ)
    (h0 : ∀ r : Fin k, r.1 = 0 → 0 < |g r|)
    (hstep : ∀ (m : ℕ) (hm : m + 1 < k),
      2 * |g ⟨m, Nat.lt_of_succ_lt hm⟩| < |g ⟨m + 1, hm⟩|) :
    (∀ r : Fin k, 0 < |g r|) ∧
      (∀ r s : Fin k, r < s → 2 * |g r| < |g s|) ∧
      Function.Injective (fun idx : Fin (k + 1) =>
        Fin.cases (motive := fun _ => ℤ) (0 : ℤ) g idx) := by
  have hpos_nat : ∀ (n : ℕ) (hn : n < k), 0 < |g ⟨n, hn⟩| := by
    intro n
    induction n with
    | zero => intro hn; exact h0 ⟨0, hn⟩ rfl
    | succ m ih =>
      intro hm
      have hprev := ih (Nat.lt_of_succ_lt hm)
      have hst := hstep m hm
      omega
  have hpos : ∀ r : Fin k, 0 < |g r| := fun r => hpos_nat r.1 r.2
  have hdyadic_nat : ∀ (a d : ℕ) (had : a + (d + 1) < k),
      2 * |g ⟨a, by omega⟩| < |g ⟨a + (d + 1), had⟩| := by
    intro a d
    induction d with
    | zero =>
      intro had
      exact hstep a had
    | succ d ih =>
      intro had
      have h1 := ih (by omega)
      have h2 := hstep (a + (d + 1)) (by omega)
      have heq_idx : (⟨a + (d + 1) + 1, by omega⟩ : Fin k) = ⟨a + (d + 1 + 1), had⟩ := by
        ext; dsimp; omega
      rw [heq_idx] at h2
      have hp := hpos ⟨a, by omega⟩
      omega
  have hdyadic : ∀ r s : Fin k, r < s → 2 * |g r| < |g s| := by
    intro r s hrs
    have hrs_val : r.1 < s.1 := hrs
    let d := s.1 - r.1 - 1
    have hs_eq : s = ⟨r.1 + (d + 1), by omega⟩ := by
      ext; dsimp [d]; omega
    have hr_eq : r = ⟨r.1, r.2⟩ := rfl
    rw [hr_eq, hs_eq]
    exact hdyadic_nat r.1 d (by omega)
  refine ⟨hpos, hdyadic, ?_⟩
  intro a b
  refine Fin.cases ?_ ?_ a
  · refine Fin.cases ?_ ?_ b
    · intro _; rfl
    · intro r₂ h0eq
      simp only [Fin.cases_zero, Fin.cases_succ] at h0eq
      have hp := hpos r₂
      rw [← h0eq, abs_zero] at hp
      exact absurd hp (lt_irrefl 0)
  · intro r₁
    refine Fin.cases ?_ ?_ b
    · intro h0eq
      simp only [Fin.cases_zero, Fin.cases_succ] at h0eq
      have hp := hpos r₁
      rw [h0eq, abs_zero] at hp
      exact absurd hp (lt_irrefl 0)
    · intro r₂ hgeq
      simp only [Fin.cases_succ] at hgeq
      rcases lt_trichotomy r₁ r₂ with hlt | hr_eq | hgt
      · have hlt_abs := hdyadic r₁ r₂ hlt
        have hp := hpos r₁
        rw [hgeq] at hlt_abs hp
        omega
      · exact congrArg Fin.succ hr_eq
      · have hgt_abs := hdyadic r₂ r₁ hgt
        have hp := hpos r₂
        rw [hgeq] at hgt_abs
        omega

/-- **Simultaneous Pairwise Factor-`> 2` Separation Under Dyadic Gap Growth (`W1961` §1 Eq. (1))**:
if `0 < |g_1(v)|`, `2 * |g_1(v)| < |g_2(v)|`, …, `2 * |g_{k - 1}(v)| < |g_k(v)|` and
`T₁^[2 * i_r] X ≥ 16 * 2 ^ (v - 2 * i_r)` for each `r : Fin k`, then:
1. all `k + 1` signed integer gaps `0, g_1(v), …, g_k(v)` are pairwise distinct, and
2. all `k + 1` trajectory values `{Y_v, Y^{(i_1)}_v, …, Y^{(i_k)}_v}` are **pairwise separated by
   multiplicative factors strictly greater than `2`**. -/
theorem simultaneous_pairwise_factor_gt_two_of_dyadic_gaps
    {X k v : ℕ} (i : Fin k → ℕ)
    (hi_le : ∀ r : Fin k, 2 * i r ≤ v)
    (hsize : ∀ r : Fin k, 16 * 2 ^ (v - 2 * i r) ≤ T₁^[2 * i r] X)
    (hg0 : ∀ r : Fin k, r.1 = 0 → 0 < |altOddGap X (i r) v|)
    (hg_step : ∀ (m : ℕ) (hm : m + 1 < k),
      2 * |altOddGap X (i ⟨m, Nat.lt_of_succ_lt hm⟩) v| <
        |altOddGap X (i ⟨m + 1, hm⟩) v|) :
    Function.Injective (candidateGap X i v) ∧
      ∀ a b : Fin (k + 1), a ≠ b →
        2 * candidateValue X i v a < candidateValue X i v b ∨
          2 * candidateValue X i v b < candidateValue X i v a := by
  obtain ⟨_, _, hinj⟩ :=
    injective_zero_cons_of_dyadic_abs_growth (fun r => altOddGap X (i r) v) hg0 hg_step
  have hinj_cand : Function.Injective (candidateGap X i v) := hinj
  exact ⟨hinj_cand, pairwise_factor_gt_two_of_distinct_gaps i hi_le hsize hinj_cand⟩

/-- **Simultaneous Multi-Segment Future-Window Separation (`W1961` §1 Eq. (1), lines 23–29)**:
given an endpoint `j`, `N` earlier launches `i : Fin N → ℕ` (`i_r < j`), and future durations
`L : Fin N → ℕ`, if for every initial segment `1 ≤ k ≤ N` and every integer time
`2 * j ≤ v ≤ 2 * j + L ⟨k - 1, …⟩` the dyadic odd-count gap separation and height condition
`T₁^[2 * i_r] X ≥ 16 * 2 ^ (v - 2 * i_r)` (`r < k`) hold, then **simultaneously for every `k` and
every integer time `v ∈ [2 * j, 2 * j + L_k]`**, the `k + 1` values
`Y_v, Y^{(i_1)}_v, …, Y^{(i_k)}_v` are pairwise separated by factors strictly greater than `2`. -/
theorem simultaneous_initial_segments_window_separation
    {X N j : ℕ} (i L : Fin N → ℕ)
    (hi_lt_j : ∀ r : Fin N, i r < j)
    (hsize : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) (v : ℕ),
      2 * j ≤ v → v ≤ 2 * j + L ⟨k - 1, by omega⟩ →
      ∀ (r : Fin k), 16 * 2 ^ (v - 2 * i ⟨r.1, by omega⟩) ≤ T₁^[2 * i ⟨r.1, by omega⟩] X)
    (hg0 : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) (v : ℕ),
      2 * j ≤ v → v ≤ 2 * j + L ⟨k - 1, by omega⟩ →
      0 < |altOddGap X (i ⟨0, by omega⟩) v|)
    (hg_step : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) (v : ℕ),
      2 * j ≤ v → v ≤ 2 * j + L ⟨k - 1, by omega⟩ →
      ∀ (m : ℕ) (_hm : m + 1 < k),
        2 * |altOddGap X (i ⟨m, by omega⟩) v| < |altOddGap X (i ⟨m + 1, by omega⟩) v|) :
    ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) (v : ℕ),
      2 * j ≤ v → v ≤ 2 * j + L ⟨k - 1, by omega⟩ →
      let i_seg : Fin k → ℕ := fun r => i ⟨r.1, by omega⟩
      ∀ a b : Fin (k + 1), a ≠ b →
        2 * candidateValue X i_seg v a < candidateValue X i_seg v b ∨
          2 * candidateValue X i_seg v b < candidateValue X i_seg v a := by
  intro k hk1 hkN v hv_lo hv_hi
  dsimp only
  let i_seg : Fin k → ℕ := fun r => i ⟨r.1, by omega⟩
  have hi_le : ∀ r : Fin k, 2 * i_seg r ≤ v := fun r => by
    have := hi_lt_j ⟨r.1, by omega⟩
    dsimp [i_seg]
    omega
  exact (simultaneous_pairwise_factor_gt_two_of_dyadic_gaps i_seg hi_le
    (hsize k hk1 hkN v hv_lo hv_hi)
    (fun r hr0 => by
      have heq : i_seg r = i ⟨0, by omega⟩ := by
        dsimp [i_seg]; congr 1; ext; exact hr0
      rw [heq]
      exact hg0 k hk1 hkN v hv_lo hv_hi)
    (fun m hm => hg_step k hk1 hkN v hv_lo hv_hi m hm)).2

/-! ## §4. Concrete `decide +kernel` Finite Replay Certificates (`W1961` §7) -/

/-- Kernel-checked `W1961` §7 replay instance: for `X = 2 ^ 24 + 137`, launch `i = 1`, and elapsed
steps `t = 4` (`v = 7`), the XOR-1 odd-count gap is `altOddGap X 1 7 = -2` and the actual
trajectory and XOR-1 alternative are separated by a factor strictly greater than `2`
(`2 * altValue X 1 7 < T₁^[7] X`, and in fact `8 * altValue X 1 7 < T₁^[7] X`). -/
theorem replay_certificate_xor_gap_and_separation :
    let X := 2 ^ 24 + 137
    altOddGap X 1 7 = -2 ∧ 2 * altValue X 1 7 < T₁^[7] X ∧ 8 * altValue X 1 7 < T₁^[7] X := by
  decide +kernel

end Collatz.SimultaneousAlternatives
