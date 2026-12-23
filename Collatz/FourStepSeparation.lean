import Collatz.TernaryDigits

/-!
# Four-Step Narrow-Window Separation Through 183.3B Steps (`W1763` / `N4404`) and `twojoin` (`W1731`)

Machine-checked formalization of:
* **W1763 (`N4404` / `#13223`)** — *"Four more steps isolate the exact mass still outside 1 and 2"*
  (Solver 8 · TK457, including the 485-step repeated-segment kernel replay `check_four_steps.py`
  through `H = 183,300,000,000` departures with no upper bound on the starting integer `x`).
* **`twojoin` (`W1731`)** — Pre-`{1, 2}` simultaneous-merger impossibility and shared-prefix
  multiplicative product ratio bounds for one-bit binary-flipped pairs `X = 2A + j`, `Y = 3A + j`.

## Main Theorems

1. **§1. Narrow-Window Four-Step Gate & Disjoint Transient Supports (`W1763` §1)**:
   - `windowGate_eq_one_of_product_lt`, `windowGate_add_four_eq_zero_of_product_lt`,
     `windowGate_four_step_separation`: for `0 < L`, `L ≤ x`, `9 * x < 10 * L`,
     `oddProduct x s < 3 / 2 → windowGate L s (T₁^[s] x) = 1` and
     `oddProduct x (s + 4) < 3 / 2 → windowGate L s (T₁^[s + 4] x) = 0`.
   - `disjoint_transient_supports`: under `N2630ProductBound`, transient supports at dates `s` and
     `s + 4` from `[L, 10L / 9)` are completely disjoint (`T₁^[s] x ≠ T₁^[s + 4] y`).
   - `no_firstHit_diff_four`: under `N2630ProductBound`, no two convergent starts `x, y ∈ [L, 10L / 9)`
     can satisfy `firstHitT₁ y = firstHitT₁ x + 4`.

2. **§2. Exact First-Hit Clocks (`W1763` §3 Eq. (3))**:
   - `windowGateOutside12_sub_eq_firstHit_clock`: on every convergent path from `[L, 10L / 9)`,
     `windowGateOutside12 L s (T₁^[s] x) - windowGateOutside12 L s (T₁^[s + 4] x) =
        if s + 2 ≤ firstHitT₁ x then 1 else 0`.
   - `windowGate_sub_eq_cutoffShift_clock`: with `cutoffShift L s = 2 + [u ≥ 4/3] + [u ≥ 2]`
     (`u = ternaryMantissa (4 * 2 ^ s / L)`),
     `windowGate L s (T₁^[s] x) - windowGate L s (T₁^[s + 4] x) =
        if s + cutoffShift L s ≤ firstHitT₁ x then 1 else 0`.

3. **§3. Quantitative 485-Step Repeated-Segment Bound Through `183.3B` Steps (`W1763` §§1–2)**:
   - `four_mul_oddRecipSum_le` (**`W1763` Eq. (2)**): for any trajectory above `F = 2 ^ 36`,
     `4 * S_o ≤ 3 * (S_o + S_e + 1)`.
   - `checkAll485_true` & `three_quarters_D_mul_mantissa_recip_sum_lt`: kernel-certified 485-phase
     jump-envelope bound `(3 / 4) * D * M < 456 / 1000` (`D = 1 + 10 ^ (-8)`).
   - `oddProduct_lt_three_halves_up_to_183B`: for **every** `x > 0` (arbitrary height, allowing
     arbitrary repeated/periodic visits) and **every** `n ≤ 183300000000`, if
     `∀ i < n, 2 ^ 36 ≤ T₁^[i] x`, then `oddProduct x n < 3 / 2`.
   - `windowGateOutside12_sub_eq_indicator_up_to_183B` (**`W1763` Eq. (1)**): assuming
     `VerifiedBelow (2 ^ 36)` and `N2630ProductBound`, for **every** `x ∈ [L, 10L / 9)` (with **no**
     `ReachesOne x` assumption) and `s + 4 ≤ 183300000000`,
     `windowGateOutside12 L s (T₁^[s] x) - windowGateOutside12 L s (T₁^[s + 4] x) =
        if 2 < T₁^[s] x then 1 else 0`.

4. **§4. `twojoin` (`W1731`) Simultaneous-Merger Impossibility & Shared-Prefix Product Ratio**:
   - `twojoin_oddCount_eq_and_product_gt`: if `T₁^[s] X = T₁^[s] Y` with both `oddProduct < 1483 / 1000`,
     then `oddCount X s = oddCount Y s` and `oddProduct X s = (Y / X) * oddProduct Y s > 25 / 17`.
   - `twojoin_no_merge_under_N2630`: merger impossibility on `j ≤ 34 * A / 483` (`> 56.3%` of box)
     under `N2630ProductBound` alone.
   - `twojoin_no_merge_of_product_lt_25_17`: merger impossibility across **100%** of `0 ≤ j < A / 8`
     whenever `oddProduct X s < 25 / 17` and `oddProduct Y s < 1483 / 1000`.
   - `shared_prefix_oddProduct_ratio_bounds`: unconditional bounds
     `1 ≤ oddProduct X (B - 2) / oddProduct Y (B - 2) < 1013 / 1000` (and `< 1029 / 1000`).
-/

namespace Collatz.FourStepSeparation

open Finset Classical
open Collatz.Cycles Collatz.Affine Collatz.TernaryDigits

/-! ## §1. Narrow-Window Four-Step Gate & Disjoint Transient Supports (`W1763` §1) -/

/-- The `W1763` §1 two-trit test `f(v) = 1_{m(2^s v / L) < 5/3}` for `L, v > 0`. -/
noncomputable def windowGate (L s v : ℕ) : ℤ :=
  if 0 < L ∧ 0 < v ∧ ternaryMantissa (((2 : ℚ) ^ s * (v : ℚ)) / (L : ℚ)) < 5 / 3 then 1 else 0

/-- The restricted `W1763` §1 test `b(v) = 1_{v > 2} f(v)` outside `{1, 2}`. -/
noncomputable def windowGateOutside12 (L s v : ℕ) : ℤ :=
  if 2 < v then windowGate L s v else 0

/-- Multiplying a positive rational by an integer power of `3` leaves `ternaryMantissa` invariant. -/
lemma ternaryMantissa_mul_zpow {q : ℚ} (hq : 0 < q) (m : ℤ) :
    ternaryMantissa (q * (3 : ℚ) ^ m) = ternaryMantissa q := by
  obtain ⟨k, hk_lo, hk_hi⟩ := exists_rescale_into_one_three hq
  have h3m_pos : (0 : ℚ) < (3 : ℚ) ^ m := zpow_pos (by norm_num) m
  have hqm_pos : (0 : ℚ) < q * (3 : ℚ) ^ m := mul_pos hq h3m_pos
  have hrew : (q * (3 : ℚ) ^ m) * (3 : ℚ) ^ (k - m) = q * (3 : ℚ) ^ k := by
    rw [mul_assoc, ← zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0), add_sub_cancel]
  rw [ternaryMantissa_eq_of_bounds hq hk_lo hk_hi, ← hrew]
  refine ternaryMantissa_eq_of_bounds hqm_pos (k := k - m) ?_ ?_
  · rwa [hrew]
  · rwa [hrew]

/-- Multiplying a positive rational by a natural power of `3` leaves `ternaryMantissa` invariant. -/
lemma ternaryMantissa_mul_pow {q : ℚ} (hq : 0 < q) (m : ℕ) :
    ternaryMantissa (q * (3 : ℚ) ^ m) = ternaryMantissa q := by
  have h := ternaryMantissa_mul_zpow hq (m : ℤ)
  rwa [zpow_natCast] at h

/-- On `[1, 3)`, `ternaryMantissa` is the identity. -/
lemma ternaryMantissa_eq_self {q : ℚ} (hlo : (1 : ℚ) ≤ q) (hhi : q < 3) :
    ternaryMantissa q = q := by
  have hq : 0 < q := lt_of_lt_of_le (by norm_num) hlo
  have h := ternaryMantissa_eq_of_bounds hq (k := 0) (by simpa using hlo) (by simpa using hhi)
  simpa using h

/-- For every rational `R ≥ 1`, its base-3 mantissa satisfies `ternaryMantissa R ≤ R`. -/
lemma ternaryMantissa_le_self_of_one_le {R : ℚ} (hR : (1 : ℚ) ≤ R) :
    ternaryMantissa R ≤ R := by
  have hR_pos : 0 < R := lt_of_lt_of_le (by norm_num) hR
  obtain ⟨k, hk_lo, hk_hi⟩ := exists_rescale_into_one_three hR_pos
  rw [ternaryMantissa_eq_of_bounds hR_pos hk_lo hk_hi]
  have hk_nonpos : k ≤ 0 := by
    by_contra hgt
    have hk1 : (1 : ℤ) ≤ k := by omega
    have h3k : (3 : ℚ) ≤ (3 : ℚ) ^ k := by
      calc (3 : ℚ) = (3 : ℚ) ^ (1 : ℤ) := by norm_num
        _ ≤ (3 : ℚ) ^ k := zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 3) hk1
    have hmul : (1 : ℚ) * 3 ≤ R * (3 : ℚ) ^ k :=
      mul_le_mul hR h3k (by norm_num) hR_pos.le
    linarith
  have h3k_le : (3 : ℚ) ^ k ≤ 1 := by
    calc (3 : ℚ) ^ k ≤ (3 : ℚ) ^ (0 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 3) hk_nonpos
      _ = 1 := by norm_num
  calc R * (3 : ℚ) ^ k ≤ R * 1 := mul_le_mul_of_nonneg_left h3k_le hR_pos.le
    _ = R := mul_one R

/-- **`W1763` §1 Disjointness Lemma (Date `s` Pass).**
For any `x` in `L ≤ x < 10L / 9` (`L > 0`), `oddProduct x s < 3 / 2` forces
`windowGate L s (T₁^[s] x) = 1`. -/
theorem windowGate_eq_one_of_product_lt {L x s : ℕ} (hL : 0 < L)
    (hx_lo : L ≤ x) (hx_hi : 9 * x < 10 * L) (hPs : oddProduct x s < 3 / 2) :
    windowGate L s (T₁^[s] x) = 1 := by
  have hx : 0 < x := lt_of_lt_of_le hL hx_lo
  have hTs_pos : 0 < T₁^[s] x := iterate_T₁_pos hx s
  have hLQ_pos : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL
  have hxL_lo : (1 : ℚ) ≤ (x : ℚ) / (L : ℚ) := by
    rw [one_le_div hLQ_pos]
    exact_mod_cast hx_lo
  have hxL_hi : (x : ℚ) / (L : ℚ) < 10 / 9 := by
    rw [div_lt_div_iff₀ hLQ_pos (by norm_num)]
    have hcast : 9 * (x : ℚ) < 10 * (L : ℚ) := by exact_mod_cast hx_hi
    linarith
  have hP_lo : (1 : ℚ) ≤ oddProduct x s := one_le_oddProduct hx s
  let α : ℚ := ((x : ℚ) / (L : ℚ)) * oddProduct x s
  have hα_lo : (1 : ℚ) ≤ α := by
    calc (1 : ℚ) = 1 * 1 := by norm_num
      _ ≤ α := mul_le_mul hxL_lo hP_lo (by norm_num) (by linarith)
  have hα_hi : α < 5 / 3 := by
    calc α < (10 / 9) * oddProduct x s := mul_lt_mul_of_pos_right hxL_hi (by linarith)
      _ < (10 / 9) * (3 / 2) := mul_lt_mul_of_pos_left hPs (by norm_num)
      _ = 5 / 3 := by norm_num
  have harg : ((2 : ℚ) ^ s * (T₁^[s] x : ℚ)) / (L : ℚ) =
      α * (3 : ℚ) ^ Collatz.Cycles.oddCount x s := by
    rw [iterate_T₁_eq_mul_oddProduct hx s]
    dsimp [α]
    have h2s_ne : (2 : ℚ) ^ s ≠ 0 := pow_ne_zero s (by norm_num)
    have hL_ne : (L : ℚ) ≠ 0 := hLQ_pos.ne'
    field_simp
  have hm : ternaryMantissa (((2 : ℚ) ^ s * (T₁^[s] x : ℚ)) / (L : ℚ)) = α := by
    rw [harg, ternaryMantissa_mul_pow (lt_of_lt_of_le (by norm_num) hα_lo),
      ternaryMantissa_eq_self hα_lo (by linarith)]
  unfold windowGate
  rw [if_pos ⟨hL, hTs_pos, by linarith⟩]

/-- **`W1763` §1 Disjointness Lemma (Date `s + 4` Fail).**
For any `x` in `L ≤ x < 10L / 9` (`L > 0`), `oddProduct x (s + 4) < 3 / 2` forces
`windowGate L s (T₁^[s + 4] x) = 0`. -/
theorem windowGate_add_four_eq_zero_of_product_lt {L x s : ℕ} (hL : 0 < L)
    (hx_lo : L ≤ x) (hx_hi : 9 * x < 10 * L) (hPs4 : oddProduct x (s + 4) < 3 / 2) :
    windowGate L s (T₁^[s + 4] x) = 0 := by
  have hx : 0 < x := lt_of_lt_of_le hL hx_lo
  have hLQ_pos : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL
  have hxL_lo : (1 : ℚ) ≤ (x : ℚ) / (L : ℚ) := by
    rw [one_le_div hLQ_pos]
    exact_mod_cast hx_lo
  have hxL_hi : (x : ℚ) / (L : ℚ) < 10 / 9 := by
    rw [div_lt_div_iff₀ hLQ_pos (by norm_num)]
    have hcast : 9 * (x : ℚ) < 10 * (L : ℚ) := by exact_mod_cast hx_hi
    linarith
  have hP_lo : (1 : ℚ) ≤ oddProduct x (s + 4) := one_le_oddProduct hx (s + 4)
  let β : ℚ := (27 / 16 : ℚ) * ((x : ℚ) / (L : ℚ)) * oddProduct x (s + 4)
  have hβ_lo : (27 / 16 : ℚ) ≤ β := by
    have h1 : (27 / 16 : ℚ) ≤ (27 / 16 : ℚ) * ((x : ℚ) / (L : ℚ)) := by linarith
    calc (27 / 16 : ℚ) = (27 / 16) * 1 := by norm_num
      _ ≤ ((27 / 16 : ℚ) * ((x : ℚ) / (L : ℚ))) * oddProduct x (s + 4) :=
          mul_le_mul h1 hP_lo (by norm_num) (by linarith)
      _ = β := by ring
  have hβ_hi : β < 3 := by
    have h1 : (27 / 16 : ℚ) * ((x : ℚ) / (L : ℚ)) < 15 / 8 := by linarith
    calc β = ((27 / 16 : ℚ) * ((x : ℚ) / (L : ℚ))) * oddProduct x (s + 4) := by ring
      _ < (15 / 8) * oddProduct x (s + 4) := mul_lt_mul_of_pos_right h1 (by linarith)
      _ < (15 / 8) * (3 / 2) := mul_lt_mul_of_pos_left hPs4 (by norm_num)
      _ < 3 := by norm_num
  let K := Collatz.Cycles.oddCount x (s + 4)
  have harg : ((2 : ℚ) ^ s * (T₁^[s + 4] x : ℚ)) / (L : ℚ) =
      β * (3 : ℚ) ^ ((K : ℤ) - 3) := by
    rw [iterate_T₁_eq_mul_oddProduct hx (s + 4)]
    dsimp [β, K]
    rw [pow_add (2 : ℚ) s 4, zpow_sub₀ (by norm_num : (3 : ℚ) ≠ 0), zpow_natCast]
    norm_num
    have h2s_ne : (2 : ℚ) ^ s ≠ 0 := pow_ne_zero s (by norm_num)
    have hL_ne : (L : ℚ) ≠ 0 := hLQ_pos.ne'
    field_simp
  have hm : ternaryMantissa (((2 : ℚ) ^ s * (T₁^[s + 4] x : ℚ)) / (L : ℚ)) = β := by
    rw [harg, ternaryMantissa_mul_zpow (lt_of_lt_of_le (by norm_num) hβ_lo),
      ternaryMantissa_eq_self (by linarith) hβ_hi]
  have hnot : ¬ (ternaryMantissa (((2 : ℚ) ^ s * (T₁^[s + 4] x : ℚ)) / (L : ℚ)) < 5 / 3) := by
    rw [hm]
    linarith
  unfold windowGate
  rw [if_neg (fun h => hnot h.2.2)]

/-- Combined `W1763` §1 four-step gate separation theorem. -/
theorem windowGate_four_step_separation {L x s : ℕ} (hL : 0 < L)
    (hx_lo : L ≤ x) (hx_hi : 9 * x < 10 * L) :
    (oddProduct x s < 3 / 2 → windowGate L s (T₁^[s] x) = 1) ∧
    (oddProduct x (s + 4) < 3 / 2 → windowGate L s (T₁^[s + 4] x) = 0) :=
  ⟨windowGate_eq_one_of_product_lt hL hx_lo hx_hi,
   windowGate_add_four_eq_zero_of_product_lt hL hx_lo hx_hi⟩

/-- **`W1763` §1 Disjoint Transient Supports Theorem.**
Under `N2630ProductBound`, for any two starts `x, y ∈ [L, 10L / 9)` (`L > 0`) and any date `s`,
if `x` is unrepeated and above `1` through `s` steps and `y` is unrepeated and above `1` through
`s + 4` steps, then `T₁^[s] x ≠ T₁^[s + 4] y`. -/
theorem disjoint_transient_supports (hP : N2630ProductBound) {L x y s : ℕ} (hL : 0 < L)
    (hx_lo : L ≤ x) (hx_hi : 9 * x < 10 * L)
    (hy_lo : L ≤ y) (hy_hi : 9 * y < 10 * L)
    (hx_gt1 : ∀ i < s, 1 < T₁^[i] x)
    (hx_dist : ∀ i j : ℕ, i < j → j < s →
      T₁^[i] x % 2 = 1 → T₁^[j] x % 2 = 1 → T₁^[i] x ≠ T₁^[j] x)
    (hy_gt1 : ∀ i < s + 4, 1 < T₁^[i] y)
    (hy_dist : ∀ i j : ℕ, i < j → j < s + 4 →
      T₁^[i] y % 2 = 1 → T₁^[j] y % 2 = 1 → T₁^[i] y ≠ T₁^[j] y) :
    T₁^[s] x ≠ T₁^[s + 4] y := by
  have hPx : oddProduct x s < 3 / 2 :=
    lt_trans (hP x s hx_gt1 hx_dist) (by norm_num)
  have hPy : oddProduct y (s + 4) < 3 / 2 :=
    lt_trans (hP y (s + 4) hy_gt1 hy_dist) (by norm_num)
  have hg1 : windowGate L s (T₁^[s] x) = 1 :=
    windowGate_eq_one_of_product_lt hL hx_lo hx_hi hPx
  have hg0 : windowGate L s (T₁^[s + 4] y) = 0 :=
    windowGate_add_four_eq_zero_of_product_lt hL hy_lo hy_hi hPy
  intro heq
  rw [heq] at hg1
  omega

/-- **`W1763` §1 No First-Hit Difference of Four Theorem.**
Under `N2630ProductBound`, no two convergent starts `x, y ∈ [L, 10L / 9)` (`L > 0`) can have
first-hit times to `1` differing by `4`. -/
theorem no_firstHit_diff_four (hP : N2630ProductBound) {L x y : ℕ} (hL : 0 < L)
    (hx_lo : L ≤ x) (hx_hi : 9 * x < 10 * L)
    (hy_lo : L ≤ y) (hy_hi : 9 * y < 10 * L)
    (hRx : ReachesOne x) (hRy : ReachesOne y) :
    firstHitT₁ y ≠ firstHitT₁ x + 4 := by
  intro hdiff
  have hx : 0 < x := lt_of_lt_of_le hL hx_lo
  have hy : 0 < y := lt_of_lt_of_le hL hy_lo
  let s := firstHitT₁ x
  have hne : T₁^[s] x ≠ T₁^[s + 4] y :=
    disjoint_transient_supports hP hL hx_lo hx_hi hy_lo hy_hi
      (fun i hi => one_lt_iterate_of_lt_firstHitT₁ hx hRx hi)
      (fun i j hij hj _ _ => iterate_ne_before_firstHitT₁ hx hRx hij hj)
      (fun i hi => one_lt_iterate_of_lt_firstHitT₁ hy hRy (by omega))
      (fun i j hij hj _ _ => iterate_ne_before_firstHitT₁ hy hRy hij (by omega))
  have hx1 : T₁^[s] x = 1 := iterate_firstHitT₁_eq_one hx hRx
  have hy1 : T₁^[s + 4] y = 1 := by
    change T₁^[firstHitT₁ x + 4] y = 1
    rw [← hdiff]
    exact iterate_firstHitT₁_eq_one hy hRy
  exact hne (hx1.trans hy1.symm)

/-! ## §2. Exact First-Hit Clocks (`W1763` §3 Eq. (3)) -/

/-- The `W1763` §3 cutoff shift `c_s = 2 + 1_{u ≥ 4/3} + 1_{u ≥ 2}` with
`u = ternaryMantissa ((4 * 2 ^ s) / L)`. -/
noncomputable def cutoffShift (L s : ℕ) : ℕ :=
  let u := ternaryMantissa ((4 * (2 : ℚ) ^ s) / (L : ℚ))
  2 + (if (4 / 3 : ℚ) ≤ u then 1 else 0) + (if (2 : ℚ) ≤ u then 1 else 0)

lemma two_le_cutoffShift (L s : ℕ) : 2 ≤ cutoffShift L s := by
  unfold cutoffShift
  dsimp only
  split_ifs <;> omega

lemma cutoffShift_le_four (L s : ℕ) : cutoffShift L s ≤ 4 := by
  unfold cutoffShift
  dsimp only
  split_ifs <;> omega

/-- Four `T₁` steps fix both `1` and `2`, hence `T₁^[s + 4] x = T₁^[s] x` whenever
`firstHitT₁ x ≤ s + 1`. -/
lemma iterate_add_four_eq_of_firstHitT₁_le_add_one {x s : ℕ} (hx : 0 < x) (hR : ReachesOne x)
    (hle : firstHitT₁ x ≤ s + 1) :
    T₁^[s] x ≤ 2 ∧ T₁^[s + 4] x = T₁^[s] x := by
  have hhit := iterate_firstHitT₁_eq_one hx hR
  have hstep4 : T₁^[s + 4] x = T₁^[4] (T₁^[s] x) := by
    rw [Nat.add_comm s 4, Function.iterate_add_apply]
  by_cases h0 : firstHitT₁ x ≤ s
  · have hs_eq : T₁^[s] x = T₁^[s - firstHitT₁ x] 1 := by
      rw [← hhit, ← Function.iterate_add_apply, Nat.sub_add_cancel h0]
    rw [hstep4, hs_eq]
    rcases (iterate_T₁_one_two (s - firstHitT₁ x)).1 with h1 | h2
    · rw [h1]; exact ⟨by decide, by decide +kernel⟩
    · rw [h2]; exact ⟨by decide, by decide +kernel⟩
  · have h1 : firstHitT₁ x = s + 1 := by omega
    rw [h1, Function.iterate_succ_apply'] at hhit
    have hs2 : T₁^[s] x = 2 := T₁_eq_one_iff.mp hhit
    rw [hstep4, hs2]
    exact ⟨by decide, by decide +kernel⟩

/-- On any trajectory reaching `1`, `2 < T₁^[s] x` holds iff `s + 2 ≤ firstHitT₁ x`. -/
lemma two_lt_iterate_iff_add_two_le_firstHitT₁ {x s : ℕ} (hx : 0 < x) (hR : ReachesOne x) :
    2 < T₁^[s] x ↔ s + 2 ≤ firstHitT₁ x := by
  constructor
  · intro hgt
    by_contra hlt
    have hle : firstHitT₁ x ≤ s + 1 := by omega
    have h2 := (iterate_add_four_eq_of_firstHitT₁_le_add_one hx hR hle).1
    omega
  · intro hle
    have hpos := iterate_T₁_pos hx s
    have hne1 := iterate_ne_one_of_lt_firstHitT₁ hx hR (by omega : s < firstHitT₁ x)
    have hne2 : T₁^[s] x ≠ 2 := by
      intro hs2
      have hs1_eq1 : T₁^[s + 1] x = 1 := by
        rw [Function.iterate_succ_apply', hs2]
        decide
      exact iterate_ne_one_of_lt_firstHitT₁ hx hR (by omega : s + 1 < firstHitT₁ x) hs1_eq1
    omega

/-- **`W1763` §3 Eq. (3), Restricted Clock (`b(T₁^[s] x) - b(T₁^[s + 4] x) = 1_{τ ≥ s + 2}`).** -/
theorem windowGateOutside12_sub_eq_firstHit_clock (hP : N2630ProductBound)
    {L x : ℕ} (hL : 0 < L) (hx_lo : L ≤ x) (hx_hi : 9 * x < 10 * L)
    (hR : ReachesOne x) (s : ℕ) :
    windowGateOutside12 L s (T₁^[s] x) - windowGateOutside12 L s (T₁^[s + 4] x) =
      if s + 2 ≤ firstHitT₁ x then 1 else 0 := by
  have hx : 0 < x := lt_of_lt_of_le hL hx_lo
  by_cases hle1 : firstHitT₁ x ≤ s + 1
  · obtain ⟨_, heq4⟩ := iterate_add_four_eq_of_firstHitT₁_le_add_one hx hR hle1
    rw [heq4, sub_self, if_neg (by omega)]
  · have hge2 : s + 2 ≤ firstHitT₁ x := by omega
    rw [if_pos hge2]
    have hgt2_s : 2 < T₁^[s] x := (two_lt_iterate_iff_add_two_le_firstHitT₁ hx hR).mpr hge2
    have hPs : oddProduct x s < 3 / 2 :=
      lt_trans
        (hP x s
          (fun i hi => one_lt_iterate_of_lt_firstHitT₁ hx hR (by omega))
          (fun i j hij hj _ _ => iterate_ne_before_firstHitT₁ hx hR hij (by omega)))
        (by norm_num)
    have hg_s : windowGateOutside12 L s (T₁^[s] x) = 1 := by
      unfold windowGateOutside12
      rw [if_pos hgt2_s]
      exact windowGate_eq_one_of_product_lt hL hx_lo hx_hi hPs
    have hg_s4 : windowGateOutside12 L s (T₁^[s + 4] x) = 0 := by
      by_cases hle3 : firstHitT₁ x ≤ s + 3
      · have hnot_gt2 : ¬ (2 < T₁^[s + 4] x) := by
          rw [two_lt_iterate_iff_add_two_le_firstHitT₁ hx hR]
          omega
        unfold windowGateOutside12
        rw [if_neg hnot_gt2]
      · have hge4 : s + 4 ≤ firstHitT₁ x := by omega
        have hPs4 : oddProduct x (s + 4) < 3 / 2 :=
          lt_trans
            (hP x (s + 4)
              (fun i hi => one_lt_iterate_of_lt_firstHitT₁ hx hR (by omega))
              (fun i j hij hj _ _ => iterate_ne_before_firstHitT₁ hx hR hij (by omega)))
            (by norm_num)
        unfold windowGateOutside12
        split_ifs
        · exact windowGate_add_four_eq_zero_of_product_lt hL hx_lo hx_hi hPs4
        · rfl
    rw [hg_s, hg_s4]
    norm_num

/-- **`W1763` §3 Eq. (3), Full Unfiltered Clock (`f(T₁^[s] x) - f(T₁^[s + 4] x) = 1_{τ ≥ s + c_s}`).** -/
theorem windowGate_sub_eq_cutoffShift_clock (hP : N2630ProductBound)
    {L x : ℕ} (hL : 0 < L) (hx_lo : L ≤ x) (hx_hi : 9 * x < 10 * L)
    (hR : ReachesOne x) (s : ℕ) :
    windowGate L s (T₁^[s] x) - windowGate L s (T₁^[s + 4] x) =
      if s + cutoffShift L s ≤ firstHitT₁ x then 1 else 0 := by
  have hx : 0 < x := lt_of_lt_of_le hL hx_lo
  have hhit := iterate_firstHitT₁_eq_one hx hR
  have hc_lo := two_le_cutoffShift L s
  have hc_hi := cutoffShift_le_four L s
  by_cases hle1 : firstHitT₁ x ≤ s + 1
  · obtain ⟨_, heq4⟩ := iterate_add_four_eq_of_firstHitT₁_le_add_one hx hR hle1
    rw [heq4, sub_self, if_neg (by omega)]
  · by_cases hge4 : s + 4 ≤ firstHitT₁ x
    · have hPs4 : oddProduct x (s + 4) < 3 / 2 :=
        lt_trans
          (hP x (s + 4)
            (fun i hi => one_lt_iterate_of_lt_firstHitT₁ hx hR (by omega))
            (fun i j hij hj _ _ => iterate_ne_before_firstHitT₁ hx hR hij (by omega)))
          (by norm_num)
      have hPs : oddProduct x s < 3 / 2 :=
        lt_of_le_of_lt (oddProduct_mono hx (by omega : s ≤ s + 4)) hPs4
      rw [windowGate_eq_one_of_product_lt hL hx_lo hx_hi hPs,
        windowGate_add_four_eq_zero_of_product_lt hL hx_lo hx_hi hPs4,
        if_pos (by omega)]
      norm_num
    · have hPs : oddProduct x s < 3 / 2 :=
        lt_trans
          (hP x s
            (fun i hi => one_lt_iterate_of_lt_firstHitT₁ hx hR (by omega))
            (fun i j hij hj _ _ => iterate_ne_before_firstHitT₁ hx hR hij (by omega)))
          (by norm_num)
      have hg_s : windowGate L s (T₁^[s] x) = 1 :=
        windowGate_eq_one_of_product_lt hL hx_lo hx_hi hPs
      let q4 : ℚ := (4 * (2 : ℚ) ^ s) / (L : ℚ)
      have hq4_pos : 0 < q4 := by
        dsimp [q4]
        have : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL
        positivity
      obtain ⟨k, hk_lo, hk_hi⟩ := exists_rescale_into_one_three hq4_pos
      let u : ℚ := ternaryMantissa q4
      have hu_eq : u = q4 * (3 : ℚ) ^ k := ternaryMantissa_eq_of_bounds hq4_pos hk_lo hk_hi
      have hu_lo : (1 : ℚ) ≤ u := (ternaryMantissa_bounds hq4_pos).1
      have hu_hi : u < 3 := (ternaryMantissa_bounds hq4_pos).2
      have hcs_def : cutoffShift L s =
          2 + (if (4 / 3 : ℚ) ≤ u then 1 else 0) + (if (2 : ℚ) ≤ u then 1 else 0) := rfl
      by_cases h2 : firstHitT₁ x = s + 2
      · -- Boundary case τ = s + 2: states are 4 and 1
        have hs_lt : s < firstHitT₁ x := by omega
        have hne1 := iterate_ne_one_of_lt_firstHitT₁ hx hR hs_lt
        have hs4_eq1 : T₁^[s + 4] x = 1 := by
          rw [show s + 4 = 2 + (s + 2) by omega, Function.iterate_add_apply, ← h2, hhit]
          decide +kernel
        rw [h2, show s + 2 = (s + 1) + 1 by omega, Function.iterate_succ_apply'] at hhit
        have hs1_eq2 : T₁^[s + 1] x = 2 := T₁_eq_one_iff.mp hhit
        rw [Function.iterate_succ_apply'] at hs1_eq2
        have hs_eq4 : T₁^[s] x = 4 := by
          rcases T₁_eq_two_iff.mp hs1_eq2 with h_one | h_four
          · exact (hne1 h_one).elim
          · exact h_four
        have hu_lt53 : u < 5 / 3 := by
          have hg4 := hg_s
          rw [hs_eq4] at hg4
          unfold windowGate at hg4
          have hrew4 : ((2 : ℚ) ^ s * ((4 : ℕ) : ℚ)) / (L : ℚ) = q4 := by
            dsimp [q4]; ring
          rw [hrew4] at hg4
          split_ifs at hg4 with hc
          · exact hc.2.2
          · norm_num at hg4
        have hnot2 : ¬ ((2 : ℚ) ≤ u) := by linarith
        rw [hg_s, hs4_eq1, h2, hcs_def, if_neg hnot2, Nat.add_zero]
        have hrew1 : ((2 : ℚ) ^ s * ((1 : ℕ) : ℚ)) / (L : ℚ) = q4 / 4 := by
          dsimp [q4]; ring
        have hq1_pos : 0 < q4 / 4 := by positivity
        by_cases hu43 : (4 / 3 : ℚ) ≤ u
        · -- 4 / 3 ≤ u < 5 / 3: q₁ rescales to (3 / 4) u ∈ [1, 5 / 4) ⊂ [1, 5 / 3)
          rw [if_pos hu43, if_neg (by omega)]
          have hq1_scale : (q4 / 4) * (3 : ℚ) ^ (k + 1) = (3 / 4 : ℚ) * u := by
            rw [zpow_add_one₀ (by norm_num : (3 : ℚ) ≠ 0), hu_eq]
            ring
          have hm1 : ternaryMantissa (q4 / 4) = (3 / 4 : ℚ) * u := by
            rw [← hq1_scale]
            refine ternaryMantissa_eq_of_bounds hq1_pos (k := k + 1) ?_ ?_ <;>
              rw [hq1_scale] <;> linarith
          have hg1 : windowGate L s 1 = 1 := by
            unfold windowGate
            rw [hrew1, hm1, if_pos ⟨hL, by decide, by linarith⟩]
          rw [hg1]; norm_num
        · -- 1 ≤ u < 4 / 3: q₁ rescales to (9 / 4) u ∈ [9 / 4, 3) ⊂ [5 / 3, 3)
          rw [if_neg hu43, Nat.add_zero, if_pos (by omega)]
          have hq1_scale : (q4 / 4) * (3 : ℚ) ^ (k + 2) = (9 / 4 : ℚ) * u := by
            rw [zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0), hu_eq]
            norm_num; ring
          have hm1 : ternaryMantissa (q4 / 4) = (9 / 4 : ℚ) * u := by
            rw [← hq1_scale]
            refine ternaryMantissa_eq_of_bounds hq1_pos (k := k + 2) ?_ ?_ <;>
              rw [hq1_scale] <;> linarith
          have hg1 : windowGate L s 1 = 0 := by
            unfold windowGate
            rw [hrew1, hm1, if_neg (fun h => by linarith [h.2.2])]
          rw [hg1]; norm_num
      · -- Boundary case τ = s + 3: states are 8 and 2
        have h3 : firstHitT₁ x = s + 3 := by omega
        have hs1_lt : s + 1 < firstHitT₁ x := by omega
        have hne1 := iterate_ne_one_of_lt_firstHitT₁ hx hR hs1_lt
        have hs4_eq2 : T₁^[s + 4] x = 2 := by
          rw [show s + 4 = 1 + (s + 3) by omega, Function.iterate_add_apply, ← h3, hhit]
          decide +kernel
        rw [h3, show s + 3 = (s + 2) + 1 by omega, Function.iterate_succ_apply'] at hhit
        have hs2_eq2 : T₁^[s + 2] x = 2 := T₁_eq_one_iff.mp hhit
        rw [show s + 2 = (s + 1) + 1 by omega, Function.iterate_succ_apply'] at hs2_eq2
        have hs_eq8 : T₁^[s] x = 8 := by
          rcases T₁_eq_two_iff.mp hs2_eq2 with h_one | h_four
          · exact (hne1 h_one).elim
          · rw [Function.iterate_succ_apply'] at h_four
            exact T₁_eq_four_iff.mp h_four
        have hu_ge32 : (3 / 2 : ℚ) ≤ u := by
          by_contra hlt32
          have hg8 := hg_s
          rw [hs_eq8] at hg8
          unfold windowGate at hg8
          have hrew8 : ((2 : ℚ) ^ s * ((8 : ℕ) : ℚ)) / (L : ℚ) = 2 * q4 := by
            dsimp [q4]; ring
          have hq8_pos : 0 < 2 * q4 := by positivity
          have hq8_scale : (2 * q4) * (3 : ℚ) ^ k = 2 * u := by rw [hu_eq]; ring
          have hm8 : ternaryMantissa (2 * q4) = 2 * u := by
            rw [← hq8_scale]
            refine ternaryMantissa_eq_of_bounds hq8_pos (k := k) ?_ ?_ <;>
              rw [hq8_scale] <;> linarith
          rw [hrew8, hm8] at hg8
          split_ifs at hg8 with hc
          · linarith [hc.2.2]
          · norm_num at hg8
        have hu43 : (4 / 3 : ℚ) ≤ u := by linarith
        rw [hg_s, hs4_eq2, h3, hcs_def, if_pos hu43]
        have hrew2 : ((2 : ℚ) ^ s * ((2 : ℕ) : ℚ)) / (L : ℚ) = q4 / 2 := by
          dsimp [q4]; ring
        have hq2_pos : 0 < q4 / 2 := by positivity
        by_cases hu2 : (2 : ℚ) ≤ u
        · -- 2 ≤ u < 3: q₂ rescales to u / 2 ∈ [1, 3 / 2) ⊂ [1, 5 / 3)
          rw [if_pos hu2, if_neg (by omega)]
          have hq2_scale : (q4 / 2) * (3 : ℚ) ^ k = u / 2 := by rw [hu_eq]; ring
          have hm2 : ternaryMantissa (q4 / 2) = u / 2 := by
            rw [← hq2_scale]
            refine ternaryMantissa_eq_of_bounds hq2_pos (k := k) ?_ ?_ <;>
              rw [hq2_scale] <;> linarith
          have hg2 : windowGate L s 2 = 1 := by
            unfold windowGate
            rw [hrew2, hm2, if_pos ⟨hL, by decide, by linarith⟩]
          rw [hg2]; norm_num
        · -- 3 / 2 ≤ u < 2: q₂ rescales to (3 / 2) u ∈ [9 / 4, 3) ⊂ [5 / 3, 3)
          rw [if_neg hu2, Nat.add_zero, if_pos (by omega)]
          have hq2_scale : (q4 / 2) * (3 : ℚ) ^ (k + 1) = (3 / 2 : ℚ) * u := by
            rw [zpow_add_one₀ (by norm_num : (3 : ℚ) ≠ 0), hu_eq]
            ring
          have hm2 : ternaryMantissa (q4 / 2) = (3 / 2 : ℚ) * u := by
            rw [← hq2_scale]
            refine ternaryMantissa_eq_of_bounds hq2_pos (k := k + 1) ?_ ?_ <;>
              rw [hq2_scale] <;> linarith
          have hg2 : windowGate L s 2 = 0 := by
            unfold windowGate
            rw [hrew2, hm2, if_neg (fun h => by linarith [h.2.2])]
          rw [hg2]; norm_num

/-! ## §3. Quantitative 485-Step Repeated-Segment Bound Through `183.3B` Steps (`W1763` §§1–2) -/

/-- The verified floor `F = 2 ^ 36` from `W1763` §§1–2 (`N2630`). -/
abbrev floorF : ℕ := 2 ^ 36

/-- The horizon `H = 183,300,000,000` guaranteed departures from `W1763` §§1–2. -/
abbrev horizonH : ℕ := 183300000000

/-- The small upward phase shift `D = 1 + 10 ^ (-8)` from `W1763` §2. -/
abbrev shiftD : ℚ := 1 + 1 / 100000000

/-- Normalized reciprocal height `u_i = F / T₁^[i] x` along the `T₁`-trajectory of `x`. -/
def recipFloorRatio (x i : ℕ) : ℚ :=
  (floorF : ℚ) / (T₁^[i] x : ℚ)

/-- Odd-departure sum `S_o = ∑_{i < n, T₁^[i] x odd} u_i`. -/
def oddRecipSum (x n : ℕ) : ℚ :=
  ∑ i ∈ (Finset.range n).filter (fun i => T₁^[i] x % 2 = 1), recipFloorRatio x i

/-- Even-departure sum `S_e = ∑_{i < n, T₁^[i] x even} u_i`. -/
def evenRecipSum (x n : ℕ) : ℚ :=
  ∑ i ∈ (Finset.range n).filter (fun i => T₁^[i] x % 2 = 0), recipFloorRatio x i

lemma oddRecipSum_add_evenRecipSum (x n : ℕ) :
    oddRecipSum x n + evenRecipSum x n = ∑ i ∈ Finset.range n, recipFloorRatio x i := by
  unfold oddRecipSum evenRecipSum
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Nat.mod_two_eq_zero_or_one (T₁^[i] x) with h | h <;> simp [h]

lemma recipFloorRatio_le_one {x i : ℕ} (hF : floorF ≤ T₁^[i] x) :
    recipFloorRatio x i ≤ 1 := by
  unfold recipFloorRatio
  have hpos : (0 : ℚ) < (T₁^[i] x : ℚ) := by
    have : 0 < floorF := by decide
    exact_mod_cast lt_of_lt_of_le this hF
  rw [div_le_one hpos]
  exact_mod_cast hF

lemma recipFloorRatio_step_bound {x : ℕ} (hx : 0 < x) (i : ℕ) :
    (if T₁^[i] x % 2 = 1 then (1 / 3 : ℚ) * recipFloorRatio x i else -recipFloorRatio x i) ≤
      recipFloorRatio x i - recipFloorRatio x (i + 1) := by
  unfold recipFloorRatio
  have hstep : T₁^[i + 1] x = T₁ (T₁^[i] x) := Function.iterate_succ_apply' T₁ i x
  rw [hstep]
  let y := T₁^[i] x
  have hy_pos : 0 < y := iterate_T₁_pos hx i
  have hyQ_pos : (0 : ℚ) < (y : ℚ) := by exact_mod_cast hy_pos
  have hFQ_pos : (0 : ℚ) < (floorF : ℚ) := by positivity
  change (if y % 2 = 1 then (1 / 3 : ℚ) * ((floorF : ℚ) / (y : ℚ)) else -((floorF : ℚ) / (y : ℚ))) ≤
    (floorF : ℚ) / (y : ℚ) - (floorF : ℚ) / (T₁ y : ℚ)
  rcases Nat.mod_two_eq_zero_or_one y with hev | hodd
  · rw [if_neg (by omega), T₁_even hev]
    have hdiv : y / 2 * 2 = y := by omega
    have hdivQ : ((y / 2 : ℕ) : ℚ) = (y : ℚ) / 2 := by
      have hcast : ((y / 2 : ℕ) : ℚ) * 2 = (y : ℚ) := by exact_mod_cast hdiv
      linarith
    rw [hdivQ]
    have hy_ne : (y : ℚ) ≠ 0 := hyQ_pos.ne'
    field_simp
    linarith
  · rw [if_pos hodd, T₁_odd hodd]
    have hdiv : (3 * y + 1) / 2 * 2 = 3 * y + 1 := by omega
    have hdivQ : (((3 * y + 1) / 2 : ℕ) : ℚ) = (3 * (y : ℚ) + 1) / 2 := by
      have hcast : (((3 * y + 1) / 2 : ℕ) : ℚ) * 2 = 3 * (y : ℚ) + 1 := by exact_mod_cast hdiv
      linarith
    rw [hdivQ]
    have hTy_pos : (0 : ℚ) < (3 * (y : ℚ) + 1) / 2 := by linarith
    have hlt : (floorF : ℚ) / ((3 * (y : ℚ) + 1) / 2) ≤ (2 / 3 : ℚ) * ((floorF : ℚ) / (y : ℚ)) := by
      have hrew : (2 / 3 : ℚ) * ((floorF : ℚ) / (y : ℚ)) = (floorF : ℚ) / ((3 * (y : ℚ)) / 2) := by
        field_simp
      rw [hrew]
      exact div_le_div_of_nonneg_left hFQ_pos.le (by positivity) (by linarith)
    linarith

/-- **`W1763` §2 Eq. (2) — Odd-vs-Total Reciprocal Balance Along Any Trajectory Above `F`.**
For every `x > 0` and every `n : ℕ` with `∀ i < n, F ≤ T₁^[i] x`,
`oddRecipSum x n ≤ (3 / 4) * (oddRecipSum x n + evenRecipSum x n + 1)`. -/
theorem four_mul_oddRecipSum_le {x n : ℕ} (hx : 0 < x)
    (hF : ∀ i < n, floorF ≤ T₁^[i] x) :
    4 * oddRecipSum x n ≤ 3 * (oddRecipSum x n + evenRecipSum x n + 1) := by
  rcases n with _ | m
  · simp [oddRecipSum, evenRecipSum]
  · have htele : ∑ i ∈ Finset.range (m + 1),
        (recipFloorRatio x i - recipFloorRatio x (i + 1)) =
        recipFloorRatio x 0 - recipFloorRatio x (m + 1) := by
      have h := Finset.sum_range_sub' (recipFloorRatio x) (m + 1)
      linarith
    have hsum_step : (1 / 3 : ℚ) * oddRecipSum x (m + 1) - evenRecipSum x (m + 1) ≤
        ∑ i ∈ Finset.range (m + 1), (recipFloorRatio x i - recipFloorRatio x (i + 1)) := by
      unfold oddRecipSum evenRecipSum
      rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hstep := recipFloorRatio_step_bound hx i
      rcases Nat.mod_two_eq_zero_or_one (T₁^[i] x) with h | h <;> simp [h] at hstep ⊢ <;>
        linarith
    have hu0 : recipFloorRatio x 0 ≤ 1 := recipFloorRatio_le_one (hF 0 (Nat.zero_lt_succ m))
    have hun_pos : 0 < recipFloorRatio x (m + 1) := by
      unfold recipFloorRatio
      have : (0 : ℚ) < (T₁^[m + 1] x : ℚ) := by exact_mod_cast iterate_T₁_pos hx (m + 1)
      positivity
    linarith

/-- Within any block of `i` departures at or above `F`, `(1 - i / (3F)) * oddProduct y i ≤ 1`. -/
lemma one_sub_mul_oddProduct_le_one {y : ℕ} :
    ∀ i : ℕ, (∀ j < i, floorF ≤ T₁^[j] y) →
      (1 - (i : ℚ) / (3 * (floorF : ℚ))) * oddProduct y i ≤ 1 := by
  intro i
  induction i with
  | zero =>
    intro _
    simp
  | succ i ih =>
    intro hF
    have ih' := ih (fun j hj => hF j (Nat.lt_succ_of_lt hj))
    have hy0 : 0 < y := by
      have h0 := hF 0 (Nat.zero_lt_succ i)
      have : 0 < floorF := by decide
      exact lt_of_lt_of_le this h0
    have hPi_nonneg : (0 : ℚ) ≤ oddProduct y i :=
      le_trans (by norm_num) (one_le_oddProduct hy0 i)
    rw [oddProduct_succ]
    split_ifs with hodd
    · have hyi_ge : (floorF : ℚ) ≤ (T₁^[i] y : ℚ) := by
        exact_mod_cast hF i (Nat.lt_succ_self i)
      have hFQ_pos : (0 : ℚ) < (floorF : ℚ) := by positivity
      have hfac_le : 1 + 1 / (3 * (T₁^[i] y : ℚ)) ≤ 1 + 1 / (3 * (floorF : ℚ)) := by
        have hdiv : 1 / (3 * (T₁^[i] y : ℚ)) ≤ 1 / (3 * (floorF : ℚ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
        linarith
      by_cases hpos : 0 ≤ 1 - ((i + 1 : ℕ) : ℚ) / (3 * (floorF : ℚ))
      · have hpoly :
            (1 - ((i + 1 : ℕ) : ℚ) / (3 * (floorF : ℚ))) * (1 + 1 / (3 * (floorF : ℚ))) ≤
              1 - (i : ℚ) / (3 * (floorF : ℚ)) := by
          push_cast
          have hnonneg : (0 : ℚ) ≤ ((i : ℚ) + 1) / ((3 * (floorF : ℚ)) ^ 2) := by positivity
          have hid :
              (1 - ((i : ℚ) + 1) / (3 * (floorF : ℚ))) * (1 + 1 / (3 * (floorF : ℚ))) =
                (1 - (i : ℚ) / (3 * (floorF : ℚ))) - ((i : ℚ) + 1) / ((3 * (floorF : ℚ)) ^ 2) := by
            have hne : (3 * (floorF : ℚ)) ≠ 0 := by positivity
            field_simp
            ring
          linarith
        calc (1 - ((i + 1 : ℕ) : ℚ) / (3 * (floorF : ℚ))) *
              (oddProduct y i * (1 + 1 / (3 * (T₁^[i] y : ℚ))))
            ≤ (1 - ((i + 1 : ℕ) : ℚ) / (3 * (floorF : ℚ))) *
              (oddProduct y i * (1 + 1 / (3 * (floorF : ℚ)))) := by
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hfac_le hPi_nonneg) hpos
          _ = ((1 - ((i + 1 : ℕ) : ℚ) / (3 * (floorF : ℚ))) *
                (1 + 1 / (3 * (floorF : ℚ)))) * oddProduct y i := by ring
          _ ≤ (1 - (i : ℚ) / (3 * (floorF : ℚ))) * oddProduct y i :=
                mul_le_mul_of_nonneg_right hpoly hPi_nonneg
          _ ≤ 1 := ih'
      · have hfac_pos : (0 : ℚ) ≤ 1 + 1 / (3 * (T₁^[i] y : ℚ)) := by
          have : (0 : ℚ) < (T₁^[i] y : ℚ) := lt_of_lt_of_le hFQ_pos hyi_ge
          positivity
        have hprod_nonneg : (0 : ℚ) ≤ oddProduct y i * (1 + 1 / (3 * (T₁^[i] y : ℚ))) :=
          mul_nonneg hPi_nonneg hfac_pos
        have hneg : 1 - ((i + 1 : ℕ) : ℚ) / (3 * (floorF : ℚ)) ≤ 0 := le_of_not_ge hpos
        have hle0 : (1 - ((i + 1 : ℕ) : ℚ) / (3 * (floorF : ℚ))) *
            (oddProduct y i * (1 + 1 / (3 * (T₁^[i] y : ℚ)))) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hneg hprod_nonneg
        linarith
    · rw [mul_one]
      have hle_coeff :
          1 - ((i + 1 : ℕ) : ℚ) / (3 * (floorF : ℚ)) ≤ 1 - (i : ℚ) / (3 * (floorF : ℚ)) := by
        push_cast
        have : (0 : ℚ) ≤ 1 / (3 * (floorF : ℚ)) := by positivity
        have hid : 1 - ((i : ℚ) + 1) / (3 * (floorF : ℚ)) =
            (1 - (i : ℚ) / (3 * (floorF : ℚ))) - 1 / (3 * (floorF : ℚ)) := by ring
        linarith
      exact le_trans (mul_le_mul_of_nonneg_right hle_coeff hPi_nonneg) ih'

/-- Every partial product within a 485-step block above `F = 2 ^ 36` satisfies
`oddProduct y i < D = 1 + 10 ^ (-8)`. -/
lemma oddProduct_lt_shiftD_of_lt_485 {y i : ℕ} (hi : i < 485)
    (hF : ∀ j < i, floorF ≤ T₁^[j] y) :
    oddProduct y i < shiftD := by
  have h1 := one_sub_mul_oddProduct_le_one i hF
  have hi_le : (i : ℚ) ≤ 485 := by exact_mod_cast le_of_lt hi
  have hPi_pos : (0 : ℚ) < oddProduct y i := by
    rcases i with _ | m
    · simp
    · have hy0 : 0 < y := by
        have h0 := hF 0 (Nat.zero_lt_succ m)
        have : 0 < floorF := by decide
        exact lt_of_lt_of_le this h0
      exact lt_of_lt_of_le (by norm_num) (one_le_oddProduct hy0 (m + 1))
  have hc_pos : (0 : ℚ) < 1 - 485 / (3 * (floorF : ℚ)) := by
    unfold floorF; norm_num
  have hc_le : 1 - 485 / (3 * (floorF : ℚ)) ≤ 1 - (i : ℚ) / (3 * (floorF : ℚ)) := by
    have hdiv : (i : ℚ) / (3 * (floorF : ℚ)) ≤ 485 / (3 * (floorF : ℚ)) :=
      div_le_div_of_nonneg_right hi_le (by positivity)
    linarith
  have hmul : (1 - 485 / (3 * (floorF : ℚ))) * oddProduct y i ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right hc_le hPi_pos.le) h1
  have hinv_lt : 1 / (1 - 485 / (3 * (floorF : ℚ))) < shiftD := by
    unfold floorF shiftD; norm_num
  have hle_inv : oddProduct y i ≤ 1 / (1 - 485 / (3 * (floorF : ℚ))) := by
    rw [le_div_iff₀' hc_pos]
    exact hmul
  exact lt_of_le_of_lt hle_inv hinv_lt

/-- **`W1763` §2 Individual Within-Block Phase Bound**:
`u_i ≤ D / ternaryMantissa (((y / F) * D) / 2 ^ i)` for every `0 ≤ i < 485` in a block above `F`. -/
lemma recipFloorRatio_le_shiftD_div_mantissa {y i : ℕ} (hi : i < 485)
    (hF : ∀ j < 485, floorF ≤ T₁^[j] y) :
    recipFloorRatio y i ≤
      shiftD / ternaryMantissa ((((y : ℚ) / (floorF : ℚ)) * shiftD) / (2 : ℚ) ^ i) := by
  have hy0 : 0 < y := by
    have h0 := hF 0 (by decide)
    have : 0 < floorF := by decide
    exact lt_of_lt_of_le this h0
  have hyi_ge : (floorF : ℚ) ≤ (T₁^[i] y : ℚ) := by exact_mod_cast hF i hi
  have hFQ_pos : (0 : ℚ) < (floorF : ℚ) := by positivity
  have hyi_pos : (0 : ℚ) < (T₁^[i] y : ℚ) := lt_of_lt_of_le hFQ_pos hyi_ge
  have hPi_lo : (1 : ℚ) ≤ oddProduct y i := one_le_oddProduct hy0 i
  have hPi_hi : oddProduct y i < shiftD :=
    oddProduct_lt_shiftD_of_lt_485 hi (fun j hj => hF j (lt_trans hj hi))
  have hPi_pos : (0 : ℚ) < oddProduct y i := lt_of_lt_of_le (by norm_num) hPi_lo
  let R : ℚ := ((T₁^[i] y : ℚ) / (floorF : ℚ)) * (shiftD / oddProduct y i)
  have hR_ge1 : (1 : ℚ) ≤ R := by
    have h1 : (1 : ℚ) ≤ (T₁^[i] y : ℚ) / (floorF : ℚ) := (one_le_div hFQ_pos).mpr hyi_ge
    have h2 : (1 : ℚ) ≤ shiftD / oddProduct y i := (one_le_div hPi_pos).mpr hPi_hi.le
    calc (1 : ℚ) = 1 * 1 := by norm_num
      _ ≤ R := mul_le_mul h1 h2 (by norm_num) (by linarith)
  let q0 : ℚ := (((y : ℚ) / (floorF : ℚ)) * shiftD) / (2 : ℚ) ^ i
  have hq0_pos : 0 < q0 := by
    dsimp [q0, shiftD]
    have : (0 : ℚ) < (y : ℚ) := by exact_mod_cast hy0
    positivity
  have hR_eq : R = q0 * (3 : ℚ) ^ Collatz.Cycles.oddCount y i := by
    dsimp [R, q0]
    rw [iterate_T₁_eq_mul_oddProduct hy0 i]
    have hPi_ne : oddProduct y i ≠ 0 := hPi_pos.ne'
    have hF_ne : (floorF : ℚ) ≠ 0 := hFQ_pos.ne'
    have h2i_ne : (2 : ℚ) ^ i ≠ 0 := pow_ne_zero i (by norm_num)
    field_simp
  have hm_le : ternaryMantissa q0 ≤ ((T₁^[i] y : ℚ) / (floorF : ℚ)) * shiftD := by
    calc ternaryMantissa q0 = ternaryMantissa R := by
            rw [hR_eq, ternaryMantissa_mul_pow hq0_pos]
      _ ≤ R := ternaryMantissa_le_self_of_one_le hR_ge1
      _ = (((T₁^[i] y : ℚ) / (floorF : ℚ)) * shiftD) / oddProduct y i := by dsimp [R]; ring
      _ ≤ (((T₁^[i] y : ℚ) / (floorF : ℚ)) * shiftD) / 1 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hPi_lo
      _ = ((T₁^[i] y : ℚ) / (floorF : ℚ)) * shiftD := div_one _
  have hm_pos : 0 < ternaryMantissa q0 :=
    lt_of_lt_of_le (by norm_num) (ternaryMantissa_bounds hq0_pos).1
  rw [le_div_iff₀ hm_pos]
  unfold recipFloorRatio
  calc ((floorF : ℚ) / (T₁^[i] y : ℚ)) * ternaryMantissa q0
      ≤ ((floorF : ℚ) / (T₁^[i] y : ℚ)) * (((T₁^[i] y : ℚ) / (floorF : ℚ)) * shiftD) :=
        mul_le_mul_of_nonneg_left hm_le (by positivity)
    _ = shiftD := by
        have h1 : (floorF : ℚ) ≠ 0 := hFQ_pos.ne'
        have h2 : (T₁^[i] y : ℚ) ≠ 0 := hyi_pos.ne'
        field_simp

/-! ### Kernel Certification of the 485-Phase Reciprocal Envelope (`check_four_steps.py`) -/

/-- The 485 pairs `(i, e_i)` (`0 ≤ i < 485`, `2 ^ i ≤ 3 ^ e_i < 3 * 2 ^ i`) sorted in strictly
increasing order of `m(2 ^ (-i)) = 3 ^ e_i / 2 ^ i`. -/
def sortedPhaseIE : List (ℕ × ℕ) :=
  [ (0, 0), (84, 53), (168, 106), (252, 159), (336, 212), (420, 265), (19, 12), (103, 65),
    (187, 118), (271, 171), (355, 224), (439, 277), (38, 24), (122, 77), (206, 130),
    (290, 183), (374, 236), (458, 289), (57, 36), (141, 89), (225, 142), (309, 195),
    (393, 248), (477, 301), (76, 48), (160, 101), (244, 154), (328, 207), (412, 260), (11, 7),
    (95, 60), (179, 113), (263, 166), (347, 219), (431, 272), (30, 19), (114, 72), (198, 125),
    (282, 178), (366, 231), (450, 284), (49, 31), (133, 84), (217, 137), (301, 190),
    (385, 243), (469, 296), (68, 43), (152, 96), (236, 149), (320, 202), (404, 255), (3, 2),
    (87, 55), (171, 108), (255, 161), (339, 214), (423, 267), (22, 14), (106, 67), (190, 120),
    (274, 173), (358, 226), (442, 279), (41, 26), (125, 79), (209, 132), (293, 185),
    (377, 238), (461, 291), (60, 38), (144, 91), (228, 144), (312, 197), (396, 250),
    (480, 303), (79, 50), (163, 103), (247, 156), (331, 209), (415, 262), (14, 9), (98, 62),
    (182, 115), (266, 168), (350, 221), (434, 274), (33, 21), (117, 74), (201, 127),
    (285, 180), (369, 233), (453, 286), (52, 33), (136, 86), (220, 139), (304, 192),
    (388, 245), (472, 298), (71, 45), (155, 98), (239, 151), (323, 204), (407, 257), (6, 4),
    (90, 57), (174, 110), (258, 163), (342, 216), (426, 269), (25, 16), (109, 69), (193, 122),
    (277, 175), (361, 228), (445, 281), (44, 28), (128, 81), (212, 134), (296, 187),
    (380, 240), (464, 293), (63, 40), (147, 93), (231, 146), (315, 199), (399, 252),
    (483, 305), (82, 52), (166, 105), (250, 158), (334, 211), (418, 264), (17, 11), (101, 64),
    (185, 117), (269, 170), (353, 223), (437, 276), (36, 23), (120, 76), (204, 129),
    (288, 182), (372, 235), (456, 288), (55, 35), (139, 88), (223, 141), (307, 194),
    (391, 247), (475, 300), (74, 47), (158, 100), (242, 153), (326, 206), (410, 259), (9, 6),
    (93, 59), (177, 112), (261, 165), (345, 218), (429, 271), (28, 18), (112, 71), (196, 124),
    (280, 177), (364, 230), (448, 283), (47, 30), (131, 83), (215, 136), (299, 189),
    (383, 242), (467, 295), (66, 42), (150, 95), (234, 148), (318, 201), (402, 254), (1, 1),
    (85, 54), (169, 107), (253, 160), (337, 213), (421, 266), (20, 13), (104, 66), (188, 119),
    (272, 172), (356, 225), (440, 278), (39, 25), (123, 78), (207, 131), (291, 184),
    (375, 237), (459, 290), (58, 37), (142, 90), (226, 143), (310, 196), (394, 249),
    (478, 302), (77, 49), (161, 102), (245, 155), (329, 208), (413, 261), (12, 8), (96, 61),
    (180, 114), (264, 167), (348, 220), (432, 273), (31, 20), (115, 73), (199, 126),
    (283, 179), (367, 232), (451, 285), (50, 32), (134, 85), (218, 138), (302, 191),
    (386, 244), (470, 297), (69, 44), (153, 97), (237, 150), (321, 203), (405, 256), (4, 3),
    (88, 56), (172, 109), (256, 162), (340, 215), (424, 268), (23, 15), (107, 68), (191, 121),
    (275, 174), (359, 227), (443, 280), (42, 27), (126, 80), (210, 133), (294, 186),
    (378, 239), (462, 292), (61, 39), (145, 92), (229, 145), (313, 198), (397, 251),
    (481, 304), (80, 51), (164, 104), (248, 157), (332, 210), (416, 263), (15, 10), (99, 63),
    (183, 116), (267, 169), (351, 222), (435, 275), (34, 22), (118, 75), (202, 128),
    (286, 181), (370, 234), (454, 287), (53, 34), (137, 87), (221, 140), (305, 193),
    (389, 246), (473, 299), (72, 46), (156, 99), (240, 152), (324, 205), (408, 258), (7, 5),
    (91, 58), (175, 111), (259, 164), (343, 217), (427, 270), (26, 17), (110, 70), (194, 123),
    (278, 176), (362, 229), (446, 282), (45, 29), (129, 82), (213, 135), (297, 188),
    (381, 241), (465, 294), (64, 41), (148, 94), (232, 147), (316, 200), (400, 253),
    (484, 306), (83, 53), (167, 106), (251, 159), (335, 212), (419, 265), (18, 12), (102, 65),
    (186, 118), (270, 171), (354, 224), (438, 277), (37, 24), (121, 77), (205, 130),
    (289, 183), (373, 236), (457, 289), (56, 36), (140, 89), (224, 142), (308, 195),
    (392, 248), (476, 301), (75, 48), (159, 101), (243, 154), (327, 207), (411, 260), (10, 7),
    (94, 60), (178, 113), (262, 166), (346, 219), (430, 272), (29, 19), (113, 72), (197, 125),
    (281, 178), (365, 231), (449, 284), (48, 31), (132, 84), (216, 137), (300, 190),
    (384, 243), (468, 296), (67, 43), (151, 96), (235, 149), (319, 202), (403, 255), (2, 2),
    (86, 55), (170, 108), (254, 161), (338, 214), (422, 267), (21, 14), (105, 67), (189, 120),
    (273, 173), (357, 226), (441, 279), (40, 26), (124, 79), (208, 132), (292, 185),
    (376, 238), (460, 291), (59, 38), (143, 91), (227, 144), (311, 197), (395, 250),
    (479, 303), (78, 50), (162, 103), (246, 156), (330, 209), (414, 262), (13, 9), (97, 62),
    (181, 115), (265, 168), (349, 221), (433, 274), (32, 21), (116, 74), (200, 127),
    (284, 180), (368, 233), (452, 286), (51, 33), (135, 86), (219, 139), (303, 192),
    (387, 245), (471, 298), (70, 45), (154, 98), (238, 151), (322, 204), (406, 257), (5, 4),
    (89, 57), (173, 110), (257, 163), (341, 216), (425, 269), (24, 16), (108, 69), (192, 122),
    (276, 175), (360, 228), (444, 281), (43, 28), (127, 81), (211, 134), (295, 187),
    (379, 240), (463, 293), (62, 40), (146, 93), (230, 146), (314, 199), (398, 252),
    (482, 305), (81, 52), (165, 105), (249, 158), (333, 211), (417, 264), (16, 11), (100, 64),
    (184, 117), (268, 170), (352, 223), (436, 276), (35, 23), (119, 76), (203, 129),
    (287, 182), (371, 235), (455, 288), (54, 35), (138, 88), (222, 141), (306, 194),
    (390, 247), (474, 300), (73, 47), (157, 100), (241, 153), (325, 206), (409, 259), (8, 6),
    (92, 59), (176, 112), (260, 165), (344, 218), (428, 271), (27, 18), (111, 71), (195, 124),
    (279, 177), (363, 230), (447, 283), (46, 30), (130, 83), (214, 136), (298, 189),
    (382, 242), (466, 295), (65, 42), (149, 95), (233, 148), (317, 201), (401, 254) ]

/-- Range and base-3 bracket check `i < 485`, `e ≤ 306`, `2 ^ i ≤ 3 ^ e < 3 * 2 ^ i`. -/
def validEntry (p : ℕ × ℕ) : Bool :=
  decide (p.1 < 485) && decide (p.2 ≤ 306) &&
  decide (2 ^ p.1 ≤ 3 ^ p.2) && decide (3 ^ p.2 < 3 * 2 ^ p.1)

/-- Integer-scaled mantissa and reciprocal mantissa `(2 ^ 484 * m_i, 3 ^ 306 / m_i)`. -/
def entryAC (p : ℕ × ℕ) : ℕ × ℕ :=
  (3 ^ p.2 * 2 ^ (484 - p.1), 2 ^ p.1 * 3 ^ (306 - p.2))

/-- Decidable check that the first components of a list of pairs are strictly increasing. -/
def isStrictlyIncreasingFirst : List (ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (x.1 < y.1) && isStrictlyIncreasingFirst (y :: rest)

/-- Sum of second projections of a list of `(a, c)` pairs. -/
def sumSecond : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, c) :: rest => c + sumSecond rest

/-- Exact integer sweep of all 485 jump endpoints `(3 / 4) * D * M < 456 / 1000`. -/
def sweepPairs (rhs : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], _ => true
  | (a, c) :: rest, W =>
    decide (12500000125 * a * W < rhs) && sweepPairs rhs rest (W - 2 * c)

/-- Combined `O(485)` pure-integer decision predicate certifying `W1763` §2 (`horizon()`). -/
def checkAll485 : Bool :=
  let ac := sortedPhaseIE.map entryAC
  let sumC := sumSecond ac
  let rhs := 11058000000000 * 2 ^ 484 * 3 ^ 306
  (sortedPhaseIE.length == 485) &&
  sortedPhaseIE.all validEntry &&
  isStrictlyIncreasingFirst ac &&
  sweepPairs rhs ac (3 * sumC)

/-- **Kernel Replay of `check_four_steps.py` (`horizon()` 485-Phase Rational Envelope).** -/
theorem checkAll485_true : checkAll485 = true := by decide +kernel

private lemma pairwise_lt_of_isStrictlyIncreasingFirst :
    ∀ L : List (ℕ × ℕ), isStrictlyIncreasingFirst L = true →
      L.Pairwise (fun u v => u.1 < v.1)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
  | x :: y :: rest, h => by
    simp only [isStrictlyIncreasingFirst, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_lt_of_isStrictlyIncreasingFirst (y :: rest) h.2
    refine List.Pairwise.cons (fun z hz => ?_) ih
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp ih).1 z hz')

private lemma validEntry_spec {p : ℕ × ℕ} (hv : validEntry p = true) :
    p.1 < 485 ∧ p.2 ≤ 306 ∧ 2 ^ p.1 ≤ 3 ^ p.2 ∧ 3 ^ p.2 < 3 * 2 ^ p.1 := by
  unfold validEntry at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  exact ⟨hv.1.1.1, hv.1.1.2, hv.1.2, hv.2⟩

private lemma validEntry_unique_exp {p q : ℕ × ℕ}
    (hp : validEntry p = true) (hq : validEntry q = true) (hi : p.1 = q.1) :
    p = q := by
  obtain ⟨_, _, hp_lo, hp_hi⟩ := validEntry_spec hp
  obtain ⟨_, _, hq_lo, hq_hi⟩ := validEntry_spec hq
  rw [hi] at hp_lo hp_hi
  have he : p.2 = q.2 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 3 * 3 ^ p.2 ≤ 3 ^ q.2 := by
        calc 3 * 3 ^ p.2 = 3 ^ (p.2 + 1) := by rw [pow_succ]; ring
          _ ≤ 3 ^ q.2 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have hpow : 3 * 3 ^ q.2 ≤ 3 ^ p.2 := by
        calc 3 * 3 ^ q.2 = 3 ^ (q.2 + 1) := by rw [pow_succ]; ring
          _ ≤ 3 ^ p.2 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  cases p; cases q
  dsimp at hi he
  subst hi; subst he
  rfl

private lemma nodup_map_sum_eq_sum_toFinset (f : ℕ → ℚ) :
    ∀ L : List ℕ, L.Nodup → (L.map f).sum = ∑ i ∈ L.toFinset, f i
  | [], _ => by simp
  | x :: xs, hnd => by
    obtain ⟨hx_not_mem, hnd_xs⟩ := List.nodup_cons.mp hnd
    have hx_not_fin : x ∉ xs.toFinset := by simp [hx_not_mem]
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert hx_not_fin, nodup_map_sum_eq_sum_toFinset f xs hnd_xs]

/-- Weighted integer-scaled reciprocal contribution of an `(a, c)` pair at threshold `X`. -/
private def weightTerm (X : ℚ) (ac : ℕ × ℕ) : ℚ :=
  if (ac.1 : ℚ) < X then (ac.2 : ℚ) else 3 * (ac.2 : ℚ)

private lemma map_weightTerm_eq_three_mul_sumSecond {X : ℚ} :
    ∀ L : List (ℕ × ℕ), (∀ p ∈ L, X ≤ (p.1 : ℚ)) →
      (L.map (weightTerm X)).sum = 3 * (sumSecond L : ℚ)
  | [], _ => by simp [sumSecond]
  | (a, c) :: rest, hall => by
    have ha : ¬ ((a : ℚ) < X) := not_lt.mpr (hall (a, c) List.mem_cons_self)
    have hrest := map_weightTerm_eq_three_mul_sumSecond rest
      (fun p hp => hall p (List.mem_cons_of_mem _ hp))
    simp only [List.map_cons, List.sum_cons, weightTerm, if_neg ha, sumSecond, hrest]
    push_cast
    ring

private lemma sweepPairs_bound {rhs : ℕ} {X : ℚ} (hX_pos : 0 < X) :
    ∀ (rest : List (ℕ × ℕ)) (preSum : ℕ),
      isStrictlyIncreasingFirst rest = true →
      sweepPairs rhs rest (preSum + 3 * sumSecond rest) = true →
      12500000125 * X * ((preSum + sumSecond rest : ℕ) : ℚ) < (rhs : ℚ) →
      12500000125 * X * ((preSum : ℚ) + (rest.map (weightTerm X)).sum) < (rhs : ℚ)
  | [], preSum, _, _, hend => by
    simpa [sumSecond] using hend
  | (a, c) :: tail, preSum, hinc, hsweep, hend => by
    by_cases hlt : (a : ℚ) < X
    · have hinc_tail : isStrictlyIncreasingFirst tail = true := by
        rcases tail with _ | ⟨y, r⟩
        · rfl
        · simp only [isStrictlyIncreasingFirst, Bool.and_eq_true] at hinc
          exact hinc.2
      simp only [sweepPairs, Bool.and_eq_true, decide_eq_true_eq] at hsweep
      have hW_eq : preSum + 3 * sumSecond ((a, c) :: tail) - 2 * c =
          (preSum + c) + 3 * sumSecond tail := by
        dsimp [sumSecond]; omega
      rw [hW_eq] at hsweep
      have hend' : 12500000125 * X * (((preSum + c) + sumSecond tail : ℕ) : ℚ) < (rhs : ℚ) := by
        have hsum_eq : (preSum + c) + sumSecond tail = preSum + sumSecond ((a, c) :: tail) := by
          dsimp [sumSecond]; omega
        rwa [hsum_eq]
      have ih := sweepPairs_bound hX_pos tail (preSum + c) hinc_tail hsweep.2 hend'
      simp only [List.map_cons, List.sum_cons, weightTerm, if_pos hlt]
      have hrew : (preSum : ℚ) + ((c : ℚ) + (tail.map (weightTerm X)).sum) =
          ((preSum + c : ℕ) : ℚ) + (tail.map (weightTerm X)).sum := by
        push_cast; ring
      rw [hrew]
      exact ih
    · have hX_le_a : X ≤ (a : ℚ) := le_of_not_gt hlt
      have hpw := pairwise_lt_of_isStrictlyIncreasingFirst ((a, c) :: tail) hinc
      have hall : ∀ p ∈ ((a, c) :: tail), X ≤ (p.1 : ℚ) := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hX_le_a
        · have ha_lt : a < p.1 := (List.pairwise_cons.mp hpw).1 p hp'
          have ha_le_Q : (a : ℚ) ≤ (p.1 : ℚ) := by exact_mod_cast le_of_lt ha_lt
          exact le_trans hX_le_a ha_le_Q
      rw [map_weightTerm_eq_three_mul_sumSecond ((a, c) :: tail) hall]
      simp only [sweepPairs, Bool.and_eq_true, decide_eq_true_eq] at hsweep
      let W : ℕ := preSum + 3 * sumSecond ((a, c) :: tail)
      have hW_cast : (preSum : ℚ) + 3 * (sumSecond ((a, c) :: tail) : ℚ) = (W : ℚ) := by
        dsimp [W]; push_cast; ring
      rw [hW_cast]
      have hNat_lt : ((12500000125 * a * W : ℕ) : ℚ) < (rhs : ℚ) := by exact_mod_cast hsweep.1
      calc 12500000125 * X * (W : ℚ)
          ≤ 12500000125 * (a : ℚ) * (W : ℚ) := by
            have h1 : 12500000125 * X ≤ 12500000125 * (a : ℚ) :=
              mul_le_mul_of_nonneg_left hX_le_a (by norm_num)
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ((12500000125 * a * W : ℕ) : ℚ) := by push_cast; ring
        _ < (rhs : ℚ) := hNat_lt

private lemma entry_reciprocal_mantissa_formula {q0 : ℚ} (hq0 : 0 < q0)
    {p : ℕ × ℕ} (hv : validEntry p = true) :
    let z := ternaryMantissa q0
    let X := (3 / z) * (2 : ℚ) ^ 484
    1 / ternaryMantissa (q0 / (2 : ℚ) ^ p.1) =
      (X / (3 * (2 : ℚ) ^ 484 * (3 : ℚ) ^ 306)) * weightTerm X (entryAC p) := by
  obtain ⟨hi485, he306, hlo_e, hhi_e⟩ := validEntry_spec hv
  obtain ⟨k0, hk0_lo, hk0_hi⟩ := exists_rescale_into_one_three hq0
  let z : ℚ := ternaryMantissa q0
  have hz_eq : z = q0 * (3 : ℚ) ^ k0 := ternaryMantissa_eq_of_bounds hq0 hk0_lo hk0_hi
  have hz_lo : (1 : ℚ) ≤ z := (ternaryMantissa_bounds hq0).1
  have hz_hi : z < 3 := (ternaryMantissa_bounds hq0).2
  have hz_pos : 0 < z := lt_of_lt_of_le (by norm_num) hz_lo
  let X : ℚ := (3 / z) * (2 : ℚ) ^ 484
  let mi : ℚ := (3 : ℚ) ^ p.2 / (2 : ℚ) ^ p.1
  have hmi_lo : (1 : ℚ) ≤ mi := by
    dsimp [mi]
    rw [one_le_div (by positivity)]
    exact_mod_cast hlo_e
  have hmi_hi : mi < 3 := by
    dsimp [mi]
    rw [div_lt_iff₀ (by positivity)]
    have hcast : (3 : ℚ) ^ p.2 < 3 * (2 : ℚ) ^ p.1 := by exact_mod_cast hhi_e
    linarith
  have ha_eq : ((entryAC p).1 : ℚ) = mi * (2 : ℚ) ^ 484 := by
    dsimp [entryAC, mi]
    push_cast
    have hpow : (2 : ℚ) ^ 484 = (2 : ℚ) ^ (484 - p.1) * (2 : ℚ) ^ p.1 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : p.1 ≤ 484)]
    rw [hpow]
    have h2i_ne : (2 : ℚ) ^ p.1 ≠ 0 := pow_ne_zero p.1 (by norm_num)
    field_simp
  have hc_eq : ((entryAC p).2 : ℚ) = ((2 : ℚ) ^ p.1 / (3 : ℚ) ^ p.2) * (3 : ℚ) ^ 306 := by
    dsimp [entryAC]
    push_cast
    have hpow : (3 : ℚ) ^ 306 = (3 : ℚ) ^ (306 - p.2) * (3 : ℚ) ^ p.2 := by
      rw [← pow_add, Nat.sub_add_cancel he306]
    rw [hpow]
    have h3e_ne : (3 : ℚ) ^ p.2 ≠ 0 := pow_ne_zero p.2 (by norm_num)
    field_simp
  have hqi_pos : 0 < q0 / (2 : ℚ) ^ p.1 := by positivity
  have hqi_scale : (q0 / (2 : ℚ) ^ p.1) * (3 : ℚ) ^ (k0 + (p.2 : ℤ)) = z * mi := by
    rw [zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0), zpow_natCast, hz_eq]
    dsimp [mi]
    ring
  have hlt_iff : ((entryAC p).1 : ℚ) < X ↔ z * mi < 3 := by
    rw [ha_eq]
    dsimp [X]
    have h2_pos : (0 : ℚ) < (2 : ℚ) ^ 484 := pow_pos (by norm_num) 484
    constructor
    · intro h
      have h1 : mi < 3 / z := lt_of_mul_lt_mul_right h h2_pos.le
      have h2 : mi * z < 3 := (lt_div_iff₀ hz_pos).mp h1
      linarith
    · intro h
      have h1 : mi < 3 / z := (lt_div_iff₀ hz_pos).mpr (by linarith)
      exact mul_lt_mul_of_pos_right h1 h2_pos
  change 1 / ternaryMantissa (q0 / (2 : ℚ) ^ p.1) =
    (X / (3 * (2 : ℚ) ^ 484 * (3 : ℚ) ^ 306)) * weightTerm X (entryAC p)
  by_cases hlt : ((entryAC p).1 : ℚ) < X
  · have hzmi_lt3 : z * mi < 3 := hlt_iff.mp hlt
    have hzmi_ge1 : (1 : ℚ) ≤ z * mi := by
      calc (1 : ℚ) = 1 * 1 := by norm_num
        _ ≤ z * mi := mul_le_mul hz_lo hmi_lo (by norm_num) hz_pos.le
    have hm_eq : ternaryMantissa (q0 / (2 : ℚ) ^ p.1) = z * mi := by
      rw [← hqi_scale]
      refine ternaryMantissa_eq_of_bounds hqi_pos (k := k0 + (p.2 : ℤ)) ?_ ?_ <;>
        rwa [hqi_scale]
    rw [hm_eq]
    unfold weightTerm
    rw [if_pos hlt, hc_eq]
    dsimp [X, mi]
    have hz_ne : z ≠ 0 := hz_pos.ne'
    have h2i_ne : (2 : ℚ) ^ p.1 ≠ 0 := pow_ne_zero p.1 (by norm_num)
    have h3e_ne : (3 : ℚ) ^ p.2 ≠ 0 := pow_ne_zero p.2 (by norm_num)
    field_simp
  · have hzmi_ge3 : (3 : ℚ) ≤ z * mi := le_of_not_gt (mt hlt_iff.mpr hlt)
    have hzmi_lt9 : z * mi < 9 := by
      calc z * mi < 3 * mi := mul_lt_mul_of_pos_right hz_hi (by linarith)
        _ < 3 * 3 := mul_lt_mul_of_pos_left hmi_hi (by norm_num)
        _ = 9 := by norm_num
    have hqi_scale' : (q0 / (2 : ℚ) ^ p.1) * (3 : ℚ) ^ (k0 + (p.2 : ℤ) - 1) = (z * mi) / 3 := by
      rw [zpow_sub_one₀ (by norm_num : (3 : ℚ) ≠ 0), ← mul_assoc, hqi_scale]
      ring
    have hm_eq : ternaryMantissa (q0 / (2 : ℚ) ^ p.1) = (z * mi) / 3 := by
      rw [← hqi_scale']
      refine ternaryMantissa_eq_of_bounds hqi_pos (k := k0 + (p.2 : ℤ) - 1) ?_ ?_ <;>
        rw [hqi_scale'] <;> linarith
    rw [hm_eq]
    unfold weightTerm
    rw [if_neg hlt, hc_eq]
    dsimp [X, mi]
    have hz_ne : z ≠ 0 := hz_pos.ne'
    have h2i_ne : (2 : ℚ) ^ p.1 ≠ 0 := pow_ne_zero p.1 (by norm_num)
    have h3e_ne : (3 : ℚ) ^ p.2 ≠ 0 := pow_ne_zero p.2 (by norm_num)
    field_simp

private lemma list_sum_scaled_weight {f : ℕ → ℚ} {c X : ℚ} :
    ∀ (pts : List (ℕ × ℕ)),
      (∀ p ∈ pts, f p.1 = c * weightTerm X (entryAC p)) →
      (pts.map (fun p => f p.1)).sum = c * ((pts.map entryAC).map (weightTerm X)).sum
  | [], _ => by simp
  | p :: ps, h => by
    simp only [List.map_cons, List.sum_cons,
      h p List.mem_cons_self,
      list_sum_scaled_weight ps (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    ring

private lemma sweepPairs_head_lt {rhs : ℕ} :
    ∀ (p : ℕ × ℕ) (tail : List (ℕ × ℕ)) (w : ℕ),
      sweepPairs rhs (p :: tail) w = true →
      12500000125 * p.1 * w < rhs
  | (a, c), tail, w, h => by
    simp only [sweepPairs, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1

private lemma two_pow_484_le_entryAC_fst {p : ℕ × ℕ} (hv : validEntry p = true) :
    2 ^ 484 ≤ (entryAC p).1 := by
  obtain ⟨hi, _, hlo, _⟩ := validEntry_spec hv
  change 2 ^ 484 ≤ 3 ^ p.2 * 2 ^ (484 - p.1)
  calc 2 ^ 484 = 2 ^ p.1 * 2 ^ (484 - p.1) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega : p.1 ≤ 484)]
    _ ≤ 3 ^ p.2 * 2 ^ (484 - p.1) := Nat.mul_le_mul_right _ hlo

private lemma mantissa_recip_sum_lt_of_valid_sweep
    (pts : List (ℕ × ℕ))
    (hlen : pts.length = 485)
    (hall_valid : pts.all validEntry = true)
    (hinc_ac : isStrictlyIncreasingFirst (pts.map entryAC) = true)
    (hsweep_ac : sweepPairs (11058000000000 * 2 ^ 484 * 3 ^ 306)
      (pts.map entryAC) (3 * sumSecond (pts.map entryAC)) = true)
    {q0 : ℚ} (hq0 : 0 < q0) :
    (3 / 4 : ℚ) * shiftD *
        (∑ i ∈ Finset.range 485, 1 / ternaryMantissa (q0 / (2 : ℚ) ^ i)) <
      (456 / 1000 : ℚ) * 485 := by
  have hmem_valid : ∀ p ∈ pts, validEntry p = true := List.all_eq_true.mp hall_valid
  -- 1. Prove pts.map Prod.fst is a Nodup permutation of Finset.range 485
  let L := pts.map Prod.fst
  have hpw_ac := pairwise_lt_of_isStrictlyIncreasingFirst (pts.map entryAC) hinc_ac
  have hpw_ie : pts.Pairwise (fun p q => (entryAC p).1 < (entryAC q).1) := by
    rwa [List.pairwise_map] at hpw_ac
  have hnd_L : L.Nodup := by
    dsimp [L]
    rw [List.Nodup, List.pairwise_map]
    refine hpw_ie.imp_of_mem fun {p q} hp hq hlt hfst_eq => ?_
    have hpq := validEntry_unique_exp (hmem_valid p hp) (hmem_valid q hq) hfst_eq
    rw [hpq] at hlt
    exact Nat.lt_irrefl _ hlt
  have hsub : L.toFinset ⊆ Finset.range 485 := by
    intro i hi
    obtain ⟨p, hp_mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    exact Finset.mem_range.mpr (validEntry_spec (hmem_valid p hp_mem)).1
  have hcard : L.toFinset.card = 485 := by
    rw [List.toFinset_card_of_nodup hnd_L]
    dsimp [L]
    rw [List.length_map, hlen]
  have hfin_eq : L.toFinset = Finset.range 485 :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range])
  let f : ℕ → ℚ := fun i => 1 / ternaryMantissa (q0 / (2 : ℚ) ^ i)
  have hsum_eq : ∑ i ∈ Finset.range 485, f i = (pts.map (fun p => f p.1)).sum := by
    rw [← hfin_eq, ← nodup_map_sum_eq_sum_toFinset f L hnd_L]
    dsimp [L]
    rw [List.map_map]
    rfl
  -- 2. Rewrite each summand via entry_reciprocal_mantissa_formula
  have h2_484_pos : (0 : ℚ) < (2 : ℚ) ^ 484 := pow_pos (by norm_num) 484
  have h3_306_pos : (0 : ℚ) < (3 : ℚ) ^ 306 := pow_pos (by norm_num) 306
  let z : ℚ := ternaryMantissa q0
  have hz_lo : (1 : ℚ) ≤ z := (ternaryMantissa_bounds hq0).1
  have hz_pos : 0 < z := lt_of_lt_of_le (by norm_num) hz_lo
  let X : ℚ := (3 / z) * (2 : ℚ) ^ 484
  have hX_pos : 0 < X := mul_pos (div_pos (by norm_num) hz_pos) h2_484_pos
  have hX_hi : X ≤ 3 * (2 : ℚ) ^ 484 := by
    dsimp [X]
    have h3z : 3 / z ≤ 3 := by
      rw [div_le_iff₀ hz_pos]
      linarith
    exact mul_le_mul_of_nonneg_right h3z h2_484_pos.le
  let ac := pts.map entryAC
  have hlist_sum :
      (pts.map (fun p => f p.1)).sum =
        (X / (3 * (2 : ℚ) ^ 484 * (3 : ℚ) ^ 306)) * (ac.map (weightTerm X)).sum :=
    list_sum_scaled_weight pts fun p hp => entry_reciprocal_mantissa_formula hq0 (hmem_valid p hp)
  -- 3. Establish hend0 from the non-empty head of pts and invoke sweepPairs_bound
  let rhs : ℕ := 11058000000000 * 2 ^ 484 * 3 ^ 306
  have hhead_lt : 12500000125 * 2 ^ 484 * (3 * sumSecond ac) < rhs := by
    rcases hpts : pts with _ | ⟨p0, tailIE⟩
    · rw [hpts] at hlen; simp at hlen
    · have hp0_valid : validEntry p0 = true := by
        apply hmem_valid p0
        rw [hpts]
        exact List.mem_cons_self
      have ha0_ge : 2 ^ 484 ≤ (entryAC p0).1 := two_pow_484_le_entryAC_fst hp0_valid
      have hac_cons : ac = entryAC p0 :: tailIE.map entryAC := by
        dsimp [ac]; rw [hpts, List.map_cons]
      have hs0 : sweepPairs rhs (entryAC p0 :: tailIE.map entryAC) (3 * sumSecond ac) = true := by
        simpa only [← hac_cons] using hsweep_ac
      have hlt0 := sweepPairs_head_lt (entryAC p0) (tailIE.map entryAC) (3 * sumSecond ac) hs0
      exact lt_of_le_of_lt
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ha0_ge)) hlt0
  have hend0 : 12500000125 * X * ((0 + sumSecond ac : ℕ) : ℚ) < (rhs : ℚ) := by
    rw [Nat.zero_add]
    have hheadQ : ((12500000125 * 2 ^ 484 * (3 * sumSecond ac) : ℕ) : ℚ) < (rhs : ℚ) := by
      exact_mod_cast hhead_lt
    have hsum_nonneg : (0 : ℚ) ≤ (sumSecond ac : ℚ) := Nat.cast_nonneg _
    calc 12500000125 * X * (sumSecond ac : ℚ)
        ≤ 12500000125 * (3 * (2 : ℚ) ^ 484) * (sumSecond ac : ℚ) := by
          have h1 : 12500000125 * X ≤ 12500000125 * (3 * (2 : ℚ) ^ 484) :=
            mul_le_mul_of_nonneg_left hX_hi (by norm_num)
          exact mul_le_mul_of_nonneg_right h1 hsum_nonneg
      _ = ((12500000125 * 2 ^ 484 * (3 * sumSecond ac) : ℕ) : ℚ) := by
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
            Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat]
          generalize (2 : ℚ) ^ 484 = P2
          ring
      _ < (rhs : ℚ) := hheadQ
  have hbound := sweepPairs_bound hX_pos ac 0 hinc_ac
    (by simpa only [Nat.zero_add] using hsweep_ac) hend0
  rw [Nat.cast_zero, zero_add] at hbound
  -- 4. Rescale hbound into the target inequality
  change (3 / 4 : ℚ) * shiftD * (∑ i ∈ Finset.range 485, f i) < (456 / 1000 : ℚ) * 485
  rw [hsum_eq, hlist_sum]
  have hrhsQ : (rhs : ℚ) = 11058000000000 * (2 : ℚ) ^ 484 * (3 : ℚ) ^ 306 := by
    change ((11058000000000 * 2 ^ 484 * 3 ^ 306 : ℕ) : ℚ) = _
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    rfl
  rw [hrhsQ] at hbound
  unfold shiftD
  have hdenom_pos : (0 : ℚ) < (2 : ℚ) ^ 484 * (3 : ℚ) ^ 306 := mul_pos h2_484_pos h3_306_pos
  have hden50_pos : (0 : ℚ) < 50000000000 * ((2 : ℚ) ^ 484 * (3 : ℚ) ^ 306) :=
    mul_pos (by norm_num) hdenom_pos
  have hrew_lhs :
      (3 / 4 : ℚ) * (1 + 1 / 100000000) *
        ((X / (3 * (2 : ℚ) ^ 484 * (3 : ℚ) ^ 306)) * (ac.map (weightTerm X)).sum) =
      (12500000125 * X * (ac.map (weightTerm X)).sum) /
        (50000000000 * ((2 : ℚ) ^ 484 * (3 : ℚ) ^ 306)) := by
    have hne2 : (2 : ℚ) ^ 484 ≠ 0 := h2_484_pos.ne'
    have hne3 : (3 : ℚ) ^ 306 ≠ 0 := h3_306_pos.ne'
    field_simp
    ring
  have hrew_rhs :
      (456 / 1000 : ℚ) * 485 =
        (11058000000000 * (2 : ℚ) ^ 484 * (3 : ℚ) ^ 306) /
          (50000000000 * ((2 : ℚ) ^ 484 * (3 : ℚ) ^ 306)) := by
    have hne2 : (2 : ℚ) ^ 484 ≠ 0 := h2_484_pos.ne'
    have hne3 : (3 : ℚ) ^ 306 ≠ 0 := h3_306_pos.ne'
    field_simp
    ring
  rw [hrew_lhs, hrew_rhs]
  exact div_lt_div_of_pos_right hbound hden50_pos

/-- **`W1763` §2 485-Phase Reciprocal Sum Theorem**:
For **every** positive rational phase `q₀ > 0`,
`(3 / 4) * D * ∑_{i < 485} 1 / ternaryMantissa (q₀ / 2 ^ i) < (456 / 1000) * 485`. -/
theorem three_quarters_D_mul_mantissa_recip_sum_lt {q0 : ℚ} (hq0 : 0 < q0) :
    (3 / 4 : ℚ) * shiftD *
        (∑ i ∈ Finset.range 485, 1 / ternaryMantissa (q0 / (2 : ℚ) ^ i)) <
      (456 / 1000 : ℚ) * 485 := by
  have hcert := checkAll485_true
  unfold checkAll485 at hcert
  simp only [Bool.and_eq_true, beq_iff_eq] at hcert
  exact mantissa_recip_sum_lt_of_valid_sweep sortedPhaseIE
    hcert.1.1.1 hcert.1.1.2 hcert.1.2 hcert.2 hq0

/-- Complete 485-step block bound: `(3 / 4) * ∑_{i < 485} u_i < (456 / 1000) * 485`. -/
lemma three_quarters_block_recip_sum_lt {y : ℕ} (hF : ∀ i < 485, floorF ≤ T₁^[i] y) :
    (3 / 4 : ℚ) * (∑ i ∈ Finset.range 485, recipFloorRatio y i) < (456 / 1000 : ℚ) * 485 := by
  have hy0 : 0 < y := by
    have h0 := hF 0 (by decide)
    have : 0 < floorF := by decide
    exact lt_of_lt_of_le this h0
  let q0 : ℚ := ((y : ℚ) / (floorF : ℚ)) * shiftD
  have hq0_pos : 0 < q0 := by
    dsimp [q0, shiftD]
    have : (0 : ℚ) < (y : ℚ) := by exact_mod_cast hy0
    positivity
  have hterm_le : ∑ i ∈ Finset.range 485, recipFloorRatio y i ≤
      shiftD * (∑ i ∈ Finset.range 485, 1 / ternaryMantissa (q0 / (2 : ℚ) ^ i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have h := recipFloorRatio_le_shiftD_div_mantissa (Finset.mem_range.mp hi) hF
    simpa only [mul_one_div] using h
  calc (3 / 4 : ℚ) * (∑ i ∈ Finset.range 485, recipFloorRatio y i)
      ≤ (3 / 4 : ℚ) * (shiftD *
          (∑ i ∈ Finset.range 485, 1 / ternaryMantissa (q0 / (2 : ℚ) ^ i))) :=
        mul_le_mul_of_nonneg_left hterm_le (by norm_num)
    _ = (3 / 4 : ℚ) * shiftD *
          (∑ i ∈ Finset.range 485, 1 / ternaryMantissa (q0 / (2 : ℚ) ^ i)) := by ring
    _ < (456 / 1000 : ℚ) * 485 := three_quarters_D_mul_mantissa_recip_sum_lt hq0_pos

/-- Linear-in-`n` reciprocal bound over arbitrary-length segments above `F = 2 ^ 36`
(allowing arbitrary repeated states):
`(3 / 4) * (∑_{i < n} u_i + 1) < (456 / 1000) * n + 365`. -/
lemma three_quarters_total_recip_sum_lt (n : ℕ) :
    ∀ x : ℕ, (∀ i < n, floorF ≤ T₁^[i] x) →
      (3 / 4 : ℚ) * ((∑ i ∈ Finset.range n, recipFloorRatio x i) + 1) <
        (456 / 1000 : ℚ) * (n : ℚ) + 365 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hF
    by_cases hlt : n < 485
    · have hsum_le : ∑ i ∈ Finset.range n, recipFloorRatio x i ≤ (n : ℚ) := by
        calc ∑ i ∈ Finset.range n, recipFloorRatio x i
            ≤ ∑ _i ∈ Finset.range n, (1 : ℚ) :=
              Finset.sum_le_sum fun i hi => recipFloorRatio_le_one (hF i (Finset.mem_range.mp hi))
          _ = (n : ℚ) := by simp
      have hn_le : (n : ℚ) ≤ 484 := by exact_mod_cast (by omega : n ≤ 484)
      have hn_nonneg : (0 : ℚ) ≤ (n : ℚ) := by positivity
      linarith
    · let m := n - 485
      have hn_eq : n = m + 485 := by omega
      have hm_lt : m < n := by omega
      have hm_bound := ih m hm_lt x (fun i hi => hF i (lt_trans hi hm_lt))
      have hblock_F : ∀ j < 485, floorF ≤ T₁^[j] (T₁^[m] x) := by
        intro j hj
        rw [← Function.iterate_add_apply, Nat.add_comm j m]
        exact hF (m + j) (by omega)
      have hblock_bound := three_quarters_block_recip_sum_lt hblock_F
      have hshift_sum :
          ∑ j ∈ Finset.range 485, recipFloorRatio x (m + j) =
            ∑ j ∈ Finset.range 485, recipFloorRatio (T₁^[m] x) j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold recipFloorRatio
        rw [Nat.add_comm m j, Function.iterate_add_apply]
      rw [hn_eq, Finset.sum_range_add, hshift_sum]
      push_cast
      linarith

/-- Exponential upper bound `(oddProduct x n : ℝ) ≤ Real.exp (oddRecipSum x n / (3 * F))`. -/
lemma oddProduct_le_exp_oddRecipSum (x n : ℕ) :
    (oddProduct x n : ℝ) ≤ Real.exp (((oddRecipSum x n / (3 * (floorF : ℚ)) : ℚ) : ℝ)) := by
  induction n with
  | zero =>
    simp [oddRecipSum]
  | succ n ih =>
    rw [oddProduct_succ]
    unfold oddRecipSum at ih ⊢
    rw [Finset.sum_filter, Finset.sum_range_succ, ← Finset.sum_filter]
    split_ifs with hodd
    · let S : ℚ := ∑ i ∈ (Finset.range n).filter (fun i => T₁^[i] x % 2 = 1), recipFloorRatio x i
      let t : ℚ := 1 / (3 * (T₁^[n] x : ℚ))
      have ht_eq : recipFloorRatio x n / (3 * (floorF : ℚ)) = t := by
        unfold recipFloorRatio
        dsimp [t]
        have hF_ne : (floorF : ℚ) ≠ 0 := by unfold floorF; norm_num
        by_cases hy0 : (T₁^[n] x : ℚ) = 0
        · simp [hy0]
        · field_simp
      have hexp_split :
          (((S + recipFloorRatio x n) / (3 * (floorF : ℚ)) : ℚ) : ℝ) =
            ((S / (3 * (floorF : ℚ)) : ℚ) : ℝ) + (t : ℝ) := by
        rw [add_div, ht_eq]
        push_cast
        ring
      rw [hexp_split, Real.exp_add]
      have hPn_nonneg : (0 : ℝ) ≤ (oddProduct x n : ℝ) := by
        have : (0 : ℚ) ≤ oddProduct x n := by
          unfold oddProduct
          exact Finset.prod_nonneg fun i _ => by positivity
        exact_mod_cast this
      have h1t_nonneg : (0 : ℝ) ≤ 1 + (t : ℝ) := by
        have : (0 : ℚ) ≤ t := by dsimp [t]; positivity
        have hcast : (0 : ℝ) ≤ (t : ℝ) := by exact_mod_cast this
        linarith
      have h1t_exp : 1 + (t : ℝ) ≤ Real.exp (t : ℝ) := by
        have h := Real.add_one_le_exp (t : ℝ)
        linarith
      have hlhs_cast :
          ((oddProduct x n * (1 + 1 / (3 * (T₁^[n] x : ℚ))) : ℚ) : ℝ) =
            (oddProduct x n : ℝ) * (1 + (t : ℝ)) := by
        dsimp [t]; push_cast; ring
      rw [hlhs_cast]
      exact mul_le_mul ih h1t_exp h1t_nonneg (Real.exp_pos _).le
    · rw [add_zero, mul_one]
      exact ih

/-- Rational `Real.exp_bound'` certificate matching `horizon()` in `check_four_steps.py`:
for `r ≤ ((456 / 1000) * H + 365) / (3 * F) < 2 * ∑_{j < 4} 1 / ((2j + 1) * 5 ^ (2j + 1))`,
`Real.exp r < 3 / 2` (and hence `2 * ∑_{j < 4} 1 / ((2j + 1) * 5 ^ (2j + 1)) < Real.log (3 / 2)`). -/
lemma exp_four_term_lower_lt_three_halves :
    let lower : ℚ := 2 * ∑ j ∈ Finset.range 4, (1 : ℚ) / ((2 * j + 1) * 5 ^ (2 * j + 1))
    (((456 / 1000 : ℚ) * (horizonH : ℚ) + 365) / (3 * (floorF : ℚ)) < lower) ∧
      Real.exp (lower : ℝ) < 3 / 2 := by
  let lower : ℚ := 2 * ∑ j ∈ Finset.range 4, (1 : ℚ) / ((2 * j + 1) * 5 ^ (2 * j + 1))
  have hlower_val : lower = 665216 / 1640625 := by
    dsimp [lower]
    norm_num [Finset.sum_range_succ]
  have hcmp : ((456 / 1000 : ℚ) * (horizonH : ℚ) + 365) / (3 * (floorF : ℚ)) < lower := by
    rw [hlower_val]
    unfold horizonH floorF
    norm_num
  refine ⟨hcmp, ?_⟩
  change Real.exp (lower : ℝ) < 3 / 2
  rw [hlower_val]
  push_cast
  have hx0 : (0 : ℝ) ≤ (665216 / 1640625 : ℝ) := by norm_num
  have hx1 : (665216 / 1640625 : ℝ) ≤ 1 := by norm_num
  have hexp := Real.exp_bound' hx0 hx1 (n := 7) (by decide)
  have hpoly :
      (∑ m ∈ Finset.range 7, (665216 / 1640625 : ℝ) ^ m / (m.factorial : ℝ) +
        (665216 / 1640625 : ℝ) ^ 7 * ((7 : ℕ) + 1) / (((7 : ℕ).factorial : ℝ) * (7 : ℕ))) <
        3 / 2 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  exact lt_of_le_of_lt hexp hpoly

/-- **`W1763` §2 Main Quantitative Repeated-Segment Product Bound Through `183.3B` Steps.**
For **every** `x > 0` (with **no upper bound on `x`** and **allowing arbitrary repeated/periodic
departures**) and **every** `n ≤ 183,300,000,000`, if `∀ i < n, 2 ^ 36 ≤ T₁^[i] x`, then
`oddProduct x n < 3 / 2`. -/
theorem oddProduct_lt_three_halves_up_to_183B {x n : ℕ} (hx : 0 < x)
    (hn : n ≤ 183300000000) (hF : ∀ i < n, 2 ^ 36 ≤ T₁^[i] x) :
    oddProduct x n < 3 / 2 := by
  have hbal := four_mul_oddRecipSum_le hx hF
  have htot := three_quarters_total_recip_sum_lt n x hF
  rw [← oddRecipSum_add_evenRecipSum x n] at htot
  have hSo_lt : oddRecipSum x n < (456 / 1000 : ℚ) * (n : ℚ) + 365 := by linarith
  have hnQ : (n : ℚ) ≤ (horizonH : ℚ) := by exact_mod_cast hn
  have hmul_hor : (456 / 1000 : ℚ) * (n : ℚ) ≤ (456 / 1000 : ℚ) * (horizonH : ℚ) :=
    mul_le_mul_of_nonneg_left hnQ (by norm_num)
  have hSo_hor : oddRecipSum x n / (3 * (floorF : ℚ)) <
      ((456 / 1000 : ℚ) * (horizonH : ℚ) + 365) / (3 * (floorF : ℚ)) := by
    refine div_lt_div_of_pos_right ?_ (by positivity)
    linarith
  obtain ⟨hcmp_lower, hexp_lower⟩ := exp_four_term_lower_lt_three_halves
  have hexp_lt :
      Real.exp (((oddRecipSum x n / (3 * (floorF : ℚ)) : ℚ) : ℝ)) < (3 / 2 : ℝ) := by
    have hltQ := lt_trans hSo_hor hcmp_lower
    have hltR : ((oddRecipSum x n / (3 * (floorF : ℚ)) : ℚ) : ℝ) <
        ((2 * ∑ j ∈ Finset.range 4, (1 : ℚ) / ((2 * j + 1) * 5 ^ (2 * j + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hltQ
    exact lt_trans (Real.exp_lt_exp.mpr hltR) hexp_lower
  have hprodR : (oddProduct x n : ℝ) < ((3 / 2 : ℚ) : ℝ) := by
    have h := lt_of_le_of_lt (oddProduct_le_exp_oddRecipSum x n) hexp_lt
    norm_num at h ⊢
    exact h
  exact_mod_cast hprodR

/-- On any trajectory that never reaches `1`, `VerifiedBelow B` forces every `T₁`-iterate to be
at least `B`. -/
lemma floor_le_iterate_of_not_reachesOne {B x : ℕ} (hV : VerifiedBelow B)
    (hx : 0 < x) (hnR : ¬ ReachesOne x) (i : ℕ) :
    B ≤ T₁^[i] x := by
  by_contra hlt
  have hpos := iterate_T₁_pos hx i
  have hRi : ReachesOne (T₁^[i] x) := hV (T₁^[i] x) hpos (lt_of_not_ge hlt)
  obtain ⟨k, hk⟩ := (reachesOne_iff_exists_iterate_T₁_one hpos).mp hRi
  rw [← Function.iterate_add_apply] at hk
  exact hnR ((reachesOne_iff_exists_iterate_T₁_one hx).mpr ⟨k + i, hk⟩)

/-- **`W1763` §1 Eq. (1) Pointwise Identity Through `H = 183,300,000,000` Steps.**
Assuming `VerifiedBelow (2 ^ 36)` and `N2630ProductBound`, for **every** `x` in `L ≤ x < 10L / 9`
(`L > 0`) — with **no hypothesis on the eventual fate of `x`** (covering convergent, periodic, and
divergent trajectories simultaneously) — and every `s` with `s + 4 ≤ 183,300,000,000`:
`windowGateOutside12 L s (T₁^[s] x) - windowGateOutside12 L s (T₁^[s + 4] x) =
   if 2 < T₁^[s] x then 1 else 0`. -/
theorem windowGateOutside12_sub_eq_indicator_up_to_183B
    (hV : VerifiedBelow (2 ^ 36)) (hP : N2630ProductBound)
    {L x s : ℕ} (hL : 0 < L) (hx_lo : L ≤ x) (hx_hi : 9 * x < 10 * L)
    (hs : s + 4 ≤ 183300000000) :
    windowGateOutside12 L s (T₁^[s] x) - windowGateOutside12 L s (T₁^[s + 4] x) =
      if 2 < T₁^[s] x then 1 else 0 := by
  have hx : 0 < x := lt_of_lt_of_le hL hx_lo
  by_cases hR : ReachesOne x
  · rw [windowGateOutside12_sub_eq_firstHit_clock hP hL hx_lo hx_hi hR s]
    by_cases hgt2 : 2 < T₁^[s] x
    · rw [if_pos hgt2, if_pos ((two_lt_iterate_iff_add_two_le_firstHitT₁ hx hR).mp hgt2)]
    · rw [if_neg hgt2, if_neg (mt (two_lt_iterate_iff_add_two_le_firstHitT₁ hx hR).mpr hgt2)]
  · have hfloor : ∀ i : ℕ, 2 ^ 36 ≤ T₁^[i] x :=
      floor_le_iterate_of_not_reachesOne hV hx hR
    have hPs : oddProduct x s < 3 / 2 :=
      oddProduct_lt_three_halves_up_to_183B hx (by omega) (fun i _ => hfloor i)
    have hPs4 : oddProduct x (s + 4) < 3 / 2 :=
      oddProduct_lt_three_halves_up_to_183B hx hs (fun i _ => hfloor i)
    have hgt2_s : 2 < T₁^[s] x := lt_of_lt_of_le (by decide : 2 < 2 ^ 36) (hfloor s)
    have hgt2_s4 : 2 < T₁^[s + 4] x := lt_of_lt_of_le (by decide : 2 < 2 ^ 36) (hfloor (s + 4))
    unfold windowGateOutside12
    rw [if_pos hgt2_s, if_pos hgt2_s4, if_pos hgt2_s,
      windowGate_eq_one_of_product_lt hL hx_lo hx_hi hPs,
      windowGate_add_four_eq_zero_of_product_lt hL hx_lo hx_hi hPs4]
    norm_num

/-- **`W1763` §3 Pointwise Variation-Drop Cancellation at `4` (`V_s - V_{s + 1} = P_s(4)`).**
For `s + 5 ≤ 183,300,000,000`, the one-step drop in the `W1763` Eq. (1) observable equals the exact
indicator of `T₁^[s] x = 4` (the unique parent outside `{1, 2}` entering `{1, 2}`). -/
theorem variation_drop_eq_at_four_up_to_183B
    (hV : VerifiedBelow (2 ^ 36)) (hP : N2630ProductBound)
    {L x s : ℕ} (hL : 0 < L) (hx_lo : L ≤ x) (hx_hi : 9 * x < 10 * L)
    (hs : s + 5 ≤ 183300000000) :
    (windowGateOutside12 L s (T₁^[s] x) - windowGateOutside12 L s (T₁^[s + 4] x)) -
      (windowGateOutside12 L (s + 1) (T₁^[s + 1] x) -
        windowGateOutside12 L (s + 1) (T₁^[(s + 1) + 4] x)) =
      if T₁^[s] x = 4 then 1 else 0 := by
  have hx : 0 < x := lt_of_lt_of_le hL hx_lo
  rw [windowGateOutside12_sub_eq_indicator_up_to_183B hV hP hL hx_lo hx_hi (by omega),
    windowGateOutside12_sub_eq_indicator_up_to_183B hV hP hL hx_lo hx_hi (by omega)]
  have hstep : T₁^[s + 1] x = T₁ (T₁^[s] x) := Function.iterate_succ_apply' T₁ s x
  rw [hstep]
  let z := T₁^[s] x
  have hz_pos : 0 < z := iterate_T₁_pos hx s
  change (if 2 < z then (1 : ℤ) else 0) - (if 2 < T₁ z then (1 : ℤ) else 0) =
    if z = 4 then 1 else 0
  by_cases hz2 : 2 < z
  · rw [if_pos hz2]
    by_cases hz4 : z = 4
    · rw [hz4, if_pos rfl]
      have hT4 : T₁ 4 = 2 := by decide
      rw [hT4, if_neg (by decide)]
      norm_num
    · rw [if_neg hz4]
      have hTz_gt2 : 2 < T₁ z := by
        have hTz_pos := T₁_pos hz_pos
        have hne1 : T₁ z ≠ 1 := fun h => by have := T₁_eq_one_iff.mp h; omega
        have hne2 : T₁ z ≠ 2 := fun h => by rcases T₁_eq_two_iff.mp h with hz1 | hz4' <;> omega
        omega
      rw [if_pos hTz_gt2]
      norm_num
  · rw [if_neg hz2, if_neg (by omega : z ≠ 4)]
    have hz12 : z = 1 ∨ z = 2 := by omega
    rcases hz12 with hz1 | hz2'
    · rw [hz1]
      have : T₁ 1 = 2 := by decide
      rw [this, if_neg (by decide)]; norm_num
    · rw [hz2']
      have : T₁ 2 = 1 := by decide
      rw [this, if_neg (by decide)]; norm_num

/-! ## §4. `twojoin` (`W1731`) Pre-`{1, 2}` Simultaneous-Merger Impossibility & Shared-Prefix Ratio -/

/-- **`twojoin` (`W1731`) Simultaneous-Merger Odd-Count Equality & Product Lower Bound.**
For `B ≥ 5`, `A = 2 ^ (B - 2)`, `j < A / 8`, `X = 2 * A + j`, `Y = 3 * A + j`, if
`T₁^[s] X = T₁^[s] Y` while both `oddProduct X s < 1483 / 1000` and `oddProduct Y s < 1483 / 1000`,
then `oddCount X s = oddCount Y s` and `oddProduct X s = (Y / X) * oddProduct Y s > 25 / 17`. -/
theorem twojoin_oddCount_eq_and_product_gt {B j s : ℕ} (_hB : 5 ≤ B)
    (hj : j < 2 ^ (B - 2) / 8)
    (hmerge : T₁^[s] (2 * 2 ^ (B - 2) + j) = T₁^[s] (3 * 2 ^ (B - 2) + j))
    (hPX : oddProduct (2 * 2 ^ (B - 2) + j) s < 1483 / 1000)
    (hPY : oddProduct (3 * 2 ^ (B - 2) + j) s < 1483 / 1000) :
    let A := 2 ^ (B - 2)
    let X := 2 * A + j
    let Y := 3 * A + j
    Collatz.Cycles.oddCount X s = Collatz.Cycles.oddCount Y s ∧
      oddProduct X s = ((Y : ℚ) / (X : ℚ)) * oddProduct Y s ∧
      (25 / 17 : ℚ) < oddProduct X s := by
  let A := 2 ^ (B - 2)
  let X := 2 * A + j
  let Y := 3 * A + j
  have hA_pos : 0 < A := Nat.two_pow_pos (B - 2)
  have hX_pos : 0 < X := by dsimp [X]; omega
  have hY_pos : 0 < Y := by dsimp [Y]; omega
  have hXQ_pos : (0 : ℚ) < (X : ℚ) := by exact_mod_cast hX_pos
  have hYQ_pos : (0 : ℚ) < (Y : ℚ) := by exact_mod_cast hY_pos
  have h8j_lt : 8 * j < A := by
    have hdiv := Nat.mul_div_le A 8
    dsimp [A] at hj hdiv ⊢
    omega
  have hYX_gt : (25 / 17 : ℚ) < (Y : ℚ) / (X : ℚ) := by
    rw [div_lt_div_iff₀ (by norm_num) hXQ_pos]
    have hnat : 25 * X < Y * 17 := by dsimp [X, Y]; omega
    exact_mod_cast hnat
  have hYX_le : (Y : ℚ) ≤ (3 / 2 : ℚ) * (X : ℚ) := by
    have hnat : 2 * Y ≤ 3 * X := by dsimp [X, Y]; omega
    have hcast : 2 * (Y : ℚ) ≤ 3 * (X : ℚ) := by exact_mod_cast hnat
    linarith
  have hPX_lo : (1 : ℚ) ≤ oddProduct X s := one_le_oddProduct hX_pos s
  have hPY_lo : (1 : ℚ) ≤ oddProduct Y s := one_le_oddProduct hY_pos s
  have hIdX := iterate_T₁_eq_mul_oddProduct hX_pos s
  have hIdY := iterate_T₁_eq_mul_oddProduct hY_pos s
  have heqQ : (T₁^[s] X : ℚ) = (T₁^[s] Y : ℚ) := by exact_mod_cast hmerge
  rw [hIdX, hIdY] at heqQ
  have h2s_pos : (0 : ℚ) < (2 : ℚ) ^ s := by positivity
  have hbal : (X : ℚ) * (3 : ℚ) ^ Collatz.Cycles.oddCount X s * oddProduct X s =
      (Y : ℚ) * (3 : ℚ) ^ Collatz.Cycles.oddCount Y s * oddProduct Y s := by
    have hmul := congrArg (fun q : ℚ => q * (2 : ℚ) ^ s) heqQ
    have h2s_ne : (2 : ℚ) ^ s ≠ 0 := h2s_pos.ne'
    have hlhs : ((X : ℚ) * ((3 : ℚ) ^ Collatz.Cycles.oddCount X s / (2 : ℚ) ^ s) *
        oddProduct X s) * (2 : ℚ) ^ s =
        (X : ℚ) * (3 : ℚ) ^ Collatz.Cycles.oddCount X s * oddProduct X s := by
      field_simp
    have hrhs : ((Y : ℚ) * ((3 : ℚ) ^ Collatz.Cycles.oddCount Y s / (2 : ℚ) ^ s) *
        oddProduct Y s) * (2 : ℚ) ^ s =
        (Y : ℚ) * (3 : ℚ) ^ Collatz.Cycles.oddCount Y s * oddProduct Y s := by
      field_simp
    linarith
  have hK_eq : Collatz.Cycles.oddCount X s = Collatz.Cycles.oddCount Y s := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 3 * (3 : ℚ) ^ Collatz.Cycles.oddCount X s ≤
          (3 : ℚ) ^ Collatz.Cycles.oddCount Y s := by
        calc 3 * (3 : ℚ) ^ Collatz.Cycles.oddCount X s
            = (3 : ℚ) ^ (Collatz.Cycles.oddCount X s + 1) := by rw [pow_succ]; ring
          _ ≤ (3 : ℚ) ^ Collatz.Cycles.oddCount Y s := by
            exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (by omega) :
              3 ^ (Collatz.Cycles.oddCount X s + 1) ≤ 3 ^ Collatz.Cycles.oddCount Y s)
      have hY_gt_X : (X : ℚ) < (Y : ℚ) := by
        have : X < Y := by dsimp [X, Y]; omega
        exact_mod_cast this
      have h3KX_pos : (0 : ℚ) < (3 : ℚ) ^ Collatz.Cycles.oddCount X s := by positivity
      have hrhs_ge :
          3 * ((X : ℚ) * (3 : ℚ) ^ Collatz.Cycles.oddCount X s) <
            (Y : ℚ) * (3 : ℚ) ^ Collatz.Cycles.oddCount Y s * oddProduct Y s := by
        have h1 : 3 * ((X : ℚ) * (3 : ℚ) ^ Collatz.Cycles.oddCount X s) <
            (Y : ℚ) * (3 * (3 : ℚ) ^ Collatz.Cycles.oddCount X s) := by
          have : 3 * (X : ℚ) < 3 * (Y : ℚ) := by linarith
          calc 3 * ((X : ℚ) * (3 : ℚ) ^ Collatz.Cycles.oddCount X s)
              = (3 * (X : ℚ)) * (3 : ℚ) ^ Collatz.Cycles.oddCount X s := by ring
            _ < (3 * (Y : ℚ)) * (3 : ℚ) ^ Collatz.Cycles.oddCount X s :=
                mul_lt_mul_of_pos_right this h3KX_pos
            _ = (Y : ℚ) * (3 * (3 : ℚ) ^ Collatz.Cycles.oddCount X s) := by ring
        have h2 : (Y : ℚ) * (3 * (3 : ℚ) ^ Collatz.Cycles.oddCount X s) ≤
            (Y : ℚ) * (3 : ℚ) ^ Collatz.Cycles.oddCount Y s :=
          mul_le_mul_of_nonneg_left hpow hYQ_pos.le
        have h3 : (Y : ℚ) * (3 : ℚ) ^ Collatz.Cycles.oddCount Y s ≤
            (Y : ℚ) * (3 : ℚ) ^ Collatz.Cycles.oddCount Y s * oddProduct Y s := by
          simpa using mul_le_mul_of_nonneg_left hPY_lo (by positivity)
        exact lt_of_lt_of_le h1 (le_trans h2 h3)
      rw [← hbal] at hrhs_ge
      have hPX_gt3 : (3 : ℚ) < oddProduct X s := by
        have hpos : (0 : ℚ) < (X : ℚ) * (3 : ℚ) ^ Collatz.Cycles.oddCount X s := by positivity
        have hrew : 3 * ((X : ℚ) * (3 : ℚ) ^ Collatz.Cycles.oddCount X s) =
            ((X : ℚ) * (3 : ℚ) ^ Collatz.Cycles.oddCount X s) * 3 := by ring
        rw [hrew] at hrhs_ge
        exact lt_of_mul_lt_mul_left hrhs_ge hpos.le
      have hPX' : oddProduct X s < 1483 / 1000 := hPX
      linarith
    · have hpow : 3 * (3 : ℚ) ^ Collatz.Cycles.oddCount Y s ≤
          (3 : ℚ) ^ Collatz.Cycles.oddCount X s := by
        calc 3 * (3 : ℚ) ^ Collatz.Cycles.oddCount Y s
            = (3 : ℚ) ^ (Collatz.Cycles.oddCount Y s + 1) := by rw [pow_succ]; ring
          _ ≤ (3 : ℚ) ^ Collatz.Cycles.oddCount X s := by
            exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (by omega) :
              3 ^ (Collatz.Cycles.oddCount Y s + 1) ≤ 3 ^ Collatz.Cycles.oddCount X s)
      have h3KY_pos : (0 : ℚ) < (3 : ℚ) ^ Collatz.Cycles.oddCount Y s := by positivity
      have hlhs_ge :
          2 * ((Y : ℚ) * (3 : ℚ) ^ Collatz.Cycles.oddCount Y s) ≤
            (X : ℚ) * (3 : ℚ) ^ Collatz.Cycles.oddCount X s * oddProduct X s := by
        have h1 : 2 * (Y : ℚ) ≤ 3 * (X : ℚ) := by linarith
        have h2 : 2 * ((Y : ℚ) * (3 : ℚ) ^ Collatz.Cycles.oddCount Y s) ≤
            (X : ℚ) * (3 * (3 : ℚ) ^ Collatz.Cycles.oddCount Y s) := by
          calc 2 * ((Y : ℚ) * (3 : ℚ) ^ Collatz.Cycles.oddCount Y s)
              = (2 * (Y : ℚ)) * (3 : ℚ) ^ Collatz.Cycles.oddCount Y s := by ring
            _ ≤ (3 * (X : ℚ)) * (3 : ℚ) ^ Collatz.Cycles.oddCount Y s :=
                mul_le_mul_of_nonneg_right h1 h3KY_pos.le
            _ = (X : ℚ) * (3 * (3 : ℚ) ^ Collatz.Cycles.oddCount Y s) := by ring
        have h3 : (X : ℚ) * (3 * (3 : ℚ) ^ Collatz.Cycles.oddCount Y s) ≤
            (X : ℚ) * (3 : ℚ) ^ Collatz.Cycles.oddCount X s :=
          mul_le_mul_of_nonneg_left hpow hXQ_pos.le
        have h4 : (X : ℚ) * (3 : ℚ) ^ Collatz.Cycles.oddCount X s ≤
            (X : ℚ) * (3 : ℚ) ^ Collatz.Cycles.oddCount X s * oddProduct X s := by
          simpa using mul_le_mul_of_nonneg_left hPX_lo (by positivity)
        exact le_trans h2 (le_trans h3 h4)
      rw [hbal] at hlhs_ge
      have hPY_ge2 : (2 : ℚ) ≤ oddProduct Y s := by
        have hpos : (0 : ℚ) < (Y : ℚ) * (3 : ℚ) ^ Collatz.Cycles.oddCount Y s := by positivity
        have hrew : 2 * ((Y : ℚ) * (3 : ℚ) ^ Collatz.Cycles.oddCount Y s) =
            ((Y : ℚ) * (3 : ℚ) ^ Collatz.Cycles.oddCount Y s) * 2 := by ring
        rw [hrew] at hlhs_ge
        exact le_of_mul_le_mul_left hlhs_ge hpos
      have hPY' : oddProduct Y s < 1483 / 1000 := hPY
      linarith
  rw [← hK_eq] at hbal
  have hPX_eq : oddProduct X s = ((Y : ℚ) / (X : ℚ)) * oddProduct Y s := by
    have h3K_ne : (3 : ℚ) ^ Collatz.Cycles.oddCount X s ≠ 0 := pow_ne_zero _ (by norm_num)
    have hX_ne : (X : ℚ) ≠ 0 := hXQ_pos.ne'
    have hcancel : (X : ℚ) * oddProduct X s = (Y : ℚ) * oddProduct Y s := by
      apply mul_right_cancel₀ h3K_ne
      linarith
    rw [div_mul_eq_mul_div, eq_div_iff hX_ne, mul_comm]
    exact hcancel
  have hPX_gt : (25 / 17 : ℚ) < oddProduct X s := by
    rw [hPX_eq]
    calc (25 / 17 : ℚ) < ((Y : ℚ) / (X : ℚ)) * 1 := by linarith
      _ ≤ ((Y : ℚ) / (X : ℚ)) * oddProduct Y s :=
          mul_le_mul_of_nonneg_left hPY_lo (by positivity)
  exact ⟨hK_eq, hPX_eq, hPX_gt⟩

/-- **`twojoin` Corollary (a): Merger Impossibility on `j ≤ 34 * A / 483` (`> 56.3%` of Box)
Under `N2630ProductBound` Alone.** -/
theorem twojoin_no_merge_under_N2630 (hP : N2630ProductBound) {B j s : ℕ} (hB : 5 ≤ B)
    (hj_sub : j ≤ 34 * 2 ^ (B - 2) / 483)
    (hX_gt1 : ∀ i < s, 1 < T₁^[i] (2 * 2 ^ (B - 2) + j))
    (hX_dist : ∀ i₁ i₂ : ℕ, i₁ < i₂ → i₂ < s →
      T₁^[i₁] (2 * 2 ^ (B - 2) + j) % 2 = 1 → T₁^[i₂] (2 * 2 ^ (B - 2) + j) % 2 = 1 →
      T₁^[i₁] (2 * 2 ^ (B - 2) + j) ≠ T₁^[i₂] (2 * 2 ^ (B - 2) + j))
    (hY_gt1 : ∀ i < s, 1 < T₁^[i] (3 * 2 ^ (B - 2) + j))
    (hY_dist : ∀ i₁ i₂ : ℕ, i₁ < i₂ → i₂ < s →
      T₁^[i₁] (3 * 2 ^ (B - 2) + j) % 2 = 1 → T₁^[i₂] (3 * 2 ^ (B - 2) + j) % 2 = 1 →
      T₁^[i₁] (3 * 2 ^ (B - 2) + j) ≠ T₁^[i₂] (3 * 2 ^ (B - 2) + j)) :
    T₁^[s] (2 * 2 ^ (B - 2) + j) ≠ T₁^[s] (3 * 2 ^ (B - 2) + j) := by
  let A := 2 ^ (B - 2)
  let X := 2 * A + j
  let Y := 3 * A + j
  have hA_ge8 : 8 ≤ A := by
    dsimp [A]
    calc 8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ (B - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h483j : 483 * j ≤ 34 * A := by
    have hdiv := Nat.mul_div_le (34 * A) 483
    have hj_sub' : j ≤ 34 * A / 483 := hj_sub
    omega
  have hj_lt : j < A / 8 := by
    have hA_dvd8 : 8 * (A / 8) = A := by
      have hsplit : A = 8 * 2 ^ (B - 5) := by
        dsimp [A]
        rw [show B - 2 = 3 + (B - 5) by omega, pow_add]
        norm_num
      omega
    omega
  have hPX : oddProduct X s < 1483 / 1000 := hP X s hX_gt1 hX_dist
  have hPY : oddProduct Y s < 1483 / 1000 := hP Y s hY_gt1 hY_dist
  intro hmerge
  obtain ⟨_, hPX_eq, _⟩ := twojoin_oddCount_eq_and_product_gt hB hj_lt hmerge hPX hPY
  have hY_pos : 0 < Y := by dsimp [Y]; omega
  have hX_pos : 0 < X := by dsimp [X]; omega
  have hPY_lo : (1 : ℚ) ≤ oddProduct Y s := one_le_oddProduct hY_pos s
  have hYX_ge : (1483 / 1000 : ℚ) ≤ (Y : ℚ) / (X : ℚ) := by
    have hXQ_pos : (0 : ℚ) < (X : ℚ) := by exact_mod_cast hX_pos
    rw [div_le_div_iff₀ (by norm_num) hXQ_pos]
    have hnat : 1483 * X ≤ Y * 1000 := by dsimp [X, Y]; omega
    exact_mod_cast hnat
  have hPX_ge : (1483 / 1000 : ℚ) ≤ oddProduct X s := by
    rw [hPX_eq]
    calc (1483 / 1000 : ℚ) = (1483 / 1000) * 1 := by norm_num
      _ ≤ ((Y : ℚ) / (X : ℚ)) * oddProduct Y s :=
          mul_le_mul hYX_ge hPY_lo (by norm_num) (by positivity)
  linarith

/-- **`twojoin` Corollary (b): Merger Impossibility Across 100% of `0 ≤ j < A / 8` Under
`oddProduct X s < 25 / 17` (`N2622`'s `1.44 < 25 / 17 = 1.47058...`).** -/
theorem twojoin_no_merge_of_product_lt_25_17 {B j s : ℕ} (hB : 5 ≤ B)
    (hj : j < 2 ^ (B - 2) / 8)
    (hPX : oddProduct (2 * 2 ^ (B - 2) + j) s < 25 / 17)
    (hPY : oddProduct (3 * 2 ^ (B - 2) + j) s < 1483 / 1000) :
    T₁^[s] (2 * 2 ^ (B - 2) + j) ≠ T₁^[s] (3 * 2 ^ (B - 2) + j) := by
  intro hmerge
  have hPX_1483 : oddProduct (2 * 2 ^ (B - 2) + j) s < 1483 / 1000 :=
    lt_trans hPX (by norm_num)
  obtain ⟨_, _, hPX_gt⟩ := twojoin_oddCount_eq_and_product_gt hB hj hmerge hPX_1483 hPY
  linarith

/-! ### Shared-Prefix (`B - 2` Steps) Multiplicative Product Ratio Bounds -/

private lemma two_pow_mul_iterate_of_oddCount_zero {z : ℕ} :
    ∀ k : ℕ, Collatz.Cycles.oddCount z k = 0 → 2 ^ k * T₁^[k] z = z := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro h0
    rw [oddCount_succ] at h0
    have hk0 : Collatz.Cycles.oddCount z k = 0 := by omega
    have hev : T₁^[k] z % 2 = 0 := by omega
    rw [Function.iterate_succ_apply', T₁_even hev]
    have hdiv : 2 * (T₁^[k] z / 2) = T₁^[k] z := by omega
    calc 2 ^ (k + 1) * (T₁^[k] z / 2)
        = 2 ^ k * (2 * (T₁^[k] z / 2)) := by rw [pow_succ]; ring
      _ = 2 ^ k * T₁^[k] z := by rw [hdiv]
      _ = z := ih hk0

private lemma sum_inv_three_pow_oddCount (z : ℕ) :
    ∀ n : ℕ,
      ∑ i ∈ (Finset.range n).filter (fun i => T₁^[i] z % 2 = 1),
        ((1 / 3 : ℚ) ^ Collatz.Cycles.oddCount z i) =
      (3 / 2 : ℚ) * (1 - (1 / 3 : ℚ) ^ Collatz.Cycles.oddCount z n) := by
  intro n
  induction n with
  | zero =>
    simp [Collatz.Cycles.oddCount]
  | succ n ih =>
    rw [Finset.sum_filter, Finset.sum_range_succ, ← Finset.sum_filter, oddCount_succ]
    split_ifs with hodd
    · rw [ih, hodd, pow_succ]
      ring
    · have hev : T₁^[n] z % 2 = 0 := by omega
      rw [add_zero, hev, Nat.add_zero, ih]

private lemma oddProduct_ratio_step_bound {x y Δ : ℚ} (hΔ : 0 < Δ)
    (hx : 2 * Δ ≤ x) (hy : y = x + Δ) :
    1 ≤ (1 + 1 / (3 * x)) / (1 + 1 / (3 * y)) ∧
      (1 + 1 / (3 * x)) / (1 + 1 / (3 * y)) ≤ 1 + 1 / (18 * Δ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by linarith) hx
  have hy_ge : 3 * Δ ≤ y := by linarith
  have hy_pos : 0 < y := lt_of_lt_of_le (by linarith) hy_ge
  have hden_pos : 0 < 1 + 1 / (3 * y) := by positivity
  constructor
  · rw [one_le_div hden_pos]
    have hdiv : 1 / (3 * y) ≤ 1 / (3 * x) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    linarith
  · rw [div_le_iff₀ hden_pos]
    have h1 : 1 / (3 * x) - 1 / (3 * y) = Δ / (3 * x * y) := by
      rw [hy]
      have hx_ne : x ≠ 0 := hx_pos.ne'
      have hy_ne : x + Δ ≠ 0 := by linarith
      field_simp
      ring
    have hxy_ge : 18 * Δ ^ 2 ≤ 3 * x * y := by
      have hprod : (2 * Δ) * (3 * Δ) ≤ x * y :=
        mul_le_mul hx hy_ge (by linarith) hx_pos.le
      linarith
    have h2 : Δ / (3 * x * y) ≤ 1 / (18 * Δ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h3 : 1 + 1 / (3 * x) ≤ 1 + 1 / (3 * y) + 1 / (18 * Δ) := by linarith
    have hnonneg : 0 ≤ (1 / (18 * Δ)) * (1 / (3 * y)) := by positivity
    linarith

private lemma prefix_ratio_telescope {X Y m : ℕ} (hX_pos : 0 < X) (hY_pos : 0 < Y)
    (hX_ge : 2 * 2 ^ m ≤ X) (hYX : Y = X + 2 ^ m) :
    ∀ k ≤ m,
      (1 : ℚ) ≤ oddProduct X k / oddProduct Y k ∧
      (1 - ∑ i ∈ (Finset.range k).filter (fun i => T₁^[i] X % 2 = 1),
          (1 : ℚ) / (18 * (2 : ℚ) ^ (m - i) * (3 : ℚ) ^ Collatz.Cycles.oddCount X i)) *
        (oddProduct X k / oddProduct Y k) ≤ 1 := by
  have hmod : X ≡ Y [MOD 2 ^ m] := by
    rw [hYX]; unfold Nat.ModEq; simp
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk_le
    obtain ⟨ih_lo, ih_hi⟩ := ih (by omega)
    have hpar_k : T₁^[k] X % 2 = T₁^[k] Y % 2 := parity_eq_of_modEq hmod k (by omega)
    have hPYk_pos : (0 : ℚ) < oddProduct Y k :=
      lt_of_lt_of_le (by norm_num) (one_le_oddProduct hY_pos k)
    have hrat_pos : (0 : ℚ) ≤ oddProduct X k / oddProduct Y k := le_trans (by norm_num) ih_lo
    rw [oddProduct_succ X k, oddProduct_succ Y k,
      Finset.sum_filter, Finset.sum_range_succ, ← Finset.sum_filter]
    split_ifs with hoddX hoddY hoddY
    · -- Both odd at step k
      let ΔN : ℕ := 2 ^ (m - k) * 3 ^ Collatz.Cycles.oddCount X k
      have hlift : T₁^[k] Y = T₁^[k] X + ΔN := by
        have hY_split : Y = X + 2 ^ k * 2 ^ (m - k) := by
          rw [hYX, ← pow_add, Nat.add_sub_of_le (by omega : k ≤ m)]
        rw [hY_split, iterate_add_two_pow_mul X (2 ^ (m - k)) k]
        dsimp [ΔN]; ring
      let Δ : ℚ := (2 : ℚ) ^ (m - k) * (3 : ℚ) ^ Collatz.Cycles.oddCount X k
      have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
      have hx_ge : 2 * Δ ≤ (T₁^[k] X : ℚ) := by
        rw [iterate_T₁_eq_mul_oddProduct hX_pos k]
        have hPXk_lo : (1 : ℚ) ≤ oddProduct X k := one_le_oddProduct hX_pos k
        have hXQ_ge : 2 * (2 : ℚ) ^ m ≤ (X : ℚ) := by exact_mod_cast hX_ge
        have hpow_m : (2 : ℚ) ^ m = (2 : ℚ) ^ (m - k) * (2 : ℚ) ^ k := by
          rw [← pow_add, Nat.sub_add_cancel (by omega : k ≤ m)]
        have h1 : 2 * Δ ≤ (X : ℚ) * ((3 : ℚ) ^ Collatz.Cycles.oddCount X k / (2 : ℚ) ^ k) := by
          dsimp [Δ]
          have h2k_pos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
          rw [← mul_div_assoc, le_div_iff₀ h2k_pos]
          calc (2 * ((2 : ℚ) ^ (m - k) * (3 : ℚ) ^ Collatz.Cycles.oddCount X k)) * (2 : ℚ) ^ k
              = (2 * ((2 : ℚ) ^ (m - k) * (2 : ℚ) ^ k)) * (3 : ℚ) ^ Collatz.Cycles.oddCount X k := by ring
            _ = (2 * (2 : ℚ) ^ m) * (3 : ℚ) ^ Collatz.Cycles.oddCount X k := by rw [← hpow_m]
            _ ≤ (X : ℚ) * (3 : ℚ) ^ Collatz.Cycles.oddCount X k :=
                mul_le_mul_of_nonneg_right hXQ_ge (by positivity)
        calc 2 * Δ = (2 * Δ) * 1 := by ring
          _ ≤ ((X : ℚ) * ((3 : ℚ) ^ Collatz.Cycles.oddCount X k / (2 : ℚ) ^ k)) * oddProduct X k :=
              mul_le_mul h1 hPXk_lo (by norm_num) (by positivity)
      have hy_eq : (T₁^[k] Y : ℚ) = (T₁^[k] X : ℚ) + Δ := by
        rw [hlift]; dsimp [Δ, ΔN]; push_cast; ring
      obtain ⟨hstep_lo, hstep_hi⟩ := oddProduct_ratio_step_bound hΔ_pos hx_ge hy_eq
      have hdiv_rew :
          (oddProduct X k * (1 + 1 / (3 * (T₁^[k] X : ℚ)))) /
            (oddProduct Y k * (1 + 1 / (3 * (T₁^[k] Y : ℚ)))) =
          (oddProduct X k / oddProduct Y k) *
            ((1 + 1 / (3 * (T₁^[k] X : ℚ))) / (1 + 1 / (3 * (T₁^[k] Y : ℚ)))) :=
        mul_div_mul_comm _ _ _ _
      rw [hdiv_rew]
      refine ⟨?_, ?_⟩
      · calc (1 : ℚ) = 1 * 1 := by norm_num
          _ ≤ (oddProduct X k / oddProduct Y k) *
                ((1 + 1 / (3 * (T₁^[k] X : ℚ))) / (1 + 1 / (3 * (T₁^[k] Y : ℚ)))) :=
              mul_le_mul ih_lo hstep_lo (by norm_num) hrat_pos
      · let S : ℚ := ∑ i ∈ (Finset.range k).filter (fun i => T₁^[i] X % 2 = 1),
            (1 : ℚ) / (18 * (2 : ℚ) ^ (m - i) * (3 : ℚ) ^ Collatz.Cycles.oddCount X i)
        have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ => by positivity
        let δ : ℚ := (1 : ℚ) / (18 * (2 : ℚ) ^ (m - k) * (3 : ℚ) ^ Collatz.Cycles.oddCount X k)
        have hδ_eq : δ = 1 / (18 * Δ) := by dsimp [δ, Δ]; ring
        have hδ_nonneg : 0 ≤ δ := by positivity
        change (1 - (S + δ)) * ((oddProduct X k / oddProduct Y k) *
            ((1 + 1 / (3 * (T₁^[k] X : ℚ))) / (1 + 1 / (3 * (T₁^[k] Y : ℚ))))) ≤ 1
        by_cases hc : 0 ≤ 1 - (S + δ)
        · have hpoly : (1 - (S + δ)) * (1 + δ) ≤ 1 - S := by nlinarith
          rw [← hδ_eq] at hstep_hi
          calc (1 - (S + δ)) * ((oddProduct X k / oddProduct Y k) *
                ((1 + 1 / (3 * (T₁^[k] X : ℚ))) / (1 + 1 / (3 * (T₁^[k] Y : ℚ)))))
              ≤ (1 - (S + δ)) * ((oddProduct X k / oddProduct Y k) * (1 + δ)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep_hi hrat_pos) hc
            _ = ((1 - (S + δ)) * (1 + δ)) * (oddProduct X k / oddProduct Y k) := by ring
            _ ≤ (1 - S) * (oddProduct X k / oddProduct Y k) :=
                mul_le_mul_of_nonneg_right hpoly hrat_pos
            _ ≤ 1 := ih_hi
        · have hneg : 1 - (S + δ) ≤ 0 := le_of_not_ge hc
          have hprod_nonneg : 0 ≤ (oddProduct X k / oddProduct Y k) *
              ((1 + 1 / (3 * (T₁^[k] X : ℚ))) / (1 + 1 / (3 * (T₁^[k] Y : ℚ)))) :=
            mul_nonneg hrat_pos (le_trans (by norm_num) hstep_lo)
          exact le_trans (mul_nonpos_of_nonpos_of_nonneg hneg hprod_nonneg) (by norm_num)
    · exfalso; omega
    · exfalso; omega
    · -- Both even at step k
      rw [add_zero, mul_one, mul_one]
      exact ⟨ih_lo, ih_hi⟩

/-- **`twojoin` (`W1731`) Shared-Prefix Multiplicative Product Ratio Bounds.**
For `B ≥ 5`, `A = 2 ^ (B - 2)`, `j < A / 8`, `X = 2 * A + j`, `Y = 3 * A + j`,
`1 ≤ oddProduct X (B - 2) / oddProduct Y (B - 2)` and
`oddProduct X (B - 2) / oddProduct Y (B - 2) < 1013 / 1000` (hence `< 1029 / 1000`). -/
theorem shared_prefix_oddProduct_ratio_bounds {B j : ℕ} (hB : 5 ≤ B)
    (hj : j < 2 ^ (B - 2) / 8) :
    let A := 2 ^ (B - 2)
    let X := 2 * A + j
    let Y := 3 * A + j
    (1 : ℚ) ≤ oddProduct X (B - 2) / oddProduct Y (B - 2) ∧
      oddProduct X (B - 2) / oddProduct Y (B - 2) < 1013 / 1000 ∧
      oddProduct X (B - 2) / oddProduct Y (B - 2) < 1029 / 1000 := by
  let m := B - 2
  have hm3 : 3 ≤ m := by omega
  let A := 2 ^ m
  let X := 2 * A + j
  let Y := 3 * A + j
  have hX_pos : 0 < X := by
    have : 0 < A := Nat.two_pow_pos m
    dsimp [X]; omega
  have hY_pos : 0 < Y := by
    have : 0 < A := Nat.two_pow_pos m
    dsimp [Y]; omega
  have hX_ge : 2 * 2 ^ m ≤ X := by dsimp [X, A]; omega
  have hYX : Y = X + 2 ^ m := by dsimp [X, Y, A]; ring
  obtain ⟨hrat_lo, htele⟩ := prefix_ratio_telescope hX_pos hY_pos hX_ge hYX m le_rfl
  have hm_pow : 2 ^ m / 8 = 2 ^ (m - 3) := by
    have h : 2 ^ m = 2 ^ (m - 3) * 8 := by
      calc 2 ^ m = 2 ^ ((m - 3) + 3) := by rw [Nat.sub_add_cancel hm3]
        _ = 2 ^ (m - 3) * 8 := by rw [pow_add]; norm_num
    rw [h, Nat.mul_div_cancel _ (by decide)]
  have hj_lt_m3 : j < 2 ^ (m - 3) := by
    change j < 2 ^ m / 8 at hj
    rwa [hm_pow] at hj
  -- Bound the filtered sum S_m ≤ 11 / 864
  let term : ℕ → ℚ := fun i =>
    (1 : ℚ) / (18 * (2 : ℚ) ^ (m - i) * (3 : ℚ) ^ Collatz.Cycles.oddCount X i)
  have hS_le : ∑ i ∈ (Finset.range m).filter (fun i => T₁^[i] X % 2 = 1), term i ≤ 11 / 864 := by
    by_cases hj0 : j = 0
    · -- When j = 0, X = 2 ^ (m + 1) has zero odd steps in [0, m)
      have hX_pow : X = 2 ^ (m + 1) := by
        dsimp [X, A]
        rw [hj0, Nat.add_zero, pow_succ]
        ring
      have hall_even : ∀ i < m, T₁^[i] X % 2 = 0 := by
        have hit : ∀ i ≤ m, T₁^[i] (2 ^ (m + 1)) = 2 ^ (m + 1 - i) := by
          intro i
          induction i with
          | zero => intro _; simp
          | succ i ih =>
            intro hi
            rw [Function.iterate_succ_apply', ih (by omega)]
            have hev_p : 2 ^ (m + 1 - i) % 2 = 0 := by
              have hge1 : 1 ≤ m + 1 - i := by omega
              rw [show m + 1 - i = (m - i) + 1 by omega, pow_succ]
              omega
            rw [T₁_even hev_p, show m + 1 - i = (m + 1 - (i + 1)) + 1 by omega, pow_succ,
              Nat.mul_div_cancel _ (by decide)]
        intro i hi
        rw [hX_pow, hit i (le_of_lt hi), show m + 1 - i = (m - i) + 1 by omega, pow_succ]
        omega
      have hfilt_empty : (Finset.range m).filter (fun i => T₁^[i] X % 2 = 1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i hi
        have := hall_even i (Finset.mem_range.mp hi)
        omega
      rw [hfilt_empty, Finset.sum_empty]
      norm_num
    · -- When 1 ≤ j < 2 ^ (m - 3), m ≥ 4 and K := oddCount X (m - 3) ≥ 1
      have hj_pos : 1 ≤ j := by omega
      let K := Collatz.Cycles.oddCount X (m - 3)
      have hK_pos : 1 ≤ K := by
        by_contra hK0
        have hK_eq0 : K = 0 := by omega
        have hmul := two_pow_mul_iterate_of_oddCount_zero (m - 3) hK_eq0
        have hX_mod : X % 2 ^ (m - 3) = j := by
          have hX_split : X = j + 2 ^ (m - 3) * 16 := by
            dsimp [X, A]
            have : 2 ^ m = 2 ^ (m - 3) * 8 := by
              calc 2 ^ m = 2 ^ ((m - 3) + 3) := by rw [Nat.sub_add_cancel hm3]
                _ = 2 ^ (m - 3) * 8 := by rw [pow_add]; norm_num
            rw [this]; ring
          rw [hX_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj_lt_m3]
        have hmul_mod : (2 ^ (m - 3) * T₁^[m - 3] X) % 2 ^ (m - 3) = 0 :=
          Nat.mul_mod_right _ _
        rw [hmul, hX_mod] at hmul_mod
        omega
      -- Split range m into range (m - 3) and the 3 terminal steps m - 3, m - 2, m - 1
      let g : ℕ → ℚ := fun i => if T₁^[i] X % 2 = 1 then term i else 0
      have hfilt_eq : ∑ i ∈ (Finset.range m).filter (fun i => T₁^[i] X % 2 = 1), term i =
          ∑ i ∈ Finset.range m, g i := by
        rw [Finset.sum_filter]
      rw [hfilt_eq, show m = (m - 3) + 3 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      -- Prefix bound over i < m - 3 (where 2 ^ (m - i) ≥ 16)
      have hpre_le : ∑ i ∈ Finset.range (m - 3), g i ≤
          (1 / 288 : ℚ) * ((3 / 2 : ℚ) * (1 - (1 / 3 : ℚ) ^ K)) := by
        rw [← sum_inv_three_pow_oddCount X (m - 3), Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_le_sum fun i hi => ?_
        have hi_lt : i < m - 3 := Finset.mem_range.mp hi
        dsimp [g, term]
        split_ifs with hodd
        · have h2_ge : (16 : ℚ) ≤ (2 : ℚ) ^ (m - i) := by
            calc (16 : ℚ) = (2 : ℚ) ^ 4 := by norm_num
              _ ≤ (2 : ℚ) ^ (m - i) := by
                exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (by omega) :
                  2 ^ 4 ≤ 2 ^ (m - i))
          have h3_pos : (0 : ℚ) < (3 : ℚ) ^ Collatz.Cycles.oddCount X i := by positivity
          have hrew : (1 / 288 : ℚ) * (1 / 3 : ℚ) ^ Collatz.Cycles.oddCount X i =
              1 / (18 * 16 * (3 : ℚ) ^ Collatz.Cycles.oddCount X i) := by
            rw [one_div_pow]; field_simp; norm_num
          rw [hrew]
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          exact mul_le_mul_of_nonneg_right (by linarith) h3_pos.le
        · simp
      -- Suffix bound over the 3 steps m - 3, m - 2, m - 1: ≤ 1 / (36 * 3 ^ K)
      have hsuf_le : g (m - 3) + g (m - 3 + 1) + g (m - 3 + 2) ≤ 1 / (36 * (3 : ℚ) ^ K) := by
        have hg_def : ∀ i : ℕ, g i =
            if T₁^[i] X % 2 = 1 then
              (1 : ℚ) / (18 * (2 : ℚ) ^ (m - i) * (3 : ℚ) ^ Collatz.Cycles.oddCount X i)
            else 0 := fun _ => rfl
        have hm_sub0 : m - (m - 3) = 3 := by omega
        have hm_sub1 : m - (m - 3 + 1) = 2 := by omega
        have hm_sub2 : m - (m - 3 + 2) = 1 := by omega
        have hK0 : Collatz.Cycles.oddCount X (m - 3) = K := rfl
        have hK1 : Collatz.Cycles.oddCount X (m - 3 + 1) = K + T₁^[m - 3] X % 2 :=
          oddCount_succ X (m - 3)
        have hK2 : Collatz.Cycles.oddCount X (m - 3 + 2) =
            K + T₁^[m - 3] X % 2 + T₁^[m - 3 + 1] X % 2 := by
          rw [show m - 3 + 2 = (m - 3 + 1) + 1 by omega, oddCount_succ, hK1]
        rw [hg_def (m - 3), hg_def (m - 3 + 1), hg_def (m - 3 + 2),
          hm_sub0, hm_sub1, hm_sub2, hK0, hK1, hK2]
        have h3K_pos : (0 : ℚ) < (3 : ℚ) ^ K := by positivity
        have h3K_ne : (3 : ℚ) ^ K ≠ 0 := h3K_pos.ne'
        rw [le_div_iff₀ (by positivity : (0 : ℚ) < 36 * (3 : ℚ) ^ K)]
        rcases Nat.mod_two_eq_zero_or_one (T₁^[m - 3] X) with b0 | b0 <;>
          rcases Nat.mod_two_eq_zero_or_one (T₁^[m - 3 + 1] X) with b1 | b1 <;>
          rcases Nat.mod_two_eq_zero_or_one (T₁^[m - 3 + 2] X) with b2 | b2 <;>
          · rw [b0, b1, b2]
            simp only [↓reduceIte, zero_ne_one, Nat.add_zero, pow_add, pow_one]
            field_simp [h3K_ne]
            norm_num
      -- Combine prefix + suffix for K = 1 vs K ≥ 2
      by_cases hK1_eq : K = 1
      · rw [hK1_eq] at hpre_le hsuf_le
        norm_num at hpre_le hsuf_le
        linarith
      · have hK2_ge : 2 ≤ K := by omega
        have h3K_ge9 : (9 : ℚ) ≤ (3 : ℚ) ^ K := by
          calc (9 : ℚ) = (3 : ℚ) ^ 2 := by norm_num
            _ ≤ (3 : ℚ) ^ K := by
              exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hK2_ge : 3 ^ 2 ≤ 3 ^ K)
        have hpre_192 : (1 / 288 : ℚ) * ((3 / 2 : ℚ) * (1 - (1 / 3 : ℚ) ^ K)) ≤ 1 / 192 := by
          have : (0 : ℚ) ≤ (1 / 3 : ℚ) ^ K := by positivity
          linarith
        have hsuf_324 : (1 : ℚ) / (36 * (3 : ℚ) ^ K) ≤ 1 / 324 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        linarith
  have hrat_hi : oddProduct X m / oddProduct Y m < 1013 / 1000 := by
    have hcoeff : (853 / 864 : ℚ) ≤
        1 - ∑ i ∈ (Finset.range m).filter (fun i => T₁^[i] X % 2 = 1), term i := by
      linarith
    have hrat_pos : (0 : ℚ) ≤ oddProduct X m / oddProduct Y m := le_trans (by norm_num) hrat_lo
    have hmul : (853 / 864 : ℚ) * (oddProduct X m / oddProduct Y m) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right hcoeff hrat_pos) htele
    linarith
  exact ⟨hrat_lo, hrat_hi, lt_trans hrat_hi (by norm_num)⟩

end Collatz.FourStepSeparation
