import Collatz.Cycles
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Polynomial Growth of Collatz Predecessors (`X ^ 0.841` / Claim `C04`) and Logarithmic-Time Convergence (`X ^ 0.75`)

This module formalizes unconditional polynomial lower bounds on Collatz predecessor counts
(Claim `C04`: Korec 1994, Applegate–Lagarias 1995, and **Krasikov–Lagarias 2003 (`X ^ 0.84`)**,
pushed slightly further to **`X ^ (841 / 1000) = X ^ 0.841`**) as well as an unconditional
**`X ^ (3 / 4) = X ^ 0.75`** polynomial lower bound on logarithmic-time convergence
`Collatz.countReachWithin 10.46 X` (Claim `C10` step-constant `10.46`).

## Main Exported Results (`namespace Collatz.PredecessorGrowth`)

* **Claim `C04` (`X ^ (21 / 25) = X ^ 0.84` and `X ^ (841 / 1000) = X ^ 0.841`)**:
  - `card_predecessors_ge_rpow_841_1000`, `card_predecessors_ge_rpow_c04`
  - `card_reachesOne_ge_rpow_841_1000_explicit` (`c₀ = 1 / 238000` for all `X ≥ 2`),
    `card_reachesOne_ge_rpow_841_1000`
  - `card_reachesOne_ge_rpow_c04_explicit` (`c₀ = 1 / 238000` for all `X ≥ 2`),
    `card_reachesOne_ge_rpow_c04`
  - `card_predecessors_ge_rpow_four_fifths`, `card_reachesOne_ge_rpow_four_fifths_explicit`,
    `card_reachesOne_ge_rpow_four_fifths` (Wave-1 `k = 7` `X ^ (4 / 5)` bounds).
* **Logarithmic-Time Convergence (`Collatz.countReachWithin 10.46 X`)**:
  - `countReachWithin_ge_rpow_three_fourths_explicit` (`c₀ = 1 / 4620000` for all `X ≥ 2`),
    `countReachWithin_ge_rpow_three_fourths` (`X ^ (3 / 4)` via a 4-credit step-surplus certificate
    modulo `3 ^ 6 = 729` from root `a = 5461`, `T^[15] 5461 = 1`)
  - `countReachWithin_ge_rpow_two_fifths_explicit`, `countReachWithin_ge_rpow_two_fifths`
    (Wave-1 `k = 3`, `j ≥ 2` `X ^ (2 / 5)` bounds).
-/

namespace Collatz.PredecessorGrowth

open Finset Real

/-! ## §1. Packed Minimax Certificate Structure and Kernel Verifier -/

/-- Extract the `idx`-th 20-bit unsigned integer entry from a packed `ℕ`. -/
def unpack20 (packed idx : ℕ) : ℕ :=
  (packed >>> (idx * 20)) &&& 0xFFFFF

/-- Exact integer minimax certificate for exponent `α = p / q` modulo `3 ^ k` using
inverse branches `j ∈ [jmin, J]`. -/
structure Cert where
  k : ℕ
  p : ℕ
  q : ℕ
  jmin : ℕ
  J : ℕ
  den : ℕ
  wmax : ℕ
  nums : ℕ
  W : ℕ

/-- Valid inverse branch exponents `j ∈ [jmin, J]` from `v` whose predecessor `(2^j * v - 1) / 3`
is an integer coprime to `3`. -/
def branchList (jmin J v : ℕ) : List ℕ :=
  (List.range' jmin (J + 1 - jmin)).filter fun j =>
    (2 ^ j * v - 1) % 3 == 0 && ((2 ^ j * v - 1) / 3) % 3 != 0

/-- Weighted sum of child residue weights for a `3 ^ (k + 1)` lift `r_up`. -/
def sumBranches (jmin J mod nums W r_up : ℕ) : ℕ :=
  ((branchList jmin J r_up).map fun j =>
    unpack20 nums j * unpack20 W (((2 ^ j * r_up - 1) / 3) % mod)).sum

/-- Certificate check that `(nums[j] / den) ≤ (3 / 2^j) ^ (p / q)` via exact integer powers. -/
def checkNum (c : Cert) (j : ℕ) : Bool :=
  decide ((unpack20 c.nums j) ^ c.q * 2 ^ (j * c.p) ≤ 3 ^ c.p * c.den ^ c.q)

/-- Certificate check at residue `r < 3 ^ k` across all three lifts `r + m * 3 ^ k` (`m ∈ {0, 1, 2}`). -/
def checkState (c : Cert) (mod r : ℕ) : Bool :=
  decide (unpack20 c.W r ≤ c.wmax) &&
  (if r % 3 == 0 then true else
    decide (0 < unpack20 c.W r) &&
    decide (c.den * unpack20 c.W r ≤ sumBranches c.jmin c.J mod c.nums c.W r) &&
    decide (c.den * unpack20 c.W r ≤ sumBranches c.jmin c.J mod c.nums c.W (r + mod)) &&
    decide (c.den * unpack20 c.W r ≤ sumBranches c.jmin c.J mod c.nums c.W (r + 2 * mod)))

/-- Full decidable certificate validity check. -/
def checkCert (c : Cert) : Bool :=
  decide (1 ≤ c.k) && decide (0 < c.q) && decide (0 < c.den) &&
  decide (0 < c.wmax) && decide (1 ≤ c.jmin) && decide (c.jmin ≤ c.J) &&
  (List.range' c.jmin (c.J + 1 - c.jmin)).all (checkNum c) &&
  (List.range (3 ^ c.k)).all (checkState c (3 ^ c.k))

lemma checkCert_params {c : Cert} (hc : checkCert c = true) :
    1 ≤ c.k ∧ 0 < c.q ∧ 0 < c.den ∧ 0 < c.wmax ∧ 1 ≤ c.jmin ∧ c.jmin ≤ c.J := by
  simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at hc
  tauto

lemma checkCert_num {c : Cert} (hc : checkCert c = true) {j : ℕ}
    (hj : j ∈ List.range' c.jmin (c.J + 1 - c.jmin)) :
    (unpack20 c.nums j) ^ c.q * 2 ^ (j * c.p) ≤ 3 ^ c.p * c.den ^ c.q := by
  simp only [checkCert, Bool.and_eq_true, List.all_eq_true, checkNum, decide_eq_true_eq] at hc
  exact hc.1.2 j hj

lemma checkCert_wmax {c : Cert} (hc : checkCert c = true) {r : ℕ} (hr : r < 3 ^ c.k) :
    unpack20 c.W r ≤ c.wmax := by
  simp only [checkCert, Bool.and_eq_true, List.all_eq_true] at hc
  have hst := hc.2 r (List.mem_range.mpr hr)
  simp only [checkState, Bool.and_eq_true, decide_eq_true_eq] at hst
  exact hst.1

lemma checkCert_wpos {c : Cert} (hc : checkCert c = true) {r : ℕ} (hr : r < 3 ^ c.k)
    (hmod3 : r % 3 ≠ 0) : 0 < unpack20 c.W r := by
  simp only [checkCert, Bool.and_eq_true, List.all_eq_true] at hc
  have hst := hc.2 r (List.mem_range.mpr hr)
  have hbeq : (r % 3 == 0) = false := beq_false_of_ne hmod3
  simp only [checkState, hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq] at hst
  exact hst.2.1.1.1

lemma checkCert_step {c : Cert} (hc : checkCert c = true) {r m : ℕ} (hr : r < 3 ^ c.k)
    (hmod3 : r % 3 ≠ 0) (hm : m < 3) :
    c.den * unpack20 c.W r ≤
      sumBranches c.jmin c.J (3 ^ c.k) c.nums c.W (r + m * 3 ^ c.k) := by
  simp only [checkCert, Bool.and_eq_true, List.all_eq_true] at hc
  have hst := hc.2 r (List.mem_range.mpr hr)
  have hbeq : (r % 3 == 0) = false := beq_false_of_ne hmod3
  simp only [checkState, hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq] at hst
  obtain ⟨-, ⟨⟨_, h0⟩, h1⟩, h2⟩ := hst
  have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hm_cases with rfl | rfl | rfl
  · simpa using h0
  · simpa using h1
  · exact h2

/-! ## §2. Inverse Collatz Branches, Unique Parent, and Acyclicity -/

/-- Inverse Collatz candidate `(2 ^ j * v - 1) / 3`. -/
def childVal (j v : ℕ) : ℕ := (2 ^ j * v - 1) / 3

/-- Finset of valid inverse Collatz children of `v` for branch exponents `j ∈ [jmin, J]`. -/
def validChildren (jmin J v : ℕ) : Finset ℕ :=
  (branchList jmin J v).toFinset.image (fun j => childVal j v)

lemma nodup_branchList (jmin J v : ℕ) : (branchList jmin J v).Nodup :=
  List.Nodup.filter _ List.nodup_range'

lemma mem_branchList_iff {jmin J v j : ℕ} (hJ : jmin ≤ J) :
    j ∈ branchList jmin J v ↔
      jmin ≤ j ∧ j ≤ J ∧ (2 ^ j * v - 1) % 3 = 0 ∧ ((2 ^ j * v - 1) / 3) % 3 ≠ 0 := by
  simp only [branchList, List.mem_filter, List.mem_range', Bool.and_eq_true, beq_iff_eq,
    bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, h1, h2⟩
    exact ⟨by omega, by omega, h1, h2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨j - jmin, by omega, by omega⟩, h3, h4⟩

/-- `j` steps of `T` divide `2 ^ j * v` back down to `v`. -/
lemma iterate_T_two_pow_mul (j v : ℕ) : T^[j] (2 ^ j * v) = v := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    have hev : (2 ^ (j + 1) * v) % 2 = 0 := by
      rw [pow_succ', mul_assoc]
      omega
    have hdiv : (2 ^ (j + 1) * v) / 2 = 2 ^ j * v := by
      rw [pow_succ', mul_assoc]
      omega
    have hT : T (2 ^ (j + 1) * v) = 2 ^ j * v := by
      unfold T
      rw [if_pos hev, hdiv]
    rw [hT, ih]

/-- Arithmetic and orbit properties of any valid child `u = childVal j v` when `5 ≤ v` is odd
and `1 ≤ j`. -/
lemma childVal_props {j v : ℕ} (hj1 : 1 ≤ j) (hv5 : 5 ≤ v)
    (hdiv3 : (2 ^ j * v - 1) % 3 = 0) (hmod3 : ((2 ^ j * v - 1) / 3) % 3 ≠ 0) :
    3 * childVal j v + 1 = 2 ^ j * v ∧
      5 ≤ childVal j v ∧
      childVal j v % 2 = 1 ∧
      childVal j v % 3 ≠ 0 ∧
      T^[j + 1] (childVal j v) = v := by
  have hj_pow : 2 ≤ 2 ^ j := by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have := Nat.one_le_two_pow (n := j')
    rw [pow_succ]
    omega
  have hev_pow : (2 ^ j * v) % 2 = 0 := by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [pow_succ', mul_assoc]
    omega
  have hge10 : 10 ≤ 2 ^ j * v := by nlinarith
  have heq : 3 * childVal j v + 1 = 2 ^ j * v := by
    unfold childVal
    omega
  have hodd : childVal j v % 2 = 1 := by omega
  have h3 : childVal j v % 3 ≠ 0 := hmod3
  have hge5 : 5 ≤ childVal j v := by omega
  have hTu : T (childVal j v) = 2 ^ j * v := by
    unfold T
    rw [if_neg (by omega), heq]
  have hit : T^[j + 1] (childVal j v) = v := by
    rw [Function.iterate_succ_apply, hTu, iterate_T_two_pow_mul]
  exact ⟨heq, hge5, hodd, h3, hit⟩

/-- Unique factorization into `2 ^ j * v` with odd `v`. -/
lemma two_pow_mul_odd_inj {j₁ j₂ v₁ v₂ : ℕ} (hv₁ : v₁ % 2 = 1) (hv₂ : v₂ % 2 = 1)
    (heq : 2 ^ j₁ * v₁ = 2 ^ j₂ * v₂) : j₁ = j₂ ∧ v₁ = v₂ := by
  induction j₁ generalizing j₂ with
  | zero =>
    cases j₂ with
    | zero => simp at heq; exact ⟨rfl, heq⟩
    | succ k =>
      simp only [pow_zero, one_mul, pow_succ', mul_assoc] at heq
      omega
  | succ k₁ ih =>
    cases j₂ with
    | zero =>
      simp only [pow_zero, one_mul, pow_succ', mul_assoc] at heq
      omega
    | succ k₂ =>
      simp only [pow_succ', mul_assoc] at heq
      have heq' : 2 ^ k₁ * v₁ = 2 ^ k₂ * v₂ := by omega
      obtain ⟨rfl, rfl⟩ := ih heq'
      exact ⟨rfl, rfl⟩

/-- On valid branches from `v ≥ 5`, `j ↦ childVal j v` is injective. -/
lemma childVal_injOn {jmin J v : ℕ} (hjmin : 1 ≤ jmin) (hJ : jmin ≤ J) (hv5 : 5 ≤ v)
    (hv_odd : v % 2 = 1) :
    Set.InjOn (fun j => childVal j v) (branchList jmin J v).toFinset := by
  intro j₁ hj₁ j₂ hj₂ heq
  rw [Finset.mem_coe, List.mem_toFinset, mem_branchList_iff hJ] at hj₁ hj₂
  have h1 := (childVal_props (by omega) hv5 hj₁.2.2.1 hj₁.2.2.2).1
  have h2 := (childVal_props (by omega) hv5 hj₂.2.2.1 hj₂.2.2.2).1
  dsimp at heq
  have hpow : 2 ^ j₁ * v = 2 ^ j₂ * v := by omega
  exact (two_pow_mul_odd_inj hv_odd hv_odd hpow).1

/-- Unique parent lemma: a number `u` cannot be a valid child of two distinct odd numbers `≥ 5`. -/
lemma unique_parent_of_validChildren {jmin J v₁ v₂ u : ℕ} (hjmin : 1 ≤ jmin) (hJ : jmin ≤ J)
    (hv₁5 : 5 ≤ v₁) (hv₁_odd : v₁ % 2 = 1) (hv₂5 : 5 ≤ v₂) (hv₂_odd : v₂ % 2 = 1)
    (hu₁ : u ∈ validChildren jmin J v₁) (hu₂ : u ∈ validChildren jmin J v₂) :
    v₁ = v₂ := by
  simp only [validChildren, Finset.mem_image, List.mem_toFinset, mem_branchList_iff hJ] at hu₁ hu₂
  obtain ⟨j₁, ⟨hj₁, _, hd₁, hm₁⟩, rfl⟩ := hu₁
  obtain ⟨j₂, ⟨hj₂, _, hd₂, hm₂⟩, heq⟩ := hu₂
  have h1 := (childVal_props (by omega) hv₁5 hd₁ hm₁).1
  have h2 := (childVal_props (by omega) hv₂5 hd₂ hm₂).1
  have hpow : 2 ^ j₁ * v₁ = 2 ^ j₂ * v₂ := by omega
  exact (two_pow_mul_odd_inj hv₁_odd hv₂_odd hpow).2

/-- No `a ≥ 5` that reaches `1` can lie on a positive-length cycle of `T`. -/
lemma not_periodic_of_ge_five_reachesOne {a m : ℕ} (ha5 : 5 ≤ a) (ha_reach : ReachesOne a)
    (hm : 0 < m) (hper : T^[m] a = a) : False := by
  obtain ⟨k, hk⟩ := ha_reach
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp at hk; omega
    · exact hpos
  have hkm : k ≤ m * k := Nat.le_mul_of_pos_left k hm
  have hmul : T^[m * k] a = a := Collatz.Cycles.iterate_mul_eq hper k
  rw [show m * k = (m * k - k) + k by omega, Function.iterate_add_apply, hk] at hmul
  rcases Collatz.Cycles.iterate_T_one (m * k - k) with h | h | h <;> omega

/-! ## §3. Potential Non-Decrease and Top-Down Finset Expansion -/

/-- Residue weight of `w` modulo `3 ^ c.k`. -/
def weight (c : Cert) (w : ℕ) : ℕ :=
  unpack20 c.W (w % 3 ^ c.k)

/-- Weighted Riesz potential `Φ(F) = ∑_{w ∈ F} W[w mod 3^k] · (X / w) ^ (p / q)`. -/
noncomputable def potential (c : Cert) (X : ℕ) (F : Finset ℕ) : ℝ :=
  ∑ w ∈ F, (weight c w : ℝ) * ((X : ℝ) / (w : ℝ)) ^ ((c.p : ℝ) / (c.q : ℝ))

/-- When `1 ≤ k`, reducing modulo `3 ^ k` preserves the residue modulo `3`. -/
lemma mod_three_pow_mod_three {k w : ℕ} (hk : 1 ≤ k) : (w % 3 ^ k) % 3 = w % 3 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hdiv := Nat.div_add_mod w (3 ^ (k' + 1))
  have hpow : 3 ^ (k' + 1) * (w / 3 ^ (k' + 1)) = (3 ^ k' * (w / 3 ^ (k' + 1))) * 3 := by
    rw [pow_succ]
    ring
  have hw : w = w % 3 ^ (k' + 1) + (3 ^ k' * (w / 3 ^ (k' + 1))) * 3 := by omega
  conv_rhs => rw [hw]
  rw [Nat.add_mul_mod_self_right]

/-- Decomposition `v = r_up + t * (3 * 3 ^ k)` relates `2 ^ j * v - 1` and `2 ^ j * r_up - 1`
both modulo `3` and after dividing by `3` modulo `3 ^ k`. -/
lemma lift_congruence {k j v : ℕ} (hk : 1 ≤ k) (hv3 : v % 3 ≠ 0) :
    let M := 3 ^ k
    let r_up := v % M + ((v / M) % 3) * M
    (2 ^ j * v - 1) % 3 = (2 ^ j * r_up - 1) % 3 ∧
      ((2 ^ j * v - 1) / 3) % 3 = ((2 ^ j * r_up - 1) / 3) % 3 ∧
      childVal j v % M = childVal j r_up % M := by
  intro M r_up
  have hr3 : (v % M) % 3 ≠ 0 := by
    dsimp [M]
    rw [mod_three_pow_mod_three hk]
    exact hv3
  have hr_pos : 1 ≤ r_up := by
    have : 1 ≤ v % M := by omega
    dsimp [r_up]
    omega
  have hpow_pos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hA_pos : 1 ≤ 2 ^ j * r_up := Nat.mul_le_mul hpow_pos hr_pos
  let t := (v / M) / 3
  have hv_decomp : v = r_up + t * (3 * M) := by
    have h1 := Nat.div_add_mod v M
    have h2 := Nat.div_add_mod (v / M) 3
    dsimp [r_up, t]
    nlinarith
  have hsub : 2 ^ j * v - 1 = (2 ^ j * r_up - 1) + (2 ^ j * t * M) * 3 := by
    rw [hv_decomp]
    have : 2 ^ j * (r_up + t * (3 * M)) = 2 ^ j * r_up + (2 ^ j * t * M) * 3 := by ring
    omega
  have hmod3 : (2 ^ j * v - 1) % 3 = (2 ^ j * r_up - 1) % 3 := by
    rw [hsub, Nat.add_mul_mod_self_right]
  have hdiv3 : (2 ^ j * v - 1) / 3 = (2 ^ j * r_up - 1) / 3 + (2 ^ j * t) * M := by
    rw [hsub, show 2 ^ j * t * M = (2 ^ j * t) * M by ring,
      Nat.add_mul_div_right _ _ (by norm_num : 0 < 3)]
  have hq_mod3 : ((2 ^ j * v - 1) / 3) % 3 = ((2 ^ j * r_up - 1) / 3) % 3 := by
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hM3 : (2 ^ j * t) * M = (2 ^ j * t * 3 ^ k') * 3 := by
      dsimp [M]
      rw [hk', pow_succ]
      ring
    rw [hdiv3, hM3, Nat.add_mul_mod_self_right]
  have hq_modM : childVal j v % M = childVal j r_up % M := by
    unfold childVal
    rw [hdiv3, Nat.add_mul_mod_self_right]
  exact ⟨hmod3, hq_mod3, hq_modM⟩

lemma branchList_eq_lift {k jmin J v : ℕ} (hk : 1 ≤ k) (hv3 : v % 3 ≠ 0) :
    branchList jmin J v = branchList jmin J (v % 3 ^ k + ((v / 3 ^ k) % 3) * 3 ^ k) := by
  unfold branchList
  refine List.filter_congr fun j _ => ?_
  obtain ⟨h1, h2, _⟩ := lift_congruence (j := j) hk hv3
  simp only [h1, h2]

/-- Exact integer certificate bound `(nums[j])^q * 2^(j*p) ≤ 3^p * den^q` implies
`(nums[j] : ℝ) / den ≤ (3 / 2^j) ^ (p / q)`. -/
lemma num_div_den_le_rpow {N den p q j : ℕ} (hq : 0 < q) (hden : 0 < den)
    (hnum : N ^ q * 2 ^ (j * p) ≤ 3 ^ p * den ^ q) :
    (N : ℝ) / (den : ℝ) ≤ ((3 : ℝ) / (2 : ℝ) ^ j) ^ ((p : ℝ) / (q : ℝ)) := by
  have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hcast : (N : ℝ) ^ q * (2 : ℝ) ^ (j * p) ≤ (3 : ℝ) ^ p * (den : ℝ) ^ q := by
    exact_mod_cast hnum
  rw [pow_mul] at hcast
  have hpow : ((N : ℝ) / (den : ℝ)) ^ q ≤ ((3 : ℝ) / (2 : ℝ) ^ j) ^ p := by
    rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hr := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))
  rw [← Real.rpow_natCast ((N : ℝ) / (den : ℝ)) q, ← Real.rpow_mul (by positivity),
    mul_one_div_cancel hqR.ne', Real.rpow_one] at hr
  rw [← Real.rpow_natCast ((3 : ℝ) / (2 : ℝ) ^ j) p, ← Real.rpow_mul (by positivity),
    mul_one_div] at hr
  exact hr

/-- Single-vertex potential expansion inequality: expanding `v₀` into `validChildren c.jmin c.J v₀`
never decreases the potential. -/
lemma potential_single_le_children {c : Cert} (hc : checkCert c = true) {X v₀ : ℕ}
    (hX : 0 < X) (hv₀5 : 5 ≤ v₀) (hv₀_odd : v₀ % 2 = 1) (hv₀3 : v₀ % 3 ≠ 0) :
    (weight c v₀ : ℝ) * ((X : ℝ) / (v₀ : ℝ)) ^ ((c.p : ℝ) / (c.q : ℝ)) ≤
      ∑ u ∈ validChildren c.jmin c.J v₀,
        (weight c u : ℝ) * ((X : ℝ) / (u : ℝ)) ^ ((c.p : ℝ) / (c.q : ℝ)) := by
  obtain ⟨hk, hq, hden, _, hjmin, hJ⟩ := checkCert_params hc
  let M := 3 ^ c.k
  let r := v₀ % M
  let m := (v₀ / M) % 3
  let r_up := r + m * M
  have hM_pos : 0 < M := pow_pos (by norm_num) c.k
  have hr_lt : r < M := Nat.mod_lt v₀ hM_pos
  have hr3 : r % 3 ≠ 0 := by
    dsimp [r, M]
    rw [mod_three_pow_mod_three hk]
    exact hv₀3
  have hm_lt : m < 3 := Nat.mod_lt _ (by norm_num)
  have hstep_nat := checkCert_step hc hr_lt hr3 hm_lt
  -- Rewrite sumBranches on r_up as a Finset sum over (branchList c.jmin c.J v₀).toFinset
  have hbl_eq : branchList c.jmin c.J v₀ = branchList c.jmin c.J r_up :=
    branchList_eq_lift hk hv₀3
  have hsum_nat :
      sumBranches c.jmin c.J M c.nums c.W r_up =
        ∑ j ∈ (branchList c.jmin c.J v₀).toFinset,
          unpack20 c.nums j * weight c (childVal j v₀) := by
    unfold sumBranches
    rw [← List.sum_toFinset _ (nodup_branchList c.jmin c.J r_up), ← hbl_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨_, _, hmodM⟩ := lift_congruence (k := c.k) (j := j) hk hv₀3
    unfold weight
    unfold childVal at hmodM ⊢
    dsimp [M, r_up, r, m] at hmodM ⊢
    rw [hmodM]
  rw [hsum_nat] at hstep_nat
  have hstepR :
      (c.den : ℝ) * (weight c v₀ : ℝ) ≤
        ∑ j ∈ (branchList c.jmin c.J v₀).toFinset,
          (unpack20 c.nums j : ℝ) * (weight c (childVal j v₀) : ℝ) := by
    unfold weight
    exact_mod_cast hstep_nat
  have hdenR : (0 : ℝ) < c.den := by exact_mod_cast hden
  have hdiv_step :
      (weight c v₀ : ℝ) ≤
        ∑ j ∈ (branchList c.jmin c.J v₀).toFinset,
          ((unpack20 c.nums j : ℝ) / (c.den : ℝ)) * (weight c (childVal j v₀) : ℝ) := by
    refine le_of_mul_le_mul_left ?_ hdenR
    rw [Finset.mul_sum]
    refine le_trans hstepR (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    have : (c.den : ℝ) ≠ 0 := hdenR.ne'
    field_simp
  let α : ℝ := (c.p : ℝ) / (c.q : ℝ)
  have hα : 0 ≤ α := by positivity
  have hXv_nonneg : 0 ≤ ((X : ℝ) / (v₀ : ℝ)) ^ α := Real.rpow_nonneg (by positivity) α
  have hmul_step := mul_le_mul_of_nonneg_right hdiv_step hXv_nonneg
  rw [Finset.sum_mul] at hmul_step
  -- Rewrite RHS Finset.image sum via childVal_injOn
  unfold validChildren
  rw [Finset.sum_image (childVal_injOn hjmin hJ hv₀5 hv₀_odd)]
  refine le_trans hmul_step (Finset.sum_le_sum fun j hj => ?_)
  have hj_mem := (mem_branchList_iff hJ).mp (List.mem_toFinset.mp hj)
  have hj_range : j ∈ List.range' c.jmin (c.J + 1 - c.jmin) := by
    rw [List.mem_range']
    exact ⟨j - c.jmin, by omega, by omega⟩
  have hnum_le := num_div_den_le_rpow hq hden (checkCert_num hc hj_range)
  obtain ⟨heq_u, hu5, _, _, _⟩ := childVal_props (by omega) hv₀5 hj_mem.2.2.1 hj_mem.2.2.2
  have huR_pos : (0 : ℝ) < childVal j v₀ := by exact_mod_cast (by omega : 0 < childVal j v₀)
  have hvR_pos : (0 : ℝ) < v₀ := by exact_mod_cast (by omega : 0 < v₀)
  have h3u_le : 3 * (childVal j v₀ : ℝ) ≤ (2 : ℝ) ^ j * (v₀ : ℝ) := by
    have : 3 * childVal j v₀ ≤ 2 ^ j * v₀ := by omega
    exact_mod_cast this
  have hratio : ((3 : ℝ) / (2 : ℝ) ^ j) * ((X : ℝ) / (v₀ : ℝ)) ≤ (X : ℝ) / (childVal j v₀ : ℝ) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) huR_pos]
    have hXR : (0 : ℝ) ≤ X := by positivity
    nlinarith
  have hrpow_ratio :
      ((3 : ℝ) / (2 : ℝ) ^ j) ^ α * ((X : ℝ) / (v₀ : ℝ)) ^ α ≤
        ((X : ℝ) / (childVal j v₀ : ℝ)) ^ α := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hratio hα
  have h1 :
      ((unpack20 c.nums j : ℝ) / (c.den : ℝ)) * ((X : ℝ) / (v₀ : ℝ)) ^ α ≤
        ((X : ℝ) / (childVal j v₀ : ℝ)) ^ α :=
    le_trans (mul_le_mul_of_nonneg_right hnum_le hXv_nonneg) hrpow_ratio
  have hw_nonneg : (0 : ℝ) ≤ weight c (childVal j v₀) := by positivity
  calc
    ((unpack20 c.nums j : ℝ) / (c.den : ℝ)) * (weight c (childVal j v₀) : ℝ) *
        ((X : ℝ) / (v₀ : ℝ)) ^ α
      = (weight c (childVal j v₀) : ℝ) *
          (((unpack20 c.nums j : ℝ) / (c.den : ℝ)) * ((X : ℝ) / (v₀ : ℝ)) ^ α) := by ring
    _ ≤ (weight c (childVal j v₀) : ℝ) * ((X : ℝ) / (childVal j v₀ : ℝ)) ^ α :=
        mul_le_mul_of_nonneg_left h1 hw_nonneg

/-- Invariant maintained during top-down frontier expansion from root `a` below bound `X`. -/
structure ExpansionInv (c : Cert) (a X : ℕ) (NodeOK : ℕ → Prop) (F E : Finset ℕ) : Prop where
  disj : Disjoint F E
  valid : ∀ w ∈ F ∪ E,
    w < X ∧ 5 ≤ w ∧ w % 2 = 1 ∧ w % 3 ≠ 0 ∧ (∃ k, T^[k] w = a) ∧ NodeOK w
  parent : ∀ w ∈ F ∪ E, w ≠ a → ∃ v ∈ E, w ∈ validChildren c.jmin c.J v
  pot_ge : potential c X {a} ≤ potential c X F

lemma expansionInv_init (c : Cert) {a X : ℕ} {NodeOK : ℕ → Prop}
    (haX : a < X) (ha5 : 5 ≤ a) (ha_odd : a % 2 = 1) (ha_mod3 : a % 3 ≠ 0) (ha_ok : NodeOK a) :
    ExpansionInv c a X NodeOK {a} ∅ := by
  refine ⟨disjoint_empty_right _, ?_, ?_, le_rfl⟩
  · intro w hw
    simp only [union_empty, mem_singleton] at hw
    subst hw
    exact ⟨haX, ha5, ha_odd, ha_mod3, ⟨0, rfl⟩, ha_ok⟩
  · intro w hw hne
    simp only [union_empty, mem_singleton] at hw
    exact (hne hw).elim

/-- One top-down expansion step: replacing `v₀ ∈ F` (with `2 ^ c.J * v₀ ≤ 3 * X`) by its valid
children preserves `ExpansionInv` and increases `E` to `insert v₀ E`. -/
lemma expansionInv_step {c : Cert} (hc : checkCert c = true) {a X : ℕ} {NodeOK : ℕ → Prop}
    (ha5 : 5 ≤ a) (ha_reach : ReachesOne a)
    (hStepOK : ∀ v j u, NodeOK v → 5 ≤ v → v % 2 = 1 → c.jmin ≤ j → j ≤ c.J →
      3 * u + 1 = 2 ^ j * v → T^[j + 1] u = v → NodeOK u)
    {F E : Finset ℕ} (hInv : ExpansionInv c a X NodeOK F E)
    {v₀ : ℕ} (hv₀F : v₀ ∈ F) (hv₀_bound : 2 ^ c.J * v₀ ≤ 3 * X) :
    ExpansionInv c a X NodeOK (F.erase v₀ ∪ validChildren c.jmin c.J v₀) (insert v₀ E) := by
  obtain ⟨_, _, _, _, hjmin, hJ⟩ := checkCert_params hc
  have hv₀_mem : v₀ ∈ F ∪ E := mem_union_left E hv₀F
  obtain ⟨hv₀X, hv₀5, hv₀_odd, hv₀3, ⟨kv₀, hkv₀⟩, hv₀_ok⟩ := hInv.valid v₀ hv₀_mem
  have hv₀_not_E : v₀ ∉ E := Finset.disjoint_left.mp hInv.disj hv₀F
  let C := validChildren c.jmin c.J v₀
  -- Every u ∈ C satisfies all node invariants and is disjoint from F ∪ E
  have hC_props : ∀ u ∈ C,
      u < X ∧ 5 ≤ u ∧ u % 2 = 1 ∧ u % 3 ≠ 0 ∧ (∃ k, T^[k] u = a) ∧ NodeOK u ∧ u ∉ F ∪ E := by
    intro u huC
    have huC' := huC
    simp only [C, validChildren, mem_image, List.mem_toFinset, mem_branchList_iff hJ] at huC'
    obtain ⟨j, ⟨hj1, hj2, hdiv3, hmod3⟩, rfl⟩ := huC'
    obtain ⟨heq_u, hu5, hu_odd, hu3, hit_u⟩ :=
      childVal_props (by omega) hv₀5 hdiv3 hmod3
    have hpow_le : 2 ^ j * v₀ ≤ 2 ^ c.J * v₀ :=
      Nat.mul_le_mul_right v₀ (Nat.pow_le_pow_right (by norm_num) hj2)
    have huX : childVal j v₀ < X := by omega
    have hu_reach_a : T^[kv₀ + (j + 1)] (childVal j v₀) = a := by
      rw [Function.iterate_add_apply, hit_u, hkv₀]
    have hu_ok : NodeOK (childVal j v₀) :=
      hStepOK v₀ j (childVal j v₀) hv₀_ok hv₀5 hv₀_odd hj1 hj2 heq_u hit_u
    have hu_ne_a : childVal j v₀ ≠ a := by
      intro h_eq
      rw [h_eq] at hu_reach_a
      exact not_periodic_of_ge_five_reachesOne ha5 ha_reach (by omega) hu_reach_a
    have hu_not_FE : childVal j v₀ ∉ F ∪ E := by
      intro hmem
      obtain ⟨v₁, hv₁E, hu_v₁⟩ := hInv.parent _ hmem hu_ne_a
      have hv₁_props := hInv.valid v₁ (mem_union_right F hv₁E)
      have hv_eq := unique_parent_of_validChildren hjmin hJ hv₀5 hv₀_odd
        hv₁_props.2.1 hv₁_props.2.2.1 huC hu_v₁
      exact hv₀_not_E (hv_eq ▸ hv₁E)
    exact ⟨huX, hu5, hu_odd, hu3, ⟨kv₀ + (j + 1), hu_reach_a⟩, hu_ok, hu_not_FE⟩
  have hDisj_C_FE : Disjoint C (F ∪ E) :=
    Finset.disjoint_left.mpr fun u huC huFE => (hC_props u huC).2.2.2.2.2.2 huFE
  have hDisj_F'_E' : Disjoint (F.erase v₀ ∪ C) (insert v₀ E) := by
    rw [Finset.disjoint_left]
    intro w hwF' hwE'
    rcases mem_union.mp hwF' with hwEr | hwC
    · rcases mem_insert.mp hwE' with rfl | hwE
      · exact notMem_erase w F hwEr
      · exact Finset.disjoint_left.mp hInv.disj (mem_of_mem_erase hwEr) hwE
    · rcases mem_insert.mp hwE' with rfl | hwE
      · exact (hC_props w hwC).2.2.2.2.2.2 (mem_union_left E hv₀F)
      · exact (hC_props w hwC).2.2.2.2.2.2 (mem_union_right F hwE)
  have hUnion_sub : (F.erase v₀ ∪ C) ∪ insert v₀ E = (F ∪ E) ∪ C := by
    ext w
    simp only [mem_union, mem_erase, mem_insert]
    by_cases hw : w = v₀
    · subst hw; tauto
    · tauto
  refine ⟨hDisj_F'_E', ?_, ?_, ?_⟩
  · intro w hw
    rw [hUnion_sub] at hw
    rcases mem_union.mp hw with hwFE | hwC
    · exact hInv.valid w hwFE
    · obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ := hC_props w hwC
      exact ⟨h1, h2, h3, h4, h5, h6⟩
  · intro w hw hne
    rw [hUnion_sub] at hw
    rcases mem_union.mp hw with hwFE | hwC
    · obtain ⟨v₁, hv₁E, hwv₁⟩ := hInv.parent w hwFE hne
      exact ⟨v₁, mem_insert_of_mem hv₁E, hwv₁⟩
    · exact ⟨v₀, mem_insert_self v₀ E, hwC⟩
  · -- Potential non-decrease: Φ({a}) ≤ Φ(F) ≤ Φ(F.erase v₀ ∪ C)
    have hDisj_Er_C : Disjoint (F.erase v₀) C :=
      Disjoint.mono_left (erase_subset v₀ F)
        (Disjoint.mono_right subset_union_left hDisj_C_FE).symm
    have hpot_F :
        potential c X F =
          potential c X (F.erase v₀) +
            (weight c v₀ : ℝ) * ((X : ℝ) / (v₀ : ℝ)) ^ ((c.p : ℝ) / (c.q : ℝ)) := by
      unfold potential
      rw [← Finset.sum_erase_add _ _ hv₀F]
    have hpot_F' :
        potential c X (F.erase v₀ ∪ C) =
          potential c X (F.erase v₀) + potential c X C := by
      unfold potential
      exact Finset.sum_union hDisj_Er_C
    have hstep_pot := potential_single_le_children (X := X) hc (by omega) hv₀5 hv₀_odd hv₀3
    have hle : potential c X F ≤ potential c X (F.erase v₀ ∪ C) := by
      rw [hpot_F, hpot_F']
      unfold potential at *
      linarith
    exact le_trans hInv.pot_ge hle

/-- Fuel-bounded iteration reaches a terminal frontier where every `v ∈ F'` has `3 * X < 2 ^ J * v`. -/
lemma exists_terminal_frontier {c : Cert} (hc : checkCert c = true) {a X : ℕ}
    {NodeOK : ℕ → Prop} (ha5 : 5 ≤ a) (ha_reach : ReachesOne a)
    (hStepOK : ∀ v j u, NodeOK v → 5 ≤ v → v % 2 = 1 → c.jmin ≤ j → j ≤ c.J →
      3 * u + 1 = 2 ^ j * v → T^[j + 1] u = v → NodeOK u) :
    ∀ (fuel : ℕ) (F E : Finset ℕ),
      ExpansionInv c a X NodeOK F E →
      X - E.card ≤ fuel →
      ∃ F' E' : Finset ℕ,
        ExpansionInv c a X NodeOK F' E' ∧ ∀ v ∈ F', 3 * X < 2 ^ c.J * v := by
  intro fuel
  induction fuel with
  | zero =>
    intro F E hInv hfuel
    refine ⟨F, E, hInv, fun v hvF => ?_⟩
    exfalso
    have hsub : insert v E ⊆ Finset.range X := by
      intro w hw
      rw [Finset.mem_range]
      rcases mem_insert.mp hw with rfl | hwE
      · exact (hInv.valid w (mem_union_left E hvF)).1
      · exact (hInv.valid w (mem_union_right F hwE)).1
    have hv_not_E : v ∉ E := Finset.disjoint_left.mp hInv.disj hvF
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hv_not_E, Finset.card_range] at hcard
    omega
  | succ fuel ih =>
    intro F E hInv hfuel
    by_cases hex : ∃ v₀ ∈ F, 2 ^ c.J * v₀ ≤ 3 * X
    · obtain ⟨v₀, hv₀F, hv₀_le⟩ := hex
      have hsub : insert v₀ E ⊆ Finset.range X := by
        intro w hw
        rw [Finset.mem_range]
        rcases mem_insert.mp hw with rfl | hwE
        · exact (hInv.valid w (mem_union_left E hv₀F)).1
        · exact (hInv.valid w (mem_union_right F hwE)).1
      have hv₀_not_E : v₀ ∉ E := Finset.disjoint_left.mp hInv.disj hv₀F
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hv₀_not_E, Finset.card_range] at hcard
      have hInv' := expansionInv_step hc ha5 ha_reach hStepOK hInv hv₀F hv₀_le
      have hfuel' : X - (insert v₀ E).card ≤ fuel := by
        rw [Finset.card_insert_of_notMem hv₀_not_E]
        omega
      exact ih _ _ hInv' hfuel'
    · push Not at hex
      exact ⟨F, E, hInv, hex⟩

/-- Explicit leading constant produced by certificate `c` from root `a`. -/
noncomputable def certConst (c : Cert) (a : ℕ) : ℝ :=
  (weight c a : ℝ) /
    ((a : ℝ) ^ ((c.p : ℝ) / (c.q : ℝ)) *
      ((c.wmax : ℝ) * (((2 : ℝ) ^ c.J) / 3) ^ ((c.p : ℝ) / (c.q : ℝ))))

/-- **Explicit Master Certificate Lower Bound Theorem.**
Any valid minimax certificate `c` guarantees `certConst c a > 0` and, for all `X > a`, at least
`certConst c a · X ^ (c.p / c.q)` positive integers `n < X` reach `a` under `T` and satisfy
`NodeOK n`. -/
theorem card_filter_ge_certConst {c : Cert} (hc : checkCert c = true) (a : ℕ)
    (ha5 : 5 ≤ a) (ha_odd : a % 2 = 1) (ha_mod3 : a % 3 ≠ 0) (ha_reach : ReachesOne a)
    (NodeOK : ℕ → Prop) (ha_ok : NodeOK a)
    (hStepOK : ∀ v j u, NodeOK v → 5 ≤ v → v % 2 = 1 → c.jmin ≤ j → j ≤ c.J →
      3 * u + 1 = 2 ^ j * v → T^[j + 1] u = v → NodeOK u) :
    0 < certConst c a ∧ ∀ X : ℕ, a < X →
      certConst c a * (X : ℝ) ^ ((c.p : ℝ) / (c.q : ℝ)) ≤
        open Classical in
          (((Finset.range X).filter (fun n => 0 < n ∧ (∃ k, T^[k] n = a) ∧ NodeOK n)).card : ℝ) := by
  classical
  obtain ⟨hk, hq, _, hwmax, _, _⟩ := checkCert_params hc
  let α : ℝ := (c.p : ℝ) / (c.q : ℝ)
  have hα : 0 ≤ α := by positivity
  have ha_rem_lt : a % 3 ^ c.k < 3 ^ c.k := Nat.mod_lt a (pow_pos (by norm_num) c.k)
  have ha_rem3 : (a % 3 ^ c.k) % 3 ≠ 0 := by
    rw [mod_three_pow_mod_three hk]
    exact ha_mod3
  have hwa_pos : 0 < weight c a := checkCert_wpos hc ha_rem_lt ha_rem3
  have hwaR_pos : (0 : ℝ) < weight c a := by exact_mod_cast hwa_pos
  have haR_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hwmaxR_pos : (0 : ℝ) < c.wmax := by exact_mod_cast hwmax
  let B : ℝ := (c.wmax : ℝ) * (((2 : ℝ) ^ c.J) / 3) ^ α
  have hB_pos : 0 < B := by
    dsimp [B]
    exact mul_pos hwmaxR_pos (Real.rpow_pos_of_pos (by positivity) α)
  have hc₀_pos : 0 < certConst c a := by
    unfold certConst
    exact div_pos hwaR_pos (mul_pos (Real.rpow_pos_of_pos haR_pos α) hB_pos)
  refine ⟨hc₀_pos, fun X haX => ?_⟩
  have hInit := expansionInv_init c haX ha5 ha_odd ha_mod3 ha_ok
  obtain ⟨F, E, hInv, hTerm⟩ :=
    exists_terminal_frontier hc ha5 ha_reach hStepOK X {a} ∅ hInit (by simp)
  -- Upper-bound potential on terminal frontier F by F.card * B
  have hpot_upper : potential c X F ≤ (F.card : ℝ) * B := by
    unfold potential
    calc
      ∑ w ∈ F, (weight c w : ℝ) * ((X : ℝ) / (w : ℝ)) ^ α
        ≤ ∑ _w ∈ F, B := by
          refine Finset.sum_le_sum fun w hwF => ?_
          have hw_props := hInv.valid w (mem_union_left E hwF)
          have hw_pos : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
          have h3X_lt : 3 * (X : ℝ) ≤ (2 : ℝ) ^ c.J * (w : ℝ) := by
            have := (hTerm w hwF).le
            exact_mod_cast this
          have hXw_le : (X : ℝ) / (w : ℝ) ≤ ((2 : ℝ) ^ c.J) / 3 := by
            rw [div_le_div_iff₀ hw_pos (by norm_num)]
            linarith
          have hrpow_le : ((X : ℝ) / (w : ℝ)) ^ α ≤ (((2 : ℝ) ^ c.J) / 3) ^ α :=
            Real.rpow_le_rpow (by positivity) hXw_le hα
          have hw_wmax : (weight c w : ℝ) ≤ c.wmax := by
            unfold weight
            exact_mod_cast checkCert_wmax hc (Nat.mod_lt w (pow_pos (by norm_num) c.k))
          exact mul_le_mul hw_wmax hrpow_le (Real.rpow_nonneg (by positivity) α) (by positivity)
      _ = (F.card : ℝ) * B := by simp
  -- Lower-bound potential at root {a}
  have hpot_init :
      (weight c a : ℝ) * ((X : ℝ) ^ α / (a : ℝ) ^ α) = potential c X {a} := by
    unfold potential
    rw [Finset.sum_singleton, Real.div_rpow (by positivity) (by positivity) α]
  have hchain : (weight c a : ℝ) * ((X : ℝ) ^ α / (a : ℝ) ^ α) ≤ (F.card : ℝ) * B :=
    le_trans (le_of_eq hpot_init) (le_trans hInv.pot_ge hpot_upper)
  have hF_le_filter :
      F ⊆ (Finset.range X).filter (fun n => 0 < n ∧ (∃ k, T^[k] n = a) ∧ NodeOK n) := by
    intro w hwF
    obtain ⟨hwX, hw5, _, _, hw_reach, hw_ok⟩ := hInv.valid w (mem_union_left E hwF)
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hwX, by omega, hw_reach, hw_ok⟩
  have hcard_le : (F.card : ℝ) ≤
      (((Finset.range X).filter (fun n => 0 < n ∧ (∃ k, T^[k] n = a) ∧ NodeOK n)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hF_le_filter
  have hc₀_le_F : certConst c a * (X : ℝ) ^ α ≤ (F.card : ℝ) := by
    unfold certConst
    change ((weight c a : ℝ) / ((a : ℝ) ^ α * B)) * (X : ℝ) ^ α ≤ (F.card : ℝ)
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos haR_pos α) hB_pos)]
    have hrew :
        (weight c a : ℝ) * (X : ℝ) ^ α =
          ((weight c a : ℝ) * ((X : ℝ) ^ α / (a : ℝ) ^ α)) * (a : ℝ) ^ α := by
      have haα_ne : (a : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos haR_pos α).ne'
      field_simp
    rw [hrew]
    have haα_nonneg : 0 ≤ (a : ℝ) ^ α := (Real.rpow_pos_of_pos haR_pos α).le
    calc
      ((weight c a : ℝ) * ((X : ℝ) ^ α / (a : ℝ) ^ α)) * (a : ℝ) ^ α
        ≤ ((F.card : ℝ) * B) * (a : ℝ) ^ α :=
          mul_le_mul_of_nonneg_right hchain haα_nonneg
      _ = (F.card : ℝ) * ((a : ℝ) ^ α * B) := by ring
  exact le_trans hc₀_le_F hcard_le

/-- **Master Certificate Lower Bound Theorem.**
Any valid minimax certificate `c` yields an explicit positive constant `c₀ > 0` such that for all
`X > a`, at least `c₀ · X ^ (c.p / c.q)` positive integers `n < X` reach `a` under `T` and satisfy
`NodeOK n`. -/
theorem card_filter_ge_of_cert {c : Cert} (hc : checkCert c = true) (a : ℕ)
    (ha5 : 5 ≤ a) (ha_odd : a % 2 = 1) (ha_mod3 : a % 3 ≠ 0) (ha_reach : ReachesOne a)
    (NodeOK : ℕ → Prop) (ha_ok : NodeOK a)
    (hStepOK : ∀ v j u, NodeOK v → 5 ≤ v → v % 2 = 1 → c.jmin ≤ j → j ≤ c.J →
      3 * u + 1 = 2 ^ j * v → T^[j + 1] u = v → NodeOK u) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ X : ℕ, a < X →
      c₀ * (X : ℝ) ^ ((c.p : ℝ) / (c.q : ℝ)) ≤
        open Classical in
          (((Finset.range X).filter (fun n => 0 < n ∧ (∃ k, T^[k] n = a) ∧ NodeOK n)).card : ℝ) :=
  ⟨certConst c a,
    card_filter_ge_certConst hc a ha5 ha_odd ha_mod3 ha_reach NodeOK ha_ok hStepOK⟩

lemma rpow_div_le_of_pow_le {A B : ℝ} {p q : ℕ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hq : 0 < q)
    (hpow : A ^ p ≤ B ^ q) : A ^ ((p : ℝ) / (q : ℝ)) ≤ B := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hr := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))
  rw [← Real.rpow_natCast A p, ← Real.rpow_mul hA, mul_one_div] at hr
  rw [← Real.rpow_natCast B q, ← Real.rpow_mul hB, mul_one_div_cancel hqR.ne', Real.rpow_one] at hr
  exact hr

/-! ## §4. Claim `C04`: Unconditional `X ^ (4 / 5)` Growth of Collatz Predecessors -/

/-- Minimax certificate modulo `3 ^ 7 = 2187` for exponent `α = 4 / 5 = 0.80` (`j ∈ [1, 14]`). -/
def certFourFifths : Cert := {
  k := 7
  p := 4
  q := 5
  jmin := 1
  J := 14
  den := 2000
  wmax := 71973
  nums := 0x200003000060000a00012000200003900063000ac0012d0020c003900063400ace00000
  W := 0xcf800091f0000000feb055bd0000008b3f01bc8000000954b015570000001003022b5000000305d0438a000000263200bf6000000252c013fa0000005a5f01bec0000003c6c008a300000011040279700000075960225a000000772501bf800000014d407eee0000002ee4040d000000022cc00a3400000020e0018c900000030a2034db000000a184010f00000000f1404987000000a52b01dab00000044f500e97000000196209fcd0000003bc803e390000002d9c0184b00000030cf0184c000000569202458000000dd1400a160000000edc03cac00000070e10212b000000d1f80137500000011cd01cd50000002b09039590000002b27011b80000001718011b60000005c1001de70000003f53009bf0000001d9c02b3d000000490901a54000000800401b22000000179204add00000033a6054e300000023f5009d0000000197b01d65000000352702c47000001165400be40000001121051a70000006c570235b000000424400ddb0000002a4d03d1400000031d90550d0000002a4d00fb00000001f4c017ac0000003f5602b240000005995007d2000000119c05fee0000004b2b01a0100000069ad00ddb000000181902da100000039bd0354100000028d700d7100000021e1013be000000750f01f18000000323200a2b0000000f1502a9200000063d601d39000000514b0130f0000001ed6032180000006fa3028460000001eda0091e000000173e014d30000003414039a30000005e4d0099b000000110802b9400000072cc0339f0000004b5200ee60000001f580474a0000002dd6053d9000000359500eaa0000002f50037f50000004bf10291a000000826300c2e000000108d041ca00000093dd01c0b00000065b0018fc0000001119028e8000000311d02c6e000000333f00ae20000001d9e0169e0000004d2801ac20000003ec80093d00000014c8034c20000005fbe01df30000008e3d01f3d00000011400774f0000003d8b04037000000267600a08000000182b01dd40000003056049bb0000006a5d0150b00000012cb02e7500000094170196a0000006f08012100000001b5205cb40000003b350368d0000002935019b40000003ff9029790000004b290218d00000087b800c0e0000000da7041070000004e5e01ebf000000a717017640000000f42019760000002d4102ee1000000389e00dfa000000181f0117d00000087f802a030000004f74009e100000014ce029d80000005cc201c4c0000006c5f013cf000000176b09dba0000004f9003b14000000226400b4200000021d00155f000000362502ae4000000924200bd400000011c7048530000006b0101a520000004a25010460000001de10727300000032d6053330000002b4300ce6000000214601a0a000000327a035c10000005740007d000000010af09ea0000000462801c88000000703a00ddb0000000fe6024ba0000003fe50288e000000244900f8b0000003b010129f0000006470026280000003dc800a3000000010cb025200000004dbd01dbf0000004be70157f0000001eb90355300000059dc02a270000001e3800c2300000019f9019970000002e32036af0000007c250098a0000001007029d3000000920702c0c000000573c00eae000000198103eec00000032a8052730000006173011ff00000030ab020f80000004797029d6000000c2e200b34000000154003bd10000007bb501ce100000072940103a000000102502bee00000030d202da10000002bb1009e80000002b810159500000053ed01dd10000004737009410000000f4a031640000004d5a028ed0000009ac40265b00000012f3054ac00000034d9033a300000027630092a0000001bae019ad0000002e9b039f60000008c6b00b08000000102203ce4000000f2c20243d0000005be60162e0000001dbf0795a000000341e046ab000000360701167000000366c01e7f00000049e901e1b000000cfd000ae30000000e24052cc0000006fd9023240000009bfe01bfa000000117c01e000000002cb602a2d00000033f300e3600000018c101054000000806c01e4b00000040c10098900000024cc029be0000004093020cc00000050eb01b9f000000190207c5c0000002c3e03b22000000220b008ce0000001f8d0178d000000300302fa5000000a176008570000001374050880000005efc01cad0000005a1200f680000002cc7059de000000349106f6f000000483800e220000002344017be0000003a76027a20000004dd20095a00000015080556e000000476b017de000000714100de20000000f32023be00000035850261300000031cb00dc600000028bc0127200000047b101aa60000002c5500d63000000116702b4800000051a2020430000004a360173a000000185702b6d0000003f4b02a100000001e77009f7000000153c020bd000000492f028ab0000006b1700966000000114302b3b00000068cc0244c00000048e000c7d000000178f04034000000314303b76000000498000d5c00000022850227b00000054d0028d300000112b900a1f0000000ed106d6100000066ea01ed2000000966b0129100000013a00265d0000002d0403af3000000253600d0b0000002317019330000004ac301c550000004139008c200000014aa02bfb0000005ee601f170000007e010198f000000130f057110000002dd2038680000002099009970000001c6801e130000003b9e03427000000c75400c900000000ed503e8500000090e7027360000004a8a00d42000000167607c540000003082039fc0000002d5801fe200000030a1017420000005da80279b000000a7c900a430000000da50432f0000006a8e01d25000001144b01a57000000105101d5300000031a902f880000002e3001060000000182101104000000630101bc30000003ff20096200000019d802ce500000046a101ab40000006c5f015b30000001b1a0485f0000003eba066ce0000002074009220000001996018b5000000427402bfc000000c57600f0000000011d1044240000008c9001d4f00000040a800eac000000283503ceb00000033c604db50000002aad00fdc000000257f019da00000039fd035910000005ce10086c0000001084079d5000000496d01bfc000000617900d7f000000152403b530000003cf902d5d0000002c960100900000025d0013620000005f4701d3200000033ed0091e00000010ad029d3000000564201c0400000048d401a8a00000024c603c0e0000004cad03227000000266f0096b0000001996018bf00000031e802c900000006d9000a480000001007029e30000008f94026510000004f6900ecc0000001f4e0387f0000002d14054cc0000003969011e6000000336902c1300000048e10252b00000064d000b5f0000001391059fd00000083ce02516000000682d014920000000ffe02e590000003245028600000002f5d00aec0000001c4401a75000000444401c270000004c7c0089600000014830262e0000004f7001cad0000006d720275c000000113d0729400000036a704bd9000000259c00adf00000018770216800000033ef060c20000006ce9010650000001029035ac000000937e01aaa000000560700df30000001ada05d070000004736038fb000000260d0152d00000042d5020d100000046aa02110000000937900e820000000e200446200000059ee01f48000000987f015ad0000000ffd01ae8000000298b030450000002cb600f0d0000001a500124200000064f4022e1000000524400a320000001347028c00000004e6b01c280000006a0d013ef000000188d077220000003f1604fef00000020e40093000000026c1015ef0000003199033de000000d35d009bd00000013ab044610000007b0901af00000004597012d40000001e4f05cbd0000003a9605ed4000000351a00e9600000023b601a320000003478031b00000005a3d0088300000013000788b000000494b018bb000000903e00d4300000011220245e0000003d2d029f20000002adb00d8600000030b7014a00000005eca01e84000000343a009cb00000014440260d000000497101ca40000004c37011f000000018bd0336e0000004e7402b270000001c7000dd60000001e870177000000034c70432d0000006527008a100000010ab02eae000000b9730402300000048b100d54000000210803628000000391c041eb000000467e01202000000301f01ec4000000524902b98000000d89c00979000000101203a65000000670901c370000008e3c010ff0000000f580240f0000003c49036ff000000290a009ea00000024d501611000000530001bc100000047bd00ac50000000e9303fbf0000004dae022060000008c49024ab000000133b04dec00000031eb02cfe0000002bc4008bf0000001ae2020830000002e6304e100000009c8400be9000000103603e3b000000c20902db50000004ea80135c0000001894053fa000000362f03d740000002957011250000002fc1018d9000000450b01cf800000115a20098f00000010520406d0000006ccf024b300000094ca021e500000015e00237c000000298b02ca40000004633011a7000000182d0115c0000007a0f01a850000003e3c0092a000000194303216000000424901d180000005d7a01bf000000017ff06fe30000002d18047040000002024009430000001a2a0190f0000002e680302d0000008c90008bf0000001769058d700000071c801e5c0000004b5e00fde0000002137050a0000000382608b6c000000407401118000000288e01f0800000039cd02a6d0000004ba3008190000001424059910000004947019b00000007ca900e37000000115b02530000000324402515000000391000e5c00000021e60138a00000046d701b920000002dc200b1f000000106d033b7000000506601e360000004b490143700000016bb02cae0000003f33028fb0000001e3a008b800000015c901c910000004036029290000006fcc009f5000000127702a9c000000678f0245c000000440200c2e000000174903d810000002d8e03c2d0000003c0c00d82000000221e02a35000000471d030b100000091fa0087d00000011aa0566100000072db019dc000000be8201424000000103f0257500000035a90368300000024ac00af4000000205b012b5000000499f0223c00000042cb0087e000000167f02acb000000669f01be000000070a901bd900000016b40605500000032a803d2e0000002be50095c0000001b3f01a870000003159038d70000009cab00ecb0000000f4c03e3c000000d00e024070000004c9b00ea600000019370715f000000361a050bc00000029d3017160000002c97018840000006fa60214400000097a5009770000001003037f6000000623c02306000000c516015b700000010b901dd30000002cb00318b000000345d0151f0000001cc3016100000005ad401ca70000003a870092b00000015f602d970000004dc0019e50000006cde01d820000001551039e2000000444304baa0000001f520092e000000172501b3100000039900272f000000d88c00bbc000000106403ed500000064f601f660000003fff00e08000000378603e8900000030bd054b7000000287e00f6900000020b2015dc00000045040288f00000076280081900000011ea0578c0000004570017e0000000750600f1d000000140102f3e00000032bc02d080000002c1800e180000002dd9012e00000005f3801c7a000000330e00b3f0000000f70027f500000052c1021aa0000004e21014740000001c81033d000000056f602a130000001da4009d4000000180a0189800000030590366b000000662b00b96000000106302bc20000009c0902d110000004e3801185000000268403a160000002e7d06a7a000000371b012fb00000025d10287b000000564602f3f0000007e0b00936000000102b051ab000000b315022a100000066a3015260000000fea029360000003b6a02c9e0000002b0b00b0c00000019cb019200000004ca601aa20000003adb009490000001a3802d2800000049f201f2200000076b201b68000000109b09f66000000330403e770000002c4c00c8c00000019960284c0000003097046140000006a1600e7200000010a8035aa000000874f019e8000000618000efb0000001ba0050b500000042d5041570000002d050130f000000500c025060000005d540212d0000008ccf00b8b0000000eb40479200000055d501ce2000000d4350137b0000000fc601a4700000030b402e2c0000002fa100d0d000000177c0115a0000007020024dd000000675000a9100000014d50270e0000004efd01a2b0000006159013940000001bf1053cf0000003e44041f100000021c5009530000001f430150f00000032d902a3d000000a3b500cdf0000000ff2040a7000000736b01d1a00000048d800f9c0000002093059f400000030c1077760000003b5300e7c0000002e5801804000000346a0401800000068990092b000000141207126000000575e019ac000000714b01085000000106b0219e0000004cd402ca50000002b2200c3b0000002b6a011fa0000004daf0210d0000003d2d0095e00000011fa024bf0000004a5301c0100000048f2012be0000001742043d500000042b2027dd0000001ee600b7a00000019ca0194e0000003d77036a30000006261008d5000000134502cdc00000093b0031f40000004ad100dc70000001f2e03aad000000311c059980000004cc1016240000003d1e01fa500000040bf0318700000119250094200000013d903af000000072a5022220000009cba00ed00000000f45021d0000000409102a78000000287d0098a00000023d101968000000519301be500000050b00098c0000000edb037fa000000464c02667000000b3a302dde0000001304050d8000000371e031480000002e100090a0000001a7901b58000000310804061000000760600beb0000000efe037e7000000cac3023c40000004280011e6000000183405dfe00000031e60424a0000002aa1012b40000004493022120000004f9501e14000000c79000b820000000eb304106000000841a02c200000008a54018ef00000012f2023230000002afc02aad0000003a3100d5d00000016dd011bd000000a88602349000000540d00b060000001ca802af5000000446901c350000005d7a023180000001c690a1690000002e6a041ca00000024ab008c3000000185c0173a00000030a602ed4000000a2050088000000015f906723000000633901faa0000004b1700f2b00000024e8043c400000036380746d000000392300dea000000260b0187c000000399a02daf00000045160086b000000194d04f6c0000004ff0018b1000000771a00d21000000143b0304400000036730274a000000361a0105000000025b70150d000000476d01bf00000002ed900c90000000122602b1f000000540d01f290000005c9a015cc0000001a35027a90000003a8a02de30000001fce00b9c000000167f01f070000003cbf02902000000673100a6100000011d003531000000696b021a000000046fa00ce6000000178003b43000000310503c87000000371e00d7d00000022bb01fa70000004a8a02aca00000
}

theorem certFourFifths_ok : checkCert certFourFifths = true := by decide +kernel

/-- **General `X ^ (4 / 5)` predecessor growth.**
For every odd integer `a ≥ 5` with `a % 3 ≠ 0` that reaches `1`, the number of positive
predecessors `n < X` of `a` grows at least as `c · X ^ (4 / 5)` for all `X > a`. -/
theorem card_predecessors_ge_rpow_four_fifths (a : ℕ)
    (ha5 : 5 ≤ a) (ha_odd : a % 2 = 1) (ha_mod3 : a % 3 ≠ 0) (ha_reach : ReachesOne a) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, a < X →
      c * (X : ℝ) ^ ((4 : ℝ) / 5) ≤
        open Classical in (((Finset.range X).filter (fun n => 0 < n ∧ ∃ k, T^[k] n = a)).card : ℝ) := by
  classical
  obtain ⟨c₀, hc₀, hbound⟩ :=
    card_filter_ge_of_cert certFourFifths_ok a ha5 ha_odd ha_mod3 ha_reach
      (fun _ => True) trivial (fun _ _ _ _ _ _ _ _ _ _ => trivial)
  refine ⟨c₀, hc₀, fun X haX => ?_⟩
  simpa [certFourFifths] using hbound X haX

lemma reachesOne_five : ReachesOne 5 :=
  ⟨5, by decide +kernel⟩

lemma weight_certFourFifths_five : weight certFourFifths 5 = 8891 := by decide +kernel

lemma certConst_certFourFifths_five_ge : (1 / 30000 : ℝ) ≤ certConst certFourFifths 5 := by
  unfold certConst
  rw [weight_certFourFifths_five]
  dsimp [certFourFifths]
  norm_num only
  have hmul :
      (5 : ℝ) ^ ((4 : ℝ) / 5) * (71973 * ((16384 : ℝ) / 3) ^ ((4 : ℝ) / 5)) =
        71973 * ((81920 : ℝ) / 3) ^ ((4 : ℝ) / 5) := by
    have hrw : (5 : ℝ) ^ ((4 : ℝ) / 5) * ((16384 : ℝ) / 3) ^ ((4 : ℝ) / 5) =
        ((81920 : ℝ) / 3) ^ ((4 : ℝ) / 5) := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    linarith
  rw [hmul]
  have hrpow : ((81920 : ℝ) / 3) ^ ((4 : ℝ) / 5) ≤ 3550 :=
    rpow_div_le_of_pow_le (p := 4) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpos : 0 < (71973 : ℝ) * ((81920 : ℝ) / 3) ^ ((4 : ℝ) / 5) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  rw [div_le_div_iff₀ (by norm_num) hpos]
  linarith

/-- **Explicit Claim `C04` — At least `(1 / 30000) · X ^ (4 / 5)` positive integers `n < X`
reach `1` for every `X ≥ 2`.** -/
theorem card_reachesOne_ge_rpow_four_fifths_explicit :
    ∀ X : ℕ, 2 ≤ X →
      (1 / 30000 : ℝ) * (X : ℝ) ^ ((4 : ℝ) / 5) ≤
        open Classical in (((Finset.range X).filter (fun n => 0 < n ∧ ReachesOne n)).card : ℝ) := by
  classical
  have h5 :=
    (card_filter_ge_certConst certFourFifths_ok 5 (by norm_num) (by norm_num) (by norm_num)
      reachesOne_five (fun _ => True) trivial (fun _ _ _ _ _ _ _ _ _ _ => trivial)).2
  intro X hX2
  by_cases hX6 : 6 ≤ X
  · have hsub :
        (Finset.range X).filter (fun n => 0 < n ∧ (∃ k, T^[k] n = 5) ∧ True) ⊆
          (Finset.range X).filter (fun n => 0 < n ∧ ReachesOne n) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
      obtain ⟨hnX, hn0, ⟨k, hk⟩, -⟩ := hn
      refine ⟨hnX, hn0, k + 5, ?_⟩
      have h5_1 : T^[5] 5 = 1 := by decide +kernel
      rw [add_comm, Function.iterate_add_apply, hk, h5_1]
    have hcard :
        (((Finset.range X).filter (fun n => 0 < n ∧ (∃ k, T^[k] n = 5) ∧ True)).card : ℝ) ≤
          (((Finset.range X).filter (fun n => 0 < n ∧ ReachesOne n)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have h5X := h5 X (by omega)
    have h5X' :
        certConst certFourFifths 5 * (X : ℝ) ^ ((4 : ℝ) / 5) ≤
          (((Finset.range X).filter (fun n => 0 < n ∧ (∃ k, T^[k] n = 5) ∧ True)).card : ℝ) := by
      convert h5X using 2
      · simp [certFourFifths]
      · congr 1
        ext n
        simp only [Finset.mem_filter]
    calc
      (1 / 30000 : ℝ) * (X : ℝ) ^ ((4 : ℝ) / 5)
        ≤ certConst certFourFifths 5 * (X : ℝ) ^ ((4 : ℝ) / 5) :=
          mul_le_mul_of_nonneg_right certConst_certFourFifths_five_ge
            (Real.rpow_nonneg (by positivity) _)
      _ ≤ (((Finset.range X).filter (fun n => 0 < n ∧ (∃ k, T^[k] n = 5) ∧ True)).card : ℝ) := h5X'
      _ ≤ (((Finset.range X).filter (fun n => 0 < n ∧ ReachesOne n)).card : ℝ) := hcard
  · have h1_mem : 1 ∈ (Finset.range X).filter (fun n => 0 < n ∧ ReachesOne n) := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, zero_lt_one, ⟨0, rfl⟩⟩
    have h1_card : (1 : ℝ) ≤ (((Finset.range X).filter (fun n => 0 < n ∧ ReachesOne n)).card : ℝ) := by
      exact_mod_cast Finset.one_le_card.mpr ⟨1, h1_mem⟩
    have hXrpow : (X : ℝ) ^ ((4 : ℝ) / 5) ≤ 30000 := by
      have h1 : (X : ℝ) ^ ((4 : ℝ) / 5) ≤ (6 : ℝ) ^ ((4 : ℝ) / 5) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : X ≤ 6)) (by norm_num)
      have h2 : (6 : ℝ) ^ ((4 : ℝ) / 5) ≤ 30000 :=
        rpow_div_le_of_pow_le (p := 4) (q := 5) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
      linarith
    calc
      (1 / 30000 : ℝ) * (X : ℝ) ^ ((4 : ℝ) / 5)
        ≤ 1 := by linarith
      _ ≤ (((Finset.range X).filter (fun n => 0 < n ∧ ReachesOne n)).card : ℝ) := h1_card

/-- **Claim `C04` — Unconditional `X ^ (4 / 5)` lower bound on `ReachesOne` (`X ≥ 2`).** -/
theorem card_reachesOne_ge_rpow_four_fifths :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ X : ℕ, 2 ≤ X →
      c₀ * (X : ℝ) ^ ((4 : ℝ) / 5) ≤
        open Classical in (((Finset.range X).filter (fun n => 0 < n ∧ ReachesOne n)).card : ℝ) :=
  ⟨1 / 30000, by norm_num, card_reachesOne_ge_rpow_four_fifths_explicit⟩

/-! ## §5. Claim `C10` Polynomial Lower Bound: `X ^ (2 / 5)` on `countReachWithin 10.46 X` -/

/-- Minimax certificate modulo `3 ^ 3 = 27` for exponent `α = 2 / 5 = 0.40` with strictly
expanding branches `j ∈ [2, 12]`. -/
def certTwoFifths : Cert := {
  k := 3
  p := 2
  q := 5
  jmin := 2
  J := 12
  den := 200
  wmax := 809
  nums := 0xb0000e0001300019000210002c0003a0004d0006600087000b20000000000
  W := 0xe30014300000001aa0020b00000000e70023400000001550011d00000002640015c0000000176001f200000000c8001cf00000001790023b000000019f0032900000
}

theorem certTwoFifths_ok : checkCert certTwoFifths = true := by decide +kernel

lemma iterate_T_505 : T^[61] 505 = 1 := by decide +kernel

/-- Root budget check: `61 ≤ 10.46 * log 505`. -/
lemma root_505_log_budget : (61 : ℝ) ≤ 10.46 * Real.log (505 : ℝ) := by
  have heq : (505 : ℝ) = (2 : ℝ) ^ 8 * ((505 : ℝ) / 256) := by norm_num
  have hlog : Real.log (505 : ℝ) = 8 * Real.log 2 + Real.log ((505 : ℝ) / 256) := by
    rw [heq, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  have hrem : 1 - ((505 : ℝ) / 256)⁻¹ ≤ Real.log ((505 : ℝ) / 256) :=
    Real.one_sub_inv_le_log_of_pos (by norm_num)
  have hl2 := Collatz.Cycles.log_two_gt
  rw [hlog]
  linarith

/-- Rational Taylor lower bound for `j = 2`: `3 ≤ 10.46 * log (673 / 505)`. -/
lemma log_673_div_505_budget : (3 : ℝ) ≤ 10.46 * Real.log ((673 : ℝ) / 505) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (168 : ℝ) / 673)
    (by norm_num [abs_of_pos]) 5
  rw [show (1 : ℝ) - 168 / 673 = ((673 : ℝ) / 505)⁻¹ by norm_num, Real.log_inv,
    abs_of_pos (by norm_num : (0 : ℝ) < 168 / 673)] at h
  have h2 := (abs_le.mp h).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  linarith

/-- Every inverse step `3 * u + 1 = 2 ^ j * v` with `j ≥ 2` and `v ≥ 505` increases `10.46 * log`
by at least `j + 1` steps, AND increases the node value (`505 ≤ u`). -/
lemma step_505_log_budget {v j u : ℕ} (hv : 505 ≤ v) (hj : 2 ≤ j)
    (heq : 3 * u + 1 = 2 ^ j * v) :
    505 ≤ u ∧ ((j + 1 : ℕ) : ℝ) ≤ 10.46 * (Real.log (u : ℝ) - Real.log (v : ℝ)) := by
  have hj_pow4 : 4 ≤ 2 ^ j := by
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
    have := Nat.one_le_two_pow (n := m)
    rw [pow_add]
    norm_num
    omega
  have hu505 : 505 ≤ u := by nlinarith
  refine ⟨hu505, ?_⟩
  have hvR : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
  have huR : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
  rw [← Real.log_div huR.ne' hvR.ne']
  by_cases hj2 : j = 2
  · subst hj2
    have h673 : 673 * v ≤ 505 * u := by omega
    have hdiv : (673 : ℝ) / 505 ≤ (u : ℝ) / (v : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hvR]
      have : (673 : ℝ) * v ≤ 505 * u := by exact_mod_cast h673
      linarith
    have hlog := Real.log_le_log (by norm_num) hdiv
    have hb := log_673_div_505_budget
    push_cast
    linarith
  · have hj3 : 3 ≤ j := by omega
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 3 := ⟨j - 3, by omega⟩
    have hpow_m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h2pow_u : 2 ^ (m + 1) * v ≤ u := by
      have : 2 ^ (m + 3) * v = 8 * (2 ^ m * v) := by
        rw [pow_add]
        ring
      have : 3 * (2 ^ (m + 1) * v) = 6 * (2 ^ m * v) := by
        rw [pow_succ]
        ring
      omega
    have hdiv : (2 : ℝ) ^ (m + 1) ≤ (u : ℝ) / (v : ℝ) := by
      rw [le_div_iff₀ hvR]
      exact_mod_cast h2pow_u
    have hlog : ((m + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log ((u : ℝ) / (v : ℝ)) := by
      have := Real.log_le_log (by positivity) hdiv
      rwa [Real.log_pow] at this
    have hl2 := Collatz.Cycles.log_two_gt
    have hmR : (0 : ℝ) ≤ m := by positivity
    push_cast at hlog ⊢
    nlinarith

lemma weight_certTwoFifths_505 : weight certTwoFifths 505 = 564 := by decide +kernel

lemma certConst_certTwoFifths_505_ge : (1 / 320 : ℝ) ≤ certConst certTwoFifths 505 := by
  unfold certConst
  rw [weight_certTwoFifths_505]
  dsimp [certTwoFifths]
  norm_num only
  have hmul :
      (505 : ℝ) ^ ((2 : ℝ) / 5) * (809 * ((4096 : ℝ) / 3) ^ ((2 : ℝ) / 5)) =
        809 * ((2068480 : ℝ) / 3) ^ ((2 : ℝ) / 5) := by
    have hrw : (505 : ℝ) ^ ((2 : ℝ) / 5) * ((4096 : ℝ) / 3) ^ ((2 : ℝ) / 5) =
        ((2068480 : ℝ) / 3) ^ ((2 : ℝ) / 5) := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    linarith
  rw [hmul]
  have hrpow : ((2068480 : ℝ) / 3) ^ ((2 : ℝ) / 5) ≤ 219 :=
    rpow_div_le_of_pow_le (p := 2) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpos : 0 < (809 : ℝ) * ((2068480 : ℝ) / 3) ^ ((2 : ℝ) / 5) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  rw [div_le_div_iff₀ (by norm_num) hpos]
  linarith

/-- **Explicit `X ^ (2 / 5)` lower bound on `Collatz.countReachWithin 10.46 X`:
`(1 / 320) · X ^ (2 / 5) ≤ countReachWithin 10.46 X` for all `X ≥ 2`.** -/
theorem countReachWithin_ge_rpow_two_fifths_explicit :
    ∀ X : ℕ, 2 ≤ X →
      (1 / 320 : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 5) ≤ (Collatz.countReachWithin 10.46 X : ℝ) := by
  classical
  let NodeOK : ℕ → Prop := fun w =>
    505 ≤ w ∧ ∃ k : ℕ, (k : ℝ) ≤ 10.46 * Real.log (w : ℝ) ∧ T^[k] w = 1
  have hRootOK : NodeOK 505 := ⟨le_rfl, 61, root_505_log_budget, iterate_T_505⟩
  have hStepOK : ∀ v j u, NodeOK v → 5 ≤ v → v % 2 = 1 →
      certTwoFifths.jmin ≤ j → j ≤ certTwoFifths.J →
      3 * u + 1 = 2 ^ j * v → T^[j + 1] u = v → NodeOK u := by
    intro v j u ⟨hv505, k, hk_log, hk_one⟩ _ _ hjmin _ heq hit
    have hj2 : 2 ≤ j := hjmin
    obtain ⟨hu505, hstep_log⟩ := step_505_log_budget hv505 hj2 heq
    refine ⟨hu505, k + (j + 1), ?_, ?_⟩
    · push_cast at hstep_log ⊢
      linarith
    · rw [Function.iterate_add_apply, hit, hk_one]
  have h505 :=
    (card_filter_ge_certConst certTwoFifths_ok 505 (by norm_num) (by norm_num) (by norm_num)
      ⟨61, iterate_T_505⟩ NodeOK hRootOK hStepOK).2
  intro X hX2
  by_cases hX506 : 506 ≤ X
  · have hsub :
        (Finset.range X).filter (fun n => 0 < n ∧ (∃ k, T^[k] n = 505) ∧ NodeOK n) ⊆
          (Finset.range X).filter
            (fun n => 0 < n ∧ ∃ k : ℕ, (k : ℝ) ≤ 10.46 * Real.log (n : ℝ) ∧ T^[k] n = 1) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
      exact ⟨hn.1, hn.2.1, hn.2.2.2.2⟩
    have hcard :
        (((Finset.range X).filter (fun n => 0 < n ∧ (∃ k, T^[k] n = 505) ∧ NodeOK n)).card : ℝ) ≤
          (Collatz.countReachWithin 10.46 X : ℝ) := by
      unfold Collatz.countReachWithin
      exact_mod_cast Finset.card_le_card hsub
    have h505X := h505 X (by omega)
    have h505X' :
        certConst certTwoFifths 505 * (X : ℝ) ^ ((2 : ℝ) / 5) ≤
          (((Finset.range X).filter
            (fun n => 0 < n ∧ (∃ k, T^[k] n = 505) ∧ NodeOK n)).card : ℝ) := by
      convert h505X using 2
      · simp [certTwoFifths]
      · congr 1
        ext n
        simp only [Finset.mem_filter]
    calc
      (1 / 320 : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 5)
        ≤ certConst certTwoFifths 505 * (X : ℝ) ^ ((2 : ℝ) / 5) :=
          mul_le_mul_of_nonneg_right certConst_certTwoFifths_505_ge
            (Real.rpow_nonneg (by positivity) _)
      _ ≤ (((Finset.range X).filter
            (fun n => 0 < n ∧ (∃ k, T^[k] n = 505) ∧ NodeOK n)).card : ℝ) := h505X'
      _ ≤ (Collatz.countReachWithin 10.46 X : ℝ) := hcard
  · have h1_cnt : (1 : ℝ) ≤ (Collatz.countReachWithin 10.46 X : ℝ) := by
      unfold Collatz.countReachWithin
      have h1_mem :
          1 ∈ (Finset.range X).filter
            (fun n : ℕ => 0 < n ∧ ∃ k : ℕ, (k : ℝ) ≤ 10.46 * Real.log (n : ℝ) ∧ T^[k] n = 1) := by
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, zero_lt_one, 0, ?_, rfl⟩
        simp
      exact_mod_cast Finset.one_le_card.mpr ⟨1, h1_mem⟩
    have hXrpow : (X : ℝ) ^ ((2 : ℝ) / 5) ≤ 320 := by
      have h1 : (X : ℝ) ^ ((2 : ℝ) / 5) ≤ (506 : ℝ) ^ ((2 : ℝ) / 5) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : X ≤ 506)) (by norm_num)
      have h2 : (506 : ℝ) ^ ((2 : ℝ) / 5) ≤ 320 :=
        rpow_div_le_of_pow_le (p := 2) (q := 5) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
      linarith
    calc
      (1 / 320 : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 5)
        ≤ 1 := by linarith
      _ ≤ (Collatz.countReachWithin 10.46 X : ℝ) := h1_cnt

/-- **Unconditional `X ^ (2 / 5)` polynomial lower bound on `Collatz.countReachWithin 10.46 X`.** -/
theorem countReachWithin_ge_rpow_two_fifths :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ X : ℕ, 2 ≤ X →
      c₀ * (X : ℝ) ^ ((2 : ℝ) / 5) ≤ (Collatz.countReachWithin 10.46 X : ℝ) :=
  ⟨1 / 320, by norm_num, countReachWithin_ge_rpow_two_fifths_explicit⟩


/-! ## §6. Unified Multi-Mode Minimax Certificate Framework -/

/-- Parameters for a multi-mode integer minimax certificate modulo `3 ^ k` with `B` modes. -/
structure ModeCertParams where
  k : ℕ
  p : ℕ
  q : ℕ
  jmin : ℕ
  J : ℕ
  B : ℕ
  den : ℕ
  wmax : ℕ
  nums : ℕ

/-- Valid inverse branch exponents `j ∈ [jmin, J]` from `(b, v)` permitted by `nextMode`. -/
def modeBranchList (jmin J : ℕ) (nextMode : ℕ → ℕ → Option ℕ) (b v : ℕ) : List ℕ :=
  (branchList jmin J v).filter (fun j => (nextMode b j).isSome)

/-- Mode-filtered valid inverse Collatz children of `v` from mode `b`. -/
def modeChildren (jmin J : ℕ) (nextMode : ℕ → ℕ → Option ℕ) (b v : ℕ) : Finset ℕ :=
  (modeBranchList jmin J nextMode b v).toFinset.image (fun j => childVal j v)

/-- Weighted child residue sum across mode-enabled branches for a `3 ^ (k + 1)` lift `r_up`. -/
def sumModeBranches (jmin J mod nums : ℕ) (nextMode : ℕ → ℕ → Option ℕ)
    (getW : ℕ → ℕ → ℕ) (b r_up : ℕ) : ℕ :=
  ((branchList jmin J r_up).map fun j =>
    match nextMode b j with
    | none => 0
    | some b' => unpack20 nums j * getW b' (((2 ^ j * r_up - 1) / 3) % mod)).sum

/-- Soundness predicate for a multi-mode minimax certificate `(c, nextMode, getW)`. -/
structure ValidModeCert (c : ModeCertParams) (nextMode : ℕ → ℕ → Option ℕ)
    (getW : ℕ → ℕ → ℕ) : Prop where
  hk : 1 ≤ c.k
  hq : 0 < c.q
  hden : 0 < c.den
  hwmax_pos : 0 < c.wmax
  hjmin : 1 ≤ c.jmin
  hJ : c.jmin ≤ c.J
  hB : 0 < c.B
  hmode_lt : ∀ b < c.B, ∀ j ∈ List.range' c.jmin (c.J + 1 - c.jmin),
    ∀ b', nextMode b j = some b' → b' < c.B
  hnum : ∀ j ∈ List.range' c.jmin (c.J + 1 - c.jmin),
    (unpack20 c.nums j) ^ c.q * 2 ^ (j * c.p) ≤ 3 ^ c.p * c.den ^ c.q
  hw_bounds : ∀ b < c.B, ∀ r < 3 ^ c.k, r % 3 ≠ 0 → 0 < getW b r ∧ getW b r ≤ c.wmax
  hstep : ∀ b < c.B, ∀ r < 3 ^ c.k, r % 3 ≠ 0 → ∀ m < 3,
    c.den * getW b r ≤
      sumModeBranches c.jmin c.J (3 ^ c.k) c.nums nextMode getW b (r + m * 3 ^ c.k)

/-- Multi-mode Riesz potential `Φ(S) = ∑_{w ∈ S} W[mode w, w mod 3^k] · (X / w) ^ (p / q)`. -/
noncomputable def modePotential (c : ModeCertParams) (getW : ℕ → ℕ → ℕ)
    (X : ℕ) (mode : ℕ → ℕ) (S : Finset ℕ) : ℝ :=
  ∑ w ∈ S, (getW (mode w) (w % 3 ^ c.k) : ℝ) *
    ((X : ℝ) / (w : ℝ)) ^ ((c.p : ℝ) / (c.q : ℝ))

lemma find_branch_eq {jmin J v j : ℕ} (hjmin : 1 ≤ jmin) (hJ : jmin ≤ J)
    (hv5 : 5 ≤ v) (hv_odd : v % 2 = 1) (hj : j ∈ branchList jmin J v) :
    ((branchList jmin J v).find? (fun j' => childVal j' v == childVal j v)).getD jmin = j := by
  have hex : ∃ x ∈ branchList jmin J v, (childVal x v == childVal j v) = true :=
    ⟨j, hj, beq_self_eq_true _⟩
  have his : ((branchList jmin J v).find? (fun j' => childVal j' v == childVal j v)).isSome = true :=
    List.find?_isSome.mpr hex
  obtain ⟨j₁, hj₁_eq⟩ := Option.isSome_iff_exists.mp his
  rw [hj₁_eq, Option.getD_some]
  have hj₁_mem : j₁ ∈ branchList jmin J v := List.mem_of_find?_eq_some hj₁_eq
  have hj₁_beq : (childVal j₁ v == childVal j v) = true :=
    List.find?_some (p := fun j' => childVal j' v == childVal j v) hj₁_eq
  have hj₁_val : childVal j₁ v = childVal j v := beq_iff_eq.mp hj₁_beq
  exact childVal_injOn hjmin hJ hv5 hv_odd
    (List.mem_toFinset.mpr hj₁_mem) (List.mem_toFinset.mpr hj) hj₁_val

lemma list_sum_map_option {α : Type*} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (opt : α → Option ℕ) (f : α → ℕ → ℕ) :
    (l.map fun x => match opt x with | none => 0 | some b' => f x b').sum =
      ∑ x ∈ (l.filter (fun x => (opt x).isSome)).toFinset, f x ((opt x).getD 0) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    obtain ⟨ha_not, hnd_tl⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.sum_cons, ih hnd_tl, List.filter_cons]
    cases hopt : opt a with
    | none =>
      simp
    | some b' =>
      simp only [Option.isSome_some, ↓reduceIte, List.toFinset_cons]
      have ha_not_f : a ∉ (tl.filter (fun x => (opt x).isSome)).toFinset := by
        rw [List.mem_toFinset, List.mem_filter]
        intro h
        exact ha_not h.1
      rw [Finset.sum_insert ha_not_f, hopt, Option.getD_some]

lemma modePotential_single_le_children {c : ModeCertParams} {nextMode : ℕ → ℕ → Option ℕ}
    {getW : ℕ → ℕ → ℕ} (hc : ValidModeCert c nextMode getW) {X v₀ : ℕ} {mode' : ℕ → ℕ}
    (hX : 0 < X) (hv₀5 : 5 ≤ v₀) (hv₀_odd : v₀ % 2 = 1) (hv₀3 : v₀ % 3 ≠ 0)
    (b₀ : ℕ) (hb₀ : b₀ < c.B)
    (hmode'_C : ∀ j ∈ modeBranchList c.jmin c.J nextMode b₀ v₀,
      mode' (childVal j v₀) = (nextMode b₀ j).getD 0) :
    (getW b₀ (v₀ % 3 ^ c.k) : ℝ) * ((X : ℝ) / (v₀ : ℝ)) ^ ((c.p : ℝ) / (c.q : ℝ)) ≤
      modePotential c getW X mode' (modeChildren c.jmin c.J nextMode b₀ v₀) := by
  let M := 3 ^ c.k
  let r := v₀ % M
  let m := (v₀ / M) % 3
  let r_up := r + m * M
  have hM_pos : 0 < M := pow_pos (by norm_num) c.k
  have hr_lt : r < M := Nat.mod_lt v₀ hM_pos
  have hr3 : r % 3 ≠ 0 := by
    dsimp [r, M]
    rw [mod_three_pow_mod_three hc.hk]
    exact hv₀3
  have hm_lt : m < 3 := Nat.mod_lt _ (by norm_num)
  have hstep_nat := hc.hstep b₀ hb₀ r hr_lt hr3 m hm_lt
  have hbl_eq : branchList c.jmin c.J v₀ = branchList c.jmin c.J r_up :=
    branchList_eq_lift hc.hk hv₀3
  have hsum_nat :
      sumModeBranches c.jmin c.J M c.nums nextMode getW b₀ r_up =
        ∑ j ∈ (modeBranchList c.jmin c.J nextMode b₀ v₀).toFinset,
          unpack20 c.nums j * getW ((nextMode b₀ j).getD 0) (childVal j v₀ % M) := by
    unfold sumModeBranches modeBranchList
    rw [← hbl_eq]
    rw [list_sum_map_option (branchList c.jmin c.J v₀) (nodup_branchList _ _ _) (nextMode b₀)
      (fun j b' => unpack20 c.nums j * getW b' (((2 ^ j * r_up - 1) / 3) % M))]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨_, _, hmodM⟩ := lift_congruence (k := c.k) (j := j) hc.hk hv₀3
    unfold childVal at hmodM ⊢
    dsimp [M, r_up, r, m] at hmodM ⊢
    rw [← hmodM]
  rw [hsum_nat] at hstep_nat
  have hstepR :
      (c.den : ℝ) * (getW b₀ (v₀ % M) : ℝ) ≤
        ∑ j ∈ (modeBranchList c.jmin c.J nextMode b₀ v₀).toFinset,
          (unpack20 c.nums j : ℝ) *
            (getW ((nextMode b₀ j).getD 0) (childVal j v₀ % M) : ℝ) := by
    exact_mod_cast hstep_nat
  have hdenR : (0 : ℝ) < c.den := by exact_mod_cast hc.hden
  have hdiv_step :
      (getW b₀ (v₀ % M) : ℝ) ≤
        ∑ j ∈ (modeBranchList c.jmin c.J nextMode b₀ v₀).toFinset,
          ((unpack20 c.nums j : ℝ) / (c.den : ℝ)) *
            (getW ((nextMode b₀ j).getD 0) (childVal j v₀ % M) : ℝ) := by
    refine le_of_mul_le_mul_left ?_ hdenR
    rw [Finset.mul_sum]
    refine le_trans hstepR (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    have : (c.den : ℝ) ≠ 0 := hdenR.ne'
    field_simp
  let α : ℝ := (c.p : ℝ) / (c.q : ℝ)
  have hα : 0 ≤ α := by positivity
  have hXv_nonneg : 0 ≤ ((X : ℝ) / (v₀ : ℝ)) ^ α := Real.rpow_nonneg (by positivity) α
  have hmul_step := mul_le_mul_of_nonneg_right hdiv_step hXv_nonneg
  rw [Finset.sum_mul] at hmul_step
  unfold modePotential modeChildren
  have hsub_bl :
      ((modeBranchList c.jmin c.J nextMode b₀ v₀).toFinset : Set ℕ) ⊆
        (branchList c.jmin c.J v₀).toFinset := by
    intro j hj
    simp only [Finset.mem_coe, List.mem_toFinset, modeBranchList, List.mem_filter] at hj ⊢
    exact hj.1
  have hinj :
      Set.InjOn (fun j => childVal j v₀) (modeBranchList c.jmin c.J nextMode b₀ v₀).toFinset :=
    (childVal_injOn hc.hjmin hc.hJ hv₀5 hv₀_odd).mono hsub_bl
  rw [Finset.sum_image hinj]
  refine le_trans hmul_step (Finset.sum_le_sum fun j hj => ?_)
  have hj_mbl : j ∈ modeBranchList c.jmin c.J nextMode b₀ v₀ := List.mem_toFinset.mp hj
  have hj_bl : j ∈ branchList c.jmin c.J v₀ := (List.mem_filter.mp hj_mbl).1
  have hj_mem := (mem_branchList_iff hc.hJ).mp hj_bl
  have hj_range : j ∈ List.range' c.jmin (c.J + 1 - c.jmin) := by
    rw [List.mem_range']
    exact ⟨j - c.jmin, by omega, by omega⟩
  have hnum_le := num_div_den_le_rpow hc.hq hc.hden (hc.hnum j hj_range)
  have hj_1 : 1 ≤ j := le_trans hc.hjmin hj_mem.1
  obtain ⟨heq_u, hu5, _, _, _⟩ := childVal_props hj_1 hv₀5 hj_mem.2.2.1 hj_mem.2.2.2
  have huR_pos : (0 : ℝ) < childVal j v₀ := by exact_mod_cast (by linarith : 0 < childVal j v₀)
  have h3u_le : 3 * (childVal j v₀ : ℝ) ≤ (2 : ℝ) ^ j * (v₀ : ℝ) := by
    have : 3 * childVal j v₀ ≤ 2 ^ j * v₀ := by linarith
    exact_mod_cast this
  have hratio : ((3 : ℝ) / (2 : ℝ) ^ j) * ((X : ℝ) / (v₀ : ℝ)) ≤ (X : ℝ) / (childVal j v₀ : ℝ) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) huR_pos]
    have hXR : (0 : ℝ) ≤ X := by positivity
    nlinarith
  have hrpow_ratio :
      ((3 : ℝ) / (2 : ℝ) ^ j) ^ α * ((X : ℝ) / (v₀ : ℝ)) ^ α ≤
        ((X : ℝ) / (childVal j v₀ : ℝ)) ^ α := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hratio hα
  have h1 :
      ((unpack20 c.nums j : ℝ) / (c.den : ℝ)) * ((X : ℝ) / (v₀ : ℝ)) ^ α ≤
        ((X : ℝ) / (childVal j v₀ : ℝ)) ^ α :=
    le_trans (mul_le_mul_of_nonneg_right hnum_le hXv_nonneg) hrpow_ratio
  rw [hmode'_C j hj_mbl]
  have hw_nonneg : (0 : ℝ) ≤ getW ((nextMode b₀ j).getD 0) (childVal j v₀ % M) := by positivity
  dsimp [M, α] at *
  calc
    ((unpack20 c.nums j : ℝ) / (c.den : ℝ)) *
        (getW ((nextMode b₀ j).getD 0) (childVal j v₀ % 3 ^ c.k) : ℝ) *
        ((X : ℝ) / (v₀ : ℝ)) ^ ((c.p : ℝ) / (c.q : ℝ))
      = (getW ((nextMode b₀ j).getD 0) (childVal j v₀ % 3 ^ c.k) : ℝ) *
          (((unpack20 c.nums j : ℝ) / (c.den : ℝ)) *
            ((X : ℝ) / (v₀ : ℝ)) ^ ((c.p : ℝ) / (c.q : ℝ))) := by ring
    _ ≤ (getW ((nextMode b₀ j).getD 0) (childVal j v₀ % 3 ^ c.k) : ℝ) *
          ((X : ℝ) / (childVal j v₀ : ℝ)) ^ ((c.p : ℝ) / (c.q : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 hw_nonneg

/-- Top-down Finset frontier expansion invariant carrying a mode assignment `mode : ℕ → ℕ`. -/
structure ModeExpansionInv (c : ModeCertParams) (getW : ℕ → ℕ → ℕ)
    (a b_root X : ℕ) (ModeOK : ℕ → ℕ → Prop) (F E : Finset ℕ) (mode : ℕ → ℕ) : Prop where
  disj : Disjoint F E
  root_mode : mode a = b_root
  valid : ∀ w ∈ F ∪ E,
    w < X ∧ 5 ≤ w ∧ w % 2 = 1 ∧ w % 3 ≠ 0 ∧ (∃ k, T^[k] w = a) ∧
      mode w < c.B ∧ ModeOK (mode w) w
  parent : ∀ w ∈ F ∪ E, w ≠ a → ∃ v ∈ E, w ∈ validChildren c.jmin c.J v
  pot_ge :
    (getW b_root (a % 3 ^ c.k) : ℝ) * ((X : ℝ) / (a : ℝ)) ^ ((c.p : ℝ) / (c.q : ℝ)) ≤
      modePotential c getW X mode F

lemma modeExpansionInv_init (c : ModeCertParams) (getW : ℕ → ℕ → ℕ)
    {a b_root X : ℕ} {ModeOK : ℕ → ℕ → Prop}
    (haX : a < X) (ha5 : 5 ≤ a) (ha_odd : a % 2 = 1) (ha_mod3 : a % 3 ≠ 0)
    (hb_root : b_root < c.B) (ha_ok : ModeOK b_root a) :
    ModeExpansionInv c getW a b_root X ModeOK {a} ∅ (fun _ => b_root) := by
  refine ⟨disjoint_empty_right _, rfl, ?_, ?_, ?_⟩
  · intro w hw
    simp only [union_empty, mem_singleton] at hw
    subst hw
    exact ⟨haX, ha5, ha_odd, ha_mod3, ⟨0, rfl⟩, hb_root, ha_ok⟩
  · intro w hw hne
    simp only [union_empty, mem_singleton] at hw
    exact (hne hw).elim
  · unfold modePotential
    rw [Finset.sum_singleton]

lemma modeExpansionInv_step {c : ModeCertParams} {nextMode : ℕ → ℕ → Option ℕ}
    {getW : ℕ → ℕ → ℕ} (hc : ValidModeCert c nextMode getW)
    {a b_root X : ℕ} {ModeOK : ℕ → ℕ → Prop}
    (ha5 : 5 ≤ a) (ha_reach : ReachesOne a)
    (hStepOK : ∀ v b j b' u, ModeOK b v → 5 ≤ v → v % 2 = 1 →
      c.jmin ≤ j → j ≤ c.J → nextMode b j = some b' →
      3 * u + 1 = 2 ^ j * v → T^[j + 1] u = v → ModeOK b' u)
    {F E : Finset ℕ} {mode : ℕ → ℕ}
    (hInv : ModeExpansionInv c getW a b_root X ModeOK F E mode)
    {v₀ : ℕ} (hv₀F : v₀ ∈ F) (hv₀_bound : 2 ^ c.J * v₀ ≤ 3 * X) :
    ∃ mode' : ℕ → ℕ,
      ModeExpansionInv c getW a b_root X ModeOK
        (F.erase v₀ ∪ modeChildren c.jmin c.J nextMode (mode v₀) v₀) (insert v₀ E) mode' := by
  have hv₀_mem : v₀ ∈ F ∪ E := mem_union_left E hv₀F
  obtain ⟨hv₀X, hv₀5, hv₀_odd, hv₀3, ⟨kv₀, hkv₀⟩, hb₀_lt, hv₀_ok⟩ := hInv.valid v₀ hv₀_mem
  have hv₀_not_E : v₀ ∉ E := Finset.disjoint_left.mp hInv.disj hv₀F
  let b₀ := mode v₀
  let C := modeChildren c.jmin c.J nextMode b₀ v₀
  let findJ (u : ℕ) : ℕ :=
    ((branchList c.jmin c.J v₀).find? (fun j => childVal j v₀ == u)).getD c.jmin
  let mode' (w : ℕ) : ℕ :=
    if w ∈ C then (nextMode b₀ (findJ w)).getD 0 else mode w
  have hC_sub : C ⊆ validChildren c.jmin c.J v₀ := by
    intro u hu
    simp only [C, modeChildren, validChildren, mem_image, List.mem_toFinset, modeBranchList,
      List.mem_filter] at hu ⊢
    obtain ⟨j, ⟨hj_bl, _⟩, rfl⟩ := hu
    exact ⟨j, hj_bl, rfl⟩
  have hC_props : ∀ u ∈ C,
      u < X ∧ 5 ≤ u ∧ u % 2 = 1 ∧ u % 3 ≠ 0 ∧ (∃ k, T^[k] u = a) ∧
        mode' u < c.B ∧ ModeOK (mode' u) u ∧ u ≠ a ∧ u ∉ F ∪ E := by
    intro u huC
    have hu_vc := hC_sub huC
    have huC' := huC
    simp only [C, modeChildren, mem_image, List.mem_toFinset, modeBranchList,
      List.mem_filter] at huC'
    obtain ⟨j, ⟨hj_bl, hj_some⟩, rfl⟩ := huC'
    obtain ⟨hj1, hj2, hdiv3, hmod3⟩ := (mem_branchList_iff hc.hJ).mp hj_bl
    have hj_1 : 1 ≤ j := le_trans hc.hjmin hj1
    obtain ⟨heq_u, hu5, hu_odd, hu3, hit_u⟩ :=
      childVal_props hj_1 hv₀5 hdiv3 hmod3
    have hpow_le : 2 ^ j * v₀ ≤ 2 ^ c.J * v₀ :=
      Nat.mul_le_mul_right v₀ (Nat.pow_le_pow_right (by norm_num) hj2)
    have huX : childVal j v₀ < X := by linarith
    have hu_reach_a : T^[kv₀ + (j + 1)] (childVal j v₀) = a := by
      rw [Function.iterate_add_apply, hit_u, hkv₀]
    have hfind : findJ (childVal j v₀) = j :=
      find_branch_eq hc.hjmin hc.hJ hv₀5 hv₀_odd hj_bl
    obtain ⟨b', hb'_eq⟩ := Option.isSome_iff_exists.mp hj_some
    have hmode'_u : mode' (childVal j v₀) = b' := by
      dsimp [mode']
      rw [if_pos huC, hfind, hb'_eq, Option.getD_some]
    have hj_range : j ∈ List.range' c.jmin (c.J + 1 - c.jmin) := by
      rw [List.mem_range']
      exact ⟨j - c.jmin, by omega, by omega⟩
    have hb'_lt : b' < c.B := hc.hmode_lt b₀ hb₀_lt j hj_range b' hb'_eq
    have hu_ok : ModeOK b' (childVal j v₀) :=
      hStepOK v₀ b₀ j b' (childVal j v₀) hv₀_ok hv₀5 hv₀_odd hj1 hj2 hb'_eq heq_u hit_u
    have hu_ne_a : childVal j v₀ ≠ a := by
      intro h_eq
      rw [h_eq] at hu_reach_a
      exact not_periodic_of_ge_five_reachesOne ha5 ha_reach (by omega) hu_reach_a
    have hu_not_FE : childVal j v₀ ∉ F ∪ E := by
      intro hmem
      obtain ⟨v₁, hv₁E, hu_v₁⟩ := hInv.parent _ hmem hu_ne_a
      have hv₁_props := hInv.valid v₁ (mem_union_right F hv₁E)
      have hv_eq := unique_parent_of_validChildren hc.hjmin hc.hJ hv₀5 hv₀_odd
        hv₁_props.2.1 hv₁_props.2.2.1 hu_vc hu_v₁
      exact hv₀_not_E (hv_eq ▸ hv₁E)
    rw [hmode'_u]
    exact ⟨huX, hu5, hu_odd, hu3, ⟨kv₀ + (j + 1), hu_reach_a⟩, hb'_lt, hu_ok, hu_ne_a, hu_not_FE⟩
  have hDisj_C_FE : Disjoint C (F ∪ E) :=
    Finset.disjoint_left.mpr fun u huC huFE => (hC_props u huC).2.2.2.2.2.2.2.2 huFE
  have hDisj_F'_E' : Disjoint (F.erase v₀ ∪ C) (insert v₀ E) := by
    rw [Finset.disjoint_left]
    intro w hwF' hwE'
    rcases mem_union.mp hwF' with hwEr | hwC
    · rcases mem_insert.mp hwE' with rfl | hwE
      · exact notMem_erase w F hwEr
      · exact Finset.disjoint_left.mp hInv.disj (mem_of_mem_erase hwEr) hwE
    · rcases mem_insert.mp hwE' with rfl | hwE
      · exact (hC_props w hwC).2.2.2.2.2.2.2.2 (mem_union_left E hv₀F)
      · exact (hC_props w hwC).2.2.2.2.2.2.2.2 (mem_union_right F hwE)
  have hUnion_sub : (F.erase v₀ ∪ C) ∪ insert v₀ E = (F ∪ E) ∪ C := by
    ext w
    simp only [mem_union, mem_erase, mem_insert]
    by_cases hw : w = v₀
    · subst hw; tauto
    · tauto
  have ha_not_C : a ∉ C := fun haC => (hC_props a haC).2.2.2.2.2.2.2.1 rfl
  have hroot_mode' : mode' a = b_root := by
    dsimp [mode']
    rw [if_neg ha_not_C, hInv.root_mode]
  refine ⟨mode', hDisj_F'_E', hroot_mode', ?_, ?_, ?_⟩
  · intro w hw
    rw [hUnion_sub] at hw
    rcases mem_union.mp hw with hwFE | hwC
    · have hw_not_C : w ∉ C := Finset.disjoint_right.mp hDisj_C_FE hwFE
      have hm_eq : mode' w = mode w := by dsimp [mode']; rw [if_neg hw_not_C]
      rw [hm_eq]
      exact hInv.valid w hwFE
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, _, _⟩ := hC_props w hwC
      exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · intro w hw hne
    rw [hUnion_sub] at hw
    rcases mem_union.mp hw with hwFE | hwC
    · obtain ⟨v₁, hv₁E, hwv₁⟩ := hInv.parent w hwFE hne
      exact ⟨v₁, mem_insert_of_mem hv₁E, hwv₁⟩
    · exact ⟨v₀, mem_insert_self v₀ E, hC_sub hwC⟩
  · have hDisj_Er_C : Disjoint (F.erase v₀) C :=
      Disjoint.mono_left (erase_subset v₀ F)
        (Disjoint.mono_right subset_union_left hDisj_C_FE).symm
    have hpot_Er_eq :
        modePotential c getW X mode' (F.erase v₀) =
          modePotential c getW X mode (F.erase v₀) := by
      unfold modePotential
      refine Finset.sum_congr rfl fun w hwEr => ?_
      have hw_not_C : w ∉ C := Finset.disjoint_left.mp hDisj_Er_C hwEr
      have hm_eq : mode' w = mode w := by dsimp [mode']; rw [if_neg hw_not_C]
      rw [hm_eq]
    have hpot_F :
        modePotential c getW X mode F =
          modePotential c getW X mode (F.erase v₀) +
            (getW b₀ (v₀ % 3 ^ c.k) : ℝ) * ((X : ℝ) / (v₀ : ℝ)) ^ ((c.p : ℝ) / (c.q : ℝ)) := by
      unfold modePotential
      rw [← Finset.sum_erase_add _ _ hv₀F]
    have hpot_F' :
        modePotential c getW X mode' (F.erase v₀ ∪ C) =
          modePotential c getW X mode (F.erase v₀) + modePotential c getW X mode' C := by
      unfold modePotential at hpot_Er_eq ⊢
      rw [Finset.sum_union hDisj_Er_C, hpot_Er_eq]
    have hmode'_on_C : ∀ j ∈ modeBranchList c.jmin c.J nextMode b₀ v₀,
        mode' (childVal j v₀) = (nextMode b₀ j).getD 0 := by
      intro j hj_mbl
      have huC : childVal j v₀ ∈ C := by
        simp only [C, modeChildren, mem_image, List.mem_toFinset]
        exact ⟨j, hj_mbl, rfl⟩
      have hj_bl : j ∈ branchList c.jmin c.J v₀ := (List.mem_filter.mp hj_mbl).1
      dsimp [mode', findJ]
      rw [if_pos huC, find_branch_eq hc.hjmin hc.hJ hv₀5 hv₀_odd hj_bl]
    have hstep_pot := modePotential_single_le_children (X := X) hc (by omega)
      hv₀5 hv₀_odd hv₀3 b₀ hb₀_lt hmode'_on_C
    have hle : modePotential c getW X mode F ≤ modePotential c getW X mode' (F.erase v₀ ∪ C) := by
      rw [hpot_F, hpot_F']
      linarith
    exact le_trans hInv.pot_ge hle

lemma exists_terminal_mode_frontier {c : ModeCertParams} {nextMode : ℕ → ℕ → Option ℕ}
    {getW : ℕ → ℕ → ℕ} (hc : ValidModeCert c nextMode getW)
    {a b_root X : ℕ} {ModeOK : ℕ → ℕ → Prop} (ha5 : 5 ≤ a) (ha_reach : ReachesOne a)
    (hStepOK : ∀ v b j b' u, ModeOK b v → 5 ≤ v → v % 2 = 1 →
      c.jmin ≤ j → j ≤ c.J → nextMode b j = some b' →
      3 * u + 1 = 2 ^ j * v → T^[j + 1] u = v → ModeOK b' u) :
    ∀ (fuel : ℕ) (F E : Finset ℕ) (mode : ℕ → ℕ),
      ModeExpansionInv c getW a b_root X ModeOK F E mode →
      X - E.card ≤ fuel →
      ∃ (F' E' : Finset ℕ) (mode' : ℕ → ℕ),
        ModeExpansionInv c getW a b_root X ModeOK F' E' mode' ∧
          ∀ v ∈ F', 3 * X < 2 ^ c.J * v := by
  intro fuel
  induction fuel with
  | zero =>
    intro F E mode hInv hfuel
    refine ⟨F, E, mode, hInv, fun v hvF => ?_⟩
    exfalso
    have hsub : insert v E ⊆ Finset.range X := by
      intro w hw
      rw [Finset.mem_range]
      rcases mem_insert.mp hw with rfl | hwE
      · exact (hInv.valid w (mem_union_left E hvF)).1
      · exact (hInv.valid w (mem_union_right F hwE)).1
    have hv_not_E : v ∉ E := Finset.disjoint_left.mp hInv.disj hvF
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hv_not_E, Finset.card_range] at hcard
    omega
  | succ fuel ih =>
    intro F E mode hInv hfuel
    by_cases hex : ∃ v₀ ∈ F, 2 ^ c.J * v₀ ≤ 3 * X
    · obtain ⟨v₀, hv₀F, hv₀_le⟩ := hex
      have hsub : insert v₀ E ⊆ Finset.range X := by
        intro w hw
        rw [Finset.mem_range]
        rcases mem_insert.mp hw with rfl | hwE
        · exact (hInv.valid w (mem_union_left E hv₀F)).1
        · exact (hInv.valid w (mem_union_right F hwE)).1
      have hv₀_not_E : v₀ ∉ E := Finset.disjoint_left.mp hInv.disj hv₀F
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hv₀_not_E, Finset.card_range] at hcard
      obtain ⟨mode', hInv'⟩ :=
        modeExpansionInv_step hc ha5 ha_reach hStepOK hInv hv₀F hv₀_le
      have hfuel' : X - (insert v₀ E).card ≤ fuel := by
        rw [Finset.card_insert_of_notMem hv₀_not_E]
        omega
      exact ih _ _ mode' hInv' hfuel'
    · push Not at hex
      exact ⟨F, E, mode, hInv, hex⟩

/-- Explicit leading constant produced by multi-mode certificate `(c, getW)` from `(b_root, a)`. -/
noncomputable def modeCertConst (c : ModeCertParams) (getW : ℕ → ℕ → ℕ)
    (b_root a : ℕ) : ℝ :=
  (getW b_root (a % 3 ^ c.k) : ℝ) /
    ((a : ℝ) ^ ((c.p : ℝ) / (c.q : ℝ)) *
      ((c.wmax : ℝ) * (((2 : ℝ) ^ c.J) / 3) ^ ((c.p : ℝ) / (c.q : ℝ))))

/-- **Multi-Mode Master Certificate Lower Bound Theorem.**
Any valid multi-mode minimax certificate `(c, nextMode, getW)` guarantees `modeCertConst > 0` and,
for all `X > a`, at least `modeCertConst · X ^ (c.p / c.q)` positive integers `n < X` reach `a`
under `T` and satisfy `ModeOK b n` for some mode `b < c.B`. -/
theorem card_filter_ge_modeCertConst {c : ModeCertParams} {nextMode : ℕ → ℕ → Option ℕ}
    {getW : ℕ → ℕ → ℕ} (hc : ValidModeCert c nextMode getW) (a b_root : ℕ)
    (ha5 : 5 ≤ a) (ha_odd : a % 2 = 1) (ha_mod3 : a % 3 ≠ 0) (ha_reach : ReachesOne a)
    (hb_root : b_root < c.B) (ModeOK : ℕ → ℕ → Prop) (ha_ok : ModeOK b_root a)
    (hStepOK : ∀ v b j b' u, ModeOK b v → 5 ≤ v → v % 2 = 1 →
      c.jmin ≤ j → j ≤ c.J → nextMode b j = some b' →
      3 * u + 1 = 2 ^ j * v → T^[j + 1] u = v → ModeOK b' u) :
    0 < modeCertConst c getW b_root a ∧ ∀ X : ℕ, a < X →
      modeCertConst c getW b_root a * (X : ℝ) ^ ((c.p : ℝ) / (c.q : ℝ)) ≤
        open Classical in
          (((Finset.range X).filter
            (fun n => 0 < n ∧ (∃ k, T^[k] n = a) ∧ ∃ b < c.B, ModeOK b n)).card : ℝ) := by
  classical
  let α : ℝ := (c.p : ℝ) / (c.q : ℝ)
  have hα : 0 ≤ α := by positivity
  have ha_rem_lt : a % 3 ^ c.k < 3 ^ c.k := Nat.mod_lt a (pow_pos (by norm_num) c.k)
  have ha_rem3 : (a % 3 ^ c.k) % 3 ≠ 0 := by
    rw [mod_three_pow_mod_three hc.hk]
    exact ha_mod3
  have hwa_pos : 0 < getW b_root (a % 3 ^ c.k) :=
    (hc.hw_bounds b_root hb_root _ ha_rem_lt ha_rem3).1
  have hwaR_pos : (0 : ℝ) < getW b_root (a % 3 ^ c.k) := by exact_mod_cast hwa_pos
  have haR_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hwmaxR_pos : (0 : ℝ) < c.wmax := by exact_mod_cast hc.hwmax_pos
  let B_ub : ℝ := (c.wmax : ℝ) * (((2 : ℝ) ^ c.J) / 3) ^ α
  have hB_pos : 0 < B_ub :=
    mul_pos hwmaxR_pos (Real.rpow_pos_of_pos (by positivity) α)
  have hc₀_pos : 0 < modeCertConst c getW b_root a := by
    unfold modeCertConst
    exact div_pos hwaR_pos (mul_pos (Real.rpow_pos_of_pos haR_pos α) hB_pos)
  refine ⟨hc₀_pos, fun X haX => ?_⟩
  have hInit := modeExpansionInv_init c getW haX ha5 ha_odd ha_mod3 hb_root ha_ok
  obtain ⟨F, E, mode, hInv, hTerm⟩ :=
    exists_terminal_mode_frontier hc ha5 ha_reach hStepOK X {a} ∅ (fun _ => b_root) hInit (by simp)
  have hpot_upper : modePotential c getW X mode F ≤ (F.card : ℝ) * B_ub := by
    unfold modePotential
    calc
      ∑ w ∈ F, (getW (mode w) (w % 3 ^ c.k) : ℝ) * ((X : ℝ) / (w : ℝ)) ^ α
        ≤ ∑ _w ∈ F, B_ub := by
          refine Finset.sum_le_sum fun w hwF => ?_
          obtain ⟨_, hw5, _, hw3, _, hmw_lt, _⟩ := hInv.valid w (mem_union_left E hwF)
          have hw_pos : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
          have h3X_lt : 3 * (X : ℝ) ≤ (2 : ℝ) ^ c.J * (w : ℝ) := by
            have := (hTerm w hwF).le
            exact_mod_cast this
          have hXw_le : (X : ℝ) / (w : ℝ) ≤ ((2 : ℝ) ^ c.J) / 3 := by
            rw [div_le_div_iff₀ hw_pos (by norm_num)]
            linarith
          have hrpow_le : ((X : ℝ) / (w : ℝ)) ^ α ≤ (((2 : ℝ) ^ c.J) / 3) ^ α :=
            Real.rpow_le_rpow (by positivity) hXw_le hα
          have hw_rem_lt : w % 3 ^ c.k < 3 ^ c.k := Nat.mod_lt w (pow_pos (by norm_num) c.k)
          have hw_rem3 : (w % 3 ^ c.k) % 3 ≠ 0 := by
            rw [mod_three_pow_mod_three hc.hk]
            exact hw3
          have hw_wmax : (getW (mode w) (w % 3 ^ c.k) : ℝ) ≤ c.wmax := by
            exact_mod_cast (hc.hw_bounds (mode w) hmw_lt _ hw_rem_lt hw_rem3).2
          exact mul_le_mul hw_wmax hrpow_le (Real.rpow_nonneg (by positivity) α) (by positivity)
      _ = (F.card : ℝ) * B_ub := by simp
  have hpot_init :
      (getW b_root (a % 3 ^ c.k) : ℝ) * ((X : ℝ) ^ α / (a : ℝ) ^ α) =
        (getW b_root (a % 3 ^ c.k) : ℝ) * ((X : ℝ) / (a : ℝ)) ^ α := by
    rw [Real.div_rpow (by positivity) (by positivity) α]
  have hchain :
      (getW b_root (a % 3 ^ c.k) : ℝ) * ((X : ℝ) ^ α / (a : ℝ) ^ α) ≤ (F.card : ℝ) * B_ub :=
    le_trans (le_of_eq hpot_init) (le_trans hInv.pot_ge hpot_upper)
  have hF_le_filter :
      F ⊆ (Finset.range X).filter
        (fun n => 0 < n ∧ (∃ k, T^[k] n = a) ∧ ∃ b < c.B, ModeOK b n) := by
    intro w hwF
    obtain ⟨hwX, hw5, _, _, hw_reach, hmw_lt, hw_ok⟩ := hInv.valid w (mem_union_left E hwF)
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hwX, by omega, hw_reach, ⟨mode w, hmw_lt, hw_ok⟩⟩
  have hcard_le : (F.card : ℝ) ≤
      (((Finset.range X).filter
        (fun n => 0 < n ∧ (∃ k, T^[k] n = a) ∧ ∃ b < c.B, ModeOK b n)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hF_le_filter
  have hc₀_le_F : modeCertConst c getW b_root a * (X : ℝ) ^ α ≤ (F.card : ℝ) := by
    unfold modeCertConst
    change ((getW b_root (a % 3 ^ c.k) : ℝ) / ((a : ℝ) ^ α * B_ub)) * (X : ℝ) ^ α ≤ (F.card : ℝ)
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos haR_pos α) hB_pos)]
    have hrew :
        (getW b_root (a % 3 ^ c.k) : ℝ) * (X : ℝ) ^ α =
          ((getW b_root (a % 3 ^ c.k) : ℝ) * ((X : ℝ) ^ α / (a : ℝ) ^ α)) * (a : ℝ) ^ α := by
      have haα_ne : (a : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos haR_pos α).ne'
      field_simp
    rw [hrew]
    have haα_nonneg : 0 ≤ (a : ℝ) ^ α := (Real.rpow_pos_of_pos haR_pos α).le
    calc
      ((getW b_root (a % 3 ^ c.k) : ℝ) * ((X : ℝ) ^ α / (a : ℝ) ^ α)) * (a : ℝ) ^ α
        ≤ ((F.card : ℝ) * B_ub) * (a : ℝ) ^ α :=
          mul_le_mul_of_nonneg_right hchain haα_nonneg
      _ = (F.card : ℝ) * ((a : ℝ) ^ α * B_ub) := by ring
  exact le_trans hc₀_le_F hcard_le

/-! ## §7. Full Claim `C04` (`X ^ (21 / 25) = X ^ 0.84` and `X ^ (841 / 1000) = X ^ 0.841`) -/

private structure Oct (α : Type) where
  (t0 t1 t2 t3 t4 t5 t6 t7 : α)

private def Oct.at {α : Type} (o : Oct α) (b : ℕ) : α :=
  if Nat.ble b 3 then
    if Nat.ble b 1 then
      if Nat.beq b 0 then o.t0 else o.t1
    else
      if Nat.beq b 2 then o.t2 else o.t3
  else
    if Nat.ble b 5 then
      if Nat.beq b 4 then o.t4 else o.t5
    else
      if Nat.beq b 6 then o.t6 else o.t7

private abbrev Table64 := Oct (Oct ℕ)

private def Table64.get20 (T : Table64) (u : ℕ) : ℕ :=
  let l1 := T.at (u &&& 7)
  let leaf := l1.at ((u >>> 3) &&& 7)
  unpack20 leaf (u >>> 6)

private def branchTerm (mod nums : ℕ) (getW : ℕ → ℕ) (r_up j : ℕ) : ℕ :=
  if (2 ^ j * r_up - 1) % 3 == 0 && ((2 ^ j * r_up - 1) / 3) % 3 != 0 then
    unpack20 nums j * getW (((2 ^ j * r_up - 1) / 3) % mod)
  else 0

private def addJ (mod : ℕ) (getW : ℕ → ℕ) (r pow2 step_u nj s0 s1 s2 : ℕ)
    (k : ℕ → ℕ → ℕ → Bool) : Bool :=
  let u0 := (pow2 * r - 1) / 3
  if Nat.beq (u0 % 3) 0 then
    k s0 s1 s2
  else
    let idx0 := u0 % mod
    let s01 := idx0 + step_u
    let idx1 := if Nat.ble mod s01 then s01 - mod else s01
    let s12 := idx1 + step_u
    let idx2 := if Nat.ble mod s12 then s12 - mod else s12
    k (s0 + nj * getW idx0) (s1 + nj * getW idx1) (s2 + nj * getW idx2)

private lemma mod_add_step_eq {mod a b : ℕ} (ha : a < mod) (hb : b < mod) :
    (if Nat.ble mod (a + b) then a + b - mod else a + b) = (a + b) % mod := by
  by_cases h : mod ≤ a + b
  · have hb_true : Nat.ble mod (a + b) = true := Nat.ble_eq.mpr h
    simp only [hb_true, ↓reduceIte]
    have hlt : a + b - mod < mod := by omega
    have heq : a + b = (a + b - mod) + 1 * mod := by omega
    conv_rhs => rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  · have hb_false : Nat.ble mod (a + b) = false := by
      rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]
      exact h
    simp only [hb_false, Bool.false_eq_true, ↓reduceIte]
    exact (Nat.mod_eq_of_lt (by omega)).symm

private lemma branchTerm_eq_zero_of_mod3 {nums : ℕ} {getW : ℕ → ℕ} {r m j : ℕ}
    (hr : 1 ≤ r) (hndiv : (2 ^ j * r - 1) % 3 ≠ 0) :
    branchTerm 59049 nums getW (r + m * 59049) j = 0 := by
  have hge1 : 1 ≤ 2 ^ j * r := Nat.mul_le_mul Nat.one_le_two_pow hr
  have hsub : 2 ^ j * (r + m * 59049) - 1 = (2 ^ j * r - 1) + (2 ^ j * m * 19683) * 3 := by
    have hmul : 2 ^ j * (r + m * 59049) = 2 ^ j * r + (2 ^ j * m * 19683) * 3 := by ring
    rw [hmul]
    omega
  have hmod : (2 ^ j * (r + m * 59049) - 1) % 3 ≠ 0 := by
    rw [hsub, Nat.add_mul_mod_self_right]
    exact hndiv
  unfold branchTerm
  have hbeq : ((2 ^ j * (r + m * 59049) - 1) % 3 == 0) = false := beq_false_of_ne hmod
  simp [hbeq]

private lemma addJ_eq_branchTerm {nums : ℕ} {getW : ℕ → ℕ} {r j pow2 step_u nj s0 s1 s2 : ℕ}
    {K : ℕ → ℕ → ℕ → Bool}
    (hr : 1 ≤ r) (hpow : pow2 = 2 ^ j) (hstep : step_u = (2 ^ j * 19683) % 59049)
    (hnj : nj = unpack20 nums j) (hdiv3 : (2 ^ j * r - 1) % 3 = 0) :
    addJ 59049 getW r pow2 step_u nj s0 s1 s2 K =
      K (s0 + branchTerm 59049 nums getW r j)
        (s1 + branchTerm 59049 nums getW (r + 59049) j)
        (s2 + branchTerm 59049 nums getW (r + 2 * 59049) j) := by
  subst hpow hstep hnj
  have hge1 : 1 ≤ 2 ^ j * r := Nat.mul_le_mul Nat.one_le_two_pow hr
  have hsub1 : 2 ^ j * (r + 59049) - 1 = (2 ^ j * r - 1) + (2 ^ j * 19683) * 3 := by
    have hmul1 : 2 ^ j * (r + 59049) = 2 ^ j * r + (2 ^ j * 19683) * 3 := by ring
    rw [hmul1]
    omega
  have hsub2 : 2 ^ j * (r + 2 * 59049) - 1 = (2 ^ j * r - 1) + (2 * (2 ^ j * 19683)) * 3 := by
    have hmul2 : 2 ^ j * (r + 2 * 59049) = 2 ^ j * r + (2 * (2 ^ j * 19683)) * 3 := by ring
    rw [hmul2]
    omega
  have hm1 : (2 ^ j * (r + 59049) - 1) % 3 = 0 := by
    rw [hsub1, Nat.add_mul_mod_self_right, hdiv3]
  have hm2 : (2 ^ j * (r + 2 * 59049) - 1) % 3 = 0 := by
    rw [hsub2, Nat.add_mul_mod_self_right, hdiv3]
  have hu1 : (2 ^ j * (r + 59049) - 1) / 3 = (2 ^ j * r - 1) / 3 + 2 ^ j * 19683 := by
    rw [hsub1, Nat.add_mul_div_right _ _ (by norm_num : 0 < 3)]
  have hu2 : (2 ^ j * (r + 2 * 59049) - 1) / 3 = (2 ^ j * r - 1) / 3 + 2 * (2 ^ j * 19683) := by
    rw [hsub2, Nat.add_mul_div_right _ _ (by norm_num : 0 < 3)]
  have hu1_mod3 : ((2 ^ j * (r + 59049) - 1) / 3) % 3 = ((2 ^ j * r - 1) / 3) % 3 := by
    rw [hu1, show 2 ^ j * 19683 = (2 ^ j * 6561) * 3 by ring, Nat.add_mul_mod_self_right]
  have hu2_mod3 : ((2 ^ j * (r + 2 * 59049) - 1) / 3) % 3 = ((2 ^ j * r - 1) / 3) % 3 := by
    rw [hu2, show 2 * (2 ^ j * 19683) = (2 * 2 ^ j * 6561) * 3 by ring, Nat.add_mul_mod_self_right]
  by_cases hu0_3 : ((2 ^ j * r - 1) / 3) % 3 = 0
  · have hb : Nat.beq (((2 ^ j * r - 1) / 3) % 3) 0 = true := Nat.beq_eq.mpr hu0_3
    have hbt0 : branchTerm 59049 nums getW r j = 0 := by
      unfold branchTerm; simp [hu0_3]
    have hbt1 : branchTerm 59049 nums getW (r + 59049) j = 0 := by
      unfold branchTerm; simp [hu1_mod3, hu0_3]
    have hbt2 : branchTerm 59049 nums getW (r + 2 * 59049) j = 0 := by
      unfold branchTerm; simp [hu2_mod3, hu0_3]
    unfold addJ
    simp only [hb, ↓reduceIte, hbt0, hbt1, hbt2, add_zero]
  · have hb : Nat.beq (((2 ^ j * r - 1) / 3) % 3) 0 = false := by
      rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]
      exact hu0_3
    have hne : (((2 ^ j * r - 1) / 3) % 3 != 0) = true := bne_iff_ne.mpr hu0_3
    have hbt0 : branchTerm 59049 nums getW r j =
        unpack20 nums j * getW (((2 ^ j * r - 1) / 3) % 59049) := by
      unfold branchTerm; simp [hdiv3, hne]
    have hbt1 : branchTerm 59049 nums getW (r + 59049) j =
        unpack20 nums j * getW ((((2 ^ j * r - 1) / 3) + 2 ^ j * 19683) % 59049) := by
      unfold branchTerm; rw [hm1, hu1_mod3, hu1]; simp [hne]
    have hbt2 : branchTerm 59049 nums getW (r + 2 * 59049) j =
        unpack20 nums j * getW ((((2 ^ j * r - 1) / 3) + 2 * (2 ^ j * 19683)) % 59049) := by
      unfold branchTerm; rw [hm2, hu2_mod3, hu2]; simp [hne]
    have hidx0_lt : ((2 ^ j * r - 1) / 3) % 59049 < 59049 := Nat.mod_lt _ (by norm_num)
    have hstep_lt : (2 ^ j * 19683) % 59049 < 59049 := Nat.mod_lt _ (by norm_num)
    have hidx1_eq :
        (if Nat.ble 59049 (((2 ^ j * r - 1) / 3) % 59049 + (2 ^ j * 19683) % 59049) then
          ((2 ^ j * r - 1) / 3) % 59049 + (2 ^ j * 19683) % 59049 - 59049
        else ((2 ^ j * r - 1) / 3) % 59049 + (2 ^ j * 19683) % 59049) =
          (((2 ^ j * r - 1) / 3) + 2 ^ j * 19683) % 59049 := by
      rw [mod_add_step_eq hidx0_lt hstep_lt, ← Nat.add_mod]
    have hidx1_lt : (((2 ^ j * r - 1) / 3) + 2 ^ j * 19683) % 59049 < 59049 :=
      Nat.mod_lt _ (by norm_num)
    have hidx2_eq :
        (if Nat.ble 59049 ((((2 ^ j * r - 1) / 3) + 2 ^ j * 19683) % 59049 +
            (2 ^ j * 19683) % 59049) then
          (((2 ^ j * r - 1) / 3) + 2 ^ j * 19683) % 59049 + (2 ^ j * 19683) % 59049 - 59049
        else (((2 ^ j * r - 1) / 3) + 2 ^ j * 19683) % 59049 + (2 ^ j * 19683) % 59049) =
          (((2 ^ j * r - 1) / 3) + 2 * (2 ^ j * 19683)) % 59049 := by
      rw [mod_add_step_eq hidx1_lt hstep_lt, ← Nat.add_mod]
      congr 1
      ring
    unfold addJ
    dsimp only
    rw [if_neg (by simp [hb]), hbt0, hbt1, hbt2, hidx1_eq, hidx2_eq]

private def checkTernary (f : ℕ → Bool) (depth : ℕ) : ℕ → Bool :=
  Nat.rec
    (motive := fun _ => ℕ → Bool)
    f
    (fun _ ih b => ih (3 * b) && ih (3 * b + 1) && ih (3 * b + 2))
    depth

private lemma checkTernary_sound {f : ℕ → Bool} :
    ∀ (d b : ℕ), checkTernary f d b = true →
      ∀ i < 3 ^ d, f (b * 3 ^ d + i) = true := by
  intro d
  induction d with
  | zero =>
    intro b h i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simpa [checkTernary] using h
  | succ d ih =>
    intro b h i hi
    change (checkTernary f d (3 * b) && checkTernary f d (3 * b + 1) &&
      checkTernary f d (3 * b + 2)) = true at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h0, h1⟩, h2⟩ := h
    have hpow : 0 < 3 ^ d := pow_pos (by norm_num) d
    have hr : i % 3 ^ d < 3 ^ d := Nat.mod_lt i hpow
    have hq : i / 3 ^ d < 3 := by
      rw [pow_succ'] at hi
      exact Nat.div_lt_of_lt_mul (by linarith)
    have hi_eq : i = (i / 3 ^ d) * 3 ^ d + i % 3 ^ d := (Nat.div_add_mod' i (3 ^ d)).symm
    generalize i / 3 ^ d = q at hq hi_eq
    generalize i % 3 ^ d = r at hr hi_eq
    have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 := by omega
    rcases hq_cases with rfl | rfl | rfl
    · have hrw : b * 3 ^ (d + 1) + (0 * 3 ^ d + r) = (3 * b) * 3 ^ d + r := by
        rw [pow_succ']; ring
      rw [hi_eq, hrw]
      exact ih (3 * b) h0 r hr
    · have hrw : b * 3 ^ (d + 1) + (1 * 3 ^ d + r) = (3 * b + 1) * 3 ^ d + r := by
        rw [pow_succ']; ring
      rw [hi_eq, hrw]
      exact ih (3 * b + 1) h1 r hr
    · have hrw : b * 3 ^ (d + 1) + (2 * 3 ^ d + r) = (3 * b + 2) * 3 ^ d + r := by
        rw [pow_succ']; ring
      rw [hi_eq, hrw]
      exact ih (3 * b + 2) h2 r hr

/-- Parameters of the `k = 10` (`3 ^ 10 = 59,049` states) minimax certificate for
`α = 841 / 1000 = 0.841 > 21 / 25 = 0.84` (`j ∈ [1, 15]`). -/
def cert841Params : ModeCertParams := {
  k := 10
  p := 841
  q := 1000
  jmin := 1
  J := 15
  B := 1
  den := 30000
  wmax := 997019
  nums := 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000
}

private def checkR1_841 (getW : ℕ → ℕ) (r target : ℕ) : Bool :=
  let s0 := 0; let s1 := 0; let s2 := 0
  addJ 59049 getW r 4 19683 23553 s0 s1 s2 (fun s0 s1 s2 =>
      addJ 59049 getW r 16 19683 7340 s0 s1 s2 (fun s0 s1 s2 =>
      addJ 59049 getW r 64 19683 2287 s0 s1 s2 (fun s0 s1 s2 =>
      addJ 59049 getW r 256 19683 712 s0 s1 s2 (fun s0 s1 s2 =>
      addJ 59049 getW r 1024 19683 222 s0 s1 s2 (fun s0 s1 s2 =>
      addJ 59049 getW r 4096 19683 69 s0 s1 s2 (fun s0 s1 s2 =>
      addJ 59049 getW r 16384 19683 21 s0 s1 s2 (fun s0 s1 s2 =>
      Nat.ble target s0 && Nat.ble target s1 && Nat.ble target s2)))))))

private def checkR2_841 (getW : ℕ → ℕ) (r target : ℕ) : Bool :=
  let s0 := 0; let s1 := 0; let s2 := 0
  addJ 59049 getW r 2 39366 42190 s0 s1 s2 (fun s0 s1 s2 =>
      addJ 59049 getW r 8 39366 13148 s0 s1 s2 (fun s0 s1 s2 =>
      addJ 59049 getW r 32 39366 4097 s0 s1 s2 (fun s0 s1 s2 =>
      addJ 59049 getW r 128 39366 1277 s0 s1 s2 (fun s0 s1 s2 =>
      addJ 59049 getW r 512 39366 398 s0 s1 s2 (fun s0 s1 s2 =>
      addJ 59049 getW r 2048 39366 124 s0 s1 s2 (fun s0 s1 s2 =>
      addJ 59049 getW r 8192 39366 38 s0 s1 s2 (fun s0 s1 s2 =>
      addJ 59049 getW r 32768 39366 12 s0 s1 s2 (fun s0 s1 s2 =>
      Nat.ble target s0 && Nat.ble target s1 && Nat.ble target s2))))))))

private def checkPair841 (getW : ℕ → ℕ) (q : ℕ) : Bool :=
  let r1 := 3 * q + 1
  let r2 := 3 * q + 2
  let w1 := getW r1
  let w2 := getW r2
  Nat.ble w1 997019 && Nat.ble 1 w1 && checkR1_841 getW r1 (30000 * w1) &&
  Nat.ble w2 997019 && Nat.ble 1 w2 && checkR2_841 getW r2 (30000 * w2)

private lemma sum_filter_map_branchTerm (mod nums : ℕ) (getW : ℕ → ℕ) (r_up : ℕ) (l : List ℕ) :
    ((l.filter fun j => (2 ^ j * r_up - 1) % 3 == 0 && ((2 ^ j * r_up - 1) / 3) % 3 != 0).map
      fun j => unpack20 nums j * getW (((2 ^ j * r_up - 1) / 3) % mod)).sum =
    (l.map (branchTerm mod nums getW r_up)).sum := by
  induction l with
  | nil => simp
  | cons j tl ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons, ← ih]
    unfold branchTerm
    by_cases h : ((2 ^ j * r_up - 1) % 3 == 0 && ((2 ^ j * r_up - 1) / 3) % 3 != 0) = true
    · simp [h]
    · simp [h]

private lemma sumModeBranches_841_eq (getW : ℕ → ℕ) (r_up : ℕ) :
    sumModeBranches 1 15 59049 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000 (fun _ _ => some 0) (fun _ u => getW u) 0 r_up =
      branchTerm 59049 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000 getW r_up 1 +
      branchTerm 59049 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000 getW r_up 2 +
      branchTerm 59049 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000 getW r_up 3 +
      branchTerm 59049 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000 getW r_up 4 +
      branchTerm 59049 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000 getW r_up 5 +
      branchTerm 59049 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000 getW r_up 6 +
      branchTerm 59049 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000 getW r_up 7 +
      branchTerm 59049 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000 getW r_up 8 +
      branchTerm 59049 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000 getW r_up 9 +
      branchTerm 59049 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000 getW r_up 10 +
      branchTerm 59049 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000 getW r_up 11 +
      branchTerm 59049 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000 getW r_up 12 +
      branchTerm 59049 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000 getW r_up 13 +
      branchTerm 59049 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000 getW r_up 14 +
      branchTerm 59049 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000 getW r_up 15 := by
  unfold sumModeBranches branchList
  rw [sum_filter_map_branchTerm]
  have hr : List.range' 1 15 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := rfl
  rw [hr]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  omega

private lemma checkR1_841_sound {getW : ℕ → ℕ} {q target : ℕ}
    (h : checkR1_841 getW (3 * q + 1) target = true) :
    ∀ m < 3, target ≤
      sumModeBranches 1 15 59049 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000 (fun _ _ => some 0) (fun _ u => getW u)
        0 ((3 * q + 1) + m * 59049) := by
  have hr1 : 1 ≤ 3 * q + 1 := by omega
  unfold checkR1_841 at h
  dsimp only at h
  rw [addJ_eq_branchTerm (nums := 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000) hr1 (j := 2) (by decide) (by decide) (by decide) (by omega),
      addJ_eq_branchTerm (nums := 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000) hr1 (j := 4) (by decide) (by decide) (by decide) (by omega),
      addJ_eq_branchTerm (nums := 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000) hr1 (j := 6) (by decide) (by decide) (by decide) (by omega),
      addJ_eq_branchTerm (nums := 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000) hr1 (j := 8) (by decide) (by decide) (by decide) (by omega),
      addJ_eq_branchTerm (nums := 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000) hr1 (j := 10) (by decide) (by decide) (by decide) (by omega),
      addJ_eq_branchTerm (nums := 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000) hr1 (j := 12) (by decide) (by decide) (by decide) (by omega),
      addJ_eq_branchTerm (nums := 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000) hr1 (j := 14) (by decide) (by decide) (by decide) (by omega)]
    at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  intro m hm
  rw [sumModeBranches_841_eq]
  have z1 := branchTerm_eq_zero_of_mod3 (nums := 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000) (getW := getW) (m := m) (j := 1) hr1 (by omega)
  have z3 := branchTerm_eq_zero_of_mod3 (nums := 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000) (getW := getW) (m := m) (j := 3) hr1 (by omega)
  have z5 := branchTerm_eq_zero_of_mod3 (nums := 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000) (getW := getW) (m := m) (j := 5) hr1 (by omega)
  have z7 := branchTerm_eq_zero_of_mod3 (nums := 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000) (getW := getW) (m := m) (j := 7) hr1 (by omega)
  have z9 := branchTerm_eq_zero_of_mod3 (nums := 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000) (getW := getW) (m := m) (j := 9) hr1 (by omega)
  have z11 := branchTerm_eq_zero_of_mod3 (nums := 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000) (getW := getW) (m := m) (j := 11) hr1 (by omega)
  have z13 := branchTerm_eq_zero_of_mod3 (nums := 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000) (getW := getW) (m := m) (j := 13) hr1 (by omega)
  have z15 := branchTerm_eq_zero_of_mod3 (nums := 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000) (getW := getW) (m := m) (j := 15) hr1 (by omega)
  rw [z1, z3, z5, z7, z9, z11, z13, z15]
  have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hm_cases with rfl | rfl | rfl
  · simp only [zero_mul, add_zero, zero_add] at h0 ⊢; exact h0
  · simp only [one_mul, add_zero, zero_add] at h1 ⊢; exact h1
  · simp only [add_zero, zero_add] at h2 ⊢; exact h2

private lemma checkR2_841_sound {getW : ℕ → ℕ} {q target : ℕ}
    (h : checkR2_841 getW (3 * q + 2) target = true) :
    ∀ m < 3, target ≤
      sumModeBranches 1 15 59049 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000 (fun _ _ => some 0) (fun _ u => getW u)
        0 ((3 * q + 2) + m * 59049) := by
  have hr1 : 1 ≤ 3 * q + 2 := by omega
  unfold checkR2_841 at h
  dsimp only at h
  rw [addJ_eq_branchTerm (nums := 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000) hr1 (j := 1) (by decide) (by decide) (by decide) (by omega),
      addJ_eq_branchTerm (nums := 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000) hr1 (j := 3) (by decide) (by decide) (by decide) (by omega),
      addJ_eq_branchTerm (nums := 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000) hr1 (j := 5) (by decide) (by decide) (by decide) (by omega),
      addJ_eq_branchTerm (nums := 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000) hr1 (j := 7) (by decide) (by decide) (by decide) (by omega),
      addJ_eq_branchTerm (nums := 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000) hr1 (j := 9) (by decide) (by decide) (by decide) (by omega),
      addJ_eq_branchTerm (nums := 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000) hr1 (j := 11) (by decide) (by decide) (by decide) (by omega),
      addJ_eq_branchTerm (nums := 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000) hr1 (j := 13) (by decide) (by decide) (by decide) (by omega),
      addJ_eq_branchTerm (nums := 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000) hr1 (j := 15) (by decide) (by decide) (by decide) (by omega)]
    at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  intro m hm
  rw [sumModeBranches_841_eq]
  have z2 := branchTerm_eq_zero_of_mod3 (nums := 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000) (getW := getW) (m := m) (j := 2) hr1 (by omega)
  have z4 := branchTerm_eq_zero_of_mod3 (nums := 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000) (getW := getW) (m := m) (j := 4) hr1 (by omega)
  have z6 := branchTerm_eq_zero_of_mod3 (nums := 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000) (getW := getW) (m := m) (j := 6) hr1 (by omega)
  have z8 := branchTerm_eq_zero_of_mod3 (nums := 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000) (getW := getW) (m := m) (j := 8) hr1 (by omega)
  have z10 := branchTerm_eq_zero_of_mod3 (nums := 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000) (getW := getW) (m := m) (j := 10) hr1 (by omega)
  have z12 := branchTerm_eq_zero_of_mod3 (nums := 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000) (getW := getW) (m := m) (j := 12) hr1 (by omega)
  have z14 := branchTerm_eq_zero_of_mod3 (nums := 0xc0001500026000450007c000de0018e002c8004fd008ef0100101cac0335c05c010a4ce00000) (getW := getW) (m := m) (j := 14) hr1 (by omega)
  rw [z2, z4, z6, z8, z10, z12, z14]
  have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hm_cases with rfl | rfl | rfl
  · simp only [zero_mul, add_zero, zero_add] at h0 ⊢; exact h0
  · simp only [one_mul, add_zero, zero_add] at h1 ⊢; exact h1
  · simp only [add_zero, zero_add] at h2 ⊢; exact h2

private lemma cert841_nums_ok :
    (List.range' cert841Params.jmin (cert841Params.J + 1 - cert841Params.jmin)).all (fun j =>
      decide ((unpack20 cert841Params.nums j) ^ cert841Params.q * 2 ^ (j * cert841Params.p) ≤
        3 ^ cert841Params.p * cert841Params.den ^ cert841Params.q)) = true := by
  decide +kernel

private lemma validModeCert_of_allPairs {getW : ℕ → ℕ}
    (hall : checkTernary (checkPair841 getW) 9 0 = true) :
    ValidModeCert cert841Params (fun _ _ => some 0) (fun _ u => getW u) := by
  have hnum_all := List.all_eq_true.mp cert841_nums_ok
  have hq_all : ∀ q < 19683, checkPair841 getW q = true := by
    intro q hq
    have := checkTernary_sound 9 0 hall q (by simpa using hq)
    simpa using this
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ b' h; simp at h; omega
  · intro j hj
    exact of_decide_eq_true (hnum_all j hj)
  · intro _ _ r hr hr3
    dsimp [cert841Params] at hr ⊢
    have hq_lt : r / 3 < 19683 := by omega
    have hp := hq_all (r / 3) hq_lt
    unfold checkPair841 at hp
    simp only [Bool.and_eq_true, Nat.ble_eq] at hp
    obtain ⟨⟨⟨⟨⟨hw1_max, hw1_pos⟩, _⟩, hw2_max⟩, hw2_pos⟩, _⟩ := hp
    have hr_cases : r = 3 * (r / 3) + 1 ∨ r = 3 * (r / 3) + 2 := by omega
    rcases hr_cases with h1 | h2
    · rw [← h1] at hw1_pos hw1_max; exact ⟨hw1_pos, hw1_max⟩
    · rw [← h2] at hw2_pos hw2_max; exact ⟨hw2_pos, hw2_max⟩
  · intro _ _ r hr hr3 m hm
    dsimp [cert841Params] at hr ⊢
    have hq_lt : r / 3 < 19683 := by omega
    have hp := hq_all (r / 3) hq_lt
    unfold checkPair841 at hp
    simp only [Bool.and_eq_true, Nat.ble_eq] at hp
    obtain ⟨⟨⟨⟨_, hR1⟩, _⟩, _⟩, hR2⟩ := hp
    have hr_cases : r = 3 * (r / 3) + 1 ∨ r = 3 * (r / 3) + 2 := by omega
    rcases hr_cases with h1 | h2
    · have hs := checkR1_841_sound hR1 m hm
      rwa [← h1] at hs
    · have hs := checkR2_841_sound hR2 m hm
      rwa [← h2] at hs

private noncomputable def cert841Table : Table64 := ⟨⟨0x2ffa5000001794c21c0700000289e00488d000000ab1b0787c000000dadf0d165000000dde2029bc000000ff190fc6f000002456108515000002de4e0a5f800000048511c601000001e4610ea33000002046903ab60000005d0909297000001735d1a64f000003873d038d6000000c6f538b7700000165e1086bb000002a90f05f2b0000003ca90a6a30000025494124ec000002d68006eb0000000945504996000000fa190e52e000000c301040d40000006e770f6d7000000f9ac0ed780000019c96039d5000000526317718000002c9761223e000001be67040db000000a13407c0d000000d5dc0c9a8000000cef9032f8000001508611623000001b3e908667000005c150062b4000000452332be10000019a630d68d0000019f8a02f3a000000a8e50cfc500000124410af0700000123d9026c8000000b6a31345700000105270a0d8000002639a0525c000000bfda1a8810000043f55231ac000001e7fb0834600000090fe070bd000000ffe80c9b6000000fc51029da000000719b0bf2d000001bd9d0dd88000000eaec06b0c00000049061009400000185bd261a000000382d60430200000070d50961a00000110230d33f000000a879030ce000001493e25276000001cc3908e7600000270d50f19e0000005a2c106540000013f570db56000001af2a02cc70000004a360d16c0000012f2308451000001585e02ec900000085641b3d70000013a6d0b17c00000429850994600000054ce0d5940000045e4313074000003408603ff500000056bf057ad00000114d012960000000caa803066000000aca80c6bc0000017a590ed4600000137ec057810000004bc63c61d000001b9861f686000001ae74045200000006e7b0819a000000f43f0971f000000838d037080000012b7b0d23f000001ce270794700000242550659700000062c625ce9000001a45f14e1e0000015fb2028e000000046c507607000000ec90095160000016c0a035bb0000012b8820c7c000000fa660849200000a0a430515e00000065af08bcf000003c2b6156f10000025a800e46a000000a1c308d94000001b65f1206c00000128af0315200000088fc1070d0000014fc50a05c000001b85a03dcb0000005c29244c9000002609212958000001617c0398200000112dd0745c0000010f2315bdc000000db48030d0000000aa0a1e442000002344609740000002c8880712c0000004258226c700000301320e95f000001a3f103ad30000005d6508e85000000ca3c08fed000000c5b0037900000008c5514bd10000015423112b100000160f904d660000008d9814049000003895013ed0000002c25104f650000007cd4072b70000012c2c11f6e000000e8c602bb400000096b113198000001c58e0c66100000139690707200000047d31ce410000038cfa303cc000002a9760517d000000969a07e1100000154d00d1740000009fa0041b7000000face1b3730000015c6308ec4000001f88e0b31f0000007e35151600000018c470dfe2000002f217029730000004ba70e2c50000012cf0098e6000000feee02b100000007a4534000000000f4430a3c5000008a89c03c2a00000066db12996000002b31c0d299000002fd5005f7e00000074e407bd9000000de1914478000000d6cb0285200000082bb12048000001b3190cf29000001383306f000000004b3817c3300000172b514d050000023a3f052cb0000007ff106cd500000145b208b520000008a7202df3000000a2040f9320000030de60775300000291000bbd60000004b07336790000028f7c0e507000001639b05e4500000061b70a2e3000000e61c091ac000001421a06b11000001398a1106900000109e608ebe000003a9b303f5c0000007baa08322000002c9930d98a00000243f403ef800000075ed05e090000019605100da000000f927032450000007a720f0b2000001b6850a9200000017b0c04a6f0000006317252d3000002462c27043000002118d03066000000a60307120000000db580d31f000000bb0202a3400000118860f04a0000026f280884f0000041bf60a71d00000043b5142d8000001dc540eaa5000001c7e50277e000000533b0cb37000001771308ba8000000ed4a038be000000bf711505700000141190f4a1000001d6f904c4700000059850f5d0000005860e153b0000003932d09967000000c23007a65000001731213af10000016c4e024eb00000082470ea6e000001d612070c400000170a304e4a00000099590c50a00000295171f95a000003f98c045ab000000a078081ed00000123c20fd1c000000ad5b02803000001aed617c6c000001c8d70be2e00000213b308bf80000004fb3119a8000001add60dd3400000173be02a38000000555b08e4500000261d00883f000000d0490396000000075901ab3a0000013c0207bdb0000022df9048ef00000073a40ae4500000278790cee7000003dec5047670000004dc704d480000010eb71b46e0000010a0c029d40000007fd90c683000002320c0805e000001a9aa0aeff0000004fb020b780000018da918e5700000242e8041d00000008f6308b1100000138280f4bb000000a314037480000015c751279e0000083a5807a610000038b6b09c900000004c1824b420000026a78109e20000029d5702e720000004df70847300000106c80b31a0000019182031ef000000bda01fee400000121490ceed000004c1510488d0000003ef30cdc600000251e71710500000202eb0598a0000008d4b060c40000010ab90fef9000000bf8f02c610000007b7c0cf860000014e581545900000148d60419700000045241377c000003f1721610e000001956c02b66000000f3a309482000000ca93139b3000000c1b102c57000000de5d1432c000001c7cc0ae32000004a73c0c27e00000044521fa8f000001b2621593e0000013a4102b8100000063fc0e02000000167260a137000000c78c0231c000000ce0011f7200000123ba094d1000001893d044ce000000bdfc0b78e000002bd422337a0000024af0087fc000000af1f06c1c00000118c40fe4a000001302602612000000c0b90af6d000001351e0c83d000000d845072d500000053140db85000001802d18776000002e3f3061bc0000008df90a9bc00000129a50ac75000000bb3e02e51000000da8619d13000001ab220a609000002abc0079f60000005cb017db10000016a9c0ca6700000, 0xcdcb0fe76000000de9a02a96000000dd7f1654300000151fb096f60000048d7c09b0900000042231a6a0000002007f119720000017ae10276000000061810ff24000001484609950000000f11d022ac000000a87616c72000000f2120d6c3000001d54e0419c000000a4f60aef9000003880b2a264000002ecc7077e1000000a3ee07364000001593f0b4010000013472028b4000000907c0c6330000019e950cfd7000000f42006a870000005a70101cb0000018d5c1b862000002f99c052560000007637092190000011fd00bccd0000009cb903b3d0000013eed1e636000001a6ff0dce4000001f47709c8c000000578416c0b00000175f60dbbb000001336f02b2a0000005251151d00000023c2309080000001a98a02a3f0000006d2d407080000010ea107b6800000705eb052090000004aa50bb160000022f360c95c000005ce170408b00000063970501900000112950e9e1000000d4d9041c700000097c60addd000001674b085bf00000152d80a21c0000004b5e2942700000161da17749000001ff7603e470000007adb08992000001392f090d1000000a173030c0000000ae0d0f7cc000001de1a09fa1000001eb0d055b700000071b8271270000017945106a0000001337e02bea00000053b7073a5000000ddec0a34500000121a604a320000011a21176c6000001047b07bdb000004fb21072c5000000485e09f2400000269a112e1f000002ad8b051e40000006fbf0697e000000dfd80d6bd000000fc2904b0b000000c11614df5000001221f0ca6e0000012a76048f3000000733d209da0000029bca17b1b000002d18a035c80000016c1e05b1e00000113ff1e803000000fb7f02d3c000000aa6e1c10c000001e3830ce9d0000040fc10530d0000005b201f4b10000023c9510151000001a2ad049f50000005396090b8000001019e0833b0000011f2a041e7000000a67d161b8000000e5fe0f6e300000205610433c0000007fe4213ff000004f50921e6c00000344ac0591d0000006d4505808000000f6f11559b00000116d80427e0000008ff80dcba000001862308c700000013b2d08cbf0000005b39105bd0000025d9729b9300000265ac05b660000008c0109de0000001462d0bd8f000000882f02c87000000f79811e72000001ce1d084c9000002752e0f445000000737e130b300000162db1682e000003073004f47000000605009dec000001bb4e0960f000000c8070306900000084a82d236000000cb600968d0000049e78054a70000004b4410d8d00000261220e7730000028f910422c0000006bf00528f000000d48a25a2b000000a46d039e70000009eac0ee0500000286cc085c3000001fb370997400000065c02642f000001565812b53000002c1b5058510000008867059fc000001732b086380000008ca8023300000009b360e75f000002adf708dac000002f32d094010000003d5427b8700000237e90c4a800000166260639e00000065fa095c2000000e5fd09c7000000140d404872000000d3fa1027d00000106bf0890e0000049b250423e00000088760719e000002f8fb10df40000022f40045240000008d90068a900000256bf146c0000000ed8e02d4100000081720cfbb00000177920db6100000302f90666b00000047024f2b40000034fe61868f000001cef7031ac000000d6a408fa0000000fdd00bb8d00000093910335e00000108390f86f000002401c07be800000352d2072e50000005bc7147b900000151a913c300000016527026580000006296092b6000000f0bc08ff0000000d9f003ea200000113201b2ef00000187890892d00000253fe0518500000058fb0c0d60000046ce5167ca000003821f097180000008c7d0acf100000105550fced0000011e5f030db0000010bc50ec580000016b7d089a6000001562e0580800000063a00d854000002756b1cc570000020552043dd00000096aa09d08000000ea5712eef0000008e0b02f06000001ce1e14daf00000172810f06b0000024ad2098440000004f5d297ee0000025c380f82b00000212fa035d20000006332067c70000017edd0a02b000000f4660284200000072c8206360000010c0708f4700000321ea056930000004e5a0b0e90000020ca00f041000005ef8804a6f0000004cc804f590000014aa615ef500000185ef0388f00000072bf130e90000018b790a542000001cb321291200000063f7214b70000014a874ee7c0000028875036df00000064cf066e3000001287b0af540000008f350291b000000997d0cad2000003ab4006cb30000055d1805b2500000069bd1c8eb00000162021050c000001addf02f2b0000004a8c0614800000101960a3d8000001b4d90365a0000013bec21bf8000001108009bed000003152404ed100000051290880e000001f25310cae0000020bc206bc10000008e920676c000001142d0f6e4000000b003034920000006a4e142f200000109e70f190000001dfef0374a0000004fb415586000003f32210bb700000159ca02b71000000f7230bf410000012e4b15560000000b4b90326f00000129f91ba0d00000195bf07679000004084e058520000004d2725e6100000155c00d9ed00000191330497f00000073b511a9300000246dd0d0c4000001195d02854000000d24a1608e0000011139095a2000002044104b7b00000089980bd81000003fd011e9530000027be5069b80000006a12075d2000000f30a0c7c2000000f6530244b000000736d0dfb3000001674d0e1ed000000d28f0646a00000054be15d9400000246af1a3db000002ee0b066d00000008d1c085580000010f891389c000000d5ff02b670000021bca2f899000002e23c0b3f2000002316c0bd1f00000047b61563c000001602e0c9b300000176bc036a50000004d390a699000001c6fb0cbc7000001721f02914000000891d195bb00000113ed06e9c00000ecc0f085b90000004d7b0c0200000028ca60c9d700000638eb03c920000005cc7053500000012579117ac000000fe1b0389a000000bd7b0cd6d00000167350950a000001552b0653100000074762d83c000001967c1ae09000001b89c051b80000007db109046000000ebf00a0c10000009bd202eff000000aa000ce95000001e1060b41b0000023493067420000004c8219489000002334b120d900000154ca032b000000048d308b55000001259509d8c000000fe33, 0x2498c0bf5f000001c5000ceb10000005132199dd00000130ff0e7e1000001741d028a4000000573c092e400000189240988c00000167c402e39000000b7951a0f2000000f1f907f33000008dd0905fa2000000562909f34000002bba50c76500000448ef0400d000000590904b14000001235d1807d000001014d0345b000000f5e00b00b000001502909a8e000001a3a40606c0000005c1f35ffb000001fe691d951000001bd0d0555d00000076ce0d4e4000000de08099af00000090ca02aca000000cdeb10dd9000002055c0a4680000024b1205ba400000047ff18b13000002366d160c400000192290300e00000044b706aee0000011fc80b09900000106d30a3db000000a1d51456a000001024d09878000004655205707000000704308d710000036ac41ecd90000030b1a0695c000000792207e06000000f5e50db87000000e11903050000000923f1be03000001216d09f66000001597503a6a0000006914361b500000284a31d575000001f189051110000010ebf07a10000000dca20fbaa00000135d1030d1000000b1e015e62000001c53d0cfc7000002fa16078d700000057a31c96200000424261dfb1000001a75f02bfa0000004bfe0a4a0000000f6f9078b0000000cdca0438d0000009dc814f0b0000010fc10b2740000018386035270000006aa31187800000338a41872a000003d9b40583f00000079960649c00000126b010de000000119590224a0000008f780b3b80000021ed31133c00000127ee05e7e000000545f10e560000023aae33bdb00000255bd07b46000000ced00b3c2000001aebe10941000000ad570443300000110e81a76900000197cd08e2b000004a5500b36a00000084a6174e4000001bc950c20800000189b602d2f000000606e08a6e0000018c6b0b1b1000000b9ee04bc10000007339238df0000011f0d09593000009049603f1c000000482e0f0f600000239930cd9d000003a04804f79000000637006dc300000100ee1b050000000d918034400000009b2f0eedd00000254fa08c590000013cef07ff80000006bf41708f000001ae7711710000002609803cc8000000856b0847a000000ffe3089890000008e2702e75000000b32d0c17200000274d708b7c000002d6620a7e1000000656b278ef000001d3780cd8e00000222300356800000060560a0e900000128360909d0000011de307a480000021436121dc000001050c0b311000003ba42049310000006ba30793d000008d5820d4ca0000036d5903ded00000062510604d00000171a20b494000000b85303101000000684f10b500000013a2e10d64000001a9b403dcd00000049b836b2600000215b6112f70000016b56044f6000000d65f087a6000000c2e20f82400000124ad02a20000000a35e1141b000001c4fe0bd6c000003327d05f7c000000478f151f4000001d3b30d860000001ba04028f200000054870c6dc000001701a08587000000ae4c03159000000bc7815d0300000125a908d0600000260dc07d2e00000061710b0910000044d81235ed000003c7440a2690000009f8e071e2000001178b11e34000000fbf302d930000008d520c7f3000001a5b409164000000f3bd04c5e00000091fe0ffbd000001e156211ac000002ec6303d70000000c1150c2d9000001010a0ff65000000b949032b1000001fe0217be1000001ba6a0be35000001ef280754d0000005e5d19bcb00000217720be6f000002427f029eb00000054b30764d000001b0e107fcf00000151d70267f00000063181a4c600000119d408ec600000263cb052370000005eea0e3fe000001df9b0e8b90000075af60482a0000004ddd0617400000155641bab200000156a1027ab00000072860c2a300000263a4090ad000002909b069750000005aaf346dc00000180ea215c800000317dc061b40000009b0f06d07000000d44f0eadd000000e22f02ca90000009e4410935000003374c08a350000043e370ce1b0000004a63198a000000186700d0260000017cce040ad00000083b006e640000016f900cf44000001fa3403d7b000000b4c23a6310000017649086010000031be305c1500000048480a81c0000022a9a178b4000002778b0658e000000af9806bb70000010c300fa48000000cbde03a27000000875b12bbb000000ff960f67e000001537a0470800000041571638f0000036ca81361f000002605803c9c000000bd7109bf7000001022b0be01000000d313032c4000001b0151204900000165fb07ed20000078c9c0804d000000412a21d3d0000019d990cec500000190ba02b3600000078f310f9800000195010bbe4000000d08c0244f000000b3f810289000000d24a097cb000002723604a2700000106c915911000002f02119847000001f279095cd000000b835070c900000122220fcc1000000eef00296500000096f00ec6f00000230301457d000000ee0f05b350000004de91284f000001b8be3c6f8000005527803ed000000087cd081fd00000142720c394000000b40c0320d00000152d61c7eb000001dab40807500000265110bdf100000054c3122ae000001695f0ad470000019ce70293800000061ea0b55100000177bf08a540000012a7b049e400000089922ac940000016d5c0875b0000046ef60681000000049a20ba9800000489fc0f59f000002d6cc059dc0000006898076db000000c69215333000000c56602f14000000efae0b4ed000001775208aca00000158310634e0000005d603045500000169a1185f1000001a42c041420000006c8a0710c00000146870a6320000009542032fa000000d7590eafb000001f520081d5000001dee5067bf000000657a27bef000001a65a153730000016fff02d6300000052c00767d0000010b460cef30000022566034a7000000b567197d600000119cb0d09e000005187d0491200000074d00aa2c000003025f2256e00000237760621d000000926a0695e00000182df0e127000001027b03b3400000085ec104c400000120190aaf500000174940406a00000054493f995000002c0701308b000001721204c3e00000290640721300000142b91c5f2000001627d04037000000b91126f5600000423980890d000002d4a806dfe0000003f192a28900000205790e77b000001a0f8032390000005ad40bcaa000000ed870826f000000f99c03e6000000077b516fba0000011a610b3c6000001541503efb, 0x1b94b00000146d402fc1000000545607c9d00000105ea0cbd4000001527303fe1000000d9ed215b0000000fdb109cdc0000063ab90482a00000065d40926c000002edd8194570000030b6407ee200000085720716400000151670e0fd00000119f704e3300000079e4145310000010ef30cd9400000177a6043920000004e9187b6f000002ae7013b320000018d71041de0000017131088240000010f7a1c0cb0000012fd304a19000000a2021ae040000032ced08543000003af5e0712400000043bf1f17500000208cd0eb94000001d4e402dd50000005164099ef00000101b80957d000000e6bd03b7f000000750d1705b00000148d80ae1e0000016abb04732000000ae4d0e4f80000034b0a116ba0000020df4050d20000007b0b0893f00000116cf0d4a1000000ce63030f9000000820e12033000001607f0a2b4000000f86b06f450000004a92151f5000002c1ef34da1000002a6280848b00000099100aa7d0000013e2910408000000b484056b90000016a0015c600000018fa409d98000001cd6c0ed430000006eb514c2b00000297df0f5f90000033dd102bf500000045f409b08000001185207c5a000000cb3d029b6000000704732e3b000000dde30c4200000085a8d037570000004f1d0e7fe000002ac520cf070000033938079170000006b9407681000000ecd71d66a000000cd8002e300000006bce0f43d000001966a0b951000001224706b6100000046881c0e40000016910162710000022e0904c510000007b0f0697100000178590856f00000087630341c000000af5e10f180000024b4b0afa3000002eaad136990000005af8644bd0000024c930d84400000192c10313900000052cd0791300000103b2088c8000001208f04edc0000012e9312d1e000001178b0b075000002c9d80419c000000992b0c12c00000417be0e8c8000002333203fea000000863e0596a0000012a320ce8300000132e10307300000060ef1081d000001423c0b23b000001afa303d58000000582926e0e00000299e118f5800000191fd032da0000009b14081bf000000f8ac0e396000000951102c19000000f3600d991000001f1ba0b8a7000003dd2d068070000003c76147d1000001a0b40ee220000015ccd02a070000005d7315acd0000018a83082780000011a5304fa0000000f5b812e100000013fc10a82a000001c3b5055970000008c050b9d9000005201c12bf3000003c7cb0c28a000000c3450a1af00000121c116312000001b7b202cbc0000008cfc0f05f000002651e07f860000015cee043bb00000081780d65900000318ff277cf000002f16c053fa00000084420746d000000fd0a0f5d0000000c0dd030d10000017bbf17115000001c19b0e7fd0000028146080a9000000586313966000001b6f7110e50000018950026b400000056f407e05000003884b0842c0000010cc402e0f0000007ec72920b000001945509114000002a2b703fc800000059360ce170000032b1d0c3e5000006899c061640000004c73056ee00000137eb19a59000000fb0c02b610000006c120d3e000000203e00785e000001ae3e07d2f0000004fc21947700000161ea2a2cd000002140603cbd00000073e00761300000127400e3a9000000b564028e8000000dff80db3f000003f458073a40000037fe90893a0000005798214f500000186c1115a1000001da43038c60000005acd0768800000114a20b510000001845e04756000000afe01ac5e0000012ba70fd8d0000038895049e90000004c74100bd000001e10d1b55100000215fc042f800000063f9052be00000135ab0e2cf000000e00702c6d0000009b000d8730000010daf13db800000136f003c1f00000049f810728000003bcde164a600000141c102a0b000000c1f50a6110000012f700c539000000b80904bee0000016ba711e39000001649e0a2c5000003b716080df0000004c541f4550000019ad30e691000001465402940000000585e1314a0000014c0409dcf00000107340253e000000aaa71cec4000000eeed08a140000026f3405947000000e7470aaba000003a3902c272000001fe3a078c900000086a906bf8000001305e0c10a00000121fe0246200000095990cbce00000144030a489000000dac306a2000000057710e94c00000198b718d01000003f85e041b600000064e7083c200000135940b9340000008ed4037c8000000e0181f10500000158371185400000209590842700000069d11490f0000017fb20b0950000016327030b80000004bea118490000020ffb0a5460000015dd902f2d0000007ed53128b000000eedd07fb9000006a06d08e6e00000049960f461000001d09b0e45b0000045c8205ae30000006b2205c3900000134e3141cc000000ed8f03d86000000c0b40c1d800000223ce0818900000145ec07aa60000004b63313a60000016bdf171a90000021d1804abf00000075630b97b00000117120a3080000009dce034be000000d48410a3b0000026632097ee000002a9470592d0000007ccb27049000001ad2717b4a000001840a02a4300000044030828d00000105d4085d60000017bb104ce2000000d2c320e2f000000ef7108fdc00000466110406a0000004f5909f54000002e76912cbd000002075a06ecf000000973405c70000000d803111a60000019b7e064c9000000afd32d287000001261f0bf5000000152b9044630000004f021be82000002d196167b400000220560334c000001473d0612d000000ce6a1263d000000ba5d0296b000000b876176280000021d3d0abd800000505bc0528a0000004f651a5c50000026e390e2e600000188e803e2f00000048f10ba9900000141f3077060000017740032aa000000a29f13986000000e2fb0c8d3000001fb400376a0000006d5813653000003be7118ab50000038df60504a0000006366070150000010cc718d38000001088102f0f000000971a0eb56000001ab5909d9c000000ea3909ded00000062f90fa0a00000231f125572000002416304ba3000000b9700b18000000146870d1ec00000095660467e000000e25112e15000001d46c0b62c0000029dfd0f5f40000008fc1112bd00000167f9126050000023209036d9000000417f099910000012812084fc000000d12702da40000008b2927f0e000000fcb30a5360000048b2a04b7d00000044030fb490000029d850cc4e000002ffa704a4100000, 0x150960347b00000088e913de3000000d3c710585000001ca1f032dc000000823c122b1000003b4d8189e80000033e0b04f220000006e1605e5a000000f29a159db0000015d1102de000000082200c66c000001c9a80b05d000000e6590aec50000005aff1381c0000025c67391ad000002a87d04bf6000000a7d10b09900000154d00efe3000000a64402f1e000000d23812cf300000178c50a909000002e1b41718400000091af11b28000001552c10dd1000001fc1b02bff0000004b1c0d4390000012f7c097b8000000d3f702b62000000c2c723dff000000e5240a9a1000003442f0544800000045030e1dc000002aa050b183000002f1bf04a35000000728505144000001002d17adf000000bc3103179000000936311e58000001aff10aa070000019872063cb0000005c4519a8b000001a10311e4d0000020ccc0441d000000814e07104000001908508b7a000000ae950254400000097400d0ac000003192708983000002b03d07dde000000472b329f6000001db870cd290000015cad0426500000064030cd4a0000010350087a500000124c8044ab000000bcfc12932000000da7d0a26f000005dea6041240000006fb808a20000003bc3211e48000002606304ec6000000af0e06c6c000001685a115c4000000c358031e40000006bc90c808000001a4d00f6df0000021cbb04fc3000000501145ab2000002a46311b86000001db1502d56000000bf8608127000000f7b20f86c000000b49e02e6100000171540fbf70000023d0108542000002dbfe05c1900000046521615800000174ec0cef200000188f702cce00000073e20903c000000fee30ebe3000000c5c703dc2000000c64b22706000001737d0afdb0000038ad806b560000006e3a0b6fe0000047b2d143cd000006896c0852100000089fc08f40000000f07d163b00000016932028bf000000a51f0d14e000001e5590817c0000012d3404ae2000000601b0cc16000002a2d91a64600000212b70447a000000b5f70b17e0000013f5e13a8e000000c0fc0394b000003651717eea000001c0741438c000001ff150924500000068582698600000234410f27a00000218e9028bd0000006964081e3000001b9b0080db00000138b00269e0000007f4d1dc31000000e5c60750b0000027cf104b440000005b26097090000022b8f0db96000006c393047590000006c9f04e08000000fdc5153540000011769041a10000008ad913407000001548407936000001567809c010000005b1f29e68000001c60130607000002046c03b960000006ded0978f000000e3460a4b200000093bc02e42000000e5e80ca310000041a2f074b9000003c989078db000000685e200f7000001726f1a0cc00000165cd0268f0000004d6f068b800000152990d8a8000001e68903541000000cd1d264690000015162085bd000002706b06560000000411708f850000024ff614265000001cf2105dc00000006be305bda000001100811b81000000b3d803bb200000084f60e500000000f31e1d6c80000026a2403f99000000448515da9000002db8b1090700000170da02ec50000010c63094f5000000fee0149fb000000ca0e0310c0000012d7516ac9000001c50207a1c000004c05508e5f0000004a4b199eb00000160ca10e63000001a789033e5000000ebc01f83a000002476f0c7940000018fc3021d7000000a38519591000000ea4a08b8c00000212cd03d9a000000848f0e650000006c42718e330000032ca3059f600000070930738800000115160f341000000e8e70268300000077c50e7f80000015e9b0a2b7000000ea29065e800000059cc1556d00000209ec25efd00000330b4050eb000000709d08cd2000000e6460f896000000a3be028b0000001544f1f5c5000001d115097d600000208b90b7c30000004f8815ccd00000136760b23c0000019d340296b00000049de0c0370000015f080af6500000144e602f51000000a9f51d0c1000000f87909a4800000833720605200000084730ae1b000002e10d0f670000004ca4b03da7000000545d0496d000000f2dd101eb000000fd3403716000000ba810c4540000013f31083e80000014e470a7280000004a0359add000001b809219680000022c4005a4a000000a1030a59700000119b10bb5c000000d4ee03368000000a5fb0c5520000025fc80974c000002110305ee2000000546f18dc4000001e4ed1ad61000001441c0341f000000505c06e57000000f8e20bdc700000109e204f03000000b1f918a4c00000151870a743000005677c054100000006ebd0aef2000002ba8e1fb680000039a160540a00000074ed0591a0000013dbe0c26d000000ca92046680000007cfb1a4f900000129cf0a7e80000015bae044380000005b6d4d56f00000280bc181c9000001a4f204138000000b522077e4000000e8ae0f2d0000000ce3c029ed000000b9e713e5300000253280b5c8000004732805a67000000429d16ec2000002601c16de90000016f750368800000051550b3cb000000ca0609436000000d447045010000007970143c100000172e30e28800000159a6044340000005e690d397000002d647144f5000002da9205c9f00000075dc06863000001762015bcc000001affd025b100000082fc0fe8000000277e60d14400000130dc06ac9000000888f106ea000003d83d31564000002ba1106c62000000afd10cb5b000001cd5f10646000000bcc50556c0000011a192380c00000193710a2d0000002b5420f0790000006a2b128cd000001312d0efe6000001d31e02fa30000004c100744200000132630b017000000c8f104087000000738022918000000d251096fa0000071eca0475100000047a90ed9700000221940ddf6000003047605005000000889f05b08000000f9c9497d4000000cc6102a6b000000946b175a80000032d55092920000014e6a069cd00000073852a792000001be9f14b850000045c9d04edd0000008e5606ae6000000f5980ba960000009f1e0268c000000c5150e251000002189507107000004b84f07c1a000000613e299000000019eb60f27100000193da037cc0000005a0006f61000000da800a2b100000151fa06a060000013a8d147a7000000e9ec09ca8000005463106b830000006fc7078b9000003a4a00d66f00000292bb04f3b00000060450688300000142360ee5f000000d7fe033ae00000070fc, 0xb356404bc90000004c560e3890000022ca10ba6f00000334d204a0c0000006cbe0634f000000f97226d34000000e39002a820000008c28125d0000003ad90099be0000015ed005a290000005ce925a0700000202fb128450000055d8405183000000aa6405f65000000dd3d0dbfd0000009e6302493000000a6be0dac3000001efc706d04000005bb2c07c1500000051ca2bac6000001b1940ed9d0000014edd02fa6000000590609173000000c5000996e00000110ac06e320000011354149ad000000cf420a1db0000062fff053aa00000063520742200000462ca0c4120000027c9503bf700000077830652c0000012c860d419000000d53a04102000000646a0f099000001610c190de00000196de0403b0000005b462de7e000002306f1301400000148c1030250000008d7206496000000c3ca0ba05000000e169028a3000000b86b106860000016cd909e10000003882606b1d000000558f138e4000001d0f912ac8000001c46a02a340000004fb3096dd0000017ebc0975e000000c11f02b3c000000c83c1a7d8000002639807a420000024c2d06261000000785009bd000000547641290f000002fd540cf47000000c60e074c20000010ada13eb700000100e802bc4000000cbad0f6ab0000014fe9079de000001715405c9b0000009c3e0e5110000023dfa240a9000002363a03e4800000094790a835000000ffdc0e7b1000000cae302b34000001541b166e9000001e6b70a3b60000029a3308e09000000445318ca600000184af10428000001f1b9034300000004bff06c090000021ee207a4600000120fc031e00000006cc21cb87000000d939070b9000003361f04cfe0000004af2118b2000001b8700ca30000007a5bc050760000004e010564c00000174241ade000000157d702646000000719d0b1d70000021b3b0832c0000017ef00962b000000587c30f88000001766518a750000020259051570000010bb309405000000e9090e258000000f96e02266000000cdfb11ac70000033a39081b8000003394c0890b00000045621daae00000188400c9a80000017db0033b1000000564c072420000010aae0d0c60000020db002e74000000ec5923ad30000012fd60914f000003c658072d000000045960d21e000002ae17153e60000024c000590d00000090b205889000000f9250f258000000c9d202d5e00000077af13167000000eb950e46b0000019ac503ef400000051001e8110000029c94178080000015d7002ebe0000009ddc0d57f000000fc5f0bf86000000ea4402eab0000017b151d33e0000014ce309206000008a524066ec000000419d4ff0400000177930da19000001d62a02bdf00000061ed123d300000174f208c22000000bd5702d19000000a89a10e1f000000ebd109309000002436d03ea000000094f40e7530000055717229cb000002006c0a84f000000d2ad063db00000177b212a29000001603c0299900000088d50c9fc00000211d60dd1d0000016f4a068bb0000004d890f259000001d9f726620000004b7d00434a00000067f306e58000001338a0d22a00000095ff0305800000103391af2f00000164a7097c800000236bf147540000006ad40fcdf00000180500aa3c0000018da9030ae00000055290c8cd0000012a14086eb0000015dc3030110000006f4f2645d000000f63c0a27e000004b4220893200000056470ea3f000003053711ce600000352440424d00000055cb050d100000113dd120bd000000fb6902825000000c4ea0e08000000166ca0a077000001774305a48000000551e27436000001f7e81e850000001860c0439c0000007a8d07da100000159610a180000000875503a96000001060d115be00000255cf07b16000001fa860633f00000073fd1a96e000001f6fd24fcd0000017b6702a670000004361072dd000000f9e20978d00000232cf03b7d000000da5c22645000000f1d50a44c00000b5c360500600000099a30a52f0000059a3d13e8e0000024f310736b0000009413060c20000012a0e0e396000000e642049fa0000006c510dbc90000010ea70dd37000001293d040450000005380508c90000020e5713df100000177ec0377b000000f1560792c000000dd6414d29000000f82903c210000009bc9153bc000002f8db08ece000002ed56063fe0000004dde1957f000001edbc104f200000208b5035c300000050bc09f93000000dc1609197000000c9ef03c0d00000076ca1e9c700000166c20ce3f000001d32803a0e00000096600eda30000036326129e6000002abb8077a30000008a860a360000000f8c10fcc4000000c995027a300000078c90f6c10000019a830cd55000000ee4e069260000004eba153e4000002b337266e700000230730590d0000009fc608ca3000001d5560eb50000000b7220514c00000127aa1a1c90000015c2608f710000024b7311ca90000006a2f11468000001d31a12adf000001bd4202f45000000475a0bc930000012fe109d2d000000c367034f500000081ea41b2c0000011f6b0be6f000005bb2803fdb00000050c316e880000031aac0d6d70000044cfd0568b000000831d07e41000000ef4e1cb8b000000ebae0297a00000074310d494000001cb650cd12000001746b064d60000004acf1bc4d0000019ba013593000002366c062020000008bb8071c5000001327e08e9900000098280246e000000ad1e1539a0000030b010900f00000221fe0f12a00000046cc436e3000001dcca0e6d0000001b9de0438100000068e507465000000e2b60754d0000015a00092aa000000e3e911644000000da730a1c9000002df5405435000000b5b0084e30000030a390f604000002ac1604bcb0000006d2f0647e0000013a22108f0000000c75a02f3800000060bb0e6800000013a590d1a30000034bce04cc30000004b91279970000037b31288ab000001802503a5c000000bd5d06e30000000dff10d16c000000f35603410000000d9ad0ea8d000001eb220b63c0000035bcf07828000000487b10b54000001ea640ebc1000001971f02e2e0000007388132b10000014bb109d22000000c1d50413000000132b613cc700000156960d7e1000001b6b304aa60000005f6e0cff90000088d5b18934000002d7c516e66000000fd680c5e2000001aa5c24f7700000190bd0232500000081370e8c400000246750847b00000177be042c6000000645c0bdd9, 0x6cd406dee000001658f0cf92000000d38c02cab00000064630d32c00000197f60c09e000001f9a705e1600000049552538b000002d7101913c00000188c003dd4000000b18408381000000cf3f0e7d8000000c604033c6000000f5e50f1d6000002459409ce9000003bab306668000000466211511000001f15e0df94000001b224035d000000065b910723000001d34f0a2a6000000d45a0380600000108aa17642000001447e0a201000001f63d045500000007fe20abbc00000a8a6c13b0f000002ff5b0ce7e00000185890ac57000001c6b41c50b00000241560210300000084980e1c10000028218088f6000001cbed040de0000005fbd0b75b0000030f811c94b00000427e403ec2000000780707153000001215e0b315000000943c02797000001c50418b2c00000196670b04a00000287fd0a26c0000004fbc10e77000001f34f115aa00000183bb023e2000000454507940000002394f09fdf000000bc8002f070000006bc11b1c1000001546708480000001d769042ac0000005e620b0380000027ee70e3d100000485aa040230000004b5805653000000d1f015b6c000001298102e2a00000077761526c000001616307f7600000143e90982f000000882f1c639000001f6b528b7100000200b90449e0000006c05080f400000123a90950a00000084400347d000000e6ec0c7fb000004eff7088bb00000380410bc7a0000005c8f2154f0000019d100caa1000001d3cc0351f00000049eb088ec000001361a09e4a00000222e20468b00000097621c1530000011b330a2d10000029fdc047d400000042c10a0070000023975131b30000033cf6052f6000000891105f49000000f78b0f925000000a460036ef000000a00e0b425000000ea8319e5400000131d9048c30000004bd116b3c000004f18d1b992000001622603195000000d86909e82000000ee4a0f139000000c16e030b30000012e351700e0000015a00099ea00000445390ac09000000415423ab0000001c44010bfb0000016d160334900000073610cf7500000127540bf41000000be8b02597000000be401775c0000012e1009c9f000001a1eb054a3000000dff00a392000002c7322baaf000001eea205cdd00000075bf05f2300000120210b4ba000000ec1502674000000796f0b7060000014bf60fb2b000000d06f0653d000000641414286000001b2ca191710000037a540536b0000006eeb09e25000001f6520accc000000cbcf02fd4000000ecca21b6500000183d40bd8d0000024d77080ce00000089b8136230000013c5f0f55a0000015f6102fc9000000574a0dd750000021e48087fb000001f62502b7d00000073ad2fb50000001284f08ced00000416980759c000000548e0bf5800000249290e33300000580f10478c00000057db04e85000000e55914082000000de9303ffe000000ff3b0c514000001635a083cf000001b5cf0974e0000004ed82221700000199201b136000001ecb705353000000a2d90da9500000149260bfea000000a5370290f000000abbd1854b000002408c06e330000024c3d06edf0000006e5d3cc0e000001d019159380000015b3f029930000004a110bbe3000000e84d0761e00000169d5048a9000000dbe51cf5e0000012e320870900000582ec0489700000062730809300000296361516000000252e405da600000085ea05cce000000e31a0d2470000014c5105142000000969f11ba600000124200a9550000016b7306cb20000005eb31d2cd00000226d417cb6000001dcef03fe7000000d3800690b000001103d0f108000000fc8e0335d0000009fd3124f4000001c4180df8b0000045e4a054650000004cc518033000002a77d10972000001bd03037d20000004bbb0a36e000000e00f079cf000000e9e303e550000009fd01539e000000efff0c910000001d5a303c0a00000089ce12dda0000038da01798c000003ae9006ae30000008aae064d100000102c213fce000000e7dd0270d00000073860db5e000001936208e250000011d7106e9b000000622c1fa3f0000021ac528066000002c2be04d03000000c6900c99f0000012aa510edc000000a59c0358e000000ebb912844000001ea480b23e000001e8871e520000000b49e11d4c00000209eb13af60000050e4203ad200000047ef0ae8a00000156d908022000000d139032d10000007a953c6a8000000def108d870000031fd704d7300000043aa0bf2700000284660fd6b000004873903d580000005bf105276000000e79a24a32000000ae1b03a37000000e8a70c7bc0000020f410bcdc0000017cd2072710000004aac15c940000017e7114a710000029e3e03c370000009e430645f00000133e5087a900000093a40262d00000093f20cde70000035a1b08e38000002f3880a841000000442b2a705000001967c0c4e7000001bd82083990000006f6b0df250000011aef082a80000014e47049f8000000de4a1c5a6000000d57809a90000005013b042c50000005ad5082b600000347d01235200000231a203ed60000008ac505b6400000167eb1038f000000e3fe02c5400000063800e6ab00000159fb0c3e10000022be805ed6000000562149407000002c32219b7100000195fa02f070000008fff08d57000000d2e40b20e000000c8cc0293d0000012c0013684000002c7b309d390000030bb605c9f00000054761274f000001525710eb1000001a59002cd800000069f30946b0000011a960bc380000010c9e03dcb0000011b42202c1000001f7b80b14b000001bfe8045a50000005dba0c2150000042e3e1659e00000565d706516000000878c0731d000000ebf614c2d0000013dff0251e000000cc410cd210000017831070960000012add043bb0000007e760c0f4000001f0411956d0000021d23041c8000000c22a0f11e000001466e160a80000009e2b04c27000001b8a8185b0000001820010183000001ec3009d700000005ae3183010000020ebb0aa56000001ee0b02a73000000624f07028000001692107553000001131f027f80000007be81af38000000ee6208b420000034afa052c900000051d40baac00000269660f94a00000478c004f6e000000682a058d1000001282c12b7a00000104280363700000087550e172000001476d079d4000001c2300af8f00000057742f1c00000016e072089f000001d546035ba00000085130789000000, 0xd6070cdc3000001b84206f78000001349d048ce00000066460e29e00000273cd17003000002102704267000000ce650d7240000016bc7131d10000008bf403d89000002682616438000001ae5d0d3eb0000020aaf08b30000000595616ace000001f4ef0c475000001e51d022da000000667b06bf0000001655c0946c0000011e3802bba00000087bf1c462000001404007bf7000002ad0d04b5900000062380bc4f00000214e7101ca000004ee2b06573000000689807a20000001126310819000001434702fa2000000c8260cfc50000014c2008854000001c5f60ab10000000689925b5000000161171e9e400000220900393300000090ce06b53000000e66c0c6c80000009ab302607000000c0790bbd00000025cc1072710000041eb606b14000000540528a690000017df5139b1000001a94b02b9000000060a306af600000158d60f1d8000001b49203904000000fa651919d00000155ba0daad000002db58054b20000005ea10ca5a000002900d17339000001f125063650000006d1f0732100000101230e5d1000000cd5402d2a00000072f410ac50000010b3a0f5830000026d5b03f0b00000041a11de05000005de711125c000001a2d702eaf000000e8a40b0f0000000e49011d28000000ab4302baa0000010ef51568300000164bb0857a000007149407dfe0000004fd32b77a000001656d0e03c000001a9d702a870000008cc41089100000192d20da060000013d0802758000000c338167d0000000e8ab08bed000001cceb0473600000087560df65000004bdda18646000001f7ec0640900000090bd0a9140000012efb0e2f5000000cfc9021f30000006c5b1105200000166eb0d0c9000000e2d404fab0000004f7e1ad60000001e44936957000002e9c106ea00000007e590add100000103cf0dff7000000ca03035e4000001377524339000001bae70d475000001b3cf08705000000609a1536c00000131220c596000001511f036350000004c4d0b2380000021c01085dd000001a3ca02b7f0000008dd31a8aa000000e2b3083a7000006f150058dc00000061c60bd5f000002035912874000003507a039bb0000004e9904f3b00000115e90f4bd000000cda8037f8000000f3160d7910000015f8e08857000001835408f1d0000004f6543af900000227f61fad2000001f7f8052b9000000800c099ee000000f99f0a86e000000afcd02d66000000ca910c7e00000020da90916f00000373e7059370000004c401895600000187db110a30000019fc70324d00000051490813000000111c10e4b5000000fd2304c9d0000009f251666f0000015f3c0a04e000005c11604d18000000624508ae6000003c7e7181df000002e8780593f000000900c069e40000013b360b8c2000000f6bd03733000000863d1144000000130f10b6010000017631051f7000000835f3c42d00000299371850f000001718b0416b000000d4e80837a000000e9f411097000000f59202d430000009e5e167e500000312e80e02b000004ad2b05cba000000477517fa60000026f71123c10000015fc2032ad0000004d960b07100000124a0079c2000000f1b20584b00000085fe15188000001057a0c7770000017c57037f00000006b8711a440000029fc3195d500000352b70630e000000816d06e87000001078414499000001028b0272c0000007cce0f25b0000019d70104a5000000e06e093a80000005a711185e000001f45e5e2640000027aed0d970000000fce914248000001d91d1664f000000c6970355a000000ff45251eb000001fe9e0a17600000363750fcd9000000626a169b800000167f3116b40000023677026a800000059400693700000139e50bde7000000db9a034a90000007f2d2864300000103fe07508000006986e042a300000047270b4cd0000026c2a1189c00000337bc03c470000005333049d2000000ccaf2c18d000000fdcd0339e000000711d105250000039ed00ad050000010736054720000005ae517710000001a94e13de2000003734b04c800000008b1505bba0000010ed9082da000000a67202a44000000f67e0c5b0000001dab5084f7000003b1210a8ac00000055ec2624b000001d1940fc6c000001d3e3040650000006ac506a5900000105a60a8890000010a3007cf500000186071141f000000fdfc0a0ba00000424b6043b60000008c3507459000003eb580f2b1000003520203de60000006076071c40000019fe30d870000000ccee04cd500000088f80c4270000013f6c12e7e000001984c0408b0000004eac24843000001e78b146a6000001996703102000000b2ec07c3d000000be530c63f0000011a0102bf4000000f1d41130c000001f5a40b7b60000030a4d05fd60000003d8614860000002b1cc10310000002af590295500000041f10c9fc0000013ee90a893000000c28e036ef000000bc5514c18000001684907e92000003d606054040000005e870cae3000006e6c31337600000499b90760d000000868e08cf8000000e95e0fc4b0000011f0002abc000000942d0f86d0000016b0907ce3000000f25905927000000703e1062b00000207551fbc9000002df2c04d67000000b28a0816b00000103aa0e110000000ba63036aa000001657b18a89000002043e0a6a1000001fa100838f0000006381110b40000017a84123560000016bff028260000004788074c7000002783f07c54000001a01e025bd0000008d7828722000000eeed081070000035f2c081d4000000696d0d494000001a8d90d5710000062215058540000004bbb0526a00000140e01defa00000115ea026020000006dea0f8b3000001e03809dd9000001c06407c0e00000056492cb40000001588f1d4d00000021c4a04d7300000090e607f41000000fb3b0c10a000000b8840300b000000e5aa0e2a1000002a904075a5000002eea90a76b00000057c41b34500000187b00bcd80000014fa703b220000006914095ef000001617b1191d000002b5c803449000000c7a2303690000018c640833c0000033c80071ec0000003ed90a6d200000366a91150000000321d406c5b000000c4dd058480000011fca0d764000000e76a032ab0000005f16113cc00000103630c98300000164c2045220000004dbd1d6970000030e27158a500000185f303a1e000000a73009138000000f5b60b6b5000000d028030ba00000122a0105f60000018c9f⟩,
  ⟨0x7bcb05274000000e73415942000000a4bb03a22000000d4cb10062000001ca2e0dc46000001f57605fe00000005d8318bad000001e6ca141cb0000025a3f0443f00000080d8073e8000002149109da60000009f4202812000000a2960d14c00000550610b40d00000368ba08c860000004d9333f59000001cf7a0f856000001b58703c4900000066600b936000000e47d07f88000000f9ea0551f000000f92b12671000000f9d60a403000006afe0041990000005c2b07cdf00000351b2114af00000220410694f000000a87c0819f0000017eab14ec3000000c13202d5a00000089430ce760000013eca12c470000024e1f049e7000000557536dc500000371b811cc5000001984b03234000000aa8a08d6f000000d4c70fa04000000c38a02b0e0000017d850fffe000001d0fa080b5000002fd2906d6800000047561a13300000171350d9400000017e460254700000075ae0a38a0000010b8f0ae8f000000c05f03f2f000000db601cb120000018c360d52f00000296f104fab00000073f60fbe0000003bc3a15bfe000005772307a720000008f4507ac9000000f538145b6000001879d02c730000009d9c0d984000002748c07a2500000121db053140000005d130ce5c000002b3d51adee000002580e05057000000957a0b4740000011bcf0e04a000000ac230324c00000263e91bc31000001d81110d6f000002268b0a36600000072961c644000002375c0d1b2000002cb6b02e1d000000822407f820000019f4e08b8c000001414702a5c00000092d81d8d7000000fbff08100000002d1e0043e80000004f0d09e0e00000207680f786000005a9cb05ed10000005ea405f57000000f3f110f28000000f3bb03b6f0000007f0a16a340000015492097fe0000016beb0e0220000005685298d3000001640a324ad0000021ee0034a3000000811607141000000f3fd0ba30000000a08303ee5000000a2b30c80c0000029174070b4000003f8df0751900000087ba1b52e00000181b91549d0000017eba02640000000490807d1100000108c50e04f00000324bf03548000000b34a2536100000119e1083bb000002a0f90576700000041560a197000002992d1419b000001dbea0539800000087f4066af0000014e600f752000000b4780327c0000009ab10ea950000011fe814817000002165c036cf00000042b31e7e9000002c49312f8a000001836002d78000000c9860a648000001178714a16000000b78402a350000015af51aeee0000015a9e082140000074b770907800000045d01e2f20000017b500f7fa000001acfd0406400000092161d4c2000001fa3d0f3f400000158d702381000000d2aa1d1ec000000f468096d8000001ff2c03ee70000006b9b0f471000004e66b1ae7300000258b40537200000069fb07f8000000109bf0e726000000e679022300000007b190cbeb00000155a20ab7b000000e33c07851000000528a112c700000217af232d7000002e8b7054840000006a9a08121000000f5670f198000000a74c02a9a0000018495226a6000001d37b0ae1d000001fd5c0f1150000004c5e13c49000001414b0b7170000019dc002896000000473e0a2ff000001b1ef07be100000130e902e22000000ae0021f8b000000df6007a230000057bcd057ac0000005d400a7d6000002b90d0de4600000458070381d0000006d4705239000000f26f0ef07000000d92103ce9000000d1de0cbfc00000160a0091c500000147630765e0000004e3c4b9a900000255af1b4fd000001acbd07a820000009a210d1c6000000f9bb0df0300000096ad02789000000b4820d01a00000213cb07ad900000304a10788000000058bd1e4820000021e7c1158000000134ec0360300000055ef07439000001193f09fca000000f98c05fd3000000b90d19dff00000141a909edb000004b845049f70000005a7308d98000003abe12091700000474860515400000070b405f8700000148fc0b8e7000000dcce03e800000006efc14f700000012f1c0bb9700000144d403d6600000055b0457a40000024dba14c79000001bfee037f4000000d95307db1000000bedd0ec1b000000cca002953000000c34713aa6000002a2510b03c0000052da106c3800000055dc1606f0000026afa1cb1b00000179d603a2c0000004818094c2000000d98f0821e000000c8c3048c50000008d16176cf000001a3f50acad0000019ac203a200000006fcb0d2e4000002e03717ed6000003bd8a05ae0000000801d06406000000f6ff19309000001c0c6024c20000009e950eb8c000001f34b0c1b10000011acf05a28000000697a10ebc000002e39344c56000002c0e7063a7000000b1820d6ea0000016ff50e812000000cbfc049d2000000f63c1f504000001bc480b5960000027d3a1277a0000007864137d800000167ba0dc0c0000028f680329f00000044b507cf70000018e290ac0d000000ba33049850000006a8622089000000ed2008daf00000a4b0904943000000470a139c400000255cb0e23e0000039bef06bc400000080fa07327000000e1813874a000000d56d02aa30000009d2e12d9d000002f33a09f6800000169df0707c000000750b1d02600000206251309d0000038a0404a36000000d93b05e2c000000e9980b69b000000aba702906000000c4780d1df000001d17a0777a000003b577077f30000004b9527823000001b0fc13c3600000164da0376b0000005267082fd000000fa85096af00000104b3066d00000012c4b177a7000001077d0ad7b000004a7f204e4e0000006a8f091c10000038fee0c611000002a04f03abc000000689805b2e0000013ab911c16000000cece031f200000089260ce23000001d73614cce0000018a6b03d80000000467e3496b00000213cc14d2700000179f30326e000000837306fad000000bd300f199000000e8b902ac5000000c19c12feb0000017ae40b574000003e84e069eb0000005e0e119ba000002264c0e09f00000262fc02da800000053ee0add1000001206708fad000000de9a029d2000000b46a18e0f000001929d07e920000029f4f069050000006aba0a451000006dccf1884d000002d4e80a35b000000d2da08aac00000165931459a0000015e5d03460000000993f1236a000001c7ee0974d0000019c950654f000000a27c129180000027ab537c350000025c2803e6f000000b8090a95d0000010bb10c8bc, 0xd7df0000018d5c15d420000018f0203a8c0000004f9635230000001ef5011f02000001960d03a200000009ed906372000000bf220ca3b0000011ffc02987000000b75d1147600000170540bac1000003f73b066c9000000464a136e7000002aaee0e678000002651602af500000048b60a85100000141390ad5e000000e6a3028ea000000b82c236cd000001a6b30840c00000244ed0553400000064c409a6c000004b90d133db000002caeb0a774000000bc9706de90000012c5610efb00000139350406a00000095bc0cb530000016f87099210000018fd6049ab000000b6490cbd2000002729f22520000002bb60043c0000000944b09f250000010c2d0db0c0000009843030730000016c3219d240000019d8b0b527000003aee30abb300000047431302c000001e1570ecee000001c2d903207000000531607a1c000001ec8b076d100000122a9031ac000000761715dd7000000d9ee080b600000581ce0641a00000049c30dbcb00000209c50e801000009e317044480000004bd10504e00000119811ac6900000110f90220600000064fd0d427000001a4580858f0000018a080946600000055552574100000180b61c31100000220b206f180000009ceb08b96000000f901102f6000000dae7028b5000000a71812831000002bf9f087af0000040a7908e0d0000004ee42279b0000016c920d30e00000184cb034bf000000507405fbc00000158900c17c0000021bb802da8000000c47d27aee00000148df08ad7000002e2cb06d0600000043f20c5ae000001f9d1108870000021ca905bee000000892005358000000e4180fa50000000d1df02e6200000085aa0f777000000ddbe11147000001ef68039d70000004d281b3830000031fb01967300000177ea02e25000000ceae0b62100000122360cad900000120c002f720000022c9213d4500000157fa080b3000008b5d305a9a0000003b503f92e000001a3140d2c80000019b43027390000005c8412a77000001282c086f4000000c392033dc0000008dfa0f920000001016a085a200000258aa03fc9000000889f1149200000473d11f5c2000001fcf10b5e6000000b16a06793000001262b151fc000000fb480232100000083390cc6f0000021d0d0fd7500000101470847c000000530e0e6e2000001a81a39462000003f724039290000006fff0749f00000130a30e3ab0000009dc40300000000116a4188b70000016333091df000001f6a20e9050000005ba713af3000001b8830c695000001ed1002bee00000052420d1290000014ae708b07000001361303266000000618c3022c000000dc4c0b40d000003f9c4082020000004d10119870000030cb80ed4a0000039b0703adb0000005c80050b0000001128611676000001165102b4f0000009f1c0d4b600000175b3094ad000001859d05a070000005c8622245000001d0a41b378000001933e047d30000006d4b08ed8000001a3370a1320000008c6d03b57000000c55b12d920000022357076160000023f4806f2600000074251fd4d000001acef23279000001661602dc9000000551c07843000001252309938000001bbee0365e000000eef0324b400000100d608a56000008a6f0050c90000007ab30956a000004c84616e080000025c9806e79000000b0b905aed0000015dec0cd470000011ba204124000000834d0fcd500000154c110fad0000013b2903c390000005c3182aa600000250a815f3b0000016b4003dd9000001220b07881000000e4fb12f080000010d25047a7000000b0d816c4e000003331b08b72000002ce1805f7a0000004bd91bdd9000001d1820f48e000001670503174000000480e097a3000000d6e4077a6000000bfca032b60000006ee01c1bc00000179c90c358000001464e038ae000000923e0e757000003c9bd111420000026d5906ed5000000c29f082120000010c640e557000000dea3032b400000080820e1dd000001ab4d0cad7000001084306f7e000000478d14eab000002bfff232f4000002ad8905f5e000000b61609c9d000001d8f00f5de000000b0740416200000127f01fd320000015c830a4a20000020be00acac00000067341358500000225430fffa000002146a0299400000048440951200000174670ce31000000f6a4036fc0000008dc44cf420000010fa00c9b1000005f775054de0000004c33147320000045b150d4d70000050a05065aa0000006a3b07f8e000000cea218905000000eaa402d950000006da7123e0000001cbe00cf2b00000160cc073640000004be61ae7a0000014f0313b1a000002455a04d3d00000084bd06c0e000001295708e03000000a9a90298c0000008da50df33000002979708ed700000238ad11feb000000477b38b78000001f9cf0c8a40000014e1404efc00000061af076c8000000e3d7085fb0000019ee405b7e000000dc8d10cb7000000dd0c0b06d000002d72804d55000000a51308ffc000003f3a110ac3000002728a04241000000698a058440000012ad20f0ef000000d4e803a650000005c550d1a10000012c1a0ba190000024f34043f30000004fb92edda000002c6af1de370000015c6103a83000000be4e095b6000000c73f101d7000000d31702a5f0000011e8612d27000001dfc109a2e000002ff4006d72000000391913fcb00000272df0e943000001f75b02bd900000079910bf420000014f2d08922000000d18a03a27000000cc7916f8b000001310c0a19d00000221680452300000068cd0ea8b000007abaa12366000002fd210dd01000000d73c0b3d70000015e0019251000002389c023b20000007dea0f1db000002104109f02000001657b0450f0000006bc60b282000002812a20c7f00000349ad03e760000007528070fc0000016fdd0cfba0000008ea1026ca000001e2ed15957000001b3150c52000000235a10dcb4000000503511e2800000185311395c00000132d0023560000004734073d8000002133e09401000000cf4e027f00000006c181c432000001a1dd0863e000001daef03ab0000000634909ce600000203790bb0d0000048bce040670000004ad304a3800000100b31411a0000019972033810000007a280e4c4000001b5c00880900000152a00afda00000073a11958e000001d74121dac00000297e403e7300000072e1097610000012be90a534000000841c032f4000000cd8f0eb2b000004c3ce07a3e00000, 0x25a0a1c00c000003d7a103f0100000072c206f370000014a1a0b66a000000a3a40290a00000178c413d24000001a7a10a6fe000002a4a10ab12000000538b1266200000218891137300000147640250500000043d707c9a000003693907cf5000000c3990299500000077e018fd0000001663a09c0d0000023eb1041b90000006b4d0c97a000002345f0cf65000004f20804dfa000000451004b8e00000117361210400000160970280600000082920e79d0000019b86076ee00000142fc09c520000005b92221fe0000017fa02393b000002661a046ef0000006ea807dfa0000011afa0a807000000833b03813000000f3470c4b5000003619a077aa000003321b087a9000000829c1aa2700000179050e300000002717302fbc0000004fec0a00c000001314b0a7c40000017ccb05495000000b8a7214000000011d9309951000003519604c2200000042e309780000001e1e816a18000002cd6d04771000000851d061da000001181b0e001000000c86e03339000000ab280f8b00000011ca31aa31000001181904245000000404d18a840000064316153cd000001a88c02c3d000000cebf0a7b8000000c41112050000000b449036d90000013b401627700000162e50a953000005827f094fa0000003e101cf790000018ed90e48a000001747102ab80000005f010ba2300000128c50c6e2000000ca9303186000000c7c9129300000014f780945b000001ff0006182000000a57f0a95300000300ff1f8070000021f4a06409000000886306cf10000014f1d0c10f000000fa020260500000084890bfd400000134e90bb29000000d7be07156000000574f1815f000002190a19736000003fb7504c660000006cbc086d400000176540b401000000b01e02ff0000000e3f235adf00000179830a2c90000028615091ae0000006bfb123210000013c1f0d86e00000159480299c00000053e60cde1000001e264093030000018da302de40000006fcd2b49800000102e809ede00000427a805f1900000051120a914000002705d0bf180000046ff50509100000058b6060f8000000ef5f0fe86000000c78104c78000000df0e0abd0000001b19c07c510000014480099140000004f53213280000017f5b1acec000001faba0730c0000007f8e0bcd800000174150bc4b000000964102a53000000b396137ff000003127208159000002219a071c60000007354373fa000001b58417c3900000144ff02ced000000459608ad1000001129707bae000001455404daa000000eb342153c00000124490909700000469cf055b7000000537c08cbc0000020deb15e99000002dc6406df40000009d8a06477000000d6380edf10000017ecf041e700000097d814cca0000012c270a9300000013340051c000000057f51f15000000248b213b3f0000020f5a04111000000e86006a0500000110820f7fe000000c9fd03b7c000000af4011d2f00000201c60f1a100000413e40685d00000048331b82c0000041946110c5000002145d03d2f000000442a097c4000000d87208a3f000000d98a03e09000000c3a21510d000000f1de0df8b0000022f0d03d55000000b9451e92000000318001f0880000036be00589900000070cf05d25000000e18712134000000de8802c48000000790a0eaa70000014eb7090d900000103bc07bcb0000005fcb1697a000002112526d8e0000029a3206190000000d7a50bad600000162e4140dd00000099ee03826000000fc181283e000001d4030b3c8000001e78f1c325000000a148161b8000001a6981e482000003e6580387b0000005d3d0a1eb00000141a5088cb000000ce310398300000087af3f0e8000001010c07cc8000002a892047f60000004f620d306000002ad610bca600000338d90455500000069a005515000000d9611e5ac000000a29c03b090000010e250cf97000001d46c08d09000001f6c00680b0000004998195450000019a84130660000023ce30440200000096f406e1a000001348308641000000a4ff025200000008a3d0c7be0000035505092cd000003492708c5500000051583765b0000019e2f0c5f6000001acca052790000006f0d0b8bf000001549a088b700000165b50468400000116631ed15000000e4a30ae7100000485b003f3d0000006781084780000030c8f0f8e80000023ebb03f2e000000835305ecc000002358410378000000d173029c00000006a460e8990000015ab90f75400000221c00780900000048cf367ba0000034ce61dc3b000001b7c502e020000008f1f07552000000e2740b826000000a87102abf0000015df710023000002489107f270000040a3f064a50000004e8415de600000154c40dc8f000001aabd02a0f0000007cb80ae0100000121580b1ef000001042503cc70000015f232049b0000025a860af68000001a9be041300000006bb50abe8000005262d15d8b000008efa4067760000009b2207933000000e95e14b3d000001454b022aa000000b8fb0d804000001de190783800000114fb04f730000005d8b0dfec0000024c0316dd300000227a604b0f000000e6880b5040000013e530f99e0000008cfc04abe000001df7b14799000001c6f8116eb0000020c7c08419000000857f1abbe000001a54e0be84000001bb7702898000000595506576000001a098086f70000013f7402d0c000000647b1c40e000001072109c650000028bca04dd70000004eb60b81d0000029d30121c90000046546058ca0000006d5206c970000010ca511372000001076c02d1d0000009ca10c445000001607c079de0000019cd80aff700000058bd2bddd00000143ef23dfc000001d1a7048100000006fef0782200000124e20b74c000000879202fa6000000abff0de29000002763507174000005204b06b650000005526201ee00000159150fc6b0000020524027f50000005c4607ab800000117a610e4d000001711604d03000000b27219d2400000127ff0a225000002cea2062b400000040e20c4a3000001f67616633000001dd1c0642c000000895e0789d0000010ca60d95e000000b831028a3000000a7500edd80000010a1c1291800000232030397600000046801ef2200000456c310a3f0000018e2b02e37000000f7900d952000000f30a10b1e000000bc3502a19000000e82115e9000000160d808a0d000006507b0717f00000048021ee76000001776d0dc040000016a4f, 0x110360ddc200000093b802c60000000a0360e2ab0000026a8e06a9a000005b0dd066500000006840236c10000016f9c17d36000001cb460289400000060ca080bb0000018ad90ebe500000163c403831000000abdc18f1800000182640a781000002c4c805384000000557b0df2e000002407815dc900000237c4052bf0000007a48054fd00000125e60e6cd000000cfac027a700000084420fbaf0000011a84112d300000207af041e300000047da31306000004d5a11234200000176f002a4e000000ef290985f000001429f0ea96000000bada02f83000000fbcc13011000001870f08af6000005d13105d3f0000004bc02417e000001bcea0cb7e000001ca7802ce30000006c0312d49000001b1c90b7610000014bd3025e800000093ab12dd1000000e4ac07f3f000001e61d04a8b000000988c1148e00000466e51be590000020f7207359000000713d0a12e00000126000bfeb000000d2590210900000075aa0e59500000187210a51e000000dfb804f350000004a9a14f51000001efaf27c4900000316a906304000000bcaf08c3e000000f1a412dd2000000e83802e4c000001ff8d236b300000257d40a9f10000020e2209b84000000516f1189400000164340f5e300000171d702de80000004d9d0ad130000021a0a07acd00000170ef02afd000000847720347000000f756099150000062458058b900000052ff0d979000001fe2810357000003c33b03cfc00000059fd04e62000001442b1317a000000fd5f040ca00000139f80c7e6000001c03c0a381000001ed90085540000004d3a4d4800000034f812ab6f000001ca98062a2000000729909e51000000e69f0be2b00000090b20336d000000c4110cac6000002175b07fc9000002eb5e062b10000004dd8190df0000018535103d70000013dd60283600000042cd06b0e00000132d40d2cc00000124f90519a000000988b15adc000001391c095a50000072da1047b0000000713a093830000030120188fb00000336570659f00000089400627d0000017e070c27f000000c6f60398e0000008ee612938000000fa960cfbc000001c33704f190000007098354b50000026f8626e7a0000016e4603b46000000db67082f9000000f301100a4000000dbfa02a43000000afe614488000002479f0a5f4000003e84c04f0a0000004fbd13d75000002950111a5900000185a6036830000004acd0e797000000db0d07b45000000efe405c1f00000094ea15dc20000010ee60a6b800000171ad0337000000067e314a07000003022d18cb4000003031706a2b0000008ff0075d400000114bf10bbf000001434d01fbc0000008237118ff00000191f10bafd000000ef0b0720c0000005a381307700000215b9448370000031bb207821000000e09813d69000001e2b9126c3000000d66c03c0b00000124c71d5de0000019f160cd430000032dbe10d900000006e0b13bbe00000177ac0d93c000001b50d027bc00000052a0073b60000013e040e91f000000e46f03766000000686b289b0000000fa2108f28000005ba6b044230000004bf10bd040000021a041070d0000034f040401b0000005c39049bd000000e75b2a8e4000000e310035f800000079c313d16000002400208d9a0000011b2e056280000005a801af6c000001bb82133a9000002acae0478a000000a9e805cc7000000f1de0a988000000aacc02d32000000f90d0bc65000001e5dd07dbc000003051e0b2fc0000006a8b27a34000001c6360e39400000288d3034e200000051cc07980000001106d0d3420000010819084c4000001918d110f7000001165909afa000004a6ea045cc0000006cdc0834a000005a1710dc93000002bb0903fb60000005e5105a28000001afe70e73b000000cae704c7f0000007e0c0b6710000014da2132f200000176b70507d00000070be25fdc0000020ce412378000001665e030a2000000b41d07253000000ca0310f50000000c52c02e52000000d1df14201000001db110f3250000030f220661500000045d013adf000002623e0f590000001dc1d02721000000448b0e29500000146e3082d0000000e011030c3000000a58a16cf600000191f507d550000036d6404dea0000005f920b8f0000005a0c51412b0000042a84069a80000009082070ab000000ec52135f7000001035f030540000009cba131540000017b990750b000001217c0520100000063ee14989000002402818024000002bbc20406200000095d109050000001054a0f38b000000b7f4046e900000130711e6e1000001bb250aadf00000217ac081790000005a9a110980000017c861151e000001a43802d39000000488f06ad20000024bfd07df0000001443a025d6000000623c1d2db0000014a450777b0000036a0b0613500000059510da2e0000021fcc0c8f80000052c0604aaf000000517e04c3600000121ad168fc00000129e40286f0000006a4e0cfd90000024f6f0dde60000024c45086eb0000004c1425c7d0000015d9e26d8700000303ef0471400000099ab07846000000e91b0c0e3000000c31502b9200000102dc0e1070000028bb407d0f000003611c07f9400000049e01d5a4000001bc3c0e3f8000001b10d031cf000000736607197000001cd59105ae00000347b704070000000bb6430855000001b55f07a51000002dc7707b1c0000003fa60b932000002cd9c17961000003429c0951e0000009082053a30000010e5a0fccf000001061d0338400000070d211cfa000000fe6c0c0c4000001b5e203ed30000004b9817830000003033e11caa0000017f0f034430000009586097a7000000d8c20bdd8000000e46d03bf00000013de911aef0000019e3707f2a0000080d180613d0000003d5e2620f000002046d0dc840000016d4b02d43000000860d0cf0b00000133db0a95f000000e36402cb7000000d79d14845000000e305093d9000001ec3803d9e00000091581b740000003f04328580000001d2a60774a000000976d05f7100000104e80bef2000000e75f02c0700000086e10bd8f000001b1050ccd4000000f97306d6b0000004c720eead000001a14a2b81a000003da66044c00000006ea60721000000138260c5a7000000e49402ff6000001afee176200000020fb3088cb00000236990b1900000007eb2104ce00000148090d2fe00000197bb02fea00000048b9104f000000142a207f9e0000012405032f5, 0x97e0000008715f059680000003b8432d4b000001b40f0cd31000001da580360400000083b00c6970000012e540d776000000cc0302fb2000000c34113cf400000112c00a3fc0000026f2a049be00000099681221a000004a4642b2c8000001ea9d0857b00000082f40684c000000f6260da33000000c1cd02a2d00000071980fff0000001a16f0f1f9000000e12c0525f000000470b10f5e000001a2d827514000004fe2503f300000006b250756500000101620da17000000b4730299400000163311b961000001a9ff086d4000002764911d890000005ede125b300000125690c6cf0000015ea502b50000000448f0cdea0000016fba089df000001826a02e4d00000090c6219b9000000e9ea0b4c80000042d980af360000005b46113850000037b7a1d917000002ed5603ff30000006a29050c4000000f07e12ac900000100d702b67000000910c0b16d0000017dec0ab260000012c550551b000000538a401dc0000021d3a1ad500000019f7504c9a0000006c9406f07000000f4a708bd3000000928d03ed00000015b780cc77000001c73e08794000001f4fb0622a0000005ca422e6a0000019f28170f90000019f17029bc00000044d2085e60000010a2c097200000019a60039f4000000dd741ae75000000e2cd09a52000005bd3b048a400000068610856d000003ba5f129eb000002242107d59000000a48c077b100000162480e7aa00000141f703d6100000079440f3fc00000163a70b16d0000019c1303a3d0000004feb332a100000206b612c530000019d5b033750000017c1a07ebe000001086714174000000f57d0326d000000abbf17e37000002d99d086fb00000383eb08afd00000046311af96000002268e0fd8b00000173c802da400000075f009369000000c7a509b36000000c94103cbb0000007b221863b00000151c10f108000001427504622000000ab570d12c0000032075124fb0000030c1b06485000000977506e0c0000012a621091e000000e862026d40000008914109ca000001d4d60b656000001258e05c5600000045f81e9cc000003ed493244d00000400a1050a8000000ad0c090c5000001c2180d3c600000091630379f000000d66e186a30000017068091ce000002308b0a9eb0000005f6412b0600000179b40d46100000251750287e000000464e0b4fb00000147250b840000000f3f6031d400000070302e324000000c8930a19500000f369b03b490000007bde148620000024d1d0c323000003bdbf055c30000006bae06ce4000000d2ca16bbf000000c57b0292f0000007f410f1bf000001b4e2101660000019009068800000004449198e500000184cb190970000024991050a80000008d220924d0000012d5e08df1000000a6be02a280000009ee70d5d5000002b156078f40000028d010b17000000046fd47e9d000002239012040000001526904ad20000005e8e07eea000000fbbd07ea0000001116f0511800000168571048000000135b509188000002ee0104b3a000000725708b3e000002c9770e8eb000002b00303dc00000006e5707f970000010fac1267e000000c596046a800000075ca0e39d0000017af90b3ff0000017bf30557100000058a2222410000022b051e740000001b4ad03580000000a6a608602000000ea800e9e1000000c08102bb40000011a9f0e9990000027c8107b35000003d17a078390000004f071250f000001b17c0e9cc000001ac94027cf00000050350f6ca000001425b086f5000000e90b0457f0000009d6d140ba000001124211ad2000001bc16053480000006e4311b1a0000084c4619d6f000003c5400a0f1000000ec2e07131000001abee1709f0000016b04027de00000084f60d5f6000001eafe075f400000190f60485800000096b80bbee00000264e61b31c000002c90e03ca0000000b25d0727300000175390ea27000000ba7e026d7000002fffb18f2400000247670f13b0000023cfb0856200000050aa14aba0000018f2d0e1d60000014370023aa00000055e90aa6800000279d2080b6000000debb02ec100000072d121eca000000fd54084970000021af703ccf0000006d3f0ac1a0000028a950d769000004945c0471a0000005d4c04e13000000f6711748b0000012ce70348400000076960cf58000001d98708218000001d24a0a5570000004b8521d850000014cb11cc5a000002a71f044cd000000951b08983000001124e0bf82000000af8a0318500000113ce110da000004a34707b9800000322b5093ec00000044a93996d000001e15a11c8a0000021ef002de900000042fd06e7d000000f9ce0b66c0000019aa803a12000000b51f1da1e00000108140a2e7000003a33a04b3b0000003dce0a5530000020f31125d400000246890585f0000008b540581d000001550915c8b000000c16902f6c00000071120ac6d000001750b1301a0000013cd803d3800000043e914d2b000003d79d14373000001e44902d89000000dd5708e43000000be4614a02000000e14e02f82000000dcbd184e90000015932083cb000005ab7609d7500000048e72042a000001e4f10edd7000001636902c38000000580c0d96500000156a10a5bf00000125ad0252f000000adea12713000001147b0aa68000001fd9804a0d000000b9a90a1a9000003840f1d6a30000025410091ea0000008cbc06bec00000125b60cac00000012c420218400000081a70bee7000001490d0bc2c000000d90c0619f00000060c011578000001753b1e337000003018a060890000006ea60b9a600000176530c88d000000b12802e65000000d94419a06000001aad50a2d3000002946809d3d0000006bf6128c100000199d80c0ad000001575a02f05000000523e107d8000003ae540a8470000021dbb0268300000079a02c60b000000f8800aede000004778d063870000004e4f0ad2700000237a20bec0000006cf6e0505a00000054a604d20000000dba911233000000cb3804076000000a06c0a63a00000168f9082b100000137ed0937000000045e93227000000171871407d0000020b9603f330000006f5808df00000011cb209b3e0000008e5903969000000b27e150f8000001d0d709d260000020f3a0569f000000668424292000001f498120680000013f9802f790000004f7008745000000f37a095d10000010ba504f1600000176c22039a0000010fc407c130000049c0f061ed00000, 0x182b302ff300000055ea14f1e00000271ce099e600000258560299c00000068f13264a00000113ee08e90000005f2f30595c0000004a9f0bfc0000002022d0bbfc000005a44f0535d000000682a0596c000000ffd511c8c000000b2280386a000000a03d0abd50000016a65085ab000001578b0c1560000004a7c2740200000150d414879000001ef3f03c0e000000955d088c20000014e9b0ba97000000a03603258000000b83512e5e000001fdd107de70000022cf205b32000000653c3a8d30000019ce111f0d00000133d2032b90000004cfb07f26000000efda0823e0000012d870555d0000015a6e1a5da00000136c90856c00000464f704ed900000049550a0650000024c6f149ea000003f75204d570000006b9a05f18000000ecc110b8f000000f51003e6800000098c11aeac0000014e5a0b48300000114a5055e30000005a4720994000002278b149ff0000021da7034ad0000012c0205963000000e1a4151d5000000c4e903471000000a38319e93000001e5a50b5580000068e220648600000073b41a19c000002024310c3d0000016c3b043ce0000005ae30b5b200000112b9089e0000000e3cc0514f000000840b14b45000000e9811468c0000016d1e036cd00000098fc1efe0000003d7b226c95000002f3ae0531800000079660551a000000ef6d1099d0000011d1c036d10000008d560de2100000188bc0835e0000011f58075cf0000005719129fb0000024f0628c6f000002e41304a460000008aa608e7d000001449c0c0c1000000aa5c0349400000133a514413000001df6607fa500000220e51128d0000006fdf1514b000001a877111a3000003037704a3100000059a40ae4f0000014387094d4000000dacb0304100000099ea30115000000d4fd0a1b7000003a65104d72000000590d0ca1f0000024f300d38b00000272ae03ed60000005e6904aba000000e6f52196b000000a024033ad000000b36c0cff40000025d550842200000189c10718d0000005e2b1bea90000019fb7124e9000002e6a504d350000007a590587500000144ec087cf0000008fde027ae000000b4210d0cc000002ff990cf41000002ec16093ce0000003d07259ad000001e0870b4e90000017c0b0404c000000797d08354000000ef6a0a2cd000001457f0490b00000109e917ec6000000f73c098db0000043173045c800000091b80755700000328050ec8a000002516c03d55000000c70b067b2000002491811918000000fa1702ba000000062e50d1b0000001cffe11210000003784706a6500000048fd48fd200000457b812b58000002129402ef400000094e80abe7000000f3290d977000000987902daf000000fe8f11bd0000001dc0108d53000003dc1a05edf0000006261142370000017a250fd320000018de902bca0000005e83090de000000eb8e0901a000000ab86030b8000000d3301df890000015ad009c0300000215c904e9300000051dc0a06c00000490bb15ffb000004715c0780800000085170a964000000f9280f85b000000ff45030c2000000c3860fa1f000001596e079b8000001622e050640000005e6a0f539000001d9e72271d00000244870475c000000a4b809835000000e4c00f5a6000000955103716000001ebe5137c3000001c0890c8660000025c3b0ccce000000534c1d5eb000001ea3d0ef71000001bb4b029ea00000084ef06a42000001e9ad0a09100000138470233600000067ab1e47e0000010acc08a360000030c27057b500000056860b201000002d81b113b900000561a90455900000052b304af400000121f4172350000014647032940000008ad60f63b0000016b8f09f860000016a2912263000000554520b970000017afe3e507000002385803293000000709a07721000000e6a20a91e00000085e0027ab000000a25f0e727000003c2c806a3e0000071e14063a40000005cab218e600000179a41416e00000174860281a000000464b05fd2000000ecf20a5ba00000216ae038e4000000cb8c1b366000000f2240a8ae000003201d045140000005cf409ab40000020cba0fe56000001be44066680000008a5406272000000ef7e0db2b0000009e8003848000000726b10d95000000f3610f4bf000001ef70039ed00000047281675100000382e5142af000001760902bd900000145e60e709000001735b13dd0000000b98e030b200000108d21566e0000025dd306d5200000435cc067330000003f11225ca00000144240eb120000016e36041d600000073331ca69000001c65a0d99f000000eb4902707000000ed69146cb00000123db094c30000019d990400000000082e80bcba000006698c1dc57000002adad05bb3000000666c085b900000112190c89d000000d0f9023b70000007d240c839000001981e1050d000000d236061a3000000562e1505f000001a7c41f329000002bf7c071240000006de908deb000001057116493000000b9c603121000001a177383f9000001f7b10a42e00000234310cdc80000004e501aa3c00000163c90b122000001779f0270c0000004eb809927000001eb180935800000176bb02af6000000bead1cd0e000000f964082bf0000082be905c7f0000005a540a08500000218400aebe000005639c035a3000000542d04afb00000142ee10aba00000133f303e1b000000e8fb0a7b400000185cb08a0d000001f85a0747f00000051f03d4e0000001a91f1c802000001fc69048b9000000697b0993b000000fd390a5b2000000909002a97000000aa070e475000001f2fa0b03d000002413805c790000004da81dbec000001c59611d090000017d0a02a130000004e7c07ee10000010abe0a94c000001038906377000000a15d1257900000102750a5bd000003d28b041940000005750098b80000030c1d17a4f0000035b000541000000080b0071ac00000117b50c3c7000000fffa038ad0000008cfa2460f00000120e0092a50000011f6403b7f0000006a7b38c4b00000276a61618d0000021c3a04148000000d7130705e000000d3a60ee690000012f7602d43000000c7281152f000001bd0d0d010000003905205b3800000057751828c000003ef9b15e44000001c00c02f4f000000520d09e90000000da5b09873000000d7750654d000000901718c9400000112a10a91e000001b74803d2600000061790df3a000003db401ac06000005a176053990000007fda, 0x6cce0000009a5012ae200000120df089700000042a65047c5000000640507d6c000002f8641952a000002e92d0546b0000007279060d40000011fad0c01a000000dae10386700000095fc180240000012e4b091f5000001333f0484500000057aa4b9710000033cfc15978000002316c050ac000000db3c07bae000000c85e11a53000001132e02b2b0000009d9d19d86000001cc720af8a00000377db07e9d0000005a691b7c400000389f11ba6b00000173fc02a0a000000502b0b495000000d65708d73000000d2ad04ef30000008425156640000014b4509afb0000016e4103dc40000006712133ba00000353f11ab480000039b95056b8000000746905a40000000f03011b0d000001243b024a100000085a70b7ea000001c940149c40000011584071fa0000006cff0e9d4000002a47b41374000002437c05e6a000000ff3c0f8c0000001b23f11610000000af9c03cb40000012e2c1bf27000001e1df0871e00000288500af6600000093561492f0000018b8310107000001bf4d0403e000000549808c2a000001dd2a0c808000000ca0a04087000000685f3018e000001307d08474000007e09503e7900000046f10ecba000002763a0dc1c000004821804b0f0000005d7b062da000000eac51e93e000001119d02fff000000c35410e560000028a9b0a3dc0000016c0605ac30000006ce520bc000000194091118f0000029340040b9000000878f07873000000ed6508cd20000008b41029c7000000a0a00cc8b0000023a1908512000003406d0a8c30000005d7026bbe000001f90c0ef20000001c36d03e3500000063090a927000000e2520a94b00000126270af1e00000160d016b99000000fa1e09abe00000311d504898000000662e0812c00000550890d7c6000002c19b03bcb00000066bb057400000019ed00e399000000cc880376700000071da0c1f10000015edc0f8d3000001bfb403def00000048ab55350000001ecf412c2f00000163b903677000000d81109461000000e44413d640000014efd02aa1000000aba11268b000001979109f240000033b040703c0000004a1413a1500000215141072d000001cab9027bc0000004c1310c9400000131a3084d3000000ac1b02e42000000c9bd12c8600000124a90899a000003b16f06cb600000063d10a5f2000003f6391a729000004b7d407e1c000000b75206e940000011f65123160000013f780316c0000008cbe0daad000001aaf7095190000016b2a05c6400000088c80f0a8000001fce61a06b000002da08042e0000000a2e1090620000012b770ed9e000000cc3a0315400000153c318377000001c36d0bbf4000002661407e220000006b711d4a000000211ae0cb45000001e7ca02cb400000058e0092060000018ff3088500000018f9e02f360000006dae1781b0000013d37085c00000028a9f052be00000059bd0d4e40000024ea3133df00000af84b0443a00000053fe0578a000001f251281b5000001a009027140000007a170c2140000033f080aff30000025b4f0782d0000005d622daf70000017da51d700000003017b0558d0000008eff06173000000d0830e604000000b41c02944000000ab680eff3000002b5c907b2800000545d30a02b0000004bdc17ffb0000016eab0c4ec000001e8e9058650000006eed089a50000011b47105fc00000211ff03325000000c359241f30000012bf808b990000034aa1055820000004d2a0aa6e00000217721a0c30000028d6707820000000871205e2f000000f62c13f0c000000b0ca0343c000000692b173d2000000f3810e73500000123a2065370000003fef1a21500000288c01279b00000208d90281a00000092e807f7d000000fd070be8000000136f10337a000001444211f420000016a3b0903d000006ef95068060000003e9f2554700000170250bd860000019cee0394b000000761714004000001db730b1d9000000cfdf029a8000000a1300fc67000000ea3f08ec2000001e37f06cce000000a59e0f36e00000368b71b28100000234a00917e0000009a2506ad800000101620d101000000ddc9027470000007e590cb2e000001bf3e10ff6000000c6e806f5a0000006137110850000018ec036614000004f37003af20000007a700868300000140c60de79000000dd98031c30000012a0a1d19e00000185230995b0000031d640e7cd0000004d810ffca000001a4370a41c000001adb8027e000000054710c6420000014989083590000010c510412e00000091682aa93000000fc850811900000453f60602200000050250bfe2000002ac78113ab000002de5d04e5f000000631c0570f000000de9c12dc1000000dd9803444000000a86c0a1a60000016b5709d88000001551e054ac000000603541d5100000184461caea000001c2ad03ddf000000723006c6200000116dc0a1c80000007ecc03270000000c60413810000002231a07a23000002251d08bfb0000005b8d27f35000001ab9b2128b00000131ce02c7500000055d307a8300000134390b1c2000001c808034de000000a7fa2130e000001366409289000007d3050411300000069e40b6e9000003160d19605000002811a07569000000842507257000001157b0d2e00000014881045370000007d26114b40000015c151099800000133d8043de0000004e7b8230e00000226cd18069000001a678047f300000181710880e0000014d9522b140000011f6203030000000b8c823c78000002fa3908c28000002cf8805c4700000044fb26c4d00000222720e3d6000001b8bd03e330000004e930a1e7000000f66c08459000000d54703902000000701f159b50000013c220af4d0000015a87040f2000000f44e0db1e000003468415b3900000295790531c000000639b0885f000001013e0c9d9000000d8d402fba000000952e10377000001527d0b7bb000001100e0694800000043b014ae7000003f954365d00000025f4507070000000cc27081760000014bfd0d60c000000c6c1067fa0000014c6414f4f0000018ec808e63000001d9ba0c5090000005a2a1aa1c00000208ac0ee7f0000029efd02e950000004698098ba00000117c107b8f000000ca9302cbc0000006cf24bdd800000102fe0b144000005a0ad03b6200000050d7108a9000002aa0f0dc10000003aaab0805a00000078ff0857e000001200a22a23000000c782028fa00000074f30d7b3, 0xc2f50debc00000322a51146d0000021767058a600000070e50a0c1000000f6bc0cd8a000000c7420270600000080a71564100000146f50b32d000000e0b1066bf00000049b71444c000002d5d52a2f1000002381c0694300000097470aed50000012b540cd10000000ad790659c00000132861866d0000015837095a80000020f5b0cb46000000652120e5a000001ed7310cad000002b01f02e5f00000042550a23d00000105a107986000000df42029250000008183584ff000000dffc09d090000087677038510000004a8f0dbf20000026ae50d6bd000002cc3a05793000000909007a3100000117c7188b9000000dd9302bfc00000075d00d909000001f9ee0c03600000168f006da10000004d8219c6d000001739a11a58000002e4c404c890000008bbc0751b0000013a8607bb6000000875b02b02000000e2e30d1d900000205e10a1f500000313c5136ab00000047d94dccf00000318890e9e80000019ee7033a30000004b5706d29000000d53c08f99000001438104c3c000001181911c1c000000fdae0a407000003d20b0492f0000008d7b08f9d000003fbb10ecb9000002655503e800000007f180580f00000115c70c637000000e1b20331a0000006edb113410000012d270b8a100000227430366c00000064832382a000002fd771b3d300000160620339d0000009b7609b5c000000d6790d088000000a1b103393000000f3180e11b000001fb2b0e9fa000002fb6106e2000000041ed1412400000196ad0ef6d000001497502f7f000000558a0f7d00000024eee08f290000011eba0447a000000cc55151820000012cb40c33e000001a2df0491200000097a70afec0000074d2914ac8000003b9020a1e1000000a92a0963c00000113821c934000001bd9e02a3c00000088840c86b000001f264077d20000010f6b03dd60000006d0e0b62700000288b121d5400000320fe06ca2000000800c07c40000000f2240ee75000000af4e027d70000013a4117eb2000001915d107ec0000024db30a52a0000005be812471000001cc7d1329b000001bd7c02855000000731b089a8000002fb9f09789000000fb2002a7a00000076d12d02600000166990732e000002c2b603d2a00000073a60c4ee00000260b90baf7000005628204a140000004f4705eb4000000ed7f172550000012c7a027dc00000070000ba7e000002048f07f14000001a81a07b12000000627d195ef0000018a54234bc0000027af603ae60000008681076d30000012f610a774000000b11702c780000010af00c27a0000036c7d06f2c0000033e3c09fe500000056111ac50000001996c15ded000001e443043da0000004c8e074f600000125bb0aa2e0000014d7503a78000000a2ab1ab20000001648f0c30e000003aa340463800000058c30c78b000001ea0f165e3000002145e0415c00000073f604f9d00000109f10f2d5000000d7e102cb0000000aeed0ab46000000fc5b1287b0000012f5403c4d0000004af11092000000386f711fbf0000016e6b029bf000000b3420e48e000000ee7b0f450000000c32c040740000012e611729d0000015a090a7610000045628072b6000000443e26e46000001ac6a0ed6c00000157a2026460000006f730c22900000150070b1680000012f0d02cdb000000cb26139010000012f8309c64000002b2540590100000139c10d08d000002d979278040000028b52067a700000088ea07f6400000115590c2c2000000f1930207600000082390b77600000142a80b70c000000e7690892e0000005606143f0000001829019856000006028103d1b0000006b2609f2100000123c10b8070000009c5002b7b00000105052421e00000197dd0c16e000002098607df4000000635b119ea00000183bf0cbf20000015b6a02f7e0000004a9214d02000001be210964a00000170d8028d20000006eff2437500000107970822d0000098a1a08d26000000524d0ac5700000219c00c845000004d8a7056c7000000619c057d00000011d271830a00000109d10353c000000aa700c7c800000238b40913a0000012ee707ac30000004c7230fbe000001566e133730000020fa204abb000000905d08cf30000011d2209eea000000adb902e2a000000c91f0eaea000001c80b084b000000232a405a6400000089182b36a000001d77618f9800000133c902962000000473407ce5000000df1708843000001e12604f0500000112511a612000000ee2f08e18000003b779040ab00000052e809947000003005d169620000021a570729c000000ce1c056e4000000f6b10e47e000001526f06d3b000000c2de1dffb00000151650b2d0000001294704ed90000004bea1a41f000002f624141b80000022ee60329a000000e1f20681f000000e7ca14864000000c61c02b1e000000cbe017d8400000209a30ce960000062f7804f7e00000058c7204ad000002a9240fc2000000187b904a4400000050820ed550000010b8207ca3000000f8b1032e4000000a5a4163c6000000ddcc0f505000001af1a038920000008b3515156000002e9f91a554000003bb33046af00000077d305e15000001036d123c100000102ab0269c00000099a61020d000001a9d00958f000000fc200c424000000588d0f8be0000027419260ad000002b61504ca9000000c5070cf4700000150ce11a36000000b3fd0402f000000e2061189a000001aa560c076000003477b1aa77000000762712efe0000016c2f11002000002542102f5e0000005019099930000012f3f09f3300000105a003387000000928c23c23000000f45409d8f0000037ad70591500000054a10ea2800000234c90c47a000002a1bb0498a000000749905eea000000f00b1a043000000bdf00366a000000944f11eb1000001bc660a0c10000017d64074190000006af22108000000227b6139f1000001fee1043cf0000007a4106872000001b0e9096740000009cd3024de000000bb0a0dbd70000047d9a08154000003147f0845a000000461356534000001e8a70dab70000015baa044140000006da00a18d0000013b5a07a180000010fe40428a000000d75a12890000000f7f80a7430000051d6103d800000006f3107e060000034bbe15e740000025bca04683000000994a0779200000190b310027000000ae9802f220000006e200c9c00000019c2a14be80000036c30046aa00000049fb3ac9100000⟩,
  ⟨0x99241f743000000de1d09ec5000003d28409d8000000052b00d00c00000368d5137b2000003cda8053ca0000005fe30545c000000db5c12a83000000f0110293c0000009d360ef4b000001a31c0a70c0000012cb1055b20000004e6d37bdc0000018e3f1fa48000001a27604a3700000064900779d000000dcc60c3c0000000934f05697000000d77e0dda2000001ac4c08d900000020cfc05d1c0000006d3221acc000001a2da177f90000016d68028b40000004755093cb000001055b08fab000001ba1a0393e000000d4281ba16000000f20f08c2300000876dd04a520000007c880a1770000030ed411a010000023e8a0848f000000db7807ba3000001fac11141800000177d3039aa000000956910f280000018fa80c585000001fb2703f9200000046e52ca51000002e4b11435d00000174ca02ef6000001206207f80000000dc261a715000000caca037ba000000d7f122abc000002947209ef500000363e908e3e00000047a7285c7000001f1220ee300000017f470407300000060c70956e000000d386099ed000000d0380477600000081b9186d40000011e6c10dff00000150a704756000000abb90d8cd0000030b7714b7e000002e59a0787d0000006ca0096ba0000011cf813f73000000cd1002371000000849816881000001a3980a208000000fda90622700000045c1252e3000003a57e55fc1000002cafd04e1b00000091be08c3c000001b0470c9e4000000ab2504c27000000ef041e3720000014b620907e00000250760c19d000000700d1347200000194960c6d000000258df027840000003fe90c7400000015033099e30000013150032420000006e0f3bcd3000000e6b90997e000007c74804a7800000053d20f46e000002539e0cdae000003cc5104d68000000644605ce3000000edba1854d000000e12d028f10000006d090c975000001a7120c3b5000001345206af90000004a281864f00000181f415dd000000233af0595a0000007f670839e0000013bc30a7210000008bdf02df7000000c1ea0df060000029b85099ce00000277550d64d0000005e2836799000003366e0d470000001736d047db000000683d08703000000e932081220000010a81060f9000001284012975000000e9ae08744000003ca0703b9c000000826707d8800000338a90fcbe0000029f68040d40000007b46061b4000001358d10b19000000f65d03ce800000068490c96400000157330c84400000179ca0495a00000058c22d444000002adde1ee1a000001e8c803500000000a2ec07ca3000000dd8a0e57f000000b334034f5000001090e0dce2000002d22307aff000006728e0a104000000420f1487b000001fdc111c16000001a5f2026b400000052450df5f0000015b2a077ff000000c5f204047000000a19d1269300000146f70bcf1000001e4fc0420900000068170e4ec000007b30d14474000003514f0ca80000000b28b0829c000001241b13df800000181030232e00000086ed0cfbb0000019feb06eb7000001282d045f300000084c30baf90000020e6c1b91c000003817b04b800000009e6107e9a000001455d0f9970000009ddb02681000002115c1d9be00000270770d7a90000022ea508528000000551d139120000018a4e0ca8c00000134e0026e10000005ab30a28f00000220ef07b13000000dfe303aad0000006dba23e4e000001347b079a600000254d3046a800000083c20dc2800000243730bed3000003cf71058b4000000519b056e5000000fe0c18c7c000000fedc02dd900000083520bc3a0000024f3f07f4100000232170e0f2000000556e1bf3f000001955118b6d000002b8ab03b90000000c11806975000000ec300e70b000000ce49036ad0000011a1f0d6e2000006522d082970000039c9f092df0000004c7b27a7c000001aa15119930000021c4a02cdd0000004f410788d0000011dc609db9000001857303afd000000c99a1f3cd000001297c0d1a80000033f7104a5000000042a71094d00000221b51378b0000021094050b000000084f506028000001316918523000000a8c302dab00000084c50bd8a000001473614c9b000001219c03ec9000000499511f6a0000034b2515ff500000177f702bc9000001056b08eb3000000d62e0fc19000000c1590284d000000d6ed16b200000016b6a087630000046c5d0c4640000003c351c55a00000236820e84200000155fb0294c000000634a0eabb00000151890939b000000eaaf0260c000000af04157880000010e1a0ad4f000001f10c03e71000000b83b0a3be000003619c219f0000002a0ea077e9000000acfb088cb00000136e80c6310000014ca1026790000008c710d38e00000167770bee6000001051c059d9000000533f1019000000162dd18535000002de7e04f4700000069440990000000123e20bb5e000000a35a042de00000119b81a7c3000001fd080c165000002139908935000000599b176e900000159310f5af000001714302d0500000054411a1ab000002545409351000001d8ab029a30000006e3d50bfd0000012db607e45000005e33f051c3000000451009fec00000254d10d9df000004f7e7042e50000005a620509400000139ad0eb76000000c8100404f000000b2690b0b6000001b0ef08c4800000136350a8f90000004cba29c3e00000155ca15ad4000002206e03b0e0000008ffb0872c000001451c097a30000008a2d02eda000000bdca0f2db000001eb490a878000001f8af05d3600000073a53026c000001926611f6200000129c7030bd00000051d2079ef000000ea6d09658000001376204455000001083717911000001019f07d390000059d6a062790000004af30a61e0000023e2014330000002c90e04ec5000000713b065a9000000e2e70c773000000fe5704adf000000bc4715eac00000116300bf30000001265d04ad600000066f51f2ab000002becf13fc30000025ba20369d00000124aa05a1b000001199b179b6000000f871030710000009b492052a00000247640b7a40000040c66053640000005e3020b0000000204b0112870000020a040410c0000005512093bc0000010f8108e49000000f2550465f000000b590148c10000010c9212313000002143103eaf0000008dba18b150000063e3d29f540000039b9c0571e0000006fe00542b000000df11149a50000012f6a03802000000af860e29c00000167c5, 0x4fdb09b9100000267c714254000002fd24050090000006ea905126000000e4810ce43000001207904b7b000000b04214f9f00000115050e99d00000106b10463e00000064882b0fa0000023e1414a51000001c99303cfd000001c49a058a40000011aa614a50000000e482031cb0000009954199d30000025e0e0ad5700000586d6066b400000051701e965000001d80014af3000001c1aa0341e0000004d270bdf8000000df690a650000000cc690529c0000008e5c14502000000fab310799000001bbd3048d400000093171832d000003a5fc1c50f000002be8005f1d00000075b60557d000000ea8514c6000000127de039e8000000a0420c79500000187c9094dc00000104290b0e5000000504d149ca000002801b2673d000002d4d0049080000008cf90a2ea00000116290df39000000c3500332c000000ef091358b000001733c07bb4000002cb19122ae00000083da1876a000001d9f912fbd0000024d7a03e740000004e1f084c4000001486b090fe000000c0290325b00000088103e818000000ce7d0b297000003b69803fab00000059b10f6e600000268130d324000002dd7b03c6800000063ba053da000000d6cd1df75000000ab8503e54000000909c1155e000002fa33080e40000025b50093640000004a311b7a8000001501411269000003eb4f0500b0000007fe60689a0000017abb08c44000000983f02861000000a9980d0e7000002f2de098ac0000045f3909ad80000003f38253bf000001e7700bd7e0000013c3b0537d00000072ff0971f0000010ec309e7a000001047d04e0e000001420f1912e000000f2e8098210000067200043910000006fed06f0f000002d3c514a870000024436045e500000087e906930000001f36017f44000001070a028ef00000072460cdc7000001d2510e073000003032404a3c000000401a6014d000003a43d18158000001d2d003851000000944709c91000000f1360dab9000000a814036570000012334107cd0000023bad07d5a000003434d05fa0000000694011f8a0000017f92127a10000017313025ad0000005c2f08b7e000000f8dd09ba0000000c62b03cbb00000117681a4f60000017dd90a7f4000001b04604b6800000054500ac46000005542b1745f000003c09e0785a000000bc9108cb000000119bd101ac0000011aac03556000000c6660d57c000001663707cec000001923e04ab000000051800d2d700000267cd1f8630000020ade04707000000b83b0a50c00000104eb11645000000953903559000001c300132f300000171020d07c000001e2790945400000051f41774900000235fb112e8000002881902f44000000717c086fa0000018b180ceeb000001080702a7e000000815f232d1000000fce8083c0000002bd89075a000000064970c308000002b6fa0edaa000004b3e0047d0000000575204f2400000118c5116dd0000013e730331700000085e011eea0000018169084630000018c1a0da5e00000050381bf050000016aa1321620000025a6803e66000000738706c7400000109e30bd4f000000987c027d6000000a4910c8f6000004a7bc06f3f000007102a06360000000593c1e49b000001770312a52000001db84028d80000004c5105cf7000000f03d0ab7e000001dab703c4f000000d8b72287b000000fd520a5f10000037ec904a7a0000004b940a59e000001ed0b10a7c0000021250066a8000000789f064a3000001190e0f973000000bb58049b7000000713914d160000010c950e1e100000182480390700000044da185930000036b2113068000001901d0328800000116951162b000000fc64180cb000000aed302f90000001141f20ebd000001c52d06eaa000004271a05abc0000004216351650000013e900e0c400000162e503e21000000924c1627a00000184f50b92e00000123d1032a5000000b58d16080000000fcb60986a000001acf004340000000838009fac0000056d1b1845c000001f377054af0000006fe308ca8000000fc170c7ba000000d34802347000000666e0b04d0000018ac712d36000000c88a06056000000516f10ced00000214b01d38b0000034ab9059190000008be4077c20000011f7f0dfd0000000bb3d02e36000001b9a22f26c000002b8500c241000001cbf90be7e0000004cde1586c000001321f0c3f0000001930d02d63000000568c08f6d000001aade094df000001241c02b8e000000a7531e44100000101c1088b900000835d706b400000004f5b0a4f1000002d47d0bd440000047860039f700000060d504d530000012e3614b970000011182036b7000000f7c90c188000001664c0972e000001ee5905cb70000005ef93388b000001cad21e127000001bef5045d800000072770ba4d00000109e30bc380000008fac0297f000000ad730e56d000001fbcf09ece000002610e05c4700000044ec190550000029424124fc000001b18602fce00000040850786a0000010d7d0cc78000001063a07ce2000000ae9f12b95000000f4fd097eb000003fd8105d0d000000773108f990000043bab1db0c0000031fb60634700000068a307664000000f9110f4a5000000d873032f3000000791c1828700000104ed0b142000001255c03ef900000073da3417900000269b818fd8000002106c0467d000001017307026000000c63811da8000001894902d33000000d5cc122ba000001d7210d5e40000030cb3075210000004ea016e030000037172234cf000001893c02ba5000000497209ae6000000e2cd0757f0000010130044df00000093ae162fa00000131a00a7ad00000186bf034f60000005cd912b1200000330c5186c3000004cb39059e20000006fc30609b0000010b5211e8e0000015793026330000009cbb0bd7a000001b6f30ef890000014e93063340000005cce128500000021fb735abf000002799a067cd000000ed150b4c2000001afc90effc000000a0d20402d0000010e36182990000016fe1088f4000003c8e20bf96000000923815a7a00000199e10c99a0000019fd4030f800000059830933b00000196030c69e000000b76603fe0000000804127d7c0000012c3e0b0900000080167047e0000000468f0e69100000211b10da84000003e10c0528a00000061ec064200000012c3020a0e000000edf1038bc00000098cd0f986000002c4dd08d67000001363d07a7c00000084a217c18000001a3a411b15, 0x5857000000f81c1270e00000110b1022a600000090d50b9d9000001b8380dbce0000010bb60759800000062cf0e7cd0000028fb9371320000022e7a07124000000c5f5123c8000001671113c92000000a2e5047ff0000016ef91e9ca0000016fd30953600000349cb0b06800000074d914d05000001acf40eb32000001c4e7037210000004b1b08602000001e6d10ee21000000be60031330000006bf42f5090000011fd20a52600000ea0f303ff70000003f211049c00000275340b9b500000363e3043a90000006eda05627000000f7cf20791000000d7e7030720000009d3d0ea0d0000021f0109afc0000013ee805fc300000080c7239b9000001edfe13ccb0000028c9c03ad90000007c4607717000000f9dd09425000000864603200000000ab1a0ba7c000002974e087de0000031ead0e5c20000005aaf23b49000001b61b0f8b7000001b915032b1000000589d085990000011ded081110000010fa807c690000020840116b2000000d6a0098bc000003a9ea04a560000005ae408637000006f9fd0c69d000003259d03a7b0000005aa0055b80000015e120c9b4000000d56c0338300000065c60c6f30000012f0e105fb0000019e6e0416500000047204674b000001e992122e10000019e1503875000000c69a08c23000000be7915ca4000000e90502c79000000b29914c690000019afd0a601000003c1c3080ef0000005b1217ccb0000023fdd0e63500000194990280b00000047db0d1350000016b9407de8000000abad02e64000000c7d91350c00000129080802a00000257820705f00000066060ac11000003f07316c9f0000030bf309b0e000000aadf05f9b0000012e6c1462b00000118930318c0000007bde0effb000001b8a20a68400000115260533c00000075c611b1e000001c7a62122b000003902303b15000000b77e099bf00000127040f7cc000000b05e0373b000001356313feb00000188bd0b8de0000022a7c074a500000064ff1c13e000001ca9d0ccf8000001e2ea02e040000004a8307625000001b694081720000010b140271500000067d222402000001718a07f7600000283ab065a7000000628f1057700000242110fdf40000089d8c04a820000004e950526200000169b1247ca0000019de502a1c000000982e0c94e000002396a0887f0000024a3007b130000005798505880000017d581da66000002656905175000000b626072a5000000c3e90be4b000000e48303292000000b8ec0d675000002c024070f8000003d8d70b51600000051c118b0b000001a5220c46f0000020ad803e8600000075f80711400000173850ce5b000003352d042f8000000cecd2c0930000018637087f400000303200515300000045f40a203000002347d1a94b0000024965054fe0000008a6205bb40000010a9c0edc7000000c1a1035c400000072cc13e48000000fe810ea82000001521805b410000004a84164a200000355860fdbe0000018fd50320f000000a454097f5000000fff50b77a000000ef8f02e2f00000203d513b2900000167830800b000006599006be2000000401e2603500000167920e02d00000166ab029aa0000008d8317adf000001d3ef0aef9000000d4d1024be000000aefe107ac000000f02c09a5e0000025a8f04ed4000000a3f80f41a0000037e2e18b16000001e15c07074000000cab70688a0000013c780c4da000000fe49026a80000008aa90f46d0000027eee127ba00000101f106376000000582714864000001dde72ebd60000064c210409500000076b707a7600000126350bd0d0000009e2502d9000000170af1b598000001afb408c48000002fb880d18b00000068b914b2d0000013d5f0a56700000177850285400000045f70acc10000014d9408d0200000112610332c00000079ca2cb6e000001084208ecf0000053f3a06e700000004d000bcd700000358a81559100000339e704a8c00000068d9064a0000000eab4154e30000010c3402ea4000000a5e00adf3000001ce0e0a1d00000011f96062430000004c0f261be0000013924201470000021b7804382000000602008226000001143f096ca000000865503046000000c4210edb8000001ddf1066460000023cde07cd30000006f593133b000001a1e41a1610000012c6c02fee0000004e93084d1000000f7980d9c4000001569f0477c000000d0d31bdcf000000f627092c5000006dd0b04cf00000006836092fa00000330e516e47000002926406593000000824c07eb400000121b60bcf2000001128a0431e0000007c031279300000128e80bbbf000001a433039b10000004c5d655e00000020a111309700000199420401e0000018bf1082da0000013bc818190000001422c03f2f000000a5ba1e5ef000002d0c508b1d00000354880637a00000040151eafc000001fea80e191000001b14002fc30000004b6509f640000011d2a08c91000000e34e040be0000007bd115ecc0000012f6e0c10c0000013fc504462000000b23b0ede1000003ab931210f0000020db6048d70000006fea07af900000129810d1da000000ca6d0317d000000758e12fae000001744309c6b000001119605e1000000045b315d79000002a5c13611c0000026aa10981000000096a40aa8d000001614a0e687000000cba604cca0000018b70171f40000015ecf08fae000002009e0cffd000000659c13e8c000002315d0fc8a00000412a402ebf0000003f5209bc800000106d307f8c000000cf8f029a60000006aa8326a200000109470bebd0000065b0503d35000000479c0dc5300000279680c1a30000032a0c065ce00000074fe0927f000000f0ae18144000000c94e0269000000069340d677000001ab3d0b1db000001191507012000000513a18c870000014f29164c2000001f08b05e6400000073680706100000174c80860900000084f702c9a000000a37a0e3490000023f6309cab000002b472189640000005c5c5d3e800000273790dad600000199cd0330c00000054c80745d000000f3f4092f60000011c1004b3f0000013b1312d2c000001115e0cf21000002d67c043d7000000b5880abcd000003ca541021f000002c66703e3b0000006fe5059810000012f290cdc80000010f34038000000006dbc1337e000001281a0ae9b0000018fe403ede0000005b53278e8000002fecb17041000001a5460321200000095de09f35000000db180e50600000, 0x1a4100aa7a0000013310090250000005d721d16b0000016dbe1536300000212cd04f7e00000087ac0725600000171c907edd000000902c028bd000000e2510c69c000002902609419000002bc130eca600000049ac47ad600000303620cdee000001ee20032df0000004cc606659000000e44d0895e0000011fd5045860000011ff0120e3000000ebab0c2c6000002e8cf03fb500000079a70b40c00000528ea0fe880000028b2d03ef80000007e13053a900000126fb0ba6f000000fee1037b30000006067106a90000010e400a6a1000001e4d4043800000005f3923da000000337081f26000000182eb03c810000009dec08ff700000107060cc2b000000b67202c9c00000123770e01e0000021bf90a8f00000042d3807698000000424d1530d00000183ee11d910000014519028f30000005dd219d4e000001a56009f4400000109aa0493a000000ca751510500000123a70a066000001e4cd040ed000000709d0b46d000006873f1284700000358ba09151000000b6170875700000141971d10f000001468c02a1800000081f410a5c000001cc64088950000013acf0425300000072a10e33a000002119e1fd0a000002e4be04e1000000087370746f000000f8fc0eec10000009f7502b46000001353714be4000001cfba12fb1000002dc1e0b0f500000053d31612d00000175fe10efb00000136cb02af40000005b4206ea6000002cb8c097ff000000f99f02c41000000722d2258d0000016763084af000002c029043c9000000744c0bfe500000331ec0ce070000045f2e049b400000055ae04bb4000001147817d6100000109740279f000000770e103d9000001c3c6082bd000001803d07ce400000051491d9320000017ef71dcfb000001f9c9039f2000000a41e0718e0000012ec30b2f6000000b36202afc00000121200cf31000003439d0708400000395d0076090000005d211b7ff000001ac0010fb100000209a3036510000005521088e500000121f40e49f00000152fb037cc000000b46619c0a00000172ef0c82d0000029bdb052240000004ed00f66900000219b3162f80000027856049d60000006f9d05b020000010fe80f034000000e3f402dae000000bbb60c190000000faa1181720000011f1504dec00000061ff10288000006064714b3000000178c602bbd000000a2e60b98d000000f2b10cd25000000c2d9035d500000153d715657000001506d0bf4b0000044a2a0817c0000003dbe1c41c0000016e5b0de630000014d18029780000005f010ce910000019bcc0af430000015a6e02874000000cc3919ca4000000ecc50a6130000024ad60568f00000127a80be35000002beb44ae010000023ee806c930000009a260695400000118c60cc800000012644023f20000008a530c743000001229d0ad1900000103d1076960000005adc0fa3b0000017da01c20f000004ed0c04cac000000733e09cf400000128aa0ad66000000bf5602de4000000fc221ff6f0000015b6e0c3cb0000026848079ce00000059a11374c0000019aeb0b6d8000001ac8802bd300000052a40d3b2000001d97508c610000019a70028ea000000692f31b990000010795089180000067eec0743f00000047020c587000001d9f10d713000004883c04799000000763d0509400000134ea14a2f000000eeef0417f000000f7620b0ce000001c1010ac4d000001509c083db000000452e295380000017827134f00000021b3204b1100000083960b87100000166940b09a0000009b7a03588000000b41a10a56000002b4e10816e0000027c490789b0000008c922663d0000018975203d000000162d0028e5000000508207952000000ea4e08de4000001c8d605a180000013f9627754000000e8960832600000492fe0430f00000051790868b000002a2f514d50000002109109aa1000000952a05595000000f99410703000001cd9704fd0000000d77f1cc7f00000144d10b6f2000001789f0458c0000004bfd1816b0000034fb614f1300000353b803865000001000305ac1000000ccbf128e9000000bef9028d1000000b825133fd0000022cf70ba4a000009038d04c390000004a78185ad0000025cfc0edfe00000182af03d650000004c370c730000001187e086bf0000011361032de000000973712344000000d1ac10b67000001a2a2038820000008a6916bac000003f980191bd000002f23805ba900000066bb05b9600000100691228e00000144ec02f1500000078ce0cca7000001cc5909054000000d6bc0edf000000064100fd8e00000234b830a5e00000282b204d900000009a430c3fa0000013f2d0f173000000c3eb03288000000c4ec126550000017b240c7b00000027fd614e9b000000b0411350d0000015bc5105230000026142032a2000000486e0ab8c0000013baa09441000000bdfc02fe1000000a077247a6000000f72708b620000037517049fd0000003d550dd51000002e5750b3c50000030053042110000006dfc059de000000e8bf15572000000d3280313600000090df15398000001c13c0ab950000015f1805c83000000530f1dcec00000179f113acf00000214a80483100000097a606b85000001694908cd70000009ea302317000000893c0f2a9000003923b094530000028e3f07ae5000000489845635000001a8890d3800000016d8d0410d0000005e950ee8d000000fed5081f7000001161104725000000d04d14375000000e6800d2d90000066c5f043e2000000741308fe30000037a4717df70000022cb705ce7000000a50406f9c000001b6ec12c22000000c86e02f2c00000077be0c68b000001e9110f7c8000002263a058bf00000055db36bb4000002b8a8121d4000001c65c0324c000000ba450885b0000010d220b8de000000a3a903326000001bef31031c00000211e908b4f000002bc670630800000044f91680900000185fa0dab00000018e7a02d5c0000006fc008cfa0000010b0f0d1fb000000f54403ff6000000d76423217000001e0370adef000003378c05d0e0000005e9e0b8e80000045928168a7000005b1cf08f2d0000008f1f08c3c000000edb714bf3000001832902cd400000094920e024000001d90a07828000001462904c9c00000061d70dc890000029ab022e500000022e730413f00000099050b6e10000011e72124ac000000c5550432f000002aa431ebad000001a7e5155630000020198, 0x3798413311000001add6034870000009ec406f57000000dcbd0ca14000000a6e2029ae0000011f0b0f810000002062f087e3000002afd606d960000004f7f16afe00000160d40d8d5000001a45802b760000009e5d08c1b00000103c00c6b2000000f69a03519000000dde119411000001d5740ab98000002878605c0c0000005bae0b00b000004596c15df10000040b4c078a6000000aece08498000000fa9b182490000014eb602bef000000996c0c5370000023ef008a3b00000131560455100000064d30d9ab000002ea991c39b00000212ac03f2a000000d73c0913d00000142210f1f6000000a8bd03026000003283b15e200000023ba2120ea00000279a6091d20000005dca1da7400000363f50bc640000029a0b02d05000000653307ca00000019e580a7040000012215027a7000000b55c1d7a6000000f54507286000002ecef0436a000000671b09244000002118e0f3100000070f42050a200000047e204e13000000dfbe10724000000e4680349d000000810011113000001556308e350000017a1510c410000005c5d2cad700000151fc244de0000020296032820000007c3d0874f00000102760bd35000000986d0359e000000ba670d15e00000366180702c0000042deb0755a00000069d51d52b000001538d1e3f700000173df0246f00000066ab06dd2000000fceb0d3890000023d44036ce000000ba772eee00000013f52083d2000002d5f8049c40000004aaa08afa000002214f120c0000001c42405c2200000079d907809000000ffe110e69000000c546031a1000000c30b0d73a000000f09b128b2000001b414040ee0000004299167750000030a750f7a300000165d10295d00000104ab0a8a4000001070f11420000000bf6902b9f000000fb6f11dc500000176a7091b700000633bc0716100000046841a16400000162ad0e2560000016bf9035a800000093c116e29000001e77e0c6ed0000014afb022b3000000c7a31d110000000f5290ae23000001e82e036f90000007e600dad400000616981f2b10000037349050db00000069a2082f800000138b70db51000000f1000217000000071670dfd20000018ee20b96c000000ed50074d70000005966144da000001bdf0215e8000003421504fed000000713907d4700000112d70eb40000000a9d502b6c0000019f4d36e83000001d0ed08ad6000001ca370c10a0000004af115819000001260d0be5f000001a0a90272800000047740c682000001bb3409742000001634a02d46000000d71a1a075000000ebcb0826d000006198604d0400000074d009844000003551e1047a000004c6b404154000000527f04b4d000000e7aa1005e000000d22e03631000000ac500d5e40000014a0e08f9200000157c1080250000004cb53400f000001edda272eb000001cad6065b30000008c6c0c4ea000000e3d40b18a0000009bfa02da5000000b4570d67a0000021ca808ca600000272cc05d2d0000005dc1179870000018b2412db6000001219503aec0000004b5d068780000011a8c0df6800000137b8062f200000097c7176730000013f550ac540000075ecd045ab0000006ced0a241000003361c275010000039d67056530000006eda05a240000013a5a0cc8b000000c2370354a00000074f81425a00000121e90c0f300000133f603fcb0000005a6c5c4b20000027243162bc0000022f0303a98000000b95f0704a000000daf3115e5000000d9210288b000000face12ef600000251750a400000004790405cb50000003e4316e27000003b66c14b6100000182f5035f60000004faa09d73000000d7b9099bb000000db7a0408b0000008e6e1ac2d0000013e950a78d000001912003ae30000005ecf0dcba0000028f5812ce7000003b74a05e50000000867a06f2e00000106e119cf500000144510235900000074aa0cdd4000001bf5d0bdb300000147b005b2900000086040f7dd000002d75935af10000024ad8086ec000000d2610ef58000001f3c00ecb8000000ccd50485b000000ecbc1821d00000179d90ef25000002fe3b15d330000007c141273c00000155510e02f000001efaa02ccc00000048bc089ed000001dbe80a005000000b5c803a3200000079b027980000000f1eb08c9600000e935a0450700000050c10fa24000002b0a20b3ff00000329cb0512400000080ef05d0600000118782b276000000f3be026850000008b8f1580c000003e27e08cfe00000149d6061f900000056a22ebfb000002072a14b01000004017d061100000009f1706b19000000fb2d0c3d5000000c28802493000000a55c0e007000001ed8c07b9000000457290837d00000050e62b024000001982c118970000015f9602eae0000006f7309120000000da8308cbe000001220b06b9e0000013b46159a6000000ed6009ef5000004e93f057a4000000662b07a7300000404360c8d90000026b4703814000000811c066620000013a380c881000000d73a044c400000074860ef3100000148761b5aa000001888803eb800000055702fa8d0000026e14134200000018dfa02d1a00000094f706737000000cb750b26d000000f4510268e000000c07610c5d00000169b309889000003989e0761a00000055fd11690000001c43a10b3e000001d0cb028e3000000479e0952b00000149570a549000000dbde02bbe000000bcb517c31000001e4570793e00000250c20702d0000008a16096a5000006161f13fa7000002e4190bba2000000c97607e6c00000122d316db4000000e7ef02c0a000000b0f50da0f0000017f950743b000001604905412000000ba8a0cd6b00000281b72537700000258a603a6f000000b3810a31e000000ff2a0f613000000d81402aa70000016107178c2000001857d0a184000002fb5508f6600000049001d58d000001ab4512bbb000001aa10031e70000005377068bd000002145907e74000001119d0337700000066fd1894b000000dd9e07e4a00000376f30514700000050330fbb2000001dcf70c3280000087e5b04cec00000052d3059b00000013dd21bb770000018550024e10000006a7a0ba18000001dea1090d0000001da22098720000004bab31bef0000018a4019fd500000273fa06166000000e5f7096b5000000f7640d8be000000ef2402270000000cb5e136d7000003e0c1080fc00000375be085f500000049821ac490000018a290d181000001826603115, 0xae91031eb0000017b8c15fe3000001b4d80ae8800000281ce0942800000051da1804300000201cf0c864000001d16f034ee00000051b507aa000000195fe07478000001453a0274f0000007fb919644000000ee6b07a5000000446ab05ca800000048a60fba100000204540d8dc000005bd7004e7e00000055fe04f1e0000012ae41995900000155b6024350000006f400c3d8000001fc6808fd3000001b61a070c70000004b6731ce700000175f51aedf0000027d6a04dc1000000ae980700f000000f6a20cea7000000d32a0268700000101c8128370000029bc70a2e8000003e86e0895f000000493e2054f0000017a7f0bee80000019a35036f60000004ffb07ed0000001397a0ca33000001ef4503093000000c27020b9d0000016d6407ccb00000376bd0860a00000045da1004b000002d7f016e5f00000281a905de6000000a1b5053ca000000ecdc0d276000000d04e02b36000000848512844000000ecbd0ef290000020a1a042940000004e422511000000280491407f000001a3ba02b9000000099610d0ae000001098d0e49e0000015575030ba000001f93814f26000001a8310a2b600000e65e7052670000003f773297200000181810cee1000002568d0286700000060610e0bc000001945f09349000000cbd4030a3000000a18c127bc000001164d0911300000372fe03c6a000000847d10559000004e15927b6d000002330409efe000000fb550626b0000014cc00d693000000f91902eb900000075100cd43000001c22111d1a0000010da5073e7000000672e112a0000001bde7234df000003f7e30385e0000006c49073060000014d010cb03000000a9e402f0f000000f16e189720000016e1b08f0b00000258a0190a60000006abd11e8a0000018f050b7c1000001aa7402a7700000059a90dda4000001345608c63000001569302c910000006ce02dbc5000000e88f0b7790000049e240718d0000004f430d7b7000002b5bb1037d000002e1fb04af50000005e8704fc8000001247e139a5000000df88028620000009fa90da83000001b26009880000001448a0588500000045fc2365c000002555d1e7d500000188aa0446b000000729808460000001440c0a18a0000007e4e03119000000b6db16551000001c4c707402000002cb0505ae70000005d721dd51000001b1d71d77c0000015c16031560000004c2f07fc000000112240a094000001d96903c3e000000ef7b23074000000fa9a09357000008e6340424a000000a39509460000003d96e17063000002225209539000000ae730621b000001454f0e1760000010e85044ef0000009ea90f47500000127841430d00000143a3040840000004ae24422a000001f1a71929b0000016b0803351000001144a08cb30000010e55155370000012cfb035fb000000992b1959a00000278be08f7000000330db06f3c0000004e1b1d212000001e5ca0f95700000186090338e0000005911094e60000010d7f0869a000000cb3c0332e00000080501959f000001af9e100d000000135c2041ee0000008d680ffab000003bd0a13c4c0000024dc80a260000000937b0a0ea0000010b290da48000000ed2702b610000008629103640000019d330bb84000001308207b410000004c9a1a72b000002fa5b23b840000022c3e0777a000000ab3c0a1ef0000018bdb1028e000000a0f40408f000000e7b01e1dc00000147ae09970000002358e0b38100000063161559900000238d70f6ae000001e6a702f8c00000044be0d096000001348c095c0000001044f034cf0000009fae808c6000000e9670e35900000577680480900000053fb1bf2b000002d3050e0c3000003f16904efc0000007956062a6000000e37b18a6e000000eb01028a90000007ce50e325000001f81f0a373000001583207c5f00000049f21f1900000015fda114160000023bf90433c000000909c063da0000015c77099ce000000b1e0027490000009a6e111ce000002a1b80858d0000022b360b2e3000000516d39b8700000205fd0cf6f000001a43b043d1000000533a07344000000d3cb07dee00000133b406449000000ded318020000000e49208e20000002d07e0418e000000c5d307290000003db450ed1600000254fb041e100000071bb076fe0000013ab00c2e1000000e21b02dd500000060c90f6a0000001631f0ba9b00000229e1051fa0000004706221f9000003497119723000001a45e039b0000000a7bd07f1f000000c8080de0b000000c211037c7000000ef370d0b100000275740a43c000003a4ee069bd0000003fcf1210d0000023ff00f33b0000019d5902d6900000062e80cf38000001a8e309739000000d2b303b59000000e2aa17739000001721d09d72000001d71d04218000000781a0aa3600000c9e301615400000328530c188000001255c0ca0600000201582421d0000021b8d021e8000000871a0f16e0000033986084ce000001b40003d0d0000005d9b0b7dc000003b5901e20b0000045be4039f500000071ab0786c0000010fd10af80000000942c02601000001a51f1710200000193ef0b1ff00000271c00b3a60000004fb5104be000001a59d11bcc00000168cb02619000000439a072c5000002b00708c3f000000bf07028d800000074a91e4a80000013f46091a5000001e36f03eca00000053060bd2c0000026c810d257000004adff04b7c000000495c04a9a000000dbdd1530b000001022802d70000000750111044000001571e07291000001524d0ac8b00000075041a3c6000001d9423472c000001dc930417b0000006f1a0a01d00000118ff099e5000000856f0329b000000f0ef0f76f000004757f07aca000003705e098220000006b9b1c9a700000153e10cd99000001d31302f370000004b4207ff70000012b7b0a4e0000001bd8f044dc000000a3fe1c32000000115ba09b8e000002a8f90513f00000044860c116000002b4c312d5c000002e92c04ebf0000007fe205c2f000000ee2c0ecb5000000b68802c9e000000918d0c021000000e9661786b00000135fb042eb0000004a8114ebc000005446217b8a0000018f6a02c6b000000f2b90a93b000000dd3110e77000000af1d03242000000f28314d39000001509c09e9c0000045d4f0ca1800000045c320854000001cb020f18c000001720d030f30000006ab20d0ae0000011c6d0bafd000000c67f0294300000, 0x45ab00843800000060d2225df000001a9560da2100000238020399700000044970a1a6000000fdd80c7a50000015bd4052eb0000009a6e1b3590000013e270a21d00000304d1057c800000050670b5f4000002272616be900000230b2046db000000802d062f5000001184b1305c000000a640033fe0000009f8f0b5400000012fca23217000001759c04257000000510d12f000000046c3c1be27000001518102a52000000b9bb08b5f000000e1530f543000000e43902c9a00000140b01498c0000015d1a0bedb000004700f077060000003a4820a4a00000197c40e94700000148a6035ec0000005ec10d1d2000001488309284000000d9ad02acc000000f5d8180280000017a9409a15000002444805a73000000ede60a159000002db7d2cf54000001e8f9072170000006d800783d00000115d00bfe80000011d2102dae0000007d2c0b07800000149d60c303000000eb3405c100000004e021716c0000018b2d1d3970000040b9804e8c000000722909b2f0000015aa80a8f4000000a18402f2e000000e1ae26ddc0000019e5b0b1fa000001f90507a360000008920108460000016d630e1c900000146d202dcc00000055180fe35000002260c085940000025499028a5000000903f245ed0000010d780c9f800000440dd0692b000000492d0e8690000020a260c6d50000040dfe041eb000000572f04c4d000000ea05142a4000000ccce03ec7000000fcf00c5e2000001e6450936c00000134c10791f0000005317266a800000166d2177f700000240d4052410000009b7c0bbac000001b39e0aeda0000009d5102c29000000b6ee13c0e000002b57007d0d000002340d06ba40000005f7a2feab000001b7e91315500000165e2029ab00000046200af86000001048607ac700000195e703e5e000000dc071d732000000ea8f088ed0000057bed04c2f0000005764086d400000226c71288a0000028dc507cb500000085e505100000000e0c21029b000000fc8a045c60000008bc0144a00000011cc30ab340000014b4e05ff800000052db23ac90000023f621684c000001a4d703cce000000bd5005dd5000000edcd102dd000000c9db034a5000000a200128ab0000022b650f593000004d68905d2900000056c21e84e000002cbd8118c300000222f203e570000004a2709f6f000000d20207f87000000dfc003832000000930012bc4000000f4520b3000000024e50055ce0000008d9f1834c000002b0241eb66000002f41205256000000735e06676000000ff5410c5b000001028a02d0900000073f40db68000001b46a09484000001129908ba70000007f7114592000002876922163000003682805132000000cd600f699000001323a171370000009bab032c4000000e7ff1510600000199650a24b000001e85515935000000c3bf117f9000001f07415d150000035bcb04ed800000051060a4b20000014079081fa000000bf6302cd80000008d523796e000000e1d7087fc000002f09304dd900000043d60ba0200000240580affa000003444b045410000005ab30584f000000d668194bf000000ba8f0584f000000ae3d0d8e20000024c860a00100000186db06b180000004d98177dc000001681916d39000002ab6d04c6d00000085d406cf40000017222091fa0000008889026750000008e790d60600000286c409f060000039d880acc60000004882368e4000001c3ab0be7000000174550573b000000850e0ef050000018da109035000001a92a03e18000000f1c116a9f000000dfb0088440000043ad3043440000005b3907f76000004595e128b90000027d510381a0000007f5a059a3000001b70a11346000000d77d0292700000065b10e1b000000159aa0f9600000025c4a077b50000004e2133088000002f2cf1cfbd000001931d035ed0000007eb406d44000000e0200d6a5000000a88e02562000000e4a2106570000020acf08457000003494605afc000000455418189000001987411340000001ce410366e000000593f0a7700000010c420ceb3000000cb83032420000015f9a2a6dd000001d4f409e9e000001bd96042b100000073800b368000004425c14fae0000056ea908799000000895d068d0000000dbf6160ef000001735c028e9000000dcc50ea14000001f9bb072050000014bc704e06000000732e0ee4b000002a40e194e7000001f6a8042060000010b2c0cf1100000158d6102de00000095d80408f000002fbfd17021000001c5040d3a70000021ecb08dbe0000005c6714088000001e74e0ca1b000001fe7c0273000000054e30757d000001597108f7b00000113250254e00000070991b4880000011d5b08769000002a1e00597c0000005c630bb63000001fdf41068400000400e10634e0000005dae067650000011a7510bd50000010faf02efc0000009faf0d3c0000001543e09799000001a37f0d21f0000006b8c247c100000160002397f000001fad603ad300000083c807685000000e3e30d0df000000aa090266a000000ae400de7a000002e9c606deb00000444d0074e800000061942bfde0000018b14109b00000020191032de000000511c0710d000001203b0f02000000172ea03eff000000d01519c2800000130140bf90000003b2b50501600000050250d63a0000023267182400000024c0906a6f000000797e0649000000108f60dafe000000bb25029390000006e921303b0000010dac1046100000312d904816000000421f1eff6000004847314f1200000189d4029cf000000d5bb0a69d000000e7c210f42000000aafd02a88000000ed2314ecd000001563f07d87000009aa23079ab0000004f1224e1700000187db0f19f000001539202cd700000079f815e0d0000016f420c45f000001217702add000000c4221adde000000db25088ec000001ab8e04d4100000077450f3a2000004def4181c6000002133e06d590000007b330a70d0000012bda0c633000000cc5d021cc0000006e4d10838000001626e0c732000000e1c6053ae000000560719a4500000273d2305c00000029e3106a5d0000007e5b0959d000000f53111297000000d63802e920000013e2b26a78000001cb140e2f6000001d335082ca000000549612ed70000017a050c545000001696703f7e00000055da0b78600000252b608245000001d37a02e6a0000007ea61c075000000e4da0848600000694d7059e10000005b56, 0x322d0000007e6513fcc000001f3fd0b8d700000171d302532000000b4e316fca000000dde508f0f000001e0ff044ba00000095290e772000003ecc515e8600000222ea063200000007f73077f600000163980bcb4000000da210279b0000006b400f7d6000001c56a0ecec000000e8c80587800000054dc1491d0000024169275e0000003af700908700000079590a6d60000010b750f34b000000ecb402abc0000019b252285a00000254a50b80c000001d700097c9000000517b13efd0000016b2b0ee4300000197cb02bdf00000058e20b5fb000001c08f07929000001a88c0358900000088eb20963000000dc6908f6900000626a405ef800000054960c009000002187d0f62c00000308b60455400000051810505b000001244310886000000fa960404600000104220ddf8000001869d0973a000001f31808f1c000000521583d980000022be32686b000001ea4a050090000007f4507aff000000eb4d09efa0000009f7803003000000a9aa0e19b0000020474089d5000002ae2b05d810000004f0e1b882000001b15310c4400000162000292400000059d8074160000017b6e0f95d000001168a05246000000a06b15c1f000001779208aa0000005d3fe04463000000839508c000000034ee717a1a000004b35e060d50000007f2005f1400000146650c0c2000000ed3803773000000a1930ff2b0000011f330a88a0000014df9041b000000075d83783400000250b91da0700000188460550a000000e860097e8000000c8c1102c4000001253902923000000a77b15c25000002fb4d0aa5b000004e47e0661c0000004704145120000026de1140b80000015ebe032dc0000004aec0a778000000e437079db000000dcf708bc100000080b7161f2000001036b0afd2000001658f03589000000656618823000003990c1d42f000003096907a11000000789209a80000000f505144e70000016ed30256900000090820f9c5000002078c0bc10000000f79209e61000000665510eb400000217f944b67000003304c08566000001261e0fe44000002fc931443a000000eec103aee00000103c420e2100000261e10d4bb00000459460bb420000005a2715e8f00000170920fa38000001cc0c0256400000044d70709200000142f60dedd000000d73c0404400000071d130969000000dd2b0aa21000003d842042da00000043dd0bceb00000224a80fa14000003368c03de20000005d4a04e6d000000d37b1e72f000000e84003f530000008154132f5000002df6d0a1490000010b590592300000051ce1c6960000016e3b14630000002bd15047b000000078e40751900000104c409fbc0000008a630244f000000daeb0d0b8000002092506c5e000003258f0be0000000069cf32725000001bd990e604000001ccc7032d300000073e706d4d000000de27095a7000000fa8305d4100000116de11cf000000102b70aa6e000003ed9c0412b000000724d0869c000004e615119ba0000027b8203e8300000066fa06a590000022e620c76d000000f86d03fe30000007a2b0b1cd0000012c591046d000001db6404b680000005205233ce000002489215fcf00000170e8031930000008e6d0787f000000c1cf0bf1d000000dec702996000000df6e13839000001d42b0da2d000002f62e06e7900000046cb141020000024d230f57a000002aaa9029180000004cc30ce8e000001474c09651000000b532032d6000000bad619dc60000017ed608c1000000300e60558a0000006b0f0b4d900000626ba16c020000040e6506ab000000088fc08452000000e54011551000000f99d0293a00000098451585d00000160d2070770000010e4a05eb5000000728f16566000002456b1a70d00000308150464800000098c307f86000000fc4e0b8a2000000b86103ce8000001318116054000001a0dd0c58e000002124607ecb0000005b85113f9000001953911a790000018ae502d640000004dfb06882000002be7008441000001e9fd031f500000079521bfaf00000118c207bf10000027f3208142000000480d0db20000001ba601028300000767b50519c0000004cc4069a8000001134922bef00000113bd02a6b0000007ccc0eef5000001e52d0a0dd000001ee2008965000000537327a7900000176371c41a000002805d041a90000009a9007438000000d9840bbee000000bab002ce700000137990eb6d0000022eba08d6700000301de0b5e1000000461e24a6b000001dd950dcad000001c38e03b5f0000005d52089a2000001d06814388000002c603034f2000000db6d3f31c000001ab4e08d0a000002df1205f29000000477109f3f000002867a1213100000279b606b4700000087aa04c6500000104320ff7e000000bd1e03d9300000077110ec58000000f30f107fe000001c7e903a100000004d9c15549000002ecfc13bfe000001a73d044890000009a770808b000000d64c0c097000000c325032560000015de40f85b000001d6a309c13000005c2c805eb90000003cf52845a0000019d1c0ddc3000001785202f29000000be8c0da630000012df10a6ca000000f9ef025f3000000b2d910bbc000000d9b8093b900000243f6050fb000000a92014b61000004db16258f9000001d891085ec000000a7ff075b5000000fe120d2d3000000e6ab028460000007a390c421000001a5900ee91000000d44c069d80000004d9b12c3700000188d525a680000038d5303baa00000067b00960d0000011ee30e906000000ac3d02dbd000001aa051ff40000001d0b108aad000002eb510bf540000005fce107d3000001482a0cbac000001a41402a090000004cab0de43000001754308017000001267e031fb0000009d031b64b000001002009f0800000417b80b8570000004dc80ebbb000004c9e511219000002f0cd046e7000000544f05114000000e9a8144ce000000dc1e02c6b00000099d60d47000000176890c0d0000001325d05cc80000004d6d37a69000001a043185a000000192d2049500000006c7509415000000e02b098f4000000811f03b4e000000f79f0d361000001a3210714e00000224e3060720000005f7d26901000001c0561a25e00000176690248a000000440507546000001106208ecb00000155670414500000115b31bb26000000ff18087650000080e950496b000000674808eaf00000314d712f4400000253d10b84b000000b5740a292⟩,
  ⟨0x8b9400000066d53068e00000286680c7b40000024415026ef0000006f8e06e7d000001c120086e200000126ff0250200000077891e6e2000000e36d06de1000002b3a1046aa0000005f170a4ca0000024b2f0cd72000005ae5f045c600000058aa04d8d000000fe7813791000000f88d034b40000007c430fefd000001444807a120000016ae909d0900000068602503b000001757726647000002368003815000000759c084d6000000e4290a9e50000009aa903176000000c28d0c5020000037b7d0648900000522a30859800000073ed1c61400000184e615cd0000001757d026880000005b01068c9000001215b0bcad000002148e0349b000000b63021f9a000001254907fd7000002ab37054ea000000435a0a30d0000026b1116bb1000002235305a180000006841068dc0000010f000fb81000000b871037ea00000083ad0ee9f000000ee0216acf00000228c703ac2000000438416d6a000002ce4510a1100000164f0029d000000109cc097b40000011d9a142f5000000d4aa0363a000000f33d13af7000001922307d980000045be30945d000000468b19cd1000001ac8611b7f000001bf3a0376d000000bbb916ec600000323e60d5aa000001ac460256f000000b73917833000000efdc08c290000024c2a03b4b00000081c70e5fc000008ff2818bc6000002d79c055d00000006dce07812000000fbad0e908000000d8b9023480000006b870dd5c0000014d6e0ae45000000e07606f9100000053ad1447f000001defd274770000032976053390000006de808c46000000ebe510936000000a77902c84000001391c1fbf4000001bd3009d730000020de90c4400000005350159b6000001349c0c06200000201ae025bf00000044940a5bf00000166e509c65000001309b02f19000000ad371b154000000f4b508ac80000084d0c05386000000762c0bca10000028c000edc600000401cf03c0b000000597704c01000000f79f100e1000000e71d03508000000c1c40e4ab00000153e60950f0000016938091d80000004c4149def000001ab1220ecb000001e23906507000000be0808d9d000000ebbb0a9ea000000ae93034f8000000aaf60cab2000002be1109dd90000022c6d0659b000000513e19531000001b64817a070000013e6202ea00000005086070a700000100a80a2aa00000111c305120000000b626181cc00000134f70ad92000006099904c7300000065e10c290000002a6d41a809000003756f056640000006de205d750000013e370dc9d000000c88903d830000007e43173bd000001440b0af210000013f130508700000055bb43929000002675c162dd00000198f403a88000000ae1207f49000000d7fc0f7fc000000cbd102be3000000c97414429000002cd3f0a6690000045f9f0626900000042c0178140000028d1714cca00000189b7033f600000043c70a021000000c7e0088e2000000df1704a500000007a66136af00000138780bed900000179ed03f5700000074440e4bd0000029eda156dd0000030bdf0652e00000074ac06a03000001391b14f8c000001eab3023340000008bb3123c700000201d80b7ed00000172e805e71000000757813df50000038f6b319a900000313550893a000000a7c70cd3000000191780f486000000b57506be7000000f5021e630000001af1d09be80000029d8815273000000748f129910000013c641011b000001adb3033c40000004f5907db700000141380a702000000bf2f044b800000078e7260d500000108b508c8200000587c60486200000042b00f8b900000225f91056100000318f905ea1000000818c061fb00000108c734a05000000d61b02781000000a66818721000002ff1409eee000001431b05e21000000640724d7600000227ee1377700000399ce054680000008cfe05f50000000e8850dc340000009a27025b2000000e56c0d7ad000001d10e07221000003f25b079dc00000068e9291dc000001d8b71070400000188b203bc600000068c4076fa000000e10508f6800000133dd06351000001544b16ae4000000d8e00a40f000004826405a530000006d9c086c4000004d0130d8650000025d5304c1b0000006e6806bc500000153870f6e7000000e27803d82000000711d0b9ae0000015dde1b4b20000017ac303a7f0000004b6a2ede9000001fd4d1204a000001948c03028000000a96c0668a000000c0d60cdd000000117a602ce1000000b8d50fcde000001a8b50ba65000003606b068810000004cb71167100000248ca0f92c000002d35702f6600000044b40b2640000015d8f0d27f000000d4b602a47000000b7cb1cf0c0000019d4107cf8000002c38d059340000006df60aaac00000434a61630d00000344cd0b286000000e3f6070ad0000012fd7111a0000001000b038fd000000adcd0c9d70000018991089310000014e0d04fc2000000ec2e0dc330000029ff928d1d000002d12f045590000009ce80912300000107160f1e0000000a81602ed60000015dc81757b000001ac7f0ad0800000307c20c7f10000004cc414897000001b2230d66f0000020b8302f230000005104071630000022dd6073c10000012bd20334b000000694b1796f000000d74207ec8000003f532055d1000000495d0f9c000000217cd0d36b000007c1150489700000049c304e930000011ac81d50a000001187a0241300000063610c4aa000001cbae0854a000001652f07f58000000591c2692c000001c02a1a0d3000001f82c06331000000ab14090d6000000f25c10e0c000000ec0c0274e000000bcf016108000002b4140967c0000045e7c0826000000053a128dc0000001570d0e5b90000017d1d0392b000000579006d6400000171cf0b828000001d849030b3000000b9b82680c00000166ca08ea8000003082f06638000000476e0cdea0000020ac011dc40000025f490568a000000968f05acf000000fa520f983000000d67702be900000091e50f556000000fbb31462c000002227403d88000000497d192f7000002c3eb1ada1000001ab7002ee0000000b03d0b61800000133260bd16000000e02a034cf0000019156142d600000174e809338000007fa46050c90000003fb0314c700000180c00d1280000017e280299a0000005a5d1560e00000143ab08816000000c2c6037e10000009b40111780000011be1085ce000002a02403e89000000885f0f04200000, 0x59ed06dda00000131a00e26a0000023ce202d70000001024b2bf090000014b700a76400000341b8089bb00000042ad0be430000025ffe1440900000292d50582f0000008e6c0534c00000100660f309000000cce502a020000007b3e12e38000000e36910b370000019e9b0448f00000049101ce0200000274051956d00000163c902bdc000000b1a00ac5b00000109610e44e000000d6e80301d000001a7fa169ae0000015235083f8000008065205d82000000471938a2d00000170f90c020000001bbf6029600000005b2712fc0000001a8d608985000000b75e02e700000009e9213243000000f640098000000024d8d03f460000007c970ea0c0000046854203cd000002057f0c7f000000102ef065c40000015d200d95d0000012ae60264f00000072400baee000001b4230d9ed000001428a081d00000004cb010d44000001c8012e086000003dd7203b5900000070d60759700000149cf0e1d800000095e302c660000010ff41a57d0000014e1e091f40000023b6f10f1c00000063ee12ce8000001aae00acb1000001d683028eb0000004e9c0ac520000012aa209f3800000146060310f00000078f926ffb000000d9480aa93000004038b0a5430000005ff70dc530000037cc70f544000003a5f9041b20000006c6f052b3000001013211ae200000101e802ba3000000aa45111080000016de409785000001581106c260000005004248f7000001b90c20a20000001917b042b10000007c3f07c360000012eb8092010000008ff50372a000000d4861070e000001d9f5076c30000025f60069b900000073371b27f000001ff961d2060000018d9f02acb0000004961079060000010f420a80f000002e45e033e3000001007724c970000011da60930700000ec2e3058ef000000833709d88000004503c16aab0000025bb7090e30000008f64060490000011fa70e3fb000000dc5b05e8d00000074850db460000011ce40c9bc000001433c0402800000056176b0f000000212dc12ff10000019427037bf000001046109907000000f6fa1462f000000f27603e32000000a78e1a41e000003412c08d9c000003151a0672b0000004b981fd32000001e09c0e8cc000001dd240369a00000049b90c80e000000f4dd0a0ed000000cff9035e900000076e920ba8000001bedf0cd55000001970c038d200000093710e6660000038fe711f5d0000026f9b066dd0000008bdd08d45000000f8b00f22d000000d09d028170000007a9a0d7cf000001abd30ebb9000000facf067cf0000004db71ba6e000002a558229ed000002528805c83000000ad8208f9800000220290e3ba000000aa580531f0000013d0e1aafe000001596a0962800000278ac0f283000000637111257000001e57312170000001c91702e310000004cf70b76e0000012e1b0a379000000c63e0357200000075bf4658a00000110880d319000006370a041d30000004f5d12dbe000003512a0cc88000003d86f05d8400000098610713e000000edf21a043000001102502b5e00000079820ccf7000001cfb10d05500000157c40705300000049ea1b591000001712412c040000026fa905b3100000084100780f000001313d0997c00000087a002232000000b6f912f37000002ab5a07f3600000246530bf640000004713367560000023e8a0d547000001d17a03ac90000005b2207057000000ea6d086330000012c0707104000000dfcb12943000000da8d0919a0000034fa40584b000000fa6608d1d00000356720e6930000027a090489b00000067d50610e0000013b28125fc000000cb73030f700000060290e68c00000140b80b5a4000002be7704a100000004d122e36e00000346c0205f7000001732a034ee000000dac007657000000c9a80d7fc00000114c603608000000d3860e0fe00000246210a6d5000003142e06e87000000434711fca000001e6bf102df000001bf6d02aa600000061521011400000151220987c000000f5400394b0000011c0517b0900000199cb0b750000001e4ee04fff000000640c0d5ef000007b16114328000002e21e1065d000000eefe0fb87000001676b20edd000001c7810237d000000934c0dcce00000244f908d30000001b96e0436200000069c40cb920000027bf51d15c000003ae76040200000008453074a70000017d340c7f1000000a30b026dc0000014f8215b53000001ae620a17e000002740b0cb7b00000051f511f4a000001c04b150430000015abc024110000004300071d8000002b29607b4f000000c9ad0297f0000008ba61bf770000018f740af8c000001cf210478a000000732b0ca71000002514c0cbe3000005709804dbb0000004e640504c0000013109123c90000014c6802dce00000077df0ecc50000016fa00799100000152750933900000060a71c5ef000001c004260c8000002653f055300000006ee707bdc00000156be0a71c0000008c80039a1000000e8030d30400000368cb06e9900000329e10a56800000071901b8360000018e6a0e7ad00000225dc031170000004a500a24000000121190aa2e000001720c045050000009fcb235230000013a70092890000032e5004f3f000000487f0a1e2000002485716dd6000002e32c049a30000008071057a400000129a00d88d000000d1dc0391d0000009b3a0d0610000011e42211ac00000154bd03f78000000412015f3600000862131882d00000175e70295c000000c28b09ef7000000c23811422000000bcb403135000001546b143e80000016e920bd8a000005a5d708cf6000000408621a9d0000019c220f7cb00000164f302c0d0000005b120b668000001367f0cf9c000000c3d402cc4000000d48a130700000010c410a2c0000001c04107358000000a7210b48200000326391f38d000001fe6a0661d00000089640736e000001317c0ce63000001193802b2c00000074e40b1f500000136ed0ccc4000000f126089e1000000525511db0000001f8b71c3ac0000039426059b10000007005087970000015ee30b878000000be87035c4000000da412e00d00000165670a08f0000022da60a205000000728910ec500000147970dad70000013e810297a0000004e860c221000001d2b1094080000017b4402d6800000087242b208000000fbaf092ee000003f1f406c2e000000495809d39000002763b0bc6b00000591290517100000058e405406000000f67b, 0xbb9819f3d00000106e90928c000001cc08055bd00000110100ac7400000341842cce6000002197a05a0b00000080350662d00000130ef0cb6a000000eee00253a000000757b0b6f6000001290e0da81000000d0c2070c5000000574013b0b00000169c81929b00000399a6059d10000006e8b094540000019e380a029000000a5ca02e28000000efa2248c200000170d20a63e000002c8f307edd0000007499158610000015dee116570000013b0902dcd000000509f0cc19000001d6e308e74000001c4eb026b5000000777229d30000001437a0938d00000440e90766c00000055790c65d00000255960e48d0000069bc404a200000005d820561a000000f5e913eaa000000df7904b3e00000146f40b8990000014beb0891d0000018cb709ab00000004610268e40000018915155fb000001bda8063f900000091d30d3cc0000018a020b869000000ae89026d2000000d59018acf0000027d290774a0000020f2205ecf000000601f400f7000001d09016e8c000001580902a97000000472c0a4eb000000f5d60747a000001a2a604d070000010743194db0000011f770834e0000049923044ae0000005a17083de0000021240163060000022ec40672f00000094f205d0f000000e0c70be140000011145056de00000083471283e000001211a0aa230000015b1505a4500000053a4255be00000250b516b2f000001b2d003918000000c45d075a2000000f94e0f2a8000000de2b0325c0000009c931219f000001ba3d0d6280000048243052ec0000004bb816976000002ba850f8b5000001b30303998000000451109328000000e5a2076d3000000d68f049ca000000b3ec14ab1000000f2350cbdc000001ad6904a0b0000008bbb12a090000032a381796a00000303380526800000079a8068b1000001069113b49000000fb3e02ad100000087060e83200000198ed08de3000001106a075b800000065af194a600000220882d0c30000029fac0509f000000edd40d79d0000012f440ec400000009bea036b50000011f0314358000001e0f109c64000001d60615691000000ee3d1436c000001f683133d7000003c9c70457100000044e2089630000013e90079b4000000ca1c03237000000721a38ae5000000e5b3090780000036c100479b000000452f0c51200000261660d15f000003dc1803e200000005d8f0520a000000def61ff17000000be08043f1000000b7900c9a600000250b90a62800000197520715c000000475d17b93000001b18214b9900000292f70398700000081de05fda0000013b6d0824c00000098130269300000089d70cd7e000002bf1f0900e000002e36208cd900000043bf2ddda00000191cf0f0ab000001a395064d000000085111141600000100c008865000001bbd40523c000000e95a237d4000000db0809bc70000051f74045040000005dec074930000032305103920000029436041ae000000834405e110000016c260eb71000000fc6c02b26000000663e0febf0000016ee20c891000001f6fd0555f00000048a95b0840000029ab81886a000001f9db02f9d0000008297080da000000d9f80b3e2000000b53a02a19000000f5d010948000002348c08f92000003942f063bb0000005ad3124310000016f7c10673000001972a02d4d0000006963094710000012aa90aab7000001021e03f0c0000010f591ca280000025b310bdcf000001ba1a0468c00000065250b89d00000439481494100000701a006708000000903707371000000e1c915b6700000126380273a000000b9040dd2b000001798b06ede000001202e04ac100000070fe0cdd10000023e531bd70000001fbe6041e9000000b3e00de4500000147bb12cd10000008f4e03df7000001bbd0173c9000001a3ac11ba1000002032d08a810000006f03164a2000001cfa70ad43000002432d030970000005f100679b00000191860880a0000012a0f0256500000078311bced00000117d6086040000032ff1053f000000053a00c364000002c997118f80000040ec204e51000000709505c350000010ba1110f50000011df70373b000000ac300ccd00000015c5707ec8000001c2150b2780000006830255f10000014df12247c000001ba6003b060000007df4068cd000001078a0d909000000982b02f230000009eda0d5da00000290bd067e900000568f806b1c000000768c20ab00000016dca13e4f000001bc4e02907000000617e0768300000155a4110ca0000016c8c03ad2000000da441920b00000153250bfcd00000330e905cc40000004cdc0ae950000020b981dda400000276fc05dcd0000006a6f058bb00000116c30de28000000cf4302b950000008d370f76000000106c1122d100000225ef03b1d00000049f028317000003fee11093a0000017f3a02a38000000e5cc09f410000010d270fc4b000000a48f030ec0000010683121e800000172c40823c00000675bc0637000000048a1233ac000001936b0d06d00000182c8031f3000000794c0fab5000001a1fa0ab9500000168eb026ce00000098791365500000105a507b36000001f6d904f4e0000009a8d107d1000004690c18b630000022aea065ac0000006ff1089c100000139b40bf53000000e6a102269000000813b0f10500000189370c7ed000000ead70527900000053d319e3a000001f502257af00000398b3061520000008a8908de8000000fac8107fc000000e29302d7d000001afe91ed71000002c22e0a59e000001efdb0a45d000000593f156880000014cbd0e68200000164d4039950000004a860a905000001f674076f8000001c9f902d7c0000008c1424b12000000e24f09f6500000576a205a8100000054c10c83a000001fd7e0ffc100000394e10457a0000005a24049d400000152891031f0000010f5f041660000014d9d0ab65000001b67608f9d00000235c9073c6000000496765d61000002b9bb21d7000000209ce06a9b00000076530a82b000000ece30b82b000000840603630000000bf100c72d000001f822083680000040068053a6000000564517b220000017b4f0f07800000131f1029850000004701077f3000001490b0b99f0000010dab05bc1000000a3a9150140000014bac093e5000009acbb04a9a00000074920a5a5000002db8d165b3000003907505e1b0000007d1706ea400000164b50b3a3000000d0b1038bc000000871c0fafb000001098e0b041, 0xc028000002261411254000003858003bd70000005e2d046a80000011cc711c64000000c778036a70000011a480c08f0000016a7f0941f00000174b6085180000004ac54848d0000022e6520232000001bc62056a3000000962308aa1000000f37d0abc400000097230293c000000c4610bf0600000216e008e680000028a440553600000049f51959f0000018476119a2000001acaa034bf0000004de108b6c0000012b7e11bae000000fb0004d82000000999a15537000001644908c7a0000063d96051f60000005f280980d0000038af618d76000002d3d105ab000000084fa0629b00000133840b423000000d65a03a85000000a50c101700000015ec50a43d0000013b5f05fe70000009b2f2fd9300000272fb1820b0000018d08047a7000000d82d07c5a000000fdb513922000000ed8c02b6d000000a6da14c04000002b4280c39d000003c52905c160000004ed314b79000002a18b112d700000161480376800000048f40bd5e000000f7d807fc500000108c4054b70000007c3f15de3000001018b0b49900000185ed03309000000669d17dc900000328ff17c0d00000317ea05dfd000000712c069f3000000fb691818d0000010437025f4000000853e10fbf000001b1980df18000001214307e72000000566f13bd8000001f9345a7e700000273330acf7000000ed8218e51000002059d18926000000dd7d0368a000001054a2ff27000001eea90a80200000351e610f04000000676515826000001518310ba7000001e5ba0267f00000050aa0719a00000161fb0b547000000df470351900000071f428ecd0000012b5507efd000004ff8e0401c00000047190b42f0000024346144e20000034ce203a14000000542804bc8000000cd8420496000000e46d0349600000078e00ebee000002f6080b8b1000001060c05c47000000640a1a141000001b385182d4000003e1b904a63000000907b06a050000011cd2080c40000008bdf02945000000fee00c4f1000001d78a0805a00000484cb0949b0000005e542401f000001aab50e717000001e92a0473b000000737a07016000000fee90ad5a0000010bb50780f000001e095124cb00000113fd0a574000005007e0453800000080120754a000004108a0e862000002bc1a03fb70000005a800652e000001e3c90de8d000000f26b03cf700000080090b507000001530f133a20000018460042fd000000601e2942300000251e714dee000001771403701000000d7e408b01000000c9100c2960000010e09028ce000000d25311eae0000023c750bd98000003486f068610000003fc71215000000363050ed8800000285c8029fb00000041490d069000001228b0b7e7000000c4c002cf4000000aff7157610000017b0e07cf300000429a20514e000000624d0f051000009a06514e06000005410f06a630000008bf307ede000000ec6d10510000000fb3c02e1e00000084490e30400000169e4085c1000000f8fe076f600000088bc0e4dd00000205521ac30000003620303998000000a51a0835a00000102ef0da45000000d70b0360f0000015ae1164a4000001e49a0c8b8000002288d0adf4000000593f13b93000001643015d69000001818c02a0600000046cf0735000000213b60727b00000164f302601000000745e1ef4a00000113ee0774c00000283ed06ca40000005a160efed000001bbaa0c527000006b1f604e5c0000004a250586f000001132d1d2f00000012e1f0271900000085831016d000001eec509627000001b5e407b4b0000004e5f296fd000001707a1c26b000001ffeb052a10000008ab20793900000105250b3a0000000a66802b35000000cb2911c82000002b97b07e51000002ebae0a41d00000049711ace800000195780c35300000168e3032af000000602b0a35f0000015ef3108ad0000028fed03689000000bfba2d0b700000164ad084d5000002bb2b0679a0000003e320b06800000272a9165a0000003411306888000000a01405435000001380e0e439000000ebd003083000000629510b810000012b850e26500000188020516c000000526819e050000037da915b630000018f860449800000090e509397000001139b0bd39000000eaa1033070000017ff2116f600000189010a8ab000006194c059cd0000003c0d3b0e40000017ca90cb2500000190f10419600000080be0dada0000014c9f0bab8000000f1e602aba000000d163145f7000000e77e0a02100000245ec042bb000000adc5112a9000003bc6d212b200000214d9092260000008f3706841000000f2850cacd000000e07802ed00000006ae40e0f7000001a5a90e99c000000e0e2058fe0000004df70eba6000001c4cf2e7f700000625af03ae7000000742a08a79000000f8e60dcd3000000af0c0299f00000159db1b037000001de970863e000002686b0f22c0000006d3d104c800000155140bacf00000168c3025fc00000046290d44500000166f207fff00000163a203032000000837423a780000010f2b09efd00000511640ec9b000000512911aab000003751d18153000002ea0303dcf0000005efd04ce4000000e9fc123d6000000df4802c920000008a170c16c0000019b400d14200000110cd0597b0000005efb49472000001d2ae1dacd0000018baf04c24000000751107644000000dc64093c700000086e90463a00000120870d8ff000001cb5d076540000024c6d05ca5000000612b2ad97000001fced134b10000017f28026c9000000455a08a6c00000101710935d000001902403d30000000e5b31e930000000d73508967000005d27604b0c000000732e096e1000004630b121820000020faf08d62000000b6310701700000152960fb8a00000160c803745000000767b0fa320000013e2a0ba780000019a1a03ebf00000051e32cb41000002454f14311000001803a038000000016ace0830e000000fc0913fd6000000e9fe0322e000000a6fd171d400000239ae0a7f2000002a44808d0f0000003f3219fe50000021c810f1b5000001741e0340d000000699209652000000c68e086fd000000bb29039920000007d65196f900000190620edd10000014ef00428b000000b14d0e2f9000003163710fe20000029ec406ace000000874507c77000001351811baa000000e2d6023b80000007cea12e33000001bf440c32200000122ad061b1000000451c248f900000466cd3b44d00000, 0x17916115e10000011943033fe000000a72e105970000012d000a46800000226cb0409100000056f1280fd00000233231402d0000015baa034570000010db90739c000001238c1b86a000000e7a102fac000000962b1b5790000021a7c0a6700000030097069da0000003d1321658000002682e0dba7000001bb5e03df7000000687f08a90000000da3409166000000c52903a47000000a75814fd6000001525315ab100000168ed043520000009643114b300000312491737b000002f03b04f480000008710076fa000001433e10ca8000000e7f202831000000885412884000001bb7b0ca6c0000012c6606d3300000042ac1856c00000366c443e2e000003073904d44000000a01108dd300000176250baf4000000affd04579000000f6cb1d8070000015fed0975800000215380c1a70000006e9014b6f00000197d10e2b30000028bc002a9f000000500c0d08e00000144bc0a6290000011e7e02be90000007fe7321c9000000fecd08d76000008bace03da20000006a180fcf700000282060ca45000002f32c050d60000006c0307d0e000000e93514ab4000000dfa0027930000006a2b10bd0000001cee50dc9f0000016bb506cd9000000487918d24000001840815e4a00000219c704dc70000008dbe073c2000001358407c4b00000092b3030b1000000d0860d798000003b4d607e1600000298c40b2d70000005b3d3402b00000251c10e86f00000169c6054390000005c13088f7000000d62b0856b0000011de205c8b0000015a1c11483000000ebc409b770000039068044820000009bb60808a000002e2140f017000002311003acb0000008d3006d390000016ad012fb8000000f9280394c00000071281062d0000019fd40d28a0000017d7704cad0000005af8240620000027d9331a74000002396a03184000000a0ea074f8000000ce790d389000000cf3002b2100000107e70e721000002414f07ef90000059097093a50000003e8613337000002160d0dd45000001cfa3025f600000050cb0c750000001458709a30000001196a03a94000000a7031671b00000139c20c716000001e90304dd600000064980fcec000005902e12e410000034cc3097c6000000e52109564000001415915be10000018d1e0219e0000008ada0ee39000001af71073b100000184dc057bf000000adf70c40f000002613c1bc9800000370a903b8b00000091de09262000001645110ee40000009e2c02b91000001eaba1ef8c000001c48f0ec4100000210bc083ca0000004e9711c0400000190b90daa7000001491102935000000576d09633000002dd5709bf2000000dcae0321400000074991a4e700000131680791a0000020cf8044b700000090a20d760000002e03e0b83000000451e804f9a0000004bb604a7900000118791d0ff000001168c0309700000080b30c4d5000001deaa0781c000001f3cf0bb3d0000004f1e2573b00000181b818726000002fbc00489900000090c50700800000150bd0d6e9000000c0c9031880000017dff10cac0000064e7507a67000003dc8e0796000000045d62983e000001f10e10d8f000003465302c7c0000004f6e080ea0000010c8b0bfda0000019f5403332000000af761db10000001509d0b48100000627310445800000043ee0bf2800000244f8150930000022120053b00000008a29061c3000001262a0fb64000000af1a02f130000007f140ba41000001695d13ed20000013bdc03eff00000048971115d000004440c159b700000167f2026b800000127a709e03000000d09c0f7fb000000cb3e0304d000000e60014dd20000017c620b16b000004a34d0f783000000405021d6400000228a71221e00000130620300900000061b70d933000001604e0b641000000dd6002407000000bdd6133bd00000116b70bae000000190cb0440e000000e4790c2e70000030dc523ccd0000021a88090e30000009523075ef0000014e850f44100000124e0026120000009ae40c42800000162880be28000000d882068cb0000005ba20e30100000195be1a254000003524404d40000000767b0bb0600000148fa0bd74000000c13a03a29000000f39d1adba00000194460c592000002a04e0825500000066741b8b70000016b070e1c90000014de002f1800000058bb1067300000275e409726000001b85402fcd0000006752431780000011cf909769000005a9f005b3d0000005a050b91d000001fdd10bbd00000062fe904c1a0000005c3106110000000f28f10205000000c18003b3e0000009add0af6d0000016403099800000017fd80b8600000004b38278270000014ba5157df000001d76003cf000000082e707ce20000017c7f09a9b000000a49803042000000bbca149bb0000021fbd0912e0000020e52056ec0000006b8e31a720000019d8a1250b0000011df302ea3000000573708830000001215a083af000001537804ae5000001aa231c9c9000001390a09029000004449305493000000522108f4d000002512716bb70000036ca504e2300000070f005eb300000105110f443000000e492044800000008f851aa1f00000127ed0bcef0000011c9e0456a0000005a1d2bdba000002bc7914f7e000001fc1c0381800000113d105dff000000f63e13c57000000ccd20307a000000a1f81ed9300000206520be6c0000056f480621700000065b11ffa9000001f106129ef0000016a720424500000064430b6f6000000f70e09820000000fdef03fa600000090c817ca5000000dca0151f200000182ba03a220000008c072a1b8000005251624fd40000034e740599e0000009123057d4000000f1cb12d1f0000010d9b02f1c00000089830d74500000155c4087bd00000105fa07ab000000057b3136670000024dd22717b000002ab42046a10000009ff50923700000135500c396000000a96c033be00000116d712ece000001a42608c5600000248cf0e4370000007847123ce000001c53311e86000003aa84046490000004d0d0ae0300000161090912d000000c523030090000009e32329ee000000d45709b050000038ef20476700000064640dc240000025ab00bdcb0000028e3903bd50000006c2105048000000ed9423cfc000000ac360307d0000009a1b100d7000002dbaa07d0300000199c807d75000000561d1a6ab000001a35711730000002efc204a4e00000081bd061fd00000159320878900000098da, 0x8f0d00000116b307e25000000599c11c0b000002416f2a7f2000002765a057f70000008f730a8b200000138c60c63b000000916203026000001097a12bfe00000171950929e000002b05c1451c000000874b12af1000001670113bbf000002593303e530000005ed70a1a9000001a2ae0925d000000dbb8033070000007de32628d000000d0c90b415000004d22d04a73000000467a104b90000024fc50e4cb000002d7c3046e80000006d4e05071000000db8332ac50000009ece0318b000000a6190e8860000024ff808223000001c2c8083cf000000597e1f169000001848d112ab000002de2404a090000008ca606918000001369509a0a0000008dbe029a5000000b80a0f770000002dd69091e00000036cae092bf00000040f52487000000250e00c74a0000015ed6051a20000005d630b18500000101cc08a32000001545004804000000ca1d11ee30000012a2e08710000005937e03afb000000940c081a100000303da0ff0600000246360411e0000008b4f06c0c000001d855138c2000000c8c802fb900000082f10d117000001724f10781000002b592055dc00000045154113c0000032ba41cdcf00000212a103262000000aa77096c100000123ec0d2dc000000992902d9c000000f633106b40000025398083350000039eaa077be00000067eb13256000001560c11f1700000165850293c000000627909d8d0000010ae708f42000000e334039380000013d031b5490000016a5e08fd50000024ec404a3b000000571e0bb7e0000044e1a15c4f000003a9f60aca500000082dc0c6e9000000e03f0fc8400000123de02e14000000f05f0c126000001900307d22000001cb2304f430000005bde0c22900000290571ac370000022a8003f9d000000a83e09e03000000ddb7121af000000961d031eb00000208c9137b4000001792a0ec32000002bd2c09e8c0000004d9120a9000000220250ed6400000212b402f5c0000006fe8071e5000001ac8d08bf0000000eddb028b600000077531deb300000103e508c2e000004265f0549c0000005a440afe80000023e230f3be000006ff7804acd0000004e120551d000001402b112bc00000175d503b8e00000072250fab200000199ad0a0ab000001ba611754f00000057712432d0000017a44389090000025862036060000006c3e0611400000123920b2a4000000963902aac00000093ae0d4ea0000035afc071ad000005a9f6060370000006fb91d61400000172a710310000001f0e002c34000000486706458000000e7280aca40000019299038f3000001082726bb5000001084e084e5000003139104a18000000572e08f1b000001eb941216600000211c205a870000008f6907de000000104000e51d000000bb6a03e240000006c5b177c0000000fb650ed58000001d42b037fe00000048671599e000004725a12fd0000001763b02bde0000011cde0a5db00000111911c239000000b05204171000001156e19297000001809c0713f0000042b2d05a4900000053d7273b900000153810d1b40000016fb40416c000000959411555000001ff190cdfe0000010ebe0256c000000cfbe17dc90000011c220b8ca000001ebf603e280000008be40c4ce000003f3e4240eb000002cea506110000000650207e8400000110bb0c1f7000000ce1901f40000000792e0c6e50000016bf10c883000000c6f607146000000546a15e5200000250231b07f000002c0cc064a00000007d3e097c6000001005c0f378000000bc7202b9b000002cdbc2cb12000002aec50bf35000002014f0c3d10000004976180b400000149390ccb4000001709d030b90000004c1909b9100000192370a09c0000018d1702e6c00000085131a14e000000fbfb072d400000ac1c2075bc0000004fe40c2b8000002b24c0c3090000051ed4044bb00000064f3052f500000148fa1099a000001187b033d0000000cb7f0cb79000001880b08dfd000001827206ac0000000617d309b1000001d0e5209a7000001d89304c3000000086500b6a2000000e09f0a9540000008eee02bbe000000ab5f0fe1500000231f90bc89000002031806104000000486f1c1df000002119811e05000001876e02cae000000438407b6c000001119d0a520000000f9e80880c0000009eae13f50000001173707d5c000003f68704d980000006cda0858900000369e51f484000002f2130553c0000007a95064830000012d020cd46000000ed35035df0000008747168f5000001217709709000001349d041da000000580d5ceed0000029b511479400000280150541d000000d7a60704c000000cff1151c9000000fc0a02c58000000a2e519284000001cdb80a7650000035708085d70000005fb11b0410000034ca41636a0000017e6c02a64000000586b0a1d6000000e02a08875000000e4df055d800000085e2165c60000011fd8091fb00000179b103c820000006bfe16a2a000003878b1ad00000003ebf2053d20000007f4105e2d000001084114a0200000127b50282000000076d70d022000001f2a91250c00000109d3073210000005fba101f800000293f5327f300000225da068e20000010b5d0c6d1000001758e13881000000afc0044ca00000109d81b69800000193f8092ce000002a0450c6bb0000007b9c1413a000001ec7d11c36000001b5e70367500000054af0917700000242d20cb49000000f1d103aec00000073a825f1800000172cd08623000007a0ce042820000004c2c0f795000002d13f0e7c1000003f02f048020000005bf805bdf000000ec521eeed000000fc1402b37000000d2cd10851000002635e0b4310000015d670775a0000006128277cc000001a9d211262000002d69803d4600000080b207ff3000001010309c6b0000008dc70291a000000c7520c2f1000001f3b108be900000342e50b6390000005b9922041000001bead0efd400000201f5037970000005c6108ea1000000ed5109f890000010ac309d3d000001873a17fd2000000f15a08fb300000320c1043e30000005bb9088610000059b8b0e5db000002d69a03dff0000006fce057dc000001cc450cef2000000c24d035c100000076470de64000001533e0fd51000001ca0103f40000000476e4197c00000236a6126d000000168010331f00000122ee08426000000c76510830000001204502e9f000000b21b14a16000001872709fdb00000364160746c, 0x2725d038d500000083fb06b5700000116b4086520000009ad503095000000afdd0ba700000023f4e084e2000002fd760b15b00000058292cad00000019d4d0c57f00000220d70344500000058dd0a87e0000011f1209d0d0000016002084c2000001f38c1231800000101d509c0b000003ad330471c0000005c56085b2000006f9960d12400000469ae03c27000000602f05a5500000188d40c67f000000b3c8032ab00000062800d67f0000013567111bc0000019f6f03b830000004a233bf6c000001f757107dd00000150ee03aa4000000f50d0905d000000c3c70e3f1000000f67f02d05000000a3e111ef1000001dd340ad9200000367b30623300000054e51519a000001bb080f35c000001b59c02b130000004b4b0d6a9000001637108788000000abb802d1e000000a4e212c3e0000011b2907f7f000002dc0a096e4000000642f0ded700000407841ad2f000003fa560975500000091ef06c9200000104f7126e5000001091a02da7000000810f0caec0000018dac0b667000001139804d80000000b0300efa4000001ca481b132000002db5c0395f000000b61d0ade90000013c51129df000000c41c0368a0000019ac114f39000001cec00b432000001e46a071f4000000632b19036000002698c0d6980000026e4b02a0c00000051f007694000001c5a508aeb00000125b5025f300000064ef1fb13000001040508279000002c42e04e9900000057150e690000001dda50ddfc000008507a043b700000052e3057950000013cdc1dc510000014b4a02af900000074fa0defd0000027c290938b000001f5ce06d310000006ebb44bbb000001a2981e64000000283e504bcd000000b9e607cbb000000dc570eddf000000ce8602ca9000000a72b11c78000002fd85086a8000003e74e0bffd000000494f1cca0000001798c0cee500000175f204db300000074f30737e000001b3de0f9e6000001e5870347b000000b8ae30b05000001a97f08c750000037f4e063d900000047080af1f0000024830168da0000020e640653a000000a1d806a5800000136610f26e000000c8f10423100000072d91545b0000011d4110ff2000001729b04de500000041cd15f140000035fa015ce6000001e8da031c1000000a26009234000000eabb0b81f000000fa63034f900000186ce146f60000016fa4076ee000005b26306d960000003c5d26d2e0000016b560d2f200000194aa02ed5000000774416e210000017b510ae51000000d5e702305000000b52b11bf9000000eb310934300000238b6057f1000000dad21312700000308641cfc1000002202c0ad3a000000972706bf200000119080dce80000012d4402bfb00000094d10f460000001d3e9174db00000112fe05a0f000000510f196af000001aece3ff7e000004718203bfe000000929d0757d00000117110c97c000000bb7102df300000183601b571000001c91707ee800000271cd0bbb000000059590fe64000001839a0acd700000179ca027e70000004fc10b9dc000001356f08d01000001303603c0c00000081b42567c000001382708b81000003be670825000000054cc0b080000003dd410f4aa000002f80f056930000005dc206580000000c66118e71000000bdf3033cd000000c0000b13a00000189de089de00000140a9073b8000000649a31dff00000160ea1716b000001902903a3f0000006da3072e10000012cbc0a0dd0000009cfa02c07000000c80e0e4fc00000200ad07c98000001ec2e06d22000000606f26c71000001d41115fcb0000016b9a02991000000495f07886000000fa8c0b86b000001ca250418c000000c6ab1a4df000001274a0a7c00000061d96044e800000065620b1e300000314191b9a4000002425b06c6000000086640691c00000149ef0d80d0000011f71049920000007cd90f74400000124970aece000001c2cf0395900000057533c040000002dff815dd20000017d58042f3000001f71906fa80000017ef42284a0000017009037fc000000b50a1d2c5000005213407f3a000002f1c806bb500000040f820c20000001ff7f0f183000001aa05038c900000056cc0db08000000d86807d72000000ea4503b3b0000007e6d16bf4000001295e0b21e00000154fd04642000000c4360cdbc000003492010f970000022b8c050600000006ee708a6d000000fe540d5ba000000d68802d0200000080dc15d080000015d9c0c70c000000fdc607147000000514613dd000000329db2cfc1000002234c06290000000a17c097150000011c000eced000000a917069210000019a6a190d30000014c1e0932800000237eb0c2df000000605b1861e000001e7130f65d000002b40002d3b0000004220096950000010b77075f9000000c3e5026ee00000082a248683000000ea5e09143000008b43b03f9e0000004cd10d980000002564b0e468000002d37806199000000ad32070ec0000010b9416952000000e7df033050000006e360ccfe0000020da70b8d20000016ccd07746000000508c1b2d800000163a710b1700000272a604b00000000800f06f39000001421c084db000000846c028a1000000db2a0fb2c000002161b0a48a000002d3950eec4000000509741da600000294ea0d45f000001ce6803ab40000004dee06361000000de7c0ab1f00000113c20467f000000eebb120a7000000f1f90a26800000365c00550e0000007f0e0a2ed000003c53e0e6cc000002402f0391f0000007cb205adb00000100d40e677000000f5720387c0000006410158c80000014ae20bc8600000213f503a8c0000007630252ce00000337121a2b1000001700f02f190000009a9e08e16000000dd890e6f4000000a2230304000000103d70d8a300000200300c1a0000003098a076fc00000047f2132f0000001b1260fc9d00000159ea030920000005fba0e854000001ca2807eae000001586504492000000e05216d7500000133340ab9a000001e60f04c2e000000854b0bfe00000057c71128c900000461930b0110000009d9b0888c00000119f822855000001a5ff034a800000089c00dc2a000001dc0307b7a0000012a83047060000007b530c5d900000246681f1110000030b6405f41000000805407e8c00000105650d80e000000a5a7025730000014a3b1d7210000019a5c0cf060000021aaf0a6ae000000699b126b0000001ecda1415c000001861e02beb00000, 0x9e4502ac7000000ecf30e2e900000210aa0ad72000003d8ff06b9c0000003e6618d4800000186ca103730000014ceb02c1100000067301206600000189f507adc0000012197066bd000000d2cd13a9d00000165ca0b0ff0000019f3f04ff000000094a60b2190000062a83114a40000030bde0986f000000cab50bb3b00000123351629a0000020ab20295a0000009d5f0e05000000237530900900000145f70433000000081340cc5f0000028bf02916b0000036d5e062e50000007efb08bc90000010b620e59c000000b14a02abe0000013c0e1901a000002214e0d14e0000025496081ba0000005d4c1388d000001a56311dd700000144b002a7800000062c908269000003ef1808688000000f016036c500000076ea2f43d000001aac6091310000021ec803d5100000058310a6780000031f3d0c1620000054c17063660000004bd806a8c000001280f14cb2000000f9b102ce500000072af0fe52000001b77607115000001d2e30875e0000005023184b80000014cb623e790000024e5404551000000793d0843200000155f70c6910000009a5702834000000d5490ef2c000003a2ce06866000003a79908ef600000056e01cdb8000001a1e9119ae000001a34403761000000609f0764300000115d50a9bc00000177e0052b7000000aba01df3100000106c20e6ae000003fc8d046e70000004cb61283a00000237851b865000002b02603ee00000006970053a000000114420de9d000000d56a02c46000000a23f0b86100000109781aa32000001210c0448d00000059b21186c000005089f132840000014e1402784000000cc6d0a257000000f3800c427000000d76903c9a0000019ba21148c00000157f20a272000003ff5d09b4300000051ef1bb80000001bd9b0e03c0000013c1f0319e0000005ad4106530000015deb09ebb000000ef5b02a8a000000a507196a6000000e76f08bbb00000295c10545e000000deed0a94a00000345a33a3f5000001f33d076d40000008cc10616c00000111c80cc7c0000011612022f6000000855e0e3710000012edf0a2d2000000f07306e8b00000054b2129c500000163d51944800000459f303fe900000068cc08d440000013f180a2570000009992033ae000000daf71c0ed00000169710f5a3000001d96c08c380000005c62153f800000194860b64f000001646302bbc00000052100dfe4000001d5870986e000001c76f035a9000000753330d0f000000ef8e07f69000007e3520a0ae00000048e70ca3d000002091510266000004126b051f100000065310648d0000016a36163c2000000fb0d039f3000000bc820af8100000270bb08315000001a05b07d1f0000004fc4265e3000001644213fee000002537704b3b000000761f0ab5e000001296d09c2d00000088b302b53000000e7081040000000242140a322000002aa230620f00000070902f7960000019c681c521000001627c0287e00000047c40804b00000108c9080b500000176c904d29000000d9131d952000000e1c4094d50000044d0b044150000005325091f1000002a18316600000002299b06768000000935e0614e000000e5c811687000001504206a55000000c96d2352400000139520b6c4000001343f03ff70000004f3b1f3520000028d40147b5000002362d034ea00000115cb063cb000000e02313216000000ab4902799000000c0e9196fd000002487c0ab080000055d57052db00000058f91d99500000222fe0dde5000001ade4042930000004aab0d9300000012abe07d990000013a7003641000000953d15b84000000dc240d2f4000001fb2803bd00000006fcb10603000003b5b918a260000034c100500000000069de06dd2000000f5c3148af00000113710311a00000088910df46000001bc0e09c8e000000f18e083fd00000063200f87a000002133e22a410000023d1404d42000000df7d0add90000014b420efda000000911e03b60000000d10b13311000001cf590b4eb00000324c40f7490000007d1611bd50000016f360fa5700000245810340700000052720b64200000132de08578000000d3af0317c000000abfb256e6000000e8110946b000003fe74051e700000046100dd9e00000285780b9fb000003d5a904ce80000006cff05661000000e4a51531f000000a81c03a07000000b6360ec65000001cfdb0b08f000001d46606e920000005e8e18e7f000001c70712233000002137204b5d00000085800789f000001b80908cc3000000939602779000000a6f50e6c600000415e609b680000036ab8081dc0000004b813d81c000001f6f81109e000001689e039610000006fb10a59e000000f4ac084d10000011d9f06598000000dc901179a000000e4b609ce7000008fec40411c00000064b808a6a00000351d31075500000218fe056a400000091fa0978700000140d314649000000cd6a02d670000009a000bc8000000154ff0fdb4000002b5c9050730000005aa62f783000003705314b47000001802c0343b000000938e0b07c000000ca790cea9000000b791027a4000001448912dc8000001e0db09274000002c3a805fd600000050df1d21c0000015fee0cfb70000018909029a500000070060b46b0000010a4c0d34e000000ca95036b0000000fa52236c500000171dd0e44900000247350527800000078090d697000003d0fc17275000004ee1d07aae000000917b08707000000f3f716fe4000001b9c302e4700000091e80c3fa000002958507d51000001224204bb30000005b250d915000002f9df19f9b0000025bba05976000000984f0b5e700000122d10f7e6000000a44a03a950000026a7a183be000001aa0b15ea8000001f58b0929a000000607b1e0de000002715e0cda40000023a25026910000008d42083af000001a43509124000001270d02d18000000a3851c84d000000e9030857c0000027edc0486a0000005067096fc000001c6900fd29000006394104e2b00000059b806c3c000000f3dc1265a000001103a033490000008b8b1315900000148d3079850000014d410a66a00000052eb24ccb0000013b4939c0e0000023490038510000007c1807d02000000e5740a2790000009e350359d000000c1530cdcb000002d525072d9000004417e081430000009e471b7d7000001919e138240000018483027700000004aad071110000011edc0fd7e000002a6b103369000000bff2⟩,
  ⟨0x3509f04faa0000009ab408a1f00000182780c693000000a17f04268000000ee9719ebe0000016e8c0987600000230d60a64f0000005f8d140560000016adf0d189000002416e02bcb00000045ac0bf9200000159cd0a277000001234302dfb000000725731935000000dca60a1fa00000a5531041e8000000693b119f70000027b7e0c49000000404c70514900000069040728a000000da2114c0f000000c92d02b610000007eaa0f6b7000001f1eb0ec090000018a670667c00000048c91b2df00000155e51c1480000021ebb056d20000009eef078d400000125d90922e0000009bab0271e000000a6230e9a9000002c65f06f870000028fea09e99000000523a5980000000251a20eb41000001512e0460200000060b007fde000000e41a08eb10000011a120468f00000193051183c00000113af099060000032128041c900000073aa083e8000002c45a0ff25000002ff03049c20000006abb06c910000012c59159e7000000bcf2039d400000069c10c53d0000019e0e0a9d60000018b6a067e000000061ff201da0000021b191f96b00000180f00335e000000a90c07cd8000000ea170f0e5000000c72f02e57000001072b0daa0000002e3e108901000004709007db40000003f7e12708000001f86f0d0fd00000170b6027b600000050670d578000001540308df7000000d7fa049d5000000a36c145f70000011ac40f014000001bc030493500000069bd0fce800000602a7169250000037f4f0c67c000000f1ba07666000001780c178db000001acc50265800000085490e661000001a84307767000001db4603ede00000081db0c96c0000022e251a816000002b3a8039ae00000090a707ed8000001ac7b0ee2e000000ac44026f8000002719b1927f000002b9300de4400000210e708ce700000051f01377700000191ac0edd70000015387027e300000050460c8c400000253f60824a000000f71c02c9a000000708529b550000011ef1083d000000202dd03fde00000068510b02200000276820d9fc0000046ecc048f30000004e7805119000000fc291d44a000000ffa402dc40000007bbd0c3d9000001c3b3090a8000001c0220b1e200000048891e68c000001427a181040000028a790443d000000916708641000000f2a30e6f7000000a6a803acf0000015fe00ff76000004d4ee06bd80000032c1c07f3500000045142d4c6000001a0140fa03000002684d02d1e0000004a0707109000000fcc80b1dd000001a480033e1000000afa21fc1200000108fa09b2f0000053bdd04eef00000044360aa4800000250fa1398400000267600584c000000ade50506a000001369d11cfc000000bfe802a0800000070050a69d0000015ee814a0b000001255a03dbb00000041a114a44000003c3b91283b0000019153028a0000000d6d60932c000000dd73135de000000f51202f1a000000eb9816d96000001634d090eb000004d0ad08c3b000000450f1dc2e000001f6c00fb950000017afa0288900000053a40d4d400000156670c7a300000104010235f000000a11511f7c000000fc520951d000001cd62042f4000000c0d509c54000002b938234c50000026b2c07b590000008e0d07c400000011ce50bc890000011228024d90000009d1d0d3810000014fd40b707000000db5d05def00000077e3105fc00000167d71f8aa000002f71805b7d000000647f0ac250000015ab30e748000000b76b0326d000000f5d51a92a00000167490a0820000029f9d0b2020000007b4f1175f000001b8250d0bc000001ac7802df000000050ab0ed88000003102f096ed000002ec34029a0000000706833d9d00000108230990c00000555fb054a90000004aaa0bd2300000227fb0c5790000090a560449000000050d805a1e000000e2c810ad6000000b8ea03f62000000929a0aba60000013fc507bb70000011e8309d6c00000045252c7d70000018673158c6000001e0bd03e5f00000077e108cb700000111520a1e7000000905d04048000000d3a0192cb000001a5e309a06000001f30205f16000000735624471000001dec013f9c0000013c8f02ea500000049450a04c000000fbb5080480000010b3d0475d0000012ecd1d311000001284a0896f000004ad0d0504a0000004e650afee0000026d501520b000002a90b04e1900000069d104c04000000d97b101eb000000f23e0406d000000c9101b0c00000010fbe0f7600000010de104a06000000540b2941d0000023cb0153fd000001b30f03c39000001502705bc70000012de6168e4000000e27f0389b000000a718189f30000028f400cf29000005640f0569c0000004f171a59100000202e713d02000001869f038e900000057570b318000000d07f0928b000000da7204c2600000096b2138310000010d7e14e2b0000016ffc048150000007a761ae620000042ab51d94d000002a375077c800000068b30525e000000e11614181000001243b03320000000b07f0c760000001b90408644000001299b099820000004c9514cb500000243022786d000002a2e804e670000008d3309fd8000001216f0cad7000000b6200378000000100f8120ca0000016563082c30000034922101ea00000086361479300000218f815147000002742a0375b000000596a0886b00000156a509584000000bbaa02bb5000000861e35048000000e2ab0b86d0000037d4703fff0000005c411004e0000023cf10b87d000002c0850384100000061e104fef000000e29520c42000000a16e03afa00000091b80eff7000002a4ca08faa000001c2e50b04a000000570d1b8890000015db31162c0000039e6c04f9200000089d30623c00000149090945d000000a0ac02c7400000095710c1070000031a860a8b6000003a8de0a650000000422324048000001ebcd0bebe0000014d5d04094000000748b09d0c000001039c0986000000108aa04cc60000011129162fa000000ff200878a00000591c30405c0000007e1d07589000002e8ec145400000024cec04ec0000000ae8107774000002098b19bf20000010e01027f400000070990d13200000184640fde6000002c3bb04c7f0000003dc0842b6000004b2a316c530000022cd3033c40000009c2208dd7000000e7270c86700000096cb040ec000000f00f0f5f40000024ea1083ad000002ff3405edc000000648b13b29000001775b13a7100000195ef028a300000057f408de4, 0x281f000000b3a50c69d000002e1880b74a000003366e093c90000004886293600000022dc20cc660000015060044e100000068940922c000000f6ab095b0000001909904831000000d3dc14346000001180b09d660000041d1e043030000007dc607be40000034a691001b000002d8e903c3f000000b679079d5000002f60813943000000e4b202a99000000705f0cf440000022be00f075000003b6d1067eb00000047bd4f1c8000005577e13f340000021793034ad000000adbf0c010000000e9260de9a000000988702ad80000010df11270e000001f7a10a3e20000039424067f200000052961316800000161c410f920000017c0402dc700000063e20a31a00000107dc0a05d000000bc9503216000000d5c91aae3000001856e096b900000261a2059430000005bcd0a12c000004627e17eee0000040c1c0741b0000008879094e500000102e80faf5000001111002e1e000000c7e20d1320000016a8d07c9800000143f904d850000005ce80d92d000001e951281bb00000281b404b87000000a76d08ed7000000f66c0f0b80000009c2603877000001a5fb1223f0000019b0d0dbfe0000023dbe0a66c00000059251a31b000001cc9a0fec4000001b6ad02890000000a03107038000001f01b0974e0000011f89024c900000070df1e74e0000010424082930000034de00641c00000057e10ad5c000002bf510dedf00000618a204638000000538904d59000001218b146520000015dd3030d30000007054104f1000001675e0a4b700000193010ea820000005a7b1fce300000151e92fe4b00000275870339f000000690c07b7c00000102b00b4190000008e6802aa10000009edf0d56d000003752806eb100000508a005c2c000000671d1d90d0000019ec81138f000001944202a1200000050b4068cf000000ebaa0bc690000020b0403756000000e24021ead000000fa9609c15000003804f045d300000076de0996700000207c5108d1000001e2b70622900000083ef060e00000010d170e903000000b0d6038e70000006e3f11161000000eccc0e252000001b42003a0e00000043de18aa8000002fe2813ae500000190fa02daa00000156bb0ba7e00000146651385f000000b21a0365c000001175516072000001bcce073ef0000043e38058980000003c62256e90000013efa111290000016b840399f000000765a1787800000198150d4b200000101df02968000000cc1914a3600000141ef09226000001d3fa0469f0000007f250ade10000056a00198c80000026354054df00000064050af870000011e220b75b000000caff0223100000080000ccf0000001906b0cc59000000cba6069890000005d6d1814d000001d0a620f8b0000028c860669200000069ef0a5870000011e7f13e5d000000c2a002c75000001c89e3bf3500000225250b58600000208590b7b500000050ea1b6fc00000141250bb5600000162a6026eb000000579a0b014000001c1820b8ce000001ac0102c0e000000e0c41bae5000000ef8907e3d00000b6e70055d200000063a90a1cf0000025e580bbfd00000479d80386e0000006849049be0000017ba211fae00000137fb03fba000000f6540b672000001d1f60920c000001926807994000000579237a41000001c1911a294000001ee0a04a7b0000007d9a09d600000010c6c097340000009ff502bd2000000aff30dddd000001f0480977f0000021a6605a660000004a6520ea1000001b951122b4000001985002d6c0000005377080cc00000110570b77b000000fe06061460000009b991259c000001194209b1f00000406850488e0000005ad308aaa00000341d818a0c000003b1fc0556a0000009129064c2000001199a0df0600000107c703dc100000089501cf3f000001215909c680000012c8303ea50000006d7d4a9dc000002541517dfc000001e98303c06000001069c072b5000000e6ff0e2bc00000103ec02747000000c5dc13784000002016d0d20d000003e8d4061dc000000620c1a0d30000042ea91488d000001c18b02e340000004c5f0a112000000e58d09be9000000e45b0557800000081f213a6700000133530a65d000001c16f03602000000637f0f0f30000037ed1173b00000044b08056830000007f0d05334000000ebd5115c70000010dd50218500000084ee0c2b6000001e34f0dc1d00000112af089140000005de10fc28000002cfdb2dc79000002567206cfb000000c6390f571000001820b15624000000c1430481f00000160ae1a4980000017bcf08d33000003b1420d3f60000008182165f6000001d4330f504000001be590308500000049c909606000001abe60e197000000d2f1031c50000006d5b3a64c000000f7720ae0400000abd7503c4700000043320f02600000265280c58d0000039fcd040aa0000007f1706540000000ec0f23517000000e47a030d80000009af9108c1000001f9e809a49000001566b062230000008d8e1f8fb000001fbbc10c850000028a5a037cc0000007e9e07d0600000114e70967f00000087af02935000000c7160b39b000002359e0a95700000327a60caf90000005add212f1000001ba120e54d000001bc8d031520000005819092ea000001424d085440000011aaa081120000018a5c11cd4000000e4110a9cc000003b1420535e0000005bd907a1d00000507de0e423000003678a0384f000000676304fb90000018be10c014000000cb3b03b0300000062940c6420000015b151269a000001ad0f046c5000000474d3b3080000020d3e103590000017e3a03bc7000000b3a50849b000000cc8b131b4000000f49002a08000000ce5b12e0e0000019be009bc20000032bfe0769900000054d117c4f000001eea00ef8e000001f995025f30000004ab70d3f3000001764e08588000000c3d402c46000000a7e3121ec00000122200787b0000024d3c062150000006acb0bd1300000423b6192c70000034f350b6a8000000a44206805000001148c12e0d00000111a502c370000007ea90db56000001919e0b371000001233b05ab7000000701d11b2a000001f23b2170900000360fe03779000000ddc1093a400000152f90ee7b000000b117037200000014d7f14252000001a06f0b639000002aacd07e4a00000065b217600000001b1a10c8ee000001ea740248d0000004a3d074bc000001b5ca08cf600000114fa025ee000000720d1ac8a00000, 0x4dff1562d00000216700f057000001d0a802b6900000049310f6bc0000015042088b2000000a69002e7a000000dce612ddc000001335b08936000002f6090629d0000006c230c0d7000003ffca18435000003ddb007255000000d60d0693e000001297d132bb000001221a0306d000000858b0d67c000001cf640876400000128b305d1d00000074190fced000001dd6719f0f0000035f2a03d4d000000b7f30ad9e00000112f20d814000000b44c0390f000001419c19478000001bef20b17e00000263ef08005000000843821f03000001b9f40cad300000254aa029370000005533090ab00000194d307b2400000175b102b850000006636198b40000010c7d07b56000002b9e005faa0000005ea70bffe000002215411e0c00000e644704bf50000005a8f05cf100000197d01f308000001f24e02ad900000081270d1fe000002b16a09671000003210d06f5200000055db352dc00000192ae1eea4000003af8f04e370000008d8707364000000c6530d95a000000b0bb032ca000000a2960e755000002c2a707661000005f1870ab5b00000048ec170d900000192ac0dfbd00000196e504b0c0000006f55092360000012514106100000027aff0359b000000dee62484d0000014c0b084730000037b4b059f80000005ac50b89f000001ee9b14539000002777106d76000000787605c82000001112a1030d000000b2ec02f2100000078a718a6a00000113a50eb940000011e0b0524a000000467317bdc000002b7d5114a6000001ea7b0288f00000097c007a38000000ef530c86e000000fbfc034eb0000014082127c000000165eb091dc0000067653067eb0000003f5b297ce00000173ae0b77d0000013bd1031f4000000798212bab0000021be809516000000ce83027dc000000acaa0fca9000000e1c2091df000001e1bf05753000000b3b410520000003458d18f2a000002b01707a480000009fa50738e000000fed90fa92000000d696025c900000075840c875000001911f16266000000cd3b063d500000052eb0ff3b000001a8c031724000005476703c8e000000760c082db0000015c190cbbb000000d5340305500000155491cf010000015d35089b100000268fb0c46000000052400f1dc0000015f0d0ad61000001b9c90274d00000051530b11a0000014ea009b0800000100f60392c00000092ec270570000010b0a07f37000003d2050642d0000004e120a7c9000002d95612bbc0000036374045f0000000676005af6000000f58412c78000000e3bb02ca4000000c0470b19c0000018df108e26000001278705e9500000064043451a000001531f1ac8700000175da03c0200000067e0068db00000126460ad750000008a88033c0000000bd821132c000002521d0724d00000205cc0ae2d00000062242f6be000001b3bd1bbe70000015ab0028ec000000515d071820000010f0c0b12c0000017336037b5000000a63f24b4f0000010f350aa1f000005c503049a40000006a5c0b5600000035dee1960a000002a028069ad0000007d23079100000011a320cd0b0000014dc604501000000769a13ab900000151440d72600000130f1040260000004a69641db00000278fe136b70000019afe03cae0000015ac907f050000011c9020d8300000169e9033ae000000a5642fec10000040bb007b76000002cd2005d0d0000003cdc3330d0000020cdf0f206000001b07b031ae00000055a809834000000ee1c07390000000d7ba0376b0000006d741635d0000016e700a7ab000001495d037f6000000dfc30e31f0000035f85138cf00000218a704eeb00000067d807dd200000110b80cb99000000d7c102f4d000000a6c90fc8e0000013a870d587000001014006fb500000044411485800000353072f267000002950506e8b000000b1ed08f640000013f2a0bb70000000d4190571200000141e513c18000001b65608ec8000001d3170bdd20000005b64173e4000001fc680d8f4000002b46402a6900000044430a14f0000013dad07918000000cda1029cc00000070de444ea000000fb5e0cf86000005d50003f5e00000049390d5bd000002cc4f0d0fb00000364310956b0000007e5b08b3c000001051c1cd2d000000c8ec026ad00000070910d512000001ffde094ba00000152e4083e1000000511e21b7500000178de17efd00000208d0050c4000000874a0709f0000017f3c0836a00000085a602d27000000d1e80c3100000025f8808cd80000028fa80d39600000051844d37f000003f3c80d19a000001e7b8036a70000004e3b069ae000000cd620838d000001157f0531f000001352511e0d000000d2b50d19e000002eff404c530000007b6e0cd06000005df3c1088d0000027be103a010000007552053b80000012c970c7040000011edb03b900000005f080ddfe00000113e50a65200000217c003e1a0000005ab62a035000002bc091af9f000001bb3f02fdf000000a13208c57000000dc120c834000000ad1302f7500000110980d9bc00000201700c0c500000333ce0923d00000044b711ac10000017057118c4000001536d02599000000549b13a2e000001ad55086ce000000e540055be000000b1d414a0700000127830a63b00000212cc03c530000007b7c0a5e8000006024b125c40000032823086b1000000b9fc08a8400000117411a8af00000143d402b5900000091aa122af000001ae4c07ac000000159ea042420000007323104c90000021be41e410000002b48704d500000008d2007082000000f5670e516000000a52702bdb0000015741138dd000001a821105ec0000026cb20a5030000005014147ee0000016937104bd000001582b027d200000057be06d0f000002a2720a05800000107c502d0900000077ee2669e000001642a08576000002579e040d200000072790cfe2000002a7e90e5be00000475f104dfa0000004f9b054ee0000013c801b2ca0000012f2d0277500000080d70f6ab000001e49807e660000019d1d07f310000005a5219a7f00000187791b26d00000254ea03cee00000093e706f450000011c320af68000000b35f02a250000016a160d671000003a74707cf5000003a4150797900000065ba1dffc000001b0b9111bb000001befd0407b00000057b906c31000000fd850bf2000000175d503538000000db80196440000014f420ed97000002a8df0480b00000049f40d1be000001fb22, 0x661d0a3cb000002bf5b0983b000000ebaa027a60000007e1729aa6000001c80b07df900000264980402c00000062db0aeba0000028ad20ccfd0000046eeb0521500000051da059ff000001057419c5c0000011c6502a620000006ca60bad5000001dfc708ea2000001f6f107b340000006d651a8c20000016a172166e000002af7c03b5a0000008cd207b8d00000179ad0a5ef000000a69502a0e0000012b7b0d2010000045e7f06ec7000003686c0a36f00000056d71d1de000001a54513d9c000001d76a049030000005d98082df00000116ba0b4f90000013b1c0452e000000bd681f8b000000152a10c2a5000003986904b3d00000050f30b3d900000201111b5c10000020bcc041db00000069e30580400000113a70fd14000001010a02e73000000b0ba0ae240000010ceb1373500000124230410300000054d1114e3000003810314d9400000166c802922000000b66f0aeba00000101da0f218000000c4bd039c300000185c715c2e00000164350987100000447aa078a300000048aa21a5b000001e7040ecf7000001652802b86000000607b0d964000001403b0a5e3000000f54802ecf000000e21f14844000001217507e750000020851062df000001819c0f490000002e49f2ebd10000022e290752300000088950673d0000010d040c03a000000f16e022b700000072580b6c600000156d20b059000000f7ec0a51e0000006171100db00000185b618676000004a1ef03ba60000006e780899a0000011a360c2ff000000992e02951000000f36d2387a0000017ca40cc5600000203b9090f8000000608112289000001be260d71e000001810a0383800000051de132fe000001b92308474000001497302ab00000006fb82381c00000112fc07c3b0000086622079700000004c230d60d0000024fe10c8fe000004f503053a200000057ce05a630000010a9a1a70d00000105a5036ce000000c5850b082000001e2f009730000001358b073ea0000004deb3bf070000016391128670000028c19041a400000094fb08f630000014d40091fb000000a16a02e72000000b3f610da3000001c8b70824d000002a2fa05b0700000090dd2a784000001bb8618b3c00000173fd02d78000000486308059000000fa9c07e360000020be105752000000e3bd1ace1000000fc90091dd000003f055041ea000000530c08556000002b74b1a40c000002385606c51000000a41a0570a000001197d0d20d000001543405c95000000da341acf20000018cc20d24200000130fc0571f000000492119ffa00000372971536b0000022e8a031f8000000f03605ca2000000fc031541b000000b9b6027bc000000e9511b5f4000002015e0e5f5000007be78056b00000004a1b21230000002a4820d92e00000183bc059e90000004b150da5e00000103f208b72000000f9d7033c80000009d8816a20000000ddee106cf000001c1610397f0000007fc8138cc000002e3de1acb6000003aa8704b1f0000006ff405b0d000000f2e11271f00000113d1028510000008d010e225000001fbe7099ce0000012d7e08fbf0000005c150ebff00000286c32e6d90000029a31047ca000000b9500c4af0000013dc20f5af000000b93b038f7000000cd6e126d60000019b8d0cb08000003154d157ed000000764d123c500000168971179f00000280d70393100000052db09fc100000132d60b2b1000000d224036ca0000008fe82c09b000000deae0990a0000038eec06fac0000004c1a0fd65000002252a0c5160000032fe7050cf0000006ef70565a000000caf61518c000000b92702edb000000af1a0ed68000001d4af0c0630000017e8a08bb90000007a1519845000001d78216e39000002004e03ce7000000804c07299000001704709516000000a34f0249700000099270e9ce000003c7df07f8b000002eed90973c0000004a833f3e100000247360c780000001459e04e9200000079b70b0ee000001092b081b80000013cd804b83000000d9dd1194f000000ebc50a900000005686e03c67000000748c07e9c00000352fb10e530000024f0c046830000007d07070c00000017b1b0f729000000b83d035d90000006e4d0bc32000001784e12d55000002c6d404f23000000497f3e031000003661711fad000001be7f02bd500000088a1072cc000000efbb0c411000000ab6502c430000011aed119530000021b4308b4f000002a4a70710c00000051301ed6d0000016f040dabb000001918c02d5d0000007fad08d4c0000011c080c3da000000e42f036d6000000d76919f990000023cd90afde0000031f7204add00000065990d0e000000405e4173480000041928076d2000000982c0891200000105221b730000001a97f027d3000000a2dd0c45d000001df3e0a33c0000014f2104abf0000006f5a0d4510000025a5e176fe000002641b0483d000000b5360904f00000157e60e6b3000000bae10326800000348e616271000002301c10812000002718108e750000005a231e441000002cffe0c8ea0000034d61031d00000006a0307a93000001a0cf0910d0000010944027ae0000009ca51cbd8000000ee86072170000030b0003f100000006096092e900000215380ed5c000009afd704d9e000000490c05ce9000000ecda108eb000000f55202feb0000008ce810532000001830c091f5000001783c0d9b300000059ba250240000016dd92301a000001f8cd035d600000078d407263000000f9d10b24200000099ac02be0000000b6570e488000003a5c606a2f000004665d086f0000000668d1b27c0000017d5218106000001590d024cc0000005e1d06c97000000f7fc0c90c000001e768034af000000aba329175000001243608218000002995f052a400000045b7087450000027d9c121dd000001dd21063a30000007da40680a000001167b12019000000a9dd03769000000a2a10cb320000010d27160db000001c15f04ef100000048081e1dc000002cff10ed220000018ac502a3f0000010b6309b21000001069810c02000000e7d80300b00000105b412d9b0000018dc108c2e000005bd330802b00000041ad1a30d0000015a3b0daa3000001783703aa00000009cee1834b000001fc170dd1d0000014738023100000009aa21bf9f000000ef800a097000001d8e203505000000707c0c72600000759bd1b48000000278ea05d4f00000065ff074310000011b320dd56, 0x2c1f10000013a0308afc000002a14a0508a00000041db093010000028e411397a000001d853050d700000088ed0668800000114a50efbc000000c33f031430000008d590e2ef000001059e125be000001b54803de500000044fa215cb000002c3dd0ff3a0000017f680320c000000c97c0bcc70000011cf516b21000000bb4902dfb000001358c18ab300000160db081e30000061b9d07936000000455f1aee3000001553c0f865000001b5d9037d50000009c4728de300000212160ee57000001ac39025c5000000b248235b000000102c209de30000024c4303e820000006f4b0d4a20000053ba21b1120000028996050ef00000073bd08107000000f44f0d4a6000000db6b020cf000000789b0be37000001533f0a36a000000e45906e5c00000051d11358200000213a0294770000030fe105868000000648f08e35000000fb680e422000000a09902917000001776e2a0db000001ed3a0bb9900000251440d94d00000049e31224500000128570b62900000194480286300000048440a272000001bee407d53000001358902f9f000000d6831ca5f000000fcff08bf4000005b6a70546e0000005bba09de70000033ebe0da2c0000050192038f700000060ad0500600000100480e2f4000000c3c003c90000000c5f00caab00000180ad089f0000001524d0924d0000004328451ad00000263e719991000001d5f408f8e00000085940c465000000ed210bbd2000000b4460262b000000a30c0d03a00000262c207c31000002b2a10787900000053a71fdbf000001ed1a12926000001379d02db3000000618706dd5000001223709fdd0000012bf5051d6000000b02016ae100000172b60883c000004443c050c40000005a1208d41000003977b275d8000004c00e04ce100000078f405a580000011c480ac30000000e934034af00000077ba154a90000010e350ceea000001416704b5d00000056924d580000002596a15f5b000001a9d903fc5000000f2f206b7b000000b7540f610000000bbc70271b000000dfa7123ac00000278570c777000005822d07c18000000497d17aae000002ebb718b7e000001a35003ae900000055e409c1c000000cc8e08cbf000000edf1048a30000008bdc1456700000186440ce50000001aade039c500000080260fb3a000002d558176140000031e97057a3000000764b0617c000001073a1de9700000172fc022cc00000089e90f249000001cfe20baaf0000010751059ab00000073c510611000002902a5589a000002937306121000000b6030c9bc0000017b3e0e967000000e2fc04bfd000000fdfe1a0e000000152910a5860000023e30113850000007858143330000016a140de2800000211770337400000046370746a000001507b0980e000000d28205f6b0000006770211b4000001012f088c800000b59400521000000042e5105b100000221a80c9b40000030dfb0619a00000072e6086dc000000f3102c545000000ea7002923000000a06517b2c000002b2ea0a5790000014fb206a4600000071da1fa50000001d654128df000003667e04fc5000000b1ed0694c000000f9440a7ce000000b93a02499000000b2420cb73000001dfe8072cb0000036f8407b9d000000544628aa1000001941d11e0f0000017b520366c0000005596086950000010fc40870c0000011d8b05c1000000178771a201000000fc230c0a700000415af05088000000740408846000003fc2c0ddcc0000027466041f800000069650577a00000159f90ec10000000d454030ca0000007aa90ab9f000001764713f4b000001aa2303ceb00000044e43ebb100000205f2138290000018e8c037930000008291076d0000000c50c0c87b000000dc4f02a06000000d17f11d82000001780a0aecd000004ecd706122000000591f1121e000001dc000d2970000021ffe02eb80000005b260a1af000001187709149000000ca9202861000000a8a817eb3000001ae4a07cd9000002720706baf00000071000a69a0000060db1174bf000002e2510cb3e000001106d08c61000001577010dd9000001318a032b50000008fa40e9b80000019d1d08f930000017fc905ce400000089d2120d2000002b3f92c46c00000296b603cfb000000beb709ba200000101790d9a2000000b429032cc00000174a41569300000188630b6040000023aa408a2d0000004a2215f3a000001c46d0c61300000220fa035c100000053c506fa3000001d29a0716d000001171a029fa000000813416df7000000e4bd0767100000378700587d0000004aac11b2200000258450bf0f000005a4ed04c1f0000004aee04e8400000155f317edb0000012a7e022300000006dc70c7ee000001e60b080470000018ab6076460000004c84292420000015ae81a8cc00000257bd04f02000000b66808495000000e0f00d192000001067002799000000da0210272000002b23f08da3000004210909369000000452b1daf8000001b0dc0bc77000001802f03705000000505c079a40000013ed60da7d0000027315031a0000000c8d91f55f000001601609180000002c650095430000004cd70bf000000027f1e15f59000003020705415000000a91b04f48000000f5670cebb000000c96102c3a0000008a891286b000000f0500d5a9000001b4700400a0000004ffc1bfa9000002b328124db000001972702ad7000000c3f00d9ab00000118ba0dcb10000012b45037b0000002c0c2169fd000001632f0a57200000a7071055a30000003cb02fe8800000188180c598000001d950029990000005b780f3da0000016537097dd000000d07a02d4700000095fc12462000001077409a19000002deee03b4500000086d810bea0000056a0e2346a0000021b81089ea000000be92064e1000001733a0e2550000010c0c02b0100000079a70dff7000001ec3a1453500000133c407553000000538c12030000001ce6d239f600000453e103b310000006f850897900000196ba0c871000000a05d02f3f000000ea601a2b400000170d0097860000021e8212d4e00000064741396600000161700c49200000226d202b1800000071c20ce9600000138f1099ca00000148d002b3800000070ac37940000000e9a80a3970000046dbc069b700000053330be7100000293b10e2e000000323550462600000059bd056fa000000edb210c730000011d3402aab000000a13e0be3e0000019a6d0a39d00000, 0x455d91d89400000218f10ec9d000000a5ac06e4d000001366a11619000000fd30024ee000000814b0c0a6000001d4fc113990000011c120784c000000601e0f1f5000001adab3093e00000345fb03b34000000673906b340000015eb0111670000009a8203a100000013c7b162400000016403091f600000295210da30000000596112d0e000001ee390c27b0000021fb6026c90000005d420ce680000015ab0079ec00000146c6030d90000006953253e5000000e1710b908000003de0606b9e000000546b12870000002e8921024d0000036fb104d3f0000005d740474d000001233b10d25000000f61a02894000000a19f0bb82000001988309ac1000001470e05c7300000059262bada000001a5e4212eb00000171d404f45000000763a082400000016c870a7b400000092d3033e2000000de9d0ff2d000001d9980815100000238f707e9b000000844e20c480000017d652f78800000146ed0305f000000483407c6700000104a709d93000001e26c03592000000e1a62999a000000eecb07f650000082cf404b650000007ed109c1e000004116e171b80000027c6006e05000000a5af0600f000001335b0c6690000013ffd044c60000008b06113e400000130e90ddb1000001757603d2500000053fd629d600000200e0133b000000154b503dba00000129650784a0000010392150a10000012699058e4000000a0181585b0000035a0808f38000002b43c06be60000004ac71a40e000001bb310fe8500000181eb0303a00000048520b048000000e8e3085aa000000c9a903159000000757b2334300000167ab0dd50000001486e03cb700000093fa0e00b000003552a11f5000000247dd06ecc00000097ce093ed00000131280ec63000000d28002b3a0000008a310ff2d0000019c4d0af92000001065b05ea00000004c4015a08000003234d27dd2000002e48106712000000a32f094010000018cc40f462000000ae8903f0b0000016b4a221ca00000177bd0b7860000026fd40bc0b0000006f5f1638c000001f226108ea000001c1e5030a3000000493609c2c000001816a0aecc000000f2e403b5a0000008b1161db40000010fe30e179000005c3560460a0000004751124d00000039df10cbe1000006531307acf000000657e080e6000000d13d189c2000000d4aa029260000006d400ed6c000001d2fd0bd2d0000013cbe065850000004e401c1320000017335129670000023b6804d2500000092c80728800000137dd084c5000000a410029510000009b160f19e0000027074094b800000254c70e9880000004e272f951000001d43d0d59c00000153e60449f0000005ac7080bd000000f49f07c82000001895907b55000000e90712d04000000decb09e4a0000031ade04fbf0000008ea40ab6400000444660f3100000024d9f03c8a00000072e505dee000001249c0e726000000d71f038d200000061e70edc700000127440c48a000001fa99043fb00000049242a350000002e1241c48600000191f103b7b000000b38b08572000000cf2211f1e000000c07902ef0000001058e104a0000001e8d808ad500000364df06ffd0000003a0411729000002a4850f0ff00000210de02f1000000071ca0bced00000171e108d69000000e8e4038d2000000e1b71b31700000124640bc3a00000296d5043ef00000072c20d1ae000007c0c217f2900000320ab0ce12000000fa890a99900000139421c5c4000001bba6025b90000008381105c100000248d608fbc000001558b0414a00000061340ca7d000002aa161d69c000003272e044ad00000076b70733300000135b80c4ac00000093fc02985000001d80d17a930000019d120b1810000027fe20ca0a00000057fa101930000017c431729600000135cc0270a000000456c0716e000002187a07bc8000000e5b302c2200000073921ccab000001c58508417000002094803c2400000067730a2080000027fa70c9850000048222044ac0000004a7d04b9200000106fa147c10000014361032b900000078b90e0d5000001b8fc090dc000001743f0a8de000000628118e800000020cc4248e4000002933e04aed000000734a0ab4b00000126000b3ca0000007ffb03130000000deea0e0670000048c5008ac2000003d6d0087d100000067142283500000177240e897000001f9540342700000048d609d97000001022f0b2680000017bd104e1b000000a77121c4300000128c10a151000002e23104ea400000047300c2c600000217e01baa80000025942049cc000000893806ba600000108510faf0000000b0440313b00000098560db9000000120041f8b8000001802b046b800000050fd178a8000004e7821c4c7000001930802aa8000000e51408c22000000cade11fec000000c4eb02c6100000178b2128ff00000167a00a4c90000043aff07cfe000000408e1f422000001bff30da1f000001529d032ab00000065140d8cb00000126c90a717000000c29a02aa8000000f41f12a1800000152e90acc1000001d0c105670000000b15a0ad91000002bc632161c000001e84906c400000006e19066b90000010a3f0c6fd000000fbd702a8b00000080b60b62b00000166f40b8dc000000d06405f330000004d1715be5000001926e2080700000492f804b260000006bc60a1d60000016fb30b4c1000000a70e030bc000000dd9e237610000018e5c0acb1000002132807d110000009c7e123070000017b980d62a00000149f902a5c0000005c440c3460000023934085240000020861029090000007f7a26f4a000000fc340ac2f00000525e606b82000000484f0b5ec0000026c6f0cb1400000408cc041820000005b0205815000000e601156d0000000d95904594000000d3b80d89e000001b244091de00000145270759b0000005051274a0000001b1bb19efd000002671a0546500000098c30e5aa000001fbff0a422000000a30002c0c000000c8ca12fde000003a5a807329000002bc63066ec0000005fee2cdc300000190e015b550000014507028b400000042730d179000000ebaa07e9800000153c003d00000000dc571fbfb000000efe1095c0000005e16d0544e00000057fa082bc0000023b8e139ae000002c7f906779000000752f05364000000de041056e000000fa3905033000000a422139c10000011d560a531000001606004da60000005c3b289560000026801175ba000001e296, 0xff20000000d7dd05c96000000d0550bb1d000001568407f3200000161e3099540000004a962130600000181581903e0000022f4e06d4f000000804d0d3a100000186e40d3cf000000905d02a58000000c5fd1870b0000024f9907ece0000023f0a073ac000000757833840000001b7c21bb2f0000013cb802a7300000049a408e8900000134fd0897f000001720604b6d000000ec511dca10000010d8607be9000004a07205e500000005b1c0938b000002297314eb1000002e53507542000000867e05d92000000fb230ebb70000014a7503ff20000009963151960000013c720bfc900000143fa05a150000006007224e10000028c21142a5000001dd20051ed000000bf2705a14000000e7f80f562000000ed0f03df2000000d81f12d06000001f0f30fbcf0000044c4a059c30000004a061994f0000039c0b110c800000268df03f7e00000049460a82b000000c9ce0902b000000d95904640000000a9bc12dbc000000fe890cd35000002803904544000000a17618c5e000002f5d823c7d0000046ae704eb50000007def06058000000eb94111a1000000e47702ee5000000783c0d8550000014ae4091f4000000f10a0848b0000006d5c16828000002551e2234b0000027723057a7000001150c0c9a1000001620e10b3500000099520369c000000e33114545000001d73a0a3f0000001ee61231e00000008f0e12aa8000001fa091820800000338e40377b000000515408e4500000147e008baf000000bb3c034070000007cac46ead000000ed1b0881e000002b26a04fc4000000598d0e74f00000258460d95400000321f30401f000000651405aa7000000de951ca9b000000a2990447d000000e7a40cf05000002140208111000001888e0670c00000049f816139000001cf2b149df00000227b804717000000923a0692d0000014dc508984000000bd480269a00000088a10cfa8000003e3f408565000002ba0b08baa0000004c0e30a78000001aa5d0df90000001ac0f068e70000006e000a993000001204e0888500000164d5045cb000000f633197ae000000f19e09579000004708903f8c0000005b2e07e3d00000329e110ee300000209c30407100000075a805852000001df2a114e0000000d03902b89000000658e0d5c300000150c40f7f20000028b7607955000000507f4a886000002cfbd22e3a000001a5bd02e23000000a4510704e000000fd690b805000000a41402ed500000145e310e3d00000208b307d9c0000041a7605eb1000000548a18f900000018b5c0d8690000016e9a02dfe0000006a600c3e400000102d20a729000000f69303116000001aa8128b2e00000243b70b33f000001c63403f6e0000005eec0ae610000057255189130000071333074d20000008afc06c1a000000fd4c114540000015f1802563000000aaa10e670000001b0ac07ffa0000011d4c045d40000005acf0fcbb0000020616160c50000020f420456f000000c03b0c21100000165cf0f30700000088de04724000002577516d15000001c9d013bbc00000229a3088db0000006e7516f6a000001d3d40d54b000001a75e027d50000005abb06c98000001d90c081be000001335602a9400000068131ca3700000109ba08b07000002635d04e3100000055d40c3d3000002361111f73000004158005f180000007acf0586a000000f9f3114b0000000e64902d9b00000084a40baef000001592306ddf0000018c83099ab0000005a5b374460000014218272ca000001bce4042b400000076680770400000117b80c506000000a0ff032ea000000a9bd0b78400000263bc06d31000004823d066e8000000583c1f8bd0000018d4910388000002605302c79000000548106bc9000001339f15556000001873a0431b000000a5d51ab3b0000012b7e094c500000356510719d00000044070ce2600000233f414064000001df9b052db00000081570714000000108c210fa6000000c0a7025fd0000009139115d9000000fc7412efc00000251a003cae0000003eee1caf100000434ad0f5d9000001b2b302b86000000effa0bfef00000109c912cf0000000d2df03138000000dc3211f2100000179dc0820b000007c4b5072f6000000486b1ccb80000017af10daf30000015f5603027000000748c12574000001abc00a96b000001ab5e026d1000000bdbe1483f000000e90c08b0000000219ca042bf0000007f810e54e000004371e17524000002436d058170000006aeb082c400000179fb0b9ba0000010cd80248900000079bf10676000001a1cf0cff200000101c505e14000000521614375000002ac472fb2b00000393d207594000000a6730c49d000000f88c1279b000000c7f402b3600000156d22a24300000219c80ab9f000001d89f090ad00000054bc13c5f0000016ce60d68000000163a802f870000004b510c33a000001bc03089560000018e3a030230000009f0a1daa8000000e5c0099cb00000620a506dd800000059940d1710000020739119430000031121044630000005a2804b8a0000011d3d14da9000000f445040b40000014a570d3cc0000014b6708b56000001a64e079d70000005bb965788000001eb0f320a5000001d02c052a60000007f0d08086000000f99e09707000000914402e92000000b17b0d1d900000245f407b8c00000284f5056ee0000004fb91a24f00000187c5113970000017c8e02d0e0000005148070b700000159a30c82c000000fc8f053ea000000a64d17dae000001787b08aaf0000063afe04360000000729e08505000002b9fd181d7000003eee00592a000000835c0663800000137b40c248000001096903b36000000a6d70f890000001121c0a97f0000014b410487c0000006a4f3330c00000286231bb9a0000017aa90492a000001008a0838d000000cb1610061000000fb3b029ad000000acd113c3200000252c60ab0e000004513e0609b000000506b130ca000002ed7a10a26000001918303a8a000000417d0c122000000d78c079d4000000d21906564000000895617de3000000fffb0af420000018b0f035e000000075061d708000003e8221f17600000319d2069aa00000074e9087d5000000f2d31121a00000147a50284e000000839a0e3450000020c730b906000000ffa00ab1d00000078820f4e50000021f4b4c63600000370c208d730000014a2e0dfb2000002639f1450d000001233a037ee, 0x1a9820549b00000066d02d76900000247fe1cd1a00000161060376a000000d8e608d97000000c8ad107be000000fb3602a790000009f4e1542f0000026ef10bfb1000004142c05a510000005c8013c0f0000024042110460000017262030eb00000046290c405000000ee6b07a37000000d9c5057f4000000a03c1385100000103a60a3710000014c30037c400000074ee136c80000038618193ef00000341b305c740000008253081e90000010e101019400000115840210b0000007e5e14e82000001bbb10d1f00000010c1d0808d0000006a861788b00000203e03fb1f000002a0980835500000107e810485000002148917fc3000000ef42036a0000000f5d31f3e200000192370d20c000002e19a1319800000069b914aa400000196690e4ea000001befb0296e000000496206c000000012aa70db3500000102d0036770000007316272d6000000f0b7096d3000004b406042ff00000048b40baa2000002208b14ad3000003bcc403fa20000005ee7049ab000000ee0833182000000e4b60384a0000007cb0144eb0000022e92096670000014ed00567f0000005f351c592000001f5201139d00000287a9047d800000091be05a6e000001014a095c80000009d5a0277a00000130f90ce92000001e82407928000002f3a10abb60000005e8130097000001c6770f1d600000216ec0405a000000608d06e07000000e6d10ac5e000000f2430779e000001722b12e8b00000108b009a32000003a3c503b0c000000675e079b20000053eb20e0c000000286bc03a840000005e1e06106000001b6060d039000000cf25047fc000000756f0c5100000011f7c172440000018bb6044560000005eec264e3000002202d129470000014f7e0323f00000098b307bb3000000c5310e08b000000deb102d7b000000cc3413b5f000001fbe00e7370000032868069f600000044ca174cd00000282de0f126000002156f0260c000000470a0c60d0000011aa207ff3000000c660033e3000000a384178a70000018aab0769c0000032006050930000005dc60aa1d0000062fff1336c000003e34f07236000000a02d06f9b000000e5c710774000001035b02eb600000093c00f1d4000001593e07f0e00000108e20571900000068390f9120000025efd1861200000318af04c350000008fa809714000000f2160f9c5000000a10b03ddb0000011bf91b73b000001d20409fc1000002454609ce200000063b70fe140000016d610ffe30000018bdb029d70000004cde06b29000002c56f0778900000140dc028190000006d821b2fa000001280c074db000004236c06fc300000054f00d851000001f2960c25200000649af05107000000532c052cd00000129f7169d000000123ee0278d00000062990d0870000024dd80b3a8000002214e083cf00000054832a9ed000001631c2097900000275dd04331000000910a08dcf000000e3ae0ad63000000bf2202849000000cd120f28e0000029fc007e0600000304ae0838e000000511017a10000001cac3107c3000001a2a703373000000774c077d5000002250e1211700000385ec04a4c000000b5482aa69000002052807a7d000002e6fa0775e0000003e390ac42000003e96115e700000032f7507331000000aab704e1d00000100240f02a000000e70e031ca0000006dab10ed0000000e9c40c76b00000172f004bbe000000453517e6c000002f6391297b00000176cc03a5d00000093720b475000000d7590b952000000dfa303a4c000001117912ffe0000015c430809300000812ec06b6a0000003fe424cca000001d8200d5320000017d23035ee00000087030f3b20000012a500be35000000dfc3034cd000000cf3911587000000eb7d08f78000001fae404010000000890c15add0000042035346ad000002297e081d70000009f2f05f9800000110020c70c000000e2e102c6a0000007d2c0edb800000182970e0af000000e4a206cea0000004e1e1014d00000191b92a59f0000051d5b050c70000007eb4073f9000001473b0c806000000c17602c4f000001e7851a04e0000023152090f100000215310add4000000769a0f3470000014ba90aa4b000001b51d02a950000004abb0ea5000000140fa07e6400000132f60368b000000a57e1d9a8000000dff909af10000038d84087a10000004c1c0d836000003265b1341a0000036e85047750000005e0706221000000e83c1255f000000c46402a8400000098310e81a0000018f55098b30000011f58058cb000000597e3365a000001872021c4c0000017f88050650000006724089ad000000ecd40aa2b0000008ef20494a000000d92d0ce49000001b0340828900000213f5058600000007d2229c52000001a79f15c03000001858702b4700000043fb086ea000000fdaf091dd000001765d03bfb000000e28d1dae9000000e969092e800000637600459f000000917f07d45000002f48f1174d000002716f08d27000000c80506eda000001997a11d000000018b18036e00000009b9413c3b000001562e0af250000025001046f300000041553ae92000002634c15a300000016b0f02e6c00000189de08dab000000e86520550000000e5970328f000000b1741ed150000025fb80972700000416ae089910000004a3a20f9d000001edd8103e20000018d3303b950000005e1709495000000cbc208da4000000bd2b04e3d000000877a1da8300000127f80e817000001508a04c4b000000a8da0e3ec00000313101101f000002a9da063d70000006eab09d6a0000010e92117ee000000d00a02231000000909d17fb6000001cad00b1d300000106bf0691400000046a9224370000033b053da4a0000029e5d04b180000008cd80a0330000018d110ca80000000a19603e770000011b7219a680000014498090e700000263860c7860000005d0511a7f000001814b0d34600000203fd027eb00000045690e848000001ab7c08533000001229003ad1000000772736c81000000e5290b2fe00000b9d3b03d4d000000581d0fa4a00000284160c053000003c237050de0000006bc3066fe000000d2f117c1b000000d581030f3000000696a0bb5f0000019cf00c521000001622806f6300000049441ce8300000171301e608000001fd4206de3000000783e081290000016eaf090bc000000905e02b5c000000c0620d9ae000002c54d0891f000002b76b0a23500000⟩,
  ⟨0x10f6402126000000728b108cc0000015d8c0a88a000001107806cf40000005b8d15be1000001b76629768000003a3190491500000079d206c2a00000104ae0e8e6000000a4600278f0000015f2b2c986000002253108f9a000001d83b0c6410000004b4515fd800000142390a3c200000175d5026420000004cf80d7b1000001a215082760000016488032eb00000108191a250000001184808607000007b188050e70000005f8a0a7a200000332aa12e18000003cd4e03c970000004e0e051cd000000eb9f0fe10000000cd1a033ab000000cdf60e7b800000161750946b0000013c0807b840000005626334340000024d24214c1000001ded905bd900000081540b3b6000000e81f0c6790000008f8a02c91000000a7a60e6be00000239bb0938c0000025bc205fd70000004b5a1f661000001a19f133520000014a35041d300000056a70705500000114cd0bc6e0000012c8b05f9e000000a38e1b37d0000012b400a653000006306904c7500000065c80a3dd000003151f2312a000003845b06090000000763905126000001241f0cd98000000be2903533000000768f14b4c0000011dd40b68b000001464c03e980000005a3487e310000027e8d148d5000001e7fc03c15000000cb0f06e3b000000e2000f3d1000000c1660260b000000df9f146e10000021a9c0a8320000041ac8058ab000000438516c870000031516131a9000001d19e034c500000046b2098a1000000c2ed0acb6000000da0303fcd000000820618014000001469d0978f000001d41a0418d000000647b0d418000002a29f135cc0000047aae05cf7000000829006b740000012825163420000012f0602bfe00000082830ef40000001dc450b3da00000127bc057d10000009de00f7e700000351514a1e00000028548083d4000000cdc90caa2000001d39a111f7000000c226053fe000000f2e318e0f0000017d540d04800000271e11acad00000086aa13fd700000162870decb000001c42f02ff200000047db07c510000019a8b08d3b000000b3aa03cf5000000784128e78000000f1290896e000007e5a90422500000048a01044600000294d40b9b40000032589053360000006ae8061fc00000108d7296bb000001028b026490000009ed512f18000004e22208b570000013bc2065080000005af1207dc0000027116126470000046e7404dc4000000c29206bf0000000e71d0d030000000aff2025dc000000b48e10e58000002056006a29000004b35807b30000000499332a46000001a98810eaa0000015a4c031230000005c870a3ec000000dda309a3d000001391a0679a00000106b914cc0000000dcbc0a3e30000053add0484f000000690a0792800000437e80d0540000027e5b03dc00000006ff5062e2000001335a0ee35000000d65103c350000006b8f0bfac0000016fa420df3000001c7e8043dd000000619d27e61000002076313cdb0000015dc802f3b00000099130716f000000de090c96d000000ef73026f7000000b2e712448000001814009ee5000003748a0639a00000057bc12650000001d90911771000001db5702c5500000053a309566000001688009796000000d58902c8e000000b3ef1ab230000021e2707f6b000002327d062530000008268092a2000005adbb1406f000002d2dc0fca4000000b86507f8c000001287e15240000001053e02d57000000b8bd0fb0500000184dc07c88000001973504f6c00000093260f7c20000024a222095e0000023d8e041b2000000b9910a525000000fff00da9c000000c59102cba000001576f1949f0000019f0609b360000037b7d08566000000451018f31000001d55610891000001e6a802b9a00000050f106b3f00000267d20732d00000126800320700000075dd19976000000de8a077b300000343a7050a900000047f4150c9000001e5690bb8e000006168a047610000004e4e054fc00000151781a5550000014ebd0234000000069c70b087000001d1660970800000193b70b3ba00000054ee3991f00000159cf194070000022bc904bdb000000d5f4092d1000000e474104400000012d04023c0000000d7191049700000364e508698000003fb100a28300000045fa1d24e0000016c980d61800000186f30337200000056e406e9a0000012f210d514000002150302f06000000cfdf21842000001414009ced000003f90d06e9f00000045bc0e0860000023ad1157bc0000028ed1066d10000009b560534a000000ea680cde9000000c4c302da90000009976169cd000000f1e80dc79000001933b04831000000498d187a00000025e90183f500000154b6030b80000009bb10b1c2000001194e0d716000000e10a02cb2000001bf5b150490000016a4c0945f00000affc105bd40000003e1b3f1690000017f710d152000001862302a960000005fbd108ff000001672808d2f000000b55002a2b00000094c21280b000000f3fe09cd300000224be03f1f0000007e170d7a1000004208d1e87d000002393109b7c000000d6cf06195000001b5400fcd20000011605024ce0000007d780c61e00000232040d8e800000138c80654b00000055180ef72000001fa6130775000003bfce03e720000006f80075ec00000121770dc3b000000a64202d6200000104ff1d6720000015abc0a06d0000021e270f6810000006c71100c300000159ef0aadd000001eb340304d000000531c0a309000001565408fbb000001502702c4300000069a827ed9000000ee650a8880000042d5b08a450000005465113f4000002e51210019000002cb7603fe1000000691205032000001015811b69000000f0730266e000000a38c0f20300000186510963c00000166600616d00000054cf23a41000001ac2025cf00000016f2f03a660000008892078cb000001291a0919900000089a40409d000000df32126fc00000266aa06e930000022bf40775200000077661b3d2000001cc6a1ec0b000001b17c028fb000000419908f8d000001106c0aa8000000251e0033ca000000da232ad19000000ed890950a00000a73580576f00000085b60babf000004a12b12f8000000256ed0844d00000085f8059c50000010ef80cd50000000ed9705191000000708b0e822000001167a0e294000001207e0478d000000629047817000001e5e7127ad0000019801036a3000001236f084cf000000e1b618b9f000000fe01049e00000009e07, 0x15845056160000004cba25351000001eb771a877000001967b03fe40000006b3d07a2600000136cf0a8b20000007e95030e1000000c0d813968000001fd9906fc5000002c7a9057f200000061fe1efa5000001d0cb1f9b300000158f002cbc0000004ef80759600000109a00b8d600000204a20397f000000ee8620397000000dc77085ef00000817b904a8d000000b81309ae7000003991d1799f000002339408e730000009b3a062070000013d4b10cf2000000f860052300000008f7c0f9b400000133ca10a4b0000013f1103a3600000049f2465c4000001efb015fcc000001563403429000001111e098b7000000ff2d16b1e0000014f6a03c7500000098b6170030000027b620847b000002d69a059a20000004a491d0b1000001f88c119ec00000191d2037460000005e830a431000001023708b7e000000f9c5039040000007874189e7000001fc540e7720000016e1a03f6f0000008ae60f9eb00000499af11326000002633b07892000000b12e0bafe000000fbf50e370000000fa740292b00000092e9100140000019b770aa7700000110660708f0000004cd220fc8000002c8072362e000002ccb706651000000a2800b25400000177100ee35000000b0ab04c2a000000e8731978900000142d00a7200000022fe60bda200000068ed156ca0000020010127a9000001cd28031980000004c190df0f00000126640b0f5000000e9a603211000000abdd61fbf000000f129115fd0000055b61044160000006238150c6000002b3900d5050000054aab04fcd000000806806489000001044e1833e000000dec702a4b0000006ded110ee000002311f09dfa0000012a3906cfd0000004def1d6650000015a8212ae400000252c404b64000000b21a062a90000015e79087dc000000bee1023a4000000a503122c2000002543808d3300000251c90b4f600000050853df38000001ec5e0cd73000001c792041e8000000634907407000000cad1082ac000001534505c6c000000f28e13b33000000e51a08f8c000002b8530467c00000097cf06f0800000405130de9300000272c2044550000007c3107bae00000143be0d92e000000ecd802b330000005b9d0efe400000163da0b7d1000002abed05120000000481326a84000002a8da17e17000001ac720374f000000a87507bb2000000bb210cabb000000bdcf035a1000001002d0fb95000002b2c209ba00000033b1606e7a000000442f13288000001f89f0eeb1000001e6ca02fe6000000633c0fe910000018fe80ad13000000d3df03b16000000e2a7165e4000001303709ad400000235ca045bd00000094420abd600000a21a4133710000035a670d72200000135dd0a06b0000019db41a975000002c9870266f0000007f2f0f60a000002c0900896b00000212aa03e8800000061dd0c17100000314fc1d4150000055e340379700000070b1079060000012d1c0bce000000095d0025b0000001e58d153000000018ee50b936000002688a0b9840000004f7d10872000001df83122a50000014a490276600000044fa07110000002fb9e0907e000000cb8802d170000007ad920bfe00000144fb0a0ad000001f6560413e0000005f2b0ab6800000225190cc2100000494f504bb500000046d20507a000000e3b716e2f00000122d50291100000072f4113d80000015f7e07f5d00000142d00a0b30000006cbb19fca00000246052e163000001ef650465d000000681408e420000012319096c100000087c40352000000116310d7fd0000039d79092c50000031a740a2ac0000005e4e254e400000191b60d889000001a6a20345d00000058ea0944a0000014b040a2b3000001d5eb03ed1000000a5651de420000011cc60b335000002eb700487b0000004c3e0afb9000002b4f51279f000002d87104b70000000854705901000000fa7b102d1000000be0002eb600000097450ad7f000000e6c318f5e0000012f4703fb20000004a121891800000685811c89600000160cd02fd0000000d4e80942b000000e6020fc22000000ae8b02d3e0000010a4411a590000016e810a8f900000408040a15d0000003ed12005d0000019e0c0eee9000001976e02f800000007fa10bd39000001247c0cedc000000c8d202bf9000000c628160ff00000136b0097b30000021568068b0000000d7280a040000002d43c35ce80000020c7d05ae9000000728506cc200000128910bbb4000000fd1e022680000007c250b9f100000122ff0e56e000000d21f071ef0000005cb714799000001a05218842000003242d05607000000722c0a43d000001b8250a21e000000b545032a1000000fb3c2bffa0000018ec60a57d000002610308cb80000006d4d1580600000146a20e55a000001444902e1e0000004e5e0e51a0000022754092ff000001911e0279b0000007810287b2000001115a0ac2e0000049e8208a08000000602f0bbe500000256340d1f3000005771d0496f0000006296056c8000000e504182ba000000f90604e690000011fed0c6110000015ce4082950000016a530b25a000000493828db5000001cef1178c6000002018e0534200000092d31019100000153b00b546000000b42402a59000000bb0a1db780000027d650723d0000020644066c200000067ff50834000001a987151b40000013a6502a870000004b3b099b8000000eb1f074f1000001755a04d39000000e0451a50a00000149a608ee10000044bab043620000005091077dc0000023d2113b38000002671b0561300000086c906d5c000000e0260d39900000133100625500000091c61541e00000117db0b019000001ae81059890000004dd11ee1a000002566a19de3000001d1c703d5f000000be9c075dd000001244f0fab2000000e34b02e23000000afbd12958000001d3cd0c9a300000550a604c9100000052ce16d3a0000032bc00ecfa00000196aa034c9000000488f09b37000000eff608088000000e5d7040c3000000d53a136c5000000e6cc0f4f100000199fa042b70000008a5113327000002ff0a184d90000034fdf067f3000000673305b590000010b38127bd000000eb530265b0000007a130de72000001872a094f1000001057807822000000611a1cbbe000002815526d690000027edd04fe1000000b9500d81d00000167b4107fd000000ae530368800000137a9137bf000001f30509fdc000002355517cd5000000be9311eb3, 0x4512000000c0bd05bf2000000fa5e0ffb1000000b61903411000000b3a315031000001f08912942000004bb9105ab800000064841e7310000029c9a102b7000001e99b03923000000473308b80000000d3a508b52000000d4510336c0000009a7412fd2000000eb0c0d587000001fad504c7e000000a79e1496d000002fdae1ec2d0000036d7005f2b0000008b9206d26000000f03c1037f0000010a2d027bb00000079460d567000001b78e09538000001031107a5f000000770417215000002c4e7215cc000002c05d04ff6000000b5d50da9a00000132bd15ece0000009ce0033d9000000effe14efa0000019bc909e62000001eac71558d000000966813353000001c5a213cb30000033dce048a30000004de70b3560000015b2d08c91000000c50b02c160000008a2d32958000000dfbd0880a000002d1bb046dd00000054d80cb1d0000027b670c6b700000385110480a00000067f005999000000ddca16ef3000000a2ee04bb9000000be210d5a7000002af10093a700000193d406407000000498c177af0000016efb17351000002a3a504be20000008a10064b800000179030a0a90000008ea302530000000a9720d83e00000286a409bff000003458f0c1a7000000489d41286000001ac920d3af000001dd840518a00000088300c07a00000151d3088420000020f1903c09000000f04a14f54000000ec940943a0000050f00044a60000005fb907ed7000003e15612afe000002ed8203b7c00000086dd05d6000000174b0104e3000000ff9a02a8a00000066350e6f900000151210f22a0000023d4c06116000000442f30fad000002f66118518000001b66903cf2000000857107933000000deb10c4c00000009cdf02b90000000f3f10ef550000024e6208b60000002ea17064bc00000044941af4e000001968812ed2000001952f02ff5000000593508b4c00000124aa0b33a000000d5ef0327900000122e427cb3000001f5a20b78c000001e3ed03dd600000068b70b552000004081914929000005ae150794b00000083cd07237000000eb151785e0000019d3c02fda00000100470d2ec000001afbd0794700000139dd04eb300000060690e54d0000023c2319af70000024dc004782000000e0ff0fa7d000001a85f116a4000000926503acf000002663c18981000001fe210cd59000001d53508968000000655e163b9000001ec410c8cb000001fbdd02659000000600d067ed00000165450844900000131160279f0000007e4c203c8000001118a07dab0000024266057af00000058ff0c9ff000002152912136000004073b0793e00000065f005fd2000001345e103c5000001059b02a1f000000b0830c735000001738908bc1000001ddd10a79900000060d82996800000148091fd12000001d4e203a600000009e970736f00000107f01070000000097230274b000000b9f80d2fa000002657a06981000004285106c0b000000654b22e6b00000183131332b000001be3802ed7000000503607c3d00000130000e0ae0000016ddf03b80000000daff194ab00000136e60c772000003ce8f0557500000054750e64d000002b58e1624b00000220b5066b4000000700f0617100000106a70f3cc000000cf7702d860000006fdd103d300000122c00e28d00000281da047440000004449263180000050d6c12036000001ab9b02ffc000000e4850bebe000000ed9e11bbe000000a818029f1000000f086163d400000142d2089a2000008059b08fde0000005af222e7d0000019e840d347000001742402ca000000070e11147800000173a30cbc90000012495026f8000000cc8516634000000eb6908428000001ea75049e9000000858112374000004b4c31655f000001eb2e055980000007fa00be9a00000113b40ecba000000e79b0235b000000737d14e2300000156dd0e190000000fc6e05a2300000050fe1ecee00000220b92b970000002eaf608c4900000077ca08b08000000ed380fb0e000000d628039840000013b542371c000001c6510b9d3000001ac58086be0000004fdb14f4900000153690deb900000168f40320a0000004e5f0bf35000002065d0819f00000213d802c3900000090db19bf9000000e8260a31b00000617040590500000055220b52200000209c714d71000003668803fef0000005a2d046800000013af00fcb1000000ca1003420000001072e0c250000001946d098e40000015d9b085a200000052424f7d1000002b06722619000001e1370615f0000007ddd096fe000000ea120a4ea0000009dae029c0000000e0be0caa70000021e8f096de000002ea120557800000050131c80200000181dd10f280000015bea031b40000004b2507172000001269a0f0da00000103bd04ee7000000b0911493e0000016598094e9000007bd2104ad900000068ac0a9fa0000034c8a1a98e000003026205f900000009055059d50000015f0e0b6de000000d9c30374300000089b510fac00000136530ac250000015f980591b0000007eea30d39000002cb6e1939b00000164d9043b5000000dc300832d000000cbda119550000010e0f029320000009a1f13f4c000003792b0c27e0000043c7f0562c0000004a8e135f00000027b411212500000179d602e71000000464e0abc0000001238307f77000000e62b06e67000000845914d42000001022c0af8f00000185c2035ed000000682c13530000002d9171d5b3000003603605d970000007bf406c53000000d7d115f5300000102570238500000087c70e6bf00000182b80ed030000010faf07e6800000057e5106fe0000020c7270b43000002baca0a3c000000142ba12d31000001cb211ccb2000000c1de034280000010d1526ef3000001acbc097aa00000447070eb0d000000635e15d4b00000183330eb55000001dd27025ba0000004e4b06a9f00000153770b215000000d1fd02e52000000756b29cc8000001052107a9e0000051c87041420000003ff50bcd30000020b3e1082b00000363d103dff00000055e904a7b000000e26027d31000000da0303c0500000072c5104bd00000307cf0a715000001096d05b7c00000056d717c260000019033182b700000348f8047600000008424065db0000010c820823c0000009e6e02988000000d3de0def6000001e70c07b6e000004344a08758000000588a26fbc000001abc01002e000001e4ab03b8d000000686306eca00000, 0xfa1b2251d000001f1dd0b8360000056b790d2490000005d39179b300000165c412b7c000001d498025dc00000045c206d2d00000126a80c7d4000000c5f403be000000073c72c2c2000000f1c009bbe0000047c35048d400000042650b4490000023d920d622000003682e03dbe0000005dcd04940000000c52c1e32a000000cf20048d90000007eb715d2800000315100aa55000001273e0670700000055971da47000001701e10d010000030fad04a4c0000007d0d06fd80000012a3809ed40000008aee023d9000000bdaf0ecfe0000022e4706d66000003bd300aff40000005e863136a00000189800de9a000001c8c5035060000006f0707111000000dad20bb2f000000f83e05c57000001195d12f4a00000104cd0baf900000424de049eb000000687a0786d0000044c6312bc6000002599903cae000000647c0624e0000026d330d2ab000000edfb03c3700000078d20c0c0000001307210d2e000001efac03e6100000058af251c9000002998515c8800000160ef0317a0000008e1706f5d000000b4320f1f2000000d52602c3b000000ef7011adf000001e1630cfad0000032d680643600000048351309200000270e70f4390000021327026d5000000450c0b59a0000016afa0a301000000bbc002e96000000c3b7198da000001521c0776c000002b996054b10000005e720ab8100000799b11465c000003cdc7081b20000008a71070bd000000e55411eba000000fe1b028360000009844129300000014f19078a7000001241d06d2a0000007ccb138150000028b8e1ba1f0000034d8d03ef5000000a17407c360000010f380bac2000000bbda035570000015af6173e7000001c2ac0c60d00000251bb08cb2000000645c1102b00000196260ebe3000001ab740340a0000004c5e073170000028a1908f64000001759d02c46000000694f1cc7800000129e3078f00000028e97096bf0000004ebb118a5000001dcad0e51f0000059c3d0543f0000004af305c1a000000fda51dc220000010fc602d5e0000006e820ef5e00000242a50be0e000001c52e09b5b0000006163286480000016a621b3bc00000234370494a00000090d9074e7000000e1150c17d000000e00a0289c00000109d40f57e000002508807e5c000002e37e0c35200000046fb2415d000001fbdd0be32000001dfbf0459c0000006356091350000018b7815046000002910703c12000000c3204fd160000017f14081d1000002c76906729000000431c09a9a000002738214839000002a1e4080ab0000008b5804eb1000000fb340fde7000000cf6804a730000006a5a0f790000000dec20e87c0000019bfe0380f000000574e16bdb000002c52017590000001823603d0100000099c50930b000000e1f80c4b3000000d71b0316e000001406a103f2000001a19a0a372000005d2ad05ffc0000003f562dc96000001a08d0c09e0000018c880337f00000096e50ce0700000138ea0a4eb000000f56402432000000c7f510a57000000ef39095e1000002454805d51000000a5d6139bb00000465cc26c02000001ef5608a2b000000951e0690e00000116af0c4dd000000fb57028120000007ad20ca41000001db5c116f3000000e646064e70000004fdf10c83000001ae22230e70000038ded047200000006959079be0000011a360fcea000000c3af02f4c0000015f9d20eab000002202c0953b0000026b4c0e57a00000066be106ec00000158b50cab4000001d5a40319b00000043a40ecf3000001794c07ad800000128f402f31000000896c1b19800000118650a2f3000004087e09129000000546b1169a0000058f1f13649000003083d0470600000058bf05902000000f90e1203f000000d18c02c1200000095c00c59d0000017b190d3b200000151f00597f0000004d64340e8000001aa021d8c00000019e0b046f30000006b9b0845d000000e3850a043000000882c041be000001089a0dafb000001cc4c06fff000002265605d770000005f192bb350000018c6d15b21000001999f029cf000000440907b560000010b4e090b8000001650d0388d000001055b1b1fd00000114700889600000845320509d00000068fa08a31000003afb212b2c00000283480a429000000b4fe0854600000164d215468000000fdb8032460000008bae100d2000001308f0b433000001c51803f780000005ef9225760000021d8a132440000016b1e0340d0000010ff8081a30000011adc19a730000010ba302d8d000000b6171875e0000026f4609187000002d5d407a2b0000003c801c1b1000002a5350f8bd000001aabc040af000000538c08bd4000000cf7409039000000c9d303fc60000009d45162c5000001238d137a20000015f38044080000009160109600000031c801464b000002b31704f7a0000006ab007c59000001377b1054600000106440275f000000890717d19000001e5680b6830000015c8c0683c0000004e311ad3c000002f7a236f1600000377af04c740000009ad108b54000001a7580c4d7000000a76f03fb1000000ec261b13f0000018b5108cc7000001fccb0aa820000006e491280200000187b80e22d00000299e602b8500000049d51118500000139df09c9b0000010d200283000000090504224900000117870999100000790af0459a00000059cd113d10000027bb80d0df000002f1fa0564300000068e906834000000d92f137d0000000e40d027190000007b2f0fc13000001bc571031a00000181d507a6e0000004ebd19a5a0000014a08168e000000244b304bb80000008ea10698d0000012a2b087a0000000856b02b47000000b0640ec44000003411507793000002a1b10c34c00000057203374c00000254280e68e000001609906a5b0000005d1d08b7e000000d755079660000011ee105e620000014f7b107ce000000f58508db800000431690442b000000852c07681000002bcb00db430000022c8b039dd000000821606023000001562510356000000c8b80356b00000071b30ea81000001811c0d04700000199c50579c00000058c8248e200000266412ac59000001e14902f0a000000b55307adf000000db640d0ff000000bdec02b1f000000d9800e0de000002593e07d1a000004a5de08a2e0000003f4113268000001e2eb0fa410000020aab025f50000004fb70be9400000149b008e47000000e6f5039a2000000a94b14c9b00000157eb, 0x54c84b698000002aed80f35d00000169ed049800000007849071de000000f51b0994700000113410559b000001819e111e10000010ef90894e000002f78703f59000000871207db1000002c6c90e9ca0000028b8603bcb00000079bf064b900000148670edbd000001105f034e50000006efc0c3bf0000015d1d0cd2b0000018fb4050c900000064ec25519000002bb671f1a8000001d25303b3d000000a6cd08f5f000000d4570d51e000000c06f02e90000000efa90e7eb000002966e0888a000004ac750c1e90000004bb0117a9000001c1da0e7bb000001d61202667000000545e0e515000001470507e77000000d87a03a3f000000a64f131fd00000139120c5b3000001e5950439b000000630b0e607000007b933121820000035d930d427000000b372089070000012a75197410000014d08027150000008d880cf8b000001ac6506f57000001407d044ac000000868e0b4010000021cae1bed4000003805a054890000009405081b40000011ebf1059d0000009133026fb000001c0fb23c0000000222e00fb2b000002245a077ac0000005165138e7000001874b0d2d30000012f220273d00000066dc08829000002119006fdf000000cbd9045190000006cef216a800000149260758d000001fd05046fc0000008fae0df4c00000217220d8ff000003df2604ec40000004f3d05d14000000fc5a180be000001071702794000000a0e70bcea0000020e2208c700000025ff20c91e000000513e1a2b0000001b3a418e47000002f4fb03d94000000a46606e49000001068c0d36f000000cbf5031710000010ffb0f3c4000004a0c5082d6000003c0ec09db900000044c7221ac000001cfab0f1f70000024ab902cc10000004b57082150000013b59098f200000186fc03d82000000e6cb21ad80000011e2c0eea9000003988c04a2200000041d80dfd000000207eb1561b000001d31c0638400000082b60681900000122541459d000000b56a02cf20000007e120b48f0000014fbb161bd000001200a040100000004a0412cdf000003739616b2a000001537203410000000cff90a7f7000000d98510848000000ba0e029de00000100fc17b1e0000017b85099120000045ad9099ee00000044ff1c01a000002825f10cb30000016bb20255f00000065d60e53d0000013f650931f000000fb650227a000000a4061453200000105560be4c000001e33103f0a000000a9c00b0dd000003ff6e2250d0000028d6607b89000000b83907dc20000014fc90c07b0000011d3d028a000000084c50c6660000017fbb0bf04000000eddc061030000005f2111c7a00000177aa1f672000002e6a204e8a00000071330a78e00000119280b796000000c1bf035f20000010dbe1ad97000001d0ce0d0d10000021fbf079420000005ae6170a800000142440e4c50000014e0202de40000005df112e660000022f8808a8f000001f1da02baf0000006a7c3cd47000001086207a37000006060c0597e00000048f50ae1d00000269b30ce39000005465803e2200000056aa04f74000001255e10370000000b87c03925000000a0fe0b2680000018afc087af00000136e30d1250000004544292c40000015e6b157bd0000021c4403dc300000073250a0f50000010dad09a9500000092ac03811000000b8630ff6d000001c5f909dba000002367a0558b00000060c4315d6000001a16310775000001232502b0e0000005cdc07219000000efd508bd60000012ec505213000000fcea1882a000001365408290000004dfc7059660000005318091370000024fd31654f0000034a9504ea00000007c9c06d06000000ef720cf2e00000103ff0498e000000a98f149130000013fad0b74100000146ab04bec00000063b2212aa0000032391157df00000267a3037a60000010ba805fbd000001129b1a965000000dfea0294a000000992f23016000001eb480d360000004073505ea4000000553c270cc000001e71c11017000001d9d30402f000000587b09168000001301708774000000f84003e74000000b882143e5000000ffe6116af000001cea203f9b0000007d4a1ae7c00000489b92086100000395df052bc0000007a1a05dd1000000f28b13f0a000001065703a9a000000a5060cf260000015e5d08acd000000fb7a09bde0000005dc30f15000000282962f9890000027661069400000008fda09dc8000001635f0c7e3000000910602d54000001198f123e20000018a560919a0000028f8e0fbba000000746310d5300000170ed13bee000002d1fe03f56000000738409360000001824f08d17000000d6a40381e00000084ac2a010000000e09f09c9a000005b01504aac00000049e80dd110000022e980ca69000002c4e50407800000069ae0551d000000d2ff299390000009f30031c1000000a686109720000027bbd085fe000001a527078e80000005ca41f3830000016861113390000028cd5043520000008b410688c0000016cfe095de00000097d002664000000a9ec0df5a000002eaa308cdb000002e31a09a1c0000003dc7251790000028da40b1cc0000016b52051a800000067620a2e2000000fe0408cf400000110d504960000000d8cc116d20000010cd208c8c0000059f720391d000000a82306ff1000003658312957000002184d04e120000007cf006883000001f586184a1000000db7502ad60000006d630e10000000159560ee33000002915305d5b0000004c534955d00000389631946e000001d4c803605000000b91d098ac000001003c0c7e9000000939c034f20000010c990f981000001dc85094640000030f61060c500000058a7153fe0000015a081708100000151bf02401000000722609260000000e87708888000000f1bc0428000000109301be70000001c3d908aef000002b8080438200000062f30a3c2000004436e158b90000040abd08faf0000009f770db8a000000e332106ea0000013c5d02bce0000013b480db8500000166bb07e5d00000161a6052650000005d9d0da20000002727d1c7f100000214e303e610000009ff90bfc2000000db5b0f4f10000008f22033ba000001df5b161b40000018b030f0fe0000023d2c096c80000004c7421ce00000026ba70e4cb000001bd41031f60000006ee10665d000001b2720a780000000f1f20275c00000079fb22a5d000000f40c0a76c00000370030553f0000004ef00ad2c00000232c50ea33, 0x1007e0a111000000c4d0037cf000000e22e19ffe00000195c60a085000001fcd3053a1000000517a0ab82000004c2051ceb2000004eb5b07a5b0000009d9b0999b0000012c6b100f40000012e3c03263000000f6f60cfa8000001633b0777100000154de049ba00000056850cc74000002447f1db940000021965040f90000009e050a31b00000106be0ff22000000953c03cbf00000246741437e000001b37b0f25b00000217850a8a20000004b6e169ea00000235a80dcc50000021d5e02f370000006fab070c6000001ded70a9e2000001219d027930000007adf284460000010660082e00000033b9d06cfb0000005b790cb33000002d6440e18200000445af04ba60000004e9d04dbb00000142d113e2500000134c50341d000000857c0fc02000001991c07e3f000001d32f0c4ec00000056631b6b100000199e42f78200000287e6039560000007f0f0722a000000ec830c3cd000000901c02887000000a7900c692000005ac7307f5a000006573e05fc100000058d61cdae00000158351298f000001a08902a730000004a280600f000000e9550a3490000022024037aa000000ec392a244000000f6c50a04f0000037b0704e7d000000533b0cab9000001ec0b11c0f000002249e05ae400000084a6071ff00000110680fbf2000000bc5003bdd00000071791104e00000114090df31000001a34603d310000004aaa16b320000039c0f149b1000001bb4002edd000001663a0e83d00000105641cfd7000000b651033c400000106ec1ad8f000001859a0745c00000416ea05fa800000044c02f18b00000165120ccab0000014edc03de70000009241127dc00000187090a7470000013e0902b0d000000e8a616cc3000000f7be0895a000001e25903aa100000081100a2cb000005275e16a0f00000201e9051fa0000006a580ad91000000f2410ca1f000000d2b0022d900000069cc0e68300000194d910939000000e83b059ec0000004fb410de8000001c8e51e72d000002f3070560800000074af07bc700000105960f98f000000c19203632000001e5b32c38c00000230760b3020000021b0a0a658000000559c1bd2300000135660ea8d000001768c02f200000004953095c5000001d83208cd000000134bc02cb700000099e3199f50000011d8307bc0000007492a05ded00000057f00be640000033b460d8b50000045dbe03fb90000005a50046c600000131dc131580000010e130330b00000128250aab500000179e50abe90000018ab205dab00000051cf45e32000001b7691b907000001d69b049c200000075b90b75b000000eb190c23e000000942a02bc4000000d6960ebd6000001fadc0ba2800000224c3067170000004e3e191ad000002024f13106000001e91702bd900000049e50770d0000010fb60b0640000011a3f08858000000c1d517143000001011e08f5500000417dc0533b000000668f097dd000003a753237e20000030f51071ed000000777d06ef100000101cd0de90000000de900324600000085231769400000105a709c100000014fe103cc800000062f632443000002701017cb9000001d73a04382000001355706f5d000000d4eb0ea69000001645703412000000bd751284e000001c47e0ce640000030a5207e4c00000052ad186cf00000342d81ae9c0000015a0002ad40000004cb20a0ac000000e09008370000000d8d2043dd0000008e1716b830000012d460a48e0000015bd0035b90000005d0510ea5000002ff181cb6d0000041e590581600000071fa065d600000107b512d5e0000011b1c024df0000009f690b57a00000207110eb100000011a3b070f2000000598b10ea200000289b33a4f80000022e5e065a1000001039f0b646000001a732100de000000ac7f03fdc0000011c2819d84000001988108af2000003a8160ac96000000a989198ae000001a9480d0bb00000188cb032ee00000054da08b5500000169860c874000000cc0e040e40000007303270c7000000fadb09a3800000bfc5e0426600000048fc0d675000002207e0d5c1000003598205b9600000063e806422000000fb661d26d0000011228033ef00000097a912333000002487c0a1b10000013b22064a90000006fc0174d4000001b4b512c26000002f09303e4c000000861807f35000000fdc108bd90000009879036a8000000b8e00d253000001ec470876a00000390260bdae0000006ac92650c000001a10c0cc7b000001c1140350600000061d70c1600000011ff50840e00000166630a5000000029cc3140f0000001208209ca20000040d7c04d2000000060a00910700000655370d503000003aa090404f00000060cd06acc000001700b0c1e5000000adec031fb00000066130ef3a000001401b108220000019cbd03aaf0000004c883a05400000202d51088f0000017d6b041fa000000b8530855e000000cbc50fa8c000000fd1402693000000ac7512cff000001b1fc0c8240000034a100648100000048431632f000001d0240dba2000001829702cec0000004f370ff04000001a67b081af000000b3c902d76000000ba1112711000001356408b3400000318890783900000066200d23c000003e0461d930000004561808ee5000000a5bf06a98000000ee44136cd00000101410297700000084da0d7dc000001982b09c2d00000100600545c00000095460e9b2000002067223800000002fce203955000000a2370b55f0000010d16100e7000000e181037ba000001b27c166c80000019a8b0b221000001eb7406de40000006f791652b000002068f0c21b000002a1170286c00000052c406a0a000001a955089df000001489e02235000000645a1ace90000012517081b20000026b20050d30000005fc90c3fa00000220440d2ec000007e02d054a10000004ea00588d0000017a6a1fe4a000001291f0287a00000076110cc0f000003269c08e2b0000021c8d0743d00000075b5395fa0000016e741f0fb000002d12b05c19000000a78c06fde000000caf2110f6000000cade02fe3000000a1c90fda3000002e9c30962f00000464730f9700000004dc5186fe00000177b30d9ac0000016f2a03e5f0000007539088e7000001757110bf1000001f0d1034c7000000c95432dd20000017165084650000030fd5052d700000043130b60b000002197817426000002abe705565000000a36006e250000014b310ec9100000, 0x147de080e5000002baa2076b90000007af6117ed000002408310fa4000007eb71047e80000005802058e60000014a422f75b000001612302b420000008aa00f43e00000213bf07f730000022fc408b0c0000005b903bbaa00000194ae1da54000002996b05e08000000bae106bd3000000e8ce0b1e700000100dc02faa0000009ef60e3eb000002b81b076b9000004e1060d4e500000047d91ab250000019eef0ce140000019e7d041ae000000617406b600000013d880dd1100000290f6040b1000000c24330d120000014ff9088a8000003044d057dd000000442f0a1c8000001ff3d18232000002604b0536a0000007d3506015000001348510779000000d7cb03fe0000000750f18f6200000106c40e7c40000013c84051f10000004804192fa000002a813121f2000001e1ea034cf00000097610880c00000128f00be060000012d070302d000001c13112f0e0000014b5c088290000059be905acb0000003eeb237ab0000015cc50d74f0000017878028c00000007d381c13d00000193eb09d05000000e48f02473000000b387109ac000000e14e0ba98000002765005646000000b72412a4c000003f79b18b7b00000237b907078000000b8440666f0000015f5b0c15f0000011c3c026e70000008a6d0ef7a00000249c211a59000000fb550758a000000543911d5a000002023c2bc44000008778903b23000000810b080a10000011ee90be7f000000a6d302dfd0000013a3119fba000001c3fb088eb000003c4f00d8e2000000613211c5600000168a10b35400000189a0027c100000045280aa2b000001776907c810000011e31034060000007c1526cca0000012b8a08710000005f06a07519000000515f0b6bf000003c11814da00000035803056050000007c7e0541a000000e69f128cd00000109ef0317a0000009ae70ac72000001a25f09cd700000125a90674100000058b02a285000001521420ca800000204a103ee7000000673907b3b00000116ba0a927000000815202fc7000000b9970fa0d0000022db206a7c000002148b06cfc00000062622e408000001958f159840000013ece0283b00000048a5070100000010f200ea55000001555f03e5c000000d5b62168b0000012cce089b90000068d820587b0000006c1f09ddc000003624219cd90000029a670630f000000818d071de00000156010f7f40000012e56043250000007ad716de10000012bfa0de29000001475d03b6c0000004f195bf060000025fdf14db1000001b316047f9000001f84007720000001091e1a58000000143eb0410f000000aa0c1f9c30000034eec0825d0000030c2006da600000042b32120900000206b40f1af000001ac4d02dfb000000541f091860000010411092ec00000106c203b760000006e911775000000140a50af960000014c4f04c76000000b9c60dc2c00000314e7128d300000238da0495700000086de081e70000011eb00d371000000e599034420000007d631551400000153f20a0d30000011f6c064a400000046a9176c1000002ae143d4bc000002939f075b0000000b5c50c39300000153680fe6d000000c1f805a94000001f206151440000017b7a09562000001f3960d3d8000000616e16647000002372311ece0000038d7b02d9900000041050b58900000126ba084fc000000c74802885000000790f33451000000eba10a6ba000007758303e0a000000504a0f48c000002ca7a0d0bc000002f84006172000000735c075df000001105e174b7000000ce4e028d50000006a910e4fe000001b6190aedb000001159f06c7d00000045ab1ef050000017161196590000022b9005a42000000757d07440000001a8a30840f0000008f8402ba3000000b2e80ea4e000002498d09430000002982311a010000005ad5809ae00000281780d727000001ec45035ca000000523a071c5000000e98409b400000012669049ed00000162b713a4d000000e7fc0b9a7000002d84c041470000009f2509685000004e2c80f8e6000002655d03c6c000000715405ed20000012a510cc450000014be003b8100000066940ee1100000130b00ac0c000001c19b03cbd000000666c293ee000002d42618342000001df3e034bc000000af1907cc7000000e94a0f26700000098820270000000110520db3200000219590b4d4000004ac190660800000040c518f27000001902b0f22b0000015a7b02a8200000059a510845000001973708bb5000000f14205b4c000000cda6130fa00000135c10b57c000001b28705863000000b4540b4a70000054a2e115bd000003258209a34000000be7b0a80100000132b316129000001c1ea02b7c0000008b2f0d9bc00000213e50964c00000138a0047940000008f5d0aceb000002d5a82163e000003057d0525100000079de0845c0000011e250e696000000d89202aa40000013f0913685000001d3c50dce9000002242f0814b00000055a813bb4000001be2a13d89000001775e0265d000000539909149000004d5a908231000000e1e002ed30000007d792337f000002023c07ed90000021ae8045ac0000005b3f0c021000003d2ac0c45c0000058cb1050b400000055dc0634a0000010db0177fb0000010f1302d6800000073cb0ea97000001b66107621000001a5a807c5a0000004f58192360000016a3f22721000002055303f7a0000006cca07e330000012f540c62c000000a6290279d000000e3430eaaa000003ba6406f9d000003cbdb085800000005bae208ce0000016ef31417e000001ccca03733000000546c0759b0000011a390ce88000001ae1f042fd000000c53e1c33c000001361d11e2f000003111a04b4c0000004a230f36100000201c3212090000023c8303f6b00000061f8052b500000138d10e170000000db1002c6c0000009e6d0c9690000010c24180010000012cc904118000000514e10ddf000004a3f115a6000000150c9028ee000000bd470901a000000f0110bf7b000000e4e304136000001d47410a0b000001629d09cd0000003903a08676000000448c1eb76000001688d0bdb80000015b92029ff0000005c0a0f8b90000014cb809aca00000108e80263b000000a83a19ffd000000e857084da000002459f0512d000000d21d0ad080000030d2c2f0af0000022e750877900000096fc061be000001227e0bbd000000127ba026d700000086d80ce940000012e4b09e73000000ddbd, 0x1500c000002e7d40400700000065d405b5800000106aa0ec6b000000c05c02e9000000099c40b6c3000000f0b41e76600000134f0042e2000000571d140d0000005044f13b0c0000014dff02688000000a15a0c4d1000000ee310e5a9000000b710032ff0000013dc3156d10000016c9009dee0000050074087c600000042cd1c8b300000161d80d27300000147c002c9a0000005da80d490000001888a09f2d0000012ddc02551000000ca2219080000001198d09c49000002345a05f77000000ede609c5a000002d13b37edf000002097307363000000a0f2064a100000117b00c60000000109c80228c0000007f940cfe90000011f220a569000000ef8506f7100000052d411d4200000176b01ad47000004177e04c1e0000006bcb08b8a00000129f70ac4d000000a1d7030ad000000e3512391c00000163ad0d0dd00000268e907f370000005ae0168aa000001f2a80b072000001803c02ed300000052120ddf0000001eaa50906b0000016da502d380000006aad27a26000000ff85084cd000006b69f07c7700000045660b522000001d8b10d5f8000004aebb0472d000000691d053de00000108c71b6f800000102a004049000000d43e0b56c000001988f0991d000001635e0833c00000050ba276b7000001997a125910000020205057ee00000084d50d5ac00000136fc0a7810000009a4303108000000aff9126610000023af4098110000025cc7061ca00000086e3246c1000001b3f6249bc0000014aaf0260a0000004d310796d000000f628086de000001808c06762000001152f1e8f4000000f33507d7e000004510b0437d00000050db090fb00000264a31275d00000219d807859000000b31f055ec000000e48e105370000017b8b059fd0000010e7822d540000014a710b3780000018f3304bb400000045a917bed00000300e117e96000002c33f03aef0000010f2005ac3000000d5ce1056a000000c284028d9000000a9ed13fcf00000210740ac2e0000072c0504d1f00000051f41d59200000290a70e7320000016b8203dfc0000004c530c7ae000001477707f790000012772039bf0000008af2140d6000000d0d213b9e000001ad4803b1a0000008a10130a800000308071d798000002d53c04fdb00000066cd05e05000000ebac14634000001378e02bbb0000007b1f0ee3900000215bd0a163000000ec400c3d600000061ec0edaa0000027c052dfdb000002588005694000000b8ea0b59400000142e110ad1000000a6b903416000000cc36133f300000154940b1a5000002ccf110ba10000009bb4124c500000180750eb2a00000212a9031d90000004b580b25100000130f1092c5000000d47402be7000000a1c52742f000000f911095d20000042ebf0576100000044080e6700000028aa10b4cf0000038c5603e76000000665304bac000000ea2715fc0000000d2c102f7a0000008ce7120b0000001b2dc09bfd0000019d0e0638e0000005a851912d0000018dc61187b00000206d404cac0000007958066cc0000017fb80947b0000009ce702751000000949f0de44000003555d087a000000287800818d0000004d1138668000001bd8c0d18c0000018f760468c00000067300ce6b000001087407bb600000107a00533b000000c3ac1314f000000d5160c659000007b1f203bc00000008440081ef000003670e1424f0000025065043b900000087d10841f0000016d6514d02000000df7702d5f00000085020e3a6000001aa330fa5200000215e604c64000000500f36f0d000002a42912b7a000001fd9502d7600000093ad08be1000000f1570d9ed000000bb8f02dc4000001581c111b000000234ea08352000003392205ead0000004cf217f0a00000172ac0f1e20000019ff1032240000008b3609b7b000000fe6b0d17b000000ceea0496f000000d31229fc8000001bfe10b623000002d4dd05a1e0000005e150ba6c0000050b2114ad5000005737a081b200000090740a3ac000000fc3a1aa07000001824502795000000b3070c3cc000001a75907f3f00000139ca047c900000062280c799000002867520229000002433a0434a000000b5610ccc1000001183a121ed000000be860390f00000265b51c7b1000001b2631aac60000024363090f800000076c126d7b00000227810cdbb00000261af0266b0000007c6b07822000001e74907b63000000f622025d70000008b9a1cb2d000000da35075dd00000274ea048150000005a0a0953900000271060cc66000006588604375000000592c04d3f0000010309122d800000105ed03b0300000080661013a0000014a0d07bef000001611409ba40000005f2423162000001771d2bc1500000249b3039790000006f5508aaa000000d5220a79800000092fb02dbc000000c4610cded00000393a106c2100000458ba07c9c00000079ca1a73f00000179e9148d9000001693b02ad600000053eb0652000000129e00d5a50000028fe003bae000000cb34243ac00000138d707fd3000002a7f2054e90000003ec8096de00000252081448c000001fcb10553a0000006712066eb00000107f50e8a3000000abbf032f10000009dae0dc72000000e9841880400000222a5043b10000004531164d00000033edc0f6ed000001702002ad40000013659099ea000001022510ec5000000c16302e69000000fc60165790000018c010795b000005228d0ade90000004ef01adc6000001af2c10a98000001b5c403411000000b49c18c5b0000029c3b0ee5c000001ee97027da000000a170161c4000000f4970912f000002d88404266000000935d0fe8100000729671a205000003f929056340000006b8306ced0000011747106a0000000d282021f60000007bcb0d213000001692e0a841000000d0d8063ca0000005279143c3000001d10c2b5f10000030f9c05dc300000075b4080bd000000e3780eb25000000a88802b4000000150461fb9f000001a5e70a00d000001c7b80edc80000004d6b1a12d00000135af0b727000001c85502aca00000047820a45e000001676a08edc0000014d0a02b6500000099031a43f000000fd3b0822800000a310b055d00000006ba20ab00000002befa0e858000004301303c86000000556304811000000fa420e9e8000000e6d603540000000e9880d102000001426c097e70000013c3209af70000004b9647f72000001b6531b858000001db3b06548⟩,
  ⟨0xd26e000002399205d310000005bc7133760000058db413a50000003530009685000000f5db0814a00000143d512c8a0000016f96021f20000007a9e0f782000001b63a079b0000001567305d5c000000c1880c97b0000025afa1b6e900000366ea04b6200000095fd0817500000117620f77f000000af24025210000025e561b0c4000001c26e0d0cc0000021513089bc000000547d129a8000001cca30e3a40000014da402cad0000005cc309fe10000023b4208e23000000e13a03b2e00000070ea1a5920000012ba408207000001e9b103b390000007b280cb040000026b570d894000004429c04f1b0000004563051e3000000fbed2119d0000011b13032e300000081c00c9f5000001bc5307776000001bd990c12c00000056cb1fd5a000001d44119c0500000255fb04ecc000000a98c08b110000013de50e80f000000af88032c0000001bb7413ddf000005e46907333000003c9cf0934900000046e131b4700000207b812a1c000002bca302d16000000561509d150000011ce70af0a00000185190381d000000a8ba1d79400000146f10b32d0000041fe704d6400000040950d9100000022dfb1541100000227430516400000097380584a0000014ee40fc90000000aacd02bc60000007a0f0b7b30000018a8f1994e0000015d280410e000000439b1250f000004022b19afd000001825c02a3f000001039509b7c000000cc9310b27000000d34902c03000000da591aa5c000001b5c20bbee0000049a6f0d5360000004455227dc000001d740115770000015f6302c520000006b1a0e7d500000155180bbaa000000d528025e6000000bbe313050000001011a0a42400000196a6046db000000b1f80b04f000002ed62261980000028a0f0a5070000008a6f0717200000126090d4380000014f2a023d1000000a1f40a9eb00000153950c45d000000f16c069df00000068530dfbc00000183ae1b46800000301c805339000000885d0a36e000001621e0c5c7000000c11303317000000e9861daa8000001ba6f0b788000003157d087f80000006e4b1774d00000194800caa20000014c9d0318500000054610f5cb0000030e7809ef0000001d62c0323300000068d8374390000010f01087170000053f520565e00000055b10d64100000204750b91600000782e70490e000000564e05bdf0000010fdc12f7c000000b7b403bea000000a39409fa000000170d00a1420000014ba40edd7000000507a261ed000001508914b1a000001c4fb03f09000000885c07f8e0000014df50a525000000ade403240000000bb4711ba4000001ce500896a000001f2cc05a5a0000006a4d308af000001be611156d0000013a41037f400000054ef08dbf000001136e07b100000013f9304e210000014a611d887000001794f086bc0000046c6504cb80000004bc60923b00000268051493e0000033d770593c0000006d2f05e92000000e00f0ea7d000000dfc7043190000009ff220bee000001150f0c4fd00000131c005847000000568a1fc880000027c16150690000024eac03c560000013fdd0601f00000104301985b000000c9de02ff00000009bda1a3a8000001ea5b0c0a90000058f190644000000066521cb1d0000020d031375a000001699203a5e00000053910df9f000000f62709c36000000f3fb0462e0000008ef7196e7000000ec171a71b0000018a7503e61000000863a212c900000491f62fb5d000003340c060f50000007c440552200000102aa1190b000001040502e0000000097980d424000001b1820932100000100ba0773e0000005425154530000028b922729e0000029d0804c280000008c1a0986c00000136140ca50000000a9a7033c2000001663a1663a000001b5a7089820000024ca30eb880000007acf14045000001802910118000002fb500596800000054780a080000001529709120000000cb2c031010000007c6a3673b000000cf7f0a16b000004e90103ea50000005bf30e0ee000002590b0bc9d000002a41e03a9f000000648a04f7d000000e37d1ee15000000a8650398200000099d20e1ac00000236d70836c000001bf6c07e3f00000057231f45d0000017adb122250000037428049a30000008214062b1000001552f084220000008cc3025d8000000afc70dfd600000348640b629000003948d09be700000040b825e6100000215ba0b207000001604d0420e00000076bd08fef000000eef40b39700000147c3046f1000000e4321554400000110b909f9e000004518c0475e0000007212071ad000002eaaf1035c000002a9df03b1d000000b1b706ca30000025d7d13275000001037e02d1a00000068960c5fb000001e3d90fad9000004b6d807d6e0000004679661b500000424371527a000002786603a2f000000a09a0ae270000010db0103fd0000009d5a030cc000000e9aa113ca0000021b90095cf00000493110622f000000549212c8b0000019b970f658000001819f02e94000000666e08dca000000f36209cd5000000c3fe032ad000000dbf9210180000014a1909d170000022c0b04c8b000000574f0a7c0000004607514cb10000044f88092900000007e9309116000000fff711e8800000105f2036ab000000b7680faf50000015e8107ff500000170e8048800000005ce10fae4000001fff21f3840000021e6d046ea0000009b130969c000000fb7a10db6000000a2b00345100000198e014e13000001bf180d7760000020ac10c4d40000004ed320fae000002014f10559000001b7790292e0000007df0075bd000002487008a0400000137bd0257b0000006e47205f10000010446083a3000002d1da0567300000056230bf22000003019e11b63000005aad5046a6000000540404bbd00000115f713bad0000014637032ae00000080000f82b00000152dd0b3d80000018a6d0dc1c0000005ecb20fb000000154082cef10000024251039b20000006b3b0717000000107d10c1b20000008fd4027c400000090c50d55e000004027f0721400000584f20732400000056f31c54a00000176bb11413000001cc17029b20000004a8c06d4d000000e0270a1de00000264c303b90000000e0d91d8f2000000f42f09a40000002f522046a4000000642b0a290000001f4251161c000001e9e107bc30000008522062d9000000efcf0e868000000af94038aa000000702a111ca000000f2e60f44c000001ae6403fa300000, 0x60af7049a40000004afc0566e00000171fb141110000014d9b0312b0000006e3f13028000001d0930a02b000001ab72116d6000000571d20d6d0000015d0c3e4cd000002b59e035af0000006ecf0645a000001240a0aca900000095fe02955000000934b0bc15000004908606d36000004b38105b7000000060e41e6a00000015bc50f746000001b9d702a040000004bab05fd7000000f0d409dff000001f247037e0000000ef972387b0000010a2c09190000002dd9b047f700000065d2099d500000222ec0ffcf000002655f065a1000000a64806d77000000ff3610240000000b3460374400000077ca15b65000000fa6a0fd27000001bf7a0385100000048d618b56000003cb0310a9f000001535e02e3f00000109e70b8ed000001247d16310000000a94d03d9d0000010f701677300000195ac07af4000004eddb05d4b0000004b2c22ddc0000016ca90d2bc000001b42c041420000008b8110f08000001ebf20ed5c000001193d027a1000000c970125db0000010c6e0ad2f000001f58f0400800000097cd0cee2000003e77a1e20c0000026e1205a9e00000066c908bc50000011c310cd29000000e6620219d00000075c10e1e6000001af0e0d395000000cda306517000000523613d7b00000216501b165000002fa9b0545d0000007b540a820000001361c10515000000d59302d2d0000023b5827b030000035b3809bba000001c95e0d83800000046d915d58000001371c0d858000001805202c820000004eb70a9cd0000019a8b0adfc0000016c8002f5000000088951a84c000000f57306e7d00000b9cdf06b1d0000004cf60b2fc000002950c0c4f8000005760503d2f00000059cd0579f0000011b2c11e160000012ad7035c6000000c45f0caf90000015eea08bac000001b36906ece0000005da6369ff000001c7281b7f0000001eff804b02000000789d0a070000000deb50a34800000099fa030b4000000c3460d4e0000001f1bb0d5bb000002018d0650500000047061a4cb000001ce0611d8100000161a903071000000460a082c40000013a1e0a5e9000000f9fc06d81000000979d13621000001155008dae000003d4d0047e30000006f1c08da80000030d011c41200000294cd05a1b000000844305e6100000124e20b959000000d21b035bd00000089881824f000000fc4e0953100000123b9048e500000051184dbec000002f69214df70000020a42060a7000000c9b50816e000000c21e12556000001129302cda000000951915dd1000001c1610b3c70000034d3d07a4f0000005bda193ef0000030c22170ef00000195cb02b7c0000005f89099ed000000df9a086e7000000e42a046e500000080d7141a70000012c0a08f48000001906e037c4000000693e128f30000031a8e1cb720000039f530563b00000080ee05a80000000ff0a11dda00000127e0028080000008d030c119000001d07f0ff990000011e6507d210000005fcd10f560000031485310040000023400057f700000134560eb8f00000172af1097f000000b6ae044b300000115781b3180000019afa091df0000028d100b851000000739412cb4000001801a11315000001d7de038fe00000054fc0838a000001c1790fe6e000000eb2803728000000726f279910000013536091d50000073fd003c980000004fa0118ba0000028a140ca1c000004ad7904e960000005ca305cfd000001043027059000000e9f10306e000000b14a1072a00000272ba09b780000015781069af0000006ca9201d2000001a9c211e67000002ab5b03b190000008d4708f69000000f4c2096110000008ff302f45000000ba360c848000001faa708fdb00000347be0d98e000000551a263a7000001c47610fd7000001bb20035d90000005c9c088e8000000f1ad0a170000001072f0d73a000001a17513797000001051709616000003303403fbc000000627108a63000004c0790d987000002b42203da40000006cda055800000019f9b0d467000000da44035d000000078150d6f10000015a7a0f5f8000002068b03e55000000455a4b053000001febf14a6600000167f0030fd000000ec2b0920c000000d2aa10d85000001094102b72000000a57716c07000001a87c0b9fe0000032fce0646b00000048be178ca000001fd3f0f794000001b544028640000004676124710000013ba008cd1000000a7ba02e57000000ea7c13d450000013a5c09d09000002fc00079bb000000755f0aa3f000004c29b1eca7000004065308614000000bddc067a700000146bf11e7600000119b70293b000000793c0d872000001ce86090cc0000012e10057df00000092b70fadc0000021d1419d03000002b48303e7b000000a4c3099f40000011bb411b75000000a1d00334d0000019ea8173e5000001b5cd0b152000002e60c072a400000071571b89d000001aed30c945000001f73602e3e00000063c20754a000001de2e07c3c00000161c902a730000006e051c77900000117430710f0000031b96061b30000006b650d589000001f21d1072100000a2c650479a000000533b05b29000001a5dc21c3e00000196760298c0000006f5d0b5c5000002a426093f1000002a132079950000005e59304dd00000196e01db0b0000031191045c600000089fa066d5000000c4dc0d203000000b4d8028fd000000a0950f940000002ab4f085c000000487ed09dde0000004dc4179bc000001b7240ccda000001cfc4047430000006d5607f5d0000011e8c13fb3000002c187038ac000000cf43249b0000001478a09187000003342805ac50000005b1f0bb0c000001fc3c1503e00000240b10652200000080c80684f000000f8e41389c000000b1220323700000070291d7ef000000f56f0e89900000128cd0576b0000003fb11b2dd000002a860129a700000256d2028c100000093e6088ee000000e5650d7fb000001051d0320000000138ab119cc0000014daf08b68000006435c065c20000003b48274ca0000015ae80d4d90000017e7403485000000703c11015000001b63d0a2ae000000d7da026e3000000a1d010a5a000000f91f09b65000001f64605ab3000000c4f70fada0000033fdd191d9000002ae460953f000000959d0816a000001002d0dde8000000e9a8024930000007a0d0d204000001c67611b75000000c9060563700000059a8107fb000001ae0641a7a0000069935038ea0000007b90, 0xd7200394f0000006f7b143d500000113120fa9c000001608e042b10000003d57182150000040991147c70000021f2903179000000adf208abc000000e4020b4ef000000e2a603a2a00000156e813c3e0000015b9807f5200000618d506c9100000038202dde50000017e410d915000001644b032ca00000069541294800000167840a33d000000c94602592000000cb051318a000000f08f09735000002738a04970000000ca851349400000306c5190e6000002147f0945b000000b449076b500000105140e0550000010ff4027490000009e410f9a9000001b4661c097000000fccc066380000004e41148530000019d17505be00000500e903d440000008219078f500000156a20b9fd000000ade402ea10000015ed31c3e00000020ebc08397000002b1240aec300000057e5125930000016ec00ac400000019cfc02644000000574f0aa0100000145900885100000116b7041ef00000084bc23ca8000001202808a0e0000052c8c06c1d00000053350c9a20000039fde0ee61000002eb8806a100000005edb06171000000ce46187d8000000d40102d48000000d3040b1ba000001830c08f1d0000015cd7065a300000060e635ed60000015d7217aed000001930b03d530000007b2906fea0000012aee0b4d6000000949f02fcd000000c6160e44a000001dbef0788200000203890706c0000005ce527107000001cfc216c8f0000016c7f025d20000004c6c07c87000000fea90ae55000001cc86040d3000000bf661b35c000001118b0aea1000005711504df000000066ac0cf0b000003a6791fcc7000002a6fb05da0000000888106549000001488e0f0990000014735041030000008f870efe10000012f710b3390000017f41043710000004e713165c00000242fa13300000001c7270484a000001d60c0778100000151d21ac1e000001c296037a6000000addf20295000003afe0081c000000325de0800c0000003fb7234070000020067107de0000018b8b03a78000000500f0abda000000fd27078ed000000dd1d03d2b00000078cc151ea00000127f60bd730000016cac03f08000000f3c30d36d00000341a211c400000023c0005e8b00000072e509c19000000e10a0ed05000000d0ff02aa00000008b17193cd000001665a0c300000000ef380668900000045c418afc00000380a3259070000026e2e07f3c00000098c108eeb00000121720db97000000b412083b60000016c92192990000016fcc092d000000202a50c33900000060981b10e0000025a610f254000002869702d37000000409f0a75c0000010eb907804000000cbfa028ec00000076054542e000000dd0b09dbb00000a6785037690000004a680c75f0000024ada0fa29000003219405f7a00000096c0083c40000013aac1824b000000c92f02ea1000000803c0d4bf0000025d4c0ce4e0000016aaa0679f0000004fa41b14c0000016d51123cd000002d10d054090000008b4a077ac0000012bf108c6d0000008fd9028f7000000efd30ee9c0000020ad80ab6a00000306520e00300000052304741c0000027cb10d6bc000001a8240326e0000004bf906cb6000000d9f909e6000000121ee04c1900000107ce12bbe000000f4ce0ad210000032d240481500000099d709e9300000442890efd500000280e50399a000000989f0563c00000105b00c6a9000000dde8031d10000006c9112f860000012b970c17400000288c503ac2000000674b228ae000003008819fa40000017a0303426000000964208960000000c63f0e3f4000000a8b7031b500000128600ce720000024f440cb71000003149007c3a000000483113d9d0000019f0e0d4e400000174d80284a00000057f810d4e0000020d270851c00000122ac046c6000000ce6416341000001310f0ab77000001ce1e04d670000007bc10d078000005a75211e3f000003f45a0a5fd000000bbeb0a47100000107651deef0000016430029a80000008e140d770000002302d081e00000012204041820000007b8d0b7570000028f691dc3d00000311a9054ba00000083fa0757c00000107110e6160000009d0402a6e000001640c19d6200000184020dd6b0000023f720cac3000000667415c3d000001fd2f116120000017547028db000000619408790000003b505097b2000001049b027c000000071d0387d90000016c61074a9000002752303cec000000699b0b0ce000002be8d0cf2e0000043f7f051ea0000004a1e05b94000000f08315c7a0000011cca02b95000000773e0bdbe000001eebe08873000001bb960820b000000585d1bbbb0000019f32261d300000244390401f000000810a0781100000153970a4be000000a495028cd000000fc9a0e06000000376a907395000003c4d5091f30000004d801e50b000001bbe8179a5000001d97b03f820000004ef2081ff00000142fd0a32200000146c504005000000d5e41bef600000174330ae070000046bbf04953000000503c0bea6000001eb8917cbc000002215a042370000006dca0529a00000123c10e688000000e54d03106000000cee00acf1000001185412b6700000143600407c00000049bd122ff0000037ef0165110000015d380298f000000b6f90b482000000fac30f61e000000cecd036e600000146811700400000171f00a416000003ceee07c650000004d76224a7000001adad0d1660000013eca028a400000063990d4040000016f7e0a57b000000ff89027b7000000f71a14fa60000011e250937a000001ffc4054fa00000119bb0d673000003291e2bcd6000002af8c07fdb000000a0bb06deb00000101940c8a5000000f2f0023f600000079c30bd060000014aaa0a451000000f452088390000006074103720000019bcc186fa000005267f03d710000006f1908c8e0000011fca0c84a0000009d6902af2000001224b28db100000172e50cd2b000001e50e07bb000000060671288000000188120d3e10000018e600337f0000004a5412277000001c62008ca80000015bcf02856000000715e2408f000001096807ff400000757f307622000000516f0b57e00000210200f215000004d411055410000005ba005afc00000107a320927000000ecbe0357e000000c1e20b571000001d96c0836200000119ab07af1000000539c34868000001519d13f0c0000024f4d0416700000091f208ba90000011e6c09f3b000000968903360000000d09e10d62, 0x689f00000051d1100ce00000179081d14b0000043f4b0478d00000071920855000000135ef0a5b30000009a42030a3000000e0be2028100000151350e726000001f458085bf0000005cce18dfe00000178e60c3510000016a3402cfe0000004f870fcce000001db140b46f0000016c5202fb00000007f963b06e0000010702088e7000005f62f0b6770000004c8b0dd6d000001fddb0db6400000451b10516100000066f20616d000001311f163a2000001328a03592000000cc9c0c00d000001e7510891300000170a9092e0000000494e291230000016690127fe000002c5ff053230000006a1c098850000014af20a156000000957802e9b000000cabb0f2b9000001ea1b08b210000030a2b0575d000000778d2845e000001bb7e185e90000016b310268b0000004258077c3000000f4dc0870b00000171e204df5000000d2b01ae87000001032a0921e000005210104b440000004f340980c0000028f5112ff50000021ecf084bb00000083e205707000000f4de10c6f000001496f084f3000000abd921d6200000119e80b1c10000010ef603fa400000050a71e90f000002d6141542a000001f40d034320000011d5006a12000000dcd914acd000000b25c027a9000000b91b16fdc0000020bdd0b00c000005c66504ce4000000506c19cc200000279e50e04a00000199e704a450000004c250f7c10000017dd507a1d00000128680346300000090e71708e000000e4320cb32000001e194038f20000006ff6118c80000048dda17427000002b613048d6000000646c06528000000fa8b13b1200000112950329f00000092810e34c000001a78b0a695000000f5260974a00000069f60f6cc0000020cc025b9c0000027fa90507b000000c1f00a43800000165780d2af000000988f03ef9000000f8a711b87000001de290b6e80000028b6b0f7b50000009e5511f9100000161d2102ce000002cdab0350c0000004bf20a65f0000012d1409c1f000000c7c302ea30000009cd9243e2000000eb150954300000416b80600d00000046c60fb38000002418e0ba65000003ffd1046480000007928054f0000000da2016e91000000b13e04221000000b1ae0f80600000202200be90000001eb9e079c60000006b131c80a000001be6b1244600000214ce03b670000007c05073ad000001d0f40929d0000009ae70293a000000940e0d5ed0000044bef096360000033ac30928200000048b439b34000001da2b0e12c000001602c043b30000005fca0c974000000e505091f0000000fe770563f000000dcb8135c7000000e88f0af07000007279f048100000006f99083140000038064117a80000024a6604d50000000935d07e780000014e9c18a26000000be95031b500000080ad0c73200000145c711866000002faa204e2800000058fc30ccb000002dade11c680000017b3e0324b00000090a90977c000000c1db0f498000000c3bf028e40000012e4012346000001cd180843400000291be06a9e000000495c23bdc0000015ea30d3b90000016827027a000000067a0096880000010ac10b8f7000000c5ef0410d000000c7ae1fd610000017c020c70d0000027cd804b5200000062630ed850000038f4c145ef00000456a10790a000000933c08c38000000fb8f15bad000001fca90339100000097fd0cec30000020ebb084f10000012b88059660000005b3e0b96f0000028efb1f794000002a50a048be0000008fcc09ae600000140100f7990000009f5b03b6600000238e217777000001d71b1293e00000209b10892f000000754119bc2000002bc3f0e2dc00000254ed028f50000007a600907700000198270864900000147f80288b000000b8ad2161b000000f6de084b600000266e70458c00000053f70badd000001f1b2117b1000007c72f05153000000539e057d5000000eae21106d000000f500034b400000086ff12a9e0000014116080c500000159ed0ce9d0000005614208290000015f742ed8e000002561103487000000743e0739f000000fadc0a06f000000a52e034f3000000a5f10bb4600000302ed06e0400000395cd071ed00000081111c34a0000019ac9166d300000184d8027a5000000476f06eb800000110c70dc400000025b030343e000000ab9e22b9f00000123eb08011000002f6c40526700000046ec093da000002ecba152d2000001ee17050290000008b6e059e40000012beb10416000000ba570378f0000008ed80dcfc0000010b0318bec0000021e6203d19000000413c24f69000002ebe81164f000001637402e68000000c9fc0a2f4000000ede114934000000c64602ef6000001231a15f9d000001541a07f0c000005f47a07271000000465a1af580000013c7a10017000001e43504292000000a1621f77d000001ca1a1208c00000151d3022b6000000c3a11c73a000000f15d08ee8000002549b03d290000006f510cf10000005b9441a72400000277d705248000000677407cd40000010f5c0c254000000dd370239700000077030d4c4000001710b0a64d000000d6ae073a3000000501911af8000001f99824d9c000002f2c1058d80000006f2007e9f00000103d00d7aa000000a43a02b8b0000017a442daf1000001d18a0b693000001f1fe1101f00000050eb129a30000013a360b91d0000018ee2029b5000000468f0ab550000019a3007cea000001268002a76000000abfe1ea6e00000119840816200000577a7054e3000000553d0a06200000292210da4f0000047be70398f0000005eff04fc9000000eb450f135000000e647045ce000000c2420d972000001677008d760000016c7c07e64000000520437864000002d14e1a653000001e4f406fa60000009f1a0dc8800000104300bef1000000aa760246e000000c1400caab0000024039081af0000029f4a0630400000054622484e000001c488113aa0000014d6b034830000004f130699700000140200a51f00000141a405e3b00000097e917ca30000017f3f096da00000515e5050ae0000006343092a9000003475a1cda7000005b2b104e99000000710b05a3200000127a00b523000000dac4033e100000075f11200d0000014ebd0ee8f00000154c40427a00000063ed67bd300000245cf16789000001af4803c22000000d4310772c000000ba420e66d000000c7a1028d20000010f5111c4700000252bf0ccaa000006218b06b5d0000004c8c1843600000, 0x9b2009cfc000001013e0a7f4000000b5d80307b000000b2ba0c213000002c9e70a2b30000020b6c053c90000005ce91ad10000001d62b157f50000013d7c03a53000000512d06e0b000000f7340bcc500000109ee053da000000cf601a3ed00000132450b435000005957304c0d00000070fe0a7af00000295cc1e61300000334b605952000000685e0623b00000154260c464000000cdd803dac0000007e8d16bd700000120470b5310000014ab80475f0000004ef94df960000024de6166630000019a3303c43000000b89d07cd2000000df4a10257000000ced302865000000c38b12c340000026e6f0acbe00000457670745d000000466317319000002763914b720000018c2f033620000004a7d09f91000000c6fd0836b000000d7ec056e50000008607139340000014a8a0ca6500000170b203f1200000075870d4f10000031df6163e3000002f1eb059c80000007617073a60000012ce3142330000018e3a022d00000007b85102d20000021b050b59f0000013eaf05d260000006f23110fc000003172931b0a00000299fe07fe3000000c2350ddac000001fc280f0bb000000bc4e060ee000000f82e1eba1000001832f0c6dd0000027edb111e600000083e312726000001366a0dfa6000001baef030ca000000570f07b2c000001394d0aa47000000b9a0050b400000066d22695f000000f3dc09c6d000006b818047cb000000430d116fd00000272ac0d74e0000031d05050cb00000077f906b9d000000f0713853b000000c80a026e900000096781d3ff000003dd8a095cb0000015e09061e100000064c536f5c000001f7601444d000003442a04d1d0000008c57061b6000000e3fd0c9ab000000a5300287a000000c0fc0c8ed000001e91707460000003aae20805e000000630a296cf000001b0ad134760000016ee60368900000065bf07b90000000e34d09b78000001886007f830000013fc112ca2000000e1040baa20000042f190565d0000006a25078db000003d6890e2790000028bf80421f00000069c206bdb0000013f370e19d000000bbc2039210000007e0a0ba6200000184e415f820000017090039a500000054863296e000001e69f11c940000017f1803371000000900a06c02000000ba4b0c6aa000000f7ff029f0000000bff6107230000017efd0d45f000003a84d068ca000000510d125ce0000023a400e6d7000002713a030ab00000049850bd7f00000164c70aea2000000d45502dd3000000cb0a1e963000001e8c609196000002395005006000000697709edf0000050951186fe000002d035099f2000000b0980725300000157ea121430000010eab038a1000000a6500ca54000001a8a4089b000000138c5050c7000000bca60d7e200000357a52df40000002ce0205101000000a81d0967e00000107b40bea90000009ef6030d20000015d2517d6c0000018e0f0ac9b000002bada09b9f0000004e5914675000001b9600fcf9000001bb2202b00000000510c06e070000020927076720000010dc70380100000069f316d36000000d39b084710000047ff9055fa00000045c90e4be000001db250ea040000081b3d048680000004baa05553000001046b19ba40000011d4e02871000000721a0bbc6000001c40e0899c00000185a80763800000057de24be800000199331d6430000020753065d9000000aee007fa6000000e96113641000000ca4c02804000000b22e12afb000002875c08219000003f1b8096a00000005b7c1ff6f00000175690c5700000016f3a037bf0000005988069420000014b530d948000001c11d03334000000d5c42426800000133c3090470000030af306f77000000458d0b4d4000001de7f111220000022be905d70000000866005728000000dcdc0e565000000c751031ac0000008e380f4e4000000ee24114e0000001d89703efa00000048e51d834000002c4681889d000001c1f102e9c000000b62e0c34600000126d60c886000000f6c90325f000001abc415f6d00000156de0905c0000075f67058a60000003dcc2cf5f0000017c800e782000001afc102d09000000692e123f4000001669008b97000000b20d0425300000093d410d7800000132b409628000002e60503d780000007e560f375000004323f1aba800000205130bf4c000000ae610636a000001233a0f826000000fe3d021a1000000987c0caee000001d9330e39d00000123de071e3000000519c1053d0000019d7b305b800000373ea037d1000000665d0714c00000128db0df5f000000a2c903411000001267c16c440000019cf809fde000002659b0fedd0000006556122790000019cf50b340000002699c030e4000000672b0eee600000151d90857d0000012ecf0379b00000068f127fab000000d5670d3b7000004297d0897600000051870e09e000002ee080faee0000041ba2046180000005469059490000011dd4114f5000000fe890297e000000a2460e3f00000019de2097d300000166b7056cf000000569923f49000001ca341d1780000018414051060000007c81093320000015aee0a179000000844503d0e000000d53911143000001d04f080df00000225d706e6c000000754222eb6000001c48d255ac000001330802a9e000000570a07f76000001017c0ab78000001a0310377f000000cf7d26589000000e33f0837c00000b66b104a250000007ade09951000003c9ea191d60000028ea906e9d000000bf0006be1000001339e0d3f50000012d470483c00000088c70f92c0000014a030eec900000157bc03d0000000061245fee700000213bf1564500000164cc046eb0000013b7507f86000000eb7811a54000000f4a104e8d00000095e616b0c000003dd8609a8a000002a72706f1b0000005e881c2da000001aece0f6c40000018a630312b0000004a6609dc7000000dd7507f2f000000d6e40333f0000007f5b1e68a0000014cb10dce8000001626b036df000000a4740ef820000037a741252d0000025a0706440000000aaa708884000001094b0e5d7000000e2bf02f3400000085b911a3d00000183270d0d500000128bd05d9f0000004344148ef00000280d024f920000034bf205bad000000a89f098bf00000172ff0e015000000c63b03e540000012aa81e2e100000141e20bd2d0000020fe60ba2000000065bb17d270000023fb10f207000001c1950296e0000004eb109a990000013bed, 0x15da700000297bb09b8b000002e6ea062250000004a2e1ab4f0000022a200e6b5000001b8dd0319800000057ae0c47c000000d66e08fcd000000dd7d0338400000074c0276a500000173fc0db33000001860b036d800000098cd0e7e70000036bcc118f3000002661e088c30000007f3f08998000000f36e10a4a000000c6c002f2c00000087d90f44b000001b7f70c642000000f47b05bf9000000472d198a80000027c5c23fd50000024c9a05173000000a4a2093fb000001a9ca0ddde000000a9dd06224000000f1d01984700000162a10b087000002d3be0e543000000649810e6800000201a6158b2000001e8c002dbb0000004d8d0a3ef00000161f109106000000b657030950000007bec4a43c000001359f0b0b50000058a5404132000000525d1181b000003c11b0e9a2000004413f067c200000084ca07347000000f39a1ab4a000000ee92028e0000000737e0d0c0000001baee0f33200000179250670a0000004e691f3cd00000171d114616000002470b05a560000008756070230000013d0809f29000000a742024b0000000c2c3110e5000002b690082fc000002277e0da20000000426532e2500000211e70cab800000202f504291000000615107763000000e7dc083330000014d7f07a2000000102e212fc8000000e34d09cb300000320e805306000000d02009981000003c9ca0f07700000239d7051d4000000707a0689f00000134940ff19000000ce4b031cb000000607d0d2e60000013f3c0ac9c0000026c180485e0000004de221706000003c1382283c0000016fd903451000000de6e06a08000000d1b70dbcb000000ed1c0381b000000ce380df6100000248030a7d70000036cb306f9f000000458e112c0000001f20a10547000001c75f028f200000066f40ffc0000001468b0a4a0000000df9503893000000f68b142dc00000172680b819000001e7c30459800000061950fba400000ae4dd19acc000002fb68118d0000001344f0cd720000015b8c2dd08000001d3f30243100000086d10edd20000020743078b20000017cbe0468300000063710be5a00000262921d589000004b45b03de60000007752077be0000014eef0c313000000a9e002d4600000191c713185000001ac3709e6a00000245d40e512000000522613d07000001b79f10fe400000147a1024e700000041dc06d55000002cec7082bf000000bf6902ad90000007f81193dc000001526b0953e000001ea4903d7b000000672d0cba30000023f020c67d000004d97d047770000004a2b049eb000001280212a110000015ab902cec000000768d1022200000179f707c1b00000150a20853a0000005aaa1e589000001988a21ad5000002443c0459900000080a80890000000145850b89c0000007f41041f2000000e9b70cd76000003721707b97000003e0ff091010000006c171b20e00000185b60f1c700000224c30356b00000046b90c03e00000124a90ab69000001ce6004a59000000a5ad2721c000001359109d0e000002fe7504cd500000044ed0a6a100000221a914516000002f19b0479b000000789c05c7700000141420e509000000c2ab03ae1000000b3640d9c80000015ca91888c0000016ba9046580000004653155f9000006abe816b4c000001ac1d02dad000000e63409ebd000000d4fd10bc6000000a90a03cf80000012a5517fc900000164190d2cd000006a9640a7240000003dd81e706000001bda90eb27000001537c0343a00000065070afe500000159d60bccd000000c39d02d2b000000f45f124680000012bd8099cc000001d2140628b000000adb80a313000002f7dc1f4b4000001f073065cd000000872606dd100000124a10c6be000001011d0287d00000084470c7610000013bcf0b268000000ffdb07e2c000000469912276000001c25e19d6f000003af6b04c310000006b52086be000001ba1e0bf41000000c0ac03650000000d9f72960b00000160e609d76000001ed9a087dc000000721211fe40000014ec20f9070000015fbe02daf00000049f20b7e2000001c6920995e000001841402a7500000070342c46d0000011850094950000041de806e3500000054660acc9000002e1d20c66f000005684a05324000000517e05a19000000edaf0fee4000000c857050d0000000dc9f0cfa700000190c708ba80000015f3b07f15000000516e232e6000001734518421000001de9a05b9800000075420bddc0000014eff0dd6d00000097cd028c6000000bd78137cb000002b00308ca200000201a408236000000805f452ba000001e39c179a20000014957029e60000004ddb08b750000010fac07bc50000018fdd04748000000ef5320bed000000f8b6087520000044e8c04eaa00000055db0a84a0000020c45169040000034b5a06769000000892606765000000e6c40e5ae0000016aea041ff0000009c18165c00000011a050ab3000000146c50504a00000055701fc86000002924513289000001cf4d03deb000000bc6f06759000000e5b91058c000000e150043d7000000cc6f11dfb000001e3640cd8b00000448f30557400000047341a328000003331b1458f000001e5ad043ef000000486b0b0dd000000d1480836c000000d65f0410200000096e7149f00000010f7d0d388000001e39303d67000000a83418cd000000324df1e5af000003a07e04c3d0000006d7405fab000000fda012cf6000000e3d702d340000007a190e0280000015a6509e6f000000e9110782a000000622e1be4a0000025cd123eec0000028723054ed000000f52d0ed85000001951b10b6d0000009a8003e10000000d153155b40000020aa40bfef000001cbe61d565000000936a15d2d000001aab8191e8000003076703b2a00000050fa0941100000138dd08509000000c05c035e1000000848156862000000f2f108419000002b9a404e9a000000517a0d1fb000002272c0cc35000002f43f0436d0000006383055c7000000dccb20938000000b41003934000000d6eb0c09f000002002108a4b000001d58b05fc400000048a3173710000018874163ee0000029dd40461f000000a0d405ece000001623909632000000b7670282700000084600dc5e0000035d500928b00000387d0092100000004e413342f000001c5870c13f000001a0f2057980000007b700b6a30000014a3c0857a0000013fd903ec3000000f3ab16151000000edee09dfb, 0x271f0168d3000003f45503e430000004b4c0a4a9000001478d07ed6000000ce9a0350700000072b032be7000000cd5b08dee0000037e720454f00000044250ca900000024b140d0740000037739041a00000005ed805654000000d6261f19f000000b2c9040ac000000c2b50d07e00000224820a161000001adcf065a4000000476017d67000001614215994000002d90e03a300000008c67066f00000013271084d10000009e6c025a200000094860c740000003448809f610000035057087c0000000461c26ef20000018d870ef2e000001cd24068c900000077470ef100000010d25085c000000185130486a000000dcef1962e000000e14108c62000004a39c03bf1000000614807d4c00000326dc10b580000026e8603d51000000940c05d7a0000017a0a0f874000000d92f02e700000006b6611ec300000141ed0c844000001d55e060a60000004d7a4a252000002c22216bf5000001fda8031e10000008f6b08102000000e2620bda4000000c4c002a7d000001261210d300000024cf408390000003005105f66000000581e1369d0000015df40f4a70000018ff602cef0000005ad0098d100000118b00ac4200000124af038d9000000ecb71ee4a000001da400b190000001bd1c0465c00000061c20b21c000003e0df157740000050b06061260000008a6f071c3000000eed119056000001377402533000000b9c50dbca000001add006f6a0000013c0a044460000006a8c0d2f900000280ac1767b00000226100411e000000bb54111e7000001442b11ec200000096de04180000001bb091b78600000198fe0e012000001fc7d088bb0000005709175c2000001c07c0b099000001df2f02c490000005d3d06ab600000195b2093af00000146850253000000091e91baab000000ef400939e000002e5a405cd900000058ba0b45b0000026e4d1341400000430d204eaf0000007aee0560c0000010a2610389000001086803a8200000092d20db37000001531307d820000018d0a0bdef0000005b95284700000014d332afcb000001f3b803d9e00000089d707e6a0000012e440c3400000009abf02a0f000000a0ed0e1d40000025f9206b900000069c9706723000000680c1e28f0000016bf31466d000001a778026560000007583076ba0000013c970e69f000001881003d55000000c6341d3220000014ee60a95e000002c9d7060f20000004c950ba7500000207e01771a00000247ea0578c000000870605dd30000011efa0ef25000000d82002aba00000077b41243f000000fc451374f000001ec0703abe00000046c72359d000003b6da12b170000019d690292800000105d709c8e00000116771008c000000bac903194000000e8ae119710000016b7d08741000006e2d506971000000540327064000001e86b0bf7b00000192fe030db00000066cf107a5000001a2c30c81200000128b8027da0000009f8615303000000ee2408ba4000001a62205159000000b6121310d00000534b118b1c000001f4de0625a000000698e07d2000000119440d015000000f8160237b00000074c10d5550000018c3b0b46e000000f7fb0569c0000004ab317738000001d7c326b8f000003064005c760000009b4008d52000000f098105800000010f7603594000001b1e11d3cc00000248a50c3af000001d32c0b0a2000000517c171100000014ebf113df00000151aa0340d00000044100b666000001c6a507dad0000017c4d02f1900000090311eb15000000e5970a260000005508305a1f00000056640b68b00000251740eb7b000003fde3041f90000005d9e051f40000011d211084f0000013c29049d0000001a7f60b680000001726d09164000001fa5f07de4000000471f49067000002b24e2455c0000021c9d05c7a0000006ec40b29d00000106670aa2800000089c302ed9000000abc20be310000020ae6090dd00000342fc059560000004ff31826f00000174220f7610000015a7e0285a0000004a9f0709000000177100c8aa00000143370528f000000a064145ef0000017add0aa23000008343304d18000000620109272000003529c1c069000003f74405b12000000886c0616b00000199170d1b3000000d3f003e1d00000093e30fb2700000108d60d709000001806e04d960000007dde3379c00000297bb204e300000184bb038a1000000dbd1076b5000000d4131049c000000f1e902b89000000a60513efa00000293310ae11000004cc1c0568a000000530514d250000022906105600000015f0f032a800000045830db91000000e0bc07c38000000f7fc04f9a00000087b014927000001082f0a34300000184e00368c0000006db711acc000002e88719b780000036c4a0642e000000a04806b70000000f66f110d200000145e60203600000086871273d000001bc3d0ce560000010e4e07de900000069141720400000206a8453fc000002b69408bd7000000fd500f7a6000002743714660000000c8ce0362100000106b31c29c000001c2ad0acd40000035d651077d000000631716531000001706b0d43e000001c02f026be000000451a080370000014e360fd09000000ebeb039b9000000707f2844a0000010424092af000005013d0435800000050de0cfc800000242c2124ec000003316604054000000645e0476f000000ef79289e8000000eac90397900000081d611a190000023d19090070000010e8405d6b0000005a0e19c17000001c59312b22000002967e04c960000008c160625e0000012cea0a0b7000000c1e502d27000000fcc00e0fa0000020f6b07132000002e9030d2410000005bfd25c95000001b1040f9fc00000222fa0386a0000005d4806c9d000000d9dc0bd1b0000010d4f062f80000012a2811094000000f21f094890000041eb6047c400000067310745300000677480e0a0000002d90603c2400000064e705d3f000001aa250de4b000000dff50574e000000778f0b834000001232713da0000001969904721000000601e2dfb8000001e71c15a5600000170a9032c5000000bf6007953000000cddb0f251000000defc02cc1000000e7a81575f000001fc5911b8d00000313e70700b000000404b186fc0000022f380dfc50000021d560251500000046ad0bda70000015ddb085bf000000ca9403116000000af1b18d74000001c63c07bcb00000417e005b8c0000005c370c4b3000006a2b6157d800000, 0x11f99092ad0000012d22097d5000001903212c0b00000139350aa2000000430a80417c00000079f907487000004047f0c9ef000002d74f03db0000000596905c8a000001a0d60cdd5000000e3780410a0000009b610afdd0000014475106b7000001df49042a5000000525f25fe2000002354c14d96000001856803428000000b1e507cbe000000cb660b923000000fc0e0270e000000bee70f8c7000001d0440dbeb00000358130772f000000429912643000002e77a103530000034e77027b700000041060e9b2000001216f0a05a000000b16503245000000c630137ed000001861007d510000051310049370000005ef90c1bf000007d78914ad6000005f42d06d99000000877607c00000000ed980f6cb00000100fb02a270000008ad60f2d7000001845607ffc000000ffab0645e00000071cd0efb60000022a2a1c44b000002cb4d043e6000000b00308c3c00000107040e428000000b89e0388c0000019257176f5000001d5620a93800000238a70a030000000574e1065f000001803e1188100000171f90267200000043f1070ce00000240f00800900000150eb0269600000074e12279a00000101d507c1500000319960666c0000005cc00e35e000001b6840f1f400000647920487a00000048bd054e3000001160e188750000010098025c400000086580ea3a000002006608f3e00000194d80823900000056f72dc20000001691d1c0460000020a5c04942000000836f08ce4000000f4260ccb6000000b24702886000000db0c11a630000030bbb0799b00000312540892900000050251ff7500000179220cd1b0000015d5703ad10000005f4f090120000014f2a150a500000266ad0386c000000b7cd3e94c000001613e07db8000002f5bf0672f0000003de40a0da000002cdb614096000002ad6e06461000000a7ed04ffc0000010a300ea27000001082c03de700000060b814353000000fbea0e011000001ab3e0430f0000004ad01c77f000003165d18e590000019afa03ed2000000986209fa1000000ebe40c264000000dd1503a0a000001322f0f6f20000017aeb0930b000007ab6f058a50000003a03305290000018d2d0cc2c0000019ec40366800000098480cb7f000001251a0bd14000000d52802ae20000010aa01603e00000113ca09b8900000215e204ebf000000a256132fb000004473723aef000001f33b080420000008cd705bda000000e8f10ceda000000ce4a02871000000745a0d7eb00000179c20e930000000d3210550a00000044ca118b5000001c0da27648000005155d03e780000006ad0080b900000108260db09000000a91b02eb90000014ec2201f9000001d2b208bed00000225330f1120000005c74114cc00000145f00b9b5000001603f02997000000426b0ff9e0000019b7b07e2c00000150bb02f470000008ec51ffd9000001052c0bccf00000453c80ba2d000000502b13bd6000004693b1857a000003018f0420800000066cf049b000000102a01195b000000e9e20301a000000863c0aac90000017bba0b78f000001121705b510000005291566a6000001d7881985a000001821a045d1000000644807474000000ddbc0942f0000008ea30395b00000101630c5110000020f6006ff30000020c16058e60000006b01246e8000001ba98141aa000001e91802725000000443c0798d000000fac9090d3000001943b04138000000e17d1d169000000edd109687000005ffab0467f0000007530095a800000415ca11ff50000020afe0934b000000d63b0858f000001739f0e07b00000150fe03af80000007fc90f9870000014bd40a6a3000001693e0403100000054332a02600000233b312ff80000019d7d034f4000001c85d07fa90000010f5e137bc000000e4880350900000099db1698c000002482208f9700000346bb0aa3600000043a31a5d300000269130fdad000001aca8035df000000603b0873a000000db1d0939c000000ccf0039ac0000007d771690800000155810f470000001468704162000000ceaf0dce50000032f1a12fbe0000027533055360000007d5907c4d000001415f11b6c000000d2f40263b000000869d129ca0000022e3709d99000001222e05b3700000042381be9c00000558a33744200000307c5059670000009314090c400000182570c0980000009c1703a0b000000d9bd1ba830000014d6a08718000002153409e7e000000592f1447c00000167820cbef000002798f02ae600000042bb0b31a00000130c60a523000001444502f620000006c7a3829d000000e1750a63700000b93eb036fc000000644a1306600000260310c6350000031785050f100000060cb06ab1000000d2d3176ee000000c1f602d2d000000933c0e9b6000001be231324f000001da7b0651f000000446219ec40000014bfb22f01000002645b05f4a0000008613080f60000013afb0826d000000966202697000000a60e0d139000002b18007828000002d9b3098a200000047c7481df000002239510784000001825404b5b0000006a3007ce4000000d6d10835900000112d604c75000001d42d134fb0000010566097b70000030f53045d10000007d6c07fa0000002f4070e03b000002999d046b70000006faa06bfc000001238f13946000000d45e0421b0000005f110f40500000170e00b313000001848905c59000000567f1fbbc000002158a1c223000001978403476000000a3c806da0000000ddc70ded9000000af6e031e00000012d9c0d61800000268f30842c0000045e050792c00000048df128f400000202c10ec760000019415025ef000000516e0d0fa000001558508228000000eade051320000009beb15d240000010ca70e484000001b2bb056b800000061c514a7900000783aa1553200000360630dbd300000120c8080260000016dc11533200000176850295700000091130ddbb00000191c407197000001992704b9300000081900bbde00000204fb1b758000002acac03dc40000009c4c0741d000001629410006000000b0690275c00000226931763a0000023b100dd93000002352d09e3100000050e51555f0000017ca80d712000001494f026bc0000004a5c0a2290000026b0407fd9000000db60031260000006b5d21926000001237f075a40000023e5c03acc0000006e0b0c5b10000023c120ce0b00000527870431b00000050cc05096000000ef1218be000000111f5⟩,
  ⟨0x3168e17f6a0000017097043220000005592099a4000000c80709710000000df4004b60000000828216bb50000016d4e0b73000000195f303dd700000072880df1f000002934318662000003bc0105d0e00000076f906b6a0000011956171b7000001817902a28000000815c1066a00000223fb0b66a000001065205cc60000006e5d10f12000002d45644fc50000027e1d06428000000e3590b9e50000017bb20ef0c000000cb2304aed000000f96e1f46300000193210a00700000289e90fa9a0000008c361321a0000015ff50da590000024685039680000003e74071c800000170730b791000000c1640502d00000079232294e0000010a0408cbb00000f31aa059c50000004e651535c00000234a90f32b0000032a5e05bc00000007608071da000000de8629559000000f3ea02656000000871114789000003241b0afec000001515d080c8000000853c201e5000001cdd912236000003025a048f5000000b5c50653d000000eec90bb5d000000dac602944000000caba0bd7c000001d93a079590000037b1c08f6b000000557326e5c000001a6091668e0000017431038d6000000522208c52000000f462091cb00000113c505ebc000001328016cc20000010c0f0bb5f00000438b904a020000006aa0084c60000036d940d1af00000293d903f2a000000667c06c26000001380b10364000000c048032a90000007fb50ba750000016435138410000019a2f03b69000000443a35cda000001f366158d000000150730305b00000090d5066fa000000cd320dc6a000000f5e10269e000000bfe312d960000017d09096820000048d16066e6000000580e13c3900000231fb0e8fc0000020443033d20000004e110a90100000123b00ad1b000000bfa602e5d000000c7761d65f000001b161085920000025d6505e8f000000664c0b659000005eacc1c08b000002cf6e09565000000ed7907cf900000188081122f000001316e02f6800000097e210882000001d1ff0a9860000016a82066f40000009b9210243000002990928884000002701004425000000b2200926e0000011a650c37a000000ce4103433000001a91715fe70000019bca0c650000002530a09d23000000514a16df2000001b8ab0cdee000001dddf040790000004ec4077ca000001b7f707d4e00000115c00293700000070fe18bba000000df020758f000003584b05ce40000004acd0eb17000001eb850c921000005b28904db800000053aa054be0000015f9f1a0bc0000013cfc0227100000063400cad1000001feec08db90000019f9f078fa0000004e773239300000172e61e5640000026590045ba000000d8f307a7c000000ef300c0b5000000d44c02a93000000e1c1105b10000034ac808efb000004ddd1095db00000052d61b55200000191b50c121000001b58503fb60000004c3a086ec0000014c390fc28000001d9f30372f000000c070241a400000186e707e57000003241c0afca000000468a0c5670000027af515db6000002848a0594800000088bb04fe5000000fac60dc70000000bcf202a990000007fb80f890000000ef2b0f2700000019030044110000005d771eb41000002bb3e13a27000001e5a1029d6000000b3410ba390000013ab5103460000012ee6030870000022c711833400000196b30a2f500000b3a8e052300000003cf929fdb000001837d0c21b000001e7d202a39000000583411625000001765b09451000000d8ea038d00000008ecc15669000000f53408e640000030126042cb0000008d510f9cc0000061c7221e050000021b6709461000000c63605e800000013c4c0e2510000013768029e300000075a30f37c0000019176112640000015a0d0706300000060b2117fb000001a10922df10000040d940395c0000007289080910000017cba0f07a000000a03202dd5000000f1ef1a9b800000172170ad0b000002600813eea00000056ef0ff5000000162010ada4000001d91d02bed00000061210cb710000013f69088ae0000013f4e02aef0000006df530c72000000f01709dec0000045a4b06d910000004df80f30d000002cb5f0fe0e000002f8b60434e0000005b27055f2000000ec22115ca000000e870027970000009f600c56d00000197d70af26000001534a054960000004f182238a000002131b1b3f900000185bf049d100000067790753f0000014add08ccc0000008df202d38000000ba6c1238b000001b68c06c4b0000024b3d05334000000645c1d7da000001aa9b1b37b0000018228035500000004b5107f59000000f4810a7640000026d3f03ab2000001007a205ae000000ea0008e3600000793ec04eaa0000008ead09fdc0000038be81b82b0000021d190ac170000009436065f90000012d790e55f00000113c50407700000099901076b0000012dd00fad60000014cf203fd6000000516940c04000002197416ae1000001660f033b00000015c8a08292000001049d15dcb00000121a803c6e0000009fe117d780000027c3008897000002c099067ec000000504e1d4c6000001e8700fc91000001ae96033af0000005a21092e5000000e4a609199000000e771036ed000000796f1826100000199de0e7eb0000017ff9042ed000000894e121780000046bcf11d160000028212083cd0000009675094110000011f7a0ece4000000d09a0286b0000008a340f419000001b87e0b00b000000f8d6082d600000057aa1aa7f000002b3452a8460000029526069f80000009fec09d400000019faf1020a000000bdb705194000000e68c182970000014b1109e54000002316c0e77000000062fe19e3b000001e8e10f078000001eed9037ad000000455b0c577000001463809bc2000000e1cb03beb00000092e35adec000000ecf00eb55000006bf2203e1a0000005296177c9000002b8f60e31a0000049ac404d00000000753d064f2000001041917d63000000eb8c02b5d000000725a102e4000001e87109fce0000017133073a1000000513e1c9d90000015f0611bb300000284b4047e1000000ae82062db000001919e088f20000009bbc02384000000a62814e49000002df4608000000002af400ae800000004dd237f140000020aad0c1990000017b8b03ea30000005ad10787a000000d7e008af90000013c1c06dec000000e05317f1d000000da6008ede000002d487044150000009e3a07036000004b8cb0f0080000025ca1044f5, 0xb6eb000001257d0449a00000097a346bd400000110e10b82c000005170304d4d0000004726138760000033a050e1de000004aa340684e000000635008f62000000e21418488000000fda80280f000000730a0e762000001d89c0b117000001390706c640000004c4a1af210000016f4711d5f0000026165045e200000093140786d00000157710929f000000a13a02826000000a1da10d05000002e2d70a5b4000002362c0fab70000004c0332196000001e7c20c2a30000014eb0045e300000057a907f91000000ffb007dab0000015f2a06634000000dcc513cee000000db310c3f7000002f8e004d390000009d9b08c4c000003bd5a11f0b0000022f77048040000006a5905d1b00000124ee0fc41000000dd5c03632000000641c0dbbd00000129650d1770000022cbb045390000004b66350c5000002d3a22188400000178330457a000000a5b209472000000c6890e975000000e8bb0316f00000124e212067000001cd8a09b9100000342850678f0000003b731294800000238fc0e26100000257370288900000082d10be8f00000178520a7a7000000ea7503c56000000e6771740300000144640bed2000002a284044790000007c030b6b900000721911534d000003881311977000000eb4c0b4d00000015dbe1d8bf000001d2b30252700000086ea0ef18000002afad09104000001423303daa00000062060b981000003103b1b8620000037f7204b46000000760b0802700000178680bdae0000009db00275a00000223781703a000001c5730bd630000025055115fa0000005365116e10000019a1e13c9500000137f3024490000004a3d06f390000022da808374000000c17d02cc700000074861a86600000188e5097ef000001f00103b72000000619d09af800000255940ce2900000462e00418f00000049b90501c0000010e66146c90000013905032a5000000781a112ce000001b1c80823d0000014e5c0c5fb00000067a41969200000250a82ba3d0000026fb503f4000000072090b93f00000111250aa0000000083fb03926000000d82b10b87000005b88108229000003c45e097fb00000064f129bb9000001a8840df5e000002460a032080000004dff086aa0000010da50acd300000185710649d0000009b0b1c1aa000001298e0aa8c0000032c7f04d9f00000053e60ae80000001edbe195110000024c0a0440000000080b9078e3000000e2a810512000000a20b02fbc000000b1410d18b0000010c6a2b2d3000001b61c045fe00000046d012cd70000053bb522254000001720f02fe9000000d1e409750000000d9250f4a9000000b8f602c2000000133a8120ca000001588d0a94b00000560c707ed40000003e4f21e88000001b1610ccd5000001476a02f1c000000734c0f01a0000013c740acf3000000c5230295d00000127e213f9a00000134f00ae88000001cc1e05852000000d65a0a7e7000002bb772971c0000021df4069a20000006ae507fc3000001145e0c5da000000f68c0263400000069e80c2070000015d830b92c000000da0405dd40000004a2c144af00000192ae1b412000003fa530544000000068db0a5090000016e350a898000000add102d9700000103bd25efa00000175260acdf000002087607d6e000000810a1174e00000181650d25c000001610102c6100000064ba0cb5a0000029792092a5000002260202ab20000007a792693f000000ed860aa0b00000449de072210000004c850cdc8000002148c0c820000003f9aa03b350000005a100536e000000df2311188000000dd9a042ae000000d9a60cabf0000019277088600000017f790759100000051942dcfc000001682116dce00000234f40499c00000095da0b7df0000019e3d09d49000000a1ed02cf5000000bde211725000002f5ee07b370000029bd106746000000624733951000001b002161d90000013c3202a7e000000442e0a5750000010f3807f3f00000162cb03e77000000cfc018376000000e56d08b8f000006b5eb051bc0000005cfd088d50000021301124ea000002a2b606c39000000759d05528000000d4b210ae000000100e6058560000009079190a3000001059c0a7fb00000130c10578500000053542485400000226c614264000001e3080439b000000cca2062ee000000e98111eee000000c7f303ba2000000a3281296d000001d81410381000004c1390529b00000053db1cd89000002c40a108af000001b13403576000000517908e0a000000e3e4081a4000000e5f103e450000009c1d14759000000e24a0bab3000001be2e047b70000009c861a9bb000002bac4197f50000030043050b9000000888a06d4300000106d2101500000010ea9028d900000076310c90d000001bf8f094c5000000eee306f620000006f1f16383000002f07c1fcb800000312ce0522c000000c21711bf20000011e4a125f70000009bf0032d1000001191a179f4000001785b0b2a1000001c72b13d89000000a5ee12337000001ca6e186e200000300600444c0000004af70b71100000178ce089b0000000bffe02ed50000009c2245795000000d655082fe000002e92604b4f00000047e20c111000002600c0c42b0000030b31040de000000599005c34000000d1c41ae4c000000a5f804801000000c84b0d911000002617809828000001838405fbe00000047801a7940000015c2d1a1f5000003108704dd30000009130067fd0000019c01094fd0000009456024600000009b5c0c66b000002883e084be000003b5bd0a27700000046ec3530b00000185130b0a1000001758e05a15000000a1150bc8f00000141fa0867e000001873103e1c000000ec36160b7000000fa1809761000004c58a0425e0000005cd5077d4000003a62511a3400000288b103e01000000786405baa000001d6f3103d0000000fe1002d0b00000067570deac00000136b70e4e8000002305605ffa000000483b30d5c000003000916f60000001b281034f700000086a90808b000000e1e00c88c000000a31f02da9000000ebc210eb700000210df09137000002a53c06bd80000004865176bd000001d88e0fc9a000001951a02c210000005c2f0b38b00000113de0d5af000000d6b10376400000101b632e5100000206080a4f2000001a6c1041b5000000852a0be3700000532b4144be000004c66b0766e00000080a206f6d000000dc4714bf2000001605d02aa100000, 0x55f1603fde0000005e1509817000003c75f0f5420000023972043fb000000820305bc0000001d4a713283000000d7dc029ef0000005b6b0d0b0000001773d0e94d00000208bd093640000004ad244b81000002c1ba1c900000001c43302b890000008dd70727c000000ee7f0c533000000a90803003000001296710b4d0000026bb80818b0000032d4505d8d000000525e15109000001a3970e91b00000163710305c00000069320a7c40000013c380a6a500000106a0038cb00000139431f69f000002f4a10a3000000022f190421400000065e60b62400000664b616468000006598c07156000000881c06bf3000000f20012c9c0000013c630259e000000aa9f103ee000001add906caa0000012a8904887000000549d105500000020ccc178960000021b1c048e0000000c6530a9230000012ee3109b800000083d60580e00000295fb168380000019ab5104f8000001fb4408782000000744515d64000001e3640c5e3000001ba2b0281a0000004ed806448000001a9870868b0000017c2f0288200000067aa1c1ae0000010ff3093950000029fec058980000004dca0b04000000207f315ceb000004043706c97000000743806237000001301e120c1000000de3e0290700000097170c151000001695c07ba100000194a5092a20000005b7d2eb6d0000013e0a25ad8000001f23e03e7b00000084fb077a0000000f0dc0cd25000000919803674000000b0df0c341000002a6cc07bd7000005ae53063d400000058b31edcb000001805e1080800000200f102eac00000054a00772e00000130ca12e8b0000017434048bc000000b2e2193840000013a0a0a548000002df6a0670d00000045840e34a00000200e61472c00000228570678f0000007a0906e4800000120480e79f000000ca800266400000093af10fac000000f9fe157b3000002f871041c300000042d21d27f000003ee4110ef500000175d102bb1000000eb350bada000000f66a103bc000000c9fa02f3c000000e18a13643000001698e07f7d000005aae30780c0000004b24238e40000016f970cb8300000156770307c00000076f31298a0000018d340b3250000016fca026e7000000bfe216d8c000000f340082cb000001cba0055970000007b120e118000004440c1528a0000021462056e2000000781207d9d00000123390ca1d0000010cee0229800000074da0d9ca0000017abb0c824000000f773052ff000000578d1325400000200e124dcd00000428df077e50000008d2409b2e000000ff5013997000000c24002f69000001b0e2217ce000001f1b30a187000001d5ef091a9000000598f12ea500000188f50c116000001665202e62000000503d0bba1000001ba67084ee000001773b02f130000008ef718f67000000ed4f08f6c000007ccbf05b3600000053df0c805000001fbec0eef40000030cbb04c36000000514804cd40000013e5115713000000e7600429d00000112a80f1fd000001bd41097eb0000017e9d079b300000053355d587000002216f2959a000001c36304ac6000000729d0849e000000eec409b650000009d15036fa000000a50e0e3c200000214ce07df400000278fd0582f00000056d519eba00000172be1354e0000016402030ef000000504907ba2000001a9430cf930000010265055450000009cd6156d3000001a6e2087ba000006c29b04bc90000006eab08878000003843c16336000003db0e05be10000007bda05ed00000013b2a0c5e8000000e84203813000000c06c110d80000010ed70c57600000147d20452300000062a6317c900000244232188300000178a204a1b000000ee880852a000000d95d0f72e00000100a302bb0000000b6081457a0000027d4c0b0f10000043b9506cb1000000491f133dc000002568f127cd00000176f10365000000049400ba25000000e84007ec3000000d37507428000000863c13e1b0000010b3e0ac270000016d99035c0000000605c15a27000002f47421891000003ab8307c200000007ab30845b000000edca145f30000013dfc026b500000091da0fe3500000233a40b628000000fa790897c00000066c511048000002665e614e3000002adee0ac1900000199351053800000243af121c6000000fda203768000001061a2a05600000204c00baea00000452300e041000000586f144c2000001b2630f562000001d736024c100000048fe06ad60000011f740bcc8000000e8b5039920000006ece2b50f000000e6f60a517000004105e0421d00000045480bbe700000214ad0e40a0000035507047cc000000670e04708000000d1f91ec60000000d07903c4000000086f7132580000026f4b0a3450000010e9a05c6f00000057ad1abde0000018971130990000036379043510000007fdb06ca00000010f070c2930000008bcb02737000000cacd0eefb0000025ffd076d7000003daa20a68100000075ad3b80a000001a2140f8bc00000227c803863000000696706d2f000000d9500a74a000000ff54060ec00000117821152300000102230a33a000004b0e7049c5000000639608ed10000056a8b0fb63000002526503be30000006ac406b8b000001ec390c4e90000010f8403f9f0000008b050c45b00000127250fda80000023dc103e9900000052f224c570000023b2f19bdf0000016a3702d750000008e4c06fd4000000d13e0df9c000000cd8402d66000000d8ab10b2b000002030a0baf700000396e2069ba0000004e8211ebb000002eab210df5000002236b02b7200000045190df3600000163d208ab2000000bba002fe8000000c9881d6cc000001843a080a70000033c0b057110000005f900b668000005668b16f6e00000449070692b000000920207dc1000000efe410dc4000000e1dd027a5000000b5bb10f2000000177640749a000001012105431000000761610df300000241951c14e0000030c0803d15000000a80507f2c000000ffe00c144000000a48d036b000000140ed16943000001fbf90e2140000025c60074d20000006b26100ba000001911b0ee310000019a3902d320000004a4506b5d0000034b7c08783000001963f02d7100000071ff1a62c000001122f07abd000002725e077eb0000004d331061b000001dacf0db06000005d25d059c200000053d90666000000125931e0c40000010adb02ba50000006bdf0e8c10000024f3a0b842000002151c087fa0000005833, 0x4f09206b910000008ebd065a3000000f94d1151b000000f774037fe000000906b1115100000163eb075fa000001075c05627000000773311aef000002319b1ab6e000002e6f004de600000090df0949400000111370f54a000000b7b00422600000129f818934000001ad990ab2a0000023dd9085f0000000586b111f7000001776c0fd36000001968502b7a0000004e7906dfb0000020e7907ccd000001573202f560000006eee1f705000001234e07b8f000003bc3706a17000000526d0e16c000001c9410ccd20000058ce004d0c00000059b004f9f000001225d168eb00000152300287d000000762a10a910000028a9f0bc83000001f91e0861a00000052c02d2f0000001602922a85000002c30b04b4500000091a308eac000000e8c10bc1d000000cd3202605000000d9310f4bc00000252f107c4300000303dc0881f0000004dce1a080000001bcfe0e2e8000001b9f3031c900000064100776a000001a723117f0000004935203a6b000000b7c032bbe000001ab5c082610000030afe08ef900000043b30af3100000324d513f5f000003f55207d930000009b8b051b60000011afa11cb3000000d87e03885000000701711b8400000105fc0c75f0000017cea046770000004628142e300000307f41299f000001a292038e2000000910609207000000c7e00cf54000000e729035f80000011c2e105be0000017d130934b00000a0522067c80000003ae725227000001a5820d80d00000154bf02cc30000007d6d0cc3a000001254a0ad30000000e51702f1f000000c5c613014000000ffcf0928d0000022a6e03e5b0000007e761664e0000049f202d1f6000001f60107f890000009e6505dd400000112540b41e000000fed10329e00000075f00cfbe00000198f10cf34000000ec4f0721c00000049c9111cb000001c9182a08c000004b54c0473900000084280814500000150470bf2f000000c28202d2500000185541a0fb0000026bbf0845a00000208010affc00000067bc0ef1c00000146610bd70000001615202bbd000000485d128de000001307208173000001230802f7e000000ba231e5f8000000e0b70af8b0000039879092da00000055590c32600000389631804500000335190463d0000005c1005803000000fb3d12ed0000000dfa602ca5000000975d0c237000001afa80a4530000011ae6062820000005322451f900000186e51d76f00000187a40508e000000661607986000000f57e0ad2d0000008f5f046cd000000e14c0c73300000196ab071bc0000021084056020000006c9225d6b000001766a1629a0000016b0d0273900000047290807a000000f761090050000017e6803a1a00000106341e272000000fea10784a000007bc9704bbc000000844d097a6000002ddb4124bf00000247ea0b422000001012d06c37000001ae300ef480000015fde03769000000835f10a5e00000150970bd6b000001c50e0418100000044742da7d000002870712415000001750402fef00000163b5079b0000000de8e1b104000000d4200305b000000d7e01d575000002a32f095d9000003911e0763c00000044e8258d500000214570eec50000019cb103a4100000051e30a818000000d61c0aeb0000000c4c40440d00000070ba196040000011e8b0e89e00000168d20569600000092a610b8d000002f7bf13b810000028a0b06347000000675a08cb1000000f47210315000000e3450250800000090c21d88b000001aad20a15a000000fd1006e9100000045f62d534000004684c460b5000002d10004b9a00000089c708f710000018e480d8ab000000a1db03f5f000000fc7918f50000001348f092c70000022df40e0920000005e7713d6f000001aa160d678000002623b025eb000000477a0bc1100000172d008fcb00000167b0033bf00000087113816f000000e98909b13000008a8ba04aef0000004ff70e1fa00000275710c991000004ab670495a000000724706383000000ec541b332000000c08e02cae000000727e0c303000001b8ea0badf0000013b890668c00000046301a703000001868f190a50000020a8105dbb00000082b709373000001656108c910000009149029ba000000de5b0e56b00000346fb083a3000002a65b0aae0000000521644818000002c47a0ddab0000015ed6054ff000000698f076f7000001034e099da00000117af05a970000013eb6116b1000000fc7f081ed000003678e040e3000000822b075da000002b1b50fa8b00000246e803b9c0000007a4605e6400000171c610477000000f0880338b00000067ab0c4a30000019de70e590000001c20d04fab000000696726a6b0000029e3227662000001c99f0395e0000009d120828f000000c14c0d3e6000000aea802e00000000e3f50d788000003597107bbf000005124b08fa30000003e7f12490000001bfe80f70d000001b2050261300000050da0e1a70000014e9e08499000000ca8304165000000a0c0123f40000013ed00cf63000001d5760473e0000005d050c9a6000009939713a9e0000038e200feb9000000ae0507f8f000001164d1460a0000016969025a90000008d9c0ef4b000001a25407a33000001310f045fb00000088750b64700000231b61c702000002eac2045f60000009e3d075be0000012896137820000009010024e3000001ed9d1b112000001fea00d79300000242fc079840000004b6a129a50000018e0e0c8ab0000012a770253e0000005c300b4fd0000024f5a07dc7000000d091037ee0000006ea51b9dc00000110ad075900000024fa005224000000aafc108db00000212b10b94a000003b4df04ad300000048cf053f2000000f53e180d500000107a80280500000093190d7aa0000022b2c077d5000001d4d01055200000054b31b54a000001695d1a60b0000028ee203e52000000aee20768900000103b30cdd3000000f19703041000000fb440e37c000004f69d07bb500000355000a85300000049c827022000001c2b111f56000002a73802d7100000048a90831900000128a7095d40000017d470368a000000be771e28a000001668c0cbed0000038af8050e30000003f690e46300000213d81208f00000202fc057340000008eec062780000010b4213ebb000000bcb502d12000000780f0b7d50000012cb215975000001181003be800000041ac140a1000003f3c213f560000016c7602d14000000dcff098ed, 0x2f4600000087d90ca0a000001c7f0088be00000197a30d73c0000004ca81a8010000014e0018cc90000027ff9043f200000084b8098070000010e8b0c2cb000000b1e80384f00000115ca1045100000458df07679000002f512085c00000004c3929bec000001f8330fb160000020e5002f15000000469a078d5000001139a0aeaa000001c90e03741000000a19d1e0f7000001130c0a66d000004366b04ee50000003e270b2e500000212c212dc60000028cd805298000000920b0510c00000180e913139000000aaef02d5c00000075b00a9390000018a3312786000001397b03cc400000041a011c27000004b82412ab500000187e402c36000000d6c8092db000000c366125a8000000cebc02d38000000de551a69500000142b409282000004e3bb097cc000000490a2186e000001a9c1102d3000001630d02a0a00000055620da4000000174b309f770000010496024bb000000befa104c200000113100a200000001cdcd0464e000000c5750a0c900000314e31ed370000024e8e074140000009388067d900000122170d3bd00000105c90266c00000095fe0cb0700000152610b1ed000000d00c05b7b0000006a3b10dbd0000015f4823b5100000366f6066d00000006b7509f300000018c280d617000000b5420350b000001187a19e910000017c0f09cc40000028c250968d000000749212f8900000189a70b3e1000001aefd0346e0000004d5a115e6000002ce41093740000025d2b028af000000731f2f1d500000103200a38100000523b5059cf0000004bbf0ad8600000220bc0c39200000736e204042000000564b051de000000ddc70fd5f000000b434035f000000093110a2860000014d5e085b70000014f2e08d2000000048e42b89200000168d114a5e000001d6480458d00000073a8091130000011b360b2670000008f810379a000000bff4157ac000001a3120993d00000230800557600000075ff23fac000002173f10fe50000013774031600000004ba008a93000000efec08ec20000010e45045e8000001227f200650000010f65087010000049e8f05c0f0000004d7b08c5e000002a049166b1000002f73e0503f0000006f95050f3000000db3f0dc12000000f68a040ec000000b05d1930d00000103830d789000001172604a09000000576d32cdc0000021434137cd000001bbe703af7000001735a058da0000011e14162c9000000d12f0339300000099a316c6e0000023b140cbb60000045fd805ed30000004ea219c98000001d68a16ce0000001b9df039b10000004eb10984c000000da98095ef000000cf2e05dd2000000a5fc12b6000000124a5117e30000019a5703cc100000084f716ef100000409051f9640000029f58067480000006f9905264000000de5f109ee0000012d580315e000000cdb30bc8b0000019f3a081a30000011d1c093f60000004d901848e0000021d402614800000282ee0590000000092c60b09700000125650c82e000000bcfc03423000000fe831297a00000180c507a62000002c68c10b8d000000868813ff5000001d213159e4000002563903de10000005d820870c0000016acd08822000000c19202c0800000082bd35f99000000db300ce6e000003a6ce03d7c000000596a0ee94000002a72f0c2d3000003372903dd70000006063053b9000000ca5328c42000000a33d0360a0000008a080f6a60000036a670863f000001f6d9085ae0000005143199880000016a501314e000003246805cce000000902a0640e000001723108bba0000009a990289e00000094d50bd7100000302310a33b00000380e90978000000044a32c06f000001ccf80cb880000013e9504ddd000000848109cf9000000eb27095b70000010341054b50000010d1815b44000000eb5709e800000057b8a041ab000000761b072ca000002c2a212a3f00000279a3044d400000091be07738000001ba641df8b00000109320277800000078c50d68b00000195920e51b000003b8fc04c330000003dae67b9f000003cbb717103000001fa8d0321a0000009fb70a6d1000000e8760c3be0000009db70342d000000f596114dc000002641207c49000003524f06cf8000000774f11ead000001694c101e80000018b66027150000005c9f08b89000000fbd909a90000000ccb603dfe000000fc5d170e300000176240a369000001d4df04ca300000053480a2d8000004abdc1a762000003fe8807092000000a3c10994400000104e40fac80000011ad503332000000cdf20e28800000153bc07ca8000001786c047e00000004ffd0df8800000260eb1bb8a0000020121047f60000009f950a524000000edfc103350000009e9e0355d000001b5a413ad9000001b2410cee200000221d709ad4000000516e16c9100000285400d666000002231302f6e0000008e090834200000199530ac860000011aeb02c6b00000070d329c7d0000010cf8091180000036a4b062e900000056ca0bfbc000002a19e0eda30000050db304ed700000053c60505a0000010dee11abe0000017e7702f7400000097be0f75f0000015736086d4000001e2fe0e90300000053c91c7a50000019ea52a71500000344fe03cc10000007694079d500000105ae0c15900000093e7026ab000000b86e0c8ec00000436cb07586000008f31a05c5100000067d31c76b00000186bd11c41000001aa61027510000004e9e05d9d000000efd00af6a0000020ac704177000001130523f2c000000fb900b643000004489c0439900000050d40a89c000002183712e09000001e3e205bf20000009e3d05a5200000107810f458000000a13c03f2c000000705b118ea000000f08e10ad70000019e6703d630000003f1d1bc21000003e0191160c0000019e7a02e700000012d970e2e5000000fddf17963000000b2e503468000001092e1b68a000002167706ddb000004726d0599d0000004aab28788000001605a0f52100000169d303d05000000b278189da0000018c870b6ab0000010c4f032d8000000bbb3141ef000001187508adf000001b22203e7d00000081d70a5ad0000044c1e17bb9000001cf0a052890000007892091c1000000f5bf0ba33000000c5b6020fd00000076d10d58000000178d40f477000000cb8b05a4500000056c011863000001e3a71d05f00000304670537f0000007be30826700000110060fd98000000bb80031fa0000024a673af0100000, 0x47f5186000000034ea6141d000000163cb0311b000001a7e80c51f000001486c128c6000000c59b032eb00000108c817376000001f27c081ea0000049d25058b600000042472b9450000016e360e79c0000015919036620000007b6916ebb000001ee020bb5400000105e20260a000000d795153940000010c5c0ac27000001b1700414300000081600b0af000005704f17b840000024318054750000006a140a8090000011a370b8e6000000c0150230900000078310d229000001ea110e151000000ddf10642c000000682b15fdd000001cad1236f10000027a97066d80000006bf609ea20000010596146e2000000da4402eee00000186e84ba0a00000231550a01b0000021b4f0af5b0000004c7021aab0000015c6e0c948000001734802697000000458109fbe000001aee40a70c00000171d102d66000000ba3e1dddd000000dac808082000008db6305664000000578e0a3e80000023bd40bcad0000042b6e0399a0000005e6d0482e0000014bc513739000001580f036dd000000c0de0b1f70000018f0609739000002130a077380000004ce33a87a000001cec51e391000002108d0484f0000008a6c0a8be00000125a20a7680000007fbe02c1c000000ba460f2e1000001e245093f1000002231a05ee300000048c61b380000001e67e121880000014fe502ef30000005208092ac00000115830b2eb0000012431067ac000000a5b313d8e0000011f9509fb2000004e3dc045f300000059c60a071000003b71417ef6000002fcb1065700000008e0806c430000010e2f0d3c8000000e96703656000000a01b1fbb80000012c830a47400000120bb0438c0000005d14429fe000002ae1118ece000001c91e0405f000000d01207328000000e7c70f4770000010abf026d0000000e2d613622000001c1b20ed02000003ab29063d600000052b9172bf00000550991661400000176be02de100000056af0a457000000df8a08155000000dee0058ce0000008af1156680000011a700a669000001850c03923000000600b0fafb0000047d9019438000004a84b061b0000000875205520000000e49d12be8000000ffea023ea000000872f0c16b000001af690e33000000117b5072b200000065510f29100000296532f3f500000207ef06a50000000c5270fb260000018a28128cd000000ac1604fe40000012a381afcc000001638909fb0000002eec30b2120000007b5313201000001c8680f909000001ee3502ea700000048ae07e130000018d4511ef4000000c90f032e60000006d9e3191b0000010f420967400000b0a5d0409600000041f20eb5b00000227350ca3100000368eb03cb60000006ea205cc0000000ea24214bd000000d78403320000000b3761013b0000025b2a09d68000001369606e0f0000009fc31b6480000018f5611ec800000268e0036ae0000007dda07a3f000001009f095a30000008a9102d4e000000c15a0bbff00000248b0085f3000002f0791057a000000578a1fd3e000001c7f70c93a000001d36f0335f000000566a093dc00000127390818a0000013bd007541000001a42c137c1000000efac0a2130000038f9404b1a000000587307bc60000055caf0d273000003f0fa03f610000005c800561a0000018c9b0bc2c000000dd39033bf0000006d080ca3200000142b910916000001915a047310000004c6d353fe00000202c511c9c0000017e540396f000000c6880ab1d000000c67310fef0000010900028e0000000a53c18c59000001a79b0b8b80000034f63071230000004dab1b266000001edad0f78e000001c91b025040000004b640ce790000013ab70908d000000bbc802c31000000a9af12f0400000151b5088940000026bdc05fdc000000633a0974000000476901954b000003cc1d09f40000000b8ab0638d00000117e01244f000001092602cc30000007d340e4d3000001b5fa0d4f100000112d3050c7000000717010cd6000001da6b28ad2000003d1b10380b000000afe50994400000148d90ec56000000ad8e03b0700000150ef16516000001a1870c77f0000027cf208ac0000000661b16ba3000001da9f0c57e000001e9b802a63000000572806f7d000001959f0832400000117cf0277b000000680d23b8b000001395307991000002c2fe0631b0000006a611126e000002341d0f91f00000af4a10453700000051d9056780000019429265f10000014e190288a0000007db20c4970000022fb007fc00000020c9407b2700000061b63fe830000016d451f465000002775a0523d000000dc0706a5d000000cfc20b5cf000000e6e9031a40000009ec20d3b4000002c17d06c2a00000430d70a89e00000049cd16f2d000001e95d0c3b7000001a94e039d6000000674206e7b000001532c0d402000002a265036e3000000b5f226c020000017d8808c2b00000324ab054bf0000004a360a72f00000214c916d9f0000024f85050400000008a37058f200000105fa106ef000000cd3a041540000007ea414d3c000000edf60e3c5000001377e0670e0000004a1615743000002dc74115d2000001b0d402ea80000009816088c10000010a810b32c0000013a7202ff2000001a26c14ddd00000148a408bff00000553c305c990000003d6b2005b0000017ece0e54c0000016f1e027dd0000007af41509e0000016e740a29a000000e6a602792000000bd23113d2000000df3e0a75a000002b23504fa8000000dd0112ec7000003b1061a1700000021b38070bb000000b7c606ead0000011be90bdba0000012892027340000008ef410e4e0000023a7c0ff89000001330806d220000004fca14d0c000001b376331fa000006b63b039b90000006c7d07b7400000145490cdd0000000a84a02c9600000149221a5550000019e2b090f1000003125f0d32000000065eb115fe0000014fa50af61000001a9f00275f00000045bc0a45d000001604609cec0000013b7402f8f00000079de280d10000014b5108303000004b9b706c640000004ef80cb750000032aa1192a3000003195e058cc0000006a9705f25000000e29a1419a000000ef0f02f0a00000099e10ba1f00000202730b28700000121e7054bd00000054382d6c900000150d31d48c000001d2df03f17000000651f07a17000000f8c10bacf000000841c037b8000000c8b20f0c1000002038e067eb000001f41509770000000724036c33000001afbe, 0x977a00000156e90c2f2000000c4f5033020000017253207c700000173ee09173000002de360c3ff000000502a1079d0000019f6f0b3d50000017a4802af400000048d50c6f8000001595809c43000001072b0354d000000a8a421f5800000111a00835b0000042acf072eb00000052da0b068000002cec1148dc000002eae30482c0000006ecc0501f000000e47413dfb000000eb96029fd000000ab8d0b8550000019f9009a580000011d3f05b3d0000005cda3748100000165401b87e000001b13a041fc00000072c606a1f000001192709f7f000000868003250000000b78f11069000002b0df07e13000001f05407cce0000005de524a9900000190891b87b0000013b5c02773000000606c079b100000115210b638000001d76103803000000acf12802200000123b30a5040000060ba6048d000000064650a5120000034fe51da1c0000029e6c072d700000098f106c60000001225c0d4d00000017d6804b210000007c5f0fc6e000001136e0e51700000133a90430d0000004cb84689a0000023475170e3000001e36603ba900000171f60905000000126982b9cc00000134bd03291000000a4482794b0000032ba4080f7000002c3b5064c20000003b4429fc300000277f80ed870000019467033a4000000561c0aec7000000f59407b12000000bf9203a9d000000744c1645b0000013c810ab7e000001487503bf000000125950fe7f0000033331121e500000246ed055690000007072085a900000111940d6fc000000cb09030b90000009bfd1095b00000140f90c91d000000fd6306462000000472213a0100000372e732b89000002c3e5066eb000000bcd4091d10000013bfd0d8ff000000e1c5051f500000123081402e000001895608ed3000001e4820bfad00000056a51f1aa000001f16a105fa0000031ef102d2c000000404c0a4630000011dba07c15000000d93d0282300000068b33660f0000011e8b0bc390000060ebd03aff000000544f0e15900000348fe0c10600000309010776a00000091480a809000000ed961e4fe000000daae0270400000077820da3e000001c2fb0a9110000013bb0073fc000000579b237c4000001982e13ea300000273ab056b400000072f306dcf0000017446086f80000009aa702901000000d8900be310000026e9a09cfd00000333540f9b400000052d4623e90000035b4e0d6020000025e3a0356f0000004ed206533000000e47b0881d00000126ec0465d00000110b113dbe000000d86a0f3f50000032da7045f800000079140ae990000048ef411aa6000002582c03e390000007af005ccc0000013fda0c17e000000e70803c710000005f62112370000010b380bf06000001f66d03af30000005e15254f7000002bcc019db0000001663e03aa10000009e3808639000000f5070d9cd000000b44002f4a00000151b20ccf8000001e3920a5cf000003bb5407c8c0000003dbb1365a0000016b071010200000141f10249b0000005f2f14b86000001ed5108468000000f54e04aa0000000a96d14e590000011bbc09722000001e44503eb20000007e7b0a108000005caf710f2e00000324e80a2a7000000dcda08dc7000001244f17277000001420a0294e00000080c90f61c000001db7e077960000011eb20411e0000007a5e0d9bc00000223ac1e8e4000002f6780470400000094ae06eed000000fec00f589000000aab5027a1000001417214894000001be650ed9e0000029c05086f4000000628c194050000015ba811eb900000142b402b4700000050f6065c4000002e6550acbc000000f80202ded000000826c260110000013e9a087d00000028aad0406e00000087c10d28600000317040ce66000003fb0904b8700000058d905d5d0000010c1e183a70000011bf8024ff000000712911f79000001b0390814d000001afb70907a000000577a1bf19000001706521d5f000002934f03ec60000008e690732300000113c90b21e000000c4a202b6d00000134420cd58000003068007505000003fe49073110000005db11e96a000001e01311601000001abe4039750000005be707ccd000000fbb20cead00000173a603667000000e5521aa2900000156e70c161000002943504b2900000043600d488000001f3ee154cf000002a065042930000006ce605ed300000118b60eefe000000ed6d02dc700000097c70b6e5000000f67c1912e0000012507047250000005350111b1000004e3b2140fb0000015a8c02962000000a6680c18b000000f9fd0d2ec000000aa73032830000012ccb143e900000143ef0b5ad0000046dc80826f00000044fe22a56000001704a0d98800000147dd027770000005fb11021a000001c2c80ac90000001204602675000000b5791a4b2000001033e0b34300000241c006413000000db1e0cb01000002cf273b964000002073c0807c000000957b05e5a00000140f00c6ac0000011b5e0227200000083450bd8300000135bf0c0d3000000d9320885400000055dd1042f0000017d3a1a82e000003c63b04b6c0000006ef908f8000000153bf0b01e000000ac8702756000000e6ca20ea900000143980f6b40000022b93079a600000057e71138b000001b7950bad9000001ded802944000000559f0d89b000001e2ce09c5d0000018cc102f150000006ec6304c7000000f3cf0840d0000061fa907b1c0000004df70c40d000001ec950cf3600000557550416f0000007b9c054bb000000fcf318002000000f30204796000000d2cc0b7d9000001bcb20977800000156c9085840000004b8c2677f000001970e124a7000001ee9b04c8d00000080390ca8f000001536109d610000008cae02f9f000000ab1c102a00000023e440802b0000025d6a0721600000072be2645f00000183a01c93d000001610c0286a0000004962077a7000000ecc409768000001643f05dda0000010f2020654000000ef8108d38000003d23904415000000587108217000003080d1519d0000027133088d5000000954a0563d000000fccd123b700000187a405240000000e05b1b0df00000157e40ae8f0000013c4f049ed00000049bf18574000003f5d3133aa000002b95c0378500000122f706480000000c57f11dd0000000cc0802843000000c6b1175ed00000200d80c5b2000006cd3e049da00000051cf1f88d0000026a730fd29000001662d044e60000004a850b28b0000010501084a9, 0x1c92508bb600000264f60643d000000a5f12a45c000001ae90175390000014f31027bc0000004dcb07682000000e43808319000001ba0105d8600000112c01e9d3000000f5140859b000003b73c043a1000000534c0909b000002ccfe18bb70000021cbc06577000000c3d505791000000f5f60e5d40000017b36053e9000000b0cb1cf3e0000017b820c1b8000001597604d170000004bf2192e7000002b77f162af000002bc7f039fd000000ccd905aef000000e34017f72000000bc8d028d5000000cf471792c00000225b30d26c000005c47b05e8b00000057171d39000000319eb0ef3b000001803804c030000004c111263d000000f334083e5000000ff5903566000000a6e71a268000000f6820cff6000001c515038eb000000872e14008000002e78a1a75300000355ce04a730000006dd505790000000de6f1497e000001370702630000000a9090e23100000183360a33800000108540a245000000667810e25000002579a24028000002d4890498f000000d21b0e6aa0000013e0e0f0ed000000a7a4035b6000000e56914939000001a65d0ecda000003ccb9156dc00000072a2105ea0000016b62112c60000025cb90359a00000049da0aa4b00000157b90989c0000010331031a4000000a17323fae000000dcbf0ac04000003d7370627a0000004e0410ab400000242060b718000002dc210588100000092d00545d000000dd7b1566a000000a1620387c000000ab760f918000001b7c00a98f00000157f507a320000006f582200c000002008a183280000021b3f03e8b000000881a073ca000001c3260a238000000a68002613000000a0e20eeb30000037e0d08499000002dd360863d0000004cd547a6f000001e8ac0e75f000001782c03f0100000071c50a34c0000010da3083400000012d4704a79000000c77f11232000001028c099c7000005f424040600000007de908ce70000037619130100000021c86042da0000008c26077870000016fcb0fd86000000cebd02c7f0000007c550c980000001857312140000002c607050d40000005b0e366540000040196123440000019e660324c0000008d12070ca000000d4310e196000000ac9c02ddb000001331610c9f000001ea51082a200000294bc07d6d00000054391a07c00000190d90d7640000018388029f00000008675090fc00000105b70c76d00000105f203a69000000ed8f1ae0f000001d59a0c3e6000002852904ccd00000060180c443000003d46518f4c00000416ad07ae40000009d0d096bd000000eda61f04800000169360298c000000a1670d2ec000001decf0a29c0000014ac8049d500000062020d993000002469f196ff00000246ab0452f000000c4210903100000125c30d7ca000000a5be030fb000003ee9618618000001d0261004300000217040962d00000054ab2634c000002b3910d821000002c28502bb2000000636a07535000001a621091af000000fee2023a800000093781e473000000fa6c07e33000002a87a03fff0000005d4709426000001ef9a0df55000007f08b049bf00000048b40586f000000f40c10fce000000daf5031620000008f0110e90000001672d0a06b0000019e700df600000005ef9256d0000001855a23e2600000211cb031e600000072e807ef800000105610b510000000a26802df1000000ba360d95e000003359b0717d000004a51506a800000007ac31dde700000148bc19efc00000172d902449000000598606303000000e76b0d9a900000218d2034f5000000b8af352df0000010c5d0847800000278bd04d6c000000477208eb40000024eef1354f000001c49a0623a0000007f5d0670d000001056f105f2000000bc760309d0000009c950ce88000000f66e141ef000001d3c60413700000045451bb01000002cb1f0f4c300000173ff02895000000db1708f3b000000ef0b11dfb000000cf050306c000000fa3d12399000001c10e0883e000005727a07a3d00000043e31b6f700000190880d28400000167170352e000000bbef157220000027b2a0c50b0000012fd102287000000b2f617ea4000000f4e109486000001c937035ed0000007d130ee8000000589321b909000002da4d0550b0000006c8407b670000010bfa0d373000000ea750205000000071f90e78a0000016d370a358000000e228094cb00000056d612a09000001e54e263630000033d6604e99000000737c07322000000f6c70d2c30000009e3b026520000015fd62d67c000001f01c09356000001b1440bad70000004e1e1329300000136a50b5ea0000017eeb0251100000046700bbf5000001bc4d091ae0000013d5b02cb9000000d96c1ad9a000001163c09033000008582904add0000006677098fb000003e7fd107310000045e64037f600000052b904f9c000000e44d12652000000c93103bb0000000b38e1110800000149d308bda0000012c9707dcd00000054083594b00000218f8247ca000001e41a077950000007d510bc1a000000e1100b92d000000a2f602ef2000000a9af0e6d10000021a6209771000002cbc3055d800000050291d43800000183b5158750000013e2b035b5000000526a07265000000ff0a0be8d0000015eed0735a000000a99015f3e0000012c020b327000005db8104b1600000057f90a1fa000002ffad2fc040000048e77052120000006b840572000000141380ba11000000bbe2031bd00000071d8161af00000136d20aa0b000001386403c850000005cca676a0000002c03a1537e000001ecee03601000000d14d06c43000000cce40f8f8000000c1ab02615000001380e155d6000001ef1b0afcd0000054f2405ca90000004314197580000031b38131ab0000019ccb03b43000000495509969000000e58f091bd000000cb5b045fd0000007d2c173920000013d8c0a2a7000001c4bb034ef00000063f80d8e300000277f4129cd0000041c0e05b580000007c67061eb000001312e158570000015bb30289600000083ff0e193000001b3850be8900000144f4056fa0000007f900f2ae000002d765431e20000028dfd0a132000000bd5b0d10e00000235af0e02a000000d8e10482c000000f54117e370000016f6c0c5df000002922b133500000007bb113b7e0000017e1d0d47500000233c402980000000475f07a7200000181920a286000000c28e03d6600000073062e0a0000000e8910854a00000⟩⟩
private noncomputable def cert841Get (u : ℕ) : ℕ := cert841Table.get20 u

private theorem cert841_chunk_0 :
    checkTernary (checkPair841 cert841Get) 6 0 = true := by decide +kernel
private theorem cert841_chunk_1 :
    checkTernary (checkPair841 cert841Get) 6 1 = true := by decide +kernel
private theorem cert841_chunk_2 :
    checkTernary (checkPair841 cert841Get) 6 2 = true := by decide +kernel
private theorem cert841_chunk_3 :
    checkTernary (checkPair841 cert841Get) 6 3 = true := by decide +kernel
private theorem cert841_chunk_4 :
    checkTernary (checkPair841 cert841Get) 6 4 = true := by decide +kernel
private theorem cert841_chunk_5 :
    checkTernary (checkPair841 cert841Get) 6 5 = true := by decide +kernel
private theorem cert841_chunk_6 :
    checkTernary (checkPair841 cert841Get) 6 6 = true := by decide +kernel
private theorem cert841_chunk_7 :
    checkTernary (checkPair841 cert841Get) 6 7 = true := by decide +kernel
private theorem cert841_chunk_8 :
    checkTernary (checkPair841 cert841Get) 6 8 = true := by decide +kernel
private theorem cert841_chunk_9 :
    checkTernary (checkPair841 cert841Get) 6 9 = true := by decide +kernel
private theorem cert841_chunk_10 :
    checkTernary (checkPair841 cert841Get) 6 10 = true := by decide +kernel
private theorem cert841_chunk_11 :
    checkTernary (checkPair841 cert841Get) 6 11 = true := by decide +kernel
private theorem cert841_chunk_12 :
    checkTernary (checkPair841 cert841Get) 6 12 = true := by decide +kernel
private theorem cert841_chunk_13 :
    checkTernary (checkPair841 cert841Get) 6 13 = true := by decide +kernel
private theorem cert841_chunk_14 :
    checkTernary (checkPair841 cert841Get) 6 14 = true := by decide +kernel
private theorem cert841_chunk_15 :
    checkTernary (checkPair841 cert841Get) 6 15 = true := by decide +kernel
private theorem cert841_chunk_16 :
    checkTernary (checkPair841 cert841Get) 6 16 = true := by decide +kernel
private theorem cert841_chunk_17 :
    checkTernary (checkPair841 cert841Get) 6 17 = true := by decide +kernel
private theorem cert841_chunk_18 :
    checkTernary (checkPair841 cert841Get) 6 18 = true := by decide +kernel
private theorem cert841_chunk_19 :
    checkTernary (checkPair841 cert841Get) 6 19 = true := by decide +kernel
private theorem cert841_chunk_20 :
    checkTernary (checkPair841 cert841Get) 6 20 = true := by decide +kernel
private theorem cert841_chunk_21 :
    checkTernary (checkPair841 cert841Get) 6 21 = true := by decide +kernel
private theorem cert841_chunk_22 :
    checkTernary (checkPair841 cert841Get) 6 22 = true := by decide +kernel
private theorem cert841_chunk_23 :
    checkTernary (checkPair841 cert841Get) 6 23 = true := by decide +kernel
private theorem cert841_chunk_24 :
    checkTernary (checkPair841 cert841Get) 6 24 = true := by decide +kernel
private theorem cert841_chunk_25 :
    checkTernary (checkPair841 cert841Get) 6 25 = true := by decide +kernel
private theorem cert841_chunk_26 :
    checkTernary (checkPair841 cert841Get) 6 26 = true := by decide +kernel

private lemma checkTernary_succ (f : ℕ → Bool) (d b : ℕ) :
    checkTernary f (d + 1) b =
      (checkTernary f d (3 * b) && checkTernary f d (3 * b + 1) && checkTernary f d (3 * b + 2)) :=
  rfl

private theorem cert841_allPairs_ok :
    checkTernary (checkPair841 cert841Get) 9 0 = true := by
  simp only [checkTernary_succ (d := 8), checkTernary_succ (d := 7), checkTernary_succ (d := 6)]
  norm_num only
  simp only [cert841_chunk_0, cert841_chunk_1, cert841_chunk_2, cert841_chunk_3, cert841_chunk_4, cert841_chunk_5, cert841_chunk_6, cert841_chunk_7, cert841_chunk_8, cert841_chunk_9, cert841_chunk_10, cert841_chunk_11, cert841_chunk_12, cert841_chunk_13, cert841_chunk_14, cert841_chunk_15, cert841_chunk_16, cert841_chunk_17, cert841_chunk_18, cert841_chunk_19, cert841_chunk_20, cert841_chunk_21, cert841_chunk_22, cert841_chunk_23, cert841_chunk_24, cert841_chunk_25, cert841_chunk_26, Bool.and_self]

private theorem cert841_valid :
    ValidModeCert cert841Params (fun _ _ => some 0) (fun _ u => cert841Get u) :=
  validModeCert_of_allPairs cert841_allPairs_ok

/-- Existence of a kernel-verified `k = 10` weight table for `cert841Params` (`α = 841 / 1000`). -/
theorem exists_validModeCert_841 :
    ∃ getW : ℕ → ℕ → ℕ, ValidModeCert cert841Params (fun _ _ => some 0) getW :=
  ⟨fun _ u => cert841Get u, cert841_valid⟩

/-- **General `X ^ (841 / 1000) = X ^ 0.841` predecessor growth.**
For every odd integer `a ≥ 5` with `a % 3 ≠ 0` that reaches `1`, the number of positive
predecessors `n < X` of `a` grows at least as `c · X ^ (841 / 1000)` for all `X > a`. -/
theorem card_predecessors_ge_rpow_841_1000 (a : ℕ)
    (ha5 : 5 ≤ a) (ha_odd : a % 2 = 1) (ha_mod3 : a % 3 ≠ 0) (ha_reach : ReachesOne a) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, a < X →
      c * (X : ℝ) ^ ((841 : ℝ) / 1000) ≤
        open Classical in (((Finset.range X).filter (fun n => 0 < n ∧ ∃ k, T^[k] n = a)).card : ℝ) := by
  classical
  have hmain :=
    card_filter_ge_modeCertConst cert841_valid a 0 ha5 ha_odd ha_mod3 ha_reach
      (by decide) (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
  refine ⟨modeCertConst cert841Params (fun _ u => cert841Get u) 0 a, hmain.1, fun X haX => ?_⟩
  have hX := hmain.2 X haX
  have hpR : ((cert841Params.p : ℝ) / (cert841Params.q : ℝ)) = (841 : ℝ) / 1000 := by
    simp [cert841Params]
  rw [hpR] at hX
  refine le_trans hX (le_of_eq ?_)
  congr 2
  ext n
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3, ⟨0, by decide, trivial⟩⟩⟩

/-- **Claim `C04` (Krasikov–Lagarias 2003) — General `X ^ (21 / 25) = X ^ 0.84` predecessor growth.**
For every odd integer `a ≥ 5` with `a % 3 ≠ 0` that reaches `1`, the number of positive
predecessors `n < X` of `a` grows at least as `c · X ^ (21 / 25)` for all `X > a`. -/
theorem card_predecessors_ge_rpow_c04 (a : ℕ)
    (ha5 : 5 ≤ a) (ha_odd : a % 2 = 1) (ha_mod3 : a % 3 ≠ 0) (ha_reach : ReachesOne a) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, a < X →
      c * (X : ℝ) ^ ((21 : ℝ) / 25) ≤
        open Classical in (((Finset.range X).filter (fun n => 0 < n ∧ ∃ k, T^[k] n = a)).card : ℝ) := by
  obtain ⟨c, hc, hbound⟩ := card_predecessors_ge_rpow_841_1000 a ha5 ha_odd ha_mod3 ha_reach
  refine ⟨c, hc, fun X haX => ?_⟩
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hexp : (X : ℝ) ^ ((21 : ℝ) / 25) ≤ (X : ℝ) ^ ((841 : ℝ) / 1000) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  exact le_trans (mul_le_mul_of_nonneg_left hexp hc.le) (hbound X haX)

private lemma cert841_w_five : cert841Get 5 = 40455 := by decide +kernel

private lemma pow_163840_841 :
    163840 ^ cert841Params.p ≤ 3 ^ cert841Params.p * 9641 ^ cert841Params.q := by
  decide +kernel

private lemma pow_6_841 :
    6 ^ cert841Params.p ≤ 238000 ^ cert841Params.q := by
  decide +kernel

private lemma cert841_const_ge :
    (1 / 238000 : ℝ) ≤ modeCertConst cert841Params (fun _ u => cert841Get u) 0 5 := by
  unfold modeCertConst
  dsimp only
  have hmod : 5 % 3 ^ cert841Params.k = 5 := by decide
  rw [hmod, cert841_w_five]
  have hpR : ((cert841Params.p : ℝ) / (cert841Params.q : ℝ)) = (841 : ℝ) / 1000 := by
    simp [cert841Params]
  have hJ : ((2 : ℝ) ^ cert841Params.J) = 32768 := by
    change ((2 : ℝ) ^ 15) = 32768; norm_num
  have hw : (cert841Params.wmax : ℝ) = 997019 := by rfl
  rw [hpR, hJ, hw]
  norm_num only
  have hmul :
      (5 : ℝ) ^ ((841 : ℝ) / 1000) * (997019 * ((32768 : ℝ) / 3) ^ ((841 : ℝ) / 1000)) =
        997019 * ((163840 : ℝ) / 3) ^ ((841 : ℝ) / 1000) := by
    have hrw : (5 : ℝ) ^ ((841 : ℝ) / 1000) * ((32768 : ℝ) / 3) ^ ((841 : ℝ) / 1000) =
        ((163840 : ℝ) / 3) ^ ((841 : ℝ) / 1000) := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    linarith
  rw [hmul]
  have hrpow : ((163840 : ℝ) / 3) ^ ((841 : ℝ) / 1000) ≤ 9641 := by
    have hcast : (163840 : ℝ) ^ cert841Params.p ≤
        (3 : ℝ) ^ cert841Params.p * (9641 : ℝ) ^ cert841Params.q := by
      exact_mod_cast pow_163840_841
    have hdiv : ((163840 : ℝ) / 3) ^ cert841Params.p ≤ (9641 : ℝ) ^ cert841Params.q := by
      rw [div_pow, div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 3) _)]
      linarith
    have hr := rpow_div_le_of_pow_le (p := cert841Params.p) (q := cert841Params.q)
      (by norm_num) (by norm_num) (by decide) hdiv
    rwa [hpR] at hr
  have hpos : 0 < (997019 : ℝ) * ((163840 : ℝ) / 3) ^ ((841 : ℝ) / 1000) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  rw [div_le_div_iff₀ (by norm_num) hpos]
  norm_num only
  linarith

private lemma six_rpow_841_le : (6 : ℝ) ^ ((841 : ℝ) / 1000) ≤ 238000 := by
  have hcast : (6 : ℝ) ^ cert841Params.p ≤ (238000 : ℝ) ^ cert841Params.q := by
    exact_mod_cast pow_6_841
  have hr := rpow_div_le_of_pow_le (p := cert841Params.p) (q := cert841Params.q)
    (by norm_num) (by norm_num) (by decide) hcast
  have hpR : ((cert841Params.p : ℝ) / (cert841Params.q : ℝ)) = (841 : ℝ) / 1000 := by
    simp [cert841Params]
  rwa [hpR] at hr

/-- **Explicit `X ^ (841 / 1000) = X ^ 0.841` lower bound on `ReachesOne`:
at least `(1 / 238000) · X ^ (841 / 1000)` positive integers `n < X` reach `1` for all `X ≥ 2`.** -/
theorem card_reachesOne_ge_rpow_841_1000_explicit :
    ∀ X : ℕ, 2 ≤ X →
      (1 / 238000 : ℝ) * (X : ℝ) ^ ((841 : ℝ) / 1000) ≤
        open Classical in (((Finset.range X).filter (fun n => 0 < n ∧ ReachesOne n)).card : ℝ) := by
  classical
  have h5 :=
    (card_filter_ge_modeCertConst cert841_valid 5 0 (by norm_num) (by norm_num) (by norm_num)
      reachesOne_five (by decide) (fun _ _ => True) trivial
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)).2
  intro X hX2
  by_cases hX6 : 6 ≤ X
  · have hsub :
        (Finset.range X).filter
          (fun n => 0 < n ∧ (∃ k, T^[k] n = 5) ∧ ∃ b < cert841Params.B, True) ⊆
          (Finset.range X).filter (fun n => 0 < n ∧ ReachesOne n) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
      obtain ⟨hnX, hn0, ⟨k, hk⟩, -⟩ := hn
      refine ⟨hnX, hn0, k + 5, ?_⟩
      have h5_1 : T^[5] 5 = 1 := by decide +kernel
      rw [add_comm, Function.iterate_add_apply, hk, h5_1]
    have hcard :
        (((Finset.range X).filter
          (fun n => 0 < n ∧ (∃ k, T^[k] n = 5) ∧ ∃ b < cert841Params.B, True)).card : ℝ) ≤
          (((Finset.range X).filter (fun n => 0 < n ∧ ReachesOne n)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have h5X := h5 X (by omega)
    have hpR : ((cert841Params.p : ℝ) / (cert841Params.q : ℝ)) = (841 : ℝ) / 1000 := by
      simp [cert841Params]
    rw [hpR] at h5X
    have h5X' :
        modeCertConst cert841Params (fun _ u => cert841Get u) 0 5 *
            (X : ℝ) ^ ((841 : ℝ) / 1000) ≤
          (((Finset.range X).filter
            (fun n => 0 < n ∧ (∃ k, T^[k] n = 5) ∧ ∃ b < cert841Params.B, True)).card : ℝ) := by
      refine le_trans h5X (le_of_eq ?_)
      congr 2
      ext n
      simp only [Finset.mem_filter]
    calc
      (1 / 238000 : ℝ) * (X : ℝ) ^ ((841 : ℝ) / 1000)
        ≤ modeCertConst cert841Params (fun _ u => cert841Get u) 0 5 *
            (X : ℝ) ^ ((841 : ℝ) / 1000) :=
          mul_le_mul_of_nonneg_right cert841_const_ge (Real.rpow_nonneg (by positivity) _)
      _ ≤ (((Finset.range X).filter
            (fun n => 0 < n ∧ (∃ k, T^[k] n = 5) ∧ ∃ b < cert841Params.B, True)).card : ℝ) := h5X'
      _ ≤ (((Finset.range X).filter (fun n => 0 < n ∧ ReachesOne n)).card : ℝ) := hcard
  · have h1_mem : 1 ∈ (Finset.range X).filter (fun n => 0 < n ∧ ReachesOne n) := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, zero_lt_one, ⟨0, rfl⟩⟩
    have h1_card : (1 : ℝ) ≤ (((Finset.range X).filter (fun n => 0 < n ∧ ReachesOne n)).card : ℝ) := by
      exact_mod_cast Finset.one_le_card.mpr ⟨1, h1_mem⟩
    have hXrpow : (X : ℝ) ^ ((841 : ℝ) / 1000) ≤ 238000 := by
      have h1 : (X : ℝ) ^ ((841 : ℝ) / 1000) ≤ (6 : ℝ) ^ ((841 : ℝ) / 1000) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : X ≤ 6)) (by norm_num)
      linarith [six_rpow_841_le]
    calc
      (1 / 238000 : ℝ) * (X : ℝ) ^ ((841 : ℝ) / 1000)
        ≤ 1 := by linarith
      _ ≤ (((Finset.range X).filter (fun n => 0 < n ∧ ReachesOne n)).card : ℝ) := h1_card

/-- **Unconditional `X ^ (841 / 1000) = X ^ 0.841` lower bound on `ReachesOne` (`X ≥ 2`).** -/
theorem card_reachesOne_ge_rpow_841_1000 :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ X : ℕ, 2 ≤ X →
      c₀ * (X : ℝ) ^ ((841 : ℝ) / 1000) ≤
        open Classical in (((Finset.range X).filter (fun n => 0 < n ∧ ReachesOne n)).card : ℝ) :=
  ⟨1 / 238000, by norm_num, card_reachesOne_ge_rpow_841_1000_explicit⟩

/-- **Explicit Claim `C04` (Krasikov–Lagarias 2003) — At least `(1 / 238000) · X ^ (21 / 25)`
positive integers `n < X` reach `1` for every `X ≥ 2`.** -/
theorem card_reachesOne_ge_rpow_c04_explicit :
    ∀ X : ℕ, 2 ≤ X →
      (1 / 238000 : ℝ) * (X : ℝ) ^ ((21 : ℝ) / 25) ≤
        open Classical in (((Finset.range X).filter (fun n => 0 < n ∧ ReachesOne n)).card : ℝ) := by
  intro X hX2
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hexp : (X : ℝ) ^ ((21 : ℝ) / 25) ≤ (X : ℝ) ^ ((841 : ℝ) / 1000) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  exact le_trans (mul_le_mul_of_nonneg_left hexp (by norm_num))
    (card_reachesOne_ge_rpow_841_1000_explicit X hX2)

/-- **Claim `C04` (Krasikov–Lagarias 2003) — Unconditional `X ^ (21 / 25) = X ^ 0.84`
polynomial lower bound on `ReachesOne` (`X ≥ 2`).** -/
theorem card_reachesOne_ge_rpow_c04 :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ X : ℕ, 2 ≤ X →
      c₀ * (X : ℝ) ^ ((21 : ℝ) / 25) ≤
        open Classical in (((Finset.range X).filter (fun n => 0 < n ∧ ReachesOne n)).card : ℝ) :=
  ⟨1 / 238000, by norm_num, card_reachesOne_ge_rpow_c04_explicit⟩

/-! ## §8. Upgraded `C10` Polynomial Lower Bound: `X ^ (3 / 4)` on `countReachWithin 10.46 X` -/

/-- Step-surplus credit transition across `b ∈ {0, 1, 2, 3}`:
`j = 1` spends one credit (`b ≥ 1 ↦ b - 1`), `j = 2` is neutral, and `j ≥ 3` earns `min 3 (j - 2)`
credits capped at `3`. -/
def nextCred (b j : ℕ) : Option ℕ :=
  if j == 1 then
    if b == 0 then none else some (b - 1)
  else if j == 2 then
    some b
  else if j == 3 then
    some (min 3 (b + 1))
  else if j == 4 then
    some (min 3 (b + 2))
  else
    some (min 3 (b + 3))

/-- Credit-weighted logarithmic step budget invariant: `w ≥ 1000 · (8 / 5)^b` and `w` reaches `1`
in `m` steps with `m + 6.249 · b ≤ 10.46 · log w`. -/
def CreditOK (b w : ℕ) : Prop :=
  b < 4 ∧ 1000 * 8 ^ b ≤ 5 ^ b * w ∧
    ∃ m : ℕ, (m : ℝ) + (b : ℝ) * (6249 / 1000 : ℝ) ≤ 10.46 * Real.log (w : ℝ) ∧ T^[m] w = 1

lemma iterate_T_5461 : T^[15] 5461 = 1 := by decide +kernel

lemma root_5461_creditOK : CreditOK 3 5461 := by
  refine ⟨by norm_num, by norm_num, 15, ?_, iterate_T_5461⟩
  have hle : ((2 : ℝ) ^ 12) ≤ 5461 := by norm_num
  have hlog : Real.log ((2 : ℝ) ^ 12) ≤ Real.log (5461 : ℝ) :=
    Real.log_le_log (by positivity) hle
  rw [Real.log_pow] at hlog
  have hl2 := Collatz.Cycles.log_two_gt
  norm_num at hlog ⊢
  linarith

private lemma credit_size_of_ge_4096 {b' u : ℕ} (hb' : b' < 4) (hu : 4096 ≤ u) :
    1000 * 8 ^ b' ≤ 5 ^ b' * u := by
  have hcases : b' = 0 ∨ b' = 1 ∨ b' = 2 ∨ b' = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;> omega

lemma step_creditOK {v b j b' u : ℕ} (hv_ok : CreditOK b v) (hj1 : 1 ≤ j)
    (hnext : nextCred b j = some b') (heq : 3 * u + 1 = 2 ^ j * v)
    (hit : T^[j + 1] u = v) : CreditOK b' u := by
  obtain ⟨hb, hv_size, m, hm_log, hm_one⟩ := hv_ok
  have hv1000 : 1000 ≤ v := by
    have hcases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> omega
  have hit' : T^[m + (j + 1)] u = 1 := by
    rw [Function.iterate_add_apply, hit, hm_one]
  have hvR : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
  have hl2 := Collatz.Cycles.log_two_gt
  have hl3 := Collatz.Cycles.log_three_lt
  by_cases hj_eq1 : j = 1
  · subst hj_eq1
    have hb_pos : 1 ≤ b := by
      unfold nextCred at hnext
      by_cases hb0 : b = 0
      · subst hb0; simp at hnext
      · omega
    have hb'_eq : b' = b - 1 := by
      unfold nextCred at hnext
      have hb0 : (b == 0) = false := beq_false_of_ne (by omega)
      simp [hb0] at hnext
      omega
    subst hb'_eq
    have hv1600 : 1600 ≤ v := by
      have hcases : b = 1 ∨ b = 2 ∨ b = 3 := by omega
      rcases hcases with rfl | rfl | rfl <;> omega
    have hu1066 : 1066 ≤ u := by omega
    have huR : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
    have hsize' : 1000 * 8 ^ (b - 1) ≤ 5 ^ (b - 1) * u := by
      have hcases : b = 1 ∨ b = 2 ∨ b = 3 := by omega
      rcases hcases with rfl | rfl | rfl <;> omega
    refine ⟨by omega, hsize', m + 2, ?_, hit'⟩
    have hratio_nat : 2132 * v ≤ 3199 * u := by omega
    have hratio : (v : ℝ) / (u : ℝ) ≤ (3199 : ℝ) / 2132 := by
      rw [div_le_div_iff₀ huR (by norm_num)]
      have : (2132 : ℝ) * v ≤ 3199 * u := by exact_mod_cast hratio_nat
      linarith
    have hlog_vu : Real.log ((v : ℝ) / (u : ℝ)) ≤ Real.log ((3199 : ℝ) / 2132) :=
      Real.log_le_log (by positivity) hratio
    have hsplit :
        Real.log ((3199 : ℝ) / 2132) =
          Real.log 3 - Real.log 2 + Real.log ((3199 : ℝ) / 3198) := by
      have hrw : (3199 : ℝ) / 2132 = ((3 : ℝ) / 2) * ((3199 : ℝ) / 3198) := by norm_num
      rw [hrw, Real.log_mul (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
    have hrem : Real.log ((3199 : ℝ) / 3198) ≤ (3199 : ℝ) / 3198 - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    rw [Real.log_div hvR.ne' huR.ne', hsplit] at hlog_vu
    have hb_cast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
      rw [Nat.cast_sub hb_pos, Nat.cast_one]
    rw [Nat.cast_add, Nat.cast_ofNat, hb_cast]
    linarith
  · by_cases hj_eq2 : j = 2
    · subst hj_eq2
      have hb'_eq : b' = b := by
        unfold nextCred at hnext
        simp at hnext
        omega
      subst b'
      have hu_ge_v : v ≤ u := by omega
      have hsize' : 1000 * 8 ^ b ≤ 5 ^ b * u :=
        le_trans hv_size (Nat.mul_le_mul_left _ hu_ge_v)
      obtain ⟨_, hstep2⟩ := step_505_log_budget (by omega : 505 ≤ v) (by norm_num) heq
      refine ⟨hb, hsize', m + 3, ?_, hit'⟩
      push_cast at hstep2 ⊢
      linarith
    · by_cases hj_eq3 : j = 3
      · subst hj_eq3
        have hb'_lt : b' < 4 ∧ b' ≤ b + 1 := by
          unfold nextCred at hnext
          simp at hnext
          omega
        have hsize' : 1000 * 8 ^ b' ≤ 5 ^ b' * u := by
          have hcases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
          have hcases' : b' = 0 ∨ b' = 1 ∨ b' = 2 ∨ b' = 3 := by omega
          rcases hcases with rfl | rfl | rfl | rfl <;>
            rcases hcases' with rfl | rfl | rfl | rfl <;> omega
        have huR : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
        have hratio_nat : 7999 * v ≤ 3000 * u := by omega
        have hratio : (7999 : ℝ) / 3000 ≤ (u : ℝ) / (v : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num) hvR]
          have : (7999 : ℝ) * v ≤ 3000 * u := by exact_mod_cast hratio_nat
          linarith
        have hlog_uv : Real.log ((7999 : ℝ) / 3000) ≤ Real.log ((u : ℝ) / (v : ℝ)) :=
          Real.log_le_log (by norm_num) hratio
        have hsplit :
            Real.log ((7999 : ℝ) / 3000) =
              3 * Real.log 2 - Real.log 3 + Real.log ((7999 : ℝ) / 8000) := by
          have hrw : (7999 : ℝ) / 3000 = (((2 : ℝ) ^ 3) / 3) * ((7999 : ℝ) / 8000) := by norm_num
          rw [hrw, Real.log_mul (by norm_num) (by norm_num),
            Real.log_div (by norm_num) (by norm_num), Real.log_pow]
          norm_num
        have hrem : 1 - ((7999 : ℝ) / 8000)⁻¹ ≤ Real.log ((7999 : ℝ) / 8000) :=
          Real.one_sub_inv_le_log_of_pos (by norm_num)
        rw [Real.log_div huR.ne' hvR.ne', hsplit] at hlog_uv
        have hb'_leR : (b' : ℝ) ≤ (b : ℝ) + 1 := by exact_mod_cast hb'_lt.2
        refine ⟨hb'_lt.1, hsize', m + 4, ?_, hit'⟩
        push_cast
        linarith
      · by_cases hj_eq4 : j = 4
        · subst hj_eq4
          have hb'_lt : b' < 4 ∧ b' ≤ b + 2 := by
            unfold nextCred at hnext
            simp at hnext
            omega
          have hu4096 : 4096 ≤ u := by omega
          have hsize' : 1000 * 8 ^ b' ≤ 5 ^ b' * u :=
            credit_size_of_ge_4096 hb'_lt.1 hu4096
          have huR : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
          have hratio_nat : 15999 * v ≤ 3000 * u := by omega
          have hratio : (15999 : ℝ) / 3000 ≤ (u : ℝ) / (v : ℝ) := by
            rw [div_le_div_iff₀ (by norm_num) hvR]
            have : (15999 : ℝ) * v ≤ 3000 * u := by exact_mod_cast hratio_nat
            linarith
          have hlog_uv : Real.log ((15999 : ℝ) / 3000) ≤ Real.log ((u : ℝ) / (v : ℝ)) :=
            Real.log_le_log (by norm_num) hratio
          have hsplit :
              Real.log ((15999 : ℝ) / 3000) =
                4 * Real.log 2 - Real.log 3 + Real.log ((15999 : ℝ) / 16000) := by
            have hrw : (15999 : ℝ) / 3000 = (((2 : ℝ) ^ 4) / 3) * ((15999 : ℝ) / 16000) := by
              norm_num
            rw [hrw, Real.log_mul (by norm_num) (by norm_num),
              Real.log_div (by norm_num) (by norm_num), Real.log_pow]
            norm_num
          have hrem : 1 - ((15999 : ℝ) / 16000)⁻¹ ≤ Real.log ((15999 : ℝ) / 16000) :=
            Real.one_sub_inv_le_log_of_pos (by norm_num)
          rw [Real.log_div huR.ne' hvR.ne', hsplit] at hlog_uv
          have hb'_leR : (b' : ℝ) ≤ (b : ℝ) + 2 := by exact_mod_cast hb'_lt.2
          refine ⟨hb'_lt.1, hsize', m + 5, ?_, hit'⟩
          push_cast
          linarith
        · have hj5 : 5 ≤ j := by omega
          obtain ⟨d, rfl⟩ : ∃ d, j = d + 5 := ⟨j - 5, by omega⟩
          have hb'_lt : b' < 4 := by
            unfold nextCred at hnext
            have h1 : (d + 5 == 1) = false := beq_false_of_ne (by omega)
            have h2 : (d + 5 == 2) = false := beq_false_of_ne (by omega)
            have h3 : (d + 5 == 3) = false := beq_false_of_ne (by omega)
            have h4 : (d + 5 == 4) = false := beq_false_of_ne (by omega)
            simp [h1, h2, h3, h4] at hnext
            omega
          have hpow_d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
          have h2_ge32 : 32 ≤ 2 ^ (d + 5) := by
            rw [pow_add]
            norm_num
            omega
          have hu4096 : 4096 ≤ u := by nlinarith
          have hsize' : 1000 * 8 ^ b' ≤ 5 ^ b' * u :=
            credit_size_of_ge_4096 hb'_lt hu4096
          have huR : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
          have hratio_nat : 31999 * (2 ^ d * v) ≤ 3000 * u := by
            have hpow_split : 2 ^ (d + 5) * v = 32 * (2 ^ d * v) := by
              rw [pow_add]
              ring
            have h1000_dv : 1000 ≤ 2 ^ d * v := by nlinarith
            omega
          have hratio : ((31999 : ℝ) / 3000) * (2 : ℝ) ^ d ≤ (u : ℝ) / (v : ℝ) := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) hvR]
            have : (31999 : ℝ) * ((2 : ℝ) ^ d * (v : ℝ)) ≤ 3000 * (u : ℝ) := by
              exact_mod_cast hratio_nat
            linarith
          have hlog_uv :
              Real.log (((31999 : ℝ) / 3000) * (2 : ℝ) ^ d) ≤ Real.log ((u : ℝ) / (v : ℝ)) :=
            Real.log_le_log (by positivity) hratio
          have hsplit :
              Real.log (((31999 : ℝ) / 3000) * (2 : ℝ) ^ d) =
                (5 + (d : ℝ)) * Real.log 2 - Real.log 3 + Real.log ((31999 : ℝ) / 32000) := by
            have hrw : (31999 : ℝ) / 3000 = (((2 : ℝ) ^ 5) / 3) * ((31999 : ℝ) / 32000) := by
              norm_num
            rw [Real.log_mul (by norm_num) (by positivity), hrw,
              Real.log_mul (by norm_num) (by norm_num),
              Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
            norm_num
            ring
          have hrem : 1 - ((31999 : ℝ) / 32000)⁻¹ ≤ Real.log ((31999 : ℝ) / 32000) :=
            Real.one_sub_inv_le_log_of_pos (by norm_num)
          rw [Real.log_div huR.ne' hvR.ne', hsplit] at hlog_uv
          have hb'_le : (b' : ℝ) ≤ (b : ℝ) + 3 := by
            have : b' ≤ 3 := by omega
            have : (b' : ℝ) ≤ 3 := by exact_mod_cast this
            have : (0 : ℝ) ≤ b := by positivity
            linarith
          have hd_nonneg : (0 : ℝ) ≤ d := by positivity
          have hd_log :
              (d : ℝ) * (69314718055994530941723212145817 / 10 ^ 32) ≤ (d : ℝ) * Real.log 2 :=
            mul_le_mul_of_nonneg_left hl2.le hd_nonneg
          refine ⟨hb'_lt, hsize', m + (d + 5 + 1), ?_, hit'⟩
          push_cast
          linarith

private def checkCreditState (c : ModeCertParams) (nextMode : ℕ → ℕ → Option ℕ)
    (getW : ℕ → ℕ → ℕ) (mod r : ℕ) : Bool :=
  if r % 3 == 0 then true else
    (List.range c.B).all fun b =>
      decide (0 < getW b r) &&
      decide (getW b r ≤ c.wmax) &&
      decide (c.den * getW b r ≤ sumModeBranches c.jmin c.J mod c.nums nextMode getW b r) &&
      decide (c.den * getW b r ≤ sumModeBranches c.jmin c.J mod c.nums nextMode getW b (r + mod)) &&
      decide (c.den * getW b r ≤ sumModeBranches c.jmin c.J mod c.nums nextMode getW b (r + 2 * mod))

private def checkCreditCert (c : ModeCertParams) (nextMode : ℕ → ℕ → Option ℕ)
    (getW : ℕ → ℕ → ℕ) : Bool :=
  decide (1 ≤ c.k) && decide (0 < c.q) && decide (0 < c.den) &&
  decide (0 < c.wmax) && decide (1 ≤ c.jmin) && decide (c.jmin ≤ c.J) &&
  decide (0 < c.B) &&
  (List.range c.B).all (fun b =>
    (List.range' c.jmin (c.J + 1 - c.jmin)).all fun j =>
      match nextMode b j with
      | none => true
      | some b' => decide (b' < c.B)) &&
  (List.range' c.jmin (c.J + 1 - c.jmin)).all (fun j =>
    decide ((unpack20 c.nums j) ^ c.q * 2 ^ (j * c.p) ≤ 3 ^ c.p * c.den ^ c.q)) &&
  (List.range (3 ^ c.k)).all (checkCreditState c nextMode getW (3 ^ c.k))

private lemma validModeCert_of_checkCreditCert {c : ModeCertParams} {nextMode : ℕ → ℕ → Option ℕ}
    {getW : ℕ → ℕ → ℕ} (hc : checkCreditCert c nextMode getW = true) :
    ValidModeCert c nextMode getW := by
  simp only [checkCreditCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, hq⟩, hden⟩, hwmax⟩, hjmin⟩, hJ⟩, hB⟩, hmode⟩, hnum⟩, hstates⟩ := hc
  refine ⟨hk, hq, hden, hwmax, hjmin, hJ, hB, ?_, hnum, ?_, ?_⟩
  · intro b hb j hj b' hnext
    have h1 := hmode b (List.mem_range.mpr hb) j hj
    rw [hnext, decide_eq_true_eq] at h1
    exact h1
  · intro b hb r hr hr3
    have hst := hstates r (List.mem_range.mpr hr)
    have hbeq : (r % 3 == 0) = false := beq_false_of_ne hr3
    simp only [checkCreditState, hbeq, Bool.false_eq_true, ↓reduceIte, List.all_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hst
    have hb_st := hst b (List.mem_range.mpr hb)
    exact ⟨hb_st.1.1.1.1, hb_st.1.1.1.2⟩
  · intro b hb r hr hr3 m hm
    have hst := hstates r (List.mem_range.mpr hr)
    have hbeq : (r % 3 == 0) = false := beq_false_of_ne hr3
    simp only [checkCreditState, hbeq, Bool.false_eq_true, ↓reduceIte, List.all_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hst
    obtain ⟨⟨⟨⟨_, _⟩, h0⟩, h1⟩, h2⟩ := hst b (List.mem_range.mpr hb)
    have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hm_cases with rfl | rfl | rfl
    · simpa using h0
    · simpa using h1
    · exact h2

private def cert34_w0 : ℕ := 0x16df0267500000040c0046de000000444506d180000001ad0046e8000000408802b540000005cd0073d0000000268802d1800000069b6051df000000372b0646c00000019ab0230d00000048a3065500000002a6c0623e0000002184040cb0000004be601e4600000074550633d0000002f480254c00000057de05d2400000028fe05cf7000000171c02b2c0000003b0603f900000001fbc06d9900000017af0387e0000005abb024a300000055ce04caf00000020a102e1200000042b705720000000344307aa5000000138802522000000386603f710000003d6d069090000002101043950000003ecd02e4c00000054be080dd00000022dc0315200000054d30456a000000348806d6b0000001679026dd00000048b40578a000000378f06378000000243004fc50000004f4701d6200000051b7051930000002c69027d20000005f1c049960000002be708caa000000156f029c50000004150037a8000000224806b33000000174c036e100000040f5026ab0000006ad7038900000001faa037140000006f4d058570000003a7e067a100000015b5020d80000003e85031cd0000003e2c05f3a0000001f890368f0000003f230258f00000057f4082050000002f7f0378100000054ba046af0000002b9b069b900000019a60274c0000003e1504a3b000000351406687000000200e03aa000000048dc01d7a000000383b0574f00000020dc0269e00000058d0058ad0000002a6d0640a0000001710025cb00000041710346c00000025b205f77000000164f038350000004bcc01fd30000005d63056780000001f5f03cd70000005092041660000003b440819a0000001407029bd00000038b5040f80000004fed06e4b00000018e3042810000004306028220000004bd4093fc000000200c02c0200000067e404a4b0000003b460694500000018470240a000000465604ade0000003ba306e2900000022a203d4e000000467201d190000006c5a05a1c00000028c60272b0000005c6204fbc00000027ca04fdf0000001733022260000003ea6046750000002020064a70000001645035430000005cb40268a000000504b04e8e00000022e70429e000000359304ff0000000324a07af3000000140c02481000000374d03e44000000482d0696e00000020cb04e1f0000003c600277f00000052e7096f3000000281e035070000005b84049120000003c100601c00000017040288300000044c20574100000048550663d00000020c1049e50000005d6b01ea00000004b1105d9e0000002a2a026560000005299049a2000000305e0805500000014d802b23000000422f041ce00000025f70689000000016300343200000062020295a0000005c4603aef0000002196035e700000062ae05a200000003787062d300000016150217f000000465702d2200000041e505fd30000002241037430000004102026590000005a510881e00000035cb02f1a0000004b02047c40000002b94069f900000018d6026c90000003fa60509500000031fe0697200000020c1046fa0000004ed301f660000004d5506580000000207102582000000565405c0c00000029c505b99000000175e024de00000041b30365a00000028100543f00000016f8034c30000005b8701ee20000005c26056cf000000216b038300000004b61064260000002e130799000000018d2021ae0000004644041a8000000495e05f950000001a2a0401e0000003f07036da00000058bc079fa000000347a029db0000005cc504b70000000353906a36000000144e025350000003ea903ad3000000381505e740000002dc1029200000004a1201ea8000000745e05beb0000002e76023dd00000062d2054e00000002b350645d0000001817028d50000003caf038af00000020370639e00000016cd03111000000576f020e0000000788e04cad0000001f0803a39000000491805f080000003554071d900000013eb029c800000038c203be30000004c4805d530000001c0203a6b00000041f102f97000000538108f980000002afd037d20000005a9c04368000000368e06c4d00000015ec02704000000398204ee600000043f5062d60000002648040aa00000053a401e7d0000004f01060f900000026200257100000059aa04fc80000002c8c08c8c0000001620025360000003e00047150000001ffa06dbe000000155503ab40000005531028b20000006d5b036540000001d2d033f30000007193054f20000003f540870700000018d9021b60000003d7702a5c000000457005d50000000214f038a8000000442f024bf000000547408d87000000319e0368d00000074590481e0000002f380659e0000001620024d0000000412d0514800000036220700f0000001ee404378000000593e020c700000047ac0688800000021b10288000000053f7061900000002aa20656100000015e5026b40000004437033ee00000028a3073d00000001817031e100000056c601ef90000005943050510000001da8037110000004fad04ebb0000003e960901100000
private def cert34_w1 : ℕ := 0x33870267500000040c007ed80000009d9306d18000000774b046e800000040880730d000000b79008b1d0000007bea02d180000007755051df000000d7f206c9800000048e40230d00000048a309c45000000c2e206fb40000006ec2040cb0000004be603ffd000000aff10b20100000089d60254c00000057de05d24000000a8f10a4f2000000459002b2c0000003b0609b66000000633007a40000000aa760387e0000005abb04786000000a5560a61000000097a90385a0000006d0e05db5000000a64a07fb600000032f10252200000038660c40a000000a706076990000004bfe04f820000003ecd06f11000000a145094040000009cb6039990000005d010456a0000009c6a06d6b0000004083026dd00000048b40982a000000e512063780000006afb05a750000004f4703585000000b86a07e4800000078cf027d20000005f1c04996000000b248098a80000003da4029c50000004150090a7000000810d06b33000000879a036e10000004d8f0543d000000b16d07058000000929303714000000777a05857000000ce61084a000000034d3020d80000003e8508274000000aacf05f3a0000006acc0368f0000003f2306780000000b0be091780000009ae40378100000071bb046af0000009a1d069b90000004de10274c0000003e1508eb3000000d8dd06eb30000005b8703aa00000005302043820000008dc208ec900000074da0269e00000058d0058ad000000b81209a0d00000033f5025cb000000417109b78000000921807a69000000934e038350000005e9205d9d000000a75f07ee6000000a88603cd7000000864204e00000000cc87085600000003170029bd00000038b5089f2000000894e076650000006e8b04aad000000430607ba9000000a0d70a0210000007bd702c020000006be804a4b000000ecad06a120000005c460240a000000465609569000000cd4206e290000005db30583f0000004672039cc000000b45e09c360000007efe0272b0000005c62059e2000000b2ae06d65000000410c022260000003ea60b4040000005f350697a00000062fd035430000005cb405e8c0000009ef20bb4c00000094a504ced0000004539062b6000000ae5f07ca0000000339402481000000374d0c42b0000009ab60696e00000053da04e1f0000003c60068c1000000a0450a6600000008ecc035070000005bd104912000000a8dd06a410000003f300288300000044c20943a000000dad20663d0000005f7004fde0000005d6b0364f000000a7a008eae00000076fc026560000005299049a2000000b1da0931a000000375002b23000000422f0cb09000000810b068900000007ce80343200000062020596b000000ac8407b0a0000009fe1035e700000062ae05a20000000bf9107a9a00000031970217f000000465705ef000000092f305fd300000064d8037430000004102080760000009d0c09598000000953a02f1a0000006251047c4000000a84f06efe0000005011026c90000003fa608cb1000000f1a906e4e00000058480484d0000005df103f88000000a0a3098830000007179025820000005e9d05c0c000000b63107f9a0000003589024de00000041b309d8b0000009185060d900000084c4034c3000000666507277000000a651087a40000006e150405c0000006cd806426000000da0d08cb6000000334c021ae000000464408553000000a33405f950000006d600401e0000003f070869c000000b995096f90000008643029db0000006fed04b70000000ec79070cb0000004388025350000003ea907fb5000000f9070689900000077a8035e30000004a12035ee000000b8a60aee80000007d10023dd00000062d2063fe000000b11808f670000004475028d50000003caf0b8470000005b72076630000007df903111000000576f06478000000b9640bf1e0000008eed03a39000000673106ada000000e32d0768900000030f4029c800000038c20b6ad00000097ad0679a00000047540449100000041f1075080000009d0809b9d000000862a038030000005f59043680000008663072c10000003dd202704000000398208e3e000000ee300698d000000769b0536f0000005bd10362c000000a95d0c3dd00000079630257100000059aa04fc8000000aaf409bf800000040d8025360000003e0008761000000843206dbe00000088c603ab4000000702405b2e000000bc9605a41000000867e033f30000007193054f2000000cee3096240000003727021b60000003d77078e8000000afeb05d5000000068d6038a8000000442f07991000000b16b08d87000000a42f0372300000083790481e000000aa900659e0000004271024d0000000412d08ba5000000fe0507306000000577904378000000593e04478000000c2e109a090000007aff0288000000053f706555000000a1b10920f000000341c026b4000000443709677000000872c073d000000092d4031e10000005cb2079da000000ac0708623000000847e037110000007c5e069af000000f26209d2500000
private def cert34_w2 : ℕ := 0x5b5d0267500000040c00bb69000000f01806d18000000d577046e800000040880730d000000b79008b1d0000007bea02d180000007755051df000000f78306c98000000c1870230d00000048a309c45000000ea1806fb4000001559b040cb0000004be607db8000000aff10c8df00000089d60254c00000057de05d24000000b6af0a4f2000000966a02b2c0000003b060bb9c000000cf0c07a4000000106e70387e0000005abb08d66000000bbfe0a61000000097a90385a0000006d0e05db5000000ce4a07fb60000006ba60252200000038660d3860000012b84076990000009fc404f820000003ecd06f11000000a145094040000009cb6039990000005d010456a000001157e06d6b000000d817026dd00000048b40a33d000000fbbf06378000001057405a750000004f47061f9000000cdb40a57b00000078cf027d20000005f1c04996000000bab9098a80000007853029c500000041500c16d000001176806b33000000ecb5036e10000005edb0d9af000000b99b0b78a0000009da70371400000079b305857000000d6e409e0c0000006ae0020d80000003e850c0b6000001009d05f3a00000149d60368f0000003f2307893000000c79009f660000009ae40378100000085cd046af000000d6ac069b9000000bad40274c0000003e1508eb3000000f91606eb3000001091803aa000000060f00a9f3000000a2f609c8900000074da0269e00000058d0058ad000000b8120ac4f000000c08a025cb00000041710a3d9000000e43d07a690000010001038350000006c520baec000000a75f0b72d000000a88603cd7000000983e05f4b000000ecbe085600000005a08029bd00000038b50e37b000000d48307665000000e05904aad000000430608969000000a0d70a0210000007bd702c020000006be804a4b00000100d806a12000000e26d0240a000000465609d39000000fe0c06e29000000f3660583f000000467206cbd000000b45e0bc6c0000007efe0272b0000005c62067d0000000bdc0082970000008db2022260000003ea60ba5e000000bd0a0697a000000d6da035430000005cb4104e1000000b0050c90c00000094a504ced0000005ab307076000000df2507ca00000005ab902481000000374d0de1e000001264d0696e000000db8404e1f0000003c60068c1000000a0450a660000000a83a035070000005bd104912000000f14006a41000000ae1a0288300000044c209626000000f4d00663d000001360d04fde0000005d6b056fc000000c7340bf7500000076fc026560000005299049a2000000b1da0931a000000a90202b23000000422f0e2bd000001419006890000000f0120343200000062020c532000000ba440adaa000000b3c3035e700000062ae05a20000000c77508bac00000071900217f000000465708f9c000000f04205fd3000001336103743000000410208076000000ae5609598000000953a02f1a0000007364047c4000001032706efe000000c4de026c90000003fa608cb100000105df06e4e000001059c0484d0000005e440991d000000cdf80a0790000007179025820000005e9d05c0c000000c10e09f2b0000009d77024de00000041b309d8b000000d589060d9000000ef4f034c300000066650caea000000b19b0e1e800000083480405c0000008c6c06426000000e06609a750000005b22021ae00000046440d079000001498a05f95000000e8220401e0000003f070869c000000c736096f90000008643029db0000007dad04b70000001066a070cb000000d005025350000003ea9090c70000010d7506899000000e3cd035e30000004a1208aba000000b8a60b5a80000007d10023dd00000062d206627000000b2700bcba0000009961028d50000003caf0c84c00000097e107663000000fb5c03111000000576f0b858000000b9640bf1e0000008eed03a39000000948706ada000000fc9907689000000613b029c800000038c20d64100000106da0679a000000cb730449100000041f1075080000009d0809b9d000000973d038030000005f5904368000000b80d072c1000000cc7d02704000000398209bfe000000ee300698d0000012ee30536f0000005ccd058ba000000b17b0dd4b00000079630257100000059aa04fc8000000aaf409bf80000009f0f025360000003e000af600000013b2606dbe000000eaf003ab400000081790e152000000c18e07491000000a612033f30000007193054f2000000d1b5096240000007330021b60000003d770f1ff000001033105d500000014a11038a8000000442f08cf3000000b16b08d87000000aa830372300000083790481e000000f5b60659e000000b036024d0000000412d0999100000117f807306000000fd2c04378000000593e09ce0000000c2e109a8a0000007aff0288000000053f706555000000b2c209c02000000ccf9026b400000044370a436000000e1b3073d0000000f964031e10000005cb20cfa9000000ac070d149000000b1d403711000000866b07dda000001086409d2500000
private def cert34_w3 : ℕ := 0x92530267500000040c00f082000001422406d180000013b57046e800000040880730d000000b79008b1d0000007bea02d180000007755051df000000f78306c98000000c1870230d00000048a309c45000000ea1806fb40000017d74040cb0000004be6116cd000000aff10c8df00000089d60254c00000057de05d24000000b6af0a4f20000014bb402b2c0000003b060d2bb000001243507a4000000106e70387e0000005abb0cf55000000bbfe0a61000000097a90385a0000006d0e05db5000000eaff07fb6000000d37b0252200000038660d38600000151fa07699000000f1a204f820000003ecd06f11000000a145094040000009cb6039990000005d010456a000001157e06d6b000000d817026dd00000048b40a33d000000fbbf063780000013ba305a750000004f470db52000000cdb40c23000000078cf027d20000005f1c04996000000bab9098a8000000eddc029c500000041500eac0000001176806b33000000ecb5036e10000005edb0e45b000000b99b0b78a0000009da70371400000079b305857000000d6e409e97000001018e020d80000003e8510cf20000010e0005f3a00000163e30368f0000003f2309001000000c79009f660000009ae40378100000085cd046af0000010bc6069b9000000bad40274c0000003e1508eb3000000f91606eb3000001091803aa000000060f00a9f3000000a2f609c8900000074da0269e00000058d0058ad000000b8120ac4f0000015552025cb00000041710a3d90000017c1007a6900000112a2038350000006c520d20d000000a75f0ec46000000a88603cd7000000983e05f4b00000103dd08560000000a4ce029bd00000038b5105e10000011671076650000015ec104aad000000430608a44000000a0d70a0210000007bd702c020000006be804a4b00000100d806a12000000e26d0240a000000465609d39000000fe0c06e2900000145700583f00000046720cb66000000b45e0d38b0000007efe0272b0000005c62067d0000000bdc009fac0000016e29022260000003ea60ba5e00000134cc0697a000000f392035430000005cb412bc2000000b0050cccc00000094a504ced0000005ab30707600000109e807ca0000000e95b02481000000374d0de1e00000131a70696e000001443a04e1f0000003c60068c1000000a0450a660000000abdd035070000005bd1049120000013d7c06a41000000cad10288300000044c2096260000010c3e0663d000001510204fde0000005d6b083d3000000c7340e13200000076fc026560000005299049a2000000b1da0931a000001361a02b23000000422f0e2bd000001419006890000000f0120343200000062020fb61000000ba440f9e6000000b3c3035e700000062ae05a20000000c7750a3180000011de10217f00000046570b342000001076305fd3000001687f03743000000410208076000000ae5609598000000953a02f1a0000007364047c400000121df06efe000000c4de026c90000003fa608cb100000105df06e4e00000113b60484d0000005e440b03e000000cdf80a0790000007179025820000005e9d05c0c000000c10e0b64a0000013a6b024de00000041b309d8b0000013431060d90000010670034c300000066650cce9000000b19b1002b000000a05f0405c0000008c6c06426000000e06609c1f0000009542021ae00000046440e026000001745005f950000017ebc0401e0000003f070869c000000c736096f90000008643029db0000007dad04b70000001066a070cb000000e726025350000003ea9090c70000010d75068990000012714035e30000004a1210921000000b8a60b5a80000007d10023dd00000062d206627000000b2700d9da0000017b01028d50000003caf0c84c000000c42407663000001088003111000000576f10a64000000b9640bf1e0000008eed03a39000000948706ada000000fc9907689000000b6ea029c800000038c20d6410000013d080679a00000197220449100000041f1075080000009d0809b9d000000aeaa038030000005f5904368000000dbb3072c1000000ed1702704000000398209bfe000000ee300698d00000139930536f0000005ccd0a20f000000b17b0dd4b00000079630257100000059aa04fc8000000aaf409bf8000001b6d7025360000003e000cc15000001524706dbe000001025c03ab4000000817910c4c000000c18e098ae000000bd33033f30000007193054f2000000d1b50962400000107e3021b60000003d770f1ff000001040605d5000000175b8038a8000000442f08cf3000000b16b08d87000000aa830372300000083790481e00000106740659e000000b036024d0000000412d0999100000117f807306000001144b04378000000593e09ce0000000c2e109a8a0000007aff0288000000053f706555000000b2c209c020000015d4e026b400000044370a436000001601a073d0000000fc9d031e10000005cb20dbc5000000ac070e234000000d3bf03711000000866b07dda000001086409d2500000

private def cert34GetW (b r : ℕ) : ℕ :=
  if b == 0 then unpack20 cert34_w0 r
  else if b == 1 then unpack20 cert34_w1 r
  else if b == 2 then unpack20 cert34_w2 r
  else unpack20 cert34_w3 r

/-- Parameters of the 4-credit minimax certificate modulo `3 ^ 6 = 729` for exponent
`α = 3 / 4 = 0.75` (`j ∈ [1, 14]`). -/
def cert34Params : ModeCertParams := {
  k := 6
  p := 3
  q := 4
  jmin := 1
  J := 14
  B := 4
  den := 5000
  wmax := 112343
  nums := 0x70000d00016000250003e00069000b20012b001f70034f005900095c00fbd01a7900000
}

private theorem cert34_check_ok :
    checkCreditCert cert34Params nextCred cert34GetW = true := by decide +kernel

private lemma cert34_w_root : cert34GetW 3 358 = 9814 := by decide +kernel

private lemma cert34_const_ge :
    (1 / 4620000 : ℝ) ≤ modeCertConst cert34Params cert34GetW 3 5461 := by
  unfold modeCertConst
  dsimp [cert34Params]
  rw [cert34_w_root]
  norm_num only
  have hmul :
      (5461 : ℝ) ^ ((3 : ℝ) / 4) * (112343 * ((16384 : ℝ) / 3) ^ ((3 : ℝ) / 4)) =
        112343 * ((89473024 : ℝ) / 3) ^ ((3 : ℝ) / 4) := by
    have hrw : (5461 : ℝ) ^ ((3 : ℝ) / 4) * ((16384 : ℝ) / 3) ^ ((3 : ℝ) / 4) =
        ((89473024 : ℝ) / 3) ^ ((3 : ℝ) / 4) := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    linarith
  rw [hmul]
  have hrpow : ((89473024 : ℝ) / 3) ^ ((3 : ℝ) / 4) ≤ 403580 :=
    rpow_div_le_of_pow_le (p := 3) (q := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpos : 0 < (112343 : ℝ) * ((89473024 : ℝ) / 3) ^ ((3 : ℝ) / 4) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  rw [div_le_div_iff₀ (by norm_num) hpos]
  linarith

/-- **Explicit `X ^ (3 / 4) = X ^ 0.75` lower bound on `Collatz.countReachWithin 10.46 X`:
`(1 / 4620000) · X ^ (3 / 4) ≤ countReachWithin 10.46 X` for all `X ≥ 2`.** -/
theorem countReachWithin_ge_rpow_three_fourths_explicit :
    ∀ X : ℕ, 2 ≤ X →
      (1 / 4620000 : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4) ≤ (Collatz.countReachWithin 10.46 X : ℝ) := by
  classical
  have hvc := validModeCert_of_checkCreditCert cert34_check_ok
  have hStep : ∀ v b j b' u, CreditOK b v → 5 ≤ v → v % 2 = 1 →
      cert34Params.jmin ≤ j → j ≤ cert34Params.J → nextCred b j = some b' →
      3 * u + 1 = 2 ^ j * v → T^[j + 1] u = v → CreditOK b' u := by
    intro v b j b' u hv_ok _ _ hj1 _ hnext heq hit
    exact step_creditOK hv_ok hj1 hnext heq hit
  have h5461 :=
    (card_filter_ge_modeCertConst hvc 5461 3 (by norm_num) (by norm_num) (by norm_num)
      ⟨15, iterate_T_5461⟩ (by decide) CreditOK root_5461_creditOK hStep).2
  intro X hX2
  by_cases hX5462 : 5462 ≤ X
  · have hsub :
        (Finset.range X).filter
          (fun n => 0 < n ∧ (∃ k, T^[k] n = 5461) ∧ ∃ b < cert34Params.B, CreditOK b n) ⊆
          (Finset.range X).filter
            (fun n => 0 < n ∧ ∃ k : ℕ, (k : ℝ) ≤ 10.46 * Real.log (n : ℝ) ∧ T^[k] n = 1) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
      obtain ⟨hnX, hn0, _, ⟨b, _, _, _, m, hm_log, hm_one⟩⟩ := hn
      refine ⟨hnX, hn0, m, ?_, hm_one⟩
      have hb_nonneg : (0 : ℝ) ≤ (b : ℝ) * (6249 / 1000 : ℝ) := by positivity
      linarith
    have hcard :
        (((Finset.range X).filter
          (fun n => 0 < n ∧ (∃ k, T^[k] n = 5461) ∧
            ∃ b < cert34Params.B, CreditOK b n)).card : ℝ) ≤
          (Collatz.countReachWithin 10.46 X : ℝ) := by
      unfold Collatz.countReachWithin
      exact_mod_cast Finset.card_le_card hsub
    have hX_raw := h5461 X (by omega)
    have hX_bound :
        modeCertConst cert34Params cert34GetW 3 5461 * (X : ℝ) ^ ((3 : ℝ) / 4) ≤
          (((Finset.range X).filter
            (fun n => 0 < n ∧ (∃ k, T^[k] n = 5461) ∧
              ∃ b < cert34Params.B, CreditOK b n)).card : ℝ) := by
      have hconv : ((cert34Params.p : ℝ) / (cert34Params.q : ℝ)) = (3 : ℝ) / 4 := by
        simp [cert34Params]
      rw [← hconv]
      refine le_trans hX_raw (le_of_eq ?_)
      congr 1
    calc
      (1 / 4620000 : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4)
        ≤ modeCertConst cert34Params cert34GetW 3 5461 * (X : ℝ) ^ ((3 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right cert34_const_ge (Real.rpow_nonneg (by positivity) _)
      _ ≤ (((Finset.range X).filter
            (fun n => 0 < n ∧ (∃ k, T^[k] n = 5461) ∧
              ∃ b < cert34Params.B, CreditOK b n)).card : ℝ) := hX_bound
      _ ≤ (Collatz.countReachWithin 10.46 X : ℝ) := hcard
  · have h1_cnt : (1 : ℝ) ≤ (Collatz.countReachWithin 10.46 X : ℝ) := by
      unfold Collatz.countReachWithin
      have h1_mem :
          1 ∈ (Finset.range X).filter
            (fun n : ℕ => 0 < n ∧ ∃ k : ℕ, (k : ℝ) ≤ 10.46 * Real.log (n : ℝ) ∧ T^[k] n = 1) := by
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, zero_lt_one, 0, ?_, rfl⟩
        simp
      exact_mod_cast Finset.one_le_card.mpr ⟨1, h1_mem⟩
    have hXrpow : (X : ℝ) ^ ((3 : ℝ) / 4) ≤ 4620000 := by
      have h1 : (X : ℝ) ^ ((3 : ℝ) / 4) ≤ (5462 : ℝ) ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : X ≤ 5462)) (by norm_num)
      have h2 : (5462 : ℝ) ^ ((3 : ℝ) / 4) ≤ 4620000 :=
        rpow_div_le_of_pow_le (p := 3) (q := 4) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
      linarith
    calc
      (1 / 4620000 : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4)
        ≤ 1 := by linarith
      _ ≤ (Collatz.countReachWithin 10.46 X : ℝ) := h1_cnt

/-- **Unconditional `X ^ (3 / 4) = X ^ 0.75` polynomial lower bound on
`Collatz.countReachWithin 10.46 X` (`X ≥ 2`).** -/
theorem countReachWithin_ge_rpow_three_fourths :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ X : ℕ, 2 ≤ X →
      c₀ * (X : ℝ) ^ ((3 : ℝ) / 4) ≤ (Collatz.countReachWithin 10.46 X : ℝ) :=
  ⟨1 / 4620000, by norm_num, countReachWithin_ge_rpow_three_fourths_explicit⟩

end Collatz.PredecessorGrowth
