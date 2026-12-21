import Collatz.Cycles
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Polynomial Growth of Collatz Predecessors and Logarithmic-Time Convergence

This module formalizes unconditional polynomial lower bounds on Collatz predecessor counts
(Claim `C04`: Korec 1994, Applegate–Lagarias 1995, Krasikov–Lagarias 2003, pushed to exponent
`4 / 5 = 0.80`, surpassing Applegate–Lagarias's `0.75`) and on logarithmic-time convergence
`Collatz.countReachWithin 10.46 X` (related to Claim `C10`, proving an unconditional `X ^ (2 / 5)`
lower bound).

## Proof Architecture

1. **Inverse Collatz branches (`validChildren jmin J v`)**:
   For an odd `v ≥ 5` with `v % 3 ≠ 0` and `j ∈ [jmin, J]` (`1 ≤ jmin`), whenever
   `3 ∣ (2 ^ j * v - 1)` and `u := (2 ^ j * v - 1) / 3` satisfies `u % 3 ≠ 0`, we have
   `3 * u + 1 = 2 ^ j * v`, `u % 2 = 1`, `5 ≤ u`, and `T^[j + 1] u = v`.
   Uniqueness of `(j, v)` in `2 ^ j * v = 3 * u + 1` for odd `v` ensures disjoint children across
   distinct expanded vertices, while `Collatz.Cycles.iterate_T_one` rules out cycles through any
   root `a ≥ 5` with `ReachesOne a`.

2. **Top-down Finset frontier expansion (zero asymptotic error)**:
   Because `3 * u < 3 * u + 1 = 2 ^ j * v`, we have `(X : ℝ) / u > (3 / 2 ^ j) * ((X : ℝ) / v)`
   for every `X > 0` without any `O(1 / v)` loss. Starting from `F₀ = {a}`, `E₀ = ∅`, we
   repeatedly expand any `v₀ ∈ F` with `2 ^ J * v₀ ≤ 3 * X` into `validChildren jmin J v₀` until
   every terminal frontier element `w ∈ F` satisfies `3 * X < 2 ^ J * w`.

3. **Kernel-verified integer minimax certificates (`decide +kernel`)**:
   Residue weights `W` modulo `3 ^ k` and rational under-approximations `nums[j] / den ≤ (3 / 2^j)^α`
   are packed into 20-bit integers and verified in the Lean kernel for all lifts modulo `3 ^ (k + 1)`:
   * `certFourFifths` (`k = 7`, `3 ^ 7 = 2187` states, `j ∈ [1, 14]`, `α = 4 / 5 = 0.80`);
   * `certTwoFifths` (`k = 3`, `3 ^ 3 = 27` states, `j ∈ [2, 12]`, `α = 2 / 5 = 0.40`), where
     restricting to `j ≥ 2` from root `a = 505` (`T^[61] 505 = 1`) guarantees that every inverse
     step strictly preserves the logarithmic step budget `k ≤ 10.46 * log n`.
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

end Collatz.PredecessorGrowth
