import Collatz.PredecessorGrowth
import Collatz.Dense
import Collatz.MeanCriterion

/-!
# Universal Krasikov–Lagarias (`X ^ 0.841` & Claim `C04` `X ^ 0.84`) Collatz Predecessor Growth & Subpolynomial-Failure Equivalences

`Collatz/PredecessorGrowth.lean` constructs certified inverse Syracuse Riesz potentials establishing
`c · X ^ (841 / 1000) = c · X ^ 0.841` (surpassing Krasikov–Lagarias 2003 Claim `C04` `X ^ (21 / 25) = X ^ 0.84`)
and `c · X ^ (4 / 5)` predecessor growth for odd targets `a ≥ 5` with `a % 3 ≠ 0` under the assumption
`ReachesOne a` (used solely to rule out positive-length cycles passing through the tree root `a`).
Meanwhile, `Collatz/Dense.lean` and `Collatz/MeanCriterion.lean` assume an unproved
hypothesis `Dense.PredecessorsPositiveLowerDensity` for arbitrary positive targets `a` not divisible
by `3` (without `ReachesOne a`).

This module eliminates **both** `ReachesOne a` and `PredecessorsPositiveLowerDensity` completely,
proving **unconditionally** (with zero unproved hypotheses):

1. **Acyclic Odd Predecessor Seed Lemma (`exists_acyclic_odd_predecessor`)**:
   For **every** `a : ℕ` with `0 < a` and `¬ 3 ∣ a` (not assuming `ReachesOne a`), we construct an
   infinite strictly increasing sequence `seedPred a t = (2 ^ (6 * t + r) * a - 1) / 3` of odd
   predecessors of `a` with `5 ≤ seedPred a t`, `seedPred a t % 2 = 1`, `seedPred a t % 3 ≠ 0`, and
   `T^[6 * t + r + 1] (seedPred a t) = a`. Every sufficiently large term (in particular at least one
   `u`) is **acyclic** (`∀ m > 0, T^[m] u ≠ u`): if any `u₁` in the family lies on a `T`-cycle of
   period `p > 0`, then `T^[p] a = a`, bounding `a`'s entire forward orbit by
   `M = (Finset.range p).sup (fun i => T^[i] a)`, so every `u₂ = seedPred a t > M` cannot be
   periodic (`u₂ = T^[q * k₂] u₂ = T^[(q - 1) * k₂] a ≤ M < u₂`).

2. **Acyclic Single-Mode & Multi-Mode Certificate Expansion & Unconditional Krasikov–Lagarias Growth**:
   - `card_filter_ge_certConst_acyclic` / `universal_predecessors_ge_of_cert` and
     `card_filter_ge_modeCertConst_acyclic` / `universal_predecessors_ge_of_modeCert`: any valid
     `Cert` or `ValidModeCert` of exponent `p / q` produces `c · X ^ (p / q)` predecessors below `X`
     for **every** `a > 0` with `¬ 3 ∣ a`, replacing `ReachesOne` by acyclicity of the seed `u`.
   - `universal_predecessors_ge_rpow_841_1000` & `universal_predecessors_ge_rpow_c04`
     (alongside `universal_predecessors_ge_rpow_four_fifths`): unconditional `c · X ^ (841 / 1000)`
     and `c · X ^ (21 / 25)` predecessor growth for every `a > 0` with `¬ 3 ∣ a` via `cert841Params`.
   - `universal_coalescing_predecessors_ge_rpow_841_1000` &
     `universal_coalescing_predecessors_ge_rpow_c04`: unconditional `X ^ 0.841` and `X ^ 0.84`
     coalescing predecessor growth (`∃ k j, T^[k] n = T^[j] a`) for **every** `a > 0` (including `3 ∣ a`).

3. **Unconditional Krasikov–Lagarias Subpolynomial-Failure Equivalences & `MeanCriterion` Corollaries**:
   - `exists_counterexample_predecessors_ge_rpow_841_1000` &
     `exists_counterexample_predecessors_ge_rpow_c04`: `¬ Collatz.Conjecture` forces at least
     `c · X ^ (841 / 1000)` (and `c · X ^ (21 / 25)`) counterexamples `0 < n < X` for all `X ≥ X₀`.
   - `conjecture_iff_subpolynomial_failures_841_1000`, `conjecture_iff_subpolynomial_failures_c04`,
     `conjecture_iff_reachesOne_deficit_841_1000`, and `conjecture_iff_reachesOne_deficit_c04`:
     unconditional Krasikov–Lagarias characterizations of `Collatz.Conjecture` eliminating
     `PredecessorsPositiveLowerDensity` from `Dense.conjecture_iff_arbitrarilyDense`.
   - `neverSet_card_ge_rpow_841_1000`, `signedSum_neverSet_ge_rpow_841_1000`,
     `conjecture_iff_signedSum_neverSet_841_1000`, and
     `conjecture_iff_signedSum_sub_convSet_841_1000` (and `_c04` companions): unconditional
     `MeanCriterion` corollaries upgrading the horizon `10 * b` signed-sum threshold to
     `ε · b · 2 ^ (841 * b / 1000)`.
-/

namespace Collatz.UniversalPredecessors

open Finset Classical
open Collatz.PredecessorGrowth

/-! ## §1. Acyclic Odd Predecessor Seed Lemma -/

/-- Exponent offset `r ∈ {4, 5, 6, 7}` chosen from `a % 9` so that `(2 ^ r * a) % 9 ∈ {4, 7}`
whenever `¬ 3 ∣ a`. -/
def seedOffset (a : ℕ) : ℕ :=
  if a % 9 = 1 then 4
  else if a % 9 = 2 then 7
  else if a % 9 = 5 ∨ a % 9 = 8 then 5
  else 6

/-- Exponent `e_t = 6 * t + seedOffset a ≥ 4`. Since `2 ^ 6 ≡ 1 (mod 9)`, every `t : ℕ` gives the
same residue `(2 ^ (seedExp a t) * a) % 9 ∈ {4, 7}`. -/
def seedExp (a t : ℕ) : ℕ :=
  6 * t + seedOffset a

/-- Strictly increasing sequence of odd predecessors of `a` not divisible by `3`. -/
def seedPred (a t : ℕ) : ℕ :=
  (2 ^ seedExp a t * a - 1) / 3

lemma four_le_seedOffset (a : ℕ) : 4 ≤ seedOffset a := by
  unfold seedOffset
  split_ifs <;> omega

lemma four_le_seedExp (a t : ℕ) : 4 ≤ seedExp a t := by
  unfold seedExp
  have := four_le_seedOffset a
  omega

lemma two_pow_six_mul_mod_nine (t : ℕ) : 2 ^ (6 * t) % 9 = 1 := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    have hmul : 2 ^ (6 * (t + 1)) = 2 ^ (6 * t) * 64 := by
      rw [show 6 * (t + 1) = 6 * t + 6 by ring, pow_add]
      norm_num
    rw [hmul, Nat.mul_mod, ih]

lemma two_pow_seedOffset_mul_mod_nine {a : ℕ} (h3 : ¬ 3 ∣ a) :
    (2 ^ seedOffset a * a) % 9 = 4 ∨ (2 ^ seedOffset a * a) % 9 = 7 := by
  have ha9 : a % 9 = 1 ∨ a % 9 = 2 ∨ a % 9 = 4 ∨ a % 9 = 5 ∨ a % 9 = 7 ∨ a % 9 = 8 := by omega
  rw [Nat.mul_mod]
  rcases ha9 with h | h | h | h | h | h
  · unfold seedOffset; simp [h]
  · unfold seedOffset; simp [h]
  · unfold seedOffset; simp [h]
  · unfold seedOffset; simp [h]
  · unfold seedOffset; simp [h]
  · unfold seedOffset; simp [h]

lemma two_pow_seedExp_mul_mod_nine {a : ℕ} (h3 : ¬ 3 ∣ a) (t : ℕ) :
    (2 ^ seedExp a t * a) % 9 = 4 ∨ (2 ^ seedExp a t * a) % 9 = 7 := by
  have hrew : 2 ^ seedExp a t * a = 2 ^ (6 * t) * (2 ^ seedOffset a * a) := by
    unfold seedExp
    rw [pow_add, mul_assoc]
  rw [hrew, Nat.mul_mod, two_pow_six_mul_mod_nine, one_mul, Nat.mod_mod]
  exact two_pow_seedOffset_mul_mod_nine h3

lemma sixteen_mul_succ_le_two_pow_seedExp_mul {a : ℕ} (ha : 0 < a) (t : ℕ) :
    16 * (t + 1) ≤ 2 ^ seedExp a t * a := by
  have ht : t + 1 ≤ 2 ^ (6 * t) := by
    have h1 : t < 2 ^ t := @Nat.lt_two_pow_self t
    have h2 : 2 ^ t ≤ 2 ^ (6 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hr : 16 ≤ 2 ^ seedOffset a :=
    calc
      16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ seedOffset a := Nat.pow_le_pow_right (by norm_num) (four_le_seedOffset a)
  calc
    16 * (t + 1) = (t + 1) * 16 * 1 := by ring
    _ ≤ 2 ^ (6 * t) * 2 ^ seedOffset a * a :=
        Nat.mul_le_mul (Nat.mul_le_mul ht hr) ha
    _ = 2 ^ seedExp a t * a := by
        unfold seedExp
        rw [pow_add]

/-- Arithmetic and forward-orbit properties of `seedPred a t` for any `a > 0` with `¬ 3 ∣ a`. -/
lemma seedPred_props {a : ℕ} (ha : 0 < a) (h3 : ¬ 3 ∣ a) (t : ℕ) :
    3 * seedPred a t + 1 = 2 ^ seedExp a t * a ∧
      5 ≤ seedPred a t ∧
      t < seedPred a t ∧
      seedPred a t % 2 = 1 ∧
      seedPred a t % 3 ≠ 0 ∧
      T^[seedExp a t + 1] (seedPred a t) = a := by
  have hge := sixteen_mul_succ_le_two_pow_seedExp_mul ha t
  have hmod9 := two_pow_seedExp_mul_mod_nine h3 t
  have he4 := four_le_seedExp a t
  have hev : (2 ^ seedExp a t * a) % 2 = 0 := by
    obtain ⟨m, hm⟩ : ∃ m, seedExp a t = m + 1 := ⟨seedExp a t - 1, by omega⟩
    rw [hm, pow_succ', mul_assoc]
    omega
  have heq : 3 * seedPred a t + 1 = 2 ^ seedExp a t * a := by
    unfold seedPred
    rcases hmod9 with h4 | h7 <;> omega
  have hmod3 : seedPred a t % 3 ≠ 0 := by
    unfold seedPred
    rcases hmod9 with h4 | h7 <;> omega
  have hodd : seedPred a t % 2 = 1 := by omega
  have h5 : 5 ≤ seedPred a t := by omega
  have hgt : t < seedPred a t := by omega
  have hTu : T (seedPred a t) = 2 ^ seedExp a t * a := by
    unfold T
    rw [if_neg (by omega), heq]
  have hit : T^[seedExp a t + 1] (seedPred a t) = a := by
    rw [Function.iterate_succ_apply, hTu, iterate_T_two_pow_mul]
  exact ⟨heq, h5, hgt, hodd, hmod3, hit⟩

/-- The sequence `t ↦ seedPred a t` is strictly increasing for every `a > 0` with `¬ 3 ∣ a`. -/
theorem seedPred_strictMono {a : ℕ} (ha : 0 < a) (h3 : ¬ 3 ∣ a) :
    StrictMono (seedPred a) := by
  intro t₁ t₂ hlt
  have h1 := (seedPred_props ha h3 t₁).1
  have h2 := (seedPred_props ha h3 t₂).1
  have hexp : seedExp a t₁ < seedExp a t₂ := by
    unfold seedExp
    omega
  have hpow : 2 ^ seedExp a t₁ * a < 2 ^ seedExp a t₂ * a :=
    Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by norm_num) hexp) ha
  omega

/-- Every sufficiently large predecessor `seedPred a t` is acyclic under `T`. -/
theorem eventually_acyclic_seedPred (a : ℕ) (ha : 0 < a) (h3 : ¬ 3 ∣ a) :
    ∃ T₀ : ℕ, ∀ t ≥ T₀, ∀ m : ℕ, 0 < m → T^[m] (seedPred a t) ≠ seedPred a t := by
  by_cases hcyc : ∃ t₁ : ℕ, ∃ p : ℕ, 0 < p ∧ T^[p] (seedPred a t₁) = seedPred a t₁
  · obtain ⟨t₁, p, hp, hper_u⟩ := hcyc
    have hit₁ : T^[seedExp a t₁ + 1] (seedPred a t₁) = a := (seedPred_props ha h3 t₁).2.2.2.2.2
    have hper_a : T^[p] a = a := by
      calc
        T^[p] a = T^[p] (T^[seedExp a t₁ + 1] (seedPred a t₁)) := by rw [hit₁]
        _ = T^[seedExp a t₁ + 1] (T^[p] (seedPred a t₁)) := by
            rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]
        _ = T^[seedExp a t₁ + 1] (seedPred a t₁) := by rw [hper_u]
        _ = a := hit₁
    let M : ℕ := (Finset.range p).sup (fun i => T^[i] a)
    have horbit_le : ∀ n : ℕ, T^[n] a ≤ M := by
      intro n
      have hdiv : n = n % p + p * (n / p) := (Nat.mod_add_div n p).symm
      have hmod_eq : T^[n] a = T^[n % p] a := by
        conv_lhs => rw [hdiv]
        rw [Function.iterate_add_apply, Collatz.Cycles.iterate_mul_eq hper_a (n / p)]
      rw [hmod_eq]
      exact Finset.le_sup (f := fun i => T^[i] a) (Finset.mem_range.mpr (Nat.mod_lt n hp))
    refine ⟨M, fun t ht m hm hper_t => ?_⟩
    have hprops := seedPred_props ha h3 t
    have hgt : M < seedPred a t := lt_of_le_of_lt ht hprops.2.2.1
    let k₂ : ℕ := seedExp a t + 1
    have hit₂ : T^[k₂] (seedPred a t) = a := hprops.2.2.2.2.2
    have hmul : T^[m * k₂] (seedPred a t) = seedPred a t :=
      Collatz.Cycles.iterate_mul_eq hper_t k₂
    have hk₂_le : k₂ ≤ m * k₂ := Nat.le_mul_of_pos_left k₂ hm
    have heq_orb : seedPred a t = T^[m * k₂ - k₂] a := by
      calc
        seedPred a t = T^[m * k₂] (seedPred a t) := hmul.symm
        _ = T^[(m * k₂ - k₂) + k₂] (seedPred a t) := by
            rw [Nat.sub_add_cancel hk₂_le]
        _ = T^[m * k₂ - k₂] (T^[k₂] (seedPred a t)) :=
            Function.iterate_add_apply T (m * k₂ - k₂) k₂ (seedPred a t)
        _ = T^[m * k₂ - k₂] a := by rw [hit₂]
    have hle_M : seedPred a t ≤ M := heq_orb.symm ▸ horbit_le (m * k₂ - k₂)
    omega
  · refine ⟨0, fun t _ m hm hper => hcyc ⟨t, m, hm, hper⟩⟩

/-- **Acyclic Odd Predecessor Seed Lemma.**
For **any** `a : ℕ` with `0 < a` and `¬ 3 ∣ a` (without assuming `ReachesOne a`), there exists an
odd predecessor `u ≥ 5` with `u % 3 ≠ 0`, `∃ k ≥ 1, T^[k] u = a`, and `∀ m > 0, T^[m] u ≠ u`. -/
theorem exists_acyclic_odd_predecessor (a : ℕ) (ha : 0 < a) (h3 : ¬ 3 ∣ a) :
    ∃ u : ℕ, 5 ≤ u ∧ u % 2 = 1 ∧ u % 3 ≠ 0 ∧
      (∃ k : ℕ, 1 ≤ k ∧ T^[k] u = a) ∧
      (∀ m : ℕ, 0 < m → T^[m] u ≠ u) := by
  obtain ⟨T₀, hT₀⟩ := eventually_acyclic_seedPred a ha h3
  obtain ⟨_, h5, _, hodd, hmod3, hit⟩ := seedPred_props ha h3 T₀
  exact ⟨seedPred a T₀, h5, hodd, hmod3, ⟨seedExp a T₀ + 1, by omega, hit⟩, hT₀ T₀ le_rfl⟩

/-! ## §2. General Acyclic Certificate & Unconditional Universal Predecessor Growth -/

/-- Acyclic top-down expansion step: `∀ m > 0, T^[m] u₀ ≠ u₀` suffices in place of `ReachesOne u₀`
to prevent backward-tree collisions across unequal depths. -/
lemma expansionInv_step_acyclic {c : Cert} (hc : checkCert c = true) {u₀ X : ℕ}
    {NodeOK : ℕ → Prop} (hu₀_acyclic : ∀ m : ℕ, 0 < m → T^[m] u₀ ≠ u₀)
    (hStepOK : ∀ v j u, NodeOK v → 5 ≤ v → v % 2 = 1 → c.jmin ≤ j → j ≤ c.J →
      3 * u + 1 = 2 ^ j * v → T^[j + 1] u = v → NodeOK u)
    {F E : Finset ℕ} (hInv : ExpansionInv c u₀ X NodeOK F E)
    {v₀ : ℕ} (hv₀F : v₀ ∈ F) (hv₀_bound : 2 ^ c.J * v₀ ≤ 3 * X) :
    ExpansionInv c u₀ X NodeOK (F.erase v₀ ∪ validChildren c.jmin c.J v₀) (insert v₀ E) := by
  obtain ⟨_, _, _, _, hjmin, hJ⟩ := checkCert_params hc
  have hv₀_mem : v₀ ∈ F ∪ E := mem_union_left E hv₀F
  obtain ⟨hv₀X, hv₀5, hv₀_odd, hv₀3, ⟨kv₀, hkv₀⟩, hv₀_ok⟩ := hInv.valid v₀ hv₀_mem
  have hv₀_not_E : v₀ ∉ E := Finset.disjoint_left.mp hInv.disj hv₀F
  let C := validChildren c.jmin c.J v₀
  have hC_props : ∀ u ∈ C,
      u < X ∧ 5 ≤ u ∧ u % 2 = 1 ∧ u % 3 ≠ 0 ∧ (∃ k, T^[k] u = u₀) ∧ NodeOK u ∧ u ∉ F ∪ E := by
    intro u huC
    have huC' := huC
    simp only [C, validChildren, mem_image, List.mem_toFinset, mem_branchList_iff hJ] at huC'
    obtain ⟨j, ⟨hj1, hj2, hdiv3, hmod3⟩, rfl⟩ := huC'
    obtain ⟨heq_u, hu5, hu_odd, hu3, hit_u⟩ :=
      childVal_props (by omega) hv₀5 hdiv3 hmod3
    have hpow_le : 2 ^ j * v₀ ≤ 2 ^ c.J * v₀ :=
      Nat.mul_le_mul_right v₀ (Nat.pow_le_pow_right (by norm_num) hj2)
    have huX : childVal j v₀ < X := by omega
    have hu_reach_u₀ : T^[kv₀ + (j + 1)] (childVal j v₀) = u₀ := by
      rw [Function.iterate_add_apply, hit_u, hkv₀]
    have hu_ok : NodeOK (childVal j v₀) :=
      hStepOK v₀ j (childVal j v₀) hv₀_ok hv₀5 hv₀_odd hj1 hj2 heq_u hit_u
    have hu_ne_u₀ : childVal j v₀ ≠ u₀ := by
      intro h_eq
      rw [h_eq] at hu_reach_u₀
      exact hu₀_acyclic (kv₀ + (j + 1)) (by omega) hu_reach_u₀
    have hu_not_FE : childVal j v₀ ∉ F ∪ E := by
      intro hmem
      obtain ⟨v₁, hv₁E, hu_v₁⟩ := hInv.parent _ hmem hu_ne_u₀
      have hv₁_props := hInv.valid v₁ (mem_union_right F hv₁E)
      have hv_eq := unique_parent_of_validChildren hjmin hJ hv₀5 hv₀_odd
        hv₁_props.2.1 hv₁_props.2.2.1 huC hu_v₁
      exact hv₀_not_E (hv_eq ▸ hv₁E)
    exact ⟨huX, hu5, hu_odd, hu3, ⟨kv₀ + (j + 1), hu_reach_u₀⟩, hu_ok, hu_not_FE⟩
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
  · have hDisj_Er_C : Disjoint (F.erase v₀) C :=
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

/-- Fuel-bounded frontier expansion from an acyclic odd root `u₀`. -/
lemma exists_terminal_frontier_acyclic {c : Cert} (hc : checkCert c = true) {u₀ X : ℕ}
    {NodeOK : ℕ → Prop} (hu₀_acyclic : ∀ m : ℕ, 0 < m → T^[m] u₀ ≠ u₀)
    (hStepOK : ∀ v j u, NodeOK v → 5 ≤ v → v % 2 = 1 → c.jmin ≤ j → j ≤ c.J →
      3 * u + 1 = 2 ^ j * v → T^[j + 1] u = v → NodeOK u) :
    ∀ (fuel : ℕ) (F E : Finset ℕ),
      ExpansionInv c u₀ X NodeOK F E →
      X - E.card ≤ fuel →
      ∃ F' E' : Finset ℕ,
        ExpansionInv c u₀ X NodeOK F' E' ∧ ∀ v ∈ F', 3 * X < 2 ^ c.J * v := by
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
      have hInv' := expansionInv_step_acyclic hc hu₀_acyclic hStepOK hInv hv₀F hv₀_le
      have hfuel' : X - (insert v₀ E).card ≤ fuel := by
        rw [Finset.card_insert_of_notMem hv₀_not_E]
        omega
      exact ih _ _ hInv' hfuel'
    · have hex' : ∀ v ∈ F, 3 * X < 2 ^ c.J * v := by
        intro v hvF
        by_contra hle
        exact hex ⟨v, hvF, by omega⟩
      exact ⟨F, E, hInv, hex'⟩

/-- **Acyclic Master Certificate Lower Bound Theorem.**
Any valid minimax certificate `c` applied to an **acyclic** odd integer `u₀ ≥ 5` with `u₀ % 3 ≠ 0`
guarantees `certConst c u₀ > 0` and at least `certConst c u₀ · X ^ (c.p / c.q)` positive
predecessors `n < X` of `u₀` satisfying `NodeOK n` for every `X > u₀` (without `ReachesOne u₀`). -/
theorem card_filter_ge_certConst_acyclic {c : Cert} (hc : checkCert c = true) (u₀ : ℕ)
    (hu₀5 : 5 ≤ u₀) (hu₀_odd : u₀ % 2 = 1) (hu₀_mod3 : u₀ % 3 ≠ 0)
    (hu₀_acyclic : ∀ m : ℕ, 0 < m → T^[m] u₀ ≠ u₀)
    (NodeOK : ℕ → Prop) (hu₀_ok : NodeOK u₀)
    (hStepOK : ∀ v j u, NodeOK v → 5 ≤ v → v % 2 = 1 → c.jmin ≤ j → j ≤ c.J →
      3 * u + 1 = 2 ^ j * v → T^[j + 1] u = v → NodeOK u) :
    0 < certConst c u₀ ∧ ∀ X : ℕ, u₀ < X →
      certConst c u₀ * (X : ℝ) ^ ((c.p : ℝ) / (c.q : ℝ)) ≤
        (((Finset.range X).filter (fun n => 0 < n ∧ (∃ k, T^[k] n = u₀) ∧ NodeOK n)).card : ℝ) := by
  obtain ⟨hk, _, _, hwmax, _, _⟩ := checkCert_params hc
  let α : ℝ := (c.p : ℝ) / (c.q : ℝ)
  have hα : 0 ≤ α := by positivity
  have hu₀_rem_lt : u₀ % 3 ^ c.k < 3 ^ c.k := Nat.mod_lt u₀ (pow_pos (by norm_num) c.k)
  have hu₀_rem3 : (u₀ % 3 ^ c.k) % 3 ≠ 0 := by
    rw [mod_three_pow_mod_three hk]
    exact hu₀_mod3
  have hwu₀_pos : 0 < weight c u₀ := checkCert_wpos hc hu₀_rem_lt hu₀_rem3
  have hwu₀R_pos : (0 : ℝ) < weight c u₀ := by exact_mod_cast hwu₀_pos
  have hu₀R_pos : (0 : ℝ) < u₀ := by exact_mod_cast (by omega : 0 < u₀)
  have hwmaxR_pos : (0 : ℝ) < c.wmax := by exact_mod_cast hwmax
  let B : ℝ := (c.wmax : ℝ) * (((2 : ℝ) ^ c.J) / 3) ^ α
  have hB_pos : 0 < B := by
    dsimp [B]
    exact mul_pos hwmaxR_pos (Real.rpow_pos_of_pos (by positivity) α)
  have hc₀_pos : 0 < certConst c u₀ := by
    unfold certConst
    exact div_pos hwu₀R_pos (mul_pos (Real.rpow_pos_of_pos hu₀R_pos α) hB_pos)
  refine ⟨hc₀_pos, fun X hu₀X => ?_⟩
  have hInit := expansionInv_init c hu₀X hu₀5 hu₀_odd hu₀_mod3 hu₀_ok
  obtain ⟨F, E, hInv, hTerm⟩ :=
    exists_terminal_frontier_acyclic hc hu₀_acyclic hStepOK X {u₀} ∅ hInit (by simp)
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
  have hpot_init :
      (weight c u₀ : ℝ) * ((X : ℝ) ^ α / (u₀ : ℝ) ^ α) = potential c X {u₀} := by
    unfold potential
    rw [Finset.sum_singleton, Real.div_rpow (by positivity) (by positivity) α]
  have hchain : (weight c u₀ : ℝ) * ((X : ℝ) ^ α / (u₀ : ℝ) ^ α) ≤ (F.card : ℝ) * B :=
    le_trans (le_of_eq hpot_init) (le_trans hInv.pot_ge hpot_upper)
  have hF_le_filter :
      F ⊆ (Finset.range X).filter (fun n => 0 < n ∧ (∃ k, T^[k] n = u₀) ∧ NodeOK n) := by
    intro w hwF
    obtain ⟨hwX, hw5, _, _, hw_reach, hw_ok⟩ := hInv.valid w (mem_union_left E hwF)
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hwX, by omega, hw_reach, hw_ok⟩
  have hcard_le : (F.card : ℝ) ≤
      (((Finset.range X).filter (fun n => 0 < n ∧ (∃ k, T^[k] n = u₀) ∧ NodeOK n)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hF_le_filter
  have hc₀_le_F : certConst c u₀ * (X : ℝ) ^ α ≤ (F.card : ℝ) := by
    unfold certConst
    change ((weight c u₀ : ℝ) / ((u₀ : ℝ) ^ α * B)) * (X : ℝ) ^ α ≤ (F.card : ℝ)
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos hu₀R_pos α) hB_pos)]
    have hrew :
        (weight c u₀ : ℝ) * (X : ℝ) ^ α =
          ((weight c u₀ : ℝ) * ((X : ℝ) ^ α / (u₀ : ℝ) ^ α)) * (u₀ : ℝ) ^ α := by
      have hu₀α_ne : (u₀ : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hu₀R_pos α).ne'
      field_simp
    rw [hrew]
    have hu₀α_nonneg : 0 ≤ (u₀ : ℝ) ^ α := (Real.rpow_pos_of_pos hu₀R_pos α).le
    calc
      ((weight c u₀ : ℝ) * ((X : ℝ) ^ α / (u₀ : ℝ) ^ α)) * (u₀ : ℝ) ^ α
        ≤ ((F.card : ℝ) * B) * (u₀ : ℝ) ^ α :=
          mul_le_mul_of_nonneg_right hchain hu₀α_nonneg
      _ = (F.card : ℝ) * ((u₀ : ℝ) ^ α * B) := by ring
  exact le_trans hc₀_le_F hcard_le

/-- **Generic Unconditional Universal Predecessor Growth from Any Certificate.**
For **any** valid certificate `cert : PredecessorGrowth.Cert` and **every** `a : ℕ` with `0 < a`
and `¬ 3 ∣ a` (with **no** `ReachesOne a` assumption), at least `c · X ^ (cert.p / cert.q)`
positive integers `n < X` reach `a` under `T` for all `X ≥ X₀`. -/
theorem universal_predecessors_ge_of_cert {cert : PredecessorGrowth.Cert}
    (hc : PredecessorGrowth.checkCert cert = true) (a : ℕ) (ha : 0 < a) (h3 : ¬ 3 ∣ a) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c * (X : ℝ) ^ ((cert.p : ℝ) / (cert.q : ℝ)) ≤
        (((Finset.range X).filter fun n => 0 < n ∧ ∃ k : ℕ, T^[k] n = a).card : ℝ) := by
  obtain ⟨u, hu5, hu_odd, hu3, ⟨ku, _, hku⟩, hu_acyclic⟩ :=
    exists_acyclic_odd_predecessor a ha h3
  obtain ⟨hc₀, hbound⟩ :=
    card_filter_ge_certConst_acyclic hc u hu5 hu_odd hu3 hu_acyclic
      (fun _ => True) trivial (fun _ _ _ _ _ _ _ _ _ _ => trivial)
  refine ⟨certConst cert u, hc₀, u + 1, fun X hX => ?_⟩
  have huX : u < X := by omega
  refine MeanCriterion.le_card_of_le_card_filter (hbound X huX) ?_
  intro n hnX ⟨hn0, ⟨k, hk⟩, _⟩
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨hnX, hn0, ku + k, ?_⟩
  rw [Function.iterate_add_apply, hk, hku]

/-- **Unconditional Universal `X ^ (4 / 5)` Predecessor Growth.**
For **every** positive integer `a` not divisible by `3` (whether or not `a` reaches `1`), there
exist `c > 0` and `X₀` such that at least `c · X ^ (4 / 5)` positive integers `n < X` have a
Collatz trajectory passing through `a` for all `X ≥ X₀`. -/
theorem universal_predecessors_ge_rpow_four_fifths (a : ℕ) (ha : 0 < a) (h3 : ¬ 3 ∣ a) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c * (X : ℝ) ^ (4 / 5 : ℝ) ≤
        (((Finset.range X).filter fun n => 0 < n ∧ ∃ k : ℕ, T^[k] n = a).card : ℝ) := by
  obtain ⟨c, hc, X₀, hX⟩ := universal_predecessors_ge_of_cert certFourFifths_ok a ha h3
  refine ⟨c, hc, X₀, fun X hXX₀ => ?_⟩
  simpa [certFourFifths] using hX X hXX₀

/-- **Unconditional Orbit-Equivalence Predecessor Growth for Every `a > 0` (Including `3 ∣ a`).**
Because every positive orbit enters `{m > 0 | ¬ 3 ∣ m}` in finitely many steps, for **every**
`a > 0` without exception, at least `c · X ^ (4 / 5)` positive integers `n < X` coalesce with the
forward orbit of `a` (`∃ k j, T^[k] n = T^[j] a`). -/
theorem universal_coalescing_predecessors_ge_rpow_four_fifths (a : ℕ) (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c * (X : ℝ) ^ (4 / 5 : ℝ) ≤
        (((Finset.range X).filter fun n => 0 < n ∧ ∃ k j : ℕ, T^[k] n = T^[j] a).card : ℝ) := by
  obtain ⟨j, hj⟩ := Dense.exists_iterate_not_three_dvd a ha
  obtain ⟨c, hc, X₀, hX⟩ :=
    universal_predecessors_ge_rpow_four_fifths (T^[j] a) (Dense.iterate_T_pos ha j) hj
  refine ⟨c, hc, X₀, fun X hXX₀ => ?_⟩
  refine MeanCriterion.le_card_of_le_card_filter (hX X hXX₀) ?_
  intro n hnX ⟨hn0, k, hk⟩
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨hnX, hn0, k, j, hk⟩

/-! ## §3. Unconditional Subpolynomial-Failure Equivalences & `MeanCriterion` Corollaries -/

/-- If `Collatz.Conjecture` is false, there exists a positive counterexample `a` not divisible by `3`. -/
theorem exists_counterexample_not_three_dvd (hnot : ¬ Collatz.Conjecture) :
    ∃ a : ℕ, 0 < a ∧ ¬ 3 ∣ a ∧ ¬ Collatz.ReachesOne a := by
  by_contra hno
  apply hnot
  intro n hn
  by_contra hnr
  obtain ⟨j, hj⟩ := Dense.exists_iterate_not_three_dvd n hn
  have hapos : 0 < T^[j] n := Dense.iterate_T_pos hn j
  have hanot : ¬ Collatz.ReachesOne (T^[j] n) := by
    rintro ⟨k, hk⟩
    exact hnr ⟨k + j, by rw [Function.iterate_add_apply]; exact hk⟩
  exact hno ⟨T^[j] n, hapos, hj, hanot⟩

/-- **Unconditional `X ^ (4 / 5)` Lower Bound on Collatz Counterexamples.**
If `Collatz.Conjecture` is false, at least `c · X ^ (4 / 5)` positive integers `n < X` fail to
reach `1` for all `X ≥ X₀` (with **zero** unproved density hypotheses). -/
theorem exists_counterexample_predecessors_ge_rpow_four_fifths :
    ¬ Collatz.Conjecture →
      ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
        c * (X : ℝ) ^ (4 / 5 : ℝ) ≤
          (((Finset.range X).filter fun n => 0 < n ∧ ¬ Collatz.ReachesOne n).card : ℝ) := by
  intro hnot
  obtain ⟨a, ha, h3, hanot⟩ := exists_counterexample_not_three_dvd hnot
  obtain ⟨c, hc, X₀, hX⟩ := universal_predecessors_ge_rpow_four_fifths a ha h3
  refine ⟨c, hc, X₀, fun X hXX₀ => ?_⟩
  refine MeanCriterion.le_card_of_le_card_filter (hX X hXX₀) ?_
  intro n hnX ⟨hn0, hreach_a⟩
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨hnX, hn0, Dense.not_reachesOne_of_reaches hanot hreach_a⟩

/-- **Unconditional Subpolynomial-Failure Equivalence for `Collatz.Conjecture`.**
The Collatz conjecture holds if and only if along an unbounded sequence of thresholds `X`, fewer
than `ε · X ^ (4 / 5)` positive integers `n < X` fail to reach `1`. -/
theorem conjecture_iff_subpolynomial_failures :
    Collatz.Conjecture ↔
      ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ X ≥ N,
        (((Finset.range X).filter fun n => 0 < n ∧ ¬ Collatz.ReachesOne n).card : ℝ) <
          ε * (X : ℝ) ^ (4 / 5 : ℝ) := by
  constructor
  · intro hconj ε hε N
    refine ⟨max N 1, le_max_left N 1, ?_⟩
    have hX1 : 1 ≤ max N 1 := le_max_right N 1
    have hempty :
        ((Finset.range (max N 1)).filter fun n => 0 < n ∧ ¬ Collatz.ReachesOne n) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n _ ⟨hn0, hnr⟩
      exact hnr (hconj n hn0)
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    have hXr : (0 : ℝ) < (max N 1 : ℕ) := by exact_mod_cast (by omega : 0 < max N 1)
    exact mul_pos hε (Real.rpow_pos_of_pos hXr (4 / 5 : ℝ))
  · intro hsub
    by_contra hnot
    obtain ⟨c, hc, X₀, hX⟩ := exists_counterexample_predecessors_ge_rpow_four_fifths hnot
    obtain ⟨X, hXX₀, hlt⟩ := hsub c hc X₀
    have hle := hX X hXX₀
    linarith

/-- **Unconditional `ReachesOne` Lower-Bound Equivalence (Eliminating `PredecessorsPositiveLowerDensity`
from `Dense.conjecture_iff_arbitrarilyDense`).**
The Collatz conjecture holds if and only if for every `ε > 0` there are arbitrarily large `X` for
which at least `X - ε · X ^ (4 / 5)` positive integers `n < X` reach `1`. -/
theorem conjecture_iff_reachesOne_subpolynomial_deficit :
    Collatz.Conjecture ↔
      ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ X ≥ N,
        (X : ℝ) - ε * (X : ℝ) ^ (4 / 5 : ℝ) ≤
          (((Finset.range X).filter fun n => 0 < n ∧ Collatz.ReachesOne n).card : ℝ) := by
  constructor
  · intro hconj ε hε N
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    let M : ℕ := max N (K + 1)
    have hM1 : 1 ≤ M := le_trans (by omega : 1 ≤ K + 1) (le_max_right N (K + 1))
    have hNM : N ≤ M := le_max_left N (K + 1)
    have hKM : (1 / ε : ℝ) < (M : ℝ) := by
      have hlt : K < M := lt_of_lt_of_le (by omega : K < K + 1) (le_max_right N (K + 1))
      exact lt_trans hK (by exact_mod_cast hlt)
    let X : ℕ := M ^ 5
    have hMX : M ≤ X := by
      dsimp [X]
      calc
        M = M ^ 1 := (pow_one M).symm
        _ ≤ M ^ 5 := Nat.pow_le_pow_right hM1 (by norm_num)
    have hNX : N ≤ X := le_trans hNM hMX
    have hX1 : 1 ≤ X := le_trans hM1 hMX
    refine ⟨X, hNX, ?_⟩
    rw [Dense.card_filter_pos_reaches hconj hX1]
    have hcast : ((X - 1 : ℕ) : ℝ) = (X : ℝ) - 1 := by
      rw [Nat.cast_sub hX1]
      simp
    rw [hcast]
    have hMr1 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    have hMr0 : (0 : ℝ) ≤ M := by positivity
    have hXrpow : (X : ℝ) ^ (4 / 5 : ℝ) = (M : ℝ) ^ (4 : ℕ) := by
      have hXcast : (X : ℝ) = (M : ℝ) ^ ((5 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
        dsimp [X]
        push_cast
        rfl
      rw [hXcast, ← Real.rpow_mul hMr0]
      have hexp : ((5 : ℕ) : ℝ) * (4 / 5 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
    have hM_le_M4 : (M : ℝ) ≤ (M : ℝ) ^ (4 : ℕ) := by
      have hM2 : (M : ℝ) ≤ (M : ℝ) * (M : ℝ) := by nlinarith
      calc
        (M : ℝ) ≤ (M : ℝ) * (M : ℝ) := hM2
        _ ≤ ((M : ℝ) * (M : ℝ)) * ((M : ℝ) * (M : ℝ)) := by nlinarith
        _ = (M : ℝ) ^ (4 : ℕ) := by ring
    have h1_lt : 1 < ε * (X : ℝ) ^ (4 / 5 : ℝ) := by
      rw [hXrpow]
      have h2 := mul_lt_mul_of_pos_left (lt_of_lt_of_le hKM hM_le_M4) hε
      rwa [mul_one_div_cancel hε.ne'] at h2
    linarith
  · intro hdef
    by_contra hnot
    obtain ⟨c, hc, X₀, hX⟩ := exists_counterexample_predecessors_ge_rpow_four_fifths hnot
    obtain ⟨X, hXN, hXd⟩ := hdef (c / 2) (by positivity) (max X₀ 1)
    have hX0 : X₀ ≤ X := le_trans (le_max_left X₀ 1) hXN
    have hX1 : 1 ≤ X := le_trans (le_max_right X₀ 1) hXN
    have hsum := Dense.add_le_of_exclusive (hX X hX0) hXd (fun _ hp hq => hp.2 hq.2)
    have hXr : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have hrpow_pos : 0 < (X : ℝ) ^ (4 / 5 : ℝ) := Real.rpow_pos_of_pos hXr (4 / 5 : ℝ)
    nlinarith [mul_pos hc hrpow_pos]

/-! ### Sharpest Unconditional `MeanCriterion` Corollaries -/

/-- For every positive integer `x`, reaching `1` under `T` is equivalent to reaching `1` under the
shortcut map `T₁`. -/
lemma reachesOne_iff_exists_iterate_T₁_one {x : ℕ} (hx : 0 < x) :
    Collatz.ReachesOne x ↔ ∃ i : ℕ, T₁^[i] x = 1 := by
  constructor
  · rintro ⟨k, hk⟩
    revert x
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro x hx hk
      rcases k with _ | m
      · exact ⟨0, hk⟩
      · rcases Nat.mod_two_eq_zero_or_one x with h2 | h2
        · have hTx : T x = x / 2 := by simp [T, h2]
          have hT₁x : T₁ x = x / 2 := by simp [T₁, h2]
          have hk' : T^[m] (x / 2) = 1 := by
            rwa [Function.iterate_succ_apply, hTx] at hk
          obtain ⟨i, hi⟩ := ih m (Nat.lt_succ_self m) (by omega) hk'
          refine ⟨i + 1, ?_⟩
          rw [Function.iterate_succ_apply, hT₁x, hi]
        · have hTx : T x = 3 * x + 1 := by simp [T, h2]
          have hT₁x : T₁ x = (3 * x + 1) / 2 := by simp [T₁, h2]
          rcases m with _ | m'
          · rw [Function.iterate_one, hTx] at hk
            omega
          · have hTTx : T (3 * x + 1) = (3 * x + 1) / 2 := by
              unfold T
              rw [if_pos (by omega)]
            have hk'' : T^[m'] ((3 * x + 1) / 2) = 1 := by
              rw [Function.iterate_succ_apply, hTx, Function.iterate_succ_apply, hTTx] at hk
              exact hk
            obtain ⟨i, hi⟩ := ih m' (by omega) (by omega) hk''
            refine ⟨i + 1, ?_⟩
            rw [Function.iterate_succ_apply, hT₁x, hi]
  · rintro ⟨i, hi⟩
    obtain ⟨k, _, hk⟩ := Collatz.Cycles.exists_iterate_T_eq_iterate_T₁ i x
    exact ⟨k, hk.trans hi⟩

/-- `MeanCriterion.neverSet b` is the exact set of Collatz counterexamples `0 < x < 2 ^ b`. -/
lemma mem_neverSet_iff_not_reachesOne {b x : ℕ} :
    x ∈ MeanCriterion.neverSet b ↔ 0 < x ∧ x < 2 ^ b ∧ ¬ Collatz.ReachesOne x := by
  rw [MeanCriterion.mem_neverSet, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hx1, hxb⟩, hne⟩
    refine ⟨by omega, hxb, ?_⟩
    rw [reachesOne_iff_exists_iterate_T₁_one (by omega)]
    rintro ⟨i, hi⟩
    exact hne i hi
  · rintro ⟨hx0, hxb, hnr⟩
    refine ⟨⟨by omega, hxb⟩, fun i hi => hnr ?_⟩
    exact (reachesOne_iff_exists_iterate_T₁_one hx0).mpr ⟨i, hi⟩

lemma neverSet_eq_filter_not_reachesOne (b : ℕ) :
    MeanCriterion.neverSet b =
      ((Finset.range (2 ^ b)).filter fun n => 0 < n ∧ ¬ Collatz.ReachesOne n) := by
  ext x
  simp only [mem_neverSet_iff_not_reachesOne, Finset.mem_filter, Finset.mem_range]
  tauto

lemma neverSet_eq_empty_of_conjecture (hconj : Collatz.Conjecture) (b : ℕ) :
    MeanCriterion.neverSet b = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨hx0, _, hnr⟩ := mem_neverSet_iff_not_reachesOne.mp hx
  exact hnr (hconj x hx0)

/-- **Unconditional `(2 ^ b) ^ (4 / 5)` Lower Bound on `MeanCriterion.neverSet b`.** -/
theorem neverSet_card_ge_rpow_four_fifths :
    ¬ Collatz.Conjecture →
      ∃ c : ℝ, 0 < c ∧ ∃ B₀ : ℕ, ∀ b ≥ B₀,
        c * ((2 : ℝ) ^ b) ^ (4 / 5 : ℝ) ≤ ((MeanCriterion.neverSet b).card : ℝ) := by
  intro hnot
  obtain ⟨c, hc, X₀, hX⟩ := exists_counterexample_predecessors_ge_rpow_four_fifths hnot
  refine ⟨c, hc, X₀, fun b hb => ?_⟩
  have hX0 : X₀ ≤ 2 ^ b := le_trans hb (le_of_lt (@Nat.lt_two_pow_self b))
  have h1 := hX (2 ^ b) hX0
  rw [← neverSet_eq_filter_not_reachesOne b] at h1
  push_cast at h1
  exact h1

/-- Pointwise positive drift `(2 / 7) · b` of `MeanCriterion.signed x (10 * b)` on every start
`x ∈ MeanCriterion.neverSet b`, directly from `MeanCriterion.window_lower_never` with zero
record-test exceptions. -/
theorem signed_gt_of_mem_neverSet {b x : ℕ} (hx : x ∈ MeanCriterion.neverSet b) :
    (2 / 7 : ℝ) * (b : ℝ) < MeanCriterion.signed x (10 * b) := by
  obtain ⟨hx_ico, hne⟩ := MeanCriterion.mem_neverSet.mp hx
  obtain ⟨hx1, hxb⟩ := Finset.mem_Ico.mp hx_ico
  have hw := MeanCriterion.window_lower_never (by omega : 0 < x) hxb (10 * b) (fun i _ => hne i)
  have hwR : (4 * (10 * b) : ℝ) < 7 * (Collatz.Cycles.oddCount x (10 * b) : ℝ) + 4 * (b : ℝ) := by
    exact_mod_cast hw
  unfold MeanCriterion.signed
  push_cast
  linarith

/-- Pointwise summation lower bound for `MeanCriterion.signed · (10 * b)` over `neverSet b`. -/
theorem signedSum_neverSet_ge_card (b : ℕ) :
    (2 / 7 : ℝ) * (b : ℝ) * ((MeanCriterion.neverSet b).card : ℝ) ≤
      ∑ x ∈ MeanCriterion.neverSet b, MeanCriterion.signed x (10 * b) := by
  calc
    (2 / 7 : ℝ) * (b : ℝ) * ((MeanCriterion.neverSet b).card : ℝ)
      = ∑ _x ∈ MeanCriterion.neverSet b, (2 / 7 : ℝ) * (b : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ MeanCriterion.neverSet b, MeanCriterion.signed x (10 * b) :=
          Finset.sum_le_sum fun _ hx => (signed_gt_of_mem_neverSet hx).le

/-- **Unconditional `b · (2 ^ b) ^ (4 / 5)` Signed-Drift Lower Bound on `MeanCriterion.neverSet b`.**
If `Collatz.Conjecture` is false, the signed odd-count sum over `MeanCriterion.neverSet b` at
horizon `10 * b` grows at least as `c · b · (2 ^ b) ^ (4 / 5)` for all `b ≥ B₀`. -/
theorem signedSum_neverSet_ge_rpow_four_fifths :
    ¬ Collatz.Conjecture →
      ∃ c : ℝ, 0 < c ∧ ∃ B₀ : ℕ, ∀ b ≥ B₀,
        c * (b : ℝ) * ((2 : ℝ) ^ b) ^ (4 / 5 : ℝ) ≤
          ∑ x ∈ MeanCriterion.neverSet b, MeanCriterion.signed x (10 * b) := by
  intro hnot
  obtain ⟨c₀, hc₀, B₀, hB⟩ := neverSet_card_ge_rpow_four_fifths hnot
  refine ⟨(2 / 7 : ℝ) * c₀, by positivity, B₀, fun b hb => ?_⟩
  have hcard := hB b hb
  have hb0 : (0 : ℝ) ≤ (2 / 7 : ℝ) * (b : ℝ) := by positivity
  calc
    (2 / 7 : ℝ) * c₀ * (b : ℝ) * ((2 : ℝ) ^ b) ^ (4 / 5 : ℝ)
      = ((2 / 7 : ℝ) * (b : ℝ)) * (c₀ * ((2 : ℝ) ^ b) ^ (4 / 5 : ℝ)) := by ring
    _ ≤ ((2 / 7 : ℝ) * (b : ℝ)) * ((MeanCriterion.neverSet b).card : ℝ) :=
          mul_le_mul_of_nonneg_left hcard hb0
    _ ≤ ∑ x ∈ MeanCriterion.neverSet b, MeanCriterion.signed x (10 * b) :=
          signedSum_neverSet_ge_card b

/-- **Unconditional `MeanCriterion` Signed-Sum Equivalence on `neverSet b`.**
Eliminating `PredecessorsPositiveLowerDensity`: `Collatz.Conjecture` holds if and only if along an
unbounded sequence of bit-widths `b`, the signed odd-count sum over `MeanCriterion.neverSet b` at
date `10 * b` is `< ε · b · (2 ^ b) ^ (4 / 5)`. -/
theorem conjecture_iff_signedSum_neverSet_subpolynomial :
    Collatz.Conjecture ↔
      ∀ ε : ℝ, 0 < ε → ∀ B : ℕ, ∃ b ≥ B,
        (∑ x ∈ MeanCriterion.neverSet b, MeanCriterion.signed x (10 * b)) <
          ε * (b : ℝ) * ((2 : ℝ) ^ b) ^ (4 / 5 : ℝ) := by
  constructor
  · intro hconj ε hε B
    refine ⟨max B 1, le_max_left B 1, ?_⟩
    rw [neverSet_eq_empty_of_conjecture hconj (max B 1), Finset.sum_empty]
    have hb_pos : (0 : ℝ) < (max B 1 : ℕ) := by exact_mod_cast (by omega : 0 < max B 1)
    have h2b_pos : (0 : ℝ) < ((2 : ℝ) ^ max B 1) ^ (4 / 5 : ℝ) :=
      Real.rpow_pos_of_pos (by positivity) (4 / 5 : ℝ)
    exact mul_pos (mul_pos hε hb_pos) h2b_pos
  · intro hsub
    by_contra hnot
    obtain ⟨c, hc, B₀, hB⟩ := signedSum_neverSet_ge_rpow_four_fifths hnot
    obtain ⟨b, hbB₀, hlt⟩ := hsub c hc B₀
    have hle := hB b hbB₀
    linarith

/-- The convergent starts `1 ≤ x < 2 ^ b` in the `MeanCriterion` dyadic box. -/
noncomputable def convSet (b : ℕ) : Finset ℕ :=
  (Finset.Ico 1 (2 ^ b)) \ MeanCriterion.neverSet b

/-- Exact partition of `MeanCriterion.signedSum b t` into convergent starts (`convSet b`) and
non-convergent starts (`MeanCriterion.neverSet b`). -/
lemma signedSum_eq_convSet_add_neverSet (b t : ℕ) :
    MeanCriterion.signedSum b t =
      (∑ x ∈ convSet b, MeanCriterion.signed x t) +
        (∑ x ∈ MeanCriterion.neverSet b, MeanCriterion.signed x t) := by
  unfold MeanCriterion.signedSum convSet
  have hsub : MeanCriterion.neverSet b ⊆ Finset.Ico 1 (2 ^ b) :=
    fun _ hx => (MeanCriterion.mem_neverSet.mp hx).1
  rw [← Finset.sum_sdiff hsub]

/-- **Unconditional Box Signed-Sum Equivalence (`MeanCriterion.signedSum`).**
`Collatz.Conjecture` holds if and only if for every `ε > 0` there are arbitrarily large widths `b`
with `MeanCriterion.signedSum b (10 * b) - ∑_{x ∈ convSet b} signed x (10 * b) < ε · b · (2 ^ b) ^ (4 / 5)`. -/
theorem conjecture_iff_signedSum_sub_convSet_subpolynomial :
    Collatz.Conjecture ↔
      ∀ ε : ℝ, 0 < ε → ∀ B : ℕ, ∃ b ≥ B,
        MeanCriterion.signedSum b (10 * b) -
          (∑ x ∈ convSet b, MeanCriterion.signed x (10 * b)) <
            ε * (b : ℝ) * ((2 : ℝ) ^ b) ^ (4 / 5 : ℝ) := by
  have hrew : ∀ b : ℕ,
      MeanCriterion.signedSum b (10 * b) -
        (∑ x ∈ convSet b, MeanCriterion.signed x (10 * b)) =
          ∑ x ∈ MeanCriterion.neverSet b, MeanCriterion.signed x (10 * b) := by
    intro b
    rw [signedSum_eq_convSet_add_neverSet b (10 * b)]
    ring
  simp_rw [hrew]
  exact conjecture_iff_signedSum_neverSet_subpolynomial

/-! ## §4. Unconditional Universal Krasikov–Lagarias (`X ^ 0.841` & Claim `C04` `X ^ 0.84`) Predecessor Growth & Subpolynomial-Failure Equivalences -/

/-- Acyclic multi-mode top-down expansion step: `∀ m > 0, T^[m] u₀ ≠ u₀` suffices in place of
`ReachesOne u₀` to rule out backward-tree collisions across unequal depths. -/
lemma modeExpansionInv_step_acyclic {c : ModeCertParams} {nextMode : ℕ → ℕ → Option ℕ}
    {getW : ℕ → ℕ → ℕ} (hc : ValidModeCert c nextMode getW)
    {u₀ b_root X : ℕ} {ModeOK : ℕ → ℕ → Prop}
    (hu₀_acyclic : ∀ m : ℕ, 0 < m → T^[m] u₀ ≠ u₀)
    (hStepOK : ∀ v b j b' u, ModeOK b v → 5 ≤ v → v % 2 = 1 →
      c.jmin ≤ j → j ≤ c.J → nextMode b j = some b' →
      3 * u + 1 = 2 ^ j * v → T^[j + 1] u = v → ModeOK b' u)
    {F E : Finset ℕ} {mode : ℕ → ℕ}
    (hInv : ModeExpansionInv c getW u₀ b_root X ModeOK F E mode)
    {v₀ : ℕ} (hv₀F : v₀ ∈ F) (hv₀_bound : 2 ^ c.J * v₀ ≤ 3 * X) :
    ∃ mode' : ℕ → ℕ,
      ModeExpansionInv c getW u₀ b_root X ModeOK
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
      u < X ∧ 5 ≤ u ∧ u % 2 = 1 ∧ u % 3 ≠ 0 ∧ (∃ k, T^[k] u = u₀) ∧
        mode' u < c.B ∧ ModeOK (mode' u) u ∧ u ≠ u₀ ∧ u ∉ F ∪ E := by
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
    have hu_reach_u₀ : T^[kv₀ + (j + 1)] (childVal j v₀) = u₀ := by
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
    have hu_ne_u₀ : childVal j v₀ ≠ u₀ := by
      intro h_eq
      rw [h_eq] at hu_reach_u₀
      exact hu₀_acyclic (kv₀ + (j + 1)) (by omega) hu_reach_u₀
    have hu_not_FE : childVal j v₀ ∉ F ∪ E := by
      intro hmem
      obtain ⟨v₁, hv₁E, hu_v₁⟩ := hInv.parent _ hmem hu_ne_u₀
      have hv₁_props := hInv.valid v₁ (mem_union_right F hv₁E)
      have hv_eq := unique_parent_of_validChildren hc.hjmin hc.hJ hv₀5 hv₀_odd
        hv₁_props.2.1 hv₁_props.2.2.1 hu_vc hu_v₁
      exact hv₀_not_E (hv_eq ▸ hv₁E)
    rw [hmode'_u]
    exact ⟨huX, hu5, hu_odd, hu3, ⟨kv₀ + (j + 1), hu_reach_u₀⟩, hb'_lt, hu_ok, hu_ne_u₀, hu_not_FE⟩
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
  have hu₀_not_C : u₀ ∉ C := fun hu₀C => (hC_props u₀ hu₀C).2.2.2.2.2.2.2.1 rfl
  have hroot_mode' : mode' u₀ = b_root := by
    dsimp [mode']
    rw [if_neg hu₀_not_C, hInv.root_mode]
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

/-- Fuel-bounded multi-mode frontier expansion from an acyclic odd root `u₀`. -/
lemma exists_terminal_mode_frontier_acyclic {c : ModeCertParams} {nextMode : ℕ → ℕ → Option ℕ}
    {getW : ℕ → ℕ → ℕ} (hc : ValidModeCert c nextMode getW)
    {u₀ b_root X : ℕ} {ModeOK : ℕ → ℕ → Prop}
    (hu₀_acyclic : ∀ m : ℕ, 0 < m → T^[m] u₀ ≠ u₀)
    (hStepOK : ∀ v b j b' u, ModeOK b v → 5 ≤ v → v % 2 = 1 →
      c.jmin ≤ j → j ≤ c.J → nextMode b j = some b' →
      3 * u + 1 = 2 ^ j * v → T^[j + 1] u = v → ModeOK b' u) :
    ∀ (fuel : ℕ) (F E : Finset ℕ) (mode : ℕ → ℕ),
      ModeExpansionInv c getW u₀ b_root X ModeOK F E mode →
      X - E.card ≤ fuel →
      ∃ (F' E' : Finset ℕ) (mode' : ℕ → ℕ),
        ModeExpansionInv c getW u₀ b_root X ModeOK F' E' mode' ∧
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
        modeExpansionInv_step_acyclic hc hu₀_acyclic hStepOK hInv hv₀F hv₀_le
      have hfuel' : X - (insert v₀ E).card ≤ fuel := by
        rw [Finset.card_insert_of_notMem hv₀_not_E]
        omega
      exact ih _ _ mode' hInv' hfuel'
    · have hex' : ∀ v ∈ F, 3 * X < 2 ^ c.J * v := by
        intro v hvF
        by_contra hle
        exact hex ⟨v, hvF, by omega⟩
      exact ⟨F, E, mode, hInv, hex'⟩

/-- **Acyclic Multi-Mode Master Certificate Lower Bound Theorem.**
Any valid multi-mode minimax certificate `(c, nextMode, getW)` applied to an **acyclic** odd
integer `u₀ ≥ 5` with `u₀ % 3 ≠ 0` guarantees `modeCertConst > 0` and at least
`modeCertConst · X ^ (c.p / c.q)` positive predecessors `n < X` of `u₀` satisfying `ModeOK b n`
for some mode `b < c.B` for every `X > u₀` (without assuming `ReachesOne u₀`). -/
theorem card_filter_ge_modeCertConst_acyclic {c : ModeCertParams} {nextMode : ℕ → ℕ → Option ℕ}
    {getW : ℕ → ℕ → ℕ} (hc : ValidModeCert c nextMode getW) (u₀ b_root : ℕ)
    (hu₀5 : 5 ≤ u₀) (hu₀_odd : u₀ % 2 = 1) (hu₀_mod3 : u₀ % 3 ≠ 0)
    (hu₀_acyclic : ∀ m : ℕ, 0 < m → T^[m] u₀ ≠ u₀)
    (hb_root : b_root < c.B) (ModeOK : ℕ → ℕ → Prop) (hu₀_ok : ModeOK b_root u₀)
    (hStepOK : ∀ v b j b' u, ModeOK b v → 5 ≤ v → v % 2 = 1 →
      c.jmin ≤ j → j ≤ c.J → nextMode b j = some b' →
      3 * u + 1 = 2 ^ j * v → T^[j + 1] u = v → ModeOK b' u) :
    0 < modeCertConst c getW b_root u₀ ∧ ∀ X : ℕ, u₀ < X →
      modeCertConst c getW b_root u₀ * (X : ℝ) ^ ((c.p : ℝ) / (c.q : ℝ)) ≤
        (((Finset.range X).filter
          (fun n => 0 < n ∧ (∃ k, T^[k] n = u₀) ∧ ∃ b < c.B, ModeOK b n)).card : ℝ) := by
  let α : ℝ := (c.p : ℝ) / (c.q : ℝ)
  have hα : 0 ≤ α := by positivity
  have hu₀_rem_lt : u₀ % 3 ^ c.k < 3 ^ c.k := Nat.mod_lt u₀ (pow_pos (by norm_num) c.k)
  have hu₀_rem3 : (u₀ % 3 ^ c.k) % 3 ≠ 0 := by
    rw [mod_three_pow_mod_three hc.hk]
    exact hu₀_mod3
  have hwu₀_pos : 0 < getW b_root (u₀ % 3 ^ c.k) :=
    (hc.hw_bounds b_root hb_root _ hu₀_rem_lt hu₀_rem3).1
  have hwu₀R_pos : (0 : ℝ) < getW b_root (u₀ % 3 ^ c.k) := by exact_mod_cast hwu₀_pos
  have hu₀R_pos : (0 : ℝ) < u₀ := by exact_mod_cast (by omega : 0 < u₀)
  have hwmaxR_pos : (0 : ℝ) < c.wmax := by exact_mod_cast hc.hwmax_pos
  let B_ub : ℝ := (c.wmax : ℝ) * (((2 : ℝ) ^ c.J) / 3) ^ α
  have hB_pos : 0 < B_ub :=
    mul_pos hwmaxR_pos (Real.rpow_pos_of_pos (by positivity) α)
  have hc₀_pos : 0 < modeCertConst c getW b_root u₀ := by
    unfold modeCertConst
    exact div_pos hwu₀R_pos (mul_pos (Real.rpow_pos_of_pos hu₀R_pos α) hB_pos)
  refine ⟨hc₀_pos, fun X hu₀X => ?_⟩
  have hInit := modeExpansionInv_init c getW hu₀X hu₀5 hu₀_odd hu₀_mod3 hb_root hu₀_ok
  obtain ⟨F, E, mode, hInv, hTerm⟩ :=
    exists_terminal_mode_frontier_acyclic hc hu₀_acyclic hStepOK X {u₀} ∅
      (fun _ => b_root) hInit (by simp)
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
      (getW b_root (u₀ % 3 ^ c.k) : ℝ) * ((X : ℝ) ^ α / (u₀ : ℝ) ^ α) =
        (getW b_root (u₀ % 3 ^ c.k) : ℝ) * ((X : ℝ) / (u₀ : ℝ)) ^ α := by
    rw [Real.div_rpow (by positivity) (by positivity) α]
  have hchain :
      (getW b_root (u₀ % 3 ^ c.k) : ℝ) * ((X : ℝ) ^ α / (u₀ : ℝ) ^ α) ≤ (F.card : ℝ) * B_ub :=
    le_trans (le_of_eq hpot_init) (le_trans hInv.pot_ge hpot_upper)
  have hF_le_filter :
      F ⊆ (Finset.range X).filter
        (fun n => 0 < n ∧ (∃ k, T^[k] n = u₀) ∧ ∃ b < c.B, ModeOK b n) := by
    intro w hwF
    obtain ⟨hwX, hw5, _, _, hw_reach, hmw_lt, hw_ok⟩ := hInv.valid w (mem_union_left E hwF)
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hwX, by omega, hw_reach, ⟨mode w, hmw_lt, hw_ok⟩⟩
  have hcard_le : (F.card : ℝ) ≤
      (((Finset.range X).filter
        (fun n => 0 < n ∧ (∃ k, T^[k] n = u₀) ∧ ∃ b < c.B, ModeOK b n)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hF_le_filter
  have hc₀_le_F : modeCertConst c getW b_root u₀ * (X : ℝ) ^ α ≤ (F.card : ℝ) := by
    unfold modeCertConst
    change ((getW b_root (u₀ % 3 ^ c.k) : ℝ) / ((u₀ : ℝ) ^ α * B_ub)) * (X : ℝ) ^ α ≤ (F.card : ℝ)
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos hu₀R_pos α) hB_pos)]
    have hrew :
        (getW b_root (u₀ % 3 ^ c.k) : ℝ) * (X : ℝ) ^ α =
          ((getW b_root (u₀ % 3 ^ c.k) : ℝ) * ((X : ℝ) ^ α / (u₀ : ℝ) ^ α)) * (u₀ : ℝ) ^ α := by
      have hu₀α_ne : (u₀ : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hu₀R_pos α).ne'
      field_simp
    rw [hrew]
    have hu₀α_nonneg : 0 ≤ (u₀ : ℝ) ^ α := (Real.rpow_pos_of_pos hu₀R_pos α).le
    calc
      ((getW b_root (u₀ % 3 ^ c.k) : ℝ) * ((X : ℝ) ^ α / (u₀ : ℝ) ^ α)) * (u₀ : ℝ) ^ α
        ≤ ((F.card : ℝ) * B_ub) * (u₀ : ℝ) ^ α :=
          mul_le_mul_of_nonneg_right hchain hu₀α_nonneg
      _ = (F.card : ℝ) * ((u₀ : ℝ) ^ α * B_ub) := by ring
  exact le_trans hc₀_le_F hcard_le

/-- **Generic Unconditional Universal Predecessor Growth from Any Multi-Mode Certificate.**
For **any** valid multi-mode certificate `ValidModeCert c nextMode getW` and **every** `a : ℕ` with
`0 < a` and `¬ 3 ∣ a` (with **no** `ReachesOne a` assumption), at least `c₀ · X ^ (c.p / c.q)`
positive integers `n < X` reach `a` under `T` for all `X ≥ X₀`. -/
theorem universal_predecessors_ge_of_modeCert {c : ModeCertParams}
    {nextMode : ℕ → ℕ → Option ℕ} {getW : ℕ → ℕ → ℕ}
    (hc : ValidModeCert c nextMode getW) (a : ℕ) (ha : 0 < a) (h3 : ¬ 3 ∣ a) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c₀ * (X : ℝ) ^ ((c.p : ℝ) / (c.q : ℝ)) ≤
        (((Finset.range X).filter fun n => 0 < n ∧ ∃ k : ℕ, T^[k] n = a).card : ℝ) := by
  obtain ⟨u, hu5, hu_odd, hu3, ⟨ku, _, hku⟩, hu_acyclic⟩ :=
    exists_acyclic_odd_predecessor a ha h3
  obtain ⟨hc₀, hbound⟩ :=
    card_filter_ge_modeCertConst_acyclic hc u 0 hu5 hu_odd hu3 hu_acyclic
      hc.hB (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
  refine ⟨modeCertConst c getW 0 u, hc₀, u + 1, fun X hX => ?_⟩
  have huX : u < X := by omega
  refine MeanCriterion.le_card_of_le_card_filter (hbound X huX) ?_
  intro n hnX ⟨hn0, ⟨k, hk⟩, _⟩
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨hnX, hn0, ku + k, ?_⟩
  rw [Function.iterate_add_apply, hk, hku]

/-- **Unconditional Universal `X ^ (841 / 1000) = X ^ 0.841` Predecessor Growth.**
For **every** positive integer `a` not divisible by `3` (whether or not `a` reaches `1`), there
exist `c > 0` and `X₀` such that at least `c · X ^ (841 / 1000)` positive integers `n < X` have a
Collatz trajectory passing through `a` for all `X ≥ X₀`. -/
theorem universal_predecessors_ge_rpow_841_1000 (a : ℕ) (ha : 0 < a) (h3 : ¬ 3 ∣ a) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c * (X : ℝ) ^ ((841 : ℝ) / 1000) ≤
        (((Finset.range X).filter fun n => 0 < n ∧ ∃ k : ℕ, T^[k] n = a).card : ℝ) := by
  obtain ⟨getW, hvalid⟩ := exists_validModeCert_841
  obtain ⟨c, hc, X₀, hX⟩ := universal_predecessors_ge_of_modeCert hvalid a ha h3
  refine ⟨c, hc, X₀, fun X hXX₀ => ?_⟩
  simpa [cert841Params] using hX X hXX₀

/-- **Unconditional Universal Krasikov–Lagarias Claim `C04` (`X ^ (21 / 25) = X ^ 0.84`) Predecessor Growth.**
For **every** positive integer `a` not divisible by `3` (whether or not `a` reaches `1`), there
exist `c > 0` and `X₀` such that at least `c · X ^ (21 / 25)` positive integers `n < X` have a
Collatz trajectory passing through `a` for all `X ≥ X₀`. -/
theorem universal_predecessors_ge_rpow_c04 (a : ℕ) (ha : 0 < a) (h3 : ¬ 3 ∣ a) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c * (X : ℝ) ^ ((21 : ℝ) / 25) ≤
        (((Finset.range X).filter fun n => 0 < n ∧ ∃ k : ℕ, T^[k] n = a).card : ℝ) := by
  obtain ⟨c, hc, X₀, hX⟩ := universal_predecessors_ge_rpow_841_1000 a ha h3
  refine ⟨c, hc, max X₀ 1, fun X hXmax => ?_⟩
  have hXX₀ : X₀ ≤ X := le_trans (le_max_left X₀ 1) hXmax
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by
    exact_mod_cast (le_trans (le_max_right X₀ 1) hXmax)
  have hexp : (X : ℝ) ^ ((21 : ℝ) / 25) ≤ (X : ℝ) ^ ((841 : ℝ) / 1000) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  exact le_trans (mul_le_mul_of_nonneg_left hexp hc.le) (hX X hXX₀)

/-- **Unconditional `X ^ (841 / 1000)` Coalescing Predecessor Growth for Every `a > 0` (Including `3 ∣ a`).**
For **every** `a > 0` without exception, at least `c · X ^ (841 / 1000)` positive integers `n < X`
coalesce with the forward orbit of `a` (`∃ k j, T^[k] n = T^[j] a`). -/
theorem universal_coalescing_predecessors_ge_rpow_841_1000 (a : ℕ) (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c * (X : ℝ) ^ ((841 : ℝ) / 1000) ≤
        (((Finset.range X).filter fun n => 0 < n ∧ ∃ k j : ℕ, T^[k] n = T^[j] a).card : ℝ) := by
  obtain ⟨j, hj⟩ := Dense.exists_iterate_not_three_dvd a ha
  obtain ⟨c, hc, X₀, hX⟩ :=
    universal_predecessors_ge_rpow_841_1000 (T^[j] a) (Dense.iterate_T_pos ha j) hj
  refine ⟨c, hc, X₀, fun X hXX₀ => ?_⟩
  refine MeanCriterion.le_card_of_le_card_filter (hX X hXX₀) ?_
  intro n hnX ⟨hn0, k, hk⟩
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨hnX, hn0, k, j, hk⟩

/-- **Unconditional Claim `C04` (`X ^ (21 / 25) = X ^ 0.84`) Coalescing Predecessor Growth for Every `a > 0`.**
For **every** `a > 0` (including multiples of `3`), at least `c · X ^ (21 / 25)` positive integers
`n < X` coalesce with the forward orbit of `a` (`∃ k j, T^[k] n = T^[j] a`). -/
theorem universal_coalescing_predecessors_ge_rpow_c04 (a : ℕ) (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c * (X : ℝ) ^ ((21 : ℝ) / 25) ≤
        (((Finset.range X).filter fun n => 0 < n ∧ ∃ k j : ℕ, T^[k] n = T^[j] a).card : ℝ) := by
  obtain ⟨j, hj⟩ := Dense.exists_iterate_not_three_dvd a ha
  obtain ⟨c, hc, X₀, hX⟩ :=
    universal_predecessors_ge_rpow_c04 (T^[j] a) (Dense.iterate_T_pos ha j) hj
  refine ⟨c, hc, X₀, fun X hXX₀ => ?_⟩
  refine MeanCriterion.le_card_of_le_card_filter (hX X hXX₀) ?_
  intro n hnX ⟨hn0, k, hk⟩
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨hnX, hn0, k, j, hk⟩

/-- **Unconditional `X ^ (841 / 1000)` Lower Bound on Collatz Counterexamples.**
If `Collatz.Conjecture` is false, at least `c · X ^ (841 / 1000)` positive integers `n < X` fail to
reach `1` for all `X ≥ X₀` (with zero unproved density hypotheses). -/
theorem exists_counterexample_predecessors_ge_rpow_841_1000 :
    ¬ Collatz.Conjecture →
      ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
        c * (X : ℝ) ^ ((841 : ℝ) / 1000) ≤
          (((Finset.range X).filter fun n => 0 < n ∧ ¬ Collatz.ReachesOne n).card : ℝ) := by
  intro hnot
  obtain ⟨a, ha, h3, hanot⟩ := exists_counterexample_not_three_dvd hnot
  obtain ⟨c, hc, X₀, hX⟩ := universal_predecessors_ge_rpow_841_1000 a ha h3
  refine ⟨c, hc, X₀, fun X hXX₀ => ?_⟩
  refine MeanCriterion.le_card_of_le_card_filter (hX X hXX₀) ?_
  intro n hnX ⟨hn0, hreach_a⟩
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨hnX, hn0, Dense.not_reachesOne_of_reaches hanot hreach_a⟩

/-- **Unconditional Claim `C04` (`X ^ (21 / 25) = X ^ 0.84`) Lower Bound on Collatz Counterexamples.**
If `Collatz.Conjecture` is false, at least `c · X ^ (21 / 25)` positive integers `n < X` fail to
reach `1` for all `X ≥ X₀`. -/
theorem exists_counterexample_predecessors_ge_rpow_c04 :
    ¬ Collatz.Conjecture →
      ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
        c * (X : ℝ) ^ ((21 : ℝ) / 25) ≤
          (((Finset.range X).filter fun n => 0 < n ∧ ¬ Collatz.ReachesOne n).card : ℝ) := by
  intro hnot
  obtain ⟨a, ha, h3, hanot⟩ := exists_counterexample_not_three_dvd hnot
  obtain ⟨c, hc, X₀, hX⟩ := universal_predecessors_ge_rpow_c04 a ha h3
  refine ⟨c, hc, X₀, fun X hXX₀ => ?_⟩
  refine MeanCriterion.le_card_of_le_card_filter (hX X hXX₀) ?_
  intro n hnX ⟨hn0, hreach_a⟩
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨hnX, hn0, Dense.not_reachesOne_of_reaches hanot hreach_a⟩

/-- **Unconditional `X ^ (841 / 1000)` Subpolynomial-Failure Equivalence for `Collatz.Conjecture`.**
The Collatz conjecture holds if and only if along an unbounded sequence of thresholds `X`, fewer
than `ε · X ^ (841 / 1000)` positive integers `n < X` fail to reach `1`. -/
theorem conjecture_iff_subpolynomial_failures_841_1000 :
    Collatz.Conjecture ↔
      ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ X ≥ N,
        (((Finset.range X).filter fun n => 0 < n ∧ ¬ Collatz.ReachesOne n).card : ℝ) <
          ε * (X : ℝ) ^ ((841 : ℝ) / 1000) := by
  constructor
  · intro hconj ε hε N
    refine ⟨max N 1, le_max_left N 1, ?_⟩
    have hempty :
        ((Finset.range (max N 1)).filter fun n => 0 < n ∧ ¬ Collatz.ReachesOne n) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n _ ⟨hn0, hnr⟩
      exact hnr (hconj n hn0)
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    have hXr : (0 : ℝ) < (max N 1 : ℕ) := by exact_mod_cast (by omega : 0 < max N 1)
    exact mul_pos hε (Real.rpow_pos_of_pos hXr ((841 : ℝ) / 1000))
  · intro hsub
    by_contra hnot
    obtain ⟨c, hc, X₀, hX⟩ := exists_counterexample_predecessors_ge_rpow_841_1000 hnot
    obtain ⟨X, hXX₀, hlt⟩ := hsub c hc X₀
    have hle := hX X hXX₀
    linarith

/-- **Unconditional Krasikov–Lagarias Claim `C04` (`X ^ (21 / 25) = X ^ 0.84`) Subpolynomial-Failure Equivalence.**
The Collatz conjecture holds if and only if along an unbounded sequence of thresholds `X`, fewer
than `ε · X ^ (21 / 25)` positive integers `n < X` fail to reach `1`. -/
theorem conjecture_iff_subpolynomial_failures_c04 :
    Collatz.Conjecture ↔
      ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ X ≥ N,
        (((Finset.range X).filter fun n => 0 < n ∧ ¬ Collatz.ReachesOne n).card : ℝ) <
          ε * (X : ℝ) ^ ((21 : ℝ) / 25) := by
  constructor
  · intro hconj ε hε N
    refine ⟨max N 1, le_max_left N 1, ?_⟩
    have hempty :
        ((Finset.range (max N 1)).filter fun n => 0 < n ∧ ¬ Collatz.ReachesOne n) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n _ ⟨hn0, hnr⟩
      exact hnr (hconj n hn0)
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    have hXr : (0 : ℝ) < (max N 1 : ℕ) := by exact_mod_cast (by omega : 0 < max N 1)
    exact mul_pos hε (Real.rpow_pos_of_pos hXr ((21 : ℝ) / 25))
  · intro hsub
    by_contra hnot
    obtain ⟨c, hc, X₀, hX⟩ := exists_counterexample_predecessors_ge_rpow_c04 hnot
    obtain ⟨X, hXX₀, hlt⟩ := hsub c hc X₀
    have hle := hX X hXX₀
    linarith

/-- Exact partition of positive integers `0 < n < X` (`1 ≤ X`) into non-convergent and convergent
Collatz starts. -/
lemma card_failures_add_card_reachesOne {X : ℕ} (hX1 : 1 ≤ X) :
    (((Finset.range X).filter fun n => 0 < n ∧ ¬ Collatz.ReachesOne n).card : ℝ) +
      (((Finset.range X).filter fun n => 0 < n ∧ Collatz.ReachesOne n).card : ℝ) =
        (X - 1 : ℝ) := by
  have hf1 :
      ((Finset.range X).filter fun n => 0 < n ∧ ¬ Collatz.ReachesOne n) =
        ((Finset.range X).erase 0).filter (fun n => ¬ Collatz.ReachesOne n) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    exact ⟨fun ⟨hX, h0, hr⟩ => ⟨⟨by omega, hX⟩, hr⟩,
      fun ⟨⟨h0, hX⟩, hr⟩ => ⟨hX, by omega, hr⟩⟩
  have hf2 :
      ((Finset.range X).filter fun n => 0 < n ∧ Collatz.ReachesOne n) =
        ((Finset.range X).erase 0).filter (fun n => Collatz.ReachesOne n) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    exact ⟨fun ⟨hX, h0, hr⟩ => ⟨⟨by omega, hX⟩, hr⟩,
      fun ⟨⟨h0, hX⟩, hr⟩ => ⟨hX, by omega, hr⟩⟩
  have hsum :
      (((Finset.range X).filter fun n => 0 < n ∧ ¬ Collatz.ReachesOne n).card) +
        (((Finset.range X).filter fun n => 0 < n ∧ Collatz.ReachesOne n).card) = X - 1 := by
    rw [hf1, hf2, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have hcongr :
        (∑ x ∈ (Finset.range X).erase 0,
          ((if ¬ Collatz.ReachesOne x then 1 else 0) +
            (if Collatz.ReachesOne x then 1 else 0))) =
        ∑ _x ∈ (Finset.range X).erase 0, (1 : ℕ) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hr : Collatz.ReachesOne x <;> simp [hr]
    rw [hcongr]
    simp [Finset.card_erase_of_mem (Finset.mem_range.mpr hX1)]
  calc
    (((Finset.range X).filter fun n => 0 < n ∧ ¬ Collatz.ReachesOne n).card : ℝ) +
        (((Finset.range X).filter fun n => 0 < n ∧ Collatz.ReachesOne n).card : ℝ)
      = ((((Finset.range X).filter fun n => 0 < n ∧ ¬ Collatz.ReachesOne n).card +
          ((Finset.range X).filter fun n => 0 < n ∧ Collatz.ReachesOne n).card : ℕ) : ℝ) :=
        (Nat.cast_add _ _).symm
    _ = ((X - 1 : ℕ) : ℝ) := by rw [hsum]
    _ = (X - 1 : ℝ) := by rw [Nat.cast_sub hX1, Nat.cast_one]

/-- **Unconditional `X ^ (841 / 1000)` `ReachesOne` Deficit Equivalence.**
The Collatz conjecture holds if and only if for every `ε > 0` there are arbitrarily large `X` for
which more than `(X - 1) - ε · X ^ (841 / 1000)` positive integers `n < X` reach `1`. -/
theorem conjecture_iff_reachesOne_deficit_841_1000 :
    Collatz.Conjecture ↔
      ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ X ≥ N,
        (X - 1 : ℝ) - ε * (X : ℝ) ^ ((841 : ℝ) / 1000) <
          (((Finset.range X).filter fun n => 0 < n ∧ Collatz.ReachesOne n).card : ℝ) := by
  constructor
  · intro hconj ε hε N
    let X : ℕ := max N 1
    have hX1 : 1 ≤ X := le_max_right N 1
    refine ⟨X, le_max_left N 1, ?_⟩
    rw [Dense.card_filter_pos_reaches hconj hX1]
    have hcast : ((X - 1 : ℕ) : ℝ) = (X - 1 : ℝ) := by
      rw [Nat.cast_sub hX1, Nat.cast_one]
    rw [hcast]
    have hXr : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hrpow : 0 < ε * (X : ℝ) ^ ((841 : ℝ) / 1000) :=
      mul_pos hε (Real.rpow_pos_of_pos hXr ((841 : ℝ) / 1000))
    linarith
  · intro hdef
    by_contra hnot
    obtain ⟨c, hc, X₀, hX⟩ := exists_counterexample_predecessors_ge_rpow_841_1000 hnot
    obtain ⟨X, hXN, hlt⟩ := hdef c hc (max X₀ 1)
    have hX0 : X₀ ≤ X := le_trans (le_max_left X₀ 1) hXN
    have hX1 : 1 ≤ X := le_trans (le_max_right X₀ 1) hXN
    have hle := hX X hX0
    have hpart := card_failures_add_card_reachesOne hX1
    linarith

/-- **Unconditional Claim `C04` (`X ^ (21 / 25) = X ^ 0.84`) `ReachesOne` Deficit Equivalence.**
The Collatz conjecture holds if and only if for every `ε > 0` there are arbitrarily large `X` for
which more than `(X - 1) - ε · X ^ (21 / 25)` positive integers `n < X` reach `1`. -/
theorem conjecture_iff_reachesOne_deficit_c04 :
    Collatz.Conjecture ↔
      ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ X ≥ N,
        (X - 1 : ℝ) - ε * (X : ℝ) ^ ((21 : ℝ) / 25) <
          (((Finset.range X).filter fun n => 0 < n ∧ Collatz.ReachesOne n).card : ℝ) := by
  constructor
  · intro hconj ε hε N
    let X : ℕ := max N 1
    have hX1 : 1 ≤ X := le_max_right N 1
    refine ⟨X, le_max_left N 1, ?_⟩
    rw [Dense.card_filter_pos_reaches hconj hX1]
    have hcast : ((X - 1 : ℕ) : ℝ) = (X - 1 : ℝ) := by
      rw [Nat.cast_sub hX1, Nat.cast_one]
    rw [hcast]
    have hXr : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hrpow : 0 < ε * (X : ℝ) ^ ((21 : ℝ) / 25) :=
      mul_pos hε (Real.rpow_pos_of_pos hXr ((21 : ℝ) / 25))
    linarith
  · intro hdef
    by_contra hnot
    obtain ⟨c, hc, X₀, hX⟩ := exists_counterexample_predecessors_ge_rpow_c04 hnot
    obtain ⟨X, hXN, hlt⟩ := hdef c hc (max X₀ 1)
    have hX0 : X₀ ≤ X := le_trans (le_max_left X₀ 1) hXN
    have hX1 : 1 ≤ X := le_trans (le_max_right X₀ 1) hXN
    have hle := hX X hX0
    have hpart := card_failures_add_card_reachesOne hX1
    linarith

lemma two_pow_rpow_eq (p q : ℝ) (b : ℕ) :
    ((2 : ℝ) ^ b) ^ (p / q) = (2 : ℝ) ^ (p * b / q) := by
  rw [← Real.rpow_natCast (2 : ℝ) b, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

/-- **Unconditional `2 ^ (841 * b / 1000)` Lower Bound on `MeanCriterion.neverSet b`.** -/
theorem neverSet_card_ge_rpow_841_1000 :
    ¬ Collatz.Conjecture →
      ∃ c : ℝ, 0 < c ∧ ∃ B₀ : ℕ, ∀ b ≥ B₀,
        c * (2 : ℝ) ^ ((841 : ℝ) * b / 1000) ≤ ((MeanCriterion.neverSet b).card : ℝ) := by
  intro hnot
  obtain ⟨c, hc, X₀, hX⟩ := exists_counterexample_predecessors_ge_rpow_841_1000 hnot
  refine ⟨c, hc, X₀, fun b hb => ?_⟩
  have hX0 : X₀ ≤ 2 ^ b := le_trans hb (le_of_lt (@Nat.lt_two_pow_self b))
  have h1 := hX (2 ^ b) hX0
  rw [← neverSet_eq_filter_not_reachesOne b] at h1
  push_cast at h1
  rwa [two_pow_rpow_eq 841 1000 b] at h1

/-- **Unconditional Claim `C04` (`2 ^ (21 * b / 25)`) Lower Bound on `MeanCriterion.neverSet b`.** -/
theorem neverSet_card_ge_rpow_c04 :
    ¬ Collatz.Conjecture →
      ∃ c : ℝ, 0 < c ∧ ∃ B₀ : ℕ, ∀ b ≥ B₀,
        c * (2 : ℝ) ^ ((21 : ℝ) * b / 25) ≤ ((MeanCriterion.neverSet b).card : ℝ) := by
  intro hnot
  obtain ⟨c, hc, X₀, hX⟩ := exists_counterexample_predecessors_ge_rpow_c04 hnot
  refine ⟨c, hc, X₀, fun b hb => ?_⟩
  have hX0 : X₀ ≤ 2 ^ b := le_trans hb (le_of_lt (@Nat.lt_two_pow_self b))
  have h1 := hX (2 ^ b) hX0
  rw [← neverSet_eq_filter_not_reachesOne b] at h1
  push_cast at h1
  rwa [two_pow_rpow_eq 21 25 b] at h1

/-- **Unconditional `b · 2 ^ (841 * b / 1000)` Signed-Drift Lower Bound on `MeanCriterion.neverSet b`.**
If `Collatz.Conjecture` is false, the signed odd-count sum over `MeanCriterion.neverSet b` at
horizon `10 * b` grows at least as `c · b · 2 ^ (841 * b / 1000)` for all `b ≥ B₀`. -/
theorem signedSum_neverSet_ge_rpow_841_1000 :
    ¬ Collatz.Conjecture →
      ∃ c : ℝ, 0 < c ∧ ∃ B₀ : ℕ, ∀ b ≥ B₀,
        c * (b : ℝ) * (2 : ℝ) ^ ((841 : ℝ) * b / 1000) ≤
          ∑ x ∈ MeanCriterion.neverSet b, MeanCriterion.signed x (10 * b) := by
  intro hnot
  obtain ⟨c₀, hc₀, B₀, hB⟩ := neverSet_card_ge_rpow_841_1000 hnot
  refine ⟨(2 / 7 : ℝ) * c₀, by positivity, B₀, fun b hb => ?_⟩
  have hcard := hB b hb
  have hb0 : (0 : ℝ) ≤ (2 / 7 : ℝ) * (b : ℝ) := by positivity
  calc
    (2 / 7 : ℝ) * c₀ * (b : ℝ) * (2 : ℝ) ^ ((841 : ℝ) * b / 1000)
      = ((2 / 7 : ℝ) * (b : ℝ)) * (c₀ * (2 : ℝ) ^ ((841 : ℝ) * b / 1000)) := by ring
    _ ≤ ((2 / 7 : ℝ) * (b : ℝ)) * ((MeanCriterion.neverSet b).card : ℝ) :=
          mul_le_mul_of_nonneg_left hcard hb0
    _ ≤ ∑ x ∈ MeanCriterion.neverSet b, MeanCriterion.signed x (10 * b) :=
          signedSum_neverSet_ge_card b

/-- **Unconditional Claim `C04` (`b · 2 ^ (21 * b / 25)`) Signed-Drift Lower Bound on `MeanCriterion.neverSet b`.** -/
theorem signedSum_neverSet_ge_rpow_c04 :
    ¬ Collatz.Conjecture →
      ∃ c : ℝ, 0 < c ∧ ∃ B₀ : ℕ, ∀ b ≥ B₀,
        c * (b : ℝ) * (2 : ℝ) ^ ((21 : ℝ) * b / 25) ≤
          ∑ x ∈ MeanCriterion.neverSet b, MeanCriterion.signed x (10 * b) := by
  intro hnot
  obtain ⟨c₀, hc₀, B₀, hB⟩ := neverSet_card_ge_rpow_c04 hnot
  refine ⟨(2 / 7 : ℝ) * c₀, by positivity, B₀, fun b hb => ?_⟩
  have hcard := hB b hb
  have hb0 : (0 : ℝ) ≤ (2 / 7 : ℝ) * (b : ℝ) := by positivity
  calc
    (2 / 7 : ℝ) * c₀ * (b : ℝ) * (2 : ℝ) ^ ((21 : ℝ) * b / 25)
      = ((2 / 7 : ℝ) * (b : ℝ)) * (c₀ * (2 : ℝ) ^ ((21 : ℝ) * b / 25)) := by ring
    _ ≤ ((2 / 7 : ℝ) * (b : ℝ)) * ((MeanCriterion.neverSet b).card : ℝ) :=
          mul_le_mul_of_nonneg_left hcard hb0
    _ ≤ ∑ x ∈ MeanCriterion.neverSet b, MeanCriterion.signed x (10 * b) :=
          signedSum_neverSet_ge_card b

/-- **Unconditional `2 ^ (841 * b / 1000)` `MeanCriterion` Signed-Sum Equivalence on `neverSet b`.**
`Collatz.Conjecture` holds if and only if along an unbounded sequence of bit-widths `b`, the signed
odd-count sum over `MeanCriterion.neverSet b` at date `10 * b` is `< ε · b · 2 ^ (841 * b / 1000)`. -/
theorem conjecture_iff_signedSum_neverSet_841_1000 :
    Collatz.Conjecture ↔
      ∀ ε : ℝ, 0 < ε → ∀ B : ℕ, ∃ b ≥ B,
        (∑ x ∈ MeanCriterion.neverSet b, MeanCriterion.signed x (10 * b)) <
          ε * (b : ℝ) * (2 : ℝ) ^ ((841 : ℝ) * b / 1000) := by
  constructor
  · intro hconj ε hε B
    refine ⟨max B 1, le_max_left B 1, ?_⟩
    rw [neverSet_eq_empty_of_conjecture hconj (max B 1), Finset.sum_empty]
    have hb_pos : (0 : ℝ) < (max B 1 : ℕ) := by exact_mod_cast (by omega : 0 < max B 1)
    have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ ((841 : ℝ) * (max B 1 : ℕ) / 1000) :=
      Real.rpow_pos_of_pos (by norm_num) _
    exact mul_pos (mul_pos hε hb_pos) h2b_pos
  · intro hsub
    by_contra hnot
    obtain ⟨c, hc, B₀, hB⟩ := signedSum_neverSet_ge_rpow_841_1000 hnot
    obtain ⟨b, hbB₀, hlt⟩ := hsub c hc B₀
    have hle := hB b hbB₀
    linarith

/-- **Unconditional Claim `C04` (`2 ^ (21 * b / 25)`) `MeanCriterion` Signed-Sum Equivalence on `neverSet b`.** -/
theorem conjecture_iff_signedSum_neverSet_c04 :
    Collatz.Conjecture ↔
      ∀ ε : ℝ, 0 < ε → ∀ B : ℕ, ∃ b ≥ B,
        (∑ x ∈ MeanCriterion.neverSet b, MeanCriterion.signed x (10 * b)) <
          ε * (b : ℝ) * (2 : ℝ) ^ ((21 : ℝ) * b / 25) := by
  constructor
  · intro hconj ε hε B
    refine ⟨max B 1, le_max_left B 1, ?_⟩
    rw [neverSet_eq_empty_of_conjecture hconj (max B 1), Finset.sum_empty]
    have hb_pos : (0 : ℝ) < (max B 1 : ℕ) := by exact_mod_cast (by omega : 0 < max B 1)
    have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ ((21 : ℝ) * (max B 1 : ℕ) / 25) :=
      Real.rpow_pos_of_pos (by norm_num) _
    exact mul_pos (mul_pos hε hb_pos) h2b_pos
  · intro hsub
    by_contra hnot
    obtain ⟨c, hc, B₀, hB⟩ := signedSum_neverSet_ge_rpow_c04 hnot
    obtain ⟨b, hbB₀, hlt⟩ := hsub c hc B₀
    have hle := hB b hbB₀
    linarith

/-- **Unconditional `2 ^ (841 * b / 1000)` Box Signed-Sum Equivalence (`MeanCriterion.signedSum`).**
`Collatz.Conjecture` holds if and only if for every `ε > 0` there are arbitrarily large widths `b`
with `MeanCriterion.signedSum b (10 * b) - ∑_{x ∈ convSet b} signed x (10 * b) < ε · b · 2 ^ (841 * b / 1000)`. -/
theorem conjecture_iff_signedSum_sub_convSet_841_1000 :
    Collatz.Conjecture ↔
      ∀ ε : ℝ, 0 < ε → ∀ B : ℕ, ∃ b ≥ B,
        MeanCriterion.signedSum b (10 * b) -
          (∑ x ∈ convSet b, MeanCriterion.signed x (10 * b)) <
            ε * (b : ℝ) * (2 : ℝ) ^ ((841 : ℝ) * b / 1000) := by
  have hrew : ∀ b : ℕ,
      MeanCriterion.signedSum b (10 * b) -
        (∑ x ∈ convSet b, MeanCriterion.signed x (10 * b)) =
          ∑ x ∈ MeanCriterion.neverSet b, MeanCriterion.signed x (10 * b) := by
    intro b
    rw [signedSum_eq_convSet_add_neverSet b (10 * b)]
    ring
  simp_rw [hrew]
  exact conjecture_iff_signedSum_neverSet_841_1000

/-- **Unconditional Claim `C04` (`2 ^ (21 * b / 25)`) Box Signed-Sum Equivalence (`MeanCriterion.signedSum`).** -/
theorem conjecture_iff_signedSum_sub_convSet_c04 :
    Collatz.Conjecture ↔
      ∀ ε : ℝ, 0 < ε → ∀ B : ℕ, ∃ b ≥ B,
        MeanCriterion.signedSum b (10 * b) -
          (∑ x ∈ convSet b, MeanCriterion.signed x (10 * b)) <
            ε * (b : ℝ) * (2 : ℝ) ^ ((21 : ℝ) * b / 25) := by
  have hrew : ∀ b : ℕ,
      MeanCriterion.signedSum b (10 * b) -
        (∑ x ∈ convSet b, MeanCriterion.signed x (10 * b)) =
          ∑ x ∈ MeanCriterion.neverSet b, MeanCriterion.signed x (10 * b) := by
    intro b
    rw [signedSum_eq_convSet_add_neverSet b (10 * b)]
    ring
  simp_rw [hrew]
  exact conjecture_iff_signedSum_neverSet_c04

end Collatz.UniversalPredecessors

#print axioms Collatz.UniversalPredecessors.seedPred_strictMono
#print axioms Collatz.UniversalPredecessors.eventually_acyclic_seedPred
#print axioms Collatz.UniversalPredecessors.exists_acyclic_odd_predecessor
#print axioms Collatz.UniversalPredecessors.card_filter_ge_certConst_acyclic
#print axioms Collatz.UniversalPredecessors.universal_predecessors_ge_of_cert
#print axioms Collatz.UniversalPredecessors.universal_predecessors_ge_rpow_four_fifths
#print axioms Collatz.UniversalPredecessors.universal_coalescing_predecessors_ge_rpow_four_fifths
#print axioms Collatz.UniversalPredecessors.exists_counterexample_not_three_dvd
#print axioms Collatz.UniversalPredecessors.exists_counterexample_predecessors_ge_rpow_four_fifths
#print axioms Collatz.UniversalPredecessors.conjecture_iff_subpolynomial_failures
#print axioms Collatz.UniversalPredecessors.conjecture_iff_reachesOne_subpolynomial_deficit
#print axioms Collatz.UniversalPredecessors.neverSet_card_ge_rpow_four_fifths
#print axioms Collatz.UniversalPredecessors.signedSum_neverSet_ge_rpow_four_fifths
#print axioms Collatz.UniversalPredecessors.conjecture_iff_signedSum_neverSet_subpolynomial
#print axioms Collatz.UniversalPredecessors.conjecture_iff_signedSum_sub_convSet_subpolynomial
#print axioms Collatz.UniversalPredecessors.card_filter_ge_modeCertConst_acyclic
#print axioms Collatz.UniversalPredecessors.universal_predecessors_ge_of_modeCert
#print axioms Collatz.UniversalPredecessors.universal_predecessors_ge_rpow_841_1000
#print axioms Collatz.UniversalPredecessors.universal_predecessors_ge_rpow_c04
#print axioms Collatz.UniversalPredecessors.universal_coalescing_predecessors_ge_rpow_841_1000
#print axioms Collatz.UniversalPredecessors.universal_coalescing_predecessors_ge_rpow_c04
#print axioms Collatz.UniversalPredecessors.exists_counterexample_predecessors_ge_rpow_841_1000
#print axioms Collatz.UniversalPredecessors.exists_counterexample_predecessors_ge_rpow_c04
#print axioms Collatz.UniversalPredecessors.conjecture_iff_subpolynomial_failures_841_1000
#print axioms Collatz.UniversalPredecessors.conjecture_iff_subpolynomial_failures_c04
#print axioms Collatz.UniversalPredecessors.conjecture_iff_reachesOne_deficit_841_1000
#print axioms Collatz.UniversalPredecessors.conjecture_iff_reachesOne_deficit_c04
#print axioms Collatz.UniversalPredecessors.neverSet_card_ge_rpow_841_1000
#print axioms Collatz.UniversalPredecessors.neverSet_card_ge_rpow_c04
#print axioms Collatz.UniversalPredecessors.signedSum_neverSet_ge_rpow_841_1000
#print axioms Collatz.UniversalPredecessors.signedSum_neverSet_ge_rpow_c04
#print axioms Collatz.UniversalPredecessors.conjecture_iff_signedSum_neverSet_841_1000
#print axioms Collatz.UniversalPredecessors.conjecture_iff_signedSum_neverSet_c04
#print axioms Collatz.UniversalPredecessors.conjecture_iff_signedSum_sub_convSet_841_1000
#print axioms Collatz.UniversalPredecessors.conjecture_iff_signedSum_sub_convSet_c04
