import Collatz.Statements
import Collatz.Affine
import Collatz.Terras
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Korec's (1994) All-Exponent Natural-Density Theorem, Sharpness, and Davis mod-4096 Certificates

This file formalizes three results building on `Collatz/Affine.lean` and `Collatz/Terras.lean`:

1. **Korec's Theorem (1994)** (*Math. Slovaca* 44 (1994), 85–89): for every exponent
   `c > Real.log 3 / Real.log 4` (`≈ 0.79248125`), almost all positive integers `n` (in natural
   density) satisfy `∃ k, (T^[k] n : ℝ) < (n : ℝ) ^ c` (`korec_iterate_lt_rpow_density`) and
   `(orbitMin n : ℝ) < (n : ℝ) ^ c` (`korec_orbitMin_lt_rpow_density`).
   The proof is completely elementary:
   * A uniform exponential (`5 / 8`-slope Chernoff) union bound over all suffixes of length
     `s > M` along `b = ⌊log₂ n⌋` shortcut steps controls the affine numerator purely in `ℕ`:
     `numer n b ≤ b * 3 ^ M * 2 ^ b` outside at most `36 * (35 / 36) ^ (M + 1) * 2 ^ b` residues.
   * A tight Chebyshev bound from `Terras.sum_sq_oddCount` controls the total odd count `oddCount n b`
     below `((m + 1) / (2 m)) * b` outside `O(2 ^ b / b)` residues.
   * Combining both bounds on dyadic shells `[2 ^ b, 2 ^ (b + 1))` yields `(T₁^[b] n : ℝ) < (n : ℝ) ^ c`
     for density-one integers, breaking the `k ≤ log₃ n` barrier of Terras (1976) and Allouche (1979).

2. **Sharpness of the `log 3 / log 4` Barrier at `k = ⌊log₂ n⌋`**: for every
   `c < Real.log 3 / Real.log 4`, on dyadic shells `[2 ^ k, 2 ^ (k + 1))`, all but `O(2 ^ k / k)`
   integers satisfy `(n : ℝ) ^ c < (T₁^[k] n : ℝ)` (`korec_shell_lower_barrier_mul_le`), hence
   `(n : ℝ) ^ c < (T₁^[Nat.log 2 n] n : ℝ)` has natural density one
   (`korec_log2_lower_barrier_density`).

3. **Davis's Exact `k = 12` Certificates (`pilot-davis-2`)**: verified by kernel reduction
   (`decide +kernel`):
   * `davis_mod4096_shortcut_descend_card`: exactly `3870` of `4096` residue classes modulo `2 ^ 12`
     have a contracting shortcut prefix `1 ≤ i ≤ 12` with `3 ^ oddCount r i < 2 ^ i` (`226` survivors).
   * `davis_interval4096_stoppingTime_card`: among any `4096` consecutive integers `[a, a + 4096)`
     with `a ≥ 3 ^ 12`, at least `3870` have finite stopping time (`stoppingTime n < ⊤`).
   * `davis_mod4096_ordinary_descend_card`: under the ordinary Collatz map `T`, exactly `3680` of
     `4096` values `4096 + r` (`r < 4096`) drop below `4096 + r` within `1 ≤ i ≤ 12` ordinary steps,
     formally resolving the `3870` vs `3680` convention discrepancy.
-/

namespace Collatz
namespace KorecDensity

open Finset Filter Topology Collatz.Cycles Collatz.Affine Collatz.Terras

/-! ## Dyadic-shell criterion for `NaturalDensityOne` -/

/-- Every positive integer lies in a unique dyadic shell `[2 ^ B, 2 ^ (B + 1))`. -/
lemma exists_dyadic_shell : ∀ {N : ℕ}, 0 < N → ∃ B : ℕ, 2 ^ B ≤ N ∧ N < 2 ^ (B + 1)
  | 1, _ => ⟨0, by norm_num, by norm_num⟩
  | N + 2, _ => by
      obtain ⟨B, h1, h2⟩ := exists_dyadic_shell (Nat.succ_pos N)
      by_cases hlt : N + 2 < 2 ^ (B + 1)
      · exact ⟨B, by omega, hlt⟩
      · have heq : N + 2 = 2 ^ (B + 1) := by omega
        refine ⟨B + 1, by omega, ?_⟩
        rw [heq, pow_succ]
        omega

/-- Decompose `[0, 2 ^ (b₀ + m))` into `[0, 2 ^ b₀)` and the dyadic shells `[2 ^ b, 2 ^ (b + 1))`
for `b₀ ≤ b < b₀ + m`. -/
lemma range_two_pow_subset_biUnion (b₀ : ℕ) : ∀ m : ℕ,
    range (2 ^ (b₀ + m)) ⊆
      range (2 ^ b₀) ∪ (Ico b₀ (b₀ + m)).biUnion (fun b => Ico (2 ^ b) (2 ^ (b + 1)))
  | 0 => by
      intro n hn
      simp only [Nat.add_zero] at hn
      exact mem_union_left _ hn
  | m + 1 => by
      intro n hn
      rw [mem_range] at hn
      by_cases hlt : n < 2 ^ (b₀ + m)
      · have hmem := range_two_pow_subset_biUnion b₀ m (mem_range.mpr hlt)
        rcases mem_union.mp hmem with h0 | h1
        · exact mem_union_left _ h0
        · refine mem_union_right _ ?_
          rw [mem_biUnion] at h1 ⊢
          obtain ⟨b, hb, hnb⟩ := h1
          have hb_hi : b < b₀ + m := (mem_Ico.mp hb).2
          exact ⟨b, mem_Ico.mpr ⟨(mem_Ico.mp hb).1, by omega⟩, hnb⟩
      · refine mem_union_right _ ?_
        rw [mem_biUnion]
        refine ⟨b₀ + m, mem_Ico.mpr ⟨by omega, by omega⟩, mem_Ico.mpr ⟨by omega, ?_⟩⟩
        simpa [Nat.add_assoc] using hn

lemma sum_two_pow_range_lt (B : ℕ) :
    ∑ b ∈ range (B + 1), (2 ^ b : ℝ) < 2 * (2 ^ B : ℝ) := by
  induction B with
  | zero => simp
  | succ B ih =>
      rw [sum_range_succ, pow_succ (2 : ℝ) B]
      linarith

/-- **Natural density one from dyadic shells.** If the fraction of exceptions in `[2 ^ b, 2 ^ (b + 1))`
tends to `0` as `b → ∞`, then `P` has natural density one. -/
theorem naturalDensityOne_of_dyadic_shells (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ η : ℝ, 0 < η → ∃ b₀ : ℕ, ∀ b ≥ b₀,
      (((Ico (2 ^ b) (2 ^ (b + 1))).filter (fun n => ¬ P n)).card : ℝ) ≤ η * (2 ^ b : ℝ)) :
    Collatz.NaturalDensityOne P := by
  unfold Collatz.NaturalDensityOne
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨b₀, hb₀⟩ := h (ε / 4) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max ((2 ^ b₀ : ℕ) : ℝ) (2 * ((2 ^ b₀ : ℕ) : ℝ) / ε))
  refine ⟨N₀ + 1, fun N hN => ?_⟩
  have hNpos : 0 < N := by omega
  have hNgt : max ((2 ^ b₀ : ℕ) : ℝ) (2 * ((2 ^ b₀ : ℕ) : ℝ) / ε) < (N : ℝ) := by
    have h1 : (N₀ : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : N₀ < N)
    exact lt_trans hN₀ h1
  have h2b₀_lt : ((2 ^ b₀ : ℕ) : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hNgt
  have h2b₀_le_N : 2 ^ b₀ ≤ N := le_of_lt (by exact_mod_cast h2b₀_lt)
  have h2b₀_ε : 2 * ((2 ^ b₀ : ℕ) : ℝ) < ε * (N : ℝ) := by
    have h1 : 2 * ((2 ^ b₀ : ℕ) : ℝ) / ε < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hNgt
    have h2 := mul_lt_mul_of_pos_right h1 hε
    rw [div_mul_cancel₀ _ hε.ne'] at h2
    linarith
  obtain ⟨B, hBN1, hBN2⟩ := exists_dyadic_shell hNpos
  have hb₀B : b₀ ≤ B := by
    by_contra hcon
    have hle : B + 1 ≤ b₀ := by omega
    have hp : 2 ^ (B + 1) ≤ 2 ^ b₀ := Nat.pow_le_pow_right (by norm_num) hle
    omega
  have hsub : (range N).filter (fun n => ¬ P n) ⊆
      range (2 ^ b₀) ∪
        (Ico b₀ (B + 1)).biUnion (fun b => (Ico (2 ^ b) (2 ^ (b + 1))).filter (fun n => ¬ P n)) := by
    intro n hn
    obtain ⟨hnN, hnP⟩ := mem_filter.mp hn
    have hn_pow : n ∈ range (2 ^ (b₀ + (B + 1 - b₀))) := by
      rw [mem_range]
      have he : b₀ + (B + 1 - b₀) = B + 1 := by omega
      rw [he]
      exact lt_trans (mem_range.mp hnN) hBN2
    have hcov := range_two_pow_subset_biUnion b₀ (B + 1 - b₀) hn_pow
    have he : b₀ + (B + 1 - b₀) = B + 1 := by omega
    rw [he] at hcov
    rcases mem_union.mp hcov with h0 | h1
    · exact mem_union_left _ h0
    · refine mem_union_right _ ?_
      rw [mem_biUnion] at h1 ⊢
      obtain ⟨b, hb, hnb⟩ := h1
      exact ⟨b, hb, mem_filter.mpr ⟨hnb, hnP⟩⟩
  have hcard_nat :
      ((range N).filter (fun n => ¬ P n)).card ≤
        2 ^ b₀ + ∑ b ∈ Ico b₀ (B + 1), ((Ico (2 ^ b) (2 ^ (b + 1))).filter (fun n => ¬ P n)).card := by
    calc ((range N).filter (fun n => ¬ P n)).card
        ≤ (range (2 ^ b₀) ∪
            (Ico b₀ (B + 1)).biUnion
              (fun b => (Ico (2 ^ b) (2 ^ (b + 1))).filter (fun n => ¬ P n))).card :=
          card_le_card hsub
      _ ≤ (range (2 ^ b₀)).card +
            ((Ico b₀ (B + 1)).biUnion
              (fun b => (Ico (2 ^ b) (2 ^ (b + 1))).filter (fun n => ¬ P n))).card :=
          card_union_le _ _
      _ ≤ 2 ^ b₀ +
            ∑ b ∈ Ico b₀ (B + 1), ((Ico (2 ^ b) (2 ^ (b + 1))).filter (fun n => ¬ P n)).card := by
          rw [card_range]
          exact Nat.add_le_add_left (card_biUnion_le) _
  have hsum_shells :
      (∑ b ∈ Ico b₀ (B + 1),
        (((Ico (2 ^ b) (2 ^ (b + 1))).filter (fun n => ¬ P n)).card : ℝ)) < (ε / 2) * (N : ℝ) := by
    have h1 :
        ∑ b ∈ Ico b₀ (B + 1),
          (((Ico (2 ^ b) (2 ^ (b + 1))).filter (fun n => ¬ P n)).card : ℝ)
        ≤ ∑ b ∈ Ico b₀ (B + 1), (ε / 4) * (2 ^ b : ℝ) :=
      sum_le_sum fun b hb => hb₀ b (mem_Ico.mp hb).1
    have h2 : ∑ b ∈ Ico b₀ (B + 1), (2 ^ b : ℝ) ≤ ∑ b ∈ range (B + 1), (2 ^ b : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (fun b hb => mem_range.mpr (mem_Ico.mp hb).2)
        (fun _ _ _ => by positivity)
    have h3 := sum_two_pow_range_lt B
    have hBN_real : (2 ^ B : ℝ) ≤ (N : ℝ) := by exact_mod_cast hBN1
    rw [← mul_sum] at h1
    nlinarith [h1, h2, h3, hBN_real]
  have hsplit : ((range N).filter P).card + ((range N).filter (fun n => ¬ P n)).card = N := by
    rw [card_filter, card_filter, ← sum_add_distrib]
    have hone : ∀ n ∈ range N, ((if P n then 1 else 0) + (if ¬ P n then 1 else 0) : ℕ) = 1 := by
      intro n _
      by_cases hp : P n <;> simp [hp]
    rw [sum_congr rfl hone]
    simp
  generalize ((range N).filter P).card = g at hsplit ⊢
  generalize ((range N).filter (fun n => ¬ P n)).card = f at hsplit hcard_nat
  have hcard_real :
      (f : ℝ) ≤ ((2 ^ b₀ : ℕ) : ℝ) +
        ∑ b ∈ Ico b₀ (B + 1),
          (((Ico (2 ^ b) (2 ^ (b + 1))).filter (fun n => ¬ P n)).card : ℝ) := by
    exact_mod_cast hcard_nat
  have hfε : (f : ℝ) < ε * (N : ℝ) := by linarith [hcard_real, hsum_shells, h2b₀_ε]
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hgN : (g : ℝ) = (N : ℝ) - (f : ℝ) := by
    have hgf : (g : ℝ) + (f : ℝ) = (N : ℝ) := by exact_mod_cast hsplit
    linarith
  rw [Real.dist_eq, hgN, sub_div, div_self hNr.ne']
  have he : (1 : ℝ) - (f : ℝ) / (N : ℝ) - 1 = -((f : ℝ) / (N : ℝ)) := by ring
  rw [he, abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg f) hNr.le)]
  exact (div_lt_iff₀ hNr).mpr hfε

/-- Eventual implication preserves `NaturalDensityOne`. -/
lemma naturalDensityOne_mono {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (hP : Collatz.NaturalDensityOne P) (hPQ : ∀ n : ℕ, P n → Q n) :
    Collatz.NaturalDensityOne Q := by
  unfold Collatz.NaturalDensityOne at hP ⊢
  rw [Metric.tendsto_atTop] at hP ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hP ε hε
  refine ⟨N₀, fun N hN => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simpa using hN₀ 0 hN
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hle : ((range N).filter P).card ≤ ((range N).filter Q).card :=
    card_le_card fun n hn => mem_filter.mpr ⟨(mem_filter.mp hn).1, hPQ n (mem_filter.mp hn).2⟩
  have hQle : ((range N).filter Q).card ≤ N := by
    calc ((range N).filter Q).card ≤ (range N).card := card_le_card (filter_subset _ _)
      _ = N := card_range N
  have hdiv_le : (((range N).filter P).card : ℝ) / (N : ℝ) ≤
      (((range N).filter Q).card : ℝ) / (N : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hle) hNr.le
  have hdiv_one : (((range N).filter Q).card : ℝ) / (N : ℝ) ≤ 1 :=
    (div_le_one hNr).mpr (by exact_mod_cast hQle)
  have hdistP := hN₀ N hN
  rw [Real.dist_eq, abs_lt] at hdistP ⊢
  constructor <;> linarith

/-! ## Part 1: Korec's (1994) All-Exponent Natural-Density Theorem -/

/-- **Suffix distribution invariance.** Because `T₁^[j] (r + 2 ^ j * q) = T₁^[j] r + 3 ^ oddCount r j * q`
and `3 ^ oddCount r j` is invertible modulo `2 ^ s`, as `u` ranges over `range (2 ^ (j + s))` the residue
`T₁^[j] u % 2 ^ s` hits each class modulo `2 ^ s` exactly `2 ^ j` times. -/
lemma card_filter_iterate_le (j s : ℕ) (Q : ℕ → Prop) [DecidablePred Q]
    (hQ : ∀ v : ℕ, Q (v % 2 ^ s) ↔ Q v) :
    ((range (2 ^ (j + s))).filter (fun u => Q (T₁^[j] u))).card ≤
      2 ^ j * ((range (2 ^ s)).filter Q).card := by
  have hle :
      ((range (2 ^ (j + s))).filter (fun u => Q (T₁^[j] u))).card ≤
        (range (2 ^ j) ×ˢ ((range (2 ^ s)).filter Q)).card := by
    refine card_le_card_of_injOn (fun u => (u % 2 ^ j, T₁^[j] u % 2 ^ s)) ?_ ?_
    · intro u hu
      obtain ⟨_, huQ⟩ := mem_filter.mp hu
      refine mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)), (hQ _).mpr huQ⟩
    · intro u₁ hu₁ u₂ hu₂ hpair
      simp only [Prod.mk.injEq] at hpair
      obtain ⟨hmodj, hmods⟩ := hpair
      have hu₁_lt : u₁ < 2 ^ j * 2 ^ s := by
        rw [← pow_add]; exact mem_range.mp (mem_filter.mp hu₁).1
      have hu₂_lt : u₂ < 2 ^ j * 2 ^ s := by
        rw [← pow_add]; exact mem_range.mp (mem_filter.mp hu₂).1
      set r := u₁ % 2 ^ j
      set q₁ := u₁ / 2 ^ j
      set q₂ := u₂ / 2 ^ j
      have hq₁ : q₁ < 2 ^ s := Nat.div_lt_of_lt_mul hu₁_lt
      have hq₂ : q₂ < 2 ^ s := Nat.div_lt_of_lt_mul hu₂_lt
      have heq₁ : u₁ = r + 2 ^ j * q₁ := by
        dsimp [r, q₁]
        rw [Nat.add_comm]
        exact (Nat.div_add_mod u₁ (2 ^ j)).symm
      have heq₂ : u₂ = r + 2 ^ j * q₂ := by
        dsimp [q₂]
        rw [hmodj, Nat.add_comm]
        exact (Nat.div_add_mod u₂ (2 ^ j)).symm
      have hT₁ : T₁^[j] u₁ = T₁^[j] r + 3 ^ oddCount r j * q₁ := by
        rw [heq₁]; exact iterate_add_two_pow_mul r q₁ j
      have hT₂ : T₁^[j] u₂ = T₁^[j] r + 3 ^ oddCount r j * q₂ := by
        rw [heq₂]; exact iterate_add_two_pow_mul r q₂ j
      have hcong : T₁^[j] r + 3 ^ oddCount r j * q₁ ≡
          T₁^[j] r + 3 ^ oddCount r j * q₂ [MOD 2 ^ s] := by
        rw [← hT₁, ← hT₂]; exact hmods
      have hmul : 3 ^ oddCount r j * q₁ ≡ 3 ^ oddCount r j * q₂ [MOD 2 ^ s] :=
        Nat.ModEq.add_left_cancel' (T₁^[j] r) hcong
      have hcop : Nat.Coprime (2 ^ s) (3 ^ oddCount r j) :=
        Nat.Coprime.pow _ _ (by decide)
      have hq : q₁ = q₂ :=
        (Nat.ModEq.cancel_left_of_coprime hcop hmul).eq_of_lt_of_lt hq₁ hq₂
      rw [heq₁, heq₂, hq]
  rwa [card_product, card_range] at hle

/-- Exponential Chernoff weight at slope `5 / 8`: `18 ^ 8 ≤ 7 ^ 8 * 3 ^ 5 * 2 ^ 3`. -/
lemma weight_five_eighths {s c : ℕ} (hc : c ≤ s) (h : 5 * s ≤ 8 * c) :
    18 ^ s ≤ 7 ^ s * (3 ^ c * 2 ^ (s - c)) := by
  apply (Nat.pow_le_pow_iff_left (by norm_num : 8 ≠ 0)).mp
  have eL : (18 ^ s) ^ 8 = (18 ^ 8) ^ s := by
    rw [← pow_mul, mul_comm, pow_mul]
  have eR : (7 ^ s * (3 ^ c * 2 ^ (s - c))) ^ 8 =
      7 ^ (8 * s) * (3 ^ (8 * c) * 2 ^ (8 * (s - c))) := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
      mul_comm s 8, mul_comm c 8, mul_comm (s - c) 8]
  rw [eL, eR]
  have hbase : (18 : ℕ) ^ 8 ≤ 7 ^ 8 * (3 ^ 5 * 2 ^ 3) := by norm_num
  have h1 : (18 ^ 8) ^ s ≤ (7 ^ 8 * (3 ^ 5 * 2 ^ 3)) ^ s := Nat.pow_le_pow_left hbase s
  have eM : (7 ^ 8 * (3 ^ 5 * 2 ^ 3)) ^ s = 7 ^ (8 * s) * (3 ^ (5 * s) * 2 ^ (3 * s)) := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  rw [eM] at h1
  refine le_trans h1 (Nat.mul_le_mul_left _ ?_)
  set d := 8 * c - 5 * s
  have hd1 : 5 * s + d = 8 * c := by omega
  have hd2 : d + 8 * (s - c) = 3 * s := by omega
  calc 3 ^ (5 * s) * 2 ^ (3 * s)
      = 3 ^ (5 * s) * (2 ^ d * 2 ^ (8 * (s - c))) := by rw [← pow_add, hd2]
    _ ≤ 3 ^ (5 * s) * (3 ^ d * 2 ^ (8 * (s - c))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) d))
    _ = 3 ^ (8 * c) * 2 ^ (8 * (s - c)) := by rw [← mul_assoc, ← pow_add, hd1]

/-- **Exponential `5 / 8`-slope tail bound.** Among the `2 ^ s` residues modulo `2 ^ s`, the fraction
with `5 * s < 8 * oddCount r s` is at most `(35 / 36) ^ s`. -/
theorem card_five_eighths_mul_le (s : ℕ) :
    ((range (2 ^ s)).filter (fun r => 5 * s < 8 * oddCount r s)).card * 18 ^ s ≤ 35 ^ s := by
  calc ((range (2 ^ s)).filter (fun r => 5 * s < 8 * oddCount r s)).card * 18 ^ s
      = ∑ _r ∈ (range (2 ^ s)).filter (fun r => 5 * s < 8 * oddCount r s), 18 ^ s := by
          rw [sum_const, smul_eq_mul]
    _ ≤ ∑ r ∈ (range (2 ^ s)).filter (fun r => 5 * s < 8 * oddCount r s),
          7 ^ s * (3 ^ oddCount r s * 2 ^ (s - oddCount r s)) :=
        sum_le_sum fun r hr =>
          weight_five_eighths (oddCount_le r s) (le_of_lt (mem_filter.mp hr).2)
    _ ≤ ∑ r ∈ range (2 ^ s), 7 ^ s * (3 ^ oddCount r s * 2 ^ (s - oddCount r s)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = 7 ^ s * ∑ r ∈ range (2 ^ s), 3 ^ oddCount r s * 2 ^ (s - oddCount r s) := by
        rw [← mul_sum]
    _ = 7 ^ s * (3 + 2) ^ s := by rw [Terras.sum_weight 3 2 s]
    _ = 35 ^ s := by rw [← mul_pow]; norm_num

lemma card_five_eighths_real_le (s : ℕ) :
    (((range (2 ^ s)).filter (fun r => 5 * s < 8 * oddCount r s)).card : ℝ) ≤
      (35 / 36 : ℝ) ^ s * (2 ^ s : ℝ) := by
  have hnat : (((range (2 ^ s)).filter (fun r => 5 * s < 8 * oddCount r s)).card : ℝ) *
      (18 : ℝ) ^ s ≤ (35 : ℝ) ^ s := by
    exact_mod_cast card_five_eighths_mul_le s
  have heq : (35 / 36 : ℝ) ^ s * (2 ^ s : ℝ) * (18 : ℝ) ^ s = (35 : ℝ) ^ s := by
    rw [← mul_pow, ← mul_pow]
    norm_num
  have hpos : (0 : ℝ) < (18 : ℝ) ^ s := by positivity
  exact le_of_mul_le_mul_right (by linarith) hpos

/-- A residue `u` has a `M`-bad suffix of length `b - j` if some suffix exceeds slope `5 / 8`
with slack `M`. -/
def BadSuffix (M b u : ℕ) : Prop :=
  ∃ j ∈ range (b + 1), 5 * (b - j) + 8 * M < 8 * oddCount (T₁^[j] u) (b - j)

instance instDecidablePredBadSuffix (M b : ℕ) : DecidablePred (BadSuffix M b) := by
  unfold BadSuffix
  infer_instance

lemma sum_pow_35_36_filter_le (a : ℕ) : ∀ n : ℕ,
    ∑ s ∈ (range n).filter (fun s => a ≤ s), (35 / 36 : ℝ) ^ s ≤ 36 * (35 / 36 : ℝ) ^ a := by
  have haux : ∀ m : ℕ,
      ∑ s ∈ (range (a + m)).filter (fun s => a ≤ s), (35 / 36 : ℝ) ^ s =
        36 * ((35 / 36 : ℝ) ^ a - (35 / 36 : ℝ) ^ (a + m)) := by
    intro m
    induction m with
    | zero =>
        have hemp : (range (a + 0)).filter (fun s => a ≤ s) = ∅ := by
          rw [filter_eq_empty_iff]
          intro s hs
          have := mem_range.mp hs
          omega
        rw [hemp]
        simp
    | succ m ih =>
        have he : a + (m + 1) = (a + m) + 1 := by omega
        rw [he, range_add_one, filter_insert, if_pos (by omega : a ≤ a + m),
          sum_insert (by simp), ih, pow_succ (35 / 36 : ℝ) (a + m)]
        ring
  intro n
  by_cases han : a ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le han
    rw [haux m]
    have hnonneg : (0 : ℝ) ≤ (35 / 36 : ℝ) ^ (a + m) := by positivity
    linarith
  · have hemp : (range n).filter (fun s => a ≤ s) = ∅ := by
      rw [filter_eq_empty_iff]
      intro s hs
      have := mem_range.mp hs
      omega
    rw [hemp, sum_empty]
    positivity

/-- **Union bound over all suffixes.** Because no suffix of length `s ≤ M` can have
`5 * s + 8 * M < 8 * oddCount _ s ≤ 8 * s`, summing `(35 / 36) ^ s` over `M + 1 ≤ s ≤ b` bounds
the number of `BadSuffix M b` residues below `2 ^ b` by `36 * (35 / 36) ^ (M + 1) * 2 ^ b`. -/
theorem card_badSuffix_le (M b : ℕ) :
    (((range (2 ^ b)).filter (BadSuffix M b)).card : ℝ) ≤
      36 * (35 / 36 : ℝ) ^ (M + 1) * (2 ^ b : ℝ) := by
  have hsub :
      (range (2 ^ b)).filter (BadSuffix M b) ⊆
        ((range (b + 1)).filter (fun s => M + 1 ≤ s)).biUnion
          (fun s => (range (2 ^ b)).filter (fun u => 5 * s < 8 * oddCount (T₁^[b - s] u) s)) := by
    intro u hu
    obtain ⟨hu_range, j, hj_range, hbad⟩ := mem_filter.mp hu
    have hjb : j ≤ b := by have := mem_range.mp hj_range; omega
    set s := b - j
    have hle_s : oddCount (T₁^[j] u) s ≤ s := oddCount_le _ _
    have hsM : M + 1 ≤ s := by omega
    have hsb : s ≤ b := by omega
    have hbj : b - s = j := by omega
    rw [mem_biUnion]
    refine ⟨s, mem_filter.mpr ⟨mem_range.mpr (by omega), hsM⟩, ?_⟩
    refine mem_filter.mpr ⟨hu_range, ?_⟩
    rw [hbj]
    omega
  have hcard_nat :
      ((range (2 ^ b)).filter (BadSuffix M b)).card ≤
        ∑ s ∈ (range (b + 1)).filter (fun s => M + 1 ≤ s),
          ((range (2 ^ b)).filter (fun u => 5 * s < 8 * oddCount (T₁^[b - s] u) s)).card :=
    le_trans (card_le_card hsub) card_biUnion_le
  have hcard_real :
      (((range (2 ^ b)).filter (BadSuffix M b)).card : ℝ) ≤
        ∑ s ∈ (range (b + 1)).filter (fun s => M + 1 ≤ s),
          (((range (2 ^ b)).filter (fun u => 5 * s < 8 * oddCount (T₁^[b - s] u) s)).card : ℝ) := by
    exact_mod_cast hcard_nat
  have hterm : ∀ s ∈ (range (b + 1)).filter (fun s => M + 1 ≤ s),
      (((range (2 ^ b)).filter (fun u => 5 * s < 8 * oddCount (T₁^[b - s] u) s)).card : ℝ) ≤
        (35 / 36 : ℝ) ^ s * (2 ^ b : ℝ) := by
    intro s hs
    have hsb : s ≤ b := by have := mem_range.mp (mem_filter.mp hs).1; omega
    have hjs : (b - s) + s = b := by omega
    have hiter :
        ((range (2 ^ b)).filter (fun u => 5 * s < 8 * oddCount (T₁^[b - s] u) s)).card ≤
          2 ^ (b - s) * ((range (2 ^ s)).filter (fun v => 5 * s < 8 * oddCount v s)).card := by
      have h0 := card_filter_iterate_le (b - s) s (fun v => 5 * s < 8 * oddCount v s) (fun v => by
        rw [oddCount_eq_of_modEq (Nat.mod_modEq v (2 ^ s))])
      rwa [hjs] at h0
    have hiter_real :
        (((range (2 ^ b)).filter (fun u => 5 * s < 8 * oddCount (T₁^[b - s] u) s)).card : ℝ) ≤
          (2 ^ (b - s) : ℝ) *
            (((range (2 ^ s)).filter (fun v => 5 * s < 8 * oddCount v s)).card : ℝ) := by
      exact_mod_cast hiter
    calc (((range (2 ^ b)).filter (fun u => 5 * s < 8 * oddCount (T₁^[b - s] u) s)).card : ℝ)
        ≤ (2 ^ (b - s) : ℝ) * ((35 / 36 : ℝ) ^ s * (2 ^ s : ℝ)) :=
          le_trans hiter_real (mul_le_mul_of_nonneg_left (card_five_eighths_real_le s) (by positivity))
      _ = (35 / 36 : ℝ) ^ s * ((2 : ℝ) ^ (b - s) * (2 : ℝ) ^ s) := by ring
      _ = (35 / 36 : ℝ) ^ s * (2 ^ b : ℝ) := by rw [← pow_add, hjs]
  calc (((range (2 ^ b)).filter (BadSuffix M b)).card : ℝ)
      ≤ ∑ s ∈ (range (b + 1)).filter (fun s => M + 1 ≤ s), (35 / 36 : ℝ) ^ s * (2 ^ b : ℝ) :=
        le_trans hcard_real (sum_le_sum hterm)
    _ = (∑ s ∈ (range (b + 1)).filter (fun s => M + 1 ≤ s), (35 / 36 : ℝ) ^ s) * (2 ^ b : ℝ) := by
        rw [← sum_mul]
    _ ≤ (36 * (35 / 36 : ℝ) ^ (M + 1)) * (2 ^ b : ℝ) :=
        mul_le_mul_of_nonneg_right (sum_pow_35_36_filter_le (M + 1) (b + 1)) (by positivity)
    _ = 36 * (35 / 36 : ℝ) ^ (M + 1) * (2 ^ b : ℝ) := by ring

lemma three_pow_le_two_pow_mul_three_pow {w s M : ℕ} (h : 8 * w ≤ 5 * s + 8 * M) :
    3 ^ w ≤ 2 ^ s * 3 ^ M := by
  apply (Nat.pow_le_pow_iff_left (by norm_num : 8 ≠ 0)).mp
  have eL : (3 ^ w) ^ 8 = 3 ^ (8 * w) := by rw [← pow_mul, mul_comm]
  have eR : (2 ^ s * 3 ^ M) ^ 8 = (2 ^ 8) ^ s * 3 ^ (8 * M) := by
    have e2 : (2 ^ s) ^ 8 = (2 ^ 8) ^ s := by rw [← pow_mul, mul_comm s 8, pow_mul]
    have e3 : (3 ^ M) ^ 8 = 3 ^ (8 * M) := by rw [← pow_mul, mul_comm M 8]
    rw [mul_pow, e2, e3]
  rw [eL, eR]
  calc 3 ^ (8 * w)
      ≤ 3 ^ (5 * s + 8 * M) := Nat.pow_le_pow_right (by norm_num) h
    _ = (3 ^ 5) ^ s * 3 ^ (8 * M) := by rw [pow_add, pow_mul]
    _ ≤ (2 ^ 8) ^ s * 3 ^ (8 * M) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) s)

/-- **Pure-`ℕ` Korec suffix-envelope bound on `numer`.** If `n % 2 ^ b` has no `M`-bad suffix,
every term in `Affine.numer_eq_sum n b` is bounded by `3 ^ M * 2 ^ b`, so
`numer n b ≤ b * 3 ^ M * 2 ^ b`. -/
theorem numer_le_of_not_badSuffix {M b n : ℕ} (hgood : ¬ BadSuffix M b (n % 2 ^ b)) :
    numer n b ≤ b * 3 ^ M * 2 ^ b := by
  set u := n % 2 ^ b
  have hmod : u ≡ n [MOD 2 ^ b] := Nat.mod_modEq n (2 ^ b)
  rw [← numer_eq_of_modEq hmod, numer_eq_sum u b]
  have hterm : ∀ i ∈ range b,
      T₁^[i] u % 2 * (2 ^ i * 3 ^ (oddCount u b - oddCount u (i + 1))) ≤ 3 ^ M * 2 ^ b := by
    intro i hi
    have hib : i < b := mem_range.mp hi
    have hsplit : oddCount u b =
        oddCount u (i + 1) + oddCount (T₁^[i + 1] u) (b - (i + 1)) := by
      have he : b = (i + 1) + (b - (i + 1)) := by omega
      conv_lhs => rw [he]
      exact oddCount_add u (i + 1) (b - (i + 1))
    have hsub_eq : oddCount u b - oddCount u (i + 1) =
        oddCount (T₁^[i + 1] u) (b - (i + 1)) := by omega
    have hsuf : 8 * oddCount (T₁^[i + 1] u) (b - (i + 1)) ≤ 5 * (b - (i + 1)) + 8 * M := by
      by_contra hcon
      exact hgood ⟨i + 1, mem_range.mpr (by omega), by omega⟩
    rw [hsub_eq]
    have hpow := three_pow_le_two_pow_mul_three_pow hsuf
    have hpar : T₁^[i] u % 2 ≤ 1 := by
      have := Nat.mod_lt (T₁^[i] u) (by norm_num : 0 < 2); omega
    have hpow2 : 2 ^ (i + (b - (i + 1))) ≤ 2 ^ b :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    calc T₁^[i] u % 2 * (2 ^ i * 3 ^ oddCount (T₁^[i + 1] u) (b - (i + 1)))
        ≤ 1 * (2 ^ i * (2 ^ (b - (i + 1)) * 3 ^ M)) :=
          Nat.mul_le_mul hpar (Nat.mul_le_mul_left _ hpow)
      _ = 3 ^ M * 2 ^ (i + (b - (i + 1))) := by rw [pow_add]; ring
      _ ≤ 3 ^ M * 2 ^ b := Nat.mul_le_mul_left _ hpow2
  calc ∑ i ∈ range b, T₁^[i] u % 2 * (2 ^ i * 3 ^ (oddCount u b - oddCount u (i + 1)))
      ≤ ∑ _i ∈ range b, 3 ^ M * 2 ^ b := sum_le_sum hterm
    _ = b * (3 ^ M * 2 ^ b) := by rw [sum_const, card_range, smul_eq_mul]
    _ = b * 3 ^ M * 2 ^ b := by ring

/-- **Generalized upper-tail Chebyshev bound** at slope `(m + 1) / (2 m)`. -/
theorem card_upper_slope_mul_le (m b : ℕ) :
    ((range (2 ^ b)).filter (fun r => (m + 1) * b < 2 * m * oddCount r b)).card * b ≤
      m ^ 2 * 2 ^ b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  have hbpos : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
  have h1 : ∀ r ∈ (range (2 ^ b)).filter (fun r => (m + 1) * b < 2 * m * oddCount r b),
      (b : ℤ) ^ 2 ≤ (m : ℤ) ^ 2 * (2 * (oddCount r b : ℤ) - (b : ℤ)) ^ 2 := by
    intro r hr
    have hlt : ((m : ℤ) + 1) * (b : ℤ) < 2 * (m : ℤ) * (oddCount r b : ℤ) := by
      exact_mod_cast (mem_filter.mp hr).2
    have hx : (b : ℤ) ≤ (m : ℤ) * (2 * (oddCount r b : ℤ) - (b : ℤ)) := by linarith
    have hsq := mul_le_mul hx hx hbpos.le (by linarith)
    calc (b : ℤ) ^ 2 = (b : ℤ) * (b : ℤ) := by ring
      _ ≤ (m : ℤ) * (2 * (oddCount r b : ℤ) - (b : ℤ)) *
            ((m : ℤ) * (2 * (oddCount r b : ℤ) - (b : ℤ))) := hsq
      _ = (m : ℤ) ^ 2 * (2 * (oddCount r b : ℤ) - (b : ℤ)) ^ 2 := by ring
  have h2 :
      (((range (2 ^ b)).filter (fun r => (m + 1) * b < 2 * m * oddCount r b)).card : ℤ) *
        (b : ℤ) ^ 2 ≤ (m : ℤ) ^ 2 * ((b : ℤ) * 2 ^ b) := by
    calc (((range (2 ^ b)).filter (fun r => (m + 1) * b < 2 * m * oddCount r b)).card : ℤ) *
            (b : ℤ) ^ 2
        = ∑ _r ∈ (range (2 ^ b)).filter (fun r => (m + 1) * b < 2 * m * oddCount r b),
            (b : ℤ) ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ (range (2 ^ b)).filter (fun r => (m + 1) * b < 2 * m * oddCount r b),
            (m : ℤ) ^ 2 * (2 * (oddCount r b : ℤ) - (b : ℤ)) ^ 2 := sum_le_sum h1
      _ ≤ ∑ r ∈ range (2 ^ b),
            (m : ℤ) ^ 2 * (2 * (oddCount r b : ℤ) - (b : ℤ)) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ = (m : ℤ) ^ 2 * ((b : ℤ) * 2 ^ b) := by rw [← mul_sum, Terras.sum_sq_oddCount]
  have h3 :
      (((range (2 ^ b)).filter (fun r => (m + 1) * b < 2 * m * oddCount r b)).card : ℤ) *
        (b : ℤ) * (b : ℤ) ≤ (m : ℤ) ^ 2 * 2 ^ b * (b : ℤ) := by nlinarith [h2]
  exact_mod_cast le_of_mul_le_mul_right h3 hbpos

/-! ### Elementary logarithmic and `rpow` estimates -/

lemma log_four_eq_two_mul_log_two : Real.log 4 = 2 * Real.log 2 := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h4, Real.log_pow]
  norm_num

lemma half_lt_log_three_div_log_four : (1 / 2 : ℝ) < Real.log 3 / Real.log 4 := by
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlt : Real.log 4 < Real.log ((3 : ℝ) ^ (2 : ℕ)) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at hlt
  norm_num at hlt
  rw [div_lt_div_iff₀ (by norm_num) hlog4]
  linarith

lemma sq_le_two_pow {b : ℕ} (hb : 4 ≤ b) : b ^ 2 ≤ 2 ^ b := by
  induction b with
  | zero => omega
  | succ b ih =>
      by_cases h4 : 4 ≤ b
      · have ih' := ih h4
        have hlin : 2 * b + 1 ≤ b ^ 2 := by nlinarith
        calc (b + 1) ^ 2 = b ^ 2 + (2 * b + 1) := by ring
          _ ≤ b ^ 2 + b ^ 2 := Nat.add_le_add_left hlin _
          _ = 2 * b ^ 2 := by ring
          _ ≤ 2 * 2 ^ b := Nat.mul_le_mul_left 2 ih'
          _ = 2 ^ (b + 1) := by rw [pow_succ]; ring
      · have hb3 : b = 3 := by omega
        subst hb3
        norm_num

lemma bernoulli_36_35 (k : ℕ) : 1 + (k : ℝ) / 35 ≤ (36 / 35 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ]
      push_cast
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith

lemma three_pow_le_rpow_of_slope {m b w n : ℕ} (hm : 1 ≤ m) (hbn : 2 ^ b ≤ n)
    (hw : 2 * m * w ≤ (m + 1) * b) :
    let c₀ : ℝ := ((m + 1 : ℝ) / (2 * m)) * (Real.log 3 / Real.log 2)
    ((3 : ℝ) ^ w) ≤ (n : ℝ) ^ c₀ := by
  intro c₀
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < 2 ^ b := by positivity
    exact_mod_cast lt_of_lt_of_le this hbn
  have h2b_le_n : ((2 : ℝ) ^ b) ≤ (n : ℝ) := by exact_mod_cast hbn
  have hlog_le : (b : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ b) h2b_le_n
    rwa [Real.log_pow] at h1
  have hc₀_pos : 0 ≤ c₀ := by positivity
  have hw_real : 2 * (m : ℝ) * (w : ℝ) ≤ ((m : ℝ) + 1) * (b : ℝ) := by exact_mod_cast hw
  have hexp_le : (w : ℝ) * Real.log 3 ≤ Real.log (n : ℝ) * c₀ := by
    have h1 : (w : ℝ) ≤ ((m : ℝ) + 1) * (b : ℝ) / (2 * (m : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h2 : (w : ℝ) * Real.log 3 ≤ (((m : ℝ) + 1) * (b : ℝ) / (2 * (m : ℝ))) * Real.log 3 :=
      mul_le_mul_of_nonneg_right h1 hlog3.le
    have h3 : (((m : ℝ) + 1) * (b : ℝ) / (2 * (m : ℝ))) * Real.log 3 =
        ((b : ℝ) * Real.log 2) * c₀ := by
      dsimp [c₀]
      field_simp [hlog2.ne', hm_pos.ne']
    calc (w : ℝ) * Real.log 3
        ≤ ((b : ℝ) * Real.log 2) * c₀ := by linarith
      _ ≤ Real.log (n : ℝ) * c₀ := mul_le_mul_of_nonneg_right hlog_le hc₀_pos
  have eL : (3 : ℝ) ^ w = Real.exp ((w : ℝ) * Real.log 3) := by
    conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3), ← Real.exp_nat_mul]
  rw [eL, Real.rpow_def_of_pos hn_pos]
  exact Real.exp_le_exp.mpr hexp_le

lemma nat_le_rpow_of_half_le {b n : ℕ} {c₀ : ℝ} (hb : 4 ≤ b) (hbn : 2 ^ b ≤ n)
    (hc₀ : (1 / 2 : ℝ) ≤ c₀) :
    (b : ℝ) ≤ (n : ℝ) ^ c₀ := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < 2 ^ b := by positivity
    exact_mod_cast lt_of_lt_of_le this hbn
  have hsq : ((b : ℝ) ^ (2 : ℕ)) ≤ (n : ℝ) := by
    exact_mod_cast le_trans (sq_le_two_pow hb) hbn
  have hlog1 : 2 * Real.log (b : ℝ) ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (b : ℝ) ^ (2 : ℕ)) hsq
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by
      have : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by norm_num)
      exact_mod_cast le_trans this hbn)
  have hexp_le : Real.log (b : ℝ) ≤ Real.log (n : ℝ) * c₀ := by
    have hhalf : Real.log (b : ℝ) ≤ Real.log (n : ℝ) * (1 / 2 : ℝ) := by linarith
    exact le_trans hhalf (mul_le_mul_of_nonneg_left hc₀ hlog_nonneg)
  conv_lhs => rw [← Real.exp_log hb_pos]
  rw [Real.rpow_def_of_pos hn_pos]
  exact Real.exp_le_exp.mpr hexp_le

lemma const_mul_rpow_lt_rpow {K c₀ c : ℝ} {b n : ℕ} (hK : 0 < K) (hc : c₀ < c)
    (hbn : 2 ^ b ≤ n) (hb : Real.log K < (b : ℝ) * (Real.log 2 * (c - c₀))) :
    K * (n : ℝ) ^ c₀ < (n : ℝ) ^ c := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < 2 ^ b := by positivity
    exact_mod_cast lt_of_lt_of_le this hbn
  have h2b_le_n : ((2 : ℝ) ^ b) ≤ (n : ℝ) := by exact_mod_cast hbn
  have hlog_le : (b : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ b) h2b_le_n
    rwa [Real.log_pow] at h1
  have hdiff : 0 < c - c₀ := sub_pos.mpr hc
  have hmul : (b : ℝ) * (Real.log 2 * (c - c₀)) ≤ Real.log (n : ℝ) * (c - c₀) := by
    have e : (b : ℝ) * (Real.log 2 * (c - c₀)) = ((b : ℝ) * Real.log 2) * (c - c₀) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hlog_le hdiff.le
  have hexp_lt : Real.log K + Real.log (n : ℝ) * c₀ < Real.log (n : ℝ) * c := by
    linarith [lt_of_lt_of_le hb hmul]
  calc K * (n : ℝ) ^ c₀
      = Real.exp (Real.log K) * Real.exp (Real.log (n : ℝ) * c₀) := by
          rw [Real.exp_log hK, Real.rpow_def_of_pos hn_pos]
    _ = Real.exp (Real.log K + Real.log (n : ℝ) * c₀) := (Real.exp_add _ _).symm
    _ < Real.exp (Real.log (n : ℝ) * c) := Real.exp_lt_exp.mpr hexp_lt
    _ = (n : ℝ) ^ c := (Real.rpow_def_of_pos hn_pos c).symm

/-- On `[2 ^ b, 2 ^ (b + 1))`, `Nat.log 2 n = b`. -/
lemma nat_log_two_eq_of_mem_Ico {b n : ℕ} (hn : n ∈ Ico (2 ^ b) (2 ^ (b + 1))) :
    Nat.log 2 n = b := by
  obtain ⟨h1, h2⟩ := mem_Ico.mp hn
  have hpos : n ≠ 0 := by
    have : 0 < 2 ^ b := by positivity
    omega
  have hle : b ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) h1
  have hlt : Nat.log 2 n < b + 1 := Nat.log_lt_of_lt_pow hpos h2
  omega

/-- **Korec's dyadic-shell shortcut theorem.** For every `c > Real.log 3 / Real.log 4` and every
`η > 0`, for all sufficiently large `b`, at most `η * 2 ^ b` integers `n ∈ [2 ^ b, 2 ^ (b + 1))`
fail `(T₁^[b] n : ℝ) < (n : ℝ) ^ c`. -/
theorem korec_dyadic_shell_T₁_lt_rpow {c : ℝ} (hc : Real.log 3 / Real.log 4 < c)
    (η : ℝ) (hη : 0 < η) :
    ∃ b₀ : ℕ, ∀ b ≥ b₀,
      (open Classical in
        (((Ico (2 ^ b) (2 ^ (b + 1))).filter
          (fun n => ¬ ((Collatz.T₁^[b] n : ℝ) < (n : ℝ) ^ c))).card : ℝ)) ≤
        η * (2 ^ b : ℝ) := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  -- Step 1: Choose integer slope parameter `m ≥ 1` so `c₀ < c`.
  set δ : ℝ := c - Real.log 3 / Real.log 4
  have hδ : 0 < δ := sub_pos.mpr hc
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt ((Real.log 3 / Real.log 2) / (2 * δ))
  set m : ℕ := m₀ + 1
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set c₀ : ℝ := ((m + 1 : ℝ) / (2 * m)) * (Real.log 3 / Real.log 2)
  have hc₀_gt : Real.log 3 / Real.log 4 < c₀ := by
    rw [log_four_eq_two_mul_log_two]
    have e1 : Real.log 3 / (2 * Real.log 2) = (1 / 2 : ℝ) * (Real.log 3 / Real.log 2) := by ring
    rw [e1]
    have hfrac : (1 / 2 : ℝ) < ((m : ℝ) + 1) / (2 * (m : ℝ)) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith
    exact mul_lt_mul_of_pos_right hfrac (div_pos hlog3 hlog2)
  have hc₀_lt : c₀ < c := by
    have hm_gt : (Real.log 3 / Real.log 2) / (2 * δ) < (m : ℝ) := by
      have : (m₀ : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : m₀ < m)
      exact lt_trans hm₀ this
    have hmul1 : Real.log 3 / Real.log 2 < (2 * (m : ℝ)) * δ := by
      have h := mul_lt_mul_of_pos_right hm_gt (by positivity : 0 < 2 * δ)
      rw [div_mul_cancel₀ _ (by positivity)] at h
      linarith
    have hdiv1 : (Real.log 3 / Real.log 2) / (2 * (m : ℝ)) < δ :=
      (div_lt_iff₀ (by positivity)).mpr (by linarith)
    have e2 : c₀ = Real.log 3 / Real.log 4 + (Real.log 3 / Real.log 2) / (2 * (m : ℝ)) := by
      dsimp [c₀]
      rw [log_four_eq_two_mul_log_two]
      field_simp [hlog2.ne', hm_pos.ne']
    linarith [hdiv1, e2]
  have hc₀_half : (1 / 2 : ℝ) ≤ c₀ :=
    le_of_lt (lt_trans half_lt_log_three_div_log_four hc₀_gt)
  -- Step 2: Choose suffix slack `M` so `36 * (35 / 36) ^ (M + 1) ≤ η / 2`.
  obtain ⟨M, hM⟩ := exists_nat_gt (35 * (72 / η))
  have hM_bound : 36 * (35 / 36 : ℝ) ^ (M + 1) ≤ η / 2 := by
    have hbern := bernoulli_36_35 (M + 1)
    have hM1 : (M : ℝ) < ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M < M + 1)
    have hgt : 72 / η < (36 / 35 : ℝ) ^ (M + 1) := by
      have h1 : 72 / η < (M : ℝ) / 35 := by
        have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 35)).mpr (by linarith [hM])
        linarith
      linarith
    have hprod : (35 / 36 : ℝ) ^ (M + 1) * (36 / 35 : ℝ) ^ (M + 1) = 1 := by
      rw [← mul_pow]; norm_num
    have hlt_inv : (35 / 36 : ℝ) ^ (M + 1) < η / 72 := by
      have h1 : (35 / 36 : ℝ) ^ (M + 1) * (72 / η) < 1 := by
        calc (35 / 36 : ℝ) ^ (M + 1) * (72 / η)
            < (35 / 36 : ℝ) ^ (M + 1) * (36 / 35 : ℝ) ^ (M + 1) :=
              mul_lt_mul_of_pos_left hgt (by positivity)
          _ = 1 := hprod
      have h2 := mul_lt_mul_of_pos_right h1 hη
      have e : (35 / 36 : ℝ) ^ (M + 1) * (72 / η) * η = (35 / 36 : ℝ) ^ (M + 1) * 72 := by
        rw [mul_assoc, div_mul_cancel₀ _ hη.ne']
      rw [e] at h2
      linarith
    linarith
  -- Step 3: Choose `b₀` large enough for Chebyshev (`m ^ 2 / b ≤ η / 2`) and `(2 + 3 ^ M) * n ^ c₀ < n ^ c`.
  set K : ℝ := 2 + (3 : ℝ) ^ M
  have hK : 0 < K := by positivity
  obtain ⟨b₁, hb₁⟩ := exists_nat_gt (2 * ((m : ℝ) ^ 2) / η)
  obtain ⟨b₂, hb₂⟩ := exists_nat_gt (Real.log K / (Real.log 2 * (c - c₀)))
  refine ⟨max 4 (max (b₁ + 1) (b₂ + 1)), fun b hb => ?_⟩
  have hb4 : 4 ≤ b := le_trans (le_max_left _ _) hb
  have hb₁_lt : b₁ < b := by
    have : b₁ + 1 ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hb
    omega
  have hb₂_lt : b₂ < b := by
    have : b₂ + 1 ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hb
    omega
  have hb_K : Real.log K < (b : ℝ) * (Real.log 2 * (c - c₀)) := by
    have h1 : Real.log K / (Real.log 2 * (c - c₀)) < (b : ℝ) :=
      lt_trans hb₂ (by exact_mod_cast hb₂_lt)
    have hpos_d : 0 < Real.log 2 * (c - c₀) := mul_pos hlog2 (sub_pos.mpr hc₀_lt)
    have h2 := mul_lt_mul_of_pos_right h1 hpos_d
    rwa [div_mul_cancel₀ _ hpos_d.ne'] at h2
  have hb_cheb : ((m : ℝ) ^ 2) / (b : ℝ) ≤ η / 2 := by
    have h1 : 2 * ((m : ℝ) ^ 2) / η < (b : ℝ) := lt_trans hb₁ (by exact_mod_cast hb₁_lt)
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have h2 := mul_lt_mul_of_pos_right h1 hη
    rw [div_mul_cancel₀ _ hη.ne'] at h2
    rw [div_le_iff₀ hb_pos]
    linarith
  -- Step 4: Every failing `n ∈ [2 ^ b, 2 ^ (b + 1))` maps mod `2 ^ b` into `BadSuffix M b` or `BadSlope`.
  set BadRes : Finset ℕ :=
    (range (2 ^ b)).filter (BadSuffix M b) ∪
      (range (2 ^ b)).filter (fun r => (m + 1) * b < 2 * m * oddCount r b)
  have hinj :
      ((Ico (2 ^ b) (2 ^ (b + 1))).filter
        (fun n => ¬ ((Collatz.T₁^[b] n : ℝ) < (n : ℝ) ^ c))).card ≤ BadRes.card := by
    refine card_le_card_of_injOn (fun n => n % 2 ^ b) ?_ ?_
    · intro n hn
      obtain ⟨hnI, hnot⟩ := mem_filter.mp hn
      obtain ⟨hn_lo, hn_hi⟩ := mem_Ico.mp hnI
      have hlt_mod : n % 2 ^ b < 2 ^ b := Nat.mod_lt _ (by positivity)
      by_contra hnotBad
      simp only [BadRes, mem_coe, mem_union, not_or] at hnotBad
      obtain ⟨hnotSuf, hnotSlope⟩ := hnotBad
      have hgoodSuf : ¬ BadSuffix M b (n % 2 ^ b) := fun hs =>
        hnotSuf (mem_filter.mpr ⟨mem_range.mpr hlt_mod, hs⟩)
      have hgoodSlope : 2 * m * oddCount n b ≤ (m + 1) * b := by
        have hmod : n % 2 ^ b ≡ n [MOD 2 ^ b] := Nat.mod_modEq n (2 ^ b)
        rw [← oddCount_eq_of_modEq hmod]
        by_contra hcon
        exact hnotSlope (mem_filter.mpr ⟨mem_range.mpr hlt_mod, by omega⟩)
      -- Affine upper bound on `T₁^[b] n`
      have hnum : numer n b ≤ b * 3 ^ M * 2 ^ b := numer_le_of_not_badSuffix hgoodSuf
      have haff : 2 ^ b * T₁^[b] n ≤ 2 ^ b * (2 * 3 ^ oddCount n b + b * 3 ^ M) := by
        rw [two_pow_mul_iterate]
        have hn_le : n ≤ 2 * 2 ^ b := by rw [pow_succ] at hn_hi; omega
        calc 3 ^ oddCount n b * n + numer n b
            ≤ 3 ^ oddCount n b * (2 * 2 ^ b) + b * 3 ^ M * 2 ^ b :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hn_le) hnum
          _ = 2 ^ b * (2 * 3 ^ oddCount n b + b * 3 ^ M) := by ring
      have hT₁_le : T₁^[b] n ≤ 2 * 3 ^ oddCount n b + b * 3 ^ M :=
        Nat.le_of_mul_le_mul_left haff (by positivity)
      have hT₁_real : (T₁^[b] n : ℝ) ≤ 2 * (3 : ℝ) ^ oddCount n b + (b : ℝ) * (3 : ℝ) ^ M := by
        exact_mod_cast hT₁_le
      have h3_rpow : ((3 : ℝ) ^ oddCount n b) ≤ (n : ℝ) ^ c₀ :=
        three_pow_le_rpow_of_slope hm1 hn_lo hgoodSlope
      have hb_rpow : (b : ℝ) ≤ (n : ℝ) ^ c₀ :=
        nat_le_rpow_of_half_le hb4 hn_lo hc₀_half
      have hT₁_K : (T₁^[b] n : ℝ) ≤ K * (n : ℝ) ^ c₀ := by
        dsimp [K]
        have h3M_pos : (0 : ℝ) ≤ (3 : ℝ) ^ M := by positivity
        nlinarith [hT₁_real, h3_rpow, mul_le_mul_of_nonneg_right hb_rpow h3M_pos]
      have hK_lt : K * (n : ℝ) ^ c₀ < (n : ℝ) ^ c :=
        const_mul_rpow_lt_rpow hK hc₀_lt hn_lo hb_K
      exact hnot (lt_of_le_of_lt hT₁_K hK_lt)
    · intro x hx y hy hxy
      have he : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [pow_succ]; ring
      have hxI : x ∈ Ico (2 ^ b) (2 ^ b + 2 ^ b) := by rw [← he]; exact (mem_filter.mp hx).1
      have hyI : y ∈ Ico (2 ^ b) (2 ^ b + 2 ^ b) := by rw [← he]; exact (mem_filter.mp hy).1
      exact Terras.eq_of_mod_eq_of_mem_Ico hxI hyI hxy
  -- Step 5: Sum the two exception bounds.
  have hBad_card :
      (BadRes.card : ℝ) ≤
        (((range (2 ^ b)).filter (BadSuffix M b)).card : ℝ) +
          (((range (2 ^ b)).filter (fun r => (m + 1) * b < 2 * m * oddCount r b)).card : ℝ) := by
    exact_mod_cast card_union_le _ _
  have hSlope_real :
      (((range (2 ^ b)).filter (fun r => (m + 1) * b < 2 * m * oddCount r b)).card : ℝ) ≤
        (η / 2) * (2 ^ b : ℝ) := by
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hnat :
        (((range (2 ^ b)).filter (fun r => (m + 1) * b < 2 * m * oddCount r b)).card : ℝ) *
          (b : ℝ) ≤ (m : ℝ) ^ 2 * (2 ^ b : ℝ) := by
      exact_mod_cast card_upper_slope_mul_le m b
    have hdiv :
        (((range (2 ^ b)).filter (fun r => (m + 1) * b < 2 * m * oddCount r b)).card : ℝ) ≤
          (((m : ℝ) ^ 2) / (b : ℝ)) * (2 ^ b : ℝ) := by
      have h1 : (((range (2 ^ b)).filter
          (fun r => (m + 1) * b < 2 * m * oddCount r b)).card : ℝ) ≤
            ((m : ℝ) ^ 2 * (2 ^ b : ℝ)) / (b : ℝ) :=
        (le_div_iff₀ hb_pos).mpr hnat
      simpa [div_mul_eq_mul_div] using h1
    exact le_trans hdiv (mul_le_mul_of_nonneg_right hb_cheb (by positivity))
  have hSuf_real :
      (((range (2 ^ b)).filter (BadSuffix M b)).card : ℝ) ≤ (η / 2) * (2 ^ b : ℝ) :=
    le_trans (card_badSuffix_le M b) (mul_le_mul_of_nonneg_right hM_bound (by positivity))
  have hinj_real :
      (((Ico (2 ^ b) (2 ^ (b + 1))).filter
        (fun n => ¬ ((Collatz.T₁^[b] n : ℝ) < (n : ℝ) ^ c))).card : ℝ) ≤ (BadRes.card : ℝ) := by
    exact_mod_cast hinj
  linarith [hinj_real, hBad_card, hSuf_real, hSlope_real]

/-- **Korec (1994), shortcut `⌊log₂ n⌋`-step form.** For every `c > Real.log 3 / Real.log 4`,
the set of `n` satisfying `(T₁^[Nat.log 2 n] n : ℝ) < (n : ℝ) ^ c` has natural density one. -/
theorem korec_T₁_log2_lt_rpow_density {c : ℝ} (hc : Real.log 3 / Real.log 4 < c) :
    open Classical in
    Collatz.NaturalDensityOne (fun n : ℕ => (Collatz.T₁^[Nat.log 2 n] n : ℝ) < (n : ℝ) ^ c) := by
  classical
  apply naturalDensityOne_of_dyadic_shells
  intro η hη
  obtain ⟨b₀, hb₀⟩ := korec_dyadic_shell_T₁_lt_rpow hc η hη
  refine ⟨b₀, fun b hb => ?_⟩
  have heq :
      (Ico (2 ^ b) (2 ^ (b + 1))).filter
        (fun n => ¬ ((Collatz.T₁^[Nat.log 2 n] n : ℝ) < (n : ℝ) ^ c)) =
      (Ico (2 ^ b) (2 ^ (b + 1))).filter
        (fun n => ¬ ((Collatz.T₁^[b] n : ℝ) < (n : ℝ) ^ c)) := by
    refine filter_congr fun n hn => ?_
    rw [nat_log_two_eq_of_mem_Ico hn]
  rw [heq]
  exact hb₀ b hb

/-- **Korec's Theorem (1994) — All-Exponent Natural-Density Theorem.**
For every exponent `c > Real.log 3 / Real.log 4` (`≈ 0.79248125`), almost all integers `n`
in natural density have a Collatz iterate `T^[k] n < n ^ c`. -/
theorem korec_iterate_lt_rpow_density {c : ℝ} (hc : Real.log 3 / Real.log 4 < c) :
    open Classical in
    Collatz.NaturalDensityOne (fun n : ℕ => ∃ k : ℕ, (Collatz.T^[k] n : ℝ) < (n : ℝ) ^ c) := by
  classical
  refine naturalDensityOne_mono (korec_T₁_log2_lt_rpow_density hc) ?_
  intro n hn
  obtain ⟨k, _, hkeq⟩ := exists_iterate_T_eq_iterate_T₁ (Nat.log 2 n) n
  exact ⟨k, by rw [hkeq]; exact hn⟩

/-- **Korec's Theorem (1994) — `orbitMin` Form.**
For every exponent `c > Real.log 3 / Real.log 4`, almost all integers `n` in natural density
satisfy `(orbitMin n : ℝ) < (n : ℝ) ^ c`. -/
theorem korec_orbitMin_lt_rpow_density {c : ℝ} (hc : Real.log 3 / Real.log 4 < c) :
    open Classical in
    Collatz.NaturalDensityOne (fun n : ℕ => (Collatz.orbitMin n : ℝ) < (n : ℝ) ^ c) := by
  classical
  refine naturalDensityOne_mono (korec_iterate_lt_rpow_density hc) ?_
  intro n ⟨k, hk⟩
  have hle : Collatz.orbitMin n ≤ Collatz.T^[k] n := Nat.sInf_le ⟨k, rfl⟩
  have hle_real : (Collatz.orbitMin n : ℝ) ≤ (Collatz.T^[k] n : ℝ) := by exact_mod_cast hle
  exact lt_of_le_of_lt hle_real hk

/-! ## Part 2: Sharpness of Korec's `log 3 / log 4` Barrier at `k = ⌊log₂ n⌋` -/

/-- **Generalized lower-tail Chebyshev bound** at slope `(m - 1) / (2 m)`. -/
theorem card_lower_slope_mul_le {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ((range (2 ^ k)).filter (fun r => 2 * m * oddCount r k < (m - 1) * k)).card * k ≤
      m ^ 2 * 2 ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hkpos : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  have h1 : ∀ r ∈ (range (2 ^ k)).filter (fun r => 2 * m * oddCount r k < (m - 1) * k),
      (k : ℤ) ^ 2 ≤ (m : ℤ) ^ 2 * (2 * (oddCount r k : ℤ) - (k : ℤ)) ^ 2 := by
    intro r hr
    have hlt_nat := (mem_filter.mp hr).2
    have hlt : 2 * (m : ℤ) * (oddCount r k : ℤ) < ((m : ℤ) - 1) * (k : ℤ) := by
      have hcast : (((m - 1 : ℕ) * k : ℕ) : ℤ) = ((m : ℤ) - 1) * (k : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_sub hm, Nat.cast_one]
      rw [← hcast]
      exact_mod_cast hlt_nat
    have hx : (k : ℤ) ≤ (m : ℤ) * ((k : ℤ) - 2 * (oddCount r k : ℤ)) := by linarith
    have hsq := mul_le_mul hx hx hkpos.le (by linarith)
    calc (k : ℤ) ^ 2 = (k : ℤ) * (k : ℤ) := by ring
      _ ≤ (m : ℤ) * ((k : ℤ) - 2 * (oddCount r k : ℤ)) *
            ((m : ℤ) * ((k : ℤ) - 2 * (oddCount r k : ℤ))) := hsq
      _ = (m : ℤ) ^ 2 * (2 * (oddCount r k : ℤ) - (k : ℤ)) ^ 2 := by ring
  have h2 :
      (((range (2 ^ k)).filter (fun r => 2 * m * oddCount r k < (m - 1) * k)).card : ℤ) *
        (k : ℤ) ^ 2 ≤ (m : ℤ) ^ 2 * ((k : ℤ) * 2 ^ k) := by
    calc (((range (2 ^ k)).filter (fun r => 2 * m * oddCount r k < (m - 1) * k)).card : ℤ) *
            (k : ℤ) ^ 2
        = ∑ _r ∈ (range (2 ^ k)).filter (fun r => 2 * m * oddCount r k < (m - 1) * k),
            (k : ℤ) ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ (range (2 ^ k)).filter (fun r => 2 * m * oddCount r k < (m - 1) * k),
            (m : ℤ) ^ 2 * (2 * (oddCount r k : ℤ) - (k : ℤ)) ^ 2 := sum_le_sum h1
      _ ≤ ∑ r ∈ range (2 ^ k),
            (m : ℤ) ^ 2 * (2 * (oddCount r k : ℤ) - (k : ℤ)) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ = (m : ℤ) ^ 2 * ((k : ℤ) * 2 ^ k) := by rw [← mul_sum, Terras.sum_sq_oddCount]
  have h3 :
      (((range (2 ^ k)).filter (fun r => 2 * m * oddCount r k < (m - 1) * k)).card : ℤ) *
        (k : ℤ) * (k : ℤ) ≤ (m : ℤ) ^ 2 * 2 ^ k * (k : ℤ) := by nlinarith [h2]
  exact_mod_cast le_of_mul_le_mul_right h3 hkpos

/-- On `[2 ^ k, 2 ^ (k + 1))`, `3 ^ oddCount n k ≤ T₁^[k] n`. -/
lemma three_pow_oddCount_le_iterate {k n : ℕ} (hn : 2 ^ k ≤ n) :
    3 ^ oddCount n k ≤ T₁^[k] n := by
  have haff := two_pow_mul_iterate n k
  have hle : 2 ^ k * 3 ^ oddCount n k ≤ 2 ^ k * T₁^[k] n := by
    rw [haff]
    calc 2 ^ k * 3 ^ oddCount n k
        = 3 ^ oddCount n k * 2 ^ k := mul_comm _ _
      _ ≤ 3 ^ oddCount n k * n := Nat.mul_le_mul_left _ hn
      _ ≤ 3 ^ oddCount n k * n + numer n k := Nat.le_add_right _ _
  exact Nat.le_of_mul_le_mul_left hle (by positivity)

/-- **Sharpness of Korec's `log 3 / log 4` barrier on dyadic shells (`1 - O(1 / k)` quantitative form).**
For every `c < Real.log 3 / Real.log 4`, there exist `C > 0` and `k₀` such that for all `k ≥ k₀`,
at most `C * 2 ^ k / k` integers `n ∈ [2 ^ k, 2 ^ (k + 1))` fail `(n : ℝ) ^ c < (T₁^[k] n : ℝ)`.
Thus `k = ⌊log₂ n⌋` shortcut steps cannot push typical trajectories below `n ^ (log 3 / log 4 - δ)`. -/
theorem korec_shell_lower_barrier_mul_le {c : ℝ} (hc : c < Real.log 3 / Real.log 4) :
    ∃ (C k₀ : ℕ), 0 < C ∧ ∀ k ≥ k₀,
      (open Classical in
        ((Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun n : ℕ => ¬ ((n : ℝ) ^ c < (Collatz.T₁^[k] n : ℝ)))).card) * k ≤ C * 2 ^ k := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set δ : ℝ := Real.log 3 / Real.log 4 - c
  have hδ : 0 < δ := sub_pos.mpr hc
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt ((Real.log 3 / Real.log 2) / (2 * δ))
  set m : ℕ := max m₀ 2 + 1
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set c₁ : ℝ := (((m : ℝ) - 1) / (2 * (m : ℝ))) * (Real.log 3 / Real.log 2)
  have hc_lt_c₁ : c < c₁ := by
    have hm_gt : (Real.log 3 / Real.log 2) / (2 * δ) < (m : ℝ) := by
      have h1 : m₀ < m := by omega
      exact lt_trans hm₀ (by exact_mod_cast h1)
    have hmul1 : Real.log 3 / Real.log 2 < (2 * (m : ℝ)) * δ := by
      have h := mul_lt_mul_of_pos_right hm_gt (by positivity : 0 < 2 * δ)
      rw [div_mul_cancel₀ _ (by positivity)] at h
      linarith
    have hdiv1 : (Real.log 3 / Real.log 2) / (2 * (m : ℝ)) < δ :=
      (div_lt_iff₀ (by positivity)).mpr (by linarith)
    have e2 : c₁ = Real.log 3 / Real.log 4 - (Real.log 3 / Real.log 2) / (2 * (m : ℝ)) := by
      dsimp [c₁]
      rw [log_four_eq_two_mul_log_two]
      field_simp [hlog2.ne', hm_pos.ne']
    linarith [hdiv1, e2]
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (|c| / (c₁ - c))
  refine ⟨m ^ 2, k₀ + 1, by positivity, fun k hk => ?_⟩
  have hk_gt : |c| < (k : ℝ) * (c₁ - c) := by
    have h1 : |c| / (c₁ - c) < (k : ℝ) :=
      lt_trans hk₀ (by exact_mod_cast (by omega : k₀ < k))
    have hpos_d : 0 < c₁ - c := sub_pos.mpr hc_lt_c₁
    have h2 := mul_lt_mul_of_pos_right h1 hpos_d
    rwa [div_mul_cancel₀ _ hpos_d.ne'] at h2
  have hle_card :
      ((Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun n : ℕ => ¬ ((n : ℝ) ^ c < (Collatz.T₁^[k] n : ℝ)))).card ≤
      ((range (2 ^ k)).filter (fun r => 2 * m * oddCount r k < (m - 1) * k)).card := by
    refine card_le_card_of_injOn (fun n => n % 2 ^ k) ?_ ?_
    · intro n hn
      obtain ⟨hnI, hnot⟩ := mem_filter.mp hn
      obtain ⟨hn_lo, hn_hi⟩ := mem_Ico.mp hnI
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
      by_contra hgood
      dsimp at hgood
      have hmod : n % 2 ^ k ≡ n [MOD 2 ^ k] := Nat.mod_modEq n (2 ^ k)
      have hslope : (m - 1) * k ≤ 2 * m * oddCount n k := by
        rw [← oddCount_eq_of_modEq hmod]; omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have : 0 < 2 ^ k := by positivity
        exact_mod_cast lt_of_lt_of_le this hn_lo
      have hlog_lo : (k : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
        have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)
          (by exact_mod_cast hn_lo : ((2 : ℝ) ^ k) ≤ (n : ℝ))
        rwa [Real.log_pow] at h1
      have hlog_hi : Real.log (n : ℝ) ≤ ((k : ℝ) + 1) * Real.log 2 := by
        have h1 := Real.log_le_log hn_pos
          (le_of_lt (by exact_mod_cast hn_hi : (n : ℝ) < (2 : ℝ) ^ (k + 1)))
        rw [Real.log_pow] at h1
        push_cast at h1
        exact h1
      -- Unified bound `Real.log n * c ≤ k * log 2 * c + |c| * log 2` for every sign of `c`
      have hlog_c : Real.log (n : ℝ) * c ≤ (k : ℝ) * Real.log 2 * c + |c| * Real.log 2 := by
        rcases le_or_gt 0 c with hc0 | hc0
        · have h1 : Real.log (n : ℝ) * c ≤ (((k : ℝ) + 1) * Real.log 2) * c :=
            mul_le_mul_of_nonneg_right hlog_hi hc0
          have habs : c ≤ |c| := le_abs_self c
          nlinarith [h1, habs, hlog2]
        · have h1 : Real.log (n : ℝ) * c ≤ ((k : ℝ) * Real.log 2) * c :=
            mul_le_mul_of_nonpos_right hlog_lo hc0.le
          have habs : 0 ≤ |c| := abs_nonneg c
          nlinarith [h1, habs, hlog2]
      have hslope_real : (((m : ℝ) - 1) * (k : ℝ)) ≤ 2 * (m : ℝ) * (oddCount n k : ℝ) := by
        have hcast : (((m - 1 : ℕ) * k : ℕ) : ℝ) = ((m : ℝ) - 1) * (k : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_sub hm1, Nat.cast_one]
        rw [← hcast]
        exact_mod_cast hslope
      have hexp_c₁ : (k : ℝ) * Real.log 2 * c₁ ≤ (oddCount n k : ℝ) * Real.log 3 := by
        have h1 : (((m : ℝ) - 1) * (k : ℝ)) / (2 * (m : ℝ)) ≤ (oddCount n k : ℝ) :=
          (div_le_iff₀ (by positivity)).mpr (by linarith)
        have h2 := mul_le_mul_of_nonneg_right h1 hlog3.le
        have e : (((m : ℝ) - 1) * (k : ℝ) / (2 * (m : ℝ))) * Real.log 3 =
            (k : ℝ) * Real.log 2 * c₁ := by
          dsimp [c₁]
          field_simp [hlog2.ne', hm_pos.ne']
        linarith
      have hexp_lt : Real.log (n : ℝ) * c < (oddCount n k : ℝ) * Real.log 3 := by
        have h1 : (k : ℝ) * Real.log 2 * c + |c| * Real.log 2 < (k : ℝ) * Real.log 2 * c₁ := by
          nlinarith [hk_gt, hlog2]
        linarith [hlog_c, h1, hexp_c₁]
      have hpow_lt : (n : ℝ) ^ c < ((3 : ℝ) ^ oddCount n k) := by
        rw [Real.rpow_def_of_pos hn_pos]
        have eR : (3 : ℝ) ^ oddCount n k = Real.exp ((oddCount n k : ℝ) * Real.log 3) := by
          conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3), ← Real.exp_nat_mul]
        rw [eR]
        exact Real.exp_lt_exp.mpr hexp_lt
      have hT₁_ge : ((3 : ℝ) ^ oddCount n k) ≤ (T₁^[k] n : ℝ) := by
        exact_mod_cast three_pow_oddCount_le_iterate hn_lo
      exact hnot (lt_of_lt_of_le hpow_lt hT₁_ge)
    · intro x hx y hy hxy
      have he : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
      have hxI : x ∈ Ico (2 ^ k) (2 ^ k + 2 ^ k) := by rw [← he]; exact (mem_filter.mp hx).1
      have hyI : y ∈ Ico (2 ^ k) (2 ^ k + 2 ^ k) := by rw [← he]; exact (mem_filter.mp hy).1
      exact Terras.eq_of_mod_eq_of_mem_Ico hxI hyI hxy
  exact le_trans (Nat.mul_le_mul_right k hle_card) (card_lower_slope_mul_le hm1 k)

/-- **Natural-density-one lower barrier at `k = ⌊log₂ n⌋`.** For every `c < Real.log 3 / Real.log 4`,
almost all integers `n` in natural density satisfy `(n : ℝ) ^ c < (T₁^[Nat.log 2 n] n : ℝ)`. -/
theorem korec_log2_lower_barrier_density {c : ℝ} (hc : c < Real.log 3 / Real.log 4) :
    open Classical in
    Collatz.NaturalDensityOne (fun n : ℕ => (n : ℝ) ^ c < (Collatz.T₁^[Nat.log 2 n] n : ℝ)) := by
  classical
  apply naturalDensityOne_of_dyadic_shells
  intro η hη
  obtain ⟨C, k₀, _, hCk₀⟩ := korec_shell_lower_barrier_mul_le hc
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt ((C : ℝ) / η)
  refine ⟨max k₀ (k₁ + 1), fun k hk => ?_⟩
  have hk_k₀ : k₀ ≤ k := le_trans (le_max_left _ _) hk
  have hk_k₁ : k₁ < k := by
    have : k₁ + 1 ≤ k := le_trans (le_max_right _ _) hk
    omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hCη : (C : ℝ) / (k : ℝ) ≤ η := by
    have h1 : (C : ℝ) / η < (k : ℝ) := lt_trans hk₁ (by exact_mod_cast hk_k₁)
    have h2 := mul_lt_mul_of_pos_right h1 hη
    rw [div_mul_cancel₀ _ hη.ne'] at h2
    exact (div_le_iff₀ hk_pos).mpr (by linarith)
  have heq :
      (Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun n : ℕ => ¬ ((n : ℝ) ^ c < (Collatz.T₁^[Nat.log 2 n] n : ℝ))) =
      (Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun n : ℕ => ¬ ((n : ℝ) ^ c < (Collatz.T₁^[k] n : ℝ))) := by
    refine filter_congr fun n hn => ?_
    rw [nat_log_two_eq_of_mem_Ico hn]
  rw [heq]
  have hnat :
      (((Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun n : ℕ => ¬ ((n : ℝ) ^ c < (Collatz.T₁^[k] n : ℝ)))).card : ℝ) * (k : ℝ) ≤
      (C : ℝ) * (2 ^ k : ℝ) := by
    exact_mod_cast hCk₀ k hk_k₀
  have hdiv :
      (((Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun n : ℕ => ¬ ((n : ℝ) ^ c < (Collatz.T₁^[k] n : ℝ)))).card : ℝ) ≤
      ((C : ℝ) / (k : ℝ)) * (2 ^ k : ℝ) := by
    have h1 := (le_div_iff₀ hk_pos).mpr hnat
    simpa [div_mul_eq_mul_div] using h1
  exact le_trans hdiv (mul_le_mul_of_nonneg_right hCη (by positivity))

/-! ## Part 3: Davis's Exact `k = 12` Certificates (`pilot-davis-2`) -/

/-- Simple `ℕ`/`Bool` counter over `0, …, N - 1` for fast `decide +kernel` evaluation. -/
def countTrue (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => countTrue p n + if p n then 1 else 0

lemma card_filter_range_eq_countTrue (P : ℕ → Prop) [DecidablePred P] (p : ℕ → Bool)
    (hp : ∀ r, p r = true ↔ P r) (N : ℕ) :
    ((range N).filter P).card = countTrue p N := by
  induction N with
  | zero => rfl
  | succ N ih =>
      rw [range_add_one, filter_insert]
      split_ifs with hP
      · have hpt : p N = true := (hp N).mpr hP
        rw [card_insert_of_notMem (by simp), ih, countTrue, hpt]
        simp [Nat.add_comm]
      · have hpf : p N = false := Bool.eq_false_iff.mpr fun ht => hP ((hp N).mp ht)
        rw [ih, countTrue, hpf]
        simp

/-- Structural `Bool` evaluator checking whether some prefix `1 ≤ j ≤ rem` satisfies
`3 ^ oddCount cur j * p3 < 2 ^ j * p2`. -/
def hasContractingAux (cur p3 p2 : ℕ) : ℕ → Bool
  | 0 => false
  | rem + 1 =>
      let p3' := if cur % 2 = 0 then p3 else 3 * p3
      let p2' := 2 * p2
      let cur' := T₁ cur
      decide (p3' < p2') || hasContractingAux cur' p3' p2' rem

lemma hasContractingAux_eq_true_iff (cur p3 p2 rem : ℕ) :
    hasContractingAux cur p3 p2 rem = true ↔
      ∃ j, 1 ≤ j ∧ j ≤ rem ∧ 3 ^ oddCount cur j * p3 < 2 ^ j * p2 := by
  induction rem generalizing cur p3 p2 with
  | zero =>
      simp only [hasContractingAux, Bool.false_eq_true, false_iff]
      rintro ⟨j, hj1, hj0, _⟩
      omega
  | succ rem ih =>
      simp only [hasContractingAux, Bool.or_eq_true, decide_eq_true_eq, ih]
      have hp3 : (if cur % 2 = 0 then p3 else 3 * p3) = 3 ^ (cur % 2) * p3 := by
        rcases Nat.mod_two_eq_zero_or_one cur with h | h <;> simp [h]
      rw [hp3]
      constructor
      · rintro (h1 | ⟨k, hk1, hk2, hk3⟩)
        · refine ⟨1, le_refl 1, by omega, ?_⟩
          simpa [oddCount_one] using h1
        · refine ⟨k + 1, by omega, by omega, ?_⟩
          rw [oddCount_succ_left, pow_add, pow_succ]
          linarith
      · rintro ⟨j, hj1, hj2, hj3⟩
        rcases Nat.eq_or_lt_of_le hj1 with rfl | hgt
        · left
          simpa [oddCount_one] using hj3
        · right
          refine ⟨j - 1, by omega, by omega, ?_⟩
          have hj_eq : j - 1 + 1 = j := by omega
          rw [← hj_eq, oddCount_succ_left, pow_add, pow_succ] at hj3
          linarith

lemma hasContracting12_iff (r : ℕ) :
    hasContractingAux r 1 1 12 = true ↔
      ∃ i ∈ Icc 1 12, 3 ^ oddCount r i < 2 ^ i := by
  rw [hasContractingAux_eq_true_iff]
  simp [mem_Icc, and_assoc]

lemma countTrue_hasContracting12 :
    countTrue (fun r => hasContractingAux r 1 1 12) 4096 = 3870 := by
  decide +kernel

/-- **Davis's mod-4096 shortcut certificate (`3870 / 4096`).**
Exactly `3870` of the `4096` residue classes `r ∈ Finset.range 4096` have a contracting shortcut
prefix `1 ≤ i ≤ 12` with `3 ^ oddCount r i < 2 ^ i`. -/
theorem davis_mod4096_shortcut_descend_card :
    ((Finset.range 4096).filter
      (fun r => ∃ i ∈ Finset.Icc 1 12, 3 ^ Collatz.Cycles.oddCount r i < 2 ^ i)).card = 3870 := by
  rw [card_filter_range_eq_countTrue _ (fun r => hasContractingAux r 1 1 12) hasContracting12_iff]
  exact countTrue_hasContracting12

/-- **Davis's mod-4096 non-contracting survivor count (`226 / 4096`).**
Exactly `226` residue classes modulo `4096` satisfy `2 ^ i ≤ 3 ^ oddCount r i` for all `1 ≤ i ≤ 12`. -/
theorem davis_mod4096_shortcut_survivor_card :
    ((Finset.range 4096).filter
      (fun r => ∀ i ∈ Finset.Icc 1 12, 2 ^ i ≤ 3 ^ Collatz.Cycles.oddCount r i)).card = 226 := by
  set P : ℕ → Prop := fun r => ∃ i ∈ Finset.Icc 1 12, 3 ^ Collatz.Cycles.oddCount r i < 2 ^ i
  have hcomp :
      (Finset.range 4096).filter
        (fun r => ∀ i ∈ Finset.Icc 1 12, 2 ^ i ≤ 3 ^ Collatz.Cycles.oddCount r i) =
      (Finset.range 4096).filter (fun r => ¬ P r) := by
    refine filter_congr fun r _ => ?_
    dsimp [P]
    simp only [not_exists, not_and, not_lt]
  rw [hcomp]
  have hsum : ((range 4096).filter P).card + ((range 4096).filter (fun r => ¬ P r)).card = 4096 := by
    rw [card_filter, card_filter, ← sum_add_distrib]
    have hone : ∀ r ∈ range 4096, ((if P r then 1 else 0) + (if ¬ P r then 1 else 0) : ℕ) = 1 := by
      intro r _
      by_cases hp : P r <;> simp [hp]
    rw [sum_congr rfl hone]
    simp
  have h3870 : ((range 4096).filter P).card = 3870 := davis_mod4096_shortcut_descend_card
  omega

/-- **Uniform `4096`-interval stopping-time certificate.**
Among any `4096` consecutive integers `[a, a + 4096)` with `a ≥ 3 ^ 12`, at least `3870` have
finite stopping time (`stoppingTime n < ⊤`). -/
theorem davis_interval4096_stoppingTime_card (a : ℕ) (ha : 3 ^ 12 ≤ a) :
    3870 ≤ (open Classical in
      ((Finset.Ico a (a + 4096)).filter (fun n => Collatz.stoppingTime n < ⊤)).card) := by
  classical
  rw [← davis_mod4096_shortcut_descend_card]
  let lift (r : ℕ) : ℕ := a + (r + 4096 - a % 4096) % 4096
  have hlift_mod : ∀ r < 4096, lift r % 4096 = r := by
    intro r hr
    dsimp [lift]
    have ha_mod : a % 4096 < 4096 := Nat.mod_lt a (by norm_num)
    have hsum : a % 4096 + (r + 4096 - a % 4096) = r + 4096 := by omega
    calc (a + (r + 4096 - a % 4096) % 4096) % 4096
        = (a % 4096 + ((r + 4096 - a % 4096) % 4096) % 4096) % 4096 := Nat.add_mod _ _ 4096
      _ = ((a % 4096) % 4096 + (r + 4096 - a % 4096) % 4096) % 4096 := by
            rw [Nat.mod_mod, Nat.mod_eq_of_lt ha_mod]
      _ = (a % 4096 + (r + 4096 - a % 4096)) % 4096 := (Nat.add_mod _ _ 4096).symm
      _ = (r + 4096) % 4096 := by rw [hsum]
      _ = r := by omega
  refine card_le_card_of_injOn lift ?_ ?_
  · intro r hr
    obtain ⟨hr_range, i, hi_Icc, hcontr⟩ := mem_filter.mp hr
    have hr_lt : r < 4096 := mem_range.mp hr_range
    obtain ⟨hi1, hi2⟩ := mem_Icc.mp hi_Icc
    have hlt_shift : (r + 4096 - a % 4096) % 4096 < 4096 := Nat.mod_lt _ (by norm_num)
    have hmem_Ico : lift r ∈ Ico a (a + 4096) := mem_Ico.mpr ⟨by dsimp [lift]; omega, by dsimp [lift]; omega⟩
    refine mem_filter.mpr ⟨hmem_Ico, ?_⟩
    have hn_ge : 3 ^ i ≤ lift r :=
      le_trans (Nat.pow_le_pow_right (by norm_num) hi2) (le_trans ha (mem_Ico.mp hmem_Ico).1)
    have hdvd : 2 ^ i ∣ 4096 := by
      have h4096 : (4096 : ℕ) = 2 ^ 12 := by norm_num
      rw [h4096]
      exact Nat.pow_dvd_pow 2 hi2
    have hmod_4096 : lift r ≡ r [MOD 4096] := by
      unfold Nat.ModEq
      rw [hlift_mod r hr_lt, Nat.mod_eq_of_lt hr_lt]
    have hmod_2i : lift r % 2 ^ i ≡ r [MOD 2 ^ i] :=
      (Nat.mod_modEq (lift r) (2 ^ i)).trans (Nat.ModEq.of_dvd hdvd hmod_4096)
    have hcontr_lift : 3 ^ oddCount (lift r % 2 ^ i) i < 2 ^ i := by
      rwa [oddCount_eq_of_modEq hmod_2i]
    exact Terras.stoppingTime_lt_top_of_T₁ (by omega : 0 < i)
      (Terras.iterate_lt_of_contracting hn_ge hcontr_lift)
  · intro r₁ hr₁ r₂ hr₂ heq
    have h1 := hlift_mod r₁ (mem_range.mp (mem_filter.mp hr₁).1)
    have h2 := hlift_mod r₂ (mem_range.mp (mem_filter.mp hr₂).1)
    rw [heq] at h1
    exact h1.symm.trans h2

/-- Structural `Bool` evaluator checking whether `T^[j] cur < n₀` for some `1 ≤ j ≤ rem`. -/
def ordDescendsAux (n₀ cur : ℕ) : ℕ → Bool
  | 0 => false
  | rem + 1 =>
      let cur' := T cur
      decide (cur' < n₀) || ordDescendsAux n₀ cur' rem

lemma ordDescendsAux_eq_true_iff (n₀ cur rem : ℕ) :
    ordDescendsAux n₀ cur rem = true ↔
      ∃ j, 1 ≤ j ∧ j ≤ rem ∧ T^[j] cur < n₀ := by
  induction rem generalizing cur with
  | zero =>
      simp only [ordDescendsAux, Bool.false_eq_true, false_iff]
      rintro ⟨j, hj1, hj0, _⟩
      omega
  | succ rem ih =>
      simp only [ordDescendsAux, Bool.or_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro (h1 | ⟨k, hk1, hk2, hk3⟩)
        · exact ⟨1, le_refl 1, by omega, h1⟩
        · refine ⟨k + 1, by omega, by omega, ?_⟩
          rwa [Function.iterate_succ_apply]
      · rintro ⟨j, hj1, hj2, hj3⟩
        rcases Nat.eq_or_lt_of_le hj1 with rfl | hgt
        · exact Or.inl hj3
        · right
          refine ⟨j - 1, by omega, by omega, ?_⟩
          have hj_eq : j - 1 + 1 = j := by omega
          rw [← hj_eq, Function.iterate_succ_apply] at hj3
          exact hj3

lemma ordDescends12_iff (r : ℕ) :
    ordDescendsAux (4096 + r) (4096 + r) 12 = true ↔
      ∃ i ∈ Icc 1 12, Collatz.T^[i] (4096 + r) < 4096 + r := by
  rw [ordDescendsAux_eq_true_iff]
  simp [mem_Icc, and_assoc]

lemma countTrue_ordDescends12 :
    countTrue (fun r => ordDescendsAux (4096 + r) (4096 + r) 12) 4096 = 3680 := by
  decide +kernel

/-- **Ordinary-step mod-4096 descent count at `2 ^ 12 + r` (`3680 / 4096`).**
Exactly `3680` of the `4096` starts `4096 + r` (`r ∈ Finset.range 4096`) drop below `4096 + r`
within `1 ≤ i ≤ 12` steps of the ordinary Collatz map `T`, formally resolving the `3870` (shortcut
map `T₁`) vs `3680` (ordinary map `T`) convention discrepancy in `experiments/pilot-davis-2/RESULT.md`. -/
theorem davis_mod4096_ordinary_descend_card :
    ((Finset.range 4096).filter
      (fun r : ℕ => ∃ i ∈ Finset.Icc (1 : ℕ) 12,
        Collatz.T^[i] ((4096 : ℕ) + r) < (4096 : ℕ) + r)).card = 3680 := by
  rw [card_filter_range_eq_countTrue
    (fun r : ℕ => ∃ i ∈ Finset.Icc 1 12, Collatz.T^[i] ((4096 : ℕ) + r) < (4096 : ℕ) + r)
    (fun r => ordDescendsAux (4096 + r) (4096 + r) 12) ordDescends12_iff]
  exact countTrue_ordDescends12

end KorecDensity
end Collatz
