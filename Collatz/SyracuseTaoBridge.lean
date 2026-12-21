import Collatz.Statements
import Collatz.KorecDensity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Syracuse Geometric-Cylinder Calculus, Korec Log-Density Bridge, and `Collatz.Tao` Equivalence

This file establishes three components bridging the Syracuse 2-adic valuation calculus of
Tao (2019/2022), Korec's (1994) all-exponent natural-density theorem (`Collatz/KorecDensity.lean`),
and the project's target statement `Collatz.Tao` (`Collatz/Statements.lean`):

1. **Part 1 — Tao (2019/2022) Exact Syracuse Valuation & Geometric-Cylinder Measure Calculus**
   (Prop. 1.14 / Lemma 2.1 of Tao, *Almost all orbits of the Collatz map attain almost bounded
   values*, Forum Math. Pi 10 (2022), e12):
   * `syrVal`, `syrValSeq`, `syrValSum`, `syrNumer`, and the explicit computable 2-adic residue
     solver `syrCylinderResidue`.
   * Parity & positivity invariants (`syracuse_odd`, `syracuse_odd_of_odd`, `syrVal_pos_of_odd`),
     the exact affine Syracuse tuple identity (`two_pow_syrValSum_mul_syracuse_iterate`), the
     universal numerator bound (`syrNumer_lt`), and the exact ordinary-step Collatz bridge
     (`T_iterate_syrValSum_add_eq_syracuse_iterate`).
   * **Tao's Geometric Cylinder Bijection**: for every valuation tuple `as : List ℕ` with
     `∀ a ∈ as, 1 ≤ a` and total 2-adic valuation `A = as.sum`, an odd integer `n` realizes
     `syrValSeq n as.length = as` if and only if `n ≡ syrCylinderResidue as [MOD 2 ^ (A + 1)]`
     (`syrValSeq_eq_iff_modEq`). Consequently:
     - Shift invariance modulo `2 ^ (A + 1)` holds for both valuation tuples
       (`syrValSeq_add_two_pow_succ_mul`) and Syracuse iterates
       (`syracuse_iterate_add_two_pow_succ_mul`, shifting by `2 * 3 ^ as.length * q`).
     - Exactly one odd residue `r < 2 ^ (A + 1)` realizes `as`
       (`existsUnique_odd_residue_of_syrValSeq`, `card_odd_syrValSeq_eq_one`).
     - The cylinder `{n | n % 2 = 1 ∧ syrValSeq n as.length = as}` has natural density
       `1 / 2 ^ (A + 1)` in `ℕ` (`syrValSeq_natural_density`) and conditional density `1 / 2 ^ A`
       among odd integers (`syrValSeq_odd_conditional_density`).

2. **Part 2 — Abelian Bridge `NaturalDensityOne → LogDensityOne` & Unconditional Korec Log-Density**:
   * Elementary harmonic sum bounds (`log_le_harmonicRange`, `harmonicRange_le_one_add_log`,
     `harmonic_tendsto_log`) proved directly from `Real.log_le_sub_one_of_pos`.
   * `logDensityOne_of_naturalDensityOne`: every natural-density-one property has logarithmic
     density one, proved via dyadic-shell harmonic summation.
   * Unconditional logarithmic-density corollaries: `korec_orbitMin_lt_rpow_logDensity`,
     `korec_iterate_lt_rpow_logDensity`, `korec_T₁_log2_lt_rpow_logDensity` for all
     `c > Real.log 3 / Real.log 4`, `korec_log2_lower_barrier_logDensity` for all
     `c < Real.log 3 / Real.log 4`, and `terrasEverett_logDensity`.

3. **Part 3 — Exact Equivalence & Diagonalization Characterization of `Collatz.Tao`**:
   * `LogTightOrbitMin`: uniform logarithmic tightness of the `orbitMin` distribution.
   * `tao_iff_logTightOrbitMin : Collatz.Tao ↔ LogTightOrbitMin`, proved unconditionally in both
     directions (using an exact diagonal growth function `f` constructed via `Nat.find` for the
     converse direction `logTightOrbitMin_of_tao`).
   * `tao_of_const_logDensity`, `logTightOrbitMin_of_dyadicLogExc`, and
     `tao_of_iterated_dyadic_contraction`: compositional bridge showing that any iterated
     dyadic-scale contraction `b ↦ b' ≤ α * b` (`0 < α < 1`) with `O(1 / b)` dyadic logarithmic
     exception transfer implies `LogTightOrbitMin` and hence `Collatz.Tao`.
-/

namespace Collatz
namespace SyracuseTaoBridge

open Finset Filter Topology

/-! ## Part 1: Tao (2019/2022) Exact Syracuse Valuation & Geometric-Cylinder Calculus -/

/-- The 2-adic Syracuse valuation `ν₂(3n + 1)`. -/
def syrVal (n : ℕ) : ℕ := padicValNat 2 (3 * n + 1)

/-- The length-`k` tuple `[syrVal n, syrVal (syracuse n), …, syrVal (syracuse^[k-1] n)]`
of consecutive 2-adic valuations along the Syracuse orbit of `n`. -/
def syrValSeq (n : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => syrVal n :: syrValSeq (Collatz.syracuse n) k

/-- The total 2-adic valuation `A = ∑_{i < k} syrVal (syracuse^[i] n)` over `k` Syracuse steps. -/
def syrValSum (n k : ℕ) : ℕ := (syrValSeq n k).sum

/-- The deterministic affine numerator `c(a₀, …, a_{k-1})` of `k` Syracuse steps, depending only
on the valuation tuple `as`. -/
def syrNumer : List ℕ → ℕ
  | [] => 0
  | a :: as => 3 ^ as.length + 2 ^ a * syrNumer as

@[simp]
lemma syrValSeq_zero (n : ℕ) : syrValSeq n 0 = [] := rfl

@[simp]
lemma syrValSeq_succ (n k : ℕ) :
    syrValSeq n (k + 1) = syrVal n :: syrValSeq (Collatz.syracuse n) k := rfl

@[simp]
lemma syrValSeq_length (n k : ℕ) : (syrValSeq n k).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [syrValSeq, ih]

lemma syrValSeq_succ_right (n k : ℕ) :
    syrValSeq n (k + 1) = syrValSeq n k ++ [syrVal (Collatz.syracuse^[k] n)] := by
  induction k generalizing n with
  | zero => simp [syrValSeq]
  | succ k ih =>
      rw [syrValSeq_succ, ih (Collatz.syracuse n), Function.iterate_succ_apply]
      rfl

@[simp]
lemma syrValSum_zero (n : ℕ) : syrValSum n 0 = 0 := rfl

lemma syrValSum_succ (n k : ℕ) :
    syrValSum n (k + 1) = syrVal n + syrValSum (Collatz.syracuse n) k := by
  simp [syrValSum, syrValSeq]

/-- Exact characterization of `padicValNat 2 m` for nonzero `m`. -/
lemma padicValNat_two_eq_iff {m a : ℕ} (hm : m ≠ 0) :
    padicValNat 2 m = a ↔ 2 ^ a ∣ m ∧ ¬ 2 ^ (a + 1) ∣ m := by
  have : Fact (Nat.Prime 2) := Nat.fact_prime_two
  constructor
  · rintro rfl
    exact ⟨pow_padicValNat_dvd, pow_succ_padicValNat_not_dvd hm⟩
  · rintro ⟨hdvd, hndvd⟩
    set b := padicValNat 2 m
    have hb_dvd : 2 ^ b ∣ m := pow_padicValNat_dvd
    have hb_ndvd : ¬ 2 ^ (b + 1) ∣ m := pow_succ_padicValNat_not_dvd hm
    rcases lt_trichotomy b a with hlt | heq | hgt
    · exfalso
      exact hb_ndvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : b + 1 ≤ a)) hdvd)
    · exact heq
    · exfalso
      exact hndvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : a + 1 ≤ b)) hb_dvd)

/-- Fundamental single-step Syracuse identity: `2 ^ syrVal n * syracuse n = 3 * n + 1`. -/
theorem two_pow_syrVal_mul_syracuse (n : ℕ) :
    2 ^ syrVal n * Collatz.syracuse n = 3 * n + 1 := by
  unfold syrVal Collatz.syracuse
  exact Nat.mul_div_cancel' pow_padicValNat_dvd

/-- `syracuse n` is always odd, because every factor of `2` is divided out of `3 * n + 1`. -/
theorem syracuse_odd (n : ℕ) : Collatz.syracuse n % 2 = 1 := by
  have : Fact (Nat.Prime 2) := Nat.fact_prime_two
  have hndvd : ¬ 2 ^ (syrVal n + 1) ∣ 3 * n + 1 := by
    unfold syrVal
    exact pow_succ_padicValNat_not_dvd (by omega)
  rcases Nat.mod_two_eq_zero_or_one (Collatz.syracuse n) with heven | hodd
  · exfalso
    have hd2 : 2 ∣ Collatz.syracuse n := Nat.dvd_of_mod_eq_zero heven
    obtain ⟨q, hq⟩ := hd2
    apply hndvd
    refine ⟨q, ?_⟩
    calc 3 * n + 1 = 2 ^ syrVal n * Collatz.syracuse n := (two_pow_syrVal_mul_syracuse n).symm
      _ = 2 ^ syrVal n * (2 * q) := by rw [hq]
      _ = 2 ^ (syrVal n + 1) * q := by rw [pow_succ]; ring
  · exact hodd

/-- For odd `n`, `syrVal n ≥ 1` because `3 * n + 1` is even. -/
theorem syrVal_pos_of_odd {n : ℕ} (hn : n % 2 = 1) : 1 ≤ syrVal n := by
  have : Fact (Nat.Prime 2) := Nat.fact_prime_two
  by_contra hlt
  have h0 : syrVal n = 0 := by omega
  have hndvd : ¬ 2 ^ (syrVal n + 1) ∣ 3 * n + 1 := by
    unfold syrVal
    exact pow_succ_padicValNat_not_dvd (by omega)
  rw [h0] at hndvd
  apply hndvd
  change 2 ∣ 3 * n + 1
  exact Nat.dvd_of_mod_eq_zero (by omega)

/-- Conversely, `1 ≤ syrVal n` forces `n` to be odd. -/
lemma odd_of_syrVal_pos {n : ℕ} (h : 1 ≤ syrVal n) : n % 2 = 1 := by
  have hdvd : 2 ^ 1 ∣ 3 * n + 1 :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 h) (by unfold syrVal; exact pow_padicValNat_dvd)
  have hmod : (3 * n + 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd (by simpa using hdvd)
  omega

/-- The Syracuse map preserves oddness. -/
theorem syracuse_odd_of_odd {n : ℕ} (hn : n % 2 = 1) : (Collatz.syracuse n) % 2 = 1 := by
  have _ : 1 ≤ syrVal n := syrVal_pos_of_odd hn
  exact syracuse_odd n

/-- Iterates of `syracuse` preserve oddness. -/
lemma syracuse_iterate_odd_of_odd {n : ℕ} (k : ℕ) (hn : n % 2 = 1) :
    (Collatz.syracuse^[k] n) % 2 = 1 := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
      rw [Function.iterate_succ_apply]
      exact ih (syracuse_odd_of_odd hn)

/-- For odd `n`, every entry of `syrValSeq n k` is at least `1`. -/
theorem syrValSeq_pos_of_odd {n : ℕ} (k : ℕ) (hn : n % 2 = 1) :
    ∀ a ∈ syrValSeq n k, 1 ≤ a := by
  induction k generalizing n with
  | zero =>
      intro a ha
      cases ha
  | succ k ih =>
      intro a ha
      simp only [syrValSeq, List.mem_cons] at ha
      rcases ha with rfl | hmem
      · exact syrVal_pos_of_odd hn
      · exact ih (syracuse_odd_of_odd hn) a hmem

/-- **Exact Syracuse Affine Tuple Formula.**
After `k` Syracuse steps from an odd integer `n`,
`2 ^ syrValSum n k * syracuse^[k] n = 3 ^ k * n + syrNumer (syrValSeq n k)`. -/
theorem two_pow_syrValSum_mul_syracuse_iterate {n : ℕ} (k : ℕ) (hn : n % 2 = 1) :
    2 ^ syrValSum n k * Collatz.syracuse^[k] n = 3 ^ k * n + syrNumer (syrValSeq n k) := by
  induction k generalizing n with
  | zero =>
      have _ := syrVal_pos_of_odd hn
      simp [syrValSum, syrValSeq, syrNumer]
  | succ k ih =>
      rw [syrValSum_succ, pow_add, Function.iterate_succ_apply, mul_assoc,
        ih (syracuse_odd_of_odd hn)]
      rw [mul_add, ← mul_assoc, mul_comm (2 ^ syrVal n) (3 ^ k), mul_assoc,
        two_pow_syrVal_mul_syracuse]
      simp only [syrValSeq_succ, syrNumer, syrValSeq_length]
      rw [pow_succ]
      ring

/-- **Universal Syracuse numerator bound**: `syrNumer as < 3 ^ as.length * 2 ^ as.sum`
for every valuation tuple `as` with `∀ a ∈ as, 1 ≤ a`. -/
theorem syrNumer_lt (as : List ℕ) (has : ∀ a ∈ as, 1 ≤ a) :
    syrNumer as < 3 ^ as.length * 2 ^ as.sum := by
  induction as with
  | nil => simp [syrNumer]
  | cons a as ih =>
      have ha1 : 1 ≤ a := has a (by simp)
      have has' : ∀ x ∈ as, 1 ≤ x := fun x hx => has x (by simp [hx])
      have hih := ih has'
      have h2a_pos : 0 < 2 ^ a := by positivity
      have h2a_ge : 2 ≤ 2 ^ a := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha1
      have hsum_pos : 1 ≤ 2 ^ as.sum := Nat.one_le_pow _ _ (by norm_num)
      have hmul : 2 ^ a * syrNumer as < 2 ^ a * (3 ^ as.length * 2 ^ as.sum) :=
        Nat.mul_lt_mul_of_pos_left hih h2a_pos
      have hrew : 2 ^ a * (3 ^ as.length * 2 ^ as.sum) = 3 ^ as.length * 2 ^ (a + as.sum) := by
        rw [pow_add]
        ring
      rw [hrew] at hmul
      have hfirst : 3 ^ as.length ≤ 3 ^ as.length * 2 ^ (a + as.sum) := by
        have hpow_ge : 1 ≤ 2 ^ (a + as.sum) := by
          rw [pow_add]
          nlinarith [h2a_ge, hsum_pos]
        nlinarith
      simp only [syrNumer, List.length_cons, List.sum_cons]
      have hsum_lt : 3 ^ as.length + 2 ^ a * syrNumer as <
          2 * (3 ^ as.length * 2 ^ (a + as.sum)) := by
        have := Nat.add_lt_add_of_le_of_lt hfirst hmul
        omega
      have h2_le_3 : 2 * (3 ^ as.length * 2 ^ (a + as.sum)) ≤
          3 ^ (as.length + 1) * 2 ^ (a + as.sum) := by
        have h3pow : 3 ^ (as.length + 1) * 2 ^ (a + as.sum) =
            3 * (3 ^ as.length * 2 ^ (a + as.sum)) := by
          rw [pow_succ]
          ring
        rw [h3pow]
        exact Nat.mul_le_mul_right _ (by norm_num)
      exact lt_of_lt_of_le hsum_lt h2_le_3

/-- Dividing out `a` factors of `2` takes `a` steps of the ordinary Collatz map `T`. -/
lemma T_iterate_two_pow_mul (a u : ℕ) : Collatz.T^[a] (2 ^ a * u) = u := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [Function.iterate_succ_apply]
      have hmul : 2 ^ (a + 1) * u = 2 * (2 ^ a * u) := by
        rw [pow_succ]
        ring
      have hev : (2 ^ (a + 1) * u) % 2 = 0 := by
        rw [hmul, Nat.mul_mod_right]
      have hT : Collatz.T (2 ^ (a + 1) * u) = 2 ^ a * u := by
        unfold Collatz.T
        rw [if_pos hev, hmul, Nat.mul_div_right _ (by norm_num)]
      rw [hT, ih]

/-- For odd `n`, one Syracuse step equals `syrVal n + 1` steps of the ordinary Collatz map `T`. -/
lemma T_iterate_syrVal_succ_eq_syracuse {n : ℕ} (hn : n % 2 = 1) :
    Collatz.T^[syrVal n + 1] n = Collatz.syracuse n := by
  rw [Function.iterate_add_apply, Function.iterate_one]
  have hT : Collatz.T n = 3 * n + 1 := by
    unfold Collatz.T
    rw [if_neg (by omega)]
  rw [hT, ← two_pow_syrVal_mul_syracuse n]
  exact T_iterate_two_pow_mul (syrVal n) (Collatz.syracuse n)

/-- **Exact bridge between `syracuse^[k]` and the ordinary Collatz map `T`**:
for odd `n`, `k` Syracuse steps correspond to exactly `syrValSum n k + k` steps of `T`. -/
theorem T_iterate_syrValSum_add_eq_syracuse_iterate {n : ℕ} (k : ℕ) (hn : n % 2 = 1) :
    Collatz.T^[syrValSum n k + k] n = Collatz.syracuse^[k] n := by
  induction k generalizing n with
  | zero => simp [syrValSum]
  | succ k ih =>
      have hsum : syrValSum n (k + 1) + (k + 1) =
          (syrValSum (Collatz.syracuse n) k + k) + (syrVal n + 1) := by
        rw [syrValSum_succ]
        omega
      rw [hsum, Function.iterate_add_apply, T_iterate_syrVal_succ_eq_syracuse hn,
        ih (syracuse_odd_of_odd hn), Function.iterate_succ_apply]

/-- Every Syracuse iterate of an odd integer is an iterate of the ordinary Collatz map `T`. -/
theorem exists_T_iterate_eq_syracuse_iterate {n : ℕ} (k : ℕ) (hn : n % 2 = 1) :
    ∃ m : ℕ, Collatz.T^[m] n = Collatz.syracuse^[k] n :=
  ⟨syrValSum n k + k, T_iterate_syrValSum_add_eq_syracuse_iterate k hn⟩

/-! ### Tao's Geometric Cylinder Bijection Modulo `2 ^ (as.sum + 1)` -/

/-- Scaling compatibility of remainder: `(c * x) % (c * M) = c * (x % M)`. -/
lemma mul_mod_mul_left_eq (c x M : ℕ) : (c * x) % (c * M) = c * (x % M) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have hdiv := (Nat.div_add_mod x M).symm
  have hlt : c * (x % M) < c * M := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt x hM) hc
  calc (c * x) % (c * M)
      = (c * (M * (x / M) + x % M)) % (c * M) := by rw [← hdiv]
    _ = (c * (x % M) + (c * M) * (x / M)) % (c * M) := by ring_nf
    _ = (c * (x % M)) % (c * M) := Nat.add_mul_mod_self_left _ _ _
    _ = c * (x % M) := Nat.mod_eq_of_lt hlt

/-- Cancellation of additive constants in `Nat.ModEq`. -/
lemma modEq_of_add_right_modEq {x y c M : ℕ} (h : x + c ≡ y + c [MOD M]) : x ≡ y [MOD M] := by
  rcases le_total x y with hxy | hyx
  · rw [Nat.modEq_iff_dvd' hxy]
    have hd : M ∣ (y + c) - (x + c) := (Nat.modEq_iff_dvd' (by omega)).mp h
    rwa [Nat.add_sub_add_right] at hd
  · symm
    rw [Nat.modEq_iff_dvd' hyx]
    have hd : M ∣ (x + c) - (y + c) := (Nat.modEq_iff_dvd' (by omega)).mp h.symm
    rwa [Nat.add_sub_add_right] at hd

/-- **Single-step 2-adic Syracuse lift equivalence**: for `w` odd,
`syrVal n = a` and `syracuse n ≡ w [MOD 2 ^ (B + 1)]` hold iff
`3 * n + 1 ≡ 2 ^ a * w [MOD 2 ^ (a + B + 1)]`. -/
lemma syrVal_and_syracuse_modEq_iff {n a B w : ℕ} (hw : w % 2 = 1) :
    (syrVal n = a ∧ Collatz.syracuse n ≡ w [MOD 2 ^ (B + 1)]) ↔
      3 * n + 1 ≡ 2 ^ a * w [MOD 2 ^ (a + B + 1)] := by
  have hpow : 2 ^ (a + B + 1) = 2 ^ a * 2 ^ (B + 1) := by
    rw [Nat.add_assoc, pow_add]
  constructor
  · rintro ⟨ha, hmod⟩
    unfold Nat.ModEq at hmod ⊢
    rw [← two_pow_syrVal_mul_syracuse n, ha, hpow, mul_mod_mul_left_eq, mul_mod_mul_left_eq, hmod]
  · intro hmod
    have hval : syrVal n = a := by
      unfold syrVal
      rw [padicValNat_two_eq_iff (by omega)]
      constructor
      · have hd1 : 2 ^ a ∣ 2 ^ (a + B + 1) := Nat.pow_dvd_pow 2 (by omega)
        have hm1 : 3 * n + 1 ≡ 2 ^ a * w [MOD 2 ^ a] := Nat.ModEq.of_dvd hd1 hmod
        unfold Nat.ModEq at hm1
        rw [Nat.mul_mod_right] at hm1
        exact Nat.dvd_of_mod_eq_zero hm1
      · have hd2 : 2 ^ (a + 1) ∣ 2 ^ (a + B + 1) := Nat.pow_dvd_pow 2 (by omega)
        have hm2 : 3 * n + 1 ≡ 2 ^ a * w [MOD 2 ^ (a + 1)] := Nat.ModEq.of_dvd hd2 hmod
        unfold Nat.ModEq at hm2
        have hrem : (2 ^ a * w) % 2 ^ (a + 1) = 2 ^ a := by
          rw [pow_succ, mul_mod_mul_left_eq, hw, mul_one]
        rw [hrem] at hm2
        intro hdvd
        have h0 : (3 * n + 1) % 2 ^ (a + 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
        have hpos : 0 < 2 ^ a := by positivity
        omega
    refine ⟨hval, ?_⟩
    unfold Nat.ModEq at hmod ⊢
    rw [← two_pow_syrVal_mul_syracuse n, hval, hpow, mul_mod_mul_left_eq, mul_mod_mul_left_eq] at hmod
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ a) hmod

/-- Explicit multiplicative inverse of `3` modulo `2 ^ m` in `ℕ`. -/
def invThreeModTwoPow (m : ℕ) : ℕ :=
  if (2 ^ m + 1) % 3 = 0 then (2 ^ m + 1) / 3 else (2 * 2 ^ m + 1) / 3

lemma two_pow_mod_three_ne_zero (m : ℕ) : 2 ^ m % 3 ≠ 0 := by
  induction m with
  | zero => decide
  | succ m ih =>
      rw [pow_succ]
      omega

lemma three_mul_invThreeModTwoPow (m : ℕ) :
    3 * invThreeModTwoPow m ≡ 1 [MOD 2 ^ m] := by
  have hne := two_pow_mod_three_ne_zero m
  unfold invThreeModTwoPow Nat.ModEq
  generalize 2 ^ m = x at hne ⊢
  split_ifs with h1
  · have hmul : 3 * ((x + 1) / 3) = x + 1 :=
      Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h1)
    rw [hmul, Nat.add_comm, Nat.add_mod_right]
  · have hx_lt : x % 3 < 3 := Nat.mod_lt x (by norm_num)
    have h1' : (x % 3 + 1) % 3 ≠ 0 := by
      rwa [Nat.add_mod] at h1
    have hx1 : x % 3 = 1 := by omega
    have h2 : (2 * x + 1) % 3 = 0 := by
      rw [Nat.add_mod, Nat.mul_mod, hx1]
    have hmul : 3 * ((2 * x + 1) / 3) = 2 * x + 1 :=
      Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h2)
    rw [hmul]
    have hrew : 2 * x + 1 = 1 + x * 2 := by ring
    rw [hrew, Nat.add_mul_mod_self_left]

lemma invThreeModTwoPow_mul_three (m : ℕ) :
    invThreeModTwoPow m * 3 ≡ 1 [MOD 2 ^ m] := by
  rw [mul_comm]
  exact three_mul_invThreeModTwoPow m

/-- Explicit computable odd residue `< 2 ^ (as.sum + 1)` realizing the Syracuse valuation
tuple `as`. -/
def syrCylinderResidue : List ℕ → ℕ
  | [] => 1
  | a :: as =>
      let m := a + as.sum + 1
      ((2 ^ a * syrCylinderResidue as - 1) * invThreeModTwoPow m) % 2 ^ m

/-- Solving `3 * n + 1 ≡ y [MOD 2 ^ m]` for `y ≥ 1` via `invThreeModTwoPow m`. -/
lemma three_mul_add_one_modEq_iff {n y m : ℕ} (hy : 1 ≤ y) :
    3 * n + 1 ≡ y [MOD 2 ^ m] ↔
      n ≡ ((y - 1) * invThreeModTwoPow m) % 2 ^ m [MOD 2 ^ m] := by
  set r := ((y - 1) * invThreeModTwoPow m) % 2 ^ m
  have hr_mod : r ≡ (y - 1) * invThreeModTwoPow m [MOD 2 ^ m] :=
    Nat.mod_modEq ((y - 1) * invThreeModTwoPow m) (2 ^ m)
  have h3r : 3 * r + 1 ≡ y [MOD 2 ^ m] := by
    have h1 : 3 * r ≡ 3 * ((y - 1) * invThreeModTwoPow m) [MOD 2 ^ m] :=
      hr_mod.mul_left 3
    have h2 : 3 * ((y - 1) * invThreeModTwoPow m) = (y - 1) * (3 * invThreeModTwoPow m) := by ring
    rw [h2] at h1
    have h3 : (y - 1) * (3 * invThreeModTwoPow m) ≡ (y - 1) * 1 [MOD 2 ^ m] :=
      (three_mul_invThreeModTwoPow m).mul_left (y - 1)
    have h4 : 3 * r ≡ y - 1 [MOD 2 ^ m] := by
      simpa using h1.trans h3
    have h5 : 3 * r + 1 ≡ (y - 1) + 1 [MOD 2 ^ m] := h4.add_right 1
    rwa [Nat.sub_add_cancel hy] at h5
  constructor
  · intro hn
    have h3nr : 3 * n + 1 ≡ 3 * r + 1 [MOD 2 ^ m] := hn.trans h3r.symm
    have h3 : 3 * n ≡ 3 * r [MOD 2 ^ m] := modEq_of_add_right_modEq h3nr
    have hmul : invThreeModTwoPow m * (3 * n) ≡ invThreeModTwoPow m * (3 * r) [MOD 2 ^ m] :=
      h3.mul_left (invThreeModTwoPow m)
    have hlhs : (invThreeModTwoPow m * 3) * n ≡ 1 * n [MOD 2 ^ m] :=
      (invThreeModTwoPow_mul_three m).mul_right n
    have hrhs : (invThreeModTwoPow m * 3) * r ≡ 1 * r [MOD 2 ^ m] :=
      (invThreeModTwoPow_mul_three m).mul_right r
    have hassoc : (invThreeModTwoPow m * 3) * n ≡ (invThreeModTwoPow m * 3) * r [MOD 2 ^ m] := by
      simpa [mul_assoc] using hmul
    simpa using hlhs.symm.trans (hassoc.trans hrhs)
  · intro hn
    exact ((hn.mul_left 3).add_right 1).trans h3r

/-- Properties of `syrCylinderResidue as` and exact congruence characterization of the Syracuse
geometric cylinder associated to `as`. -/
lemma syrCylinderResidue_spec (as : List ℕ) (has : ∀ a ∈ as, 1 ≤ a) :
    syrCylinderResidue as < 2 ^ (as.sum + 1) ∧
    syrCylinderResidue as % 2 = 1 ∧
    ∀ n : ℕ, (n % 2 = 1 ∧ syrValSeq n as.length = as) ↔
      n ≡ syrCylinderResidue as [MOD 2 ^ (as.sum + 1)] := by
  induction as with
  | nil =>
      refine ⟨by norm_num [syrCylinderResidue], by norm_num [syrCylinderResidue], ?_⟩
      intro n
      simp [syrCylinderResidue, Nat.ModEq]
  | cons a as ih =>
      have ha1 : 1 ≤ a := has a (by simp)
      have has' : ∀ x ∈ as, 1 ≤ x := fun x hx => has x (by simp [hx])
      obtain ⟨hw_lt, hw_odd, hw_iff⟩ := ih has'
      have _ := hw_lt
      have hm_eq : (a :: as).sum + 1 = a + as.sum + 1 := by
        simp [List.sum_cons, Nat.add_assoc]
      have hres_lt : syrCylinderResidue (a :: as) < 2 ^ ((a :: as).sum + 1) := by
        rw [hm_eq]
        unfold syrCylinderResidue
        exact Nat.mod_lt _ (by positivity)
      have hy_pos : 1 ≤ 2 ^ a * syrCylinderResidue as := by
        have hw_pos : 1 ≤ syrCylinderResidue as := by omega
        have h2a_pos : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by norm_num)
        exact Nat.mul_le_mul h2a_pos hw_pos
      have hiff : ∀ n : ℕ, (n % 2 = 1 ∧ syrValSeq n (a :: as).length = a :: as) ↔
          n ≡ syrCylinderResidue (a :: as) [MOD 2 ^ ((a :: as).sum + 1)] := by
        intro n
        simp only [List.length_cons, syrValSeq_succ, List.cons.injEq]
        have hsyr_iff : syrValSeq (Collatz.syracuse n) as.length = as ↔
            Collatz.syracuse n ≡ syrCylinderResidue as [MOD 2 ^ (as.sum + 1)] := by
          have h := hw_iff (Collatz.syracuse n)
          simpa [syracuse_odd n] using h
        rw [hsyr_iff]
        have hodd_drop :
            (n % 2 = 1 ∧ syrVal n = a ∧
              Collatz.syracuse n ≡ syrCylinderResidue as [MOD 2 ^ (as.sum + 1)]) ↔
            (syrVal n = a ∧
              Collatz.syracuse n ≡ syrCylinderResidue as [MOD 2 ^ (as.sum + 1)]) := by
          constructor
          · exact fun h => h.2
          · rintro ⟨hva, hmod⟩
            refine ⟨odd_of_syrVal_pos (by omega), hva, hmod⟩
        rw [hodd_drop, syrVal_and_syracuse_modEq_iff hw_odd, hm_eq,
          three_mul_add_one_modEq_iff hy_pos]
        rfl
      have hres_odd : syrCylinderResidue (a :: as) % 2 = 1 :=
        ((hiff (syrCylinderResidue (a :: as))).mpr Nat.ModEq.rfl).1
      exact ⟨hres_lt, hres_odd, hiff⟩

/-- **Exact 2-Adic Cylinder Characterization.**
For every valuation tuple `as` with `∀ a ∈ as, 1 ≤ a`, an odd integer `n` has `k`-step valuation
tuple `as` iff `n ≡ syrCylinderResidue as [MOD 2 ^ (as.sum + 1)]`. -/
theorem syrValSeq_eq_iff_modEq (as : List ℕ) (has : ∀ a ∈ as, 1 ≤ a) (n : ℕ) :
    (n % 2 = 1 ∧ syrValSeq n as.length = as) ↔
      n ≡ syrCylinderResidue as [MOD 2 ^ (as.sum + 1)] :=
  (syrCylinderResidue_spec as has).2.2 n

/-- **Shift Invariance of Syracuse Valuation Tuples Modulo `2 ^ (as.sum + 1)`.** -/
theorem syrValSeq_add_two_pow_succ_mul (as : List ℕ) (has : ∀ a ∈ as, 1 ≤ a)
    {r : ℕ} (hr_odd : r % 2 = 1) (hr_seq : syrValSeq r as.length = as) (q : ℕ) :
    syrValSeq (r + 2 ^ (as.sum + 1) * q) as.length = as := by
  have hr_mod : r ≡ syrCylinderResidue as [MOD 2 ^ (as.sum + 1)] :=
    (syrValSeq_eq_iff_modEq as has r).mp ⟨hr_odd, hr_seq⟩
  have hshift : r + 2 ^ (as.sum + 1) * q ≡ r [MOD 2 ^ (as.sum + 1)] := by
    unfold Nat.ModEq
    exact Nat.add_mul_mod_self_left r (2 ^ (as.sum + 1)) q
  exact ((syrValSeq_eq_iff_modEq as has (r + 2 ^ (as.sum + 1) * q)).mpr
    (hshift.trans hr_mod)).2

/-- **Affine Shift Formula for Syracuse Iterates on a Geometric Cylinder.**
Shifting `r` by `2 ^ (as.sum + 1) * q` preserves the valuation tuple `as` and shifts
`syracuse^[as.length]` by `2 * 3 ^ as.length * q` (preserving oddness of the output). -/
theorem syracuse_iterate_add_two_pow_succ_mul (as : List ℕ) (has : ∀ a ∈ as, 1 ≤ a)
    {r : ℕ} (hr_odd : r % 2 = 1) (hr_seq : syrValSeq r as.length = as) (q : ℕ) :
    Collatz.syracuse^[as.length] (r + 2 ^ (as.sum + 1) * q) =
      Collatz.syracuse^[as.length] r + 2 * 3 ^ as.length * q := by
  have hshift_odd : (r + 2 ^ (as.sum + 1) * q) % 2 = 1 := by
    have h2 : 2 ^ (as.sum + 1) * q = 2 * (2 ^ as.sum * q) := by
      rw [pow_succ]
      ring
    rw [h2, Nat.add_mul_mod_self_left]
    exact hr_odd
  have hshift_seq : syrValSeq (r + 2 ^ (as.sum + 1) * q) as.length = as :=
    syrValSeq_add_two_pow_succ_mul as has hr_odd hr_seq q
  have hsum_r : syrValSum r as.length = as.sum := by
    unfold syrValSum
    rw [hr_seq]
  have hsum_shift : syrValSum (r + 2 ^ (as.sum + 1) * q) as.length = as.sum := by
    unfold syrValSum
    rw [hshift_seq]
  have haff_r := two_pow_syrValSum_mul_syracuse_iterate as.length hr_odd
  rw [hsum_r, hr_seq] at haff_r
  have haff_shift := two_pow_syrValSum_mul_syracuse_iterate as.length hshift_odd
  rw [hsum_shift, hshift_seq] at haff_shift
  have hcalc : 2 ^ as.sum * Collatz.syracuse^[as.length] (r + 2 ^ (as.sum + 1) * q) =
      2 ^ as.sum * (Collatz.syracuse^[as.length] r + 2 * 3 ^ as.length * q) := by
    calc 2 ^ as.sum * Collatz.syracuse^[as.length] (r + 2 ^ (as.sum + 1) * q)
        = 3 ^ as.length * (r + 2 ^ (as.sum + 1) * q) + syrNumer as := haff_shift
      _ = (3 ^ as.length * r + syrNumer as) + 2 ^ as.sum * (2 * 3 ^ as.length * q) := by
            rw [pow_succ]
            ring
      _ = 2 ^ as.sum * Collatz.syracuse^[as.length] r +
            2 ^ as.sum * (2 * 3 ^ as.length * q) := by rw [← haff_r]
      _ = 2 ^ as.sum * (Collatz.syracuse^[as.length] r + 2 * 3 ^ as.length * q) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ as.sum) hcalc

/-- **Tao's Geometric Cylinder Bijection (Existence & Uniqueness).**
For every tuple `as : List ℕ` with `∀ a ∈ as, 1 ≤ a`, there exists a unique residue
`r < 2 ^ (as.sum + 1)` such that `r` is odd and `syrValSeq r as.length = as`. -/
theorem existsUnique_odd_residue_of_syrValSeq (as : List ℕ) (has : ∀ a ∈ as, 1 ≤ a) :
    ∃! r : ℕ, r < 2 ^ (as.sum + 1) ∧ r % 2 = 1 ∧ syrValSeq r as.length = as := by
  obtain ⟨hlt, hodd, hiff⟩ := syrCylinderResidue_spec as has
  refine ⟨syrCylinderResidue as, ⟨hlt, hodd, ((hiff _).mpr Nat.ModEq.rfl).2⟩, ?_⟩
  rintro r' ⟨hlt', hodd', hseq'⟩
  have hmod : r' ≡ syrCylinderResidue as [MOD 2 ^ (as.sum + 1)] :=
    (hiff r').mp ⟨hodd', hseq'⟩
  unfold Nat.ModEq at hmod
  rwa [Nat.mod_eq_of_lt hlt', Nat.mod_eq_of_lt hlt] at hmod

/-- **Exact Cardinality One Modulo `2 ^ (as.sum + 1)`.**
Out of the `2 ^ as.sum` odd residues in `Finset.range (2 ^ (as.sum + 1))`, exactly `1` has
`k`-step Syracuse valuation tuple `as`. -/
theorem card_odd_syrValSeq_eq_one (as : List ℕ) (has : ∀ a ∈ as, 1 ≤ a) :
    ((Finset.range (2 ^ (as.sum + 1))).filter
      (fun r => r % 2 = 1 ∧ syrValSeq r as.length = as)).card = 1 := by
  obtain ⟨hlt, _, hiff⟩ := syrCylinderResidue_spec as has
  have heq : (Finset.range (2 ^ (as.sum + 1))).filter
      (fun r => r % 2 = 1 ∧ syrValSeq r as.length = as) = {syrCylinderResidue as} := by
    ext r
    rw [mem_filter, mem_range, mem_singleton, hiff r]
    unfold Nat.ModEq
    constructor
    · rintro ⟨hr_lt, hmod⟩
      rwa [Nat.mod_eq_of_lt hr_lt, Nat.mod_eq_of_lt hlt] at hmod
    · rintro rfl
      exact ⟨hlt, rfl⟩
  rw [heq, card_singleton]

/-- Lower bound `N / M ≤ #{n < N | n % M = r}` for any residue `r < M`. -/
lemma div_le_card_range_mod_eq (M r N : ℕ) (hr : r < M) :
    N / M ≤ ((Finset.range N).filter (fun n => n % M = r)).card := by
  have hM : 0 < M := by omega
  rw [← card_range (N / M)]
  refine card_le_card_of_injOn (fun q => M * q + r) ?_ ?_
  · intro q hq
    have hq_lt : q < N / M := mem_range.mp hq
    have hn_lt : M * q + r < N := by
      have h1 : M * (q + 1) ≤ M * (N / M) := Nat.mul_le_mul_left M (by omega)
      have h2 : M * (N / M) ≤ N := Nat.mul_div_le N M
      nlinarith
    refine mem_filter.mpr ⟨mem_range.mpr hn_lt, ?_⟩
    dsimp
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  · intro q₁ _ q₂ _ heq
    dsimp at heq
    have hmul : M * q₁ = M * q₂ := Nat.add_right_cancel heq
    exact Nat.eq_of_mul_eq_mul_left hM hmul

/-- Upper bound `#{n < N | n % M = r} ≤ N / M + 1` for any `M > 0` and residue `r < M`. -/
lemma card_range_mod_eq_le_div_succ (M r N : ℕ) (hM : 0 < M) :
    ((Finset.range N).filter (fun n => n % M = r)).card ≤ N / M + 1 := by
  have _ := hM
  rw [← card_range (N / M + 1)]
  refine card_le_card_of_injOn (fun n => n / M) ?_ ?_
  · intro n hn
    have hn_lt : n < N := mem_range.mp (mem_filter.mp hn).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt hn_lt)))
  · intro x hx y hy hxy
    dsimp at hxy
    have hxm : x % M = r := (mem_filter.mp hx).2
    have hym : y % M = r := (mem_filter.mp hy).2
    have hx_eq := (Nat.div_add_mod x M).symm
    have hy_eq := (Nat.div_add_mod y M).symm
    rw [hx_eq, hy_eq, hxy, hxm, hym]

/-- Uniform asymptotic density `1 / M` of a single congruence class `n % M = r` (`r < M`). -/
lemma tendsto_card_range_mod_eq_div (M r : ℕ) (hr : r < M) :
    Filter.Tendsto
      (fun N : ℕ => (((Finset.range N).filter (fun n => n % M = r)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds ((1 : ℝ) / (M : ℝ))) := by
  have hM : 0 < M := by omega
  have hM_real : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((1 : ℝ) / ε)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN_gt : (1 : ℝ) / ε < (N : ℝ) :=
    lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left _ _) hN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set c := ((Finset.range N).filter (fun n => n % M = r)).card
  set qN : ℝ := ((N / M : ℕ) : ℝ)
  set rN : ℝ := ((N % M : ℕ) : ℝ)
  have hc_lo : qN ≤ (c : ℝ) := by
    dsimp [qN]
    exact_mod_cast div_le_card_range_mod_eq M r N hr
  have hc_hi : (c : ℝ) ≤ qN + 1 := by
    dsimp [qN]
    exact_mod_cast card_range_mod_eq_le_div_succ M r N hM
  have hdiv_eq : (M : ℝ) * qN + rN = (N : ℝ) := by
    dsimp [qN, rN]
    exact_mod_cast Nat.div_add_mod N M
  have hmod_nn : (0 : ℝ) ≤ rN := Nat.cast_nonneg (N % M)
  have hmod_lt : rN < (M : ℝ) := by
    dsimp [rN]
    exact_mod_cast Nat.mod_lt N hM
  have hq_hi : qN ≤ (N : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hM_real, mul_comm]
    linarith
  have hq_lo : (N : ℝ) / (M : ℝ) - 1 < qN := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hM_real]
    nlinarith
  have habs_c : |(c : ℝ) - (N : ℝ) / (M : ℝ)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hdiff :
      (c : ℝ) / (N : ℝ) - (1 : ℝ) / (M : ℝ) =
        ((c : ℝ) - (N : ℝ) / (M : ℝ)) / (N : ℝ) := by
    field_simp [hN_pos.ne', hM_real.ne']
  rw [Real.dist_eq, hdiff, abs_div, abs_of_pos hN_pos]
  have hle : |(c : ℝ) - (N : ℝ) / (M : ℝ)| / (N : ℝ) ≤ (1 : ℝ) / (N : ℝ) :=
    div_le_div_of_nonneg_right habs_c hN_pos.le
  have hlt_ε : (1 : ℝ) / (N : ℝ) < ε := by
    have hmul := mul_lt_mul_of_pos_right hN_gt hε
    rw [div_mul_cancel₀ _ hε.ne'] at hmul
    exact (div_lt_iff₀ hN_pos).mpr (by linarith)
  exact lt_of_le_of_lt hle hlt_ε

/-- **Exact Natural-Density Geometric Cylinder Theorem.**
For every valuation tuple `as : List ℕ` with `∀ a ∈ as, 1 ≤ a`, the proportion of integers
`n < N` that are odd and have Syracuse valuation tuple `as` tends to `1 / 2 ^ (as.sum + 1)`. -/
theorem syrValSeq_natural_density (as : List ℕ) (has : ∀ a ∈ as, 1 ≤ a) :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter
          (fun n => n % 2 = 1 ∧ syrValSeq n as.length = as)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds ((1 : ℝ) / (2 : ℝ) ^ (as.sum + 1))) := by
  obtain ⟨hlt, _, hiff⟩ := syrCylinderResidue_spec as has
  have hfilter : ∀ N : ℕ,
      (Finset.range N).filter (fun n => n % 2 = 1 ∧ syrValSeq n as.length = as) =
      (Finset.range N).filter (fun n => n % 2 ^ (as.sum + 1) = syrCylinderResidue as) := by
    intro N
    refine filter_congr fun n _ => ?_
    rw [hiff n]
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt hlt]
  simp_rw [hfilter]
  have hpow_cast : ((2 ^ (as.sum + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (as.sum + 1) := by push_cast; rfl
  rw [← hpow_cast]
  exact tendsto_card_range_mod_eq_div (2 ^ (as.sum + 1)) (syrCylinderResidue as) hlt

/-- **Exact Odd-Conditional Geometric Cylinder Measure (`2^{-A}`).**
Among odd integers `< N`, the proportion having `k`-step Syracuse valuation tuple `as`
(`∀ a ∈ as, 1 ≤ a`) tends to `1 / 2 ^ as.sum = ∏_{a ∈ as} 2 ^ (-a)`. -/
theorem syrValSeq_odd_conditional_density (as : List ℕ) (has : ∀ a ∈ as, 1 ≤ a) :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter
          (fun n => n % 2 = 1 ∧ syrValSeq n as.length = as)).card : ℝ) /
        (((Finset.range N).filter (fun n => n % 2 = 1)).card : ℝ))
      Filter.atTop (nhds ((1 : ℝ) / (2 : ℝ) ^ as.sum)) := by
  have hnum := syrValSeq_natural_density as has
  have hden : Filter.Tendsto
      (fun N : ℕ => (((Finset.range N).filter (fun n => n % 2 = 1)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds ((1 : ℝ) / (2 : ℝ))) := by
    simpa using tendsto_card_range_mod_eq_div 2 1 (by norm_num)
  have hquot := hnum.div hden (by norm_num)
  have hlim_eq :
      ((1 : ℝ) / (2 : ℝ) ^ (as.sum + 1)) / ((1 : ℝ) / (2 : ℝ)) = (1 : ℝ) / (2 : ℝ) ^ as.sum := by
    rw [pow_succ]
    field_simp
  rw [hlim_eq] at hquot
  refine hquot.congr' ?_
  refine Filter.eventually_atTop.mpr ⟨2, fun N hN => ?_⟩
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  dsimp
  rw [div_div_div_cancel_right₀ hN_ne]

/-! ## Part 2: Abelian Bridge `NaturalDensityOne → LogDensityOne` & Korec Log-Density -/

/-- Partial harmonic sum `H(N) = ∑_{0 < n < N} 1 / n`. -/
noncomputable def harmonicRange (N : ℕ) : ℝ :=
  ∑ n ∈ (Finset.range N).filter (fun n => 0 < n), (1 : ℝ) / (n : ℝ)

lemma harmonicRange_zero : harmonicRange 0 = 0 := by
  simp [harmonicRange]

lemma harmonicRange_one : harmonicRange 1 = 0 := by
  unfold harmonicRange
  rw [range_one, filter_singleton, if_neg (by norm_num), sum_empty]

lemma harmonicRange_nonneg (N : ℕ) : 0 ≤ harmonicRange N :=
  sum_nonneg fun _ _ => by positivity

lemma harmonicRange_succ_of_pos {N : ℕ} (hN : 0 < N) :
    harmonicRange (N + 1) = harmonicRange N + (1 : ℝ) / (N : ℝ) := by
  unfold harmonicRange
  rw [range_add_one, filter_insert, if_pos hN, sum_insert (by simp)]
  ring

/-- Elementary step upper bound: `Real.log (n + 1) - Real.log n ≤ 1 / n` for `n ≥ 1`. -/
lemma log_succ_sub_log_le_inv {n : ℕ} (hn : 0 < n) :
    Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h1 := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
  rw [Real.log_div hn1_pos.ne' hn_pos.ne'] at h1
  have hsub : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = (1 : ℝ) / (n : ℝ) := by
    push_cast
    field_simp [hn_pos.ne']
    ring
  linarith

/-- Elementary step lower bound: `1 / (n + 1) ≤ Real.log (n + 1) - Real.log n` for `n ≥ 1`. -/
lemma inv_succ_le_log_succ_sub_log {n : ℕ} (hn : 0 < n) :
    (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
  rw [Real.log_div hn_pos.ne' hn1_pos.ne'] at h1
  have hsub : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    push_cast
    field_simp [hn1_pos.ne']
    ring
  linarith

/-- **Harmonic lower bound**: `Real.log N ≤ ∑_{0 < n < N} 1 / n` for all `N ≥ 1`. -/
lemma log_le_harmonicRange {N : ℕ} (hN : 1 ≤ N) :
    Real.log (N : ℝ) ≤ harmonicRange N := by
  induction N with
  | zero => omega
  | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [harmonicRange_one]
      · have hih := ih hm
        have hstep := log_succ_sub_log_le_inv hm
        rw [harmonicRange_succ_of_pos hm]
        linarith

lemma harmonicRange_succ_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    harmonicRange (N + 1) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [harmonicRange_succ_of_pos (by norm_num), harmonicRange_one]
        norm_num
      · have hih := ih hm
        have hstep := inv_succ_le_log_succ_sub_log hm
        rw [harmonicRange_succ_of_pos (Nat.succ_pos m)]
        linarith

/-- **Harmonic upper bound**: `∑_{0 < n < N} 1 / n ≤ 1 + Real.log N` for all `N ≥ 1`. -/
lemma harmonicRange_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    harmonicRange N ≤ 1 + Real.log (N : ℝ) := by
  rcases N with _ | m
  · omega
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [harmonicRange_one]
  · have h1 := harmonicRange_succ_le_one_add_log hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hlog : Real.log (m : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
      Real.log_le_log hm_pos (by exact_mod_cast Nat.le_succ m)
    linarith

/-- Elementary lower bound `1 / 2 ≤ Real.log 2`. -/
lemma half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at h
  linarith

/-- For `2 ^ B ≤ N`, `(B : ℝ) / 2 ≤ Real.log N` (and hence `(B : ℝ) ≤ 2 * Real.log N`). -/
lemma half_mul_le_log_of_two_pow_le {B N : ℕ} (hBN : 2 ^ B ≤ N) :
    (B : ℝ) / 2 ≤ Real.log (N : ℝ) := by
  have h2B_pos : (0 : ℝ) < ((2 ^ B : ℕ) : ℝ) := by positivity
  have hle : ((2 ^ B : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hBN
  have hlog : Real.log ((2 ^ B : ℕ) : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log h2B_pos hle
  have hpow : Real.log ((2 ^ B : ℕ) : ℝ) = (B : ℝ) * Real.log 2 := by
    push_cast
    exact Real.log_pow 2 B
  have hB_nn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hhalf := mul_le_mul_of_nonneg_left half_le_log_two hB_nn
  linarith

/-- Asymptotic equivalence `(∑_{0 < n < N} 1 / n) / Real.log N → 1`. -/
theorem harmonic_tendsto_log :
    Filter.Tendsto
      (fun N : ℕ =>
        (∑ n ∈ (Finset.range N).filter (fun n => 0 < n), (1 : ℝ) / (n : ℝ)) / Real.log (N : ℝ))
      Filter.atTop (nhds 1) := by
  change Filter.Tendsto (fun N : ℕ => harmonicRange N / Real.log (N : ℝ)) Filter.atTop (nhds 1)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * ((1 : ℝ) / ε))
  refine ⟨2 ^ (K + 1), fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (Nat.one_le_pow _ _ (by norm_num)) hN
  have hlog_ge : ((K + 1 : ℕ) : ℝ) / 2 ≤ Real.log (N : ℝ) :=
    half_mul_le_log_of_two_pow_le hN
  have hlog_pos : 0 < Real.log (N : ℝ) := by
    have : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) / 2 := by positivity
    linarith
  have hlo : 1 ≤ harmonicRange N / Real.log (N : ℝ) :=
    (one_le_div hlog_pos).mpr (log_le_harmonicRange hN1)
  have hhi : harmonicRange N / Real.log (N : ℝ) ≤ 1 + (1 : ℝ) / Real.log (N : ℝ) := by
    rw [div_le_iff₀ hlog_pos]
    have h1 := harmonicRange_le_one_add_log hN1
    have hmul : (1 + (1 : ℝ) / Real.log (N : ℝ)) * Real.log (N : ℝ) = Real.log (N : ℝ) + 1 := by
      field_simp [hlog_pos.ne']
    linarith
  have hinv_lt : (1 : ℝ) / Real.log (N : ℝ) < ε := by
    have hK_lt : (1 : ℝ) / ε < Real.log (N : ℝ) := by
      push_cast at hlog_ge
      linarith
    have hmul := mul_lt_mul_of_pos_right hK_lt hε
    rw [div_mul_cancel₀ _ hε.ne'] at hmul
    exact (div_lt_iff₀ hlog_pos).mpr (by linarith)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Partition of `harmonicRange N` into `P` and `¬ P`. -/
lemma harmonicRange_eq_add_compl (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    harmonicRange N =
      (∑ n ∈ (Finset.range N).filter (fun n => 0 < n ∧ P n), (1 : ℝ) / (n : ℝ)) +
      (∑ n ∈ (Finset.range N).filter (fun n => 0 < n ∧ ¬ P n), (1 : ℝ) / (n : ℝ)) := by
  unfold harmonicRange
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : 0 < n
  · by_cases hp : P n <;> simp [hn, hp]
  · simp [hn]

/-- Nonnegative sum over a union is at most the sum of the parts. -/
lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (s₁ s₂ : Finset α)
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ ∑ x ∈ s₁, f x + ∑ x ∈ s₂, f x := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := sum_nonneg fun x _ => hf x
  linarith

/-- Nonnegative sum over a `biUnion` is at most the iterated sum. -/
lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset β) (t : β → Finset α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ b ∈ s, ∑ x ∈ t b, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b₀ s hb₀ ih =>
      rw [biUnion_insert, sum_insert hb₀]
      have hu := sum_union_le_of_nonneg (t b₀) (s.biUnion t) hf
      linarith

/-- Dyadic decomposition of any filtered harmonic sum below `N < 2 ^ (B + 1)` (`b₀ ≤ B`). -/
lemma sum_inv_filter_range_le_dyadic (Q : ℕ → Prop) [DecidablePred Q]
    {N b₀ B : ℕ} (hb₀ : b₀ ≤ B) (hNB : N < 2 ^ (B + 1)) :
    ∑ n ∈ (Finset.range N).filter (fun n => 0 < n ∧ Q n), (1 : ℝ) / (n : ℝ) ≤
      harmonicRange (2 ^ b₀) +
        ∑ b ∈ Finset.Ico b₀ (B + 1),
          ∑ n ∈ (Finset.Ico (2 ^ b) (2 ^ (b + 1))).filter Q, (1 : ℝ) / (n : ℝ) := by
  have hB_eq : b₀ + (B + 1 - b₀) = B + 1 := by omega
  have hsub_pow := Collatz.KorecDensity.range_two_pow_subset_biUnion b₀ (B + 1 - b₀)
  rw [hB_eq] at hsub_pow
  have hsub :
      (Finset.range N).filter (fun n => 0 < n ∧ Q n) ⊆
        (Finset.range (2 ^ b₀)).filter (fun n => 0 < n) ∪
          (Finset.Ico b₀ (B + 1)).biUnion
            (fun b => (Finset.Ico (2 ^ b) (2 ^ (b + 1))).filter Q) := by
    intro n hn
    obtain ⟨hn_range, hn_pos, hnQ⟩ := mem_filter.mp hn
    have hn_lt : n < 2 ^ (B + 1) := lt_trans (mem_range.mp hn_range) hNB
    have hmem := hsub_pow (mem_range.mpr hn_lt)
    rcases mem_union.mp hmem with h0 | h1
    · exact mem_union_left _ (mem_filter.mpr ⟨h0, hn_pos⟩)
    · refine mem_union_right _ ?_
      rw [mem_biUnion] at h1 ⊢
      obtain ⟨b, hb, hnb⟩ := h1
      exact ⟨b, hb, mem_filter.mpr ⟨hnb, hnQ⟩⟩
  have hf_nn : ∀ n : ℕ, 0 ≤ (1 : ℝ) / (n : ℝ) := fun _ => by positivity
  have h1 := sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (1 : ℝ) / (n : ℝ))
    hsub fun _ _ _ => hf_nn _
  have h2 := sum_union_le_of_nonneg
    ((Finset.range (2 ^ b₀)).filter (fun n => 0 < n))
    ((Finset.Ico b₀ (B + 1)).biUnion (fun b => (Finset.Ico (2 ^ b) (2 ^ (b + 1))).filter Q))
    hf_nn
  have h3 := sum_biUnion_le_of_nonneg (Finset.Ico b₀ (B + 1))
    (fun b => (Finset.Ico (2 ^ b) (2 ^ (b + 1))).filter Q) hf_nn
  change ∑ n ∈ (Finset.range N).filter (fun n => 0 < n ∧ Q n), (1 : ℝ) / (n : ℝ) ≤ _ at h1
  unfold harmonicRange
  linarith

/-- Simple inductive bound `m < 2 ^ m`. -/
lemma lt_two_pow_self (m : ℕ) : m < 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
      rw [pow_succ]
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by norm_num)
      omega

/-- **Abelian Density Bridge (`NaturalDensityOne → LogDensityOne`).**
Every property `P : ℕ → Prop` of natural density `1` also has logarithmic density `1`. -/
theorem logDensityOne_of_naturalDensityOne (P : ℕ → Prop) [DecidablePred P]
    (hP : Collatz.NaturalDensityOne P) : Collatz.LogDensityOne P := by
  unfold Collatz.LogDensityOne
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := ε / 16
  have hη : 0 < η := by positivity
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hP η hη
  set b₀ : ℕ := N₁ + 1
  have hshell_bad : ∀ b ≥ b₀,
      ∑ n ∈ (Finset.Ico (2 ^ b) (2 ^ (b + 1))).filter (fun n => ¬ P n), (1 : ℝ) / (n : ℝ) ≤
        2 * η := by
    intro b hb
    have hM_ge : N₁ ≤ 2 ^ (b + 1) :=
      le_trans (by omega : N₁ ≤ b + 1) (le_of_lt (lt_two_pow_self (b + 1)))
    have hM_pos : (0 : ℝ) < ((2 ^ (b + 1) : ℕ) : ℝ) := by positivity
    have hdist : dist ((((Finset.range (2 ^ (b + 1))).filter P).card : ℝ) /
        ((2 ^ (b + 1) : ℕ) : ℝ)) 1 < η := hN₁ (2 ^ (b + 1)) hM_ge
    rw [Real.dist_eq] at hdist
    have hcard_sum :
        ((Finset.range (2 ^ (b + 1))).filter P).card +
          ((Finset.range (2 ^ (b + 1))).filter (fun n => ¬ P n)).card = 2 ^ (b + 1) := by
      rw [card_filter, card_filter, ← sum_add_distrib]
      have hone : ∀ n ∈ Finset.range (2 ^ (b + 1)),
          ((if P n then 1 else 0) + (if ¬ P n then 1 else 0) : ℕ) = 1 := by
        intro n _
        by_cases hp : P n <;> simp [hp]
      rw [sum_congr rfl hone]
      simp
    have hcard_real :
        (((Finset.range (2 ^ (b + 1))).filter (fun n => ¬ P n)).card : ℝ) =
          ((2 ^ (b + 1) : ℕ) : ℝ) - (((Finset.range (2 ^ (b + 1))).filter P).card : ℝ) := by
      have hc : (((Finset.range (2 ^ (b + 1))).filter P).card : ℝ) +
          (((Finset.range (2 ^ (b + 1))).filter (fun n => ¬ P n)).card : ℝ) =
          ((2 ^ (b + 1) : ℕ) : ℝ) := by exact_mod_cast hcard_sum
      linarith
    have hbad_div :
        (((Finset.range (2 ^ (b + 1))).filter (fun n => ¬ P n)).card : ℝ) /
          ((2 ^ (b + 1) : ℕ) : ℝ) < η := by
      have h1 : 1 - (((Finset.range (2 ^ (b + 1))).filter P).card : ℝ) /
          ((2 ^ (b + 1) : ℕ) : ℝ) < η := (abs_lt.mp hdist).1 |> fun h => by linarith
      have heq : 1 - (((Finset.range (2 ^ (b + 1))).filter P).card : ℝ) /
          ((2 ^ (b + 1) : ℕ) : ℝ) =
          (((Finset.range (2 ^ (b + 1))).filter (fun n => ¬ P n)).card : ℝ) /
            ((2 ^ (b + 1) : ℕ) : ℝ) := by
        rw [hcard_real]
        field_simp [hM_pos.ne']
      linarith
    have hbad_range :
        (((Finset.range (2 ^ (b + 1))).filter (fun n => ¬ P n)).card : ℝ) ≤
          η * ((2 ^ (b + 1) : ℕ) : ℝ) :=
      le_of_lt ((div_lt_iff₀ hM_pos).mp hbad_div)
    have hsub_Ico :
        (Finset.Ico (2 ^ b) (2 ^ (b + 1))).filter (fun n => ¬ P n) ⊆
          (Finset.range (2 ^ (b + 1))).filter (fun n => ¬ P n) := by
      intro n hn
      obtain ⟨hnI, hnp⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp hnI).2, hnp⟩
    have hbad_Ico :
        (((Finset.Ico (2 ^ b) (2 ^ (b + 1))).filter (fun n => ¬ P n)).card : ℝ) ≤
          (2 * η) * ((2 ^ b : ℕ) : ℝ) := by
      have hle_card :
          (((Finset.Ico (2 ^ b) (2 ^ (b + 1))).filter (fun n => ¬ P n)).card : ℝ) ≤
            (((Finset.range (2 ^ (b + 1))).filter (fun n => ¬ P n)).card : ℝ) := by
        exact_mod_cast card_le_card hsub_Ico
      have hpow2 : ((2 ^ (b + 1) : ℕ) : ℝ) = 2 * ((2 ^ b : ℕ) : ℝ) := by
        rw [pow_succ]
        push_cast
        ring
      rw [hpow2] at hbad_range
      linarith
    have h2b_pos : (0 : ℝ) < ((2 ^ b : ℕ) : ℝ) := by positivity
    calc ∑ n ∈ (Finset.Ico (2 ^ b) (2 ^ (b + 1))).filter (fun n => ¬ P n), (1 : ℝ) / (n : ℝ)
        ≤ ∑ _n ∈ (Finset.Ico (2 ^ b) (2 ^ (b + 1))).filter (fun n => ¬ P n),
            (1 : ℝ) / ((2 ^ b : ℕ) : ℝ) := by
          refine sum_le_sum fun n hn => ?_
          have hn_ge : ((2 ^ b : ℕ) : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (mem_Ico.mp (mem_filter.mp hn).1).1
          exact one_div_le_one_div_of_le h2b_pos hn_ge
      _ = (((Finset.Ico (2 ^ b) (2 ^ (b + 1))).filter (fun n => ¬ P n)).card : ℝ) *
            ((1 : ℝ) / ((2 ^ b : ℕ) : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ((2 * η) * ((2 ^ b : ℕ) : ℝ)) * ((1 : ℝ) / ((2 ^ b : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hbad_Ico (by positivity)
      _ = 2 * η := by
          field_simp [h2b_pos.ne']
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * ((harmonicRange (2 ^ b₀) + 1) / (ε / 2)))
  refine ⟨max (2 ^ (b₀ + 1)) (2 ^ (K + 1)), fun N hN => ?_⟩
  have hN_b₀ : 2 ^ (b₀ + 1) ≤ N := le_trans (le_max_left _ _) hN
  have hN_K : 2 ^ (K + 1) ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : 0 < N := lt_of_lt_of_le (by positivity) hN_b₀
  obtain ⟨B, hBN_lo, hBN_hi⟩ := Collatz.KorecDensity.exists_dyadic_shell hN_pos
  have hb₀_lt_B : b₀ < B := by
    by_contra hle
    have hpow : 2 ^ (B + 1) ≤ 2 ^ (b₀ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hB1 : 1 ≤ B := by omega
  have hlog_B : (B : ℝ) / 2 ≤ Real.log (N : ℝ) := half_mul_le_log_of_two_pow_le hBN_lo
  have hlog_K : ((K + 1 : ℕ) : ℝ) / 2 ≤ Real.log (N : ℝ) := half_mul_le_log_of_two_pow_le hN_K
  have hlog_pos : 0 < Real.log (N : ℝ) := by
    have : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) / 2 := by positivity
    linarith
  have hbad_sum :
      ∑ n ∈ (Finset.range N).filter (fun n => 0 < n ∧ ¬ P n), (1 : ℝ) / (n : ℝ) ≤
        harmonicRange (2 ^ b₀) + (ε / 2) * Real.log (N : ℝ) := by
    have hdyad := sum_inv_filter_range_le_dyadic (fun n => ¬ P n) (by omega : b₀ ≤ B) hBN_hi
    have hshells :
        ∑ b ∈ Finset.Ico b₀ (B + 1),
          ∑ n ∈ (Finset.Ico (2 ^ b) (2 ^ (b + 1))).filter (fun n => ¬ P n), (1 : ℝ) / (n : ℝ) ≤
          ((B + 1 : ℕ) : ℝ) * (2 * η) := by
      calc ∑ b ∈ Finset.Ico b₀ (B + 1),
            ∑ n ∈ (Finset.Ico (2 ^ b) (2 ^ (b + 1))).filter (fun n => ¬ P n), (1 : ℝ) / (n : ℝ)
          ≤ ∑ _b ∈ Finset.Ico b₀ (B + 1), (2 * η) :=
            sum_le_sum fun b hb => hshell_bad b (mem_Ico.mp hb).1
        _ = ((Finset.Ico b₀ (B + 1)).card : ℝ) * (2 * η) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ((B + 1 : ℕ) : ℝ) * (2 * η) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [Nat.card_Ico]
            exact_mod_cast (Nat.sub_le (B + 1) b₀)
    have hB_log : ((B + 1 : ℕ) : ℝ) * (2 * η) ≤ (ε / 2) * Real.log (N : ℝ) := by
      have hB_cast : ((B + 1 : ℕ) : ℝ) ≤ 2 * (B : ℝ) := by
        have : B + 1 ≤ 2 * B := by omega
        exact_mod_cast this
      have hB4 : ((B + 1 : ℕ) : ℝ) ≤ 4 * Real.log (N : ℝ) := by linarith
      have hmul := mul_le_mul_of_nonneg_right hB4 (by positivity : (0 : ℝ) ≤ 2 * η)
      have hrew : 4 * Real.log (N : ℝ) * (2 * η) = (ε / 2) * Real.log (N : ℝ) := by
        dsimp [η]
        ring
      linarith
    linarith
  have hpart := harmonicRange_eq_add_compl P N
  set S := ∑ n ∈ (Finset.range N).filter (fun n => 0 < n ∧ P n), (1 : ℝ) / (n : ℝ)
  have hS_hi : S ≤ 1 + Real.log (N : ℝ) := by
    have hnn : 0 ≤ ∑ n ∈ (Finset.range N).filter (fun n => 0 < n ∧ ¬ P n), (1 : ℝ) / (n : ℝ) :=
      sum_nonneg fun _ _ => by positivity
    have h1 := harmonicRange_le_one_add_log (by omega : 1 ≤ N)
    linarith
  have hS_lo : (1 - ε / 2) * Real.log (N : ℝ) - harmonicRange (2 ^ b₀) ≤ S := by
    have h1 := log_le_harmonicRange (by omega : 1 ≤ N)
    linarith
  have hrem_lt : (harmonicRange (2 ^ b₀) + 1) / Real.log (N : ℝ) < ε / 2 := by
    have hK_half : (harmonicRange (2 ^ b₀) + 1) / (ε / 2) < Real.log (N : ℝ) := by
      push_cast at hlog_K
      linarith
    have hhalf_pos : 0 < ε / 2 := by linarith
    have hmul := mul_lt_mul_of_pos_right hK_half hhalf_pos
    rw [div_mul_cancel₀ _ hhalf_pos.ne'] at hmul
    exact (div_lt_iff₀ hlog_pos).mpr (by linarith)
  have hH_nn : 0 ≤ harmonicRange (2 ^ b₀) := harmonicRange_nonneg _
  have hH_lt : harmonicRange (2 ^ b₀) / Real.log (N : ℝ) < ε / 2 := by
    have hle : harmonicRange (2 ^ b₀) / Real.log (N : ℝ) ≤
        (harmonicRange (2 ^ b₀) + 1) / Real.log (N : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hlog_pos.le
    exact lt_of_le_of_lt hle hrem_lt
  have h1_lt : (1 : ℝ) / Real.log (N : ℝ) < ε := by
    have hle : (1 : ℝ) / Real.log (N : ℝ) ≤
        (harmonicRange (2 ^ b₀) + 1) / Real.log (N : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hlog_pos.le
    linarith
  have hdiv_hi : S / Real.log (N : ℝ) < 1 + ε := by
    have hle : S / Real.log (N : ℝ) ≤ 1 + (1 : ℝ) / Real.log (N : ℝ) := by
      rw [div_le_iff₀ hlog_pos]
      have hmul : (1 + (1 : ℝ) / Real.log (N : ℝ)) * Real.log (N : ℝ) = Real.log (N : ℝ) + 1 := by
        field_simp [hlog_pos.ne']
      linarith
    linarith
  have hdiv_lo : 1 - ε < S / Real.log (N : ℝ) := by
    have hle : (1 - ε / 2) - harmonicRange (2 ^ b₀) / Real.log (N : ℝ) ≤ S / Real.log (N : ℝ) := by
      rw [le_div_iff₀ hlog_pos]
      have hmul : ((1 - ε / 2) - harmonicRange (2 ^ b₀) / Real.log (N : ℝ)) * Real.log (N : ℝ) =
          (1 - ε / 2) * Real.log (N : ℝ) - harmonicRange (2 ^ b₀) := by
        field_simp [hlog_pos.ne']
      linarith
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Korec (1994) All-Exponent Logarithmic-Density Theorem (`orbitMin` form).**
For every `c > Real.log 3 / Real.log 4`, almost all positive integers `n` in logarithmic density
satisfy `(orbitMin n : ℝ) < (n : ℝ) ^ c`. -/
theorem korec_orbitMin_lt_rpow_logDensity {c : ℝ} (hc : Real.log 3 / Real.log 4 < c) :
    open Classical in
    Collatz.LogDensityOne (fun n : ℕ => (Collatz.orbitMin n : ℝ) < (n : ℝ) ^ c) := by
  classical
  exact logDensityOne_of_naturalDensityOne _
    (Collatz.KorecDensity.korec_orbitMin_lt_rpow_density hc)

/-- **Korec (1994) All-Exponent Logarithmic-Density Theorem (iterate form).**
For every `c > Real.log 3 / Real.log 4`, almost all positive integers `n` in logarithmic density
satisfy `∃ k, (T^[k] n : ℝ) < (n : ℝ) ^ c`. -/
theorem korec_iterate_lt_rpow_logDensity {c : ℝ} (hc : Real.log 3 / Real.log 4 < c) :
    open Classical in
    Collatz.LogDensityOne (fun n : ℕ => ∃ k : ℕ, (Collatz.T^[k] n : ℝ) < (n : ℝ) ^ c) := by
  classical
  exact logDensityOne_of_naturalDensityOne _
    (Collatz.KorecDensity.korec_iterate_lt_rpow_density hc)

/-- **Korec (1994) `⌊log₂ n⌋`-Step Shortcut Logarithmic-Density Theorem.**
For every `c > Real.log 3 / Real.log 4`, `(T₁^[Nat.log 2 n] n : ℝ) < (n : ℝ) ^ c` holds with
logarithmic density `1`. -/
theorem korec_T₁_log2_lt_rpow_logDensity {c : ℝ} (hc : Real.log 3 / Real.log 4 < c) :
    open Classical in
    Collatz.LogDensityOne (fun n : ℕ => (Collatz.T₁^[Nat.log 2 n] n : ℝ) < (n : ℝ) ^ c) := by
  classical
  exact logDensityOne_of_naturalDensityOne _
    (Collatz.KorecDensity.korec_T₁_log2_lt_rpow_density hc)

/-- **Logarithmic-Density Sharpness at `k = ⌊log₂ n⌋`.**
For every `c < Real.log 3 / Real.log 4`, `(n : ℝ) ^ c < (T₁^[Nat.log 2 n] n : ℝ)` holds with
logarithmic density `1`. -/
theorem korec_log2_lower_barrier_logDensity {c : ℝ} (hc : c < Real.log 3 / Real.log 4) :
    open Classical in
    Collatz.LogDensityOne (fun n : ℕ => (n : ℝ) ^ c < (Collatz.T₁^[Nat.log 2 n] n : ℝ)) := by
  classical
  exact logDensityOne_of_naturalDensityOne _
    (Collatz.KorecDensity.korec_log2_lower_barrier_density hc)

/-- **Terras–Everett Logarithmic-Density Theorem.**
Almost every integer `n` in logarithmic density has finite stopping time (`stoppingTime n < ⊤`). -/
theorem terrasEverett_logDensity :
    open Classical in
    Collatz.LogDensityOne (fun n : ℕ => Collatz.stoppingTime n < ⊤) := by
  classical
  exact logDensityOne_of_naturalDensityOne _ Collatz.Terras.terrasEverett

/-! ## Part 3: Exact Equivalence & Diagonalization Characterization of `Collatz.Tao` -/

/-- **Logarithmic Tightness of `orbitMin`.**
For every `ε > 0`, there exist a constant threshold `B : ℕ` and a cutoff `N₀ : ℕ` such that for
all `N ≥ N₀`, the logarithmic mass of `{0 < n < N | orbitMin n ≤ B}` is at least
`(1 - ε) * Real.log N`. -/
def LogTightOrbitMin : Prop :=
  open Classical in
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
    (1 - ε) * Real.log (N : ℝ) ≤
      ∑ n ∈ (Finset.range N).filter (fun n => 0 < n ∧ Collatz.orbitMin n ≤ B), (1 : ℝ) / n

/-- `(←)` **Logarithmic tightness implies `Collatz.Tao`.** -/
theorem tao_of_logTightOrbitMin (hTight : LogTightOrbitMin) : Collatz.Tao := by
  classical
  intro f hf
  unfold Collatz.LogDensityOne
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨B, N₁, hBN₁⟩ := hTight (ε / 2) (by linarith)
  obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp hf ((B : ℝ) + 1)
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * ((harmonicRange M + 1) / (ε / 2)))
  refine ⟨max N₁ (2 ^ (K + 1)), fun N hN => ?_⟩
  have hN_N₁ : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN_K : 2 ^ (K + 1) ≤ N := le_trans (le_max_right _ _) hN
  have hN1 : 1 ≤ N := le_trans (Nat.one_le_pow _ _ (by norm_num)) hN_K
  have hlog_K : ((K + 1 : ℕ) : ℝ) / 2 ≤ Real.log (N : ℝ) := half_mul_le_log_of_two_pow_le hN_K
  have hlog_pos : 0 < Real.log (N : ℝ) := by
    have : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) / 2 := by positivity
    linarith
  set S := ∑ n ∈ (Finset.range N).filter
    (fun n => 0 < n ∧ (Collatz.orbitMin n : ℝ) < f n), (1 : ℝ) / (n : ℝ)
  have hsub_hi :
      (Finset.range N).filter (fun n => 0 < n ∧ (Collatz.orbitMin n : ℝ) < f n) ⊆
        (Finset.range N).filter (fun n => 0 < n) := by
    intro n hn
    obtain ⟨hnr, hnp, _⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hnr, hnp⟩
  have hS_hi : S ≤ 1 + Real.log (N : ℝ) :=
    le_trans (sum_le_sum_of_subset_of_nonneg hsub_hi fun _ _ _ => by positivity)
      (harmonicRange_le_one_add_log hN1)
  have hsub_lo :
      (Finset.range N).filter (fun n => 0 < n ∧ Collatz.orbitMin n ≤ B) ⊆
        (Finset.range M).filter (fun n => 0 < n) ∪
          (Finset.range N).filter (fun n => 0 < n ∧ (Collatz.orbitMin n : ℝ) < f n) := by
    intro n hn
    obtain ⟨hnr, hnp, horb⟩ := mem_filter.mp hn
    by_cases hnM : n < M
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hnM, hnp⟩)
    · refine mem_union_right _ (mem_filter.mpr ⟨hnr, hnp, ?_⟩)
      have hf_ge : (B : ℝ) + 1 ≤ f n := hM n (by omega)
      have horb_real : (Collatz.orbitMin n : ℝ) ≤ (B : ℝ) := by exact_mod_cast horb
      linarith
  have hf_nn : ∀ n : ℕ, 0 ≤ (1 : ℝ) / (n : ℝ) := fun _ => by positivity
  have hS_lo : (1 - ε / 2) * Real.log (N : ℝ) - harmonicRange M ≤ S := by
    have h1 := hBN₁ N hN_N₁
    have h2 : ∑ n ∈ (Finset.range N).filter (fun n => 0 < n ∧ Collatz.orbitMin n ≤ B),
          (1 : ℝ) / (n : ℝ) ≤ harmonicRange M + S :=
      le_trans (sum_le_sum_of_subset_of_nonneg hsub_lo fun _ _ _ => hf_nn _)
        (sum_union_le_of_nonneg _ _ hf_nn)
    linarith
  have hrem_lt : (harmonicRange M + 1) / Real.log (N : ℝ) < ε / 2 := by
    have hK_half : (harmonicRange M + 1) / (ε / 2) < Real.log (N : ℝ) := by
      push_cast at hlog_K
      linarith
    have hhalf_pos : 0 < ε / 2 := by linarith
    have hmul := mul_lt_mul_of_pos_right hK_half hhalf_pos
    rw [div_mul_cancel₀ _ hhalf_pos.ne'] at hmul
    exact (div_lt_iff₀ hlog_pos).mpr (by linarith)
  have hHM_nn : 0 ≤ harmonicRange M := harmonicRange_nonneg M
  have hHM_lt : harmonicRange M / Real.log (N : ℝ) < ε / 2 :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith) hlog_pos.le) hrem_lt
  have h1_lt : (1 : ℝ) / Real.log (N : ℝ) < ε := by
    have hle : (1 : ℝ) / Real.log (N : ℝ) ≤ (harmonicRange M + 1) / Real.log (N : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hlog_pos.le
    linarith
  have hdiv_hi : S / Real.log (N : ℝ) < 1 + ε := by
    have hle : S / Real.log (N : ℝ) ≤ 1 + (1 : ℝ) / Real.log (N : ℝ) := by
      rw [div_le_iff₀ hlog_pos]
      have hmul : (1 + (1 : ℝ) / Real.log (N : ℝ)) * Real.log (N : ℝ) = Real.log (N : ℝ) + 1 := by
        field_simp [hlog_pos.ne']
      linarith
    linarith
  have hdiv_lo : 1 - ε < S / Real.log (N : ℝ) := by
    have hle : (1 - ε / 2) - harmonicRange M / Real.log (N : ℝ) ≤ S / Real.log (N : ℝ) := by
      rw [le_div_iff₀ hlog_pos]
      have hmul : ((1 - ε / 2) - harmonicRange M / Real.log (N : ℝ)) * Real.log (N : ℝ) =
          (1 - ε / 2) * Real.log (N : ℝ) - harmonicRange M := by
        field_simp [hlog_pos.ne']
      linarith
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Helper sequence recursively advancing along counterexample scales `nextN`. -/
def diagNSeq (nextN : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => 2
  | k + 1 => nextN (k + 1) (diagNSeq nextN k + 1)

/-- `(→)` **`Collatz.Tao` implies logarithmic tightness (via exact diagonalization).** -/
theorem logTightOrbitMin_of_tao (hTao : Collatz.Tao) : LogTightOrbitMin := by
  classical
  by_contra hnot
  unfold LogTightOrbitMin at hnot
  simp only [not_forall, not_exists, not_le] at hnot
  obtain ⟨ε₀, hε₀, hbad⟩ := hnot
  let nextN (B N₀ : ℕ) : ℕ := Classical.choose (hbad B N₀)
  have hnext_ge : ∀ B N₀ : ℕ, N₀ ≤ nextN B N₀ :=
    fun B N₀ => (Classical.choose_spec (hbad B N₀)).1
  have hnext_lt : ∀ B N₀ : ℕ,
      (∑ n ∈ (Finset.range (nextN B N₀)).filter (fun n => 0 < n ∧ Collatz.orbitMin n ≤ B),
        (1 : ℝ) / (n : ℝ)) < (1 - ε₀) * Real.log ((nextN B N₀ : ℕ) : ℝ) :=
    fun B N₀ => (Classical.choose_spec (hbad B N₀)).2
  let diagN : ℕ → ℕ := diagNSeq nextN
  have hdiag_zero : diagN 0 = 2 := rfl
  have hdiag_succ : ∀ k : ℕ, diagN (k + 1) = nextN (k + 1) (diagN k + 1) := fun _ => rfl
  have hdiag_step : ∀ k : ℕ, diagN k + 1 ≤ diagN (k + 1) := by
    intro k
    rw [hdiag_succ]
    exact hnext_ge (k + 1) (diagN k + 1)
  have hdiag_lower : ∀ k : ℕ, k + 2 ≤ diagN k := by
    intro k
    induction k with
    | zero => rw [hdiag_zero]
    | succ k ih =>
        have hst := hdiag_step k
        omega
  have hdiag_mono : ∀ {i j : ℕ}, i ≤ j → diagN i ≤ diagN j := by
    intro i j hij
    induction j with
    | zero =>
        have hi : i = 0 := by omega
        subst hi
        rfl
    | succ j ih =>
        rcases Nat.eq_or_lt_of_le hij with rfl | hlt
        · rfl
        · exact le_trans (ih (by omega)) (by have := hdiag_step j; omega)
  have hex : ∀ n : ℕ, ∃ k : ℕ, n < diagN (k + 1) := by
    intro n
    refine ⟨n, ?_⟩
    have hlow := hdiag_lower (n + 1)
    omega
  let f : ℕ → ℝ := fun n => ((Nat.find (hex n) + 1 : ℕ) : ℝ)
  have hf_tendsto : Filter.Tendsto f Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro R
    obtain ⟨K, hK⟩ := exists_nat_ge R
    refine ⟨diagN K, fun n hn => ?_⟩
    have hK_le : K ≤ Nat.find (hex n) + 1 := by
      rcases K with _ | m
      · omega
      · by_contra hlt
        have hfind_le : Nat.find (hex n) + 1 ≤ m + 1 := by omega
        have hn_lt : n < diagN (Nat.find (hex n) + 1) := Nat.find_spec (hex n)
        have hmono : diagN (Nat.find (hex n) + 1) ≤ diagN (m + 1) := hdiag_mono hfind_le
        omega
    have hcast : (K : ℝ) ≤ ((Nat.find (hex n) + 1 : ℕ) : ℝ) := by exact_mod_cast hK_le
    exact le_trans hK hcast
  have hratio_bad : ∀ k : ℕ,
      (∑ n ∈ (Finset.range (diagN (k + 1))).filter
        (fun n => 0 < n ∧ (Collatz.orbitMin n : ℝ) < f n), (1 : ℝ) / (n : ℝ)) /
        Real.log ((diagN (k + 1) : ℕ) : ℝ) < 1 - ε₀ := by
    intro k
    have h2_le : 2 ^ 1 ≤ diagN (k + 1) := by
      have hlow := hdiag_lower (k + 1)
      omega
    have hlog_pos : 0 < Real.log ((diagN (k + 1) : ℕ) : ℝ) := by
      have hhalf := half_mul_le_log_of_two_pow_le h2_le
      linarith
    have hsub :
        (Finset.range (diagN (k + 1))).filter
          (fun n => 0 < n ∧ (Collatz.orbitMin n : ℝ) < f n) ⊆
        (Finset.range (diagN (k + 1))).filter
          (fun n => 0 < n ∧ Collatz.orbitMin n ≤ k + 1) := by
      intro n hn
      obtain ⟨hnr, hnp, horb_lt⟩ := mem_filter.mp hn
      have hn_lt : n < diagN (k + 1) := mem_range.mp hnr
      have hfind_le : Nat.find (hex n) ≤ k := Nat.find_min' (hex n) hn_lt
      have hfn_le : f n ≤ ((k + 1 : ℕ) : ℝ) := by
        dsimp [f]
        exact_mod_cast Nat.add_le_add_right hfind_le 1
      have horb_k : (Collatz.orbitMin n : ℝ) < ((k + 1 : ℕ) : ℝ) :=
        lt_of_lt_of_le horb_lt hfn_le
      have horb_nat : Collatz.orbitMin n < k + 1 := by exact_mod_cast horb_k
      exact mem_filter.mpr ⟨hnr, hnp, by omega⟩
    have hsum_le :
        (∑ n ∈ (Finset.range (diagN (k + 1))).filter
          (fun n => 0 < n ∧ (Collatz.orbitMin n : ℝ) < f n), (1 : ℝ) / (n : ℝ)) ≤
        (∑ n ∈ (Finset.range (diagN (k + 1))).filter
          (fun n => 0 < n ∧ Collatz.orbitMin n ≤ k + 1), (1 : ℝ) / (n : ℝ)) :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hsum_lt :
        (∑ n ∈ (Finset.range (diagN (k + 1))).filter
          (fun n => 0 < n ∧ Collatz.orbitMin n ≤ k + 1), (1 : ℝ) / (n : ℝ)) <
          (1 - ε₀) * Real.log ((diagN (k + 1) : ℕ) : ℝ) := by
      rw [hdiag_succ]
      exact hnext_lt (k + 1) (diagN k + 1)
    exact (div_lt_iff₀ hlog_pos).mpr (lt_of_le_of_lt hsum_le hsum_lt)
  have hlim := Metric.tendsto_atTop.mp (hTao f hf_tendsto) ε₀ hε₀
  obtain ⟨M₀, hM₀⟩ := hlim
  have hM_le : M₀ ≤ diagN (M₀ + 1) := by
    have hlow := hdiag_lower (M₀ + 1)
    omega
  have hdist := hM₀ (diagN (M₀ + 1)) hM_le
  rw [Real.dist_eq, abs_lt] at hdist
  have hlt := hratio_bad M₀
  linarith

/-- **Exact Unconditional Equivalence Between `Collatz.Tao` and `LogTightOrbitMin`.** -/
theorem tao_iff_logTightOrbitMin : Collatz.Tao ↔ LogTightOrbitMin :=
  ⟨logTightOrbitMin_of_tao, tao_of_logTightOrbitMin⟩

/-- **Constant-Threshold Lower Log-Density Criterion for `Collatz.Tao`.** -/
theorem tao_of_const_logDensity
    (h : ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ᶠ N : ℕ in Filter.atTop,
      (1 - ε) * Real.log (N : ℝ) ≤
        open Classical in
        ∑ n ∈ (Finset.range N).filter (fun n => 0 < n ∧ Collatz.orbitMin n ≤ B), (1 : ℝ) / n) :
    Collatz.Tao := by
  apply tao_of_logTightOrbitMin
  intro ε hε
  obtain ⟨B, hev⟩ := h ε hε
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  exact ⟨B, N₀, hN₀⟩

/-! ### Iterated Dyadic-Scale Contraction Criterion for `Collatz.Tao` -/

/-- Monotonicity of `orbitMin` along forward Collatz iterates `T^[k]`. -/
theorem orbitMin_le_orbitMin_iterate (n k : ℕ) :
    Collatz.orbitMin n ≤ Collatz.orbitMin (Collatz.T^[k] n) := by
  have hne : (Set.range fun j : ℕ => Collatz.T^[j] (Collatz.T^[k] n)).Nonempty :=
    ⟨Collatz.T^[0] (Collatz.T^[k] n), 0, rfl⟩
  have hmem := Nat.sInf_mem hne
  obtain ⟨j, hj⟩ := hmem
  change Collatz.T^[j] (Collatz.T^[k] n) = Collatz.orbitMin (Collatz.T^[k] n) at hj
  rw [← Function.iterate_add_apply] at hj
  rw [← hj]
  exact Nat.sInf_le ⟨j + k, rfl⟩

/-- Monotonicity of `orbitMin` along Syracuse iterates `syracuse^[k]` for odd `n`. -/
theorem orbitMin_le_orbitMin_syracuse_iterate {n : ℕ} (k : ℕ) (hn : n % 2 = 1) :
    Collatz.orbitMin n ≤ Collatz.orbitMin (Collatz.syracuse^[k] n) := by
  rw [← T_iterate_syrValSum_add_eq_syracuse_iterate k hn]
  exact orbitMin_le_orbitMin_iterate n (syrValSum n k + k)

/-- Logarithmic exception mass on the dyadic shell `[2 ^ b, 2 ^ (b + 1))` above threshold `B`. -/
noncomputable def dyadicLogExc (B b : ℕ) : ℝ :=
  open Classical in
  ∑ n ∈ (Finset.Ico (2 ^ b) (2 ^ (b + 1))).filter (fun n => B < Collatz.orbitMin n),
    (1 : ℝ) / (n : ℝ)

lemma dyadicLogExc_nonneg (B b : ℕ) : 0 ≤ dyadicLogExc B b :=
  sum_nonneg fun _ _ => by positivity

/-- On every dyadic shell `b ≤ b₀`, `orbitMin n ≤ n < 2 ^ (b₀ + 1)`, so the exception mass above
`B = 2 ^ (b₀ + 1)` vanishes identically. -/
lemma dyadicLogExc_eq_zero_of_le {b b₀ : ℕ} (hb : b ≤ b₀) :
    dyadicLogExc (2 ^ (b₀ + 1)) b = 0 := by
  classical
  unfold dyadicLogExc
  refine sum_eq_zero fun n hn => ?_
  exfalso
  obtain ⟨hnI, hgt⟩ := mem_filter.mp hn
  have hn_lt : n < 2 ^ (b₀ + 1) :=
    lt_of_lt_of_le (mem_Ico.mp hnI).2 (Nat.pow_le_pow_right (by norm_num) (by omega))
  have horb_le : Collatz.orbitMin n ≤ n := Nat.sInf_le ⟨0, rfl⟩
  omega

/-- Uniform dyadic-shell logarithmic exception decay implies `LogTightOrbitMin`. -/
theorem logTightOrbitMin_of_dyadicLogExc
    (h : ∀ δ : ℝ, 0 < δ → ∃ B : ℕ, ∃ b₁ : ℕ, ∀ b ≥ b₁, dyadicLogExc B b ≤ δ) :
    LogTightOrbitMin := by
  classical
  intro ε hε
  obtain ⟨B, b₁, hBb₁⟩ := h (ε / 8) (by linarith)
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * (harmonicRange (2 ^ b₁) / (ε / 2)))
  refine ⟨B, max (2 ^ (b₁ + 1)) (2 ^ (K + 1)), fun N hN => ?_⟩
  have hN_b₁ : 2 ^ (b₁ + 1) ≤ N := le_trans (le_max_left _ _) hN
  have hN_K : 2 ^ (K + 1) ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : 0 < N := lt_of_lt_of_le (by positivity) hN_b₁
  obtain ⟨L, hLN_lo, hLN_hi⟩ := Collatz.KorecDensity.exists_dyadic_shell hN_pos
  have hb₁_lt_L : b₁ < L := by
    by_contra hle
    have hpow : 2 ^ (L + 1) ≤ 2 ^ (b₁ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hlog_L : (L : ℝ) / 2 ≤ Real.log (N : ℝ) := half_mul_le_log_of_two_pow_le hLN_lo
  have hlog_K : ((K + 1 : ℕ) : ℝ) / 2 ≤ Real.log (N : ℝ) := half_mul_le_log_of_two_pow_le hN_K
  have hlog_pos : 0 < Real.log (N : ℝ) := by
    have : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) / 2 := by positivity
    linarith
  have hbad_sum :
      ∑ n ∈ (Finset.range N).filter (fun n => 0 < n ∧ ¬ Collatz.orbitMin n ≤ B),
        (1 : ℝ) / (n : ℝ) ≤ harmonicRange (2 ^ b₁) + (ε / 2) * Real.log (N : ℝ) := by
    have hdyad := sum_inv_filter_range_le_dyadic
      (fun n => ¬ Collatz.orbitMin n ≤ B) (by omega : b₁ ≤ L) hLN_hi
    have hshells :
        ∑ b ∈ Finset.Ico b₁ (L + 1),
          ∑ n ∈ (Finset.Ico (2 ^ b) (2 ^ (b + 1))).filter
            (fun n => ¬ Collatz.orbitMin n ≤ B), (1 : ℝ) / (n : ℝ) ≤
          ((L + 1 : ℕ) : ℝ) * (ε / 8) := by
      calc ∑ b ∈ Finset.Ico b₁ (L + 1),
            ∑ n ∈ (Finset.Ico (2 ^ b) (2 ^ (b + 1))).filter
              (fun n => ¬ Collatz.orbitMin n ≤ B), (1 : ℝ) / (n : ℝ)
          = ∑ b ∈ Finset.Ico b₁ (L + 1), dyadicLogExc B b := by
            refine sum_congr rfl fun b _ => ?_
            unfold dyadicLogExc
            refine sum_congr ?_ fun _ _ => rfl
            refine filter_congr fun n _ => ?_
            exact not_le
        _ ≤ ∑ _b ∈ Finset.Ico b₁ (L + 1), (ε / 8) :=
            sum_le_sum fun b hb => hBb₁ b (mem_Ico.mp hb).1
        _ = ((Finset.Ico b₁ (L + 1)).card : ℝ) * (ε / 8) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ((L + 1 : ℕ) : ℝ) * (ε / 8) := by
            refine mul_le_mul_of_nonneg_right ?_ (by linarith)
            rw [Nat.card_Ico]
            exact_mod_cast (Nat.sub_le (L + 1) b₁)
    have hL_log : ((L + 1 : ℕ) : ℝ) * (ε / 8) ≤ (ε / 2) * Real.log (N : ℝ) := by
      have hL_cast : ((L + 1 : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by
        have : L + 1 ≤ 2 * L := by omega
        exact_mod_cast this
      have hL4 : ((L + 1 : ℕ) : ℝ) ≤ 4 * Real.log (N : ℝ) := by linarith
      have hmul := mul_le_mul_of_nonneg_right hL4 (by linarith : (0 : ℝ) ≤ ε / 8)
      have hrew : 4 * Real.log (N : ℝ) * (ε / 8) = (ε / 2) * Real.log (N : ℝ) := by ring
      linarith
    linarith
  have hHb₁_le : harmonicRange (2 ^ b₁) ≤ (ε / 2) * Real.log (N : ℝ) := by
    have hK_half : harmonicRange (2 ^ b₁) / (ε / 2) < Real.log (N : ℝ) := by
      push_cast at hlog_K
      linarith
    have hhalf_pos : 0 < ε / 2 := by linarith
    have hmul := mul_lt_mul_of_pos_right hK_half hhalf_pos
    rw [div_mul_cancel₀ _ hhalf_pos.ne'] at hmul
    linarith
  have hpart := harmonicRange_eq_add_compl (fun n => Collatz.orbitMin n ≤ B) N
  have hlog_le := log_le_harmonicRange (by omega : 1 ≤ N)
  linarith

/-- **Iterated Dyadic Contraction Bridge to `Collatz.Tao`.**
If above some base bit-scale `b_min` every dyadic shell `b > b_min` transfers its logarithmic
`orbitMin`-exception mass above any threshold `B` to a contracted bit-scale `b' ≤ α * b`
(`0 < α < 1`) with additive logarithmic loss at most `C / b`, then telescoping across all
contracted scales yields `LogTightOrbitMin` and hence `Collatz.Tao`. -/
theorem tao_of_iterated_dyadic_contraction
    {α C : ℝ} {b_min : ℕ} (hα0 : 0 < α) (hα1 : α < 1) (hC : 0 ≤ C)
    (htransfer : ∀ (B b : ℕ), b_min < b →
      ∃ b' : ℕ, (b' : ℝ) ≤ α * (b : ℝ) ∧ dyadicLogExc B b ≤ dyadicLogExc B b' + C / (b : ℝ)) :
    Collatz.Tao := by
  apply tao_of_logTightOrbitMin
  apply logTightOrbitMin_of_dyadicLogExc
  intro δ hδ
  have h1α : 0 < 1 - α := by linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (C / ((1 - α) * δ))
  set b₀ : ℕ := max (max b_min 1) (K + 1)
  have hb₀_min : b_min ≤ b₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hb₀_pos_nat : 1 ≤ b₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hb₀_pos : (0 : ℝ) < (b₀ : ℝ) := by exact_mod_cast (by omega : 0 < b₀)
  set B : ℕ := 2 ^ (b₀ + 1)
  have hpot : ∀ b : ℕ,
      if b ≤ b₀ then dyadicLogExc B b = 0
      else dyadicLogExc B b ≤ (C / (1 - α)) * ((1 : ℝ) / (b₀ : ℝ) - α / (b : ℝ)) := by
    intro b
    induction b using Nat.strong_induction_on with
    | h b ih =>
        split_ifs with hb
        · exact dyadicLogExc_eq_zero_of_le hb
        · have hb₀_lt : b₀ < b := by omega
          have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
          obtain ⟨b', hb'_scale, hb'_exc⟩ := htransfer B b (lt_of_le_of_lt hb₀_min hb₀_lt)
          have hb'_lt_real : (b' : ℝ) < (b : ℝ) := by
            have h1 : α * (b : ℝ) < 1 * (b : ℝ) := mul_lt_mul_of_pos_right hα1 hb_pos
            linarith
          have hb'_lt : b' < b := by exact_mod_cast hb'_lt_real
          have hih := ih b' hb'_lt
          have hC_factor : 0 ≤ C / (1 - α) := div_nonneg hC h1α.le
          by_cases hb'₀ : b' ≤ b₀
          · rw [if_pos hb'₀] at hih
            rw [hih, zero_add] at hb'_exc
            have hinv_le : (1 : ℝ) / (b : ℝ) ≤ (1 : ℝ) / (b₀ : ℝ) :=
              one_div_le_one_div_of_le hb₀_pos (by exact_mod_cast hb₀_lt.le)
            have hdiff_ge : (1 - α) / (b : ℝ) ≤ (1 : ℝ) / (b₀ : ℝ) - α / (b : ℝ) := by
              have heq : (1 : ℝ) / (b : ℝ) - α / (b : ℝ) = (1 - α) / (b : ℝ) := by ring
              linarith
            have hmul := mul_le_mul_of_nonneg_left hdiff_ge hC_factor
            have hcancel : (C / (1 - α)) * ((1 - α) / (b : ℝ)) = C / (b : ℝ) := by
              field_simp [h1α.ne', hb_pos.ne']
            linarith
          · rw [if_neg hb'₀] at hih
            have hb'_pos : (0 : ℝ) < (b' : ℝ) := by exact_mod_cast (by omega : 0 < b')
            have hinv_scale : (1 : ℝ) / (b : ℝ) ≤ α / (b' : ℝ) := by
              rw [div_le_div_iff₀ hb_pos hb'_pos]
              linarith
            have hsub_le :
                (1 : ℝ) / (b₀ : ℝ) - α / (b' : ℝ) ≤ (1 : ℝ) / (b₀ : ℝ) - (1 : ℝ) / (b : ℝ) := by
              linarith
            have hmul := mul_le_mul_of_nonneg_left hsub_le hC_factor
            have halg :
                (C / (1 - α)) * ((1 : ℝ) / (b₀ : ℝ) - (1 : ℝ) / (b : ℝ)) + C / (b : ℝ) =
                  (C / (1 - α)) * ((1 : ℝ) / (b₀ : ℝ) - α / (b : ℝ)) := by
              field_simp [h1α.ne', hb₀_pos.ne', hb_pos.ne']
              ring
            linarith
  have hB_unif : ∀ b : ℕ, dyadicLogExc B b ≤ δ := by
    intro b
    have hb_pot := hpot b
    have hb₀_gt : C / ((1 - α) * δ) < (b₀ : ℝ) := by
      have hK_le : K + 1 ≤ b₀ := le_max_right _ _
      have hK_cast : (K : ℝ) < (b₀ : ℝ) := by
        have : K < b₀ := by omega
        exact_mod_cast this
      exact lt_trans hK hK_cast
    have htop_lt : C / ((1 - α) * (b₀ : ℝ)) < δ := by
      have h1 : (C / ((1 - α) * δ)) * ((1 - α) * δ) < (b₀ : ℝ) * ((1 - α) * δ) :=
        mul_lt_mul_of_pos_right hb₀_gt (mul_pos h1α hδ)
      have hne : (1 - α) * δ ≠ 0 := (mul_pos h1α hδ).ne'
      rw [div_mul_cancel₀ _ hne] at h1
      rw [div_lt_iff₀ (mul_pos h1α hb₀_pos)]
      linarith
    split_ifs at hb_pot with hb
    · linarith
    · have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
      have hαb_nn : 0 ≤ α / (b : ℝ) := div_nonneg hα0.le hb_pos.le
      have hC_factor : 0 ≤ C / (1 - α) := div_nonneg hC h1α.le
      have hdrop :
          (C / (1 - α)) * ((1 : ℝ) / (b₀ : ℝ) - α / (b : ℝ)) ≤
            (C / (1 - α)) * ((1 : ℝ) / (b₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hC_factor
      have heq : (C / (1 - α)) * ((1 : ℝ) / (b₀ : ℝ)) = C / ((1 - α) * (b₀ : ℝ)) := by
        field_simp [h1α.ne', hb₀_pos.ne']
      linarith
  exact ⟨B, 0, fun b _ => hB_unif b⟩

end SyracuseTaoBridge
end Collatz
