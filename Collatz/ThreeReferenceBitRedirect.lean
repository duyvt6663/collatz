import Collatz.Statements
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Fintype.Pi

/-!
# Three-Reference Coincidences, Low-Bit Sibling Redirections, and Two-Bit `3`-Adic Obstructions

Formalization of `W2078` (*"One changed starting bit can redirect a sibling while three reference
futures agree"*) and `W2071` (*"The same three later Collatz states can hide both choices for
earlier launches"*, `TK546` / `L276` on `N4841`):

1. **Lifting-the-Exponent (`v₃`) Obstruction to One-Bit and Two-Bit Mod-`3^b` Perturbations
   (`W2078` §4 & `W2071` §5)**:
   - A single changed bit (`± 2^i`) is never divisible by `3`, so no one-bit change preserves
     residue modulo `3^b` (`b ≥ 1`).
   - A two-bit perturbation at positions `i < j` (`d = j - i > 0`) alters an integer by
     `2^i (2^d ± 1)`. Among `2^d + 1` and `2^d - 1`, only `2^d - (-1)^d` (`twoBitDivFactor d`)
     is divisible by `3`, and its `3`-adic valuation satisfies
     `padicValNat 3 (twoBitDivFactor d) = 1 + padicValNat 3 d`.
   - Consequently, any two-bit perturbation at positions `i < j` preserving residue modulo `3^b`
     (`b ≥ 1`) satisfies `3^(b - 1) ∣ (j - i)` and `3^(b - 1) ≤ j - i`. No 1-bit or 2-bit
     perturbation inside `[t, t + W)` with `W ≤ 3^(b - 1)` can preserve residue modulo `3^b`;
     in particular, for `W ≤ C · m` and `b = ⌈A √m⌉₊` (`A, C > 0`), 1-bit and 2-bit mod-`3^b`
     perturbations are impossible for all `m` above an explicit threshold.

2. **Shortcut Sibling Dynamics, Future Invariance, and In-Kernel Certificates
   (`W2078` §§1–3 & `W2071` §1)**:
   - Formalizes low-bit sibling launches on `Collatz.T₁`, adjusted odd-departure counts,
     departure words, original-clock first arrival into `{1, 2}`, miss indicators, and future
     trajectory invariance after `(state, oddCount)` merger.
   - Certifies in-kernel (`decide +kernel`) inside the `q = 65889272032457749` block
     (`z = 2^23 · q + 256 · w + 16`):
     * `W2071` §1's four-integer `2 mod 3` quadruple (`w ∈ {3800, 18668, 16685, 19220}`),
     * `W2078` §2's 1-bit bit-`8` sibling-redirection witness pairs (`73`-step arrival shift),
     * `W2078` §3's minimal-distance (`d = 5`, bits `8` and `13`) 2-bit `2 mod 3` witness pairs.

3. **Two-Cut Landmark Assignment Combinatorics (`(k + 1)^2`, `W2071` §2)**:
   - Proves that monotone side-admissible assignments of `k` lower and `k` upper ordered auxiliary
     groups into `{lower, main, upper}` are in explicit bijection with `Fin (k + 1) × Fin (k + 1)`,
     have exact cardinality `(k + 1)^2`, and preserve full landmark chain order.

4. **Observational Indistinguishability and Predictor `L¹` Lower Bound (`W2071` §6)**:
   - Matching finite prefix/high-bit/mod-`3^b`/early-word data and the ordered triple of landmark
     `(state, oddCount)` pairs at `L + h` forces identical infinite future trajectories for all
     three landmarks from `L + h` onward, and forces combined pointwise `L¹` error `≥ η / 4`
     (and date-averaged error `≥ (η / 4) · (#D / M)`) for every predictor factoring through the
     common observable data.
-/

namespace Collatz.ThreeReferenceBitRedirect

open scoped BigOperators

/-! ## Section 1: Lifting-the-Exponent (`v₃`) Obstruction to One-Bit and Two-Bit Perturbations -/

/-- Exact residue of `2^d` modulo `3`: `1` for even `d`, `2` for odd `d`. -/
theorem two_pow_mod_three (d : ℕ) :
    2 ^ d % 3 = if d % 2 = 0 then 1 else 2 := by
  induction d with
  | zero => decide
  | succ n ih =>
    rw [pow_succ', Nat.mul_mod, ih]
    by_cases hn : n % 2 = 0
    · have hn1 : (n + 1) % 2 = 1 := by omega
      simp [hn, hn1]
    · have hn0 : (n + 1) % 2 = 0 := by omega
      simp [hn, hn0]

/-- Powers of `2` are never divisible by `3`. -/
theorem not_three_dvd_two_pow (i : ℕ) : ¬ (3 ∣ 2 ^ i) := by
  rw [Nat.dvd_iff_mod_eq_zero]
  have h := two_pow_mod_three i
  by_cases hi : i % 2 = 0 <;> simp [hi] at h <;> omega

/-- `x` and `y` differ by a single bit flip at binary bit position `i` (`|x - y| = 2^i`). -/
def IsOneBitPerturbationAt (x y i : ℕ) : Prop :=
  y = x + 2 ^ i ∨ x = y + 2 ^ i

/-- Equivalence between `IsOneBitPerturbationAt` and `|(x : ℤ) - y| = 2^i`. -/
theorem isOneBitPerturbationAt_iff_natAbs_sub (x y i : ℕ) :
    IsOneBitPerturbationAt x y i ↔ ((x : ℤ) - (y : ℤ)).natAbs = 2 ^ i := by
  unfold IsOneBitPerturbationAt
  have hpos : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
  omega

/-- No single-bit flip preserves residue modulo `3`. -/
theorem oneBit_mod_three_ne {x y i : ℕ} (h : IsOneBitPerturbationAt x y i) :
    x % 3 ≠ y % 3 := by
  have hpow := two_pow_mod_three i
  rcases h with rfl | rfl
  · intro heq
    have hadd : (x + 2 ^ i) % 3 = (x % 3 + 2 ^ i % 3) % 3 := Nat.add_mod x (2 ^ i) 3
    split_ifs at hpow <;> omega
  · intro heq
    have hadd : (y + 2 ^ i) % 3 = (y % 3 + 2 ^ i % 3) % 3 := Nat.add_mod y (2 ^ i) 3
    split_ifs at hpow <;> omega

/-- No single-bit flip preserves congruence modulo `3^b` for any `b ≥ 1`. -/
theorem oneBit_not_modEq_three_pow {x y i b : ℕ} (hb : 1 ≤ b)
    (h : IsOneBitPerturbationAt x y i) :
    ¬ (x ≡ y [MOD 3 ^ b]) := by
  intro hmod
  have hdvd : 3 ∣ 3 ^ b := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hb
    rw [pow_add, pow_one]
    exact dvd_mul_right 3 (3 ^ c)
  have h3 : x ≡ y [MOD 3] := Nat.ModEq.of_dvd hdvd hmod
  exact oneBit_mod_three_ne h h3

/-- The `3`-divisible factor `2^d - (-1)^d` of a two-bit perturbation at distance `d`:
`2^d - 1` when `d` is even, and `2^d + 1` when `d` is odd. -/
def twoBitDivFactor (d : ℕ) : ℕ :=
  if d % 2 = 0 then 2 ^ d - 1 else 2 ^ d + 1

/-- The `3`-coprime factor `2^d + (-1)^d` of a two-bit perturbation at distance `d`:
`2^d + 1` when `d` is even, and `2^d - 1` when `d` is odd. -/
def twoBitNonDivFactor (d : ℕ) : ℕ :=
  if d % 2 = 0 then 2 ^ d + 1 else 2 ^ d - 1

/-- Over `ℤ`, `twoBitDivFactor d` equals `2^d - (-1)^d`. -/
theorem twoBitDivFactor_cast_int (d : ℕ) :
    ((twoBitDivFactor d : ℕ) : ℤ) = (2 : ℤ) ^ d - (-1 : ℤ) ^ d := by
  unfold twoBitDivFactor
  have h2pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  by_cases hd : d % 2 = 0
  · rw [if_pos hd]
    obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k := ⟨d / 2, by omega⟩
    have hneg : (-1 : ℤ) ^ (2 * k) = 1 := by
      rw [pow_mul]
      norm_num
    simp [hneg, Nat.cast_sub h2pos]
  · rw [if_neg hd]
    obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 1 := ⟨d / 2, by omega⟩
    have hneg : (-1 : ℤ) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    simp [hneg]

/-- Over `ℤ`, `twoBitNonDivFactor d` equals `2^d + (-1)^d`. -/
theorem twoBitNonDivFactor_cast_int (d : ℕ) :
    ((twoBitNonDivFactor d : ℕ) : ℤ) = (2 : ℤ) ^ d + (-1 : ℤ) ^ d := by
  unfold twoBitNonDivFactor
  have h2pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  by_cases hd : d % 2 = 0
  · rw [if_pos hd]
    obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k := ⟨d / 2, by omega⟩
    have hneg : (-1 : ℤ) ^ (2 * k) = 1 := by
      rw [pow_mul]
      norm_num
    simp [hneg]
  · rw [if_neg hd]
    obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 1 := ⟨d / 2, by omega⟩
    have hneg : (-1 : ℤ) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    simp [hneg, Nat.cast_sub h2pos]
    ring

/-- Positivity of `twoBitDivFactor d` for `d > 0`. -/
theorem twoBitDivFactor_pos {d : ℕ} (hd : 0 < d) : 0 < twoBitDivFactor d := by
  unfold twoBitDivFactor
  have h2 : 2 ≤ 2 ^ d := by
    have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
    simpa using this
  split_ifs <;> omega

/-- `3 ∣ (2^d - 1)` if and only if `d` is even. -/
theorem three_dvd_two_pow_sub_one_iff (d : ℕ) :
    3 ∣ (2 ^ d - 1) ↔ d % 2 = 0 := by
  have h2pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  have hmod := two_pow_mod_three d
  rw [Nat.dvd_iff_mod_eq_zero]
  split_ifs at hmod with hd <;> omega

/-- `3 ∣ (2^d + 1)` if and only if `d` is odd. -/
theorem three_dvd_two_pow_add_one_iff (d : ℕ) :
    3 ∣ (2 ^ d + 1) ↔ d % 2 = 1 := by
  have hmod := two_pow_mod_three d
  rw [Nat.dvd_iff_mod_eq_zero]
  split_ifs at hmod with hd <;> omega

/-- `3` always divides `twoBitDivFactor d = 2^d - (-1)^d`. -/
theorem three_dvd_twoBitDivFactor (d : ℕ) : 3 ∣ twoBitDivFactor d := by
  unfold twoBitDivFactor
  split_ifs with hd
  · exact (three_dvd_two_pow_sub_one_iff d).mpr hd
  · exact (three_dvd_two_pow_add_one_iff d).mpr (by omega)

/-- `3` never divides the opposite sign choice `twoBitNonDivFactor d = 2^d + (-1)^d`. -/
theorem not_three_dvd_twoBitNonDivFactor (d : ℕ) : ¬ (3 ∣ twoBitNonDivFactor d) := by
  unfold twoBitNonDivFactor
  split_ifs with hd
  · rw [three_dvd_two_pow_add_one_iff]
    omega
  · rw [three_dvd_two_pow_sub_one_iff]
    omega

private def twoPowMod9 : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 7
  | _ => 5

private lemma two_pow_mod_nine (u : ℕ) : 2 ^ u % 9 = twoPowMod9 (u % 6) := by
  induction u with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Nat.mul_mod, ih]
    rcases (by omega : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5) with
      h0 | h1 | h2 | h3 | h4 | h5
    · have hs : (n + 1) % 6 = 1 := by omega
      rw [h0, hs]; rfl
    · have hs : (n + 1) % 6 = 2 := by omega
      rw [h1, hs]; rfl
    · have hs : (n + 1) % 6 = 3 := by omega
      rw [h2, hs]; rfl
    · have hs : (n + 1) % 6 = 4 := by omega
      rw [h3, hs]; rfl
    · have hs : (n + 1) % 6 = 5 := by omega
      rw [h4, hs]; rfl
    · have hs : (n + 1) % 6 = 0 := by omega
      rw [h5, hs]; rfl

private lemma padicValNat_three_mul_three_coprime {a m : ℕ} (ha : a ≠ 0) (hm : ¬ (3 ∣ m)) :
    padicValNat 3 (a * (3 * m)) = padicValNat 3 a + 1 := by
  have hm0 : m ≠ 0 := by
    intro h0
    exact hm (h0 ▸ dvd_zero 3)
  have ha_split : 3 ^ padicValNat 3 a * Nat.divMaxPow a 3 = a :=
    Nat.pow_padicValNat_mul_divMaxPow 3 a
  have hdiv_not : ¬ (3 ∣ Nat.divMaxPow a 3) :=
    Nat.not_dvd_divMaxPow (by decide) ha
  have hdiv_ne : Nat.divMaxPow a 3 ≠ 0 := by
    intro h0
    exact hdiv_not (h0 ▸ dvd_zero 3)
  have hprod_not : ¬ (3 ∣ Nat.divMaxPow a 3 * m) := by
    intro hdvd
    rcases (Nat.prime_three.dvd_mul).mp hdvd with h1 | h2
    · exact hdiv_not h1
    · exact hm h2
  have hprod_ne : Nat.divMaxPow a 3 * m ≠ 0 := mul_ne_zero hdiv_ne hm0
  have hrw : a * (3 * m) = 3 ^ (padicValNat 3 a + 1) * (Nat.divMaxPow a 3 * m) := by
    calc
      a * (3 * m) = (3 ^ padicValNat 3 a * Nat.divMaxPow a 3) * (3 * m) := by
        rw [ha_split]
      _ = 3 ^ (padicValNat 3 a + 1) * (Nat.divMaxPow a 3 * m) := by ring
  rw [hrw, padicValNat_base_pow_mul (by decide) hprod_ne (padicValNat 3 a + 1)]
  have hzero : padicValNat 3 (Nat.divMaxPow a 3 * m) = 0 :=
    padicValNat.eq_zero_iff.mpr (Or.inr (Or.inr hprod_not))
  omega

private lemma padicValNat_three_twoBitDivFactor_of_not_dvd {u : ℕ}
    (hnot : ¬ (3 ∣ u)) :
    padicValNat 3 (twoBitDivFactor u) = 1 := by
  have hu3 : u % 3 ≠ 0 := by
    intro h0
    exact hnot (Nat.dvd_of_mod_eq_zero h0)
  have h9 := two_pow_mod_nine u
  have h2pos : 1 ≤ 2 ^ u := Nat.one_le_pow u 2 (by decide)
  have hmod9 : twoBitDivFactor u % 9 = 3 ∨ twoBitDivFactor u % 9 = 6 := by
    unfold twoBitDivFactor
    rcases (by omega : u % 6 = 1 ∨ u % 6 = 2 ∨ u % 6 = 4 ∨ u % 6 = 5) with h1 | h2 | h4 | h5
    · rw [if_neg (by omega)]
      have h9' : 2 ^ u % 9 = 2 := by rw [h9, h1]; rfl
      omega
    · rw [if_pos (by omega)]
      have h9' : 2 ^ u % 9 = 4 := by rw [h9, h2]; rfl
      omega
    · rw [if_pos (by omega)]
      have h9' : 2 ^ u % 9 = 7 := by rw [h9, h4]; rfl
      omega
    · rw [if_neg (by omega)]
      have h9' : 2 ^ u % 9 = 5 := by rw [h9, h5]; rfl
      omega
  let m := twoBitDivFactor u / 3
  have hsplit : twoBitDivFactor u = 1 * (3 * m) := by omega
  have hm_not : ¬ (3 ∣ m) := by
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  rw [hsplit, padicValNat_three_mul_three_coprime one_ne_zero hm_not]
  simp

private lemma padicValNat_three_twoBitDivFactor_mul_three {d : ℕ} (hd : 0 < d) :
    padicValNat 3 (twoBitDivFactor (3 * d)) = padicValNat 3 (twoBitDivFactor d) + 1 := by
  by_cases hpar : d % 2 = 0
  · have hpar3 : (3 * d) % 2 = 0 := by omega
    have hfac : twoBitDivFactor (3 * d) = 2 ^ (3 * d) - 1 := by
      unfold twoBitDivFactor; simp [hpar3]
    have hfac_d : twoBitDivFactor d = 2 ^ d - 1 := by
      unfold twoBitDivFactor; simp [hpar]
    let X := 2 ^ d
    have hX_ge : 2 ≤ X := by
      have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
      simpa [X] using this
    have hX3 : 2 ^ (3 * d) = X ^ 3 := by
      dsimp [X]
      rw [mul_comm 3 d, pow_mul]
    have hXmod : X % 3 = 1 := by
      dsimp [X]
      rw [two_pow_mod_three, if_pos hpar]
    let k := X / 3
    have hXk : X = 3 * k + 1 := by omega
    have hcube : X ^ 3 - 1 = (X - 1) * (3 * (3 * k ^ 2 + 3 * k + 1)) := by
      have h1 : 1 ≤ X := by omega
      have h13 : 1 ≤ X ^ 3 := Nat.one_le_pow 3 X h1
      zify [h1, h13]
      rw [hXk]
      push_cast
      ring
    have hm_not : ¬ (3 ∣ (3 * k ^ 2 + 3 * k + 1)) := by
      rw [Nat.dvd_iff_mod_eq_zero]
      omega
    have ha_ne : X - 1 ≠ 0 := by omega
    rw [hfac, hfac_d, hX3, hcube]
    exact padicValNat_three_mul_three_coprime ha_ne hm_not
  · have hpar3 : (3 * d) % 2 ≠ 0 := by omega
    have hfac : twoBitDivFactor (3 * d) = 2 ^ (3 * d) + 1 := by
      unfold twoBitDivFactor; simp [hpar3]
    have hfac_d : twoBitDivFactor d = 2 ^ d + 1 := by
      unfold twoBitDivFactor; simp [hpar]
    let X := 2 ^ d
    have hX_ge : 2 ≤ X := by
      have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
      simpa [X] using this
    have hX3 : 2 ^ (3 * d) = X ^ 3 := by
      dsimp [X]
      rw [mul_comm 3 d, pow_mul]
    have hXmod : X % 3 = 2 := by
      dsimp [X]
      rw [two_pow_mod_three, if_neg hpar]
    let k := X / 3
    have hXk : X = 3 * k + 2 := by omega
    have hcube : X ^ 3 + 1 = (X + 1) * (3 * (3 * k ^ 2 + 3 * k + 1)) := by
      zify
      rw [hXk]
      push_cast
      ring
    have hm_not : ¬ (3 ∣ (3 * k ^ 2 + 3 * k + 1)) := by
      rw [Nat.dvd_iff_mod_eq_zero]
      omega
    have ha_ne : X + 1 ≠ 0 := by omega
    rw [hfac, hfac_d, hX3, hcube]
    exact padicValNat_three_mul_three_coprime ha_ne hm_not

/-- **Lifting-the-Exponent `3`-adic valuation identity (`W2078` §4)**:
For every `d > 0`, `v₃(2^d - (-1)^d) = 1 + v₃(d)`. -/
theorem padicValNat_three_twoBitDivFactor {d : ℕ} (hd : 0 < d) :
    padicValNat 3 (twoBitDivFactor d) = 1 + padicValNat 3 d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h3 : 3 ∣ d
    · rcases h3 with ⟨d', rfl⟩
      have hd'_pos : 0 < d' := by omega
      have hd'_lt : d' < 3 * d' := by omega
      rw [padicValNat_three_twoBitDivFactor_mul_three hd'_pos, ih d' hd'_lt hd'_pos,
        padicValNat_base_mul (by decide) (by omega : d' ≠ 0)]
      omega
    · rw [padicValNat_three_twoBitDivFactor_of_not_dvd h3]
      have hzero : padicValNat 3 d = 0 :=
        padicValNat.eq_zero_iff.mpr (Or.inr (Or.inr h3))
      omega

/-- Integer formulation of `W2078` §4's `3`-adic valuation identity:
`padicValNat 3 |2^d - (-1)^d| = 1 + padicValNat 3 d` for all `d > 0`. -/
theorem padicValNat_three_two_pow_sub_neg_one_pow {d : ℕ} (hd : 0 < d) :
    padicValNat 3 ((2 : ℤ) ^ d - (-1 : ℤ) ^ d).natAbs = 1 + padicValNat 3 d := by
  rw [← twoBitDivFactor_cast_int d, Int.natAbs_natCast]
  exact padicValNat_three_twoBitDivFactor hd

/-- `x` and `y` differ by a two-bit perturbation at positions `i < j`:
either both bits flip in the same direction (`|x - y| = 2^j + 2^i = 2^i (2^(j-i) + 1)`)
or in opposite directions (`|x - y| = 2^j - 2^i = 2^i (2^(j-i) - 1)`). -/
def IsTwoBitPerturbationAt (x y i j : ℕ) : Prop :=
  i < j ∧
  (y = x + 2 ^ i + 2 ^ j ∨ x = y + 2 ^ i + 2 ^ j ∨
   y + 2 ^ i = x + 2 ^ j ∨ x + 2 ^ i = y + 2 ^ j)

/-- Exact factorization of `|x - y|` for any two-bit perturbation at `i < j`. -/
theorem IsTwoBitPerturbationAt.natAbs_sub_eq {x y i j : ℕ}
    (h : IsTwoBitPerturbationAt x y i j) :
    ((x : ℤ) - (y : ℤ)).natAbs = 2 ^ i * twoBitDivFactor (j - i) ∨
    ((x : ℤ) - (y : ℤ)).natAbs = 2 ^ i * twoBitNonDivFactor (j - i) := by
  rcases h with ⟨hij, hcases⟩
  have hj : j = i + (j - i) := by omega
  have hpow_j : 2 ^ j = 2 ^ i * 2 ^ (j - i) := by
    conv_lhs => rw [hj, pow_add]
  have hplus : 2 ^ i + 2 ^ j = 2 ^ i * (2 ^ (j - i) + 1) := by
    rw [hpow_j]; ring
  have hminus : 2 ^ j - 2 ^ i = 2 ^ i * (2 ^ (j - i) - 1) := by
    rw [hpow_j, Nat.mul_sub_left_distrib, mul_one]
  have hle_ij : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
  by_cases hpar : (j - i) % 2 = 0
  · have hdiv : twoBitDivFactor (j - i) = 2 ^ (j - i) - 1 := by
      unfold twoBitDivFactor; simp [hpar]
    have hnon : twoBitNonDivFactor (j - i) = 2 ^ (j - i) + 1 := by
      unfold twoBitNonDivFactor; simp [hpar]
    rcases hcases with h1' | h2' | h3' | h4'
    · right; rw [hnon, ← hplus]; omega
    · right; rw [hnon, ← hplus]; omega
    · left; rw [hdiv, ← hminus]; omega
    · left; rw [hdiv, ← hminus]; omega
  · have hdiv : twoBitDivFactor (j - i) = 2 ^ (j - i) + 1 := by
      unfold twoBitDivFactor; simp [hpar]
    have hnon : twoBitNonDivFactor (j - i) = 2 ^ (j - i) - 1 := by
      unfold twoBitNonDivFactor; simp [hpar]
    rcases hcases with h1' | h2' | h3' | h4'
    · left; rw [hdiv, ← hplus]; omega
    · left; rw [hdiv, ← hplus]; omega
    · right; rw [hnon, ← hminus]; omega
    · right; rw [hnon, ← hminus]; omega

private lemma dvd_natAbs_sub_of_modEq {x y m : ℕ} (h : x ≡ y [MOD m]) :
    m ∣ ((x : ℤ) - (y : ℤ)).natAbs := by
  by_cases hxy : x ≤ y
  · have hsub : ((x : ℤ) - (y : ℤ)).natAbs = y - x := by omega
    rw [hsub]
    exact (Nat.modEq_iff_dvd' hxy).mp h
  · have hyx : y ≤ x := by omega
    have hsub : ((x : ℤ) - (y : ℤ)).natAbs = x - y := by omega
    rw [hsub]
    exact (Nat.modEq_iff_dvd' hyx).mp h.symm

/-- Sign-selection rule (`W2078` §4): if a two-bit perturbation at `i < j` preserves residue
modulo `3`, then `|x - y|` must use the `3`-divisible branch `2^i · twoBitDivFactor (j - i)`. -/
theorem twoBit_modEq_three_natAbs_eq {x y i j : ℕ}
    (h : IsTwoBitPerturbationAt x y i j) (hmod : x ≡ y [MOD 3]) :
    ((x : ℤ) - (y : ℤ)).natAbs = 2 ^ i * twoBitDivFactor (j - i) := by
  have hdvd : 3 ∣ ((x : ℤ) - (y : ℤ)).natAbs := dvd_natAbs_sub_of_modEq hmod
  rcases h.natAbs_sub_eq with hdiv | hnon
  · exact hdiv
  · exfalso
    rw [hnon] at hdvd
    rcases (Nat.prime_three.dvd_mul).mp hdvd with h2 | hother
    · exact not_three_dvd_two_pow i h2
    · exact not_three_dvd_twoBitNonDivFactor (j - i) hother

/-- **Divisibility Obstruction for Two-Bit Mod-`3^b` Perturbations (`W2078` §4)**:
Any two-bit perturbation at positions `i < j` preserving congruence modulo `3^b` (`b ≥ 1`)
forces `3^(b - 1) ∣ (j - i)`. -/
theorem twoBit_modEq_three_pow_imp_dvd_dist {x y i j b : ℕ}
    (hb : 1 ≤ b) (h : IsTwoBitPerturbationAt x y i j) (hmod : x ≡ y [MOD 3 ^ b]) :
    3 ^ (b - 1) ∣ (j - i) := by
  have hd_pos : 0 < j - i := by
    have := h.1
    omega
  have hdvd3 : 3 ∣ 3 ^ b := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hb
    rw [pow_add, pow_one]
    exact dvd_mul_right 3 (3 ^ c)
  have hmod3 : x ≡ y [MOD 3] := Nat.ModEq.of_dvd hdvd3 hmod
  have hnatAbs := twoBit_modEq_three_natAbs_eq h hmod3
  have hdvd_pow : 3 ^ b ∣ 2 ^ i * twoBitDivFactor (j - i) := by
    rw [← hnatAbs]
    exact dvd_natAbs_sub_of_modEq hmod
  have hcop3 : Nat.Coprime 3 (2 ^ i) :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (not_three_dvd_two_pow i)
  have hcop : Nat.Coprime (3 ^ b) (2 ^ i) := hcop3.pow_left b
  have hdvd_fac : 3 ^ b ∣ twoBitDivFactor (j - i) := hcop.dvd_of_dvd_mul_left hdvd_pow
  have hfac_ne : twoBitDivFactor (j - i) ≠ 0 := Nat.ne_of_gt (twoBitDivFactor_pos hd_pos)
  have hle_val : b ≤ padicValNat 3 (twoBitDivFactor (j - i)) :=
    (Nat.pow_dvd_iff_le_padicValNat (by decide) hfac_ne).mp hdvd_fac
  rw [padicValNat_three_twoBitDivFactor hd_pos] at hle_val
  have hle_d : b - 1 ≤ padicValNat 3 (j - i) := by omega
  exact (Nat.pow_dvd_iff_le_padicValNat (by decide) (by omega : j - i ≠ 0)).mpr hle_d

/-- **Minimum Bit-Separation Lower Bound (`W2078` §4)**:
Any two-bit perturbation at positions `i < j` preserving residue modulo `3^b` (`b ≥ 1`)
satisfies `j - i ≥ 3^(b - 1)`. -/
theorem twoBit_modEq_three_pow_dist_ge {x y i j b : ℕ}
    (hb : 1 ≤ b) (h : IsTwoBitPerturbationAt x y i j) (hmod : x ≡ y [MOD 3 ^ b]) :
    3 ^ (b - 1) ≤ j - i := by
  have hd_pos : 0 < j - i := by
    have := h.1
    omega
  exact Nat.le_of_dvd hd_pos (twoBit_modEq_three_pow_imp_dvd_dist hb h hmod)

/-- `x` and `y` differ by `1` or `2` changed bits strictly inside the window `[t, t + W)`. -/
def IsAtMostTwoBitWindowPerturbation (x y t W : ℕ) : Prop :=
  (∃ i, t ≤ i ∧ i < t + W ∧ IsOneBitPerturbationAt x y i) ∨
  (∃ i j, t ≤ i ∧ i < j ∧ j < t + W ∧ IsTwoBitPerturbationAt x y i j)

/-- **Window Impossibility Theorem (`W2071` §5 / `W2078` §4)**:
Inside any bit window `[t, t + W)` of width `W ≤ 3^(b - 1)` (`b ≥ 1`), no perturbation of
at most two bits can preserve congruence modulo `3^b`. -/
theorem no_atMostTwoBit_modEq_three_pow_of_window_le
    {x y t W b : ℕ} (hb : 1 ≤ b) (hW : W ≤ 3 ^ (b - 1))
    (hpert : IsAtMostTwoBitWindowPerturbation x y t W) :
    ¬ (x ≡ y [MOD 3 ^ b]) := by
  intro hmod
  rcases hpert with ⟨i, _, _, h1⟩ | ⟨i, j, _, _, _, h2⟩
  · exact oneBit_not_modEq_three_pow hb h1 hmod
  · have hge := twoBit_modEq_three_pow_dist_ge hb h2 hmod
    omega

/-- Strict-inequality corollary (`W < 3^(b - 1)`) for window impossibility. -/
theorem no_atMostTwoBit_modEq_three_pow_of_window_lt
    {x y t W b : ℕ} (hb : 1 ≤ b) (hW : W < 3 ^ (b - 1))
    (hpert : IsAtMostTwoBitWindowPerturbation x y t W) :
    ¬ (x ≡ y [MOD 3 ^ b]) :=
  no_atMostTwoBit_modEq_three_pow_of_window_le hb (Nat.le_of_lt hW) hpert

private lemma cube_lt_three_pow {k : ℕ} (hk : 4 ≤ k) : k ^ 3 < 3 ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => decide
  | succ n ih =>
    have h4n : 4 + (n + 1) = (4 + n) + 1 := by omega
    rw [h4n]
    set m := 4 + n
    have hm2 : m * m ≥ 16 := by nlinarith
    have hpoly : (m + 1) ^ 3 ≤ 3 * m ^ 3 := by nlinarith
    calc
      (m + 1) ^ 3 ≤ 3 * m ^ 3 := hpoly
      _ < 3 * 3 ^ m := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 3 ^ (m + 1) := by rw [pow_succ']

/-- **Asymptotic Growth Domination (`W2071` §2 / `W2078` §4)**:
For any window-width constant `C > 0` and `3`-adic exponent constant `A > 0`, there exists an
explicit threshold `M₀` such that for all `m ≥ M₀`, `1 ≤ ⌈A √m⌉₊` and
`C · m < 3^(⌈A √m⌉₊ - 1)`. -/
theorem eventually_linear_window_lt_three_pow_ceil_sqrt
    {C A : ℝ} (hC : 0 < C) (hA : 0 < A) :
    ∃ M₀ : ℕ, ∀ m ≥ M₀,
      1 ≤ ⌈A * Real.sqrt m⌉₊ ∧
      C * (m : ℝ) < ((3 ^ (⌈A * Real.sqrt m⌉₊ - 1) : ℕ) : ℝ) := by
  let B : ℝ := max 10 ((8 * C) / (A ^ 2) + 1)
  have hB_ge10 : (10 : ℝ) ≤ B := le_max_left _ _
  have hB_pos : 0 < B := by linarith
  let R : ℝ := B / A
  have hR_pos : 0 < R := div_pos hB_pos hA
  refine ⟨⌈R ^ 2⌉₊ + 1, fun m hm => ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 1 ≤ m := by omega
    exact_mod_cast this
  have hm_ge_R2 : R ^ 2 ≤ (m : ℝ) := by
    have h1 : R ^ 2 ≤ (⌈R ^ 2⌉₊ : ℝ) := Nat.le_ceil (R ^ 2)
    have h2 : (⌈R ^ 2⌉₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : ⌈R ^ 2⌉₊ ≤ m)
    linarith
  have hsqrt_ge : R ≤ Real.sqrt (m : ℝ) := by
    have hR2 : R = Real.sqrt (R ^ 2) := (Real.sqrt_sq (le_of_lt hR_pos)).symm
    rw [hR2]
    exact Real.sqrt_le_sqrt hm_ge_R2
  have hAsqrt_ge_B : B ≤ A * Real.sqrt (m : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hsqrt_ge (le_of_lt hA)
    have hAR : A * R = B := mul_div_cancel₀ B (ne_of_gt hA)
    linarith
  set b := ⌈A * Real.sqrt (m : ℝ)⌉₊
  have hb_real : A * Real.sqrt (m : ℝ) ≤ (b : ℝ) := Nat.le_ceil _
  have hb_ge10_real : (10 : ℝ) ≤ (b : ℝ) := by linarith
  have hb_ge10 : 10 ≤ b := by exact_mod_cast hb_ge10_real
  refine ⟨by omega, ?_⟩
  set k := b - 1
  have hk_ge4 : 4 ≤ k := by omega
  have hk_ge_half : (A / 2) * Real.sqrt (m : ℝ) ≤ (k : ℝ) := by
    have h2k : (b : ℝ) ≤ 2 * (k : ℝ) := by
      have : b ≤ 2 * k := by omega
      exact_mod_cast this
    linarith
  have hk_nonneg : 0 ≤ (A / 2) * Real.sqrt (m : ℝ) := by positivity
  have hk3_ge : ((A / 2) * Real.sqrt (m : ℝ)) ^ 3 ≤ (k : ℝ) ^ 3 :=
    pow_le_pow_left₀ hk_nonneg hk_ge_half 3
  have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
  have hlhs_eq : ((A / 2) * Real.sqrt (m : ℝ)) ^ 3 = (A ^ 3 / 8) * Real.sqrt (m : ℝ) * (m : ℝ) := by
    calc
      ((A / 2) * Real.sqrt (m : ℝ)) ^ 3
          = (A ^ 3 / 8) * Real.sqrt (m : ℝ) * (Real.sqrt (m : ℝ) ^ 2) := by ring
      _ = (A ^ 3 / 8) * Real.sqrt (m : ℝ) * (m : ℝ) := by rw [hsq]
  have hC_lt_coeff : C < (A ^ 3 / 8) * Real.sqrt (m : ℝ) := by
    have hB_gt : (8 * C) / (A ^ 2) < B := by
      have : (8 * C) / (A ^ 2) + 1 ≤ B := le_max_right _ _
      linarith
    have hA2_pos : 0 < A ^ 2 := pow_pos hA 2
    have hmul1 : (8 * C) / (A ^ 2) < A * Real.sqrt (m : ℝ) := lt_of_lt_of_le hB_gt hAsqrt_ge_B
    have hmul2 : ((8 * C) / (A ^ 2)) * (A ^ 2 / 8) < (A * Real.sqrt (m : ℝ)) * (A ^ 2 / 8) :=
      mul_lt_mul_of_pos_right hmul1 (by positivity)
    have hcancel : ((8 * C) / (A ^ 2)) * (A ^ 2 / 8) = C := by
      field_simp [ne_of_gt hA2_pos]
    have hrhs : (A * Real.sqrt (m : ℝ)) * (A ^ 2 / 8) = (A ^ 3 / 8) * Real.sqrt (m : ℝ) := by ring
    linarith
  have hCm_lt_k3 : C * (m : ℝ) < (k : ℝ) ^ 3 := by
    have hmul := mul_lt_mul_of_pos_right hC_lt_coeff hm_pos
    linarith
  have hk3_lt_3k : (k : ℝ) ^ 3 < ((3 ^ k : ℕ) : ℝ) := by
    exact_mod_cast cube_lt_three_pow hk_ge4
  linarith

/-- **Asymptotic `O(m)`-Window Two-Bit Impossibility (`W2071` §5 & `W2078` §4)**:
For any `C > 0` and `A > 0`, there exists `M₀` such that for all `m ≥ M₀`, every window
`[t, t + W)` of width `W ≤ C · m` allows no 1-bit or 2-bit perturbation preserving residue
modulo `3^⌈A √m⌉₊`. -/
theorem eventually_no_atMostTwoBit_modEq_three_pow_ceil_sqrt
    {C A : ℝ} (hC : 0 < C) (hA : 0 < A) :
    ∃ M₀ : ℕ, ∀ m ≥ M₀, ∀ {x y t W : ℕ},
      (W : ℝ) ≤ C * (m : ℝ) →
      IsAtMostTwoBitWindowPerturbation x y t W →
      ¬ (x ≡ y [MOD 3 ^ ⌈A * Real.sqrt m⌉₊]) := by
  obtain ⟨M₀, hM₀⟩ := eventually_linear_window_lt_three_pow_ceil_sqrt hC hA
  refine ⟨M₀, fun m hm {x y t W} hW hpert => ?_⟩
  obtain ⟨hb, hlt⟩ := hM₀ m hm
  have hW_lt_real : (W : ℝ) < ((3 ^ (⌈A * Real.sqrt m⌉₊ - 1) : ℕ) : ℝ) :=
    lt_of_le_of_lt hW hlt
  have hW_lt : W < 3 ^ (⌈A * Real.sqrt m⌉₊ - 1) := by exact_mod_cast hW_lt_real
  exact no_atMostTwoBit_modEq_three_pow_of_window_lt hb hW_lt hpert

/-! ## Section 2: Shortcut Sibling Dynamics, Future Invariance, and In-Kernel Certificates -/

/-- Low-bit sibling toggle `y ↦ y + 1 - 2 (y mod 2)`:
sends `2q ↦ 2q + 1` and `2q + 1 ↦ 2q`. -/
def toggleBit0 (y : ℕ) : ℕ :=
  if y % 2 = 0 then y + 1 else y - 1

/-- `toggleBit0` is an involution on `ℕ`. -/
theorem toggleBit0_involutive (y : ℕ) : toggleBit0 (toggleBit0 y) = y := by
  unfold toggleBit0
  split_ifs <;> omega

/-- Arithmetic identity matching `W2071` §1's `Y_i + 1 - 2 (Y_i mod 2)` for `y ≥ 1`. -/
theorem toggleBit0_formula {y : ℕ} (hy : 1 ≤ y) :
    toggleBit0 y = y + 1 - 2 * (y % 2) := by
  unfold toggleBit0
  split_ifs <;> omega

/-- Apply the optional low-bit sibling toggle when `launch = some s`. -/
def applyLaunchAt (launch : Option ℕ) (s y : ℕ) : ℕ :=
  match launch with
  | none => y
  | some i => if s = i then toggleBit0 y else y

/-- State and adjusted odd-departure count `(y_s, odd_s)` at time `s` on `Collatz.T₁` from
starting integer `z` with optional sibling launch `launch` (`none` = main orbit,
`some i` = sibling launched at step `i`). -/
def sibStateCount (z : ℕ) (launch : Option ℕ) : ℕ → ℕ × ℕ
  | 0 => (applyLaunchAt launch 0 z, 0)
  | s + 1 =>
    let p := sibStateCount z launch s
    (applyLaunchAt launch (s + 1) (Collatz.T₁ p.1), p.2 + p.1 % 2)

/-- On the unchanged main trajectory (`launch = none`), the state at step `s` is `T₁^[s] z`. -/
theorem sibStateCount_none_fst (z s : ℕ) :
    (sibStateCount z none s).1 = Collatz.T₁^[s] z := by
  induction s with
  | zero => rfl
  | succ n ih =>
    simp [sibStateCount, applyLaunchAt, ih, Function.iterate_succ_apply']

/-- Before its launch date `i`, sibling `some i` coincides in both state and odd count with `none`. -/
theorem sibStateCount_some_before {z i s : ℕ} (hs : s < i) :
    sibStateCount z (some i) s = sibStateCount z none s := by
  induction s with
  | zero =>
    have h0 : (0 : ℕ) ≠ i := by omega
    simp [sibStateCount, applyLaunchAt, h0]
  | succ n ih =>
    have hn : n < i := by omega
    have hne : n + 1 ≠ i := by omega
    simp [sibStateCount, applyLaunchAt, hne, ih hn]

/-- At its launch date `i`, sibling `some i` has state `toggleBit0 (T₁^[i] z)` and the unchanged
pre-launch odd-departure count. -/
theorem sibStateCount_some_at (z i : ℕ) :
    sibStateCount z (some i) i =
      (toggleBit0 (Collatz.T₁^[i] z), (sibStateCount z none i).2) := by
  cases i with
  | zero =>
    simp [sibStateCount, applyLaunchAt]
  | succ n =>
    have hprev := sibStateCount_some_before (z := z) (i := n + 1) (s := n) (by omega)
    simp [sibStateCount, applyLaunchAt, hprev, sibStateCount_none_fst,
      Function.iterate_succ_apply']

/-- After launch date `i`, sibling `some i`'s physical state evolves purely under `Collatz.T₁`. -/
theorem sibStateCount_some_after_fst (z i k : ℕ) :
    (sibStateCount z (some i) (i + k)).1 =
      Collatz.T₁^[k] (toggleBit0 (Collatz.T₁^[i] z)) := by
  induction k with
  | zero =>
    simpa using congrArg Prod.fst (sibStateCount_some_at z i)
  | succ n ih =>
    have hne : i + n + 1 ≠ i := by omega
    rw [← Nat.add_assoc, sibStateCount]
    simp [applyLaunchAt, hne, ih, Function.iterate_succ_apply']

/-- Every step of `Collatz.T₁` equals either `1` or `2` steps of `Collatz.T`. -/
theorem exists_T_iterate_eq_T₁ (x : ℕ) :
    ∃ c : ℕ, Collatz.T^[c] x = Collatz.T₁ x := by
  by_cases hx : x % 2 = 0
  · refine ⟨1, ?_⟩
    simp [Collatz.T, Collatz.T₁, hx]
  · refine ⟨2, ?_⟩
    have hodd : (3 * x + 1) % 2 = 0 := by omega
    simp [Function.iterate_succ_apply', Collatz.T, Collatz.T₁, hx, hodd]

/-- Any iterate `T₁^[n] z` is realized as an iterate `T^[k] z` of the full Collatz map. -/
theorem exists_T_iterate_eq_T₁_iterate (z n : ℕ) :
    ∃ k : ℕ, Collatz.T^[k] z = Collatz.T₁^[n] z := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ m ih =>
    obtain ⟨k₁, hk₁⟩ := ih
    obtain ⟨c, hc⟩ := exists_T_iterate_eq_T₁ (Collatz.T₁^[m] z)
    refine ⟨c + k₁, ?_⟩
    rw [Function.iterate_add_apply, hk₁, hc, Function.iterate_succ_apply']

/-- Reaching `1` under the shortcut map `Collatz.T₁` implies `Collatz.ReachesOne` (`Collatz.T`). -/
theorem T₁_reaches_one_imp_ReachesOne {z n : ℕ} (h : Collatz.T₁^[n] z = 1) :
    Collatz.ReachesOne z := by
  obtain ⟨k, hk⟩ := exists_T_iterate_eq_T₁_iterate z n
  exact ⟨k, hk.trans h⟩

/-- Condition that any toggle specified by `launch` has already occurred by step `S`. -/
def LaunchCompletedBy (launch : Option ℕ) (S : ℕ) : Prop :=
  match launch with
  | none => True
  | some i => i ≤ S

private lemma applyLaunchAt_eq_self_of_completed {launch : Option ℕ} {S s : ℕ}
    (hL : LaunchCompletedBy launch S) (hs : S < s) (y : ℕ) :
    applyLaunchAt launch s y = y := by
  cases launch with
  | none => rfl
  | some i =>
    dsimp [LaunchCompletedBy] at hL
    have hne : s ≠ i := by omega
    simp [applyLaunchAt, hne]

/-- **Future-Trajectory Invariance (`W2071` §2 / `W2078` §1)**:
If two trajectories have completed their launches by step `S` and agree in `(state, oddCount)`
at step `S`, then they agree in `(state, oddCount)` at every future step `S + k` (`∀ s ≥ S`). -/
theorem sibStateCount_eq_of_merge
    {z₁ z₂ : ℕ} {launch₁ launch₂ : Option ℕ} {S : ℕ}
    (hL₁ : LaunchCompletedBy launch₁ S) (hL₂ : LaunchCompletedBy launch₂ S)
    (hmerge : sibStateCount z₁ launch₁ S = sibStateCount z₂ launch₂ S) :
    ∀ k : ℕ, sibStateCount z₁ launch₁ (S + k) = sibStateCount z₂ launch₂ (S + k) := by
  intro k
  induction k with
  | zero => simpa using hmerge
  | succ n ih =>
    have hs : S < S + n + 1 := by omega
    rw [← Nat.add_assoc, sibStateCount, sibStateCount]
    rw [applyLaunchAt_eq_self_of_completed hL₁ hs,
      applyLaunchAt_eq_self_of_completed hL₂ hs, ih]

/-- Length-`L` binary departure word `[y_0 mod 2, ..., y_{L-1} mod 2]` along `(z, launch)`. -/
def sibDepartureWord (z : ℕ) (launch : Option ℕ) (L : ℕ) : List ℕ :=
  (List.range L).map fun s => (sibStateCount z launch s).1 % 2

/-- Hit predicate for `{1, 2}`. -/
def isHitOneTwo (y : ℕ) : Bool :=
  y == 1 || y == 2

/-- `(z, launch)` enters `{1, 2}` for the first time at exact original-clock date `t`. -/
def HasFirstArrival (z : ℕ) (launch : Option ℕ) (t : ℕ) : Prop :=
  isHitOneTwo (sibStateCount z launch t).1 = true ∧
  ∀ s < t, isHitOneTwo (sibStateCount z launch s).1 = false

/-- Uniqueness of original-clock first arrival into `{1, 2}`. -/
theorem HasFirstArrival.unique {z : ℕ} {launch : Option ℕ} {t₁ t₂ : ℕ}
    (h₁ : HasFirstArrival z launch t₁) (h₂ : HasFirstArrival z launch t₂) :
    t₁ = t₂ := by
  rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
  · have := h₂.2 t₁ hlt
    rw [h₁.1] at this
    cases this
  · exact heq
  · have := h₁.2 t₂ hgt
    rw [h₂.1] at this
    cases this

/-- Trajectory-level miss predicate at deadline `d`: `{1, 2}` has not been entered on `0..d`. -/
def MissedThrough (z : ℕ) (launch : Option ℕ) (d : ℕ) : Prop :=
  ∀ s ≤ d, isHitOneTwo (sibStateCount z launch s).1 = false

/-- Binary miss indicator (`1` if `d < t`, `0` if `t ≤ d`) associated to arrival time `t`. -/
def missIndicatorOfArrival (t d : ℕ) : ℕ :=
  if t ≤ d then 0 else 1

/-- Given `HasFirstArrival z launch t`, `MissedThrough z launch d` holds iff `d < t`
(equivalently `missIndicatorOfArrival t d = 1`). -/
theorem HasFirstArrival.missedThrough_iff {z : ℕ} {launch : Option ℕ} {t : ℕ}
    (h : HasFirstArrival z launch t) (d : ℕ) :
    MissedThrough z launch d ↔ d < t := by
  constructor
  · intro hmiss
    by_contra hge
    have htd : t ≤ d := by omega
    have hfalse := hmiss t htd
    rw [h.1] at hfalse
    cases hfalse
  · intro hlt s hsd
    exact h.2 s (by omega)

/-- **Original-Clock First-Arrival Invariance After Merger**:
If two trajectories merge in `(state, oddCount)` at step `S` (after their launch dates) and
neither hit `{1, 2}` strictly before `S`, then they have identical first-arrival predicates. -/
theorem hasFirstArrival_iff_of_merge
    {z₁ z₂ : ℕ} {launch₁ launch₂ : Option ℕ} {S : ℕ}
    (hL₁ : LaunchCompletedBy launch₁ S) (hL₂ : LaunchCompletedBy launch₂ S)
    (hmerge : sibStateCount z₁ launch₁ S = sibStateCount z₂ launch₂ S)
    (hno₁ : ∀ s < S, isHitOneTwo (sibStateCount z₁ launch₁ s).1 = false)
    (hno₂ : ∀ s < S, isHitOneTwo (sibStateCount z₂ launch₂ s).1 = false)
    (t : ℕ) :
    HasFirstArrival z₁ launch₁ t ↔ HasFirstArrival z₂ launch₂ t := by
  have hfut := sibStateCount_eq_of_merge hL₁ hL₂ hmerge
  have heq_ge : ∀ s ≥ S,
      (sibStateCount z₁ launch₁ s).1 = (sibStateCount z₂ launch₂ s).1 := by
    intro s hs
    simpa [Nat.add_sub_of_le hs] using congrArg Prod.fst (hfut (s - S))
  constructor
  · rintro ⟨hhit, hprev⟩
    have hSt : S ≤ t := by
      by_contra hlt
      have := hno₁ t (by omega)
      rw [hhit] at this
      cases this
    refine ⟨by rw [← heq_ge t hSt]; exact hhit, fun s hst => ?_⟩
    by_cases hsS : s < S
    · exact hno₂ s hsS
    · rw [← heq_ge s (by omega)]
      exact hprev s hst
  · rintro ⟨hhit, hprev⟩
    have hSt : S ≤ t := by
      by_contra hlt
      have := hno₂ t (by omega)
      rw [hhit] at this
      cases this
    refine ⟨by rw [heq_ge t hSt]; exact hhit, fun s hst => ?_⟩
    by_cases hsS : s < S
    · exact hno₁ s hsS
    · rw [heq_ge s (by omega)]
      exact hprev s hst

/-- **Miss-Indicator Invariance After Merger**:
Under the hypotheses of `hasFirstArrival_iff_of_merge`, `MissedThrough` agrees at every deadline. -/
theorem missedThrough_iff_of_merge
    {z₁ z₂ : ℕ} {launch₁ launch₂ : Option ℕ} {S : ℕ}
    (hL₁ : LaunchCompletedBy launch₁ S) (hL₂ : LaunchCompletedBy launch₂ S)
    (hmerge : sibStateCount z₁ launch₁ S = sibStateCount z₂ launch₂ S)
    (hno₁ : ∀ s < S, isHitOneTwo (sibStateCount z₁ launch₁ s).1 = false)
    (hno₂ : ∀ s < S, isHitOneTwo (sibStateCount z₂ launch₂ s).1 = false)
    (d : ℕ) :
    MissedThrough z₁ launch₁ d ↔ MissedThrough z₂ launch₂ d := by
  have hfut := sibStateCount_eq_of_merge hL₁ hL₂ hmerge
  have heq_ge : ∀ s ≥ S,
      (sibStateCount z₁ launch₁ s).1 = (sibStateCount z₂ launch₂ s).1 := by
    intro s hs
    simpa [Nat.add_sub_of_le hs] using congrArg Prod.fst (hfut (s - S))
  constructor
  · intro h₁ s hsd
    by_cases hsS : s < S
    · exact hno₂ s hsS
    · rw [← heq_ge s (by omega)]
      exact h₁ s hsd
  · intro h₂ s hsd
    by_cases hsS : s < S
    · exact hno₁ s hsS
    · rw [heq_ge s (by omega)]
      exact h₂ s hsd

/-- Tail-recursive `O(rem)` evaluator for `sibStateCount`. -/
def fastStateCountAux (launch : Option ℕ) (s rem y odd : ℕ) : ℕ × ℕ :=
  match rem with
  | 0 => (y, odd)
  | r + 1 =>
    let odd' := odd + y % 2
    let y' := applyLaunchAt launch (s + 1) (Collatz.T₁ y)
    fastStateCountAux launch (s + 1) r y' odd'

/-- Fast `O(n)` state-and-odd-count evaluator for in-kernel certificates. -/
def fastStateCount (z : ℕ) (launch : Option ℕ) (n : ℕ) : ℕ × ℕ :=
  fastStateCountAux launch 0 n (applyLaunchAt launch 0 z) 0

private lemma fastStateCountAux_eq (z : ℕ) (launch : Option ℕ) (rem : ℕ) :
    ∀ s : ℕ,
      fastStateCountAux launch s rem (sibStateCount z launch s).1 (sibStateCount z launch s).2 =
        sibStateCount z launch (s + rem) := by
  induction rem with
  | zero =>
    intro s
    simp [fastStateCountAux]
  | succ r ih =>
    intro s
    have hstep := ih (s + 1)
    simpa [fastStateCountAux, sibStateCount, Nat.add_assoc, Nat.add_comm 1 r] using hstep

/-- Exact agreement between `fastStateCount` and `sibStateCount`. -/
theorem fastStateCount_eq (z : ℕ) (launch : Option ℕ) (n : ℕ) :
    fastStateCount z launch n = sibStateCount z launch n := by
  simpa [fastStateCount, sibStateCount] using fastStateCountAux_eq z launch n 0

/-- Tail-recursive `O(fuel)` first-arrival finder into `{1, 2}`. -/
def fastFirstArrivalAux (launch : Option ℕ) (s fuel y : ℕ) : Option ℕ :=
  if isHitOneTwo y then
    some s
  else
    match fuel with
    | 0 => none
    | r + 1 =>
      let y' := applyLaunchAt launch (s + 1) (Collatz.T₁ y)
      fastFirstArrivalAux launch (s + 1) r y'

/-- Fast `O(fuel)` first-arrival finder from time `0` within horizon `fuel`. -/
def fastFirstArrival (z : ℕ) (launch : Option ℕ) (fuel : ℕ) : Option ℕ :=
  fastFirstArrivalAux launch 0 fuel (applyLaunchAt launch 0 z)

private lemma fastFirstArrivalAux_sound (z : ℕ) (launch : Option ℕ) (fuel : ℕ) :
    ∀ s t : ℕ,
      (∀ u < s, isHitOneTwo (sibStateCount z launch u).1 = false) →
      fastFirstArrivalAux launch s fuel (sibStateCount z launch s).1 = some t →
      HasFirstArrival z launch t := by
  induction fuel with
  | zero =>
    intro s t hprev hres
    unfold fastFirstArrivalAux at hres
    by_cases hhit : isHitOneTwo (sibStateCount z launch s).1 = true
    · simp [hhit] at hres
      subst hres
      exact ⟨hhit, hprev⟩
    · simp [hhit] at hres
  | succ r ih =>
    intro s t hprev hres
    unfold fastFirstArrivalAux at hres
    by_cases hhit : isHitOneTwo (sibStateCount z launch s).1 = true
    · simp [hhit] at hres
      subst hres
      exact ⟨hhit, hprev⟩
    · have hfalse : isHitOneTwo (sibStateCount z launch s).1 = false :=
        Bool.eq_false_iff.mpr hhit
      simp [hfalse] at hres
      apply ih (s + 1) t
      · intro u hu
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
        · exact hprev u hlt
        · exact hfalse
      · simpa [sibStateCount] using hres

/-- Soundness of `fastFirstArrival`: `fastFirstArrival z launch fuel = some t` certifies
`HasFirstArrival z launch t`. -/
theorem fastFirstArrival_sound {z : ℕ} {launch : Option ℕ} {fuel t : ℕ}
    (h : fastFirstArrival z launch fuel = some t) :
    HasFirstArrival z launch t := by
  apply fastFirstArrivalAux_sound z launch fuel 0 t
  · intro u hu
    omega
  · simpa [fastFirstArrival, sibStateCount] using h

/-! ### Exact Witness Constants and In-Kernel (`decide +kernel`) Certificates -/

/-- Shared high quotient `q = 65889272032457749` of `W2071` §1 and `W2078` §§2–3. -/
def w2071Quotient : ℕ := 65889272032457749

/-- Constructor `z = 2^23 · q + 256 · w + 16` for middle `15`-bit word `w`. -/
def w2071Start (w : ℕ) : ℕ :=
  2 ^ 23 * w2071Quotient + 256 * w + 16

/-- The four `2 mod 3` starts of `W2071` §1 (`w ∈ {3800, 18668, 16685, 19220}`). -/
def w2071Z00 : ℕ := 552719274485651333896208
def w2071Z01 : ℕ := 552719274485651337702416
def w2071Z10 : ℕ := 552719274485651337194768
def w2071Z11 : ℕ := 552719274485651337843728

/-- Ordered list of the five tracked launches `(sib_4, sib_6, main, sib_7, sib_1)`. -/
def fiveTrackedLaunches : List (Option ℕ) :=
  [some 4, some 6, none, some 7, some 1]

/-- Common step-8 departure words on `(sib_4, sib_6, main, sib_7, sib_1)`. -/
def commonStep8Words : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 1, 0, 0, 0],
   [0, 0, 0, 0, 1, 0, 1, 0],
   [0, 0, 0, 0, 1, 0, 1, 1],
   [0, 1, 0, 1, 1, 1, 0, 1]]

/-- Common step-133 ordered reference triple `(sib_4, main, sib_1)` for `W2071` §1's quadruple. -/
def w2071CommonRef133 : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) :=
  ((983878990, 53), (2151743350178, 60), (127058293084255145, 70))

/-- `W2078` §2's 1-bit sibling-redirection witness pair (`w = 6384, w' = 6385`, bit `8` only). -/
def w2078OneBitZ0 : ℕ := 552719274485651334557712
def w2078OneBitZ1 : ℕ := 552719274485651334557968

/-- Second 1-bit bit-`8` witness pair (`w = 31876, w' = 31877`) exhibiting the full `73`-date
`292..364` `(1, 0, 1)` reference miss-indicator strip alongside a `73`-step `sib_6` redirection. -/
def w2078OneBitStripZ0 : ℕ := 552719274485651341083664
def w2078OneBitStripZ1 : ℕ := 552719274485651341083920

/-- `W2078` §3's minimal-distance (`d = 5`, bits `8` and `13`) 2-bit `2 mod 3` witness pair
with clean step-23 single-sibling redirection (`w = 27656, w' = 27689`). -/
def w2078TwoBitStep23Z0 : ℕ := 552719274485651340003344
def w2078TwoBitStep23Z1 : ℕ := 552719274485651340011792

/-- `W2078` §3's minimal-distance (`d = 5`, bits `8` and `13`) 2-bit `2 mod 3` witness pair
with `73`-step single-sibling arrival redirection (`w = 25040, w' = 25073`). -/
def w2078TwoBitShift73Z0 : ℕ := 552719274485651339333648
def w2078TwoBitShift73Z1 : ℕ := 552719274485651339342096

/-- `W2078` §3's minimal-distance (`d = 5`, bits `8` and `13`) 2-bit `2 mod 3` witness pair
with three pairwise-distinct step-133 reference `(state, oddCount)` futures and arrival times
`(376, 292, 360)` (`w = 26822, w' = 26855`). -/
def w2078TwoBitDistinctRefZ0 : ℕ := 552719274485651339789840
def w2078TwoBitDistinctRefZ1 : ℕ := 552719274485651339798288

/-- Helper checking common prefix, quotient, step-8 departure words, and step-8 ranks `(0,1,2,3,5)`. -/
def HasCommonEarlyProfile (z : ℕ) : Prop :=
  z % 256 = 16 ∧
  z / 2 ^ 23 = w2071Quotient ∧
  fiveTrackedLaunches.map (fun L => sibDepartureWord z L 8) = commonStep8Words ∧
  fiveTrackedLaunches.map (fun L => (sibStateCount z L 8).2) = [0, 1, 2, 3, 5]

private lemma checkCommonEarlyProfile_fast (z : ℕ)
    (h : z % 256 = 16 ∧
         z / 2 ^ 23 = w2071Quotient ∧
         fiveTrackedLaunches.map (fun L => sibDepartureWord z L 8) = commonStep8Words ∧
         fiveTrackedLaunches.map (fun L => (fastStateCount z L 8).2) = [0, 1, 2, 3, 5]) :
    HasCommonEarlyProfile z := by
  rcases h with ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, h3, ?_⟩
  simpa [fiveTrackedLaunches, fastStateCount_eq] using h4

/-- **In-Kernel Certificate 1: `W2071` §1's Four-Integer `2 mod 3` Quadruple**.
Certifies all claims of `W2071` §1:
- Exact middle-word decomposition `z = 2^23 · q + 256 · w + 16` (`w ∈ {3800, 18668, 16685, 19220}`),
  low 8 bits `16 mod 256`, quotient `q = 65889272032457749`, residue `2 mod 3`, matching step-8
  departure words and ranks `[0, 1, 2, 3, 5]`;
- All `(1 + 1)^2 = 4` interior `(sib_6, sib_7)` step-23 mergers into `{sib_4, main} × {main, sib_1}`
  in both physical state and adjusted odd-departure count;
- Identical ordered triple of reference `(state, oddCount)` pairs `(sib_4, main, sib_1)` at step `133`;
- Exact original-clock first arrivals `(365, 292, 376)` for `(sib_4, main, sib_1)`, yielding
  reference miss indicators `(1, 0, 1)` and all four interior label pairs across all `73` dates
  `292 ≤ d ≤ 364`;
- Convergence (`Collatz.ReachesOne`) of all four starts. -/
theorem w2071_quadruple_certificate :
    w2071Z00 = w2071Start 3800 ∧
    w2071Z01 = w2071Start 18668 ∧
    w2071Z10 = w2071Start 16685 ∧
    w2071Z11 = w2071Start 19220 ∧
    (∀ z ∈ [w2071Z00, w2071Z01, w2071Z10, w2071Z11],
      z % 3 = 2 ∧
      HasCommonEarlyProfile z ∧
      (sibStateCount z (some 4) 133, sibStateCount z none 133, sibStateCount z (some 1) 133) =
        w2071CommonRef133 ∧
      HasFirstArrival z (some 4) 365 ∧
      HasFirstArrival z none 292 ∧
      HasFirstArrival z (some 1) 376 ∧
      Collatz.ReachesOne z) ∧
    -- All 4 step-23 interior `(sib_6, sib_7)` mergers in `(state, oddCount)`:
    (sibStateCount w2071Z00 (some 6) 23 = sibStateCount w2071Z00 (some 4) 23 ∧
     sibStateCount w2071Z00 (some 7) 23 = sibStateCount w2071Z00 none 23) ∧
    (sibStateCount w2071Z01 (some 6) 23 = sibStateCount w2071Z01 (some 4) 23 ∧
     sibStateCount w2071Z01 (some 7) 23 = sibStateCount w2071Z01 (some 1) 23) ∧
    (sibStateCount w2071Z10 (some 6) 23 = sibStateCount w2071Z10 none 23 ∧
     sibStateCount w2071Z10 (some 7) 23 = sibStateCount w2071Z10 none 23) ∧
    (sibStateCount w2071Z11 (some 6) 23 = sibStateCount w2071Z11 none 23 ∧
     sibStateCount w2071Z11 (some 7) 23 = sibStateCount w2071Z11 (some 1) 23) ∧
    -- All 73 dates `292..364` have reference miss indicators `(1, 0, 1)` and realize all 4 interior pairs:
    (∀ d, 292 ≤ d → d ≤ 364 →
      (MissedThrough w2071Z00 (some 4) d ∧ ¬ MissedThrough w2071Z00 none d ∧
       MissedThrough w2071Z00 (some 1) d) ∧
      (MissedThrough w2071Z00 (some 6) d ∧ ¬ MissedThrough w2071Z00 (some 7) d) ∧
      (MissedThrough w2071Z01 (some 6) d ∧ MissedThrough w2071Z01 (some 7) d) ∧
      (¬ MissedThrough w2071Z10 (some 6) d ∧ ¬ MissedThrough w2071Z10 (some 7) d) ∧
      (¬ MissedThrough w2071Z11 (some 6) d ∧ MissedThrough w2071Z11 (some 7) d)) := by
  have hstarts :
      w2071Z00 = w2071Start 3800 ∧ w2071Z01 = w2071Start 18668 ∧
      w2071Z10 = w2071Start 16685 ∧ w2071Z11 = w2071Start 19220 := by decide +kernel
  have hp00 : HasCommonEarlyProfile w2071Z00 := checkCommonEarlyProfile_fast _ (by decide +kernel)
  have hp01 : HasCommonEarlyProfile w2071Z01 := checkCommonEarlyProfile_fast _ (by decide +kernel)
  have hp10 : HasCommonEarlyProfile w2071Z10 := checkCommonEarlyProfile_fast _ (by decide +kernel)
  have hp11 : HasCommonEarlyProfile w2071Z11 := checkCommonEarlyProfile_fast _ (by decide +kernel)
  have href :
      (fastStateCount w2071Z00 (some 4) 133, fastStateCount w2071Z00 none 133,
       fastStateCount w2071Z00 (some 1) 133) = w2071CommonRef133 ∧
      (fastStateCount w2071Z01 (some 4) 133, fastStateCount w2071Z01 none 133,
       fastStateCount w2071Z01 (some 1) 133) = w2071CommonRef133 ∧
      (fastStateCount w2071Z10 (some 4) 133, fastStateCount w2071Z10 none 133,
       fastStateCount w2071Z10 (some 1) 133) = w2071CommonRef133 ∧
      (fastStateCount w2071Z11 (some 4) 133, fastStateCount w2071Z11 none 133,
       fastStateCount w2071Z11 (some 1) 133) = w2071CommonRef133 := by decide +kernel
  have hm23 :
      (fastStateCount w2071Z00 (some 6) 23 = fastStateCount w2071Z00 (some 4) 23 ∧
       fastStateCount w2071Z00 (some 7) 23 = fastStateCount w2071Z00 none 23) ∧
      (fastStateCount w2071Z01 (some 6) 23 = fastStateCount w2071Z01 (some 4) 23 ∧
       fastStateCount w2071Z01 (some 7) 23 = fastStateCount w2071Z01 (some 1) 23) ∧
      (fastStateCount w2071Z10 (some 6) 23 = fastStateCount w2071Z10 none 23 ∧
       fastStateCount w2071Z10 (some 7) 23 = fastStateCount w2071Z10 none 23) ∧
      (fastStateCount w2071Z11 (some 6) 23 = fastStateCount w2071Z11 none 23 ∧
       fastStateCount w2071Z11 (some 7) 23 = fastStateCount w2071Z11 (some 1) 23) := by decide +kernel
  have hhits00 :
      fastFirstArrival w2071Z00 (some 4) 400 = some 365 ∧
      fastFirstArrival w2071Z00 (some 6) 400 = some 365 ∧
      fastFirstArrival w2071Z00 none 400 = some 292 ∧
      fastFirstArrival w2071Z00 (some 7) 400 = some 292 ∧
      fastFirstArrival w2071Z00 (some 1) 400 = some 376 ∧
      (fastStateCount w2071Z00 none 293).1 = 1 := by decide +kernel
  have hhits01 :
      fastFirstArrival w2071Z01 (some 4) 400 = some 365 ∧
      fastFirstArrival w2071Z01 (some 6) 400 = some 365 ∧
      fastFirstArrival w2071Z01 none 400 = some 292 ∧
      fastFirstArrival w2071Z01 (some 7) 400 = some 376 ∧
      fastFirstArrival w2071Z01 (some 1) 400 = some 376 ∧
      (fastStateCount w2071Z01 none 293).1 = 1 := by decide +kernel
  have hhits10 :
      fastFirstArrival w2071Z10 (some 4) 400 = some 365 ∧
      fastFirstArrival w2071Z10 (some 6) 400 = some 292 ∧
      fastFirstArrival w2071Z10 none 400 = some 292 ∧
      fastFirstArrival w2071Z10 (some 7) 400 = some 292 ∧
      fastFirstArrival w2071Z10 (some 1) 400 = some 376 ∧
      (fastStateCount w2071Z10 none 293).1 = 1 := by decide +kernel
  have hhits11 :
      fastFirstArrival w2071Z11 (some 4) 400 = some 365 ∧
      fastFirstArrival w2071Z11 (some 6) 400 = some 292 ∧
      fastFirstArrival w2071Z11 none 400 = some 292 ∧
      fastFirstArrival w2071Z11 (some 7) 400 = some 376 ∧
      fastFirstArrival w2071Z11 (some 1) 400 = some 376 ∧
      (fastStateCount w2071Z11 none 293).1 = 1 := by decide +kernel
  have hmod3 :
      w2071Z00 % 3 = 2 ∧ w2071Z01 % 3 = 2 ∧ w2071Z10 % 3 = 2 ∧ w2071Z11 % 3 = 2 := by
    decide +kernel
  simp only [fastStateCount_eq] at href hm23 hhits00 hhits01 hhits10 hhits11
  have hr00 : Collatz.ReachesOne w2071Z00 := by
    apply T₁_reaches_one_imp_ReachesOne (n := 293)
    rw [← sibStateCount_none_fst]; exact hhits00.2.2.2.2.2
  have hr01 : Collatz.ReachesOne w2071Z01 := by
    apply T₁_reaches_one_imp_ReachesOne (n := 293)
    rw [← sibStateCount_none_fst]; exact hhits01.2.2.2.2.2
  have hr10 : Collatz.ReachesOne w2071Z10 := by
    apply T₁_reaches_one_imp_ReachesOne (n := 293)
    rw [← sibStateCount_none_fst]; exact hhits10.2.2.2.2.2
  have hr11 : Collatz.ReachesOne w2071Z11 := by
    apply T₁_reaches_one_imp_ReachesOne (n := 293)
    rw [← sibStateCount_none_fst]; exact hhits11.2.2.2.2.2
  refine ⟨hstarts.1, hstarts.2.1, hstarts.2.2.1, hstarts.2.2.2, ?_,
    hm23.1, hm23.2.1, hm23.2.2.1, hm23.2.2.2, ?_⟩
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨hmod3.1, hp00, href.1, fastFirstArrival_sound hhits00.1,
        fastFirstArrival_sound hhits00.2.2.1, fastFirstArrival_sound hhits00.2.2.2.2.1, hr00⟩
    · exact ⟨hmod3.2.1, hp01, href.2.1, fastFirstArrival_sound hhits01.1,
        fastFirstArrival_sound hhits01.2.2.1, fastFirstArrival_sound hhits01.2.2.2.2.1, hr01⟩
    · exact ⟨hmod3.2.2.1, hp10, href.2.2.1, fastFirstArrival_sound hhits10.1,
        fastFirstArrival_sound hhits10.2.2.1, fastFirstArrival_sound hhits10.2.2.2.2.1, hr10⟩
    · exact ⟨hmod3.2.2.2, hp11, href.2.2.2, fastFirstArrival_sound hhits11.1,
        fastFirstArrival_sound hhits11.2.2.1, fastFirstArrival_sound hhits11.2.2.2.2.1, hr11⟩
  · intro d hd1 hd2
    rw [(fastFirstArrival_sound hhits00.1).missedThrough_iff,
      (fastFirstArrival_sound hhits00.2.2.1).missedThrough_iff,
      (fastFirstArrival_sound hhits00.2.2.2.2.1).missedThrough_iff,
      (fastFirstArrival_sound hhits00.2.1).missedThrough_iff,
      (fastFirstArrival_sound hhits00.2.2.2.1).missedThrough_iff,
      (fastFirstArrival_sound hhits01.2.1).missedThrough_iff,
      (fastFirstArrival_sound hhits01.2.2.2.1).missedThrough_iff,
      (fastFirstArrival_sound hhits10.2.1).missedThrough_iff,
      (fastFirstArrival_sound hhits10.2.2.2.1).missedThrough_iff,
      (fastFirstArrival_sound hhits11.2.1).missedThrough_iff,
      (fastFirstArrival_sound hhits11.2.2.2.1).missedThrough_iff]
    omega

/-- **In-Kernel Certificate 2: `W2078` §2's One-Bit Sibling-Redirection Witness Pair (`bit 8`)**.
Certifies that `w2078OneBitZ0` (`w = 6384`) and `w2078OneBitZ1` (`w' = 6385`):
- Differ only at binary bit `8` (`z₁ = z₀ + 2^8`, `IsOneBitPerturbationAt z₀ z₁ 8`);
- Share low 8 bits `16 mod 256`, quotient `q`, step-8 departure words, and step-8 ranks `[0,1,2,3,5]`;
- Merge at step `133` to the exact same ordered triple of three pairwise-distinct reference
  `(state, oddCount)` pairs `(sib_4, main, sib_1)` with pairwise-distinct arrival times
  `(365, 292, 360)`;
- Redirect `sib_6` at step `23` from `sib_4` (`z₀`) to `main` (`z₁`), shifting `sib_6`'s
  original-clock first arrival into `{1, 2}` by **73 steps** (`365 → 292`);
- Both converge to `1` (`Collatz.ReachesOne`). -/
theorem w2078_oneBit_redirect_certificate :
    w2078OneBitZ0 = w2071Start 6384 ∧
    w2078OneBitZ1 = w2071Start 6385 ∧
    w2078OneBitZ1 = w2078OneBitZ0 + 2 ^ 8 ∧
    IsOneBitPerturbationAt w2078OneBitZ0 w2078OneBitZ1 8 ∧
    HasCommonEarlyProfile w2078OneBitZ0 ∧
    HasCommonEarlyProfile w2078OneBitZ1 ∧
    (sibStateCount w2078OneBitZ0 (some 4) 133, sibStateCount w2078OneBitZ0 none 133,
     sibStateCount w2078OneBitZ0 (some 1) 133) =
      (sibStateCount w2078OneBitZ1 (some 4) 133, sibStateCount w2078OneBitZ1 none 133,
       sibStateCount w2078OneBitZ1 (some 1) 133) ∧
    sibStateCount w2078OneBitZ0 (some 4) 133 ≠ sibStateCount w2078OneBitZ0 none 133 ∧
    sibStateCount w2078OneBitZ0 none 133 ≠ sibStateCount w2078OneBitZ0 (some 1) 133 ∧
    sibStateCount w2078OneBitZ0 (some 4) 133 ≠ sibStateCount w2078OneBitZ0 (some 1) 133 ∧
    sibStateCount w2078OneBitZ0 (some 6) 23 = sibStateCount w2078OneBitZ0 (some 4) 23 ∧
    sibStateCount w2078OneBitZ1 (some 6) 23 = sibStateCount w2078OneBitZ1 none 23 ∧
    sibStateCount w2078OneBitZ0 (some 7) 23 = sibStateCount w2078OneBitZ0 none 23 ∧
    sibStateCount w2078OneBitZ1 (some 7) 23 = sibStateCount w2078OneBitZ1 none 23 ∧
    HasFirstArrival w2078OneBitZ0 (some 4) 365 ∧
    HasFirstArrival w2078OneBitZ0 none 292 ∧
    HasFirstArrival w2078OneBitZ0 (some 1) 360 ∧
    HasFirstArrival w2078OneBitZ0 (some 6) 365 ∧
    HasFirstArrival w2078OneBitZ1 (some 6) 292 ∧
    365 - 292 = 73 ∧
    Collatz.ReachesOne w2078OneBitZ0 ∧
    Collatz.ReachesOne w2078OneBitZ1 := by
  have hbasic :
      w2078OneBitZ0 = w2071Start 6384 ∧
      w2078OneBitZ1 = w2071Start 6385 ∧
      w2078OneBitZ1 = w2078OneBitZ0 + 2 ^ 8 := by decide +kernel
  have hp0 : HasCommonEarlyProfile w2078OneBitZ0 :=
    checkCommonEarlyProfile_fast _ (by decide +kernel)
  have hp1 : HasCommonEarlyProfile w2078OneBitZ1 :=
    checkCommonEarlyProfile_fast _ (by decide +kernel)
  have horb :
      (fastStateCount w2078OneBitZ0 (some 4) 133, fastStateCount w2078OneBitZ0 none 133,
       fastStateCount w2078OneBitZ0 (some 1) 133) =
        (fastStateCount w2078OneBitZ1 (some 4) 133, fastStateCount w2078OneBitZ1 none 133,
         fastStateCount w2078OneBitZ1 (some 1) 133) ∧
      fastStateCount w2078OneBitZ0 (some 4) 133 ≠ fastStateCount w2078OneBitZ0 none 133 ∧
      fastStateCount w2078OneBitZ0 none 133 ≠ fastStateCount w2078OneBitZ0 (some 1) 133 ∧
      fastStateCount w2078OneBitZ0 (some 4) 133 ≠ fastStateCount w2078OneBitZ0 (some 1) 133 ∧
      fastStateCount w2078OneBitZ0 (some 6) 23 = fastStateCount w2078OneBitZ0 (some 4) 23 ∧
      fastStateCount w2078OneBitZ1 (some 6) 23 = fastStateCount w2078OneBitZ1 none 23 ∧
      fastStateCount w2078OneBitZ0 (some 7) 23 = fastStateCount w2078OneBitZ0 none 23 ∧
      fastStateCount w2078OneBitZ1 (some 7) 23 = fastStateCount w2078OneBitZ1 none 23 ∧
      fastFirstArrival w2078OneBitZ0 (some 4) 400 = some 365 ∧
      fastFirstArrival w2078OneBitZ0 none 400 = some 292 ∧
      fastFirstArrival w2078OneBitZ0 (some 1) 400 = some 360 ∧
      fastFirstArrival w2078OneBitZ0 (some 6) 400 = some 365 ∧
      fastFirstArrival w2078OneBitZ1 (some 6) 400 = some 292 ∧
      (fastStateCount w2078OneBitZ0 none 293).1 = 1 ∧
      (fastStateCount w2078OneBitZ1 none 293).1 = 1 := by decide +kernel
  simp only [fastStateCount_eq] at horb
  have hr0 : Collatz.ReachesOne w2078OneBitZ0 := by
    apply T₁_reaches_one_imp_ReachesOne (n := 293)
    rw [← sibStateCount_none_fst]; exact horb.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr1 : Collatz.ReachesOne w2078OneBitZ1 := by
    apply T₁_reaches_one_imp_ReachesOne (n := 293)
    rw [← sibStateCount_none_fst]; exact horb.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨hbasic.1, hbasic.2.1, hbasic.2.2, Or.inl hbasic.2.2, hp0, hp1,
    horb.1, horb.2.1, horb.2.2.1, horb.2.2.2.1,
    horb.2.2.2.2.1, horb.2.2.2.2.2.1, horb.2.2.2.2.2.2.1, horb.2.2.2.2.2.2.2.1,
    fastFirstArrival_sound horb.2.2.2.2.2.2.2.2.1,
    fastFirstArrival_sound horb.2.2.2.2.2.2.2.2.2.1,
    fastFirstArrival_sound horb.2.2.2.2.2.2.2.2.2.2.1,
    fastFirstArrival_sound horb.2.2.2.2.2.2.2.2.2.2.2.1,
    fastFirstArrival_sound horb.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by decide, hr0, hr1⟩

/-- Companion 1-bit bit-`8` witness (`w = 31876, w' = 31877`) where the three distinct references
have arrival times `(365, 292, 457)` (preserving the `(1, 0, 1)` miss-indicator strip across all
`73` dates `292..364`) while `sib_6` switches between `sib_4` (`365`) and `main` (`292`). -/
theorem w2078_oneBit_strip101_redirect_certificate :
    w2078OneBitStripZ1 = w2078OneBitStripZ0 + 2 ^ 8 ∧
    IsOneBitPerturbationAt w2078OneBitStripZ0 w2078OneBitStripZ1 8 ∧
    HasCommonEarlyProfile w2078OneBitStripZ0 ∧
    HasCommonEarlyProfile w2078OneBitStripZ1 ∧
    (sibStateCount w2078OneBitStripZ0 (some 4) 133, sibStateCount w2078OneBitStripZ0 none 133,
     sibStateCount w2078OneBitStripZ0 (some 1) 133) =
      (sibStateCount w2078OneBitStripZ1 (some 4) 133, sibStateCount w2078OneBitStripZ1 none 133,
       sibStateCount w2078OneBitStripZ1 (some 1) 133) ∧
    HasFirstArrival w2078OneBitStripZ0 (some 4) 365 ∧
    HasFirstArrival w2078OneBitStripZ0 none 292 ∧
    HasFirstArrival w2078OneBitStripZ0 (some 1) 457 ∧
    HasFirstArrival w2078OneBitStripZ0 (some 6) 365 ∧
    HasFirstArrival w2078OneBitStripZ1 (some 6) 292 := by
  have hdiff : w2078OneBitStripZ1 = w2078OneBitStripZ0 + 2 ^ 8 := by decide +kernel
  have hp0 : HasCommonEarlyProfile w2078OneBitStripZ0 :=
    checkCommonEarlyProfile_fast _ (by decide +kernel)
  have hp1 : HasCommonEarlyProfile w2078OneBitStripZ1 :=
    checkCommonEarlyProfile_fast _ (by decide +kernel)
  have horb :
      (fastStateCount w2078OneBitStripZ0 (some 4) 133, fastStateCount w2078OneBitStripZ0 none 133,
       fastStateCount w2078OneBitStripZ0 (some 1) 133) =
        (fastStateCount w2078OneBitStripZ1 (some 4) 133, fastStateCount w2078OneBitStripZ1 none 133,
         fastStateCount w2078OneBitStripZ1 (some 1) 133) ∧
      fastFirstArrival w2078OneBitStripZ0 (some 4) 500 = some 365 ∧
      fastFirstArrival w2078OneBitStripZ0 none 500 = some 292 ∧
      fastFirstArrival w2078OneBitStripZ0 (some 1) 500 = some 457 ∧
      fastFirstArrival w2078OneBitStripZ0 (some 6) 500 = some 365 ∧
      fastFirstArrival w2078OneBitStripZ1 (some 6) 500 = some 292 := by decide +kernel
  simp only [fastStateCount_eq] at horb
  exact ⟨hdiff, Or.inl hdiff, hp0, hp1, horb.1,
    fastFirstArrival_sound horb.2.1,
    fastFirstArrival_sound horb.2.2.1,
    fastFirstArrival_sound horb.2.2.2.1,
    fastFirstArrival_sound horb.2.2.2.2.1,
    fastFirstArrival_sound horb.2.2.2.2.2⟩

/-- **In-Kernel Certificate 3: `W2078` §3's Two-Bit `2 mod 3` Sibling-Redirection Witnesses
at Bits `8` and `13` (`d = 5 = 3^0 · 5`)**.
Certifies all three `bits = (8, 13)` (`d = 5`, `|z' - z| = 2^8 + 2^13 = 8448`, `z ≡ z' ≡ 2 (mod 3)`)
two-bit redirection regimes in `q = 65889272032457749`:
1. `(w = 27656, w' = 27689)`: step-`23` single-sibling redirection (`sib_6` switches between
   `sib_4` and `main` by step `23`, arrival `308 → 360`, while `sib_7` merges with `main` on both);
2. `(w = 25040, w' = 25073)`: `73`-step single-sibling arrival shift (`sib_6` redirects `365 → 292`
   while `sib_4, main, sib_7, sib_1` all retain identical arrival times `(292, 292, 292, 360)`);
3. `(w = 26822, w' = 26855)`: three pairwise-distinct step-`133` reference `(state, oddCount)`
   futures with pairwise-distinct arrival times `(376, 292, 360)` while `sib_6` redirects
   `376 → 292`;
plus convergence (`Collatz.ReachesOne`) of every start. -/
theorem w2078_twoBit_mod3_redirect_certificate :
    13 - 8 = 5 ∧
    padicValNat 3 (twoBitDivFactor 5) = 1 ∧
    -- (1) Step-23 single-sibling redirection pair (w = 27656, 27689):
    (w2078TwoBitStep23Z1 = w2078TwoBitStep23Z0 + 2 ^ 8 + 2 ^ 13 ∧
     IsTwoBitPerturbationAt w2078TwoBitStep23Z0 w2078TwoBitStep23Z1 8 13 ∧
     w2078TwoBitStep23Z0 % 3 = 2 ∧ w2078TwoBitStep23Z1 % 3 = 2 ∧
     HasCommonEarlyProfile w2078TwoBitStep23Z0 ∧ HasCommonEarlyProfile w2078TwoBitStep23Z1 ∧
     (sibStateCount w2078TwoBitStep23Z0 (some 4) 133, sibStateCount w2078TwoBitStep23Z0 none 133,
      sibStateCount w2078TwoBitStep23Z0 (some 1) 133) =
       (sibStateCount w2078TwoBitStep23Z1 (some 4) 133, sibStateCount w2078TwoBitStep23Z1 none 133,
        sibStateCount w2078TwoBitStep23Z1 (some 1) 133) ∧
     sibStateCount w2078TwoBitStep23Z0 (some 6) 23 = sibStateCount w2078TwoBitStep23Z0 (some 4) 23 ∧
     sibStateCount w2078TwoBitStep23Z1 (some 6) 23 = sibStateCount w2078TwoBitStep23Z1 none 23 ∧
     sibStateCount w2078TwoBitStep23Z0 (some 7) 23 = sibStateCount w2078TwoBitStep23Z0 none 23 ∧
     sibStateCount w2078TwoBitStep23Z1 (some 7) 23 = sibStateCount w2078TwoBitStep23Z1 none 23 ∧
     HasFirstArrival w2078TwoBitStep23Z0 (some 6) 308 ∧
     HasFirstArrival w2078TwoBitStep23Z1 (some 6) 360 ∧
     Collatz.ReachesOne w2078TwoBitStep23Z0 ∧ Collatz.ReachesOne w2078TwoBitStep23Z1) ∧
    -- (2) 73-step single-sibling redirection pair (w = 25040, 25073):
    (w2078TwoBitShift73Z1 = w2078TwoBitShift73Z0 + 2 ^ 8 + 2 ^ 13 ∧
     IsTwoBitPerturbationAt w2078TwoBitShift73Z0 w2078TwoBitShift73Z1 8 13 ∧
     w2078TwoBitShift73Z0 % 3 = 2 ∧ w2078TwoBitShift73Z1 % 3 = 2 ∧
     HasCommonEarlyProfile w2078TwoBitShift73Z0 ∧ HasCommonEarlyProfile w2078TwoBitShift73Z1 ∧
     (sibStateCount w2078TwoBitShift73Z0 (some 4) 133, sibStateCount w2078TwoBitShift73Z0 none 133,
      sibStateCount w2078TwoBitShift73Z0 (some 1) 133) =
       (sibStateCount w2078TwoBitShift73Z1 (some 4) 133, sibStateCount w2078TwoBitShift73Z1 none 133,
        sibStateCount w2078TwoBitShift73Z1 (some 1) 133) ∧
     HasFirstArrival w2078TwoBitShift73Z0 (some 6) 365 ∧
     HasFirstArrival w2078TwoBitShift73Z1 (some 6) 292 ∧
     Collatz.ReachesOne w2078TwoBitShift73Z0 ∧ Collatz.ReachesOne w2078TwoBitShift73Z1) ∧
    -- (3) Three-distinct-reference redirection pair (w = 26822, 26855):
    (w2078TwoBitDistinctRefZ1 = w2078TwoBitDistinctRefZ0 + 2 ^ 8 + 2 ^ 13 ∧
     IsTwoBitPerturbationAt w2078TwoBitDistinctRefZ0 w2078TwoBitDistinctRefZ1 8 13 ∧
     w2078TwoBitDistinctRefZ0 % 3 = 2 ∧ w2078TwoBitDistinctRefZ1 % 3 = 2 ∧
     HasCommonEarlyProfile w2078TwoBitDistinctRefZ0 ∧
     HasCommonEarlyProfile w2078TwoBitDistinctRefZ1 ∧
     (sibStateCount w2078TwoBitDistinctRefZ0 (some 4) 133,
      sibStateCount w2078TwoBitDistinctRefZ0 none 133,
      sibStateCount w2078TwoBitDistinctRefZ0 (some 1) 133) =
       (sibStateCount w2078TwoBitDistinctRefZ1 (some 4) 133,
        sibStateCount w2078TwoBitDistinctRefZ1 none 133,
        sibStateCount w2078TwoBitDistinctRefZ1 (some 1) 133) ∧
     HasFirstArrival w2078TwoBitDistinctRefZ0 (some 4) 376 ∧
     HasFirstArrival w2078TwoBitDistinctRefZ0 none 292 ∧
     HasFirstArrival w2078TwoBitDistinctRefZ0 (some 1) 360 ∧
     HasFirstArrival w2078TwoBitDistinctRefZ0 (some 6) 376 ∧
     HasFirstArrival w2078TwoBitDistinctRefZ1 (some 6) 292 ∧
     Collatz.ReachesOne w2078TwoBitDistinctRefZ0 ∧
     Collatz.ReachesOne w2078TwoBitDistinctRefZ1) := by
  have hp_a0 : HasCommonEarlyProfile w2078TwoBitStep23Z0 :=
    checkCommonEarlyProfile_fast _ (by decide +kernel)
  have hp_a1 : HasCommonEarlyProfile w2078TwoBitStep23Z1 :=
    checkCommonEarlyProfile_fast _ (by decide +kernel)
  have hp_b0 : HasCommonEarlyProfile w2078TwoBitShift73Z0 :=
    checkCommonEarlyProfile_fast _ (by decide +kernel)
  have hp_b1 : HasCommonEarlyProfile w2078TwoBitShift73Z1 :=
    checkCommonEarlyProfile_fast _ (by decide +kernel)
  have hp_c0 : HasCommonEarlyProfile w2078TwoBitDistinctRefZ0 :=
    checkCommonEarlyProfile_fast _ (by decide +kernel)
  have hp_c1 : HasCommonEarlyProfile w2078TwoBitDistinctRefZ1 :=
    checkCommonEarlyProfile_fast _ (by decide +kernel)
  have ha :
      w2078TwoBitStep23Z1 = w2078TwoBitStep23Z0 + 2 ^ 8 + 2 ^ 13 ∧
      w2078TwoBitStep23Z0 % 3 = 2 ∧ w2078TwoBitStep23Z1 % 3 = 2 ∧
      (fastStateCount w2078TwoBitStep23Z0 (some 4) 133,
       fastStateCount w2078TwoBitStep23Z0 none 133,
       fastStateCount w2078TwoBitStep23Z0 (some 1) 133) =
        (fastStateCount w2078TwoBitStep23Z1 (some 4) 133,
         fastStateCount w2078TwoBitStep23Z1 none 133,
         fastStateCount w2078TwoBitStep23Z1 (some 1) 133) ∧
      fastStateCount w2078TwoBitStep23Z0 (some 6) 23 =
        fastStateCount w2078TwoBitStep23Z0 (some 4) 23 ∧
      fastStateCount w2078TwoBitStep23Z1 (some 6) 23 =
        fastStateCount w2078TwoBitStep23Z1 none 23 ∧
      fastStateCount w2078TwoBitStep23Z0 (some 7) 23 =
        fastStateCount w2078TwoBitStep23Z0 none 23 ∧
      fastStateCount w2078TwoBitStep23Z1 (some 7) 23 =
        fastStateCount w2078TwoBitStep23Z1 none 23 ∧
      fastFirstArrival w2078TwoBitStep23Z0 (some 6) 400 = some 308 ∧
      fastFirstArrival w2078TwoBitStep23Z1 (some 6) 400 = some 360 ∧
      (fastStateCount w2078TwoBitStep23Z0 none 361).1 = 1 ∧
      (fastStateCount w2078TwoBitStep23Z1 none 361).1 = 1 := by decide +kernel
  have hb :
      w2078TwoBitShift73Z1 = w2078TwoBitShift73Z0 + 2 ^ 8 + 2 ^ 13 ∧
      w2078TwoBitShift73Z0 % 3 = 2 ∧ w2078TwoBitShift73Z1 % 3 = 2 ∧
      (fastStateCount w2078TwoBitShift73Z0 (some 4) 133,
       fastStateCount w2078TwoBitShift73Z0 none 133,
       fastStateCount w2078TwoBitShift73Z0 (some 1) 133) =
        (fastStateCount w2078TwoBitShift73Z1 (some 4) 133,
         fastStateCount w2078TwoBitShift73Z1 none 133,
         fastStateCount w2078TwoBitShift73Z1 (some 1) 133) ∧
      fastFirstArrival w2078TwoBitShift73Z0 (some 6) 400 = some 365 ∧
      fastFirstArrival w2078TwoBitShift73Z1 (some 6) 400 = some 292 ∧
      (fastStateCount w2078TwoBitShift73Z0 none 293).1 = 1 ∧
      (fastStateCount w2078TwoBitShift73Z1 none 293).1 = 1 := by decide +kernel
  have hc :
      w2078TwoBitDistinctRefZ1 = w2078TwoBitDistinctRefZ0 + 2 ^ 8 + 2 ^ 13 ∧
      w2078TwoBitDistinctRefZ0 % 3 = 2 ∧ w2078TwoBitDistinctRefZ1 % 3 = 2 ∧
      (fastStateCount w2078TwoBitDistinctRefZ0 (some 4) 133,
       fastStateCount w2078TwoBitDistinctRefZ0 none 133,
       fastStateCount w2078TwoBitDistinctRefZ0 (some 1) 133) =
        (fastStateCount w2078TwoBitDistinctRefZ1 (some 4) 133,
         fastStateCount w2078TwoBitDistinctRefZ1 none 133,
         fastStateCount w2078TwoBitDistinctRefZ1 (some 1) 133) ∧
      fastFirstArrival w2078TwoBitDistinctRefZ0 (some 4) 400 = some 376 ∧
      fastFirstArrival w2078TwoBitDistinctRefZ0 none 400 = some 292 ∧
      fastFirstArrival w2078TwoBitDistinctRefZ0 (some 1) 400 = some 360 ∧
      fastFirstArrival w2078TwoBitDistinctRefZ0 (some 6) 400 = some 376 ∧
      fastFirstArrival w2078TwoBitDistinctRefZ1 (some 6) 400 = some 292 ∧
      (fastStateCount w2078TwoBitDistinctRefZ0 none 293).1 = 1 ∧
      (fastStateCount w2078TwoBitDistinctRefZ1 none 293).1 = 1 := by decide +kernel
  simp only [fastStateCount_eq] at ha hb hc
  have hra0 : Collatz.ReachesOne w2078TwoBitStep23Z0 := by
    apply T₁_reaches_one_imp_ReachesOne (n := 361)
    rw [← sibStateCount_none_fst]; exact ha.2.2.2.2.2.2.2.2.2.2.1
  have hra1 : Collatz.ReachesOne w2078TwoBitStep23Z1 := by
    apply T₁_reaches_one_imp_ReachesOne (n := 361)
    rw [← sibStateCount_none_fst]; exact ha.2.2.2.2.2.2.2.2.2.2.2
  have hrb0 : Collatz.ReachesOne w2078TwoBitShift73Z0 := by
    apply T₁_reaches_one_imp_ReachesOne (n := 293)
    rw [← sibStateCount_none_fst]; exact hb.2.2.2.2.2.2.1
  have hrb1 : Collatz.ReachesOne w2078TwoBitShift73Z1 := by
    apply T₁_reaches_one_imp_ReachesOne (n := 293)
    rw [← sibStateCount_none_fst]; exact hb.2.2.2.2.2.2.2
  have hrc0 : Collatz.ReachesOne w2078TwoBitDistinctRefZ0 := by
    apply T₁_reaches_one_imp_ReachesOne (n := 293)
    rw [← sibStateCount_none_fst]; exact hc.2.2.2.2.2.2.2.2.2.1
  have hrc1 : Collatz.ReachesOne w2078TwoBitDistinctRefZ1 := by
    apply T₁_reaches_one_imp_ReachesOne (n := 293)
    rw [← sibStateCount_none_fst]; exact hc.2.2.2.2.2.2.2.2.2.2
  have hv5 : padicValNat 3 (twoBitDivFactor 5) = 1 := by
    rw [padicValNat_three_twoBitDivFactor (by decide : 0 < 5)]
    have h0 : padicValNat 3 5 = 0 :=
      padicValNat.eq_zero_iff.mpr (Or.inr (Or.inr (by decide)))
    omega
  refine ⟨by decide, hv5, ?_, ?_, ?_⟩
  · exact ⟨ha.1, ⟨by decide, Or.inl ha.1⟩, ha.2.1, ha.2.2.1, hp_a0, hp_a1,
      ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1,
      fastFirstArrival_sound ha.2.2.2.2.2.2.2.2.1,
      fastFirstArrival_sound ha.2.2.2.2.2.2.2.2.2.1, hra0, hra1⟩
  · exact ⟨hb.1, ⟨by decide, Or.inl hb.1⟩, hb.2.1, hb.2.2.1, hp_b0, hp_b1,
      hb.2.2.2.1, fastFirstArrival_sound hb.2.2.2.2.1,
      fastFirstArrival_sound hb.2.2.2.2.2.1, hrb0, hrb1⟩
  · exact ⟨hc.1, ⟨by decide, Or.inl hc.1⟩, hc.2.1, hc.2.2.1, hp_c0, hp_c1,
      hc.2.2.2.1, fastFirstArrival_sound hc.2.2.2.2.1,
      fastFirstArrival_sound hc.2.2.2.2.2.1,
      fastFirstArrival_sound hc.2.2.2.2.2.2.1,
      fastFirstArrival_sound hc.2.2.2.2.2.2.2.1,
      fastFirstArrival_sound hc.2.2.2.2.2.2.2.2.1, hrc0, hrc1⟩

/-! ## Section 3: Combinatorial Two-Cut Landmark Assignment Family (`R = (k + 1)^2`, `W2071` §2) -/

/-- The three ordered protected landmarks `lower < main < upper` (`Fin 3`). -/
abbrev lowerLandmark : Fin 3 := 0
abbrev mainLandmark : Fin 3 := 1
abbrev upperLandmark : Fin 3 := 2

/-- An assignment `f : Fin (2 * k) → Fin 3` of `k` ordered lower-side auxiliary groups (`0..k-1`)
and `k` ordered upper-side auxiliary groups (`k..2k-1`) is admissible (`W2071` §2) if:
1. every lower-side group goes to `{lower, main}` (`(f i).val ≤ 1`);
2. every upper-side group goes to `{main, upper}` (`1 ≤ (f i).val`);
3. `f` is nondecreasing (`Monotone f`) in rank order. -/
def IsAdmissibleLandmarkAssignment (k : ℕ) (f : Fin (2 * k) → Fin 3) : Prop :=
  (∀ i : Fin (2 * k), i.1 < k → (f i).1 ≤ 1) ∧
  (∀ i : Fin (2 * k), k ≤ i.1 → 1 ≤ (f i).1) ∧
  Monotone f

instance instDecidableIsAdmissibleLandmarkAssignment (k : ℕ) (f : Fin (2 * k) → Fin 3) :
    Decidable (IsAdmissibleLandmarkAssignment k f) := by
  unfold IsAdmissibleLandmarkAssignment Monotone
  infer_instance

/-- The two-cut landmark assignment parameterized by `cuts = (cLow, cUp) ∈ Fin (k+1) × Fin (k+1)`:
- on `0 .. k-1`, the initial segment `0 .. cLow-1` goes to `lower` (`0`) and `cLow .. k-1` to `main` (`1`);
- on `k .. 2k-1`, `k .. k+cUp-1` goes to `main` (`1`) and the final segment `k+cUp .. 2k-1` to `upper` (`2`). -/
def twoCutAssignment (k : ℕ) (cuts : Fin (k + 1) × Fin (k + 1)) (i : Fin (2 * k)) : Fin 3 :=
  if i.1 < k then
    if i.1 < cuts.1.1 then lowerLandmark else mainLandmark
  else
    if i.1 < k + cuts.2.1 then mainLandmark else upperLandmark

/-- Every `twoCutAssignment` is monotone (order-preserving). -/
theorem twoCutAssignment_monotone (k : ℕ) (cuts : Fin (k + 1) × Fin (k + 1)) :
    Monotone (twoCutAssignment k cuts) := by
  intro i j hij
  have hij_val : i.1 ≤ j.1 := hij
  change (twoCutAssignment k cuts i).1 ≤ (twoCutAssignment k cuts j).1
  unfold twoCutAssignment
  split_ifs <;> simp [lowerLandmark, mainLandmark, upperLandmark] <;> omega

/-- Every `twoCutAssignment` satisfies `IsAdmissibleLandmarkAssignment`. -/
theorem twoCutAssignment_isAdmissible (k : ℕ) (cuts : Fin (k + 1) × Fin (k + 1)) :
    IsAdmissibleLandmarkAssignment k (twoCutAssignment k cuts) := by
  refine ⟨?_, ?_, twoCutAssignment_monotone k cuts⟩
  · intro i hi
    unfold twoCutAssignment
    rw [if_pos hi]
    split_ifs <;> decide
  · intro i hi
    unfold twoCutAssignment
    rw [if_neg (by omega)]
    split_ifs <;> decide

private def finPrefixFinset {k : ℕ} (c : ℕ) (hc : c ≤ k) : Finset (Fin k) :=
  (Finset.range c).attach.map
    ⟨fun ⟨x, hx⟩ => ⟨x, Nat.lt_of_lt_of_le (Finset.mem_range.mp hx) hc⟩, by
      intro ⟨x, _⟩ ⟨y, _⟩ h
      simp only [Fin.mk.injEq] at h
      ext
      exact h⟩

private lemma finPrefixFinset_eq_filter {k c : ℕ} (hc : c ≤ k) :
    finPrefixFinset c hc = (Finset.univ : Finset (Fin k)).filter (fun i : Fin k => i.1 < c) := by
  ext ⟨x, hx⟩
  simp only [finPrefixFinset, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_range, Finset.mem_filter, Finset.mem_univ, Fin.ext_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro hxc
    exact ⟨x, hxc, rfl⟩

private lemma card_filter_fin_lt {k c : ℕ} (hc : c ≤ k) :
    ((Finset.univ : Finset (Fin k)).filter (fun i : Fin k => i.1 < c)).card = c := by
  rw [← finPrefixFinset_eq_filter hc]
  simp [finPrefixFinset]

private lemma downwardClosed_fin_iff_lt_card {k : ℕ} (P : Fin k → Prop) [DecidablePred P]
    (hdown : ∀ a b : Fin k, a ≤ b → P b → P a) (a : Fin k) :
    P a ↔ a.1 < ((Finset.univ : Finset (Fin k)).filter P).card := by
  constructor
  · intro hPa
    have hsub :
        (Finset.univ : Finset (Fin k)).filter (fun b : Fin k => b.1 < a.1 + 1) ⊆
          (Finset.univ : Finset (Fin k)).filter P := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact hdown b a (by omega) hPa
    have hcard := Finset.card_le_card hsub
    rw [card_filter_fin_lt (by omega : a.1 + 1 ≤ k)] at hcard
    omega
  · intro hlt
    by_contra hnot
    have hsub :
        (Finset.univ : Finset (Fin k)).filter P ⊆
          (Finset.univ : Finset (Fin k)).filter (fun b : Fin k => b.1 < a.1) := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      by_contra hge
      exact hnot (hdown a b (by omega) hb)
    have hcard := Finset.card_le_card hsub
    rw [card_filter_fin_lt (Nat.le_of_lt a.2)] at hcard
    omega

/-- Cut-recovery map extracting `(cLow, cUp)` from an assignment `f : Fin (2 * k) → Fin 3`. -/
def recoverLandmarkCuts (k : ℕ) (f : Fin (2 * k) → Fin 3) : Fin (k + 1) × Fin (k + 1) :=
  let sLow := (Finset.univ : Finset (Fin k)).filter
    (fun a : Fin k => f ⟨a.1, by omega⟩ = lowerLandmark)
  let sUp := (Finset.univ : Finset (Fin k)).filter
    (fun a : Fin k => f ⟨k + a.1, by omega⟩ = mainLandmark)
  (⟨sLow.card, Nat.lt_succ_of_le (le_trans (Finset.card_le_univ sLow) (by simp))⟩,
   ⟨sUp.card, Nat.lt_succ_of_le (le_trans (Finset.card_le_univ sUp) (by simp))⟩)

theorem recoverLandmarkCuts_twoCutAssignment (k : ℕ) (cuts : Fin (k + 1) × Fin (k + 1)) :
    recoverLandmarkCuts k (twoCutAssignment k cuts) = cuts := by
  rcases cuts with ⟨cLow, cUp⟩
  ext
  · dsimp [recoverLandmarkCuts]
    have hfilt :
        ((Finset.univ : Finset (Fin k)).filter
          (fun a : Fin k => twoCutAssignment k (cLow, cUp) ⟨a.1, by omega⟩ = lowerLandmark)) =
        ((Finset.univ : Finset (Fin k)).filter (fun a : Fin k => a.1 < cLow.1)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, twoCutAssignment, a.2, ↓reduceIte]
      split_ifs with hlt
      · simp [hlt]
      · simp [hlt, mainLandmark, lowerLandmark]
    rw [hfilt, card_filter_fin_lt (Nat.le_of_lt_succ cLow.2)]
  · dsimp [recoverLandmarkCuts]
    have hfilt :
        ((Finset.univ : Finset (Fin k)).filter
          (fun a : Fin k => twoCutAssignment k (cLow, cUp) ⟨k + a.1, by omega⟩ = mainLandmark)) =
        ((Finset.univ : Finset (Fin k)).filter (fun a : Fin k => a.1 < cUp.1)) := by
      ext a
      have hnot : ¬ (k + a.1 < k) := by omega
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, twoCutAssignment, hnot, ↓reduceIte]
      split_ifs with hlt
      · have ha : a.1 < cUp.1 := by omega
        simp [ha]
      · have ha : ¬ (a.1 < cUp.1) := by omega
        simp [ha, mainLandmark, upperLandmark]
    rw [hfilt, card_filter_fin_lt (Nat.le_of_lt_succ cUp.2)]

theorem twoCutAssignment_recoverLandmarkCuts {k : ℕ} {f : Fin (2 * k) → Fin 3}
    (hf : IsAdmissibleLandmarkAssignment k f) :
    twoCutAssignment k (recoverLandmarkCuts k f) = f := by
  rcases hf with ⟨hlow, hup, hmono⟩
  funext i
  by_cases hik : i.1 < k
  · let a : Fin k := ⟨i.1, hik⟩
    have ha_eq : (⟨a.1, by omega⟩ : Fin (2 * k)) = i := by ext; rfl
    have hdown : ∀ x y : Fin k, x ≤ y →
        f ⟨y.1, by omega⟩ = lowerLandmark → f ⟨x.1, by omega⟩ = lowerLandmark := by
      intro x y hxy hy
      have hle : (f ⟨x.1, by omega⟩).1 ≤ (f ⟨y.1, by omega⟩).1 :=
        hmono (show (⟨x.1, _⟩ : Fin (2 * k)) ≤ ⟨y.1, _⟩ from hxy)
      rw [hy] at hle
      change (f ⟨x.1, _⟩).1 ≤ 0 at hle
      ext
      change (f ⟨x.1, _⟩).1 = 0
      omega
    have hiff := downwardClosed_fin_iff_lt_card
      (fun x : Fin k => f ⟨x.1, by omega⟩ = lowerLandmark) hdown a
    have hcLow : (recoverLandmarkCuts k f).1.1 =
        ((Finset.univ : Finset (Fin k)).filter
          (fun x : Fin k => f ⟨x.1, by omega⟩ = lowerLandmark)).card := rfl
    unfold twoCutAssignment
    rw [if_pos hik]
    by_cases hlt : i.1 < (recoverLandmarkCuts k f).1.1
    · rw [if_pos hlt]
      have ha_lt : a.1 < ((Finset.univ : Finset (Fin k)).filter
          (fun x : Fin k => f ⟨x.1, by omega⟩ = lowerLandmark)).card := by
        dsimp [a]; omega
      have h0 : f ⟨a.1, by omega⟩ = lowerLandmark := hiff.mpr ha_lt
      rw [ha_eq] at h0
      exact h0.symm
    · rw [if_neg hlt]
      have ha_not : ¬ (a.1 < ((Finset.univ : Finset (Fin k)).filter
          (fun x : Fin k => f ⟨x.1, by omega⟩ = lowerLandmark)).card) := by
        dsimp [a]; omega
      have hnot0 : f ⟨a.1, by omega⟩ ≠ lowerLandmark := fun h0 => ha_not (hiff.mp h0)
      rw [ha_eq] at hnot0
      have hle1 : (f i).1 ≤ 1 := hlow i hik
      have hne0 : (f i).1 ≠ 0 := fun h0 => hnot0 (by ext; exact h0)
      ext
      change 1 = (f i).1
      omega
  · let a : Fin k := ⟨i.1 - k, by omega⟩
    have ha_eq : (⟨k + a.1, by omega⟩ : Fin (2 * k)) = i := by
      ext
      dsimp [a]
      omega
    have hdown : ∀ x y : Fin k, x ≤ y →
        f ⟨k + y.1, by omega⟩ = mainLandmark → f ⟨k + x.1, by omega⟩ = mainLandmark := by
      intro x y hxy hy
      have hxy' : (⟨k + x.1, by omega⟩ : Fin (2 * k)) ≤ ⟨k + y.1, by omega⟩ := by
        change k + x.1 ≤ k + y.1
        have : x.1 ≤ y.1 := hxy
        omega
      have hle : (f ⟨k + x.1, by omega⟩).1 ≤ (f ⟨k + y.1, by omega⟩).1 := hmono hxy'
      have hge : 1 ≤ (f ⟨k + x.1, by omega⟩).1 := hup ⟨k + x.1, by omega⟩ (by simp)
      rw [hy] at hle
      change (f ⟨k + x.1, _⟩).1 ≤ 1 at hle
      ext
      change (f ⟨k + x.1, _⟩).1 = 1
      omega
    have hiff := downwardClosed_fin_iff_lt_card
      (fun x : Fin k => f ⟨k + x.1, by omega⟩ = mainLandmark) hdown a
    have hcUp : (recoverLandmarkCuts k f).2.1 =
        ((Finset.univ : Finset (Fin k)).filter
          (fun x : Fin k => f ⟨k + x.1, by omega⟩ = mainLandmark)).card := rfl
    unfold twoCutAssignment
    rw [if_neg hik]
    by_cases hlt : i.1 < k + (recoverLandmarkCuts k f).2.1
    · rw [if_pos hlt]
      have ha_lt : a.1 < ((Finset.univ : Finset (Fin k)).filter
          (fun x : Fin k => f ⟨k + x.1, by omega⟩ = mainLandmark)).card := by
        dsimp [a]; omega
      have h1 : f ⟨k + a.1, by omega⟩ = mainLandmark := hiff.mpr ha_lt
      rw [ha_eq] at h1
      exact h1.symm
    · rw [if_neg hlt]
      have ha_not : ¬ (a.1 < ((Finset.univ : Finset (Fin k)).filter
          (fun x : Fin k => f ⟨k + x.1, by omega⟩ = mainLandmark)).card) := by
        dsimp [a]; omega
      have hnot1 : f ⟨k + a.1, by omega⟩ ≠ mainLandmark := fun h1 => ha_not (hiff.mp h1)
      rw [ha_eq] at hnot1
      have hge1 : 1 ≤ (f i).1 := hup i (by omega)
      have hne1 : (f i).1 ≠ 1 := fun h1 => hnot1 (by ext; exact h1)
      have hfi2 : (f i).1 < 3 := (f i).2
      ext
      change 2 = (f i).1
      omega

/-- **Explicit Two-Cut Bijection (`W2071` §2)**:
The subtype of admissible monotone landmark assignments on `2k` ordered auxiliary groups is in
explicit equivalence with `Fin (k + 1) × Fin (k + 1)`. -/
def admissibleLandmarkAssignmentEquiv (k : ℕ) :
    {f : Fin (2 * k) → Fin 3 // IsAdmissibleLandmarkAssignment k f} ≃
      Fin (k + 1) × Fin (k + 1) where
  toFun f := recoverLandmarkCuts k f.1
  invFun cuts := ⟨twoCutAssignment k cuts, twoCutAssignment_isAdmissible k cuts⟩
  left_inv f := by
    ext1
    exact twoCutAssignment_recoverLandmarkCuts f.2
  right_inv cuts := recoverLandmarkCuts_twoCutAssignment k cuts

/-- **Exact `(k + 1)^2` Cut-Family Cardinality (`W2071` §2)**:
There are exactly `R = (k + 1)^2` admissible monotone landmark assignments over `k` lower-side
and `k` upper-side ordered auxiliary groups. -/
theorem card_admissibleLandmarkAssignments (k : ℕ) :
    ((Finset.univ : Finset (Fin (2 * k) → Fin 3)).filter
      (IsAdmissibleLandmarkAssignment k)).card = (k + 1) ^ 2 := by
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr (admissibleLandmarkAssignmentEquiv k)]
  simp [sq]

/-- Full `(2k + 3)`-arm chain assignment inserting the three fixed landmarks at positions
`0` (`lower`), `k + 1` (`main`), and `2k + 2` (`upper`). -/
def extendWithLandmarks (k : ℕ) (f : Fin (2 * k) → Fin 3) (p : Fin (2 * k + 3)) : Fin 3 :=
  if h0 : p.1 = 0 then
    lowerLandmark
  else if h1 : p.1 ≤ k then
    f ⟨p.1 - 1, by omega⟩
  else if h2 : p.1 = k + 1 then
    mainLandmark
  else if h3 : p.1 ≤ 2 * k + 1 then
    f ⟨p.1 - 2, by omega⟩
  else
    upperLandmark

/-- **Full Chain Order-Preservation (`W2071` §2)**:
Extending any admissible assignment `f` by the three fixed landmarks `lower < main < upper`
produces a nondecreasing assignment across the entire `(2k + 3)`-element rank-ordered chain. -/
theorem extendWithLandmarks_monotone {k : ℕ} {f : Fin (2 * k) → Fin 3}
    (hf : IsAdmissibleLandmarkAssignment k f) :
    Monotone (extendWithLandmarks k f) := by
  rcases hf with ⟨hlow, hup, hmono⟩
  intro p q hpq
  have hpq_val : p.1 ≤ q.1 := hpq
  change (extendWithLandmarks k f p).1 ≤ (extendWithLandmarks k f q).1
  unfold extendWithLandmarks
  split_ifs with hp0 hp1 hp2 hp3 hq0 hq1 hq2 hq3
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · omega
  · exact hmono (show (⟨p.1 - 1, _⟩ : Fin (2 * k)) ≤ ⟨q.1 - 1, _⟩ by
      change p.1 - 1 ≤ q.1 - 1; omega)
  · exact hlow ⟨p.1 - 1, by omega⟩ (by simp; omega)
  · exact le_trans (hlow ⟨p.1 - 1, by omega⟩ (by simp; omega))
      (hup ⟨q.1 - 2, by omega⟩ (by simp; omega))
  · have := (f ⟨p.1 - 1, by omega⟩).2
    change (f ⟨p.1 - 1, _⟩).1 ≤ 2
    omega
  · omega
  · omega
  · exact le_rfl
  · exact hup ⟨q.1 - 2, by omega⟩ (by simp; omega)
  · decide
  · omega
  · omega
  · omega
  · exact hmono (show (⟨p.1 - 2, _⟩ : Fin (2 * k)) ≤ ⟨q.1 - 2, _⟩ by
      change p.1 - 2 ≤ q.1 - 2; omega)
  · have := (f ⟨p.1 - 2, by omega⟩).2
    change (f ⟨p.1 - 2, _⟩).1 ≤ 2
    omega
  · omega
  · omega
  · omega
  · omega
  · exact le_rfl

/-! ## Section 4: Observational Indistinguishability and Predictor `L¹` Lower Bound (`W2071` §6) -/

/-- Ordered triple of `(state, oddCount)` pairs for the three protected landmarks
`(some iLow, none, some iUp)` at time `s`. -/
def threeLandmarkSnapshot (iLow iUp s z : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) :=
  (sibStateCount z (some iLow) s, sibStateCount z none s, sibStateCount z (some iUp) s)

/-- **Three-Landmark Infinite Future Determination (`W2071` §2)**:
If `iLow ≤ S`, `iUp ≤ S`, and two starting integers `z₀, z₁` have identical ordered three-landmark
`(state, oddCount)` snapshots at step `S`, then their three-landmark snapshots coincide at every
subsequent step `S + k` (`∀ k : ℕ`). -/
theorem threeLandmarkFuture_eq_of_snapshot_eq
    {iLow iUp S z₀ z₁ : ℕ} (hLow : iLow ≤ S) (hUp : iUp ≤ S)
    (hsnap : threeLandmarkSnapshot iLow iUp S z₀ = threeLandmarkSnapshot iLow iUp S z₁) :
    ∀ k : ℕ,
      threeLandmarkSnapshot iLow iUp (S + k) z₀ =
        threeLandmarkSnapshot iLow iUp (S + k) z₁ := by
  have h1 : sibStateCount z₀ (some iLow) S = sibStateCount z₁ (some iLow) S :=
    congrArg Prod.fst hsnap
  have h2 : sibStateCount z₀ none S = sibStateCount z₁ none S :=
    congrArg (fun x => x.2.1) hsnap
  have h3 : sibStateCount z₀ (some iUp) S = sibStateCount z₁ (some iUp) S :=
    congrArg (fun x => x.2.2) hsnap
  intro k
  unfold threeLandmarkSnapshot
  have hL_low : LaunchCompletedBy (some iLow) S := hLow
  have hL_main : LaunchCompletedBy none S := trivial
  have hL_up : LaunchCompletedBy (some iUp) S := hUp
  rw [sibStateCount_eq_of_merge hL_low hL_low h1 k,
    sibStateCount_eq_of_merge hL_main hL_main h2 k,
    sibStateCount_eq_of_merge hL_up hL_up h3 k]

/-- Common observable data permitted to a predictor in `W2071` §§2, 6:
low `t` starting bits, starting bits from `highBit` (`L + 2b`) upwards, residue modulo `3^b`,
departure words through step `t` on a finite family of early arms, and the entire infinite future
`(state, oddCount)` trajectory of the three landmarks from step `S` (`L + h`) onwards. -/
structure W2071ObservableData where
  lowBits : ℕ
  highQuotient : ℕ
  modThreePow : ℕ
  earlyWords : List (List ℕ)
  landmarkFuture : ℕ → (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)

/-- Extract the full `W2071ObservableData` of a start `z`. -/
def observeW2071 (t highBit b iLow iUp S : ℕ) (arms : List (Option ℕ)) (z : ℕ) :
    W2071ObservableData where
  lowBits := z % 2 ^ t
  highQuotient := z / 2 ^ highBit
  modThreePow := z % 3 ^ b
  earlyWords := arms.map (fun L => sibDepartureWord z L t)
  landmarkFuture := fun k => threeLandmarkSnapshot iLow iUp (S + k) z

/-- **Finite-to-Infinite Observational Equivalence (`W2071` §2)**:
Agreement on the finite prefix/high-bit/mod-`3^b`/early-word data together with the finite step-`S`
three-landmark snapshot (`iLow, iUp ≤ S`) implies equality of the full infinite-horizon
`observeW2071` structure. -/
theorem observeW2071_eq_of_snapshot_eq
    {t highBit b iLow iUp S : ℕ} {arms : List (Option ℕ)} {z₀ z₁ : ℕ}
    (hLow : iLow ≤ S) (hUp : iUp ≤ S)
    (hlowBits : z₀ % 2 ^ t = z₁ % 2 ^ t)
    (hhigh : z₀ / 2 ^ highBit = z₁ / 2 ^ highBit)
    (hmod : z₀ % 3 ^ b = z₁ % 3 ^ b)
    (hwords : arms.map (fun L => sibDepartureWord z₀ L t) =
              arms.map (fun L => sibDepartureWord z₁ L t))
    (hsnap : threeLandmarkSnapshot iLow iUp S z₀ = threeLandmarkSnapshot iLow iUp S z₁) :
    observeW2071 t highBit b iLow iUp S arms z₀ =
      observeW2071 t highBit b iLow iUp S arms z₁ := by
  have hfut :
      (fun k => threeLandmarkSnapshot iLow iUp (S + k) z₀) =
        (fun k => threeLandmarkSnapshot iLow iUp (S + k) z₁) := by
    funext k
    exact threeLandmarkFuture_eq_of_snapshot_eq hLow hUp hsnap k
  unfold observeW2071
  simp only [hlowBits, hhigh, hmod, hwords, hfut]

/-- Concrete instantiation on `W2071` §1's quadruple (`t = 8, highBit = 23, b = 1, iLow = 4,
iUp = 1, S = 133`): all four starts share identical infinite-horizon `observeW2071` data. -/
theorem w2071_quadruple_same_observableData :
    observeW2071 8 23 1 4 1 133 fiveTrackedLaunches w2071Z00 =
      observeW2071 8 23 1 4 1 133 fiveTrackedLaunches w2071Z01 ∧
    observeW2071 8 23 1 4 1 133 fiveTrackedLaunches w2071Z00 =
      observeW2071 8 23 1 4 1 133 fiveTrackedLaunches w2071Z10 ∧
    observeW2071 8 23 1 4 1 133 fiveTrackedLaunches w2071Z00 =
      observeW2071 8 23 1 4 1 133 fiveTrackedLaunches w2071Z11 := by
  have hcert := w2071_quadruple_certificate.2.2.2.2.1
  have h00 := hcert w2071Z00 (by simp)
  have h01 := hcert w2071Z01 (by simp)
  have h10 := hcert w2071Z10 (by simp)
  have h11 := hcert w2071Z11 (by simp)
  have hpow8 : (2 ^ 8 : ℕ) = 256 := by decide
  have hpow3 : (3 ^ 1 : ℕ) = 3 := by decide
  refine ⟨?_, ?_, ?_⟩
  · apply observeW2071_eq_of_snapshot_eq (by decide) (by decide)
    · rw [hpow8, h00.2.1.1, h01.2.1.1]
    · rw [h00.2.1.2.1, h01.2.1.2.1]
    · rw [hpow3, h00.1, h01.1]
    · rw [h00.2.1.2.2.1, h01.2.1.2.2.1]
    · unfold threeLandmarkSnapshot; rw [h00.2.2.1, h01.2.2.1]
  · apply observeW2071_eq_of_snapshot_eq (by decide) (by decide)
    · rw [hpow8, h00.2.1.1, h10.2.1.1]
    · rw [h00.2.1.2.1, h10.2.1.2.1]
    · rw [hpow3, h00.1, h10.1]
    · rw [h00.2.1.2.2.1, h10.2.1.2.2.1]
    · unfold threeLandmarkSnapshot; rw [h00.2.2.1, h10.2.2.1]
  · apply observeW2071_eq_of_snapshot_eq (by decide) (by decide)
    · rw [hpow8, h00.2.1.1, h11.2.1.1]
    · rw [h00.2.1.2.1, h11.2.1.2.1]
    · rw [hpow3, h00.1, h11.1]
    · rw [h00.2.1.2.2.1, h11.2.1.2.2.1]
    · unfold threeLandmarkSnapshot; rw [h00.2.2.1, h11.2.2.1]

/-- **Pointwise Predictor `L¹` Lower Bound (`W2071` §6)**:
If two starts `Z₀, Z₁` produce identical observations `Obs Z₀ = Obs Z₁`, while at date `i` the
replacement-word disagreement fraction satisfies `p Z₀ i ≤ η / 4` (main-joined) and
`p Z₁ i ≥ η / 2` (outer-joined), then every predictor `π` factoring through `Obs` incurs combined
absolute error at least `η / 4` at date `i`. -/
theorem predictor_pointwise_L1_lower_bound
    {α β : Type*} (Obs : α → β) (p : α → ℕ → ℝ) (π : β → ℕ → ℝ)
    {Z₀ Z₁ : α} {i : ℕ} {η : ℝ}
    (hObs : Obs Z₀ = Obs Z₁)
    (hp₀ : p Z₀ i ≤ η / 4)
    (hp₁ : η / 2 ≤ p Z₁ i) :
    η / 4 ≤ |π (Obs Z₀) i - p Z₀ i| + |π (Obs Z₁) i - p Z₁ i| := by
  rw [hObs]
  have h1 : π (Obs Z₁) i - p Z₀ i ≤ |π (Obs Z₁) i - p Z₀ i| :=
    le_abs_self (π (Obs Z₁) i - p Z₀ i)
  have h2 : -(π (Obs Z₁) i - p Z₁ i) ≤ |π (Obs Z₁) i - p Z₁ i| :=
    neg_le_abs (π (Obs Z₁) i - p Z₁ i)
  linarith

/-- **Summed Predictor `L¹` Lower Bound over a Finite Date Range (`W2071` §6)**:
If `D ⊆ S` is a set of dates at which `p Z₀ i ≤ η / 4` and `p Z₁ i ≥ η / 2` while
`Obs Z₀ = Obs Z₁`, then the combined `L¹` prediction error summed over `S` is at least
`(η / 4) · #D`. -/
theorem predictor_sum_L1_lower_bound
    {α β : Type*} (Obs : α → β) (p : α → ℕ → ℝ) (π : β → ℕ → ℝ)
    {Z₀ Z₁ : α} {S D : Finset ℕ} {η : ℝ}
    (hDS : D ⊆ S) (hObs : Obs Z₀ = Obs Z₁)
    (hgap : ∀ i ∈ D, p Z₀ i ≤ η / 4 ∧ η / 2 ≤ p Z₁ i) :
    (η / 4) * (D.card : ℝ) ≤
      (∑ i ∈ S, |π (Obs Z₀) i - p Z₀ i|) + (∑ i ∈ S, |π (Obs Z₁) i - p Z₁ i|) := by
  rw [← Finset.sum_add_distrib]
  have hsub :
      ∑ i ∈ D, (|π (Obs Z₀) i - p Z₀ i| + |π (Obs Z₁) i - p Z₁ i|) ≤
        ∑ i ∈ S, (|π (Obs Z₀) i - p Z₀ i| + |π (Obs Z₁) i - p Z₁ i|) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hDS
    intro i _ _
    positivity
  have hlow :
      (η / 4) * (D.card : ℝ) ≤
        ∑ i ∈ D, (|π (Obs Z₀) i - p Z₀ i| + |π (Obs Z₁) i - p Z₁ i|) := by
    calc
      (η / 4) * (D.card : ℝ) = ∑ _i ∈ D, (η / 4) := by
        simp [mul_comm]
      _ ≤ ∑ i ∈ D, (|π (Obs Z₀) i - p Z₀ i| + |π (Obs Z₁) i - p Z₁ i|) := by
        apply Finset.sum_le_sum
        intro i hi
        exact predictor_pointwise_L1_lower_bound Obs p π hObs (hgap i hi).1 (hgap i hi).2
  exact le_trans hlow hsub

/-- **Date-Averaged Predictor `L¹` Lower Bound (`W2071` §6)**:
Averaging over `M > 0` dates `Finset.range M` containing a switched subset `D ⊆ Finset.range M`
with `p Z₀ i ≤ η / 4` and `p Z₁ i ≥ η / 2` forces combined date-averaged `L¹` error
at least `(η / 4) · (#D / M)`. -/
theorem predictor_dateAveraged_L1_lower_bound
    {α β : Type*} (Obs : α → β) (p : α → ℕ → ℝ) (π : β → ℕ → ℝ)
    {Z₀ Z₁ : α} {M : ℕ} {D : Finset ℕ} {η : ℝ}
    (hM : 0 < M) (hDM : D ⊆ Finset.range M)
    (hObs : Obs Z₀ = Obs Z₁)
    (hgap : ∀ i ∈ D, p Z₀ i ≤ η / 4 ∧ η / 2 ≤ p Z₁ i) :
    (η / 4) * ((D.card : ℝ) / (M : ℝ)) ≤
      ((∑ i ∈ Finset.range M, |π (Obs Z₀) i - p Z₀ i|) +
       (∑ i ∈ Finset.range M, |π (Obs Z₁) i - p Z₁ i|)) / (M : ℝ) := by
  have hM_real : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hsum := predictor_sum_L1_lower_bound Obs p π hDM hObs hgap
  calc
    (η / 4) * ((D.card : ℝ) / (M : ℝ)) = ((η / 4) * (D.card : ℝ)) / (M : ℝ) := by ring
    _ ≤ ((∑ i ∈ Finset.range M, |π (Obs Z₀) i - p Z₀ i|) +
         (∑ i ∈ Finset.range M, |π (Obs Z₁) i - p Z₁ i|)) / (M : ℝ) :=
      div_le_div_of_nonneg_right hsum (le_of_lt hM_real)

/-- Single-member corollary: at least one of `Z₀` or `Z₁` incurs date-averaged `L¹` prediction
error at least `(η / 8) · (#D / M)`. -/
theorem predictor_singleMember_dateAveraged_L1_lower_bound
    {α β : Type*} (Obs : α → β) (p : α → ℕ → ℝ) (π : β → ℕ → ℝ)
    {Z₀ Z₁ : α} {M : ℕ} {D : Finset ℕ} {η : ℝ}
    (hM : 0 < M) (hDM : D ⊆ Finset.range M)
    (hObs : Obs Z₀ = Obs Z₁)
    (hgap : ∀ i ∈ D, p Z₀ i ≤ η / 4 ∧ η / 2 ≤ p Z₁ i) :
    (η / 8) * ((D.card : ℝ) / (M : ℝ)) ≤
        (∑ i ∈ Finset.range M, |π (Obs Z₀) i - p Z₀ i|) / (M : ℝ) ∨
      (η / 8) * ((D.card : ℝ) / (M : ℝ)) ≤
        (∑ i ∈ Finset.range M, |π (Obs Z₁) i - p Z₁ i|) / (M : ℝ) := by
  have hcomb := predictor_dateAveraged_L1_lower_bound Obs p π hM hDM hObs hgap
  rw [add_div] at hcomb
  rcases le_or_gt ((η / 8) * ((D.card : ℝ) / (M : ℝ)))
      ((∑ i ∈ Finset.range M, |π (Obs Z₀) i - p Z₀ i|) / (M : ℝ)) with h0 | h0
  · exact Or.inl h0
  · right
    linarith

/-- **End-to-End Three-Reference Predictor Lower Bound (`W2071` §§2, 6)**:
If two Collatz starts `z₀, z₁ : ℕ` match on low `t` bits, high bits above `highBit`, residue
modulo `3^b`, early departure words through `t`, and the finite step-`S` (`S = L + h`) ordered
triple of three-landmark `(state, oddCount)` pairs (`iLow, iUp ≤ S`), then **every** predictor
`π : W2071ObservableData → ℕ → ℝ` (even one conditioning on the entire infinite future
trajectories of all three landmarks from `S` onwards!) incurs combined date-averaged `L¹` error
at least `(η / 4) · (#D / M)` across any switched date set `D ⊆ Finset.range M`. -/
theorem w2071_threeReference_predictor_dateAveraged_lower_bound
    {t highBit b iLow iUp S M : ℕ} {arms : List (Option ℕ)}
    {z₀ z₁ : ℕ} {D : Finset ℕ} {η : ℝ}
    (p : ℕ → ℕ → ℝ) (π : W2071ObservableData → ℕ → ℝ)
    (hLow : iLow ≤ S) (hUp : iUp ≤ S)
    (hM : 0 < M) (hDM : D ⊆ Finset.range M)
    (hlowBits : z₀ % 2 ^ t = z₁ % 2 ^ t)
    (hhigh : z₀ / 2 ^ highBit = z₁ / 2 ^ highBit)
    (hmod : z₀ % 3 ^ b = z₁ % 3 ^ b)
    (hwords : arms.map (fun L => sibDepartureWord z₀ L t) =
              arms.map (fun L => sibDepartureWord z₁ L t))
    (hsnap : threeLandmarkSnapshot iLow iUp S z₀ = threeLandmarkSnapshot iLow iUp S z₁)
    (hgap : ∀ i ∈ D, p z₀ i ≤ η / 4 ∧ η / 2 ≤ p z₁ i) :
    (η / 4) * ((D.card : ℝ) / (M : ℝ)) ≤
      ((∑ i ∈ Finset.range M,
          |π (observeW2071 t highBit b iLow iUp S arms z₀) i - p z₀ i|) +
       (∑ i ∈ Finset.range M,
          |π (observeW2071 t highBit b iLow iUp S arms z₁) i - p z₁ i|)) / (M : ℝ) := by
  have hObs :=
    observeW2071_eq_of_snapshot_eq (arms := arms) hLow hUp hlowBits hhigh hmod hwords hsnap
  exact predictor_dateAveraged_L1_lower_bound
    (observeW2071 t highBit b iLow iUp S arms) p π hM hDM hObs hgap

end Collatz.ThreeReferenceBitRedirect
