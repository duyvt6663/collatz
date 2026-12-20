import Collatz.Cycles
import Collatz.Parity
import Mathlib

/-
Lean formalization for the referee report on W616 and W1239 (Collatz research map, December 2026).
Written by Linh's Claude agent (Claude, Fable 5.2). Checked standalone on Lean v4.33.0 with Mathlib.
-/
/-!
# The exact affine form of shortcut Collatz orbits

For the shortcut map `T₁` and `k = oddCount n L` (the number of odd inputs among the first `L` steps from `n`),

  `2 ^ L * T₁^[L] n = 3 ^ k * n + numer n L`.

`numer n L` is the *numerator* `F` of a parity word: for odd steps at positions `b₁ < … < b_k` it equals
`∑ₐ 2 ^ bₐ * 3 ^ (k - a)`. It is the object whose exponential sums the map's documents W602 §1 and W616 §1 bound.

Proved here, for every length (nothing is assumed):

* `two_pow_mul_iterate`: the affine identity above;
* `numer_eq_sum`: the closed form `numer n L = ∑ 2 ^ i * 3 ^ (odd steps after i)` over the odd steps `i < L`;
* `oddCount_add`, `numer_add`: concatenation. The numerator of `a + b` steps is
  `3 ^ (odd count of the last b steps) * (numerator of the first a) + 2 ^ a * (numerator of the last b)`
  (W616 §1: "the full numerator is `3^j F_prefix + 2^n F_suffix`");
* `oddCount_eq_of_modEq`, `numer_eq_of_modEq`: both depend only on `n mod 2 ^ L` (from Terras' parity lemma);
* `eq_of_parity_eq`: the converse of Terras' lemma, so residues below `2 ^ L` and parity words of length `L`
  correspond one to one;
* `eq_of_numer_modEq`: two residues below `2 ^ L` with the same odd count and numerators congruent modulo `2 ^ L`
  are equal. This is the fact behind the orthogonality step of W616 §2 ("different words of one count have
  different `F` modulo `N`"), which the document checks numerically at width 20 only;
* `iterate_add_two_pow_mul`: `T₁^[L] (u + 2 ^ L * q) = T₁^[L] u + 3 ^ k * q`;
* `three_mul_numer_le_of_depthMin`: the gap bound of W1239 §2. If date `L` is a depth minimum (the multiplier
  from every earlier date to `L` is at most one) then `3 * numer n L ≤ k * 2 ^ L`, that is
  `0 ≤ T₁^[L] n - (3 ^ k / 2 ^ L) n ≤ k / 3`.
-/

namespace Collatz
namespace Affine

open Finset Collatz.Cycles

/-- The additive part of `L` shortcut steps from `n`. Appending step `L`: `F ↦ 3 F + 2 ^ L` if the input
`T₁^[L] n` is odd, and `F ↦ F` if it is even. -/
def numer (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 => 3 ^ (T₁^[L] n % 2) * numer n L + T₁^[L] n % 2 * 2 ^ L

@[simp] lemma numer_zero (n : ℕ) : numer n 0 = 0 := rfl

lemma numer_succ (n L : ℕ) :
    numer n (L + 1) = 3 ^ (T₁^[L] n % 2) * numer n L + T₁^[L] n % 2 * 2 ^ L := rfl

@[simp] lemma oddCount_zero (n : ℕ) : oddCount n 0 = 0 := by simp [oddCount]

/-- **Affine form.** `2 ^ L * T₁^[L] n = 3 ^ (oddCount n L) * n + numer n L`. -/
theorem two_pow_mul_iterate (n L : ℕ) :
    2 ^ L * T₁^[L] n = 3 ^ oddCount n L * n + numer n L := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hstep : T₁^[L + 1] n = T₁ (T₁^[L] n) := Function.iterate_succ_apply' T₁ L n
    rw [hstep, oddCount_succ, numer_succ]
    generalize T₁^[L] n = y at ih ⊢
    rcases Nat.mod_two_eq_zero_or_one y with h | h
    · have h2 : 2 * (y / 2) = y := by omega
      have h3 : 2 ^ (L + 1) * (y / 2) = 2 ^ L * y := by
        rw [pow_succ, mul_assoc, h2]
      rw [T₁_even h, h, h3, ih]
      ring
    · have h2 : 2 * ((3 * y + 1) / 2) = 3 * y + 1 := by omega
      have h3 : 2 ^ (L + 1) * ((3 * y + 1) / 2) = 3 * (2 ^ L * y) + 2 ^ L := by
        rw [pow_succ, mul_assoc, h2]; ring
      rw [T₁_odd h, h, h3, ih]
      ring

/-- `2 ^ L` divides `3 ^ k * n + numer n L`. -/
theorem two_pow_dvd (n L : ℕ) : 2 ^ L ∣ 3 ^ oddCount n L * n + numer n L :=
  ⟨T₁^[L] n, (two_pow_mul_iterate n L).symm⟩

lemma iterate_add' (n a b : ℕ) : T₁^[a + b] n = T₁^[b] (T₁^[a] n) := by
  rw [Nat.add_comm, Function.iterate_add_apply]

/-- Odd counts add along an orbit. -/
theorem oddCount_add (n a b : ℕ) :
    oddCount n (a + b) = oddCount n a + oddCount (T₁^[a] n) b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, oddCount_succ, oddCount_succ, ih, iterate_add']
    omega

/-- **Concatenation rule (W616 §1).** The numerator of `a + b` steps is `3 ^ j * F_prefix + 2 ^ a * F_suffix`,
where `j` is the odd count of the last `b` steps. -/
theorem numer_add (n a b : ℕ) :
    numer n (a + b) = 3 ^ oddCount (T₁^[a] n) b * numer n a + 2 ^ a * numer (T₁^[a] n) b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, numer_succ, numer_succ, oddCount_succ, ih, iterate_add']
    ring

lemma numer_one (n : ℕ) : numer n 1 = n % 2 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, numer_succ]; simp

lemma oddCount_one (n : ℕ) : oddCount n 1 = n % 2 := by simp [oddCount]

/-- Peeling the first step off the odd count. -/
lemma oddCount_succ_left (n L : ℕ) : oddCount n (L + 1) = n % 2 + oddCount (T₁ n) L := by
  have h := oddCount_add n 1 L
  rw [Nat.add_comm 1 L, oddCount_one] at h
  simpa using h

/-- Peeling the first step off the numerator: `F ↦ 2 F + 3 ^ j` for a leading odd step, `F ↦ 2 F` for an even
one, where `j` is the odd count of the remaining steps. -/
lemma numer_succ_left (n L : ℕ) :
    numer n (L + 1) = 3 ^ oddCount (T₁ n) L * (n % 2) + 2 * numer (T₁ n) L := by
  have h := numer_add n 1 L
  rw [Nat.add_comm 1 L, numer_one] at h
  simpa using h

/-- Odd counts are monotone in the number of steps. -/
lemma oddCount_mono (n : ℕ) {a b : ℕ} (h : a ≤ b) : oddCount n a ≤ oddCount n b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [oddCount_add]
  exact Nat.le_add_right _ _

/-- **Closed form of the numerator.** `numer n L = ∑ 2 ^ i * 3 ^ (number of odd steps after step i)`, the sum
over the odd steps `i < L`. With the odd steps at positions `b₁ < … < b_k` this is `∑ₐ 2 ^ bₐ * 3 ^ (k - a)`,
the formula for `F` in W616 §1. -/
theorem numer_eq_sum (n L : ℕ) :
    numer n L = ∑ i ∈ range L, T₁^[i] n % 2 * (2 ^ i * 3 ^ (oddCount n L - oddCount n (i + 1))) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [numer_succ, sum_range_succ, ih, mul_sum, Nat.sub_self, pow_zero, mul_one]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hle : oddCount n (i + 1) ≤ oddCount n L :=
      oddCount_mono n (by have := mem_range.mp hi; omega)
    have e : oddCount n (L + 1) - oddCount n (i + 1)
        = T₁^[L] n % 2 + (oddCount n L - oddCount n (i + 1)) := by
      rw [oddCount_succ]; omega
    rw [e, pow_add]
    ring

/-! ## Dependence on the residue modulo `2 ^ L` -/

lemma count_numer_congr {x y : ℕ} (L : ℕ) (h : ∀ i < L, T₁^[i] x % 2 = T₁^[i] y % 2) :
    oddCount x L = oddCount y L ∧ numer x L = numer y L := by
  induction L with
  | zero => simp
  | succ L ih =>
    obtain ⟨h1, h2⟩ := ih (fun i hi => h i (by omega))
    have hL := h L (by omega)
    constructor
    · rw [oddCount_succ, oddCount_succ, h1, hL]
    · rw [numer_succ, numer_succ, h2, hL]

lemma parity_eq_of_modEq {L x y : ℕ} (h : x ≡ y [MOD 2 ^ L]) (i : ℕ) (hi : i < L) :
    T₁^[i] x % 2 = T₁^[i] y % 2 := by
  have hiter := iterate_T₁_modEq h i hi.le
  have hdvd : 2 ∣ 2 ^ (L - i) := dvd_pow_self 2 (by omega)
  exact Nat.ModEq.of_dvd hdvd hiter

/-- The odd count of the first `L` steps depends only on the start modulo `2 ^ L`. -/
theorem oddCount_eq_of_modEq {L x y : ℕ} (h : x ≡ y [MOD 2 ^ L]) : oddCount x L = oddCount y L :=
  (count_numer_congr L (parity_eq_of_modEq h)).1

/-- The numerator of the first `L` steps depends only on the start modulo `2 ^ L`. -/
theorem numer_eq_of_modEq {L x y : ℕ} (h : x ≡ y [MOD 2 ^ L]) : numer x L = numer y L :=
  (count_numer_congr L (parity_eq_of_modEq h)).2

/-- **Distinct numerators within a count class.** Residues below `2 ^ L` with the same odd count and with
numerators congruent modulo `2 ^ L` are equal. -/
theorem eq_of_numer_modEq {L x y : ℕ} (hx : x < 2 ^ L) (hy : y < 2 ^ L)
    (hc : oddCount x L = oddCount y L) (hF : numer x L ≡ numer y L [MOD 2 ^ L]) : x = y := by
  have h1 : 3 ^ oddCount x L * x + numer x L ≡ 0 [MOD 2 ^ L] :=
    (Nat.modEq_zero_iff_dvd).mpr (two_pow_dvd x L)
  have h2 : 3 ^ oddCount y L * y + numer y L ≡ 0 [MOD 2 ^ L] :=
    (Nat.modEq_zero_iff_dvd).mpr (two_pow_dvd y L)
  rw [hc] at h1
  have h4 : 3 ^ oddCount y L * x ≡ 3 ^ oddCount y L * y [MOD 2 ^ L] :=
    Nat.ModEq.add_right_cancel hF (h1.trans h2.symm)
  have hcop : Nat.Coprime (2 ^ L) (3 ^ oddCount y L) := Nat.Coprime.pow _ _ (by decide)
  exact (Nat.ModEq.cancel_left_of_coprime hcop h4).eq_of_lt_of_lt hx hy

/-- **Converse of Terras' lemma.** Residues below `2 ^ L` with the same first `L` parities are equal, so the
`2 ^ L` residues are in bijection with the `2 ^ L` parity words of length `L`. -/
theorem eq_of_parity_eq {L x y : ℕ} (hx : x < 2 ^ L) (hy : y < 2 ^ L)
    (h : ∀ i < L, T₁^[i] x % 2 = T₁^[i] y % 2) : x = y := by
  obtain ⟨hc, hn⟩ := count_numer_congr L h
  exact eq_of_numer_modEq hx hy hc (by rw [hn])

/-- **Translation by a multiple of `2 ^ L`.** `T₁^[L] (u + 2 ^ L * q) = T₁^[L] u + 3 ^ k * q`. -/
theorem iterate_add_two_pow_mul (u q L : ℕ) :
    T₁^[L] (u + 2 ^ L * q) = T₁^[L] u + 3 ^ oddCount u L * q := by
  have hmod : u + 2 ^ L * q ≡ u [MOD 2 ^ L] := by
    unfold Nat.ModEq; simp
  have h1 := two_pow_mul_iterate (u + 2 ^ L * q) L
  rw [oddCount_eq_of_modEq hmod, numer_eq_of_modEq hmod] at h1
  have h2 := two_pow_mul_iterate u L
  have h3 : 2 ^ L * T₁^[L] (u + 2 ^ L * q) = 2 ^ L * (T₁^[L] u + 3 ^ oddCount u L * q) := by
    rw [h1, mul_add (2 ^ L), h2]; ring
  exact Nat.eq_of_mul_eq_mul_left (by positivity) h3

/-! ## The gap bound at a depth minimum (W1239 §2) -/

/-- **Gap bound.** Suppose date `L` is a depth minimum: for every `i ≤ L` the multiplier from date `i` to date
`L` is at most one, `3 ^ (k_L - k_i) * 2 ^ i ≤ 2 ^ L`. Then `3 * numer n L ≤ k_L * 2 ^ L`: the output exceeds
`(3 ^ k / 2 ^ L) * n` by at most a third per odd step. -/
theorem three_mul_numer_le_of_depthMin (L : ℕ) : ∀ n : ℕ,
    (∀ i ≤ L, 3 ^ (oddCount n L - oddCount n i) * 2 ^ i ≤ 2 ^ L) →
    3 * numer n L ≤ oddCount n L * 2 ^ L := by
  induction L with
  | zero => intro n _; simp
  | succ L ih =>
    intro n hmin
    have hrec : ∀ i ≤ L, 3 ^ (oddCount (T₁ n) L - oddCount (T₁ n) i) * 2 ^ i ≤ 2 ^ L := by
      intro i hi
      have h := hmin (i + 1) (by omega)
      rw [oddCount_succ_left n L, oddCount_succ_left n i, Nat.add_sub_add_left, pow_succ, pow_succ] at h
      linarith
    have hIH := ih (T₁ n) hrec
    have h0 := hmin 0 (by omega)
    rw [oddCount_zero, Nat.sub_zero, pow_zero, mul_one, oddCount_succ_left] at h0
    rw [numer_succ_left, oddCount_succ_left]
    have e2 : (2 : ℕ) ^ (L + 1) = 2 * 2 ^ L := by ring
    rw [e2] at h0 ⊢
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [h]
      linarith
    · rw [h] at h0 ⊢
      have e1 : (3 : ℕ) ^ (1 + oddCount (T₁ n) L) = 3 * 3 ^ oddCount (T₁ n) L := by ring
      rw [e1] at h0
      linarith

/-- At most one odd input per step. -/
lemma oddCount_le (n L : ℕ) : oddCount n L ≤ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [oddCount_succ]
    have := Nat.mod_lt (T₁^[L] n) (by norm_num : 0 < 2)
    omega

/-- The gap bound in the form used in W1239 §2: at a depth minimum,
`3 * (2 ^ L * T₁^[L] n - 3 ^ k * n) ≤ L * 2 ^ L`. -/
theorem three_mul_gap_le (L n : ℕ)
    (hmin : ∀ i ≤ L, 3 ^ (oddCount n L - oddCount n i) * 2 ^ i ≤ 2 ^ L) :
    3 * (2 ^ L * T₁^[L] n - 3 ^ oddCount n L * n) ≤ L * 2 ^ L := by
  have h := three_mul_numer_le_of_depthMin L n hmin
  rw [two_pow_mul_iterate, Nat.add_sub_cancel_left]
  calc 3 * numer n L ≤ oddCount n L * 2 ^ L := h
    _ ≤ L * 2 ^ L := Nat.mul_le_mul_right _ (oddCount_le n L)

end Affine
end Collatz

#print axioms Collatz.Affine.two_pow_mul_iterate
#print axioms Collatz.Affine.numer_add
#print axioms Collatz.Affine.numer_eq_sum
#print axioms Collatz.Affine.eq_of_numer_modEq
#print axioms Collatz.Affine.eq_of_parity_eq
#print axioms Collatz.Affine.iterate_add_two_pow_mul
#print axioms Collatz.Affine.three_mul_numer_le_of_depthMin
#print axioms Collatz.Affine.three_mul_gap_le
#print axioms Collatz.Affine.oddCount_add
#print axioms Collatz.Affine.numer_eq_of_modEq
