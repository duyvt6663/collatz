import Mathlib

/-! Prelude for standalone checking: verbatim copies of the declarations this file uses from the project
(`Collatz/Statements.lean`, `Collatz/Cycles.lean`, `Collatz/Parity.lean`). In the repository version these
are replaced by imports. -/

namespace Collatz

def T₁ (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

namespace Cycles
open Finset Real

def oddCount (n L : ℕ) : ℕ := ∑ i ∈ range L, T₁^[i] n % 2

lemma T₁_even {n : ℕ} (h : n % 2 = 0) : T₁ n = n / 2 := by simp [T₁, h]

lemma T₁_odd {n : ℕ} (h : n % 2 = 1) : T₁ n = (3 * n + 1) / 2 := by simp [T₁, h]

lemma oddCount_succ (n k : ℕ) : oddCount n (k + 1) = oddCount n k + T₁^[k] n % 2 := by
  simp [oddCount, sum_range_succ]

end Cycles

/-- One step of `T₁` loses one power of two from a congruence: if `x ≡ y`
modulo `2^(s+1)`, then `T₁ x ≡ T₁ y` modulo `2^s`. -/
lemma T₁_modEq_of_modEq_pow_succ {s x y : ℕ}
    (h : x ≡ y [MOD 2 ^ (s + 1)]) :
    T₁ x ≡ T₁ y [MOD 2 ^ s] := by
  have hpar : x % 2 = y % 2 := by
    exact Nat.ModEq.of_dvd (by exact dvd_pow_self 2 (Nat.succ_ne_zero s)) h
  by_cases hx : x % 2 = 0
  · have hy : y % 2 = 0 := by omega
    have hx2 : 2 ∣ x := Nat.dvd_iff_mod_eq_zero.mpr hx
    have hy2 : 2 ∣ y := Nat.dvd_iff_mod_eq_zero.mpr hy
    have h' : 2 * (x / 2) ≡ 2 * (y / 2) [MOD 2 ^ (s + 1)] := by
      simpa [Nat.mul_div_cancel' hx2, Nat.mul_div_cancel' hy2] using h
    have hc := Nat.ModEq.cancel_left_div_gcd (m := 2 ^ (s + 1)) (c := 2)
      (by positivity) h'
    simpa [T₁, hx, hy, Nat.pow_succ] using hc
  · have hy : y % 2 ≠ 0 := by omega
    have hx1 : x % 2 = 1 := by omega
    have hy1 : y % 2 = 1 := by omega
    have hx2 : 2 ∣ 3 * x + 1 := by
      apply Nat.dvd_iff_mod_eq_zero.mpr
      omega
    have hy2 : 2 ∣ 3 * y + 1 := by
      apply Nat.dvd_iff_mod_eq_zero.mpr
      omega
    have hlin : 3 * x + 1 ≡ 3 * y + 1 [MOD 2 ^ (s + 1)] := by
      exact (h.mul_left 3).add_right 1
    have h' : 2 * ((3 * x + 1) / 2) ≡ 2 * ((3 * y + 1) / 2) [MOD 2 ^ (s + 1)] := by
      simpa [Nat.mul_div_cancel' hx2, Nat.mul_div_cancel' hy2] using hlin
    have hc := Nat.ModEq.cancel_left_div_gcd (m := 2 ^ (s + 1)) (c := 2)
      (by positivity) h'
    simpa [T₁, hx, hy, Nat.pow_succ] using hc

/-- The `i`-th iterate of `T₁` preserves congruence modulo `2^(r-i)`, for
`i ≤ r`. -/
lemma iterate_T₁_modEq {r x y : ℕ} (h : x ≡ y [MOD 2 ^ r]) :
    ∀ i ≤ r, T₁^[i] x ≡ T₁^[i] y [MOD 2 ^ (r - i)] := by
  induction r generalizing x y with
  | zero =>
      intro i hi
      have hi0 : i = 0 := by omega
      subst i
      simpa using h
  | succ r ih =>
      intro i hi
      cases i with
      | zero => simpa using h
      | succ j =>
          have hj : j ≤ r := by omega
          have hstep : T₁ x ≡ T₁ y [MOD 2 ^ r] :=
            T₁_modEq_of_modEq_pow_succ h
          have hind := ih hstep j hj
          simpa [Function.iterate_succ_apply] using hind

end Collatz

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


/-!
# Exponential sums over parity words: concatenation (W616 §1)

For a character `χ` of `ℝ` trivial on `ℤ` (the case of interest is `χ x = exp (2πix)`), a weight `p` and a word
length `n`, put

  `A p χ n j x = p ^ j * (1 - p) ^ (n - j) * ∑ χ (x * F)`,

the sum over the parity words of length `n` with `j` odd steps, each word given by its residue `u < 2 ^ n` and
`F = numer u n`. This is `A_{n,j}(x)` of W616 §1 (the "binary input" of W602 §1).

This file proves the algebra behind `B_{n+m} ≤ 𝒯 B_n`:

* `sum_concat`: summing a function of (odd count, numerator) of `n + m` steps over residues below `2 ^ (n + m)`
  equals summing over pairs of residues, one for the first `n` steps and one for the last `m`
  (Terras' bijection, in the form that also tracks the second block);
* `A_concat`: `A (n + m) J x = ∑ⱼ A m j (2 ^ n x) * A n (J - j) (3 ^ j x)`;
* `G_concat`: for `G n x = ∑ⱼ ‖A n j x‖`, `G (n + m) x ≤ ∑ⱼ ‖A m j (2 ^ n x)‖ * G n (3 ^ j x)`.
-/

namespace Collatz
namespace Fourier

open Finset Collatz.Cycles Collatz.Affine

/-! ## Two finite-sum lemmas -/

/-- Splitting `range (a * b)` into `a` residues and `b` quotients. -/
lemma sum_range_mul' {M : Type*} [AddCommMonoid M] (g : ℕ → M) (a b : ℕ) :
    ∑ u ∈ range (a * b), g u = ∑ i ∈ range a, ∑ q ∈ range b, g (i + a * q) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have e : a * (b + 1) = a * b + a := by ring
    rw [e, sum_range_add, ih]
    simp_rw [sum_range_succ]
    rw [sum_add_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.add_comm]

/-- An affine map with unit slope permutes the residues modulo `N`. -/
lemma sum_affine_mod {M : Type*} [AddCommMonoid M] {N w : ℕ} (hN : 0 < N) (hw : Nat.Coprime N w)
    (t : ℕ) (Ψ : ℕ → M) :
    ∑ q ∈ range N, Ψ ((t + w * q) % N) = ∑ b ∈ range N, Ψ b := by
  have hinj : ∀ x ∈ range N, ∀ y ∈ range N, (t + w * x) % N = (t + w * y) % N → x = y := by
    intro x hx y hy h
    have h1 : t + w * x ≡ t + w * y [MOD N] := h
    have h2 : w * x ≡ w * y [MOD N] := Nat.ModEq.add_left_cancel' t h1
    exact (Nat.ModEq.cancel_left_of_coprime hw h2).eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
  have himg : (range N).image (fun q => (t + w * q) % N) = range N := by
    apply eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨q, _, rfl⟩ := mem_image.mp hb
      exact mem_range.mpr (Nat.mod_lt _ hN)
    · exact le_of_eq (card_image_of_injOn (fun x hx y hy h => hinj x hx y hy h)).symm
  calc ∑ q ∈ range N, Ψ ((t + w * q) % N)
      = ∑ b ∈ (range N).image (fun q => (t + w * q) % N), Ψ b := (sum_image hinj).symm
    _ = ∑ b ∈ range N, Ψ b := by rw [himg]

/-! ## Terras' bijection with the second block tracked -/

/-- **Product structure of parity words.** A sum over residues below `2 ^ (n + m)` of a function of the odd
count and the numerator of `n + m` steps is a double sum over a residue `a < 2 ^ n` (first `n` steps) and a
residue `b < 2 ^ m` (last `m` steps): counts add and numerators combine by the concatenation rule. -/
theorem sum_concat {M : Type*} [AddCommMonoid M] (n m : ℕ) (Φ : ℕ → ℕ → M) :
    ∑ u ∈ range (2 ^ (n + m)), Φ (oddCount u (n + m)) (numer u (n + m)) =
      ∑ a ∈ range (2 ^ n), ∑ b ∈ range (2 ^ m),
        Φ (oddCount a n + oddCount b m) (3 ^ oddCount b m * numer a n + 2 ^ n * numer b m) := by
  rw [pow_add, sum_range_mul']
  refine sum_congr rfl fun a _ => ?_
  have key : ∀ q, Φ (oddCount (a + 2 ^ n * q) (n + m)) (numer (a + 2 ^ n * q) (n + m)) =
      (fun b => Φ (oddCount a n + oddCount b m) (3 ^ oddCount b m * numer a n + 2 ^ n * numer b m))
        ((T₁^[n] a + 3 ^ oddCount a n * q) % 2 ^ m) := by
    intro q
    have hmod : a + 2 ^ n * q ≡ a [MOD 2 ^ n] := by unfold Nat.ModEq; simp
    have hv : (T₁^[n] a + 3 ^ oddCount a n * q) % 2 ^ m ≡ T₁^[n] a + 3 ^ oddCount a n * q [MOD 2 ^ m] :=
      Nat.mod_modEq _ _
    beta_reduce
    rw [oddCount_add, numer_add, iterate_add_two_pow_mul, oddCount_eq_of_modEq hmod, numer_eq_of_modEq hmod,
      oddCount_eq_of_modEq hv, numer_eq_of_modEq hv]
  calc ∑ q ∈ range (2 ^ m), Φ (oddCount (a + 2 ^ n * q) (n + m)) (numer (a + 2 ^ n * q) (n + m))
      = ∑ q ∈ range (2 ^ m),
          (fun b => Φ (oddCount a n + oddCount b m) (3 ^ oddCount b m * numer a n + 2 ^ n * numer b m))
            ((T₁^[n] a + 3 ^ oddCount a n * q) % 2 ^ m) := sum_congr rfl fun q _ => key q
    _ = ∑ b ∈ range (2 ^ m),
          (fun b => Φ (oddCount a n + oddCount b m) (3 ^ oddCount b m * numer a n + 2 ^ n * numer b m)) b :=
        sum_affine_mod (N := 2 ^ m) (w := 3 ^ oddCount a n) (by positivity)
          (Nat.Coprime.pow m (oddCount a n) (by decide : Nat.Coprime 2 3)) (T₁^[n] a)
          (fun b => Φ (oddCount a n + oddCount b m) (3 ^ oddCount b m * numer a n + 2 ^ n * numer b m))

/-! ## Characters and the exponential sums -/

/-- A character of `(ℝ, +)` that is trivial on the integers and of modulus at most one, such as
`x ↦ exp (2πix)`. -/
structure IsChar (χ : ℝ → ℂ) : Prop where
  map_add : ∀ x y, χ (x + y) = χ x * χ y
  map_one : χ 1 = 1
  norm_le_one : ∀ x, ‖χ x‖ ≤ 1

namespace IsChar

variable {χ : ℝ → ℂ}

lemma map_zero (h : IsChar χ) : χ 0 = 1 := by
  have h1 := h.map_add 1 0
  rw [add_zero, h.map_one, one_mul] at h1
  exact h1.symm

lemma map_nat (h : IsChar χ) (k : ℕ) : χ k = 1 := by
  induction k with
  | zero => simpa using h.map_zero
  | succ k ih => rw [Nat.cast_succ, h.map_add, ih, h.map_one, one_mul]

lemma map_add_nat (h : IsChar χ) (x : ℝ) (k : ℕ) : χ (x + k) = χ x := by
  rw [h.map_add, h.map_nat, mul_one]

lemma map_add_nat_mul (h : IsChar χ) (x : ℝ) (k F : ℕ) : χ ((x + k) * F) = χ (x * F) := by
  have e : (x + k) * F = x * F + ((k * F : ℕ) : ℝ) := by push_cast; ring
  rw [e, h.map_add_nat]

end IsChar

/-- The weight `p ^ k * (1 - p) ^ (n - k)` of a word of length `n` with `k` odd steps. -/
noncomputable def wt (p : ℝ) (n k : ℕ) : ℝ := p ^ k * (1 - p) ^ (n - k)

lemma wt_add (p : ℝ) {n m i j : ℕ} (hi : i ≤ n) (hj : j ≤ m) :
    wt p (n + m) (i + j) = wt p m j * wt p n i := by
  unfold wt
  have e : n + m - (i + j) = (n - i) + (m - j) := by omega
  rw [e, pow_add, pow_add]
  ring

/-- `A_{n,j}(x)` of W616 §1: the weighted exponential sum over the words of length `n` with `j` odd steps. -/
noncomputable def A (p : ℝ) (χ : ℝ → ℂ) (n j : ℕ) (x : ℝ) : ℂ :=
  ∑ u ∈ (range (2 ^ n)).filter (fun u => oddCount u n = j), (wt p n j : ℂ) * χ (x * numer u n)

/-- `A n (J - j) y` written without subtraction: the words whose odd count `c` has `c + j = J`. -/
noncomputable def Ash (p : ℝ) (χ : ℝ → ℂ) (n J j : ℕ) (y : ℝ) : ℂ :=
  ∑ a ∈ (range (2 ^ n)).filter (fun a => oddCount a n + j = J),
    (wt p n (oddCount a n) : ℂ) * χ (y * numer a n)

variable {χ : ℝ → ℂ}

/-- `A` has period one in `x`. -/
lemma A_add_nat (hχ : IsChar χ) (p : ℝ) (n j : ℕ) (x : ℝ) (k : ℕ) :
    A p χ n j (x + k) = A p χ n j x := by
  unfold A
  refine sum_congr rfl fun u _ => ?_
  rw [hχ.map_add_nat_mul]

/-- **Concatenation of exponential sums (W616 §1).** -/
theorem A_concat (hχ : IsChar χ) (p : ℝ) (n m J : ℕ) (x : ℝ) :
    A p χ (n + m) J x = ∑ j ∈ range (m + 1), A p χ m j (2 ^ n * x) * Ash p χ n J j (3 ^ j * x) := by
  have hL : A p χ (n + m) J x = ∑ u ∈ range (2 ^ (n + m)),
      (fun (c F : ℕ) => if c = J then (wt p (n + m) c : ℂ) * χ (x * F) else 0)
        (oddCount u (n + m)) (numer u (n + m)) := by
    unfold A
    rw [sum_filter]
    refine sum_congr rfl fun u _ => ?_
    by_cases h : oddCount u (n + m) = J
    · simp [h]
    · simp [h]
  have hb : ∀ b ∈ range (2 ^ m), ∑ a ∈ range (2 ^ n),
      (fun (c F : ℕ) => if c = J then (wt p (n + m) c : ℂ) * χ (x * F) else 0)
        (oddCount a n + oddCount b m) (3 ^ oddCount b m * numer a n + 2 ^ n * numer b m)
      = (wt p m (oddCount b m) : ℂ) * χ (2 ^ n * x * numer b m)
          * Ash p χ n J (oddCount b m) (3 ^ oddCount b m * x) := by
    intro b _
    unfold Ash
    rw [sum_filter, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    beta_reduce
    by_cases h : oddCount a n + oddCount b m = J
    · rw [if_pos h, if_pos h, wt_add p (oddCount_le a n) (oddCount_le b m)]
      have harg : x * ((3 ^ oddCount b m * numer a n + 2 ^ n * numer b m : ℕ) : ℝ)
          = 3 ^ oddCount b m * x * numer a n + 2 ^ n * x * numer b m := by
        push_cast; ring
      rw [harg, hχ.map_add]
      push_cast
      ring
    · rw [if_neg h, if_neg h, mul_zero]
  rw [hL]
  refine (sum_concat n m
    (fun (c F : ℕ) => if c = J then (wt p (n + m) c : ℂ) * χ (x * F) else 0)).trans ?_
  rw [sum_comm]
  refine (sum_congr rfl hb).trans ?_
  refine (sum_fiberwise_of_maps_to (g := fun b => oddCount b m) (t := range (m + 1))
    (fun b _ => mem_range.mpr (Nat.lt_succ_of_le (oddCount_le b m))) _).symm.trans ?_
  refine sum_congr rfl fun j _ => ?_
  unfold A
  rw [sum_mul]
  refine sum_congr rfl fun b hb' => ?_
  have hj : oddCount b m = j := (mem_filter.mp hb').2
  rw [hj]

end Fourier
end Collatz


/-!
# The transfer inequality and the growth bound (W616 §1)

With `G n x = ∑ⱼ ‖A n j x‖` and

  `B n t = (∑_{l < 2^n} G n ((l + t) / 2^n) ^ r) ^ (1/r)`,
  `(𝒯 P) t = (∑_{l < 2^m} (∑ⱼ ‖A m j ((l + t) / 2^m)‖ * P (3^j (l + t) / 2^m)) ^ r) ^ (1/r)`,

this file proves, for every real `r ≥ 1` and all `n`, `m`:

* `B_concat`: `B (n + m) t ≤ 𝒯 (B n) t`;
* `B_le_of_certificate`: if a potential `P ≥ 0` satisfies `𝒯 P ≤ R * P` pointwise, and `B n ≤ c * P`, then
  `B (n + m * k) ≤ c * R ^ k * P` for all `k`;
* `B_growth`: if moreover `P` is bounded below by a positive constant, there is `C` with
  `B N t ≤ C * R ^ (N / m) * P t` for all `N` and `t`.

So the finite inequality `𝒯 P ≤ R * P` at one width `m` (for W616: `m = 20`, `r = 47/16`, `p = .63`,
`R = 1.022002`, a 128-cell potential, checked by the published integer certificate) is the only input the
growth bound needs. The inequality itself is a hypothesis here: it is a finite computation outside Lean.
-/

namespace Collatz
namespace Fourier

open Finset Collatz.Cycles Collatz.Affine

variable {χ : ℝ → ℂ}

/-- `G n x = ∑ⱼ ‖A n j x‖`: the sum over odd counts, taken inside the norm (W616 §1). -/
noncomputable def G (p : ℝ) (χ : ℝ → ℂ) (n : ℕ) (x : ℝ) : ℝ := ∑ j ∈ range (n + 1), ‖A p χ n j x‖

lemma G_nonneg (p : ℝ) (χ : ℝ → ℂ) (n : ℕ) (x : ℝ) : 0 ≤ G p χ n x :=
  sum_nonneg fun _ _ => norm_nonneg _

lemma G_add_nat (hχ : IsChar χ) (p : ℝ) (n : ℕ) (x : ℝ) (k : ℕ) : G p χ n (x + k) = G p χ n x := by
  unfold G
  refine sum_congr rfl fun j _ => ?_
  rw [A_add_nat hχ]

/-- `Ash n J j y` is `A n i y` for the `i` with `i + j = J`. -/
lemma Ash_eq_sum (p : ℝ) (χ : ℝ → ℂ) (n J j : ℕ) (y : ℝ) :
    Ash p χ n J j y = ∑ i ∈ range (n + 1), if i + j = J then A p χ n i y else 0 := by
  unfold Ash A
  rw [sum_filter]
  refine (sum_fiberwise_of_maps_to (g := fun a => oddCount a n) (t := range (n + 1))
    (fun a _ => mem_range.mpr (Nat.lt_succ_of_le (oddCount_le a n))) _).symm.trans ?_
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i + j = J
  · rw [if_pos h]
    refine sum_congr rfl fun a ha => ?_
    have hi : oddCount a n = i := (mem_filter.mp ha).2
    rw [hi, if_pos h]
  · rw [if_neg h]
    refine sum_eq_zero fun a ha => ?_
    have hi : oddCount a n = i := (mem_filter.mp ha).2
    rw [hi, if_neg h]

lemma sum_norm_Ash_le (p : ℝ) (χ : ℝ → ℂ) (n j K : ℕ) (y : ℝ) :
    ∑ J ∈ range K, ‖Ash p χ n J j y‖ ≤ G p χ n y := by
  unfold G
  calc ∑ J ∈ range K, ‖Ash p χ n J j y‖
      ≤ ∑ J ∈ range K, ∑ i ∈ range (n + 1), (if i + j = J then ‖A p χ n i y‖ else 0) := by
        refine sum_le_sum fun J _ => ?_
        rw [Ash_eq_sum]
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
    _ = ∑ i ∈ range (n + 1), ∑ J ∈ range K, (if i + j = J then ‖A p χ n i y‖ else 0) := sum_comm
    _ ≤ ∑ i ∈ range (n + 1), ‖A p χ n i y‖ := by
        refine sum_le_sum fun i _ => ?_
        rw [sum_ite_eq]
        split_ifs
        · exact le_refl _
        · exact norm_nonneg _

/-- **Concatenation inequality for the count-summed magnitudes.** -/
theorem G_concat (hχ : IsChar χ) (p : ℝ) (n m : ℕ) (x : ℝ) :
    G p χ (n + m) x ≤ ∑ j ∈ range (m + 1), ‖A p χ m j (2 ^ n * x)‖ * G p χ n (3 ^ j * x) := by
  calc G p χ (n + m) x
      = ∑ J ∈ range (n + m + 1),
          ‖∑ j ∈ range (m + 1), A p χ m j (2 ^ n * x) * Ash p χ n J j (3 ^ j * x)‖ := by
        unfold G
        refine sum_congr rfl fun J _ => ?_
        rw [A_concat hχ]
    _ ≤ ∑ J ∈ range (n + m + 1), ∑ j ∈ range (m + 1),
          ‖A p χ m j (2 ^ n * x)‖ * ‖Ash p χ n J j (3 ^ j * x)‖ := by
        refine sum_le_sum fun J _ => ?_
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine sum_congr rfl fun j _ => ?_
        rw [norm_mul]
    _ = ∑ j ∈ range (m + 1), ‖A p χ m j (2 ^ n * x)‖ *
          ∑ J ∈ range (n + m + 1), ‖Ash p χ n J j (3 ^ j * x)‖ := by
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum]
    _ ≤ ∑ j ∈ range (m + 1), ‖A p χ m j (2 ^ n * x)‖ * G p χ n (3 ^ j * x) := by
        refine sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_left (sum_norm_Ash_le p χ n j _ _) (norm_nonneg _)

/-! ## `ℓ^r` lemmas -/

/-- Minkowski's inequality for a finite family of nonnegative functions. -/
lemma Lp_sum_le {ι κ : Type*} (s : Finset ι) (t : Finset κ) (f : κ → ι → ℝ) {r : ℝ} (hr : 1 ≤ r)
    (hf : ∀ j ∈ t, ∀ i ∈ s, 0 ≤ f j i) :
    (∑ i ∈ s, (∑ j ∈ t, f j i) ^ r) ^ (1 / r) ≤ ∑ j ∈ t, (∑ i ∈ s, f j i ^ r) ^ (1 / r) := by
  classical
  have hr0 : r ≠ 0 := by linarith
  induction t using Finset.induction_on with
  | empty => simp [Real.zero_rpow hr0, Real.zero_rpow (inv_ne_zero hr0)]
  | insert a t ha ih =>
    have hft : ∀ j ∈ t, ∀ i ∈ s, 0 ≤ f j i := fun j hj => hf j (mem_insert_of_mem hj)
    have hfa : ∀ i ∈ s, 0 ≤ f a i := hf a (mem_insert_self a t)
    have hsum : ∀ i ∈ s, 0 ≤ ∑ j ∈ t, f j i := fun i hi => sum_nonneg fun j hj => hft j hj i hi
    simp_rw [sum_insert ha]
    calc (∑ i ∈ s, (f a i + ∑ j ∈ t, f j i) ^ r) ^ (1 / r)
        ≤ (∑ i ∈ s, f a i ^ r) ^ (1 / r) + (∑ i ∈ s, (∑ j ∈ t, f j i) ^ r) ^ (1 / r) :=
          Real.Lp_add_le_of_nonneg s hr hfa hsum
      _ ≤ (∑ i ∈ s, f a i ^ r) ^ (1 / r) + ∑ j ∈ t, (∑ i ∈ s, f j i ^ r) ^ (1 / r) := by
          have := ih hft
          linarith

lemma rpow_le_of_rpow_inv_le {S Y r : ℝ} (hr : 1 ≤ r) (hS : 0 ≤ S) (h : S ^ (1 / r) ≤ Y) : S ≤ Y ^ r := by
  have hr0 : r ≠ 0 := by linarith
  have h1 : (S ^ (1 / r)) ^ r = S := by
    rw [← Real.rpow_mul hS, one_div_mul_cancel hr0, Real.rpow_one]
  rw [← h1]
  exact Real.rpow_le_rpow (Real.rpow_nonneg hS _) h (by linarith)

lemma mul_Lp {ι : Type*} (s : Finset ι) (g : ι → ℝ) {c r : ℝ} (hr : 1 ≤ r) (hc : 0 ≤ c)
    (hg : ∀ i ∈ s, 0 ≤ g i) :
    (∑ i ∈ s, (c * g i) ^ r) ^ (1 / r) = c * (∑ i ∈ s, g i ^ r) ^ (1 / r) := by
  have hr0 : r ≠ 0 := by linarith
  have h1 : ∑ i ∈ s, (c * g i) ^ r = c ^ r * ∑ i ∈ s, g i ^ r := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [Real.mul_rpow hc (hg i hi)]
  have h2 : 0 ≤ ∑ i ∈ s, g i ^ r := sum_nonneg fun i hi => Real.rpow_nonneg (hg i hi) _
  rw [h1, Real.mul_rpow (Real.rpow_nonneg hc _) h2, ← Real.rpow_mul hc, mul_one_div_cancel hr0,
    Real.rpow_one]

lemma sum_mul_mod {M : Type*} [AddCommMonoid M] {N w : ℕ} (hN : 0 < N) (hw : Nat.Coprime N w)
    (Ψ : ℕ → M) : ∑ q ∈ range N, Ψ (w * q % N) = ∑ b ∈ range N, Ψ b := by
  simpa using sum_affine_mod hN hw 0 Ψ

/-! ## The norms `B`, the transfer operator and the inequality `B (n + m) ≤ 𝒯 (B n)` -/

/-- `B n t`: the `ℓ^r` norm over the labels `l < 2 ^ n` of `G n ((l + t) / 2 ^ n)` (W616 §1). -/
noncomputable def B (p : ℝ) (χ : ℝ → ℂ) (r : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (∑ l ∈ range (2 ^ n), G p χ n ((l + t) / 2 ^ n) ^ r) ^ (1 / r)

/-- The transfer operator of W616 §1 for a block of `m` steps. -/
noncomputable def transfer (p : ℝ) (χ : ℝ → ℂ) (r : ℝ) (m : ℕ) (P : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∑ l ∈ range (2 ^ m),
    (∑ j ∈ range (m + 1), ‖A p χ m j ((l + t) / 2 ^ m)‖ * P (3 ^ j * ((l + t) / 2 ^ m))) ^ r) ^ (1 / r)

lemma B_nonneg (p : ℝ) (χ : ℝ → ℂ) (r : ℝ) (n : ℕ) (t : ℝ) : 0 ≤ B p χ r n t :=
  Real.rpow_nonneg (sum_nonneg fun _ _ => Real.rpow_nonneg (G_nonneg _ _ _ _) _) _

/-- **The transfer inequality (W616 §1).** `B (n + m) t ≤ 𝒯 (B n) t` for every real `r ≥ 1`. -/
theorem B_concat (hχ : IsChar χ) (p : ℝ) {r : ℝ} (hr : 1 ≤ r) (n m : ℕ) (t : ℝ) :
    B p χ r (n + m) t ≤ transfer p χ r m (B p χ r n) t := by
  have hrpos : 0 < r := by linarith
  have hn0 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hm0 : (2 : ℝ) ^ m ≠ 0 := by positivity
  -- the estimate for a fixed low label `l0`
  have inner : ∀ l0 : ℕ, ∑ l1 ∈ range (2 ^ n),
      G p χ (n + m) ((((l0 + 2 ^ m * l1 : ℕ) : ℝ) + t) / 2 ^ (n + m)) ^ r ≤
      (∑ j ∈ range (m + 1), ‖A p χ m j ((l0 + t) / 2 ^ m)‖ *
        B p χ r n (3 ^ j * ((l0 + t) / 2 ^ m))) ^ r := by
    intro l0
    have pt : ∀ l1 : ℕ, G p χ (n + m) ((((l0 + 2 ^ m * l1 : ℕ) : ℝ) + t) / 2 ^ (n + m)) ≤
        ∑ j ∈ range (m + 1), ‖A p χ m j ((l0 + t) / 2 ^ m)‖ *
          G p χ n ((((3 ^ j * l1 % 2 ^ n : ℕ) : ℝ) + 3 ^ j * ((l0 + t) / 2 ^ m)) / 2 ^ n) := by
      intro l1
      refine (G_concat hχ p n m _).trans (le_of_eq ?_)
      refine sum_congr rfl fun j _ => ?_
      have e1 : (2 : ℝ) ^ n * ((((l0 + 2 ^ m * l1 : ℕ) : ℝ) + t) / 2 ^ (n + m))
          = (l0 + t) / 2 ^ m + (l1 : ℕ) := by
        push_cast
        rw [pow_add]
        field_simp
        ring
      have e2 : (3 : ℝ) ^ j * ((((l0 + 2 ^ m * l1 : ℕ) : ℝ) + t) / 2 ^ (n + m))
          = (((3 ^ j * l1 % 2 ^ n : ℕ) : ℝ) + 3 ^ j * ((l0 + t) / 2 ^ m)) / 2 ^ n
            + ((3 ^ j * l1 / 2 ^ n : ℕ) : ℝ) := by
        have hdm : ((3 ^ j * l1 % 2 ^ n : ℕ) : ℝ) =
            3 ^ j * (l1 : ℝ) - 2 ^ n * ((3 ^ j * l1 / 2 ^ n : ℕ) : ℝ) := by
          have h := Nat.mod_add_div (3 ^ j * l1) (2 ^ n)
          have h' : ((3 ^ j * l1 % 2 ^ n : ℕ) : ℝ) + 2 ^ n * ((3 ^ j * l1 / 2 ^ n : ℕ) : ℝ)
              = 3 ^ j * (l1 : ℝ) := by exact_mod_cast h
          linarith
        rw [hdm]
        push_cast
        rw [pow_add]
        field_simp
        ring
      rw [e1, e2, A_add_nat hχ, G_add_nat hχ]
    have S_le : (∑ l1 ∈ range (2 ^ n), (∑ j ∈ range (m + 1), ‖A p χ m j ((l0 + t) / 2 ^ m)‖ *
          G p χ n ((((3 ^ j * l1 % 2 ^ n : ℕ) : ℝ) + 3 ^ j * ((l0 + t) / 2 ^ m)) / 2 ^ n)) ^ r) ^ (1 / r)
        ≤ ∑ j ∈ range (m + 1), ‖A p χ m j ((l0 + t) / 2 ^ m)‖ *
            B p χ r n (3 ^ j * ((l0 + t) / 2 ^ m)) := by
      refine (Lp_sum_le (range (2 ^ n)) (range (m + 1))
        (fun j l1 => ‖A p χ m j ((l0 + t) / 2 ^ m)‖ *
          G p χ n ((((3 ^ j * l1 % 2 ^ n : ℕ) : ℝ) + 3 ^ j * ((l0 + t) / 2 ^ m)) / 2 ^ n)) hr ?_).trans
        (le_of_eq ?_)
      · intro j _ l1 _
        exact mul_nonneg (norm_nonneg _) (G_nonneg _ _ _ _)
      · refine sum_congr rfl fun j _ => ?_
        rw [mul_Lp _ _ hr (norm_nonneg _) (fun i _ => G_nonneg _ _ _ _)]
        congr 1
        unfold B
        congr 1
        exact sum_mul_mod (N := 2 ^ n) (w := 3 ^ j) (by positivity)
          (Nat.Coprime.pow n j (by decide : Nat.Coprime 2 3))
          (fun b => G p χ n (((b : ℝ) + 3 ^ j * ((l0 + t) / 2 ^ m)) / 2 ^ n) ^ r)
    calc ∑ l1 ∈ range (2 ^ n), G p χ (n + m) ((((l0 + 2 ^ m * l1 : ℕ) : ℝ) + t) / 2 ^ (n + m)) ^ r
        ≤ ∑ l1 ∈ range (2 ^ n), (∑ j ∈ range (m + 1), ‖A p χ m j ((l0 + t) / 2 ^ m)‖ *
            G p χ n ((((3 ^ j * l1 % 2 ^ n : ℕ) : ℝ) + 3 ^ j * ((l0 + t) / 2 ^ m)) / 2 ^ n)) ^ r :=
          sum_le_sum fun l1 _ => Real.rpow_le_rpow (G_nonneg _ _ _ _) (pt l1) hrpos.le
      _ ≤ (∑ j ∈ range (m + 1), ‖A p χ m j ((l0 + t) / 2 ^ m)‖ *
            B p χ r n (3 ^ j * ((l0 + t) / 2 ^ m))) ^ r :=
          rpow_le_of_rpow_inv_le hr
            (sum_nonneg fun l1 _ => Real.rpow_nonneg
              (sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (G_nonneg _ _ _ _)) _) S_le
  have hsum : ∑ l ∈ range (2 ^ (n + m)), G p χ (n + m) ((l + t) / 2 ^ (n + m)) ^ r ≤
      ∑ l0 ∈ range (2 ^ m), (∑ j ∈ range (m + 1), ‖A p χ m j ((l0 + t) / 2 ^ m)‖ *
        B p χ r n (3 ^ j * ((l0 + t) / 2 ^ m))) ^ r := by
    have e : (2 : ℕ) ^ (n + m) = 2 ^ m * 2 ^ n := by ring
    rw [e, sum_range_mul']
    exact sum_le_sum fun l0 _ => inner l0
  exact Real.rpow_le_rpow (sum_nonneg fun l _ => Real.rpow_nonneg (G_nonneg _ _ _ _) _) hsum
    (one_div_nonneg.mpr hrpos.le)

/-! ## From the certificate to the growth bound -/

lemma transfer_mono (p : ℝ) (χ : ℝ → ℂ) {r : ℝ} (hr : 1 ≤ r) (m : ℕ) {f g : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ f t) (hfg : ∀ t, f t ≤ g t) (t : ℝ) :
    transfer p χ r m f t ≤ transfer p χ r m g t := by
  have hrpos : 0 < r := by linarith
  unfold transfer
  refine Real.rpow_le_rpow (sum_nonneg fun l _ => Real.rpow_nonneg
    (sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (hf _)) _) ?_ (one_div_nonneg.mpr hrpos.le)
  refine sum_le_sum fun l _ => ?_
  refine Real.rpow_le_rpow (sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (hf _)) ?_ hrpos.le
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hfg _) (norm_nonneg _)

lemma transfer_smul (p : ℝ) (χ : ℝ → ℂ) {r : ℝ} (hr : 1 ≤ r) (m : ℕ) {P : ℝ → ℝ} (hP : ∀ t, 0 ≤ P t)
    {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    transfer p χ r m (fun s => a * P s) t = a * transfer p χ r m P t := by
  unfold transfer
  rw [← mul_Lp _ _ hr ha (fun l _ => sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (hP _))]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

/-- **W616 §1 as a checked implication.** If a potential `P ≥ 0` satisfies the finite-width inequality
`𝒯 P ≤ R * P`, and `B n ≤ c * P`, then `B (n + m * k) ≤ c * R ^ k * P` for every `k`. -/
theorem B_le_of_certificate (hχ : IsChar χ) (p : ℝ) {r : ℝ} (hr : 1 ≤ r) (m : ℕ) {P : ℝ → ℝ}
    {R c : ℝ} (hP : ∀ t, 0 ≤ P t) (hR : 0 ≤ R) (hc : 0 ≤ c)
    (hcert : ∀ t, transfer p χ r m P t ≤ R * P t)
    (n : ℕ) (hbase : ∀ t, B p χ r n t ≤ c * P t) :
    ∀ k t, B p χ r (n + m * k) t ≤ c * R ^ k * P t := by
  intro k
  induction k with
  | zero => intro t; simpa using hbase t
  | succ k ih =>
    intro t
    have e : n + m * (k + 1) = (n + m * k) + m := by ring
    have hck : 0 ≤ c * R ^ k := mul_nonneg hc (pow_nonneg hR k)
    rw [e]
    calc B p χ r (n + m * k + m) t
        ≤ transfer p χ r m (B p χ r (n + m * k)) t := B_concat hχ p hr _ m t
      _ ≤ transfer p χ r m (fun s => c * R ^ k * P s) t :=
          transfer_mono p χ hr m (fun s => B_nonneg _ _ _ _ s) ih t
      _ = c * R ^ k * transfer p χ r m P t := transfer_smul p χ hr m hP hck t
      _ ≤ c * R ^ k * (R * P t) := mul_le_mul_of_nonneg_left (hcert t) hck
      _ = c * R ^ (k + 1) * P t := by ring

end Fourier
end Collatz


/-!
# The W616 certificate as a statement, and the binary input of W602 §1

* `e`, `isChar_e`: the character `e x = exp (2πix)`;
* `B_growth`: from `𝒯 P ≤ R * P` for a potential bounded below by a positive constant, `B N t ≤ C R^(N / m) P t`;
* `countNorm_le_B`: the single-count norm of W602 §1 is at most `B`;
* `jensen_step`: the Jensen inequality used in the certificate's integer arithmetic (W616 §3);
* `potential`, `W616Certificate`: the published 128-cell potential and the finite-width inequality
  `𝒯 P ≤ 1.022002 P` at width 20, weight `.63`, order `47/16`, as a `Prop` (not proved in Lean);
* `binary_input_of_certificate`: `W616Certificate` implies the binary input with factor `1.022002` per twenty
  steps, uniformly in the count and the shift.
-/

namespace Collatz
namespace Fourier

open Finset Collatz.Cycles Collatz.Affine

variable {χ : ℝ → ℂ}

/-- The standard character `e x = exp (2πix)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

theorem isChar_e : IsChar e where
  map_add x y := by
    unfold e
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  map_one := by
    unfold e
    simp [Complex.exp_two_pi_mul_I]
  norm_le_one x := by
    unfold e
    have h : (2 * Real.pi * Complex.I * x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    exact le_of_eq (by rw [h, Complex.norm_exp_ofReal_mul_I])

/-- `A` with the weight factored out, as displayed in W602 §1. -/
lemma A_eq (p : ℝ) (χ : ℝ → ℂ) (n j : ℕ) (x : ℝ) :
    A p χ n j x = ((p ^ j * (1 - p) ^ (n - j) : ℝ) : ℂ) *
      ∑ u ∈ (range (2 ^ n)).filter (fun u => oddCount u n = j), χ (x * numer u n) := by
  unfold A wt
  rw [mul_sum]

lemma norm_A_le (hχ : IsChar χ) (p : ℝ) (n j : ℕ) (x : ℝ) : ‖A p χ n j x‖ ≤ 2 ^ n * |wt p n j| := by
  unfold A
  calc ‖∑ u ∈ (range (2 ^ n)).filter (fun u => oddCount u n = j), (wt p n j : ℂ) * χ (x * numer u n)‖
      ≤ ∑ u ∈ (range (2 ^ n)).filter (fun u => oddCount u n = j),
          ‖(wt p n j : ℂ) * χ (x * numer u n)‖ := norm_sum_le _ _
    _ ≤ ∑ u ∈ (range (2 ^ n)).filter (fun u => oddCount u n = j), |wt p n j| := by
        refine sum_le_sum fun u _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |wt p n j| * ‖χ (x * numer u n)‖ ≤ |wt p n j| * 1 :=
              mul_le_mul_of_nonneg_left (hχ.norm_le_one _) (abs_nonneg _)
          _ = |wt p n j| := mul_one _
    _ ≤ ∑ u ∈ range (2 ^ n), |wt p n j| :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)
    _ = 2 ^ n * |wt p n j| := by simp

/-- `B n` is bounded uniformly in the shift `t`. -/
lemma exists_B_bound (hχ : IsChar χ) (p : ℝ) {r : ℝ} (hr : 1 ≤ r) (n : ℕ) :
    ∃ β : ℝ, 0 ≤ β ∧ ∀ t, B p χ r n t ≤ β := by
  have hrpos : 0 < r := by linarith
  refine ⟨(∑ _l ∈ range (2 ^ n), (∑ j ∈ range (n + 1), 2 ^ n * |wt p n j|) ^ r) ^ (1 / r),
    Real.rpow_nonneg (sum_nonneg fun _ _ => Real.rpow_nonneg
      (sum_nonneg fun _ _ => mul_nonneg (by positivity) (abs_nonneg _)) _) _, fun t => ?_⟩
  unfold B
  refine Real.rpow_le_rpow (sum_nonneg fun _ _ => Real.rpow_nonneg (G_nonneg _ _ _ _) _) ?_
    (one_div_nonneg.mpr hrpos.le)
  refine sum_le_sum fun l _ => ?_
  refine Real.rpow_le_rpow (G_nonneg _ _ _ _) ?_ hrpos.le
  unfold G
  exact sum_le_sum fun j _ => norm_A_le hχ p n j _

/-- **Growth bound from the certificate.** If `P ≥ c₀ > 0` satisfies `𝒯 P ≤ R * P` at block length `m ≥ 1`,
then `B N t ≤ C * R ^ (N / m) * P t` for all `N` and `t`, with one constant `C`. -/
theorem B_growth (hχ : IsChar χ) (p : ℝ) {r : ℝ} (hr : 1 ≤ r) {m : ℕ} (hm : 0 < m) {P : ℝ → ℝ}
    {R c₀ : ℝ} (hc₀ : 0 < c₀) (hP : ∀ t, c₀ ≤ P t) (hR : 0 ≤ R)
    (hcert : ∀ t, transfer p χ r m P t ≤ R * P t) :
    ∃ C : ℝ, ∀ N t, B p χ r N t ≤ C * R ^ (N / m) * P t := by
  have hP0 : ∀ t, 0 ≤ P t := fun t => hc₀.le.trans (hP t)
  choose β hβ0 hβ using fun n => exists_B_bound hχ p hr n
  refine ⟨∑ n ∈ range m, β n / c₀, fun N t => ?_⟩
  have hN : N % m + m * (N / m) = N := Nat.mod_add_div N m
  have hlt : N % m < m := Nat.mod_lt N hm
  have hcn : ∀ n, 0 ≤ β n / c₀ := fun n => div_nonneg (hβ0 n) hc₀.le
  have hbase : ∀ t, B p χ r (N % m) t ≤ (β (N % m) / c₀) * P t := by
    intro t
    calc B p χ r (N % m) t ≤ β (N % m) := hβ _ t
      _ = (β (N % m) / c₀) * c₀ := by rw [div_mul_cancel₀ _ hc₀.ne']
      _ ≤ (β (N % m) / c₀) * P t := mul_le_mul_of_nonneg_left (hP t) (hcn _)
  have h := B_le_of_certificate hχ p hr m hP0 hR (hcn _) hcert (N % m) hbase (N / m) t
  rw [hN] at h
  have hle : β (N % m) / c₀ ≤ ∑ n ∈ range m, β n / c₀ :=
    single_le_sum (f := fun n => β n / c₀) (fun n _ => hcn n) (mem_range.mpr hlt)
  have hRk : 0 ≤ R ^ (N / m) * P t := mul_nonneg (pow_nonneg hR _) (hP0 t)
  calc B p χ r N t ≤ β (N % m) / c₀ * R ^ (N / m) * P t := h
    _ = β (N % m) / c₀ * (R ^ (N / m) * P t) := by ring
    _ ≤ (∑ n ∈ range m, β n / c₀) * (R ^ (N / m) * P t) := mul_le_mul_of_nonneg_right hle hRk
    _ = (∑ n ∈ range m, β n / c₀) * R ^ (N / m) * P t := by ring

/-- The single-count norm of W602 §1 is at most `B` (which sums the counts inside the norm). -/
theorem countNorm_le_B (p : ℝ) (χ : ℝ → ℂ) {r : ℝ} (hr : 1 ≤ r) {n k : ℕ} (hk : k ≤ n) (t : ℝ) :
    (∑ l ∈ range (2 ^ n), ‖A p χ n k ((l + t) / 2 ^ n)‖ ^ r) ^ (1 / r) ≤ B p χ r n t := by
  have hrpos : 0 < r := by linarith
  unfold B
  refine Real.rpow_le_rpow (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) ?_
    (one_div_nonneg.mpr hrpos.le)
  refine sum_le_sum fun l _ => ?_
  refine Real.rpow_le_rpow (norm_nonneg _) ?_ hrpos.le
  unfold G
  exact single_le_sum (f := fun j => ‖A p χ n j ((l + t) / 2 ^ n)‖) (fun _ _ => norm_nonneg _)
    (mem_range.mpr (Nat.lt_succ_of_le hk))

/-- **The Jensen step of the certificate (W616 §3).** For nonnegative `X`, `a` and `r ≥ 1`,
`(∑ X a) ^ r ≤ (∑ X) ^ (r - 1) * ∑ X a ^ r`. The certificate stores the right side grouped by destination
window, which is what makes its rows reusable for a different potential. -/
theorem jensen_step {ι : Type*} (s : Finset ι) (X a : ι → ℝ) {r : ℝ} (hr : 1 ≤ r)
    (hX : ∀ i, 0 ≤ X i) (ha : ∀ i, 0 ≤ a i) :
    (∑ i ∈ s, X i * a i) ^ r ≤ (∑ i ∈ s, X i) ^ (r - 1) * ∑ i ∈ s, X i * a i ^ r := by
  have hr0 : r ≠ 0 := by linarith
  have hrpos : 0 < r := by linarith
  have hW : 0 ≤ ∑ i ∈ s, X i := sum_nonneg fun i _ => hX i
  have hS : 0 ≤ ∑ i ∈ s, X i * a i ^ r :=
    sum_nonneg fun i _ => mul_nonneg (hX i) (Real.rpow_nonneg (ha i) _)
  have h0 : 0 ≤ ∑ i ∈ s, X i * a i := sum_nonneg fun i _ => mul_nonneg (hX i) (ha i)
  have h := Real.inner_le_weight_mul_Lp_of_nonneg s hr X a hX ha
  have hexp : (1 - r⁻¹) * r = r - 1 := by field_simp
  calc (∑ i ∈ s, X i * a i) ^ r
      ≤ ((∑ i ∈ s, X i) ^ (1 - r⁻¹) * (∑ i ∈ s, X i * a i ^ r) ^ r⁻¹) ^ r :=
        Real.rpow_le_rpow h0 h hrpos.le
    _ = (∑ i ∈ s, X i) ^ (r - 1) * ∑ i ∈ s, X i * a i ^ r := by
        rw [Real.mul_rpow (Real.rpow_nonneg hW _) (Real.rpow_nonneg hS _), ← Real.rpow_mul hW,
          ← Real.rpow_mul hS, inv_mul_cancel₀ hr0, Real.rpow_one, hexp]

/-! ## The potential of W616 and the certificate statement -/

/-- The 128 cell values of the potential of W616 (its replay list `new`), in units of `10⁻⁷`. Entry `k` is the
value on the cell `(k/256, (k+1)/256)` of the half period `[0, 1/2]`. -/
def potentialValues : List ℕ := [
  10000000, 7804225, 6889415, 6454574, 6048904, 5779951, 5464274, 5200356,
  5070576, 5034154, 4851476, 4697005, 4530577, 4453277, 4423644, 4405667,
  4324879, 4237893, 4165525, 4130843, 4080874, 4006812, 4228916, 4036300,
  4023808, 4154890, 3996999, 4056364, 4317225, 4153165, 4123121, 4028225,
  4036774, 4451225, 4292076, 4105971, 3958835, 4293802, 4147538, 3917268,
  3889626, 3845997, 3858918, 3799924, 3926983, 3901745, 3912070, 4079998,
  3926810, 4107551, 4621879, 4302616, 4056630, 3988797, 4027104, 4147970,
  4766813, 4520976, 4075556, 4023095, 3940078, 3892253, 4041283, 4042552,
  3913583, 3972414, 4057394, 3923201, 3901156, 3882195, 3951620, 4027589,
  4101755, 4188545, 4356400, 5139711, 4868442, 4520851, 4393266, 4543805,
  4561804, 4730374, 4904339, 5311323, 5994136, 6738847, 5447609, 4929516,
  4654760, 4429901, 4241543, 4193623, 4004162, 3917183, 4252547, 4058773,
  3840179, 3788198, 3730925, 3709859, 3658874, 3662397, 3711080, 3624631,
  3645583, 3696510, 3793772, 3968758, 3971782, 3977925, 4132204, 4218691,
  4480920, 5544672, 5015712, 4564147, 4254704, 4161452, 4153030, 4198926,
  4222785, 4040068, 4181700, 4453444, 4030488, 3960078, 4096416, 4032933]

/-- The value on cell `k`; indices past the half period repeat the last cell. -/
noncomputable def cellValue (k : ℕ) : ℝ := ((potentialValues.getD k 4032933 : ℕ) : ℝ) / 10 ^ 7

/-- **The potential `P` of W616 §1**: even, one-periodic, constant on the open cells of length `1/256`, with
the smaller neighbouring value at a cell boundary. -/
noncomputable def potential (t : ℝ) : ℝ :=
  if ((⌊256 * min (Int.fract t) (1 - Int.fract t)⌋₊ : ℕ) : ℝ) = 256 * min (Int.fract t) (1 - Int.fract t)
      ∧ 1 ≤ ⌊256 * min (Int.fract t) (1 - Int.fract t)⌋₊ then
    min (cellValue (⌊256 * min (Int.fract t) (1 - Int.fract t)⌋₊ - 1))
      (cellValue ⌊256 * min (Int.fract t) (1 - Int.fract t)⌋₊)
  else cellValue ⌊256 * min (Int.fract t) (1 - Int.fract t)⌋₊

lemma potentialValues_ge : ∀ x ∈ potentialValues, 3624631 ≤ x := by decide +kernel

lemma getD_ge (k : ℕ) : 3624631 ≤ potentialValues.getD k 4032933 := by
  rcases lt_or_ge k potentialValues.length with h | h
  · rw [List.getD_eq_getElem _ _ h]
    exact potentialValues_ge _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ h]
    norm_num

lemma cellValue_ge (k : ℕ) : (3624631 : ℝ) / 10 ^ 7 ≤ cellValue k := by
  unfold cellValue
  have h : ((3624631 : ℕ) : ℝ) ≤ ((potentialValues.getD k 4032933 : ℕ) : ℝ) := by
    exact_mod_cast getD_ge k
  have h' : (3624631 : ℝ) ≤ ((potentialValues.getD k 4032933 : ℕ) : ℝ) := by simpa using h
  exact div_le_div_of_nonneg_right h' (by positivity)

/-- The potential is bounded below by its smallest cell value. -/
lemma potential_ge (t : ℝ) : (3624631 : ℝ) / 10 ^ 7 ≤ potential t := by
  unfold potential
  split_ifs
  · exact le_min (cellValue_ge _) (cellValue_ge _)
  · exact cellValue_ge _

/-- **The W616 certificate, as a statement (not proved in Lean).** At width 20, weight `p = .63` and order
`r = 47/16`, the published potential satisfies `𝒯 P ≤ 1.022002 * P` at every shift. The published integer
certificate establishes it outside Lean; it was replayed with an identical digest and recomputed independently
(referee report). -/
def W616Certificate : Prop :=
  ∀ t : ℝ, transfer (63 / 100) e (47 / 16) 20 potential t ≤ (1022002 / 1000000) * potential t

/-- **The binary input of W602 §1 from the W616 certificate.** With weight `.63` and order `47/16`, the
`ℓ^r` norm over the labels of the exponential sum of any single odd count grows at most by `1.022002` per
twenty steps, uniformly in the count `k` and the real shift `t`. -/
theorem binary_input_of_certificate (h : W616Certificate) :
    ∃ C : ℝ, ∀ (n k : ℕ) (t : ℝ), k ≤ n →
      (∑ l ∈ range (2 ^ n), ‖A (63 / 100) e n k ((l + t) / 2 ^ n)‖ ^ (47 / 16 : ℝ)) ^ (1 / (47 / 16 : ℝ))
        ≤ C * (1022002 / 1000000 : ℝ) ^ (n / 20) * potential t := by
  obtain ⟨C, hC⟩ := B_growth isChar_e (63 / 100) (r := 47 / 16) (by norm_num) (m := 20) (by norm_num)
    (c₀ := 3624631 / 10 ^ 7) (by positivity) potential_ge (R := 1022002 / 1000000) (by norm_num) h
  exact ⟨C, fun n k t hk => (countNorm_le_B _ _ (by norm_num) hk t).trans (hC n t)⟩

end Fourier
end Collatz

#print axioms Collatz.Affine.two_pow_mul_iterate
#print axioms Collatz.Affine.numer_add
#print axioms Collatz.Affine.numer_eq_sum
#print axioms Collatz.Affine.eq_of_numer_modEq
#print axioms Collatz.Affine.eq_of_parity_eq
#print axioms Collatz.Affine.iterate_add_two_pow_mul
#print axioms Collatz.Affine.three_mul_numer_le_of_depthMin
#print axioms Collatz.Affine.three_mul_gap_le
#print axioms Collatz.Fourier.sum_concat
#print axioms Collatz.Fourier.A_concat
#print axioms Collatz.Fourier.G_concat
#print axioms Collatz.Fourier.B_concat
#print axioms Collatz.Fourier.B_le_of_certificate
#print axioms Collatz.Fourier.isChar_e
#print axioms Collatz.Fourier.B_growth
#print axioms Collatz.Fourier.jensen_step
#print axioms Collatz.Fourier.potential_ge
#print axioms Collatz.Fourier.binary_input_of_certificate
#print axioms Collatz.Affine.oddCount_add
#print axioms Collatz.Affine.numer_eq_of_modEq
#print axioms Collatz.Fourier.countNorm_le_B
#eval Lean.versionString
#eval "SENTINEL-FINAL"
