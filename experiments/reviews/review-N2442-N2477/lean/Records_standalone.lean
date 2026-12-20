import Mathlib

/-! Prelude for standalone checking: verbatim copies of the declarations used from the project's
`Collatz/Statements.lean`, `Collatz/Cycles.lean` and `Collatz/Parity.lean`. In the repository these are
imports. -/

namespace Collatz

/-- The Collatz map: `n / 2` for even `n`, `3n + 1` for odd `n`. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The shortcut ("Terras") map: `n / 2` for even `n`, `(3n + 1) / 2` for odd `n`. -/
def T₁ (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The stopping time: the first `k ≥ 1` with `T^[k] n < n`, or `⊤` if there is none. -/
noncomputable def stoppingTime (n : ℕ) : ℕ∞ :=
  open Classical in
  if h : ∃ k : ℕ, 0 < k ∧ T^[k] n < n then (Nat.find h : ℕ∞) else ⊤

/-- Natural density one: the proportion of `n < N` satisfying `P` tends to 1. -/
def NaturalDensityOne (P : ℕ → Prop) [DecidablePred P] : Prop :=
  Filter.Tendsto (fun N : ℕ => (((Finset.range N).filter P).card : ℝ) / N) Filter.atTop (nhds 1)

/-- **Terras (1976), Everett (1977) (known).** Almost every `n`, in natural density, has a finite stopping time. -/
def TerrasEverett : Prop :=
  open Classical in NaturalDensityOne fun n => stoppingTime n < ⊤

namespace Cycles
open Finset Real

/-- `K`: the number of odd values among `n, T₁ n, …, T₁^[L-1] n` (each `x % 2` is 0 or 1). -/
def oddCount (n L : ℕ) : ℕ := ∑ i ∈ range L, T₁^[i] n % 2

/-- [A0a] -/
lemma T₁_even {n : ℕ} (h : n % 2 = 0) : T₁ n = n / 2 := by simp [T₁, h]

/-- [A0b] -/
lemma T₁_odd {n : ℕ} (h : n % 2 = 1) : T₁ n = (3 * n + 1) / 2 := by simp [T₁, h]

/-- [A3] -/
lemma cast_T₁_even {n : ℕ} (h : n % 2 = 0) : ((T₁ n : ℕ) : ℝ) = (n : ℝ) / 2 := by
  rw [T₁_even h]
  have h1 : n / 2 * 2 = n := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)
  have h2 : ((n / 2 : ℕ) : ℝ) * 2 = n := by exact_mod_cast h1
  linarith

/-- [A4] -/
lemma cast_T₁_odd {n : ℕ} (h : n % 2 = 1) : ((T₁ n : ℕ) : ℝ) = (3 * (n : ℝ) + 1) / 2 := by
  rw [T₁_odd h]
  have h1 : (3 * n + 1) / 2 * 2 = 3 * n + 1 := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (by omega))
  have h2 : (((3 * n + 1) / 2 : ℕ) : ℝ) * 2 = 3 * (n : ℝ) + 1 := by exact_mod_cast h1
  linarith

/-- [A5] One step of `T₁` is one or two steps of `T`. -/
lemma exists_iterate_T_eq_T₁ (n : ℕ) : ∃ j, 0 < j ∧ T^[j] n = T₁ n := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · exact ⟨1, by norm_num, by simp [T, T₁, h]⟩
  · have h3 : (3 * n + 1) % 2 = 0 := by omega
    refine ⟨2, by norm_num, ?_⟩
    simp [T, T₁, h, h3]

/-- [A6] The `T₁`-orbit is a subsequence of the `T`-orbit. -/
lemma exists_iterate_T_eq_iterate_T₁ (k n : ℕ) : ∃ j, k ≤ j ∧ T^[j] n = T₁^[k] n := by
  induction k with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ k ih =>
    obtain ⟨j, hj, e⟩ := ih
    obtain ⟨i, hi, e'⟩ := exists_iterate_T_eq_T₁ (T₁^[k] n)
    refine ⟨i + j, by omega, ?_⟩
    rw [Function.iterate_add_apply, e, e', Function.iterate_succ_apply']

/-- [B0a] -/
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
# Terras (1976) and Everett (1977): almost every number has a finite stopping time

This file proves the project's target statement `Collatz.TerrasEverett` (`Collatz/Statements.lean`): the set of
`n` whose Collatz orbit eventually falls below `n` has natural density one.

The proof is elementary and uses only the exact arithmetic of `Collatz/Affine.lean`.

* `parity_add_two_pow`: the two lifts `r` and `r + 2 ^ k` of a residue modulo `2 ^ k` have opposite parities at
  step `k`. So the `2 ^ (k + 1)` residues split into pairs whose odd counts are `c` and `c + 1`
  (`sum_oddCount_succ`).
* `sum_weight`: `∑ a ^ c * b ^ (k - c) = (a + b) ^ k` over the residues below `2 ^ k`, `c` the odd count: the odd
  count is binomially distributed.
* `sum_sq_oddCount`: `∑ (2 c - k) ^ 2 = k * 2 ^ k`, the variance.
* `card_bad_mul_le`: Chebyshev. At most `16 * 2 ^ k / k` residues have more than `5 k / 8` odd steps.
* `iterate_lt_of_contracting`: if `3 ^ c < 2 ^ k` for the residue of `n ≥ 3 ^ k`, then `T₁^[k] n < n`.
  Residues with at most `5 k / 8` odd steps qualify, because `3 ^ 5 < 2 ^ 8`.
* `naturalDensityOne_of_residues`: a property that holds for all large `n` outside at most `16 * 2 ^ k / k`
  residues modulo `2 ^ k`, for every `k`, has natural density one.
* `terrasEverett : TerrasEverett`.
-/

namespace Collatz
namespace Terras

open Finset Filter Topology Collatz.Cycles Collatz.Affine

/-! ## Pairs of lifts -/

/-- The lifts `r` and `r + 2 ^ k` of a residue have opposite parities at step `k`. -/
lemma parity_add_two_pow (k r : ℕ) : T₁^[k] (r + 2 ^ k) % 2 = 1 - T₁^[k] r % 2 := by
  have h := iterate_add_two_pow_mul r 1 k
  simp only [mul_one] at h
  have h3 : 3 ^ oddCount r k % 2 = 1 := by simp [Nat.pow_mod]
  rw [h]
  omega

/-- Summing a function of the odd count of `k + 1` steps over the residues below `2 ^ (k + 1)`: each residue
`r` below `2 ^ k` contributes its two lifts, with odd counts `c` and `c + 1`. -/
lemma sum_oddCount_succ {M : Type*} [AddCommMonoid M] (k : ℕ) (Φ : ℕ → M) :
    ∑ u ∈ range (2 ^ (k + 1)), Φ (oddCount u (k + 1)) =
      ∑ r ∈ range (2 ^ k), (Φ (oddCount r k) + Φ (oddCount r k + 1)) := by
  have e : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  rw [e, sum_range_add, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  have hmod : 2 ^ k + r ≡ r [MOD 2 ^ k] := by unfold Nat.ModEq; simp
  have hc : oddCount (2 ^ k + r) k = oddCount r k := oddCount_eq_of_modEq hmod
  have hp := parity_add_two_pow k r
  rw [Nat.add_comm r (2 ^ k)] at hp
  rw [oddCount_succ, oddCount_succ, hc, hp]
  rcases Nat.mod_two_eq_zero_or_one (T₁^[k] r) with h | h
  · rw [h, Nat.sub_zero, Nat.add_zero]
  · rw [h, Nat.sub_self, Nat.add_zero]
    exact add_comm _ _

/-- **The odd count is binomially distributed.** Over the residues below `2 ^ k`,
`∑ a ^ c * b ^ (k - c) = (a + b) ^ k`, where `c` is the number of odd steps among the first `k`. -/
theorem sum_weight (a b k : ℕ) :
    ∑ r ∈ range (2 ^ k), a ^ oddCount r k * b ^ (k - oddCount r k) = (a + b) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_oddCount_succ k (fun c => a ^ c * b ^ (k + 1 - c)), pow_succ, ← ih, sum_mul]
    refine sum_congr rfl fun r _ => ?_
    have hc := oddCount_le r k
    have e1 : k + 1 - oddCount r k = (k - oddCount r k) + 1 := by omega
    have e2 : k + 1 - (oddCount r k + 1) = k - oddCount r k := by omega
    rw [e1, e2, pow_succ, pow_succ]
    ring

/-- At most `(N / M + 1) * |R|` numbers below `N` have their residue modulo `M` in `R`. -/
lemma card_filter_mod_mem_le (M : ℕ) (R : Finset ℕ) (N : ℕ) :
    ((range N).filter (fun n => n % M ∈ R)).card ≤ (N / M + 1) * R.card := by
  have hle : ((range N).filter (fun n => n % M ∈ R)).card ≤ (range (N / M + 1) ×ˢ R).card := by
    refine card_le_card_of_injOn (fun n => (n / M, n % M)) ?_ ?_
    · intro n hn
      have hn' := mem_filter.mp hn
      refine mem_product.mpr ⟨mem_range.mpr ?_, hn'.2⟩
      have hdiv : n / M ≤ N / M := Nat.div_le_div_right (le_of_lt (mem_range.mp hn'.1))
      show n / M < N / M + 1
      omega
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      calc a = M * (a / M) + a % M := (Nat.div_add_mod a M).symm
        _ = M * (b / M) + b % M := by rw [hab.1, hab.2]
        _ = b := Nat.div_add_mod b M
  rwa [card_product, card_range] at hle

end Terras
end Collatz


/-!
# Records of the multiplier, and Hoeffding's bound for parity words

This file proves, with explicit constants, §1 and §2 of the map finding N2442 ("The group of a typical start at
every date and the entropy of the endpoint"): the count of the starts that fail a record test, and the
behaviour of the height of every other start. It uses only the exact arithmetic of `Collatz/Affine.lean` and
the pairing of lifts from `Collatz/Terras.lean`.

Notation. `T₁` is the shortcut map, `k = oddCount x L` the number of odd inputs among the first `L`, and
`H = 2 ^ L / 3 ^ k` the inverse multiplier. Date `L` is a *record* of the start `x` when `H` is at least as large
as at every earlier date (`IsRecord`).

* `sum_pow_oddCount`: over the residues below `2 ^ k`, `∑ x ^ c * y ^ (k - c) = (x + y) ^ k` in any commutative
  semiring (`c` the odd count). `sum_exp_dev` is the case `x = exp s`, `y = exp (-s)`.
* `card_abs_dev_mul_exp_le`: **Hoeffding.** At most `2 * 2 ^ k * exp (-a ^ 2 / (2 k))` residues below `2 ^ k`
  have `|2 c - k| ≥ a`.
* `card_some_prefix_dev_mul_exp_le`: the same for some prefix `1 ≤ l ≤ n` of the first `n` parities, with the
  factor `n` from the union bound. This is the "fair-coin Hoeffding bound and a union over prefixes" of N2442 §1.
* `IsRecord.three_mul_value_le`: at a record, `3 * 2 ^ L * T₁^[L] x ≤ 3 * 3 ^ k * x + k * 2 ^ L`.
* `card_record_fiber_le`: at most `k * 2 ^ L / (3 * 3 ^ k) + 1` starts have a record at date `L` with odd count
  `k` and value `z` there. This is the "at most `1 + i H / 3` possible original starts" of N2442 §1.
* `card_recordFail_mul_exp_le`: for one date `L`, one odd count `k` and the window `n` with
  `2 ^ n ≤ 2 ^ b * 3 ^ k / 2 ^ L < 2 ^ (n + 1)`, the number of starts below `2 ^ b` with that record whose next
  `n` parities leave the band `|2 Δc - l| < a` is at most `2 n (L + 4) (L + 1) 2 ^ b * exp (-a ^ 2 / (2 n))`.
* `card_failSomeRecordTest_mul_exp_le`: **N2442 §1.** The number of starts below `2 ^ b` that fail the test at
  some record of date at most `Lmax` is at most `2 b (Lmax + 1) ^ 3 (Lmax + 4) 2 ^ b * exp (-2 u)`.
* `isRecord_iff_height`, `window_iff`: with `h_i = i - k_i log₂ 3` and `R = b - h_i`, a record is a running
  maximum of `h`, and the window is `n = ⌊R⌋`. So the set counted above contains every start that fails the
  test `|Δc - l / 2| ≤ √(u R)` of N2442 (3) (`passesTests_of_notMem`).
* `block_step`: one block of N2442 §2. At a record with `R > 400 u ≥ 400` whose test holds, the largest height
  in the next `⌊R⌋` dates is a new record with `0 ≤ R' < 0.88 R`.
* `exists_final_record`: **N2442 §2, (4).** A start that passes its tests has a record `τ ≤ 9 b` with
  `b - 400 u ≤ h_τ ≤ b`, and `h_j ≤ b`, `|h_j - d j| ≤ 26 √(b u)` for every `j ≤ τ`.
* `typical_height_walk`: **N2442 §§1–2 together**, the form used by N2477 §2: outside at most
  `2 b (9 b + 1) ^ 3 (9 b + 4) 2 ^ b exp (-2 u)` starts, the conclusion of `exists_final_record` holds and
  `T₁^[τ] x < 2 ^ (400 u) + 3 b`.

Not in this file: N2442 §3, the passage from the height walk to the sizes of the groups `N_i` and `J_i`.
-/

namespace Collatz
namespace Records

open Finset Collatz.Cycles Collatz.Affine Collatz.Terras

/-! ## The exponential moment of the odd count -/

/-- **The odd count is binomially distributed**, in any commutative semiring: over the residues below `2 ^ k`,
`∑ x ^ c * y ^ (k - c) = (x + y) ^ k`. -/
theorem sum_pow_oddCount {R : Type*} [CommSemiring R] (x y : R) (k : ℕ) :
    ∑ r ∈ range (2 ^ k), x ^ oddCount r k * y ^ (k - oddCount r k) = (x + y) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_oddCount_succ k (fun c => x ^ c * y ^ (k + 1 - c)), pow_succ, ← ih, sum_mul]
    refine sum_congr rfl fun r _ => ?_
    have hc := oddCount_le r k
    have e1 : k + 1 - oddCount r k = (k - oddCount r k) + 1 := by omega
    have e2 : k + 1 - (oddCount r k + 1) = k - oddCount r k := by omega
    rw [e1, e2, pow_succ, pow_succ]
    ring

/-- The exponential moment of the signed count `2 c - k`. -/
theorem sum_exp_dev (s : ℝ) (k : ℕ) :
    ∑ r ∈ range (2 ^ k), Real.exp (s * (2 * (oddCount r k : ℝ) - k)) = (2 * Real.cosh s) ^ k := by
  have h := sum_pow_oddCount (Real.exp s) (Real.exp (-s)) k
  have hc : Real.exp s + Real.exp (-s) = 2 * Real.cosh s := by rw [Real.cosh_eq]; ring
  rw [hc] at h
  rw [← h]
  refine sum_congr rfl fun r _ => ?_
  have hle := oddCount_le r k
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  rw [Nat.cast_sub hle]
  ring

/-- Markov's inequality for the exponential moment. -/
lemma card_mul_exp_le_aux (k : ℕ) (s t : ℝ) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ r, P r → t ≤ s * (2 * (oddCount r k : ℝ) - k)) :
    (((range (2 ^ k)).filter P).card : ℝ) * Real.exp t ≤ 2 ^ k * Real.exp (k * s ^ 2 / 2) := by
  have hcosh : (2 * Real.cosh s) ^ k ≤ 2 ^ k * Real.exp (k * s ^ 2 / 2) := by
    have h1 : Real.cosh s ≤ Real.exp (s ^ 2 / 2) := Real.cosh_le_exp_half_sq s
    have h0 : (0 : ℝ) ≤ 2 * Real.cosh s := by have := Real.cosh_pos s; linarith
    calc (2 * Real.cosh s) ^ k ≤ (2 * Real.exp (s ^ 2 / 2)) ^ k :=
          pow_le_pow_left₀ h0 (by linarith) k
      _ = 2 ^ k * Real.exp (k * s ^ 2 / 2) := by
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2
          ring
  calc (((range (2 ^ k)).filter P).card : ℝ) * Real.exp t
      = ∑ _r ∈ (range (2 ^ k)).filter P, Real.exp t := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ r ∈ (range (2 ^ k)).filter P, Real.exp (s * (2 * (oddCount r k : ℝ) - k)) :=
        sum_le_sum fun r hr => Real.exp_le_exp.mpr (hP r (mem_filter.mp hr).2)
    _ ≤ ∑ r ∈ range (2 ^ k), Real.exp (s * (2 * (oddCount r k : ℝ) - k)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => (Real.exp_pos _).le)
    _ = (2 * Real.cosh s) ^ k := sum_exp_dev s k
    _ ≤ 2 ^ k * Real.exp (k * s ^ 2 / 2) := hcosh

/-- The optimal tilt `s = a / k` gives the exponent `a ^ 2 / (2 k)`. -/
lemma exp_shift (k : ℕ) (a : ℝ) : a / k * a - k * (a / k) ^ 2 / 2 = a ^ 2 / (2 * k) := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; simp
  · have hk : (k : ℝ) ≠ 0 := by positivity
    field_simp
    ring

lemma mul_exp_le_of_le {c N t w v : ℝ} (h : c * Real.exp t ≤ N * Real.exp w) (hv : t - w = v) :
    c * Real.exp v ≤ N := by
  have hpos : 0 < Real.exp (-w) := Real.exp_pos _
  have h2 := mul_le_mul_of_nonneg_right h hpos.le
  have e1 : c * Real.exp t * Real.exp (-w) = c * Real.exp v := by
    rw [mul_assoc, ← Real.exp_add, ← sub_eq_add_neg, hv]
  have e2 : N * Real.exp w * Real.exp (-w) = N := by
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [e1, e2] at h2
  exact h2

/-! ## Hoeffding's bound over a complete residue system -/

/-- Upper tail: at most `2 ^ k * exp (-a ^ 2 / (2 k))` residues have `2 c ≥ k + a`. -/
theorem card_upper_mul_exp_le (k : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    (((range (2 ^ k)).filter (fun r => (k : ℝ) + a ≤ 2 * (oddCount r k : ℝ))).card : ℝ)
      * Real.exp (a ^ 2 / (2 * k)) ≤ 2 ^ k := by
  have hs0 : 0 ≤ a / (k : ℝ) := div_nonneg ha (Nat.cast_nonneg k)
  have h := card_mul_exp_le_aux k (a / k) (a / k * a)
    (fun r => (k : ℝ) + a ≤ 2 * (oddCount r k : ℝ))
    (fun r hr => mul_le_mul_of_nonneg_left (by linarith) hs0)
  exact mul_exp_le_of_le h (exp_shift k a)

/-- Lower tail: at most `2 ^ k * exp (-a ^ 2 / (2 k))` residues have `2 c ≤ k - a`. -/
theorem card_lower_mul_exp_le (k : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    (((range (2 ^ k)).filter (fun r => 2 * (oddCount r k : ℝ) + a ≤ k)).card : ℝ)
      * Real.exp (a ^ 2 / (2 * k)) ≤ 2 ^ k := by
  have hs0 : 0 ≤ a / (k : ℝ) := div_nonneg ha (Nat.cast_nonneg k)
  have h := card_mul_exp_le_aux k (-(a / k)) (a / k * a)
    (fun r => 2 * (oddCount r k : ℝ) + a ≤ k)
    (fun r hr => by
      have h1 : a / (k : ℝ) * a ≤ a / (k : ℝ) * ((k : ℝ) - 2 * (oddCount r k : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hs0
      have h2 : -(a / (k : ℝ)) * (2 * (oddCount r k : ℝ) - k)
          = a / (k : ℝ) * ((k : ℝ) - 2 * (oddCount r k : ℝ)) := by ring
      rw [h2]
      exact h1)
  rw [neg_sq] at h
  exact mul_exp_le_of_le h (exp_shift k a)

/-- **Hoeffding's bound for parity words.** Among the residues below `2 ^ k`, at most
`2 * 2 ^ k * exp (-a ^ 2 / (2 k))` have an odd count `c` with `|2 c - k| ≥ a`. -/
theorem card_abs_dev_mul_exp_le (k : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    (((range (2 ^ k)).filter (fun r => a ≤ |2 * (oddCount r k : ℝ) - k|)).card : ℝ)
      * Real.exp (a ^ 2 / (2 * k)) ≤ 2 * 2 ^ k := by
  have hsub : (range (2 ^ k)).filter (fun r => a ≤ |2 * (oddCount r k : ℝ) - k|) ⊆
      (range (2 ^ k)).filter (fun r => (k : ℝ) + a ≤ 2 * (oddCount r k : ℝ)) ∪
      (range (2 ^ k)).filter (fun r => 2 * (oddCount r k : ℝ) + a ≤ k) := by
    intro r hr
    rw [mem_filter] at hr
    rw [mem_union, mem_filter, mem_filter]
    rcases le_abs'.mp hr.2 with h | h
    · right; exact ⟨hr.1, by linarith⟩
    · left; exact ⟨hr.1, by linarith⟩
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  have hU := card_upper_mul_exp_le k a ha
  have hL := card_lower_mul_exp_le k a ha
  have hE : 0 ≤ Real.exp (a ^ 2 / (2 * k)) := (Real.exp_pos _).le
  have hcard' : (((range (2 ^ k)).filter (fun r => a ≤ |2 * (oddCount r k : ℝ) - k|)).card : ℝ) ≤
      (((range (2 ^ k)).filter (fun r => (k : ℝ) + a ≤ 2 * (oddCount r k : ℝ))).card : ℝ) +
      (((range (2 ^ k)).filter (fun r => 2 * (oddCount r k : ℝ) + a ≤ k)).card : ℝ) := by
    exact_mod_cast hcard
  linarith [mul_le_mul_of_nonneg_right hcard' hE]

/-! ## Prefixes -/

/-- A function of period `2 ^ l` sums over `2 ^ (l + m)` consecutive residues to `2 ^ m` times one period. -/
lemma sum_range_two_pow_add {M : Type*} [AddCommMonoid M] (f : ℕ → M) (l : ℕ)
    (hf : ∀ r, f (r + 2 ^ l) = f r) (m : ℕ) :
    ∑ r ∈ range (2 ^ (l + m)), f r = 2 ^ m • ∑ r ∈ range (2 ^ l), f r := by
  have hmul : ∀ q r, f (r + q * 2 ^ l) = f r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [add_mul, one_mul, ← Nat.add_assoc, hf, ih]
  induction m with
  | zero => simp
  | succ m ih =>
    have e : 2 ^ (l + (m + 1)) = 2 ^ (l + m) + 2 ^ (l + m) := by ring
    have h2 : ∑ x ∈ range (2 ^ (l + m)), f (2 ^ (l + m) + x) = ∑ x ∈ range (2 ^ (l + m)), f x := by
      refine sum_congr rfl fun x _ => ?_
      have e2 : 2 ^ (l + m) + x = x + 2 ^ m * 2 ^ l := by ring
      rw [e2]
      exact hmul _ _
    rw [e, sum_range_add, h2, ih, pow_succ, mul_two, add_nsmul]

lemma card_filter_two_pow_add (P : ℕ → Prop) [DecidablePred P] (l : ℕ)
    (hP : ∀ r, P (r + 2 ^ l) ↔ P r) (m : ℕ) :
    ((range (2 ^ (l + m))).filter P).card = 2 ^ m * ((range (2 ^ l)).filter P).card := by
  have h := sum_range_two_pow_add (fun r => if P r then (1 : ℕ) else 0) l
    (fun r => by simp only [hP r]) m
  rw [card_filter, card_filter, h, smul_eq_mul]

/-- Hoeffding's bound for the prefix of length `l` of the first `n` parities, counted modulo `2 ^ n`. -/
theorem card_prefix_dev_mul_exp_le {n l : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) (a : ℝ) (ha : 0 ≤ a) :
    (((range (2 ^ n)).filter (fun r => a ≤ |2 * (oddCount r l : ℝ) - l|)).card : ℝ)
      * Real.exp (a ^ 2 / (2 * n)) ≤ 2 * 2 ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hln
  have hper : ∀ r, (a ≤ |2 * (oddCount (r + 2 ^ l) l : ℝ) - l|) ↔ (a ≤ |2 * (oddCount r l : ℝ) - l|) := by
    intro r
    have h : oddCount (r + 2 ^ l) l = oddCount r l :=
      oddCount_eq_of_modEq (by unfold Nat.ModEq; simp)
    rw [h]
  rw [card_filter_two_pow_add (fun r => a ≤ |2 * (oddCount r l : ℝ) - l|) l hper m]
  have h := card_abs_dev_mul_exp_le l a ha
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hexp : Real.exp (a ^ 2 / (2 * ((l + m : ℕ) : ℝ))) ≤ Real.exp (a ^ 2 / (2 * (l : ℝ))) := by
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_left (sq_nonneg a) (by positivity)
    push_cast
    linarith
  have hc0 : (0 : ℝ) ≤ (((range (2 ^ l)).filter (fun r => a ≤ |2 * (oddCount r l : ℝ) - l|)).card : ℝ) :=
    Nat.cast_nonneg _
  have h3 : (((range (2 ^ l)).filter (fun r => a ≤ |2 * (oddCount r l : ℝ) - l|)).card : ℝ)
      * Real.exp (a ^ 2 / (2 * ((l + m : ℕ) : ℝ))) ≤ 2 * 2 ^ l :=
    (mul_le_mul_of_nonneg_left hexp hc0).trans h
  have h4 : (0 : ℝ) ≤ 2 ^ m := by positivity
  calc ((2 ^ m * ((range (2 ^ l)).filter (fun r => a ≤ |2 * (oddCount r l : ℝ) - l|)).card : ℕ) : ℝ)
        * Real.exp (a ^ 2 / (2 * ((l + m : ℕ) : ℝ)))
      = 2 ^ m * ((((range (2 ^ l)).filter (fun r => a ≤ |2 * (oddCount r l : ℝ) - l|)).card : ℝ)
        * Real.exp (a ^ 2 / (2 * ((l + m : ℕ) : ℝ)))) := by push_cast; ring
    _ ≤ 2 ^ m * (2 * 2 ^ l) := mul_le_mul_of_nonneg_left h3 h4
    _ = 2 * 2 ^ (l + m) := by ring

/-- `Finset.filter` with the classical decision procedure, so that sets cut out by real inequalities and
unbounded quantifiers can be named without carrying a decidability instance. -/
noncomputable def cfilter (s : Finset ℕ) (p : ℕ → Prop) : Finset ℕ :=
  @Finset.filter ℕ p (Classical.decPred p) s

lemma mem_cfilter {s : Finset ℕ} {p : ℕ → Prop} {x : ℕ} : x ∈ cfilter s p ↔ x ∈ s ∧ p x :=
  @Finset.mem_filter ℕ p (Classical.decPred p) s x

/-- Residues below `2 ^ n` whose parity word leaves the band `|2 c - l| < a` at some prefix `1 ≤ l ≤ n`. -/
noncomputable def badResidues (n : ℕ) (a : ℝ) : Finset ℕ :=
  cfilter (range (2 ^ n)) (fun r => ∃ l ∈ Icc 1 n, a ≤ |2 * (oddCount r l : ℝ) - l|)

lemma mem_badResidues {n : ℕ} {a : ℝ} {r : ℕ} :
    r ∈ badResidues n a ↔ r < 2 ^ n ∧ ∃ l ∈ Icc 1 n, a ≤ |2 * (oddCount r l : ℝ) - l| := by
  unfold badResidues
  rw [mem_cfilter, mem_range]

/-- **Hoeffding with a union over prefixes** (N2442 §1): at most `2 n 2 ^ n exp (-a ^ 2 / (2 n))` residues
below `2 ^ n` leave the band at some prefix. -/
theorem card_badResidues_mul_exp_le (n : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    ((badResidues n a).card : ℝ) * Real.exp (a ^ 2 / (2 * n)) ≤ 2 * n * 2 ^ n := by
  have hsub : badResidues n a ⊆
      (Icc 1 n).biUnion (fun l => (range (2 ^ n)).filter (fun r => a ≤ |2 * (oddCount r l : ℝ) - l|)) := by
    intro r hr
    obtain ⟨hr1, l, hl, hbad⟩ := mem_badResidues.mp hr
    exact mem_biUnion.mpr ⟨l, hl, mem_filter.mpr ⟨mem_range.mpr hr1, hbad⟩⟩
  have hcard := (card_le_card hsub).trans card_biUnion_le
  have hE : 0 ≤ Real.exp (a ^ 2 / (2 * n)) := (Real.exp_pos _).le
  have hcast : ((badResidues n a).card : ℝ) ≤
      ∑ l ∈ Icc 1 n, (((range (2 ^ n)).filter (fun r => a ≤ |2 * (oddCount r l : ℝ) - l|)).card : ℝ) := by
    exact_mod_cast hcard
  calc ((badResidues n a).card : ℝ) * Real.exp (a ^ 2 / (2 * n))
      ≤ (∑ l ∈ Icc 1 n, (((range (2 ^ n)).filter (fun r => a ≤ |2 * (oddCount r l : ℝ) - l|)).card : ℝ))
          * Real.exp (a ^ 2 / (2 * n)) := mul_le_mul_of_nonneg_right hcast hE
    _ = ∑ l ∈ Icc 1 n, (((range (2 ^ n)).filter (fun r => a ≤ |2 * (oddCount r l : ℝ) - l|)).card : ℝ)
          * Real.exp (a ^ 2 / (2 * n)) := sum_mul _ _ _
    _ ≤ ∑ _l ∈ Icc 1 n, (2 * 2 ^ n : ℝ) := sum_le_sum fun l hl => by
        have h := mem_Icc.mp hl
        exact card_prefix_dev_mul_exp_le h.1 h.2 a ha
    _ = 2 * n * 2 ^ n := by
        rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        ring

/-! ## Records -/

/-- Date `L` is a **record** of the start `n`: the inverse multiplier `H = 2 ^ L / 3 ^ k` is at least as large
as at every earlier date. Written without division: `3 ^ (k_L - k_i) * 2 ^ i ≤ 2 ^ L` for every `i ≤ L`. -/
def IsRecord (n L : ℕ) : Prop := ∀ i ≤ L, 3 ^ (oddCount n L - oddCount n i) * 2 ^ i ≤ 2 ^ L

/-- The definition is the running maximum of `H_i = 2 ^ i / 3 ^ (k_i)`, cross-multiplied. -/
theorem isRecord_iff (n L : ℕ) :
    IsRecord n L ↔ ∀ i ≤ L, 2 ^ i * 3 ^ oddCount n L ≤ 2 ^ L * 3 ^ oddCount n i := by
  unfold IsRecord
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  have hmono := oddCount_mono n hi
  have hsplit : 3 ^ oddCount n L = 3 ^ (oddCount n L - oddCount n i) * 3 ^ oddCount n i := by
    rw [← pow_add, Nat.sub_add_cancel hmono]
  have hpos : 0 < 3 ^ oddCount n i := by positivity
  rw [hsplit]
  constructor
  · intro h
    calc 2 ^ i * (3 ^ (oddCount n L - oddCount n i) * 3 ^ oddCount n i)
        = (3 ^ (oddCount n L - oddCount n i) * 2 ^ i) * 3 ^ oddCount n i := by ring
      _ ≤ 2 ^ L * 3 ^ oddCount n i := Nat.mul_le_mul_right _ h
  · intro h
    have h' : (3 ^ (oddCount n L - oddCount n i) * 2 ^ i) * 3 ^ oddCount n i
        ≤ 2 ^ L * 3 ^ oddCount n i := by
      calc (3 ^ (oddCount n L - oddCount n i) * 2 ^ i) * 3 ^ oddCount n i
          = 2 ^ i * (3 ^ (oddCount n L - oddCount n i) * 3 ^ oddCount n i) := by ring
        _ ≤ 2 ^ L * 3 ^ oddCount n i := h
    exact Nat.le_of_mul_le_mul_right h' hpos

/-- At a record `H ≥ 1`, that is `3 ^ k ≤ 2 ^ L`. -/
lemma IsRecord.three_pow_le {n L : ℕ} (h : IsRecord n L) : 3 ^ oddCount n L ≤ 2 ^ L := by
  have h0 := h 0 (Nat.zero_le L)
  simpa using h0

/-- At a record the numerator is at most a third per odd step: `3 F ≤ k 2 ^ L`. -/
theorem IsRecord.three_mul_numer_le {n L : ℕ} (h : IsRecord n L) :
    3 * numer n L ≤ oddCount n L * 2 ^ L := three_mul_numer_le_of_depthMin L n h

/-- **The value at a record** (N2442 (2) at a record): `H z - x ≤ k H / 3`, cleared of denominators. -/
theorem IsRecord.three_mul_value_le {n L : ℕ} (h : IsRecord n L) :
    3 * (2 ^ L * T₁^[L] n) ≤ 3 * (3 ^ oddCount n L * n) + oddCount n L * 2 ^ L := by
  have h1 := h.three_mul_numer_le
  rw [two_pow_mul_iterate]
  linarith

/-- A set of naturals whose pairwise gaps are at most `D` has at most `D + 1` elements. -/
lemma card_le_of_gap (S : Finset ℕ) (D : ℕ) (h : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → y - x ≤ D) :
    S.card ≤ D + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hsub : S ⊆ Icc (S.min' hne) (S.min' hne + D) := by
      intro y hy
      have h1 : S.min' hne ≤ y := min'_le S y hy
      have h2 := h _ (min'_mem S hne) y hy h1
      exact mem_Icc.mpr ⟨h1, by omega⟩
    calc S.card ≤ (Icc (S.min' hne) (S.min' hne + D)).card := card_le_card hsub
      _ = D + 1 := by rw [Nat.card_Icc]; omega

/-- Starts below `N` with a record at date `L`, odd count `k` and value `z` there. -/
noncomputable def recordFiber (N L k z : ℕ) : Finset ℕ :=
  cfilter (range N) (fun x => IsRecord x L ∧ oddCount x L = k ∧ T₁^[L] x = z)

lemma mem_recordFiber {N L k z x : ℕ} :
    x ∈ recordFiber N L k z ↔ x < N ∧ IsRecord x L ∧ oddCount x L = k ∧ T₁^[L] x = z := by
  unfold recordFiber
  rw [mem_cfilter, mem_range]

/-- **Few starts share a record.** At most `k 2 ^ L / (3 * 3 ^ k) + 1` starts have a record at date `L` with
odd count `k` and value `z`: they lie in an interval of length `k H / 3`. -/
theorem card_recordFiber_le (N L k z : ℕ) :
    (recordFiber N L k z).card ≤ k * 2 ^ L / (3 * 3 ^ k) + 1 := by
  apply card_le_of_gap
  intro x hx y hy hxy
  obtain ⟨_, hxr, hxk, hxz⟩ := mem_recordFiber.mp hx
  obtain ⟨_, _, hyk, hyz⟩ := mem_recordFiber.mp hy
  have hpos : 0 < 3 * 3 ^ k := by positivity
  rw [Nat.le_div_iff_mul_le hpos]
  have ax := two_pow_mul_iterate x L
  have ay := two_pow_mul_iterate y L
  rw [hxk, hxz] at ax
  rw [hyk, hyz] at ay
  have hF := hxr.three_mul_numer_le
  rw [hxk] at hF
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
  rw [Nat.add_sub_cancel_left]
  have e : 3 ^ k * (x + d) = 3 ^ k * x + 3 ^ k * d := Nat.mul_add _ _ _
  rw [e] at ay
  have h1 : 3 ^ k * d ≤ numer x L := by omega
  calc d * (3 * 3 ^ k) = 3 * (3 ^ k * d) := by ring
    _ ≤ 3 * numer x L := Nat.mul_le_mul_left 3 h1
    _ ≤ k * 2 ^ L := hF

/-! ## The test at one record (N2442 §1) -/

/-- Starts below `2 ^ b` with a record at date `L` and odd count `k` there, whose next `n` parities leave the
band `|2 Δc - l| < a` at some prefix `1 ≤ l ≤ n`. -/
noncomputable def recordFail (b L k n : ℕ) (a : ℝ) : Finset ℕ :=
  cfilter (range (2 ^ b)) (fun x => IsRecord x L ∧ oddCount x L = k ∧
    ∃ l ∈ Icc 1 n, a ≤ |2 * ((oddCount x (L + l) : ℝ) - k) - l|)

lemma mem_recordFail {b L k n : ℕ} {a : ℝ} {x : ℕ} :
    x ∈ recordFail b L k n a ↔ x < 2 ^ b ∧ IsRecord x L ∧ oddCount x L = k ∧
      ∃ l ∈ Icc 1 n, a ≤ |2 * ((oddCount x (L + l) : ℝ) - k) - l| := by
  unfold recordFail
  rw [mem_cfilter, mem_range]

lemma recordFail_zero (b L k : ℕ) (a : ℝ) : recordFail b L k 0 a = ∅ := by
  ext x
  constructor
  · intro hx
    obtain ⟨_, _, _, l, hl, _⟩ := mem_recordFail.mp hx
    have := mem_Icc.mp hl
    omega
  · intro hx
    simp at hx

/-- **The count for one date and one odd count** (N2442 §1). Let `2 ^ n ≤ 2 ^ b * 3 ^ k / 2 ^ L < 2 ^ (n + 1)`.
The starts below `2 ^ b` with a record at date `L` and odd count `k` whose next `n` parities leave the band of
half-width `a` number at most `2 n (L + 4) (L + 1) 2 ^ b exp (-a ^ 2 / (2 n))`. -/
theorem card_recordFail_mul_exp_le (b L k n : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (hlo : 2 ^ n * 2 ^ L ≤ 3 ^ k * 2 ^ b) (hhi : 3 ^ k * 2 ^ b < 2 * 2 ^ n * 2 ^ L) :
    ((recordFail b L k n a).card : ℝ) * Real.exp (a ^ 2 / (2 * n))
      ≤ 2 * n * ((L + 4) * (L + 1)) * 2 ^ b := by
  have hE : 0 ≤ Real.exp (a ^ 2 / (2 * n)) := (Real.exp_pos _).le
  rcases (recordFail b L k n a).eq_empty_or_nonempty with hempty | ⟨x0, hx0⟩
  · rw [hempty, card_empty, Nat.cast_zero, zero_mul]
    positivity
  obtain ⟨_, hx0r, hx0k, _⟩ := mem_recordFail.mp hx0
  have hkL : k ≤ L := hx0k ▸ oddCount_le x0 L
  have hH : 3 ^ k ≤ 2 ^ L := hx0k ▸ hx0r.three_pow_le
  have hP : 0 < 2 ^ n := by positivity
  -- the values at date `L` are few and have bad residues
  have himg : (recordFail b L k n a).image (T₁^[L]) ⊆
      (range (2 * 2 ^ n + k / 3 + 1)).filter (fun z => z % 2 ^ n ∈ badResidues n a) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    obtain ⟨hxb, hxr, hxk, l, hl, hbad⟩ := mem_recordFail.mp hx
    have hv := hxr.three_mul_value_le
    rw [hxk] at hv
    refine mem_filter.mpr ⟨mem_range.mpr ?_, mem_badResidues.mpr ⟨Nat.mod_lt _ hP, l, hl, ?_⟩⟩
    · have h1 : 3 ^ k * x < 3 ^ k * 2 ^ b := mul_lt_mul_of_pos_left hxb (by positivity)
      have h2 : 2 ^ L * (3 * T₁^[L] x) < 2 ^ L * (6 * 2 ^ n + k) := by
        calc 2 ^ L * (3 * T₁^[L] x) = 3 * (2 ^ L * T₁^[L] x) := by ring
          _ ≤ 3 * (3 ^ k * x) + k * 2 ^ L := hv
          _ < 3 * (3 ^ k * 2 ^ b) + k * 2 ^ L := by omega
          _ < 3 * (2 * 2 ^ n * 2 ^ L) + k * 2 ^ L := by omega
          _ = 2 ^ L * (6 * 2 ^ n + k) := by ring
      have h3 : 3 * T₁^[L] x < 6 * 2 ^ n + k := Nat.lt_of_mul_lt_mul_left h2
      omega
    · have hadd := oddCount_add x L l
      rw [hxk] at hadd
      have hmod : oddCount (T₁^[L] x % 2 ^ n) l = oddCount (T₁^[L] x) l := by
        apply oddCount_eq_of_modEq
        exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (mem_Icc.mp hl).2)
      rw [hmod]
      have hc : (oddCount x (L + l) : ℝ) - k = (oddCount (T₁^[L] x) l : ℝ) := by
        rw [hadd]
        push_cast
        ring
      rw [hc] at hbad
      exact hbad
  -- each value comes from few starts
  have hfib : ∀ z ∈ (recordFail b L k n a).image (T₁^[L]),
      ((recordFail b L k n a).filter (fun x => T₁^[L] x = z)).card ≤ k * 2 ^ L / (3 * 3 ^ k) + 1 := by
    intro z _
    refine (card_le_card ?_).trans (card_recordFiber_le (2 ^ b) L k z)
    intro x hx
    obtain ⟨hxF, hxz⟩ := mem_filter.mp hx
    obtain ⟨hxb, hxr, hxk, _⟩ := mem_recordFail.mp hxF
    exact mem_recordFiber.mpr ⟨hxb, hxr, hxk, hxz⟩
  have hcardF := card_le_mul_card_image (recordFail b L k n a) _ hfib
  have hZ := card_filter_mod_mem_le (2 ^ n) (badResidues n a) (2 * 2 ^ n + k / 3 + 1)
  have hdiv : (2 * 2 ^ n + k / 3 + 1) / 2 ^ n ≤ k / 3 + 3 := by
    apply Nat.div_le_of_le_mul
    have h1 : k / 3 ≤ 2 ^ n * (k / 3) := Nat.le_mul_of_pos_left _ hP
    calc 2 * 2 ^ n + k / 3 + 1 ≤ 2 ^ n * (k / 3) + 3 * 2 ^ n := by omega
      _ = 2 ^ n * (k / 3 + 3) := by ring
  have hnat : (recordFail b L k n a).card ≤
      (k * 2 ^ L / (3 * 3 ^ k) + 1) * ((k / 3 + 4) * (badResidues n a).card) := by
    refine hcardF.trans (Nat.mul_le_mul_left _ ?_)
    refine (card_le_card himg).trans (hZ.trans (Nat.mul_le_mul_right _ ?_))
    omega
  -- arithmetic of the window
  have hD : k * 2 ^ L / (3 * 3 ^ k) * 2 ^ n ≤ L * 2 ^ b := by
    have h1 : k * 2 ^ L / (3 * 3 ^ k) * (3 * 3 ^ k) ≤ k * 2 ^ L := Nat.div_mul_le_self _ _
    have h2 : 3 ^ k * (3 * (k * 2 ^ L / (3 * 3 ^ k) * 2 ^ n)) ≤ 3 ^ k * (k * 2 ^ b) := by
      calc 3 ^ k * (3 * (k * 2 ^ L / (3 * 3 ^ k) * 2 ^ n))
          = k * 2 ^ L / (3 * 3 ^ k) * (3 * 3 ^ k) * 2 ^ n := by ring
        _ ≤ k * 2 ^ L * 2 ^ n := Nat.mul_le_mul_right _ h1
        _ = k * (2 ^ n * 2 ^ L) := by ring
        _ ≤ k * (3 ^ k * 2 ^ b) := Nat.mul_le_mul_left _ hlo
        _ = 3 ^ k * (k * 2 ^ b) := by ring
    have h3 : 3 * (k * 2 ^ L / (3 * 3 ^ k) * 2 ^ n) ≤ k * 2 ^ b :=
      Nat.le_of_mul_le_mul_left h2 (by positivity)
    have h4 : k * 2 ^ b ≤ L * 2 ^ b := Nat.mul_le_mul_right _ hkL
    omega
  have hnb : 2 ^ n ≤ 2 ^ b := by
    have h1 : 2 ^ L * 2 ^ n ≤ 2 ^ L * 2 ^ b := by
      calc 2 ^ L * 2 ^ n = 2 ^ n * 2 ^ L := by ring
        _ ≤ 3 ^ k * 2 ^ b := hlo
        _ ≤ 2 ^ L * 2 ^ b := Nat.mul_le_mul_right _ hH
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  have hnat2 : (k * 2 ^ L / (3 * 3 ^ k) + 1) * 2 ^ n ≤ (L + 1) * 2 ^ b := by
    calc (k * 2 ^ L / (3 * 3 ^ k) + 1) * 2 ^ n = k * 2 ^ L / (3 * 3 ^ k) * 2 ^ n + 2 ^ n := by ring
      _ ≤ L * 2 ^ b + 2 ^ b := Nat.add_le_add hD hnb
      _ = (L + 1) * 2 ^ b := by ring
  have hk3 : k / 3 + 4 ≤ L + 4 := by omega
  have hB := card_badResidues_mul_exp_le n a ha
  have hcast : ((recordFail b L k n a).card : ℝ) ≤
      ((k * 2 ^ L / (3 * 3 ^ k) + 1 : ℕ) : ℝ) *
        (((k / 3 + 4 : ℕ) : ℝ) * ((badResidues n a).card : ℝ)) := by
    exact_mod_cast hnat
  have hk3' : ((k / 3 + 4 : ℕ) : ℝ) ≤ ((L + 4 : ℕ) : ℝ) := by exact_mod_cast hk3
  have hnat2' : (((k * 2 ^ L / (3 * 3 ^ k) + 1) * 2 ^ n : ℕ) : ℝ) ≤ (((L + 1) * 2 ^ b : ℕ) : ℝ) := by
    exact_mod_cast hnat2
  calc ((recordFail b L k n a).card : ℝ) * Real.exp (a ^ 2 / (2 * n))
      ≤ ((k * 2 ^ L / (3 * 3 ^ k) + 1 : ℕ) : ℝ) *
          (((k / 3 + 4 : ℕ) : ℝ) * ((badResidues n a).card : ℝ)) * Real.exp (a ^ 2 / (2 * n)) :=
        mul_le_mul_of_nonneg_right hcast hE
    _ = ((k * 2 ^ L / (3 * 3 ^ k) + 1 : ℕ) : ℝ) * ((k / 3 + 4 : ℕ) : ℝ) *
          (((badResidues n a).card : ℝ) * Real.exp (a ^ 2 / (2 * n))) := by ring
    _ ≤ ((k * 2 ^ L / (3 * 3 ^ k) + 1 : ℕ) : ℝ) * ((k / 3 + 4 : ℕ) : ℝ) * (2 * n * 2 ^ n) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
    _ = 2 * n * ((k / 3 + 4 : ℕ) : ℝ) * (((k * 2 ^ L / (3 * 3 ^ k) + 1) * 2 ^ n : ℕ) : ℝ) := by
        push_cast
        ring
    _ ≤ 2 * n * ((L + 4 : ℕ) : ℝ) * (((L + 1) * 2 ^ b : ℕ) : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hk3' (by positivity)) hnat2' (by positivity)
          (by positivity)
    _ = 2 * n * ((L + 4) * (L + 1)) * 2 ^ b := by
        push_cast
        ring

/-! ## All records up to a date (N2442 §1) -/

/-- The windows `n` with `2 ^ n ≤ 2 ^ b * 3 ^ k / 2 ^ L < 2 ^ (n + 1)`. There is at most one. -/
def window (b L k : ℕ) : Finset ℕ :=
  (range (b + 1)).filter (fun n => 2 ^ n * 2 ^ L ≤ 3 ^ k * 2 ^ b ∧ 3 ^ k * 2 ^ b < 2 * 2 ^ n * 2 ^ L)

lemma card_window_le_one (b L k : ℕ) : (window b L k).card ≤ 1 := by
  rw [card_le_one]
  intro n hn n' hn'
  unfold window at hn hn'
  obtain ⟨_, h1, h2⟩ := mem_filter.mp hn
  obtain ⟨_, h1', h2'⟩ := mem_filter.mp hn'
  have e1 : 2 ^ n < 2 ^ (n' + 1) := by
    have h : 2 ^ n * 2 ^ L < 2 ^ (n' + 1) * 2 ^ L := by
      rw [pow_succ]
      calc 2 ^ n * 2 ^ L ≤ 3 ^ k * 2 ^ b := h1
        _ < 2 * 2 ^ n' * 2 ^ L := h2'
        _ = 2 ^ n' * 2 * 2 ^ L := by ring
    exact Nat.lt_of_mul_lt_mul_right h
  have e2 : 2 ^ n' < 2 ^ (n + 1) := by
    have h : 2 ^ n' * 2 ^ L < 2 ^ (n + 1) * 2 ^ L := by
      rw [pow_succ]
      calc 2 ^ n' * 2 ^ L ≤ 3 ^ k * 2 ^ b := h1'
        _ < 2 * 2 ^ n * 2 ^ L := h2
        _ = 2 ^ n * 2 * 2 ^ L := by ring
    exact Nat.lt_of_mul_lt_mul_right h
  have f1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp e1
  have f2 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp e2
  omega

/-- **The starts that fail some record test** (N2442 §1), in a form free of logarithms. The start `x < 2 ^ b`
fails when there are a record date `L ≤ Lmax` with odd count `k`, the window
`2 ^ n ≤ 2 ^ b * 3 ^ k / 2 ^ L < 2 ^ (n + 1)` (so `H ≤ 2 ^ b` and `n = ⌊b - log₂ H⌋`), and a prefix
`1 ≤ l ≤ n` of the next `n` inputs with `(2 Δc - l) ^ 2 ≥ 4 u n`.

N2442 fails a start when `|Δc - l / 2| > √(u R)` with `R = b - log₂ H ≥ n`. Every such start is in this set. -/
noncomputable def failSomeRecordTest (b Lmax : ℕ) (u : ℝ) : Finset ℕ :=
  cfilter (range (2 ^ b)) (fun x => ∃ L ∈ range (Lmax + 1), ∃ n, IsRecord x L ∧
    2 ^ n * 2 ^ L ≤ 3 ^ oddCount x L * 2 ^ b ∧ 3 ^ oddCount x L * 2 ^ b < 2 * 2 ^ n * 2 ^ L ∧
    ∃ l ∈ Icc 1 n, 4 * u * n ≤ (2 * ((oddCount x (L + l) : ℝ) - oddCount x L) - l) ^ 2)

lemma mem_failSomeRecordTest {b Lmax : ℕ} {u : ℝ} {x : ℕ} :
    x ∈ failSomeRecordTest b Lmax u ↔ x < 2 ^ b ∧ ∃ L ∈ range (Lmax + 1), ∃ n, IsRecord x L ∧
      2 ^ n * 2 ^ L ≤ 3 ^ oddCount x L * 2 ^ b ∧ 3 ^ oddCount x L * 2 ^ b < 2 * 2 ^ n * 2 ^ L ∧
      ∃ l ∈ Icc 1 n, 4 * u * n ≤ (2 * ((oddCount x (L + l) : ℝ) - oddCount x L) - l) ^ 2 := by
  unfold failSomeRecordTest
  rw [mem_cfilter, mem_range]

/-- **N2442 §1 with explicit constants.** At most `2 b (Lmax + 1) ^ 3 (Lmax + 4) 2 ^ b exp (-2 u)` starts below
`2 ^ b` fail the test at some record of date at most `Lmax`. -/
theorem card_failSomeRecordTest_mul_exp_le (b Lmax : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    ((failSomeRecordTest b Lmax u).card : ℝ) * Real.exp (2 * u)
      ≤ 2 * b * ((Lmax + 1) ^ 3 * (Lmax + 4)) * 2 ^ b := by
  have hE : 0 ≤ Real.exp (2 * u) := (Real.exp_pos _).le
  have hsub : failSomeRecordTest b Lmax u ⊆
      (range (Lmax + 1)).biUnion (fun L => (range (Lmax + 1)).biUnion (fun k =>
        (window b L k).biUnion (fun n => recordFail b L k n (2 * Real.sqrt (u * n))))) := by
    intro x hx
    obtain ⟨hxb, L, hL, n, hrec, hlo, hhi, l, hl, hbad⟩ := mem_failSomeRecordTest.mp hx
    have hkL := oddCount_le x L
    have hLm := mem_range.mp hL
    have hnb : n ≤ b := by
      have h1 : 2 ^ L * 2 ^ n ≤ 2 ^ L * 2 ^ b := by
        calc 2 ^ L * 2 ^ n = 2 ^ n * 2 ^ L := by ring
          _ ≤ 3 ^ oddCount x L * 2 ^ b := hlo
          _ ≤ 2 ^ L * 2 ^ b := Nat.mul_le_mul_right _ hrec.three_pow_le
      exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp
        (Nat.le_of_mul_le_mul_left h1 (by positivity))
    refine mem_biUnion.mpr ⟨L, hL, mem_biUnion.mpr ⟨oddCount x L, mem_range.mpr (by omega),
      mem_biUnion.mpr ⟨n, ?_, ?_⟩⟩⟩
    · unfold window
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), hlo, hhi⟩
    · refine mem_recordFail.mpr ⟨hxb, hrec, rfl, l, hl, ?_⟩
      have h1 := Real.sqrt_le_sqrt hbad
      rw [Real.sqrt_sq_eq_abs] at h1
      have h2 : Real.sqrt (4 * u * n) = 2 * Real.sqrt (u * n) := by
        have e : 4 * u * (n : ℝ) = 2 ^ 2 * (u * n) := by ring
        rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      rw [h2] at h1
      exact h1
  have hterm : ∀ L ∈ range (Lmax + 1), ∀ k : ℕ, ∀ n ∈ window b L k,
      ((recordFail b L k n (2 * Real.sqrt (u * n))).card : ℝ) * Real.exp (2 * u)
        ≤ 2 * b * ((Lmax + 4) * (Lmax + 1)) * 2 ^ b := by
    intro L hL k n hn
    unfold window at hn
    obtain ⟨hnb, hlo, hhi⟩ := mem_filter.mp hn
    have hn' : (n : ℝ) ≤ b := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hnb)
    have hL' : (L : ℝ) ≤ Lmax := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hL)
    have hbound : (2 : ℝ) * n * ((L + 4) * (L + 1)) * 2 ^ b
        ≤ 2 * b * ((Lmax + 4) * (Lmax + 1)) * 2 ^ b := by
      gcongr
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      rw [recordFail_zero, card_empty, Nat.cast_zero, zero_mul]
      positivity
    · have h := card_recordFail_mul_exp_le b L k n (2 * Real.sqrt (u * n)) (by positivity) hlo hhi
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have he : (2 * Real.sqrt (u * n)) ^ 2 / (2 * n) = 2 * u := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        field_simp
      rw [he] at h
      exact h.trans hbound
  have hcard : ((failSomeRecordTest b Lmax u).card : ℝ) ≤
      ∑ L ∈ range (Lmax + 1), ∑ k ∈ range (Lmax + 1), ∑ n ∈ window b L k,
        ((recordFail b L k n (2 * Real.sqrt (u * n))).card : ℝ) := by
    have h1 := card_le_card hsub
    have h2 : ((range (Lmax + 1)).biUnion (fun L => (range (Lmax + 1)).biUnion (fun k =>
        (window b L k).biUnion (fun n => recordFail b L k n (2 * Real.sqrt (u * n)))))).card ≤
        ∑ L ∈ range (Lmax + 1), ∑ k ∈ range (Lmax + 1), ∑ n ∈ window b L k,
          (recordFail b L k n (2 * Real.sqrt (u * n))).card := by
      refine card_biUnion_le.trans (sum_le_sum fun L _ => ?_)
      refine card_biUnion_le.trans (sum_le_sum fun k _ => ?_)
      exact card_biUnion_le
    exact_mod_cast h1.trans h2
  have hC : (0 : ℝ) ≤ 2 * b * ((Lmax + 4) * (Lmax + 1)) * 2 ^ b := by positivity
  calc ((failSomeRecordTest b Lmax u).card : ℝ) * Real.exp (2 * u)
      ≤ (∑ L ∈ range (Lmax + 1), ∑ k ∈ range (Lmax + 1), ∑ n ∈ window b L k,
          ((recordFail b L k n (2 * Real.sqrt (u * n))).card : ℝ)) * Real.exp (2 * u) :=
        mul_le_mul_of_nonneg_right hcard hE
    _ = ∑ L ∈ range (Lmax + 1), ∑ k ∈ range (Lmax + 1), ∑ n ∈ window b L k,
          ((recordFail b L k n (2 * Real.sqrt (u * n))).card : ℝ) * Real.exp (2 * u) := by
        simp only [sum_mul]
    _ ≤ ∑ _L ∈ range (Lmax + 1), ∑ _k ∈ range (Lmax + 1),
          (2 * b * ((Lmax + 4) * (Lmax + 1)) * 2 ^ b : ℝ) := by
        refine sum_le_sum fun L hL => sum_le_sum fun k _ => ?_
        calc ∑ n ∈ window b L k,
              ((recordFail b L k n (2 * Real.sqrt (u * n))).card : ℝ) * Real.exp (2 * u)
            ≤ ∑ _n ∈ window b L k, (2 * b * ((Lmax + 4) * (Lmax + 1)) * 2 ^ b : ℝ) :=
              sum_le_sum fun n hn => hterm L hL k n hn
          _ = ((window b L k).card : ℝ) * (2 * b * ((Lmax + 4) * (Lmax + 1)) * 2 ^ b) := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ 1 * (2 * b * ((Lmax + 4) * (Lmax + 1)) * 2 ^ b) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast card_window_le_one b L k) hC
          _ = 2 * b * ((Lmax + 4) * (Lmax + 1)) * 2 ^ b := one_mul _
    _ = 2 * b * ((Lmax + 1) ^ 3 * (Lmax + 4)) * 2 ^ b := by
        rw [sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul]
        push_cast
        ring

/-- N2442 §1 with its own range of dates, `L ≤ 12 b`: at most
`2 b (12 b + 1) ^ 3 (12 b + 4) 2 ^ b exp (-2 u)` starts fail, which is `O(b ^ 5 exp (-2 u) 2 ^ b)`. -/
theorem card_failSomeRecordTest_twelve (b : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    ((failSomeRecordTest b (12 * b) u).card : ℝ) * Real.exp (2 * u)
      ≤ 2 * b * ((12 * b + 1) ^ 3 * (12 * b + 4)) * 2 ^ b := by
  have h := card_failSomeRecordTest_mul_exp_le b (12 * b) u hu
  push_cast at h
  exact h

/-! ## The height walk between records (N2442 §2) -/

/-- `α = log₂ 3`. -/
noncomputable def α : ℝ := Real.logb 2 3

/-- The drift `d = 1 - α / 2` of the height per step. -/
noncomputable def drift : ℝ := 1 - α / 2

/-- The height `h_i = i - k_i log₂ 3 = log₂ (2 ^ i / 3 ^ k_i)` of the start `x` at date `i`. -/
noncomputable def height (x i : ℕ) : ℝ := (i : ℝ) - (oddCount x i : ℝ) * α

/-- The remaining height `R = b - h_i`. -/
noncomputable def rem (x b i : ℕ) : ℝ := (b : ℝ) - height x i

lemma rem_def (x b i : ℕ) : rem x b i = (b : ℝ) - height x i := rfl

lemma α_gt : (158 : ℝ) / 100 < α := by
  unfold α
  rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
  apply lt_of_pow_lt_pow_left₀ 100 (by norm_num)
  rw [← Real.rpow_natCast (2 ^ ((158 : ℝ) / 100)) 100, ← Real.rpow_mul (by norm_num)]
  have e : (158 : ℝ) / 100 * ((100 : ℕ) : ℝ) = ((158 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_natCast]
  norm_num

lemma α_lt : α < (159 : ℝ) / 100 := by
  unfold α
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
  apply lt_of_pow_lt_pow_left₀ 100 (by positivity)
  rw [← Real.rpow_natCast (2 ^ ((159 : ℝ) / 100)) 100, ← Real.rpow_mul (by norm_num)]
  have e : (159 : ℝ) / 100 * ((100 : ℕ) : ℝ) = ((159 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_natCast]
  norm_num

/-- `c log₂ 3 ≤ m` exactly when `3 ^ c ≤ 2 ^ m`. -/
lemma mul_α_le_iff (c m : ℕ) : (c : ℝ) * α ≤ m ↔ 3 ^ c ≤ 2 ^ m := by
  unfold α
  rw [← Real.logb_pow, Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
  norm_cast

lemma logb_three_pow_mul_two_pow (c B : ℕ) :
    Real.logb 2 ((3 : ℝ) ^ c * 2 ^ B) = c * α + B := by
  unfold α
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one]

lemma two_pow_le_iff (A c B : ℕ) : 2 ^ A ≤ 3 ^ c * 2 ^ B ↔ (A : ℝ) ≤ c * α + B := by
  rw [← logb_three_pow_mul_two_pow, Real.le_logb_iff_rpow_le (by norm_num) (by positivity),
    Real.rpow_natCast]
  norm_cast

lemma lt_two_pow_iff (A c B : ℕ) : 3 ^ c * 2 ^ B < 2 ^ A ↔ (c : ℝ) * α + B < A := by
  rw [← not_le, ← not_le, two_pow_le_iff]

/-- `2 ^ h_i = 2 ^ i / 3 ^ k_i`: the height is the logarithm of the inverse multiplier `H`. -/
lemma two_rpow_height (x i : ℕ) : (2 : ℝ) ^ height x i = 2 ^ i / 3 ^ oddCount x i := by
  unfold height α
  rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, mul_comm, Real.rpow_mul (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num), Real.rpow_natCast]

lemma height_le_iff {x i L : ℕ} (hi : i ≤ L) :
    height x i ≤ height x L ↔ 3 ^ (oddCount x L - oddCount x i) * 2 ^ i ≤ 2 ^ L := by
  have hk := oddCount_mono x hi
  have h1 : height x i ≤ height x L ↔
      ((oddCount x L - oddCount x i : ℕ) : ℝ) * α ≤ ((L - i : ℕ) : ℝ) := by
    unfold height
    rw [Nat.cast_sub hk, Nat.cast_sub hi]
    constructor <;> intro h <;> linarith
  rw [h1, mul_α_le_iff]
  have e : 2 ^ L = 2 ^ (L - i) * 2 ^ i := by rw [← pow_add, Nat.sub_add_cancel hi]
  rw [e]
  constructor
  · intro h
    exact Nat.mul_le_mul_right _ h
  · intro h
    exact Nat.le_of_mul_le_mul_right h (by positivity)

/-- A record is a running maximum of the height. -/
theorem isRecord_iff_height (x L : ℕ) : IsRecord x L ↔ ∀ i ≤ L, height x i ≤ height x L := by
  unfold IsRecord
  exact forall_congr' fun i => forall_congr' fun hi => (height_le_iff hi).symm

/-- The window of N2442 §1 is `n = ⌊R⌋`: `2 ^ n ≤ 2 ^ b * 3 ^ k / 2 ^ L < 2 ^ (n + 1)` exactly when
`n ≤ R < n + 1`. -/
lemma window_iff (x b L n : ℕ) :
    (2 ^ n * 2 ^ L ≤ 3 ^ oddCount x L * 2 ^ b ∧ 3 ^ oddCount x L * 2 ^ b < 2 * 2 ^ n * 2 ^ L) ↔
      ((n : ℝ) ≤ rem x b L ∧ rem x b L < n + 1) := by
  have e1 : 2 ^ n * 2 ^ L = 2 ^ (n + L) := by ring
  have e2 : 2 * 2 ^ n * 2 ^ L = 2 ^ (n + 1 + L) := by ring
  rw [e1, e2, two_pow_le_iff, lt_two_pow_iff, rem_def]
  unfold height
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma height_add (x i l : ℕ) :
    height x (i + l) - height x i = (l : ℝ) - (oddCount (T₁^[i] x) l : ℝ) * α := by
  unfold height
  rw [oddCount_add]
  push_cast
  ring

/-- The height rises by at most one per step. -/
lemma height_add_le (x i l : ℕ) : height x (i + l) ≤ height x i + l := by
  have h := height_add x i l
  have hα : 0 ≤ α := by
    have := α_gt
    linarith
  have h2 : 0 ≤ (oddCount (T₁^[i] x) l : ℝ) * α := mul_nonneg (Nat.cast_nonneg _) hα
  linarith

/-- **The value at a record**, in the form of N2442 §1: `T₁^[τ] x < 2 ^ R + τ / 3` for a start `x < 2 ^ b`. -/
theorem IsRecord.value_lt {x b τ : ℕ} (hrec : IsRecord x τ) (hx : x < 2 ^ b) :
    (T₁^[τ] x : ℝ) < 2 ^ rem x b τ + τ / 3 := by
  have hv := hrec.three_mul_value_le
  have hv' : (3 : ℝ) * (2 ^ τ * (T₁^[τ] x : ℝ))
      ≤ 3 * (3 ^ oddCount x τ * (x : ℝ)) + oddCount x τ * 2 ^ τ := by
    exact_mod_cast hv
  have hk : (oddCount x τ : ℝ) ≤ τ := by exact_mod_cast oddCount_le x τ
  have hxb : (x : ℝ) < 2 ^ b := by exact_mod_cast hx
  have h2 : (0 : ℝ) < 2 ^ τ := by positivity
  have h3 : (0 : ℝ) < 3 ^ oddCount x τ := by positivity
  have e : (2 : ℝ) ^ rem x b τ = 2 ^ b * 3 ^ oddCount x τ / 2 ^ τ := by
    rw [rem_def, Real.rpow_sub (by norm_num), Real.rpow_natCast, two_rpow_height]
    field_simp
  rw [e, div_add_div _ _ h2.ne' (by norm_num : (3 : ℝ) ≠ 0), lt_div_iff₀ (by positivity)]
  nlinarith [mul_lt_mul_of_pos_left hxb h3, mul_le_mul_of_nonneg_right hk h2.le]

/-- The start passes the test of N2442 (3) at every record of date at most `Lmax` with `H ≤ 2 ^ b`:
`|Δc - l / 2| ≤ √(u R)` for the next `⌊R⌋` inputs. -/
def PassesTests (x b Lmax : ℕ) (u : ℝ) : Prop :=
  ∀ i ≤ Lmax, IsRecord x i → 0 ≤ rem x b i →
    ∀ l ∈ Icc 1 ⌊rem x b i⌋₊,
      |2 * (oddCount (T₁^[i] x) l : ℝ) - l| ≤ 2 * Real.sqrt (u * rem x b i)

/-- A start outside the counted set passes every test. -/
theorem passesTests_of_notMem {x b Lmax : ℕ} {u : ℝ} (hu : 0 ≤ u) (hx : x < 2 ^ b)
    (hgood : x ∉ failSomeRecordTest b Lmax u) : PassesTests x b Lmax u := by
  intro i hi hrec hR l hl
  by_contra hcon
  rw [not_le] at hcon
  apply hgood
  have hn1 : ((⌊rem x b i⌋₊ : ℕ) : ℝ) ≤ rem x b i := Nat.floor_le hR
  have hn2 : rem x b i < ((⌊rem x b i⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hw := (window_iff x b i ⌊rem x b i⌋₊).mpr ⟨hn1, hn2⟩
  refine mem_failSomeRecordTest.mpr ⟨hx, i, mem_range.mpr (Nat.lt_succ_of_le hi), ⌊rem x b i⌋₊,
    hrec, hw.1, hw.2, l, hl, ?_⟩
  have hadd := oddCount_add x i l
  have e : (2 * ((oddCount x (i + l) : ℝ) - oddCount x i) - l)
      = 2 * (oddCount (T₁^[i] x) l : ℝ) - l := by
    rw [hadd]
    push_cast
    ring
  rw [e]
  have h1 : (2 * Real.sqrt (u * rem x b i)) ^ 2 < |2 * (oddCount (T₁^[i] x) l : ℝ) - l| ^ 2 :=
    pow_lt_pow_left₀ hcon (by positivity) (by norm_num)
  rw [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg hu hR)] at h1
  have h2 : u * ((⌊rem x b i⌋₊ : ℕ) : ℝ) ≤ u * rem x b i := mul_le_mul_of_nonneg_left hn1 hu
  linarith

/-- **One block of N2442 §2.** At a record with `R > 400 u` whose test holds, the largest height among the
next `⌊R⌋` dates is a new record; it uses up more than `12 %` of `R`, and inside the block the height stays
within `α √(u R)` of the drift line. -/
theorem block_step {x b i : ℕ} {u : ℝ} (hu : 1 ≤ u) (hrec : IsRecord x i)
    (hR : 400 * u < rem x b i)
    (htest : ∀ l ∈ Icc 1 ⌊rem x b i⌋₊,
      |2 * (oddCount (T₁^[i] x) l : ℝ) - l| ≤ 2 * Real.sqrt (u * rem x b i)) :
    ∃ i', i ≤ i' ∧ i' ≤ i + ⌊rem x b i⌋₊ ∧ IsRecord x i' ∧
      0 ≤ rem x b i' ∧ rem x b i' < 88 / 100 * rem x b i ∧
      ∀ j, i ≤ j → j ≤ i' → 0 ≤ rem x b j ∧
        |height x j - height x i - drift * ((j - i : ℕ) : ℝ)|
          ≤ α * Real.sqrt (u * rem x b i) := by
  have hR0 : 0 < rem x b i := by linarith
  have hR400 : 400 < rem x b i := by linarith
  have hnle : ((⌊rem x b i⌋₊ : ℕ) : ℝ) ≤ rem x b i := Nat.floor_le hR0.le
  have hnlt : rem x b i < ((⌊rem x b i⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hα1 := α_gt
  have hα2 := α_lt
  have hs0 : 0 ≤ Real.sqrt (u * rem x b i) := Real.sqrt_nonneg _
  have hsqrt : Real.sqrt (u * rem x b i) < rem x b i / 20 := by
    have h := Real.sqrt_lt_sqrt (mul_nonneg (by linarith) hR0.le)
      (by nlinarith [mul_pos hR0 (sub_pos.mpr hR)] : u * rem x b i < (rem x b i / 20) ^ 2)
    rwa [Real.sqrt_sq (by linarith)] at h
  have hdev : ∀ l ≤ ⌊rem x b i⌋₊,
      |height x (i + l) - height x i - drift * (l : ℝ)| ≤ α * Real.sqrt (u * rem x b i) := by
    intro l hl
    have ht : |2 * (oddCount (T₁^[i] x) l : ℝ) - l| ≤ 2 * Real.sqrt (u * rem x b i) := by
      rcases Nat.eq_zero_or_pos l with rfl | hlpos
      · rw [oddCount_zero]
        simp only [Nat.cast_zero, mul_zero, sub_zero, abs_zero]
        positivity
      · exact htest l (mem_Icc.mpr ⟨hlpos, hl⟩)
    have e : height x (i + l) - height x i - drift * (l : ℝ)
        = -(α / 2) * (2 * (oddCount (T₁^[i] x) l : ℝ) - l) := by
      rw [height_add]
      unfold drift
      ring
    rw [e, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < α / 2)]
    calc α / 2 * |2 * (oddCount (T₁^[i] x) l : ℝ) - l|
        ≤ α / 2 * (2 * Real.sqrt (u * rem x b i)) := mul_le_mul_of_nonneg_left ht (by linarith)
      _ = α * Real.sqrt (u * rem x b i) := by ring
  obtain ⟨l', hl'mem, hl'max⟩ := exists_max_image (range (⌊rem x b i⌋₊ + 1))
    (fun l => height x (i + l)) ⟨0, mem_range.mpr (Nat.succ_pos _)⟩
  have hl'n : l' ≤ ⌊rem x b i⌋₊ := Nat.lt_succ_iff.mp (mem_range.mp hl'mem)
  have hmax : ∀ l ≤ ⌊rem x b i⌋₊, height x (i + l) ≤ height x (i + l') := fun l hl =>
    hl'max l (mem_range.mpr (Nat.lt_succ_of_le hl))
  have hrec' := (isRecord_iff_height x i).mp hrec
  have hRd := rem_def x b i
  have hgrow : height x i + 12 / 100 * rem x b i < height x (i + l') := by
    have h1 := (abs_le.mp (hdev _ le_rfl)).1
    have h2 := hmax _ le_rfl
    have hd : (205 : ℝ) / 1000 < drift := by
      unfold drift
      linarith
    have h3 : (205 : ℝ) / 1000 * ((⌊rem x b i⌋₊ : ℕ) : ℝ) ≤ drift * ((⌊rem x b i⌋₊ : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hd.le (Nat.cast_nonneg _)
    have h4 : α * Real.sqrt (u * rem x b i) ≤ 159 / 100 * (rem x b i / 20) :=
      mul_le_mul hα2.le hsqrt.le hs0 (by norm_num)
    linarith
  have hle : height x (i + l') ≤ b := by
    have h1 := height_add_le x i l'
    have h2 : (l' : ℝ) ≤ ((⌊rem x b i⌋₊ : ℕ) : ℝ) := by exact_mod_cast hl'n
    linarith
  refine ⟨i + l', Nat.le_add_right _ _, Nat.add_le_add_left hl'n _, ?_, ?_, ?_, ?_⟩
  · rw [isRecord_iff_height]
    intro j hj
    rcases Nat.lt_or_ge i j with hji | hji
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hji.le
      exact hmax l (by omega)
    · exact (hrec' j hji).trans (by simpa using hmax 0 (Nat.zero_le _))
  · have := rem_def x b (i + l')
    linarith
  · have := rem_def x b (i + l')
    linarith
  · intro j hij hjl
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hij
    have hl : l ≤ ⌊rem x b i⌋₊ := by omega
    refine ⟨?_, ?_⟩
    · have h1 := rem_def x b (i + l)
      have h2 := hmax l hl
      linarith
    · rw [Nat.add_sub_cancel_left]
      exact hdev l hl

lemma sqrt_contract {s t : ℝ} (ht : 0 ≤ t) (h : s ≤ 88 / 100 * t) :
    Real.sqrt s ≤ 9381 / 10000 * Real.sqrt t := by
  have h1 : s ≤ (9381 / 10000 : ℝ) ^ 2 * t := by nlinarith
  calc Real.sqrt s ≤ Real.sqrt ((9381 / 10000 : ℝ) ^ 2 * t) := Real.sqrt_le_sqrt h1
    _ = 9381 / 10000 * Real.sqrt t := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

lemma final_here {x b i : ℕ} {u : ℝ} (hrec : IsRecord x i) (hR0 : 0 ≤ rem x b i)
    (hsmall : rem x b i ≤ 400 * u) :
    ∃ τ, i ≤ τ ∧ (τ : ℝ) ≤ i + rem x b i / (12 / 100) ∧ IsRecord x τ ∧
      0 ≤ rem x b τ ∧ rem x b τ ≤ 400 * u ∧
      ∀ j, i ≤ j → j ≤ τ → 0 ≤ rem x b j ∧
        |height x j - height x i - drift * ((j - i : ℕ) : ℝ)|
          ≤ 26 * Real.sqrt (u * rem x b i) := by
  have hdiv0 : 0 ≤ rem x b i / (12 / 100) := div_nonneg hR0 (by norm_num)
  refine ⟨i, le_rfl, by linarith, hrec, hR0, hsmall, ?_⟩
  intro j hij hji
  have hj : j = i := le_antisymm hji hij
  subst hj
  refine ⟨hR0, ?_⟩
  have e : height x j - height x j - drift * ((j - j : ℕ) : ℝ) = 0 := by simp
  rw [e, abs_zero]
  positivity

/-- **N2442 §2, by induction on the blocks.** From any record with `R ≥ 0`, a start that passes its tests
reaches a record with `R ≤ 400 u` within `R / 0.12` further steps, and stays within `26 √(u R)` of the
drift line on the way. -/
theorem exists_final_record_aux {x b Lmax : ℕ} {u : ℝ} (hu : 1 ≤ u)
    (hpass : PassesTests x b Lmax u) :
    ∀ N i : ℕ, IsRecord x i → 0 ≤ rem x b i → ⌊rem x b i⌋₊ ≤ N →
      (i : ℝ) + rem x b i / (12 / 100) ≤ Lmax →
      ∃ τ, i ≤ τ ∧ (τ : ℝ) ≤ i + rem x b i / (12 / 100) ∧ IsRecord x τ ∧
        0 ≤ rem x b τ ∧ rem x b τ ≤ 400 * u ∧
        ∀ j, i ≤ j → j ≤ τ → 0 ≤ rem x b j ∧
          |height x j - height x i - drift * ((j - i : ℕ) : ℝ)|
            ≤ 26 * Real.sqrt (u * rem x b i) := by
  intro N
  induction N with
  | zero =>
    intro i hrec hR0 hN hL
    have h0 : ⌊rem x b i⌋₊ = 0 := Nat.le_zero.mp hN
    have h1 : rem x b i < 1 := by
      have h := Nat.lt_floor_add_one (rem x b i)
      rw [h0] at h
      simpa using h
    exact final_here hrec hR0 (by linarith)
  | succ N ih =>
    intro i hrec hR0 hN hL
    by_cases hsmall : rem x b i ≤ 400 * u
    · exact final_here hrec hR0 hsmall
    · rw [not_le] at hsmall
      have hdiv0 : 0 ≤ rem x b i / (12 / 100) := div_nonneg hR0 (by norm_num)
      have hi_le : i ≤ Lmax := by
        have h1 : (i : ℝ) ≤ Lmax := by linarith
        exact_mod_cast h1
      obtain ⟨i', hii', hi'n, hrec', hR'0, hR'88, hblock⟩ :=
        block_step hu hrec hsmall (hpass i hi_le hrec hR0)
      have hnle : ((⌊rem x b i⌋₊ : ℕ) : ℝ) ≤ rem x b i := Nat.floor_le hR0
      have hi'R : (i' : ℝ) ≤ i + rem x b i := by
        have h1 : (i' : ℝ) ≤ (i : ℝ) + ((⌊rem x b i⌋₊ : ℕ) : ℝ) := by exact_mod_cast hi'n
        linarith
      have hfloor : ⌊rem x b i'⌋₊ ≤ N := by
        have h1 : rem x b i' + 1 ≤ rem x b i := by linarith
        have h2 : ⌊rem x b i' + 1⌋₊ ≤ ⌊rem x b i⌋₊ := Nat.floor_le_floor h1
        rw [Nat.floor_add_one hR'0] at h2
        omega
      have e : rem x b i + 88 / 100 * rem x b i / (12 / 100) = rem x b i / (12 / 100) := by ring
      have hdiv : rem x b i' / (12 / 100) ≤ 88 / 100 * rem x b i / (12 / 100) := by
        gcongr
      have hL' : (i' : ℝ) + rem x b i' / (12 / 100) ≤ Lmax := by linarith
      obtain ⟨τ, hi'τ, hτle, hrecτ, hRτ0, hRτ, hall⟩ := ih i' hrec' hR'0 hfloor hL'
      have hα := α_lt
      have hs0 : 0 ≤ Real.sqrt (u * rem x b i) := Real.sqrt_nonneg _
      have hαs : α * Real.sqrt (u * rem x b i) ≤ 159 / 100 * Real.sqrt (u * rem x b i) :=
        mul_le_mul_of_nonneg_right hα.le hs0
      refine ⟨τ, hii'.trans hi'τ, by linarith, hrecτ, hRτ0, hRτ, ?_⟩
      intro j hij hjτ
      rcases Nat.lt_or_ge i' j with hji' | hji'
      · obtain ⟨h1, h2⟩ := hall j hji'.le hjτ
        obtain ⟨_, h3⟩ := hblock i' hii' le_rfl
        refine ⟨h1, ?_⟩
        have hu0 : (0 : ℝ) ≤ u := by linarith
        have hs : Real.sqrt (u * rem x b i') ≤ 9381 / 10000 * Real.sqrt (u * rem x b i) :=
          sqrt_contract (mul_nonneg hu0 hR0)
            (by nlinarith [mul_le_mul_of_nonneg_left hR'88.le hu0])
        have hcast : ((j - i : ℕ) : ℝ) = ((j - i' : ℕ) : ℝ) + ((i' - i : ℕ) : ℝ) := by
          rw [← Nat.cast_add]
          congr 1
          omega
        have e2 : height x j - height x i - drift * ((j - i : ℕ) : ℝ) =
            (height x j - height x i' - drift * ((j - i' : ℕ) : ℝ)) +
            (height x i' - height x i - drift * ((i' - i : ℕ) : ℝ)) := by
          rw [hcast]
          ring
        rw [e2, abs_le]
        obtain ⟨hA1, hA2⟩ := abs_le.mp h2
        obtain ⟨hB1, hB2⟩ := abs_le.mp h3
        constructor <;> linarith
      · obtain ⟨h1, h2⟩ := hblock j hij hji'
        exact ⟨h1, h2.trans (by linarith)⟩

/-- **N2442 §2, (4).** A start below `2 ^ b` that passes the record tests up to date `9 b` has a record
`τ ≤ 9 b` with `b - 400 u ≤ h_τ ≤ b`, and for every `j ≤ τ`: `h_j ≤ b` and `|h_j - d j| ≤ 26 √(b u)`. -/
theorem exists_final_record {x b : ℕ} {u : ℝ} (hu : 1 ≤ u) (hpass : PassesTests x b (9 * b) u) :
    ∃ τ ≤ 9 * b, IsRecord x τ ∧ (b : ℝ) - 400 * u ≤ height x τ ∧ height x τ ≤ b ∧
      ∀ j ≤ τ, height x j ≤ b ∧ |height x j - drift * j| ≤ 26 * Real.sqrt (b * u) := by
  have h0 : height x 0 = 0 := by simp [height]
  have hr0 : rem x b 0 = b := by rw [rem_def, h0, sub_zero]
  have hrec0 : IsRecord x 0 := by
    intro i hi
    have hi0 : i = 0 := Nat.le_zero.mp hi
    subst hi0
    simp
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have e : (b : ℝ) / (12 / 100) = 25 / 3 * b := by ring
  obtain ⟨τ, _, hτle, hrecτ, hRτ0, hRτ, hall⟩ := exists_final_record_aux hu hpass b 0 hrec0
    (by rw [hr0]; exact hb0) (by rw [hr0, Nat.floor_natCast])
    (by rw [hr0, e]; push_cast; linarith)
  rw [hr0, e, Nat.cast_zero, zero_add] at hτle
  have hτd := rem_def x b τ
  refine ⟨τ, ?_, hrecτ, by linarith, by linarith, ?_⟩
  · have h9 : (τ : ℝ) ≤ ((9 * b : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h9
  · intro j hj
    obtain ⟨h1, h2⟩ := hall j (Nat.zero_le j) hj
    rw [h0, sub_zero, Nat.sub_zero, hr0, mul_comm u (b : ℝ)] at h2
    have hjd := rem_def x b j
    exact ⟨by linarith, h2⟩

/-- **N2442 §§1–2 with explicit constants.** For `u ≥ 1`, at most
`2 b (9 b + 1) ^ 3 (9 b + 4) 2 ^ b exp (-2 u)` starts below `2 ^ b` fail a record test. Every other start has
a record date `τ ≤ 9 b` with `b - 400 u ≤ h_τ ≤ b` and value `T₁^[τ] x < 2 ^ (400 u) + 3 b`, and up to that
date its height satisfies `h_j ≤ b` and `|h_j - d j| ≤ 26 √(b u)`. -/
theorem typical_height_walk (b : ℕ) (u : ℝ) (hu : 1 ≤ u) :
    ((failSomeRecordTest b (9 * b) u).card : ℝ) * Real.exp (2 * u)
        ≤ 2 * b * ((9 * b + 1) ^ 3 * (9 * b + 4)) * 2 ^ b ∧
      ∀ x < 2 ^ b, x ∉ failSomeRecordTest b (9 * b) u →
        ∃ τ ≤ 9 * b, IsRecord x τ ∧ (b : ℝ) - 400 * u ≤ height x τ ∧ height x τ ≤ b ∧
          (∀ j ≤ τ, height x j ≤ b ∧ |height x j - drift * j| ≤ 26 * Real.sqrt (b * u)) ∧
          (T₁^[τ] x : ℝ) < 2 ^ (400 * u) + 3 * b := by
  refine ⟨?_, ?_⟩
  · have h := card_failSomeRecordTest_mul_exp_le b (9 * b) u (by linarith)
    push_cast at h
    exact h
  · intro x hx hgood
    obtain ⟨τ, hτ, hrec, h1, h2, h3⟩ :=
      exists_final_record hu (passesTests_of_notMem (by linarith) hx hgood)
    refine ⟨τ, hτ, hrec, h1, h2, h3, ?_⟩
    have hv := hrec.value_lt hx
    have hd := rem_def x b τ
    have hpow : (2 : ℝ) ^ rem x b τ ≤ 2 ^ (400 * u) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hτ' : (τ : ℝ) ≤ ((9 * b : ℕ) : ℝ) := by exact_mod_cast hτ
    push_cast at hτ'
    linarith

end Records
end Collatz

#print axioms Collatz.Records.sum_pow_oddCount
#print axioms Collatz.Records.card_abs_dev_mul_exp_le
#print axioms Collatz.Records.card_badResidues_mul_exp_le
#print axioms Collatz.Records.isRecord_iff
#print axioms Collatz.Records.IsRecord.three_mul_value_le
#print axioms Collatz.Records.card_recordFiber_le
#print axioms Collatz.Records.card_recordFail_mul_exp_le
#print axioms Collatz.Records.card_failSomeRecordTest_mul_exp_le
#print axioms Collatz.Records.card_failSomeRecordTest_twelve
#print axioms Collatz.Records.isRecord_iff_height
#print axioms Collatz.Records.IsRecord.value_lt
#print axioms Collatz.Records.passesTests_of_notMem
#print axioms Collatz.Records.block_step
#print axioms Collatz.Records.exists_final_record
#print axioms Collatz.Records.typical_height_walk
#eval "SENTINEL-RECORDS-5"
