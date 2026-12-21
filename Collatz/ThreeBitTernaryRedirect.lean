import Collatz.Statements
import Mathlib.Data.Fintype.Pi

/-!
# Three-Bit `U₁(3^b)` Span Collapse and Mod-`9` / Mod-`27` / Mod-`81` Sibling Redirections

Formalization of the Wave-11 three-bit `3`-adic span-collapse and dynamic sibling-redirection
theorems extending `W2078` and `W2071` (`W2303` / `N5104`, `#14173` / `N4841`):

1. **Pillar 1 (Unique Mod-`3` Sign Law & `U₁(3^b)` Discrete-Log Surjectivity)**:
   - Formalizes signed three-bit perturbations `Δ(i₁, i₂, i₃, s₁, s₂, s₃) = ∑_{r=1}^3 s_r 2^{i_r}`
     (`i₁ < i₂ < i₃`, `s_r ∈ {-1, 1}`) and exact three-bit binary bit-flip pairs (`popcount = 3`).
   - Proves the **Unique Mod-`3` Sign Law**: `3 ∣ (s₁ 2^{i₁} + s₂ 2^{i₂} + s₃ 2^{i₃})` holds if and
     only if `s₂ = (-1)^{i₂ - i₁} s₁` and `s₃ = (-1)^{i₃ - i₁} s₁`, reducing divisibility by `3^b`
     (`b ≥ 1`) uniquely to `1 + (-2)^a + (-2)^B ≡ 0 (mod 3^b)` (`a = i₂ - i₁ ≥ 1, B = i₃ - i₁ > a`).
   - Proves via `v₃((-2)^d - 1) = 1 + v₃(d)` that `-2` has exact multiplicative order `3^{b-1}`
     modulo `3^b` and maps `Fin (3^{b-1})` bijectively onto `U₁(3^b) = {u < 3^b : u ≡ 1 (mod 3)}`.
     Because `-(1 + (-2)^a) ≡ 1 (mod 3)` for every `a ≥ 1`, every `(b ≥ 1, a ≥ 1)` admits a unique
     discrete-log partner `B₀ < 3^{b-1}` and infinitely many `B = B₀ + m · 3^{b-1} > a` satisfying
     `3^b ∣ (1 + (-2)^a + (-2)^B)`.

2. **Pillar 2 (Universal Lower Bound `3^b ≤ 2^B + 2^{B-1} + 1`, Minimal Span Sequence
   `[2, 3, 5, 6, 14, 18, 33]`, and `O(b)`-Window Multi-Bit Existence)**:
   - Proves universally for `b ≥ 1` that every three-bit signed perturbation divisible by `3^b`
     with span `B = i₃ - i₁` satisfies `3^b ≤ 2^B + 2^{B-1} + 1` (and `3^b ≤ 2^B + 2^{B-1} - 1`
     whenever signs are not all equal, including `3^b ≤ 2^B - 1` for alternating signs).
   - Certifies in-kernel (`decide +kernel`) the exact minimal three-bit spans across `b = 1..7`:
     `B_min(3^b, 3-bits) = [2, 3, 5, 6, 14, 18, 33]` vs `B_min(3^b, 2-bits) = 3^{b-1} =
     [1, 3, 9, 27, 81, 243, 729]` (`5 < 9` at `b = 3`, `6 < 27` at `b = 4`, `33 < 729` at `b = 7`).
   - Proves the `O(b)`-window multi-bit existence theorem: whenever `3^b < 2^W` (in particular for
     `W = 2b`), adding `3^b · 2^t` to any `x` with zero bits on `[t, t + W)` changes at most `W`
     bits inside `[t, t + W)` while preserving `x ≡ y (mod 3^b)`, `x mod 2^t`, and `⌊x / 2^{t+W}⌋`.

3. **Pillar 3 (In-Kernel Mod-`9`, Mod-`27`, and Mod-`81` Three-Bit Sibling Redirections)**:
   - Certifies via `decide +kernel` inside `W2071`'s `q = 65889272032457749` block (`z = 2^{23} q +
     256 w + 16`) five genuine three-bit bit-flip pairs (`popcount(z₀ ^^^ z₁) = 3`) preserving
     `16 mod 256`, quotient `q`, residue mod `3^b`, all three pairwise-distinct step-`133`
     reference `(state, oddCount)` futures, and `Collatz.ReachesOne`, while redirecting `sib_6`:
     * Mod `9` (`b = 2`, minimal span `3`, bits `(8, 9, 11)`): `w = (22757, 22766)` (`2 mod 3`,
       `376 → 365`) and `w = (23205, 23214)` (`308 → 360`, `+52` steps);
     * Mod `27` (`b = 3`, minimal span `5 < 9` inside the two-bit forbidden zone, bits `(8, 10, 13)`):
       `w = (18773, 18800)` (`2 mod 3`, `-68`-step shift `360 → 292`), plus `w = (17561, 19640)`
       (`2 mod 3`, span `11`, `-73`-step shift `365 → 292`);
     * Mod `81` (`b = 4`, minimal span `6 ≪ 27`, impossible for any two-bit flip in `[8, 23)`,
       bits `(8, 12, 14)`): `w = (13960, 14041)` (`-68`-step shift `360 → 292`).

4. **Pillar 4 (`observeW2071` Indistinguishability & Predictor `L¹` Lower Bound)**:
   - Proves on both the minimal-span mod-`27` (`w = 18773, 18800`, span `5 < 9`) and mod-`81`
     (`w = 13960, 14041`, span `6 < 27`) three-bit pairs that `observeW2071` at `b = 3` (resp.
     `b = 4`) is identical between `z₀` and `z₁` while no one-bit or two-bit perturbation in their
     window can preserve residue mod `27` (resp. mod `81`), forcing combined `L¹` prediction error
     `≥ 68` across `292..359` (and date-averaged error `≥ 17 / 90` over `0..359`).
-/

namespace Collatz.ThreeBitTernaryRedirect

open scoped BigOperators

/-! ## Section 1: Unique Mod-`3` Sign Law and `U₁(3^b)` Discrete-Log Surjectivity -/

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

/-- Over `ℤ`, `2^d ≡ (-1)^d (mod 3)`. -/
theorem int_two_pow_emod_three_eq_neg_one_pow (d : ℕ) :
    ((2 : ℤ) ^ d) % 3 = ((-1 : ℤ) ^ d) % 3 := by
  induction d with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, pow_succ, Int.mul_emod, ih, ← Int.mul_emod]
    have hmod : ((-1 : ℤ) ^ n * 2) % 3 = ((-1 : ℤ) ^ n * (-1)) % 3 := by
      have hdvd : (3 : ℤ) ∣ ((-1 : ℤ) ^ n * 2 - (-1 : ℤ) ^ n * (-1)) :=
        ⟨(-1 : ℤ) ^ n, by ring⟩
      omega
    exact hmod

/-- Predicate that `s ∈ {-1, 1}` is a unit sign. -/
def IsUnitSign (s : ℤ) : Prop :=
  s = 1 ∨ s = -1

/-- Signed three-bit perturbation `s₁ 2^{i₁} + s₂ 2^{i₂} + s₃ 2^{i₃}` over `ℤ`. -/
def threeBitSignedDelta (i₁ i₂ i₃ : ℕ) (s₁ s₂ s₃ : ℤ) : ℤ :=
  s₁ * (2 : ℤ) ^ i₁ + s₂ * (2 : ℤ) ^ i₂ + s₃ * (2 : ℤ) ^ i₃

/-- Binary digit `(x / 2^i) % 2 ∈ {0, 1}` of `x` at bit position `i`. -/
def bitAt (x i : ℕ) : ℕ :=
  (x / 2 ^ i) % 2

/-- Computable binary Hamming weight (`popcount`) on `ℕ`. -/
def popcountNat (n : ℕ) : ℕ :=
  if h : n = 0 then
    0
  else
    n % 2 + popcountNat (n / 2)
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

/-- `x` and `y` differ by an exact three-bit binary bit-flip at positions `i₁ < i₂ < i₃`:
their bits at `i₁, i₂, i₃` are unequal, `(y : ℤ) - (x : ℤ)` equals the signed sum over those
three bits, and `popcountNat (x ^^^ y) = 3`. -/
def IsExactThreeBitFlipAt (x y i₁ i₂ i₃ : ℕ) : Prop :=
  i₁ < i₂ ∧ i₂ < i₃ ∧
  popcountNat (x ^^^ y) = 3 ∧
  bitAt x i₁ ≠ bitAt y i₁ ∧
  bitAt x i₂ ≠ bitAt y i₂ ∧
  bitAt x i₃ ≠ bitAt y i₃ ∧
  (y : ℤ) - (x : ℤ) =
    threeBitSignedDelta i₁ i₂ i₃
      ((bitAt y i₁ : ℤ) - (bitAt x i₁ : ℤ))
      ((bitAt y i₂ : ℤ) - (bitAt x i₂ : ℤ))
      ((bitAt y i₃ : ℤ) - (bitAt x i₃ : ℤ))

/-- Every `IsExactThreeBitFlipAt x y i₁ i₂ i₃` produces unit signs `s₁, s₂, s₃ ∈ {-1, 1}` such that
`(y : ℤ) - (x : ℤ) = threeBitSignedDelta i₁ i₂ i₃ s₁ s₂ s₃`. -/
theorem IsExactThreeBitFlipAt.exists_unitSigns {x y i₁ i₂ i₃ : ℕ}
    (h : IsExactThreeBitFlipAt x y i₁ i₂ i₃) :
    ∃ s₁ s₂ s₃ : ℤ,
      IsUnitSign s₁ ∧ IsUnitSign s₂ ∧ IsUnitSign s₃ ∧
      (y : ℤ) - (x : ℤ) = threeBitSignedDelta i₁ i₂ i₃ s₁ s₂ s₃ := by
  rcases h with ⟨_, _, _, hb1, hb2, hb3, hdiff⟩
  have hu1 : IsUnitSign ((bitAt y i₁ : ℤ) - (bitAt x i₁ : ℤ)) := by
    unfold IsUnitSign bitAt at *
    omega
  have hu2 : IsUnitSign ((bitAt y i₂ : ℤ) - (bitAt x i₂ : ℤ)) := by
    unfold IsUnitSign bitAt at *
    omega
  have hu3 : IsUnitSign ((bitAt y i₃ : ℤ) - (bitAt x i₃ : ℤ)) := by
    unfold IsUnitSign bitAt at *
    omega
  exact ⟨_, _, _, hu1, hu2, hu3, hdiff⟩

private lemma neg_one_pow_isUnitSign (d : ℕ) : IsUnitSign ((-1 : ℤ) ^ d) := by
  induction d with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [pow_succ]
    rcases ih with h1 | hm1
    · rw [h1]; exact Or.inr rfl
    · rw [hm1]; exact Or.inl rfl

private lemma int_coprime_three_pow_two_pow (b i : ℕ) :
    IsCoprime ((3 : ℤ) ^ b) ((2 : ℤ) ^ i) := by
  have hbase : IsCoprime (3 : ℤ) (2 : ℤ) := ⟨1, -1, by norm_num⟩
  exact (hbase.pow_left).pow_right

/-- **Unique Mod-`3` Sign Law for Three-Bit Perturbations (`W2303` / `N5104`)**:
For `i₁ ≤ i₂ ≤ i₃` and unit signs `s₁, s₂, s₃ ∈ {-1, 1}`,
`3 ∣ (s₁ 2^{i₁} + s₂ 2^{i₂} + s₃ 2^{i₃})` holds **if and only if**
`s₂ = (-1)^{i₂ - i₁} s₁` and `s₃ = (-1)^{i₃ - i₁} s₁`. -/
theorem threeBit_dvd_three_iff_unique_signs {i₁ i₂ i₃ : ℕ} {s₁ s₂ s₃ : ℤ}
    (h12 : i₁ ≤ i₂) (h23 : i₂ ≤ i₃)
    (hs₁ : IsUnitSign s₁) (hs₂ : IsUnitSign s₂) (hs₃ : IsUnitSign s₃) :
    ((3 : ℤ) ∣ threeBitSignedDelta i₁ i₂ i₃ s₁ s₂ s₃) ↔
      (s₂ = (-1 : ℤ) ^ (i₂ - i₁) * s₁ ∧ s₃ = (-1 : ℤ) ^ (i₃ - i₁) * s₁) := by
  set a := i₂ - i₁
  set B := i₃ - i₁
  have hi₂ : i₂ = i₁ + a := by omega
  have hi₃ : i₃ = i₁ + B := by omega
  have hs₁_sq : s₁ * s₁ = 1 := by
    rcases hs₁ with rfl | rfl <;> norm_num
  have hfac :
      threeBitSignedDelta i₁ i₂ i₃ s₁ s₂ s₃ =
        s₁ * (2 : ℤ) ^ i₁ * (1 + (s₁ * s₂) * (2 : ℤ) ^ a + (s₁ * s₃) * (2 : ℤ) ^ B) := by
    unfold threeBitSignedDelta
    rw [hi₂, hi₃, pow_add, pow_add]
    calc
      s₁ * (2 : ℤ) ^ i₁ + s₂ * ((2 : ℤ) ^ i₁ * (2 : ℤ) ^ a) +
          s₃ * ((2 : ℤ) ^ i₁ * (2 : ℤ) ^ B)
          = (2 : ℤ) ^ i₁ * (s₁ + (s₁ * s₁) * s₂ * (2 : ℤ) ^ a + (s₁ * s₁) * s₃ * (2 : ℤ) ^ B) := by
            rw [hs₁_sq]
            ring
      _ = s₁ * (2 : ℤ) ^ i₁ * (1 + (s₁ * s₂) * (2 : ℤ) ^ a + (s₁ * s₃) * (2 : ℤ) ^ B) := by ring
  have hcop_s1 : IsCoprime (3 : ℤ) s₁ := by
    rcases hs₁ with rfl | rfl
    · exact ⟨0, 1, by norm_num⟩
    · exact ⟨0, -1, by norm_num⟩
  have hcop_2 : IsCoprime (3 : ℤ) ((2 : ℤ) ^ i₁) := by
    simpa using int_coprime_three_pow_two_pow 1 i₁
  have hcop : IsCoprime (3 : ℤ) (s₁ * (2 : ℤ) ^ i₁) := hcop_s1.mul_right hcop_2
  have hdvd_iff :
      ((3 : ℤ) ∣ threeBitSignedDelta i₁ i₂ i₃ s₁ s₂ s₃) ↔
        ((3 : ℤ) ∣ (1 + (s₁ * s₂) * (2 : ℤ) ^ a + (s₁ * s₃) * (2 : ℤ) ^ B)) := by
    rw [hfac]
    constructor
    · exact hcop.dvd_of_dvd_mul_left
    · intro h
      exact dvd_mul_of_dvd_right h _
  rw [hdvd_iff]
  have hmod_diff :
      (3 : ℤ) ∣
        ((1 + (s₁ * s₂) * (2 : ℤ) ^ a + (s₁ * s₃) * (2 : ℤ) ^ B) -
         (1 + (s₁ * s₂) * (-1 : ℤ) ^ a + (s₁ * s₃) * (-1 : ℤ) ^ B)) := by
    have ha_mod := int_two_pow_emod_three_eq_neg_one_pow a
    have hB_mod := int_two_pow_emod_three_eq_neg_one_pow B
    have ha_dvd : (3 : ℤ) ∣ ((2 : ℤ) ^ a - (-1 : ℤ) ^ a) := by omega
    have hB_dvd : (3 : ℤ) ∣ ((2 : ℤ) ^ B - (-1 : ℤ) ^ B) := by omega
    have hrw :
        (1 + (s₁ * s₂) * (2 : ℤ) ^ a + (s₁ * s₃) * (2 : ℤ) ^ B) -
          (1 + (s₁ * s₂) * (-1 : ℤ) ^ a + (s₁ * s₃) * (-1 : ℤ) ^ B) =
        (s₁ * s₂) * ((2 : ℤ) ^ a - (-1 : ℤ) ^ a) +
          (s₁ * s₃) * ((2 : ℤ) ^ B - (-1 : ℤ) ^ B) := by ring
    rw [hrw]
    exact dvd_add (dvd_mul_of_dvd_right ha_dvd _) (dvd_mul_of_dvd_right hB_dvd _)
  have hdvd_reduced :
      ((3 : ℤ) ∣ (1 + (s₁ * s₂) * (2 : ℤ) ^ a + (s₁ * s₃) * (2 : ℤ) ^ B)) ↔
        ((3 : ℤ) ∣ (1 + (s₁ * s₂) * (-1 : ℤ) ^ a + (s₁ * s₃) * (-1 : ℤ) ^ B)) := by
    constructor
    · intro h
      have := dvd_sub h hmod_diff
      simpa using this
    · intro h
      have := dvd_add h hmod_diff
      simpa using this
  rw [hdvd_reduced]
  have hpa := neg_one_pow_isUnitSign a
  have hpB := neg_one_pow_isUnitSign B
  rcases hs₁ with rfl | rfl <;>
    rcases hs₂ with rfl | rfl <;>
    rcases hs₃ with rfl | rfl <;>
    rcases hpa with ha | ha <;>
    rcases hpB with hB | hB <;>
    rw [ha, hB] <;> norm_num

/-- Canonical three-bit polynomial `F₃(a, B) = 1 + (-2)^a + (-2)^B`. -/
def threeBitCanonicalFactor (a B : ℕ) : ℤ :=
  1 + (-2 : ℤ) ^ a + (-2 : ℤ) ^ B

/-- **Canonical Mod-`3^b` Reduction for Three-Bit Perturbations**:
For `b ≥ 1`, `i₁ ≤ i₂ ≤ i₃`, and unit signs `s₁, s₂, s₃ ∈ {-1, 1}`,
`3^b ∣ threeBitSignedDelta i₁ i₂ i₃ s₁ s₂ s₃` holds iff the unique sign law holds and
`3^b ∣ (1 + (-2)^{i₂ - i₁} + (-2)^{i₃ - i₁})`. -/
theorem threeBit_dvd_three_pow_iff {b i₁ i₂ i₃ : ℕ} {s₁ s₂ s₃ : ℤ}
    (hb : 1 ≤ b) (h12 : i₁ ≤ i₂) (h23 : i₂ ≤ i₃)
    (hs₁ : IsUnitSign s₁) (hs₂ : IsUnitSign s₂) (hs₃ : IsUnitSign s₃) :
    ((3 : ℤ) ^ b ∣ threeBitSignedDelta i₁ i₂ i₃ s₁ s₂ s₃) ↔
      (s₂ = (-1 : ℤ) ^ (i₂ - i₁) * s₁ ∧
       s₃ = (-1 : ℤ) ^ (i₃ - i₁) * s₁ ∧
       (3 : ℤ) ^ b ∣ threeBitCanonicalFactor (i₂ - i₁) (i₃ - i₁)) := by
  have h3_dvd_pow : (3 : ℤ) ∣ (3 : ℤ) ^ b := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hb
    rw [pow_add, pow_one]
    exact dvd_mul_right 3 _
  have hfact_when_signs :
      s₂ = (-1 : ℤ) ^ (i₂ - i₁) * s₁ →
      s₃ = (-1 : ℤ) ^ (i₃ - i₁) * s₁ →
      threeBitSignedDelta i₁ i₂ i₃ s₁ s₂ s₃ =
        s₁ * (2 : ℤ) ^ i₁ * threeBitCanonicalFactor (i₂ - i₁) (i₃ - i₁) := by
    intro h2 h3
    unfold threeBitSignedDelta threeBitCanonicalFactor
    have hi₂ : i₂ = i₁ + (i₂ - i₁) := by omega
    have hi₃ : i₃ = i₁ + (i₃ - i₁) := by omega
    have hneg2_a : (-2 : ℤ) ^ (i₂ - i₁) = (-1 : ℤ) ^ (i₂ - i₁) * (2 : ℤ) ^ (i₂ - i₁) := by
      have : (-2 : ℤ) = (-1 : ℤ) * 2 := by norm_num
      rw [this, mul_pow]
    have hneg2_B : (-2 : ℤ) ^ (i₃ - i₁) = (-1 : ℤ) ^ (i₃ - i₁) * (2 : ℤ) ^ (i₃ - i₁) := by
      have : (-2 : ℤ) = (-1 : ℤ) * 2 := by norm_num
      rw [this, mul_pow]
    conv_lhs =>
      rw [hi₂, hi₃, pow_add, pow_add]
    rw [h2, h3, hneg2_a, hneg2_B]
    ring
  have hcop_s1 : IsCoprime ((3 : ℤ) ^ b) s₁ := by
    rcases hs₁ with rfl | rfl
    · exact ⟨0, 1, by norm_num⟩
    · exact ⟨0, -1, by norm_num⟩
  have hcop : IsCoprime ((3 : ℤ) ^ b) (s₁ * (2 : ℤ) ^ i₁) :=
    hcop_s1.mul_right (int_coprime_three_pow_two_pow b i₁)
  constructor
  · intro hdvd
    have hdvd3 : (3 : ℤ) ∣ threeBitSignedDelta i₁ i₂ i₃ s₁ s₂ s₃ := dvd_trans h3_dvd_pow hdvd
    obtain ⟨h2, h3⟩ := (threeBit_dvd_three_iff_unique_signs h12 h23 hs₁ hs₂ hs₃).mp hdvd3
    rw [hfact_when_signs h2 h3] at hdvd
    exact ⟨h2, h3, hcop.dvd_of_dvd_mul_left hdvd⟩
  · rintro ⟨h2, h3, hdvd_fac⟩
    rw [hfact_when_signs h2 h3]
    exact dvd_mul_of_dvd_right hdvd_fac _

/-! ### `3`-Adic Valuation `v₃((-2)^d - 1) = 1 + v₃(d)` and `U₁(3^b)` Discrete-Log Bijection -/

/-- The `3`-divisible factor `|(-2)^d - 1| = 2^d - (-1)^d`:
`2^d - 1` for even `d`, and `2^d + 1` for odd `d`. -/
def twoBitDivFactor (d : ℕ) : ℕ :=
  if d % 2 = 0 then 2 ^ d - 1 else 2 ^ d + 1

/-- The `3`-coprime factor `2^d + (-1)^d`: `2^d + 1` for even `d`, `2^d - 1` for odd `d`. -/
def twoBitNonDivFactor (d : ℕ) : ℕ :=
  if d % 2 = 0 then 2 ^ d + 1 else 2 ^ d - 1

/-- Exact identity `|(-2)^d - 1| = twoBitDivFactor d` for every `d : ℕ`. -/
theorem natAbs_neg_two_pow_sub_one (d : ℕ) :
    ((-2 : ℤ) ^ d - 1).natAbs = twoBitDivFactor d := by
  unfold twoBitDivFactor
  have h2pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  by_cases hd : d % 2 = 0
  · rw [if_pos hd]
    obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k := ⟨d / 2, by omega⟩
    have hpow : (-2 : ℤ) ^ (2 * k) = (2 : ℤ) ^ (2 * k) := by
      have : (-2 : ℤ) ^ (2 * k) = ((-2 : ℤ) ^ 2) ^ k := by rw [pow_mul]
      have h2 : (2 : ℤ) ^ (2 * k) = ((2 : ℤ) ^ 2) ^ k := by rw [pow_mul]
      rw [this, h2]
      norm_num
    have hsub_cast : (2 : ℤ) ^ (2 * k) - 1 = ((2 ^ (2 * k) - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub h2pos]
      push_cast
      rfl
    rw [hpow, hsub_cast, Int.natAbs_natCast]
  · rw [if_neg hd]
    obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 1 := ⟨d / 2, by omega⟩
    have hpow : (-2 : ℤ) ^ (2 * k + 1) = -((2 : ℤ) ^ (2 * k + 1)) := by
      rw [pow_add, pow_one, pow_mul, pow_add, pow_one, pow_mul]
      norm_num
    have hneg_cast : -((2 : ℤ) ^ (2 * k + 1)) - 1 = -(((2 ^ (2 * k + 1) + 1 : ℕ) : ℤ)) := by
      push_cast
      ring
    rw [hpow, hneg_cast, Int.natAbs_neg, Int.natAbs_natCast]

theorem twoBitDivFactor_pos {d : ℕ} (hd : 0 < d) : 0 < twoBitDivFactor d := by
  unfold twoBitDivFactor
  have h2 : 2 ≤ 2 ^ d := by
    have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
    simpa using this
  split_ifs <;> omega

theorem not_three_dvd_twoBitNonDivFactor (d : ℕ) : ¬ (3 ∣ twoBitNonDivFactor d) := by
  unfold twoBitNonDivFactor
  have h2pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  have hmod := two_pow_mod_three d
  rw [Nat.dvd_iff_mod_eq_zero]
  split_ifs at hmod ⊢ <;> omega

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
  have hm0 : m ≠ 0 := fun h0 => hm (h0 ▸ dvd_zero 3)
  have ha_split : 3 ^ padicValNat 3 a * Nat.divMaxPow a 3 = a :=
    Nat.pow_padicValNat_mul_divMaxPow 3 a
  have hdiv_not : ¬ (3 ∣ Nat.divMaxPow a 3) := Nat.not_dvd_divMaxPow (by decide) ha
  have hdiv_ne : Nat.divMaxPow a 3 ≠ 0 := fun h0 => hdiv_not (h0 ▸ dvd_zero 3)
  have hprod_not : ¬ (3 ∣ Nat.divMaxPow a 3 * m) := by
    intro hdvd
    rcases (Nat.prime_three.dvd_mul).mp hdvd with h1 | h2
    · exact hdiv_not h1
    · exact hm h2
  have hprod_ne : Nat.divMaxPow a 3 * m ≠ 0 := mul_ne_zero hdiv_ne hm0
  have hrw : a * (3 * m) = 3 ^ (padicValNat 3 a + 1) * (Nat.divMaxPow a 3 * m) := by
    calc
      a * (3 * m) = (3 ^ padicValNat 3 a * Nat.divMaxPow a 3) * (3 * m) := by rw [ha_split]
      _ = 3 ^ (padicValNat 3 a + 1) * (Nat.divMaxPow a 3 * m) := by ring
  rw [hrw, padicValNat_base_pow_mul (by decide) hprod_ne (padicValNat 3 a + 1)]
  have hzero : padicValNat 3 (Nat.divMaxPow a 3 * m) = 0 :=
    padicValNat.eq_zero_iff.mpr (Or.inr (Or.inr hprod_not))
  omega

private lemma padicValNat_three_twoBitDivFactor_of_not_dvd {u : ℕ} (hnot : ¬ (3 ∣ u)) :
    padicValNat 3 (twoBitDivFactor u) = 1 := by
  have hu3 : u % 3 ≠ 0 := fun h0 => hnot (Nat.dvd_of_mod_eq_zero h0)
  have h9 := two_pow_mod_nine u
  have h2pos : 1 ≤ 2 ^ u := Nat.one_le_pow u 2 (by decide)
  have hmod9 : twoBitDivFactor u % 9 = 3 ∨ twoBitDivFactor u % 9 = 6 := by
    unfold twoBitDivFactor
    rcases (by omega : u % 6 = 1 ∨ u % 6 = 2 ∨ u % 6 = 4 ∨ u % 6 = 5) with h1 | h2 | h4 | h5
    · rw [if_neg (by omega)]; have : 2 ^ u % 9 = 2 := by rw [h9, h1]; rfl
      omega
    · rw [if_pos (by omega)]; have : 2 ^ u % 9 = 4 := by rw [h9, h2]; rfl
      omega
    · rw [if_pos (by omega)]; have : 2 ^ u % 9 = 7 := by rw [h9, h4]; rfl
      omega
    · rw [if_neg (by omega)]; have : 2 ^ u % 9 = 5 := by rw [h9, h5]; rfl
      omega
  let m := twoBitDivFactor u / 3
  have hsplit : twoBitDivFactor u = 1 * (3 * m) := by omega
  have hm_not : ¬ (3 ∣ m) := by
    rw [Nat.dvd_iff_mod_eq_zero]; omega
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
    have hX3 : 2 ^ (3 * d) = X ^ 3 := by dsimp [X]; rw [mul_comm 3 d, pow_mul]
    have hXmod : X % 3 = 1 := by dsimp [X]; rw [two_pow_mod_three, if_pos hpar]
    let k := X / 3
    have hXk : X = 3 * k + 1 := by omega
    have hcube : X ^ 3 - 1 = (X - 1) * (3 * (3 * k ^ 2 + 3 * k + 1)) := by
      have h1 : 1 ≤ X := by omega
      have h13 : 1 ≤ X ^ 3 := Nat.one_le_pow 3 X h1
      zify [h1, h13]; rw [hXk]; push_cast; ring
    have hm_not : ¬ (3 ∣ (3 * k ^ 2 + 3 * k + 1)) := by
      rw [Nat.dvd_iff_mod_eq_zero]; omega
    rw [hfac, hfac_d, hX3, hcube]
    exact padicValNat_three_mul_three_coprime (by omega) hm_not
  · have hpar3 : (3 * d) % 2 ≠ 0 := by omega
    have hfac : twoBitDivFactor (3 * d) = 2 ^ (3 * d) + 1 := by
      unfold twoBitDivFactor; simp [hpar3]
    have hfac_d : twoBitDivFactor d = 2 ^ d + 1 := by
      unfold twoBitDivFactor; simp [hpar]
    let X := 2 ^ d
    have hX_ge : 2 ≤ X := by
      have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
      simpa [X] using this
    have hX3 : 2 ^ (3 * d) = X ^ 3 := by dsimp [X]; rw [mul_comm 3 d, pow_mul]
    have hXmod : X % 3 = 2 := by dsimp [X]; rw [two_pow_mod_three, if_neg hpar]
    let k := X / 3
    have hXk : X = 3 * k + 2 := by omega
    have hcube : X ^ 3 + 1 = (X + 1) * (3 * (3 * k ^ 2 + 3 * k + 1)) := by
      zify; rw [hXk]; push_cast; ring
    have hm_not : ¬ (3 ∣ (3 * k ^ 2 + 3 * k + 1)) := by
      rw [Nat.dvd_iff_mod_eq_zero]; omega
    rw [hfac, hfac_d, hX3, hcube]
    exact padicValNat_three_mul_three_coprime (by omega) hm_not

/-- **Lifting-the-Exponent `3`-Adic Valuation Identity (`W2078` §4)**:
`v₃(twoBitDivFactor d) = 1 + v₃(d)` for every `d > 0`. -/
theorem padicValNat_three_twoBitDivFactor {d : ℕ} (hd : 0 < d) :
    padicValNat 3 (twoBitDivFactor d) = 1 + padicValNat 3 d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h3 : 3 ∣ d
    · rcases h3 with ⟨d', rfl⟩
      have hd'_pos : 0 < d' := by omega
      rw [padicValNat_three_twoBitDivFactor_mul_three hd'_pos, ih d' (by omega) hd'_pos,
        padicValNat_base_mul (by decide) (by omega : d' ≠ 0)]
      omega
    · rw [padicValNat_three_twoBitDivFactor_of_not_dvd h3]
      have hzero : padicValNat 3 d = 0 := padicValNat.eq_zero_iff.mpr (Or.inr (Or.inr h3))
      omega

/-- Direct `3`-adic valuation of `(-2)^d - 1`: `v₃(|(-2)^d - 1|) = 1 + v₃(d)` for `d > 0`. -/
theorem padicValNat_three_neg_two_pow_sub_one {d : ℕ} (hd : 0 < d) :
    padicValNat 3 ((-2 : ℤ) ^ d - 1).natAbs = 1 + padicValNat 3 d := by
  rw [natAbs_neg_two_pow_sub_one]
  exact padicValNat_three_twoBitDivFactor hd

/-- **Exact Order Criterion for `-2` Modulo `3^b`**:
For every `b ≥ 1` and `d > 0`, `3^b ∣ ((-2)^d - 1)` holds iff `3^(b - 1) ∣ d`. -/
theorem three_pow_dvd_neg_two_pow_sub_one_iff {b d : ℕ} (hb : 1 ≤ b) (hd : 0 < d) :
    ((3 : ℤ) ^ b ∣ ((-2 : ℤ) ^ d - 1)) ↔ 3 ^ (b - 1) ∣ d := by
  have hnat : ((3 : ℤ) ^ b ∣ ((-2 : ℤ) ^ d - 1)) ↔ 3 ^ b ∣ ((-2 : ℤ) ^ d - 1).natAbs := by
    have hcast : ((3 : ℤ) ^ b) = ((3 ^ b : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast, Int.ofNat_dvd_left]
  rw [hnat, natAbs_neg_two_pow_sub_one]
  have hne : twoBitDivFactor d ≠ 0 := Nat.ne_of_gt (twoBitDivFactor_pos hd)
  rw [Nat.pow_dvd_iff_le_padicValNat (by decide) hne, padicValNat_three_twoBitDivFactor hd,
    Nat.pow_dvd_iff_le_padicValNat (by decide) (Nat.ne_of_gt hd)]
  omega

/-- `-2` has exact multiplicative order `3^(b - 1)` modulo `3^b` (`b ≥ 1`):
`(-2)^(3^(b - 1)) ≡ 1 (mod 3^b)`, and `(-2)^d ≢ 1 (mod 3^b)` for all `0 < d < 3^(b - 1)`. -/
theorem neg_two_order_mod_three_pow {b : ℕ} (hb : 1 ≤ b) :
    ((3 : ℤ) ^ b ∣ ((-2 : ℤ) ^ (3 ^ (b - 1)) - 1)) ∧
    ∀ d : ℕ, 0 < d → d < 3 ^ (b - 1) → ¬ ((3 : ℤ) ^ b ∣ ((-2 : ℤ) ^ d - 1)) := by
  refine ⟨?_, ?_⟩
  · have hpos : 0 < 3 ^ (b - 1) := Nat.pos_of_ne_zero (by positivity)
    exact (three_pow_dvd_neg_two_pow_sub_one_iff hb hpos).mpr (dvd_refl _)
  · intro d hd_pos hd_lt hdvd
    have hdvd_d := (three_pow_dvd_neg_two_pow_sub_one_iff hb hd_pos).mp hdvd
    have hle := Nat.le_of_dvd hd_pos hdvd_d
    omega

/-- The principal `1 mod 3` unit coset `U₁(3^b) = {u < 3^b : u % 3 = 1}`. -/
def U1Coset (b : ℕ) : Finset ℕ :=
  (Finset.range (3 ^ b)).filter (fun u => u % 3 = 1)

/-- Explicit bijection `Fin (3^(b - 1)) ≃ {u : Fin (3^b) // u.1 % 3 = 1}` (`k ↦ 3k + 1`). -/
def u1LinearEquiv {b : ℕ} (hb : 1 ≤ b) :
    Fin (3 ^ (b - 1)) ≃ {u : Fin (3 ^ b) // u.1 % 3 = 1} where
  toFun k :=
    ⟨⟨3 * k.1 + 1, by
        have hpow : 3 * 3 ^ (b - 1) = 3 ^ b := by
          have hb1 : (b - 1) + 1 = b := by omega
          calc
            3 * 3 ^ (b - 1) = 3 ^ ((b - 1) + 1) := (pow_succ' 3 (b - 1)).symm
            _ = 3 ^ b := by rw [hb1]
        have hk := k.2
        omega⟩,
      by
        change (3 * k.1 + 1) % 3 = 1
        omega⟩
  invFun u :=
    ⟨u.1.1 / 3, by
      have hpow : 3 * 3 ^ (b - 1) = 3 ^ b := by
        have hb1 : (b - 1) + 1 = b := by omega
        calc
          3 * 3 ^ (b - 1) = 3 ^ ((b - 1) + 1) := (pow_succ' 3 (b - 1)).symm
          _ = 3 ^ b := by rw [hb1]
      have hu := u.1.2
      omega⟩
  left_inv k := by
    ext
    change (3 * k.1 + 1) / 3 = k.1
    omega
  right_inv u := by
    ext
    have hu_mod : u.1.1 % 3 = 1 := u.2
    change 3 * (u.1.1 / 3) + 1 = u.1.1
    omega

/-- Exact cardinality `#U₁(3^b) = 3^(b - 1)` for `b ≥ 1`. -/
theorem card_U1Coset {b : ℕ} (hb : 1 ≤ b) :
    (U1Coset b).card = 3 ^ (b - 1) ∧
    Fintype.card {u : Fin (3 ^ b) // u.1 % 3 = 1} = 3 ^ (b - 1) := by
  have hcard_sub : Fintype.card {u : Fin (3 ^ b) // u.1 % 3 = 1} = 3 ^ (b - 1) := by
    rw [← Fintype.card_congr (u1LinearEquiv hb)]
    simp
  refine ⟨?_, hcard_sub⟩
  have himg :
      U1Coset b =
        (Finset.range (3 ^ (b - 1))).map
          ⟨fun k => 3 * k + 1, fun x y h => by dsimp at h; omega⟩ := by
    have hpow : 3 * 3 ^ (b - 1) = 3 ^ b := by
      have hb1 : (b - 1) + 1 = b := by omega
      calc
        3 * 3 ^ (b - 1) = 3 ^ ((b - 1) + 1) := (pow_succ' 3 (b - 1)).symm
        _ = 3 ^ b := by rw [hb1]
    ext u
    simp only [U1Coset, Finset.mem_filter, Finset.mem_range, Finset.mem_map]
    constructor
    · rintro ⟨hu_lt, hu_mod⟩
      refine ⟨u / 3, by omega, ?_⟩
      change 3 * (u / 3) + 1 = u
      omega
    · rintro ⟨k, hk_lt, rfl⟩
      change 3 * k + 1 < 3 ^ b ∧ (3 * k + 1) % 3 = 1
      exact ⟨by omega, by omega⟩
  rw [himg, Finset.card_map, Finset.card_range]

/-- Canonical residue of `(-2)^k` modulo `3^b` in `{0, ..., 3^b - 1}`. -/
def negTwoPowMod (b k : ℕ) : ℕ :=
  (((-2 : ℤ) ^ k) % ((3 : ℤ) ^ b)).toNat

private lemma neg_two_pow_emod_three (k : ℕ) : ((-2 : ℤ) ^ k) % 3 = 1 := by
  induction k with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, Int.mul_emod, ih]
    decide

private lemma emod_three_pow_emod_three {b : ℕ} (hb : 1 ≤ b) (z : ℤ) :
    (z % ((3 : ℤ) ^ b)) % 3 = z % 3 := by
  rw [Int.emod_def z ((3 : ℤ) ^ b)]
  have hpow : (3 : ℤ) ^ b = 3 * (3 : ℤ) ^ (b - 1) := by
    have hb1 : (b - 1) + 1 = b := by omega
    calc
      (3 : ℤ) ^ b = (3 : ℤ) ^ ((b - 1) + 1) := by rw [hb1]
      _ = 3 * (3 : ℤ) ^ (b - 1) := by rw [pow_succ']
  have hmult :
      (3 : ℤ) ^ b * (z / (3 : ℤ) ^ b) =
        3 * ((3 : ℤ) ^ (b - 1) * (z / (3 : ℤ) ^ b)) := by
    rw [hpow]; ring
  rw [hmult]
  omega

private lemma negTwoPowMod_spec {b : ℕ} (hb : 1 ≤ b) (k : ℕ) :
    negTwoPowMod b k < 3 ^ b ∧
    ((negTwoPowMod b k : ℤ) : ℤ) = ((-2 : ℤ) ^ k) % ((3 : ℤ) ^ b) ∧
    negTwoPowMod b k % 3 = 1 := by
  have hmod_pos : (0 : ℤ) < (3 : ℤ) ^ b := by positivity
  have hnonneg : 0 ≤ ((-2 : ℤ) ^ k) % ((3 : ℤ) ^ b) := Int.emod_nonneg _ (ne_of_gt hmod_pos)
  have hlt_int : ((-2 : ℤ) ^ k) % ((3 : ℤ) ^ b) < (3 : ℤ) ^ b :=
    Int.emod_lt_of_pos _ hmod_pos
  have hcast : ((negTwoPowMod b k : ℕ) : ℤ) = ((-2 : ℤ) ^ k) % ((3 : ℤ) ^ b) := by
    unfold negTwoPowMod
    exact Int.toNat_of_nonneg hnonneg
  have hlt : negTwoPowMod b k < 3 ^ b := by
    have : ((negTwoPowMod b k : ℕ) : ℤ) < ((3 ^ b : ℕ) : ℤ) := by
      rw [hcast]
      simpa using hlt_int
    exact_mod_cast this
  have hmod3_int : ((negTwoPowMod b k : ℕ) : ℤ) % 3 = 1 := by
    rw [hcast, emod_three_pow_emod_three hb, neg_two_pow_emod_three]
  have hmod3 : negTwoPowMod b k % 3 = 1 := by omega
  exact ⟨hlt, hcast, hmod3⟩

/-- Map `k ↦ (-2)^k mod 3^b` from `Fin (3^(b - 1))` into `U₁(3^b)`. -/
def negTwoGeneratorMap {b : ℕ} (hb : 1 ≤ b) (k : Fin (3 ^ (b - 1))) :
    {u : Fin (3 ^ b) // u.1 % 3 = 1} :=
  ⟨⟨negTwoPowMod b k.1, (negTwoPowMod_spec hb k.1).1⟩, (negTwoPowMod_spec hb k.1).2.2⟩

/-- **`U₁(3^b)` Generation Theorem (`W2303` / `N5104`)**:
`k ↦ (-2)^k mod 3^b` is a bijection from `Fin (3^(b - 1))` onto `U₁(3^b) = {u < 3^b : u % 3 = 1}`. -/
theorem negTwoGeneratorMap_bijective {b : ℕ} (hb : 1 ≤ b) :
    Function.Bijective (negTwoGeneratorMap hb) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have hval : negTwoPowMod b x.1 = negTwoPowMod b y.1 :=
      congrArg (fun u => u.1.1) hxy
    have hcast_x := (negTwoPowMod_spec hb x.1).2.1
    have hcast_y := (negTwoPowMod_spec hb y.1).2.1
    have hmod_eq : ((-2 : ℤ) ^ x.1) % ((3 : ℤ) ^ b) = ((-2 : ℤ) ^ y.1) % ((3 : ℤ) ^ b) := by
      rw [← hcast_x, ← hcast_y, hval]
    have hcop_pow : ∀ m : ℕ, IsCoprime ((3 : ℤ) ^ b) ((-2 : ℤ) ^ m) := by
      intro m
      have hbase : IsCoprime (3 : ℤ) (-2 : ℤ) := ⟨1, 1, by norm_num⟩
      exact (hbase.pow_left).pow_right
    rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
    · exfalso
      have hdvd_diff : (3 : ℤ) ^ b ∣ ((-2 : ℤ) ^ y.1 - (-2 : ℤ) ^ x.1) :=
        Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod_eq, sub_self, Int.zero_emod])
      have hyx : y.1 = x.1 + (y.1 - x.1) := by omega
      have hfac :
          (-2 : ℤ) ^ y.1 - (-2 : ℤ) ^ x.1 =
            (-2 : ℤ) ^ x.1 * ((-2 : ℤ) ^ (y.1 - x.1) - 1) := by
        conv_lhs => rw [hyx, pow_add]
        ring
      rw [hfac] at hdvd_diff
      have hdvd1 := (hcop_pow x.1).dvd_of_dvd_mul_left hdvd_diff
      exact (neg_two_order_mod_three_pow hb).2 (y.1 - x.1) (by omega) (by omega) hdvd1
    · exact Fin.ext heq
    · exfalso
      have hdvd_diff : (3 : ℤ) ^ b ∣ ((-2 : ℤ) ^ x.1 - (-2 : ℤ) ^ y.1) :=
        Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod_eq, sub_self, Int.zero_emod])
      have hxy' : x.1 = y.1 + (x.1 - y.1) := by omega
      have hfac :
          (-2 : ℤ) ^ x.1 - (-2 : ℤ) ^ y.1 =
            (-2 : ℤ) ^ y.1 * ((-2 : ℤ) ^ (x.1 - y.1) - 1) := by
        conv_lhs => rw [hxy', pow_add]
        ring
      rw [hfac] at hdvd_diff
      have hdvd1 := (hcop_pow y.1).dvd_of_dvd_mul_left hdvd_diff
      exact (neg_two_order_mod_three_pow hb).2 (x.1 - y.1) (by omega) (by omega) hdvd1
  · rw [(card_U1Coset hb).2]
    simp

/-- **Unique Discrete-Log Partner & Infinite Family for Three-Bit Mod-`3^b` Perturbations
(`W2303` / `N5104`)**:
For every `b ≥ 1` and every `a ≥ 1`:
1. `-(1 + (-2)^a) ≡ 1 (mod 3)`, so its mod-`3^b` residue lies in `U₁(3^b)`;
2. There exists a **unique** `B₀ < 3^(b - 1)` such that `3^b ∣ (1 + (-2)^a + (-2)^B₀)`;
3. For every `B : ℕ`, `3^b ∣ (1 + (-2)^a + (-2)^B)` iff `B % 3^(b - 1) = B₀`;
4. In particular, for every `m ≥ a / 3^(b - 1) + 1`, `B = B₀ + m · 3^(b - 1)` satisfies
   `a < B` and `3^b ∣ (1 + (-2)^a + (-2)^B)`. -/
theorem exists_unique_threeBit_discreteLog_partner {b a : ℕ} (hb : 1 ≤ b) (ha : 1 ≤ a) :
    ((-(1 + (-2 : ℤ) ^ a)) % 3 = 1) ∧
    ∃ B₀ : ℕ,
      B₀ < 3 ^ (b - 1) ∧
      ((3 : ℤ) ^ b ∣ threeBitCanonicalFactor a B₀) ∧
      (∀ B₁ : ℕ, B₁ < 3 ^ (b - 1) → ((3 : ℤ) ^ b ∣ threeBitCanonicalFactor a B₁) → B₁ = B₀) ∧
      (∀ B : ℕ, ((3 : ℤ) ^ b ∣ threeBitCanonicalFactor a B) ↔ B % 3 ^ (b - 1) = B₀) ∧
      (∀ m : ℕ, a / 3 ^ (b - 1) + 1 ≤ m →
        a < B₀ + m * 3 ^ (b - 1) ∧
        ((3 : ℤ) ^ b ∣ threeBitCanonicalFactor a (B₀ + m * 3 ^ (b - 1)))) := by
  have _ : 1 ≤ a := ha
  have htarget_mod3 : (-(1 + (-2 : ℤ) ^ a)) % 3 = 1 := by
    have hpow3 := neg_two_pow_emod_three a
    omega
  have hmod_pos : (0 : ℤ) < (3 : ℤ) ^ b := by positivity
  let tInt : ℤ := (-(1 + (-2 : ℤ) ^ a)) % ((3 : ℤ) ^ b)
  have ht_nonneg : 0 ≤ tInt := Int.emod_nonneg _ (ne_of_gt hmod_pos)
  have ht_lt_int : tInt < (3 : ℤ) ^ b := Int.emod_lt_of_pos _ hmod_pos
  let tNat : ℕ := tInt.toNat
  have ht_cast : (tNat : ℤ) = tInt := Int.toNat_of_nonneg ht_nonneg
  have ht_lt : tNat < 3 ^ b := by
    have : (tNat : ℤ) < ((3 ^ b : ℕ) : ℤ) := by
      rw [ht_cast]
      simpa using ht_lt_int
    exact_mod_cast this
  have ht_mod3 : tNat % 3 = 1 := by
    have ht_int3 : (tNat : ℤ) % 3 = 1 := by
      rw [ht_cast]
      dsimp [tInt]
      rw [emod_three_pow_emod_three hb, htarget_mod3]
    omega
  let targetElem : {u : Fin (3 ^ b) // u.1 % 3 = 1} := ⟨⟨tNat, ht_lt⟩, ht_mod3⟩
  have hbij := negTwoGeneratorMap_bijective hb
  obtain ⟨k₀, hk₀_eq⟩ := hbij.2 targetElem
  have hdvd_iff_negTwoMod : ∀ B : ℕ,
      ((3 : ℤ) ^ b ∣ threeBitCanonicalFactor a B) ↔ negTwoPowMod b B = tNat := by
    intro B
    unfold threeBitCanonicalFactor
    have hB_cast := (negTwoPowMod_spec hb B).2.1
    constructor
    · intro hdvd
      have hmod_eq : ((-2 : ℤ) ^ B) % ((3 : ℤ) ^ b) = tInt := by
        dsimp [tInt]
        have hzero : (1 + (-2 : ℤ) ^ a + (-2 : ℤ) ^ B) % ((3 : ℤ) ^ b) = 0 :=
          Int.emod_eq_zero_of_dvd hdvd
        have hsum_eq : (-2 : ℤ) ^ B = (1 + (-2 : ℤ) ^ a + (-2 : ℤ) ^ B) + (-(1 + (-2 : ℤ) ^ a)) := by
          ring
        rw [hsum_eq, Int.add_emod, hzero, zero_add, Int.emod_emod]
      have hcast_eq : (negTwoPowMod b B : ℤ) = (tNat : ℤ) := by
        rw [hB_cast, ht_cast, hmod_eq]
      exact_mod_cast hcast_eq
    · intro heq
      have hmod_eq : ((-2 : ℤ) ^ B) % ((3 : ℤ) ^ b) = (-(1 + (-2 : ℤ) ^ a)) % ((3 : ℤ) ^ b) := by
        dsimp [tInt] at ht_cast
        rw [← hB_cast, heq, ht_cast]
      have hdiff :
          (3 : ℤ) ^ b ∣ ((-2 : ℤ) ^ B - (-(1 + (-2 : ℤ) ^ a))) := by
        exact Int.dvd_of_emod_eq_zero (by
          rw [Int.sub_emod, hmod_eq, sub_self, Int.zero_emod])
      have hrw : (-2 : ℤ) ^ B - (-(1 + (-2 : ℤ) ^ a)) = 1 + (-2 : ℤ) ^ a + (-2 : ℤ) ^ B := by ring
      rwa [hrw] at hdiff
  have hk₀_val : negTwoPowMod b k₀.1 = tNat := congrArg (fun u => u.1.1) hk₀_eq
  have hper_mod : ∀ B : ℕ, negTwoPowMod b B = negTwoPowMod b (B % 3 ^ (b - 1)) := by
    intro B
    let r := B % 3 ^ (b - 1)
    let q := B / 3 ^ (b - 1)
    have hB_decomp : B = r + 3 ^ (b - 1) * q := (Nat.mod_add_div B (3 ^ (b - 1))).symm
    have hord_q : (3 : ℤ) ^ b ∣ ((-2 : ℤ) ^ (3 ^ (b - 1) * q) - 1) := by
      by_cases hq0 : q = 0
      · rw [hq0]; simp
      · have hpos : 0 < 3 ^ (b - 1) * q :=
          Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) (Nat.pos_of_ne_zero hq0)
        exact (three_pow_dvd_neg_two_pow_sub_one_iff hb hpos).mpr (dvd_mul_right _ _)
    have hdiff_pow : (3 : ℤ) ^ b ∣ ((-2 : ℤ) ^ B - (-2 : ℤ) ^ r) := by
      have hfac :
          (-2 : ℤ) ^ B - (-2 : ℤ) ^ r =
            (-2 : ℤ) ^ r * ((-2 : ℤ) ^ (3 ^ (b - 1) * q) - 1) := by
        conv_lhs => rw [hB_decomp, pow_add]
        ring
      rw [hfac]
      exact dvd_mul_of_dvd_right hord_q _
    have hmod_eq :
        ((-2 : ℤ) ^ B) % ((3 : ℤ) ^ b) = ((-2 : ℤ) ^ r) % ((3 : ℤ) ^ b) := by
      have hzero : ((-2 : ℤ) ^ B - (-2 : ℤ) ^ r) % ((3 : ℤ) ^ b) = 0 :=
        Int.emod_eq_zero_of_dvd hdiff_pow
      have hB_eq : (-2 : ℤ) ^ B = ((-2 : ℤ) ^ B - (-2 : ℤ) ^ r) + (-2 : ℤ) ^ r := by ring
      conv_lhs => rw [hB_eq, Int.add_emod, hzero, zero_add, Int.emod_emod]
    unfold negTwoPowMod
    dsimp [r] at hmod_eq
    rw [hmod_eq]
  refine ⟨htarget_mod3, k₀.1, k₀.2, (hdvd_iff_negTwoMod k₀.1).mpr hk₀_val, ?_, ?_, ?_⟩
  · intro B₁ hB₁_lt hdvd₁
    have hval₁ := (hdvd_iff_negTwoMod B₁).mp hdvd₁
    have helem_eq : negTwoGeneratorMap hb ⟨B₁, hB₁_lt⟩ = negTwoGeneratorMap hb k₀ := by
      ext
      dsimp [negTwoGeneratorMap]
      rw [hval₁, hk₀_val]
    exact congrArg Fin.val (hbij.1 helem_eq)
  · intro B
    rw [hdvd_iff_negTwoMod, hper_mod B]
    have hr_lt : B % 3 ^ (b - 1) < 3 ^ (b - 1) :=
      Nat.mod_lt _ (Nat.pos_of_ne_zero (by positivity))
    constructor
    · intro hval
      have helem_eq :
          negTwoGeneratorMap hb ⟨B % 3 ^ (b - 1), hr_lt⟩ = negTwoGeneratorMap hb k₀ := by
        ext
        dsimp [negTwoGeneratorMap]
        rw [hval, hk₀_val]
      exact congrArg Fin.val (hbij.1 helem_eq)
    · intro hrem_eq
      rw [hrem_eq, hk₀_val]
  · intro m hm
    have hord_pos : 0 < 3 ^ (b - 1) := Nat.pos_of_ne_zero (by positivity)
    have ha_lt : a < (a / 3 ^ (b - 1) + 1) * 3 ^ (b - 1) := by
      have hdiv_mod := Nat.div_add_mod a (3 ^ (b - 1))
      have hrem_lt := Nat.mod_lt a hord_pos
      nlinarith
    have hm_le :
        (a / 3 ^ (b - 1) + 1) * 3 ^ (b - 1) ≤ k₀.1 + m * 3 ^ (b - 1) := by
      have := Nat.mul_le_mul_right (3 ^ (b - 1)) hm
      omega
    refine ⟨lt_of_lt_of_le ha_lt hm_le, ?_⟩
    rw [hdvd_iff_negTwoMod, hper_mod]
    have hrem : (k₀.1 + m * 3 ^ (b - 1)) % 3 ^ (b - 1) = k₀.1 := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k₀.2]
    rw [hrem, hk₀_val]

/-! ## Section 2: Universal Magnitude Lower Bound, Minimal Spans `[2, 3, 5, 6, 14, 18, 33]`,
and `O(b)` Multi-Bit Window Existence -/

/-- `threeBitCanonicalFactor a B = 1 + (-2)^a + (-2)^B` is always odd (hence nonzero) for
`1 ≤ a` and `1 ≤ B`. -/
theorem threeBitCanonicalFactor_ne_zero {a B : ℕ} (ha : 1 ≤ a) (hB : 1 ≤ B) :
    threeBitCanonicalFactor a B ≠ 0 := by
  unfold threeBitCanonicalFactor
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨B', rfl⟩ := Nat.exists_eq_add_of_le hB
  rw [pow_add, pow_one, pow_add, pow_one]
  omega

/-- **Universal Magnitude Lower Bound for Three-Bit Mod-`3^b` Perturbations (`W2303` / `N5104`)**:
For any `b ≥ 1`, `i₁ < i₂ < i₃` (`B = i₃ - i₁ ≥ 2`), and unit signs `s₁, s₂, s₃ ∈ {-1, 1}`
with `3^b ∣ threeBitSignedDelta i₁ i₂ i₃ s₁ s₂ s₃`:
1. Always `3^b ≤ 2^B + 2^(B - 1) + 1`;
2. Whenever the three signs are not all equal (`¬ (s₁ = s₂ ∧ s₂ = s₃)`),
   `3^b ≤ 2^B + 2^(B - 1) - 1`;
3. Whenever the signs alternate (`s₂ = -s₁ ∧ s₃ = s₁`), `3^b ≤ 2^B - 1 ≤ 2^B + 2^(B - 1) - 1`. -/
theorem threeBit_three_pow_le_span_bound {b i₁ i₂ i₃ : ℕ} {s₁ s₂ s₃ : ℤ}
    (hb : 1 ≤ b) (h12 : i₁ < i₂) (h23 : i₂ < i₃)
    (hs₁ : IsUnitSign s₁) (hs₂ : IsUnitSign s₂) (hs₃ : IsUnitSign s₃)
    (hdvd : (3 : ℤ) ^ b ∣ threeBitSignedDelta i₁ i₂ i₃ s₁ s₂ s₃) :
    3 ^ b ≤ 2 ^ (i₃ - i₁) + 2 ^ (i₃ - i₁ - 1) + 1 ∧
    (¬ (s₁ = s₂ ∧ s₂ = s₃) → 3 ^ b ≤ 2 ^ (i₃ - i₁) + 2 ^ (i₃ - i₁ - 1) - 1) ∧
    (s₂ = -s₁ ∧ s₃ = s₁ → 3 ^ b ≤ 2 ^ (i₃ - i₁) - 1) := by
  obtain ⟨hs₂_eq, hs₃_eq, hdvd_fac⟩ :=
    (threeBit_dvd_three_pow_iff hb (le_of_lt h12) (le_of_lt h23) hs₁ hs₂ hs₃).mp hdvd
  set a := i₂ - i₁
  set B := i₃ - i₁
  have ha1 : 1 ≤ a := by omega
  have hB2 : 2 ≤ B := by omega
  have ha_le : a ≤ B - 1 := by omega
  have hpow_a_le : 2 ^ a ≤ 2 ^ (B - 1) := Nat.pow_le_pow_right (by decide) ha_le
  have hpow_a_ge2 : 2 ≤ 2 ^ a := by
    have : 2 ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha1
    simpa using this
  have hpow_a_lt_B : 2 ^ a < 2 ^ B := Nat.pow_lt_pow_right (by decide) (by omega)
  have hne0 : threeBitCanonicalFactor a B ≠ 0 :=
    threeBitCanonicalFactor_ne_zero ha1 (by omega)
  have hdvd_nat : 3 ^ b ∣ (threeBitCanonicalFactor a B).natAbs := by
    have hcast : ((3 ^ b : ℕ) : ℤ) = (3 : ℤ) ^ b := by push_cast; rfl
    exact Int.ofNat_dvd_left.mp (hcast ▸ hdvd_fac)
  have hle_abs : 3 ^ b ≤ (threeBitCanonicalFactor a B).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hne0) hdvd_nat
  have hneg2_val : ∀ k : ℕ, (-2 : ℤ) ^ k = if k % 2 = 0 then (2 : ℤ) ^ k else -((2 : ℤ) ^ k) := by
    intro k
    by_cases hk : k % 2 = 0
    · rw [if_pos hk]
      obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
      have h1 : (-2 : ℤ) ^ (2 * m) = ((-2 : ℤ) ^ 2) ^ m := by rw [pow_mul]
      have h2 : (2 : ℤ) ^ (2 * m) = ((2 : ℤ) ^ 2) ^ m := by rw [pow_mul]
      rw [h1, h2]; norm_num
    · rw [if_neg hk]
      obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
      rw [pow_add, pow_one, pow_mul, pow_add, pow_one, pow_mul]
      norm_num
  have hneg1_val : ∀ k : ℕ, (-1 : ℤ) ^ k = if k % 2 = 0 then 1 else -1 := by
    intro k
    by_cases hk : k % 2 = 0
    · rw [if_pos hk]
      obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
      rw [pow_mul]; norm_num
    · rw [if_neg hk]
      obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
      rw [pow_add, pow_one, pow_mul]; norm_num
  have ha_int_le : ((2 : ℤ) ^ a) ≤ ((2 : ℤ) ^ (B - 1)) := by exact_mod_cast hpow_a_le
  have ha_int_ge2 : (2 : ℤ) ≤ (2 : ℤ) ^ a := by exact_mod_cast hpow_a_ge2
  have ha_int_lt_B : ((2 : ℤ) ^ a) < ((2 : ℤ) ^ B) := by exact_mod_cast hpow_a_lt_B
  refine ⟨?_, ?_, ?_⟩
  · have habs_le : (threeBitCanonicalFactor a B).natAbs ≤ 2 ^ B + 2 ^ (B - 1) + 1 := by
      unfold threeBitCanonicalFactor
      rw [hneg2_val a, hneg2_val B]
      by_cases ha_par : a % 2 = 0 <;> by_cases hB_par : B % 2 = 0 <;>
        simp only [ha_par, hB_par, ↓reduceIte]
      · have : ((1 + (2 : ℤ) ^ a + (2 : ℤ) ^ B).natAbs : ℤ) ≤
            (2 : ℤ) ^ B + (2 : ℤ) ^ (B - 1) + 1 := by omega
        exact_mod_cast this
      · have : ((1 + (2 : ℤ) ^ a + -((2 : ℤ) ^ B)).natAbs : ℤ) ≤
            (2 : ℤ) ^ B + (2 : ℤ) ^ (B - 1) + 1 := by omega
        exact_mod_cast this
      · have : ((1 + -((2 : ℤ) ^ a) + (2 : ℤ) ^ B).natAbs : ℤ) ≤
            (2 : ℤ) ^ B + (2 : ℤ) ^ (B - 1) + 1 := by omega
        exact_mod_cast this
      · have : ((1 + -((2 : ℤ) ^ a) + -((2 : ℤ) ^ B)).natAbs : ℤ) ≤
            (2 : ℤ) ^ B + (2 : ℤ) ^ (B - 1) + 1 := by omega
        exact_mod_cast this
    exact le_trans hle_abs habs_le
  · intro hnot_all_eq
    have hnot_both_even : ¬ (a % 2 = 0 ∧ B % 2 = 0) := by
      rintro ⟨ha_par, hB_par⟩
      apply hnot_all_eq
      rw [hs₂_eq, hs₃_eq, hneg1_val a, hneg1_val B, if_pos ha_par, if_pos hB_par]
      simp
    have hpos_2B : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by decide)
    have hpos_rhs : 1 ≤ 2 ^ B + 2 ^ (B - 1) := by omega
    have hrhs_cast : ((2 ^ B + 2 ^ (B - 1) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ B + (2 : ℤ) ^ (B - 1) - 1 := by
      rw [Nat.cast_sub hpos_rhs]
      push_cast
      rfl
    have habs_le : (threeBitCanonicalFactor a B).natAbs ≤ 2 ^ B + 2 ^ (B - 1) - 1 := by
      unfold threeBitCanonicalFactor
      rw [hneg2_val a, hneg2_val B]
      by_cases ha_par : a % 2 = 0 <;> by_cases hB_par : B % 2 = 0
      · exact False.elim (hnot_both_even ⟨ha_par, hB_par⟩)
      · simp only [ha_par, hB_par, ↓reduceIte]
        have : ((1 + (2 : ℤ) ^ a + -((2 : ℤ) ^ B)).natAbs : ℤ) ≤
            (2 : ℤ) ^ B + (2 : ℤ) ^ (B - 1) - 1 := by omega
        rw [← hrhs_cast] at this
        exact_mod_cast this
      · simp only [ha_par, hB_par, ↓reduceIte]
        have : ((1 + -((2 : ℤ) ^ a) + (2 : ℤ) ^ B).natAbs : ℤ) ≤
            (2 : ℤ) ^ B + (2 : ℤ) ^ (B - 1) - 1 := by omega
        rw [← hrhs_cast] at this
        exact_mod_cast this
      · simp only [ha_par, hB_par, ↓reduceIte]
        have : ((1 + -((2 : ℤ) ^ a) + -((2 : ℤ) ^ B)).natAbs : ℤ) ≤
            (2 : ℤ) ^ B + (2 : ℤ) ^ (B - 1) - 1 := by omega
        rw [← hrhs_cast] at this
        exact_mod_cast this
    exact le_trans hle_abs habs_le
  · rintro ⟨halt2, halt3⟩
    have hs1_ne0 : s₁ ≠ 0 := by
      rcases hs₁ with rfl | rfl <;> norm_num
    have ha_odd : a % 2 ≠ 0 := by
      intro ha_even
      rw [hneg1_val a, if_pos ha_even, one_mul] at hs₂_eq
      omega
    have hB_even : B % 2 = 0 := by
      by_contra hB_odd
      rw [hneg1_val B, if_neg hB_odd] at hs₃_eq
      omega
    have hpos_2B : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by decide)
    have h2B_cast : ((2 ^ B - 1 : ℕ) : ℤ) = (2 : ℤ) ^ B - 1 := by
      rw [Nat.cast_sub hpos_2B]
      push_cast
      rfl
    have habs_le : (threeBitCanonicalFactor a B).natAbs ≤ 2 ^ B - 1 := by
      unfold threeBitCanonicalFactor
      rw [hneg2_val a, hneg2_val B, if_neg ha_odd, if_pos hB_even]
      have : ((1 + -((2 : ℤ) ^ a) + (2 : ℤ) ^ B).natAbs : ℤ) ≤ (2 : ℤ) ^ B - 1 := by omega
      rw [← h2B_cast] at this
      exact_mod_cast this
    exact le_trans hle_abs habs_le

/-! ### Exact Minimal Three-Bit Span Sequence `[2, 3, 5, 6, 14, 18, 33]` (`b = 1..7`) -/

/-- Decidable check whether span `B` admits `1 ≤ a < B` with `3^b ∣ (1 + (-2)^a + (-2)^B)`. -/
def hasThreeBitSpanBool (b B : ℕ) : Bool :=
  (List.range B).any fun a =>
    decide (1 ≤ a) && decide (((3 : ℤ) ^ b) ∣ threeBitCanonicalFactor a B)

theorem hasThreeBitSpanBool_iff (b B : ℕ) :
    hasThreeBitSpanBool b B = true ↔
      ∃ a : ℕ, 1 ≤ a ∧ a < B ∧ ((3 : ℤ) ^ b ∣ threeBitCanonicalFactor a B) := by
  unfold hasThreeBitSpanBool
  rw [List.any_eq_true]
  simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a, haB, ha1, hdvd⟩
    exact ⟨a, ha1, haB, hdvd⟩
  · rintro ⟨a, ha1, haB, hdvd⟩
    exact ⟨a, haB, ha1, hdvd⟩

/-- Predicate that `B` is the **exact minimal** three-bit span modulo `3^b`:
`B` admits a three-bit mod-`3^b` solution and no `B' < B` does. -/
def IsMinThreeBitSpan (b B : ℕ) : Prop :=
  (∃ a : ℕ, 1 ≤ a ∧ a < B ∧ ((3 : ℤ) ^ b ∣ threeBitCanonicalFactor a B)) ∧
  ∀ B' < B, ¬ (∃ a : ℕ, 1 ≤ a ∧ a < B' ∧ ((3 : ℤ) ^ b ∣ threeBitCanonicalFactor a B'))

/-- Decidable certificate checker for `IsMinThreeBitSpan b B`. -/
def checkMinThreeBitSpanBool (b B : ℕ) : Bool :=
  hasThreeBitSpanBool b B &&
  (List.range B).all (fun B' => !hasThreeBitSpanBool b B')

theorem checkMinThreeBitSpanBool_sound {b B : ℕ}
    (h : checkMinThreeBitSpanBool b B = true) :
    IsMinThreeBitSpan b B := by
  unfold checkMinThreeBitSpanBool at h
  rw [Bool.and_eq_true] at h
  rcases h with ⟨hhit, hprev⟩
  refine ⟨(hasThreeBitSpanBool_iff b B).mp hhit, ?_⟩
  intro B' hB' hex
  have hall := List.all_eq_true.mp hprev B' (List.mem_range.mpr hB')
  have htrue := (hasThreeBitSpanBool_iff b B').mpr hex
  rw [htrue] at hall
  cases hall

/-- Exact minimal two-bit mod-`3^b` span `B_min(3^b, 2-bits) = 3^(b - 1)`. -/
def twoBitMinSpan (b : ℕ) : ℕ :=
  3 ^ (b - 1)

/-- **In-Kernel Minimal Three-Bit Span Collapse Certificate (`b = 1..7`, `W2303` / `N5104`)**:
Certifies in-kernel (`decide +kernel`) that the exact minimal three-bit spans for `b = 1..7` are
`[2, 3, 5, 6, 14, 18, 33]`, contrasting directly with `[1, 3, 9, 27, 81, 243, 729]` for two-bit
perturbations (`5 < 9` at `b = 3`, `6 < 27` at `b = 4`, `33 < 729` with `22 * 33 < 729` at `b = 7`). -/
theorem minThreeBitSpan_sequence_b1_to_b7 :
    IsMinThreeBitSpan 1 2 ∧
    IsMinThreeBitSpan 2 3 ∧
    IsMinThreeBitSpan 3 5 ∧
    IsMinThreeBitSpan 4 6 ∧
    IsMinThreeBitSpan 5 14 ∧
    IsMinThreeBitSpan 6 18 ∧
    IsMinThreeBitSpan 7 33 ∧
    ([1, 2, 3, 4, 5, 6, 7].map twoBitMinSpan) = [1, 3, 9, 27, 81, 243, 729] ∧
    5 < twoBitMinSpan 3 ∧
    6 < twoBitMinSpan 4 ∧
    14 < twoBitMinSpan 5 ∧
    18 < twoBitMinSpan 6 ∧
    33 < twoBitMinSpan 7 ∧
    22 * 33 < twoBitMinSpan 7 := by
  have hchecks :
      checkMinThreeBitSpanBool 1 2 = true ∧
      checkMinThreeBitSpanBool 2 3 = true ∧
      checkMinThreeBitSpanBool 3 5 = true ∧
      checkMinThreeBitSpanBool 4 6 = true ∧
      checkMinThreeBitSpanBool 5 14 = true ∧
      checkMinThreeBitSpanBool 6 18 = true ∧
      checkMinThreeBitSpanBool 7 33 = true ∧
      ([1, 2, 3, 4, 5, 6, 7].map twoBitMinSpan) = [1, 3, 9, 27, 81, 243, 729] ∧
      5 < twoBitMinSpan 3 ∧
      6 < twoBitMinSpan 4 ∧
      14 < twoBitMinSpan 5 ∧
      18 < twoBitMinSpan 6 ∧
      33 < twoBitMinSpan 7 ∧
      22 * 33 < twoBitMinSpan 7 := by decide +kernel
  exact ⟨checkMinThreeBitSpanBool_sound hchecks.1,
    checkMinThreeBitSpanBool_sound hchecks.2.1,
    checkMinThreeBitSpanBool_sound hchecks.2.2.1,
    checkMinThreeBitSpanBool_sound hchecks.2.2.2.1,
    checkMinThreeBitSpanBool_sound hchecks.2.2.2.2.1,
    checkMinThreeBitSpanBool_sound hchecks.2.2.2.2.2.1,
    checkMinThreeBitSpanBool_sound hchecks.2.2.2.2.2.2.1,
    hchecks.2.2.2.2.2.2.2⟩

/-! ### General `O(b)`-Window Multi-Bit Existence Contrast (`W2071` §5 / `W2078` §4) -/

/-- **General `O(b)`-Window Multi-Bit Perturbation Existence**:
Whenever `3^b < 2^W` (i.e. `W > log₂(3^b)`, in particular for `W = 2b`), adding `3^b · 2^t` onto
any `x : ℕ` whose binary window `[t, t + W)` is clear (`(x / 2^t) % 2^W = 0`) produces `y > x`
such that:
1. `x ≡ y [MOD 3^b]` (residue modulo `3^b` preserved);
2. `y % 2^t = x % 2^t` (all low `t` bits preserved);
3. `y / 2^(t + W) = x / 2^(t + W)` (all high bits from `t + W` upward preserved);
4. Every bit position outside `[t, t + W)` satisfies `bitAt y i = bitAt x i`, so the changed bit
   set inside `[0, t + W)` lies in `[t, t + W)` and has cardinality `≤ W`. -/
theorem multiBit_window_modEq_three_pow_existence
    {b t W x : ℕ} (hW : 3 ^ b < 2 ^ W) (hclear : (x / 2 ^ t) % 2 ^ W = 0) :
    let y := x + 3 ^ b * 2 ^ t
    x < y ∧
    x ≡ y [MOD 3 ^ b] ∧
    y % 2 ^ t = x % 2 ^ t ∧
    y / 2 ^ (t + W) = x / 2 ^ (t + W) ∧
    (∀ i : ℕ, (i < t ∨ t + W ≤ i) → bitAt y i = bitAt x i) ∧
    (((Finset.range (t + W)).filter (fun i => bitAt y i ≠ bitAt x i)).card ≤ W) := by
  dsimp only
  set y := x + 3 ^ b * 2 ^ t
  have h2t_pos : 0 < 2 ^ t := Nat.pos_of_ne_zero (by positivity)
  have h2W_pos : 0 < 2 ^ W := Nat.pos_of_ne_zero (by positivity)
  have h3b_pos : 0 < 3 ^ b := Nat.pos_of_ne_zero (by positivity)
  let xLow := x % 2 ^ t
  let xHi := (x / 2 ^ t) / 2 ^ W
  have hxLow_lt : xLow < 2 ^ t := Nat.mod_lt x h2t_pos
  have hx_div_t : x / 2 ^ t = 2 ^ W * xHi := by
    have hdm := (Nat.mod_add_div (x / 2 ^ t) (2 ^ W)).symm
    rw [hclear, zero_add] at hdm
    exact hdm
  have hx_eq : x = xLow + 2 ^ (t + W) * xHi := by
    have hdm := (Nat.mod_add_div x (2 ^ t)).symm
    dsimp [xLow]
    rw [hx_div_t] at hdm
    rw [pow_add]
    linarith
  have hy_eq : y = (xLow + 3 ^ b * 2 ^ t) + 2 ^ (t + W) * xHi := by
    dsimp [y]
    linarith [hx_eq]
  have hy_mid_lt : xLow + 3 ^ b * 2 ^ t < 2 ^ (t + W) := by
    have hle : 3 ^ b + 1 ≤ 2 ^ W := by omega
    have hmul := Nat.mul_le_mul_right (2 ^ t) hle
    rw [pow_add]
    nlinarith
  have hx_lt_y : x < y := by
    dsimp [y]
    nlinarith
  have hmod_3b : x ≡ y [MOD 3 ^ b] := by
    dsimp [Nat.ModEq, y]
    rw [Nat.add_mul_mod_self_left]
  have hlow_eq : y % 2 ^ t = x % 2 ^ t := by
    dsimp [y]
    rw [mul_comm (3 ^ b) (2 ^ t), Nat.add_mul_mod_self_left]
  have hhi_x : x / 2 ^ (t + W) = xHi := by
    rw [hx_eq]
    have hlt_xLow : xLow < 2 ^ (t + W) := by
      have h1 : 1 ≤ 2 ^ W := h2W_pos
      rw [pow_add]
      nlinarith
    rw [mul_comm (2 ^ (t + W)) xHi,
      Nat.add_mul_div_right xLow xHi (Nat.pos_of_ne_zero (by positivity)),
      Nat.div_eq_zero_iff.mpr (Or.inr hlt_xLow), zero_add]
  have hhi_y : y / 2 ^ (t + W) = xHi := by
    rw [hy_eq, mul_comm (2 ^ (t + W)) xHi,
      Nat.add_mul_div_right _ xHi (Nat.pos_of_ne_zero (by positivity)),
      Nat.div_eq_zero_iff.mpr (Or.inr hy_mid_lt), zero_add]
  have hbits_out : ∀ i : ℕ, (i < t ∨ t + W ≤ i) → bitAt y i = bitAt x i := by
    intro i hi
    rcases hi with hlt | hge
    · unfold bitAt
      have ht_split : 2 ^ t = 2 ^ i * 2 ^ (t - i) := by
        have hti : t = i + (t - i) := by omega
        conv_lhs => rw [hti, pow_add]
      have hy_div_i : y / 2 ^ i = x / 2 ^ i + 3 ^ b * 2 ^ (t - i) := by
        dsimp [y]
        rw [ht_split]
        have hrw : x + 3 ^ b * (2 ^ i * 2 ^ (t - i)) = x + (3 ^ b * 2 ^ (t - i)) * 2 ^ i := by
          ring
        rw [hrw, Nat.add_mul_div_right _ _ (Nat.pos_of_ne_zero (by positivity))]
      have h2_dvd : 2 ∣ 2 ^ (t - i) := by
        have hpos_ti : 1 ≤ t - i := by omega
        obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hpos_ti
        rw [hc, pow_add, pow_one]
        exact dvd_mul_right 2 _
      obtain ⟨m, hm⟩ := h2_dvd
      rw [hy_div_i, hm]
      have hrw2 : x / 2 ^ i + 3 ^ b * (2 * m) = x / 2 ^ i + (3 ^ b * m) * 2 := by ring
      rw [hrw2, Nat.add_mul_mod_self_right]
    · unfold bitAt
      have hi_split : 2 ^ i = 2 ^ (t + W) * 2 ^ (i - (t + W)) := by
        have hiw : i = (t + W) + (i - (t + W)) := by omega
        conv_lhs => rw [hiw, pow_add]
      rw [hi_split, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hhi_y, hhi_x]
  have hsub_ico :
      (Finset.range (t + W)).filter (fun i => bitAt y i ≠ bitAt x i) ⊆
        Finset.Ico t (t + W) := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hi_lt, hne⟩
    rw [Finset.mem_Ico]
    refine ⟨?_, Finset.mem_range.mp hi_lt⟩
    by_contra hlt
    exact hne (hbits_out i (Or.inl (by omega)))
  have hcard_le :
      ((Finset.range (t + W)).filter (fun i => bitAt y i ≠ bitAt x i)).card ≤ W := by
    calc
      ((Finset.range (t + W)).filter (fun i => bitAt y i ≠ bitAt x i)).card
          ≤ (Finset.Ico t (t + W)).card := Finset.card_le_card hsub_ico
      _ = W := by simp
  exact ⟨hx_lt_y, hmod_3b, hlow_eq, hhi_y.trans hhi_x.symm, hbits_out, hcard_le⟩

/-- Concrete `W = 2b` corollary (`3^b < 4^b = 2^(2b)` for every `b ≥ 1`), showing `O(b)` bits
always suffice once the `≤ 2`-bit restriction is lifted. -/
theorem multiBit_two_mul_b_window_existence
    {b t x : ℕ} (hb : 1 ≤ b) (hclear : (x / 2 ^ t) % 2 ^ (2 * b) = 0) :
    let y := x + 3 ^ b * 2 ^ t
    x < y ∧ x ≡ y [MOD 3 ^ b] ∧
    y % 2 ^ t = x % 2 ^ t ∧
    y / 2 ^ (t + 2 * b) = x / 2 ^ (t + 2 * b) := by
  have hpow : 3 ^ b < 2 ^ (2 * b) := by
    have h4 : 2 ^ (2 * b) = 4 ^ b := by
      rw [pow_mul]
      norm_num
    rw [h4]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  have hmain := multiBit_window_modEq_three_pow_existence (t := t) hpow hclear
  exact ⟨hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1⟩

/-! ## Section 3: Shortcut Sibling Dynamics & In-Kernel Mod-`9` / Mod-`27` / Mod-`81` Certificates -/

/-- Low-bit sibling toggle `2q ↦ 2q + 1`, `2q + 1 ↦ 2q`. -/
def toggleBit0 (y : ℕ) : ℕ :=
  if y % 2 = 0 then y + 1 else y - 1

/-- Apply optional low-bit sibling toggle at launch step `launch`. -/
def applyLaunchAt (launch : Option ℕ) (s y : ℕ) : ℕ :=
  match launch with
  | none => y
  | some i => if s = i then toggleBit0 y else y

/-- State and adjusted odd-departure count `(y_s, odd_s)` at time `s` on `Collatz.T₁`. -/
def sibStateCount (z : ℕ) (launch : Option ℕ) : ℕ → ℕ × ℕ
  | 0 => (applyLaunchAt launch 0 z, 0)
  | s + 1 =>
    let p := sibStateCount z launch s
    (applyLaunchAt launch (s + 1) (Collatz.T₁ p.1), p.2 + p.1 % 2)

theorem sibStateCount_none_fst (z s : ℕ) :
    (sibStateCount z none s).1 = Collatz.T₁^[s] z := by
  induction s with
  | zero => rfl
  | succ _ ih =>
    simp [sibStateCount, applyLaunchAt, ih, Function.iterate_succ_apply']

/-- Every step of `Collatz.T₁` equals `1` or `2` steps of `Collatz.T`. -/
theorem exists_T_iterate_eq_T₁ (x : ℕ) :
    ∃ c : ℕ, Collatz.T^[c] x = Collatz.T₁ x := by
  by_cases hx : x % 2 = 0
  · exact ⟨1, by simp [Collatz.T, Collatz.T₁, hx]⟩
  · refine ⟨2, ?_⟩
    have hodd : (3 * x + 1) % 2 = 0 := by omega
    simp [Function.iterate_succ_apply', Collatz.T, Collatz.T₁, hx, hodd]

theorem T₁_reaches_one_imp_ReachesOne {z n : ℕ} (h : Collatz.T₁^[n] z = 1) :
    Collatz.ReachesOne z := by
  have hex : ∀ m : ℕ, ∃ k : ℕ, Collatz.T^[k] z = Collatz.T₁^[m] z := by
    intro m
    induction m with
    | zero => exact ⟨0, rfl⟩
    | succ r ih =>
      obtain ⟨k₁, hk₁⟩ := ih
      obtain ⟨c, hc⟩ := exists_T_iterate_eq_T₁ (Collatz.T₁^[r] z)
      refine ⟨c + k₁, ?_⟩
      rw [Function.iterate_add_apply, hk₁, hc, Function.iterate_succ_apply']
  obtain ⟨k, hk⟩ := hex n
  exact ⟨k, hk.trans h⟩

/-- Condition that any toggle specified by `launch` has occurred by step `S`. -/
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

/-- Post-merger `(state, oddCount)` trajectory invariance. -/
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
    rw [← Nat.add_assoc, sibStateCount, sibStateCount,
      applyLaunchAt_eq_self_of_completed hL₁ hs,
      applyLaunchAt_eq_self_of_completed hL₂ hs, ih]

/-- Length-`L` binary departure word along `(z, launch)`. -/
def sibDepartureWord (z : ℕ) (launch : Option ℕ) (L : ℕ) : List ℕ :=
  (List.range L).map fun s => (sibStateCount z launch s).1 % 2

/-- Hit predicate for `{1, 2}`. -/
def isHitOneTwo (y : ℕ) : Bool :=
  y == 1 || y == 2

/-- First arrival into `{1, 2}` on the original clock. -/
def HasFirstArrival (z : ℕ) (launch : Option ℕ) (t : ℕ) : Prop :=
  isHitOneTwo (sibStateCount z launch t).1 = true ∧
  ∀ s < t, isHitOneTwo (sibStateCount z launch s).1 = false

/-- Miss predicate through deadline `d`: `{1, 2}` has not been entered on `0..d`. -/
def MissedThrough (z : ℕ) (launch : Option ℕ) (d : ℕ) : Prop :=
  ∀ s ≤ d, isHitOneTwo (sibStateCount z launch s).1 = false

theorem HasFirstArrival.missedThrough_iff {z : ℕ} {launch : Option ℕ} {t : ℕ}
    (h : HasFirstArrival z launch t) (d : ℕ) :
    MissedThrough z launch d ↔ d < t := by
  constructor
  · intro hmiss
    by_contra hge
    have hfalse := hmiss t (by omega)
    rw [h.1] at hfalse
    cases hfalse
  · intro hlt s hsd
    exact h.2 s (by omega)

/-- Computable Boolean version of `MissedThrough` for real-valued predictor targets. -/
def missedThroughBool (z : ℕ) (launch : Option ℕ) (d : ℕ) : Bool :=
  (List.range (d + 1)).all fun s => !isHitOneTwo (sibStateCount z launch s).1

theorem missedThroughBool_eq_true_iff (z : ℕ) (launch : Option ℕ) (d : ℕ) :
    missedThroughBool z launch d = true ↔ MissedThrough z launch d := by
  unfold missedThroughBool MissedThrough
  rw [List.all_eq_true]
  simp only [List.mem_range, Nat.lt_succ_iff, Bool.not_eq_true']

/-- Tail-recursive `O(rem)` evaluator for `sibStateCount`. -/
def fastStateCountAux (launch : Option ℕ) (s rem y odd : ℕ) : ℕ × ℕ :=
  match rem with
  | 0 => (y, odd)
  | r + 1 =>
    fastStateCountAux launch (s + 1) r
      (applyLaunchAt launch (s + 1) (Collatz.T₁ y)) (odd + y % 2)

def fastStateCount (z : ℕ) (launch : Option ℕ) (n : ℕ) : ℕ × ℕ :=
  fastStateCountAux launch 0 n (applyLaunchAt launch 0 z) 0

private lemma fastStateCountAux_eq (z : ℕ) (launch : Option ℕ) (rem : ℕ) :
    ∀ s : ℕ,
      fastStateCountAux launch s rem (sibStateCount z launch s).1 (sibStateCount z launch s).2 =
        sibStateCount z launch (s + rem) := by
  induction rem with
  | zero => intro s; simp [fastStateCountAux]
  | succ r ih =>
    intro s
    simpa [fastStateCountAux, sibStateCount, Nat.add_assoc, Nat.add_comm 1 r] using ih (s + 1)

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
    | r + 1 => fastFirstArrivalAux launch (s + 1) r (applyLaunchAt launch (s + 1) (Collatz.T₁ y))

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
    · simp [hhit] at hres; subst hres; exact ⟨hhit, hprev⟩
    · simp [hhit] at hres
  | succ r ih =>
    intro s t hprev hres
    unfold fastFirstArrivalAux at hres
    by_cases hhit : isHitOneTwo (sibStateCount z launch s).1 = true
    · simp [hhit] at hres; subst hres; exact ⟨hhit, hprev⟩
    · have hfalse : isHitOneTwo (sibStateCount z launch s).1 = false :=
        Bool.eq_false_iff.mpr hhit
      simp [hfalse] at hres
      apply ih (s + 1) t
      · intro u hu
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
        · exact hprev u hlt
        · exact hfalse
      · simpa [sibStateCount] using hres

theorem fastFirstArrival_sound {z : ℕ} {launch : Option ℕ} {fuel t : ℕ}
    (h : fastFirstArrival z launch fuel = some t) :
    HasFirstArrival z launch t :=
  fastFirstArrivalAux_sound z launch fuel 0 t (fun _ hu => by omega)
    (by simpa [fastFirstArrival, sibStateCount] using h)

/-! ### `W2071` Block Constants and Five Certified Three-Bit Redirection Pairs -/

/-- Shared high quotient `q = 65889272032457749` of `W2071` §1 and `W2078` §§2–3. -/
def w2071Quotient : ℕ := 65889272032457749

/-- Block start constructor `z(w) = 2^23 · q + 256 · w + 16`. -/
def w2071Start (w : ℕ) : ℕ :=
  2 ^ 23 * w2071Quotient + 256 * w + 16

def fiveTrackedLaunches : List (Option ℕ) :=
  [some 4, some 6, none, some 7, some 1]

def commonStep8Words : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 1, 0, 0, 0],
   [0, 0, 0, 0, 1, 0, 1, 0],
   [0, 0, 0, 0, 1, 0, 1, 1],
   [0, 1, 0, 1, 1, 1, 0, 1]]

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

/-- Ordered triple of `(state, oddCount)` pairs for `(sib_4, main, sib_1)` at time `s`. -/
def threeLandmarkSnapshot (iLow iUp s z : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) :=
  (sibStateCount z (some iLow) s, sibStateCount z none s, sibStateCount z (some iUp) s)

private def fastLandmark133 (z : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) :=
  (fastStateCount z (some 4) 133, fastStateCount z none 133, fastStateCount z (some 1) 133)

private lemma fastLandmark133_eq (z : ℕ) :
    fastLandmark133 z = threeLandmarkSnapshot 4 1 133 z := by
  simp [fastLandmark133, threeLandmarkSnapshot, fastStateCount_eq]

/-- Predicate that all three reference `(state, oddCount)` pairs at step `133` are pairwise distinct. -/
def PairwiseDistinctRef133 (z : ℕ) : Prop :=
  sibStateCount z (some 4) 133 ≠ sibStateCount z none 133 ∧
  sibStateCount z none 133 ≠ sibStateCount z (some 1) 133 ∧
  sibStateCount z (some 4) 133 ≠ sibStateCount z (some 1) 133

private lemma checkExactThreeBitFlip_fast (x y i₁ i₂ i₃ : ℕ)
    (h : i₁ < i₂ ∧ i₂ < i₃ ∧
         popcountNat (x ^^^ y) = 3 ∧
         bitAt x i₁ ≠ bitAt y i₁ ∧
         bitAt x i₂ ≠ bitAt y i₂ ∧
         bitAt x i₃ ≠ bitAt y i₃ ∧
         (y : ℤ) - (x : ℤ) =
           threeBitSignedDelta i₁ i₂ i₃
             ((bitAt y i₁ : ℤ) - (bitAt x i₁ : ℤ))
             ((bitAt y i₂ : ℤ) - (bitAt x i₂ : ℤ))
             ((bitAt y i₃ : ℤ) - (bitAt x i₃ : ℤ))) :
    IsExactThreeBitFlipAt x y i₁ i₂ i₃ :=
  h

/-- Mod-`9` (`b = 2`, minimal span `3`, bits `(8, 9, 11)`, `2 mod 3`) witness pair `w = (22757, 22766)`. -/
def zMod9TwoMod3_0 : ℕ := w2071Start 22757
def zMod9TwoMod3_1 : ℕ := w2071Start 22766

/-- Mod-`9` (`b = 2`, minimal span `3`, bits `(8, 9, 11)`, `+52` shift) witness pair `w = (23205, 23214)`. -/
def zMod9Shift52_0 : ℕ := w2071Start 23205
def zMod9Shift52_1 : ℕ := w2071Start 23214

/-- Mod-`27` (`b = 3`, minimal span `5 < 9` inside 2-bit forbidden zone!, bits `(8, 10, 13)`,
`2 mod 3`, `-68` shift) witness pair `w = (18773, 18800)`. -/
def zMod27Span5_0 : ℕ := w2071Start 18773
def zMod27Span5_1 : ℕ := w2071Start 18800

/-- Mod-`27` (`b = 3`, span `11`, bits `(8, 13, 19)`, `2 mod 3`, `-73` shift) witness pair
`w = (17561, 19640)`. -/
def zMod27Shift73_0 : ℕ := w2071Start 17561
def zMod27Shift73_1 : ℕ := w2071Start 19640

/-- Mod-`81` (`b = 4`, minimal span `6 ≪ 27`, impossible for 2 bits in `[8, 23)`!,
bits `(8, 12, 14)`, `-68` shift) witness pair `w = (13960, 14041)`. -/
def zMod81Span6_0 : ℕ := w2071Start 13960
def zMod81Span6_1 : ℕ := w2071Start 14041

/-- **In-Kernel Certificate 1: Mod-`9` (`b = 2`, Minimal Span `3`) Three-Bit Redirections**.
Certifies both minimal-span (`11 - 8 = 3`, bits `(8, 9, 11)`, `Δz = 9 · 2^8`) mod-`9` three-bit
bit-flip pairs `w = (22757, 22766)` (`2 mod 3`, `sib_6 : 376 → 365`) and `w = (23205, 23214)`
(`sib_6 : 308 → 360`, `+52` steps). -/
theorem threeBit_mod9_redirect_certificate :
    11 - 8 = 3 ∧
    -- (1) Pair w = (22757, 22766) (2 mod 3, -11-step sib_6 shift 376 → 365):
    (IsExactThreeBitFlipAt zMod9TwoMod3_0 zMod9TwoMod3_1 8 9 11 ∧
     zMod9TwoMod3_1 - zMod9TwoMod3_0 = 9 * 2 ^ 8 ∧
     zMod9TwoMod3_0 ≡ zMod9TwoMod3_1 [MOD 3 ^ 2] ∧
     zMod9TwoMod3_0 % 3 = 2 ∧ zMod9TwoMod3_1 % 3 = 2 ∧
     HasCommonEarlyProfile zMod9TwoMod3_0 ∧ HasCommonEarlyProfile zMod9TwoMod3_1 ∧
     threeLandmarkSnapshot 4 1 133 zMod9TwoMod3_0 =
       threeLandmarkSnapshot 4 1 133 zMod9TwoMod3_1 ∧
     PairwiseDistinctRef133 zMod9TwoMod3_0 ∧
     sibStateCount zMod9TwoMod3_0 (some 6) 23 = sibStateCount zMod9TwoMod3_0 none 23 ∧
     sibStateCount zMod9TwoMod3_1 (some 6) 23 = sibStateCount zMod9TwoMod3_1 (some 4) 23 ∧
     HasFirstArrival zMod9TwoMod3_0 (some 4) 365 ∧
     HasFirstArrival zMod9TwoMod3_0 none 376 ∧
     HasFirstArrival zMod9TwoMod3_0 (some 1) 360 ∧
     HasFirstArrival zMod9TwoMod3_0 (some 6) 376 ∧
     HasFirstArrival zMod9TwoMod3_1 (some 6) 365 ∧
     Collatz.ReachesOne zMod9TwoMod3_0 ∧ Collatz.ReachesOne zMod9TwoMod3_1) ∧
    -- (2) Pair w = (23205, 23214) (+52-step sib_6 shift 308 → 360):
    (IsExactThreeBitFlipAt zMod9Shift52_0 zMod9Shift52_1 8 9 11 ∧
     zMod9Shift52_1 - zMod9Shift52_0 = 9 * 2 ^ 8 ∧
     zMod9Shift52_0 ≡ zMod9Shift52_1 [MOD 3 ^ 2] ∧
     HasCommonEarlyProfile zMod9Shift52_0 ∧ HasCommonEarlyProfile zMod9Shift52_1 ∧
     threeLandmarkSnapshot 4 1 133 zMod9Shift52_0 =
       threeLandmarkSnapshot 4 1 133 zMod9Shift52_1 ∧
     PairwiseDistinctRef133 zMod9Shift52_0 ∧
     sibStateCount zMod9Shift52_0 (some 6) 23 = sibStateCount zMod9Shift52_0 none 23 ∧
     sibStateCount zMod9Shift52_1 (some 6) 23 = sibStateCount zMod9Shift52_1 (some 4) 23 ∧
     HasFirstArrival zMod9Shift52_0 (some 4) 360 ∧
     HasFirstArrival zMod9Shift52_0 none 308 ∧
     HasFirstArrival zMod9Shift52_0 (some 1) 376 ∧
     HasFirstArrival zMod9Shift52_0 (some 6) 308 ∧
     HasFirstArrival zMod9Shift52_1 (some 6) 360 ∧
     Collatz.ReachesOne zMod9Shift52_0 ∧ Collatz.ReachesOne zMod9Shift52_1) := by
  have hp_a0 : HasCommonEarlyProfile zMod9TwoMod3_0 :=
    checkCommonEarlyProfile_fast _ (by decide +kernel)
  have hp_a1 : HasCommonEarlyProfile zMod9TwoMod3_1 :=
    checkCommonEarlyProfile_fast _ (by decide +kernel)
  have hp_b0 : HasCommonEarlyProfile zMod9Shift52_0 :=
    checkCommonEarlyProfile_fast _ (by decide +kernel)
  have hp_b1 : HasCommonEarlyProfile zMod9Shift52_1 :=
    checkCommonEarlyProfile_fast _ (by decide +kernel)
  have hflip_a : IsExactThreeBitFlipAt zMod9TwoMod3_0 zMod9TwoMod3_1 8 9 11 :=
    checkExactThreeBitFlip_fast _ _ _ _ _ (by decide +kernel)
  have hflip_b : IsExactThreeBitFlipAt zMod9Shift52_0 zMod9Shift52_1 8 9 11 :=
    checkExactThreeBitFlip_fast _ _ _ _ _ (by decide +kernel)
  have ha :
      zMod9TwoMod3_1 - zMod9TwoMod3_0 = 9 * 2 ^ 8 ∧
      zMod9TwoMod3_0 % 3 ^ 2 = zMod9TwoMod3_1 % 3 ^ 2 ∧
      zMod9TwoMod3_0 % 3 = 2 ∧ zMod9TwoMod3_1 % 3 = 2 ∧
      fastLandmark133 zMod9TwoMod3_0 = fastLandmark133 zMod9TwoMod3_1 ∧
      fastStateCount zMod9TwoMod3_0 (some 4) 133 ≠ fastStateCount zMod9TwoMod3_0 none 133 ∧
      fastStateCount zMod9TwoMod3_0 none 133 ≠ fastStateCount zMod9TwoMod3_0 (some 1) 133 ∧
      fastStateCount zMod9TwoMod3_0 (some 4) 133 ≠ fastStateCount zMod9TwoMod3_0 (some 1) 133 ∧
      fastStateCount zMod9TwoMod3_0 (some 6) 23 = fastStateCount zMod9TwoMod3_0 none 23 ∧
      fastStateCount zMod9TwoMod3_1 (some 6) 23 = fastStateCount zMod9TwoMod3_1 (some 4) 23 ∧
      fastFirstArrival zMod9TwoMod3_0 (some 4) 400 = some 365 ∧
      fastFirstArrival zMod9TwoMod3_0 none 400 = some 376 ∧
      fastFirstArrival zMod9TwoMod3_0 (some 1) 400 = some 360 ∧
      fastFirstArrival zMod9TwoMod3_0 (some 6) 400 = some 376 ∧
      fastFirstArrival zMod9TwoMod3_1 (some 6) 400 = some 365 ∧
      (fastStateCount zMod9TwoMod3_0 none 377).1 = 1 ∧
      (fastStateCount zMod9TwoMod3_1 none 377).1 = 1 := by decide +kernel
  have hb :
      zMod9Shift52_1 - zMod9Shift52_0 = 9 * 2 ^ 8 ∧
      zMod9Shift52_0 % 3 ^ 2 = zMod9Shift52_1 % 3 ^ 2 ∧
      fastLandmark133 zMod9Shift52_0 = fastLandmark133 zMod9Shift52_1 ∧
      fastStateCount zMod9Shift52_0 (some 4) 133 ≠ fastStateCount zMod9Shift52_0 none 133 ∧
      fastStateCount zMod9Shift52_0 none 133 ≠ fastStateCount zMod9Shift52_0 (some 1) 133 ∧
      fastStateCount zMod9Shift52_0 (some 4) 133 ≠ fastStateCount zMod9Shift52_0 (some 1) 133 ∧
      fastStateCount zMod9Shift52_0 (some 6) 23 = fastStateCount zMod9Shift52_0 none 23 ∧
      fastStateCount zMod9Shift52_1 (some 6) 23 = fastStateCount zMod9Shift52_1 (some 4) 23 ∧
      fastFirstArrival zMod9Shift52_0 (some 4) 400 = some 360 ∧
      fastFirstArrival zMod9Shift52_0 none 400 = some 308 ∧
      fastFirstArrival zMod9Shift52_0 (some 1) 400 = some 376 ∧
      fastFirstArrival zMod9Shift52_0 (some 6) 400 = some 308 ∧
      fastFirstArrival zMod9Shift52_1 (some 6) 400 = some 360 ∧
      (fastStateCount zMod9Shift52_0 none 309).1 = 1 ∧
      (fastStateCount zMod9Shift52_1 none 309).1 = 1 := by decide +kernel
  simp only [fastLandmark133_eq, fastStateCount_eq] at ha hb
  have hra0 : Collatz.ReachesOne zMod9TwoMod3_0 := by
    apply T₁_reaches_one_imp_ReachesOne (n := 377)
    rw [← sibStateCount_none_fst]; exact ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hra1 : Collatz.ReachesOne zMod9TwoMod3_1 := by
    apply T₁_reaches_one_imp_ReachesOne (n := 377)
    rw [← sibStateCount_none_fst]; exact ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hrb0 : Collatz.ReachesOne zMod9Shift52_0 := by
    apply T₁_reaches_one_imp_ReachesOne (n := 309)
    rw [← sibStateCount_none_fst]; exact hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrb1 : Collatz.ReachesOne zMod9Shift52_1 := by
    apply T₁_reaches_one_imp_ReachesOne (n := 309)
    rw [← sibStateCount_none_fst]; exact hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨by decide, ?_, ?_⟩
  · exact ⟨hflip_a, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, hp_a0, hp_a1, ha.2.2.2.2.1,
      ⟨ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1⟩,
      ha.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.1,
      fastFirstArrival_sound ha.2.2.2.2.2.2.2.2.2.2.1,
      fastFirstArrival_sound ha.2.2.2.2.2.2.2.2.2.2.2.1,
      fastFirstArrival_sound ha.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fastFirstArrival_sound ha.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fastFirstArrival_sound ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hra0, hra1⟩
  · exact ⟨hflip_b, hb.1, hb.2.1, hp_b0, hp_b1, hb.2.2.1,
      ⟨hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1⟩,
      hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1,
      fastFirstArrival_sound hb.2.2.2.2.2.2.2.2.1,
      fastFirstArrival_sound hb.2.2.2.2.2.2.2.2.2.1,
      fastFirstArrival_sound hb.2.2.2.2.2.2.2.2.2.2.1,
      fastFirstArrival_sound hb.2.2.2.2.2.2.2.2.2.2.2.1,
      fastFirstArrival_sound hb.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hrb0, hrb1⟩

/-- **In-Kernel Certificate 2: Mod-`27` (`b = 3`) Three-Bit Redirections Inside the Two-Bit
Forbidden Zone (`span = 5 < 9 = 3^(3 - 1)`) and `-73`-Step Shift (`span = 11`)**.
Certifies:
1. `w = (18773, 18800)`: exact three-bit flip at bits `(8, 10, 13)` (`span = 5 < 9 = twoBitMinSpan 3`),
   `Δz = 27 · 2^8`, `z₀ ≡ z₁ [MOD 27]`, `2 mod 3`, pairwise-distinct step-`133` reference futures
   `(292, 360, 376)` preserved, step-`23` `sib_6` switch `main → sib_4` producing a **`-68`-step**
   arrival redirection `360 → 292`, both `Collatz.ReachesOne`;
2. `w = (17561, 19640)`: exact three-bit flip at bits `(8, 13, 19)` (`span = 11`), `z₀ ≡ z₁ [MOD 27]`,
   `2 mod 3`, pairwise-distinct step-`133` reference futures preserved, step-`23` `sib_6` switch
   `main → sib_4` producing a **`-73`-step** arrival redirection `365 → 292`, both `Collatz.ReachesOne`. -/
theorem threeBit_mod27_redirect_certificate :
    13 - 8 = 5 ∧ 5 < twoBitMinSpan 3 ∧
    -- (1) Minimal-span (5 < 9) mod-27 pair w = (18773, 18800):
    (IsExactThreeBitFlipAt zMod27Span5_0 zMod27Span5_1 8 10 13 ∧
     zMod27Span5_1 - zMod27Span5_0 = 27 * 2 ^ 8 ∧
     zMod27Span5_0 ≡ zMod27Span5_1 [MOD 3 ^ 3] ∧
     zMod27Span5_0 % 3 = 2 ∧ zMod27Span5_1 % 3 = 2 ∧
     HasCommonEarlyProfile zMod27Span5_0 ∧ HasCommonEarlyProfile zMod27Span5_1 ∧
     threeLandmarkSnapshot 4 1 133 zMod27Span5_0 =
       threeLandmarkSnapshot 4 1 133 zMod27Span5_1 ∧
     PairwiseDistinctRef133 zMod27Span5_0 ∧
     sibStateCount zMod27Span5_0 (some 6) 23 = sibStateCount zMod27Span5_0 none 23 ∧
     sibStateCount zMod27Span5_1 (some 6) 23 = sibStateCount zMod27Span5_1 (some 4) 23 ∧
     HasFirstArrival zMod27Span5_0 (some 4) 292 ∧
     HasFirstArrival zMod27Span5_0 none 360 ∧
     HasFirstArrival zMod27Span5_0 (some 1) 376 ∧
     HasFirstArrival zMod27Span5_0 (some 6) 360 ∧
     HasFirstArrival zMod27Span5_1 (some 6) 292 ∧
     360 - 292 = 68 ∧
     Collatz.ReachesOne zMod27Span5_0 ∧ Collatz.ReachesOne zMod27Span5_1) ∧
    -- (2) 73-step shift mod-27 pair w = (17561, 19640):
    (IsExactThreeBitFlipAt zMod27Shift73_0 zMod27Shift73_1 8 13 19 ∧
     zMod27Shift73_0 ≡ zMod27Shift73_1 [MOD 3 ^ 3] ∧
     zMod27Shift73_0 % 3 = 2 ∧ zMod27Shift73_1 % 3 = 2 ∧
     HasCommonEarlyProfile zMod27Shift73_0 ∧ HasCommonEarlyProfile zMod27Shift73_1 ∧
     threeLandmarkSnapshot 4 1 133 zMod27Shift73_0 =
       threeLandmarkSnapshot 4 1 133 zMod27Shift73_1 ∧
     PairwiseDistinctRef133 zMod27Shift73_0 ∧
     sibStateCount zMod27Shift73_0 (some 6) 23 = sibStateCount zMod27Shift73_0 none 23 ∧
     sibStateCount zMod27Shift73_1 (some 6) 23 = sibStateCount zMod27Shift73_1 (some 4) 23 ∧
     HasFirstArrival zMod27Shift73_0 (some 6) 365 ∧
     HasFirstArrival zMod27Shift73_1 (some 6) 292 ∧
     365 - 292 = 73 ∧
     Collatz.ReachesOne zMod27Shift73_0 ∧ Collatz.ReachesOne zMod27Shift73_1) := by
  have hp_a0 : HasCommonEarlyProfile zMod27Span5_0 :=
    checkCommonEarlyProfile_fast _ (by decide +kernel)
  have hp_a1 : HasCommonEarlyProfile zMod27Span5_1 :=
    checkCommonEarlyProfile_fast _ (by decide +kernel)
  have hp_b0 : HasCommonEarlyProfile zMod27Shift73_0 :=
    checkCommonEarlyProfile_fast _ (by decide +kernel)
  have hp_b1 : HasCommonEarlyProfile zMod27Shift73_1 :=
    checkCommonEarlyProfile_fast _ (by decide +kernel)
  have hflip_a : IsExactThreeBitFlipAt zMod27Span5_0 zMod27Span5_1 8 10 13 :=
    checkExactThreeBitFlip_fast _ _ _ _ _ (by decide +kernel)
  have hflip_b : IsExactThreeBitFlipAt zMod27Shift73_0 zMod27Shift73_1 8 13 19 :=
    checkExactThreeBitFlip_fast _ _ _ _ _ (by decide +kernel)
  have ha :
      zMod27Span5_1 - zMod27Span5_0 = 27 * 2 ^ 8 ∧
      zMod27Span5_0 % 3 ^ 3 = zMod27Span5_1 % 3 ^ 3 ∧
      zMod27Span5_0 % 3 = 2 ∧ zMod27Span5_1 % 3 = 2 ∧
      fastLandmark133 zMod27Span5_0 = fastLandmark133 zMod27Span5_1 ∧
      fastStateCount zMod27Span5_0 (some 4) 133 ≠ fastStateCount zMod27Span5_0 none 133 ∧
      fastStateCount zMod27Span5_0 none 133 ≠ fastStateCount zMod27Span5_0 (some 1) 133 ∧
      fastStateCount zMod27Span5_0 (some 4) 133 ≠ fastStateCount zMod27Span5_0 (some 1) 133 ∧
      fastStateCount zMod27Span5_0 (some 6) 23 = fastStateCount zMod27Span5_0 none 23 ∧
      fastStateCount zMod27Span5_1 (some 6) 23 = fastStateCount zMod27Span5_1 (some 4) 23 ∧
      fastFirstArrival zMod27Span5_0 (some 4) 400 = some 292 ∧
      fastFirstArrival zMod27Span5_0 none 400 = some 360 ∧
      fastFirstArrival zMod27Span5_0 (some 1) 400 = some 376 ∧
      fastFirstArrival zMod27Span5_0 (some 6) 400 = some 360 ∧
      fastFirstArrival zMod27Span5_1 (some 6) 400 = some 292 ∧
      (fastStateCount zMod27Span5_0 none 361).1 = 1 ∧
      (fastStateCount zMod27Span5_1 none 361).1 = 1 := by decide +kernel
  have hb :
      zMod27Shift73_0 % 3 ^ 3 = zMod27Shift73_1 % 3 ^ 3 ∧
      zMod27Shift73_0 % 3 = 2 ∧ zMod27Shift73_1 % 3 = 2 ∧
      fastLandmark133 zMod27Shift73_0 = fastLandmark133 zMod27Shift73_1 ∧
      fastStateCount zMod27Shift73_0 (some 4) 133 ≠ fastStateCount zMod27Shift73_0 none 133 ∧
      fastStateCount zMod27Shift73_0 none 133 ≠ fastStateCount zMod27Shift73_0 (some 1) 133 ∧
      fastStateCount zMod27Shift73_0 (some 4) 133 ≠ fastStateCount zMod27Shift73_0 (some 1) 133 ∧
      fastStateCount zMod27Shift73_0 (some 6) 23 = fastStateCount zMod27Shift73_0 none 23 ∧
      fastStateCount zMod27Shift73_1 (some 6) 23 = fastStateCount zMod27Shift73_1 (some 4) 23 ∧
      fastFirstArrival zMod27Shift73_0 (some 6) 400 = some 365 ∧
      fastFirstArrival zMod27Shift73_1 (some 6) 400 = some 292 ∧
      (fastStateCount zMod27Shift73_0 none 366).1 = 1 ∧
      (fastStateCount zMod27Shift73_1 none 366).1 = 1 := by decide +kernel
  simp only [fastLandmark133_eq, fastStateCount_eq] at ha hb
  have hra0 : Collatz.ReachesOne zMod27Span5_0 := by
    apply T₁_reaches_one_imp_ReachesOne (n := 361)
    rw [← sibStateCount_none_fst]; exact ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hra1 : Collatz.ReachesOne zMod27Span5_1 := by
    apply T₁_reaches_one_imp_ReachesOne (n := 361)
    rw [← sibStateCount_none_fst]; exact ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hrb0 : Collatz.ReachesOne zMod27Shift73_0 := by
    apply T₁_reaches_one_imp_ReachesOne (n := 366)
    rw [← sibStateCount_none_fst]; exact hb.2.2.2.2.2.2.2.2.2.2.2.1
  have hrb1 : Collatz.ReachesOne zMod27Shift73_1 := by
    apply T₁_reaches_one_imp_ReachesOne (n := 366)
    rw [← sibStateCount_none_fst]; exact hb.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨by decide, by decide, ?_, ?_⟩
  · exact ⟨hflip_a, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, hp_a0, hp_a1, ha.2.2.2.2.1,
      ⟨ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1⟩,
      ha.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.1,
      fastFirstArrival_sound ha.2.2.2.2.2.2.2.2.2.2.1,
      fastFirstArrival_sound ha.2.2.2.2.2.2.2.2.2.2.2.1,
      fastFirstArrival_sound ha.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fastFirstArrival_sound ha.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fastFirstArrival_sound ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by decide, hra0, hra1⟩
  · exact ⟨hflip_b, hb.1, hb.2.1, hb.2.2.1, hp_b0, hp_b1, hb.2.2.2.1,
      ⟨hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1⟩,
      hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1,
      fastFirstArrival_sound hb.2.2.2.2.2.2.2.2.2.1,
      fastFirstArrival_sound hb.2.2.2.2.2.2.2.2.2.2.1,
      by decide, hrb0, hrb1⟩

/-- **In-Kernel Certificate 3: Mod-`81` (`b = 4`, Minimal Span `6 ≪ 27`) Three-Bit Redirection**.
Certifies `w = (13960, 14041)` (`z₁ = z₀ + 2^8 + 2^12 + 2^14 = z₀ + 81 · 2^8`, bits `(8, 12, 14)`,
`span = 6 < 15 < 27 = twoBitMinSpan 4`): exact three-bit flip preserving `16 mod 256`, quotient `q`,
`z₀ ≡ z₁ [MOD 81]`, and all three pairwise-distinct step-`133` reference futures with arrivals
`(360, 292, 376)`, while redirecting `sib_6` by **`-68` steps** (`360 → 292`), with both starts
satisfying `Collatz.ReachesOne`. -/
theorem threeBit_mod81_redirect_certificate :
    14 - 8 = 6 ∧ 6 < 15 ∧ 15 < twoBitMinSpan 4 ∧
    IsExactThreeBitFlipAt zMod81Span6_0 zMod81Span6_1 8 12 14 ∧
    zMod81Span6_1 = zMod81Span6_0 + 2 ^ 8 + 2 ^ 12 + 2 ^ 14 ∧
    zMod81Span6_1 - zMod81Span6_0 = 81 * 2 ^ 8 ∧
    zMod81Span6_0 ≡ zMod81Span6_1 [MOD 3 ^ 4] ∧
    HasCommonEarlyProfile zMod81Span6_0 ∧ HasCommonEarlyProfile zMod81Span6_1 ∧
    threeLandmarkSnapshot 4 1 133 zMod81Span6_0 =
      threeLandmarkSnapshot 4 1 133 zMod81Span6_1 ∧
    PairwiseDistinctRef133 zMod81Span6_0 ∧
    HasFirstArrival zMod81Span6_0 (some 4) 360 ∧
    HasFirstArrival zMod81Span6_0 none 292 ∧
    HasFirstArrival zMod81Span6_0 (some 1) 376 ∧
    HasFirstArrival zMod81Span6_0 (some 6) 360 ∧
    HasFirstArrival zMod81Span6_1 (some 6) 292 ∧
    360 - 292 = 68 ∧
    Collatz.ReachesOne zMod81Span6_0 ∧ Collatz.ReachesOne zMod81Span6_1 := by
  have hp0 : HasCommonEarlyProfile zMod81Span6_0 :=
    checkCommonEarlyProfile_fast _ (by decide +kernel)
  have hp1 : HasCommonEarlyProfile zMod81Span6_1 :=
    checkCommonEarlyProfile_fast _ (by decide +kernel)
  have hflip : IsExactThreeBitFlipAt zMod81Span6_0 zMod81Span6_1 8 12 14 :=
    checkExactThreeBitFlip_fast _ _ _ _ _ (by decide +kernel)
  have hc :
      zMod81Span6_1 = zMod81Span6_0 + 2 ^ 8 + 2 ^ 12 + 2 ^ 14 ∧
      zMod81Span6_1 - zMod81Span6_0 = 81 * 2 ^ 8 ∧
      zMod81Span6_0 % 3 ^ 4 = zMod81Span6_1 % 3 ^ 4 ∧
      fastLandmark133 zMod81Span6_0 = fastLandmark133 zMod81Span6_1 ∧
      fastStateCount zMod81Span6_0 (some 4) 133 ≠ fastStateCount zMod81Span6_0 none 133 ∧
      fastStateCount zMod81Span6_0 none 133 ≠ fastStateCount zMod81Span6_0 (some 1) 133 ∧
      fastStateCount zMod81Span6_0 (some 4) 133 ≠ fastStateCount zMod81Span6_0 (some 1) 133 ∧
      fastFirstArrival zMod81Span6_0 (some 4) 400 = some 360 ∧
      fastFirstArrival zMod81Span6_0 none 400 = some 292 ∧
      fastFirstArrival zMod81Span6_0 (some 1) 400 = some 376 ∧
      fastFirstArrival zMod81Span6_0 (some 6) 400 = some 360 ∧
      fastFirstArrival zMod81Span6_1 (some 6) 400 = some 292 ∧
      (fastStateCount zMod81Span6_0 none 293).1 = 1 ∧
      (fastStateCount zMod81Span6_1 none 293).1 = 1 := by decide +kernel
  simp only [fastLandmark133_eq, fastStateCount_eq] at hc
  have hr0 : Collatz.ReachesOne zMod81Span6_0 := by
    apply T₁_reaches_one_imp_ReachesOne (n := 293)
    rw [← sibStateCount_none_fst]; exact hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr1 : Collatz.ReachesOne zMod81Span6_1 := by
    apply T₁_reaches_one_imp_ReachesOne (n := 293)
    rw [← sibStateCount_none_fst]; exact hc.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨by decide, by decide, by decide, hflip, hc.1, hc.2.1, hc.2.2.1, hp0, hp1,
    hc.2.2.2.1, ⟨hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1⟩,
    fastFirstArrival_sound hc.2.2.2.2.2.2.2.1,
    fastFirstArrival_sound hc.2.2.2.2.2.2.2.2.1,
    fastFirstArrival_sound hc.2.2.2.2.2.2.2.2.2.1,
    fastFirstArrival_sound hc.2.2.2.2.2.2.2.2.2.2.1,
    fastFirstArrival_sound hc.2.2.2.2.2.2.2.2.2.2.2.1,
    by decide, hr0, hr1⟩

/-! ## Section 4: `observeW2071` Indistinguishability, Two-Bit Forbidden-Zone Contrast,
and Predictor `L¹` Lower Bounds on Mod-`27` and Mod-`81` Three-Bit Pairs -/

/-- One-bit perturbation predicate (`|x - y| = 2^i`). -/
def IsOneBitPerturbationAt (x y i : ℕ) : Prop :=
  y = x + 2 ^ i ∨ x = y + 2 ^ i

/-- Two-bit perturbation predicate at positions `i < j`. -/
def IsTwoBitPerturbationAt (x y i j : ℕ) : Prop :=
  i < j ∧
  (y = x + 2 ^ i + 2 ^ j ∨ x = y + 2 ^ i + 2 ^ j ∨
   y + 2 ^ i = x + 2 ^ j ∨ x + 2 ^ i = y + 2 ^ j)

/-- Perturbation of `1` or `2` bits inside `[t, t + W)`. -/
def IsAtMostTwoBitWindowPerturbation (x y t W : ℕ) : Prop :=
  (∃ i, t ≤ i ∧ i < t + W ∧ IsOneBitPerturbationAt x y i) ∨
  (∃ i j, t ≤ i ∧ i < j ∧ j < t + W ∧ IsTwoBitPerturbationAt x y i j)

private lemma dvd_natAbs_sub_of_modEq {x y m : ℕ} (h : x ≡ y [MOD m]) :
    m ∣ ((x : ℤ) - (y : ℤ)).natAbs := by
  by_cases hxy : x ≤ y
  · have hsub : ((x : ℤ) - (y : ℤ)).natAbs = y - x := by omega
    rw [hsub]; exact (Nat.modEq_iff_dvd' hxy).mp h
  · have hyx : y ≤ x := by omega
    have hsub : ((x : ℤ) - (y : ℤ)).natAbs = x - y := by omega
    rw [hsub]; exact (Nat.modEq_iff_dvd' hyx).mp h.symm

/-- **Two-Bit Forbidden-Zone Impossibility (`W2078` §4 / `W2071` §5)**:
No 1-bit or 2-bit perturbation inside `[t, t + W)` with `W ≤ 3^(b - 1)` (`b ≥ 1`) preserves
congruence modulo `3^b`. -/
theorem no_atMostTwoBit_modEq_three_pow_of_window_le
    {x y t W b : ℕ} (hb : 1 ≤ b) (hW : W ≤ 3 ^ (b - 1))
    (hpert : IsAtMostTwoBitWindowPerturbation x y t W) :
    ¬ (x ≡ y [MOD 3 ^ b]) := by
  intro hmod
  have hdvd3_pow : 3 ∣ 3 ^ b := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hb
    rw [pow_add, pow_one]; exact dvd_mul_right 3 _
  have hmod3 : x ≡ y [MOD 3] := Nat.ModEq.of_dvd hdvd3_pow hmod
  rcases hpert with ⟨i, _, _, h1⟩ | ⟨i, j, hti, hij, hjW, h2⟩
  · have hdvd3 : 3 ∣ ((x : ℤ) - (y : ℤ)).natAbs := dvd_natAbs_sub_of_modEq hmod3
    have hpow : ((x : ℤ) - (y : ℤ)).natAbs = 2 ^ i := by
      rcases h1 with rfl | rfl
      · have hsub : (x : ℤ) - ((x + 2 ^ i : ℕ) : ℤ) = -(((2 ^ i : ℕ) : ℤ)) := by
          push_cast; ring
        rw [hsub, Int.natAbs_neg, Int.natAbs_natCast]
      · have hsub : ((y + 2 ^ i : ℕ) : ℤ) - (y : ℤ) = ((2 ^ i : ℕ) : ℤ) := by
          push_cast; ring
        rw [hsub, Int.natAbs_natCast]
    rw [hpow] at hdvd3
    exact not_three_dvd_two_pow i hdvd3
  · have hd_pos : 0 < j - i := by omega
    have hfac :
        ((x : ℤ) - (y : ℤ)).natAbs = 2 ^ i * twoBitDivFactor (j - i) ∨
        ((x : ℤ) - (y : ℤ)).natAbs = 2 ^ i * twoBitNonDivFactor (j - i) := by
      rcases h2 with ⟨_, hcases⟩
      have hj : j = i + (j - i) := by omega
      have hpow_j : 2 ^ j = 2 ^ i * 2 ^ (j - i) := by conv_lhs => rw [hj, pow_add]
      have hplus : 2 ^ i + 2 ^ j = 2 ^ i * (2 ^ (j - i) + 1) := by rw [hpow_j]; ring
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
    rcases hfac with hdiv_branch | hnon_branch
    · have hdvd_pow : 3 ^ b ∣ 2 ^ i * twoBitDivFactor (j - i) := by
        rw [← hdiv_branch]; exact dvd_natAbs_sub_of_modEq hmod
      have hcop3 : Nat.Coprime 3 (2 ^ i) :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (not_three_dvd_two_pow i)
      have hdvd_fac : 3 ^ b ∣ twoBitDivFactor (j - i) :=
        (hcop3.pow_left b).dvd_of_dvd_mul_left hdvd_pow
      have hfac_ne : twoBitDivFactor (j - i) ≠ 0 := Nat.ne_of_gt (twoBitDivFactor_pos hd_pos)
      have hle_val : b ≤ padicValNat 3 (twoBitDivFactor (j - i)) :=
        (Nat.pow_dvd_iff_le_padicValNat (by decide) hfac_ne).mp hdvd_fac
      rw [padicValNat_three_twoBitDivFactor hd_pos] at hle_val
      have hdvd_d : 3 ^ (b - 1) ∣ (j - i) :=
        (Nat.pow_dvd_iff_le_padicValNat (by decide) (by omega)).mpr (by omega)
      have hge := Nat.le_of_dvd hd_pos hdvd_d
      omega
    · have hdvd3 : 3 ∣ 2 ^ i * twoBitNonDivFactor (j - i) := by
        rw [← hnon_branch]; exact dvd_natAbs_sub_of_modEq hmod3
      rcases (Nat.prime_three.dvd_mul).mp hdvd3 with h2' | hnon'
      · exact not_three_dvd_two_pow i h2'
      · exact not_three_dvd_twoBitNonDivFactor (j - i) hnon'

/-- Common observable data permitted to a predictor in `W2071` §§2, 6. -/
structure W2071ObservableData where
  lowBits : ℕ
  highQuotient : ℕ
  modThreePow : ℕ
  earlyWords : List (List ℕ)
  landmarkFuture : ℕ → (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)

/-- Extract the full infinite-horizon `W2071ObservableData` of a starting integer `z`. -/
def observeW2071 (t highBit b iLow iUp S : ℕ) (arms : List (Option ℕ)) (z : ℕ) :
    W2071ObservableData where
  lowBits := z % 2 ^ t
  highQuotient := z / 2 ^ highBit
  modThreePow := z % 3 ^ b
  earlyWords := arms.map (fun L => sibDepartureWord z L t)
  landmarkFuture := fun k => threeLandmarkSnapshot iLow iUp (S + k) z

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

/-- **Infinite-Horizon `observeW2071` Indistinguishability + Two-Bit Forbidden-Zone Dichotomy
on Both Certified Mod-`27` (`b = 3`) and Mod-`81` (`b = 4`) Three-Bit Pairs**:
1. On `(zMod27Span5_0, zMod27Span5_1)` (`w = 18773, 18800`, bits `8, 10, 13` inside `[8, 8 + 6)`):
   - `observeW2071` at **`b = 3` (mod `27`)** is identical on `z₀` and `z₁`;
   - **No** 1-bit or 2-bit perturbation inside `[8, 8 + 6)` (`W = 6 ≤ 9 = 3^2`) can preserve
     residue modulo `27`;
   - Across all `68` deadlines `292 ≤ d ≤ 359`, `sib_6` misses `{1, 2}` on `z₀` and hits on `z₁`.
2. On `(zMod81Span6_0, zMod81Span6_1)` (`w = 13960, 14041`, bits `8, 12, 14` inside `[8, 8 + 7) ⊆ [8, 23)`):
   - `observeW2071` at **`b = 4` (mod `81`)** is identical on `z₀` and `z₁`;
   - **No** 1-bit or 2-bit perturbation anywhere in the entire `15`-bit middle window `[8, 8 + 15)`
     (`W = 15 ≤ 27 = 3^3`) can preserve residue modulo `81`;
   - Across all `68` deadlines `292 ≤ d ≤ 359`, `sib_6` misses `{1, 2}` on `z₀` and hits on `z₁`. -/
theorem mod27_and_mod81_threeBit_observable_indistinguishability :
    observeW2071 8 23 3 4 1 133 fiveTrackedLaunches zMod27Span5_0 =
      observeW2071 8 23 3 4 1 133 fiveTrackedLaunches zMod27Span5_1 ∧
    (∀ x y : ℕ, IsAtMostTwoBitWindowPerturbation x y 8 6 → ¬ (x ≡ y [MOD 3 ^ 3])) ∧
    (∀ d : ℕ, 292 ≤ d → d ≤ 359 →
      MissedThrough zMod27Span5_0 (some 6) d ∧ ¬ MissedThrough zMod27Span5_1 (some 6) d) ∧
    observeW2071 8 23 4 4 1 133 fiveTrackedLaunches zMod81Span6_0 =
      observeW2071 8 23 4 4 1 133 fiveTrackedLaunches zMod81Span6_1 ∧
    (∀ x y : ℕ, IsAtMostTwoBitWindowPerturbation x y 8 15 → ¬ (x ≡ y [MOD 3 ^ 4])) ∧
    (∀ d : ℕ, 292 ≤ d → d ≤ 359 →
      MissedThrough zMod81Span6_0 (some 6) d ∧ ¬ MissedThrough zMod81Span6_1 (some 6) d) := by
  have h27 := threeBit_mod27_redirect_certificate.2.2.1
  have h81 := threeBit_mod81_redirect_certificate
  have hpow8 : (2 ^ 8 : ℕ) = 256 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply observeW2071_eq_of_snapshot_eq (by decide) (by decide)
    · rw [hpow8, h27.2.2.2.2.2.1.1, h27.2.2.2.2.2.2.1.1]
    · rw [h27.2.2.2.2.2.1.2.1, h27.2.2.2.2.2.2.1.2.1]
    · exact h27.2.2.1
    · rw [h27.2.2.2.2.2.1.2.2.1, h27.2.2.2.2.2.2.1.2.2.1]
    · exact h27.2.2.2.2.2.2.2.1
  · intro x y hpert
    exact no_atMostTwoBit_modEq_three_pow_of_window_le (by decide : 1 ≤ 3) (by decide : 6 ≤ 3 ^ 2) hpert
  · intro d hd1 hd2
    have harr0 : HasFirstArrival zMod27Span5_0 (some 6) 360 :=
      h27.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have harr1 : HasFirstArrival zMod27Span5_1 (some 6) 292 :=
      h27.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [harr0.missedThrough_iff, harr1.missedThrough_iff]
    omega
  · apply observeW2071_eq_of_snapshot_eq (by decide) (by decide)
    · rw [hpow8, h81.2.2.2.2.2.2.2.1.1, h81.2.2.2.2.2.2.2.2.1.1]
    · rw [h81.2.2.2.2.2.2.2.1.2.1, h81.2.2.2.2.2.2.2.2.1.2.1]
    · exact h81.2.2.2.2.2.2.1
    · rw [h81.2.2.2.2.2.2.2.1.2.2.1, h81.2.2.2.2.2.2.2.2.1.2.2.1]
    · exact h81.2.2.2.2.2.2.2.2.2.1
  · intro x y hpert
    exact no_atMostTwoBit_modEq_three_pow_of_window_le (by decide : 1 ≤ 4) (by decide : 15 ≤ 3 ^ 3) hpert
  · intro d hd1 hd2
    have harr0 : HasFirstArrival zMod81Span6_0 (some 6) 360 :=
      h81.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have harr1 : HasFirstArrival zMod81Span6_1 (some 6) 292 :=
      h81.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [harr0.missedThrough_iff, harr1.missedThrough_iff]
    omega

/-- Real-valued `sib_6` miss-indicator target `1_{MissedThrough z (some 6) d}` (`0` or `1`). -/
def sib6MissIndicatorReal (z d : ℕ) : ℝ :=
  if missedThroughBool z (some 6) d then 1 else 0

/-- **Concrete `68`-Date Predictor `L¹` Lower Bound Under Three-Bit Mod-`27` and Mod-`81`
Redirections (`W2071` §6 + `W2303` / `N5104`)**:
For **every** predictor `π : W2071ObservableData → ℕ → ℝ` conditioning on the full infinite-horizon
`observeW2071` structure (at `b = 3` for mod `27`, and at `b = 4` for mod `81`):
1. At every date `d ∈ [292, 359]`, combined absolute prediction error on `(z₀, z₁)` is `≥ 1`;
2. Summed across the `68` redirected dates `Finset.Icc 292 359`, combined `L¹` error is `≥ 68`;
3. Date-averaged across `Finset.range 360`, combined mean `L¹` error is `≥ 17 / 90 > 0`
   (`= 68 / 360`), so at least one member of each pair incurs mean `L¹` error `≥ 17 / 180 > 0`. -/
theorem mod27_and_mod81_threeBit_predictor_L1_lower_bound
    (π : W2071ObservableData → ℕ → ℝ) :
    -- (1) Mod-27 minimal-span (5 < 9) pair (b = 3):
    (68 : ℝ) ≤
      (∑ d ∈ Finset.Icc 292 359,
        |π (observeW2071 8 23 3 4 1 133 fiveTrackedLaunches zMod27Span5_0) d -
          sib6MissIndicatorReal zMod27Span5_0 d|) +
      (∑ d ∈ Finset.Icc 292 359,
        |π (observeW2071 8 23 3 4 1 133 fiveTrackedLaunches zMod27Span5_1) d -
          sib6MissIndicatorReal zMod27Span5_1 d|) ∧
    (17 / 90 : ℝ) ≤
      ((∑ d ∈ Finset.range 360,
          |π (observeW2071 8 23 3 4 1 133 fiveTrackedLaunches zMod27Span5_0) d -
            sib6MissIndicatorReal zMod27Span5_0 d|) +
       (∑ d ∈ Finset.range 360,
          |π (observeW2071 8 23 3 4 1 133 fiveTrackedLaunches zMod27Span5_1) d -
            sib6MissIndicatorReal zMod27Span5_1 d|)) / 360 ∧
    -- (2) Mod-81 minimal-span (6 < 27) pair (b = 4):
    (68 : ℝ) ≤
      (∑ d ∈ Finset.Icc 292 359,
        |π (observeW2071 8 23 4 4 1 133 fiveTrackedLaunches zMod81Span6_0) d -
          sib6MissIndicatorReal zMod81Span6_0 d|) +
      (∑ d ∈ Finset.Icc 292 359,
        |π (observeW2071 8 23 4 4 1 133 fiveTrackedLaunches zMod81Span6_1) d -
          sib6MissIndicatorReal zMod81Span6_1 d|) ∧
    (17 / 90 : ℝ) ≤
      ((∑ d ∈ Finset.range 360,
          |π (observeW2071 8 23 4 4 1 133 fiveTrackedLaunches zMod81Span6_0) d -
            sib6MissIndicatorReal zMod81Span6_0 d|) +
       (∑ d ∈ Finset.range 360,
          |π (observeW2071 8 23 4 4 1 133 fiveTrackedLaunches zMod81Span6_1) d -
            sib6MissIndicatorReal zMod81Span6_1 d|)) / 360 := by
  obtain ⟨hobs27, _, hmiss27, hobs81, _, hmiss81⟩ :=
    mod27_and_mod81_threeBit_observable_indistinguishability
  have hcard : (Finset.Icc 292 359).card = 68 := by simp
  have hsub : Finset.Icc 292 359 ⊆ Finset.range 360 := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    rw [Finset.mem_range]
    omega
  have hpair_bound :
      ∀ {z₀ z₁ b : ℕ},
        observeW2071 8 23 b 4 1 133 fiveTrackedLaunches z₀ =
          observeW2071 8 23 b 4 1 133 fiveTrackedLaunches z₁ →
        (∀ d : ℕ, 292 ≤ d → d ≤ 359 →
          MissedThrough z₀ (some 6) d ∧ ¬ MissedThrough z₁ (some 6) d) →
        (68 : ℝ) ≤
          (∑ d ∈ Finset.Icc 292 359,
            |π (observeW2071 8 23 b 4 1 133 fiveTrackedLaunches z₀) d -
              sib6MissIndicatorReal z₀ d|) +
          (∑ d ∈ Finset.Icc 292 359,
            |π (observeW2071 8 23 b 4 1 133 fiveTrackedLaunches z₁) d -
              sib6MissIndicatorReal z₁ d|) := by
    intro z₀ z₁ b hobs hmiss
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ d ∈ Finset.Icc 292 359,
        (1 : ℝ) ≤
          |π (observeW2071 8 23 b 4 1 133 fiveTrackedLaunches z₀) d -
            sib6MissIndicatorReal z₀ d| +
          |π (observeW2071 8 23 b 4 1 133 fiveTrackedLaunches z₁) d -
            sib6MissIndicatorReal z₁ d| := by
      intro d hd
      rcases Finset.mem_Icc.mp hd with ⟨hd1, hd2⟩
      obtain ⟨hm0, hm1⟩ := hmiss d hd1 hd2
      have hb0 : missedThroughBool z₀ (some 6) d = true :=
        (missedThroughBool_eq_true_iff z₀ (some 6) d).mpr hm0
      have hb1 : missedThroughBool z₁ (some 6) d = false :=
        Bool.eq_false_iff.mpr (fun ht => hm1 ((missedThroughBool_eq_true_iff z₁ (some 6) d).mp ht))
      unfold sib6MissIndicatorReal
      rw [hb0, hb1, hobs]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hle1 := le_abs_self (-(π (observeW2071 8 23 b 4 1 133 fiveTrackedLaunches z₁) d - 1))
      rw [abs_neg] at hle1
      have hle2 := le_abs_self (π (observeW2071 8 23 b 4 1 133 fiveTrackedLaunches z₁) d - 0)
      linarith
    calc
      (68 : ℝ) = ∑ _d ∈ Finset.Icc 292 359, (1 : ℝ) := by simp [hcard]
      _ ≤ ∑ d ∈ Finset.Icc 292 359,
            (|π (observeW2071 8 23 b 4 1 133 fiveTrackedLaunches z₀) d -
                sib6MissIndicatorReal z₀ d| +
             |π (observeW2071 8 23 b 4 1 133 fiveTrackedLaunches z₁) d -
                sib6MissIndicatorReal z₁ d|) := Finset.sum_le_sum hpt
  have hsum27 := hpair_bound hobs27 hmiss27
  have hsum81 := hpair_bound hobs81 hmiss81
  have havg_of_sum :
      ∀ {z₀ z₁ b : ℕ},
        (68 : ℝ) ≤
          (∑ d ∈ Finset.Icc 292 359,
            |π (observeW2071 8 23 b 4 1 133 fiveTrackedLaunches z₀) d -
              sib6MissIndicatorReal z₀ d|) +
          (∑ d ∈ Finset.Icc 292 359,
            |π (observeW2071 8 23 b 4 1 133 fiveTrackedLaunches z₁) d -
              sib6MissIndicatorReal z₁ d|) →
        (17 / 90 : ℝ) ≤
          ((∑ d ∈ Finset.range 360,
              |π (observeW2071 8 23 b 4 1 133 fiveTrackedLaunches z₀) d -
                sib6MissIndicatorReal z₀ d|) +
           (∑ d ∈ Finset.range 360,
              |π (observeW2071 8 23 b 4 1 133 fiveTrackedLaunches z₁) d -
                sib6MissIndicatorReal z₁ d|)) / 360 := by
    intro z₀ z₁ b h68
    have hle_range :
        (∑ d ∈ Finset.Icc 292 359,
          |π (observeW2071 8 23 b 4 1 133 fiveTrackedLaunches z₀) d -
            sib6MissIndicatorReal z₀ d|) +
        (∑ d ∈ Finset.Icc 292 359,
          |π (observeW2071 8 23 b 4 1 133 fiveTrackedLaunches z₁) d -
            sib6MissIndicatorReal z₁ d|) ≤
        (∑ d ∈ Finset.range 360,
          |π (observeW2071 8 23 b 4 1 133 fiveTrackedLaunches z₀) d -
            sib6MissIndicatorReal z₀ d|) +
        (∑ d ∈ Finset.range 360,
          |π (observeW2071 8 23 b 4 1 133 fiveTrackedLaunches z₁) d -
            sib6MissIndicatorReal z₁ d|) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro d _ _
      positivity
    linarith
  exact ⟨hsum27, havg_of_sum hsum27, hsum81, havg_of_sum hsum81⟩

end Collatz.ThreeBitTernaryRedirect
