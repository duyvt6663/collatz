import Collatz.Statements
import Collatz.Cycles

/-!
# One-Bit Binary Input Flip, Eight-Phase Ternary Mantissa Cover, & Forced Leading-Trit Duality

Machine-checked Lean 4 (`v4.33.1`) formalization of **`W1731`** (`Solver 8 · TK440`, Escape branch,
*"Flip one binary input bit and read one leading ternary digit: its signed effect tends to the
exact escape density"*, linked to `N4404` / `N2630` / `N2617` / `N2631`):

1. **§1. Pillar 1 — Exact One-Bit `10000` vs `11000` Prefix Lifting & Step-$(B - 2)$ Parity Split
   (`W1731` §1)**:
   - For $B \ge 5$, $A = 2^{B-2}$, and $0 \le j < A / 8 = 2^{B-5}$, defines $X(B, j) = 2A + j$ and
     $Y(B, j) = 3A + j$, proving $Y(B, j) = X(B, j) \oplus A$ (`Nat.xor`), exact binary prefix
     interval bounds, identical departure parity vectors and `oddCount` for all $s \le B - 2$, and
     at date $s = B - 2$:
     $$T_1^{[B-2]}(Y(B, j)) - T_1^{[B-2]}(X(B, j)) = 3^{\mathrm{oddCount}(X(B, j), B - 2)},$$
     forcing opposite departure parities at step $B - 2$.

2. **§2. Pillar 2 — Ternary Mantissa $m(q) \in [1, 3)$, Leading Trit $g(z) \in \{0, 1\}$, &
   Universal Eight-Date `[1, 32/27)` Cover (`W1731` §1 Eq. (1))**:
   - Proves existence and uniqueness of $k \in \mathbb{Z}$ with $1 \le q \cdot 3^k < 3$ for every
     rational $q > 0$, defines $m(q) \in \mathbb{Q} \cap [1, 3)$ and computable leading ternary
     digit $g(z) \in \{0, 1\}$ ($g(z) = 1 \iff 3^p \le z < 2 \cdot 3^p \iff m(z) < 2$), and proves
     that across any 8 consecutive halving dates (and specifically $t \in [5B, 5B + 7]$), there
     always exists $t$ satisfying $1 \le m(A \cdot 2^{-t}) < 32 / 27$.

3. **§3. Pillar 3 — Exact Rational Product Identity & Deterministic `(1, 0)` vs `(0, 1)` Leading-Trit
   Forcing Under $P_t < 32/27$ (`W1731` §2 Eq. (4))**:
   - Proves $2^s \cdot (T_1^{[s]} z : \mathbb{Q}) = 3^{\mathrm{oddCount}\; z\; s} \cdot (z : \mathbb{Q})
     \cdot P_s(z)$ and $1 \le P_{s-1}(z) \le P_s(z)$ for all $z \ge 1$.
   - Proves unconditionally from $\frac{17}{8}(\frac{32}{27})^2 < 3$ and
     $\frac{25}{8}(\frac{32}{27})^2 < \frac{9}{2}$ that whenever $1 \le m(A \cdot 2^{-t}) < 32/27$:
     $P_t(X) < 32/27 \implies (g(T_1^{[t-1]} X), g(T_1^{[t]} X)) = (1, 0)$ and
     $P_t(Y) < 32/27 \implies (g(T_1^{[t-1]} Y), g(T_1^{[t]} Y)) = (0, 1)$, yielding the
     contrapositive single-arm non-escape criterion.

4. **§4. Pillar 4 — Signed Trit Difference = TV Distance Duality & `decide +kernel` Replay
   (`W1731` §§3–4)**:
   - Proves the finite-distribution common-part + opposite-trit remainder attainment theorem
     simultaneously sandwiching $D_t$ and $\lVert \mu_Y - \mu_X \rVert_{\mathrm{TV}}$ around
     $r$ (and $-D_{t-1}$ at date $t - 1$), deducing $\liminf D_t \le 0 \implies e = 0$ (`Eq. (3)`).
   - Replays `check_input_flip.py` in-kernel (`decide +kernel`): 8-phase table & max ratio `32/27`,
     `5b ≤ clock(b) ≤ 5b + 7` for `5 ≤ b ≤ 256`, and exact `(00, 01, 10, 11)` histograms +
     `P < 32/27 → forced digits` verification at `b = 9` (`16` pairs), `b = 12` (`128` pairs), and
     `b = 15` (`1,024` pairs).
-/

namespace Collatz.OneBitTernaryFlip

open Collatz Collatz.Cycles

/-! ## §1. Pillar 1: One-Bit `10000` vs `11000` Prefix Lifting & Step-$(B - 2)$ Parity Split -/

/-- Flipped bit unit $A(B) = 2^{B - 2}$ (`W1731` §1). -/
def stepUnit (B : ℕ) : ℕ := 2 ^ (B - 2)

/-- Number of paired inputs $A / 8 = 2^{B - 5}$ for $B \ge 5$. -/
def pairCount (B : ℕ) : ℕ := 2 ^ (B - 5)

/-- Lower-prefix arm $X(B, j) = 2A + j = 2^{B - 1} + j$ (binary prefix `10000` + $(B - 5)$ low bits). -/
def armX (B j : ℕ) : ℕ := 2 * stepUnit B + j

/-- Upper-prefix arm $Y(B, j) = 3A + j = 3 \cdot 2^{B - 2} + j$ (binary prefix `11000` + $(B - 5)$ low bits). -/
def armY (B j : ℕ) : ℕ := 3 * stepUnit B + j

/-- First $s$ departure parities $(T_1^{[0]}(x) \bmod 2, \dots, T_1^{[s - 1]}(x) \bmod 2)$. -/
def parityVec (x s : ℕ) : Fin s → ℕ :=
  fun i => T₁^[(i : ℕ)] x % 2

lemma stepUnit_div_eight {B : ℕ} (hB : 5 ≤ B) :
    stepUnit B / 8 = pairCount B ∧ 8 * pairCount B = stepUnit B := by
  unfold stepUnit pairCount
  have hexp : B - 2 = (B - 5) + 3 := by omega
  rw [hexp, pow_add]
  have h8 : (2 : ℕ) ^ 3 = 8 := by decide
  rw [h8]
  omega

lemma armY_eq_armX_add_stepUnit (B j : ℕ) :
    armY B j = armX B j + stepUnit B := by
  unfold armY armX
  ring

/-- Bitwise XOR identity `(2 * 2^m + j) ^^^ 2^m = 3 * 2^m + j` whenever `j < 2^m`. -/
lemma xor_two_mul_two_pow_add {m j : ℕ} (hj : j < 2 ^ m) :
    (2 * 2 ^ m + j) ^^^ 2 ^ m = 3 * 2 ^ m + j := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor]
  rcases lt_trichotomy k m with hlt | rfl | hgt
  · have hpow_m : (2 ^ m).testBit k = false := by
      rw [Nat.testBit_two_pow]
      exact decide_eq_false (by omega)
    have hdiv1 : (2 * 2 ^ m + j) / 2 ^ k = (2 * 2 ^ (m - k)) + j / 2 ^ k := by
      have hm : 2 ^ m = 2 ^ (m - k) * 2 ^ k := by rw [← pow_add, show m - k + k = m by omega]
      rw [hm, show 2 * (2 ^ (m - k) * 2 ^ k) + j = j + (2 * 2 ^ (m - k)) * 2 ^ k by ring,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), add_comm]
    have hdiv2 : (3 * 2 ^ m + j) / 2 ^ k = (3 * 2 ^ (m - k)) + j / 2 ^ k := by
      have hm : 2 ^ m = 2 ^ (m - k) * 2 ^ k := by rw [← pow_add, show m - k + k = m by omega]
      rw [hm, show 3 * (2 ^ (m - k) * 2 ^ k) + j = j + (3 * 2 ^ (m - k)) * 2 ^ k by ring,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), add_comm]
    have hev2 : (3 * 2 ^ (m - k)) % 2 = 0 := by
      obtain ⟨d, hd⟩ : ∃ d, m - k = d + 1 := ⟨m - k - 1, by omega⟩
      rw [hd, pow_succ]
      omega
    rw [hpow_m, Bool.xor_false, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      hdiv1, hdiv2]
    congr 1
    exact propext ⟨fun h => by omega, fun h => by omega⟩
  · have hpow_m : (2 ^ k).testBit k = true := by simp
    have hdiv1 : (2 * 2 ^ k + j) / 2 ^ k = 2 := by
      rw [show 2 * 2 ^ k + j = j + 2 * 2 ^ k by ring,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hj, zero_add]
    have hdiv2 : (3 * 2 ^ k + j) / 2 ^ k = 3 := by
      rw [show 3 * 2 ^ k + j = j + 3 * 2 ^ k by ring,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hj, zero_add]
    rw [hpow_m, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv1, hdiv2]
    decide
  · have hpow_m : (2 ^ m).testBit k = false := by
      rw [Nat.testBit_two_pow]
      exact decide_eq_false (by omega)
    rw [hpow_m, Bool.xor_false]
    by_cases hk1 : k = m + 1
    · subst hk1
      have hj1 : 2 ^ m + j < 2 ^ (m + 1) := by rw [pow_succ]; omega
      have hj0 : j < 2 ^ (m + 1) := by rw [pow_succ]; omega
      have hdiv1 : (2 * 2 ^ m + j) / 2 ^ (m + 1) = 1 := by
        rw [show 2 * 2 ^ m + j = j + 1 * 2 ^ (m + 1) by rw [pow_succ]; ring,
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos (m + 1)), Nat.div_eq_of_lt hj0, zero_add]
      have hdiv2 : (3 * 2 ^ m + j) / 2 ^ (m + 1) = 1 := by
        rw [show 3 * 2 ^ m + j = (2 ^ m + j) + 1 * 2 ^ (m + 1) by rw [pow_succ]; ring,
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos (m + 1)), Nat.div_eq_of_lt hj1, zero_add]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv1, hdiv2]
    · have hk2 : m + 2 ≤ k := by omega
      have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by
        rw [pow_add]
        ring
      have hpow_le : 2 ^ (m + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk2
      have hlt1 : 2 * 2 ^ m + j < 2 ^ k := by omega
      have hlt2 : 3 * 2 ^ m + j < 2 ^ k := by omega
      rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

/-- **Exact One-Bit Input Flip Identity & Prefix Interval Bounds (`W1731` §1):**
For $B \ge 5$ and $0 \le j < A / 8 = 2^{B - 5}$:
1. $Y(B, j) = X(B, j) \oplus A$ and $X(B, j) \oplus Y(B, j) = A$;
2. $2^{B - 1} \le X(B, j) < 2^{B - 1} + 2^{B - 5}$;
3. $3 \cdot 2^{B - 2} \le Y(B, j) < 3 \cdot 2^{B - 2} + 2^{B - 5}$. -/
theorem armX_armY_xor_and_bounds {B j : ℕ} (hB : 5 ≤ B) (hj : j < stepUnit B / 8) :
    armY B j = armX B j ^^^ stepUnit B ∧
      armX B j ^^^ armY B j = stepUnit B ∧
      2 ^ (B - 1) ≤ armX B j ∧
      armX B j < 2 ^ (B - 1) + 2 ^ (B - 5) ∧
      3 * 2 ^ (B - 2) ≤ armY B j ∧
      armY B j < 3 * 2 ^ (B - 2) + 2 ^ (B - 5) := by
  have hdiv := (stepUnit_div_eight hB).1
  have hj_pair : j < 2 ^ (B - 5) := by
    unfold pairCount at hdiv
    omega
  have hj_A : j < 2 ^ (B - 2) :=
    lt_of_lt_of_le hj_pair (Nat.pow_le_pow_right (by decide) (by omega))
  have hxor : armY B j = armX B j ^^^ stepUnit B := by
    unfold armY armX stepUnit
    exact (xor_two_mul_two_pow_add hj_A).symm
  have hxor2 : armX B j ^^^ armY B j = stepUnit B := by
    rw [hxor, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have h2B1 : 2 * 2 ^ (B - 2) = 2 ^ (B - 1) := by
    rw [← pow_succ', show B - 2 + 1 = B - 1 by omega]
  unfold armX armY stepUnit
  refine ⟨hxor, hxor2, by omega, by omega, by omega, by omega⟩

lemma oddCount_succ_left_local (x s : ℕ) :
    oddCount x (s + 1) = x % 2 + oddCount (T₁ x) s := by
  unfold oddCount
  rw [Finset.sum_range_succ']
  have hsum :
      (∑ i ∈ Finset.range s, T₁^[i + 1] x % 2) =
        ∑ i ∈ Finset.range s, T₁^[i] (T₁ x) % 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Function.iterate_succ_apply]
  rw [hsum, Function.iterate_zero_apply, add_comm]

/-- Affine dyadic lifting for `Collatz.T₁`:
$T_1^{[s]}(r + q \cdot 2^s) = T_1^{[s]}(r) + q \cdot 3^{\mathrm{oddCount}(r, s)}$. -/
theorem iterate_T₁_add_two_pow_mul (r q s : ℕ) :
    T₁^[s] (r + q * 2 ^ s) = T₁^[s] r + q * 3 ^ oddCount r s := by
  induction s generalizing r q with
  | zero => simp [oddCount]
  | succ s ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, oddCount_succ_left_local]
    have hmul2 : q * 2 ^ (s + 1) = 2 * (q * 2 ^ s) := by
      rw [pow_succ]
      ring
    rcases Nat.mod_two_eq_zero_or_one r with hr0 | hr1
    · have hstep : T₁ (r + q * 2 ^ (s + 1)) = T₁ r + q * 2 ^ s := by
        rw [hmul2]
        set m := q * 2 ^ s
        unfold T₁
        have hev : (r + 2 * m) % 2 = 0 := by omega
        rw [if_pos hev, if_pos hr0]
        omega
      rw [hstep, hr0, zero_add]
      exact ih (T₁ r) q
    · have hstep : T₁ (r + q * 2 ^ (s + 1)) = T₁ r + (3 * q) * 2 ^ s := by
        have h3m : (3 * q) * 2 ^ s = 3 * (q * 2 ^ s) := by ring
        rw [hmul2, h3m]
        set m := q * 2 ^ s
        unfold T₁
        have hod : (r + 2 * m) % 2 = 1 := by omega
        rw [if_neg (by omega), if_neg (by omega)]
        omega
      rw [hstep, hr1, ih (T₁ r) (3 * q)]
      ring

private lemma three_pow_mod_two (c : ℕ) : 3 ^ c % 2 = 1 := by
  induction c with
  | zero => rfl
  | succ c ih => rw [pow_succ, Nat.mul_mod, ih]

/-- **Shared First $(B - 2)$ Departure Parities (`W1731` §1):**
For every $s \le B - 2$, $X(B, j)$ and $Y(B, j)$ share identical $s$-step departure parity vectors
and identical odd-departure counts $\mathrm{oddCount}(Y, s) = \mathrm{oddCount}(X, s)$. -/
theorem armX_armY_shared_parities {B j s : ℕ} (hs : s ≤ B - 2) :
    parityVec (armY B j) s = parityVec (armX B j) s ∧
      oddCount (armY B j) s = oddCount (armX B j) s := by
  have hbit : ∀ i < s, T₁^[i] (armY B j) % 2 = T₁^[i] (armX B j) % 2 := by
    intro i hi
    have hpow : stepUnit B = 2 ^ (B - 2 - i) * 2 ^ i := by
      unfold stepUnit
      rw [← pow_add, show B - 2 - i + i = B - 2 by omega]
    rw [armY_eq_armX_add_stepUnit, hpow, iterate_T₁_add_two_pow_mul]
    obtain ⟨d, hd⟩ : ∃ d, B - 2 - i = d + 1 := ⟨B - 2 - i - 1, by omega⟩
    have hev : (2 ^ (B - 2 - i) * 3 ^ oddCount (armX B j) i) % 2 = 0 := by
      have h2 : 2 ^ (B - 2 - i) * 3 ^ oddCount (armX B j) i =
          2 * (2 ^ d * 3 ^ oddCount (armX B j) i) := by
        rw [hd, pow_succ]
        ring
      rw [h2, Nat.mul_mod_right]
    omega
  refine ⟨?_, ?_⟩
  · funext i
    exact hbit i.1 i.2
  · unfold oddCount
    refine Finset.sum_congr rfl fun i hi => ?_
    exact hbit i (Finset.mem_range.mp hi)

/-- **Exact Date-$(B - 2)$ Difference & Next-Step Parity Disagreement (`W1731` §1):**
At date $B - 2$:
1. $T_1^{[B - 2]}(Y(B, j)) = T_1^{[B - 2]}(X(B, j)) + 3^{K_{B - 2}(X(B, j))}$;
2. $T_1^{[B - 2]}(Y(B, j)) - T_1^{[B - 2]}(X(B, j)) = 3^{K_{B - 2}(X(B, j))}$ (which is odd);
3. Their very next departure parities at step $B - 2$ strictly disagree:
   $T_1^{[B - 2]}(Y(B, j)) \bmod 2 \ne T_1^{[B - 2]}(X(B, j)) \bmod 2$. -/
theorem armX_armY_split_at_B_sub_two (B j : ℕ) :
    T₁^[B - 2] (armY B j) = T₁^[B - 2] (armX B j) + 3 ^ oddCount (armX B j) (B - 2) ∧
      T₁^[B - 2] (armY B j) - T₁^[B - 2] (armX B j) = 3 ^ oddCount (armX B j) (B - 2) ∧
      3 ^ oddCount (armX B j) (B - 2) % 2 = 1 ∧
      T₁^[B - 2] (armY B j) % 2 ≠ T₁^[B - 2] (armX B j) % 2 := by
  have hlift :
      T₁^[B - 2] (armY B j) = T₁^[B - 2] (armX B j) + 3 ^ oddCount (armX B j) (B - 2) := by
    rw [armY_eq_armX_add_stepUnit]
    unfold stepUnit
    simpa using iterate_T₁_add_two_pow_mul (armX B j) 1 (B - 2)
  have hodd : 3 ^ oddCount (armX B j) (B - 2) % 2 = 1 :=
    three_pow_mod_two (oddCount (armX B j) (B - 2))
  refine ⟨hlift, by rw [hlift, Nat.add_sub_cancel_left], hodd, ?_⟩
  rw [hlift]
  omega


/-! ## §2. Pillar 2: Ternary Mantissa $m(q) \in [1, 3)$, Leading Trit $g(z)$, & Eight-Date Cover -/

private lemma nat_lt_three_pow (n : ℕ) : (n : ℚ) < (3 : ℚ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : (1 : ℚ) ≤ (3 : ℚ) ^ n := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    push_cast
    linarith

/-- For every positive rational $q > 0$, there exists a unique integer exponent $k \in \mathbb{Z}$
such that $1 \le q \cdot 3^k < 3$. -/
theorem exists_unique_ternary_exp {q : ℚ} (hq : 0 < q) :
    ∃! k : ℤ, 1 ≤ q * (3 : ℚ) ^ k ∧ q * (3 : ℚ) ^ k < 3 := by
  classical
  have huniq :
      ∀ k₁ k₂ : ℤ,
        (1 ≤ q * (3 : ℚ) ^ k₁ ∧ q * (3 : ℚ) ^ k₁ < 3) →
        (1 ≤ q * (3 : ℚ) ^ k₂ ∧ q * (3 : ℚ) ^ k₂ < 3) → k₁ = k₂ := by
    intro k₁ k₂ hk₁ hk₂
    have hstep : ∀ a b : ℤ, a < b →
        (1 ≤ q * (3 : ℚ) ^ a ∧ q * (3 : ℚ) ^ a < 3) →
        (1 ≤ q * (3 : ℚ) ^ b ∧ q * (3 : ℚ) ^ b < 3) → False := by
      intro a b hab ha hb
      have hle : a + 1 ≤ b := hab
      have hzpow : (3 : ℚ) ^ (a + 1) ≤ (3 : ℚ) ^ b :=
        zpow_le_zpow_right₀ (by norm_num) hle
      have hmul : q * (3 : ℚ) ^ (a + 1) ≤ q * (3 : ℚ) ^ b :=
        mul_le_mul_of_nonneg_left hzpow (le_of_lt hq)
      have hexp : q * (3 : ℚ) ^ (a + 1) = 3 * (q * (3 : ℚ) ^ a) := by
        rw [zpow_add_one₀ (by norm_num)]
        ring
      linarith
    rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
    · exact False.elim (hstep k₁ k₂ hlt hk₁ hk₂)
    · exact heq
    · exact False.elim (hstep k₂ k₁ hgt hk₂ hk₁)
  -- Existence via integer shifts from `-M` up to `+M`
  set M : ℕ := q.num.natAbs + q.den + 1
  have h3M_pos : (0 : ℚ) < (3 : ℚ) ^ M := by positivity
  have hM_lt : (M : ℚ) < (3 : ℚ) ^ M := nat_lt_three_pow M
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
  have hden_pos : 0 < q.den := q.den_pos
  have hq_eq : q = (q.num.natAbs : ℚ) / (q.den : ℚ) := by
    have hnat_z : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg (le_of_lt hnum_pos)
    have hnat : (q.num.natAbs : ℚ) = (q.num : ℚ) := by rw [← Int.cast_natCast, hnat_z]
    rw [hnat, Rat.num_div_den]
  have hq_lt_3M : q < (3 : ℚ) ^ M := by
    rw [hq_eq]
    have hden1 : (1 : ℚ) ≤ (q.den : ℚ) := by exact_mod_cast hden_pos
    have hdiv_le : (q.num.natAbs : ℚ) / (q.den : ℚ) ≤ (q.num.natAbs : ℚ) :=
      div_le_self (by positivity) hden1
    have hleM : (q.num.natAbs : ℚ) ≤ (M : ℚ) := by
      dsimp only [M]
      push_cast
      linarith
    linarith
  have hlow : q * (3 : ℚ) ^ (-(M : ℤ)) < 1 := by
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_lt_one h3M_pos]
    exact hq_lt_3M
  have hhigh : 1 ≤ q * (3 : ℚ) ^ ((2 * M : ℕ) - (M : ℤ)) := by
    have hexp : ((2 * M : ℕ) : ℤ) - (M : ℤ) = (M : ℤ) := by
      push_cast
      ring
    rw [hexp, zpow_natCast, hq_eq, div_mul_eq_mul_div,
      one_le_div (by exact_mod_cast hden_pos)]
    have hna1 : (1 : ℚ) ≤ (q.num.natAbs : ℚ) := by
      have : 1 ≤ q.num.natAbs := Int.natAbs_pos.mpr (ne_of_gt hnum_pos)
      exact_mod_cast this
    have hden_lt : (q.den : ℚ) ≤ (M : ℚ) := by
      dsimp only [M]
      push_cast
      linarith
    nlinarith
  have hex_nat : ∃ m : ℕ, 1 ≤ q * (3 : ℚ) ^ ((m : ℤ) - (M : ℤ)) := ⟨2 * M, hhigh⟩
  set m₀ : ℕ := Nat.find hex_nat
  have hm₀_ge : 1 ≤ q * (3 : ℚ) ^ ((m₀ : ℤ) - (M : ℤ)) := Nat.find_spec hex_nat
  have hm₀_ne0 : m₀ ≠ 0 := by
    intro h0
    have hspec := hm₀_ge
    rw [h0] at hspec
    simp only [Nat.cast_zero, zero_sub] at hspec
    linarith
  obtain ⟨m', hm'⟩ : ∃ m', m₀ = m' + 1 := ⟨m₀ - 1, by omega⟩
  have hm'_lt : ¬ (1 ≤ q * (3 : ℚ) ^ ((m' : ℤ) - (M : ℤ))) :=
    Nat.find_min hex_nat (by omega)
  have hm₀_lt3 : q * (3 : ℚ) ^ ((m₀ : ℤ) - (M : ℤ)) < 3 := by
    have hlt1 : q * (3 : ℚ) ^ ((m' : ℤ) - (M : ℤ)) < 1 := lt_of_not_ge hm'_lt
    have hexp : ((m₀ : ℤ) - (M : ℤ)) = ((m' : ℤ) - (M : ℤ)) + 1 := by
      rw [hm']
      push_cast
      ring
    rw [hexp, zpow_add_one₀ (by norm_num)]
    linarith
  refine ⟨(m₀ : ℤ) - (M : ℤ), ⟨hm₀_ge, hm₀_lt3⟩, fun y hy => ?_⟩
  exact huniq y ((m₀ : ℤ) - (M : ℤ)) hy ⟨hm₀_ge, hm₀_lt3⟩

/-- Unique ternary normalization exponent $k \in \mathbb{Z}$ with $1 \le q \cdot 3^k < 3$ (`0` if $q \le 0$). -/
noncomputable def ternaryExp (q : ℚ) : ℤ :=
  open Classical in
  if hq : 0 < q then Classical.choose (exists_unique_ternary_exp hq) else 0

/-- Ternary mantissa $m(q) = q \cdot 3^{\mathrm{ternaryExp}(q)} \in [1, 3)$ for $q > 0$ (`W1731` §1). -/
noncomputable def ternaryMantissa (q : ℚ) : ℚ :=
  if 0 < q then q * (3 : ℚ) ^ ternaryExp q else 0

theorem ternaryMantissa_spec {q : ℚ} (hq : 0 < q) :
    1 ≤ ternaryMantissa q ∧
      ternaryMantissa q < 3 ∧
      ternaryMantissa q = q * (3 : ℚ) ^ ternaryExp q := by
  classical
  have hchoose := (Classical.choose_spec (exists_unique_ternary_exp hq)).1
  have hexp : ternaryExp q = Classical.choose (exists_unique_ternary_exp hq) := dif_pos hq
  unfold ternaryMantissa
  rw [if_pos hq, hexp]
  exact ⟨hchoose.1, hchoose.2, rfl⟩

/-- Uniqueness characterization: any $q \cdot 3^k \in [1, 3)$ ($q > 0$) equals `ternaryMantissa q`
with `ternaryExp q = k`. -/
theorem ternaryMantissa_unique {q : ℚ} (hq : 0 < q) {k : ℤ}
    (h1 : 1 ≤ q * (3 : ℚ) ^ k) (h3 : q * (3 : ℚ) ^ k < 3) :
    ternaryExp q = k ∧ ternaryMantissa q = q * (3 : ℚ) ^ k := by
  classical
  have huniq := (Classical.choose_spec (exists_unique_ternary_exp hq)).2 k ⟨h1, h3⟩
  have hexp : ternaryExp q = k := by
    unfold ternaryExp
    rw [dif_pos hq, huniq]
  refine ⟨hexp, ?_⟩
  rw [(ternaryMantissa_spec hq).2.2, hexp]

theorem ternaryMantissa_mul_zpow_three {q : ℚ} (hq : 0 < q) (k : ℤ) :
    ternaryMantissa (q * (3 : ℚ) ^ k) = ternaryMantissa q := by
  have h3k_pos : (0 : ℚ) < (3 : ℚ) ^ k := zpow_pos (by norm_num) k
  have hprod_pos : 0 < q * (3 : ℚ) ^ k := mul_pos hq h3k_pos
  obtain ⟨hm1, hm3, hmeq⟩ := ternaryMantissa_spec hq
  have hrew : (q * (3 : ℚ) ^ k) * (3 : ℚ) ^ (ternaryExp q - k) = ternaryMantissa q := by
    rw [hmeq, mul_assoc, ← zpow_add₀ (by norm_num), show k + (ternaryExp q - k) = ternaryExp q by ring]
  refine ((ternaryMantissa_unique hprod_pos (k := ternaryExp q - k)
    (by linarith) (by linarith)).2).trans hrew

/-! ### Computable Leading Ternary Digit $g(z) \in \{0, 1\}$ & Mantissa Bridge -/

/-- Structural loop finding $(e, 3^e)$ with $3^e \le z < 3^{e + 1}$ using zero `WellFounded.fix`. -/
def threeFloorAux (z : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, e, p => (e, p)
  | fuel + 1, e, p =>
    if 3 * p ≤ z then threeFloorAux z fuel (e + 1) (3 * p) else (e, p)

/-- Floor base-3 logarithm $p = \lfloor \log_3 z \rfloor$ for $z \ge 1$. -/
def threeFloorExp (z : ℕ) : ℕ :=
  (threeFloorAux z z 0 1).1

/-- Leading ternary digit indicator $g(z) \in \{0, 1\}$ (`W1731` §1):
`1` when the first ternary digit of $z \ge 1$ is `1` ($3^p \le z < 2 \cdot 3^p$), and
`0` when the first ternary digit is `2` ($2 \cdot 3^p \le z < 3^{p + 1}$). -/
def leadingTrit (z : ℕ) : ℕ :=
  if z < 2 * (threeFloorAux z z 0 1).2 then 1 else 0

private lemma threeFloorAux_spec (z : ℕ) :
    ∀ (fuel e p : ℕ), p = 3 ^ e → p ≤ z → z < p * 3 ^ (fuel + 1) →
      let res := threeFloorAux z fuel e p
      res.2 = 3 ^ res.1 ∧ 3 ^ res.1 ≤ z ∧ z < 3 ^ (res.1 + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro e p hp hle hlt
    simp only [threeFloorAux, zero_add, pow_one] at hlt ⊢
    exact ⟨hp, hp ▸ hle, by rw [pow_succ, ← hp]; omega⟩
  | succ fuel ih =>
    intro e p hp hle hlt
    simp only [threeFloorAux]
    by_cases h3 : 3 * p ≤ z
    · rw [if_pos h3]
      have hp' : 3 * p = 3 ^ (e + 1) := by rw [hp, pow_succ]; ring
      have hlt' : z < (3 * p) * 3 ^ (fuel + 1) := by
        have : (3 * p) * 3 ^ (fuel + 1) = p * 3 ^ (fuel + 1 + 1) := by
          rw [pow_succ]
          ring
        omega
      exact ih (e + 1) (3 * p) hp' h3 hlt'
    · rw [if_neg h3]
      exact ⟨hp, hp ▸ hle, by rw [pow_succ, ← hp]; omega⟩

private lemma self_lt_three_pow_succ (z : ℕ) : z < 3 ^ (z + 1) := by
  induction z with
  | zero => decide
  | succ z ih =>
    rw [pow_succ]
    omega

/-- Exact characterization of `threeFloorExp z` and `leadingTrit z` ($g(z)$) in both integer
powers of $3$ and rational `ternaryMantissa`:
1. $3^p \le z < 3^{p + 1}$ for $p = \mathrm{threeFloorExp}\; z$;
2. $g(z) \in \{0, 1\}$, with $g(z) = 1 \iff z < 2 \cdot 3^p$ and $g(z) = 0 \iff 2 \cdot 3^p \le z$;
3. $m(z) = z / 3^p$, with $g(z) = 1 \iff m(z) < 2$ and $g(z) = 0 \iff 2 \le m(z)$. -/
theorem leadingTrit_and_mantissa_characterization {z : ℕ} (hz : 1 ≤ z) :
    let p := threeFloorExp z
    (3 ^ p ≤ z ∧ z < 3 ^ (p + 1)) ∧
      (leadingTrit z = 1 ∨ leadingTrit z = 0) ∧
      (leadingTrit z = 1 ↔ 3 ^ p ≤ z ∧ z < 2 * 3 ^ p) ∧
      (leadingTrit z = 0 ↔ 2 * 3 ^ p ≤ z ∧ z < 3 ^ (p + 1)) ∧
      ternaryMantissa (z : ℚ) = (z : ℚ) / (3 ^ p : ℚ) ∧
      (leadingTrit z = 1 ↔ ternaryMantissa (z : ℚ) < 2) ∧
      (leadingTrit z = 0 ↔ 2 ≤ ternaryMantissa (z : ℚ)) := by
  intro p
  have haux := threeFloorAux_spec z z 0 1 (by simp) hz (by simpa using self_lt_three_pow_succ z)
  have hp_eq : (threeFloorAux z z 0 1).2 = 3 ^ p := haux.1
  have hlow : 3 ^ p ≤ z := haux.2.1
  have hhigh : z < 3 ^ (p + 1) := haux.2.2
  have htrit_def : leadingTrit z = if z < 2 * 3 ^ p then 1 else 0 := by
    unfold leadingTrit
    rw [hp_eq]
  have hz_pos_q : (0 : ℚ) < (z : ℚ) := by exact_mod_cast hz
  have h3p_pos_q : (0 : ℚ) < (3 ^ p : ℚ) := by positivity
  have hm_ge1 : (1 : ℚ) ≤ (z : ℚ) * (3 : ℚ) ^ (-(p : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, one_le_div h3p_pos_q]
    exact_mod_cast hlow
  have hm_lt3 : (z : ℚ) * (3 : ℚ) ^ (-(p : ℤ)) < 3 := by
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_lt_iff₀ h3p_pos_q]
    have hhigh_q : (z : ℚ) < ((3 ^ (p + 1) : ℕ) : ℚ) := by exact_mod_cast hhigh
    push_cast [pow_succ'] at hhigh_q
    linarith
  have hmant : ternaryMantissa (z : ℚ) = (z : ℚ) / (3 ^ p : ℚ) := by
    have hu := (ternaryMantissa_unique hz_pos_q hm_ge1 hm_lt3).2
    rw [hu, zpow_neg, zpow_natCast, ← div_eq_mul_inv]
  have hlt2_iff : z < 2 * 3 ^ p ↔ (z : ℚ) / (3 ^ p : ℚ) < 2 := by
    rw [div_lt_iff₀ h3p_pos_q]
    constructor
    · intro h
      have hq : (z : ℚ) < ((2 * 3 ^ p : ℕ) : ℚ) := by exact_mod_cast h
      push_cast at hq
      exact hq
    · intro hq
      have hq' : (z : ℚ) < ((2 * 3 ^ p : ℕ) : ℚ) := by push_cast; exact hq
      exact_mod_cast hq'
  refine ⟨⟨hlow, hhigh⟩, ?_, ?_, ?_, hmant, ?_, ?_⟩
  · rw [htrit_def]
    split_ifs <;> simp
  · rw [htrit_def]
    constructor
    · intro h
      split_ifs at h with hlt
      exact ⟨hlow, hlt⟩
    · rintro ⟨_, hlt⟩
      exact if_pos hlt
  · rw [htrit_def]
    constructor
    · intro h
      split_ifs at h with hlt
      exact ⟨by omega, hhigh⟩
    · rintro ⟨hge, _⟩
      exact if_neg (by omega)
  · rw [htrit_def, hmant, ← hlt2_iff]
    split_ifs with hlt <;> simp [hlt]
  · rw [htrit_def, hmant]
    have hge2_iff : 2 * 3 ^ p ≤ z ↔ (2 : ℚ) ≤ (z : ℚ) / (3 ^ p : ℚ) := by
      rw [le_div_iff₀ h3p_pos_q]
      constructor
      · intro h
        have hq : ((2 * 3 ^ p : ℕ) : ℚ) ≤ (z : ℚ) := by exact_mod_cast h
        push_cast at hq
        exact hq
      · intro hq
        have hq' : ((2 * 3 ^ p : ℕ) : ℚ) ≤ (z : ℚ) := by push_cast; exact hq
        exact_mod_cast hq'
    rw [← hge2_iff]
    by_cases hlt : z < 2 * 3 ^ p
    · rw [if_pos hlt]
      exact ⟨by intro h; omega, by intro h; omega⟩
    · rw [if_neg hlt]
      exact ⟨fun _ => by omega, fun _ => rfl⟩

/-! ### Universal Eight-Date `[1, 32/27)` Mantissa Cover (`W1731` §1 Eq. (1)) -/

/-- **Universal Eight-Halving `[1, 32/27)` Mantissa Cover Theorem:**
For EVERY positive rational $q_0 > 0$, among the eight consecutive halvings
$q_0 / 2^0, q_0 / 2^1, \dots, q_0 / 2^7$, at least one has ternary mantissa in $[1, 32 / 27)$. -/
theorem eight_halving_mantissa_cover {q₀ : ℚ} (hq₀ : 0 < q₀) :
    ∃ i ∈ Finset.range 8,
      1 ≤ ternaryMantissa (q₀ / (2 ^ i : ℚ)) ∧
        ternaryMantissa (q₀ / (2 ^ i : ℚ)) < 32 / 27 := by
  obtain ⟨hw1, hw3, hweq⟩ := ternaryMantissa_spec hq₀
  set w := ternaryMantissa q₀
  set k₀ := ternaryExp q₀
  have hmk : ∀ (i : ℕ) (c : ℤ), i < 8 →
      1 ≤ w / (2 ^ i : ℚ) * (3 : ℚ) ^ c →
      w / (2 ^ i : ℚ) * (3 : ℚ) ^ c < 32 / 27 →
      ∃ j ∈ Finset.range 8,
        1 ≤ ternaryMantissa (q₀ / (2 ^ j : ℚ)) ∧
          ternaryMantissa (q₀ / (2 ^ j : ℚ)) < 32 / 27 := by
    intro i c hi hge1 hlt32
    have hqi_pos : 0 < q₀ / (2 ^ i : ℚ) := div_pos hq₀ (by positivity)
    have hrew : (q₀ / (2 ^ i : ℚ)) * (3 : ℚ) ^ (k₀ + c) = w / (2 ^ i : ℚ) * (3 : ℚ) ^ c := by
      rw [zpow_add₀ (by norm_num), hweq]
      ring
    have hm_eq : ternaryMantissa (q₀ / (2 ^ i : ℚ)) = w / (2 ^ i : ℚ) * (3 : ℚ) ^ c := by
      have hu := (ternaryMantissa_unique hqi_pos (k := k₀ + c)
        (by rw [hrew]; exact hge1) (by rw [hrew]; linarith)).2
      exact hu.trans hrew
    refine ⟨i, Finset.mem_range.mpr hi, ?_, ?_⟩
    · rw [hm_eq]; exact hge1
    · rw [hm_eq]; exact hlt32
  by_cases h1 : w < 32 / 27
  · exact hmk 0 0 (by decide) (by norm_num; linarith) (by norm_num; linarith)
  · by_cases h2 : w < 4 / 3
    · exact hmk 5 3 (by decide) (by norm_num; linarith) (by norm_num; linarith)
    · by_cases h3 : w < 128 / 81
      · exact hmk 2 1 (by decide) (by norm_num; linarith) (by norm_num; linarith)
      · by_cases h4 : w < 16 / 9
        · exact hmk 7 4 (by decide) (by norm_num; linarith) (by norm_num; linarith)
        · by_cases h5 : w < 2
          · exact hmk 4 2 (by decide) (by norm_num; linarith) (by norm_num; linarith)
          · by_cases h6 : w < 64 / 27
            · exact hmk 1 0 (by decide) (by norm_num; linarith) (by norm_num; linarith)
            · by_cases h7 : w < 8 / 3
              · exact hmk 6 3 (by decide) (by norm_num; linarith) (by norm_num; linarith)
              · exact hmk 3 1 (by decide) (by norm_num; linarith) (by norm_num; linarith)

/-- **`W1731` §1 Eq. (1) — Universal Eight-Date Cover for `[t₀, t₀ + 7]` and `[5B, 5B + 7]`:**
For every $B \in \mathbb{N}$ ($A = \mathrm{stepUnit}\; B = 2^{B - 2} > 0$) and every window start
$t_0 \in \mathbb{N}$ (in particular $t_0 = 5 B$), there exists $t \in [t_0, t_0 + 7]$ such that
$$1 \le m\bigl(A \cdot 2^{-t}\bigr) < \frac{32}{27}.$$ -/
theorem w1731_eq1_eight_date_cover_from (B t₀ : ℕ) :
    ∃ t ∈ Finset.Icc t₀ (t₀ + 7),
      1 ≤ ternaryMantissa ((stepUnit B : ℚ) * (2 : ℚ) ^ (-(t : ℤ))) ∧
        ternaryMantissa ((stepUnit B : ℚ) * (2 : ℚ) ^ (-(t : ℤ))) < 32 / 27 := by
  set q₀ : ℚ := (stepUnit B : ℚ) * (2 : ℚ) ^ (-(t₀ : ℤ))
  have hA_pos : (0 : ℚ) < (stepUnit B : ℚ) := by
    unfold stepUnit
    positivity
  have hq₀_pos : 0 < q₀ := mul_pos hA_pos (zpow_pos (by norm_num) _)
  obtain ⟨i, hi, hge1, hlt32⟩ := eight_halving_mantissa_cover hq₀_pos
  have hi_lt : i < 8 := Finset.mem_range.mp hi
  have hrew :
      q₀ / (2 ^ i : ℚ) = (stepUnit B : ℚ) * (2 : ℚ) ^ (-((t₀ + i : ℕ) : ℤ)) := by
    dsimp only [q₀]
    rw [div_eq_mul_inv, ← zpow_natCast (2 : ℚ) i, ← zpow_neg, mul_assoc,
      ← zpow_add₀ (by norm_num)]
    congr 2
    push_cast
    ring
  refine ⟨t₀ + i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
  · rwa [← hrew]
  · rwa [← hrew]

/-- Specialization of `w1731_eq1_eight_date_cover_from` to `W1731` §1's canonical window
$t \in [5 B, 5 B + 7]$. -/
theorem w1731_eq1_eight_date_cover (B : ℕ) :
    ∃ t ∈ Finset.Icc (5 * B) (5 * B + 7),
      1 ≤ ternaryMantissa ((stepUnit B : ℚ) * (2 : ℚ) ^ (-(t : ℤ))) ∧
        ternaryMantissa ((stepUnit B : ℚ) * (2 : ℚ) ^ (-(t : ℤ))) < 32 / 27 :=
  w1731_eq1_eight_date_cover_from B (5 * B)

/-- Canonical `W1731` §1 clock date: the first integer $t \in [5 B, 5 B + 7]$ satisfying
$1 \le m(A \cdot 2^{-t}) < 32 / 27$. -/
noncomputable def w1731Clock (B : ℕ) : ℕ :=
  open Classical in
  Nat.find (show ∃ t : ℕ, 5 * B ≤ t ∧
      1 ≤ ternaryMantissa ((stepUnit B : ℚ) * (2 : ℚ) ^ (-(t : ℤ))) ∧
      ternaryMantissa ((stepUnit B : ℚ) * (2 : ℚ) ^ (-(t : ℤ))) < 32 / 27 by
    obtain ⟨t, ht, h1, h2⟩ := w1731_eq1_eight_date_cover B
    exact ⟨t, (Finset.mem_Icc.mp ht).1, h1, h2⟩)

theorem w1731Clock_spec (B : ℕ) :
    5 * B ≤ w1731Clock B ∧
      w1731Clock B ≤ 5 * B + 7 ∧
      1 ≤ ternaryMantissa ((stepUnit B : ℚ) * (2 : ℚ) ^ (-(w1731Clock B : ℤ))) ∧
      ternaryMantissa ((stepUnit B : ℚ) * (2 : ℚ) ^ (-(w1731Clock B : ℤ))) < 32 / 27 ∧
      ∀ s, 5 * B ≤ s → s < w1731Clock B →
        32 / 27 ≤ ternaryMantissa ((stepUnit B : ℚ) * (2 : ℚ) ^ (-(s : ℤ))) := by
  classical
  have hex : ∃ t : ℕ, 5 * B ≤ t ∧
      1 ≤ ternaryMantissa ((stepUnit B : ℚ) * (2 : ℚ) ^ (-(t : ℤ))) ∧
      ternaryMantissa ((stepUnit B : ℚ) * (2 : ℚ) ^ (-(t : ℤ))) < 32 / 27 := by
    obtain ⟨t, ht, h1, h2⟩ := w1731_eq1_eight_date_cover B
    exact ⟨t, (Finset.mem_Icc.mp ht).1, h1, h2⟩
  have hspec : 5 * B ≤ w1731Clock B ∧
      1 ≤ ternaryMantissa ((stepUnit B : ℚ) * (2 : ℚ) ^ (-(w1731Clock B : ℤ))) ∧
      ternaryMantissa ((stepUnit B : ℚ) * (2 : ℚ) ^ (-(w1731Clock B : ℤ))) < 32 / 27 :=
    Nat.find_spec hex
  obtain ⟨t₁, ht₁, h1₁, h2₁⟩ := w1731_eq1_eight_date_cover B
  have hle_t1 : w1731Clock B ≤ t₁ :=
    Nat.find_min' hex ⟨(Finset.mem_Icc.mp ht₁).1, h1₁, h2₁⟩
  have hle_7 : w1731Clock B ≤ 5 * B + 7 := le_trans hle_t1 (Finset.mem_Icc.mp ht₁).2
  refine ⟨hspec.1, hle_7, hspec.2.1, hspec.2.2, fun s hs5 hslt => ?_⟩
  have hmin := Nat.find_min hex hslt
  have hAs_pos : (0 : ℚ) < (stepUnit B : ℚ) * (2 : ℚ) ^ (-(s : ℤ)) := by
    unfold stepUnit
    positivity
  have hge1 := (ternaryMantissa_spec hAs_pos).1
  by_contra hlt
  exact hmin ⟨hs5, hge1, lt_of_not_ge hlt⟩


/-! ## §3. Pillar 3: Exact Rational Product Identity & Deterministic `(1, 0)` vs `(0, 1)` Forcing -/

/-- Exact rational odd-departure correction product along `Collatz.T₁` (`W1731` §2):
$$P_s(z) = \prod_{i < s,\; T_1^{[i]} z \text{ odd}} \left(1 + \frac{1}{3 \cdot T_1^{[i]} z}\right) \in \mathbb{Q}.$$ -/
def oddProd (z s : ℕ) : ℚ :=
  ∏ i ∈ (Finset.range s).filter (fun i => T₁^[i] z % 2 = 1),
    (1 + 1 / (3 * (T₁^[i] z : ℚ)))

lemma oddProd_zero (z : ℕ) : oddProd z 0 = 1 := by
  simp [oddProd]

lemma oddProd_succ (z s : ℕ) :
    oddProd z (s + 1) =
      oddProd z s * (if T₁^[s] z % 2 = 1 then 1 + 1 / (3 * (T₁^[s] z : ℚ)) else 1) := by
  unfold oddProd
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with hodd
  · rw [Finset.prod_insert (by simp), mul_comm]
  · ring

/-- Monotonicity and unit lower bound on `oddProd`: for all $z \ge 1$ and $s_1 \le s_2$,
$1 \le P_{s_1}(z) \le P_{s_2}(z)$. -/
theorem oddProd_one_le_and_mono {z : ℕ} (hz : 1 ≤ z) :
    (∀ s : ℕ, 1 ≤ oddProd z s ∧ oddProd z s ≤ oddProd z (s + 1)) ∧
      (∀ {s₁ s₂ : ℕ}, s₁ ≤ s₂ → 1 ≤ oddProd z s₁ ∧ oddProd z s₁ ≤ oddProd z s₂) := by
  have hstep : ∀ s : ℕ, 1 ≤ oddProd z s ∧ oddProd z s ≤ oddProd z (s + 1) := by
    intro s
    induction s with
    | zero =>
      rw [oddProd_succ, oddProd_zero]
      split_ifs with h0
      · have hpos : (0 : ℚ) < 1 / (3 * (T₁^[0] z : ℚ)) := by
          have hz0 : 0 < T₁^[0] z := iterate_T₁_pos hz 0
          positivity
        exact ⟨le_rfl, by linarith⟩
      · exact ⟨le_rfl, by linarith⟩
    | succ s ih =>
      have hge1 : 1 ≤ oddProd z (s + 1) := le_trans ih.1 ih.2
      refine ⟨hge1, ?_⟩
      rw [oddProd_succ z (s + 1)]
      split_ifs with hodd
      · have hiter_pos : 0 < T₁^[s + 1] z := iterate_T₁_pos hz (s + 1)
        have hfac : (1 : ℚ) ≤ 1 + 1 / (3 * (T₁^[s + 1] z : ℚ)) := by
          have : (0 : ℚ) < 1 / (3 * (T₁^[s + 1] z : ℚ)) := by positivity
          linarith
        exact le_mul_of_one_le_right (by linarith) hfac
      · linarith
  refine ⟨hstep, fun {s₁ s₂} hle => ⟨(hstep s₁).1, ?_⟩⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ]
    exact le_trans ih (hstep (s₁ + d)).2

/-- **Exact Rational Orbit-Product Identity (`W1731` §2):**
For every $z \ge 1$ and every $s \in \mathbb{N}$:
$$2^s \cdot (T_1^{[s]} z : \mathbb{Q}) = 3^{\mathrm{oddCount}(z, s)} \cdot (z : \mathbb{Q}) \cdot P_s(z).$$ -/
theorem two_pow_mul_iterate_eq_three_pow_mul_oddProd {z : ℕ} (hz : 1 ≤ z) (s : ℕ) :
    (2 ^ s : ℚ) * (T₁^[s] z : ℚ) =
      (3 ^ oddCount z s : ℚ) * (z : ℚ) * oddProd z s := by
  induction s with
  | zero =>
    simp [oddCount, oddProd_zero]
  | succ s ih =>
    rw [Function.iterate_succ_apply', oddCount_succ, oddProd_succ]
    set y := T₁^[s] z
    have hy_pos : 0 < y := iterate_T₁_pos hz s
    have hy_ne : (y : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hy_pos)
    rcases Nat.mod_two_eq_zero_or_one y with hy0 | hy1
    · have hTy : T₁ y = y / 2 := T₁_even hy0
      have h2y : 2 * (y / 2) = y := by omega
      have hcast : 2 * (T₁ y : ℚ) = (y : ℚ) := by
        rw [hTy]
        exact_mod_cast h2y
      have hlhs : (2 ^ (s + 1) : ℚ) * (T₁ y : ℚ) = (2 ^ s : ℚ) * (y : ℚ) := by
        rw [pow_succ]
        calc
          (2 ^ s : ℚ) * 2 * (T₁ y : ℚ) = (2 ^ s : ℚ) * (2 * (T₁ y : ℚ)) := by ring
          _ = (2 ^ s : ℚ) * (y : ℚ) := by rw [hcast]
      rw [hlhs, ih, hy0, add_zero, if_neg (by omega), mul_one]
    · have hTy : T₁ y = (3 * y + 1) / 2 := T₁_odd hy1
      have h2y : 2 * ((3 * y + 1) / 2) = 3 * y + 1 := by omega
      have hcast : 2 * (T₁ y : ℚ) = 3 * (y : ℚ) + 1 := by
        rw [hTy]
        exact_mod_cast h2y
      have hfac : 3 * (y : ℚ) + 1 = 3 * (y : ℚ) * (1 + 1 / (3 * (y : ℚ))) := by
        field_simp [hy_ne]
      have hlhs :
          (2 ^ (s + 1) : ℚ) * (T₁ y : ℚ) =
            3 * ((2 ^ s : ℚ) * (y : ℚ)) * (1 + 1 / (3 * (y : ℚ))) := by
        rw [pow_succ]
        calc
          (2 ^ s : ℚ) * 2 * (T₁ y : ℚ) = (2 ^ s : ℚ) * (2 * (T₁ y : ℚ)) := by ring
          _ = (2 ^ s : ℚ) * (3 * (y : ℚ) * (1 + 1 / (3 * (y : ℚ)))) := by rw [hcast, hfac]
          _ = 3 * ((2 ^ s : ℚ) * (y : ℚ)) * (1 + 1 / (3 * (y : ℚ))) := by ring
      rw [hlhs, ih, hy1, if_pos rfl, pow_succ]
      ring

/-- The two fundamental rational phase-product inequalities of `W1731` §2:
$\frac{17}{8}(\frac{32}{27})^2 < 3$ and $\frac{25}{8}(\frac{32}{27})^2 < \frac{9}{2}$. -/
theorem w1731_phase_product_inequalities :
    ((17 : ℚ) / 8) * ((32 : ℚ) / 27) ^ 2 < 3 ∧
      ((25 : ℚ) / 8) * ((32 : ℚ) / 27) ^ 2 < 9 / 2 := by
  norm_num

private lemma scaled_iterate_eq_phase_product {B z t : ℕ} (hz : 1 ≤ z) :
    let q_t : ℚ := (stepUnit B : ℚ) * (2 : ℚ) ^ (-(t : ℤ))
    let w : ℚ := ternaryMantissa q_t
    let k_t : ℤ := ternaryExp q_t
    (T₁^[t] z : ℚ) * (3 : ℚ) ^ (k_t - (oddCount z t : ℤ)) =
      w * ((z : ℚ) / (stepUnit B : ℚ)) * oddProd z t := by
  intro q_t w k_t
  have hA_pos : (0 : ℚ) < (stepUnit B : ℚ) := by unfold stepUnit; positivity
  have hA_ne : (stepUnit B : ℚ) ≠ 0 := ne_of_gt hA_pos
  have hqt_pos : 0 < q_t := mul_pos hA_pos (zpow_pos (by norm_num) _)
  have hw_eq : w = q_t * (3 : ℚ) ^ k_t := (ternaryMantissa_spec hqt_pos).2.2
  have hid := two_pow_mul_iterate_eq_three_pow_mul_oddProd hz t
  have h2t_ne : (2 ^ t : ℚ) ≠ 0 := by positivity
  have h3c_ne : (3 ^ oddCount z t : ℚ) ≠ 0 := by positivity
  have hTt :
      (T₁^[t] z : ℚ) =
        (2 : ℚ) ^ (-(t : ℤ)) * (3 ^ oddCount z t : ℚ) * (z : ℚ) * oddProd z t := by
    have hinv : (2 : ℚ) ^ (-(t : ℤ)) = 1 / (2 ^ t : ℚ) := by
      rw [zpow_neg, zpow_natCast, one_div]
    rw [hinv]
    field_simp [h2t_ne]
    linarith
  have hzpow :
      (3 ^ oddCount z t : ℚ) * (3 : ℚ) ^ (k_t - (oddCount z t : ℤ)) = (3 : ℚ) ^ k_t := by
    rw [← zpow_natCast (3 : ℚ) (oddCount z t), ← zpow_add₀ (by norm_num)]
    congr 1
    ring
  rw [hTt, hw_eq]
  dsimp only [q_t]
  calc
    (2 : ℚ) ^ (-(t : ℤ)) * (3 ^ oddCount z t : ℚ) * (z : ℚ) * oddProd z t *
        (3 : ℚ) ^ (k_t - (oddCount z t : ℤ))
        = (2 : ℚ) ^ (-(t : ℤ)) * ((3 ^ oddCount z t : ℚ) *
            (3 : ℚ) ^ (k_t - (oddCount z t : ℤ))) * (z : ℚ) * oddProd z t := by ring
    _ = (2 : ℚ) ^ (-(t : ℤ)) * (3 : ℚ) ^ k_t * (z : ℚ) * oddProd z t := by rw [hzpow]
    _ = (stepUnit B : ℚ) * (2 : ℚ) ^ (-(t : ℤ)) * (3 : ℚ) ^ k_t *
          ((z : ℚ) / (stepUnit B : ℚ)) * oddProd z t := by
          field_simp [hA_ne]

private lemma scaled_prev_iterate_eq_phase_product {B z t : ℕ} (hz : 1 ≤ z) (ht : 1 ≤ t) :
    let q_t : ℚ := (stepUnit B : ℚ) * (2 : ℚ) ^ (-(t : ℤ))
    let w : ℚ := ternaryMantissa q_t
    let k_t : ℤ := ternaryExp q_t
    (T₁^[t - 1] z : ℚ) * (3 : ℚ) ^ (k_t - (oddCount z (t - 1) : ℤ) - 1) =
      (2 / 3 : ℚ) * (w * ((z : ℚ) / (stepUnit B : ℚ)) * oddProd z (t - 1)) := by
  intro q_t w k_t
  have hA_pos : (0 : ℚ) < (stepUnit B : ℚ) := by unfold stepUnit; positivity
  have hqt_pos : 0 < q_t := mul_pos hA_pos (zpow_pos (by norm_num) _)
  have hw_eq : w = q_t * (3 : ℚ) ^ k_t := (ternaryMantissa_spec hqt_pos).2.2
  have hprev := scaled_iterate_eq_phase_product (B := B) hz (t := t - 1)
  set q_prev : ℚ := (stepUnit B : ℚ) * (2 : ℚ) ^ (-((t - 1 : ℕ) : ℤ))
  have hq_rel : q_prev = 2 * q_t := by
    dsimp only [q_prev, q_t]
    have hexp : (-((t - 1 : ℕ) : ℤ)) = (-(t : ℤ)) + 1 := by omega
    rw [hexp, zpow_add_one₀ (by norm_num)]
    ring
  have hqprev_pos : 0 < q_prev := mul_pos hA_pos (zpow_pos (by norm_num) _)
  have hw_prev := (ternaryMantissa_spec hqprev_pos).2.2
  have h1 :
      (T₁^[t - 1] z : ℚ) * (3 : ℚ) ^ (ternaryExp q_prev - (oddCount z (t - 1) : ℤ)) =
        (q_prev * (3 : ℚ) ^ ternaryExp q_prev) * ((z : ℚ) / (stepUnit B : ℚ)) *
          oddProd z (t - 1) := by
    dsimp only [q_prev] at hw_prev ⊢
    rw [← hw_prev]
    exact hprev
  -- Multiply by `3 ^ (k_t - ternaryExp q_prev - 1)` so `ternaryExp q_prev` cancels cleanly
  have hmul := congrArg (fun x : ℚ => x * (3 : ℚ) ^ (k_t - ternaryExp q_prev - 1)) h1
  have hlhs :
      (T₁^[t - 1] z : ℚ) * (3 : ℚ) ^ (ternaryExp q_prev - (oddCount z (t - 1) : ℤ)) *
          (3 : ℚ) ^ (k_t - ternaryExp q_prev - 1) =
        (T₁^[t - 1] z : ℚ) * (3 : ℚ) ^ (k_t - (oddCount z (t - 1) : ℤ) - 1) := by
    rw [mul_assoc, ← zpow_add₀ (by norm_num)]
    congr 2
    ring
  have hrhs :
      (q_prev * (3 : ℚ) ^ ternaryExp q_prev) * ((z : ℚ) / (stepUnit B : ℚ)) *
          oddProd z (t - 1) * (3 : ℚ) ^ (k_t - ternaryExp q_prev - 1) =
        (2 / 3 : ℚ) * (w * ((z : ℚ) / (stepUnit B : ℚ)) * oddProd z (t - 1)) := by
    have hz3 :
        (3 : ℚ) ^ ternaryExp q_prev * (3 : ℚ) ^ (k_t - ternaryExp q_prev - 1) =
          (1 / 3 : ℚ) * (3 : ℚ) ^ k_t := by
      rw [← zpow_add₀ (by norm_num), show ternaryExp q_prev + (k_t - ternaryExp q_prev - 1) =
          k_t - 1 by ring, zpow_sub_one₀ (by norm_num)]
      ring
    calc
      (q_prev * (3 : ℚ) ^ ternaryExp q_prev) * ((z : ℚ) / (stepUnit B : ℚ)) *
          oddProd z (t - 1) * (3 : ℚ) ^ (k_t - ternaryExp q_prev - 1)
          = q_prev * ((3 : ℚ) ^ ternaryExp q_prev * (3 : ℚ) ^ (k_t - ternaryExp q_prev - 1)) *
              ((z : ℚ) / (stepUnit B : ℚ)) * oddProd z (t - 1) := by ring
      _ = (2 * q_t) * ((1 / 3 : ℚ) * (3 : ℚ) ^ k_t) *
            ((z : ℚ) / (stepUnit B : ℚ)) * oddProd z (t - 1) := by rw [hz3, hq_rel]
      _ = (2 / 3 : ℚ) * ((q_t * (3 : ℚ) ^ k_t) * ((z : ℚ) / (stepUnit B : ℚ)) *
            oddProd z (t - 1)) := by ring
      _ = (2 / 3 : ℚ) * (w * ((z : ℚ) / (stepUnit B : ℚ)) * oddProd z (t - 1)) := by
            rw [← hw_eq]
  rw [← hlhs, hmul, hrhs]

private lemma armX_armY_ratio_bounds {B j : ℕ} (hB : 5 ≤ B) (hj : j < stepUnit B / 8) :
    1 ≤ armX B j ∧ 1 ≤ armY B j ∧
      (2 : ℚ) ≤ (armX B j : ℚ) / (stepUnit B : ℚ) ∧
      (armX B j : ℚ) / (stepUnit B : ℚ) < 17 / 8 ∧
      (3 : ℚ) ≤ (armY B j : ℚ) / (stepUnit B : ℚ) ∧
      (armY B j : ℚ) / (stepUnit B : ℚ) < 25 / 8 := by
  obtain ⟨hdiv8, hmul8⟩ := stepUnit_div_eight hB
  have hA_ge1 : 1 ≤ stepUnit B := by unfold stepUnit; exact Nat.one_le_two_pow
  have hA_pos : (0 : ℚ) < (stepUnit B : ℚ) := by exact_mod_cast hA_ge1
  have hj_lt_q : (j : ℚ) < (stepUnit B : ℚ) / 8 := by
    have hj_nat : 8 * j < stepUnit B := by omega
    have hj_cast : (8 : ℚ) * (j : ℚ) < (stepUnit B : ℚ) := by exact_mod_cast hj_nat
    linarith
  have hX1 : 1 ≤ armX B j := by unfold armX; omega
  have hY1 : 1 ≤ armY B j := by unfold armY; omega
  have hX_div : (armX B j : ℚ) / (stepUnit B : ℚ) = 2 + (j : ℚ) / (stepUnit B : ℚ) := by
    unfold armX
    push_cast
    field_simp [ne_of_gt hA_pos]
  have hY_div : (armY B j : ℚ) / (stepUnit B : ℚ) = 3 + (j : ℚ) / (stepUnit B : ℚ) := by
    unfold armY
    push_cast
    field_simp [ne_of_gt hA_pos]
  have hj_div_nonneg : (0 : ℚ) ≤ (j : ℚ) / (stepUnit B : ℚ) := by positivity
  have hj_div_lt : (j : ℚ) / (stepUnit B : ℚ) < 1 / 8 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  exact ⟨hX1, hY1, by linarith, by linarith, by linarith, by linarith⟩

/-- **Stepwise Leading-Trit Forcing on Both Arms (`W1731` §2 & §4 `check_input_flip.py`):**
For any $B \ge 5$, $0 \le j < A / 8$, and date $t \ge 1$ with $1 \le m(A \cdot 2^{-t}) < 32 / 27$:
1. $P_{t - 1}(X) < 32 / 27 \implies g(T_1^{[t - 1]} X) = 1$;
2. $P_t(X) < 32 / 27 \implies g(T_1^{[t]} X) = 0$;
3. $P_{t - 1}(Y) < 32 / 27 \implies g(T_1^{[t - 1]} Y) = 0$;
4. $P_t(Y) < 32 / 27 \implies g(T_1^{[t]} Y) = 1$. -/
theorem w1731_stepwise_forced_leading_trits {B j t : ℕ} (hB : 5 ≤ B)
    (hj : j < stepUnit B / 8) (ht : 1 ≤ t)
    (hm1 : 1 ≤ ternaryMantissa ((stepUnit B : ℚ) * (2 : ℚ) ^ (-(t : ℤ))))
    (hm32 : ternaryMantissa ((stepUnit B : ℚ) * (2 : ℚ) ^ (-(t : ℤ))) < 32 / 27) :
    (oddProd (armX B j) (t - 1) < 32 / 27 → leadingTrit (T₁^[t - 1] (armX B j)) = 1) ∧
      (oddProd (armX B j) t < 32 / 27 → leadingTrit (T₁^[t] (armX B j)) = 0) ∧
      (oddProd (armY B j) (t - 1) < 32 / 27 → leadingTrit (T₁^[t - 1] (armY B j)) = 0) ∧
      (oddProd (armY B j) t < 32 / 27 → leadingTrit (T₁^[t] (armY B j)) = 1) := by
  obtain ⟨hX1, hY1, hXr_lo, hXr_hi, hYr_lo, hYr_hi⟩ := armX_armY_ratio_bounds hB hj
  set q_t : ℚ := (stepUnit B : ℚ) * (2 : ℚ) ^ (-(t : ℤ))
  set w : ℚ := ternaryMantissa q_t
  set k_t : ℤ := ternaryExp q_t
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) X at t - 1 -> leadingTrit = 1
    intro hP
    have hP1 : 1 ≤ oddProd (armX B j) (t - 1) := ((oddProd_one_le_and_mono hX1).1 (t - 1)).1
    have hid := scaled_prev_iterate_eq_phase_product (B := B) hX1 ht
    dsimp only [q_t, w, k_t] at hid ⊢
    have hXt1_ge1 : 1 ≤ T₁^[t - 1] (armX B j) := iterate_T₁_pos hX1 (t - 1)
    have hXt1_pos : (0 : ℚ) < (T₁^[t - 1] (armX B j) : ℚ) := by exact_mod_cast hXt1_ge1
    set val := (2 / 3 : ℚ) * (w * ((armX B j : ℚ) / (stepUnit B : ℚ)) * oddProd (armX B j) (t - 1))
    have hval_lo : 4 / 3 ≤ val := by
      dsimp only [val]
      have hwx : 2 ≤ w * ((armX B j : ℚ) / (stepUnit B : ℚ)) := by nlinarith
      nlinarith
    have hval_hi : val < 2 := by
      dsimp only [val]
      have hwx : w * ((armX B j : ℚ) / (stepUnit B : ℚ)) < (32 / 27) * (17 / 8) := by nlinarith
      have hprod : w * ((armX B j : ℚ) / (stepUnit B : ℚ)) * oddProd (armX B j) (t - 1) <
          ((17 : ℚ) / 8) * ((32 : ℚ) / 27) ^ 2 := by nlinarith
      have h3 := w1731_phase_product_inequalities.1
      linarith
    have hmant : ternaryMantissa (T₁^[t - 1] (armX B j) : ℚ) = val := by
      have hu := (ternaryMantissa_unique hXt1_pos (k := k_t - (oddCount (armX B j) (t - 1) : ℤ) - 1)
        (by rw [hid]; linarith) (by rw [hid]; linarith)).2
      exact hu.trans hid
    exact (leadingTrit_and_mantissa_characterization hXt1_ge1).2.2.2.2.2.1.mpr (by linarith)
  · -- (2) X at t -> leadingTrit = 0
    intro hP
    have hP1 : 1 ≤ oddProd (armX B j) t := ((oddProd_one_le_and_mono hX1).1 t).1
    have hid := scaled_iterate_eq_phase_product (B := B) hX1 (t := t)
    dsimp only [q_t, w, k_t] at hid ⊢
    have hXt_ge1 : 1 ≤ T₁^[t] (armX B j) := iterate_T₁_pos hX1 t
    have hXt_pos : (0 : ℚ) < (T₁^[t] (armX B j) : ℚ) := by exact_mod_cast hXt_ge1
    set val := w * ((armX B j : ℚ) / (stepUnit B : ℚ)) * oddProd (armX B j) t
    have hval_lo : 2 ≤ val := by
      dsimp only [val]
      have hwx : 2 ≤ w * ((armX B j : ℚ) / (stepUnit B : ℚ)) := by nlinarith
      nlinarith
    have hval_hi : val < 3 := by
      dsimp only [val]
      have hwx : w * ((armX B j : ℚ) / (stepUnit B : ℚ)) < (32 / 27) * (17 / 8) := by nlinarith
      have hprod : val < ((17 : ℚ) / 8) * ((32 : ℚ) / 27) ^ 2 := by
        dsimp only [val]; nlinarith
      linarith [w1731_phase_product_inequalities.1]
    have hmant : ternaryMantissa (T₁^[t] (armX B j) : ℚ) = val := by
      have hu := (ternaryMantissa_unique hXt_pos (k := k_t - (oddCount (armX B j) t : ℤ))
        (by rw [hid]; linarith) (by rw [hid]; linarith)).2
      exact hu.trans hid
    exact (leadingTrit_and_mantissa_characterization hXt_ge1).2.2.2.2.2.2.mpr (by linarith)
  · -- (3) Y at t - 1 -> leadingTrit = 0
    intro hP
    have hP1 : 1 ≤ oddProd (armY B j) (t - 1) := ((oddProd_one_le_and_mono hY1).1 (t - 1)).1
    have hid := scaled_prev_iterate_eq_phase_product (B := B) hY1 ht
    dsimp only [q_t, w, k_t] at hid ⊢
    have hYt1_ge1 : 1 ≤ T₁^[t - 1] (armY B j) := iterate_T₁_pos hY1 (t - 1)
    have hYt1_pos : (0 : ℚ) < (T₁^[t - 1] (armY B j) : ℚ) := by exact_mod_cast hYt1_ge1
    set val := (2 / 3 : ℚ) * (w * ((armY B j : ℚ) / (stepUnit B : ℚ)) * oddProd (armY B j) (t - 1))
    have hval_lo : 2 ≤ val := by
      dsimp only [val]
      have hwy : 3 ≤ w * ((armY B j : ℚ) / (stepUnit B : ℚ)) := by nlinarith
      nlinarith
    have hval_hi : val < 3 := by
      dsimp only [val]
      have hwy : w * ((armY B j : ℚ) / (stepUnit B : ℚ)) < (32 / 27) * (25 / 8) := by nlinarith
      have hprod : w * ((armY B j : ℚ) / (stepUnit B : ℚ)) * oddProd (armY B j) (t - 1) <
          ((25 : ℚ) / 8) * ((32 : ℚ) / 27) ^ 2 := by nlinarith
      linarith [w1731_phase_product_inequalities.2]
    have hmant : ternaryMantissa (T₁^[t - 1] (armY B j) : ℚ) = val := by
      have hu := (ternaryMantissa_unique hYt1_pos (k := k_t - (oddCount (armY B j) (t - 1) : ℤ) - 1)
        (by rw [hid]; linarith) (by rw [hid]; linarith)).2
      exact hu.trans hid
    exact (leadingTrit_and_mantissa_characterization hYt1_ge1).2.2.2.2.2.2.mpr (by linarith)
  · -- (4) Y at t -> leadingTrit = 1
    intro hP
    have hP1 : 1 ≤ oddProd (armY B j) t := ((oddProd_one_le_and_mono hY1).1 t).1
    have hid0 := scaled_iterate_eq_phase_product (B := B) hY1 (t := t)
    dsimp only [q_t, w, k_t] at hid0 ⊢
    have hid :
        (T₁^[t] (armY B j) : ℚ) * (3 : ℚ) ^ (k_t - (oddCount (armY B j) t : ℤ) - 1) =
          (1 / 3 : ℚ) * (w * ((armY B j : ℚ) / (stepUnit B : ℚ)) * oddProd (armY B j) t) := by
      have hmul := congrArg (fun x : ℚ => x * (1 / 3 : ℚ)) hid0
      have hlhs :
          (T₁^[t] (armY B j) : ℚ) * (3 : ℚ) ^ (k_t - (oddCount (armY B j) t : ℤ)) * (1 / 3 : ℚ) =
            (T₁^[t] (armY B j) : ℚ) * (3 : ℚ) ^ (k_t - (oddCount (armY B j) t : ℤ) - 1) := by
        rw [mul_assoc, zpow_sub_one₀ (by norm_num)]
        ring
      rw [← hlhs, hmul]
      ring
    have hYt_ge1 : 1 ≤ T₁^[t] (armY B j) := iterate_T₁_pos hY1 t
    have hYt_pos : (0 : ℚ) < (T₁^[t] (armY B j) : ℚ) := by exact_mod_cast hYt_ge1
    set val := (1 / 3 : ℚ) * (w * ((armY B j : ℚ) / (stepUnit B : ℚ)) * oddProd (armY B j) t)
    have hval_lo : 1 ≤ val := by
      dsimp only [val]
      have hwy : 3 ≤ w * ((armY B j : ℚ) / (stepUnit B : ℚ)) := by nlinarith
      nlinarith
    have hval_hi : val < 3 / 2 := by
      dsimp only [val]
      have hwy : w * ((armY B j : ℚ) / (stepUnit B : ℚ)) < (32 / 27) * (25 / 8) := by nlinarith
      have hprod : w * ((armY B j : ℚ) / (stepUnit B : ℚ)) * oddProd (armY B j) t <
          ((25 : ℚ) / 8) * ((32 : ℚ) / 27) ^ 2 := by nlinarith
      linarith [w1731_phase_product_inequalities.2]
    have hmant : ternaryMantissa (T₁^[t] (armY B j) : ℚ) = val := by
      have hu := (ternaryMantissa_unique hYt_pos (k := k_t - (oddCount (armY B j) t : ℤ) - 1)
        (by rw [hid]; linarith) (by rw [hid]; linarith)).2
      exact hu.trans hid
    exact (leadingTrit_and_mantissa_characterization hYt_ge1).2.2.2.2.2.1.mpr (by linarith)

/-- **`W1731` §2 Eq. (4) — Deterministic `(1, 0)` vs `(0, 1)` Consecutive Leading-Trit Forcing:**
Whenever $B \ge 5$, $0 \le j < A / 8$, and $t \ge 1$ satisfies $1 \le m(A \cdot 2^{-t}) < 32 / 27$:
- $P_t(X(B, j)) < 32 / 27 \implies \bigl(g(T_1^{[t - 1]} X), g(T_1^{[t]} X)\bigr) = (1, 0)$;
- $P_t(Y(B, j)) < 32 / 27 \implies \bigl(g(T_1^{[t - 1]} Y), g(T_1^{[t]} Y)\bigr) = (0, 1)$. -/
theorem w1731_eq4_forced_digit_pairs {B j t : ℕ} (hB : 5 ≤ B)
    (hj : j < stepUnit B / 8) (ht : 1 ≤ t)
    (hm1 : 1 ≤ ternaryMantissa ((stepUnit B : ℚ) * (2 : ℚ) ^ (-(t : ℤ))))
    (hm32 : ternaryMantissa ((stepUnit B : ℚ) * (2 : ℚ) ^ (-(t : ℤ))) < 32 / 27) :
    (oddProd (armX B j) t < 32 / 27 →
      (leadingTrit (T₁^[t - 1] (armX B j)), leadingTrit (T₁^[t] (armX B j))) = (1, 0)) ∧
    (oddProd (armY B j) t < 32 / 27 →
      (leadingTrit (T₁^[t - 1] (armY B j)), leadingTrit (T₁^[t] (armY B j))) = (0, 1)) := by
  obtain ⟨hX1, hY1, _, _, _, _⟩ := armX_armY_ratio_bounds hB hj
  obtain ⟨hX_prev, hX_now, hY_prev, hY_now⟩ :=
    w1731_stepwise_forced_leading_trits hB hj ht hm1 hm32
  have hX_mono : oddProd (armX B j) (t - 1) ≤ oddProd (armX B j) t :=
    ((oddProd_one_le_and_mono hX1).2 (by omega : t - 1 ≤ t)).2
  have hY_mono : oddProd (armY B j) (t - 1) ≤ oddProd (armY B j) t :=
    ((oddProd_one_le_and_mono hY1).2 (by omega : t - 1 ≤ t)).2
  refine ⟨fun hPt => ?_, fun hPt => ?_⟩
  · exact Prod.ext (hX_prev (lt_of_le_of_lt hX_mono hPt)) (hX_now hPt)
  · exact Prod.ext (hY_prev (lt_of_le_of_lt hY_mono hPt)) (hY_now hPt)

/-- Concrete `T₁`-orbit unboundedness predicate (`Escapes`). -/
def OrbitEscapes (z : ℕ) : Prop :=
  ∀ M : ℕ, ∃ s : ℕ, M < T₁^[s] z

/-- **Contrapositive Single-Arm Non-Escape / Boundedness Criterion (`W1731` §2 & `N2630`):**
Under any escape product bound `∀ z, Escapes z → ∀ s, P_s(z) < 32 / 27` (such as `N2630`),
observing a single contradicted leading ternary digit on arm $X$ ($g(T_1^{[t]} X) = 1$ or
$g(T_1^{[t - 1]} X) = 0$) immediately refutes `Escapes (armX B j)`, and observing a single
contradicted digit on arm $Y$ ($g(T_1^{[t]} Y) = 0$ or $g(T_1^{[t - 1]} Y) = 1$) immediately
refutes `Escapes (armY B j)`. -/
theorem single_arm_non_escape_of_wrong_trit {Escapes : ℕ → Prop}
    (hProdBound : ∀ z : ℕ, Escapes z → ∀ s : ℕ, oddProd z s < 32 / 27)
    {B j t : ℕ} (hB : 5 ≤ B) (hj : j < stepUnit B / 8) (ht : 1 ≤ t)
    (hm1 : 1 ≤ ternaryMantissa ((stepUnit B : ℚ) * (2 : ℚ) ^ (-(t : ℤ))))
    (hm32 : ternaryMantissa ((stepUnit B : ℚ) * (2 : ℚ) ^ (-(t : ℤ))) < 32 / 27) :
    ((leadingTrit (T₁^[t] (armX B j)) = 1 ∨ leadingTrit (T₁^[t - 1] (armX B j)) = 0) →
      ¬ Escapes (armX B j)) ∧
    ((leadingTrit (T₁^[t] (armY B j)) = 0 ∨ leadingTrit (T₁^[t - 1] (armY B j)) = 1) →
      ¬ Escapes (armY B j)) := by
  obtain ⟨hX_force, hY_force⟩ := w1731_eq4_forced_digit_pairs hB hj ht hm1 hm32
  refine ⟨fun hwrong hesc => ?_, fun hwrong hesc => ?_⟩
  · have hpair := hX_force (hProdBound (armX B j) hesc t)
    simp only [Prod.mk.injEq] at hpair
    rcases hwrong with hnow | hprev <;> omega
  · have hpair := hY_force (hProdBound (armY B j) hesc t)
    simp only [Prod.mk.injEq] at hpair
    rcases hwrong with hnow | hprev <;> omega

/-- Canonical instantiation of `single_arm_non_escape_of_wrong_trit` at `t = w1731Clock B` and
`Escapes = OrbitEscapes`. -/
theorem single_arm_bounded_at_w1731Clock
    (hN2630 : ∀ z : ℕ, OrbitEscapes z → ∀ s : ℕ, oddProd z s < 32 / 27)
    {B j : ℕ} (hB : 5 ≤ B) (hj : j < stepUnit B / 8) :
    let t := w1731Clock B
    ((leadingTrit (T₁^[t] (armX B j)) = 1 ∨ leadingTrit (T₁^[t - 1] (armX B j)) = 0) →
      ¬ OrbitEscapes (armX B j)) ∧
    ((leadingTrit (T₁^[t] (armY B j)) = 0 ∨ leadingTrit (T₁^[t - 1] (armY B j)) = 1) →
      ¬ OrbitEscapes (armY B j)) := by
  intro t
  obtain ⟨ht_lo, _, hm1, hm32, _⟩ := w1731Clock_spec B
  exact single_arm_non_escape_of_wrong_trit hN2630 hB hj (by omega) hm1 hm32


/-! ## §4. Pillar 4: Signed Trit Difference = TV Distance Duality & `decide +kernel` Replay -/

/-- Total variation distance on a finite support $S$:
$\lVert \mu - \nu \rVert_{\mathrm{TV}, S} = \frac{1}{2} \sum_{z \in S} |\mu(z) - \nu(z)|$. -/
noncomputable def tvDist {α : Type*} (S : Finset α) (μ ν : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ z ∈ S, |μ z - ν z|

/-- Signed expectation difference $\mathbb{E}_{\mu_Y}[g] - \mathbb{E}_{\mu_X}[g] =
\sum_{z \in S} g(z) (\mu_Y(z) - \mu_X(z))$. -/
noncomputable def signedTritDiff {α : Type*} (S : Finset α) (g μX μY : α → ℝ) : ℝ :=
  ∑ z ∈ S, g z * (μY z - μX z)

/-- **Variational Event Characterization of Total Variation Distance:**
Whenever $\sum_{z \in S} \mu_X(z) = \sum_{z \in S} \mu_Y(z)$:
1. For every event $E \subseteq S$,
   $\bigl|\sum_{z \in E} \mu_Y(z) - \sum_{z \in E} \mu_X(z)\bigr| \le \mathrm{tvDist}\; S\; \mu_X\; \mu_Y$;
2. Equality is attained at $E_+ = \{z \in S : \mu_X(z) \le \mu_Y(z)\}$:
   $\sum_{z \in E_+} \mu_Y(z) - \sum_{z \in E_+} \mu_X(z) = \mathrm{tvDist}\; S\; \mu_X\; \mu_Y$. -/
theorem tvDist_variational_characterization {α : Type*} [DecidableEq α]
    (S : Finset α) (μX μY : α → ℝ)
    (hsum : (∑ z ∈ S, μX z) = ∑ z ∈ S, μY z) :
    (∀ E ⊆ S, |(∑ z ∈ E, μY z) - (∑ z ∈ E, μX z)| ≤ tvDist S μX μY) ∧
      let Eplus := S.filter (fun z => μX z ≤ μY z)
      (∑ z ∈ Eplus, μY z) - (∑ z ∈ Eplus, μX z) = tvDist S μX μY := by
  have hzero : (∑ z ∈ S, (μY z - μX z)) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, sub_self]
  have habs_symm : (∑ z ∈ S, |μX z - μY z|) = ∑ z ∈ S, |μY z - μX z| := by
    refine Finset.sum_congr rfl fun z _ => abs_sub_comm (μX z) (μY z)
  refine ⟨fun E hES => ?_, ?_⟩
  · have hsplit :
        (∑ z ∈ S, (μY z - μX z)) =
          (∑ z ∈ E, (μY z - μX z)) + (∑ z ∈ S \ E, (μY z - μX z)) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hES]
    have hsplit_abs :
        (∑ z ∈ S, |μY z - μX z|) =
          (∑ z ∈ E, |μY z - μX z|) + (∑ z ∈ S \ E, |μY z - μX z|) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hES]
    have hE_le : |(∑ z ∈ E, (μY z - μX z))| ≤ ∑ z ∈ E, |μY z - μX z| :=
      Finset.abs_sum_le_sum_abs _ _
    have hEc_le : |(∑ z ∈ S \ E, (μY z - μX z))| ≤ ∑ z ∈ S \ E, |μY z - μX z| :=
      Finset.abs_sum_le_sum_abs _ _
    have heq_neg : (∑ z ∈ S \ E, (μY z - μX z)) = -(∑ z ∈ E, (μY z - μX z)) := by linarith
    have habs_eq : |(∑ z ∈ S \ E, (μY z - μX z))| = |(∑ z ∈ E, (μY z - μX z))| := by
      rw [heq_neg, abs_neg]
    have hdiff : (∑ z ∈ E, μY z) - (∑ z ∈ E, μX z) = ∑ z ∈ E, (μY z - μX z) :=
      (Finset.sum_sub_distrib _ _).symm
    unfold tvDist
    rw [habs_symm, hdiff]
    linarith
  · intro Eplus
    set Eminus := S.filter (fun z => ¬ (μX z ≤ μY z))
    have hpart :
        (∑ z ∈ S, (μY z - μX z)) =
          (∑ z ∈ Eplus, (μY z - μX z)) + (∑ z ∈ Eminus, (μY z - μX z)) := by
      dsimp only [Eplus, Eminus]
      exact (Finset.sum_filter_add_sum_filter_not S (fun z => μX z ≤ μY z) _).symm
    have hpart_abs :
        (∑ z ∈ S, |μY z - μX z|) =
          (∑ z ∈ Eplus, |μY z - μX z|) + (∑ z ∈ Eminus, |μY z - μX z|) := by
      dsimp only [Eplus, Eminus]
      exact (Finset.sum_filter_add_sum_filter_not S (fun z => μX z ≤ μY z) _).symm
    have hpos_abs :
        (∑ z ∈ Eplus, |μY z - μX z|) = ∑ z ∈ Eplus, (μY z - μX z) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      have hle : μX z ≤ μY z := (Finset.mem_filter.mp hz).2
      exact abs_of_nonneg (by linarith)
    have hneg_abs :
        (∑ z ∈ Eminus, |μY z - μX z|) = -(∑ z ∈ Eminus, (μY z - μX z)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z hz => ?_
      have hgt : ¬ (μX z ≤ μY z) := (Finset.mem_filter.mp hz).2
      rw [abs_of_neg (by linarith)]
    have hdiff : (∑ z ∈ Eplus, μY z) - (∑ z ∈ Eplus, μX z) = ∑ z ∈ Eplus, (μY z - μX z) :=
      (Finset.sum_sub_distrib _ _).symm
    unfold tvDist
    rw [habs_symm, hdiff]
    linarith

/-- Any $[0, 1]$-valued test function $g$ satisfies $|\mathbb{E}_{\mu_Y}[g] - \mathbb{E}_{\mu_X}[g]| \le
\lVert \mu_X - \mu_Y \rVert_{\mathrm{TV}}$ whenever $\sum_S \mu_X = \sum_S \mu_Y$. -/
theorem abs_signedTritDiff_le_tvDist {α : Type*} (S : Finset α) (g μX μY : α → ℝ)
    (hg : ∀ z ∈ S, 0 ≤ g z ∧ g z ≤ 1)
    (hsum : (∑ z ∈ S, μX z) = ∑ z ∈ S, μY z) :
    |signedTritDiff S g μX μY| ≤ tvDist S μX μY := by
  have hcenter :
      signedTritDiff S g μX μY = ∑ z ∈ S, (g z - 1 / 2) * (μY z - μX z) := by
    have h1 :
        (∑ z ∈ S, (g z - 1 / 2) * (μY z - μX z)) =
          (∑ z ∈ S, g z * (μY z - μX z)) - (1 / 2 : ℝ) * (∑ z ∈ S, (μY z - μX z)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => by ring
    rw [h1, Finset.sum_sub_distrib, hsum, sub_self, mul_zero, sub_zero]
    rfl
  rw [hcenter]
  have htri :
      |∑ z ∈ S, (g z - 1 / 2) * (μY z - μX z)| ≤
        ∑ z ∈ S, |(g z - 1 / 2) * (μY z - μX z)| :=
    Finset.abs_sum_le_sum_abs _ _
  have hterm :
      (∑ z ∈ S, |(g z - 1 / 2) * (μY z - μX z)|) ≤
        ∑ z ∈ S, (1 / 2 : ℝ) * |μX z - μY z| := by
    refine Finset.sum_le_sum fun z hz => ?_
    rw [abs_mul, abs_sub_comm (μY z) (μX z)]
    have hgz := hg z hz
    have hhalf : |g z - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact mul_le_mul_of_nonneg_right hhalf (abs_nonneg _)
  unfold tvDist
  rw [Finset.mul_sum]
  exact le_trans htri hterm

/-- **`W1731` §3 Simultaneous TV & Signed Leading-Trit Attainment Theorem (Eqs. (2) & (5)):**
Suppose $\mu_X, \mu_Y$ are finite probability distributions on $S$, $g : \alpha \to [0, 1]$,
$\pi$ is a shared component of mass $\sum_{z \in S} \pi(z) = 1 - r$, and non-negative remainders
$\rho_X, \rho_Y \ge 0$ satisfy:
- $\sum_{z \in S} |\mu_X(z) - (\pi(z) + \rho_X(z))| \le \eta$ and
  $\sum_{z \in S} |\mu_Y(z) - (\pi(z) + \rho_Y(z))| \le \eta$;
- $\sum_{z \in S} g(z) \rho_X(z) \le \eta'$ ($\rho_X$ carried by $\{g = 0\}$ up to $\eta'$) and
  $\sum_{z \in S} (1 - g(z)) \rho_Y(z) \le \eta'$ ($\rho_Y$ carried by $\{g = 1\}$ up to $\eta'$).
Then the single leading-trit observable $g$ simultaneously achieves the remainder mass $r$
and the full total variation distance:
$$|D - r| \le 2\eta + 2\eta' \quad \text{and} \quad |\lVert \mu_X - \mu_Y \rVert_{\mathrm{TV}} - r| \le 2\eta + 2\eta'.$$ -/
theorem w1731_tv_and_signed_trit_attainment {α : Type*} (S : Finset α)
    (g μX μY π ρX ρY : α → ℝ) {r η η' : ℝ}
    (hg : ∀ z ∈ S, 0 ≤ g z ∧ g z ≤ 1)
    (hμX : (∑ z ∈ S, μX z) = 1) (hμY : (∑ z ∈ S, μY z) = 1)
    (hπ : (∑ z ∈ S, π z) = 1 - r)
    (hρX_nn : ∀ z ∈ S, 0 ≤ ρX z) (hρY_nn : ∀ z ∈ S, 0 ≤ ρY z)
    (hη_nn : 0 ≤ η) (hη'_nn : 0 ≤ η')
    (herrX : (∑ z ∈ S, |μX z - (π z + ρX z)|) ≤ η)
    (herrY : (∑ z ∈ S, |μY z - (π z + ρY z)|) ≤ η)
    (hdigX : (∑ z ∈ S, g z * ρX z) ≤ η')
    (hdigY : (∑ z ∈ S, (1 - g z) * ρY z) ≤ η') :
    tvDist S μX μY ≤ r + 2 * η ∧
      r - 2 * η - 2 * η' ≤ signedTritDiff S g μX μY ∧
      |signedTritDiff S g μX μY - r| ≤ 2 * η + 2 * η' ∧
      |tvDist S μX μY - r| ≤ 2 * η + 2 * η' := by
  let _ := hη_nn
  set εX : α → ℝ := fun z => μX z - (π z + ρX z)
  set εY : α → ℝ := fun z => μY z - (π z + ρY z)
  -- Sum of remainders `∑ ρX ≤ r + η` and `∑ ρY ≤ r + η`
  have hsum_ρX_eps : (∑ z ∈ S, ρX z) + (∑ z ∈ S, εX z) = r := by
    have h : (∑ z ∈ S, (π z + ρX z + εX z)) = ∑ z ∈ S, μX z :=
      Finset.sum_congr rfl fun z _ => by dsimp only [εX]; ring
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hπ, hμX] at h
    linarith
  have hsum_ρY_eps : (∑ z ∈ S, ρY z) + (∑ z ∈ S, εY z) = r := by
    have h : (∑ z ∈ S, (π z + ρY z + εY z)) = ∑ z ∈ S, μY z :=
      Finset.sum_congr rfl fun z _ => by dsimp only [εY]; ring
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hπ, hμY] at h
    linarith
  have habs_εX : |∑ z ∈ S, εX z| ≤ η :=
    le_trans (Finset.abs_sum_le_sum_abs _ _) herrX
  have habs_εY : |∑ z ∈ S, εY z| ≤ η :=
    le_trans (Finset.abs_sum_le_sum_abs _ _) herrY
  have hρX_le : (∑ z ∈ S, ρX z) ≤ r + η := by
    have := (abs_le.mp habs_εX).1
    linarith
  have hρY_le : (∑ z ∈ S, ρY z) ≤ r + η := by
    have := (abs_le.mp habs_εY).1
    linarith
  -- (1) Upper bound on TV from common part `π`
  have htv_upper : tvDist S μX μY ≤ r + 2 * η := by
    have hpt :
        (∑ z ∈ S, |μX z - μY z|) ≤
          ∑ z ∈ S, (ρX z + ρY z + |εX z| + |εY z|) := by
      refine Finset.sum_le_sum fun z hz => ?_
      have hrew : μX z - μY z = (ρX z - ρY z) + (εX z - εY z) := by
        dsimp only [εX, εY]; ring
      have h1 : |μX z - μY z| ≤ |ρX z - ρY z| + |εX z - εY z| := by
        rw [hrew]; exact abs_add_le _ _
      have h2 : |ρX z - ρY z| ≤ ρX z + ρY z := by
        have hx := hρX_nn z hz
        have hy := hρY_nn z hz
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have h3 : |εX z - εY z| ≤ |εX z| + |εY z| := abs_sub _ _
      linarith
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hpt
    unfold tvDist
    dsimp only [εX, εY] at hpt
    linarith
  -- (2) Lower bound on `signedTritDiff` via cancellation of `∑ g * π`
  have hgεX_le : (∑ z ∈ S, g z * εX z) ≤ η := by
    refine le_trans (le_abs_self _) (le_trans (Finset.abs_sum_le_sum_abs _ _) ?_)
    refine le_trans (Finset.sum_le_sum fun z hz => ?_) herrX
    rw [abs_mul]
    have hgz := hg z hz
    rw [abs_of_nonneg hgz.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hgz.2
  have h1mgεY_le : (∑ z ∈ S, (1 - g z) * εY z) ≤ η := by
    refine le_trans (le_abs_self _) (le_trans (Finset.abs_sum_le_sum_abs _ _) ?_)
    refine le_trans (Finset.sum_le_sum fun z hz => ?_) herrY
    rw [abs_mul]
    have hgz := hg z hz
    rw [abs_of_nonneg (by linarith)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  have hsigned_decomp :
      signedTritDiff S g μX μY =
        ((∑ z ∈ S, ρY z) + (∑ z ∈ S, εY z)) -
          (∑ z ∈ S, (1 - g z) * ρY z) -
          (∑ z ∈ S, (1 - g z) * εY z) -
          (∑ z ∈ S, g z * ρX z) -
          (∑ z ∈ S, g z * εX z) := by
    unfold signedTritDiff
    have hpt :
        (∑ z ∈ S, g z * (μY z - μX z)) =
          ∑ z ∈ S, (ρY z + εY z - (1 - g z) * ρY z - (1 - g z) * εY z -
            g z * ρX z - g z * εX z) := by
      refine Finset.sum_congr rfl fun z _ => by dsimp only [εX, εY]; ring
    rw [hpt, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hdiff_lower : r - 2 * η - 2 * η' ≤ signedTritDiff S g μX μY := by
    rw [hsigned_decomp, hsum_ρY_eps]
    linarith
  -- (3) & (4) Combine with `|signedTritDiff| ≤ tvDist`
  have hle_tv : signedTritDiff S g μX μY ≤ tvDist S μX μY :=
    le_trans (le_abs_self _) (abs_signedTritDiff_le_tvDist S g μX μY hg (by linarith))
  refine ⟨htv_upper, hdiff_lower, ?_, ?_⟩
  · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Date-$(t - 1)$ sign-flipped corollary (`W1731` §3 Eqs. (2) & (5)): when the remainders at
$t - 1$ swap leading ternary digits ($\rho_X$ on $\{g = 1\}$, $\rho_Y$ on $\{g = 0\}$),
$-D_{t - 1}$ and $V_{t - 1}$ both lie within $2\eta + 2\eta'$ of $r$. -/
theorem w1731_tv_and_neg_signed_trit_prev_date {α : Type*} (S : Finset α)
    (g μX μY π ρX ρY : α → ℝ) {r η η' : ℝ}
    (hg : ∀ z ∈ S, 0 ≤ g z ∧ g z ≤ 1)
    (hμX : (∑ z ∈ S, μX z) = 1) (hμY : (∑ z ∈ S, μY z) = 1)
    (hπ : (∑ z ∈ S, π z) = 1 - r)
    (hρX_nn : ∀ z ∈ S, 0 ≤ ρX z) (hρY_nn : ∀ z ∈ S, 0 ≤ ρY z)
    (hη_nn : 0 ≤ η) (hη'_nn : 0 ≤ η')
    (herrX : (∑ z ∈ S, |μX z - (π z + ρX z)|) ≤ η)
    (herrY : (∑ z ∈ S, |μY z - (π z + ρY z)|) ≤ η)
    (hdigX_prev : (∑ z ∈ S, (1 - g z) * ρX z) ≤ η')
    (hdigY_prev : (∑ z ∈ S, g z * ρY z) ≤ η') :
    |(-signedTritDiff S g μX μY) - r| ≤ 2 * η + 2 * η' ∧
      |tvDist S μX μY - r| ≤ 2 * η + 2 * η' := by
  -- Apply `w1731_tv_and_signed_trit_attainment` with `μX` and `μY` swapped!
  have hswap := w1731_tv_and_signed_trit_attainment S g μY μX π ρY ρX
    hg hμY hμX hπ hρY_nn hρX_nn hη_nn hη'_nn herrY herrX hdigY_prev hdigX_prev
  have hneg : signedTritDiff S g μY μX = -signedTritDiff S g μX μY := by
    unfold signedTritDiff
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ => by ring
  have htv_symm : tvDist S μY μX = tvDist S μX μY := by
    unfold tvDist
    congr 1
    refine Finset.sum_congr rfl fun z _ => abs_sub_comm (μY z) (μX z)
  rw [hneg] at hswap
  rw [htv_symm] at hswap
  exact ⟨hswap.2.2.1, hswap.2.2.2⟩

/-- Exact finite-sample identity linking `∑_j (g(T₁^[s] Y) - g(T₁^[s] X))` to both
`#{j : g(T₁^[s] Y) = 1} - #{j : g(T₁^[s] X) = 1}` (`W1731` Eq. (3)) and
`#{j : (g(X_s), g(Y_s)) = (0, 1)} - #{j : (g(X_s), g(Y_s)) = (1, 0)}` (`check_input_flip.py`). -/
theorem empirical_signed_trit_sum_eq_counts (B s M : ℕ) (hB : 5 ≤ B) :
    let SY := (Finset.range M).filter (fun j => leadingTrit (T₁^[s] (armY B j)) = 1)
    let SX := (Finset.range M).filter (fun j => leadingTrit (T₁^[s] (armX B j)) = 1)
    let S01 := (Finset.range M).filter (fun j =>
      leadingTrit (T₁^[s] (armX B j)) = 0 ∧ leadingTrit (T₁^[s] (armY B j)) = 1)
    let S10 := (Finset.range M).filter (fun j =>
      leadingTrit (T₁^[s] (armX B j)) = 1 ∧ leadingTrit (T₁^[s] (armY B j)) = 0)
    (∑ j ∈ Finset.range M,
        ((leadingTrit (T₁^[s] (armY B j)) : ℤ) - (leadingTrit (T₁^[s] (armX B j)) : ℤ))) =
      (SY.card : ℤ) - (SX.card : ℤ) ∧
    (SY.card : ℤ) - (SX.card : ℤ) = (S01.card : ℤ) - (S10.card : ℤ) := by
  let _ := hB
  intro SY SX S01 S10
  have h01_X : ∀ j, leadingTrit (T₁^[s] (armX B j)) = 1 ∨ leadingTrit (T₁^[s] (armX B j)) = 0 := by
    intro j
    have hX_pos : 1 ≤ armX B j := by
      unfold armX stepUnit
      have : 1 ≤ 2 ^ (B - 2) := Nat.one_le_two_pow
      omega
    exact (leadingTrit_and_mantissa_characterization (iterate_T₁_pos hX_pos s)).2.1
  have h01_Y : ∀ j, leadingTrit (T₁^[s] (armY B j)) = 1 ∨ leadingTrit (T₁^[s] (armY B j)) = 0 := by
    intro j
    have hY_pos : 1 ≤ armY B j := by
      unfold armY stepUnit
      have : 1 ≤ 2 ^ (B - 2) := Nat.one_le_two_pow
      omega
    exact (leadingTrit_and_mantissa_characterization (iterate_T₁_pos hY_pos s)).2.1
  have hsumY :
      (∑ j ∈ Finset.range M, (leadingTrit (T₁^[s] (armY B j)) : ℤ)) = (SY.card : ℤ) := by
    dsimp only [SY]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases h01_Y j with hy | hy <;> simp [hy]
  have hsumX :
      (∑ j ∈ Finset.range M, (leadingTrit (T₁^[s] (armX B j)) : ℤ)) = (SX.card : ℤ) := by
    dsimp only [SX]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases h01_X j with hx | hx <;> simp [hx]
  have hfirst :
      (∑ j ∈ Finset.range M,
        ((leadingTrit (T₁^[s] (armY B j)) : ℤ) - (leadingTrit (T₁^[s] (armX B j)) : ℤ))) =
      (SY.card : ℤ) - (SX.card : ℤ) := by
    rw [Finset.sum_sub_distrib, hsumY, hsumX]
  refine ⟨hfirst, ?_⟩
  rw [← hfirst]
  dsimp only [S01, S10]
  rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases h01_X j with hx | hx <;> rcases h01_Y j with hy | hy <;> simp [hx, hy]

/-- **`W1731` §1 Eq. (3) — Asymptotic Escape-Exclusion Principle:**
If the signed digit-difference sequence $D_B \to e$ (`Filter.Tendsto D Filter.atTop (nhds e)`)
with $e \ge 0$, and $D_B \le 0$ along any cofinal subsequence ($\liminf_{B \to \infty} D_B \le 0$),
then the escape density vanishes identically ($e = 0$). -/
theorem w1731_eq3_liminf_le_zero_excludes_escape {D : ℕ → ℝ} {e : ℝ}
    (he_nonneg : 0 ≤ e)
    (htend : Filter.Tendsto D Filter.atTop (nhds e))
    (hliminf : ∀ ε > (0 : ℝ), ∀ N : ℕ, ∃ B ≥ N, D B < ε) :
    e = 0 := by
  by_contra hne
  have he_pos : 0 < e := lt_of_le_of_ne he_nonneg (Ne.symm hne)
  have hev : ∀ᶠ B in Filter.atTop, e / 2 < D B :=
    htend.eventually (lt_mem_nhds (by linarith : e / 2 < e))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  obtain ⟨B, hBN, hDB⟩ := hliminf (e / 2) (by linarith) N
  have hgt := hN B hBN
  linarith

/-! ### Verified In-Kernel `decide +kernel` Replay of `check_input_flip.py` (`W1731` §4) -/

/-- The ordered 8-phase table of `W1731` §1 (`check_input_flip.py` lines 208–211). -/
def w1731EightPhases : List ℚ :=
  [1, 32 / 27, 4 / 3, 128 / 81, 16 / 9, 2, 64 / 27, 8 / 3]

/-- **In-Kernel Certificate 1 — Eight-Phase Table, Ordering, & Max Consecutive Ratio `32 / 27`:** -/
theorem cert_eight_phases_ordered_and_max_ratio :
    w1731EightPhases.length = 8 ∧
      List.Pairwise (· < ·) w1731EightPhases ∧
      ((32 : ℚ) / 27) / 1 = 32 / 27 ∧
      ((4 : ℚ) / 3) / (32 / 27) = 9 / 8 ∧ ((9 : ℚ) / 8 < 32 / 27) ∧
      ((128 : ℚ) / 81) / (4 / 3) = 32 / 27 ∧
      ((16 : ℚ) / 9) / (128 / 81) = 9 / 8 ∧
      (2 : ℚ) / (16 / 9) = 9 / 8 ∧
      ((64 : ℚ) / 27) / 2 = 32 / 27 ∧
      ((8 : ℚ) / 3) / (64 / 27) = 9 / 8 ∧
      (3 : ℚ) / (8 / 3) = 9 / 8 ∧
      ((17 : ℚ) / 8) * ((32 : ℚ) / 27) ^ 2 < 3 ∧
      ((25 : ℚ) / 8) * ((32 : ℚ) / 27) ^ 2 < 9 / 2 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  norm_num

/-- Structural ceiling power of `3` (`≥ den`) matching `check_input_flip.py`'s `clock(b)`. -/
def findThreeCeil (den : ℕ) : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel + 1, p => if p < den then findThreeCeil den fuel (3 * p) else p

/-- Eight-step phase scanner matching `check_input_flip.py`'s `clock(b)`. -/
def clockScan (b : ℕ) : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _, _ => none
  | rem + 1, i, den, p =>
    if 27 * p < 32 * den then some (5 * b + i)
    else
      let den' := 2 * den
      let p' := if p < den' then 3 * p else p
      clockScan b rem (i + 1) den' p'

/-- Pure-integer computable `clock(b)` from `check_input_flip.py` (`fuel = 3 * b + 4`). -/
def clockFast (b : ℕ) : Option ℕ :=
  let den0 := 2 ^ (4 * b + 2)
  let p0 := findThreeCeil den0 (3 * b + 4) 1
  clockScan b 8 0 den0 p0

private lemma findThreeCeil_spec (den : ℕ) :
    ∀ (fuel e p : ℕ), p = 3 ^ e → p < 3 * den → den ≤ p * 3 ^ fuel →
      ∃ k : ℕ, findThreeCeil den fuel p = 3 ^ k ∧
        den ≤ findThreeCeil den fuel p ∧
        findThreeCeil den fuel p < 3 * den := by
  intro fuel
  induction fuel with
  | zero =>
    intro e p hp hlt3 hge
    simp only [findThreeCeil, pow_zero, mul_one] at hge ⊢
    exact ⟨e, hp, hge, hlt3⟩
  | succ fuel ih =>
    intro e p hp hlt3 hge
    simp only [findThreeCeil]
    by_cases hlt : p < den
    · rw [if_pos hlt]
      have hp' : 3 * p = 3 ^ (e + 1) := by rw [hp, pow_succ]; ring
      have hlt3' : 3 * p < 3 * den := by omega
      have hge' : den ≤ (3 * p) * 3 ^ fuel := by
        have : p * 3 ^ (fuel + 1) = (3 * p) * 3 ^ fuel := by rw [pow_succ]; ring
        omega
      exact ih (e + 1) (3 * p) hp' hlt3' hge'
    · rw [if_neg hlt]
      exact ⟨e, hp, by omega, hlt3⟩

private lemma two_pow_four_b_add_two_le_three_pow (b : ℕ) :
    2 ^ (4 * b + 2) ≤ 3 ^ (3 * b + 4) := by
  induction b with
  | zero => decide
  | succ b ih =>
    have h2 : 2 ^ (4 * (b + 1) + 2) = 16 * 2 ^ (4 * b + 2) := by
      rw [show 4 * (b + 1) + 2 = (4 * b + 2) + 4 by omega, pow_add]
      ring
    have h3 : 3 ^ (3 * (b + 1) + 4) = 27 * 3 ^ (3 * b + 4) := by
      rw [show 3 * (b + 1) + 4 = (3 * b + 4) + 3 by omega, pow_add]
      ring
    rw [h2, h3]
    omega

private lemma mantissa_inv_den_of_three_bracket {b i den p k : ℕ} (hb : 2 ≤ b)
    (hden : den = 2 ^ (4 * b + 2 + i)) (hp : p = 3 ^ k)
    (hlo : den ≤ p) (hhi : p < 3 * den) :
    ternaryMantissa ((stepUnit b : ℚ) * (2 : ℚ) ^ (-((5 * b + i : ℕ) : ℤ))) =
      (p : ℚ) / (den : ℚ) := by
  have hden_pos_nat : 0 < den := by rw [hden]; exact Nat.two_pow_pos _
  have hden_pos : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden_pos_nat
  set q : ℚ := (stepUnit b : ℚ) * (2 : ℚ) ^ (-((5 * b + i : ℕ) : ℤ))
  have hq_eq : q = 1 / (den : ℚ) := by
    dsimp only [q]
    unfold stepUnit
    rw [hden]
    push_cast
    rw [← zpow_natCast (2 : ℚ) (b - 2), ← zpow_add₀ (by norm_num),
      ← zpow_natCast (2 : ℚ) (4 * b + 2 + i), one_div, ← zpow_neg]
    congr 1
    omega
  have hq_pos : 0 < q := by rw [hq_eq]; positivity
  have hqk : q * (3 : ℚ) ^ (k : ℤ) = (p : ℚ) / (den : ℚ) := by
    rw [hq_eq, zpow_natCast, hp]
    push_cast
    ring
  have hge1 : 1 ≤ q * (3 : ℚ) ^ (k : ℤ) := by
    rw [hqk, one_le_div hden_pos]
    exact_mod_cast hlo
  have hlt3 : q * (3 : ℚ) ^ (k : ℤ) < 3 := by
    rw [hqk, div_lt_iff₀ hden_pos]
    have : (p : ℚ) < ((3 * den : ℕ) : ℚ) := by exact_mod_cast hhi
    push_cast at this
    linarith
  exact ((ternaryMantissa_unique hq_pos hge1 hlt3).2).trans hqk

/-- Bridge theorem proving that whenever `clockFast b = some t` ($b \ge 2$), $t$ equals the exact
canonical `w1731Clock b` and satisfies $5 b \le t \le 5 b + 7$ and $1 \le m(A \cdot 2^{-t}) < 32 / 27$. -/
theorem clockFast_spec {b t : ℕ} (hb : 2 ≤ b) (hfast : clockFast b = some t) :
    t = w1731Clock b ∧
      5 * b ≤ t ∧
      t ≤ 5 * b + 7 ∧
      1 ≤ ternaryMantissa ((stepUnit b : ℚ) * (2 : ℚ) ^ (-(t : ℤ))) ∧
      ternaryMantissa ((stepUnit b : ℚ) * (2 : ℚ) ^ (-(t : ℤ))) < 32 / 27 := by
  unfold clockFast at hfast
  set den0 := 2 ^ (4 * b + 2)
  have hden0_ge1 : 1 ≤ den0 := Nat.one_le_two_pow
  obtain ⟨k0, hk0_eq, hk0_lo, hk0_hi⟩ := findThreeCeil_spec den0 (3 * b + 4) 0 1
    (by simp) (by omega) (by simpa [den0] using two_pow_four_b_add_two_le_three_pow b)
  have hscan :
      ∀ (rem i den p k : ℕ),
        rem + i = 8 →
        den = 2 ^ (4 * b + 2 + i) →
        p = 3 ^ k →
        den ≤ p →
        p < 3 * den →
        (∀ s, 5 * b ≤ s → s < 5 * b + i →
          32 / 27 ≤ ternaryMantissa ((stepUnit b : ℚ) * (2 : ℚ) ^ (-(s : ℤ)))) →
        clockScan b rem i den p = some t →
        5 * b ≤ t ∧ t ≤ 5 * b + 7 ∧
          ternaryMantissa ((stepUnit b : ℚ) * (2 : ℚ) ^ (-(t : ℤ))) < 32 / 27 ∧
          (∀ s, 5 * b ≤ s → s < t →
            32 / 27 ≤ ternaryMantissa ((stepUnit b : ℚ) * (2 : ℚ) ^ (-(s : ℤ)))) := by
    intro rem
    induction rem with
    | zero =>
      intro i den p _ _ _ _ _ _ _ h
      simp [clockScan] at h
    | succ rem ih =>
      intro i den p k hsum hden hp hlo hhi hprev h
      simp only [clockScan] at h
      have hmant := mantissa_inv_den_of_three_bracket hb hden hp hlo hhi
      have hden_pos : (0 : ℚ) < (den : ℚ) := by
        have : 0 < den := by rw [hden]; exact Nat.two_pow_pos _
        exact_mod_cast this
      by_cases hcond : 27 * p < 32 * den
      · rw [if_pos hcond] at h
        injection h with ht_eq
        subst ht_eq
        have hlt_q : (p : ℚ) / (den : ℚ) < 32 / 27 := by
          rw [div_lt_div_iff₀ hden_pos (by norm_num)]
          have hc : ((27 * p : ℕ) : ℚ) < ((32 * den : ℕ) : ℚ) := by exact_mod_cast hcond
          push_cast at hc
          linarith
        refine ⟨by omega, by omega, ?_, hprev⟩
        rwa [hmant]
      · rw [if_neg hcond] at h
        have hge_q : (32 : ℚ) / 27 ≤ (p : ℚ) / (den : ℚ) := by
          rw [div_le_div_iff₀ (by norm_num) hden_pos]
          have hc : ((32 * den : ℕ) : ℚ) ≤ ((27 * p : ℕ) : ℚ) := by
            exact_mod_cast (by omega : 32 * den ≤ 27 * p)
          push_cast at hc
          linarith
        have hprev' :
            ∀ s, 5 * b ≤ s → s < 5 * b + (i + 1) →
              32 / 27 ≤ ternaryMantissa ((stepUnit b : ℚ) * (2 : ℚ) ^ (-(s : ℤ))) := by
          intro s hs5 hslt
          by_cases hsi : s < 5 * b + i
          · exact hprev s hs5 hsi
          · have hse : s = 5 * b + i := by omega
            subst hse
            rwa [hmant]
        have hden' : 2 * den = 2 ^ (4 * b + 2 + (i + 1)) := by
          rw [hden, show 4 * b + 2 + (i + 1) = (4 * b + 2 + i) + 1 by omega, pow_succ']
        by_cases hp_lt : p < 2 * den
        · simp only [if_pos hp_lt] at h
          have hp' : 3 * p = 3 ^ (k + 1) := by rw [hp, pow_succ']
          exact ih (i + 1) (2 * den) (3 * p) (k + 1) (by omega) hden' hp'
            (by omega) (by omega) hprev' h
        · simp only [if_neg hp_lt] at h
          exact ih (i + 1) (2 * den) p k (by omega) hden' hp
            (by omega) (by omega) hprev' h
  obtain ⟨ht_lo, ht_hi, ht_lt32, ht_min⟩ :=
    hscan 8 0 den0 _ k0 rfl (by simp [den0]) hk0_eq hk0_lo hk0_hi (fun _ h1 h2 => by omega) hfast
  obtain ⟨hc_lo, _, hc_ge1, hc_lt32, hc_min⟩ := w1731Clock_spec b
  have ht_ge1 : 1 ≤ ternaryMantissa ((stepUnit b : ℚ) * (2 : ℚ) ^ (-(t : ℤ))) := by
    have hpos : (0 : ℚ) < (stepUnit b : ℚ) * (2 : ℚ) ^ (-(t : ℤ)) := by
      unfold stepUnit; positivity
    exact (ternaryMantissa_spec hpos).1
  have heq : t = w1731Clock b := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hc_min t ht_lo hlt
      linarith
    · have := ht_min (w1731Clock b) hc_lo hgt
      linarith
  exact ⟨heq, ht_lo, ht_hi, ht_ge1, ht_lt32⟩

/-- **In-Kernel Certificate 2 — `5 * b ≤ w1731Clock b ≤ 5 * b + 7` Verified for `5 ≤ b ≤ 256` &
Exact Clock Dates (`decide +kernel`):** -/
theorem cert_clock_range_5_to_256_and_values :
    (∀ b ∈ Finset.Icc 5 256,
      ∃ t, clockFast b = some t ∧ t = w1731Clock b ∧ 5 * b ≤ t ∧ t ≤ 5 * b + 7) ∧
      w1731Clock 9 = 45 ∧
      w1731Clock 12 = 67 ∧
      w1731Clock 15 = 81 ∧
      w1731Clock 18 = 92 ∧
      w1731Clock 21 = 106 := by
  have hall_raw : ∀ b ∈ Finset.Icc 5 256, (clockFast b).isSome = true := by
    decide +kernel
  have hc9 : clockFast 9 = some 45 := by decide +kernel
  have hc12 : clockFast 12 = some 67 := by decide +kernel
  have hc15 : clockFast 15 = some 81 := by decide +kernel
  have hc18 : clockFast 18 = some 92 := by decide +kernel
  have hc21 : clockFast 21 = some 106 := by decide +kernel
  refine ⟨fun b hb => ?_,
    (clockFast_spec (by decide) hc9).1.symm,
    (clockFast_spec (by decide) hc12).1.symm,
    (clockFast_spec (by decide) hc15).1.symm,
    (clockFast_spec (by decide) hc18).1.symm,
    (clockFast_spec (by decide) hc21).1.symm⟩
  have hsome := hall_raw b hb
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hsome
  have hb2 : 2 ≤ b := by
    have := (Finset.mem_Icc.mp hb).1
    omega
  obtain ⟨heq, hlo, hhi, _, _⟩ := clockFast_spec hb2 ht
  exact ⟨t, ht, heq, hlo, hhi⟩

/-! ### Fast GCD-Free Orbit & Leading-Trit Scanner for `b ∈ {9, 12, 15}` (`1,168` Pairs) -/

/-- Bool-branching `T₁` step for fast kernel evaluation. -/
def stepFast (x : ℕ) : ℕ :=
  if x % 2 == 0 then x / 2 else (3 * x + 1) / 2

private lemma stepFast_eq_T₁ (x : ℕ) : stepFast x = T₁ x := by
  unfold stepFast T₁
  by_cases h : x % 2 = 0 <;> simp [h]

/-- GCD-free trajectory evaluator accumulating `(T₁^[s] z, num_s, den_s)` where
`oddProd z s = num_s / den_s`. -/
def evalTrajRaw : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, z, num, den => (z, num, den)
  | s + 1, z, num, den =>
    let zNext := stepFast z
    if z % 2 == 1 then
      evalTrajRaw s zNext (num * (3 * z + 1)) (den * (3 * z))
    else
      evalTrajRaw s zNext num den

private lemma oddProd_succ_left_local (z s : ℕ) :
    oddProd z (s + 1) =
      (if z % 2 = 1 then 1 + 1 / (3 * (z : ℚ)) else 1) * oddProd (T₁ z) s := by
  induction s generalizing z with
  | zero =>
    rw [oddProd_zero, oddProd_succ, oddProd_zero]
    simp
  | succ s ih =>
    rw [oddProd_succ z (s + 1), ih z, oddProd_succ (T₁ z) s, Function.iterate_succ_apply, mul_assoc]

private lemma evalTrajRaw_spec :
    ∀ (s z num den : ℕ), 1 ≤ z → 1 ≤ den →
      let res := evalTrajRaw s z num den
      res.1 = T₁^[s] z ∧
        1 ≤ res.2.2 ∧
        ((res.2.1 : ℚ) / (res.2.2 : ℚ)) = ((num : ℚ) / (den : ℚ)) * oddProd z s := by
  intro s
  induction s with
  | zero =>
    intro z num den _ hden
    simp [evalTrajRaw, oddProd_zero, hden]
  | succ s ih =>
    intro z num den hz hden
    simp only [evalTrajRaw, stepFast_eq_T₁]
    have hzNext : 1 ≤ T₁ z := T₁_pos hz
    rcases Nat.mod_two_eq_zero_or_one z with hz0 | hz1
    · have hbeq : (z % 2 == 1) = false := by simp [hz0]
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2, h3⟩ := ih (T₁ z) num den hzNext hden
      refine ⟨by rw [h1, Function.iterate_succ_apply], h2, ?_⟩
      rw [h3, oddProd_succ_left_local, if_neg (by omega), one_mul]
    · have hbeq : (z % 2 == 1) = true := by simp [hz1]
      rw [hbeq, if_pos rfl]
      have hden' : 1 ≤ den * (3 * z) := by
        simpa using Nat.mul_le_mul hden (by omega : 1 ≤ 3 * z)
      obtain ⟨h1, h2, h3⟩ := ih (T₁ z) (num * (3 * z + 1)) (den * (3 * z)) hzNext hden'
      refine ⟨by rw [h1, Function.iterate_succ_apply], h2, ?_⟩
      rw [h3, oddProd_succ_left_local, if_pos hz1]
      have hden_ne : (den : ℚ) ≠ 0 := by exact_mod_cast (by omega : den ≠ 0)
      have hz_ne : (z : ℚ) ≠ 0 := by exact_mod_cast (by omega : z ≠ 0)
      push_cast
      field_simp [hden_ne, hz_ne]

/-- Self-certifying fast leading-trit evaluator returning `(trit, fuelSufficient : Bool)`. -/
def leadingFastCheck (z fuel : ℕ) : ℕ × Bool :=
  let p := (threeFloorAux z fuel 0 1).2
  (if z < 2 * p then 1 else 0, decide (z < 3 * p))

private lemma threeFloorAux_partial_inv (z : ℕ) (hz : 1 ≤ z) :
    ∀ (fuel e p : ℕ), p = 3 ^ e → p ≤ z →
      let res := threeFloorAux z fuel e p
      res.2 = 3 ^ res.1 ∧ res.2 ≤ z := by
  intro fuel
  induction fuel with
  | zero =>
    intro e p hp hle
    exact ⟨hp, hle⟩
  | succ fuel ih =>
    intro e p hp hle
    let _ := hz
    simp only [threeFloorAux]
    by_cases h3 : 3 * p ≤ z
    · rw [if_pos h3]
      exact ih (e + 1) (3 * p) (by rw [hp, pow_succ']) h3
    · rw [if_neg h3]
      exact ⟨hp, hle⟩

private lemma leadingFastCheck_spec {z fuel : ℕ} (hz : 1 ≤ z)
    (hok : (leadingFastCheck z fuel).2 = true) :
    (leadingFastCheck z fuel).1 = leadingTrit z := by
  unfold leadingFastCheck at hok ⊢
  dsimp only at hok ⊢
  simp only [decide_eq_true_eq] at hok
  obtain ⟨hp_pow, hp_le⟩ := threeFloorAux_partial_inv z hz fuel 0 1 rfl hz
  set e := (threeFloorAux z fuel 0 1).1
  set p := (threeFloorAux z fuel 0 1).2
  have hp_pow_q : (p : ℚ) = (3 : ℚ) ^ e := by
    rw [hp_pow]
    push_cast
    rfl
  have hz_pos_q : (0 : ℚ) < (z : ℚ) := by exact_mod_cast hz
  have hp_pos_q : (0 : ℚ) < (p : ℚ) := by
    have : 1 ≤ p := by rw [hp_pow]; exact Nat.one_le_pow e 3 (by decide)
    exact_mod_cast this
  have hge1 : (1 : ℚ) ≤ (z : ℚ) * (3 : ℚ) ^ (-(e : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← hp_pow_q, ← div_eq_mul_inv, one_le_div hp_pos_q]
    exact_mod_cast hp_le
  have hlt3 : (z : ℚ) * (3 : ℚ) ^ (-(e : ℤ)) < 3 := by
    rw [zpow_neg, zpow_natCast, ← hp_pow_q, ← div_eq_mul_inv, div_lt_iff₀ hp_pos_q]
    have hc : (z : ℚ) < ((3 * p : ℕ) : ℚ) := by exact_mod_cast hok
    push_cast at hc
    exact hc
  have hmant : ternaryMantissa (z : ℚ) = (z : ℚ) / (p : ℚ) := by
    have hu := (ternaryMantissa_unique hz_pos_q hge1 hlt3).2
    rw [hu, zpow_neg, zpow_natCast, ← hp_pow_q, ← div_eq_mul_inv]
  have hchar := leadingTrit_and_mantissa_characterization hz
  by_cases hlt2 : z < 2 * p
  · rw [if_pos hlt2]
    have hq2 : ternaryMantissa (z : ℚ) < 2 := by
      rw [hmant, div_lt_iff₀ hp_pos_q]
      have hc : (z : ℚ) < ((2 * p : ℕ) : ℚ) := by exact_mod_cast hlt2
      push_cast at hc
      exact hc
    exact (hchar.2.2.2.2.2.1.mpr hq2).symm
  · rw [if_neg hlt2]
    have hq2 : 2 ≤ ternaryMantissa (z : ℚ) := by
      rw [hmant, le_div_iff₀ hp_pos_q]
      have hc : ((2 * p : ℕ) : ℚ) ≤ (z : ℚ) := by exact_mod_cast (by omega : 2 * p ≤ z)
      push_cast at hc
      exact hc
    exact (hchar.2.2.2.2.2.2.mpr hq2).symm

/-- Four-bin digit-pair histogram `(c00, c01, c10, c11)` matching `now` and `earlier` in
`check_input_flip.py`. -/
structure Hist4 where
  c00 : ℕ
  c01 : ℕ
  c10 : ℕ
  c11 : ℕ
  deriving DecidableEq

def Hist4.add (a b : Hist4) : Hist4 :=
  ⟨a.c00 + b.c00, a.c01 + b.c01, a.c10 + b.c10, a.c11 + b.c11⟩

def Hist4.single (dX dY : ℕ) : Hist4 :=
  match dX, dY with
  | 0, 0 => ⟨1, 0, 0, 0⟩
  | 0, _ => ⟨0, 1, 0, 0⟩
  | _, 0 => ⟨0, 0, 1, 0⟩
  | _, _ => ⟨0, 0, 0, 1⟩

/-- Exact mathematical 4-bin histogram of `(g(T₁^[s] X(B, j)), g(T₁^[s] Y(B, j)))` over
$j \in [\text{start}, \text{start} + M)$. -/
def mathHist4 (B s start M : ℕ) : Hist4 :=
  let S := Finset.Ico start (start + M)
  ⟨(S.filter (fun j => leadingTrit (T₁^[s] (armX B j)) = 0 ∧
      leadingTrit (T₁^[s] (armY B j)) = 0)).card,
   (S.filter (fun j => leadingTrit (T₁^[s] (armX B j)) = 0 ∧
      leadingTrit (T₁^[s] (armY B j)) = 1)).card,
   (S.filter (fun j => leadingTrit (T₁^[s] (armX B j)) = 1 ∧
      leadingTrit (T₁^[s] (armY B j)) = 0)).card,
   (S.filter (fun j => leadingTrit (T₁^[s] (armX B j)) = 1 ∧
      leadingTrit (T₁^[s] (armY B j)) = 1)).card⟩

/-- Binary divide-and-conquer replay scanner over `2^d` pairs `j ∈ [start, start + 2^d)`. -/
def scanPairs (B tPred fuel : ℕ) : ℕ → ℕ → Hist4 × Hist4 × Bool
  | 0, j =>
    let a := stepUnit B
    let x := armX B j
    let y := armY B j
    let xorOk := (x ^^^ a) == y
    let rx := evalTrajRaw tPred x 1 1
    let x1 := stepFast rx.1
    let pairX1 :=
      if rx.1 % 2 == 1 then (rx.2.1 * (3 * rx.1 + 1), rx.2.2 * (3 * rx.1)) else (rx.2.1, rx.2.2)
    let ry := evalTrajRaw tPred y 1 1
    let y1 := stepFast ry.1
    let pairY1 :=
      if ry.1 % 2 == 1 then (ry.2.1 * (3 * ry.1 + 1), ry.2.2 * (3 * ry.1)) else (ry.2.1, ry.2.2)
    let lp0 := leadingFastCheck rx.1 fuel
    let lp1 := leadingFastCheck x1 fuel
    let lq0 := leadingFastCheck ry.1 fuel
    let lq1 := leadingFastCheck y1 fuel
    let fuelOk := lp0.2 && lp1.2 && lq0.2 && lq1.2
    let okX0 := if 27 * rx.2.1 < 32 * rx.2.2 then lp0.1 == 1 else true
    let okX1 := if 27 * pairX1.1 < 32 * pairX1.2 then lp1.1 == 0 else true
    let okY0 := if 27 * ry.2.1 < 32 * ry.2.2 then lq0.1 == 0 else true
    let okY1 := if 27 * pairY1.1 < 32 * pairY1.2 then lq1.1 == 1 else true
    (Hist4.single lp1.1 lq1.1, Hist4.single lp0.1 lq0.1,
      xorOk && fuelOk && okX0 && okX1 && okY0 && okY1)
  | d + 1, start =>
    let resL := scanPairs B tPred fuel d start
    let resR := scanPairs B tPred fuel d (start + 2 ^ d)
    (Hist4.add resL.1 resR.1, Hist4.add resL.2.1 resR.2.1, resL.2.2 && resR.2.2)

private lemma mathHist4_add_split (B s start M₁ M₂ : ℕ) :
    mathHist4 B s start (M₁ + M₂) =
      Hist4.add (mathHist4 B s start M₁) (mathHist4 B s (start + M₁) M₂) := by
  have hunion :
      Finset.Ico start (start + (M₁ + M₂)) =
        Finset.Ico start (start + M₁) ∪ Finset.Ico (start + M₁) (start + M₁ + M₂) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_union]
    omega
  have hdisj :
      Disjoint (Finset.Ico start (start + M₁)) (Finset.Ico (start + M₁) (start + M₁ + M₂)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_Ico] at hj1 hj2
    omega
  have hcard : ∀ P : ℕ → Prop, [DecidablePred P] →
      ((Finset.Ico start (start + (M₁ + M₂))).filter P).card =
        ((Finset.Ico start (start + M₁)).filter P).card +
          ((Finset.Ico (start + M₁) (start + M₁ + M₂)).filter P).card := by
    intro P _
    rw [hunion, Finset.filter_union]
    exact Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)
  unfold mathHist4 Hist4.add
  simp only [Hist4.mk.injEq]
  exact ⟨hcard _, hcard _, hcard _, hcard _⟩

private lemma raw_lt_iff_oddProd_lt {num den : ℕ} {P : ℚ} (hden : 1 ≤ den)
    (hP : (num : ℚ) / (den : ℚ) = P) :
    27 * num < 32 * den ↔ P < 32 / 27 := by
  rw [← hP]
  have hden_pos : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden
  rw [div_lt_div_iff₀ hden_pos (by norm_num)]
  constructor
  · intro h
    have hc : ((27 * num : ℕ) : ℚ) < ((32 * den : ℕ) : ℚ) := by exact_mod_cast h
    push_cast at hc
    linarith
  · intro h
    have hc : ((27 * num : ℕ) : ℚ) < ((32 * den : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast hc

/-- Bridge theorem translating `scanPairs B tPred fuel d start = (hNow, hPrev, true)` into exact
histogram equalities on `mathHist4` and pointwise verification of `XOR` and forced leading trits. -/
theorem scanPairs_spec (B tPred fuel : ℕ) :
    ∀ (d start : ℕ),
      ∀ {hNow hPrev : Hist4},
        scanPairs B tPred fuel d start = (hNow, hPrev, true) →
        mathHist4 B (tPred + 1) start (2 ^ d) = hNow ∧
          mathHist4 B tPred start (2 ^ d) = hPrev ∧
          ∀ j ∈ Finset.Ico start (start + 2 ^ d),
            (armX B j ^^^ stepUnit B) = armY B j ∧
              (oddProd (armX B j) tPred < 32 / 27 →
                leadingTrit (T₁^[tPred] (armX B j)) = 1) ∧
              (oddProd (armX B j) (tPred + 1) < 32 / 27 →
                leadingTrit (T₁^[tPred + 1] (armX B j)) = 0) ∧
              (oddProd (armY B j) tPred < 32 / 27 →
                leadingTrit (T₁^[tPred] (armY B j)) = 0) ∧
              (oddProd (armY B j) (tPred + 1) < 32 / 27 →
                leadingTrit (T₁^[tPred + 1] (armY B j)) = 1) := by
  intro d
  induction d with
  | zero =>
    intro start hNow hPrev hscan
    simp only [scanPairs] at hscan
    have hX_ge1 : 1 ≤ armX B start := by
      unfold armX stepUnit; have : 1 ≤ 2 ^ (B - 2) := Nat.one_le_two_pow; omega
    have hY_ge1 : 1 ≤ armY B start := by
      unfold armY stepUnit; have : 1 ≤ 2 ^ (B - 2) := Nat.one_le_two_pow; omega
    obtain ⟨hx0_eq, hdx0_ge1, hPx0⟩ := evalTrajRaw_spec tPred (armX B start) 1 1 hX_ge1 le_rfl
    obtain ⟨hy0_eq, hdy0_ge1, hPy0⟩ := evalTrajRaw_spec tPred (armY B start) 1 1 hY_ge1 le_rfl
    push_cast at hPx0 hPy0
    simp only [div_one, one_mul] at hPx0 hPy0
    set rx := evalTrajRaw tPred (armX B start) 1 1
    set ry := evalTrajRaw tPred (armY B start) 1 1
    have hx1_eq : stepFast rx.1 = T₁^[tPred + 1] (armX B start) := by
      rw [stepFast_eq_T₁, hx0_eq, Function.iterate_succ_apply']
    have hy1_eq : stepFast ry.1 = T₁^[tPred + 1] (armY B start) := by
      rw [stepFast_eq_T₁, hy0_eq, Function.iterate_succ_apply']
    have hx0_pos : 1 ≤ rx.1 := hx0_eq ▸ iterate_T₁_pos hX_ge1 tPred
    have hx1_pos : 1 ≤ stepFast rx.1 := hx1_eq ▸ iterate_T₁_pos hX_ge1 (tPred + 1)
    have hy0_pos : 1 ≤ ry.1 := hy0_eq ▸ iterate_T₁_pos hY_ge1 tPred
    have hy1_pos : 1 ≤ stepFast ry.1 := hy1_eq ▸ iterate_T₁_pos hY_ge1 (tPred + 1)
    simp only [Prod.mk.injEq, Bool.and_eq_true] at hscan
    obtain ⟨hNow_eq, hPrev_eq, ⟨⟨⟨⟨⟨hxor, hfuel⟩, hokX0⟩, hokX1⟩, hokY0⟩, hokY1⟩⟩ := hscan
    subst hNow_eq hPrev_eq
    obtain ⟨⟨⟨hfp0, hfp1⟩, hfq0⟩, hfq1⟩ := hfuel
    have hp0_eq : (leadingFastCheck rx.1 fuel).1 = leadingTrit (T₁^[tPred] (armX B start)) := by
      rw [leadingFastCheck_spec hx0_pos hfp0, hx0_eq]
    have hp1_eq : (leadingFastCheck (stepFast rx.1) fuel).1 =
        leadingTrit (T₁^[tPred + 1] (armX B start)) := by
      rw [leadingFastCheck_spec hx1_pos hfp1, hx1_eq]
    have hq0_eq : (leadingFastCheck ry.1 fuel).1 = leadingTrit (T₁^[tPred] (armY B start)) := by
      rw [leadingFastCheck_spec hy0_pos hfq0, hy0_eq]
    have hq1_eq : (leadingFastCheck (stepFast ry.1) fuel).1 =
        leadingTrit (T₁^[tPred + 1] (armY B start)) := by
      rw [leadingFastCheck_spec hy1_pos hfq1, hy1_eq]
    -- One-element `mathHist4` equals `Hist4.single`
    have hsingle_hist : ∀ s,
        mathHist4 B s start 1 =
          Hist4.single (leadingTrit (T₁^[s] (armX B start)))
            (leadingTrit (T₁^[s] (armY B start))) := by
      intro s
      have hIco : Finset.Ico start (start + 1) = {start} := Nat.Ico_succ_singleton start
      have hdx_01 := (leadingTrit_and_mantissa_characterization (iterate_T₁_pos hX_ge1 s)).2.1
      have hdy_01 := (leadingTrit_and_mantissa_characterization (iterate_T₁_pos hY_ge1 s)).2.1
      unfold mathHist4
      rw [hIco]
      rcases hdx_01 with hx | hx <;> rcases hdy_01 with hy | hy <;>
        simp [Hist4.single, Finset.filter_singleton, hx, hy]
    -- Next-step unreduced fraction specs for `tPred + 1`
    set pairX1 : ℕ × ℕ :=
      if rx.1 % 2 == 1 then (rx.2.1 * (3 * rx.1 + 1), rx.2.2 * (3 * rx.1)) else (rx.2.1, rx.2.2)
    set pairY1 : ℕ × ℕ :=
      if ry.1 % 2 == 1 then (ry.2.1 * (3 * ry.1 + 1), ry.2.2 * (3 * ry.1)) else (ry.2.1, ry.2.2)
    have hPx1 : 1 ≤ pairX1.2 ∧
        (pairX1.1 : ℚ) / (pairX1.2 : ℚ) = oddProd (armX B start) (tPred + 1) := by
      dsimp only [pairX1]
      rw [oddProd_succ, ← hx0_eq]
      rcases Nat.mod_two_eq_zero_or_one rx.1 with hev | hod
      · have hb : (rx.1 % 2 == 1) = false := by simp [hev]
        rw [hb]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [if_neg (by omega), mul_one]
        exact ⟨hdx0_ge1, hPx0⟩
      · have hb : (rx.1 % 2 == 1) = true := by simp [hod]
        rw [hb, if_pos rfl, if_pos hod, ← hPx0]
        refine ⟨by dsimp only; simpa using Nat.mul_le_mul hdx0_ge1 (by omega : 1 ≤ 3 * rx.1), ?_⟩
        have hdx_ne : (rx.2.2 : ℚ) ≠ 0 := by exact_mod_cast (by omega : rx.2.2 ≠ 0)
        have hrx_ne : (rx.1 : ℚ) ≠ 0 := by exact_mod_cast (by omega : rx.1 ≠ 0)
        push_cast
        field_simp [hdx_ne, hrx_ne]
    have hPy1 : 1 ≤ pairY1.2 ∧
        (pairY1.1 : ℚ) / (pairY1.2 : ℚ) = oddProd (armY B start) (tPred + 1) := by
      dsimp only [pairY1]
      rw [oddProd_succ, ← hy0_eq]
      rcases Nat.mod_two_eq_zero_or_one ry.1 with hev | hod
      · have hb : (ry.1 % 2 == 1) = false := by simp [hev]
        rw [hb]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [if_neg (by omega), mul_one]
        exact ⟨hdy0_ge1, hPy0⟩
      · have hb : (ry.1 % 2 == 1) = true := by simp [hod]
        rw [hb, if_pos rfl, if_pos hod, ← hPy0]
        refine ⟨by dsimp only; simpa using Nat.mul_le_mul hdy0_ge1 (by omega : 1 ≤ 3 * ry.1), ?_⟩
        have hdy_ne : (ry.2.2 : ℚ) ≠ 0 := by exact_mod_cast (by omega : ry.2.2 ≠ 0)
        have hry_ne : (ry.1 : ℚ) ≠ 0 := by exact_mod_cast (by omega : ry.1 ≠ 0)
        push_cast
        field_simp [hdy_ne, hry_ne]
    refine ⟨by rw [pow_zero, hsingle_hist, hp1_eq, hq1_eq],
      by rw [pow_zero, hsingle_hist, hp0_eq, hq0_eq], ?_⟩
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hj_eq : j = start := by omega
    subst hj_eq
    simp only [beq_iff_eq] at hxor
    refine ⟨hxor, ?_, ?_, ?_, ?_⟩
    · intro hlt
      have hraw := (raw_lt_iff_oddProd_lt hdx0_ge1 hPx0).mpr hlt
      rw [if_pos hraw, beq_iff_eq] at hokX0
      rw [← hp0_eq, hokX0]
    · intro hlt
      have hraw := (raw_lt_iff_oddProd_lt hPx1.1 hPx1.2).mpr hlt
      change (if 27 * pairX1.1 < 32 * pairX1.2 then _ == 0 else true) = true at hokX1
      rw [if_pos hraw, beq_iff_eq] at hokX1
      rw [← hp1_eq, hokX1]
    · intro hlt
      have hraw := (raw_lt_iff_oddProd_lt hdy0_ge1 hPy0).mpr hlt
      rw [if_pos hraw, beq_iff_eq] at hokY0
      rw [← hq0_eq, hokY0]
    · intro hlt
      have hraw := (raw_lt_iff_oddProd_lt hPy1.1 hPy1.2).mpr hlt
      change (if 27 * pairY1.1 < 32 * pairY1.2 then _ == 1 else true) = true at hokY1
      rw [if_pos hraw, beq_iff_eq] at hokY1
      rw [← hq1_eq, hokY1]
  | succ d ih =>
    intro start hNow hPrev hscan
    simp only [scanPairs, Prod.mk.injEq, Bool.and_eq_true] at hscan
    obtain ⟨hNow_eq, hPrev_eq, hokL, hokR⟩ := hscan
    subst hNow_eq hPrev_eq
    set resL := scanPairs B tPred fuel d start
    set resR := scanPairs B tPred fuel d (start + 2 ^ d)
    have hL_eq : scanPairs B tPred fuel d start = (resL.1, resL.2.1, true) := by
      rw [← hokL]
    have hR_eq : scanPairs B tPred fuel d (start + 2 ^ d) = (resR.1, resR.2.1, true) := by
      rw [← hokR]
    obtain ⟨hNowL, hPrevL, hallL⟩ := ih start hL_eq
    obtain ⟨hNowR, hPrevR, hallR⟩ := ih (start + 2 ^ d) hR_eq
    have hsplit : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hsplit, mathHist4_add_split, hNowL, hNowR]
    · rw [hsplit, mathHist4_add_split, hPrevL, hPrevR]
    · intro j hj
      rw [Finset.mem_Ico] at hj
      by_cases hlt : j < start + 2 ^ d
      · exact hallL j (Finset.mem_Ico.mpr ⟨hj.1, hlt⟩)
      · exact hallR j (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

/-- **In-Kernel Certificate 3 — Exact `check_input_flip.py` Histograms & Forced-Trit Audits at
`b = 9` (`16` Pairs, `t = 45`), `b = 12` (`128` Pairs, `t = 67`), and `b = 15` (`1,024` Pairs,
`t = 81`) (`decide +kernel`):** -/
theorem cert_check_input_flip_replay_b9_b12_b15 :
    -- b = 9 (t = 45, 16 pairs): now = [1, 6, 4, 5], earlier = [5, 4, 6, 1]
    (mathHist4 9 45 0 16 = ⟨1, 6, 4, 5⟩ ∧
      mathHist4 9 44 0 16 = ⟨5, 4, 6, 1⟩ ∧
      ∀ j ∈ Finset.Ico 0 16,
        (armX 9 j ^^^ stepUnit 9) = armY 9 j ∧
          (oddProd (armX 9 j) 44 < 32 / 27 → leadingTrit (T₁^[44] (armX 9 j)) = 1) ∧
          (oddProd (armX 9 j) 45 < 32 / 27 → leadingTrit (T₁^[45] (armX 9 j)) = 0) ∧
          (oddProd (armY 9 j) 44 < 32 / 27 → leadingTrit (T₁^[44] (armY 9 j)) = 0) ∧
          (oddProd (armY 9 j) 45 < 32 / 27 → leadingTrit (T₁^[45] (armY 9 j)) = 1)) ∧
    -- b = 12 (t = 67, 128 pairs): now = [34, 48, 12, 34], earlier = [34, 12, 48, 34]
    (mathHist4 12 67 0 128 = ⟨34, 48, 12, 34⟩ ∧
      mathHist4 12 66 0 128 = ⟨34, 12, 48, 34⟩ ∧
      ∀ j ∈ Finset.Ico 0 128,
        (armX 12 j ^^^ stepUnit 12) = armY 12 j ∧
          (oddProd (armX 12 j) 66 < 32 / 27 → leadingTrit (T₁^[66] (armX 12 j)) = 1) ∧
          (oddProd (armX 12 j) 67 < 32 / 27 → leadingTrit (T₁^[67] (armX 12 j)) = 0) ∧
          (oddProd (armY 12 j) 66 < 32 / 27 → leadingTrit (T₁^[66] (armY 12 j)) = 0) ∧
          (oddProd (armY 12 j) 67 < 32 / 27 → leadingTrit (T₁^[67] (armY 12 j)) = 1)) ∧
    -- b = 15 (t = 81, 1024 pairs): now = [229, 575, 38, 182], earlier = [182, 38, 575, 229]
    (mathHist4 15 81 0 1024 = ⟨229, 575, 38, 182⟩ ∧
      mathHist4 15 80 0 1024 = ⟨182, 38, 575, 229⟩ ∧
      ∀ j ∈ Finset.Ico 0 1024,
        (armX 15 j ^^^ stepUnit 15) = armY 15 j ∧
          (oddProd (armX 15 j) 80 < 32 / 27 → leadingTrit (T₁^[80] (armX 15 j)) = 1) ∧
          (oddProd (armX 15 j) 81 < 32 / 27 → leadingTrit (T₁^[81] (armX 15 j)) = 0) ∧
          (oddProd (armY 15 j) 80 < 32 / 27 → leadingTrit (T₁^[80] (armY 15 j)) = 0) ∧
          (oddProd (armY 15 j) 81 < 32 / 27 → leadingTrit (T₁^[81] (armY 15 j)) = 1)) := by
  have hb9 : scanPairs 9 44 40 4 0 = (⟨1, 6, 4, 5⟩, ⟨5, 4, 6, 1⟩, true) := by
    decide +kernel
  have hb12 : scanPairs 12 66 50 7 0 = (⟨34, 48, 12, 34⟩, ⟨34, 12, 48, 34⟩, true) := by
    decide +kernel
  have hb15 : scanPairs 15 80 60 10 0 = (⟨229, 575, 38, 182⟩, ⟨182, 38, 575, 229⟩, true) := by
    decide +kernel
  exact ⟨by simpa using scanPairs_spec 9 44 40 4 0 hb9,
    by simpa using scanPairs_spec 12 66 50 7 0 hb12,
    by simpa using scanPairs_spec 15 80 60 10 0 hb15⟩

end Collatz.OneBitTernaryFlip
