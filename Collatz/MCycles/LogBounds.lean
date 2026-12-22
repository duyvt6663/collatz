import Collatz.Cycles

/-!
# 75-digit logarithm enclosures and unimodular Farey lower bounds

Certifies 75-digit rational bounds on `Real.log 2` and `Real.log 3` from the
existing Taylor-remainder lemmas `Collatz.Cycles.log_two_near` (at `n = 265`)
and `Collatz.Cycles.log_three_sub_log_two_near` (at `n = 170`), and proves the
unimodular Farey lower bound on `P * log 2 - K * log 3` over any integer range
`K ∈ [a, b]` with `b < q + s`.
-/

namespace Collatz
namespace MCycles

open Collatz.Cycles

set_option exponentiation.threshold 500

def log2_lo : ℚ :=
  693147180559945309417232121458176568075500134360255254120680009493393621969 / 10 ^ 75

def log2_hi : ℚ :=
  693147180559945309417232121458176568075500134360255254120680009493393621970 / 10 ^ 75

def log3_lo : ℚ :=
  1098612288668109691395245236922525704647490557822749451734694333637494293218 / 10 ^ 75

def log3_hi : ℚ :=
  1098612288668109691395245236922525704647490557822749451734694333637494293219 / 10 ^ 75

lemma log2_gt : ((log2_lo : ℚ) : ℝ) < Real.log 2 := by
  have h := (abs_le.mp (log_two_near 265)).1
  have hq : log2_lo < logSum (1 / 2) 265 - (1 / 2) ^ 265 := by decide +kernel
  have hr := (Rat.cast_lt (K := ℝ)).mpr hq
  push_cast at hr
  linarith

lemma log2_lt : Real.log 2 < ((log2_hi : ℚ) : ℝ) := by
  have h := (abs_le.mp (log_two_near 265)).2
  have hq : logSum (1 / 2) 265 + (1 / 2) ^ 265 < log2_hi := by decide +kernel
  have hr := (Rat.cast_lt (K := ℝ)).mpr hq
  push_cast at hr
  linarith

lemma log3_gt : ((log3_lo : ℚ) : ℝ) < Real.log 3 := by
  have h2 := (abs_le.mp (log_two_near 265)).1
  have h3 := (abs_le.mp (log_three_sub_log_two_near 170)).1
  have hq : log3_lo <
      logSum (1 / 2) 265 - (1 / 2) ^ 265 + logSum (1 / 3) 170 - (1 / 3) ^ 170 / 2 := by
    decide +kernel
  have hr := (Rat.cast_lt (K := ℝ)).mpr hq
  push_cast at hr
  linarith

lemma log3_lt : Real.log 3 < ((log3_hi : ℚ) : ℝ) := by
  have h2 := (abs_le.mp (log_two_near 265)).2
  have h3 := (abs_le.mp (log_three_sub_log_two_near 170)).2
  have hq : logSum (1 / 2) 265 + (1 / 2) ^ 265 + logSum (1 / 3) 170 + (1 / 3) ^ 170 / 2 <
      log3_hi := by
    decide +kernel
  have hr := (Rat.cast_lt (K := ℝ)).mpr hq
  push_cast at hr
  linarith

/-- Outward rational slope `log₂(3/2) ≤ 584962500721156182 / 10^18`. -/
lemma log3_div_log2_sub_one_le :
    Real.log 3 / Real.log 2 - 1 ≤ (584962500721156182 : ℝ) / 10 ^ 18 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_sub_one hl2.ne', div_le_div_iff₀ hl2 (by positivity)]
  linarith [Collatz.Cycles.log_two_gt, Collatz.Cycles.log_three_lt]

/-- Outward slack per leg above `2^71`: `log₂(1 + (2/3) / 2^71) ≤ 10^{-18}`. -/
lemma height_slack_71_le :
    Real.log (1 + (2 / 3 : ℝ) / 2 ^ 71) / Real.log 2 ≤ 1 / 10 ^ 18 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_div_iff₀ hl2 (by positivity)]
  have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (2 / 3 : ℝ) / 2 ^ 71)
  have h2 : (2 / 3 : ℝ) < Real.log 2 := by linarith [Collatz.Cycles.log_two_gt]
  have h3 : ((2 / 3 : ℝ) / 2 ^ 71) * 10 ^ 18 ≤ 2 / 3 := by norm_num
  linarith

/-- Outward slack per leg above `2^23`: `log₂(1 + (2/3) / 2^23) ≤ 171982650873 / 10^18`. -/
theorem height_slack_23_le :
    Real.log (1 + (2 / 3 : ℝ) / 2 ^ 23) / Real.log 2 ≤ 171982650873 / 10 ^ 18 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_div_iff₀ hl2 (by positivity)]
  have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (2 / 3 : ℝ) / 2 ^ 23)
  have h2 := Collatz.Cycles.log_two_gt
  have h3 : ((2 / 3 : ℝ) / 2 ^ 23) * 10 ^ 18 ≤
      171982650873 * ((69314718055994530941723212145817 : ℝ) / 10 ^ 32) := by
    norm_num
  linarith

/-- Outward slack per leg above `2^25`: `log₂(1 + (2/3) / 2^25) ≤ 28663775144 / 10^18`. -/
theorem height_slack_25_le :
    Real.log (1 + (2 / 3 : ℝ) / 2 ^ 25) / Real.log 2 ≤ 28663775144 / 10 ^ 18 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_div_iff₀ hl2 (by positivity)]
  have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (2 / 3 : ℝ) / 2 ^ 25)
  have h2 := Collatz.Cycles.log_two_gt
  have h3 : ((2 / 3 : ℝ) / 2 ^ 25) * 10 ^ 18 ≤
      28663775144 * ((69314718055994530941723212145817 : ℝ) / 10 ^ 32) := by
    norm_num
  linarith

/-- Outward slack per leg above `2^26`: `log₂(1 + (2/3) / 2^26) ≤ 14331887572 / 10^18`. -/
theorem height_slack_26_le :
    Real.log (1 + (2 / 3 : ℝ) / 2 ^ 26) / Real.log 2 ≤ 14331887572 / 10 ^ 18 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_div_iff₀ hl2 (by positivity)]
  have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (2 / 3 : ℝ) / 2 ^ 26)
  have h2 := Collatz.Cycles.log_two_gt
  have h3 : ((2 / 3 : ℝ) / 2 ^ 26) * 10 ^ 18 ≤
      14331887572 * ((69314718055994530941723212145817 : ℝ) / 10 ^ 32) := by
    norm_num
  linarith

/-- Unimodular Farey neighbors `p/q < log₂ 3 < r/s` (`r*q = p*s + 1`) bound
`P * log 2 - K * log 3` from below by `r * log 2 - s * log 3` for all `0 < K < q + s`. -/
theorem farey_lower_bound {p q r s K P : ℕ}
    (hdet : r * q = p * s + 1)
    (hK : 0 < K) (hKlt : K < q + s)
    (hleft : (p : ℝ) * Real.log 2 < (q : ℝ) * Real.log 3)
    (hright : 0 < (r : ℝ) * Real.log 2 - (s : ℝ) * Real.log 3)
    (hpos : 0 < (P : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) :
    (r : ℝ) * Real.log 2 - (s : ℝ) * Real.log 3 ≤
      (P : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq_pos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h0 | hq
    · subst h0; simp at hdet
    · exact hq
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq_pos
  have hpK : p * K < q * P := by
    by_contra h
    have h' : (q : ℝ) * P ≤ (p : ℝ) * K := by exact_mod_cast Nat.le_of_not_lt h
    nlinarith [mul_lt_mul_of_pos_left hleft hK', mul_le_mul_of_nonneg_right h' hl2.le,
      mul_pos hq' hpos]
  let i : ℤ := (r : ℤ) * K - (s : ℤ) * P
  let j : ℤ := (q : ℤ) * P - (p : ℤ) * K
  have hdetZ : (r : ℤ) * q - (p : ℤ) * s = 1 := by
    have : ((r * q : ℕ) : ℤ) = ((p * s + 1 : ℕ) : ℤ) := congrArg Nat.cast hdet
    push_cast at this
    linarith
  have hKZ : i * (q : ℤ) + j * (s : ℤ) = (K : ℤ) := by
    dsimp [i, j]
    linear_combination (K : ℤ) * hdetZ
  have hPZ : i * (p : ℤ) + j * (r : ℤ) = (P : ℤ) := by
    dsimp [i, j]
    linear_combination (P : ℤ) * hdetZ
  have hj1 : (1 : ℤ) ≤ j := by
    dsimp [j]
    have : ((p * K : ℕ) : ℤ) < ((q * P : ℕ) : ℤ) := by exact_mod_cast hpK
    push_cast at this
    omega
  have hi0 : i ≤ 0 := by
    by_contra h
    have hi1 : (1 : ℤ) ≤ i := by omega
    have hqs : (q : ℤ) + (s : ℤ) ≤ (K : ℤ) := by
      have h1 := mul_le_mul_of_nonneg_right hi1 (Int.natCast_nonneg q)
      have h2 := mul_le_mul_of_nonneg_right hj1 (Int.natCast_nonneg s)
      linarith
    have hltZ : (K : ℤ) < (q : ℤ) + (s : ℤ) := by exact_mod_cast hKlt
    omega
  have hKR : (K : ℝ) = (i : ℝ) * q + (j : ℝ) * s := by exact_mod_cast hKZ.symm
  have hPR : (P : ℝ) = (i : ℝ) * p + (j : ℝ) * r := by exact_mod_cast hPZ.symm
  have hiR : (i : ℝ) ≤ 0 := by exact_mod_cast hi0
  have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  have hdecomp : (P : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 =
      (i : ℝ) * ((p : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3) +
        (j : ℝ) * ((r : ℝ) * Real.log 2 - (s : ℝ) * Real.log 3) := by
    rw [hPR, hKR]; ring
  have hterm1 : 0 ≤ (i : ℝ) * ((p : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3) :=
    mul_nonneg_of_nonpos_of_nonpos hiR (by linarith)
  have hterm2 : (r : ℝ) * Real.log 2 - (s : ℝ) * Real.log 3 ≤
      (j : ℝ) * ((r : ℝ) * Real.log 2 - (s : ℝ) * Real.log 3) := by
    nlinarith
  linarith

/-- One Farey interval `[a, b]` with unimodular neighbors `(p, q, r, s)`. -/
structure FareyRow where
  a : ℕ
  b : ℕ
  p : ℕ
  q : ℕ
  r : ℕ
  s : ℕ
deriving DecidableEq, Repr

/-- Certified rational lower bound on `P * log 2 - K * log 3` across `[row.a, row.b]`. -/
def FareyRow.lowerQ (row : FareyRow) : ℚ :=
  (row.r : ℚ) * log2_lo - (row.s : ℚ) * log3_hi

/-- Kernel-checkable validity predicate for a `FareyRow`. -/
def FareyRow.valid (row : FareyRow) : Bool :=
  decide (0 < row.a ∧ row.a ≤ row.b ∧ row.r * row.q = row.p * row.s + 1 ∧
    row.b < row.q + row.s ∧
    (row.p : ℚ) * log2_hi < (row.q : ℚ) * log3_lo ∧
    (row.s : ℚ) * log3_hi < (row.r : ℚ) * log2_lo)

theorem FareyRow.lower_lt {row : FareyRow} (hv : row.valid = true)
    {K P : ℕ} (ha : row.a ≤ K) (hb : K ≤ row.b)
    (hpos : 0 < (P : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) :
    ((row.lowerQ : ℚ) : ℝ) < (P : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
  obtain ⟨ha0, _, hdet, hblt, hleftQ, hrightQ⟩ := of_decide_eq_true hv
  have hr_pos : 0 < row.r := by
    rcases Nat.eq_zero_or_pos row.r with h0 | hr
    · rw [h0, zero_mul] at hdet; omega
    · exact hr
  have hleftR : (row.p : ℝ) * Real.log 2 < (row.q : ℝ) * Real.log 3 := by
    have hqR : ((row.p : ℚ) * log2_hi : ℝ) < ((row.q : ℚ) * log3_lo : ℝ) := by
      exact_mod_cast hleftQ
    have hp_le : (row.p : ℝ) * Real.log 2 ≤ (row.p : ℝ) * (log2_hi : ℝ) :=
      mul_le_mul_of_nonneg_left log2_lt.le (Nat.cast_nonneg _)
    have hq_le : (row.q : ℝ) * (log3_lo : ℝ) ≤ (row.q : ℝ) * Real.log 3 :=
      mul_le_mul_of_nonneg_left log3_gt.le (Nat.cast_nonneg _)
    push_cast at hqR
    linarith
  have hlow_lt : ((row.lowerQ : ℚ) : ℝ) <
      (row.r : ℝ) * Real.log 2 - (row.s : ℝ) * Real.log 3 := by
    unfold FareyRow.lowerQ
    push_cast
    have hr' : (0 : ℝ) < row.r := by exact_mod_cast hr_pos
    have h1 : (row.r : ℝ) * (log2_lo : ℝ) < (row.r : ℝ) * Real.log 2 :=
      mul_lt_mul_of_pos_left log2_gt hr'
    have h2 : (row.s : ℝ) * Real.log 3 ≤ (row.s : ℝ) * (log3_hi : ℝ) :=
      mul_le_mul_of_nonneg_left log3_lt.le (Nat.cast_nonneg _)
    linarith
  have hlow_pos : (0 : ℝ) < ((row.lowerQ : ℚ) : ℝ) := by
    unfold FareyRow.lowerQ
    have : (0 : ℚ) < (row.r : ℚ) * log2_lo - (row.s : ℚ) * log3_hi := sub_pos.mpr hrightQ
    exact_mod_cast this
  have hrightR : 0 < (row.r : ℝ) * Real.log 2 - (row.s : ℝ) * Real.log 3 :=
    lt_trans hlow_pos hlow_lt
  exact lt_of_lt_of_le hlow_lt
    (farey_lower_bound hdet (lt_of_lt_of_le ha0 ha) (lt_of_le_of_lt hb hblt)
      hleftR hrightR hpos)

end MCycles
end Collatz
