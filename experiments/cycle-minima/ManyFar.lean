import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Certify a positive lower bound on D log 2 - K log 3 by comparing
    the rational slope D/K against a single rational p/q. -/
namespace ManyRise

/-- A pair of integer computations encloses p log 2 - q log 3. -/
theorem integer_window (p q A B : ℕ) (ha : 0 < A) (hb : 0 < B)
    (lo : 3^q*A + 2^p < 2^p*A) (hi : 2^p*B < 3^q*B + 3^q) :
    1/(A:ℝ) < (p:ℝ)*Real.log 2 - (q:ℝ)*Real.log 3 ∧
    (p:ℝ)*Real.log 2 - (q:ℝ)*Real.log 3 < 1/(B:ℝ) := by
  have ha' : (0:ℝ) < A := by exact_mod_cast ha
  have hb' : (0:ℝ) < B := by exact_mod_cast hb
  have h₁ : (0:ℝ) < 2^p := by positivity
  have h₂ : (0:ℝ) < 3^q := by positivity
  constructor
  · have h : (3:ℝ)^q*A + 2^p < 2^p*A := by exact_mod_cast lo
    have ht := Real.log_le_sub_one_of_pos (div_pos h₂ h₁)
    rw [Real.log_div h₂.ne' h₁.ne', Real.log_pow, Real.log_pow] at ht
    have hlt : (3:ℝ)^q/2^p - 1 < -(1/(A:ℝ)) := by
      field_simp
      linarith only [h]
    linarith only [ht, hlt]
  · have h : (2:ℝ)^p*B < 3^q*B + 3^q := by exact_mod_cast hi
    have ht := Real.log_le_sub_one_of_pos (div_pos h₁ h₂)
    rw [Real.log_div h₁.ne' h₂.ne', Real.log_pow, Real.log_pow] at ht
    apply ht.trans_lt
    field_simp
    linarith only [h]

/-- A rational comparison separates every positive form with 2*K ≤ B.
    The equality q*D = p*K is included using coprimality. -/
theorem separator (p q A B K D : ℕ) (hq : 0 < q) (hK : 0 < K)
    (hA : 2*q ≤ A) (hB : 2*K ≤ B) (cop : q.Coprime p)
    (lo : 3^q*A + 2^p < 2^p*A) (hi : 2^p*B < 3^q*B + 3^q)
    (hpos : 0 < (D:ℝ)*Real.log 2 - (K:ℝ)*Real.log 3) :
    1/(A:ℝ) < (D:ℝ)*Real.log 2 - (K:ℝ)*Real.log 3 := by
  let ε := (p:ℝ)*Real.log 2 - (q:ℝ)*Real.log 3
  let Λ := (D:ℝ)*Real.log 2 - (K:ℝ)*Real.log 3
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have ha : 0 < A := by omega
  have hb : 0 < B := by omega
  have ha' : (0:ℝ) < A := by exact_mod_cast ha
  have hb' : (0:ℝ) < B := by exact_mod_cast hb
  obtain ⟨hl, hu⟩ : 1/(A:ℝ) < ε ∧ ε < 1/(B:ℝ) := integer_window p q A B ha hb lo hi
  have he : 0 < ε := (one_div_pos.mpr ha').trans hl
  have hid : (q:ℝ)*Λ = ((q:ℝ)*D - (p:ℝ)*K)*Real.log 2 + (K:ℝ)*ε := by
    unfold Λ ε
    ring
  have hlog : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    linarith only [h]
  have hlog' : 0 ≤ Real.log 2 := by linarith only [hlog]
  change 1/(A:ℝ) < Λ
  apply (mul_lt_mul_iff_right₀ hq').mp
  rw [hid]
  rcases lt_trichotomy (q*D) (p*K) with h | h | h
  · have hneg : (q:ℝ)*D + 1 ≤ (p:ℝ)*K := by
      exact_mod_cast (show q*D+1 ≤ p*K by omega)
    have hleft := mul_le_mul_of_nonneg_right
      (show (q:ℝ)*D - (p:ℝ)*K ≤ -1 by linarith only [hneg]) hlog'
    have hright : (K:ℝ)*ε < 1/2 := by
      apply (mul_lt_mul_of_pos_left hu hK').trans_le
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hb' (by norm_num)]
      exact_mod_cast (show K*2 ≤ 1*B by omega)
    have hplus : 0 < (q:ℝ)*Λ := mul_pos hq' hpos
    exfalso
    linarith only [hid, hleft, hright, hplus, hlog]
  · have hqk : q ≤ K := Nat.le_of_dvd hK (cop.dvd_of_dvd_mul_left ⟨D, h.symm⟩)
    have hz : (q:ℝ)*D = (p:ℝ)*K := by exact_mod_cast h
    rw [hz, sub_self, zero_mul, zero_add]
    exact (mul_lt_mul_of_pos_left hl hq').trans_le
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hqk) he.le)
  · have hpos' : (p:ℝ)*K + 1 ≤ (q:ℝ)*D := by
      exact_mod_cast (show p*K+1 ≤ q*D by omega)
    have hleft := mul_le_mul_of_nonneg_right
      (show 1 ≤ (q:ℝ)*D - (p:ℝ)*K by linarith only [hpos']) hlog'
    have hsmall : (q:ℝ)*(1/A) ≤ 1/2 := by
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ ha' (by norm_num)]
      exact_mod_cast (show q*2 ≤ 1*A by omega)
    linarith only [hleft, hsmall, hlog, mul_pos hK' he]

set_option exponentiation.threshold 302000 in
theorem far_plus (K D : ℕ) (hK : 0 < K) (hlim : K ≤ 7750000)
    (hpos : 0 < (D:ℝ)*Real.log 2 - (K:ℝ)*Real.log 3) :
    1 / (16000000:ℝ) < (D:ℝ)*Real.log 2 - (K:ℝ)*Real.log 3 := by
  exact separator 301994 190537 16000000 15500000 K D (by decide) hK
    (by decide) (by omega) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hpos

theorem far (K D : ℕ) (hK : 0 < K) (hlim : K < 800000)
    (hpos : 0 < (D:ℝ)*Real.log 2 - (K:ℝ)*Real.log 3) :
    1 / (20000000:ℝ) < (D:ℝ)*Real.log 2 - (K:ℝ)*Real.log 3 := by
  exact lt_trans (by norm_num) (far_plus K D hK (by omega) hpos)

end ManyRise
