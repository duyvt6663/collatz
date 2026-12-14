import Collatz.WindowPacked

/-!
The packed computation in WindowPacked uses 136-bit radix digits.
Only a congruence is needed at intermediate stages. We bound the final
representative strictly below the modulus before extracting its top digit.
-/
namespace Collatz.Cycles.Window.Packed
open Finset

lemma Dpos : 0 < D := by decide +kernel

private def series (n : ℕ) := ∑ i ∈ range n, (i+1)*D^i

lemma ramp_eq (n : ℕ) : ramp n = series n := by
  have h : series n * (D-1)^2 + D^n = n*(D-1)*D^n + 1 := by
    induction n with
    | zero => simp [series]
    | succ n ih =>
      unfold series at *
      rw [sum_range_succ, pow_succ D n]
      have hd : D = (D-1)+1 := by have := Dpos; omega
      generalize D-1 = a at *
      have e : (n+1)*(D^n)*((a:ℕ)^2) + D^n * D + n*a*D^n + 1 =
          (n+1)*a*(D^n*D) + 1 + D^n := by rw [hd]; ring
      rw [add_mul]
      omega
  unfold ramp
  rw [← h,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by decide +kernel : 0 < (D-1)^2)]

lemma ramp_mod {b c : ℕ} (h : b ≤ c) : ramp c ≡ ramp b [MOD D^b] := by
  rw [ramp_eq,ramp_eq]
  induction c, h using Nat.le_induction with
  | base => exact Nat.ModEq.refl _
  | succ c hc ih =>
    unfold series
    rw [sum_range_succ]
    exact (Nat.add_modEq_left_iff.mpr
      (dvd_mul_of_dvd_right (pow_dvd_pow D hc) _)).trans ih

lemma ramp_bounds (b : ℕ) (hb : b < D) :
    b * D^b ≤ D * ramp b ∧ D * ramp b ≤ (b+1)*D^b := by
  rw [ramp_eq]
  unfold series
  induction b with
  | zero => simp
  | succ b ih =>
    obtain ⟨_,e⟩ := ih (by omega)
    rw [sum_range_succ, mul_add, pow_succ, show D * ((b+1)*D^b) = (b+1)*(D^b*D) by ring]
    have he := Nat.mul_le_mul_right (D^b) hb.le
    rw [mul_comm D] at he
    constructor
    · omega
    rw [Nat.succ_mul (b+1)]
    omega

/-- After convolution with the ramp, a representative modulo D^b
has leading digit at least f and is bounded by K digit units. -/
def Holds (b p f K : ℕ) : Prop :=
  ∃ y, y ≡ p * ramp b [MOD D^b] ∧ f * D^b ≤ D*y ∧ D*y ≤ K*D^b

namespace Holds
variable {b p f K : ℕ}

lemma changePoly {v : ℕ} (e : p ≡ v [MOD D^b]) (h : Holds b p f K) : Holds b v f K := by
  obtain ⟨y,he,a,c⟩ := h
  exact ⟨y,he.trans (e.mul_right _),a,c⟩

lemma weaken {L : ℕ} (e : K ≤ L) (h : Holds b p f K) : Holds b p f L := by
  obtain ⟨y,he,a,c⟩ := h
  exact ⟨y,he,a,c.trans (Nat.mul_le_mul_right _ e)⟩

lemma add {p' f' K' : ℕ} (a : Holds b p f K) (c : Holds b p' f' K') :
    Holds b (p+p') (f+f') (K+K') := by
  obtain ⟨y,he,hy,hy'⟩ := a
  obtain ⟨z,hz,hz',hz''⟩ := c
  refine ⟨y+z, by rw [add_mul]; exact he.add hz, ?_, ?_⟩ <;>
    rw [add_mul,mul_add] <;> omega

lemma sum (n : ℕ) (u v L : ℕ → ℕ) (h : ∀ i < n, Holds b (u i) (v i) (L i)) :
    Holds b (sigma u n) (sigma v n) (sigma L n) := by
  induction n with
  | zero => exact ⟨0, by simp [sigma,Nat.ModEq]⟩
  | succ n ih =>
    simp only [sigma]
    exact (ih fun i hi => h i (by omega)).add (h n (by omega))

lemma delay {e : ℕ} (h : Holds (b-e) p f K) : Holds b (p * D^e) f K := by
  obtain ⟨y,he,a,c⟩ := h
  rcases le_total e b with hl|hl
  · have hr := ramp_mod (Nat.sub_le b e)
    have hm := (he.trans (hr.symm.mul_left p)).mul_right' (D^e)
    rw [← pow_add, Nat.sub_add_cancel hl, mul_right_comm p] at hm
    refine ⟨y*D^e, hm, ?_, ?_⟩
    · have h' := Nat.mul_le_mul_right (D^e) a
      rwa [mul_assoc,← pow_add,Nat.sub_add_cancel hl,mul_assoc D] at h'
    have h' := Nat.mul_le_mul_right (D^e) c
    rwa [mul_assoc,mul_assoc K,← pow_add,Nat.sub_add_cancel hl] at h'
  rw [Nat.sub_eq_zero_of_le hl,pow_zero,mul_one] at a c
  exact ⟨y*D^b, by
    apply Nat.ModEq.trans (dvd_mul_left (D^b) y).modEq_zero_nat
    exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow D hl) _) _).zero_modEq_nat,
    by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ a,
    by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ c⟩

lemma extract (h : Holds b p f K) (hk : K < D) :
    f ≤ (p * ramp b % D^b * D) >>> (bits*b) := by
  obtain ⟨y,he,a,c⟩ := h
  have hy : y < D^b := by
    apply lt_of_mul_lt_mul_left _ Dpos.le
    exact c.trans_lt (Nat.mul_lt_mul_of_pos_right hk (pow_pos Dpos b))
  change y % D^b = _ at he
  rw [Nat.mod_eq_of_lt hy] at he
  rw [← he, Nat.shiftRight_eq_div_pow, pow_mul]
  exact (Nat.le_div_iff_mul_le (pow_pos Dpos b)).mpr (by rw [mul_comm y]; exact a)

end Holds
end Collatz.Cycles.Window.Packed
