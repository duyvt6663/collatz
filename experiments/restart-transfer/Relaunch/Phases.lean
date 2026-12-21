import Relaunch.Budget

/-! Reconstruction of one Fourier frequency from the integer increments in a
    block. The moduli, multipliers and numerators can use either base. -/
namespace Collatz.RestartStudy.Packet
open Finset

/-- The numerator b i represents a phase b i / d i. If the previous
    denominator is w i times the next, this says that the integer
    increment f i * phase (i+1) - w i * phase i is k i. -/
def PhaseRecord (n : ℕ) (d f b k : ℕ → ℤ) : Prop :=
  ∀ i < n, f i * b (i+1) - b i = k i * d (i+1)

variable {n : ℕ} {d f b c s k : ℕ → ℤ} {h g : ℤ}

/-- A compatible sequence of residue lifts supplies integer increments. -/
theorem phase_record
    (positive : ∀ i < n, 0 < d (i+1))
    (divide : ∀ i < n, d (i+1) ∣ d i)
    (prime : ∀ i < n, (d (i+1)).gcd (s i) = 1)
    (update : ∀ i < n, s (i+1) = s i * f i)
    (lift : ∀ i ≤ n, h ≡ s i * b i [ZMOD d i]) :
    ∃ k, PhaseRecord n d f b k := by
  refine ⟨fun i => (f i * b (i+1) - b i) / d (i+1), ?_⟩
  intro i l
  have e := (Int.ModEq.of_dvd (divide i l) (lift i (by omega))).symm.trans
    (lift (i+1) l)
  rw [update i l, mul_assoc] at e
  have u := Int.ModEq.cancel_left_div_gcd (positive i l) e
  rw [prime i l] at u
  norm_num only [Nat.cast_one, Int.ediv_one] at u
  exact (Int.ediv_mul_cancel (Int.modEq_iff_dvd.mp u)).symm

/-- The inactive edges in the pair argument have zero increment. -/
theorem phase_quiet {a z D w F t : ℤ}
    (mult : |F| ≤ 81) (cap : w ≤ 64)
    (left : 146 * |a| < w * D) (right : 146 * |z| < D)
    (step : F * z - a = t * D) : t = 0 := by
  have pos := abs_nonneg z
  have x : 146 * |a| < 64 * D :=
    left.trans_le (mul_le_mul_of_nonneg_right cap (by omega))
  have y : |F * z| ≤ 81 * |z| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right mult (abs_nonneg _)
  have u : |F * z - a| < D := by
    have q := abs_sub (F*z) a
    omega
  have v := Int.eq_zero_of_abs_lt_dvd (show D ∣ F*z - a from by
    rw [step]; exact dvd_mul_left _ _) u
  exact (mul_eq_zero.mp (step.symm.trans v)).resolve_right (by omega)

/-- Two equal records give an exact relation even in short blocks. -/
theorem PhaseRecord.telescope (p : PhaseRecord n d f b k) (q : PhaseRecord n d f c k) :
    b 0 - c 0 = (∏ i ∈ range n, f i) * (b n - c n) := by
  induction n with
  | zero => simp
  | succ j ih =>
    have e : b j - c j = f j * (b (j+1) - c (j+1)) := by
      linear_combination q j (by omega) - p j (by omega)
    rw [ih (fun i l => p i (by omega)) (fun i l => q i (by omega)),
      prod_range_succ, mul_assoc, ← e]

/-- Once the product is large enough, centred numerators with equal
    records determine the same initial frequency in a short range. -/
theorem PhaseRecord.reconstruct (p : PhaseRecord n d f b k) (q : PhaseRecord n d f c k)
    (large : d 0 ≤ ∏ i ∈ range n, f i) (rangeB : |b 0 - c 0| < d 0)
    {unit : ℤ} (first : h ≡ unit * b 0 [ZMOD d 0]) (second : g ≡ unit * c 0 [ZMOD d 0])
    (rangeH : |h - g| < d 0) : h = g := by
  have z := Int.eq_zero_of_abs_lt_dvd ⟨_, p.telescope q⟩ (rangeB.trans_le large)
  rw [sub_eq_zero.mp z] at first
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd
    (Int.modEq_iff_dvd.mp (second.trans first.symm)) rangeH)

end Collatz.RestartStudy.Packet
