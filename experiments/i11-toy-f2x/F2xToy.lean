import Mathlib

/-!
# I11 toy: the Collatz analogue over F₂[x] (statements; see each declaration for its status)

Snapp–Tracy map `TP` (condensed): `f / x` if `x ∣ f`, else `((x + 1) f + 1) / x`.
Hicks–Mullen–Yucas–Zavislak map `C1` (uncondensed): `f / x` if `x ∣ f`, else `(x + 1) f + 1`.
Theorem (HMYZ, Amer. Math. Monthly 115 (2008) 615–622; Snapp–Tracy, JIS 11 (2008) Thm 2.1):
every nonzero `f` reaches `1`; under `C1` within `n² + 2n` steps, `n = deg f`.
-/

open Polynomial

namespace I11

/-- The condensed toy map on `F₂[x]` (`x ∣ f` iff the constant coefficient is `0`). -/
noncomputable def TP (f : (ZMod 2)[X]) : (ZMod 2)[X] :=
  if f.coeff 0 = 0 then f /ₘ X else ((X + 1) * f + 1) /ₘ X

/-- The uncondensed toy map `C₁` of Hicks–Mullen–Yucas–Zavislak. -/
noncomputable def C1 (f : (ZMod 2)[X]) : (ZMod 2)[X] :=
  if f.coeff 0 = 0 then f /ₘ X else (X + 1) * f + 1

/-- The one property that makes termination easy: the toy map never raises the degree.
(Proved below, no sorry.) -/
theorem natDegree_TP_le (f : (ZMod 2)[X]) : (TP f).natDegree ≤ f.natDegree := by
  unfold TP
  split_ifs
  · rw [natDegree_divByMonic _ monic_X]; omega
  · rw [natDegree_divByMonic _ monic_X, natDegree_X]
    have h1 : (X + 1 : (ZMod 2)[X]).natDegree ≤ 1 := by compute_degree
    have h2 : ((X + 1 : (ZMod 2)[X]) * f).natDegree ≤ 1 + f.natDegree :=
      natDegree_mul_le.trans (by omega)
    have h3 := natDegree_add_le ((X + 1 : (ZMod 2)[X]) * f) 1
    rw [natDegree_one] at h3
    omega

/-- **HMYZ (2008), known; NOT proved here.** Every nonzero polynomial reaches `1` under `C₁`
within `n² + 2n` steps. -/
theorem C1_reaches_one (f : (ZMod 2)[X]) (hf : f ≠ 0) :
    ∃ k ≤ f.natDegree ^ 2 + 2 * f.natDegree, C1^[k] f = 1 := by
  sorry

/-- **Condensed form; NOT proved here.** The step-by-step proof in RESULT.md gives `(n² + 3n) / 2`. -/
theorem TP_reaches_one (f : (ZMod 2)[X]) (hf : f ≠ 0) :
    ∃ k ≤ (f.natDegree ^ 2 + 3 * f.natDegree) / 2, TP^[k] f = 1 := by
  sorry

end I11
