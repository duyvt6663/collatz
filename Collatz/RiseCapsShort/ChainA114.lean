import Collatz.RiseCapsShort.ChainA113

/-!
# Zero-Mathlib Kernel Certificate `ChainA114` (R3 203 rows [2] (7 rects))
-/

namespace Collatz.RiseCapsShort.ChainA114

open Collatz.RiseCapsKernel

private theorem cr_203_b2_r2_1 : checkR3Rect16 203 216 5 5 true 5 5 true 27 42 15 30 9 = true := by decide +kernel
private theorem cr_203_b2_r2_2 : checkR3Rect16 203 216 5 5 true 5 5 true 27 42 30 46 9 = true := by decide +kernel
private theorem cr_203_b2_r2_3 : checkR3Rect16 203 216 5 5 true 5 5 true 27 42 46 64 9 = true := by decide +kernel
private theorem cr_203_b2_r2_4 : checkR3Rect16 203 216 5 5 true 5 5 true 27 42 64 85 9 = true := by decide +kernel
private theorem cr_203_b2_r2_5 : checkR3Rect16 203 216 5 5 true 5 5 true 27 42 85 109 9 = true := by decide +kernel
private theorem cr_203_b2_r2_6 : checkR3Rect16 203 216 5 5 true 5 5 true 27 42 109 141 9 = true := by decide +kernel
private theorem cr_203_b2_r2_7 : checkR3Rect16 203 216 5 5 true 5 5 true 27 42 141 216 9 = true := by decide +kernel
theorem cert_r3_203_b2_r2 : CertRect3 203 216 5 5 true 5 5 true 27 42 0 216 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 27) (ahi := 42) (slo := 0) (shi := 15) rfl) (CertRect3.leaf cr_203_b2_r2_1)) (CertRect3.joinS (CertRect3.leaf cr_203_b2_r2_2) (CertRect3.leaf cr_203_b2_r2_3))) (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_203_b2_r2_4) (CertRect3.leaf cr_203_b2_r2_5)) (CertRect3.joinS (CertRect3.leaf cr_203_b2_r2_6) (CertRect3.leaf cr_203_b2_r2_7))))

end Collatz.RiseCapsShort.ChainA114
