import Collatz.RiseCapsShort.ChainC028

/-!
# Zero-Mathlib Kernel Certificate `ChainC029` (R3 325 rows [6] (7 rects))
-/

namespace Collatz.RiseCapsShort.ChainC029

open Collatz.RiseCapsKernel

private theorem cr_325_b6_r6_5 : checkR3Rect16 325 340 5 5 true 5 5 true 94 114 81 101 10 = true := by decide +kernel
private theorem cr_325_b6_r6_6 : checkR3Rect16 325 340 5 5 true 5 5 true 94 114 101 122 10 = true := by decide +kernel
private theorem cr_325_b6_r6_7 : checkR3Rect16 325 340 5 5 true 5 5 true 94 114 122 145 10 = true := by decide +kernel
private theorem cr_325_b6_r6_8 : checkR3Rect16 325 340 5 5 true 5 5 true 94 114 145 171 10 = true := by decide +kernel
private theorem cr_325_b6_r6_9 : checkR3Rect16 325 340 5 5 true 5 5 true 94 114 171 203 10 = true := by decide +kernel
private theorem cr_325_b6_r6_10 : checkR3Rect16 325 340 5 5 true 5 5 true 94 114 203 243 10 = true := by decide +kernel
private theorem cr_325_b6_r6_11 : checkR3Rect16 325 340 5 5 true 5 5 true 94 114 243 340 10 = true := by decide +kernel
theorem cert_r3_325_b6_r6 : CertRect3 325 340 5 5 true 5 5 true 94 114 0 340 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 94) (ahi := 114) (slo := 0) (shi := 15) rfl) (CertRect3.joinS (CertRect3.vacuous (alo := 94) (ahi := 114) (slo := 15) (shi := 30) rfl) (CertRect3.vacuous (alo := 94) (ahi := 114) (slo := 30) (shi := 46) rfl))) (CertRect3.joinS (CertRect3.vacuous (alo := 94) (ahi := 114) (slo := 46) (shi := 63) rfl) (CertRect3.joinS (CertRect3.vacuous (alo := 94) (ahi := 114) (slo := 63) (shi := 81) rfl) (CertRect3.leaf cr_325_b6_r6_5)))) (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_325_b6_r6_6) (CertRect3.joinS (CertRect3.leaf cr_325_b6_r6_7) (CertRect3.leaf cr_325_b6_r6_8))) (CertRect3.joinS (CertRect3.leaf cr_325_b6_r6_9) (CertRect3.joinS (CertRect3.leaf cr_325_b6_r6_10) (CertRect3.leaf cr_325_b6_r6_11)))))

end Collatz.RiseCapsShort.ChainC029
