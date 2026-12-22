import Collatz.RiseCapsShort.ChainB016

/-!
# Zero-Mathlib Kernel Certificate `ChainB017` (R3 325 rows [5] (8 rects))
-/

namespace Collatz.RiseCapsShort.ChainB017

open Collatz.RiseCapsKernel

private theorem cr_325_b5_r5_4 : checkR3Rect16 325 340 5 5 true 5 5 true 76 94 63 81 10 = true := by decide +kernel
private theorem cr_325_b5_r5_5 : checkR3Rect16 325 340 5 5 true 5 5 true 76 94 81 101 10 = true := by decide +kernel
private theorem cr_325_b5_r5_6 : checkR3Rect16 325 340 5 5 true 5 5 true 76 94 101 122 10 = true := by decide +kernel
private theorem cr_325_b5_r5_7 : checkR3Rect16 325 340 5 5 true 5 5 true 76 94 122 145 10 = true := by decide +kernel
private theorem cr_325_b5_r5_8 : checkR3Rect16 325 340 5 5 true 5 5 true 76 94 145 171 10 = true := by decide +kernel
private theorem cr_325_b5_r5_9 : checkR3Rect16 325 340 5 5 true 5 5 true 76 94 171 203 10 = true := by decide +kernel
private theorem cr_325_b5_r5_10 : checkR3Rect16 325 340 5 5 true 5 5 true 76 94 203 243 10 = true := by decide +kernel
private theorem cr_325_b5_r5_11 : checkR3Rect16 325 340 5 5 true 5 5 true 76 94 243 340 10 = true := by decide +kernel
theorem cert_r3_325_b5_r5 : CertRect3 325 340 5 5 true 5 5 true 76 94 0 340 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 76) (ahi := 94) (slo := 0) (shi := 15) rfl) (CertRect3.joinS (CertRect3.vacuous (alo := 76) (ahi := 94) (slo := 15) (shi := 30) rfl) (CertRect3.vacuous (alo := 76) (ahi := 94) (slo := 30) (shi := 46) rfl))) (CertRect3.joinS (CertRect3.vacuous (alo := 76) (ahi := 94) (slo := 46) (shi := 63) rfl) (CertRect3.joinS (CertRect3.leaf cr_325_b5_r5_4) (CertRect3.leaf cr_325_b5_r5_5)))) (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_325_b5_r5_6) (CertRect3.joinS (CertRect3.leaf cr_325_b5_r5_7) (CertRect3.leaf cr_325_b5_r5_8))) (CertRect3.joinS (CertRect3.leaf cr_325_b5_r5_9) (CertRect3.joinS (CertRect3.leaf cr_325_b5_r5_10) (CertRect3.leaf cr_325_b5_r5_11)))))

end Collatz.RiseCapsShort.ChainB017
