import Collatz.RiseCapsShort.ChainA015

/-!
# Zero-Mathlib Kernel Certificate `ChainA016` (R3 325 rows [3] (10 rects))
-/

namespace Collatz.RiseCapsShort.ChainA016

open Collatz.RiseCapsKernel

private theorem cr_325_b3_r3_2 : checkR3Rect16 325 340 5 5 true 5 5 true 43 59 30 46 10 = true := by decide +kernel
private theorem cr_325_b3_r3_3 : checkR3Rect16 325 340 5 5 true 5 5 true 43 59 46 63 10 = true := by decide +kernel
private theorem cr_325_b3_r3_4 : checkR3Rect16 325 340 5 5 true 5 5 true 43 59 63 81 10 = true := by decide +kernel
private theorem cr_325_b3_r3_5 : checkR3Rect16 325 340 5 5 true 5 5 true 43 59 81 101 10 = true := by decide +kernel
private theorem cr_325_b3_r3_6 : checkR3Rect16 325 340 5 5 true 5 5 true 43 59 101 122 10 = true := by decide +kernel
private theorem cr_325_b3_r3_7 : checkR3Rect16 325 340 5 5 true 5 5 true 43 59 122 145 10 = true := by decide +kernel
private theorem cr_325_b3_r3_8 : checkR3Rect16 325 340 5 5 true 5 5 true 43 59 145 171 10 = true := by decide +kernel
private theorem cr_325_b3_r3_9 : checkR3Rect16 325 340 5 5 true 5 5 true 43 59 171 203 10 = true := by decide +kernel
private theorem cr_325_b3_r3_10 : checkR3Rect16 325 340 5 5 true 5 5 true 43 59 203 243 10 = true := by decide +kernel
private theorem cr_325_b3_r3_11 : checkR3Rect16 325 340 5 5 true 5 5 true 43 59 243 340 10 = true := by decide +kernel
theorem cert_r3_325_b3_r3 : CertRect3 325 340 5 5 true 5 5 true 43 59 0 340 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 43) (ahi := 59) (slo := 0) (shi := 15) rfl) (CertRect3.joinS (CertRect3.vacuous (alo := 43) (ahi := 59) (slo := 15) (shi := 30) rfl) (CertRect3.leaf cr_325_b3_r3_2))) (CertRect3.joinS (CertRect3.leaf cr_325_b3_r3_3) (CertRect3.joinS (CertRect3.leaf cr_325_b3_r3_4) (CertRect3.leaf cr_325_b3_r3_5)))) (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_325_b3_r3_6) (CertRect3.joinS (CertRect3.leaf cr_325_b3_r3_7) (CertRect3.leaf cr_325_b3_r3_8))) (CertRect3.joinS (CertRect3.leaf cr_325_b3_r3_9) (CertRect3.joinS (CertRect3.leaf cr_325_b3_r3_10) (CertRect3.leaf cr_325_b3_r3_11)))))

end Collatz.RiseCapsShort.ChainA016
