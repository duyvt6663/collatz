import Collatz.RiseCapsShort.ChainB014

/-!
# Zero-Mathlib Kernel Certificate `ChainB015` (R3 325 rows [2] (11 rects))
-/

namespace Collatz.RiseCapsShort.ChainB015

open Collatz.RiseCapsKernel

private theorem cr_325_b2_r2_1 : checkR3Rect16 325 340 5 5 true 5 5 true 28 43 15 30 10 = true := by decide +kernel
private theorem cr_325_b2_r2_2 : checkR3Rect16 325 340 5 5 true 5 5 true 28 43 30 46 10 = true := by decide +kernel
private theorem cr_325_b2_r2_3 : checkR3Rect16 325 340 5 5 true 5 5 true 28 43 46 63 10 = true := by decide +kernel
private theorem cr_325_b2_r2_4 : checkR3Rect16 325 340 5 5 true 5 5 true 28 43 63 81 10 = true := by decide +kernel
private theorem cr_325_b2_r2_5 : checkR3Rect16 325 340 5 5 true 5 5 true 28 43 81 101 10 = true := by decide +kernel
private theorem cr_325_b2_r2_6 : checkR3Rect16 325 340 5 5 true 5 5 true 28 43 101 122 10 = true := by decide +kernel
private theorem cr_325_b2_r2_7 : checkR3Rect16 325 340 5 5 true 5 5 true 28 43 122 145 10 = true := by decide +kernel
private theorem cr_325_b2_r2_8 : checkR3Rect16 325 340 5 5 true 5 5 true 28 43 145 171 10 = true := by decide +kernel
private theorem cr_325_b2_r2_9 : checkR3Rect16 325 340 5 5 true 5 5 true 28 43 171 203 10 = true := by decide +kernel
private theorem cr_325_b2_r2_10 : checkR3Rect16 325 340 5 5 true 5 5 true 28 43 203 243 10 = true := by decide +kernel
private theorem cr_325_b2_r2_11 : checkR3Rect16 325 340 5 5 true 5 5 true 28 43 243 340 10 = true := by decide +kernel
theorem cert_r3_325_b2_r2 : CertRect3 325 340 5 5 true 5 5 true 28 43 0 340 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 28) (ahi := 43) (slo := 0) (shi := 15) rfl) (CertRect3.joinS (CertRect3.leaf cr_325_b2_r2_1) (CertRect3.leaf cr_325_b2_r2_2))) (CertRect3.joinS (CertRect3.leaf cr_325_b2_r2_3) (CertRect3.joinS (CertRect3.leaf cr_325_b2_r2_4) (CertRect3.leaf cr_325_b2_r2_5)))) (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_325_b2_r2_6) (CertRect3.joinS (CertRect3.leaf cr_325_b2_r2_7) (CertRect3.leaf cr_325_b2_r2_8))) (CertRect3.joinS (CertRect3.leaf cr_325_b2_r2_9) (CertRect3.joinS (CertRect3.leaf cr_325_b2_r2_10) (CertRect3.leaf cr_325_b2_r2_11)))))

end Collatz.RiseCapsShort.ChainB015
