import Collatz.RiseCapsShort.ChainA014

/-!
# Zero-Mathlib Kernel Certificate `ChainA015` (R3 325 rows [1] (11 rects))
-/

namespace Collatz.RiseCapsShort.ChainA015

open Collatz.RiseCapsKernel

private theorem cr_325_b1_r1_1 : checkR3Rect16 325 340 5 5 true 5 5 true 14 28 15 30 10 = true := by decide +kernel
private theorem cr_325_b1_r1_2 : checkR3Rect16 325 340 5 5 true 5 5 true 14 28 30 46 10 = true := by decide +kernel
private theorem cr_325_b1_r1_3 : checkR3Rect16 325 340 5 5 true 5 5 true 14 28 46 63 10 = true := by decide +kernel
private theorem cr_325_b1_r1_4 : checkR3Rect16 325 340 5 5 true 5 5 true 14 28 63 81 10 = true := by decide +kernel
private theorem cr_325_b1_r1_5 : checkR3Rect16 325 340 5 5 true 5 5 true 14 28 81 101 10 = true := by decide +kernel
private theorem cr_325_b1_r1_6 : checkR3Rect16 325 340 5 5 true 5 5 true 14 28 101 122 10 = true := by decide +kernel
private theorem cr_325_b1_r1_7 : checkR3Rect16 325 340 5 5 true 5 5 true 14 28 122 145 10 = true := by decide +kernel
private theorem cr_325_b1_r1_8 : checkR3Rect16 325 340 5 5 true 5 5 true 14 28 145 171 10 = true := by decide +kernel
private theorem cr_325_b1_r1_9 : checkR3Rect16 325 340 5 5 true 5 5 true 14 28 171 203 10 = true := by decide +kernel
private theorem cr_325_b1_r1_10 : checkR3Rect16 325 340 5 5 true 5 5 true 14 28 203 243 10 = true := by decide +kernel
private theorem cr_325_b1_r1_11 : checkR3Rect16 325 340 5 5 true 5 5 true 14 28 243 340 10 = true := by decide +kernel
theorem cert_r3_325_b1_r1 : CertRect3 325 340 5 5 true 5 5 true 14 28 0 340 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 14) (ahi := 28) (slo := 0) (shi := 15) rfl) (CertRect3.joinS (CertRect3.leaf cr_325_b1_r1_1) (CertRect3.leaf cr_325_b1_r1_2))) (CertRect3.joinS (CertRect3.leaf cr_325_b1_r1_3) (CertRect3.joinS (CertRect3.leaf cr_325_b1_r1_4) (CertRect3.leaf cr_325_b1_r1_5)))) (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_325_b1_r1_6) (CertRect3.joinS (CertRect3.leaf cr_325_b1_r1_7) (CertRect3.leaf cr_325_b1_r1_8))) (CertRect3.joinS (CertRect3.leaf cr_325_b1_r1_9) (CertRect3.joinS (CertRect3.leaf cr_325_b1_r1_10) (CertRect3.leaf cr_325_b1_r1_11)))))

end Collatz.RiseCapsShort.ChainA015
