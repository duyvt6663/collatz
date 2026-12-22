import Collatz.RiseCapsShort.ChainB013

/-!
# Zero-Mathlib Kernel Certificate `ChainB014` (R3 325 rows [0] (12 rects))
-/

namespace Collatz.RiseCapsShort.ChainB014

open Collatz.RiseCapsKernel

private theorem cr_325_b0_r0_0 : checkR3Rect16 325 340 5 5 true 5 5 true 0 14 0 15 10 = true := by decide +kernel
private theorem cr_325_b0_r0_1 : checkR3Rect16 325 340 5 5 true 5 5 true 0 14 15 30 10 = true := by decide +kernel
private theorem cr_325_b0_r0_2 : checkR3Rect16 325 340 5 5 true 5 5 true 0 14 30 46 10 = true := by decide +kernel
private theorem cr_325_b0_r0_3 : checkR3Rect16 325 340 5 5 true 5 5 true 0 14 46 63 10 = true := by decide +kernel
private theorem cr_325_b0_r0_4 : checkR3Rect16 325 340 5 5 true 5 5 true 0 14 63 81 10 = true := by decide +kernel
private theorem cr_325_b0_r0_5 : checkR3Rect16 325 340 5 5 true 5 5 true 0 14 81 101 10 = true := by decide +kernel
private theorem cr_325_b0_r0_6 : checkR3Rect16 325 340 5 5 true 5 5 true 0 14 101 122 10 = true := by decide +kernel
private theorem cr_325_b0_r0_7 : checkR3Rect16 325 340 5 5 true 5 5 true 0 14 122 145 10 = true := by decide +kernel
private theorem cr_325_b0_r0_8 : checkR3Rect16 325 340 5 5 true 5 5 true 0 14 145 171 10 = true := by decide +kernel
private theorem cr_325_b0_r0_9 : checkR3Rect16 325 340 5 5 true 5 5 true 0 14 171 203 10 = true := by decide +kernel
private theorem cr_325_b0_r0_10 : checkR3Rect16 325 340 5 5 true 5 5 true 0 14 203 243 10 = true := by decide +kernel
private theorem cr_325_b0_r0_11 : checkR3Rect16 325 340 5 5 true 5 5 true 0 14 243 340 10 = true := by decide +kernel
theorem cert_r3_325_b0_r0 : CertRect3 325 340 5 5 true 5 5 true 0 14 0 340 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_325_b0_r0_0) (CertRect3.joinS (CertRect3.leaf cr_325_b0_r0_1) (CertRect3.leaf cr_325_b0_r0_2))) (CertRect3.joinS (CertRect3.leaf cr_325_b0_r0_3) (CertRect3.joinS (CertRect3.leaf cr_325_b0_r0_4) (CertRect3.leaf cr_325_b0_r0_5)))) (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_325_b0_r0_6) (CertRect3.joinS (CertRect3.leaf cr_325_b0_r0_7) (CertRect3.leaf cr_325_b0_r0_8))) (CertRect3.joinS (CertRect3.leaf cr_325_b0_r0_9) (CertRect3.joinS (CertRect3.leaf cr_325_b0_r0_10) (CertRect3.leaf cr_325_b0_r0_11)))))

end Collatz.RiseCapsShort.ChainB014
