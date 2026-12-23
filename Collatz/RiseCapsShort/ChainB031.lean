import Collatz.RiseCapsShort.ChainB030

/-!
# Zero-Mathlib Kernel Certificate `ChainB031` (R3 325 row 2 slice 1/2 (6 rects))
-/

namespace Collatz.RiseCapsShort.ChainB031

open Collatz.RiseCapsKernel

private theorem cr_325_r2_s0_1 : checkR3Rect16 325 340 5 5 true 5 5 true 28 43 15 30 10 = true := by decide +kernel
private theorem cr_325_r2_s0_2 : checkR3Rect16 325 340 5 5 true 5 5 true 28 43 30 46 10 = true := by decide +kernel
private theorem cr_325_r2_s0_3 : checkR3Rect16 325 340 5 5 true 5 5 true 28 43 46 63 10 = true := by decide +kernel
private theorem cr_325_r2_s0_4 : checkR3Rect16 325 340 5 5 true 5 5 true 28 43 63 81 10 = true := by decide +kernel
private theorem cr_325_r2_s0_5 : checkR3Rect16 325 340 5 5 true 5 5 true 28 43 81 101 10 = true := by decide +kernel
private theorem cr_325_r2_s0_6 : checkR3Rect16 325 340 5 5 true 5 5 true 28 43 101 122 10 = true := by decide +kernel
theorem cert_r3_325_r2_s0 : CertRect3 325 340 5 5 true 5 5 true 28 43 0 122 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 28) (ahi := 43) (slo := 0) (shi := 15) rfl) (CertRect3.joinS (CertRect3.leaf cr_325_r2_s0_1) (CertRect3.leaf cr_325_r2_s0_2))) (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_325_r2_s0_3) (CertRect3.leaf cr_325_r2_s0_4)) (CertRect3.joinS (CertRect3.leaf cr_325_r2_s0_5) (CertRect3.leaf cr_325_r2_s0_6))))

end Collatz.RiseCapsShort.ChainB031
