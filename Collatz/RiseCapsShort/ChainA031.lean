import Collatz.RiseCapsShort.ChainA030

/-!
# Zero-Mathlib Kernel Certificate `ChainA031` (R3 325 row 1 slice 1/2 (6 rects))
-/

namespace Collatz.RiseCapsShort.ChainA031

open Collatz.RiseCapsKernel

private theorem cr_325_r1_s0_1 : checkR3Rect16 325 340 5 5 true 5 5 true 14 28 15 30 10 = true := by decide +kernel
private theorem cr_325_r1_s0_2 : checkR3Rect16 325 340 5 5 true 5 5 true 14 28 30 46 10 = true := by decide +kernel
private theorem cr_325_r1_s0_3 : checkR3Rect16 325 340 5 5 true 5 5 true 14 28 46 63 10 = true := by decide +kernel
private theorem cr_325_r1_s0_4 : checkR3Rect16 325 340 5 5 true 5 5 true 14 28 63 81 10 = true := by decide +kernel
private theorem cr_325_r1_s0_5 : checkR3Rect16 325 340 5 5 true 5 5 true 14 28 81 101 10 = true := by decide +kernel
private theorem cr_325_r1_s0_6 : checkR3Rect16 325 340 5 5 true 5 5 true 14 28 101 122 10 = true := by decide +kernel
theorem cert_r3_325_r1_s0 : CertRect3 325 340 5 5 true 5 5 true 14 28 0 122 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.vacuous (alo := 14) (ahi := 28) (slo := 0) (shi := 15) rfl) (CertRect3.joinS (CertRect3.leaf cr_325_r1_s0_1) (CertRect3.leaf cr_325_r1_s0_2))) (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_325_r1_s0_3) (CertRect3.leaf cr_325_r1_s0_4)) (CertRect3.joinS (CertRect3.leaf cr_325_r1_s0_5) (CertRect3.leaf cr_325_r1_s0_6))))

end Collatz.RiseCapsShort.ChainA031
