import Collatz.RiseCapsShort.ChainA029

/-!
# Zero-Mathlib Kernel Certificate `ChainA030` (R3 325 row 0 slice 1/2 (6 rects))
-/

namespace Collatz.RiseCapsShort.ChainA030

open Collatz.RiseCapsKernel

private theorem cr_325_r0_s0_0 : checkR3Rect16 325 340 5 5 true 5 5 true 0 14 0 15 10 = true := by decide +kernel
private theorem cr_325_r0_s0_1 : checkR3Rect16 325 340 5 5 true 5 5 true 0 14 15 30 10 = true := by decide +kernel
private theorem cr_325_r0_s0_2 : checkR3Rect16 325 340 5 5 true 5 5 true 0 14 30 46 10 = true := by decide +kernel
private theorem cr_325_r0_s0_3 : checkR3Rect16 325 340 5 5 true 5 5 true 0 14 46 63 10 = true := by decide +kernel
private theorem cr_325_r0_s0_4 : checkR3Rect16 325 340 5 5 true 5 5 true 0 14 63 81 10 = true := by decide +kernel
private theorem cr_325_r0_s0_5 : checkR3Rect16 325 340 5 5 true 5 5 true 0 14 81 101 10 = true := by decide +kernel
theorem cert_r3_325_r0_s0 : CertRect3 325 340 5 5 true 5 5 true 0 14 0 101 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_325_r0_s0_0) (CertRect3.joinS (CertRect3.leaf cr_325_r0_s0_1) (CertRect3.leaf cr_325_r0_s0_2))) (CertRect3.joinS (CertRect3.leaf cr_325_r0_s0_3) (CertRect3.joinS (CertRect3.leaf cr_325_r0_s0_4) (CertRect3.leaf cr_325_r0_s0_5))))

end Collatz.RiseCapsShort.ChainA030
