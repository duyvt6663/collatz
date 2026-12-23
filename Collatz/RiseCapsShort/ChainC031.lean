import Collatz.RiseCapsShort.ChainC030

/-!
# Zero-Mathlib Kernel Certificate `ChainC031` (R3 325 row 0 slice 2/2 (6 rects))
-/

namespace Collatz.RiseCapsShort.ChainC031

open Collatz.RiseCapsKernel

private theorem cr_325_r0_s1_6 : checkR3Rect16 325 340 5 5 true 5 5 true 0 14 101 122 10 = true := by decide +kernel
private theorem cr_325_r0_s1_7 : checkR3Rect16 325 340 5 5 true 5 5 true 0 14 122 145 10 = true := by decide +kernel
private theorem cr_325_r0_s1_8 : checkR3Rect16 325 340 5 5 true 5 5 true 0 14 145 171 10 = true := by decide +kernel
private theorem cr_325_r0_s1_9 : checkR3Rect16 325 340 5 5 true 5 5 true 0 14 171 203 10 = true := by decide +kernel
private theorem cr_325_r0_s1_10 : checkR3Rect16 325 340 5 5 true 5 5 true 0 14 203 243 10 = true := by decide +kernel
private theorem cr_325_r0_s1_11 : checkR3Rect16 325 340 5 5 true 5 5 true 0 14 243 340 10 = true := by decide +kernel
theorem cert_r3_325_r0_s1 : CertRect3 325 340 5 5 true 5 5 true 0 14 101 340 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_325_r0_s1_6) (CertRect3.joinS (CertRect3.leaf cr_325_r0_s1_7) (CertRect3.leaf cr_325_r0_s1_8))) (CertRect3.joinS (CertRect3.leaf cr_325_r0_s1_9) (CertRect3.joinS (CertRect3.leaf cr_325_r0_s1_10) (CertRect3.leaf cr_325_r0_s1_11))))

end Collatz.RiseCapsShort.ChainC031
