import Collatz.RiseCapsShort.ChainC002

/-!
# Zero-Mathlib Kernel Certificate `ChainC003` (R3 522 row 0 slice 2/3 (5 rects))
-/

namespace Collatz.RiseCapsShort.ChainC003

open Collatz.RiseCapsKernel

private theorem cr_522_r0_s1_6 : checkR3Rect16 522 539 5 5 true 5 5 true 0 17 114 136 11 = true := by decide +kernel
private theorem cr_522_r0_s1_7 : checkR3Rect16 522 539 5 5 true 5 5 true 0 17 136 159 11 = true := by decide +kernel
private theorem cr_522_r0_s1_8 : checkR3Rect16 522 539 5 5 true 5 5 true 0 17 159 183 11 = true := by decide +kernel
private theorem cr_522_r0_s1_9 : checkR3Rect16 522 539 5 5 true 5 5 true 0 17 183 210 11 = true := by decide +kernel
private theorem cr_522_r0_s1_10 : checkR3Rect16 522 539 5 5 true 5 5 true 0 17 210 239 11 = true := by decide +kernel
theorem cert_r3_522_r0_s1 : CertRect3 522 539 5 5 true 5 5 true 0 17 114 239 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_r0_s1_6) (CertRect3.leaf cr_522_r0_s1_7)) (CertRect3.joinS (CertRect3.leaf cr_522_r0_s1_8) (CertRect3.joinS (CertRect3.leaf cr_522_r0_s1_9) (CertRect3.leaf cr_522_r0_s1_10))))

end Collatz.RiseCapsShort.ChainC003
