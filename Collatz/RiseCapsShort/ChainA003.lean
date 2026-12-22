import Collatz.RiseCapsShort.ChainA002

/-!
# Zero-Mathlib Kernel Certificate `ChainA003` (R3 522 row 0 slice 2/2 (8 rects))
-/

namespace Collatz.RiseCapsShort.ChainA003

open Collatz.RiseCapsKernel

private theorem cr_522_r0_s1_8 : checkR3Rect16 522 539 5 5 true 5 5 true 0 17 159 183 11 = true := by decide +kernel
private theorem cr_522_r0_s1_9 : checkR3Rect16 522 539 5 5 true 5 5 true 0 17 183 210 11 = true := by decide +kernel
private theorem cr_522_r0_s1_10 : checkR3Rect16 522 539 5 5 true 5 5 true 0 17 210 239 11 = true := by decide +kernel
private theorem cr_522_r0_s1_11 : checkR3Rect16 522 539 5 5 true 5 5 true 0 17 239 271 11 = true := by decide +kernel
private theorem cr_522_r0_s1_12 : checkR3Rect16 522 539 5 5 true 5 5 true 0 17 271 307 11 = true := by decide +kernel
private theorem cr_522_r0_s1_13 : checkR3Rect16 522 539 5 5 true 5 5 true 0 17 307 350 11 = true := by decide +kernel
private theorem cr_522_r0_s1_14 : checkR3Rect16 522 539 5 5 true 5 5 true 0 17 350 406 11 = true := by decide +kernel
private theorem cr_522_r0_s1_15 : checkR3Rect16 522 539 5 5 true 5 5 true 0 17 406 539 11 = true := by decide +kernel
theorem cert_r3_522_r0_s1 : CertRect3 522 539 5 5 true 5 5 true 0 17 159 539 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_r0_s1_8) (CertRect3.leaf cr_522_r0_s1_9)) (CertRect3.joinS (CertRect3.leaf cr_522_r0_s1_10) (CertRect3.leaf cr_522_r0_s1_11))) (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_r0_s1_12) (CertRect3.leaf cr_522_r0_s1_13)) (CertRect3.joinS (CertRect3.leaf cr_522_r0_s1_14) (CertRect3.leaf cr_522_r0_s1_15))))

end Collatz.RiseCapsShort.ChainA003
