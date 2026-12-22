import Collatz.RiseCapsShort.ChainC003

/-!
# Zero-Mathlib Kernel Certificate `ChainC004` (R3 522 row 0 slice 3/3 (5 rects))
-/

namespace Collatz.RiseCapsShort.ChainC004

open Collatz.RiseCapsKernel

private theorem cr_522_r0_s2_11 : checkR3Rect16 522 539 5 5 true 5 5 true 0 17 239 271 11 = true := by decide +kernel
private theorem cr_522_r0_s2_12 : checkR3Rect16 522 539 5 5 true 5 5 true 0 17 271 307 11 = true := by decide +kernel
private theorem cr_522_r0_s2_13 : checkR3Rect16 522 539 5 5 true 5 5 true 0 17 307 350 11 = true := by decide +kernel
private theorem cr_522_r0_s2_14 : checkR3Rect16 522 539 5 5 true 5 5 true 0 17 350 406 11 = true := by decide +kernel
private theorem cr_522_r0_s2_15 : checkR3Rect16 522 539 5 5 true 5 5 true 0 17 406 539 11 = true := by decide +kernel
theorem cert_r3_522_r0_s2 : CertRect3 522 539 5 5 true 5 5 true 0 17 239 539 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_r0_s2_11) (CertRect3.leaf cr_522_r0_s2_12)) (CertRect3.joinS (CertRect3.leaf cr_522_r0_s2_13) (CertRect3.joinS (CertRect3.leaf cr_522_r0_s2_14) (CertRect3.leaf cr_522_r0_s2_15))))

end Collatz.RiseCapsShort.ChainC004
