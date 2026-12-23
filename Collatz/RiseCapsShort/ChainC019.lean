import Collatz.RiseCapsShort.ChainC018

/-!
# Zero-Mathlib Kernel Certificate `ChainC019` (R3 522 row 3 slice 3/3 (4 rects))
-/

namespace Collatz.RiseCapsShort.ChainC019

open Collatz.RiseCapsKernel

private theorem cr_522_r3_s2_12 : checkR3Rect16 522 539 5 5 true 5 5 true 51 70 271 307 11 = true := by decide +kernel
private theorem cr_522_r3_s2_13 : checkR3Rect16 522 539 5 5 true 5 5 true 51 70 307 350 11 = true := by decide +kernel
private theorem cr_522_r3_s2_14 : checkR3Rect16 522 539 5 5 true 5 5 true 51 70 350 406 11 = true := by decide +kernel
private theorem cr_522_r3_s2_15 : checkR3Rect16 522 539 5 5 true 5 5 true 51 70 406 539 11 = true := by decide +kernel
theorem cert_r3_522_r3_s2 : CertRect3 522 539 5 5 true 5 5 true 51 70 271 539 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_r3_s2_12) (CertRect3.leaf cr_522_r3_s2_13)) (CertRect3.joinS (CertRect3.leaf cr_522_r3_s2_14) (CertRect3.leaf cr_522_r3_s2_15)))

end Collatz.RiseCapsShort.ChainC019
