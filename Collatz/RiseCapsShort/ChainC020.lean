import Collatz.RiseCapsShort.ChainC019

/-!
# Zero-Mathlib Kernel Certificate `ChainC020` (R3 522 row 8 slice 2/2 (4 rects))
-/

namespace Collatz.RiseCapsShort.ChainC020

open Collatz.RiseCapsKernel

private theorem cr_522_r8_s1_12 : checkR3Rect16 522 539 5 5 true 5 5 true 152 175 271 307 11 = true := by decide +kernel
private theorem cr_522_r8_s1_13 : checkR3Rect16 522 539 5 5 true 5 5 true 152 175 307 350 11 = true := by decide +kernel
private theorem cr_522_r8_s1_14 : checkR3Rect16 522 539 5 5 true 5 5 true 152 175 350 406 11 = true := by decide +kernel
private theorem cr_522_r8_s1_15 : checkR3Rect16 522 539 5 5 true 5 5 true 152 175 406 539 11 = true := by decide +kernel
theorem cert_r3_522_r8_s1 : CertRect3 522 539 5 5 true 5 5 true 152 175 271 539 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_r8_s1_12) (CertRect3.leaf cr_522_r8_s1_13)) (CertRect3.joinS (CertRect3.leaf cr_522_r8_s1_14) (CertRect3.leaf cr_522_r8_s1_15)))

end Collatz.RiseCapsShort.ChainC020
