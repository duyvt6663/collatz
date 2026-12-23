import Collatz.RiseCapsShort.ChainC004

/-!
# Zero-Mathlib Kernel Certificate `ChainC005` (R3 522 row 1 slice 3/3 (5 rects))
-/

namespace Collatz.RiseCapsShort.ChainC005

open Collatz.RiseCapsKernel

private theorem cr_522_r1_s2_11 : checkR3Rect16 522 539 5 5 true 5 5 true 17 34 239 271 11 = true := by decide +kernel
private theorem cr_522_r1_s2_12 : checkR3Rect16 522 539 5 5 true 5 5 true 17 34 271 307 11 = true := by decide +kernel
private theorem cr_522_r1_s2_13 : checkR3Rect16 522 539 5 5 true 5 5 true 17 34 307 350 11 = true := by decide +kernel
private theorem cr_522_r1_s2_14 : checkR3Rect16 522 539 5 5 true 5 5 true 17 34 350 406 11 = true := by decide +kernel
private theorem cr_522_r1_s2_15 : checkR3Rect16 522 539 5 5 true 5 5 true 17 34 406 539 11 = true := by decide +kernel
theorem cert_r3_522_r1_s2 : CertRect3 522 539 5 5 true 5 5 true 17 34 239 539 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_r1_s2_11) (CertRect3.leaf cr_522_r1_s2_12)) (CertRect3.joinS (CertRect3.leaf cr_522_r1_s2_13) (CertRect3.joinS (CertRect3.leaf cr_522_r1_s2_14) (CertRect3.leaf cr_522_r1_s2_15))))

end Collatz.RiseCapsShort.ChainC005
