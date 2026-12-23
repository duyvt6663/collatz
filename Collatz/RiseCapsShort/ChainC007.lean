import Collatz.RiseCapsShort.ChainC006

/-!
# Zero-Mathlib Kernel Certificate `ChainC007` (R3 522 row 6 slice 2/2 (5 rects))
-/

namespace Collatz.RiseCapsShort.ChainC007

open Collatz.RiseCapsKernel

private theorem cr_522_r6_s1_11 : checkR3Rect16 522 539 5 5 true 5 5 true 109 130 239 271 11 = true := by decide +kernel
private theorem cr_522_r6_s1_12 : checkR3Rect16 522 539 5 5 true 5 5 true 109 130 271 307 11 = true := by decide +kernel
private theorem cr_522_r6_s1_13 : checkR3Rect16 522 539 5 5 true 5 5 true 109 130 307 350 11 = true := by decide +kernel
private theorem cr_522_r6_s1_14 : checkR3Rect16 522 539 5 5 true 5 5 true 109 130 350 406 11 = true := by decide +kernel
private theorem cr_522_r6_s1_15 : checkR3Rect16 522 539 5 5 true 5 5 true 109 130 406 539 11 = true := by decide +kernel
theorem cert_r3_522_r6_s1 : CertRect3 522 539 5 5 true 5 5 true 109 130 239 539 :=
  (CertRect3.joinS (CertRect3.joinS (CertRect3.leaf cr_522_r6_s1_11) (CertRect3.leaf cr_522_r6_s1_12)) (CertRect3.joinS (CertRect3.leaf cr_522_r6_s1_13) (CertRect3.joinS (CertRect3.leaf cr_522_r6_s1_14) (CertRect3.leaf cr_522_r6_s1_15))))

end Collatz.RiseCapsShort.ChainC007
